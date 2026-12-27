import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17248936169) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 3342703) (lf 125905424130211) (lf 125905424130211)) (lf 6644392003) (lf 12839366271999406604316)) (node (node (lf 1302673) (lf 17249050873) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 1187847) (lf 58827831861283) (lf 58827831861283)) (lf 57729796874311) (lf 53332689952801)) (node (node (lf 118207768879251) (lf 3457315) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 98966247473176) (lf 3288703017) (lf 3288703017)) (lf 5436465223) (lf 61029808365639)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (node (lf 104466222637210) (lf 128657088397396) (lf 104466222637210) (lf 104466222637210)) (lf 188022797295686) (lf 13355929156955920744490))) (node (node (node (lf 873787397950718084) (lf 1153052362061512880) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 3187075) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 14362402902) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 116559507521576) (lf 29140480991253) (lf 29140480991253)) (lf 16040714443) (lf 127558852591782)) (node (node (lf 12819095707) (lf 3375445) (lf 12819095707) (lf 12819095707)) (node (lf 139100906021037) (lf 136354072559706) (lf 139100906021037) (lf 139100906021037)) (lf 136904298930391) (lf 15906726117))) (node (node (node (lf 1237127) (lf 136904768684216) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 1089553) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172896167501956) (lf 69825498701855)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3359031) (lf 120407194837147) (lf 120407194837147)) (node (lf 3422871575) (lf 125356405981236) (lf 3422871575) (lf 3422871575)) (lf 15101206733) (lf 128108608659657)) (node (node (lf 123705863938201) (lf 3277149) (lf 123705863938201) (lf 123705863938201)) (node (lf 1040447) (lf 16913317990) (lf 1040447) (lf 1040447)) (lf 8265118743802991411352) (lf 9298226494919463764140))) (node (node (node (lf 630813) (lf 210015244501054) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 14630469637) (lf 97318121808009) (lf 97318121808009)) (lf 118210990497987) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 3375385) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169894) (lf 14630920282) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315497029) (lf 13134550210374361710628)) (node (node (lf 4093878293) (lf 3506497) (lf 4093878293) (lf 4093878293)) (node (lf 34638710399003) (lf 139650460008506) (lf 34638710399003) (lf 34638710399003)) (lf 186923151433748) (lf 15638012073)) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (lf 139650795946142) (lf 122610379350171) (lf 16040911055)))) (node (node (node (node (lf 548883) (lf 17248919785) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 3424627) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 123709890977949)) (node (node (lf 1433735) (lf 1157564759124410592) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 10201653272) (lf 129204361732267) (lf 129204361732267)) (lf 12101424440460528091144) (lf 1585320401457348640)) (node (node (lf 963857191810515078) (lf 3309861) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879686313) (lf 117657945423896) (lf 11879686313) (lf 11879686313)) (lf 6375989323) (lf 13208364209916567371846)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (lf 14967054551) (lf 130307900137643))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 3383707) (lf 6912598055) (lf 6912598055)) (lf 117111478853827) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 15033491552) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 141302345441441)) (node (node (lf 7969822190145161576596) (lf 3506479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387137825643986964) (lf 125355600674856) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8781650092566125297862) (lf 66527500755045)) (node (node (lf 14966841503) (lf 3490133) (lf 14966841503) (lf 14966841503)) (node (lf 851282596235411612) (lf 126458870415456) (lf 851282596235411612) (lf 851282596235411612)) (lf 136903762043033) (lf 139104127639781))) (node (node (node (lf 40134926082057) (lf 141304224653501) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 11274616837) (lf 26940786647049) (lf 26940786647049)) (lf 56629748359235) (lf 69825364451407)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 106993846205060452603936802)) (node (node (lf 120409073901723) (lf 3506487) (lf 120409073901723) (lf 120409073901723)) (node (lf 170427658059798) (lf 16912908340) (lf 170427658059798) (lf 170427658059798)) (lf 1794261) (lf 15638257833)) (node (node (lf 1335331) (lf 3375457) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 139653681234026) (lf 4228341791) (lf 4228341791)) (lf 1794139) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 15301640197) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 1237015) (lf 3522841) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3424579) (lf 10805813403) (lf 10805813403)) (node (lf 32439015923739) (lf 123158724870216) (lf 32439015923739) (lf 32439015923739)) (lf 14832836821) (lf 61030211084387)) (node (node (lf 55528088969251) (lf 3539303) (lf 55528088969251) (lf 55528088969251)) (lf 4094042145) (lf 14967070923) (lf 140203773485287)))) (node (node (node (node (lf 1335429) (lf 17248886993) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 3252619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 139103053766861)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 12080701492) (lf 102816082649251) (lf 102816082649251)) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 1261025489527685140) (lf 3309863) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187619) (lf 126454038577176) (lf 3557187619) (lf 3557187619)) (lf 7449862223) (lf 13208364209916567142438)) (node (node (lf 6375596055) (lf 3457359) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504365) (lf 128657222615126) (lf 33539064504365) (lf 33539064504365)) (lf 14430036119) (lf 1071986469458493610))) (node (node (node (lf 1351813) (lf 25233924200) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 117111747322053) (lf 53332690034775)) (node (node (lf 3422740499) (lf 3260681) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 15436144742) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443753096) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3260721) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 16912810024) (lf 101716973625493) (lf 101716973625493)) (lf 53331750395977) (lf 66527500754985)) (node (node (lf 53328528793625) (lf 3424599) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135011022027194524) (lf 139653010145376) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 136903762026697) (lf 139104127639725))) (node (node (node (lf 110512261243017) (lf 140754468831420) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920940892388331929608) (lf 12482723845) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 47834057990211) (lf 105784551419033653416149022)) (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 12483436602) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 59930162520133)) (node (node (lf 981886983818403986) (lf 3440955) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614280873) (lf 117660227125306) (lf 136901614280873) (lf 136901614280873)) (lf 1761475) (lf 16712016101)) (node (node (lf 6644080675) (lf 3514795) (lf 6644080675) (lf 6644080675)) (lf 8523341871) (lf 1558297154291458122) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 15704342533) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7896134315035445444742) (lf 8265145767599913156766)) (node (node (lf 47830836387863) (lf 3277083) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 129757943210148)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (node (lf 11584834534455803985946) (lf 136352864600136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14832803989) (lf 59930565173291)) (node (node (lf 29140078370853) (lf 3178861) (lf 29140078370853) (lf 29140078370853)) (lf 175926021586976) (lf 1810525) (lf 140203773485231)))) (node (node (node (node (lf 1597575) (lf 1153052362330144976) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (lf 55530505150531) (lf 123709890928797)) (node (node (lf 270353) (lf 3293443) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035271) (lf 123710025179297)) (node (node (lf 101715631349911) (lf 3522857) (lf 101715631349911) (lf 101715631349911)) (node (lf 417811) (lf 139648178307096) (lf 417811) (lf 417811)) (lf 14966989007) (lf 131407143297191)) (node (node (lf 10805829783) (lf 3244369) (lf 10805829783) (lf 10805829783)) (node (lf 11658617006051033448476) (lf 123159932829786) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 119311441764553) (lf 59930565189709))) (node (node (node (lf 188423) (lf 136904835801273) (lf 188423) (lf 188423)) (node (lf 1035923583082487942) (lf 1089543) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7822338331541218279556) (lf 53332690001999)) (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 16644104312) (lf 11611234469) (lf 11611234469)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3424565) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167217803412) (lf 116560312827956) (lf 101167217803412) (lf 101167217803412)) (lf 14027448521) (lf 57731139051561)) (node (node (lf 6509830169) (lf 3359067) (lf 6509830169) (lf 6509830169)) (node (lf 4228341791) (lf 16913301604) (lf 4228341791) (lf 4228341791)) (lf 123709622395033) (lf 16980484301))) (node (node (node (lf 237573) (lf 2089087) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 14227767301) (lf 101716705222823) (lf 101716705222823)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 14228267092) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (node (lf 136351858458792) (lf 126456320278586) (lf 136351858458792) (lf 136351858458792)) (lf 981902380739608722) (lf 136904835899561)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 1558296054712582170) (lf 17114718443))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58826892337187) (lf 2064389) (lf 58826892337187) (lf 58826892337187)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 5838659603) (lf 3211553) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 2064529) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 1892455)) (node (node (lf 14832345237) (lf 3260743) (lf 14832345237) (lf 14832345237)) (node (lf 103916399583387) (lf 119860995244116) (lf 103916399583387) (lf 103916399583387)) (lf 121510330671253) (lf 61030076604459)) (node (node (lf 88253503491431971867082756) (lf 3342701) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033730115) (lf 51133398294605) (lf 16040960233))))) (node (node (node (node (node (lf 286725) (lf 16040927441) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 3482023) (lf 99517413499043) (lf 99517413499043)) (lf 11880144576919061954627) (lf 123709890978005)) (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 1105937) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453641) (lf 53332555735073)) (node (node (lf 118208171548823) (lf 3178789) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 102264782405656) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6376005711) (lf 61029808365607)) (node (node (lf 2214846487) (lf 3490121) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 136353669906516) (lf 855787295844155546) (lf 855787295844155546)) (lf 188022797295638) (lf 13355938164155175485482))) (node (node (node (lf 1089541) (lf 1153051262549885104) (lf 1089541) (lf 1089541)) (node (lf 6912548903) (lf 3219847) (lf 6912548903) (lf 6912548903)) (lf 55531042086981) (lf 9298167940976811344076)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 14630469639) (lf 3020251173) (lf 3020251173)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 119309428072601) (lf 3440941) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538661720085) (lf 117659019165736) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 3391829) (lf 14966579355) (lf 14966579355)) (node (lf 139100906021021) (lf 16913219674) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509721) (lf 16980484331))) (node (node (node (lf 1368199) (lf 1153058409375531192) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 1187973) (lf 57727112241189) (lf 57727112241189)) (lf 1630279) (lf 52232909938767)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 129206375243971) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3408183) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228177943) (lf 126455917625396) (lf 4228177943) (lf 4228177943)) (lf 15101206729) (lf 128108608659625)) (node (node (lf 725166411895472272) (lf 3342685) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8523341871) (lf 139653412798566) (lf 8523341871) (lf 8523341871)) (lf 9150593986187843240088) (lf 1957999))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 14630821978) (lf 128105521160357) (lf 128105521160357)) (lf 127007083520195) (lf 140202699612375)) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 15033171985) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 13134568224772871192612)) (node (node (lf 6241361941) (lf 3522881) (lf 6241361941) (lf 6241361941)) (node (lf 33539064487963) (lf 116561655005256) (lf 33539064487963) (lf 33539064487963)) (lf 186922681532436) (lf 136904835670185)) (node (node (lf 93469629776035) (lf 3424615) (lf 93469629776035) (lf 93469629776035)) (lf 4228358193) (lf 14832853195) (lf 16040911023)))) (node (node (node (node (lf 548899) (lf 15906709713) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 3473779) (lf 125905692598437) (lf 125905692598437)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 11274616839) (lf 102815948431523) (lf 102815948431523)) (lf 12101532526851584983048) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3162407) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 119856968712216) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731147) (lf 13208364209916567371814)) (node (node (lf 4228112411) (lf 3260747) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 123159664394326) (lf 4094124085) (lf 4094124085)) (lf 14564384967) (lf 131407411765419))) (node (node (node (lf 565253) (lf 25233924200) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 3408255) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907571876035) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 15301640199) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3178801) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136010772) (lf 126455112319016) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1712209) (lf 57731273498697)) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135011022429913260) (lf 128657893703776) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 123709622493385) (lf 130307900350669))) (node (node (node (lf 79790579942186610048679940) (lf 141304224522429) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 11275378728) (lf 57727649128485) (lf 57727649128485)) (lf 47834058006599) (lf 69825364451359)) (node (node (lf 29139004497941) (lf 3522835) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 120409073868947) (lf 3522871) (lf 120409073868947) (lf 120409073868947)) (node (lf 170428463366166) (lf 139650057355316) (lf 170428463366166) (lf 170428463366166)) (lf 1745091) (lf 136904835915977)) (node (node (lf 2617548835) (lf 3408225) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 16913465464) (lf 8523341883) (lf 8523341883)) (lf 52233044189211) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 140754603065566) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 15301910628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 1677910035) (lf 3162395) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3490115) (lf 10537361557) (lf 10537361557)) (node (lf 94902964506261946789871642) (lf 125357748158536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14564368581) (lf 61030211084363)) (node (node (lf 29140078338083) (lf 3391851) (lf 29140078338083) (lf 29140078338083)) (lf 1441185969645944864) (lf 14967070875) (lf 131407411994831)))) (node (node (node (node (lf 1597573) (lf 17248886961) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 3375481) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125765) (lf 141302345490653)) (node (node (lf 1261021641035644936) (lf 3375401) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3557187603) (lf 128653061865496) (lf 3557187603) (lf 3557187603)) (lf 100949364644900102929465414) (lf 13208364209366475784230)) (node (node (lf 6375858207) (lf 3490127) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504349) (lf 136353804124246) (lf 33539064504349) (lf 33539064504349)) (lf 122609976533143) (lf 129758144315562))) (node (node (node (lf 1613957) (lf 25233924200) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 3539327) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 3422773267) (lf 3178765) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 139649252048936) (lf 103915996881045) (lf 103915996881045)) (lf 12396576851988690042896) (lf 57731273269289)) (node (node (lf 6509830175) (lf 3473751) (lf 6509830175) (lf 6509830175)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (lf 119311307448473) (lf 16980484325))) (node (node (node (lf 6198790635083801870468) (lf 140754468700348) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331913224) (lf 12483338298) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56630151012419) (lf 123710025195735)) (node (node (lf 83417800140907063963435012) (lf 3277077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 13422362641) (lf 4228259887) (lf 4228259887)) (lf 5436448843) (lf 55531981545509)) (node (node (lf 1286173) (lf 3522875) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 119859250413626) (lf 136901614280857) (lf 136901614280857)) (lf 1761427) (lf 15638241481)) (node (node (lf 2886000675) (lf 3309923) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 12765570287955624935450) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15704563818) (lf 1400875) (lf 1400875)) (lf 8486430125394151096454) (lf 9371954918371161194654)) (node (node (lf 5838675991) (lf 3490077) (lf 5838675991) (lf 5838675991)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 127558718357668)) (node (node (lf 12684894365) (lf 3162439) (lf 12684894365) (lf 12684894365)) (node (lf 11584834533905444192282) (lf 16913072200) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14295802005) (lf 59930564976683)) (node (node (lf 55528357437477) (lf 3195245) (lf 55528357437477) (lf 55528357437477)) (lf 175925887369248) (lf 53332555817045) (lf 140203773452495)))) (node (node (node (node (lf 1335443) (lf 1153052362330144944) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 3473785) (lf 2751782947) (lf 2751782947)) (lf 55531042021443) (lf 139103322218701)) (node (node (lf 401425) (lf 3326211) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013061) (lf 141302345490641)) (node (node (lf 101715094462601) (lf 3162411) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 98967321215016) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 130857454854342)) (node (node (lf 12819112095) (lf 3260753) (lf 12819112095) (lf 12819112095)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043093) (lf 59930565189677))) (node (node (node (lf 319495) (lf 140754200363224) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 1106053) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412634141899923931268) (lf 69825498701911)) (node (node (lf 1220755) (lf 3293453) (lf 1220755) (lf 1220755)) (node (lf 12684992683) (lf 2064391) (lf 12684992683) (lf 12684992683)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3473717) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366241058964) (lf 117659824472116) (lf 103366241058964) (lf 103366241058964)) (lf 15101206735) (lf 66527500509225)) (node (node (lf 87046200935750735069642768) (lf 3391835) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8523341883) (lf 139653278580836) (lf 8523341883) (lf 8523341883)) (lf 136904298930329) (lf 16980484269))) (node (node (node (lf 368645) (lf 69826438225983) (lf 368645) (lf 368645)) (node (lf 97318121824393) (lf 14228168788) (lf 97318121824393) (lf 97318121824393)) (lf 98531217785703672605851654) (lf 140202833862871)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 14362001425) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 2214830101) (lf 3375425) (lf 2214830101) (lf 2214830101)) (node (lf 136351858458776) (lf 128655343566906) (lf 136351858458776) (lf 136351858458776)) (lf 1744981) (lf 128108474212521)) (node (node (lf 87650737709102135901454371) (lf 3457381) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139650796044462) (lf 1558297154224209946) (lf 16040943823))) (node (node (node (lf 385055) (lf 17249067257) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 2064517) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 1843297)) (node (node (lf 5838725143) (lf 3244321) (lf 5838725143) (lf 5838725143)) (node (lf 26941189365801) (lf 17046683665) (lf 26941189365801) (lf 26941189365801)) (lf 8707854109071898132676) (lf 61029942616163)) (node (node (lf 14832607389) (lf 3342663) (lf 14832607389) (lf 14832607389)) (node (lf 105015911211163) (lf 123159530176596) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573102740) (lf 13355938164705535475786)) (node (node (lf 88255274378863047984037892) (lf 3244399) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 51133398294557) (lf 17248936173))))) (node (node (node (node (node (lf 548869) (lf 17248936145) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 3359091) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 1695889) (lf 17249050849) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 1187975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120437257) (lf 1585320401457348688)) (node (node (lf 711652314142883974) (lf 3195173) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 109961363914776) (lf 11879702701) (lf 11879702701)) (lf 7449747535) (lf 56631493189671)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (node (lf 103366643761306) (lf 16913170516) (lf 103366643761306) (lf 103366643761306)) (lf 188022327394326) (lf 131407546245323))) (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 3154436131) (lf 3416479) (lf 3154436131) (lf 3154436131)) (lf 97926090784102505085681668) (lf 8265136760400524181660)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 14630838362) (lf 4094009387) (lf 4094009387)) (lf 119311039013001) (lf 141302345474209)) (node (node (lf 6789122479188201341064) (lf 3457325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674136125476) (lf 119858042454056) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714439) (lf 130857387475110)) (node (node (lf 12819095703) (lf 3424597) (lf 12819095703) (lf 12819095703)) (node (lf 139100905971885) (lf 139652607492186) (lf 139100905971885) (lf 139100905971885)) (lf 136903762043081) (lf 15906726093))) (node (node (node (lf 1630343) (lf 1153058409375531192) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 10200743941) (lf 26940786663433) (lf 26940786663433)) (lf 43435608825923) (lf 69825364451415)) (node (node (lf 46730922074131) (lf 3260687) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3424567) (lf 102815008776339) (lf 102815008776339)) (node (lf 170428463464486) (lf 128654940913716) (lf 170428463464486) (lf 170428463464486)) (lf 8265082710607389065360) (lf 16712016103)) (node (node (lf 1008894837821505680) (lf 3318163) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8523341855) (lf 136355146301546) (lf 8523341855) (lf 8523341855)) (lf 9150562459341049888920) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 15033171973) (lf 101716705222793) (lf 101716705222793)) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 7822230220957683957892) (lf 3424537) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 15033573472) (lf 11879702695) (lf 11879702695)) (lf 100344827939109294114947140) (lf 13134568226422339960868)) (node (node (lf 6241624093) (lf 3547567) (lf 6241624093) (lf 6241624093)) (node (lf 33539064422427) (lf 117661166649416) (lf 33539064422427) (lf 33539064422427)) (lf 1531274456545656852) (lf 9150634525732254580904)) (node (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (lf 4228358177) (lf 14832853147) (lf 17114718415)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248919729) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 3506547) (lf 125906229469349) (lf 125906229469349)) (lf 1630403) (lf 139103053766869)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 11275395112) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077023240) (lf 1585320401457250336)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (node (lf 434227) (lf 123155503644696) (lf 434227) (lf 434227)) (lf 6375989319) (lf 108202919607636519910162470)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 125358687682646) (lf 4094124077) (lf 4094124077)) (lf 122610110881991) (lf 130857723322570))) (node (node (node (lf 1122437) (lf 25233924200) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 3441023) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311491) (lf 9298167940976408625308)) (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3211569) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 128654135607336) (lf 103916265447589) (lf 103916265447589)) (lf 53331750412365) (lf 57731273498665)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913244) (lf 136354475212896) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 136904298930389) (lf 130307900350637))) (node (node (node (lf 79791760533807327459983364) (lf 139104127525053) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940892388331929636) (lf 12080021509) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 56630151028807) (lf 69825364418639)) (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 59930430972003)) (node (node (lf 837756402579759250) (lf 3359035) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149972701069334) (lf 109963645616186) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1745043) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3440993) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 51133398212635) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 140754603065534) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 15435874309) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455804051498) (lf 126457259802696) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14564368533) (lf 61030211084331)) (node (node (lf 55528357404707) (lf 3441003) (lf 55528357404707) (lf 55528357404707)) (lf 175926021685296) (lf 14698504347) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 15638077617) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 3408249) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530236715075) (lf 123709890928845)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 123710025212065)) (node (node (lf 1261025489527685128) (lf 3408169) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 483379) (lf 136349643374616) (lf 483379) (lf 483379)) (lf 14027448523) (lf 131407277777095)) (node (node (lf 86441664369572614550798358) (lf 3178833) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 16913186902) (lf 4094074925) (lf 4094074925)) (lf 999917878962077846) (lf 130857655943338))) (node (node (node (lf 1105927) (lf 141303956185305) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 57349) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377215173) (lf 69825498701915)) (node (node (lf 10109040946669330530323) (lf 3195149) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 90673421238059478307651620) (lf 15704580202) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979623499) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3375413) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524836) (lf 102266661453876) (lf 103366442524836) (lf 103366442524836)) (lf 12396644407632502292496) (lf 66527500738633)) (node (node (lf 2214830105) (lf 3490135) (lf 2214830105) (lf 2214830105)) (node (lf 516155) (lf 128658162139236) (lf 516155) (lf 516155)) (lf 136903762026649) (lf 15906676941))) (node (node (node (lf 7379382255801213173892) (lf 139104060407996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 13422362629) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 83418980732527781374738436) (lf 3326229) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 13422960712) (lf 7449485359) (lf 7449485359)) (lf 5167996997) (lf 59930430971973)) (node (node (lf 2214830107) (lf 3178813) (lf 2214830107) (lf 2214830107)) (node (lf 136901614182553) (lf 123157785346106) (lf 136901614182553) (lf 136901614182553)) (lf 1794243) (lf 15638241449)) (node (node (lf 3422871587) (lf 3375461) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 1558297154291458074) (lf 13503584176538449985582))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 25841543503907) (lf 16643981317) (lf 25841543503907) (lf 25841543503907)) (lf 8486466154191170060422) (lf 9371954918371161129118)) (node (node (lf 2080563219) (lf 3408159) (lf 2080563219) (lf 2080563219)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 129757741613220)) (node (node (lf 14832378013) (lf 3211591) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559979) (lf 139651399532616) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237829) (lf 61030076801099)) (node (node (lf 55528894308389) (lf 3244397) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 53332555817037) (lf 140203773452463)))) (node (node (node (node (lf 1597587) (lf 1071986469257216176) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 3506553) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 139103322218653)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 14228185172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 141302345490593)) (node (node (lf 119309428007063) (lf 3195179) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840787) (lf 102265856147496) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 130857454854310)) (node (node (lf 14966595743) (lf 3293521) (lf 14966595743) (lf 14966595743)) (node (lf 103916399665309) (lf 126458467762266) (lf 103916399665309) (lf 103916399665309)) (lf 119311441764505) (lf 1639370194860736556))) (node (node (node (lf 581639) (lf 140754200363192) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 139269) (lf 1384489) (lf 1384489)) (lf 8412670170696942895236) (lf 53332690001951)) (node (node (lf 1237139) (lf 3326221) (lf 1237139) (lf 1237139)) (node (lf 15906218155) (lf 2064519) (lf 15906218155) (lf 15906218155)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 10404369013426501156891) (lf 3506485) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846777897163456660) (lf 119858847760436) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085556937) (lf 15638257893)) (node (node (lf 123705863954589) (lf 3440987) (lf 123705863954589) (lf 123705863954589)) (node (lf 516143) (lf 128658296356966) (lf 516143) (lf 516143)) (lf 136903761928345) (lf 139104127590605))) (node (node (node (lf 630789) (lf 210015244632158) (lf 630789) (lf 630789)) (node (lf 101716168335497) (lf 14362001413) (lf 101716168335497) (lf 101716168335497)) (lf 98531217821735768226848774) (lf 123710025162911)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 14362484822) (lf 7449468967) (lf 7449468967)) (lf 7315529805) (lf 13134568226422340206660)) (node (node (lf 4093911069) (lf 3408193) (lf 4093911069) (lf 4093911069)) (node (lf 136351858360472) (lf 136351925076026) (lf 136351858360472) (lf 136351858360472)) (lf 51132995510293) (lf 16712016073)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (lf 139650796044446) (lf 14967087323) (lf 16040943791))) (node (node (node (lf 647215) (lf 141304358969569) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 17046683653) (lf 58827026554915) (lf 58827026554915)) (lf 57729259987013) (lf 53332690051153)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719405) (lf 17046839422) (lf 3288719405) (lf 3288719405)) (lf 1695823) (lf 61029942616103)) (node (node (lf 8117414157133615939732) (lf 3375433) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 13355938164705535475754)) (node (node (lf 95119098552483) (lf 3285391) (lf 95119098552483) (lf 95119098552483)) (lf 5033746499) (lf 53332555767885) (lf 16040960209))))) (node (node (node (node (node (lf 286739) (lf 17248936113) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 3391859) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 1302663) (lf 17249018081) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 10200743943) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077023300) (lf 12986944728738600452128)) (node (node (lf 963853893275631750) (lf 3227941) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702697) (lf 116558433779736) (lf 11879702697) (lf 11879702697)) (lf 5302214727) (lf 61029808136231)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 139652204838996) (lf 104466155389082) (lf 104466155389082)) (lf 1540282755446259734) (lf 131407546245291))) (node (node (node (lf 172037) (lf 24831082546) (lf 172037) (lf 172037)) (node (lf 6912532515) (lf 3359103) (lf 6912532515) (lf 6912532515)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 15033171975) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769540) (lf 123709622460577)) (node (node (lf 7969714099905612644488) (lf 3522861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674136125460) (lf 123156577386536) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 16040845519) (lf 1908841)) (node (node (lf 14966579351) (lf 3473749) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971869) (lf 125359358771296) (lf 139100905971869) (lf 139100905971869)) (lf 119311441666201) (lf 15906726061))) (node (node (node (lf 1122313) (lf 141304224653533) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 10201636888) (lf 57727649128487) (lf 57727649128487)) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 46731190509587) (lf 3293455) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3473719) (lf 120407194820755) (lf 120407194820755)) (node (lf 170428463464470) (lf 136351522422836) (lf 170428463464470) (lf 170428463464470)) (lf 1761493) (lf 15638257865)) (node (node (lf 1008894837687255184) (lf 3342687) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4228341807) (lf 16913350762) (lf 4228341807) (lf 4228341807)) (lf 9150593986187843141784) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 141304358756543) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 15033475168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 7822230220957885309060) (lf 3490073) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 85837127663781805736280084) (lf 3391811) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576115739) (lf 119860189937736) (lf 34638576115739) (lf 34638576115739)) (lf 1531274456545656852) (lf 1925227)) (node (node (lf 29139809902627) (lf 3506535) (lf 29139809902627) (lf 29139809902627)) (lf 4228259873) (lf 121510733373595) (lf 17114718383)))) (node (node (node (node (lf 1204357) (lf 15906513073) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 3539315) (lf 125906229502117) (lf 125906229502117)) (lf 1663171) (lf 121510733455517)) (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 12080021511) (lf 129205167038635) (lf 129205167038635)) (lf 12101532530700077006856) (lf 1585320401323032608)) (node (node (lf 18143619768329) (lf 3227943) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 125354526933016) (lf 3959857203) (lf 3959857203)) (lf 7449731143) (lf 13208337187768711561254)) (node (node (lf 4228112407) (lf 3490125) (lf 4228112407) (lf 4228112407)) (node (lf 4094124061) (lf 126458199326806) (lf 4094124061) (lf 4094124061)) (lf 14967038151) (lf 130857723322538))) (node (node (node (lf 1220741) (lf 3080313) (lf 1220741) (lf 1220741)) (node (lf 127004935774371) (lf 3473791) (lf 127004935774371) (lf 127004935774371)) (lf 125908377182403) (lf 1826911)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 15435874311) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3244337) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 136350717116456) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 66527500755017)) (node (node (lf 2214846489) (lf 3408215) (lf 2214846489) (lf 2214846489)) (node (lf 1135011022429847708) (lf 16913268832) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 123709622493337) (lf 139104127639757))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831452) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940888539839889416) (lf 12080685108) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 56630687899719) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 12482723857) (lf 3288719403) (lf 3288719403)) (lf 1053962173398212802) (lf 57731139264549)) (node (node (lf 981871590655615122) (lf 3391803) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973658265) (lf 116560715481146) (lf 101716973658265) (lf 101716973658265)) (lf 1794263) (lf 128108608430249)) (node (node (lf 3422855203) (lf 3490145) (lf 3422855203) (lf 3422855203)) (node (lf 69823216705567) (lf 17047715966) (lf 69823216705567) (lf 69823216705567)) (lf 52232909840411) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 140754602934462) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 15436128358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 2080579607) (lf 3244315) (lf 2080579607) (lf 2080579607)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 129757943210180)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 11584834534455804051482) (lf 128656283091016) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832804037) (lf 59930565173323)) (node (node (lf 55528894275619) (lf 3457387) (lf 55528894275619) (lf 55528894275619)) (lf 175926021685280) (lf 999920078253801626) (lf 140203773485263)))) (node (node (node (node (lf 1335431) (lf 17248690353) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 3424633) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412128323) (lf 139103322218709)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 13422362631) (lf 129205167022243) (lf 129205167022243)) (lf 119311039013063) (lf 123710025179345)) (node (node (lf 1261025489527668744) (lf 3457321) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 417827) (lf 16912678936) (lf 417827) (lf 417827)) (lf 14027448519) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 4094074909) (lf 139652339056726) (lf 4094074909) (lf 4094074909)) (lf 123709622509781) (lf 1941613))) (node (node (node (lf 73735) (lf 141303956054201) (lf 73735) (lf 73735)) (node (lf 1035920284480454790) (lf 1105925) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377247941) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 16643981319) (lf 11879686315) (lf 11879686315)) (lf 58829979639883) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3391797) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442524820) (lf 109963242962996) (lf 103366442524820) (lf 103366442524820)) (lf 14027448525) (lf 66527500738601)) (node (node (lf 6509830173) (lf 3539287) (lf 6509830173) (lf 6509830173)) (node (lf 4228341807) (lf 136354743648356) (lf 4228341807) (lf 4228341807)) (lf 136904298930377) (lf 15906676909))) (node (node (node (lf 7379454313395251101828) (lf 1153060608667254972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 13422862408) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3162391) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 7315497035) (lf 59930430971941)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (node (lf 101716906541208) (lf 125356808634426) (lf 101716906541208) (lf 101716906541208)) (lf 1794195) (lf 136904835899593)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (lf 140200551866527) (lf 12765570287955624935450) (lf 16040943847))) (node (node (node (lf 1679533) (lf 17249067261) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 16644087928) (lf 58827026571307) (lf 58827026571307)) (lf 8486466157489704943750) (lf 9371954918370892693662)) (node (node (lf 47830836371475) (lf 3178785) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 2064401) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3227975) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559963) (lf 117661971955796) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237781) (lf 61030076801067)) (node (node (lf 55528894341157) (lf 3309933) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 53332555816989) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597603) (lf 1153052362329948336) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 3539321) (lf 3154452519) (lf 3154452519)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 14362001415) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 3342673) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021045) (lf 128657491050586) (lf 139100906021045) (lf 139100906021045)) (lf 123709622509769) (lf 1639370194458083372))) (node (node (node (lf 1122439) (lf 140754200232120) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 1187845) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 1269907) (lf 3162383) (lf 1269907) (lf 1269907)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3522869) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228276247) (lf 123157382692916) (lf 4228276247) (lf 4228276247)) (lf 14027432137) (lf 136904835916005)) (node (node (lf 123705863954585) (lf 3490139) (lf 123705863954585) (lf 123705863954585)) (node (lf 516127) (lf 136354877866086) (lf 516127) (lf 516127)) (lf 9150593986187843240136) (lf 139104127590573))) (node (node (node (lf 368669) (lf 210015244632126) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 14362386518) (lf 101716705222821) (lf 101716705222821)) (lf 98531217821735768159698950) (lf 140202833862863)) (node (node (lf 117110136316053) (lf 3293463) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 6241755205) (lf 13134568226422340206628)) (node (node (lf 6241394717) (lf 3440961) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 16912957498) (lf 1531963) (lf 1531963)) (lf 186923151433796) (lf 16712016041)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (lf 1144019321196232862) (lf 122610379350219) (lf 17114718439))) (node (node (node (lf 9961593105864873607174) (lf 17249067233) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 17046741118) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 3391779) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719401) (lf 92369177608216) (lf 3288719401) (lf 3288719401)) (lf 5436465227) (lf 57731273252903)) (node (node (lf 1302559) (lf 3408201) (lf 1302559) (lf 1302559)) (node (lf 104466222637226) (lf 126458065109076) (lf 104466222637226) (lf 104466222637226)) (lf 52232641372183) (lf 109411845445267746617638954)) (node (node (lf 99517145063587) (lf 3309935) (lf 99517145063587) (lf 99517145063587)) (lf 6644359235) (lf 53332555767837) (lf 16040960177))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1c04d13910e2992688c7e50a76207a687c65f188134363a8883a997724ec1278bdf9146245a51ec827146b24d45148a0480071efc03c40018006000452e40598fbe21b2000c18901d206b40dc8a650262016451e8001146a0f041da83bd14fa294409c8cbb11da13f45ef494d999224d2001ca5d1a0a29d4001894c8933168443e865b0d6616542a88517107612642394d0b8056009c2b14c99910e20fa63cc745107525364a68a4918f2342c3938c989a1700ac0148027004a093c652891498f7169441d494d9a16293463d8a6d0e9a330c2d0894c9a1700a4013830d06520d14684cbef126931ee4a685a118f60c345268d078ebe330a66ec89f13c131ee0148027068a25044548935065229346618c7b0eb229a435b8cdc9a0b33ec52e4d038c6a2182680c59f0a861aca67fc73119fb00a40128c7398e6093a67dcca7105d33e61cf8850994f00ac0138ca699ef32cc4a0400381e6000a67aca2710bd33ce194805b99ce24da002c8a7127d000e02d8a5d000a06240748343000629d463dc72718f533c6331886e99df1f7c4354ced8cda1f9c0494ceb8ac633a64d18ce7913e339650a882e8007339400148918f66208a001c1ad037229945368727043204c451f8a3700ba016451e802b004a000c0008a350e421c74221846908de1f0c52a87e30fbe024c53e865d0356217c1ed8a2706be22a409c897d11d623b4244888d11222654486853500fa08aa672c6fd0e5e29540d681b914ca167c2a18ce70d66196c6724ce790fe33964178ccd14f9338e50a8a25126e0ca202dca5d000a29240c480e906820d0c02d8a750ebe31ea670c56319bf22944d44cdd805600a43708cdb93aa33664548cb899af158c66ac9db1406269a669c32919a326a4667c9d11279331e51289a299870d444204c8b984e24ea63dc1b914ca31be2d08c74929b06e4532405b94922974663821918f629b41148a5d18f629b46618a69037229940988059147a000451a8831142622a44a68a2700b6322c03f88c1112223b46378138991706b427e8c8b14a232ec53e87cf10bd32ee51f8a370cb631141c381ab10e60bbc0494c8b998629a4637c36d071229e44428cac80b72974637836518f629b44188a171142257c50988a900b628f465d888d12560c0c1f64c7b98f6295401580250e42110c645848a998f1d245368cc3198d333642f8ccb942633265148a2699871adc6614cc78eaa29a2662cc691425330e015802919831b8465fcc3d106132f635b86e09977016c001891b050a1afc65cca05104d00160798004996f217c65aca27196722a464bca13105d243e508890e800b00140c48c9714b932c61c5836c99331ccc52a81b90b4a31d45324c978432325c53a8727035a28fc51b805d147a00ac0128a350686088c10f8c9914d9325e3988c9714d900160798004995f22a44a64cad8f662142644c30f18fb00a4013832898e7322448b4977886a12c2002c223000a31f453a48958e7e20ea002c1890432087c1118a6d14ba31ec52a8c73147a00ac0128005146a01fc461889512ee20cc22f8cab943a122c4c1c8a5130532a63d4885098f700ac0138c7b194f2854652c547113e2964651c9a30ac53286440883a993f21ec53e4c9d88ae16042888708993726c450c8a2c993331c452a871d0e421f0c3ef87e3088629f442f87e10126289c454897d0912326403f88bf111a26540dc8534993314ac2978a650b42221c32e86b2992f1c9c39d8a55192b11a43904c93942225da63dcc7118f5324635f8826991f113c2454c8d8c86115c2c04c7398e6322e4c08c899146286c4184c878f66215a642c8a91907284c4184c818fbe208263fc831187730ec49b4c7d94ba31e663c8a6c98e700ac0128c7298f720cc53a4c79837229942d08c778e8a31d6443883a98e7122c280848e98e311a43a5872098df016c02c8003000204e41418c6d91e2247e4fe891e98d724d4634ca2913bd319e27a807898cb10843704c638d6e1b7a630c87d0b7620fa624c4eb1891317e167828298bb1bcc37884f70f6e01e262dc6f30de213dc21c4c538a4a314a62cc2970f29315e117874d0e4131563eb879498a70bd40494c5190f621aa627c4ed057a01e2626c291070d312e5148912989313b44274c47850e0e0a622c3d707aa024a621c87710dd310643b8c3f8fca21aa61ec9d71877289450a4c3981f603e46184c37868a1c2c61ac9471867280c4f24c31844e08a45f0cbe1001930be0608560985b079437a4c2b87ae19b44394c2990ee21b2613c8a313b530960798346984710842af4c2184460d1260fcc11135930763d1878c983719a433380929833227c49b8326982f1f643c64c15913e268c2b04c138abe304645489a097eb00340fb8bf4981f155c2aa8020981b184403c4c0b8f1e1e5416484ed00f1302643b8850980f1e8c42a4c058fb21e3a601c1e503c5300643b884e97ff23045fec065112222d25fdc88b00192fe6264879297ef00345fac065111628844594bf3868a2fc65098bef945225025f4cbe9117d2fb63dd807897d71ee403c4be9944226525f3c87710a51ebe3d887af00f12f961e5885e97c710845b44be180fe223c51188c097bf22445eec8c100fd2f6e5028a2914252f66203878c97af15442a9802097ab08bc3904bd38a96153406f802103fe0ce25e8c20d0de5) (q (ReplayFast.packedGroup 6 0x295c39c8d998de629aa6bec049022d350e67d8b6d0e722caa67dc72b0e5a2c7a606c6131819323e290851510412f4e2dc86b29303119c38d49178a861ad2352cbd30d4a15945248a550e7633ec52e8029004a20c450d88a3122e00ac4c0848b0886323c536824f0432284c4548a271b321c92352c5650d4a350c526802b0052009c4178a15113e24dc4eb832b06520e244128a7910a21e5c3d98d7c9ab71d1c38e4d438aca2f4c5248029004a369452c8d431062284c50d88a91146289c48b824f044629b43a38d5a9a8728dc01187271a8533ee67d856499fb083419c4bd39b86369c67e8001148a28dc0118bd299fb15940008a45069e33f26e1ca4d19e615926e0c543095d36fe4118dbd85d220626ddca15105536e6116826c9b6f28b4696882a9b6b280c4c04d9d8fc21c6a352c5650d4a33f66798a4c994f1d2438e46a59b3a1c9c2b28001148a00ac01286a51066285450d889f1146268c4c08ca71a1629642d98a55191e122c536844310021d245248cfd04321c92352cd9d0e4e15943528a5919ff368c6854ca79b3a15943938ca710651a966ce87270aca000452280e9147e28dc01180df0a8e29744168a171436228445189cd130233fc09581290d4a128452a8057191e1d2453646a5835a15ec2a485f10d4a29845328dad8c621a2267fc7270aca20b450d88a313020004522802b004a0d3c5248cff19fa29b410c88010e8e29542458dab88861c926cecd9d0aca00045228dab105e284c50a88a9113e289c4d18d0b14b216bc6d68a649b671f7c38e4db1876a08641a24daf8796355a6d6cd9114fa21dc53c4c8f805600943978c8e9b5700045228a5d0b3a369e6d38a589b530b541f84da78aca3696015802719d5328e50a889f1945368e4d48da1905a229450e4d9d9b3a15940008a4501d228fc51b8023105e285444f89a31a16296406f812b1b422f4c02b4da19b3a000452280e90aca20bc50a889f1346284c4548a271a16296406f812b00a2292467f8a6d1ab736646ad4d9f858a01e26cec565000229141a78a490056009467f882f14da284c50a8a1b1152227c4518a27134626046858a591b32356c52a873b091633f42218d9b84321c8a6ccc7c30fbe29f46cbc3c110bd356e6ad8a690e6e33f46cac2190e39356e51b8023086a1c6c3798463040e15340104d438e6e29a421a86f3040e15342a580209a3b0d4c41f4ca586a620f264fc8a9135a16022b2ca750aca00045228ca5149a350c014802706aa29241868329126e24f444f88a5122a26a464f883b0b6a356a689c7d918a1327e01480250e4e34722b2ca750aca327c6894d939152289c6ab4c9f994a29340148027061a0ca449a88a9144e327c6c8c63b1b19159653a856514b9363e51489d48acb32945268029004e0c34194893d114a26a4689802b004e151c52c854f0aca17cc5304d8d878221826c5c63b1aae362664d85809b0f28644d84d85983e16026c1ca29135932960008a4506a632946a1c83d107e16d452c8d0b134e228c4ed8d7e994b327c6528d430782221c5328d57144e22a44ea8d7e9a87327c0008a4506a60f0442085b50b7629645328d0b1a86355a68ecd1d049d329652e8001148a0d4c2d48ca51081360663489d49aff1c9c3a287511adb35fc5364ca58ebe29243938029004a32943a28751049e29b46b68a689aff32f45344d7d8dc629a26bdc20d1af31d54378400181e600026bbc7bb1aeb0e944284beb874e0e945f54d73889e1c22679c029004e0c346794d71841a1d54682c7a10de114162818504800300046828a74994f329c52e4cff844633fa4e3c9c7119301fc44e88c8800303cc0004d6793be28a44be4d598c621752489c913049d351e0dc811699e3351c2b34715934628944e5400194ba00ac01380251ab200042d0859b14ca296438a83b303720f0408b8cf114f91c562d08a650b3635c452c40019ab2297400080e90056009c012854714b2359c1d98d7314fa1c5453281b9022e33c6471889f1346159c2f98cf114c135ce074800114ba35641e08d668e2b28fc51b865b0b2a20ec437886b18a61c540cd84989acf151c52c8d3314aa35c4532883b0e4e342c0158027004a26844d188a9113e26e4471897f022e122c24781ad088614ac2ca86b50c5e194c2f88d669ae300ac01380250372045c47188e5113e22844d1895f0ace0fbc2f8838910a629e26b7c7cf10b935b66aa8cbc9ad71ed403c4919914e24626b4ccc913a9359e2ea8a609acb335c6324cbd805600a465e4d63886a1bba6b0c7b510452fb63dc8bec800303cc0004d5f8d6e1c226aec6b70e1d356e6858a589ab3220453c4d578c7621826aacd371229354e29288209aa319ac3f9886a9a9f11a438d4d4d90ba352e66489c899db21b4676886e9a930bc40494d47934a1a3c6a2c8a11399350e6088a269a8334f44ae4d3f8c7e1a34282c50510b934f651289369a771cbc4184d398ebe20f269bca2513ad34d64e888e68003000452e4d338eba20ea698c4350de534be4a08a2912b534b64508a1691d728844754ca58e8a1d7c536822314910006000802b004e009408b8ca511c534ae430851110bd34a61f78d278be234961c488529a4718d4690c07f0276230468fca2311d93476111874514d9346e4178ccb10c134662c0850f10b9345e4548a2710c1000607980009a2b) (ReplayFast.packedGroup 6 0x2b144188a1d114a239c50b88a112be2b942f88e4d0dba1e5c733c885109d39360f481f3150228fc04a841b0aba0034445888d116601940da8e4c9cab1ae456c857d03ca19ec2e18e550ac2030419c8e4f15f1395635c8a81147e02542ff8af900ca22cc446888b1c9e395c19a841b073e0034568831d104d393e08f8e4f0675394e3868ac9113a2bd439b81f5159a275c4d18af10d722b74729859d1caa2b643cb86db10622be450988a90abe17c442a839f15a232e618a8cb89ccb221442b4e53913a1c3456e835d1ca5398e111870e9ca7394c57c4e558b4e167456a8e0315b1394e3868ac903ea2b344d181e51ca62b142d3859d15aa2b642108e569ca71c34564889d15ea1cdc0fa8acd13460794729859715ca0cd41c4839f15a206e44198a1711420ed44af83ee99eb0f0467a4e5383ea2b340f28ad9066a0e2472a8e529cc31ae43cc84230db9394e39b8e5315ca167c56a84210ac5394e0dc8833142e287445088a512be239c726c3f30492045a44ec70d159207d45668a0713ae268c0f2889d1ca6393272fc5f10abd393672b8ad90b622b5439c8e4c9cbb1d1472dc881107939664a08a2911c1393657886b90dba1e5c7264e578ac6395606083389ca72bc435c8837107237dc36e873915aa16c47298ad89bef02940518df69ca72bc435c86cb0146158c060833b1c862b446e2c39f1b8922763868ac903d207cc50389a315e21ae45408a3f012a227456a85b10b6e16f456c8ae5158a108c20d8e510ac217fc03288b3111a222c0068319104d39465408a3f012a03140668bf6913b392c56e86db0e1a2b240fa8acd03d2281c4f581e515e21ae43658a81147e02940518421083e105456c85ad0b6a2b9456280491ca220dc41c88211b8a1f0c07981b9022a23844548941135a394c18c877b0b0600342848631113a226a729c349068e088c1e08aed19022bf2728c6cb15e21ae403580691c9a1f0419a8e4f873e390c5684e4d867215dc57c8e499102213a721c315104d1c360f280a3013e1c345768e4315ea1d341358271043220dc1a88acd061a3922725c5a50b362b542108ad89c931b2c05280a31c5a208457e87c30782391e1a289451c8b2284516885e9c871c3457681e50146027c04180690e9209ac10c822f05361b2c3a48e2d15fa02940518083010201ac034882f142622a44a08a2707c20f041a2885f062a1f0c568881d10421f04424837e9c831f0c38d4e3f87820d2a71ec58508fe044a71dc1b50196044271cc00d121a38de511888e9c6b029404f874f08d212aa719c1b717ff2ffc03f4e3188861612717c0f30b09227625d889d131938b605280a300d601a43ef8c810f822072713c2af05520fca70cc30d068d1c364d181e51c32389c3864e298f061df426b84ba9c4f2bc4714883715ea20ac50988a9144e389c715c7c51b2d38a635c80a3013e099c1388219106a2bd44158a131152277c38587c51c4f2bf470ec87715f11c364d18af11c321c343cb8af91c3a2142712cc8513bd387650386b9104e0c34566839f062a2b4270cc1e50146027c39387290e561b641388af515aa0d442d885bd159a2b645628e15819e158a386c9d715e21ae436e8af10d7207942088e1915aa108456c870d15ea028c04f88311426285c45488a113be273470a826704321c2c38787c30f8a113c23d8afd15ba165c2ce8ae5158a21ac31781b90d19385657886b903ca104470c8ad508422b643868af51062287445288e7142622a44ef8941082a1b2c05280a300d601a470e87c30f8a1f243e3881f15fa1f0470a870f089e2b742ce8ac510da0ecc7104e2387160fba710ca81147e02541a2834b039e0c640778be09c2b1f1c0f28e210f8a385457e4e21810602041d983d91c422b341cf88530aee0cea710ca81147e025418f830d06b60d1c2ce8c3915b93876384870b089e11fc2268add0b2e16745728ac51c3a387e0dc81149c3b2a0451f809501d603bc6184e1b818630c2386c0a50146027c2cd85b50ebe2b74562882104d609c422787c304320d443868acd13ca0c3407988a3128e0d2270cc6f9014a028c04f808501062a143b0882104d612ac3e1821908861c344ef88a9142620c457a85a50476007c23b4e17861e0e2c1924e158f8630a2640c0a5014621dc6404e138e9209aa708c7f7103d383e3a7871a9c1b22cc0324e0b814a028c39388229c1318bc3584e078d720294051879710461f7c393870915d9381606785609c071cd421086dc9c03335c36e4dff8b02158c6fec443082212aa5fdc88d17f537ee22785809bf337cc50e4df78f2e208a6fac0a31b8937ce66f85609be3228450b882e9bdf033c1934ded89562b526f5c4211bd31b7466a855e9bcf01fc3e988c7138a27fa6f2c40f1bae178c4274de384f60a042ea85d1026604dc25c84b517ed378664586de930b28844c243ad880e13a421f43ab875a01cc1d54ddf90a621443108bec9bbb1adc35c8bbf0fae2f126b0c5411ac1376e27984ef0ddd37663f182330e39375e62484ca9b3b11bc6ce4dd589f201e430e87c09ba713d421c4dd1803e11b438d87210fc608d26e7cba70b422e326e6cdcd16d216845b24dcd8b4a16dc5c54dcb89ea10fa6e4c7e31041371e05080a515ba2b942d086b29b8b01a403580a50f82208a6e1cb750e722eea6d3c7b315d1369639380310066))) (q (q (ReplayFast.packedGroup 6 0x3a4e6c189349bff11f42d88ad915fa16dc572863b1bfe02940518af9110220843e1885c9bff029404f8a27145a22a445089a1136237fa6fecdfd0b0111f623e8ad49ad317c434245779ad21b7a23ecaf10e1a15dc56c847d1c0f16b457285b5158a1c3457886b91c0e2bf431d8e110dbe3a3e4ea8e8991523a22708c0a5014602140418797023e20d43a28e109c0f16b45728e8f0e1a2bc405280a310f620f43a28aed089e3a4445489d518c61e5c40f8af90f863004703860d13ca2b84451863113661602748c44f10f62bc435c89ad13be1604384862f0f8621aa747c6cb0e1a2bc435c80a5014620dc41c8df710421b7c3e189d51152277c5138e4f15fa38b473c447d95e21c342bb8ad90b5a2b942da8ac50d721b2c393872b15da38b457e863b023e3a2445489d50dc611f4746c58113622284745ca2d1b213a264d68d6581e6160a2bbc6b90842158c4d388a313b61b8c6328727023f359457c40e78e1a2bc435c80c101ce2b1457c857715b2047c2de8ad50842158c4d388a313b61b8c63287271acb22046fb411f95e21c340738ac50aee2b6406086b915ea047c57285b915aa1cd42108d64823f2bd4578870d01ce2b142bb8ad90d72047c56e85a715aa39b639a8cbf18c9047e33d8af515e21c340738ac50aee15f408f85be99d728a449a411f88f22bc438680e7158a15dc56c80c115f2047c36580a50146027c542806914863a2439387370e5239b45648aed04de077410a80d70042118c255841119d53a2656c86b9150228fc04a882b14262854454889f135a289c4d189d70ac2158c36f8e610be217fc20d87970f3601944598c01111a2bf44b9863b10ba16043e587c508b515de0608af90d7216d406f85b30aee2bd45668ad50e6a20c450a889f126e275c36f879706563a1e1c4885481cf039c57c4e8586a220f273ccd7315d937b63948bdb904e2f6c4184dc58e4e1d1473c8aec99cf029404f87270e7237b2073c10b01ce339c0338a431b8a214a741c60710a539f64178e35942622a45138d8c99cf2214673888115e9339e71a8ce713ad38d64148e7d02161c3457886b90dbe1b8c39b87290e6a10445648aed15aa38d42b685c29cfb039c085806b00ce1e5c57c8e7d1102221442a85770c4a153c2e14e7f8776340a73ec0e70f2e214457c40e781820e240738af51cfa1e5c57c8e7f06660cbc1cf8e6d15a220c45098a15142e22a444f88a1144e268c4af8e8115fa30042f885770ac22b62740c0a501460eec42f83ef0f8606e440f888515c939fe0738af5071203043868e7e9cfb039c57a838901821c3473e8e7f959a016c1954e7d95e21ae4199832f1cda39ee65f86de9cdb028c04f87270e6e09c456440e78216019c52180e715ba166c73640e78216019c5218af901ce1e5c7248dc58aee39b2073c0c10e1a2bc435c80e71b8a2b92739ca3312c70fbc453c8a712c5039e57c810b11021c3457886b901ce289c454893513aa39cc36f87271079039e3868af10d72039c39386df13aa22a44ef875d15aa39ec3a28aec9cf71c9c227870f0ebe39a61118ac881cf019c5218e6915aa16c4073832f107939a63868af10d7239a436f89db114624ec739883c9cf3113c73ac7c50e1139ce1c480c1065e0cac5664e698d960294051872b15da208471687c315fa393e31d885c9b8b16dc2d68ad515b2108466b86e28e1b2bc40f2870d113e238c7278af51b8a39a456481f5159a39cc19a839f15f139ce35c81e51cd22b240fa8acd15a239cc0608e75158a16d42de8ad915aa10842b18e77934232e64548cb89ceb2b2473980c11cea2b740798e769ceb16842d285a915ca2b5456281b91af939ce0f283389b8b393c57a870d113e25fc4a18af1107239cc566835106a62b245628dc515a20ed418a8347068a03cc10c82430482088c56e8aed0b4a392c56a848b08861c826e2ce4f15ea2bc4386889f128639cc5668353158a0d445648839106e238c0f28e7515ba03cc73b80c11b8a0cea73bc113022201240dc8ad50b6e2b926e2c6cb0146371273acaf10e1a227c4a18e4f15ea39cc5668353158a0d445648839106e238c0f286cb014616842d28ae515aa06e402481170182371419d4e739072079435c80a3013e07d4564835504d62b1410c830d069203cc56e859b1c962b640678c11904e158c6088a049cd3028c04f875f04e1393e673870c91cf1ca4415489d8f8a1c2a386caf1140e1c34564889d11ce0d740fa8acd0d722be40f28e4e9caf0d1411f83ec9c9b037c19d48e78e1a2b240fa8acd03ca0cd47268e53113a2bd43868ac915f21cdc0f281f5159a395c5628831143a22944738a171142257c7348ae50b562b540248339018203cc0894e7181e639be1da83469cd30e7c568838903720ed41f74e5781be0ce272ac869103d393644e8af51ca61c34564873703ea2b340f481f3140e275c4d181e515e2019c5218ad91cc239545728e691cae0ce419a842101820e2456a85610b722b1407180a71062285c50e88a1114a257c4738e4c9cd32bc44d18a070e1a2b240f981e903ea2b3444e89d715ea1cdc56c86b903ca019c5218af91c9e2b147358e69067639b605d80e29cd739842af856108363942734caf103ca268c4eb870d159207cc0f481f5159a227457a87371ca61ae45038ad91cc2395457c839f15a2209c18e83891c9e) (ReplayFast.packedGroup 6 0x3af643587c3014a028c3ef88a115da113c2c089b31406279438487270e563af277bc6311ac93bd63d98c089d3f02940518e9e9de726b451489c91d6d3bc63e1881e9ddf352c3444eed9d920d1a642cc8512813bae393872f19022bb2774c9ad0e5e3212773c30d19ee0d1a4e7c9d1139d3a8e2f885710a8e3a8c56e8ac50c623a62772c4a915a93b8e050809f06a616d476d4ee1837235947708688823f047c57c4ee19b06272276fc76115913b76393883091431f7c3ec8aed0d7e2bc208fc8a1023e0214040860d0c2e19c2625c827049e312c5024e638d6e398a76dc0df025d3b6635f87089daf0c341924ed3876621b2759c94113be0d1438583b30f8621b26c7c35d067122a61ac80df06b922862a3811e8ca707d463145dd9b1e250208fc06b00ce177408f865b0cc6189208fceb30bba2b64317806b00ce2bf43298ae50c4a177c08f88a1014602943d1881f0fae2bb43e1889f0be23b4c4548a271dab0f044314ed38e4e27244ea8a1310562bd43ae875f0ea22b545648ae908421adc34486e1037207d45628acd116716a468e48a1913e1e8c400878c913f1e8c05280a31da21f0c411888115ea223665a885c823f2bc457e85f1150228fc04a811f10ba21843e182df0f961f145768e5315ea20bc50a8a17113e22844d189d7139a1a240c2807f117e22344598ed10e4e1cf43a38ae915aa1ae4730842118ca380c2b382b102b60192768c0a501462084423881c9ca70294051888111231d14410411f814a028c5138a2b1152227c4ea8a13105e2bd4440811f15d21d44448411f8ece0294051808501061ae408f87270eba1d1456a87f708423b3c40f411f8d721d9c2be811f1076394c72586e29d9f1e5c36e4ecd814a027c234874b0b4a12ba75bc1b90d11388606783288d271adc348c2230e15194e57e85dd15b218bc2f886910d26194c5708eb715ea20fc41d8c7915da388456687511d9a1d7c5644ecd95da2ba435b872703ea1d7456a8c6513aa22a4502830d104d3b2e3858cdd99ba281a764ca2d128b28644a24e219a3a0d445628ac91c421d445744e2184460f0439386b70eba2b5421080490abe26844d18a29113e25044dc89df122a1744385870f049e142c3e884491c413b1e5168ec59432278a761c1f5064a322c6324ec19462337c2af4ebf8f461fda75ec89115d13aee0678eb99bf220c275bcafd0c5e39f275acd1515a13ace2ee806b00ce18b4329862a9d631ecc3784eaf8886327a756c9b513a22522755c345140e28944a14ea9935e28945034dc58e4e3712753c44f08423a962c08c1f0abd11f643a87270e5a20f45648e1106aa0d4423e8ac5019e2b32750cd6515893a7e393882110461f7c3d98aed0e522ba274cc1b9105e1a246a2cd45142d39563038af89be737cc49e4e0b889e36166c285609bcb033c72a4cb38b0619e665989ac8bbb2b742f8808501022a1403580670bba18ac33c86251d3221e43488ea11bca3a7c7054e6b9b06284a705cad91c160294050809f150a290c7358ac5024e030405d8e9d0ac2008468e834f134610342048af51592227c2548a1515aa3a6e39d88309cd718bc735838115a23a266b288a5936a03cc1da8315114a25241a34e6b8c5e020c03483b31aca26d4452894901e60d1c708831505360e145684e0b8c5e028404f812d158a382c72ace890ac1382e06080cf066e2b326f2c5dd00d6019c31286910c560204042867910f23a645708ad915ba18bc2f8884d1caa3a6c5628de5107e359457a89ad1152284c70588309bcb21b43e180851bca35944d688a9134239ac7028acc9cd726bc44f89bb150228fc04a808300d20e7c1968ad105321e4c5788de3135e227c50389eb135a22a44ea89a10abe104437a8ae90d72209c3be831b0daa1e6c7354ea18102019c05f814e9d372b64050809f01022a1474d8e9d1d4136866d089b49d372b74050809f01022a1475080a1013e030474d4e55814a028c72a4e9b8ac20cbc4d0812d115203a474d4ea38142027c0408a851d43049c74fc0bd02113a760338a4301760392744ce8913413a6e4d685829d273a4c1934e99803e006c2ee806b00ce189432d85589d2f020c0408e95873e0f62708c0a501461f64703c7a3103d37fe57886b90e1a371408f86df13aa22a44ef88a30d960294051809f00d6290c43d8e2d10422bb43e187090886113c56a85b10956102421f48a39b8a1c3457886b915fa37fc57285b70b5a2b5456c842118ca27544ed88a9114626b45028a27134e209c2af85f1014a028c050888710421ac43e1862f10ca0cfc2c14dff95fa2bc46e2870d0d721b2c05280a30c76047c36f89d51152289c6ff88210f86393a6ffc0a5014601ac034888110ba1f043e1881c9bef0e241924dc58e1a2bc435c8df715fa1d747088ad50dbe275445489df1b8937de3868af10d7237dc3ae8ad518ca381c56c4df793aa22a43ae874515aa3a44576447d88fa1d746ff8df710ea2be26fbcdff1d2a11f42d88ad90e1a2bc435c86cb014a028c04f8df70dbe27544ed88a91146277c4d38563082212ac2218e2d10422bb43e187089d2b11f42de8ac50e1a1b2c3938dff1d2a18bc43d8e2d107a21bc57683b30e5a2b241a88acd01e60c341948d09068d3a563938dff08fa16f4562870d0d9621ec716883d15da1cb45648351159a03cc18683290b06)) (q (ReplayFast.packedGroup 6 0x22d4467888f00ca034c00681f1072a0c44192488b823e3ca213acf350b8a183456c889f15ea2ba45408095147e17c439486b704ea239c4608a1b1426106c5018a291d7d09d644f8af515d21ca46d08f3508861714306889f0afa181c2f88af515ca3bf42df85c315d21adc3948ad9014a028c04f88e71182285450d84110846289450184ab13ae268c4f2856104ea2bf443b8e110ec21c3456486df0f2e207c3e1869084eb2bd457488e7142e28644e68a15144a23fc22a8457021618ec2c186850d1202a40d981b708f21adc5408095147e1d842998ac9132a265c5108a23111622fc45a88cf001a01fc03280d3043a07bc188827503b53cde187832499ab157c66a86e09dfb2ba456c86b70e522a0404a8a3f11ce230450d8a130822106c5018a2911463afe4f289ad193a1c3c61c85849d2330d41a24c1390ea21aa44fc5c515f2183456c889f15da3cd4740888115d23a447088c1308fb11f46ff4e918b8a2be43068ad91d022ba44408f350c0e2b9444f8aed0be22bf475f863b0eba3a9c56a4c138b8a2be43068ad91d022ba479a889f15da17c465087270eba2b542108c131d213b961868c2499eb21ec41d4a279452289c6c848a3814a027c221844f1dc9227e451811f15f2227c43a8ce6913f228c57c8cf515ca3cd43a28afd0c76227a716c7d70e3533d64518745014a028c3eb8cf49b8b28644d24cf5910e2082673c7e910d5228e3a288a319422be2451c8a315f1276650c89d8981f28a467a48a39e6a17145218a8500d618346e28e811c5a2ba457e88a30aaa303c21f8efd19ce315c5644efd8b8a181c5728f350c763b443e184431df9371639f8dc515d13cd62e28f338a9e2b72472ca1911c93cc63e18d969e5f1afc3e28690929725944a54f2d8f863c1e1e08cb69dbf088c76f46a18e521cbc5748ad50b323c1a2e2c11f014a0284033806b0b8a1a843128ebb0c553cae2a38adc9e5321dc6774f27889e3c962c087091e4730cc4d94429814a027c5428085095e12c421484769e4336dc4304ea39b6e21726e3c0a501461f0c3e2881f0f462bc2675ca2d1b191a863508af515f2185c57285c51d462b82350caf90d422ba42e2811f1e3e371c57e886f107621ac39387df11421d7c3fc8aed159221441c48e97159a07d41868223064a33ac7594dc795f2185c5728ae10c6a216478f86a115d217147908c7915da1adc42e8a2d1432278c6e38ebf814a028c04180851da23afc4114dc78e4e1d7c6e34f21814a028c3e1881f1ca61e8c57687c515e13c7e4408af89e3b3b1c42e4f1b943226c42c04f19824e2b1278bc22f0e391a863508af89e2b2b241118049049d3c1e393872f1e0d3c4e3e1885e9e231cfc38e4f0792ee2b52350c5c515c2047c05280a10d423a0457a8f071da23aec43b872715ca2bf4787c6351e1b38d44194f078d423c1a4bbc0a5013e25da734c4430b01371e734870a8d431f0c2e28ae1023e0294050806700d61ecc35087d90fae2bf45768e8115ea3aec5728dc70c493be63a98d629d7722143594e818f66029405188810ea2208a6e3c63510ba28b450c8a1710561c9c39786ef086a2b52350c7b30f862b8405280a30d421cf43ef882315fa22044428af515ca18d444646a195e2020c0428aed0fee1afc3d980a5014621dc411875115ea1d5456487270f8620cc50d8a0313ca1a422e2c11f01060204033806b0be23be433d86a10b8a2b746e385970b3e168c57a8ad90c562b545628da315d23a04775886f0f66302475d8e9515993c2e10687430de53c264d48ccf999e0c9a740cafd014a028c3d9882310a21c9c1c488311d76285c5668a19073e257c5168e8115a13c1e3d980a50146207a6d1c73513bf1084460cda30abd171677c86a115c2047c033806b0be2171457a85ad0b7616dc56c862b158a2b544608ae90842157c4d08a29135a277c7838afd0c8a3592783c86b0f861f7c576844f08fa357a77ecd8910b93ad60798d6507823ab41a348c18b8a2bd403580671df216b431585bb158a2b645708083010217c44608afd0c8a379456683e101e635941e089af136a28944e889bb129217541a38131062a3ad2460cef90d4201ac03385c515ea16b4315811f10de0ecc2dd8ac515b217c44608ad11dfa2b34656c39f19593c1600d801f0ab13bf607980cf061a15841a38bef1341230608f886f010602041af83d88b8b2b8477c86a1023e019c03585f111821914321864715fa3bf42e2862a9e070e244284f018d721b7a77fc3430e2117162e2886a9cf30d1c61c83448b8b17142dc8ad51dd620c450d8a0313ca39e2461c8c300fd17163e18ad9105215f454080a5013e025451f8ac50b8a20bc50a8a1b1d3e1f7c4508a2514062bb44d18a0713ca15842af88270e121c2c062841107ee110c0ea800d0956224c3b08a111592230c110807e9dfb3bfc77c4e798f861f7c4508e789d7b03cc476c44f0b09230677c8ae1150202542f88ebd15fa20bc50a8a171426289450c8a29134626ec5038a2d135a17442ea885d10c216042c182df0a1e063c1fe80af00fe230451188ed130e3bf456c8eff8c2e2be277ec5610abe055c26a8139097a0d9c3ba88269df71cf43774ebd9df21a8408f882f1df63bf42dc8ebd15a93bf65098a29135a3a8277dca13145226b477c806700d618ac2d78ea09df3019c03585690c49) (ReplayFast.packedGroup 6 0x26a64d4882713a228324edca3510f622d44eb89db140a333e3f383d510d928161868f3b1349276e51a887b116a275c67d856b13b616a42d0885318121d7c2f884f90a8a3aa45024a358cd63102502c30d1e7624dc049817f0cda21ac3e18a051e7228d4210872b0abe2d6458889a9019e0e2c6674a05861a2d3c5b18ad7153629645bf8b07071628144134f39926e0c346f48421146b2d34582838b019e28d479c4f3b926e2ac454c8a9d0e56392a754c3070fce20824edccfb0b3621ec45a856b18121e8c3cb88530be2276c3ef8f290e8a163438d49db861a350c4ed4cfb90f622d42b58c090f661e8c3cb88530be231e441d87270ebe1fe4436854707660c3467d89db926e3a5c75481f50dbe276c50189a707163bf65a78c23169933ee5ab838b061e3bf245ac5a51a6515ae2a7856b109a05ec45a887b13ae3c543f287e7061a1f643ef83891e8a01dc03782c51e8e00645588ab50d7e33ec5568751127e20ec2ba8dd299f733ec79d4f47812619b4437819b034a12642a386249e772a6479d8a8c9e8b15ac0bd831f07513d0e0fa842119a924fe3a886f68ad721ec4eb8f15061a15f460087b30ff220ec2d485a10ad522d643d89d71e2a1f94186831f0afa1d7c41e883b06aa16942d08c1b1e8221343d9856b8a9e20a42b587d90fbe0e2445a893f17662c3c5da80cf0d7e209c51aca35064d24fe3ef8389084224fc5ce8ba9162217cc0678f090abd3d06427882302f63cfe16083a898371ff460d4f1593ae21ec435886d0cb619ac3368f15107616941ec82e71e7b206c41087b90a893c5643d89d710da21ac335866d0cb61c9c3a287510eba1d7c6aa8f149e773b0c2a38a9c9e2b0ecc1c483d905ce207c3cb87a30a8e0c3477ecea917662ed459482230d7e3aae75588269d5324dc74b8ed116fe3b0c5b64e97926e2c7c5908e4b884237f641386dd184e282a6aac80b18371514278884e93af21ec2be806700d23cd47408e111802214c574838918362b444eb886d075215f479a8e9710a5275e3cb8af10d7221ec3ef87f915da20f441d85a90b4a392c3868ac515aa1cac37189d713b62894501891512763cdc56683511e29306e43d857d1e6a214c1c48c010f2e3a045748e1115e21ae41cf8acd18361fe441d859b0b52392c3868ad9158a1b8c067830d13ba00141934c1b9d022ba405280a310f6394c4108aed0e4e1d7c564830d1da126960498c450cda21ba49fc87718021fe441d87ff0f2e1f7c3ec8937071222d439584211d861b744ea89db1452280c49d8327064a033c0f28a89148e2bfc02a826b04323aca45acc010f720e243f387e50fb2295c6e68a99160a2fb4067816d064e306c49f8b6712ca17cc4d585608ad722d43ef89a50ad637f460087f91d5220ec2cd8b8f0fbe1f943f388b50ad626946fe8c011d521fe441d859b14be2fb41d18b51061e2a84049817f0b622d942da8b090fb2297454f8adb0f2e24dc1c487c31aa93b460fa8ed10ca53aa62a38b929c372ae40494dfd8fbe1f6449b83890fce1f943e18b7717062a7452d8ad7153629645bf8093180205fc3cb87f917da20ec1d185a90b4a2d3c5838b63061e35567218a058e56282c5028a031452276c4f289350dba1c243858327082a113470d456b8fbe1f644d289370fce1f943e1856b17022a7452d8ad7153629645bf8093180205fc3cb87b917da054c1d1816d169e0c3c60d8f3b16f1306e60d8cdd8bde103c266456b8fbe1f6449b85490ad524de35b86b9177915ae3e187df0fb21f946008a170fce15ac2bd854b0a9a24dc5df8a6f173a16d42d68bed16222ea41d1863116b2390c7548d649807355412749379e7a16c42d68c0314ae299c49b8a62980716b42d885b505921e5c5f683a3053a300c5a98dfd061e113c395882719ba1c22601cc031e72113c3958f250c623bf45aa4c039416281c5018a2513b627944d78f3f0e161c2410c844f153200846018c629e7f1cac5828ef716d13cf63cb8ab914ee2bcc55b8a75178a2e840498bed02fe054c1d18b5d061e3cee4138a0b140e280c51289ef135e1dec3be8c8d096a09ec79d456b8f861f643f28c010ff21e5c45a87e7082200cc5f68153074615ac41d8ab915e62adc53a8bc517422d74049830f02fe209c5058a0313b627bc371877b0efa07dc25b84b51e7709fc5ff48bf944222fa79ccb4d1dfb0c3c4134ed199160c9275fc407099937f65d085b116cd2fae3848d810db9285e017817717d9269645a87d90fbe2edc5358bb3176a2df435f8c010ff22fb441d83a30b3616c42d68b57171a2dac5d3830f089e26944d8c8271d5216024d2c6310a922e6a4d1ca6b17d62d0249bc44f0e5618c479248b590ee21ec5e5488f9802214c447854714be2fac59d488f9672296c5f5488b95f209d644f8af515d23cd42e2811f014a027c2f886070c1a2b9456c827515da222c393873515aa3ca47688afd0f8618ec42e8a2d143226944d88dfd0abd222e44f8af50b8a181c5768f350c1a2b642be80a5013e17c4460888b082210842e18ad50e8e12c2445caed1e6a17143068ad9113e181c5728af50be220ac4608a15142e284c20884230842106c5128a191452268c49b89cd135a1584447863b11162bf2447cad502162bb454080a5013e025451f85810b061a143448443015214040ad84ab08b61d3c4ba8ac91446)))) (q (q (q (ReplayFast.packedGroup 6 0x12a29ac09d0a6914ce04e8532809f009402740d3804e034a49fc0a5127d384643b8e109ba700cc6e94dcb8066372a23bc04508ed11c6022847088eb011423a4473808a11ca21ec0330879015e01f80568a8b02942a240e3805e038a072c02f01c90c2e051830a838702840e14053807e014a0e3c0a1038d015601f805498bf0a8462f4c53808a314a082c0410209041e02081068473010c11c4235808608d2084c041021110e60198438842f00c410b41c58142071211bc043046d08ee021823a887f00cc21f443b806610ea220c033088108560188214842700c410942118062084275fc4e91d7d0eb601983ac935b1d64420494181e620bc5098a29128226b47d0c34b1c63086471887229f3f07fc104829a9f3b06e41f74f9b82f618b4648c0770761281e5128a0719213e66293851910413e5e40d851b104527be50189ee9f2b01440974f93943e20ba49cca19127127ae51289ea9f2310cc37b4f8f8f561e3427486ee9f1b1e943d380789f170a3c1bf48bf917e01fa7c4c2bd05353e1e32d886e9db3113c76c4f8585be0b741a24f8387a63e0632088609eab3d5437b48bb80ca271445d4f7f8c8a16027bec81b09e620827bdc30d01e60d2475685869c6f38dc0064f7985a60b441a24f77852a0dfa7bac99712df288c4b748438ec616f44214f7380a204927b8c1e106fd3dbe14d837e9edb01442de812c9ed703cc5834f69993635927b3c5bd10813d9615c837e9ec71c8410c83489ec3089c361870a9ebf1f1442e4be98a662fa403f4f5d8c6a3a8a7adc29706fd3d663b188409eaf0e247aac1e506493d4e47081149ea305240d54f4f8a5612a27a6c75910793d2e3d2878c9e9328b442e4f4788661bba7a2c38706fe05b46054d6b8f6e35aa79ec8551012214a78ac07f117e24aa4b9ca2112e53b2e18a83cb06dd0f762f8860d0d1218c459e43db87ba02341ed4eb387a6193c4304e458e22278e72289e29d5711c428b852510393a5e177829a9bd7188430f80789aab186c30e807899f717cc31a8e9899db18e434685010b01316e03a807707513116394882d198a1c3a4f2c339066a05dc07149d798b600cc379493f89e615122b5c6b71bd5126643d89d70ad61264043808914762a44447893f1d2a214c60487bb17da05e43d98a3b002e084c19d493f9e2a1264558856b152221ec4478a8d044622d454c873310da1f0c3ec8ab50d7e1c2c4f28a03128e24fc3fc8c09073e2a5461bc315146b0ed41a2493f90f621bc2c4883a911f1d7c7424499946a275c43d8ced146a21ec45a89d709321f9c173886b0cb63cf43af849905ce1f9c43d89d710d6196c51a88b51e7a355440f87a30f2e1c9c31782cd188a0ecc2a7856b1e2a223c49b893f14de2d0c5b68bed074e214c6ef85f11bd62dfa49fc87b13ae22d451a8f150ad6153c1d98c4509320b343f382e710d618bc32d8f3d111e355440f87a30e4e24fc5298b3517da0e9c4298ddf0be233ec5a7493f90f6275c45a8a351e2a15ac2a783b3188a126416687e705ce21ac317865b1e7a223c6aa881f062a30dc3d187970a8e24fa61bc2231e2a126417387e710f6275c435865b146a22d479e8d55103e1e8c49b83b31d55306e4a18bd7944a281c413491388f61a12447c7270ea235545358b9b14d22aac5738bb316ae2ca440f8bed062a088c3d189a302a60d145da88531286251c35f85f1144a280c4a789bb13ca17546f185d10e1604d41b6850b096a0e345ff449993ae28d462283b30ad63c5443d88b5012619b40cd81a510d6344c24c87c31836154423985950b52223c76589130e4e1d445d98bb516ae2ca418a82230d7e30da489cf1510f615ac7658239146a275c049866d1a2622d441e83571d2e1ecc3dd8a6b17662dac5da8b57161e2ca414e8bd7062a088c02486bf0e66078c75981e51452244a765c75f107a0d445278b4117ae1ecc73bc2010de1223e51a89d701260694336887b116a3c542a3819b0932344c622854f0ad624dc447875f107a0d4459b8b35167a2cfc59c84210be639dc2af488f946a275c049866d1a263c5449b81a510f622d42a884730b2a16a443587c30a8e066c24c8c450766350c4478b4f16fe2c8418a89a5844630da447c57d13ae21ec45a8f150ad6153c51a80930cda21ac689888f134a350c11c893718361f0c7a287f9181205ec312807100ee2f5c14e81e303ca33542108b6d169a2c7c721c2231d96390a7a2cd4310f620f41ab8cfb1d2f302441183a5061533ee49b8797109a1ee431281790676079466a86df0842275465c8b4c911f350c49b887b1802214c44787970ff220f41ab83a717da295c52989db862a392a4d2c87b0be23004429888f0ff220f41ab83a717da299c2f98a62927f350c74b456b8a9e0c7c78a887b116a276c4d28cfb002e006451d8aad0ea21ecc41e883b109e30242cd85a102f6374c2b583a10c4a24fc278821104be208a67dca3513ae21ec6768f1513b6269451a887b116a275c6228cfb0ad6166c2d48853181217c43d98bb3176a2d5c5be8b0f0d7e0c3c79dc0cf1352158278aca3513ae21ec3ef8f2918f21d14436866d0b1a1c8c6a4c0431a91276e51a89d710f61e8c3ec8c0910da3c541ba8c450f2200646eb49a58a8e24dc51a887b116a275c4ed8797109e30242f8856b199e0c344d28a99153a3ce62108a058abe) (ReplayFast.packedGroup 6 0x2eec5c68b9b0be63fbc663896517ae157c2b085d107f6032426a8ff10b023f747fac5071fe7109c4b6897317f61b0c22d4ff1924a28c45524fdd8b0211ec7d8c6851f62272246dc8db11853f661878faf1fb23f745938b33158e292454585f31fde331c5eb855f0da63f5a7f7ca2b15493fb65528feb97ae28aa7eecfaf10523f747de894d17613f9e5718a65154e0c3c6638d3d17ae1aec35e8fe69fd31e5c4274fe7861e0ca479b80d101920e241c8889310a622dc2f88fd29f7b17cc7f189af139616042c186850aca0274280803d03ea3f9c35d86bd1fbe26844d58953000a17542e88f37026604dc2698fbc9fbf1af435d86b7007a157c2b0842101923f7a7f3c30f1fcb209c0028a289fc734f45144fe1807a141c7efc45b001a25ea7eec94d172d3f6e54f8adb14ba3f5a7eccfaf174a25345924fd7861e331c69e8bd706523cdc35d86bd01a203241c88bfb1c1a3f562fe8fd38846157a7e8c4bd1f9f224c4c44cff861e1cdc0fa882f19fe230450a8a13143a108c20d8cc71a7a2f5c6c189cf0ac20c9435e85810d0a03440648391007a02745fb4fcd97ae1adc5c74fbb90de3eea7e5cb3f1f932cf43188b3a9f8f2dec5bc863116ed3f1635b86b91f8218c47e1cba90fd22eaa7e0cb910fd22e3a7ddcfaf1f7e3eec5978bb716ba25345a34fbb9f7e3ebc7e08b55169e2a4c5678b1d16ae2cd45a98b510e6e17cc4158f5d142a284c50e8cc712ca360c66489cf0ac217542e8858310c21a1406880c91f753f067df8faf1f693efe7d78bcd17762ec453e8abf15f62ccc5b08fa7170e2e945a581f5105617cc1878a151182331c69e896517ae108c20d8561064a175435e80ab02ae3ef61c88bf6929b0eec514894d10c13eee0c4813909fe0b7c7dccd1f17b93ede2f98a15143a331c4b28bd7139e15842ea85d10d761af434280ab09fe2f827dac82f1f67284c7d8ccc9154928a61c58a289f5f3ebc7d88b990c8a2e2a7d8c6350c762e227d7cbb1172e18c45d24fad862a0d127d5c5190a4612ba7a2c2971e893ea60d1814e9f4f2eec39b8b329da335ac03c8e63886e1bd2724c2ef05e6078a560c2330e492af614b8f8d0f1d2ae67c6878c956b1d4c3774ab18e8e1c6a44ec6bf11392ab64e889b515531ae436e4aa587962182550c3cb06d92a765dd8b331cc62f0a339c08d0ced19be339808f0cdd2a6640088090f192a560d3810880af027c02b4a9181e62c2a546c2b70f1d298e00d8a62951301d40a64a85808a010c3924a838d6e2f5a53dc6f51423077c5084a6381b228ee19c8337058a084a51bc74b108128a61878a2583ea0c92511c757108128863c682bd0f2928660dc83f294230ae41084a0f83e6318a506c72d1da1282e44f8e488043297c0104a0994b62822501ca7b140527f653389fc93e729dc4f949d394fe274a4e8ca7313a1271652b89c4937f293c4df49bb948e26ea4dcca6f137126d653589b4933b292c4ce499b94a6266a4c9ca631325024e52180929323290c4c8498f9482263a01fc02d007d00d651c803492b3008c4ac4057805a015a029c02d00a501560168054809b025c026404b812e012a027c097009d013601b804c809700dc025404f806e013a049ca3b0125006600c8092802f005c0494015802a024a010caa10041282654e802094072af401049fd955200824f9cab90041274e560802093a32ad401049c5953200824dfca91004126ee544802093732ac401049b5955a00824ceca8d0041266e54a802093272a940104991950a00824c7ca83004102260448020810f021c0104045808a0082021c043004100fe01f8020806b00d40104959946e0082045c08b00410106020802080cb2564032400d92b2003246ac95911a901fe4e2807e9133271444c498b938a267246fc9c511bd22e64fe88b8913727f444d489793fa225a4c3c9fd133525e64fe898a92d727f44bc493193fa24c2458c9fd1161224e5088892920f284448348db9422236a468ca1111a122be50888ae92d3288c4f949679446261a48eca23123924165118904919f288c467491b9442246a485ca211215235e51088d69203286448048f3943223ca201ca25080522f651288bc92cb28944dd494f944a253a4a9ca2913710ad64b282b4816b259405a492992ca254a474c96511d123d64e888f489cb274427248cb93a2232a0b3c9d102cd249e4e889be924b27444da45139406144a463ca03118d076e50181da904f283c4134923941a209a480ca09104d23fe50588268d93274c36445139322144a47ac9930a2513964c784e48807259c20148f392d2100a465c96b08050b8649482e0856b249c15a48c7924a0ad2462c9230569076e48081da917b23fc0ed419591ea06520b3c8f302cd02d646580b480ff231c03f48b9918a01fa032c8bd00c922de45b8064913722e4032400d9136003244cc8990019225e44b800c9127224c0064ec38e723b0a5f5c6b717d515ae395856a9ba300646e84c39807230e2618c03b18613e964178bac9d5701147554c458d6e31124d1c7b31345210e1aa88429edb0d547b646538e5a194a7d1c8771d3d03f601c80fc8607026c18141bb813206ea06ac02701a907e601481f883f700a40fd422b807608aa22cc03d08b1117e01e845e88bb00f422e445b807a116a213c02b084d10960158424809b0094026404b804a)) (q (ReplayFast.packedGroup 6 0x1ae435e86bb0d6e28b451589d91b0e25942c085830baa174401e8565026e3f3c7ee4fdb861e3f942f88efd1fb127fe1878fe513fe3f664a68bce9f971d1441e4fbb89c638324ffcfe30d7a1aec41489af139616042c1803d0aca063c7df8fbb0d0a140451483b7126a2f744a98e37015e17523e9c9ff0fa53f1e3a5883a9f7f027404c868c9f7717c477ec6b9129a2f24570c7a3109d09f65d88b27129a2cfa0edcfbb07663efc0ed8b55169e29445498b1d16ae2cd45a98b5116be17cc318827d16ba1cdc41788c1142a284c210841b198e360c2b080d1019225b64b285d52006174213ecc1304fa25b44c3c30d17ad25b6609827d16a62d545a88631169e17cc4d789cb0b02160c3428689061a14045a78b5316aa17cc66c89231342249c77e855f0baa11e42118ffd11e2261c299427d8d6e1ae45ac87e916b5076e0ed8fc71f8a2b847e5827d19fe2e6213ec27d0c622e4c5918a5d15b62a7c4b64fc5974e2e343188b9a95c33f2c18783b315c22e545918b891716304c0fa85f31f8a3f6c66c89431342401a570c30f15c218c45928ff917452b861878baf164e3f64609436395c2006400a80171325076e0ed836316fa2edc5348aab174e2d045c68b9b1f870c3c2f9882f142a284c50e8cc717ae360c7e0c9cf0b023ef67f9868486c70d8c59c8b83061e20bc50a8bd71f8221aa1b1c36317262c8c52e8adb153e2cec4b68b8a86c709f41b18b1b168e2cf439b882b142a284c50e8cc71b06273c2c08ff70b050d8e1b18cff94c22a8c56f8b25174225b60fa882f1fae28521b1c30f06c62cbc4b6898599b2325a4b6c363201221aa1b1c5f319fe3ef213ecbad167e0c3c4178a1517ae3f0c43541db86c62df45dc8a6916522aac5d38b41171a2e6c2f9830f03b6331c4b28bd70ac2157c2e884010192135413e85811b06272434284ff20150036213800d12e109f62f9855f09aa15840648401155629a4283900a83b70c3c2f98ae7155629a44d789cb0b02160c34286890a02060c8068cd9124623fc4d089270ac2157c2e880c907ee11ec26c842712da261445f8bfb097a087c0f3827d03b540362f986850a022aac53483ff1fe626844a985d50ba204dc269900ba0161b0c35f8fd0a0173ca45d94ff387fe14042b0855f019211ec26c8ff286c70d8c5908b39170a0c3c6098fe51f831adc35c8b7f0fd22e021b1c3b306c62e545918b8916762e2c60981f5061e17cc7ed8943200e268466c86b70d723f02803c5610abe033c2108b0916ca16f441d874b18422e3a1b1c363164a2cf45d1830f1ff3304c7798fe49fcf24d45144ef38d6e1ae45ce87e9173d0d8e1d98fe70be6401c58d8a4d151e2b2c5a48c130f8640341b18cc712ca2f5c2b0855f0baa174418d831d0842108c20d813317f63fe446685811de6034a1b1cacb151e29342f989af139627842c085830d0a1a242808183201626844d38cdf12a617542e88133026e0ff4269892306360d8c1b48e3711262f744c488b7097a0bec0f98ffaa01b1adc35c8b430fd22d12805ca8f149a15842af80a9021a056c210841b1602034c59b85bd119a20ec4b98bfb0e4e3d8422d50078be620a41878fbd1662304c8048bd7124626c44a189cb19be1a142809006a0131adc35c8b2b0fd22cb2803ca8b14922b1c2b0855f019e108420d8aff163e16f441d874b1cf22caa7f3cbaf164e2cfc609830f1fb33f947e1c6b70d723f0a7dfcfaf1fce3f647df8861145a28ac5188dc51b0e34b44e78fa51fea401c80485810b063fdc4178b829fef259468585f30ac217442af86850d12056c05483fd09aa108404e8ff6a01320bc5c95007905e2eda7fbc03d1ff23fdc58d8fff861e2f5a7fac82f17413f9e7d78b55169e2d845288a9316ae2cd45a98b510be621847ff8a2d198e25946c38efd0abe15842ea85d108f2106c06880c920053f667d78fd9170e2df4590894d16713f667d78fd9171a2e5c5918b3b171621840fa8fdb14553f667ec8ba517363f7e592894d16793f667ec8a6915562e9c5a08bbb0be60c3c4308a2d145628c46e28d87120225944e7855f0ac216041ff85d10d0a135423d80c91fe93f667ec8b4b16362cfc5268a8f159621842f98a2d145628c46e28d8712ca273c2af85610b02160c2e886890842108c20d815b01523fe27ecc8291fb221845d88fbd16653f661878a2d145637146c3890112ca342c2c08fd90be617442838fde9fb32ebc59381f51fcd3eee7dd886f1f5e3f645aa8b4f16c229445498acf16ae2cd45a98b510be63ffc66389651dfa157c2b085d50ba211e420d80d10192400c4928d8314622724430885d0d12061428582df200b3ee409c50038b02160c7fb818917ae04e41889001912623ba7ffcb4f16aa2d4c2f98acf152626bc4e58a2b0b02160c342868910c22174280818305be232445c899f11e23ff42ea89bd1b8a3bf42af8479084614ca7fec183015e055409c4ffb8f36231a7eccfaf1fb22d2c59c8b1b167e2d045268a8f15962cf459d85f31fde331c4b2855f0baa17442108423083604d409981371ff216044928a3110c221741e683670a162f745eb86bd1c6d3fe669b85071fee2f5c18d88931fc2262445b872d097a1e6c5074ff78d6e1af47f04fd99f5e3f645c38b7d129a2c827eec5071fc212f439c841f09ae1b927ecc30f1f5e3f645348aab174e) (ReplayFast.packedGroup 6 0x415639c8c64a0a717cc6115051996a39fa827cb25164217cc31a8a8b14920c3c2be83bb071621845168a2b14662514480894f12ca229c1b7836d0ba23e7409b813503b2100471b88d901fa0d1a826c7371f65412e7d6822318f22d0a80ed01d105941263708bdd09c22ff2823c79d00ca27e2822ca2d146624e44a288a707760e2c1f68f37047e3eb2821c285123e234a820c59b107540fe5758aaf17fd40f639d8b6aa0771d145e150398f8a2f9281bc6c517ad40d6110821d17c140ce35f8bdaa06314ac342502f836e1a22816c52b103d40ae0f28e16a0531f1475150278a8e032a7d9cfb3105940962fa90238a621a12810c38b0f663cdc0f286f0a03b092c1f6501b8de61bbc16382109fdf1ecc40c4fc39bb615127e0c82d177d3ef61c883dd83e20c920edc7a903b637ac42741db8f7e214416282bb0dea1e3c3c9842f0a42375a065cfaf03b61b2c06583dd170a2e8c5d78b49157629e45ca8bcf0be60c3c5528899945a28c46e28d871f8224021eec6cb1f5e22641ee8bcd176229f455f8b97170e2e947e18b4a87bb22647d78fef11323ebc1ee8fb5168d0f767d7889907ba3ef47d98fa49f7b0c3c3658aa5145a28c46e28d871a5a24044e78581105e00f45c18a751f793abe4178eaf14253ef62f98fbca0331ea43c6884f12e321446248ff091333ebc44c8ba516961d4480c8bc9170e2ec42f9830f15f62afc53e83b50716231c6e289390abe406c79b48c792a226f46f1836c91333ebc44c8b771646297456d8a9f17122cec5c5830f0be61d4480c8b91154a28b45158a2f1b8a24044b285610abe1b143638de30ba20344064841117f612d43b786f31c1a07941c88301118d22663658faf0ea2406444c8b4516722cfc59e85f3154a28b45158a311b8a361c4b289cf0ac2157c2c085830ba21754342868901520fdc25a813308f6043421380d311aa25c244cc30f20323ebc80e889917563fe45d48aa5145a25146c3858108861c8410c901f87763eb280ec27d1649406e20881e50de5226618790191f5e22647fc82e1165940663d4884f10a21bbc27a8ff182f6189244ccfaf1fe21b2c44c85810886246c39082f3046a0774758489994da2a9444c8d88a02708d400f81dd13ad226601e830f16fe17cc44c8aa4a023033c2f98560913328b45188dc51202273c7de40cb83b63ebc44c80cb172a2f3c3a88aa5145a361c6b2883b0b6a2c5a806cd571f3a13964538a3285c32a941e582232025032e7d7900d17622ccc5cb8ba516960c3c57e8a7f0ea2032c5e182e117921afc4d8844f16ea16c441d42e18f521bc44278851058a37aa065c30f0ea20e2c57d8abf14fa20ec2da85b116322dd40dc804920222f2480c88e51272361c48081151afa3cdc2c086c50d8e03c407680cb03ca07c4221844b1c6e2fec37986f11c1a246c3908bdd08221e5c2fa84b50a621f0c10c83b705fe09fc27282e0a03306e41c5895f139a3e7450c86890d1a0edc1dc83010bee17d480bc52f17fd40463d486ef0aea213a806cfaf201a2c6c59f8b3d20222cea809cec91f5940461dd8d57145a28c45198d87139e229c2c085832022404a80ac2231f59404e5658a8f149a20ec2da85b116022cdc0dc80f108961a241f883ef0bee17d415582ff17fd404639f87571686113c59b500f8d7e3c9a806cfaf07760e2c4308a2d12723cdc805c1e50f661d443785009945a28ac5198939129e229c801c32706de3e741f781550156060409d80d51ffb23444774ffb87960d1a7fcc6bf0f8a2f5c515885c9b271494238491b8e7e1c6a44cc1db1f5e22645e58fb5179d226644c8b4b167e2d1c6c98b3a91331b2c7d7830f12362f3453e8abf16662e5c4178a15142634f45eb8d830b02160c1ff838b1c2e0c9c0f281e7015222647588ff917921b243d4844f0dea10d45ba4ff98d7e1cf45e14fef9f6a2e4a48dcfaf12363ed4597491b9f5e27fc5528a2d1a5a3e9448d8ff49fdb1ecc377491b945a34b44178a33114e3fbc4a78d3d061e156c53a8ab707760e2c7ce832706de0db479b83ed026604dc0e681f105fe0354466891b17f61b141424fd98e7a1c6a4ffc30f1fd90f767da8ba083b73ebc0ed8b2916822eec13ec30f154a28b45198939128a229c1dd838b1cae3cda0edc66f06be076c7d7827d1fb23ebc1ee89fe9fcb1b7c5ee879917f90f767d78fe516962c6c59f8a4d151e2b2c5a38b3d0e6e0f744158f5d142a284c4b28bd71b06332418d831d0b02160c430850f031e0f341b388c30bb60ff44494ff7879a2ffa7f2cfe51f5e3fdc5e68b3300b628a27fbc94d165e364e41783bb1b26284a7f2cfaf17623f7e4a68b2684fb3ebc13e89ff972e2c8c4a68b3a84fb09f47ef8ba484fb27fc13e4fd996923f645984fe383e60e34180827b1ff53f765148b3293ff27fc5a58b4907ba0eec6ab8fdb945a0c5448043dd95962a3c5668a4d149e1aec35e86b9168a0eec6ab8a2b146225944e78ae10be20f746f585d10d0a17540db829f09a63f3e09b8bf693ff0c3c4ff8b331fda2a2c524830f0ab61aec35e83bb0716355c5168a2b146624e44a788a706de3e74099813717f6233477ec0d5064d27fe187882903ea27fc7ed8efd179e355c5168fcf12013bf61878fe503ea20a435c8efd0c42227c7e7886114fe2f246f58a290f5e24d442889530576174425987929f9f))) (q (q (ReplayFast.packedGroup 6 0x29ba840c35f0f860c3c428884f0712316c3098f37075224d416082bb210e420440d881f0e8a1d742a285150f2224dc66c508fa0de422483f8a2d1549423621086e4a11341140fa8aa50c76422c844406780ce01a444f83a910a5422e3d99080a1130d7c428884f0c260ea431d8851058207d43e19087210131b609d8c6d0509421e3a8881aa103153c5c64fb99f7242045f250858d722e42841c75710754206516907f9272385a7dccbe520de41fc31f8641077628b449c839303ea17248408a33114e0e2c1f780991f721ecc5555081945a24e41c98a2b129e07c40f381f5061e17241af8851109e0e2444f8613064e0dbc1b683a9019204ec03788f11a3e247c51988a7145a3b140f283ef07da026417f823f04962f74142889d15562abc39f8c5ca0ff41bc822885ca0fb16f47e3507b8f6629aa83cc6c5120141be83790778c7641d62a78b229a83033c7ce8d41064d41ce146878ea0df0eec43083919466229c515894f145a24e41c583bb15162b1c2e48f3720e20e44837507187162a860d983ee87230e4418782a3154141be5168939072628cc4538a2b129e0c3c1dd838b1f720fb41b7832700fa41b6055813b11e224c4181502f8bfe40ba1c9c30f072641ae06883269f7328cc4538a2b129e28b449c830f07760e2c1b7836d064e0fb4055813b059e3ee2834c019002a010a833c77d09ae1e0a832c7ad0de9412629890278092123a80cc73d0de140260fa86b70ca61f448244fe58d721f347f25003905e285450f8d3d129e229c3bac30f07760e2c3ba4ff783ea1cdc63f8f369fa707d4372436786ce032a7dbc54717293d5e51988a71456253c5168939061e0eec1c5900286cf0d9c2a48b8686cf15241b3863b0a9e2dda690c2d91a411dd6193836f07da3e741f780ab02aa0bfc06a88d111850d9e18785c907760e2c804886083a31ebc42840cba04e032c5a58b3916362cfc5268a8f15962d2459e81d1168e3d5c5a0882f16722cfc59e85f30c6a28545098965199217542e8886110ba0d9c3e18bd720321dd45a24f578be618d439b882b142a284c4b28cc90baa218409a83cd06ce3eda0e8cb39167e2cf42f981d116823d5c59f8e7f16793d5e5168dc50abe10443a88fec83a318d45478a4d03a23d5c5524fd188422cda7abc31d063617cc5168a2b146237144b289cf0abe1744342841b0846108427f8bfb132a14ca0e8c635151e293455285f3145a28ac5188dc5120225944e7855f0d761af435c85d50ba21a14211813709fe3f42065d02703a22ebc0658bad00b62dec5cc8bb11fa63fdc7ab90639bf220ba7abcb990c9619245bd8b271a1a2e9c0648f56a0bb1b043618be0a0b7192c324903720b53d5e5718a65154e0c3c4178a151426331c5eb8cc90abe10441fd905b17561ea46548f570de9416e3638e3720b62f727fbcb7b17322c9c7e98fbd15c629945538bb1061e417419383931fed41765bd8b99164e3f4c7de8ae314ca2a9c5d880d11fef20bc50a8a13198e2594664855f0baa1744430885d026a13542858ff69fa72c9c7de8ae314ca2a9c5d885f10bf217ec5fe882f14263f4c66486490c962b845ee8bab20b70f34827c7cd10bd3f4e5718aa71762284c664886110ba2b841e783cd17561f2c5ee4d0d95c62994553830f03ea1cdc4168a15198e34f45eb8fbd06521aec35e80d101922fec7068c878bf23f4a065d02703a22dec5cc8b27175e2ec418780cb190e34345d3905f161a033c8278935127a336466f85630ac210442f88ae117561afc5d4873f1fd9413e1878329064e07941c48ca91756413c2b089a119b21afc5d4873f1d61413e18783270726192c32485f90b962b8c5328aa7061e0ca419381f107122ff46548bdd17560f3413f87cd06e6217c7efc92914653436593830f145224d449e8cd919be1adc35c8ba917562b842f88e05161a33fe2d48c78990f2ebc593830f1fbe2e9c67f8b0d019e2a945168dc5127215842f88c8699ff16a441d873f05c22ea2643c3270712321a0e8d0270196074453e8abf15f62ccc5e78b87174a17cc67f8bcd105e28546638d3d0abe34345dd8e17082207947ebc7b30de934360fa8fd699ff2e1c2f98b33061e33fc5dd905f16320bec0f28d0d0b4a1d442a889d699ff0c3c0fa82fb163216a441d8a29126a336435b903a83a30c3c81380cb209e416c7da86350c8218fc5bc8a6115462b7c5d18cff173620bc50a8a13198e34f4664905d17ba230c5eb8fbd20c2157c2b083fb0192224c0e88e16a0c317fc2fe8bfc9f7b0c3c7de4cff905233fa82dd05b170a2e8c5e58635154a18d42f98a2d1b8a381458b85a9129a34345dc505b861e15f48228aa50c6a190431f8b7914c22a8c56f8ba120b62e6c82e8bdd118622fc4b78c9320be2c2c067906105f638140f889a1134e26ac66c8db5000a0c9c1c98e0d1a1a16945b38049083a14c424784890e660ffc22f5061819e0c3c33f85ff0bfa38341c881f1065624d449e8cd919be34d42b18d7d07f6109a82fc5a91a1941761e6885f0f861f3480c8b9ea0b718d456f8aa314c218fc320830f17ca0eec514838b126a2fbc6578cd9068e3e141b786bb0d7a2f740578e36a0b3342451450578842334e6e2855e85f7033c6698e04856b100451589651466378c36384b5096e1dbc71b8bfb1c1a2f741c881f105f60ad2811c5fd2045) (ReplayFast.packedGroup 6 0xc3c4178a1317de0eec364803900760d32364c82f142a34f436450eb83ce0ca2874c7a90de9439e80190e5877642461879090a1c709cc3c7500395ae2a6c8018b82a1c3027404c8af30d1e35166a2882ea1bf20bc61d8392a1bb0f3c1e68bdca1b714bc225848c9ff70c547fd50d986da0dc418e813aa1af1c9c39b873b1682358c59b50d589ce1512869c41d091d434656680150032005c4df4f1b945a113c78d50cf82ea04ba866c50b08022f82865c189015e04ea864c1930c722f72863c6b70e5a1b82862cd1f0275430e49c8950a183016c19350bf802e267285ec01713e542ee4a7836ea17320bc55b50b78152160a85ac7c5177d42ce297868ca163166c2da8b088003009c0128001022542be21a86f6a15b24f469a8112a153079c5fb50a7815e160a825c8f10275411602d8fbca05b1ddc142501d819215826c4cc3311fd34a635b8ec29a33193468c4d278a1e16024b1c64d1b1235ba282c63f0a09032e45f901d17b9019e06580671696258c2a48b3892c72d2459f8b1b208a2d1c1dd90a91682429c4308a2d146228cc4a289cf114e258c59d904b160206e4694868892c7349c8538861145a276451988a71462273c51589eb1b8a0d7c85687c312c607a40f98acd149e42bc428884f0be2303434282c1205942be4ec8acb151e2b345268a4f0f2e1e8c5f68b4502a61ae473086dd1202383420d8f40a15b361c2c08dc513b22b2c5478a4d06be258c0f481f3215a214442783890be20fbc1f686850abe06cc0db82ff0a02108c5ff50ad93b22b2c5478acd149a293c3cb87a317da2d140a986b91cc21dec70686dd12020fe47a0c31d17f5258e7a0884f0f2e1e8c4b150ab8d722d127a0cacd149e17c4309868518462fb42958b3710a21d747a0504b8b52412a776c0e91dd9429606681169a4f1ce43968b37168622d463c8b3b0b7a18ec6ab8b01145a28c451981b9128a273c45386891a4e4292854c35f159a293c8518b3f214e218451889cf0f661d447a08d69909e14ac6b450a78c764282852c3ed048e3eb2851c85310a21efc606504596922cfc58d835f0776411439b882b142633246ab90a18a9e2cea063c8bf17ba4184831855f0846106c70680c71c6d422e3a38d4ea08b2b345278b3f168220bc5098cc910be355c3e1908b10a2213c62d8c0d05760b0440d881f0ea61cf42a28b430a2a1f143c88b44a03b38341c88e36a0171af435d8e3692c73c045a243678c76160a033c0cb00ce2ebc1b3854916f50d9e5d88b2715c62994553838b06ce258c5148f3720162e9a803c7c51755258e1c583bb061e24d449e8d3d195e332466f895d06de0db442f886107de0fb40c682d90a22055418088bf11ee38340dd80cf0ac2137c2b14367964e2ec41c583bb175a0d9c70b8963145a28cc69688a72039258e5938bb1175a0eec1c58ff7174e2b8c553885f10c21ecc288838b105e401c50f818712c50d9e0028a1f1f49019e18780cb06ce019c5e79045162e0eec848509fa0c2381284ec91b08da275a84dc8bf17ba230c4498e0d20c20e4284bc1e10531417e449818911de04ea822cb310b92425c5e583bb213628a45dc905f172a41146ab509b926a33246ab90998a9e2e5284bcaf71576424e4178a151a7a0eec364c6c91c2d019e1b38067019540ee457821d009a093a033c067061e0ed481d8b1921230e2c6a0503b876a2ccc8498bcd15f62afc53e855b0b920e2c81d8b9721223cdc0f2909714522eea84bc751210615544eb50838b7a420a848c38b061e24d449e8d3d17de32bc66f895d068e0d141b7907107de0fb407c821b02aa0c04848813aa0770c3c82f85a910762eec514893517de0d14111903aa12b33644ea86dea1272bec55f8a7d061e17244178a15143e331c69e894f114e0e4c7de838b1c2e0c9c0f380c921220ed4838813b06dd424647788f11126226c2fe8390a11f025c04d8252a1130b5416e824ca10320bc50a8cc721011b264178a131992218431f864110be285469e8393129e331c0f38029061e42244a78cc703e2079c0fa8029061e17f483088bb17ba2f5c3e687d105b21b241fd836d0646158a803c5c9200d422620b90890abe0fec5eb5089912e224c47888c30276421e16c8372a10322fc4618bdd1c1a41841c884171125401e4178a151a7a0e4c4a7830f10a2213c1c485f106de0db469084178192418a1c8c4170abd019e18783bb071635042e4806707223ee442f90070c7618fc32090871e6e001450f9080a10f17240338391200e190431f863b07763ee442f830f0716350472b9081905e41fe1878ab715e641fc49a8bef195e0d1c46d80af06dd41fe1878393064e032483f4e579426287c5f788a71cad41fe55b8af311b641fc4a148db868e3e1446d80fca0ff253c1b78d2106d941be2af84110de9401e2e48fb91549141628286849f7328b449c8fbd07260c3c63e8a33114e28ac4a78d2d07760e2c83883ed06de0db479b832705fe092c0e680c9105604ec55b88ef11e2224c48f907905090e4618785c9158e2a2c59783bb07160e44417885f10c22854320863f1a7a253c1c9832706de0db40648d2099ff3a045744067a0de3ee4844830f06be019c847863b10b6420483f908b12be33fc42983891e6e24d449e8bef19be153c1f7867f200d33fe8458797061e184c1c58f9d141a2fb452f8a4719fe)) (q (ReplayFast.packedGroup 6 0x1cdc0fa8e7aa37f00bc01681bf034a04928cad193232a07128dec0e9035a04928ddc1b923730fbc6f8cdf112bd467e3f3919ea36f1c6c8dac7210fc608d2778c6b704463eb44a189471a6e2f7c6da8c330dba0944247870b0f2e0be42958ef0a3671aec35e8bfaa25710848958328a36316a48d7c355107d46b635d86bd17ed20d635888350d5946ae41d919d8ea2467453551a9889e248c4928e2e9d27033c7498d649a6716dc69951a798f229ba8d2c12f025606640e2507b8372381438a8688a08741ec82151a38f52410a8d0c75d1389467e3f28092a33b004c008800f0e8a1d7c3ae89b9133a34a452b519b8846106c5fb4a73a01e29ca8ccc0f3068e465e4a489251ac91a660e381c30d3246560cd886ea32321d441f802f005a003c63091910b522a540929193833a07128c8cc1310de0bd41ec81a5033604923d6c1f71e011eae3d687ab00f1463e11186c1069203e4449518d80ea01cc3e0518b87120cea8c4c5851e473c8c3874d679ace12321f3c22301e6113c39980491c5e26cc4db8bdf11d2252c128811507ce0d2a8c3c75d09614616206851708ed460e22a845717c146061d283a700f1319e428884f074a0e9c6334d9f90a2213c378817b1b3d45fe4d089ab17de23a41a383e5022145f61da917b98360d1a8bcc58517ae26ba8bbc0cf22eb3c242b15173880a11da8b8c30307e545be0b78384a2db0d1c60ccc19128545ae1da8b60a2d30e0415d8386a2cf0b5c0e982829f130e041c282ed1f11459610686f0a2c70d1c8a883bf117d458636f915f904a0c928aecae5002e00544fe515b8d7a0c444804bf583de2fd28acc6bd06222f5a8abc03d17fa454a8aacbef19b20d1c1a286c101d603bc6184df39be60c9a8a9c50d03262f728a8c34705b60d228a7c4470b0945360618313064d452e02884ac8dd31ba437584faa2931cdc4165147802e006402051458c9235ba8a1c7d70e39450601780330af544fe21b8efaa27b027404b848f15a544ee324885ca27319145c65137910a214a860c0cf218130ee61d8326850b07341518284a26325445169130a15b009c012856518fa42b45225135822a44ce47489b6a2630db43b6885e938f44c45ee4651938e1942898d00b19b144be35c8ec2a25b102c28e8470a25733442b1512983ea093a893c0a1014a3cd435840038f7a000a847d08f03ea2b9a890c41d090d047e08f9120a24b00bc0198a5b0c2e15ea08fc0a1014a047c35a51238d723362890c0a1014a1aca88fc03d0072161288ec8ab0099446e032899ea233176c2e88137026617e45fb51178a561ad288ac4e510c1444e3a2884095432a845ee510b84323eb272bcd871b8a160c086856080cf395c0338b491102442a888c5f11d0d443e18e836ea21b06e41f85003862a0d1c46d80a9015e400c831510b9cae2d1c59f8b4b105e284c66483bb10c2355c31a91099676153c59e51078d860874385510587763e72881c7411ac5395e03e8067179e220403e8b33179a0c3c1c5882f142a34f470b83b51cad44062238580a1fb06dc0b18688a1ef02a407e427d85a6094203ec06700fa09f44408baea1eb439c0dd4a238b7a288a821c6f10dea1d5c21c50219b0625f2096c12b025a05c40e2427d84fa019c03e8881166109f603e8067110209f431a863b21322e8a7dcc5a9108128de2de8a369eaf254c4e447758f421bba1a6c8d101a901f61a68a2d127234b403e8baf164e2eb441687270e6e40845d346c98dea0ad6508879280fb01f4033834d196a2e0c5798ab714ea2f2c5978a2b12ca28b449c830f07261dd43648ba10be62f5c2e885d5096604dc09a82b5129a2f145db87a90f261e3450888010de11dd61a6807d196a2e0c59785c91f7101f61a6855b00fa18d47ab407d869a43d487b8b2f17962e8487e9101177e2bcc55b855b1466229c515894f145a3b1449c830f1f7a0eec1c590710eea0dbc1b683ed1e6e0c9c03e8133026e079c125823f01aa22748215101965e28b449c838b129a3cdc5db81e51d631cf475850ef8bee43ba87fcbc50d722eda87eca33114e43ee1dd90f987163e7287bccb5069943d62e4855b1eae0d361a68aa521e71524878c5471f5d43be09985d49b5708646d550ed8092122a873c8b911f9437e259878ca127424c41750dd929e2572843c223177d41163988d0d844620b41b0cbf11f590d361a68baf175a2a945bd8b2715c62994553830f21ce2e64324864b1a1a2e9c86f9045105e0d8450a85f90b96253c5fe90dd17ba421c42f505b8e82353a1b0cae314ca2a9c187882f082e28546638d3d12ca2f5c2af905b08222eac3d486f503ca284479b87930f1e12cc3e185d906c2217a873cb7b15c62a9c2e490df105e285469e894f0776217c695838b1a41438635e86bb09c62fda690c30f064e0dbc1b680c9031a34821a6c34d0d922a92849ca1d139e3efa364c63515462b7c5928b7921262e821a6c6c9069a2a9283ac7a910a90d3631d834d20e9400e1b9836f054a0b648308bdc869b18fc32090e70c7e1904801867f0b920d3404d8af3105e0f2c50f88a707e10d3631d863f0c820d3283fc38b06dd1b26552830f0c8218fc31d86c9158e2a2c5978b21105e0f2c5f28417142a284c6638bef1c0a236a364c63f0c82439c31f86412006438431d863f0c8217241a6c34d07962f941c5907e869b) (ReplayFast.packedGroup 6 0x280c5fe8879247948d652b803300621c9c39a8d98a42721fc43550d39062285450d8d3d1b6a0c9c19280c9148228e401192131c6e079c0f5804b21a5484e52080230826111c2af84870916136c909804a9f5328e4011834303963ea2123c2f9043200b40188727048e09ac52550e784ce291c91885b914ae489c52d80130022003c4f9867b061a290451c83c1105e28545098a1f198e2fbc6c188a7068e478407d9235247648dc1f783ed03763de48735237905e284c6c1923b001e00440098a1517de331c1e08a1f114e4784186834701f6280c5208a3900460e241ca923717ba2ff491ec41d0abe17c4429523b8c9a48e62258580a46f20bc5098cc917de473e1e0830d239d48d600780110026221450150d397fa478c8695231a44e004c008800f13e615f41338a47061a00bc0168559246229fc1e0882f1426287c5f788a7068e03a409381ad07de0e249168a02a4630c7c037806d00260044007865724620ecc1da886f10e6266c43c83b107020dfc0a4922ea463004c008800f246221e45015233835a049a918c267148e0c34017802d00260044007882f1426287c5f788a7068e03a409381ad07de0e247418a029c470ed4711522f85de024c3f7829aa45b2214741522b8afa0c340098011001e03a4084819f068e06941da92298702266a870ca411472008c2af86e521c21b828e1c0130022003c39a89c5006600b43b091c2a44f099c52380130022003c2ad91fd14051b3e367882ca44b00bc016800f025604bc911c1990211479e3a6884084cf003c009801104ce280a7d4d14f1c6d338620d889284cf003c009801119c227cc1338a671f5217c48f38389226d479e1868a411472004c0088023001e430450491410a8e16ac52f882f14ae03cc50a8a131a7a2fbc6c1914d064a0d1c8a883490b0a453c6b281cb1c6e454a7d4c00f0022004c67089f31f52487c52d4fa9802600440078fa922af15244c9512587620e027d4d157078229fc007801300220ed44cd83b304ce299c085831f224a17241338a67001e0c7c037806d0cbe19847d4809307020e1c1d882ef10f221b28abc26714ce0c348f3922314fe455c32d919914bd488e0098011001e338473e89f2a3cf004c008800f0c5e455c53f86450a8e00828abc26714ce004c008800f02160c7c892ca030ab601bc0368617224a21e4429886b07521a6443786b107aa0f5c28dc51b0125099e0098011001e33844f9831f02160d6c186802d006206e44178a13143a287c5f78d831a6a229c8ab834507e2086417c8267133a091408b80cf23ce28228abc00f0022004c5018ce113e60ecc1e08a7f22ae3a64910c62f1885487e4178a15198e38128abc00f0022004c67089f3105e284c6c191e714b6455c2f980212437153c4c951e78026004400785491326151c77b8a5e99c3004c008800f19c2280a859c6392165338600780130022479c010921b19c2299c2a38a5b061a01b40388d410712220490ec8530a9e189290dc06d0026004400783b3076a0f044cd8a7f10ea21b443786630cd619b490ccfa901260bbc1c351e799c2299c186806f00da004c008800f0afa03cc8ab8a090a92264c3188eb50b0629fc4db887512960d1c1d983b510de21b44cd85271f5219c41c3808d22ff1f6414d515781e606e41868a410046033c08888e311c2331c69e8bef1b063814193834722a2160c2c285fd0bfe38f61ca915699c30c340098011001e338452f80f322ee220c8fb80cf22fe3a4c78483271c7a18bc2f8893d138a34d42db8111035a1aba8bfcce114be45dc8fb80cf01e60c3490b917f23cd45de0098011001e280a71ec0cf22ee0c9c49a893d1b0634d471e4f09819e3c2470252178026004400783891406220c4294fe99fd21b72670c5a10a8e296c90b85f1019e042c186831f002600440078a03110620fc41d885306ae0e243ac8763064e29ac52b893d0842338290bc00f0022004c50185a102160c3418f80130022003c44191f7107e20ec06783570e4e1d643b1874d14d6295c4dc84210d6e159c4d389ab184e001436e83270f2e3c0a314c06d00e245042a486289ef7113c7bd512b83ea44aa90ac7e305d61c72909c1f117f948463e588bea41f1cf437943d387a60d1c0c88860a41b02ac09c520b87a603bc1a35209905e481e7358584a40b00cc01892038eaa1bda36cc923104e2f5c66f8005142a158c19486d91061480644d8956a3ff00cc016872723863692801c3cb148228e4011882f142a284c4a78cc917de355c1e7885f1a56400a8fec00f0026004450485af2249465e3229196a19b03ac86651fb8d6e26c28fcca5307960c5431d9198912b1ae435f8a6b112a29ba8fbc0130022003c50485ad224947d61fc84baa3e7252c1a451f18e4629ba8f7cdfb137147b607d8582a3d739ac6b251e98e121c443608c38a0e300cc01887270e5236627c0c3b920e10f3e1e78f80a3cf17c42b0415d87e205741f651e590f221aa8f1c4d909b6157a8f0d1df07de057c0ad8560a3bf05948eec1610ac1476e0098011001e1ae435b89d10fd229ba8ecc65710dd475e3fa8092a3ab3de418151d383ee0e5419251d187a2473e7c2885ea39b0a543c751cb87820d12607cc0f14253f5e7eb8a6aa3931f5c84546d1998e2f5c368855ea38f20bc4f94c7f98fe0c928e2c7e10e39470e2a184b0a383))))) (q (q (q (ReplayFast.packedGroup 6 0x66c0cb8d2514fe21cc7768e231c8a266a776c48904ce291c081802d005e049c0cd806d0232464c6928a7f10de003c009801112be34b45018875238d3916037801122fe0e1a703c0130022003c1f78e23071248a2692c267148e046424481030a8e296c533800f00260044016802f024e153c4c985f3035a05fc1868a3900460f0431a8d8d145a28ac5198939128a24044b288a720d60d1c1a281d70ba217547118401015e400409c44898026004400784890a8e28224d2ca1319920f0408c8a670afa099c7c1885f1a5626945098bef061a3e1450a8d3d078204645338267148228e401188db17ba03248308395064d12262448a7f078204645338267148e0c345208a3900260044011800f1a4a16a44d289f3105e284c50f8cc917de229c7c1886110be34ac33f8f8507de2f746ccc39520c1349600780110026122453f83c10232299c03681c504ce291c186802f005a049c0748347128a28b44308635243526962be8a47061a290451c80130022003c2d489f3105e105c5098cc917de3e0c42f8d2b11b525ae1c0859190ea0ec2244c00f002600445018119091219ac049806d038a21dc8cf8ccf10da294c1d9838b0b3912268bb8547023201b40e28071134a0e242c8848914ee21d490e4489872e0e541338a470a8e296c2be811914ce0c3418f802f005a004c008800f1052122441783e914262fbc1a3834501d2049c09285a706b2295c11e921b105e28744e78a1b1b6a285466385f3082e1a2431b845e891320a42be811914ce099c523830d063e2904017802d004620bc50a8a1b1426287450f8cc71a7a36d45f789cf114e0d1c1a283f101d206cc09381250b4e0d6452b823d08be001c06484170ac60ca42fe8421116e241c0fd445f948228e401180fd11b223748308bfd116225ac2989023083a0e440258e370912089c286845e934b45dc08c806d038a16741d98c4291f71434384459d8afa04645338267148e0c34520802f005a004c0088023001e23ec1a380e9024e16a42ce89f314b620bc50a8a1f1a7a229c192832707de0fb444a82a9015206cc83088d901f923ee0098011001e252c50f8499238d225608c8a6707de06cc1f6857d04ce291c186831f005e00b40098011001e03a409381250b52169c2ce835913e6295c52d823d105e105c50a8a1301fa34f45f788d9064a0d1448282a90396091c4ef81fa8d3b2ff446c46958fe6475a2c8c06f0026004400783b3076a266c1bf922f10e5046600780110026280c1338a47001e004c00888950042168c186802f005a046453f83c10b2218bc34a869d1b1a3bb40934695823229fc00780130022225401085910c5e0f041338a470b460c34017802d1b1a28b45198945114e0d1c0748127035a1a5469283ee8b232214186811914fe0f044d280e9068e250c47d800f0026004444a80210b222f5c6cc86b70d7229bc4e8871b0e4a1e8c3a4823505d61e3a6ccc03300623f5a4d2c8fb023229fc1338a4723fa003c0098011112a00842d1802f005a049c0958595037e110c4d2809308de145c23289b90d5617c452b83c104ce291c03780130022003c6cc899d061636941118e450f8a381c4e84d9980260044007835513e641c4460842114d61d547f749a5823229fc007801300220f041338a47112a00842d1830d063e00cc01882cd134a27cc1ac823d234620b439391c31b31468e5208a39142a284c5eb8cc917de217c695834507a61c0c46181d7233b243c11549a58122004c45a8c7908e523ee08c8a7f0782099c523800f0026004444a80210b4601b4017802d0f8623ec093854f0b2a26940d681bf029e149404982ef10be0e1c5198a532087229c71148fb82320c3453f83c101d20d1c4a28a2d1e25146e17a83e08233099c523800f0026004444a80210b46196c43c886b10de0bd447d89a50232040c28d86b2934b168c521802f005a049c2ca81bf18a523ee1338a47237e467a44ac267148e0c34009801100e2003c018857d244e23ec2dd922506aa26748218a7f10fa45dc8d3919d10d626948ed889514d6468c4e8519d861a099c52388fb001e15f42dd904314fe21f441d922714b600bc0168a95024e1a5490b919ca34f01b40098011001e0ecc1da886f10da266c32f86610cae4862873c29507aa0e1a4d2c5bb10fa20ec393886b0f8626948d35043802600440078a030782004c008800f04ce291c47d857d0b7648941aa899d244e0c340388031110631e44dc8223068a250c5eb86b7208629aa869c12702122a540d2886e91f7489c52d867b04ce291c18680130022003c4f992310b72295c8738a7f246a20c450a8a13143e34f45f788a720d648fc91b83bd1ef20fc40dd88f911f622bc869523f861a0efc07d8346a46f0c349138a5b0026004400789f304ce291c91885b9246a20c450a8d3d20d6284c6c18a1b1b6a295c18f8a41147200bc0169237115a2f7422585810b0a140c07480f9090e123420e8413009608f41ac81250d521a8c91e83250712214c501523d948228e401190a983e242a291bc30d244e296c0098011001e27cc1338a47246216e48738a7f246a20c450a8d3d20d6284c6c18a1b1b6a295c5208a390046434c45588af117e112c2c085850a0603e4243841d082622dc71b839503d60c92835c39720d5434e4188a15198e290400980110046003c8698389072a) (q (ReplayFast.packedGroup 6 0x1c10d91e3068a0d2409e86849c7300bc016863919da46f42c143dd872a0f726ccc45f023203542df8a5b14be004c008800f13e620bc50e89cf1426360c5f7830d149638e41de83450452366271cca4b061a117c52f811914ce004c008800f13e620bc50a8d3d01aa296c83585bf14262fbc91f8a1f114e28744e78d831dda0d1c1a280f91e2a38e41138d9994de280c6cc862f1e5136662c084431b3138e64178a131b06290451c8023210218e42c0918308a238e41154f15872a0c9477ec2a907d93bb622f811901aa16fc23c830d14be299c0098011001e27cc4178a1514b6284c5f7923f143a273c6c182431336290451c8023016a03e41a1813d0b02110c6cc89b923061b0c5eb4d9994ce00cc01680130022003c3a784ab0a561a142f98a0313263ca433486670d2a024c692c2310e4504f61d9882f143e229c50d8c33142a34f46638a41147201bc0098011001e18bc318857f2192264c458855f027a29bc43986950fea1fa40a4829b070d04f651c8023027a1b0c1fd8e36827b1c4c3e18872816b0c3422f8a5f0232299c4178a151a7a41ac5098bef247e287c4538d83198e290451c80230692160c2c28631219218e468f88c3027a324c05a88b10abe0fdc618845a91632904011867f20c20e54314ce270649161e5208023064e36642b040b5819202d206ac45f14be046453380130022003c4f9882f14262fbc91f8d8304ce291c1868a41147216cc52b8489077a161c06a800701f20d242c185850c72113c8ce88c281ab20bc50f88a7143a273c5098d83142a34f45208a3901aa432491c8bdc81ab156c5208a39119e18a48598f1501a918a60db83e51df90356467855b1482004c0088023001e18a406a8327072a2ff42a48531132618c4346462980be0e5c8b84587801e004c0088489077a117c52f811914ce27cc4178a1317de48fc50e89cf1b06099c523831f148228e4017802d047a0d6431490c917ba112c85991bd0b0d18a618f823d06b2003c009801109120ecc2ad845f14be046453389f3105e28744e78a151a7a0c3446788b10c520e5c19390fd134b18c48ab48b1801e004c00884890766117c52f89f3105e284c6c18bef061a0d241118a6f0b0618bc3ef88728c53117c52f8119105e285469e800f00260044121899b04ce291c186806d005e00b407480f9024a03540e28197064e0e241c044898232299c0098011001e27cc4178a1f114e284c5f78267148e0c3418f806d005e00b41a380e90c52122411e8359024a22560d681c50336065c7034629872e06dc8dc448988be297c186811914ce20bc5098bef068e03e41a2855b247e28744e78d83148228e400980110046003c24483950a92264c31890250b022ff445b844b088e2f7411288928913117c52f830d0232299c4178a1317de0d1c07c8345247e287c4538a1b1b6a285469e8267148228e4193862907d9090e22f8a5f0232299c1338a47061a290451c80130022003c1da838b0486282424485b50b6627cc52b882f2372285450d8a13143e06dc0d98d3d1b6a2fbc4538f37064e3eb41a383ed015208fc314c2471ef2035446688d3117e22c402590da8913003c0098011048628242ce848913e5167622f811904ce291c036802f005a003c3148875232a434a121c0130022003c5018243091229dc1c5830d10ea46aa244c31f00de01b41af83a907160ed422f8a5f04ce291c017802d105e46e450981ad17de48ac0934243863e01bc036835f07520e2c1338a47061a004c008800f048620bc53b85bd14ae12244a18cc71a7a41ac79b83270192280c8c8887506aa214c4ce85f10abe1074209923c8913099c5238243105e29dc2de8a5707160ed41af830d00da00cc0098011001e00c47d682191406464441c8355133a088c53786f314d63b0c8ed871c84870ed422f8a5f04ce291c0098011001e285450d8a13198e34f46da8bef247e3eb424485bd14ae280c1c58f3703960c3419380c920d60464533845f14be0c7c037806d06be0ea41338a47148228e400980110046003c8c8887506aa214c4ce85f11f7a090c10f824121b6032a244c38b142a34f479b845f14be0ed45098bef1f5a072c10c923f061a41ac50f88a71b060464533855b148228e401680130022008c007803113e616fc1f682f905523de411f9081149618e413585810e9e115c4dc445f8232299c1338a4700260044007854714b634942d489f3105e287c453845f14a60ed41c590031c4629fc0d6859d1405117e0098011001e046453384890a8e296c046831f00de01b444a81a10346065c0a489930be6117c1e08a7f10de21cc4d2887707612696037801122fe0dfa22fc0130022003c1338a471a4a16a44f981190912040c2a38a5b14ce105c18f802f005a04941ac823d061a20bc50a8d3d20d6287c4538a1d139e284c5f78a1b1b6a331c2d38a5702fe15f41a3845f068922561338a470912151c52d80130022003c69285a913e620bc77683d7134a29fa22fc895072a117a776c489063e01bc036838107120ec477683c114fe19b46214eed84ce291c08c84890a8e296c18680130022003c69285a913e6299c4178a151a7a0c9c0648325143e229c5098bef02fe15f452080231c0e0d1c1f681ad01fa0aa444a906111b134961338a4702321224081808d00da00bc01680130022003c09381ad2326) (ReplayFast.packedGroup 6 0x1c444391ff18f226e408c8a6b0d6e1c3c09e80d5141104f65208a3900461c3c385850f17ba2ff421186dd09c6157a08cc03300621d4437940d58026003c0088c791372151c52f844f234220ea049c0130022003c049895f1a5a471c1a2806d149e00bc0098011001e00c419c8351133a088c53780130022003c50180b5910231e2049c34500da293c01780130022003c018809314ee01c419c833b14ce0d4c1c48f9d1375024e1a3834501d201b45278a41147200bc01680130022008c007803106760e241f783ed035a091c093883313762854079810d198e253c4b280210a8e296c501839f14a6153c2b0856313262f5c1b7836d03ae0fec2e585cd05424462038c06d149e00bc0098011001e00c419c8351133a088c63b8a6e80db024c53f83c100da01c41218a33114e2252038c45f14be04645338093027a29fa036c45f14be0464533809314fe18ec1e08267148e0c345208a39005e00b401180d5016a20bc53b85b50b7a296c52b806d128625244a28cc71a7a24944e7895f145a47842c1923b20463c5443180e901f62ff40928bdd035a36a2036c30d0232099c52380d5012629fc03883c100da00bc016834701d204940d681c5032e090c51988a71c0d090e08c845f14be024c53f8d9114cd02d60498a7f0232299c22f80b514bd035622f8a5f0232299c0498a7f0026004400780d50486117c52f811914ce024c53f863b0782099c523830d0066004c008800f006216d42de83551072296c52b899d1b4a0d0c1a3834501f2088c53786f314d610840fa871d0f86218c5168a3313b2371449c88a723c20f748704343929225144928a2d1bf616044318a6f08861f0c391424388be297c08c8a67012629fc1e0830d04320d1409ec9451d1501c60498a7f0782099c523830d005e00b40098011001e04f404681a5033604940388219046a0d141aa894b1f2627ca038c13d0336099c523802d005e0694092808d0232117c52f809314fe299c03780130022003c038830b06aa03564f9882f016b289c5094071827a066c1338a47005a00bc0d28127024a05fc047811908be297c0498a7f0782299c31d830d148228e400980110046003c05a8a5701aa16d41aa883714b6267403887c310c628b45188939128a361c4e783dd20d60d1491d9023043e2ffa09ec11908be024c1338a4700da00bc016800f038a04241f0851b024e049404882e705e202d406a883700e302d40388a5681ab295c0498a7f0782117c08c80d4816b117c52f811914ce024c53f863b0782099c523830d063e00b40098011001e00c42de89f306b220bc1358a130e9e33245f78d831372218c1a287070b0101c60498a7f0782117c08c8267148e01c423c8545016a292c1aa80d5891216fa05ac31f047a0d6441c88208127117c52f811904ce291c18f802f005a004c008800f0486266c05a80d5027a2524492858706860f541eb80930212049c09285bd06aa20dc41c8a57046a467c435862f0a4637ec8f84587816a099c52385b50b390d0e2c3831f0232003c00980110486266c05a80d504ce291c017802d0b22049c1a181248b23161c046800f00260044121899b08be2a540cf8e4510e50d0e037806d106e21b44378343034644922c3c13d1292249418f8119001e004c0088243133602d406a845f14be099c523802f005a042409381250b7a20dc52b886d10de1a5431791ee827b0c7c08c800f00260044121899b016a035422f8a5f04ce291c186802f005a04f409381250b6a16f441b835514ae26746d28591140601b4038858710a60ecc1ea83d70c4a0d140498667044621ac3f98a6e8b230c7c08c800f00260044121899b016a03540178267148e00b409e8125024e16f41aa899d1b4a295c2da8a5b107220dc22f8a5f247e0c345208a3900de01b4019802300620e241d8858707660f541eb8347068a024c07c821f09fa2f743798a6b20163b0a2c3c0130022003c436886f0f86149c31783430d2a024c4dc87f114e50d0e037806d002201c40468669034618941c3884f0f0e0a6a09ec0b5001e117c52f831f00de01b40848a95034a48ac2c8886e81ab01bc03681c50336065c4b59194816b003c009801108be297c08c8a6704ce291c017802d13e620bc50e89cf01aa02d450491410be204f409381ad134a1a2209ec0d5001e004c00880b5141245044f9845f14be20bc5098bef143e229c44a83b3063e01bc0368a9524560ec4425886e816b003c00980110486046453389f308be297c4178a1317de287c45380d5112a36646c18a151a7a331c1868a411472008c835813d0692160c2c280b52192161c45880c90abe3ea420e8e3d064904f622f8a5f001e004c00882431336046453389f3105e284c5f78a1f114e035444a83b31b3248fc50e89cf1b06285469e8267148e0c345208a3900da00bc016802301d203e41a18127027a06b40e2819719da1a241c08bdd071218a483048958232099c523830d00da00bc016834701d222540934d9984ce291c186802f005a0ef47bc915107e203a491940d588be297c08c8a670026004400789f3105e28744e78a131b062fbc1338a47061a0c7c06a8a5b1b3208f41ac8e391dda0ef410f83449ddb0c3422f8a5f0232299c4178a151a7a0f748358a1317de48fc50e89cf198e003c00980110486266c5208a3900462f74840906117fa))) (q (q (ReplayFast.packedGroup 6 0x1fa4436445f8092409c22f848a8d2b1ff435846838e72108466b82d08c530e540fb832a8b97113c2cec6310b01122618081f30499024e0248092883f0e2c1878a0c85a307d4895882518c9099e3e2885e8493105435d86e0848f14ac255410f8c8a160a06ac1b90221024e224848a80e317c47f4406f8c8a2182036c6310b0500ce3f7866710e500c60c2818710c100be439880110dd008e1898bd680230b6c008401383aa072c192401185a20fb2007ca43005e004c008800f006201b4527802314d60cec0198a4b240a268c50140338026003c00880331372088c0494033804629ac0198031241d00b675685848047004c008800f00de27cc06a806d149e00b4018882f1426287c5f788a709120fb41f782f9021e27143148a5f00461d84124827104320d3c133402381aa004c008800f00de27cc038882f143e229c24483ef021e27143148a5f14262fbc2e583ed048e0ab450e89cf1b0628546638a411472008c4ce841f05fe296c2ce8683148e16e453381b30d2a230c45b863909ba138c342469580260044007806f13e620bc50a8cc714262fbc6c180d5143e229c24483ef048e0fb4156810f138a172c3148a5f133a0bfc20f8a5b0b3a1a0c39b8a1b17be01b451c8023115e234402680d30ac61b6c20d824f0436224a341c0d5148228e401180f3035e35941a585850a1a086c45f8fbb019518a603880130022003c2d3859f137606e453345cb81aa004c008800f00e20c641a380eb01f2291c2d380208b3b004c008800f00de27cc4178a1f114e285466380d523c1164618c8bd6848f004c0078011021e271406a806f13e601c44178a1f114e12241f682f9142a34dc0498219048e09244ce823f04461b7c53786b90e8e27443eb871f1406125c3d1881c883f01bc038806d149e00bc01885b31b1d092601680310ec209aa087c0d500260044007806f13e620bc50f88a709120fb450a8d370e6a043c04982d10b22092420f86e50dba072c11f86b704560c0c487892e8b23004c008800f00de27cc244810f0126086439a80d5105e287c45383ed05f2285469b802d00620aa41808c631496384c537424981aa004c008800f00de27cc4178a1f114e12241f6810f01260b4439a83ef143636d450a8d371482008c2c8815f17fa24b42ce830314b608fc846410f80260044007806f13e61cd406a882f143e229c24483ef07da284c5f78a1b1b6a285469b806d148228e401182ad021e057c27188b71c1a241c2e5834b068a060c4128319062e224c20a86e103f2092417f848f0916140445f45cb9482043c271802301aa004c008800f00de27cc4178a1f114e12241f682ad07de057c5fe8997125a1cd450d8db505a216741818a5b048a1084247848b0d06117e2808534821f03540098011001e01bc4f9882f143e229c24483ed055a1cd41f78a1317de286c6da806d149e00bc01880930b22107c26e848f1406091422f8a4b0672294c1a783151376043c1a3459180260044007806f13e61224049873501aa20bc50f88a707de0fb450d8db50b221674504409380260044007806f13e620bc5098bef01aa01b45278fad0125167652080230b962ff4496802f006201b4527833900de01c41688303047a0d742d7859d0366299a2e5c071036e06d453385af148d1676017803100da293c19c806f148228e40118e0d17fa22fc47c892d060608f4122835d0216151c0dd90db14bd16460098011001e01bc6d189f28b0f331c611448980da293c01780312315068e34785030a650356007801100260352037c013001e00440368a4f005e00c419c835313760d444ce8071106e0cec521806f14fe0f04501839f14a60c540d18a5f01e647e48cc834714ce19144a185b723ee264c69b8a571b4a181c427879713461e8c3d984211559068e0368a4f005e00c419d800f0022004c501839f14a60c541e0833906a626ec1a8899d071201c45208a390a8e16842d28a5b14ce295c0dc8049220a257c4ae895b11ca25144a78cc9022a045c7d683d306de34ac43080eb019a087c691406f80e200bc018806d149e0ce441b806f00260044007848907660ed44cd886d199e21bc8cf87d90536068c1c344898026003c0088587091200822c3c013001e00442c389b900da293c017803106720d4c4dd8351133a01c42c88a670b6e0f9c52b45918026003c0088587137201b4527802f00620ce41a8899d04460d4c4dd80f3069625142e545878026003c008806d149e00bc018833906a626ec1a8899d00e220e441b80330de61f7c535858714be03cc2c8859d14ce16b42db8a5b14ae369421086290696086439184710cbe21aa314c0491286251c4a48cc71b6a34d4492855f204e04542c185f10a5606b4704459d80e200bc018806d149e0ce441c87df0b0e297c009800f00220d4c4dd80f3106e16442ce85cb92be0cec1c48f9c8b3b25146c38fa08b230ecc02c45878026003c00884898932280a038c00f0022004c0368a4f00e20c54049c0931335117e017803106870e7c19d42679376090e079834a827b106c2af411990f621ba038c0130022003c03880d5876a266c0368a4f012700bc018833b073e280a038c06d149e00bc0098011001e00c40498943128e25144a58d37198e30cc4af8a1f105e29dc19c833b06a20d4c1c4899d13760fbc1f682ff060206bc0dc81b514ce) (ReplayFast.packedGroup 6 0x27c1868e13184a0864562835504dd3a867718ea0a357361c3af80a1013e3c046b285810b062b34562844301d2330c1a88e2d01ce04928b0c75f0a8e2b647808acd1e3e223a780c9451272028c04f830d1c260864135826f03ca0d547108ac49d3f27243464d7d9afa0c0a74ac6451bf53a3e430818f0b05047e08f8af89cab08647094891814a028c3ef88909b4f1cfc41e4d278a22349a68ccd8319923462497c207067517161e187d110bd165e35d86bd1ca2158a08fc885023d057e1e08c24823f3a3c57a91ab0f2e047c74f8ae902be2b742cb859f15b22b5421087351062285469b8e5482bf029405085c50d62369c4298e8f15ea2bf4317815f159a0e7c7da8ad082bf3a3c57a8ae90b8a214c1c491ab0f2e047c64b815f15b216ac56a87351062285469b8d3d125e45820afce8f15ea20bc7478af5014a02842e286b10c5e047c6c1858310a60e248d58797142a34dc0af84210e6a3956372892f8f461c320afca1d1a6a285469e8cc71502025451f8ad50b722b1407680cf1c0a158c195892f0836293c0fa8e3702be22b402781169b4f17144298e550b8a029405086b11d1e2bd48d58797023e369c74f8ae91f4618bc4188a15142634dc5f78d830b02110c74a8af10e1a3c0274ac6db0fd21c9410c83b3010602040428e95068a46f618690d09d3f1ecc8d54da7a356369c5768e8f15ea3a7c8d58797023e20c450a8d3718c638443864e8f823e16b456c85a115ba16ec56285b715aa46ac05280a10b8a1ac43178e810f462ba4210879715e21c3435c8e8f0dc546ae42785c58c0e17128d3c3151cdd3b7e25884a908863b7c38751a390ee21aa8d0c7971801467e15683eca33321e442944778a8e11da8cac7a31ccd464630685c4a317029404f8435095546160a58384a2ef108456a511ba23614ca8a3c9970a65449e3d18af8a1d706e4777447da1d62bb424c8add1d0211f457450eb8fbe394a78cc3151b11395656e865b224d39065eb8943184933a67f5806e92ef030483140bd817a042233cc4431c5915ce2b98aed0cf21cf4674488b862243aa33cc82f1426332433c888b12ee363233ccaf90f6619e42b98aed1caa03a44178a1319922854663857d0106020404286ef0822451c8688f1915b210bc2388083010202142a483630c8a390442e4f198142027c2b180c1019e3c628a3c6f10dde104407480a1013e081c8a38ad90ac6030409380f31589451e217854d132139564178083010202145098d830b06043c1b3897706c6395457246798cf233a64458e7d12ef0294050862f0c761ab457246798ae62bb4052809f0e8225dc25784b115b2110c2088679014a02842c0862f0c762b9435685f1114733a42af4573814a027c45191471426360c2b9917115aa16042218753095d45c66c18dfaa28f15f441586f9014a027c04287270e5e450456a48a38c762b940408083010a19141b180a10c5e029472a86ac8ae7451c572863b15d2451c57288e71426360c8b88ac522ee028404f8c671bf6160c4518ad501d215cc53f5181831e230a8a3d147023d45c657488e71426360c572917122ed45fe299868ca2ef01ac2c088a3081210fa8b8c8e71426360c6648729150202540418081147e02142a685490a96319c2c1899106c603c407681c900de3d7416f9182a28f221457c5141895e45cc258512b8e7207d46f08a28a24b0e7c1bf511996c23cbc5ad50dda1ba0db2870c2970f25428e19c833502ee428a86dc33521a70e6c1ce8078a1670ce419a86f10de605dc27b90a3859201e284fc3d50fe221ca846c74d198541c61a8835300a541a62ea89271461401627c817b00f1400e7eb861d19ae2fb47f4c3a110a105662ed85d1031605648024fd790a6213c1d18bec9f7b1ebc1d388529f77276449c915f0dc13ea63a48fa184621c727c9c67f23713e3642f8d2b00620b545ee4f45946a2d7a776c74904693b4601580290dc939162c8831711251c56068902f0e2a15824bcc4bd12f223c271ecac5002e006400a89ba9c730c348fd4e13861a0d12704c4b1230a12b2703cdeb068a0d1c11180f3162137ae5c7901516a1377e1fb858098cf020c04080850a9216043188362801f003c6334dd5801e46026d2c00f228d000e00780028f57003c3d541d1801e07426cfc00f1b3d366600790a29b1f003c8344d6b801e3b420edc00f03b52af60078abc9aab003c7a24089801e022255cc00f1571021e00780868083003c020408b801e022a021c00f008501160078044950b003c5424d23801e37aa676c00f1ad5335e0078d5498ff003c7c649e5801e279262ec00f1bbd313e0078dd497db003c5f64c0d801e3032605c00f189d2fd60078c5c80f3003c03c4aad801e302a3d7c00f0f5d18a606781b90c52045c84f88ad009d10ee27b843a952b191442e4a7f8b66049a53bc4e9099529ce31a8d1a94df185c7334a6b85720a62533c16f029d297e1868c7e94b70cdc19d83510425295e31d868494a721e44274a4f8846106c5fa4a4b83861ac2523c7d70e3d290635b89a5134628e45204a438b0a14342c149a398c6283c4d14a41a06a2f7412682ad17f928e611090890e1526960f989a383d22fda4b5c56303ea24bc20d83290656209418991df0dbe224c15988b6925f07bc1888328916303cc0884895819e1a0a3c3c7ed23991c8e10c84888db7)) (q (ReplayFast.packedGroup 6 0x43442b987550e7a2b2457683c10446384a6d9c4090a8e10e22b9c09515d23a0457a80a311421bc40f28db3012a2ba47408af5014620ac5098d83142a34f408f8ae51142227c23c857d0c7615cc88091810b7e15d46face87064936ce79a80a590aa0e2452f40a3812a2ba47408af51142029405187271e5a20726a5c5bf0ae5351e0d98e329977352c52b4acd91421bc22c5c58b10752b1665285c095030774390489f913e28fe04a8ae913f72284377489f812a2ba444f875115e9227e04a8ae90e7a227a4c8c40f0995227e44f8add15da113c393809515d21d544508ac913221bd40f2883304462a0451f8a1b14262f7c6198bef1b061c3c38888250d7e1b0c69390890faa463c4fd4991823e2b9431d883322e2284a44fc89f159a025457488a10dea081c4c848a1812a2ba43d98af8913f0254574875115ea1c9c39e8aed1062284c5f787551592088c18683450766286c61991cb15fa22844368809113d22863e188a10e15227e05280a31c3a207a448c049197638822bbc4870cfa37ea23ec0df04eb0d3c19c40e78782384a05ec73d0e3902860ee8234813f47cc4f440958aee2bf413a887b15f215dc57e8275012a2b14708809f1dc6347423e8ad8813f09d42bb8afd09322b744488aed1c22025456280a1013e02040738d4715921cb46ff80bd024d039e13a857715fa1264708889f109e047c040808501ce3a7441d85490ff2387a6a3c275012a2b1469cc3551a7132060fa8fd319163cda13ac57715fa387413a4af183be084a506c39f10a9282e90083988b2f0a5c3c7427595ea15dc57e82750e4e3e8c2cb427595f209d457a470d998e157a254c01b01c909d613a8aed0aee2bf4640874715aa028c05287df103e1e5c7088af10d7220c450a8d371c06471c56c42758aee2bf47088af10d721b2c13a80a5013e20ac50a8a1b1a6e30cc2548ad5109e1e5c36e86df08221c3476f44a98aee2bf4708882b1426360c50a8d3715e21ae43658275109e1e5c7018ad918ce151c2278adc812b025457c44298c5e344a04ac429184e286c04a8aed0952239c57a44a98aee2bf43658275095210a44ee8005012a2bb40418081010a213c42987970712384450590d1061a0c94506870d15921d7c67a4a0b8aee2bf424c84a90d9609d4429842913aa2fbc04a810b073e223c5688ac9076a1a8618a8e06895310a46138a1b012a2bb42bb8afd11ce21ec57a442988522be223bc3ef07e60b4c18144299416025457686b70aee2bf408f8ae501060204042887708522b5439585470a922b741b186710c6221ac3e18f26885315dc57e88770d9609d442787971c222bb4214870d0b622bd43948c62885311dc2bb8afd10ee1b2c13a884f0f2e2bb435b80a5013e33d4258842915ea104435086dc88ef1b2c13a857715fa38442a58877109e1e5c57686b7014a027c042872718c61b74386841108ee12a2505c6cb15f209d408f8ae515b215dc57e8af9012a2bb435b8a0b15ea1ca44188a1d1a6a286c6198e1115e23984052809f1b662b546fa8c630dba1c34208841b096212a43b0844315921c3c50781e9048239446a34df58aee468457e4db395b215dc57e8af9012a2bb435b8a0b15ea46847014a0b8aee2bf47088a0b08fa1e5c67a87270eba45dc36e45978aee2bf436580a5014620843ec8df4812b025456a87470b2d26462a985511321165e2cb8db3012a2b542bb8afd02161b2c3ef811f014a027c035871b1a9e118c2e1843f096136ce08f8ae50b2e2bd40418081010a3cac4178a131b06151c2a48add00da0d8a65fc30d0691165e2bb889115f902562bb8afd1c3a15dc57e889115ea1f7c6d9811f15ca025405280a31042207c3a487971592012465f8831142a286c6638bdf1b6a093c0f991c715b2380c21090490b2d471e2bb8afd023e020404285470a92387e338886a9b6715dc57e873515ea224643d8890812b15dc57e8219012a1c9c6d94095823e2b948e38ad50432475c392871d08861d243a28ac915ea086c10f80491062286c50e8db51a6a1234245852f082a387c5408095147e03bc0758be098cf047c572854718ce2b728edc6bd03961b7a8ebc5770fbe2bf28e3c57715fa08646adc7df1ab53cae0798f2aa3871f4442f82db1ca5460608f8ae50c76360c6648a81012a28fc18983111aae217468c858311260b7c8c051bf8b6a444a8b9d18722e612ba8b0c42311813cce15682b307e53c7e27184dd0d1d3b3615583029d431ae473d4e538d6e1c2a6e3c1dd042515de7508ac91b8e278c576857715ea303c8a449e387821adc396822313c61c2a2bbcaf91b8e3a8456483c10aee047c572873915aa3b3405a8add0b7a18ec5628f6910c515de6e38af9078202940518e530e8a220405a87d710461c3457887970d7215dc42f4dc795f23a8456487c31e3e28b4696914915ea371c7298aec9b8f22046e34f1f8102020c042811f15ca3c041b18d911e653a8605280a31d421f0c8b08af50ebe3c7c41051ab8aae15544c85161823e2b944178a13199236440408083010a047c572882f142633248e18f018c6a3632750cea11e0e2bd2750c3c110be1d7c1e080a3013e020c5168d87238e3c04566835104e209bc0ff823b22c22b7475091ab15b13c064a28f01237e3cac56c51c7823e2b940418081010a18ec31a91c395ba153c1b151bf8146) (ReplayFast.packedGroup 6 0x3fdc4168b23142a08bc7e652498776340c3678a2ca48f080c1d2833aa48b151c2a48b89244e2d44600884f172e22141dd8a7317151b3e6968939061e385c3678900a47b07940ff8e17167548e62a3922716a215342a58021247a080410282071a461ecc91c884ea47b48f43d988550ade1bd2920c7250e3a1d04238523d8a8e489c5a88e63167648f40bd9240a4871fd443652418f663004378884f172e1d54442807ca47b151c731922716a2000c37a86f10ade213c3aa9239980222140334e63a4720e941d38e62a4730cec91a85710006215291bc62f0a46217439287c5171d48d6070833aa4671d0437652318dea10dc2b78855245f0e8c1d08078a457214c42783a3000548a625a8bfe9cc701e40018e62a44f151c913882f142633245ca8547172e15248018faf1b19489e2a38b95244b21dc90ed21718ba48661d08d22a42f21dc7eb48a9866a22a419d5003910a400a698c547242e2e3c393854d0a9600840ee822f16461cdc39d8b8d1a622d9290bc7270a8e15342a580210e5e1cc43948b6516462e341008d30a41b113c4d84de790be34ac6f3519f8566467a77ec2af1df9481618b821b239548060a7807903420e84145837ea3ff1e343c982ef0fb6300a8fed1fd16521cc45d951fd8e521cdc595500597721cdc598406980d24012838c06920e1428e03490a2a1b701a486d500380d2400a7ebc0691fad42ce03490b2801f01a40074dd580d237526d2c0691b49000e03480028f5701a43d541d180d207426cfc0691b3d36660348d989ad701a46b541db80d2076a55ec069157935560348d54957301a455c401780d2005a00ac0690029006603480189a4701a46914ced80d233b266bc06919ad31fe0348c7e942f01a450b4c5d80d23172627c069189d2fb60348bec981b01a46064c0b80d2302a5fac06917e9014e034805280ab01a402a4c5380d2314a03cc06900f12ab60348aac8f5f01a43d74a67870a0dfc0d08a66a3f71cc41118bf397e620b28fcc72903ee318c1598324a3ef01a404080150032005c022871ea3e71f7c6ad871b08ce020a8f8c6b70e521b72307c7a30f21182e034860f0c1601e28f7c54b0a9a0ce40ff8040842b0b1410a51d780d2375442882c7067542f603480192179386e03486670cd2386a8e3c069041a459437984f7214546ae4128348a343088c5d4410580d2196c7c3886b07ae314c2ca85530209446e65a806ea1a701a486950fd8d0a43f488d50bf80d21ebc3c746958ff61a52601c069003242fa48ccc03218d14be226852f09190f8e111872d0d6e07d437089d513ba2fbc48c8005068a09341f183248c2b01a430a861900f1464657488b6a3173b1c72951838c763ad28c0c7930f1a0bbc14c517780d2005c00a8019133545ce1da8e78a2e301a430886131baa07427dec0691f7a213a8a9c0690f663d1c6cf513f84461ccc38751278a3a102c265510b8e9a1c7264ac74f192943563fa8872a13b1adc70150978e821c72824c143070940fe3b084aea06b1f145a2490b9216240a7f0c5d90ba206349064fa98cbe30fa7d1c76110453cd635c8bda9e5b1e5c29588189e5745cc132c06904ca014a775c51521a93b8e0798b0081ff03fc0434edf90363a7615b830a9d2708bc1364e81879639d65eb8a2b10c93946162837e9c8b1f144f1450b9992254c430885d0ba20b7c2858de69c6713242384beb8842113c3958bea9c3f0c5459a4e1d8c621a12708cb5703ea2c72703c1a507b118b6039862c9bff01a400a8da49beb106c73c40d5819e03526d9c9b1104e115c22a894b1cf1363e1eb838b16bd352e18680f3019e06e46128e59022135265988b7310862c5a60ccc19184933fe572858098cf01a400b8019002a280a57ec4ad095e13bc21f4af980a209ba57ac2f3010301a4040407d863e01f2576c30d1d252b5639f8ad48f5b1e6c3d6462780d205ac03c46238c4601d43134ae9904a3912168c73905a1269601489a4949f00a45274ae5807a460a03ec85900f92b7601d903495b31cbc7934ad5a0b64272568ca6d207d2b363da913e941f1cb45074ab587fa3f82542c6bf1ce929ae3f18fa8947f00f48a949fb8fd21c924c0c2eb212d22860ef8a6a913f01a400b8015003226e2376c981010902562338ab0810b01a400a8019002e2a12041c0691a91020600b8d8e80d72f3c1b38b9480d301ac56a809515d21d4c57c80850106020403490d1012a2ba41868ab515ea20bc50a8cc71a7a227c56c8a3f0822157c2f88acd010a020c040806921a2025457481e50dda37d244fcab515ea20bc5098d8300d62b5404a8ae92316110c633411f9a7a3cda034c06911422b62034c89f012a2ba44fd811f15ca2ad457a882f14262fbc50a8cc715f2227c04a8ae90106020403480850822157c2b185f301820d8c8d582070de20cec893839f15a20a741da910b03c52ad657c809519fd228604a8ae900d62b5421a88a1012a2ba40358ab515a92b263ef905a913f0254574806b0ea62b522b9c01b040e2792051c6350d1101ae57c88a1113e104404a8ae91d022bd40358afd18023bac2f8919111822b62035c11f15ca02545748e8115ea228444f847900d6028c4158a13199215cc5648855073e2b441dd8d571b662b72564caf5023e3cd48c8857d1a9515ce04a8ae91d022bd4051882b14262fbc0418081010a)))) (q (q (q (ReplayFast.packedGroup 6 0xdba986d091162d4c2e22790eca6132f345e28b7117262efc983c267089e3b1c5424a4580022912982cb511aca2c0a981c55714053afe0478ebf25ad42ee85d8a14a0ff0c3c83f53018d7e2612644cc8914a14bfe38b85550aae4bac04383d887bf15241ef52fd8f8a219297dcebf080e022a708ce11166940d681a8b42a5f32f1c5a48b9517822c5c3e28ee51d92219297bc40508e14bce5e387c517814bb61a7833687bf0f7c1d692f32542213c43392ed25ae0f8297acbbb17921ae495c52f38e2e4bbe2ab855514054b169788c669513251470c43df875a4b5c38b92ed258a0f7c1d692d725e22a2497785eea58b0eb496b83df075a4bc454492c4a5e315542ab808aa58b4b146334a8980320054544843ea5df219c42752ed8e2e4bae2aa855701114ba65af8b4914522cc2220c49d09de1102973ccc125c14b8e03a8077075d125624a840508794b569718bca8e2f152438b52bd8a8a207a38bc717003e4b5495e86eb25ce005c0a481a90bde3afc26292c6a5cf0bc4972c29103c54b761ea83d7002d4af696a8717003e104421f83ad087a01dc24a92bd0eba06a400b83d50522020c9728a0d25ba078a972c72707662f2c31792e39e422f3a95ed0e107664a842f7814906f6005c04182f507aa078c56081e50eba4af2970cb2917662ed41338ec71e5d4b668a48b32a5ab1c5c96c875325a94b7e17a82ed0f1d4b6e5998bc323f62f3296ac71725b2127424a801f082210fc1d692d700ea4b5400d8017029a0bd42f7878d25b6153c56086770eba399c0f283b3257b1c9c49b8bcb19824af296ec761042d4af695e8bbaa5b7006c0a685ef002e0b9c17a8867103d4b6600f843d08721bac27492d5a5aa4b5e0d481a10bdd4b5600b808305da078a969c07305391c5e38b92d181224b3e04783d8a59b328c41552cb8d7e1c2a964cb810d7e2dfa8d0d1a1164d4b1e3a98438a58b199c2f752c3976a2e345d98b6b089e2a12960c1f516591c5e2a48716a57b24dc95e92bf198242d685a8bc4a57f2ed43e28bb2a53b21fc3554717a53a4acc3a986670fca153c38b52b9a5722d2a94ec01f075a4a7495952bd90be28b44ec8d2d0dc220ac5db529d8cce1f9494e52bb99822eea95bcbbf16564adc5d952b9979a2ccc5dd92b783ea330295ac30b1112207a959c0912563023c1f052af97722f045988b4907c70c341f152ad979e2e5431d8baea54f4a9c5c652ab975218ec5c74937926e2ed435f8bb2a5532e4c31d8baca54f18ec5d352a5866a0cec1a780e2a5471ae466052a18bde0ddc42a529f861a47ea38bc6eb003e10e427484ef0bde14a41bd84750e2e078a94ec549087e10f427784950a51126e24d915589de10e20bbc14302ee0e1282ed15519b20f4482e529b9c5e034a94ccc3106894a5e03c84c515714a563c787a518fe41268699048a52706940cf8386a5230bc41f0528f8d7237f2946c44f090e260c4914e258e52389472943c7878e0f261e48bdc836306c4344819102294a2e11087c90e1549a600b9268a513489c4295287873e2d82942c81f10320b8c15b875506154a0e0ff8e9297a7150c5e952818fd221ca93fc71b0e4a1d0c11a527d8e8649ee10089d6867b082419e52798ba2254c50952778e861c727e7c1331f9d49d643b9114a4e7196c79452718fce30a2937c93308ed479632f91e4994f1f7c653526d85ce207a935c4b30ba144de4279227226d49a600a801913a5499e77e830104a542960da90a4a4cb1fe442752638aa615444e9526190422064161830aa4bf241c45b525d88da11bc00a8044a4b7006400a80170041496602984aea4af012463952558a2e11c2354c0570256049435485bea4a71f74928c3071039242e0e582d70546242a926c2d903a61bf411552118f9a4842890d1e322412b663e286bf15b1481e903882a909b2134926524f873e2834926c33701b62fb2925c5f320c5242e115890b03f549264a289010d8239e2510c79514422602922c5550aae26e27c5c3a11f15466630b9198a47321e47c3511598ba489c82650b18b621d7467a504d90a2213c30f8dd49e3b08043794569877615a2724c7c51e3a22722b4c547172a151c42c85490d9e2e4c724904d0ad215b42d690b117163ebc4308a33114e43ec59d8337110248e2826ce490a8e1b3c5c98881107d39262a3835f0d9e2e4c2a48b891c922cec1a9835116122c8c82691151716220c30b923d90a648e642792278f72375288acf01145a251405a8deaa09b151c3678b930a922e242b485ad106e214c5c583891f9b44142728f009c93151c42c85490d9e2e4c1c588811c9216b48588b8b1f5e44548824e49861e151c3678b9310761d443af8745171a2c8c5c78a290d6e28f26c9c71d1b261c826f0c2070de91b3e2a386cf172934c61da836c85270a4c00b46cf8a8e48e45c68549244e2d442a6854b004249143dc8bed0c421b3c59d8dd5246a214c89b81ff10ee3ebc591904d172d1b3e2a39239171a49143d18b910d721eec3cb922716a215342a58021061e378469887370d9e2c8c51e923c9bc32d441c58b910d723f3436781e51bc2385a367cb5107160c3c0f18273053a39241768c29172e0eec367895106d949162a39239171a15245c4922716a215342a58021248a348c30b85711716491c59d838b24922e5c60482bb058a078c6988fcd861e) (ReplayFast.packedGroup 6 0x3136977802f0cce17ac6268c66a53b195c94e53918fb24a5a9c7cbc5259a2e0297dc4e9075a434c375837f07024c6c0a58627051e0a2c97d538d96ae2c741f18b588ce70244339414d8a9205329c5c69116354e0e9b98b1aa63f2ecc5958a29168505360a6931f26bb1d7421e531f8ea205328ecc33b066a0d4c071429390fa47620a6c14d05264d74306931ea7034dcc590447388e616529b9c223186d488e5b98ed9178d0a4e0a6873d26e6488c0a68293179a4cce5e28bbf0f8a2d74393875527062cba149d3732446053414988550e4e4e0499984371baa1d5496253338ea61044393938b256b153c4158a131992360c95a937f26662d345ac8b510c7637ea999c3bb26662a929c5cbc316ea2ec42bbc54f170e20ac5098d83143636d45cb88c1089e15da9c0ce670525488e0a68293109e1d4c54c854926210a4e9b9814d0e4e0a4c39e8755179e488c9c0535ba6263b1c9ad5223a4462f02962c0672589488e5e792230f8a20ac50d8a13186633245f29118a71320cc50d8c3326254e1e911882b1426332481c5385979a2f245e18b3316ea2e5c35f936b889e4daa9c1cf2f1d8e2f92911cb5b24462cb29b5d36b10614e065ae8bc5165e2efc18a8f2f0d7e36229bfcba920722d52662c7c5198a35ca9bec3bb16994dee9bd8fc110562f145b88b93201f1f14807537b94263324979885ca6f321849a887c526a94b164168cc52231067e0d3819ea10f4aa45e6419f833e17ba149c54905254056942878e852705343aa873d0ea64dcc37584110e4e4c4421c92c50f1a1e4c54c84ef0f861f6c14993770a9e2f3c80a806726ea421a9bbc6590bde065c3585223862a488a9bacb550c762d429b9cc0126b94dc65c78d6516214dbe5c88d6516251e2e5bd8b3f1c2a2c320a0c78b051a17bc0a08078a6db19a41bd802ea097226c8254c7d98fa29329b5ca1b186644fa9b4c35902494d9e227913ea6cb2d441da8deaa6c70c544d8536196fe2ddc6fd8b62a6bf033c9664fbf9f7e2b8a9aec14d0e7a4d3e3aa9044a4bf497c0fc4163a59a058c4604c3b987620b275ac3151d693b8e7718b3a816f02dc020534986ba28ea973c78d05de1e4a96ccbe516ad38465c28b491c2a2c5a24ec7f105121e3a0a6c14d093a4d246e5c54915c20eb454c449d829a104439385491b9610fc21e83ad00ee1d1c3b0878d0f262a648c087d90fb6077c1498e110cb21272708c7c31c222f3c80ad2e30676030480a8b5d259a2d3a80acbe50776405451652d59fbe0db2911c3cb23f542ee149878e9c930a343c941478282051c7248078a10f019c5ae8ea316c138460338b5d16ae2c747088b59105a30f48634e49a0e6021a70fc3b523f5298e5ca8bc11bf62dca14ec30d1c3d05362088727269e15242a785571b9610fc21e8441075a01d403b84d1093e1d1c3b0893714c6213c42a8885071205342f7862f053a39246c68a2d1a5a3f044158223165d0a7657d8abf17762d845e68bb117862ccc5c38b9725b24aec4608a1514262f5c2ff8d83063a488c4d2414d826205340468087053a42ec11c8e4903c6079496a9087165d4b5649b92e719824d5a724d2d5178a2eb45df8b930c76392296ac82b1436284c6198cc9256a22745ac92ab1f654ad65c88bab26a2355a531c07700ea4ad43178a62a56b17bc0a6808f011a065c3fb86ad2569488e22a8580a1772eec5b08bcd25b20c541da90ba94c72f3c9a992d4825f04bc53192230255127624f849d0d554d6e5af8bc120722f1a9accb5716b6384435c86e0a6af0eec5ab535587762d629a9c3bb16bd4d461dd8b5aa69f15246e5843d18021d1c9a6c76120894d2e0fa8b48a69318346e553478cce4d163348c668c07180c6e5504596be0ed4822534383ea4a8a9a0c6550a514cfe17682e705954cf61ea866700314cee1478792a5cf24dc97392baa6730f541eb80190cce1f942945337972218ec5d55085a10a2e3296dcb4b061a4b6a99ad3091056286c5098db51992345c985933384ce4aaa998cb9516923b9458b532fa63e372a996cc0d074236627bdcb55163a2d8459a8b4d16b22d4458182230c763dea434c5df10d21e32995c06716c14ca65d88b87169641ec58c53278c1201e2991cb8126462e1a1bdc55506f54c965c18b5d178a2efc5a3855f0d7e0c3c4d4532384ce2dfa990c17902f60cea75fcb5101e62c0a1bdc5491d7e0dec98fc7531ba54c764608b4ea08b2d7c5e08bcb208a2cc280ac9451a5a20b45ae8b2f202a2efa936c2f524d94c5e0938356a5ff1c9449b4ebf8a923afa963cbaf23762c5a75fc37b0e2f15546e545e9862a26121efcb8511822f2a1bdc54907be1d4c1bd81a91d7e0f7c96f85e90e2e0ecc39393110f1a149c00c93168bd33afc1bd88690bd21e321bdd2ff1d7e0f7c963837aa637434c19d437b8bde0dec3c953178ea2005498b53198aae021a962d311087201dc8c052a185ea1e3275fc7171d7e4bfc97592c5109e21541d083a300f213a4950886707c14c5e4e9862f1e4227ca98acec704cd4b1638b92ff25d64b1475f83e095b3274c01089d1138a2b644dc52c587aa3afc9624cab979a2dd45998bc3172e2c642278d3b009232aa985cb6f165a2ef45c8930b16254c4e5e38bc11e5e2cc288ccb5922322c72988c4e9080e10e2963c4e9080e4b1a6f5cdeb16454c3e5ae8b47061e)) (q (ReplayFast.packedGroup 6 0x1bd44df8a1104220b148c284a2937f28341078c0c894705340bb86f520061d4c3aa872704220b1442a85f10c1a20cc50a8a1b142628746638c331992273c2aa89d1138a26e44c78959133a27f44df8a09150a227413383c50a0a4dda1c1c6b109461aba0bbc14d0eaa464c0bb83829123327c5094383a70a47349348891270a4734934814925264b841c1529387664b6a1c1c6f514220e0c1084177a32647349c287530eaa0534393937b271e05dc448c6f5040e4e4a0bbd385239a4e3c37a814903ca28443c99395098a084403c92e102ee1524949819b261222429cac2c507094e3e00a90bca6f7464c0a6937b0dea081c9c793938aaa4c629c7d1cd270a319a9bdd37b232533361d987c319994e263e19072a39b1f748e653278c0a4c9a9bdc7270eaa05349bd4e519ca208429bdc82b142633249bd5385898e1f6c3c6537b8dea2844798878ea6f31f147925377a03a112456e462d80ee18b274bce972509464e3939192a6db0e041c282ed053522465df8b83165e2dc45a38b15061a088c448500f8e4e403a9b5c3b326d32f045988bcb253e2d229aec2c507614d2e4df89b913e64a7c4ce4383858a0e0a9a1cbbf150a2f1295bc3a118111c5e5df8b2f07c62eda0a6c549256e1c5c0a653418fce21c299ac2bb10a14cbe1dd916aa6172d6c5b08e2b16b14c2602b9368a5f71f1466652e596462e3c5c892c184464b2a95cd0d323b14ade2a4814d09ea1d4c2aa8438a46f088c59051e98d6e35ca5ecc7d917b1464e5e78bcb201f20ac5098cc9272a2f027e0c2bb0f253eee5a68b1f26e62db27a4cbb71c8a2cba71ac82b14262fbc9b94c478742311a6e5d36b0041369644393769477038c51d4da1926e276476286dd258532ae6558aa9168932ae5548fd316592b665b58b8d241a2eca0a6c5550299297e1da8b5693774de442e45eb967207d459045bf9056284c6c18a628a532dbc6d08bbd1bf62e42250c5190a4e207a24fc87b199d12563ec8872888305241c3437b8a46149c39241c58466005a0a6c549029a07149ae421797762ccc1f18b4a838b1d440a6419f97862ccc5ba8b9707ce2c620a6c5570a9e15240a68ad906f61044393819f087e10f422083ad092a01d403b849f094216fc4dd884f10aa0e246008dcb0ec2400c4008937042e4ae465585eb105607140a485ef0c5e38d20e2c5490a9e17ac2ab80e5038a14a22f5c93725722cbc5db8b47177e2f1484381f50f8a3eec7a44529926e153c95c882b142633242948b3f167640d472745298a92153c4158a1b186628546638a13126e4adc6d285290bd60e1c0f0923701d2049c662939d14be38540fa8afe9b4b4b9410c8cc514be22749604cab93e626fc4da899d268627424ddc549033e0eb42ab814d2736067c2df854915b210f43b084110e4e24dc5dc939f0dd74d2c59845bf8a92067c3a3843c833f1cf42a4819f093e4c442a7855715b2104439385bf13e626fc4e28959131e4914010844f1062285450d8a13061a36d46198d83140e121c6fd88ed13a2140c3c687c323d116fe0a68ad90dd6067c24f854909364c442a785bf200611d421c807700ea0dec87087550e4e153c2a485bf26da4e641d88f7125ca4d043e1938526121e2e607882a833f1cf437585570ea6067c3c58a03029a1524988843909de01dc03a854f08ea2b641bd83b127320e047b885eb25ca1aac40093408f17067c2ab8a030a9e15240cf87532622053439390e126f64e4c0cfc14d2006152456c85570ea610e403a80e508221c9c0cf89f3007e28244df8041010e4b3406781c5024e26ea0cfc54f0a92053442a884f15b2155c3a9843900ea039427793110dd60dec208872721c230043aa880100ae1e2c31785eb23260e1c14881e11956049c074819f1b4a48dc50988331f822dc45c98bcd201e2f1291bc62f1992360c2c18b91246e2e5a655ccab07824cd23c5c0570a9e15241c4855701ca11d42f7852902924b940e282190212049c2a7854919564c244199397142a286c6638db518661e2c985889d03722c42970c297070d3d968698f6526352b662a48ad8998b0f049704c4d83fe09d256cd32f15b2127c21e873d15b2127c21e854f189a1d442df4c4d95b2127c21e86eb0aae313441c85bb13c931361bd814d25f62b6424f843d087201d4375807708221c9c626936d0a9e28345e58bcf17822e545e38b7310561afc662536d8cae00ba626d3990aae43849c8879313e62824045938f0c5e4b342f780c106f20cea56ccad9087a1d7456c843d0e8e2b640a6843d06f64bec3938761189a28342ab8a03141a43849c44c4d86f60534506936d18994e7e5dc8cc117954e265e7938917954e765bf8b211c8a2e029cdd0e114054e660a486590bdd2b663a886eb20322b62972d2e5002d4e3e3c692e70f8642f4751926895b305341bd92fb141a1c9c3a9939315b24e3c2a7937b979e4dec84392ab1056284c66493959c562f1a9c7d0e125dd2b660a6837b25f628342ab86eb0ea610e403a939309de01dc3aa84110a9e4e549c7862f0caa196456c8017052217ac1c34ad995b227ca9c7c54f0e4e1ab40d6939901824e3c9c2930910564b3450d8b7f164230cc797539986760e249c2939726130f049845397878246e29cac5570e4e4a5c54c92e721c21f0c3ed86ab26ee42f44e9862f1d454e4e9b6814d06f6) (ReplayFast.packedGroup 6 0x2ff45058aa094730ae4578465194722cb45de80a5176a29c45598aef0ca224dc3b284790e4e20ac50d8a13143a287c5ef8c3319922f1c6138cdf114e3f945d5863b1722151c5c080c78c8218fc31d82ad10be1f444618c932012031c751d19f141d286611184891d450ab6320863f10b60f0c883900f1186283c0f982ad056622bc1298a19009942f65098bef143630cc111870f0696110c0748594a01f19040634ea3a3f6088c18b8ea2a013002c10e84590e1d3a8e387834b0afe06448044a398ca2029485e8b2b176628e41e08861145a34b48a44a398e4e2f047518a389fcb181c4429136947324dc5d9882b142a284c6648bef143e229c1e08b7f240a28e2751d115110a151c9554a3990be1f346958cc71a6e39842c88a390f2e1e6c92291e115a128e67308d2b14da2abc5758aa90dbe106c4d2889302a6230c5f692448ca3029449b87270ca22bbc5598a71176a2ef45a28b2d0a922e04011c1f5105a285469b86e1083647042708a1b18662f7c51c8a1f114e284c6648d3d00461f3c7f283c51d453f9645f89f10f3a017c8fc831314813a8e8cf879d13e227dc45f88bb00622b761cb83ee804707d44168a151a6e1b8420d882d143630cc384870b1426332450a8ea310be14340c9802315b91946052900f126e1d9439390bd16562d0c5d991c10f2e1e6c3cc854916fe2d0c595882d142a34f45d981f5263e2d644168a131992285469e8d3714da2abc57586510f964a4c43083c51fca0cae068839706554a4e3e5882d143e229c5098cc9142a331c69b8a6d155e2bac42d924523c23f92922c0310c820fbc5d483890c0e3992328c82d1426332450a8d3d198e3a8c42f81930786194480192aa832f065c8c9c1690385194631785c90afa194431f8ba90c0e221488cc5430b3e1aaa328ca6d155e2bac3288ad1018e0c4483550bd8e4e20cc5098cc91c55402606386508d531f3c804452996b21f145ad40a58d522f3429487b3014a446283ad0bd20e944665e1875516662d843938e34a0eb083c6069074a17b0b143d482071baa13148c04fb397ca2d3a77fc31520fe39bc0c480af18613a5e5f2930a9c3f023c32c8cdc8d5314a437387b3014a1aa470f86f5041e081c606918120ea13146ea4e1f9c3e14a43d980a52665387e29487b3014a34343aa87271c3e4e1c7d98e918a9e4aaa70fd1191d8e4c2a354c5291a1a1ecc05287550dce1c9c35487b30dea4a4c4278d99058a3032354d2c50d5134363d986071ccd29ee36087088f13113c77f88ec8a532f3c3c487a10a521b9c53d86f5041e081c8c084c91a1a155c4f94d0d8dce29ec3c487a10dea083c29482070eaa46042648e1f248a34342ab899c9a1b0f2c3938d0c9c3f155c4cd4a7b94f62f2a688c8c9133e344253dc5290f121e843aa86e70e4e29ea616c6c3231d09f6110827c94f720cc5098cc914f630b45ac4a7b94f62f92616c29d1066285469e8c7d14262fbc50d8c3315262b3c58e8b35044647ec1a483d1185a29ee3e18a7b0f1d372e08580fc985b3a8c38591070e2228fc3608e37015230b41944d118916123426c85348f1314a43aa878916c22f0c5998bcd102b0c5470f47898a521d54393935a8dcf1b9c0a646e9a4223832354c29d177e2f145978b5d1e5e088c1e58e908c1717bc3c483848a5302943d091928983036c1ae437987822f320bbc3d707aa00540bb433390564b6c294432d861a4c02010c7530eaa02940a687270dea0cb4103802107aa0f5c2ab92f10c1500860a686f5065a081c10780210666434c052837925820e1a1bcc14b02920de497887530eaa1c9c11b860b0fce022417b84c1102a1ba2305c019113e42f460189d1138a1afc2a78dca86674b041bf432d829a1bd40108755014a2844196821106664d740a1936b070d17b61868b3726ce2c6a29bc14326b90cce0a68537070a20440a180790bda13ea196c755142202941628205230a4bc41bf817787660f541eb889f217a05dc60140418cce30fa010c7530eaa02940a686f51a22200474b820f040e182c94f8333065a4b0499683d507ae15542a78557248a4bc44e28041133a008435483e71c794cb61c385e110e54b6e96d8bc126132dcc2278b94a5b7286c6198bc116622dcc35f913ea5834bac14d4e9790fe1d545088e970c163e6c2f283849d2f21fc2a4862c9a232f2c0a686f50eaa02943938d11041e081c94f90d309e213ac74b882b143630cc96d83d507ae0c2c40f87c318a61f9499c889f002a2744960899ca5b70e1c2f0802ea53f17949b64d118eaa02945088d11253e08443058f9b0a6f0e141bf814307aa4b7403c830b0fca14dc40f529f8eaa284416282050c5a461494f83b30a964d2a94fca1106fd34463aa8a11264e0afc162918506fe0ecc1ea83d71a22300c44f8177a53e4342052c14d02ee029437a89bf10264a4e3aa880114221e3a409d32d109d128e1d08c0c814b05dc0a687270dea07944df84a316962f344098205181a0292409c1770eaa053437a89bf1422084416291850aaa274a251c177029a1bd44df87550e4e128c5df8bc5165e2d1c25fc2231e5e0c3461a91ca89471d540a681770dea26fc50890030e4e128c10281dd181a213c42a88111002204c1d1807909f612fc94983b30a9e20cc5098cc91a2e4aac1339336a5270e1c17b8149002d128e3aa8177029a))) (q (q (ReplayFast.packedGroup 6 0x2b5c210913c997b285469b8cbd15de2eac5c08e6d1c060ac48b3d1950bfe17f48234e299c52153c9ad4e29910a3f5a16dc9370b9217c460686070c1a0a7c4158a1319920b6c71492bf25b138a65098cc90b924cda16dc82b1426332450d8c33142a27ac49b835f26722b9c5d992bf16d62ed45d3885f25961c247af863f05b6112451f891d12ce459c71453399426332499bca15266e46547af8b6f0b0e2e0299bcb6d0b0e2dfa8caca151a6e286c6198a13199232f4962919513be2e0456b87c521394a9e4569336a32b2b4c5b78b6916c6099c542889d0c7618fc3208e6105b6232445f8e0d12f6116420d816294331e8c0a684251f7a204494941fd80461d8450c8b71177e465424681fd267227ce5168d871bf6153c5c941fd8f4615540fe8c0d0aae4a9c4f95335981a177c99d52a9a45e215a50cd19514314a9e427829710021e3a8cac48d254e153c8ca92a883fb0c243d18555074207f2953c0a5091a4cd4953536b87160fb299ac54f266a465495553358d6e4654393882b142a1e8c99a884f10aa2f5c4008a990f1e131415d842500f20e8c9ae863b16a20c3c59d535d96aa0c3c59f535b96ca18ec5b453358f4630342f18a99266a1e4a246c48d179533365528b34891b333450c4097813a025c56d844f09194ce65528b5ca54b0c842b142518a820942666cccd179539163d38e4483fb0a3c8c281fd13e533360528bb9199a029449b80230ec21c9c2e48af717822f1c5b992f31056427650a8a1b142634dc4f58c3319922274542826705b6143451f8449123a259c71483cb22ce1e6c15186dea01f08249524ccd814a2ee4666879700461d8439385491056285469b909c999b02945dc8ccd029a008c3b087270a922e145b98bc10d6e39b44158a151a6e42741588cc708422bdc53c8767201e2ebc7ea8163208d403e5c28b7317821adc73682b115ee29e43b38f8b201e01e42718153208d42ee9c290bb002d098e0bc932104c60cda85dc7dd2175333666687271056284c6649338a6970c3c66c533996be15542ab8be52712280a0fec1fd051a0b2a99bc04b091d333605280230ec21c9c66687970a924cce4158a151a6e4b6e5dc909d97822dcc84e8b84a58305cc3584ccd814a33345dc5245898a43828e0c17900f1333666691378a9e4ab287ec08718cd41268248078999b2f040a68f8b00461c9c87e80790aaa155c0a1882b14060a5c9708ccd0f1d43f61478bf90aae280c0fe907303c61f0c10c8e24a17b473400b500f96e6277c5c24f8b8a824b6a722c39b061239127a4d31907c13916147820905951c5e6ea88528047403c38b87a300463912751d02f0d0a2ff428089971d9d1c5e0528023177e1c5c7a48bc48e2f15240118bbf201e42f45978f8b0046403c0528765029a1aa47518b47217a11e48ca8bad165e2edc0fa8b83177e2bcc53a83790e2e088c18689e31c26108c3e78943129234f44e7832907ba157487e4ea39baa10944288c0d10020a3c8398bf91d4542f68ca908f8a9e421a722cb2f177e02945db8e45178941de0668110a01f008c5e54f8b85c22d72767cbdd0a6606cc3454ea3a30a27ca748cb3523822c72063d0d3018d3a1e04c809b07e1008e2a4802314331c9c786496f80ce2d5a4b4c01518051aa63d184c50a7e184427d4651898a189e29f84fa884b375442a40c787020dfc0a193008047029432887652582031c8ca8e91232a008c83b8b26855b0c0c0ae40238e4e20b4393919500462dec56b87a30ece11e41e08ea3055a01842688b7b0c762ddc3208ad70d6e286c61992c5142a34dc65e8a13199218bc42f86a91672375442a85f1084a2c1c2d390bc884b28744e78a151a6e06e478f868f09b247c2156c641143630cc11086b7258a18fc5ee896912de285469b8cbd143e229c3ce8bfd23e2318c0db842507ee1c24387885b047e0fc2011ca1f114e28744e791950f46008c04e809901362b8c34785f11d0e0fca011c727232a1e8c23c8627142a34dc50786b7143630cc9628cbd143e229c5ef8cc70ece008c8cf82ad1d9e2cfa313d1950f461c9c23c8627143630cc35b92c5142a34dc65e876700462cfc39384790c4e3b3c5098cc91a562862767c3b307762d545068f8b181928663938a1b1866088435b92c5142a34dc65e8a1317de2f7c66385c91431031e0638bc084a31e940a692da818f2cc4393882b04a24b0405280c70ec9394e299868e8c4f286c61982210d6e4b1450a8d37197a331c31d863f0c82403c89b88c2818f1c9c50d8c330d6e4b1450a8d37197a287c4538a1319922f7c663847915ee2e140638bae84a31c9c41580a50eca150c96086b70ca21c9c50a8a1b1a6e2f7c6198ecf211e4b6c12882210c4e4912110c2210fa2394a313c3b326a6434c1bf8f5b07020a3c10986270675491635b8a1b18664b1450a8d37197a287c4538cc70c5e3a8c9228b950c9a2e145ca932d0c9e47845ff4ea3943e229c50a8d371d454cb65c2842307be4c2e27186dc84a3026c04b872704460942980c28f00f14b6e3d284c50c0a13ea847c7270d6e286c61992c5142a34dc65e8bdf0ece423c5a4802317094b1601e803b0e1d423e8478acaa58302943288bb9254f46542a792a6a53f4dcc5ab51958c0e4652949c4c509f549162cf90bca26f324c80446518e4e19447864ecf8e4e1044767814c9543) (ReplayFast.packedGroup 6 0x285469e8af102ee303460046a98bc61e320bbd04504c61c9c4198a151a7a2bc43b2814d004605dc43b86a9181a4aa20bbc2630e4e20cc50a8d3d15e2008c3ec9391028638a45fc866702ee008c7148bf90aae19a433387d9189a0e243c782950032434460189b5061a2892714d0bb07ae4b82626c02317f2199c334886706fe0a54633417782ee21b25fcc023005e4bc40bb4af180461f648398af117f221dc020886b10da19a462685df1801313695090d1003200548bb91ff145226d2316c0190c592fe68228af180461f64147878e84c71524131462d802a280a2bbca1317de0d2a14cc015003218b2131c727004615dc131882b142a34dc3cb82990ec24b6a328c3d7098221ac020862f267a0054316d25b113e37ec4e24299804615dc131829920891306331886a85331e943d38c7f073a412457890a309820cea131ce29004615dc3ec872704c618b43c786510ec2313414c81ff217619a401783b3170a20ac50a8cc71ca603045fc833a9ca7158c722cb7308422ee2626c0db189a0a6603992eb05312fe61c492c68c5b008c9c885770fb241cc316465184c61942316c62d0f19194601185772089098e01185770fb2098c03a807320921e3414b862d8aae1324501426380464e447228263029a1d943288079004615dc3ec9073051e0e6c4e18bf91405098e01182630aef21dc2bb42639c52008c31687651ca605ec131462d8ec238a4011862d0fb2394c0bc817b0f1e2bc419d4e538c5a4e42714c0230fb2195c9094cbd8192293a5f4c18303752866739826693bf1adc6318a4f0db9270e14791848b0f16e41a780db03823e522bbd1711f7913ee1048078880701944e1860087930a5c0f1432b8d6e059e4c38a14814b1e949224023804602945dd8bc30d6e0cac5e6816716961c9c4168a151ffe2d820b3c54902ce32f46ea8023014a2eec5e1832b13be1ee40a6884f102213ec25984d114322f247f28bb1063e2d841c48bcd0e4e2e1c2bb8bb10e4e2e1c4158a1f114e286c6198a15198e2eec35b8abf14fa2bec3b08b331fc64a2c2c385ff20c2383445b88d117d24aec2b18bd7063a269406984030372114c1e483ee97d3106c5eb831d06362fea4efcbcd0be218343088dd517d10cae0b38cbd004602945e18549245e1ee42aa855713a649141cf832b20062ec20b3ccbd02ce3cf401180a50c1a277a2c3c7271056287c4538a1d139e286c6198abf14fa2bec23c876116664a2c7148c8b036e0e3c347858707dd322e7068bfd117e265c0d98e5297d31c9c5c3882b142a34f46638b61157e2bec5a5901d1c2e0e4c527855e93bf1c9c5e68b870be22d845dd8bc317d2277c5ba4be98e4e20ac5098bef0ec2222e9b98b328b0f0ee45f44167997a48b40118bb11786029464581671c060cac62e880910a90cae5a5872717762f245e6882d142a34dc3d68d3d14fa2bec5c38e61065617fc45b85870ec215de5ba84210aed161e5a58bbb157e29f459992f503ea106c2ae888b06520c4c449432b979a2f24393882d142a34dc5dd8e6116961eb450e89cf143630cc5ef8d3d198e1adc55f8a7d15f6161c80e832a9c0728344048fd682cf008c5e480a517762f0c35b8bcd157e29f457d87270be218343088c0d0c26181c5c3829f176220ac50a8a1b143a34dc69e8bdf1866273c73081671696105c2c3832b96ea1d8459992f503ea4a2c20d8e29065625ce35b8e0d17fa29044b98bfb132e3b3c31e900882cf1c9c0118b87179a20ac50a8cc702ce0e1415c8c2f2635059e0118bc3014a2eec1af8b87053e2f34393882b142a331c69b8e61063e380c35b81310296059c807876482cf0c7c393882b143e229c50e89cf143630cc14f835f157e29f457d84790ec22ccc9458e291d2e06dc0b383ef01820ecc7b24e979c1a2ff455088bf132e064c7674e298f8e1c242868ea29c0729f457d91dd141532f60118bce9917155c2aa89d3052e3d6c1c281a1028631fc85d49f38c0e213c481c80b25822fb2456c6e119163b5a33ec30d0d6e3624797448d85da0e0216dc94b069507f600c915c8047152439380a500461d840fe82db16e22edc5c18421178a2efc55b8a75126e08f42468b5d0cfa28b451589d91d8a31945549343113a072c3cd84491ffe07e44818f4117ad19f681c8b5c891b008c3b081fd05b62dc45e28bbf091a423c4f98f5e891b400c24642db83fa008c3b080a505b61c9c4158a1b1866153c96142db8e4e02940118761091a07f416d867d115a15245de8b6d126e2dfc4158a151a5a34dc70192b50f2e2d644428fe510ae2d0c1c4830f26aa44c2456c1fd0cfa22b43e28edd1426332474b48ad915a07f433e8727014a008c3b0848d05b6152449b8b811cda20ac50a8a131a6e332470182b113761e5c5c08a7115de17247339167175522b6011876103fa2dbc33e937d25f63b7233ec727014a008c3b0848d03fa0b6c49b823d197a2ef47868b6d0e4e15245368aeb16fe10844158a15143634dc6da8e030f2e1e6c5068b430b0e400c5d4867d20c2123c456935f009532f62468727014a008c3b081fd197a38a42a49029126e2bbc5388b811cda20ac50a8a1d1a6e273c70182b120062eac811879d0b0e27dc2ff88ba9c531c9c8148b6e997b123439380a500461d840fe82db126e15243b087270b9238a4801882b143636d465e87c5213a)) (q (ReplayFast.packedGroup 6 0x178c3d88e48a11f0ed48484cbd81a232f2839c0f9019245b2807c95106dd3c665958b2d0d7e4d2c58d4e038a4213326facbbd26e62cb2636cb91184a2c4a409c3ed07de0b3c0c08c6c8ff3137c985448996821adc5a1417d8d821b0c71b8ae5219216020a3c31522e5008e5c28e05169100860118147004212240be8bca8dcf4dcc5df4333889e0a669b98c35227d00860a387550ea6008c393848902fa008431786670cd2198c4158a131b060ccc3a987a107be42f414c417d8f6605f2010c1470912008c3a987550e4e1b9c40980210ff221aa409c80900411b9e3ec87a1213e15543c79385052e153c98c925b002a227c415898f006a27144ce8959089e088c50d8a13240e30cc5f78d831bf6064489f8711104a1b0c8c78f850a22230a0bec877102505de3ec87a102ee05f480a4489828e1b9c01184890f6630046048c0d058a1bd2645cb4f246e3eb2244d34f028f008c0a38edd09111d9660687bb1fd10f7e8e68c7f0286439a0a3c147004612242a78b9316ba2efc5db86b715e62adc53a876507be18bc5fcc3b515070c546d943df90ee3c641ef4765828e12242a78b9316ba2efc5db86b715e62adc53a83b3062a1d943178db292d70bb430785df15c11d9601188770766153c2a487270aba0e0c2f88c0d1aee2efc35b8b9317062d7418a8bd713c226bc4a18af3156e29d49928c9d1be9157643b82628913051c5e543df8e4e21c43e18d730e162dc41118761165d051e2ae84891916380c0a38bb882d311548c84147804615745fc86570912322c7018549028e24dc393896b0eca05a42f89327053e20ac50a8a1b143e34dc6638c33114e29e455d8af717822e14598932d07be1a4420d87c310e22a0c1d98ae923c222da4b5d07317f219ec2ae84891916380c2a48147126e1c9c2e4876112d5025e575809715a52fe62ae84891916380c2a4854f028e24dc393882b142a286c5098a1d1a6e30cc6c189cf17f21d84839900f177218bc8474e039aee3034701508f9f7e2e5453c8abb17822e145d78b31265a160c817928b1d22327407d8bfea01f41cc5fc87610a92008c2448c8b063e15740a38937201e2ee401187270a9e0d7c4158a1f114e284c6c18a1b186628546638d37172a29e455d8af717822e145d78b31265a4a2c7488691193a1f0c43883b323c22a82839c0230912322c2ae8147178e403e90b8d771819402600b801913693d062f89216991715743938c8b1dba008a4b5cb73105628544b58d3714f22bdc5c292db265a10843cd816308052fe6011855d17f23b7690b8c0d0f764ada748c79b141d31368078b6a8913008c43b8147126e31342a48edd0a9e2f1c5dc802310fe28744e78a1b18662f7c50a8d370ec221dc3938a7915762bdc5e08b85175e2e549968b312516088c387848908aa26142c8831715d22b9445b863d205d322e4198a1517722f045a4830d15053136011887710fe2fe60a389370e4e152476e8a151436284c69b8c331b06153c5e38b951d222eba476c8ed06831c3c1a08cd892e7059c416496b970a2dcc21083de8d532ebc5ca8d31162d15760118c4d17f2157432b86518c0e0e0a2aec023189a2fe40a3865108f21d847a0862f0cc61c9c4158a1317de285469e8549126e25cc8049073105628744e78fbf1426360c50d8c33142a34f46638d37126e2d5c5288a9316b22d6c5aa8b51169e1aa458e8b3526b240bc7308c9d0f364a2c4b5855d191525ce4158a1317de285469e8549126e17c4606829f1aee25cc839d31f270640e6187898492e720ac50e89cf1f7e284c6c18a1b18662f7c50a8cc71a6e24dc5ab8a5115262d645ad8b5516a24c745a78b1d166a40bc211841b203a32749458972a0530a745ed4651804631345fc87271056286c6198a15028e24dc3b2854f1e82199c3348f5b0ca2402414e8bd6a01f2ecc6fd8b8ca01330049138f3c9fcb2d645a88dfb1699194660687bb0ca13d6e3e187e7113e005c00a801924b627148f489b49e83008c6268bf9028e24dc1c18c0d1aee3c3614e89849d9f023c04886998fca0f64438438390d61fe460041698a86195c1c1929d0b72010434c807502d233725fcc14717f13a8e18a836e9d2f4a7c5944cb999722d7a748cbc1170a32745dc8e6115ee2aec53c8b7325b6298c2278d7308421e6c31e870f05ba058c5ff4e29a6e62ca2698c1b9116131360a3802310ee2fe676e8a15126e2d7c408c31517ad0eae1398d30828f008c0a38809075631fc0a190e70fb21e8c9a3886a875715240a387a30f2e0eaa354cb5716b21adc74843ab8e4e4d3499941478a92051a0bec2630cce15120bbc07500ee4e420a3c1770ec2008c3ec814702fa0eac0208c010ca33034308830925790eae3038ae082fb008c3ec8147098205dc3b087271056284c6c18b9516e6098c317817c84c71f64435414782ee1d84011872710ee20ac5098d8316e6051c017862f0cc62e540becdfb1781051e393826302ee1d84011882b142a331c3288877075620440a687d90d524a4c2aa8bf9217641cc0a3819b272205f4601c0c11ca62e125fcc02310ee4bba354c7d90d5119460bb876100461f645fc88770ca221c499a8c008ca321dc3ec872707aa0f5c85d882b1426360c3284bf980461f645fc878f052a4d1c0174bf987ae42ec9774af187aa28961eb8c6682ef098c01187271066) (ReplayFast.packedGroup 6 0x2b843038f091bd6220457087a310a2303490986071e120b0440d87dd10460b1441e883b06ae129413585e3047509960909213110209943038e83109e316c94e8bec9c07220482542658242220432882651c063c246f5c5bd107519f6421867d126e0a746f58a51159e2d645498b5116c218ec1e08db29c072204427885317da1ee42aa816d107a17bc66e83551c06024428a92609e1318443098c0d17da2144771c2c1191d37ae42180668cfb19f45d442658a9e0992647c8231f2e1512132c12124260a746f588810ca23b8c997904b242622041328f0900cd0996440884f10a62fb43dc855502da20f441d843f0bde33742e08c8f0a3a145413284aa9e1324dc2f88613181a2fb4184885110360e243e18f0916762cfc580900d16953c267848feb10bd3b8e5aa8b5116c2460c5814d2f96f62ddc59c8b0721f234bc7724deb8242304c43a886f05ea0f646f5819b0c0e1a546004e49864e4d2c49a4deb8242484c2ae84990ca221d441d883d182621bc17a83b30f8620a42e483d902fe412c77183550b7a39246f58b5916ae2cd458e83e322f710845a6504b8f621ecc6cf4deb926e0a746f58b4320962cea6f5c937053a4d2c4138935129637ac825931ea13b2ed45b78ec31659412e84e88271a86252c7144e499c922dfa771c29d0b82454c49b8565169e2d545a88b351a962c0a2b2d17b0aca3dac771838b25b62c3c5868b09158641cc9a589011342256c49a89511faa478478a904b20fd4b9e475813aa5b70e2c8488c1917153dae7b58b768243153c09052d9a6e62cc2969d373164d4af627686eea167081c85952b589ea1bba60cc0cf18312a0e5ad863b1ff10486090865115064af45ca8bc1110e4ad49608b73162e4b0c963c3e716614af6541888716922e545c28bc10242194495a92bd21f743ec15a52bd96be0e2c5e392bd0d7e2c5c19992bb8b764aea961c20d06a242ca960c5bb06a6211295fc1e51dad464e35891930bdd0ad63d086ef0de24c4415a52bd861e37bc49a8cd90d7e2f1a95dc35510894ade3db86eea56b221c82fc5b710752a0e5af8bc1172a2a0c5e792ad26a62a9451689451b0e160422a845715ee2aec53c83151cf12a0e82f812118a21f9c3f28a8318cd417e5c28b9517822ebc55d8a7916be048436585c916920c3c95a8bcf255a4d4c5528a2d145622646c38901129e17fc03586c10d8641fc057905ea56b2f045d781210ca22d7c5a4838b172a2e146898cf510f62f1c43786bf19720ecc49a8d4b1e6e2c5c0f285550b7a275a954c7a10dde1bc4988820f040e46028c3c3c11b1543ee3d086ef0de24c44105820123012b1667a887b15893cb610389d69e574b9c450879289cb2dec5bb8b8716722c1c1dd90fb09ca355a511c353144536261aa8a22950721ec3288c510fce344c44782390aae1554043820717ea4b4c0f14121950604842d0865118e904865c28b9516be2a0c3288f2b172a2ee45e0888702422dcc18a81758d6e3622090c8870b6e211409081749e572f045dc8b5f1506194443e883b0b763cb458b4e71862a39c2301c4430a56129a090c8870a862f4c3558121230e12bc202860282eb221c2a186b30d5605d499381c3011e0234795882310421e9c3fb4f2d85260ecc18a86b71c8136266c48f2c9a932db42de8b1095072a0c43d886f0ca2153c1d98d13126e2d7c5e08b8517722e5418a88ff104e30cc4a58f2d184a4dcc6a452a1862a306c9b9528d862a2f5c4a1815e95072f042a78a829fb73f6c5524f2d8d6e23fc61384210e5647a494686dd0f863cb20b5c0b902d6038a5ffc355108114160dc83bb12be2734516910507e2141434783cf17ca0e341c782d50a622ffa94fcc2f066d489e5e79353261945c675a8b169e731adc79c4a8396be29e455d8af717722f3c5ca92ad0d6e4d4c5414e49969e2df45bb86b71c9119f65d38bb1167e2c9c5d5872d0cf927ce3998b288ca31524072c02122e227cc43a865100421d7c072448f9b6a123a635cb4316722d042b58b36870731ac76b40e5a44e45c401089f3182621d443782f50eba126402b83830c260f64703819b0aae039494f8839262d4a7e41f81250b814a760b6817319ba17bc28a86b093e700843a889f2a26336643d88dd493e700848b89131110627ca898c54f00421d7c010875d244e44c45ac8bc317662cac5a192ab129948b65ab8b4117762df45d390e5161d44c68b88021110244c44f9c9f3245944c601091711102489c393913112dd4a4e58f841f166d44c635b932b2262019c2f88b51169a2d54570844f0c7614a4792524596962dd47a18b32a2634cac0338b51169e2d348988b54a44f00848b89213910235dc606923ca3ff4b9461a8dea9ae736246b94eff876a3bfa8cac1ef102546465af8b85179e2ebc58b8b49231f4d4c848402380462c5a784cb871e122c626b3cd670e1145ce2108b74a01300548045171978200843a88bb90d6e1d743af854f22db0ccc5ca412f81be0d4c2da812ea2cf3b241a542db9c5e03cc16d89b6a2bb2c8c59d830f1d8544f6210913c9b17113c6c5513d80920f2c77851318c763a9a873c3cb169d43265cb87c5172142f681a8b4aa1772dbc3e28b74a1472e043e28b8686672d7c5b983331661427e18a8b5ea13b23fc4138c33129635cc7dd4e4996c60ccc59047b18f7a184442745e3981a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dac2b2cf1b10c113965dd8bc90ea243ea11dc6550cb21afc18f83ff04761e845e3423b8b6e221c3ae88450a8608ec41186f1002e0afc12f821087ff1adc5dc43338f4208ea120c0e500e2195c31782411eda2d62120c0e500e2195c1208b5116c20c7c5af86071106213c42982c9075205cc1998b4d0f2e2d3c70187a316ae14a45f5433391060ffa120c0e500e2195c31782411106181c429831f109e0b241d481730f2e0c3c70187a306660ffc2728b9716ca2e3486483bb08421cac4328da1145913964918bd7124a28ac6fd8b7521760eec43243ff8b6e245a199c30f170e428c740424181ca01c432b862f0ac908ee443875d0a8636fa0eccdef161d05de183933880e3039431785c900e220940bb8aaf17522dfc5368b8f16b208ec1c5886917864d545528715145a28ac6c3894f06ce16041b7836d07fe429c86581d9200108ee5e081778d6e05dc5ab8e0316bd05de0bb86bf0d6e0c7c1208e03126e25bc3af823a84830c7c12080670ebe0ccc49d8bb921f62f1a120cb4f16ee2dec5c3806709ca0eec49d8d8b16c505de12086690cce18bc4348b5f10f61afc35b8fab02ee1f9c68482e717721d44841893f904224fc40d417790f6005400c801713a205dc4da486990f6380c49b87d915c21e8c434886c9f572e5458b838b15d9090633486670d6e4b245be82411a9714bc684407181ca01c45ac862f1a963db64ff8bc29a972e3c3348667113e2d641c5830f17522f045bf8d090766352c5888e031a724cec5d98b2b1d862db27a6ce05163134be6b28b188483005400c82409a1321ec3f3886c993f28a46849372927716f402887631f5619dc0d3819d1ed919f600a8019002e27122f1c3551e99090600b8a0880e30394317831f04822d445af8b4f16aa22047018b571276178c581867d1fca2d344d784210e563a9c69b80708bc72d545a78b6111020c7c83d85f115c20a742f1493b96ae2d7c333866922ee49c41d98d4b16064cec69c8b4d08424e3233ece030eba08ec33e452f8f424b7a120c0e50c5e0c7c12080670a5e34e42b2c9ff179d14be1878a831fd63632199d227175d09060728c9f0cce19a443d82410ea2380c67a883d172a34bc2de8355066509060728c9f061e18bc18f856526764cf469c8241171a107e5b2838b22b90906317830f193e199c334933d061e0e2c20f8aab174e31345b58a6915ce2ca438a89af136626dc2278733198e34f46da8c33114e0c941ee91210e1e3e047068011048214bc45f441f90f6350c20f85f10c22184c6068ea70a8a2fb458f8c0914520b0449d881f18663d6a20fcd43063e213c570841f0f2e2754949842119554cf65ca920d16e5107e18f884f15c21e5c20f8f18a66b0e2c1878def14522bfa2b2c38b061e17242b2934b26691596187831f2696256c7c083b50ac934be1878baf162e319c1c58d410fce3b4a64fcb851c062ddc3178c9f1a5e2e1c99e8ec715494cf6440831f16fa019c3af884316c608ec85191e8993f327c701c7511c05327e5bb862f16fa34bc99d8b63089e34e45908a29193e24d269cc8811a714cee3ae85bd19e934be18f83b51a5d277e80e89dea6731d7c40d5335926a4cd20bbd08302ed4cde22a89b0a66b37bc5864477997e1c142c240e588ee04845df933501ca1adc99b40e588ee4cd409080e5266f34345db40e588ee4cd40908b5d17262e0c5df80e50c0e0e2c187888502ea33645b889350a8637bc35585b916294cd60908bcaa6670ee483f532f81a2158223bc121063e2f2c2e4812116ba4c345d68b830aba11da4d1c72d13451e263978788a02b1e8480a41518036054260cc30d1831240e4048902a4af1cec92b51538ea6454a8f4c72b23d13e363d18c0083b715240ed44c18fd2130436d8d5110d619b47c65299910a35dc66b923ca4031fa443e886b0cae197c43681a91f1b020c392808505da1e5496f84ed224d3bc61a380fb01f24a62520c72d14812a867438aa09a431444690468181321a02768c72b1de1268e76889a28137026c7c64ff3807a3fca2f6c8250bd90546900815092331cb448c496388ae258a481c0691205475e03b91d68e2b17fc38a40938e66024a767c8771d9d08863968220a65b184c7eb4f6580ee3d9293ec01f24f94a2e35f928a9c3b17cc70e51f38e8e47ca737c30d1cdd4c962be86cea63b0d7c99751f589aa47d253bc40714ed01a61648068a3730ee40d991b8a62f03442ff856099ff1ea4378468183661a0467f52db8c7a47e60d9868881ef4b6c8fc800701ee42026f6c6b71bd94c3653a8ab7177e2e0c5d68b93168e2f34843830f07160eec5528a2d145628c46c38901129e273c1b386c10d864c3c81790cb214e4002985c7c904524b2a97ac63b1ebd11de090865110ee2efc5e286bf168e0c3c5c98bd7135e4d2c49a895b07162bcc55b8a75064e3cdc83580c925ea4c942f88477176e4bee3d9884e88ef17f4187838b064e03248358f37145207dc0f790611c1a24b45fd847708aa19fc2c052f583ca2bcc55b8411149e2edc3d986f6a5df1e849c252db8e523f548fc904713bd4a7614e8900a1234df45b48b3721222c127efc3bb17ca3f7c83f5183926e2f5a784c443048d37ae5bb8e71160d2a0e5cb8b6116320c5460d8e708bc72d645aa8a8316a1129628e84ae84cb10847dd412182421944132823b9102) (q (ReplayFast.packedGroup 6 0x5a65dc8a79179e4ab457b8abb178e36447fc879b0f3228b45158a311b0e273c2c0902f02d126fe18c8892885b20a40728001085a029614b88b1252a1f6c00b8149070a029486949b997822ee45e789e3166110b62ab882901ca0004909842c91631f7414a9294885b15547b3808921f9047641480e5000204743a8849f10f62b14020842d1116155424d87b100f2133410380172642050c33485ee89371ed47a3442d90f61d4467a855520e21f6424d9014856b081c1e4411d90520394000811d056a1d44445842d003e081c5fa807526420e740a1904907020a441f0808f099a4b5a216c88b085a1ec2445c073041e2fd23d8d0d300f2050c9b6442d8f6a1bbc21693028dff14fc25542b590520394000875120e21e848e686f1040e0ad406385551e910ad6219842d0aae27f44e989c5230e26e20a6c75925850476898839f0f62045c08e88470c2626fc091c55723b104761cf8a0d00061ef43df8143209234547c4829107c206a40478cdc822f1ea44df86f5029a1bc2000c0010dfe2e52000c88b0002380c5e040019052039444580011c06045c3e1849f10f631440209344822f20a4072888b0002380c3e18bcf25e61e8497791cd0f1a1e3c633855707fd000615a8a2d000220a40728d97253a2ec2076d1690535000641480e501da45c441480e5111603b43d88001022e4924186844f0f622cc41f38223162e1c444f389e90ea233d424f887b124a252c020883d1bf60d14633811d024618bc1d98f50822f20a4072888b01da1ec40008b730eae21ec99d80d586ae20f2000c001105203948b88001056a28b47278b4a8003222c15a8a2d000211e453d875921f500060009001111620a407280ed01aa488c0dc80cf01e622c47c688e117de360c08b858481db0ad451680ed0dff380c44541178dfe15fc65f400191161d6415a8a2d000211e470a85c119ea045a70ad0a314f7380c0764001905203944459001056a28b400080d5022f393c7018bce81db2f3c9568ed481ab1ec46c48b72800308f49449293019e06e470a89a1135631a46c188e9000a29ec88f800101aa045c076804f11562fec36183110e16072c7104e15a52638542088e0320e22f3c97a8bc6a527393c58c52898f6224ea87dccf510f6178c2e04a7b88aa29ea0f8c8ab1c1a01340f88252856b222c9499289056a4004445882901ca1ec48b890fb24914a7624f887b008245740fe52498e4e2cc443d8733107a2dcc913d33b06ad488e24f887b0082457471e42b591164a4c80082b51b8a222c6858e03249141c63a88774856b20a407291711052039444587b1244e3b14838875126760ad491150719052039444590010f6241c2913c88b244e4a4e7018b48a44f489c944c88b2002380c6e28d0b2493361c4a28af7179e4ab42c0845708aa3db2913d001111620a407287b121f645c624f887b008243448aec66922670f5c43750fba0e2428e43d85e2a0e323948385083861a37ba838cb17019e1aa2800d0011115366691b80e68f6321d46cc87b1245d40067018b849f5706cc3464f8d81aa44cc2c14f6d861a0f0477844a3909e128c4284bff82924b849c9496b8b7a1d8c5ff488b90520394445876591021d947eb488b969225ac4454f67898e1f6c2aa8c590115222e5dc8bc10d6e222c5e74f1b90c221741d987c31aa91a06340868895071d747b34a25997a0c924b5c82901ca24ee24f887b00824d1443d849f144a21ba445cb95178229e455d8af7255a0f041868db287ff132414b8086866703ec07c8be0848324ec120833311160ffc5e0488b910644c21ffc88b0d7e048432a875107fe4aa45e3488b824219543a883ff258645b21ffc8870b6e150c422907122810cce120896b0482484c1ff81210cae18bc7ed888715060c549608bd70ebe250c44542418242195c32a86590c5e2d0c86882410d6e1afc2448333168909060908657169618bc7ed40e584822d740728b93179a421c5df8963154a28b44a28d870b0211541dd8bbf15e629d418a8ef081cb09040728b47179636fe43b8d77181a36869448c009a9706e40db80d297f337142b049ff93c244fa434c5bd161d090607289ff01ca24ec12080e5024218bc4348bf924262e54412931d14f22bdc55d8bcf154a258c9248a2c97f32d24701848890d31afc090862f0cce19a44348bf90d7e0ffc6d08b911a96496a6d0c87b0ea232946d08d4b1d122c4a6d0ce891c792fe62448b451a964342120c0e5048227fe5a1896ba4262f02120c0e5048224ee59a921316bd09060728240893b3a2458742e1919a034a120c1210c5e090417092131696333494e8a2c85c318bc24e896b12762f3c1708b3092d74c745ca8baf179e362c5b9449d972a45c45e74241824218bc33386690482484c5268acb151e2cec8688d0907660a746d94241824218bc5ca8a7915ee2aec5fc40e580e20394120865716ba2efc317849d0d6e2edc6868bca893b27fc5e6424180e22efc12086bf178a1adc5db8b5d01ca0c7c2e4930d1c362f2c3d4849d181a3e32272cbef1b0648fc7098581044e2b92120c07117262d740728bbf061e2adc5798a750c5e0ed46d9423b92d649c2038c0e500e208ec12043338666139211dc23b0c0e220c7018ae1126d08ee5e0862f0cae0c7c35b86bf047613962728da10ea243ec9a88b910aca2dba6d0d357171a) (ReplayFast.packedGroup 6 0x48e00088871496050411680c72006048c17382ed02ee22c412f85411016434c824933f03ca24dc5c28bc1179e2cc4111889c84bf000480180c7045a292c0a08887024622c4936819f8f2e067a0cbc5bb032d0946869837700d213b42f7419f979e4bcc12f41779efa206c8699049230a01cc16341238002067c8698541024618bc0bb872704a224dc143cb9517822f3c5b992f31e4d05de000819f21a6150444392c102ed067e1c0837f0286052c51c91d882ef067c048808d0002221c33d882110320b8c0bb898284df27cc5d94251852a1e3c0bbcc7f02860e1a091c08d110e070c9938287060a207c17b80691ee208da063c141149600048018887056e09bc11680c71006048c1f085570386181430490d3085a4ae2091c803011e05dc3fb819b014a09442aa883521a6021c4e19326818f00045258141045a400c15b826f0e4e14dc2a0853b1016048c1f080150032005c92d867d113e49a406383c1260e2742091d0d302920ffc1c286091472048a29bc8870a6e0f842ab81e30386207c3028609264e0b1e16392b88a6f221c29b819b106a1acc3028609264e16ec41c85572572080c51d45378292078c1c09169070e207c1ce932718164e621ffc1490aae4e6470f83ff0f1d070e0e185bb0d550ade32a865918cd09be0a08a4b0002400c443822d04de0f840478149056e1fdc2aa80a526310ade930854121a60e1476f82bd264e182c3e0426f8002221c11692c10282292c801855703c609bc0bb91870a763e5c3ed81c3231a4c9c0718f6484df3df440d90d3018e1f048c682c723b1097e5ca8b8517822ee45f58b72845b0504000900314963b520f1c30b056e0b041bf4177811e2ffc3fb41418002221c3af92bb00aa050431786550cb205dc18381e306a22114137869705e620820f1c001110e1d7c95d81410c5e195432c8177060e01540f1851b10421a5c41d41e3860e1d7c801888710761a5c12f882082ef496c33e889f24d20f042b241418002221c3af92bb00aa0504183817706a209bc11692ea82ef0504183808d0002221c3af92bb00aa292c80185370766146c94881771efa09ac163932700f21f040a181e28a6f050400090030d4e050c29b893b24460dfa29bc3070002221c3af92bb00aa14da353d223070d14de0bb825f811a02441778af5070e0dfc29b826a82830004443888f0002221c3af92bb200605041f08c670a76070c304932706123e5c15e893b06fd05063af8001110e023c0a486a7033605043fb825f087a1ac440c882105864c9a21ec5410d3e387a12fc75f18e9050600086a707660524443875f2576400c0a087a7264e078e542860a8283000435385550002221c3af92bb1496400c41d883d02820c2412f8259264e155c9cc931907fe078a0a0c0010aaa10f47c583b30292221c40d88230d3e4c640a08385150b0e245ca8b851692306458b46a78292023c443875f2576155c5ff81070fee06ac41d86a30d4e369470f84ed1031292e00088870ea2292c32a8659150a359c8c391311b7a146c17382ed1ac2206c3db90489b7b3a0c0a1816b19da3d9403c85411b7a3582741c381070e434c1718d609acf41c40004aed803e406a542c0011496196432a87512006221c95d805518ce0c1c6b08e8302862a141c4848c950b00048018a4b0cb219544438751257605346338a850c5e359c5c38b9716962bb458c4d6787824be2542c7a12399292e3a88001110e2a1452580910a760f842ab8d6720e2070c3028609264e43ec06a4d678a761d4444392bb038618249938ced06123e5a0e1c6b1032e070c0b983809497000454290031ace41c48b891871496181430493270aae43ea525c8870aae292c7b382072325488e2ab8291232715540444a4ba1a60e742a08a4aa30f496c33e889f1c7a0f9c4b45171a0e244c63a8888701a941c63a888870b7620ea6b3c0011ace1d4444392bb00aa319c1838d611d0618240a18cdc9d070c1c3a88ced00f205dc1058af504d5359e4439071262215546e984390a821aac2dd9192950b1d440008887011e023441d8a851d061fdc304869f19da2062542d0710aaa2ffc9888dd325ad260e5ca8bc115ee2aec5b98bc725e6319c5988b17089e1afc166873300922a146b38f2513ce140c32789831a2143f649a8ed6a1f7083c95c50a380620fba848cb9517822dcc9638b169d0705249cc8e1f26224af24d6c3551359128e44186071d06128c1d1922f09e6312435886ab273216ec0e14f598b4a3d6280ad2d316a9400696c8b5e9f731d7c7014f9f80ce45da7b3d1d9028612327a8d39d16f9123624683849e93208c40c82e906153d1e1e093149dab2e145dc8b7308424aba6c0c881179d22765dc8b73178e1cac6328d81113900062a780009c9f08640f2826a9c2b06e458b4e0386aa3ee2670c3531f712b161e0834694f72d545bd8b0d167e0e2c6f749fda20a2c024e2d091169926e698a8a849313082c378493b85920ec2216ca3906fd04767cf8a38800304740009213172905a66e289010abe0c6418b8ce0823b0004909882901ca24ec0b4811d0002484c2168bcf25e626e20b4c001242612ec0b48b84897721ec44741698002484c5e08001242610b408e85c9175e24dc5dc816914f22f3c9568abb178e364497989631ff228b45158dc51b0e27ac7ea85810ef6115425d8ae91311))) (q (q (ReplayFast.packedGroup 6 0xed407c84e483db152431787e70cc61a9c01081eb01ca21dc6df82911a8611e450a8a13143a273c7df85e10d7e1ec40f68d830b02115422b911f198e342c5f78d37059a35a40a38b349ad340bc35f934b1f562d5a3d8cb3f26962d522f0ca1516862d64187904b23050a469648b4f20722ce20f6cfef0f6635a20f5c5e1179617843318b950a9217846a186a7004218bc0f58291105e2e1450a8a13143a34dc6638d83139e342c2c08583223e3efc49b82cd178e2f045d78bb9205e1ca4730872908ae03e407d8bdd15ca2ff43cd81ec852319a4333849b11160a443d841eb905e1a9c2f085490c5e2e1450a8cc71a16284c6c18581223e28744e78fbf175e160c5f78d4308f20b345e38b4917821afc38a845708aa452c07c80fb187207aa8a5c45508ae0c4c1888ae517f64b6c0d989950bfa45fa7d5c7291cc21eb40328bfd133e2f742998faaa2632ea43978b68a25735845b687351765350e33186a70a9218bc89580e51a861a9c01087e70cce21dc49f82e7185144ae2f08bcb105e17843538a131b06198c3178a628bc30f542f09216a1f722445ca47199426297c65c46a78e323e6c6ec85570d4d42ee35c89848e33198c33486670e324baa20fc41f167536ae7448afe917b25146c383451b5616020f6c1ed1cf509e661b8b5483d707ac5728bdd04f242ea0f5c457198e1c5491f80f915ca2f7445e81eb217741845fe9071a3c61a12832c6b9269534961c48ed6988f1d3c69245e1981a1784623504997522da46fd8b8aa02f023404885652501203640682e30f1d3fae8fe882c94ff014453f4fcb8b66452a7d0c05104d53e6e3a380209f2f1f7c3a3871e9f1720bc5e54f7d80a245027b8c3ff168109a61ad82689e3b1d6c78e4f678e824ada148d0d305213d3626f84d90d09297e5e386b917710ffe52f83fe9dbf1bc440e82e311413b662ae8bca9d1b083c8324e838d824cda6dec3d5268109c6184820904e1280602a826a8fab28043ea4da597822e545b98bc71ac23b626b3cb4320fe2d62102c2050de13586394872f16d5350e5e08b9516e6113c448c891105d30f64738c3d23e10a4600b829125ba0dfa66ec34f238d32463f48c91099211c44fd808305d61b6c404878e9923211454c82ed0db53186298901698a734f49748bb898171cd439b8b1e97ff08c493b4af9872a226a253c463094d2bc60db83ee95834c6c1cd82b907092a1643d8fca95071f7c6284a4b8d7244aa51dc6670cd200624d6c5b5135927ce1da917693cb16d41ab49c38b6a46ba4c1d16d178124ee98f8b58813f113c11180f3013e44fa3b2c7450ec91fb63f68fa0916311c4163489d969e2d345ab8b5b08424a3a422c7ed0f291fde1bb87f710f6457241ac14910170f5c04680ec8fef0ddc038874510f6127c02087658fbe47da38cc01f002e11c43fa8ac0824304845a046b386a628da353c7f50112118c38d469b87aa435234bc7f308d61c6a332cdd9002d10f651c838486ef01ac03887450eca0b941bb8dd9002e1964332814903521acc1c342e58a46149c38d40ed81da0e1a0cbc2e905ca1c72052c6970d3620ea035c06b00e202943a288870fc214ec15b882110320b0c99386b10d56065c2f743ff971a3b945874251972e2d2c7728b1883b33d345c3412196fa0c140ec40a580d601c43a28887014a0ddc00d801f1bb2005c0a4854f107a20ec2db85bb087a0484238872103c20e141c3819b06ae1ac430290d2814b221c3a28e2d0aaa153c0524233851e1e9c3c740a5907616dc238406b80e21d1411983771bb24ac405280710e8a0ddc6ec801f0eca08cc1d9835f0aca05242a786a70fee11c41ff880b21a60e6c12884d10a7e0c2c0358719103901ae1c4831f03921c743e1806a9017006c1c281df23b201d49908cdc87ff006c1a881ff07fd1fde18f81c90e8a0d7c38d8c570e421f0c0f083850712434c268806b979e217c5168a311466361c4e788a7255a2ebc5ca8a7915ee2aec5c28b3100d640bc2c083ed01f20bfc1808aa11c1a11445fd46a786ee08cc3b280710e8a15942a78149014a1a9c1c286b383c214dc39046a79f36337432ac075192102961bb876500e21d1411983b3014a1f5c716871d088608642a78b95255a2d242c08ead1c250a2e14583848c1715542ab80428acb0b1c0418c530e3908ce2a7876500e21d1411987e10e3614de22184a387622f3a220cb771b222dea1d8d2ad175e3a345ca42338eca155c038874506ee007c6ec8233002e1f5c0a4916907020e1c0ef81e10e4211c41d8807502f633721d8c3b107fe0d4c216c107038e06aa1ffca8313c90dde2ab80710e8a1554021c043008a1c82182c30d16810bde5c38b7516962ccc58c889517750bbe35c924484671c7411981e1088247da163c72115ea1c6a090c74d08e2315c09042b78a42147438d42938bde337427492bc824311c4021872080e3000403886570242128c149887d00822bc2143c35318c109be3b1835515f1097e2278e38848342ec5b6422d910e1d7c95d40718a9e01c20e1c19b0d6501c60008071033f16dc3ae8c7482ef1afc3be40c7861a3faa038c0011052031c03882408283350c1378b6a82472e345b58bb326ce2ca2063c0012006221c52580c7011a08b409187dd05de0bd4174893706fe434c2a08605038618bc0a08727050d0506443819f1045) (ReplayFast.packedGroup 6 0x41fa11dc7b7103900862a7802083d708bc6534033a02a2ea2010c021028e00cc76c40cb998e34f4512855e8067032c010823b25a200ca065c54903d608ec2e48b95170a032c5e082a9175d0abe18a8dec85532d7c4178a151426287c663894f17de360c4538d0b20ca40e43d88315076a28d474391e1068e08a41138bdd01f2347c1b5909a819707ac11d80210196051c94087e910d60ecc2aa82a90e3a08645af8361105d0aa63f487470e922024238878f13f60a4e0f082348477008411d87ef098e3164978423b84760f5c0f580cb18cd08ee0a38495004107ae0a3855d0041047635c909881cb22dc7068893148603e48a8402181ca2f2c0728323052203945ca80e50646008411d811d105e284c5f7835f028e17245e38bc1052610b43988b3105520ecc97881c903d608a4709834b169203cc6b441eb8d9620bc5098d8320ca2bdc5d7872f03d61cc459886bf0f6240e450a8cc71a16287c4538a1d1a6a2fbc4f58bdd055e24744b390610d52158c8fa919f09ca33743bf8b490dfa384a0f5c6bf105e28546638d0b143a273c5098bef143630cc831855f055e08a43e4871306960d1422a857f01f207aa157c82f142a331c50f88a723c2284c6c187b120722f7446782ae885b1afc4178a131b062ebc3d8903915ee419450a8cc71a16287c4538a1b186627ac1af81470b924c2c5ee891d12ce0aa41d9842d0ac24b3483091f525e2467c0e4878109cb317c15283ec885b20bc50a8cc7143e229c8f08a131b0640e43d88a1b18664c2c5ee88cf0d7e0abe4178a15198e342c5098d83130a164418b830d15ca4a6a154c7e510e50a4e065814718ce20d40a483d7070e0e0414981df02f62fd208ec82f1426360c8328a15198e342c50f88a7143630cc69b8bc1126e0d7c0a38af7175e2f1c5dc90390f621ca4730930b17ba22fc64882af169204743f28873076647841f68aa105521e6c73d411d97721ca449b80cb028e319c41a814907ae006c1c08387073a04740f0842d10e621bc3e188070d2236947d08b308647039419187df16be0c544178a130e322fbc6d880bc864703945ca81470fbe21cc1eb83b30a92039406583230e4e47dc34b85e1246602f44178a1317de13922f0c0cb0fbe051c43983d70e4e47dc39390051c9e4bc2191c0e5202e2f1c2a4882b14262fbc11d81470fbe21cc1eb83b301960c8c39e9233017a47dc34b84e5843225047098b171692337479682348647051c3ef887307ae0d7c0658baf105628546638d0b143e229c5098d8317de34dc1d98af714be2ee463387b11cc213f48f084e51182330455492cd0562418444d8bdd12ae17847bc83ed06460e622f0c8bb12120c5c1868f8b03f1139621091f316e503de15c829a81cb13942a480f71dba039207bc4e50a9217845c08a7115662bbc5d58b91177a36fc010882f168a2854509830d1a6e331c69e8bef1b064c5c81c8edd16b6412c51a8e6f176a08a407b45e189ca3b740a386510bc21afc6df8f0ca09721dc82545e190ee36fc2f0882ea1ab1afc2f4503988ae40e284cc30d1309419601e80390b0a2a7a521c8bf17f603e452150398c72160280bc03d0072481c54f4fab802a006400b91772012434483289d09f172a8450582ff07d93c6621087351cda4b340f28ef181820d0a727c22f238938ce21092cc9c3734c45834d4396e210845db4be396f62f8c5d340cb828e152406580710fea3142334cc331ab9199e5bf88e716f9032e06586672131032e3338bcb0cd2152433385c91a862e145e0857d059a2bdc53c8abb175e2d7c18a83b5105e28545098a1f198e253c5f78d83114e39c451a83470f62478411380f915ca43ec31c88bf1172032c4788e0d06d7432c1b54d6999ba2c5a6a1c14707aa1f9c4394c919cc21eb498b8bfc855f20ac50a8cc71a16477c70682b3055e39ea51dcbf5041601e23d8c63d23d919a6333857d0122051c86a869b0fea0bc42aa92410cd21c647c54669a1aa0bc40468091202e356c6484667828e198e3f391a289cb051c794436b871a0fb4150836a819722e4469882f142a34f466380630bfa418c06580d30396385a0bec38d17f9051e2a486670cd2051c0be876500e107b639f82c682fb19a4333814702fa319a0f5c3171e9a00320bec1470cce19a40f5889f1c3607f433386690cc6496c00b8a3b002a263c4ac80350c5e20bc5098d830b06160422b84551b7e43444178a1317de0c3477880fb01f228546c183bd02fa2f5a0f5c1470cd2199c3ef8084828f07ac0a381ed1a110f7e3a687ec83db152403887f10cd2199c33182f105da15944fd87950e9638ca0a3c5490cc613940f6862f03d60f7c0728b85172a2d7c5e090fb007a115c22a882f142a284c50e8cc717de273c6858fbf028d07b60f681ea89cb07ac0f68bcb03d6139422181ed0cc61a9e31790fa89cb1fc433486670cc638b45588c90847715245c241ed8fe221dc11d41eb8cce15243f381eb00e2342443d874505e20b9c63c871f127e125c6e441eb8cc6152435380211a8607ac07281ed172a15245bb8b51171e36fc59d829d071620bc1da90c1142a284c8fd8b091a7a2fbc78c80511c2e384c1838e4e83db1a9c331854903d603940f68291905e284c5e08bc70d7e32e20f6c6a70cc615240f580e5059a18bc6df882f142607b46c18a7115de2ef45ad8b450b06)) (q (ReplayFast.packedGroup 6 0x3ebc7448b97062a3f6c6c69085145a1f5c4a285e08d533ebc3518b1916062c345878b0916160c546c88ce9145a1ae445e87d71625156607186b30ce6156458b467380d62eba2acc6a3172a2f3c31d8f691aad038e03582790e8a038c1a98e5d06fb2f3c5ca8baf0d4618ec6ab8a2d1b0e16042218e2d14be3f6c5af40e380d609e43a285c1016a34345ca86a317720df42218e2d179e18ec6ab8a2d1b0e4c149b786b901c501ae94c806a8a372e345918b65210a1ce44ed406b8e8a221c41d85ad1d0a01ac00f91b708864b0463782790b6e0df65b98b1716622e145ca8bb91c8a012471787392042122a035c745110e20ec2db8e8518de06f40358a810e8a221c7428c6f107616dc0de91b6865f0e141bf81a10a350b261d9837f0d4506f6238925501220df2035c745110e3a1403591b681c71a8c18a88271202252c51684a304323cc438f406b8e8a38b4443883d107616b47428c6f2582006c083871b0e421f7c3f08af5043206f4164832f0cb201ac1ed80e306760e2497184cd0ab204c433986a3878245aa339c4a31286253c7518b5e8ab319642f786a30355128e7d68ebf0695038e0b580e302e206aa197c745110e20ec2d6801b18de156216dca9117110b26164833b074a37542a08f4885930cbc071817910ad06f63ef87c30e8a221c41d85ad0b6e3a1463792c104f21e5c3fe82c920062fb43dc8dd50c3a06f419d86b1018218bc16d83af972e2c647448b6085b70b6c5bb8b071d6a2d3a16dc2db263a219451689450a6d0b6e5ab8b4d163a2d6c35c84210e723802164c01b231a476416483af06ee156213cc74505b6007c103901904f23f643fd883b094616dc2d689d6894709e47ec87df0e8a0b6c859801f040e40643fd86730f661f0c3da83531ad22f3c25180c107824ab43548d1711c119ce82088b513ad128e19d931b1b2e0e2451988a71b4909e622184a3110e09e2251c74505b6081c379814d1bb2007c41d849313ae410492a847106fb1f84930427985b6081c80c87b50f661d14859835317ea376400f887b0ff602f410c81e104f2151c56a427986fa0384467833b263643cc1c48d8d145a28cc4a288a71b4a09e21bec6f30822275c9198bcf175e343c1bb931b027e2f4c7d780c106fa0ecc4308a2d1462371447289cf0ace386c6de42db894633bc23684a319de10147858ceb0e8a1bbc3fd80bd046a0864440887b088636fc443883722260d4c33982db00d636e4687cd8117290b6e5e782db172933be3a28fd91a8636c241bcceb110e1d142518e1f1b7e170441b887b1102007478586ef1b62015c67687fb01b602f411a808d021204940d6855517a63ebc687868919de272270fc42b08c63c2c6d84dbf8a96128a6decb091d6e2e2a675c4a30e8a3a142068db085b733ac58583c105b533ae32285811b0e33aa6dccb97163245ac16d4d81962e4d4c16d4537a63a3eb2251c745029a360429b883b1b6236e42d885b709263fb42514db9a4aa11c46dc82352389128e3a2814d0a6e36c4221883b194a36042e084971b7208d46ad84a29b73065c6e445378e8a053429b8db1a36a3f626d2cb17220a2d7a29bc8871102360443d85369b2b024418541ed9fb21f840f64d818e8a154c021437d873a0df2051c85f145a28c46e289cf0ace2de458381b9014535a65c58fd90fbe2ec43a28d430e4208643f187c3078208d48598353161a03cc8b3885e9a87223c3fd91649a1f1d1420286ef0f662eba686c83b110e02d45d74a899b1a0f045448a2c99df33246c68bce99832cfc1e08e1899731d7c44090409923158c0678b191a722f3a62fc735105931263d98ef8889b11242268be097a72e8c5d785f317092bbe39a8bda9567214442783a119ad2a863638bd6951b3b9472c8d30948701a48264a258e9a20f2266c2b7099919de35b8e7a8ce319c4010867693a713e43124465803e07fc8598db9002e04242328afc93a317cc484c6311211255e17f83b72219242650a8a13143a331c6c189cf0abe167434284111e11233e07088cf0676081c2a5854d13a5233e03a8dd5179d20d618582e305ce0dfa341c1f519aa1a0c06480d123591eae6c0883a8e27397403846578be63b82272cc5d0ff62152228c22b121a244471b807f0c7211442c041858f561bd41078207230213ac03c4183830a060c1a34495970e45cc5dd40419a862e0a010c5490042195c24a804084c71e9c546881a8083008432b804109ca098a331c20f0de10a463a1916480831394020829082ab06040aa90f48523198c148938f09ca1c4c5e547b79606420c59a477f8032005400b89d08d331dc41b646638a9e139414880210cae1edc331808f0d31198e27286630f6e2d7c148877f0042195c5e38bc10d7e2e546338cb9062a284c5eb89431ce220c458b872f037e2f4c5b947b789ca198c148915d0082319a3bfc0210cae33ba331c713052200843318edd1a1e34346df889f20123eac3948c828e3316e435547138042195c437860703424b5c6248e1e8cc7008432b8f288bc336541a2455d9f0e0bd443542918042195c27286510aba17841488bca8ca31fd443545e18042195c331455d89ca008432b8dbc89cb21fc01041478ea61512010c1470042152424aca8300e110b649c8ed686d74c848ec4361881611c2016cb77169e3dac0168dea86473ff406942a9929e) (ReplayFast.packedGroup 6 0x40244c98e3d066626b44ce433382ea005400b80190a8e496c0228765201207b444f844f0ea20e0c9348333227e279c4928e9522ad0cce1118733089e006400b8015131e256401a88250d861afc36091cb0efe251c4a487a117be30cc49286f10e22161491d81e521120cca4c9c1750a8e264c92d476582ea151c92d87651c7a264e1c1926902ea006400b801501e6280c2a483630c8a043c7448d87133628b48018f0103f91d964c981750b6a31e444f86b702ea16d42a3925b18f2227c227838324d20f044e18d1d12d24344111913f186a384a1c1c17508f2006400b80150eca21ec2a3889f24b6113c5018c5d222a0e24868830d1b7226d439586b71b7a38f44e18969227e07d41c14dbd88f238bc07989b3136e30cc4a58f5b1da60d1a6dcc87b222a1d443d98cf5107a213c2d685b51a46187c1ab8309191d34a63188ee089df46f45eb41759a52006400b801509de26d40ba8745113e1adc3af896914121084501849924b6113c14c899b07c610f48684d29802e006400a8a0902ea1d14038836309de26d444f86b70ebe25a49348a03110234a42f88fd72542266a694c4210032005c00a86931e7207f418a8cea82eb05d44c9c88118cd1a4e7608f0082eb1a4c0ba888f21a105d64c983630032005c00a84ef136a28242108d29113e1adc1868a0502ea17cc92d8c6f03f934a600b8019002a011404087209327005c00c8015008a020439080708d27006400b8015008a1a4c4c991b700e11a4e00c8017002a13bc4da89690e72282421084791a5207f446785f30f86157c4d08cc918d23c0493487650d26227a694c017003200544b48a032006266c6948da5a5324342694c3150032005c00a84ef136a282444a838b1c7a34a42dd8c79113d13be00c84790ea2369486892c318ce1d4444087b30dde10e427780771e91369600b8019002a36942f88a0311024bea6d8c4390ddd369600b8019002a282402281ed113e1d4450188810f6636941868827140a001420886f703ca34944284da58f66006435f86ef0efe374c5704da18be618c46f24d81844603cc75e8ead197d350e2db8d429ad3185c5704d438eba3702687c38b1a5134363d98c0099df01cc14790be99d7400c4cd4cd386a20df2339ccd313b601c41bb9191211a334c4ed8377232219cc03849db93b62eba669cbaf0a8e19ec41b44658b3e11a42ca41018b4e01441a78103020211940224cc3a13e3d12467c93f119e4982630cb75166e156c33d8b05138a0ddc5b385f30c6a41ea122c0cd0ac102d612280b49807014c2584af589ea0cec99085790c492b5625b87c70ef52a06034817b0dea13d42038fc100f1255e56f802115f5233e2a2807706151ace58788cf17350df60358a851cba0df45d784810a9e1aca470c27f06d905f61c7817c8d672a1472e806b255a0df2240cbcf0c6a2e8a1bece5d06fa2e1424082791cba1d14889824500d62ebc5ca8ce10b4a2c5c72281b90d1219e666989cc890309e472e837d0e8a2a14122806b0cf21acc5d78b85179e2ee45b98e450abe26844d38cc71992360c4a98c2713962a942c0868516be110c24087f71c5a2e8c52f8bc710ba17443b586dc8cf33974542806b0afa19e245ecb0d1ce22d521bed1130b3646fc72e8a8500d620da122c06b048a0d4472e874519860df42cd854f17a50df612283511cba1d1466184bb00d609e445e85b517a61fdc1be40438aaa155c021822f1b2522f6035824509760d4472e8837972a19e658b8bcf255a255a282c63b1ed23642122c5f100d61d1433c8505048a0084542887b21620d4c8208b1716622ebc5d18b73172a06e477b804901e644d2122c5f10cf21414035883722260d4c45e8b171662151c5e781b907824ab45ca8d1701e6355c4ad88e1145a0fc408a8945048a0d2a4abc3c11ed2218245ec06b0a0a2eba41bc06b0be219e428285b50b3616c458b8b31175e2f3c9568b9516e60f040dc804901e6345c7a946798be201ac07186730a0b220491e41b1960e2e1c5a78fcd16f1038e2f8802110f636845e940b581c619cc05a85a504f210f4909874519c215f403581b1164e2c345bd8ba71b9a2d545f180490e720c542ac8a05134e1ae46da8bab0cf2122a0d8c1b116322c1c5878b0b160a20dc78041b1837206c45408b86836306c45d28aa314c22e6c56f8b5316ce415c28241b183721a8c45e81b08d53332478041b194fa2afc57d8b3316c2370c5ba84950092157c4d389ab198e2f7c6da88e9114e272c81390a512ae499c0d88c608ce71d140718ce100d619cc35489db97a6276a540c8bd16f1276e58b8bcf1746233e0dc88bd8c6a3bbc78046a98a9e038a2accb7b17c6157a071c06b04f2038c3fb8faf087a2f4c2ac86a917622c345bd86b31b1a2f8c76046a98ab2038c3fb8279087a01ac5e98faf0d522e345bb8b09172e1acc6c68b65106f415c51646a984f2038c3fb806b1f5e10f42ac8bcf1b222c5c51889cf145a361c6e2806b17a609e41a986b300ae160c34480e9035a300c092455981c61fdc13c843d00d62f4c7d7855903721a244e48cc91dc236345cb443d91023f5c1cf885117da4c840b7843c8ab301ac07187f71f5e2e2c5d88b99078235946c38a2d00dd038e03582790e8a038c359855924263ebc354865717163a245aa46578d523ebc351883716a22d3c32b8b52906f)))) (q (q (q (ReplayFast.packedGroup 6 0x21e40ed403f8102005c00c8015008a0854804826f113e05d49c7882f0eaa287c4538a1317de085480490d1041a005c00c8015030e2824076898f007e2564040826d04d60d3c17c8e3d07e206bc2a3925b01e619d4114834a84df1d0c390421598ce005c00c8015030e28241dc926902ea4e3c365802106c600fc0408877222a317410a826f1a46185c16081fd04d620bc3a487611426227c33e8d830b96151c92d426f877249a400c8017002a061c5048877222a43441868175271e2b8485d877e844b4d2c39a8c82830f0ee49348017003200540108363030e280c2f981fd1b4a05d49c7882f143e229c5098bef142a34f466383b924d200841b181870be607f42fd85f901da08f400c8017002a263c4ac8035061a384c70c8f15116e241c11283290ac6072c0fd8a4f084203e433e833324b508961dc926900420d8c0c385fb0032005c00a8959131e17e40768175271e20bc50a8d3d143e229c1868f1517fa24b447c8a1317de38642f9823d019e2fa48ea83f0830f006400a8017044a266c18a83b924d200841b18175271e061c076898f12b200d44178a151426331c4b28bd717de157c31685d50ba209bc1fd8fad0966135444f81d70d6e1afc7e790090efe0a7c3d49180844b05d49c78187077249a40108363047a006400b801512b200d41af8225061a0c6418b9063105e030450a8a1d198e259469a855f08ee17542e889b502ae0fe42108ae9112e2fec47788d3115604e4069804f035e062408a4225803208948688175271e061c00b801520c620bc0608a151426331c6c1855f08ee26d4210867d14060e7c9768e3d1aca3a644ce4477a1a208341a18c66844b319c0ba938f077249a440b83b924d205d49c7818700420d8c0768019002e00544ac8035044a1dfc43b87d900421e8c4368dd718120dd430742258d7e24044138923140a2f5c4de894b19be28542e88e13203a20c447384b507f2089c397800c830f005c00c801514060ee4934802106c605d49c780ed131e2564831882f142a284c6638bef0abe061c4cd83d9234e0c547d6819101522f5c13783fb113e30c4321863324b648e40fe418782ea4e3c4178a1f114e284c5f78a151a7a418c06080170032005450180ed06be11dc1f783ed02b6061c1128efd1dae43441cf929925da07f40dc8e3c844b0ee4934802106c6331c2af896501da006400b8015131e256401a8509044a383445b88eb117e3f847bc83f915d114261dc926900420d8c00c8017002a263c4ac86430a1218cc92d8fe103fa23c4199889b083a19f223bc35f02ea4e3c4178a1f114e418c0608017003200545018993077249a4010836302ea4e3c8318161105e2854663855f14262fbc0768019002e00544c78959006a11dc20e82250cfa190c319899da4b60ccc0fe499387120ee493480ed053e0e5415590d107e24bb471e81b903fa21e466b8852844b331c2af8965072213542ec8fe1015606344778d1f11262f745748225068911de8318161105e2854663855f14262fbc4c78959006a282c706830d1c26105c5eb81d707f62fea076cc6708ee05d49c780170032005407683e58d9e2822076c175271e0ee4934847724b60ecc91c8021105e28744e781fd06c617cc07683e524421a22076c3b924d200841b18175271e27cc23b925b076648e4076882f142a331c0fe85f30abe10442b08d3d0032005c00a830d131e00d419280cb03ca402437a80030f7e1ea41d18f6e88ef0ecc1dc92690042006400b8015140611dc4f980eda1a200540768d150f46053c0b78a0c88ef0ef41df83b924d20c340ba938f08ee205e44f826f130911de1dc92690032005c00a830d02ea4e3c0108363131e256401a882f142a284c5eb8bef1b061b043618c8d17ba38dc07c847681db005c00a90d101da053c039839d1edd1d9632281590b020ff425e43b98772319a33acd8317de30940798319062e2b942c243b9895a284c5f78cc9143630cc1dc81fd078219d444f929921a2384c70c87650dfa1c0c38383408ecb006400b801517ca33aa33ac3c1095a284c66480170032005402280810e923c4c38f44ad82ea20bc9c743b982ea4e3c4178a131992363400c8017002a18ec31a921b24b50bee2f982fa870734ec0678ca28667005c00c8015008a00fc2cf82a98a8640fa137c01700320054022808113f61c843bf87430d7226d20cac749148d03c609a81af0772191c07882a9032905d60ba85470ce905d600b8019002a0ccc8ab8019002e005419981750cfa1d7401f80450b6212b421a8d4303fa42c493484af0a56496c1378f01145a28c46c389cf1dee295c71e8a030be204bc4408fd71f3d0cce92d801700320054022803f02ea19f46a181fd14120ccc2de8e3d0a0a49a401083630be634a2199c017003200545048045007e05d433e8d4303fa1d7457e84af03da14ac0388cf506c649a42f98cbb1e0109be0ba867d0eba005c00c8015008a00fc04083330cea496c1c18e3d0b7a210c1378817095d19d60ba867d0eba005c00c8015008a00fc6a18dff010231c42d280710b2a33d433a4383802e006400a83331412011401f81750cfa350c0fe850524d2008425d83631b424342199c01700320054022803f02ea19f46a181fd0eba16c48588547095e49a492d852b078218ec4b58e3d0372345c74f41758032005c00a81750eca) (ReplayFast.packedGroup 6 0x26bc4db8d8710762594474894b139a170469881151c7648fc8a8868708f2030c02788ab11d622fc09c84ff0ba51a768d884990d3a2dec5bc8b07170e43ac780469d893246c44e1857d0d3a2a9c5328ae317322cfc5868bb1061a0f0437489a119922fbc4a98cd910ca33048e5920b0ba2075c7c290cc8d3b318499483c11b1a28b45188a331b8a239449c8945139e229c522902f20463efc34481b903662c041868e19203a3c5434e80fc93bf331c4ef85610f2e3c0c06549df9a6e331c4ef4a5b967e2e2c6f28b0c948f0f5c1ea8014946b19b400a49f38fee188c4f98b7b16f218d43188b8709322dda4f9c62f0fee188c4f9886b10de0bd41eb8c41002927ce3fb8623008a3ebc4f98ba517622d2c8d88b1914134044501c9ab000a270c2f88b1900aa26b484181e5071221443cb89c316ea1d7c3d98bbb0ad62f0c501822f24c5280e13587ff0e3927ce3fb86231f5e270c02285f1014618d43258649154e29945718b3f07820c3437489a113562fbc0028e191c26086469c875f161a01544d6908301d607941c4905d04d621445d487ff22151ba62b0855f019e2f8c2f18b0c81473ebc59e8b9913862d9c3208aa315be29841e0830d1a722c2c06781b91a820e241cb839510a21e8c3d98b9f0d66108467880a30a621ba24e1c76318f526d659b8dfb167526b61868e20933b36344cdcbc316664dcc5b0499396422df45bf86b70e5a1b7a4c7c29707090f363e883cd10bd25663608bd691f321fc7d4489f8a9a152c04384351e39171e00a823506f5155e27691270b8d15565b4863516e9022e5dd8ba70c6a2e6a044c5570aaa021e043808b011200523c2c6451d69171e3c2871a895715ec2a385c680eb227c5e787d70e9201d440d830910321e3c3c684e700f2450c38d8981265a449a03ac8f90e921f5c4ac87a30f1a450c38d82b7045e102c03a898f00ee24b412d9263095611c24c7c74912b21e8c3eb878d22861c6c117807504322f3403c8cef16c225a618a8cf7146901d603a860b224d12ae5cb87a30f1a2f3403c929709d2139c7d78eaf0955256647c8888925b1f5c3d2881d09ce1e3247cc8f9110a2f3a47cc7d70e9223e438e49078f4a150440c48f991f20c243a487d7179e1e8c66b878f0f1a206442b898109ce48ba47cc7490fae206c44fc7a3179d205e2dd8c7683b32e5c0ec8c1f1a5d20563f187e100291e267c287cb1185195e35c86b716264804588408590b23ebc13e830d063e36345168939120229ec35b80850e8a195a3bfcb591ce22c423adcb0916462d945bb889517191b26335866d08d2311c00a42699f4209a233ec31516a119d610c8e468c5b1f7c84542a98b72014415445998f6635ea2b8c219017911860378c9b021d040623081008abb38dc1fb85628a4f1d6c66e40358cda19ac01a4509807200ec65f42df90ba0b7c43044ef9566000c30e83a310a512b63229378893b1ea423bc84f0dde0fee27a8d9e87cb214c30e81d087732c945148b9a86d7220c3d18ae10c361874303885119ae0aec55687db13221e4a1b1c88306672b8466b87a310a20aec60242bd928a240435b8e9684fb2e3424e8b5684db4b44436852710dd07f66918571248d01164408044830f1084582408596222f0c5c78505175101161cf8853010a0114010860d06ed02161cf885110a613e4656801b0102074403c8f890172475a040c07302f2296a022c39f10a2214c27c8cad14ce0af4691807906d605e40ef8a5a807f364c206872080332d345b28e891609005e32d855c802b02149348017003200540228035113e02044fd803f12d205d49c78f970fbe19f47ec92ff0e7626d44188a15198e280c43b818721a248f488a85f1184628220c3c73b12e5021601a889f095a284c6648d970f86021201ac175271e00fc4b48731030e49a44198a1f114e284c5f78cc9143630cc50a8cc7002e006400a8045131e256401a8dff04460f04902834b2396209418c8d8d04da217c387862f0afe06443e8925b17ba22e42ca8e3711ba11241fb80fd0cfa16642cf8a0903fa157c886830120c109b66b787cf0a1a1c420c3c175271e00fc4b48731106228546338019002e00540c389b50d6e13bc69b8175271e006400b8015030e26d401f89690e6209b43cb8c6303ca21dc91e932117d909b600c8017002a061c4da803f12d205d49c7914914262fbc1368175271e00fc4b480150032005c9b9899b073e0d0c50688a9018217c48318a0884db005c0c3803f04260e9460441878032005c00a8a0304da061c137c39f1de9061e00b8019002a061c504802106c600fc4b48175271e1cc413781fd0be623042088a0310562854868830d140e1dfc3d4827d0dea132c03b821084fb1ea4364426f84da005c00c80152006280a136c019002a005c4cd8175271e00fc40a8968830f061c633421594262fbc1118a1b18661cc4385882506920d140c786c10e22441c6c18bdf0f1203cc07c8ae517f6447413e4187807e25a40ba938f0e62006400b80151066284c5f79373244a266a076ccc720dd00fe00b8019002a01140408215201209bc44f8175271e20bc01f8175271e005c00c8015030e0f9201fca1317de00fc0768e13044e08a470c8d83142a0ee49348019002e005418682152012061c504802106c6263c4ac923f191a03e45728c390b3a40dc0fe8a030efe)) (q (ReplayFast.packedGroup 6 0x20624b87bb0f4611dc4408c4f1a4609043ff8081093221b4435826505ce19c418580c304d9020624b87bb1a46303423b87a3189e028c1d780c3010234e404243af88ee125c3d187bb189e30340518d23048201a43cb8881075e02042f8851b107624dc7d786530b9e2d2a329c93717ae27842e78b41168a2c6c5a1872d1e5d173e5eb89af0b9e2df46268f3b10d1173e47f8c270b9e17ac4c945cf9246337c47f8c271c0a281421085cf0ca635222e7caff0b7a2c7a28dc83505390ebe24b87bb0482065c18542f7a1562d0206acb3b16ee2c248428f3a8147220441d85a9010222d424b87bb1a46303423b87a3189e17c417b80d501461a7206ac881107616a404080d4814717c4061829d01450bde44088b508ee2d2c5d88b87174a2c6450482f68483125c3dd8d23181a11dc3d18c4f0be2220441d8081048234e4061829d0a3602142d2869d01462d2c5c3849514063242051c47701162204051863517562dec5f186b91409028e0518b78810b3ebc63d8085075d146e24b87a30f7630346918477189e0904061808111020a7469c85f10f2e126464182ef04ca1f0c3ef893717ae209c47f890111c6250c4d789cb000a24a44f789bd148a29ec206862f186a21bc1d9834718da0b6c75f877b0b9e41fa206d30526de469c3be803905b6378c04e80990d0d099643681a910d509060408881107a0904913826485df005433887e718a1099644082411906103404084970f7611dc3d18c4f00d22fb43cb893f0fce005424c84771a4617c46358141181a22041868ad904ca2dfc5be85dd1641099649b85f105de21bc1eb851b17ae28147e2894304c90bbe31781a905de146a641cf991881146e0a0893717ae209c44e8943135e001428d8fbb1bf624ea56ccd2307660ed444e82ef82de0e02120c4970f4611dc2068081110220ec3dd8d23181a313c2f88797190603542d48faf05de31ac7a8830d078224dc73a8ad9140a10841204c83910220ec41e8af98b7a0d5a4cecb61061e2d2a472cb1b163a2bfc8728b20911f16942be8bab167e2c9c5b48dcf14962d52206c081110220f424b87bb1a46303420683568d671ae4636440d907616a483e840c85df2ccc5dd8b871792370c177440d8d66007c20691b68d67239478291b68103220441d84970f76348c60684770f46313c0348bed0f2e01144478ca50d66126404046b38be202d404085a50ab24c840f286b3062a2d82359c141126e3d444ce86b3174d267636f8cd513aa10845f78fba8ab324dc3518923104e337c4a585591336267431a8af91739267649b899c81033c14040499d9202209c516894b133928061e592fc8d3f2e3c3228b9c8c1744e45cd42bd853a24e415e893a89e308b450044979102213c428817b107a20ec27880791baa0b04411869f191e16f42d88497158600043058c5706ad13c6440817b00ee186c30f84f11e92030c44783a888ef1ecc3a8888108ed0fee1fd884e98f72d2c5808b3d166a1e1459d449b8ea6126a638c42f0de9319e3618bd703aa1c3a0c3c187160d311e30b8e6493a7214c4e98850986b2cec7e4863b00422d2a60fcd550aa52c3606d90ce95f330845924af5803e3cb2576c3a700052ba63ac8e849587213c7f88850952330d49654a8d8616207252dca5b074a0e9c0018a8c94b721e452d4a8d99ae294a543caf510a927e64fc879e94cf008443c8624830b32b43d48fbd1952003c0bd818494b7214442987bf19ad198e3df866293e7376c7a449798922455232fc65f12f1270e43e883a92f3198400a496d8b962dea472c47124aa354a0d3c523034e0052441c01f1b251f768e287211b264bdc57647db8fb61f7400a48438e5a22dc81d919a883338dc20c8bfc84d31d8413445dd861a194c2ee8c208f570c5460d8fac8f2b1e3c29087928ec715442a787158f1e1e5427684ca8e27031c6c645538aa6154404346e990d621b466781a90029188e2c085850c622a422e9d22f1102187c7eb44ff8b6a0d4c06f812a86fb1d8c1be8b870b6232821bec7630ba62d2c27f8bb10ab60df41aa87ab163216940678b97151a03cc3518f8d0fee3eba1bec55b0e263d643b185d309fe3ebc1be45d38ec60d4472d437d8ab60df4038876309fe174c44088428ba72e945d885f30ab64ca227fc88320bd0df62ad8a25146e220c5d8837d265217cc3898ba4893b2dec5aa8ba9062a3ce2061c7f70c46220406141a1870a0dfc0d083e083b34b6c342813909fe25e2061c7f70c4601142f889f30ebe1a7406181d9167e2e2c1868a5b06aa210c5128b691752412475389af174e281c24e8baa83b3030c3fb85f10c4601144f9869d0ebe08f42e985f10fee188c02281d9167641ec58441d98fee188c02285f103b22c0459e850501e63bdc0dc8b4b135e26dc6c38cf512ca23a44e685c1022a1a1c23c8715009e2d1445789990ba2134c25b853283b31fdc31185f106be20a41868de5215a2c2c5618a870dd2076441d85c10e2a2c4c8a98b0f0d72248c66f8925203a1ec435c8923140a336466f8927084624d42b093170baa32f409c832515f223c238ac7a30fb2214440c853f245d1ba61868f010d261c545448a2d1456226420d80f91b0e10844b645d38fee34e431140c38fee17c4311804513e61a743af823d06be2ce45bc8d3916ee0c345bd8ad715362c1c7b58d650372) (ReplayFast.packedGroup 6 0x2e7449d83b5071624d4657895319b20db449b827315c21e8c3c985f124d5041e040875f020e113c35b913f04be2c6a091cb3d07722d4a083c9e7124a37ea00cc0810e8a1d743af872708ee00645bb8b7d16c62c845bf93610446113c33489b2803322040838fd70be202043ae80850032042c3a2875f0e4e11dc0918a9714aa2dac59b8b1f15a62db418683e30d6e28f421181f507ba41ac19489df0192245442141239102041c7eb85f101021d743a2875f0e4e11dc0a08a6915562b9c5a0830516522e345d98c4d089e26bc4d989b71b0a331c69e8db51866252c068912107ba048c61688b6828322040838fd70be202043ae90030e8a1d7c39384210abe26844d389ab1b06309c6da800520ca025c0a08dfb136a0f8c5914141810235fc21080850e8a1d7c393888116862cac1868fd307ba1e5c34184d11585041e04087450eba1d7c3938477053a041c16d814116a22d341d78b588283050412082db053a0fac35b83af083d0fae210829d16862cac49d83b5071624d47618c81195e24dc3cb836d0fb2438a1d7c6b72419041e04087450eba1d7c23b82db08ee02043af8745010a0df435182bd145a21944a8827d0eba09040a0829d0842041c1f583af27190fae040874506d640d21d7c25f14da2bac5578b9d165624ec6b3838b126a04d409b836d1d86360c80582d924762f72083c37d0282108413e82bd145a1a8c083825f173a04845d4437d96962eec5b08b33193e2f0a16dcb2916ae31345d98ead26e509f65c6826b96a22cec5918c9f171d09065b58b37169a2c7c64f8b6c82832df45a78b2116fe327c59c408581021d142a48070803302043af8357110220fc040875d0e8a1d7c23b81410b82400c00c827d053a02141208b01160e2c0c57f8d0f1621090614e827d1aca26bc69e893b0d6e027c6d58b1c828302043ae87450ebe1c9c23b88810b5a07e40a0826d05de09943e187d904fa09ac1da91ff1b5609047448c9f162107e644085d318b905060338f7a814b02d40518141014a2d5a0a0c0b501461a8c0a08b7516c22c6424a8b33178606c60248ed0828302948bd80a516aa04862f98692814b24dc35187ab062a46842f98558814705045d28b9b16ce2c945858b5316f244f45ce40858eb62cea040c0851102020491e883d10762be40908881107620f40428497010248f47eb87a30f2e11dc05183570b7616a40528b4b17762f245b08b7514962cca052c29d08ee220413682ef04ca1f0c3ef89370282336447f8bd7113a24d46198943076a24ec97281231f762fac64540a38242220441d8085092e02044298389247a3f5c3d1879708ee21640d880a50b42223c2d481f9245a239439c80a316722e045258b4e8147108465589dd000a229c0518f9d266a2c0a0fcc9c516c502960d88881010248f404284970f4611dc090885910763f5c3cb81f90b7625bc14e82db014a336459b8b4d1fce2c7a16dc2f70d7201f45ad40a597ae28ac05284410e72392a0fcc881107a020491e808506ad06c642c888101023f5c351416d87762d4a090c0851102020491e883d13ca20ea083cb3d01ab01bc59d40a5964e355c59140a3967e27f459a4085892e2fb4440808110a63f5c04286a30f4620ec69c923d02e60e240a98477014a168469985ad0146041c49a40a38d460a743cb8c7d0242028c0d88901104e248c47f895112962494613836d04a237ac83280d503ca0734151890112a20db41b788271296257c11e87970f560d1c6368219031202bc27882f9101e0fac35880990c5e466c73a8dfd0f12243c92640a5892e220404088531fae021435187a31a7220ec91e829d071211dc05285a50b620df4083895b126a29ec05181b1220a3f6c31d8b08820f0a745f78cd90d663dc2052c49717da220404088531fae021435183db0f4620ec69c923d053a08f40b9816d0712054c3cb8477014a17042be8107126e36745358015036224d45f78347068a03a410c81ab0b1a1c820d8c2f702421ae45898def1701041e14e8827000a048408386f90d460a744808827124623fc4a880051296337c6138a7b01460d1c1a2836f06da02bc0c481d305ae08ac48689111a3e241446f90cb01fa17240d880d520220a8c0fc4107853a01c4413892311d2001466f8a4514f606c40838b37160a2b4c31441079246337c210855f1bfa17cc3958b9c81ab1b8c79b8fd0814b125c5f688810102214c7eb80850d460f6c3d18d39247a0a740b9816d08ee152465c8faf0cde152c2a68087020e06ac06a8937014a09aa06ace4f11610296480882712461eac516894b124a08641288c6d110628049b84085910234e4040923d1fae125c5f6885302e60e243d1879708ee008424c826d014a0bbc042826521621f0c3ff87df00aa24dc13583b501a909ae59a8b5116ae2d645aa8b53169a18c412f40d5853a0352120cb3b167e3f247448b0081ab240441387ab12a227b447480051296469c10c803b06de0db45228c6d05b609ac0e9877b04f6079425c84b51f9e3cdc56540a5814a1a5462840a58cbe029475440c3a4e2197c621408589320084440826d053a11dc17782650f861f7c49b8827000a252c0518deb076a0a74413800514f6252c04285f3167a0b6c70c40a38f6e2d3a042c29d104e001453d88e9148a248c492894b120227b44e689bd01aa188c1a3857f0819))) (q (q (ReplayFast.packedGroup 6 0x34f44a58123005e02043af84770eba015c0228547025e0064317874503f22204322863106fa00cc628861724c900be0458045005e0214040875d0ebe1c9c23b888116fa2d8c5bc8b210d6e027c5bb849911662e1c59c81411b31027e227913f0532279c5a78925200625b2045c02f01021d145bf81f90eba2db423b80450ebe015c2a3812f01c600bc040874516fe0114042875d0ebe015c23b812f0d3e0062022c02f01021d14440808b008a44545bf40458116220488a808b008a00bc040875d0ebe11dc5be8b6316422c1c5a792370d6e0c5404f87ab16ee126412f408b805e02043ae87450ebe1c9c04580a303f22d8c5908b7f160e2ce42f592370d6e01241868c4a814700bc04280810eba1d140518b6d16fe151c00c869f01c7085c5e140a3853a022c01780810eba1d7c39386b701c62d8c5908b070bd648dc05140e381021d742a3808b0d6e0a743af80e3163e2c8c8d48afe81c702043ae854701161adc14e822301c62d9458280f318360d22071c54701161adc14e80e31602027c59d40e38102022c35b829d0e4e07d40718c9f1605038e11180a38092312a045c02f01021d743a2875f08ee2d045948b6b17662df458785471b022e32017c55b010a02043ae87450ebe11dc440808b0932028c017810704da085c94c80e304420bbc0d8826508421f0c2af89a1140a31a45f7867d23d21dfa083c02f011612642ad80810eba1d7c23b8881200610f42e08357107d00be045849901021d7c23b8107200610f400c862f005e31041eb82ee820f028c0458107042d088604280810e8a11dc440893715c21e8c3ec89710f19085e24c80810e8a1d7c393847700320a743178c511a261f0c49b8cd904fa24d46b9893a820f028c04584990ab60214040875d0e8a1d7c393847711020a1c071826d05de09943e187d9126e06c4210855f140a19f44d0810718d247a45ce41b19f8a0b6a083c55b0842127450286311e4e0c545ac40a3811602043ae87450ebe11dc5b58b1f16da1adc05192a1169902961da87aa814702043ae849916ca02145b3875f08ee400c21e8b690c620062045c08501021d740458b6716ea028c58280a516d215542f981b918c21a2402289c9169a332473f40a581021d7c3ae808b0e8a11dc05240a381021d7404587450ebe11dc05180a5a0064a6412040a381021d74042808b16ce2dd43a284770ebe22045b485550be6028c21e810681472da45b68b6b0d6e2c7c52a8b4d04822a944598a2d14622d946c38ec51202273c7d88221063a0c6c340408b810a02043a28881011601140528b9d174a05b405188b325322e246c58b988147021402280810e8a1d7c2ad875d08ee220405140a581164a6404580450d4609ac10b842101021d143af8881014a2ccc5e18b6103622c62052c08b008a02142ad826b110202043a2821708421d743af8477014a3ef42f88121093909ae0458217008a0214040875d0e8a1c9c44088b325323ebc1358b9717862d8418a83ae84d709ac5d48b8b0d6e113c75384ad0be23ef45d5426b8be6308c4d08cc91b0639fc7f24217808a021404087450ebe11dc5dd8bb316ae2e6c7148945145a3c0494c8ba68117021404087450ebe1c9c23b801907d6022c7d7900306fa191413e408b88ee0204393875f0e8a02141f580191102022c5368b4317662abc5958bc307820c34210826b03ea192c31a938d057a24ec1c58951126a22b41b78bef0d7604dc1dc408b88ee0204393875f0e8a02141f580190c5e220410b8b41060a2ca40458bbb200616841e084bf057a2d5c41f8bb512a20e2c1ab8ae106da187413990bf10061f6c0df8eba842f1adc040875f042e2d2c58d86350782088c59f87ab06d7400c59a421781021d7c35b84210e8a1d743938477061a085c5248ac71666192431a83c1104e248c593894b1252400c1a2938d07163bfc1b5909d089212e44654217861a088c0a091cb042d0fae5cd8b25173a2e9459e830d044605048e543e3971a2d945918b8f16a24dcc0a091151675097e8738b868033021404087450ebe1c9c23b88810032126412f8b4116522e6c5d98bbb044612fc1e08e13176a251457087a3145a2144780886502f62e9c3e18cd705762ab212fc88108ee02043af87450eba006424c810704be2d0c5958bc304d625345ac43b9878215f49028e190066168441f889706ae23746e5426b81021d140428b9d200607e45d4826b16fd097e00c849904be0ee435b80810ebe1d1400c84990eba11dc389899b03f2125410b43b9910211dc040875f0e8a1d74083808516962c6c59e9373166a400c0fc8b3f167209ae210812084bf1adc040874500321264042875f0e4e251c4a28c33145a097c5a58b3d27163c0481a836b167d097e440847701021d7c3a2875d003212640838945145a126404280810ebe1c9c0a08b2516660f0478088650f8a2c9c1b58b2c8283251c6198bdf128634dc35b8223227e07d4894847f218d041e5b58b37163e2db45ba830d03ea088c1e091cb0bba250c3cb8d3d1bee214200cc0810eba1d143af8477003207e414e810716d62db47dd86b71835041e00c81f9010a02043a2875f08ee22040838b2916ae2e345cd8bb31c52113c4a48299124a24dc2e58ae10c2e2e9a083c01903f202043a2875f04d600640fc829d01021d14042875f08ee22040838b4316b2) (ReplayFast.packedGroup 6 0x1f7c38e82f10e36110c00c8113093e0a7490085a10b5a16ec01683d906ae0ecc6c78c1917290d5e59d82f701e62032089c04b093e11042d085b70b7621f46d392d106ae025e39f87df194e246c12b92f70de5012e2d0880f093e11041d985a10b6e16ec43e804b012e250c4d7801902262ba4998411382262c7c57f8ebd1655044e3508564812f012c24f856508820ecc2d685b70b7621f404b8b6d16fe2c440898b2b15d22d0c0ccc38b1831044e0798315009230944a48d350226033c5a18a5b1781025e025849f0aca11042db85bb012e0c545eb86bf106a229458940978f424b7c32f8d128097127c2b285b70b76012c5b58bb3161e113c4528e2e809719ec2d085bb0b6e127c2b2883900961adc18a884310e2460a025c94312fe26bc4f0846d0c5e344c41a804b1ce22c12025d11f08da1adc227872b0b0a1f3c04b8c9d0322230c68888af089e0c540cc8e2f009521c6689862f08d9210e4d7849f1022159224fc44110fa0f541eb865f187e0052220c49f08812106202901a8fbb404c3ee483596de3af4589480d904e45e44a584431ec511062208019178e20d4406883980322f0241ac8350b4216dc2dd887d0d7e21044348923104e210c492894b107221c457f8ebd163d21c600c85651d0a0ed49984869862a1592421c6f912462494236862f10e21f0c41e87270ebe35cc58f48418aca1fc635f92a0893f21f424f87f0906b1684407c0191729203643e87ffa4861fc632f886e8fdf20ac2278a1b142630cc6c188ec8f9f1c3c16e87088f7f0f14851417590f6127c09181748f6f19ac51a47898a863e8a3adc30d147a420a3a5c87f0e0b333c32f886a8ddb229c8cf46e38fbe30aa359c81501061c7a34fcec91b5d1a7618b8aa08d2b2f542a946938c9e3a3a343cbd31d4d1a0e32f88708d030c541f545398e8e14e440c467586123e8a337c6850d1213746a346699ade1f3c47d44db910a35a220cc06309c6136c20c8fd3254d198632583c510c1021626080848ca70d548f346238b5a31da30cc5b11f8d08460ee82108c1716b42f5c75118e907460e88a431f7917762da88408b9f2094382834884db21ec82040c396b600640618b5d10f24a642a1829d04da197c3f385cf16ae174c1f58b1c8ba71d8475445cf8ea63fba136d299166a3ca41968b58818700645ae929910f22d6c59a85cf04da0a740618f290ab21f7c3308b1d01060fac05e8b568b9f2d345ad8b590d7e1cbc4b945c18ff245822c5c51105aa22fa213c4271eea14ca2c4ce63040e10f22bfc65d02061192018c64100621a222b3c1610acd0ca618980c90651159600c8b5e8ab33ca43a4805904da0dda20cd00b0dbe1b740f78418878f0c544498e3711860f1c470447b88f6157a2aac87510d900be35b802e87c7009c1f14551872634821d8c85907610416066810488db15f423641418e7205022a6d35d14f5152e18690728a37007c93d44ff8d7e2b52021c54f008513c63f486ec85d30ba440644bf8fae2ae205accd30169053e3f4878c81b30084779408781b2021a0a2c145010d035e06b80868297052c04340bf817e021a05dc0bb010d02e605c8086814f029c043401d803a053a00dc01b029d12b6598925716e5129e0d686ac893b17cc8fc441d8bf21074460449981ba186421a857a892f2e8c5d78631172912565d19331162e465c5ca447787822f3a0bac035226605d2239ce15175d11b69b885831bf603cc582444190fa21bc43687f10cbd10f62a6854b010d10363f6840c883f10ac253440d802a1fac37643eb8e6e3cd20ccc6bf140e27fa084c05709fe0d4c2da8edb033215342a3810887c717542e8815707f22fda0e8c8530c4207421dcc30d03ea336487e43af861a07d484a437d8e9611a46a787210f8619d21bbc1a90ac90d8e2f984210e7237a2182cba9200e2ec2177c8150e3d0b6e2d68836857b0f045a5426b8a7212ba12fc54900e2097c1aa8a3700e2153c3a6804284bf00841bb807104be09ac3a6801918de4642135c02106ee00641358bce853316dc63b426b84d62c5a13ec71d04b22082135ca5f16be4a345ca425f99a601c2120c46d0e3508861aa8a24842f48ac69187bf1fd10466178823881c7038c7dc801902322ebc63787510a8e1be476a4119803204640718817178107e632d886a823300645d740e38232038c2a3854f00322ebc00c8b8500322d245e98b170363120483d41879c0a157c0c38b0e8233168408c8357193104663af8c6e820b42942fd8c1511c5038e2a880e3023221ec0d885a1002e196c0828e0725a211ca0d8c0190aa6151c08c887b02464b7409741238cd630fa08cc1230cd60462091c123023104be58b8b49175e2e148478b5e824719b46848014820f1fbc3f8801481c721ec0718357107e162454140e38aa61d342c58c56814718d47af409f845e3252045c4b72451021636d8ce7010306a41368670808b0c3c491402f889e3c8c6fd401981021d743af80570e8a11dc022802f03f2151c0978241005e02043af84770eba015c0228547025e00640fc808b010a1d1404f8b2916ae182c5c68fc51776113c1b189370531027e01780810ebe11dc3ae8057008a151c09780190c5e1d140fc808b010a1c9c44083e3013e47a43e18c1306fa19141f5409f805e02043af84770eba015c0228547025e07e404289e113d2)) (q (ReplayFast.packedGroup 6 0x297c72286e08a132edc5df86b70a11044e0898bb88a132efc5ae92a1165d13ce1cf916f13a5103618a8b5c86931d3c20642a5813200dc4a7831517ca2a941e58ffb23a20f4c28888db00fe02bc4908bd71d960dcc152902c80773ae45c240398be2283201bc0370d362adc35086ce806f1c1401b8abf007600e45098bef1c7d00f66db8d02806f2a6c34d8ab7007600dc01c86a1153e00f45458509151e13cc2cc8a970e760d2474d45998d422a7c2cc8aaf0d2a2b24555469595361a6c55b803d15161a8454f8509151e13cc01d80370072452439b8349942a284c6398cc717de07942b0834901820c54549834315751426284803d15161a6c55b86a1153e1664557894b143e3a6c3168a968ca31044331403d8d422a7c2cc8aaf007a122c54b403d807a1a8454f8599155e1a6c55b87df0e6a2aac5ff87b723462aea01ec69b156e00f4547883117e2142201ec6a1153e1664557803d09171d3c2348694807b2a6c3508a9f09e61664557869b156e00dc01e8a970f9e157c4d38db509161c9c39a8aab041a1f7c2378fd889e700845518599155e17c42f98aa71576196c43c9239109e19446a88717002a13cc0cd86b08f9f1664557841108423c2c555474b90da21ac96f87b68b331d2c547869b156e00ec01e8abb188a2aac3e787310b322a2a3e7c69b156e00ec01c882d1436284c6198bef23564b123a5c69b156e33dc284473f841a003c37b47058d3642e2350c69b156e00e401e92088d37006455d46638e8211a439086f303ba154a30cc317137d14b63a38dc905ce0162261c0991b06160c07c8cc91a32218416f833f138d04fe1eb837f070204fc26187af182d143e61a8b3e89870a5c1478145027e130c03c44c1811a0682171c2e306aa2a12237c6f3080a275a1efcbd3172a125c5c28e451d490b8e3a687e908de0f7c38e822f05c6012c01084c1172a2ebc5d18d29087a2f4a260c74d0fd22c5c237c71b08de14b2171c7b71505027607983c108c1026657b82e301322b8c4178a1f114e3a1c1e083b515f60d5c5674099898220bc50e809d0132273c3478adb0a1e2b5c2f9854f15bd143e2a38ada8983130484944e98d7e4d2a1abc87f0e96333c3f28356898318c431d895688fb11f40ff843c885720ac2f98df886171d0430c84c10ff6440a171c01915e5045e67f81170cc61ea43778f2b085613a49888d230849045e08b907484c71e3c40d826305c60c2a22cc2bb19ad0876883821d1aba143c22c41a383461a22340c9330605195e35b8b8c86ef2adc53a8be085cb0b941bb4647925e154a24ec6370939141e22c85070a1a174229ec6bd06363362219c53d086612c2301c8a1012229da290c55f08221a143018580885733fc3d48f2b0dde29dc219842b01222284290449f893e2f0a2e7c745228516de05a80708a431e3c3c98521099516b62db85ea8983130484b457181220234338869a8aab00645e7452d98260ddc2aa44c1886a10f40ee86f288df148c60941c58aa61c6c38e846f0389127e3eb878e88db106c37044418d9620a47d3872900ea2f0a214c661117e484489d43eb8c86191c46143a5a0361bcc37781dd0ff63c4217acd23074a348c107833b1a46083c31080030af21bd210bc21705ea348c3068847041e2a1c37a42f58f662832143c6330bea14b434241db8f8615c20e1c1c3168d057e65a8f0081c72c6c58081c3168e038c5a18b4902be2cf40ed8b4b057a0a1c8fd8441167d076e0af8b3d16922c6c0e18b4701c62d0c3988b0103b61f0c17a8b3f1062284c5f78d8326e63bdc59a8b3b10ee0d46435886d07aa1eda17acb430e62400c71a8b3483b71cc41118b011596293454781db167220c450d8a13042a30cc5f78b3b0d221c447b088250d82173c1a280eb07660ef471b9239147e2cfc2f98e9883b71cc4111887703b638945a041db8446085c0ed8b35168a2a449b9415f81c62d0c0e18b471636008415e873104462c044188a1317de0d2c07990a081c72d2417a815f1602038c59d80f31ce22cd41a88b4b057a11821a8c351167e0dae43c87050fe61fd41abc65f226600521a8cb3b186a3d0477040e385ea057c0e18b4716022c6c1a88b4b01c60a1c3e18b3f08522d045a582bd0df22b2c547835714263324330836b05ba379c1f58441a0060a721b5cb3f0a6e0daa214c885017a13bc10c853716690d5e74d9149166e416c5a04287963633ec7808b39145a34b44199149050e2d021a8cf290fbe21dc6a880590cda13043748083168a2cd405e868116810bd60e18cf7168d0a1e3d990d682bf070c5a38b1b167a442467b8b0101e62d1c0108b4b01c61f0c15e8acb149a2a3c0af920506960c6410c82dd105e284c6648d831a323acc2c28bdd088638dc38f914f1f362cda0e1c0191691038e42c82bd196d012e02585eb01c6012c43e89c3050e21bc17a87e51006070c00a428781c61f9c32f411397822cc435b8e4281c721f40fc844101c621f4025883f06a20a1c382811306ae01ac2b28315171e2c4473889431d1210a48c143578df211b2071c3571072012c4e1875f0226110443e83570e0a19ec071846d8d6e00644c1444180961d744e14357809631da089c0191771012e025806b02250bc652f8e41162d044e089804b093e159422083b30b761f7c3a2871d04320bc458786570f550bc6220804b0e8a) (ReplayFast.packedGroup 6 0x2cc43a88c6f175e00bc5e78bc1044233845a4830d13be153c5d142218ea207b2089c7511f72044c0f6cc6f005e09f42cd807113b5044e017875118de3ee413c827d0b3604bc3fb89da800300043ab8c6f005e169423b827d0a8e288c5a4830d12d62cc40178bcf175e00040338b5f0fee280c4ef837d178100062d6800104f207b43658221005e4ab45d78b49061a2e145e78b9514f2364403381130e2d08860178d89106d07b6185800082272f4c3fb8b5e80971fdc8c7856480032f040178bcf009625ac5118b311692088c0cf830d175e19cc5d185490001025e6768ef8809700bc2d68836805f00bc025802103da2c5c04b85a50b622e545e98112812f025c67a41eda67600ba0bac0210fd21c7438d846708c61c5417582928227012c5d780211a52280a04bc75d005f012c5b98113172a008424b887b005e05d404b84bb177207b45e08a6326121cac35b883d136e3c941aa894b0f863b4c99841ed82ea12ec5a4809702262e5443d805905c60ecc110830d05e105d6017804b0226008424b81751782298c4d789b31b6a30cc8488d3d198e044c5ca887b10762dcc598873326120084025849714f232945a485b517a62e142f68c6707ba2564705912114a905d602587df150627f4467402f80962dcc0898b950042125c393875f0ea21d145988bb91782088c017411390f605d40f687c30fca1f9c00a87b710de0f5c2b2826d0e4e1d7c3a8811284db15940ba8bc103da1f645e386bf10f60084025904117a62e149508b31012e39144348a0483db05d45e0887b00963144091886d06a21edc2b282e7127e1d7c3a88b3117721adc950417590f61d143ef8c7902ea3144091866d0b1a1aca0bac87b00b1025e0ba809704f22d2204bc75904da380c58b81750042280c04b8b8500962ebc5e980cf061a0bec6f981e5071611bc5af86e303d905d63ac826d1c062c5c04b8b85009600845d78a03178205345a49011135600140ba85650716420a136c021012e012c5e9849714f6298c4d78cc7097621ec2f18022812f1d641368097004209b4025849714c62f044d7887b15d22d241868a0b140e2f1a136c75904d929ee3ac809688d7007c235927e880f101c3774a718f6a4ad252ac0c901a223a2527d30b1139231e50a8a1312b22fbc4634a4b8572348a145c62117d9054630f8d230c1a48bc0a8828a949307d467191488a7f1d8429f4a45845e450a29fc53f0961290e3b08fca94830eec674426b88ce09aa51fc7470fbe14b49304a3d8e8a1f5c40d45219b8a361c2904a358ebe28d251bc1c910e128d61aa85dc944b462c42f4a0b8eb21e843788201087928265088e50940700645d149ff99ce0b9436d47d5906a1f524fec091011a19c21d3c179074e0cda486cc691b06243207fc1bf01fe049a045c27f04f6022a467c87b18a2233c28c926092cf259c25e43b7876e022a4f4c61f1a46212c77149e781c227965f68854867b037c691884b067907f60fe843c93bf088c33949dd81221f9454649c7841a480a19ec34f067927160be836e8f73037c1a785b300a247bc09546278c3e1ee4218862692cf259c42149c381be0d3c67e49bf9e92323c6ca8544936b26d421e496d886e25b2340c07f0d0119ce7808ec9239509f641d888719ea19ca04bca8510f61f7c04b8fd90a2e09f24dac22f110508ee039823b057e2fd24d2cbaf0b922e5424b8a630b3a1f7c2218fd89347378421e499b966639fc58e49938ea642ba4c1cccd169525fe1f882ab116925c62d9857a92df2cf48928b5292db1ed437b495b94fa29b43e28a7084bb11dc68d8bce825304a4093825d06b1255e5e68bbb1c4a2f0a4a6c40d19b124ee5d68b93210e18c40108ba0923706dc0d992e70f9d243e5098d83143630cc486c3410b0914864e7852091f737ec5b348bd917a2e2a3bfc77f171d23b61cb8af08caf195c5c748e990e21f3a30cc42118ca1b7415888e0898720e43e74037806e18621bbc0370985026604c837687d700dc04c83ea883300dc04c84188cdf00dc04c866e885300dc04c8428878f00dc04c83c68117026401b808a8b17026401b858a87c700dc04c83e28abb00dc2ae417d813205f2472c099006e42a2226c0370132113210ac037013208523b2c099006e1d92471c0370132466a228c037013211420aac03701320552470c09924bd039601b809901c9237e01b80992135032e04c80370195003601b800c91b7026482341f1813207c2464c0991ed905a601b8168880702642014629813218a2463c037013239e2461c099006e379a45fc03701323f3a45dc037236522e601b8099242122de04c80371b65142e01b80990a1522d604c8a0a82b300dc04c8158813700dc04d48b3806e02644d248b1806e026452748af813200dc52048ad813200dc4d148a5813200dc8b1489d81322b9244dc09920c1226601b900a8aa3026401b8550912f00dc04c9080912700dc04c88da911f00dc44b4881806e38da43ec099006e231a43ac037112521c601b8bfa908700dc04c8bdc907f00dc04c88c29073026401b88be906b00dc04c88c8905300dc04c88b880ff00dc04c807e901f026444d480d813222ea032c09900c9200e04c88b68feb02645fe47cf8132383238bc03711311c1601b80991bc51ac604c8c388d430264618469b9d8e47a234acc0b207a2ca22cccbb9170a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd688a8059177e2d1c1878c290f861f9c1798b71191e1c9c6b98b93006a310a179c993168e2edc1788b2f04d2086405242f1a0b21b9a171cd2305760b04310911505b6316c1c482e305cf1f6485f42e3978a0ecc14585f116ba4b44171801503523ca45df86bf168e2d741878021174229d4480887d0a8e24ea171c7e724da206c2a287610ea61d1c59790ff25422efa16dd219242d0ade1eb83d5002a1f943d18c410a3e1e441ba88508533048c66780150f6e44ca149c7df0e7a3fba13ed23d004232b41cf8c0913a621342799321069e28e213cc4691f2d097e11483bd0689060e50f88a714262fbc1df818307dd094e39882230aee20b2012c0250052094a11cc30d142a34f41938a1f114e284c5f78f151c323e7440180a9069908de1e08cb51f263632116c753086a16ac2a1889f1805088606d8bf483db12d42fc85d0806328744e78a13199200c20e3c729233e3bf433b41b1862604e20cfcc9b1efd06663309145107105c615b8360828b02a41a341418f1e3a7440f413b88421ce45544119846e08e408c82f31aa904be069888f11a502d61868e830d6e38e40fa8bd711fe209c66c8a0508ae24544d789e1184e00144d084230f620ca498b88ae80e316046858ff31c3901ae39c8f42809702ac0ab8138808704ec68f8842803305c40e3400180320002017c4b9096a09ec4744001808601c414c804300962c5c017896b000100be5d7802f226e1202000c04300962c5c2de802f179e2ebc0358071016a2d243ae8b8500022e5403e8b5f0fee2f4c0974001805e2f3c0358071016a2d2402180012392297c389412f825e3632025c02f175e01ac03880b516922e140258bd3036101c6021819f00d605145ca8071005e2ebc2408bd300861d745e7814108ee355a0a2c06b00e200bc5d7848100022ee45e086b7179e05144808a2d08ee21820a2c30d00861d745a48ce103d9050651889cf145a010c0358b85025e1a242de8e57162d04be51685211461044e0a28380813b28ac4b28a2d1b8a17ec2b081570ba9024e33082df108501265c28bd31845010e035802f013a01c405a806b013a1fdc2b28049012616ec021802f00cd027602480930b7600bc2d492ad00d62e540008bb916e6010c5988739170a2f4c1ef8ea708862f0405a874516921bac716830d0441024e0008bb916e6010c5988049005e01ac5c28b17112a2d2404985a1172a0f9c05a8bc0812700045dc8b7300d62e140218b31162e22545a4802f0b6e01ac089404380d600bc049804313b601ac0498043013a00bc3fb80b5025d010e04e874d012601242d0814100862e8a0a0cb17172a03cc0178bcf08ee118204ec093009201ac03881410b4202745ca414180d601c4089c02f13b5024e0248b7300d62e140008bb9005e16ec2d48b95255a024c5e080710d0d024e02485bb0b5201ac0008b851c8a1d34035802f179e02d45a4830d012638b422183b0812701ac5c2800104be297c5e98a048093012404981130ca62cc2089c093005e2f3c000806b170a39145b98bb90e72044c18681f502821fdc5018121175e08844438745228608640cc422194be336c2cc419980022ee40fa830d005e2f3c8e58943128e34dc5eb8bdf1fa6297c126879705f228f20a0c113012615940008bb9061a2dcc0178bcf00d62e141c58a291d8624d452f8bef203e08642e74113812601ac0178220820b044c0dd40938092024c59881051a0e2d22082c06b170a01c40008bb917822dcc1868f39045a2f4a049c06b170a00040248e45047a4abc017806b00e2280c0008b851c8a2f3c68e888702422eba024c00100d62e147228b73177200bc58b847703322f0403886b70e56280c0a0831904f2012411189190126041445985f90abe15ac4d384dd091d024e049844912fa31a489f4279800201ac5c28e45162e066413c8b491a0e2cc20a0c00100d62e147228b7304f200bc0388a0317722f0439586b7179e29e40a08bd71e72336406689430bf227548e58c21044e186213cc06b170a033c1868140813b00bc5018b17013a2f3a0ccc02f00d60664110c0b51691066658b8b7300d62e140008bb9112a2cc43a6827c828301ac5c2800117722f0435b8c1080d7050403585b10eba09f20a0cb730a8e05045e0806b162e2e54963806b005e1d7c16d827c829b22e43e741418c461d14035802f04fa166c41b4113905223f2084c69f1ff501ae51a811300d605043ae810882832cc45e08223005e2f3c0008bb91692039c3ae814116e5044e3a2806b9f6e17741a98b49061a00042da883b005e11dc5988bcf110e2ebc0358549174501ae4ef8ce90ce62f0452f821922850006110860b005e11dc0008221102e2c5c0358b49170a044c5ca814d0fee06642b2414d8442000440b806b022600bc24a8bce800308840178bcf0226000423b85eb0c1616ec0389091029a1252110c02f0ea2044c9568baf179e2e540008b73078208845a48d8d0762362c51684431782251472a8720844300bc5d78113172a00045b98bcf04f2362c5e04113844209e40898b1716921d446378baf05c60a4c025c02f179e012c5c242e3805e1d446378113162e088413c8b49175e12041718b8517a641ea171c1130ea20a4e2cd827c8227088413c81130ea231bc5d7802f179e16a463c83a50822153c501812104db151c5c242218226) (ReplayFast.packedGroup 6 0xec422482a487d30eec04d83e91a3e1fd415090d888931f0c1dd823f173229840dc910507e21a3c1c6838f05f2162c29587cf0a621ecc5b3875310390ec65018ba101b208fc5cc83b1105e284c6648aa517ca287c453810d006228545bc83bb14c22e6c22481b9220a0fc41c6838f0b161f3c211870c8893036411f8a0317422e644178a1319920eec6ab8be517de04340188a15054b34ac18a82a5000e224a1d8ca03174208fc06c8859105e284c66490f1154904365018ba101b20eec68d8a03174208fc5cc810d071a0eec42c8a611f5e190431f867f105e284c50f8cc9114e2f941f882d51086226c1aac54716f104361dd8cb51f262a9206ccba301b22e6c0868b3d14062e8411f8b9914c20d545a983b107123754268882f07ab0c541da8a151426287c4a78bef114e469c1b6836f07de0fb415080af12350ec677a8ba486ab043459e80d9173609bc5d240d99746280c5d0823f17320364585882f143e229c0dc810d167a0d541c4839f07de0ed45a9435586aa043459e8ba5047e280c5d083b10e4e1cd4394873716ce2e7459288770fbe07ac79480591aee48f44e989ff04ca1b244fe816f26da0f621d8cba507aa0d540868b3d174a280c5d0823f10ee302491e89d30f464c845cf81e51d41036611f8355021a2cf45d28ba301b22d4c1d5c87704f903661d8835516f2280c5d080d9047e2e641d5882b143e229c5098bef142a253c69b8a61062a0ed48d383ef07da0dbc1b68181036e02bc15088131cc2246a1d5ca03174208fc1aa810d167a2e9439a87290e6e2d9c5ce8b250fbe122c5d188771e52016413e826513fa0f6206cc35516f2043459e8a03174208fc3cb80d90daa1b344c288a3062a17c45e98a0d16a503665d2810d167a1e5c1d88a03174208fc1aa8b79105628544a78449104a1ae406c86d1173e17c45e98a0d0f1e0eac5a9444994062e844158a15021a2cf45d28bd7062a2d4c3cb8ba3073e30221efc80311c6234405d43b7836e068a1d8cba307122e941d885f117cd0ec611f8b9906aa2de45018ba1105e285466383b71faa0ec21eac79718110ede50a8cc723ba2de21d8c35516f2280c5d0882f14262fbc50a810d02162984386842116ce0ec445a880311a20edc06980a9234d0ede5bc8a0320c62e821d8c35516f2280c5d0882f142a331c69b810d17460e245d2838d056630bc59e8b53053e1b2c1a192ed1472371c592821312de283c96e8b9d0fe6119c392435586aa2e8a1d2c0df25d90d565d28355021b2e940868b5317460c341d282b707621ae45cf43a5974a0e945ce8ba317360a2e794828b059d0e961d2830d0d7e0ec6501898517410e965d1810d16a62e9415b8b9e86fb21541bf828f1a450ade3ec8877056e21b21bac31310e90d86103920e82db2e8c5018ba1047e05b45d282dba1e639f20a8c62102a105b65018ba103261b3c93a8877167a317416d816c86ab49d459e43538c82284c6648bef05b3474446142cf90ee0162077c1af01de044211fc23f167a4a645d1423f821a08fc5a941fb920a07ea134c92f0879095e2a1887f147d092e3988830847f400c5d141a590ee1ecc6048fd709ea48ba0c6c3bf108506068ed83170689010e1c5830f12be257449c894f064e0db483f82d9031a02ac0ab804282b70e2c1878a2d145628cc49c8d2d129e229c70b8327105a0db483f83ef1e2a0fb4125815b059e0604836410d87160c3c1af81a5076a064c50a8a13143e05b40c18d3d17de229c70b8327186e469c78a83ed002208fc054810d04ad06965018ba1105e410c50f416d96a628545d18a1f114e284c5f78d3d0716280c5d0830f034a18bc0b68f2904d22e745cc83b50306097c8fd86391e2a1a041f6416d96a60c3c1c58a151a7a0c9c50f88a7142633244a78ba502da193c1f683ef20fe056c04d80ab218909a65a98ba3110a18bc5098f2906662e742748b9e834b2d4c50a8ba3061e0e2c69e83271c2e287c4538a1317de332453081a5154a2e645d2888506662e7c81b8c37234e388c73881cb01f2056c5f4888f11f906965a981a514062e842be882f16a60e2c1878a151426287c69e8bef114e385c1938f81076a30dc8d38f1507da43e411f80110152095e07e8303126223720d2ca0317420e2c18f83b5062a29845c4882f237228545098a1f1a7a2fbc6c188a71c2e0c9c61b83ed03ca42dc10c81cb047e004417c8b2508a209a447d419394063fd2094c41b0da600dc66c412581f60d1c0c98cb28177158c0b180d2805b1f7c3a082e500420ecc1858d4f24ee1c6c5ff9233043208bc23181a503360f5c05d886b005a0d4c6c48051024900b6231844306161d045e8820d22ca149c208897909260cec4248069005a1ab45e9855f13422fbc2514125824a04a412b84930de50d4e38d844305ca3ca41eb83b3005a2d245ca8b171b1e30621a6c81501790c2e1a6889f086a3d9c3a086f30616084450885471ac61ecc6768d5b06a615ec2d585b3106d0d4e30a806902de019c1c28b5e869b227c21a8f670e821bcc1858211212e358c2b6843519da1ff406e8c02861710d421e82070de50b9e10087431d250b8e93a8877243a0a72160c281078d0a2e39e82e4806b445416d8b5d18b618841458d2305820aec16282e300b22efc1738bc50d7e00d217dc9231202249c43e90ef076e1742179c4a11d9d)) (q (ReplayFast.packedGroup 6 0x9b698484f284b70ccc15b82950302044c5e0825989022e540f1c0211772125c58b91eb11cd069e00081a7179507862c180b1214e248c49385d4834f00840038bc10ece47f44158a151a6e35b40d381cf972a063e4158a131b06323450f88a7143630cc5ef8a151a6e2ebc5dc8b310bee17d42ce806d0d6e11545ed80b1115e22b40c7919f11b5069e8fe882b142a34dc6b68a1d139e284c6c18a1b18662f7c4b28021000e2f045d78bb9172a125c59886890d6e167464e806d25b61a140db85d10baa115405784d3115d06060c087d9010a12d20cecbc106562d220c0c295056e044c0e784d482e30004822414f80021422089c0850fb200840c085970f0e044c615925d033a0d52089c0850fb206042cb8787029e044c0b8912d033b1d2411a89fa8227000404281810f0e1f642cb814f056e0ccc01080951ab61d1c55884f108c6291c53b9127022621cc496865509ce078c0d3819d04b6096421e853f0b86035c7b9417182e21c6a0c0c085029e1f643c780210302260417581e100ee449c7768e2c83030004042814f056e0ccc14a8d5b13f6102c28e8471179600845dc8b7318be285466385470091021619980210f4e060413680851012155c8a1898118a909b60c082b7052a12040e7c82f142a2d7c5dc8bc10d6e20420c0c1cf053220243ec8c7f185613540a987a50f2e0adc14a8021177206041aa8bc0830329e435b8729105a28545098a1f1a6e2fbc45386df23e20cac5a490d3075221cc1d981811dfa2f5c18c88e304d90cae394832b1059073e26a833318fe054c3cb82b7052a008400384eb14f22ebc5dc8b95092e2f0461e86b70e52239c487867717b6284c50e8a1f08aa073c18c8d83139e229c438806d1e9a0cfc0e387ce89d7135419982b70fb215c4275871b088613e452386a710e513e63ec8021066615c4275871b0886135415b8295000e0254279cbaf172a2dcc2ce8925143a317c5dc44eb8fb21d24404886b0dd221b40d4851f18b2171a26ac001056e2f2a1aac3551b3a00521d4c7b710ce3dda15bc7a3181221dc57084d5056e1f640bd83a9057642fa26ac7a310ee1f644288fbd1baa13ac3c644a18966175a199c7d9052a21fc19984d506ae01645e0868316be2ee41da86b709424a842a185d316610cce43f833289ab0d5c26a87d910fe4b441768bc081cb1aec35e80e485db008467381a90cbe020c17689fb108a102c38a44d590fe23e4523833316be1f6443f833303f22e543ec829510fe0ecc47c8a47066612840fc84d489d31d847be44d5862a150c37c8bb90d6e4a847208b31162e12ee3b080510b724502250c1f9000200840038bcb1ac212846b086f9104a195c35b8a691056284c4638d831919128625087ef169a128e4088dba894319f45ed4407942a1be418688c70cae2f5a14ac29510fe1f643d084a1250a14ec3c680210a82264214ac4a3056e1f643d08597080e0a543c684b30042001c21e8bd3105e28544b284970ba1128e3ec87a10f1a128401084a30ea61bc4301877489471f643d0878d09423bac76f87270fb21e843c6829509463bac20384a1250a21dc2df8021092d0a563d087d9052a12d62cb8552852b1f6414a88730a5e1e843c684a111421bc437a87530a8e4c4214ac7a10fb21d2c43b84070f1a128401087b70cd60a5417482eb14ee02f425a87530ee912d6775881d0e4e1d544158a1317de40045e044078002101c25a8bca880f1f643d0878d09761d4c01084e70a2a101c26544bb8fb21e843c68eeb090212d625087a10fb221dc94244a39fb21cf40b844a18f4230120f1c1e310391256010800717a61752249c313034903362af8561019a238a247c00114ea2d745e2813702660692240c0011795119e41781ee842f0e7c10b4451862a45f2224c3bb2019077e45f85da82bb0084003408b8efa022c3bd410592be28b40ae83f11a56198408240f783be03da1ccc05723490d5614a87870aae21120ecc3f909aa0762165c4f909d61e420f3c1e71101067e0cf806e81274514049423f861e04d4480900e846f06cc1e283ee83eb15945ae41ef8aaa2f320d2c4b9096a23a20c9c811142905b64178a1f114e28744e78a13199228544a7802903ee07bc0fa899b02da1a8c6818b6100ea0e2c83f8bc91f0204dc81b83c7050e22fa0b6ca131992336435b8bc326aa340a0b2c389100232a2086c3090595036677a81a50eaa0e247aa40618fea451a003c0d90782036411f8b9900c22cf40c98a13199234ac50f88a71f062fbc50a8d3d198e298418691cf1e2a210c0038b0b02da2de444d8e04800f03645018ba100c22cf40c98a1317de287c4538a151a7a08fc5cc830d1e2a33248e78d571712217c69588ed1f0629840858893000e225c1aa406194062e8464b80d919920f0411f8b9901b23e0c11b8b0b021a218442f8d2b047e2e640dc8a0317420c7c4178a1d143e34d44e788a707e20fbc16a858b055624ac4aa8995073201840b081650d1e35f42994237863e036408583c102da280c5d0810d01b208fc5cc8a6116f220bc5098a1f19922fbc4538f831b1a364442f8d2b0762418c2ff867f0bfa25fc11b43b185ba23340a280d302c22bc20a2c0ad02890b7646b883921ee0b741a5410d821a280c5d0823f17322e8c06c83bb105e28545098a1d143e00c46648bef139e229c5f28aa51aae) (ReplayFast.packedGroup 6 0x102c17d42a392ca0a8c25c85d0854725945eb85d5063622fa149c0c5005508b62f8884b253d06f63f981bc841721fc34141f990f21ffa0decfd90a2e0a4439e888b13b905d62568b1682532e544488480803f04a40ba8b3f03860d5c59a801f194e08644b4401f82ea2cfc09487df037a007c0e18b1b04ae2cdc39d82930e7a21047ec41bd825205d459f8357037a082c12b41bd82ea2cfc43f81290fbe070c59b822d16361cec149873d1fb207e40de429382ea2cfc1ab802103860bdc814422d825205d459f8357041711d45a441d58fd221e48f282ed0db505d60ba81d5038620bc50a802105ee2f5a0bac15d0252070c1058b370e820c2c59c882f0be628744e7822d1d6e2c041498a15198e157c7a6896524961b2c0ea8175168a40dc34e85ad0ba90a4e245805113a22cea116c15d04162cdc094830b167217cc0e1882f142a331c2af84110cc630d2105c20b0042070c0ea8b490f662d0417b8aee841704a4105862f1e522d22105c1c31a8a082c342852b169204a43ef802103aa070c43b829310320bdc3938bda841717c46008b4883ab070c0948a4d02ba00845a281d5142a284c50e8965139e082c59c924b0be602b424e8b491e5218bc74c85d10baa40bc34280d3097214ac466829311d621c45a0853d0271082e1718b4883ab20bc0e1412980422d2417981c31686082c5a08729105a28744e78a13142a34dc1168b450912293450381d50f8e1f244218839107e265416b8aa90dbe0a8c59a922502522ce216bc7990f360a7452687f52006489459f8b3911360eda0eac1c31686082c5a08729105a28545a2815d140e0bcc50e89cf143630cc4f58d3710ee08b42448a4d1c4a357c0ea87990f360a8c59a82992006489459d8b3f0a1e2ce48178e1d08ae0182151c35f053907560ea8aa90dbe13fc3be83f705ae0a8c421891d11020c7414142f383862d0c1058b410e5220b450e89cf02ba0bcc8019225167e127459c422d84162d04116820b16822d240e1815d2006489459f8b390be6368a179c20b168208b60e18b430e5220b450a8b4516860a74503420b968616c41798b48821b082c0864097845a126404b42f385e62cd40108b450d7e3bd46868c5b0c3a4a8426c8b1a85e7070c0108b450d7e05745a488770f663bd46868c5b02f620bc03c85771e7e286c16282f31866264c59b89e90a8a1cbc3aa881f0f864e2a2d8cb4316921b2c0e1900310ee34349128b3f053217c459c8b3b0a1e20bc4488457089e228c50e8455139e109c34245ad815600322d4c1f507521eaa1a6c083069916961878e488b431cd471941c1838214fc35641f183822fb442740718c6201c202ec05d03e1002e396800a8b372094486446b8fe611aa2ccc5c90c5515de2e486248037172400d401d8b920072267c5c91e09132e2e484ca8297172426740078296001a2b6c5df000d159630980068ab3179c00341438286001a0a4c149000d155e2f280068aab1834003454f8c22001a2a4c659000d14fe30480068a77181c00345398c0a001a263c4c7000d13262648006898b131400340898112001a20cc54f000d08762a4800681cb209407240718be601c20f8c4df0831009601281f08017002c10e434198d20d02065c0cb1be5061e2ad818688eb21fc2ac41bd837a11d2179c87705e501262e48048807700ec24044ad895a1202298c667030114be26a8a9c89b31d5451d442789b2109a290c7290ced11ae048846a804f009c52a402980522392015c02b11c5147e01488e08a2b01dc560400d80560032149c877052514262a389b484d71d1c13544f98fc214e224cc5b30931107e3a0841e812b1f8404a44f38fbe02f2278ccf30529110622081ee80eb008403a44eba2620ada273d005090113567d381ee89a710144bc44b58bde001a0b6c38b25a90006000816c8957000485a42f180020bc201ac001006912960008956892f000449d449580022532238c001095510360009348881700042064099800202621d4c00121fd01d6000807480830004020437980021b9a1aec00126d10d6e000837886b300049874355800222a2199c0011bb90cae000835c85d7000459742b780022eb214ac00114e909b600085c284b700045e2425980020d6a0f1c00106b107660008888839f00045b841a780022e4a0c7c0011f4906060008b828227000458a40a780022efa042c001176d0086000829506660adc0898181010a029c5e5802117a6001c5d78bb9172a2f045c2826d03c6239c3b080511211029e0008bcb0042001c8fe882b142a286c5098a1d1a6e331c4b28bdf1866360c4e78d6d175e2ee45ca849717822e1424a8b31093a16746468c87205e429c22a88ae810b044c0c08085056e0ccc14a87d90ece029c5ec878d0966102c24081a700422e540038a7917722f041368729031e290c0f141a78042001c5dc8497178249e447340a7800206040898085056e0ccc14a87d91782069c12c8bcb0042001c3b391fd105e285450e8d3712ca314c4e78d6d06be165c05381cf175e2ee45ca84970dd61a2435b85d10baa1b840db81d8839f00840038767039d096614a8333056e044c0c08bc104b2000415b8bcb0042001c14a8333056e044c0c08bc1010a1f64136876100a216cc704878d0862132c28a84a4834f0084003829506660adc08981811782069c240825b0f72))) (q (q (ReplayFast.packedGroup 6 0xdc61ca839700c90d963cb84d109ba138c26b8481245e21542aa86350d163d5c2e843318aca0da218ec217073e0cdc19a816b06a1077e0ef818100360214205830d0386085c24042838a4e0baa0efc2b703be0a0c2f9841885f7001c1c3428380360bec0f781df010a0adc12d831d05060d6c19889a1199208dc43043318f2e157c2088efb014e099c3768a32863b0adc26e84e10abe331c4e582370d090a0e0f782b706b60a543cf806513e227dc4fa81b70506262c5168a311b8a273c2af81a3082600da17dc01b010a120417d830d0385077e00d808509020c340e181df03de0bee137840a83bf0c340e1801b034e0adc7458481092e069c15b8797081628340ef85f114ae289c4e441df9b0e16042808dc5141a17c42af847b1bbe109a0abc4dd09c6138433c8a5680cb01944fc408798e2021a03dc7270e7a0c72035c3f510e1006e0ab830d0f2e096c3cc879b090201ac03d81df02ae0d6c0fa81ef0386283417d801b068603043cb8a0d0be20adc5fc8a2d1aae3c04179c419034d0b3642f87cd0635006e0fa81c3073e096c35c833105e60d4400d816f026217c40f782b7059a01e42a7863520d23c02166c1ef1eca08241f082cd06c9006e0b7801b04060da62a7807886cb0c6418b82eb02de07942f886cb0ab60adc14a821300ee15dc00383f5006e22044cc8803063606dc5168a3113b2273c82a81a285f7077c0fa84810f2e28342f8839f00d601ec0ab835b0ab60cd419b83a705e60d440b582fb00f2153c00e801b01ad0d461c2848d01ed0bee18c8317066e0cd40f782b7052a0ae410181a101ae0b341fa888105f60c6a18ecf2f014d0c6e7c18d2b10850bee5168dc5253d0bce04680f70981062e15b86351ff1055e0ef807b04b601ac17982b70d7226a42f981ef0c6a1e6c3cc86b9052a158448089bd0baa055c40788f1120226f451685d10baa1dac055813903162192179c07b04b601ac0f7879b0f321ae415b82950832069c24b8901139a28b4759902f029a217216bc1c3052a217c69582830f9a06cc56e87ce85073e0c45c885e83bf01ac0f782b703be08dc24b424583de125c15b82378c6a10620efc25b00d6077c0f7416d879605b46c641e1885a28b20efc6b91fb507362ff82448297102c740407b830201ec10e40b584b6029c255869b25e901ee240818104b601ac0f7879b0f320adc3cb8635016a052c0e683c310c628c44e7807b03c23adc166801503de06040fa825b0d72044c0ef8a0d073e393469182b90981078615b81ef0c6a0f0c4318a31139e07d435c81b1022606040f792b303be28341cf8e4d149644920efc6350e26070a0d8ceb7056d01ee0f786350786218c5158965145a07d412d82950be217dc506880f038623c42fb86b900f6456c249890080f701ec2ed81b1120107360a58481030202d40fa82b700d607bc31a825b0f361e6435c82950f2e077c25b885d145a28ac49c89eb0f0607842f885f710aa28344068389038624841418311039a0c920f0c25b0c6a21745158965096e17420efc14b03bd06ce0db81b30985077e24082b700d607bc31a825b0f361e6414a879703be353433741df8c6a0a542f885f710aa1fd41c48843078a06cc73988628297096c3b5806b03de1f343e58481030202d40fa879b0f320d6c15b81ef0c6a0a543cb8861145628c45198965139e229c0a58a0d0be219ba0a5c295038618d447687f5108608dc88885d0816b0adc03581ef029602d20bec36d06e605f417d414b80d607bc1dd835f056e18d4240825b0f361e6435c82950f2e253c4b2831b02961dcc17985f10b9a21541c48370829701ac0f783bb056e18d414a825b0f321e6c18d8863145a27ac4b2894f06be120435c87970f06174413f82810be217dc0ef85db10aa1fd41fa813506d20d9442181e105ae13f46ea81cf0296189a18dc9650c6a1f2c3e6876b063617dc3fa8843026a176a179c5d505e639d218dc7cb0f9a1dac2eb81350266130a17dc13510850bb64b290ee85af1e643cd87f50d720db41b7877304fe0a0409a88bf1086105422288f283c307bc0fa83bb0d72070c18781e1129e0db43b68e7483c307bc0fa82b7016b28ac73f406b89021e5c43b806b0302317401a8c0080d70adc0ae85f304b6120443b879b0f321ae414a806b0f861f9c3ef87e503c2029c00a81a70cda0a6462181f508160ecc5eb8a05104e240479c89e10daa106c49489bd1abe3d8428388bf138a25d2035c87700d618bc435406b856e05742f988770f361e6435c82950f2e01ac0d3835110da09940fa83d9054649b44e5903080d70adc0ae85f310ee1ae414a87970afa21ac13289fd002a146440c82d7038601ac0538ea7039e1d8405a82ea83c30adc0ae85f304b61e6c3cc86b90afa125c3f387e5002a07840ae825b052a331c4b28bd7054615842af85d503ea02b41f181310392202a0f0c7e70fca005415b815d0be6096c3cd86b90afa125c14a89af1396078417686d50abe28144d089530ba2175409882f31016072481781a485e707d418d848e85db1f7c053815d0afa125c4d7858108aa160c64689e10f861ae414a86b10e1501ae15b815d0be621dc79482cf0fbe27f40d4801509f214640e7881900d61d2417542d782ba21dc3cd87990d7215f424b82b7052a1e5c93a923d10a206042f88389073e07d415189cb093a) (ReplayFast.packedGroup 6 0x253c5168d87128a141408980df092e0f0414a8a0d084a215420581f509a210bc1c491cb039e3b2c1b6910103a609ec45f821c885f10c44b8442da4ea07ba215cbbb0d7225cc0f743bd83de0c3461d43af8c6e210a0c6c3bd03190c2650f88a711da08e2017c76700360a543bd802f0ef9052e0a581f484ab02644428041140218bc88c40998132029c66b87bb0c36221412a83018e7a367a12ac3af0132029c29d861719ae1eec44283010302102c3b383a919b224d448089ed010a07d400d829505460e4c12a87c3102a05fc04542558f76221440d830904a90ebe66b87bb110a2aca151c7270e920ebc17540998f8a1afc29d86170302335c14f85f10ece006c14a842b120225444f6877b02ee12e480181f507760a8c140864b013110ae66b87bb110a400c66b81f5061e0c066ba81c28083073c042872b0f8a1d9c00d86bf1ae637f40d38547008102660fa825b00361df413f877b052a022c25b848f071e443c04c424f84461ccc89f928b049e0934241830103661a3a214c48108562eba20ac3330f1d0fd62628792800f050c1e88abd000d0f46264878c87930f443e88229144908be7b0822f0d8221d2117cf610e161c24114844c8403080411783c887bb131c1dcd0e101110bee3f582fa870f0e1c3c643a78f1a08cc1c3c4c500f10dce6648d191d66210a1b8c5a71f290d9628d808885f7131c3c642f989a63bea151c3bb10ca28ac4b281ed054501ce03b80730b310ac616f842885231ce4876423b8a7214fc03c4237895e14948a042178eaa0baa03dc75500f5006e10b84812006006a03dc07b05d5085e240801b0f2e221410b853b109d085e0fa823703860e2c1da840b042e060412d82950f2e0a4411d80a70d7e281c24a823f0b4a24043d589e1126a03444a88229044e3b5c1b681e505621db415387990dae009c3e7870908a620e2153cd79010908ee148823d03ea08dc0e1838b076a102c00d825b052a1be423a81ef054e3ffc9a589010f5628ac49a89511dae0db4158890b0f3208ea153c1f5046e070c1c583b50816096c1d487711d620db40f2842d12a10a460fa823703860e2c1da840b04b60bac12a87f1014e3ac40f28ed7126a32bc34c934a84ab0bac0fa838b010a0ea41dc423b86de0db409a81330eda09fc3e788650c9220e211bc01b2532120211ac4111df508c635f844f22f1085e00d879714de1202032c497039e48340d3401b80ca07bc00d8085021a077c2404211866e0cec106832a83bf21dc68680351de9043612d810d014e1afc03281ef02ba077c00d80850f2e120443b8d0d1dea05ec2bb81bd053207d462d92a105d61d5439f41bd856e06042f980a7034e125c4808a051d0627344d88e1d089e115c213410d8036021403281ef0f2e06f439e901909e61f7c3778fd90422145c08642118476207412a8210837b006c042806503de1e5c0c5c2910e7a406427987df0dde081c11a8fd9037a065c40e810d89223f0a032c01b010a1e5c0c58065038604341039018821b006c0ef825b021a06040c58065038608dc0fa80850f2e1cf437784110462021415b82950f2e12041dd9019042e081c4a78553145636bc0d3423780ca070c3cb82370be22834240423780360194042818b0f2e1cf4377841103864064103810d0302077c12d82318abe26842a98497054d06861cf8a0d06a229c40b7857680cb062c00d825b03be04340d0806482af0054332921505f501961758157056e08dc175815703020adc1538935046228b4515890112ca1dbc17c84e30bfe019217cc5d1083108c615389351342021439e82eb030221743e1905b048208c417c415783020adc0d3849702ae0a9c4d0893505f34c5c032c29507ba0192153ccc919b21da442e4231810a1e5c2688db08343062c00d80850f2e1d0c0d082310e3a0954758848084630be442c87c3100e0d6c42f8a33114e0fb4781848083431e5c00d8085021a062c118874310b2077c15387c306ca208c0ec8eb103ca03dc04287970522070c42c835b10be28b449c832507120e2c0d081f486cb021440287e10e863f0c8a98480854f1d0c40e86ef09a63f62118c7430fc608c4183871f103a134c377418b83be096c053818b08320a9a10bc7970be2138c2ff88550712085c1b6418b84b6062c05342a7892e3fe2133c42f0ddd085e153806483c31d0c4c4410d8036096c0ef826703c2029c25583871466229c5188a2b13d6253c51689450226021442c82b7052a1e5c1ad810d03ea4dcc17589c303863f7c7098e1911da0e2c12f919f1f0202bc11383ed06da1dcc77c80650606073c26e892b089a20e431f88f4821b21641ad86bf0902021415b82950f2e085c0e188ed233e308403282eb09a2419c917827310aa043469141e18902006c042879703c22b3439e922f0dde15bc42a41e183ea16240e1838b07760adc75881e50a8e069c0f08d5685eb073c15b8295034e440481288be84cf120400d808503be0adc12d879706ca070c10b82f503ea099c0538acd0849099e1dd81b91432099c1c78a31074e273c78f4365856e21641b9836506b63e721b2c3f503ea006c15b81b9052a0d941b8437380360adc0dc829512c2273c1b984151e3e0dc220ad00d076d0fd615b838b08920ede2a381a6874f0a541d382b300c90e9e1dd829500ca441415390dc870f099c1b9c85906b5)) (q (ReplayFast.packedGroup 6 0x1a3c34685f70fea0eba008c1b70bee36b2000c03f01ba00440788b4b03de26745b08bbb1762119c50a8d3d1c2e000410e40f1802203c401f80dd043a151c21e82db038602140fa81d1034e0eec187806719d21adc053874f1489004601f80dd043a151c21e90f30392054408f8b4b03de29f45dd8bb1172e20bc50a8a13143e360c453859d05022f2422087a310aa165c1c487c30fae1f6c1de84a5178605fc85b80111139047e06e90f306be03c423c803f023e070c0428231007e0374078847906be43cc08f81c307521c4a08fc21d087a0724367882f142a284c4b28cc91b06346416f886110ba1a4c7bf8583108620fc08f86a51102324c058845b0e022f5a140cbbb0d72261a128c86107660df2118c7a30e260ccc2cb843c82b32ea4394840c823f00241fe8158821301fc3e940f1807e037410e80f1023e151c08481cf034e07d415b83bb00ce362c05387490a110426084821c81e303742a390f3087a00fc1188b4b03de2eec5ba8b97105e1cd450980f11b060a5c3d18dfb093d08c606e8231033f0adc2a381a7007e070c0e7843d039243cc10e829506b6355c230819f061a03e45168a311466111c49c89cf114e21d478a902511da200a118c0dd05b5042673e863514ca4d745d38b55167e0424118838b105a28545098a1f129e3324453836f26d60fbc09b809b11323ffa118cba70e6a2da20fecb3f198203ac18683c1239e039c1d288c2823f2d2c0f7899d16c22eec5d8882f07162854000811e800f001c0a487da83e320bc5098cc9137619145a88b8f21922f920e8c1ef0386069c0fa83a9061e29020aac64516a242149a54133967619144c140f188562f2206ec61701ba4664529887917da05cc07885ab122d03c630b80dd14a646642a38a171a1a136c1c4803f02aa04cc07841558c2e0edc529413381ba151c26d9003018600fc30b8d0d23320b8c1c4801f105e28545098bef1ee23fdc5eb89370d7211d459640f182ba096c0d3801f061a073c14a8879022603cc099922b018639c41da8e8901e2250c4a48643129e24941b7836d229e04dc160413381e6096c00f830d075208c472080a7076607e206ec61703fa16bc06e88850a8607c435a40dd83fa16bc085803f0c2e136c4429003043a0a7435180dd052a073c0f781c304b607d42b4838b0cf601bc3228a2d145628bc5198a89128a253c45380f9239641fc1b683ef002204cc0aa828104f606b40d287cb0896445c28940dd8a8e400c35181fd09b6185c06e833d0f66399a06ec8850c2e4bec01f9003053a087426d85af0c2e094406e857b03a2399a06ed003007e0a7444280c101ba2fb462383891e7e30ec1938727126a206c6648f3084a30bdc6748b3a81ab0af406a41fd89b6400c2a3825103fa0872128c6a3007e0a744178a15142634f46648bef18fa09444308d2b043a01bc222864b16762e445a891cf1c32039c81b838b107e03ac009887483fb07bc08981f50f0a069a01fd275007d04265d883bb16a900fe0848dd5007e4c94204858909a20e7c1c486a303fa087441781ff942a284c50f894f19922fbc6c188a7051e0fb453e8bbb16c22e5c5d88441062a060c1b6842f05da2f6c15080e483fb04241cf86a31baa187c0fe81ff007e4c942048589043a0b2419ecbbb16c22dd419e8bc8881304246ea861f03fa07fc2c484091ccd1116584806f163107f693a81fc874b256435041fd82120e7c3518389007e4a642a3882f1426287c6648bef114e22f40fe91bb163107f66ab8f9d161104260fe8108820f04fc0838cee8213301c93a81fd02110b2665a828e83a70ecc89286a2821304240e98e4d03ca037c94c8589074a28e42d9803f264a15ec21e821d0822077422282c909ca3cf4147871d089104260fe81088893332c7f5444597922eec26a92a288772a5442e86351715042621d89e5087a042491a442d885a4dfc5d5443b83fa279a218cbab176238ac5d443d797da2832104c3d70039064e35c819284070cec1018208881b2ec4182878a84130cec104840c83a707f40e9442f8c6218d45cb41d3980e49d40e9442d8c6a26ea0e9d29903a5102606f83b78b5e07442bd428f9a0601bc5c541d38b1200fc42a879703a62eec5ba8bc90d721cd473d81e5051d074e2a3858910aa214c5f680e103a620243cb803f087a48d423e81e503ba1a5444189371cf6331219ec6b90e6a128a17ac6a31a060c146cb428fa46a2fb20ffc0df085d074e23881d1881210ea084c33703fe0caa05ac113034e125c744403f807e07443b384db24ea1e8c15b81ef06b602d406f81090be21554691862110960cf4780863505d628b4515894512ca074c0fa83790fae42fc15c835483a70a3c28a832f02621284307410981be0adc506842510aa151c20581f5085e0e240d384971b5e04245168a2b146228cc07c89451b0e253c4e788a7068a3b2c1b683ef07da074c0db82a105ea204a05ad27503de00fc26d82b7022614141db403f885a4a641e0858907520adc01f85f10aaa348c7808635145625942a381a70a0a33a408985d50816037c0988514807f0adc2a381a71b2228b44ec85050226037c00d8589010a48f42188bed101221243fd803f0b661ee421e8e4d0af60bac0f281dd08221b9438e872d014d00fe0d38085039e02d421e803f03ba48d2218c25b056e151c0d38d911456) (ReplayFast.packedGroup 6 0x38640738393145241fc1b68013219609fc8ce88ee81d3102c0fa82950c8a052c0f687cb0f9a05f413d87790e0a176c2fd81350299035606a80e9253207ec20c80fb03fa2f0c5a58bbb061a1adc5eb8a1502a903ee94c87a3110a400c654884f03b6316c07d8cd683fb035420c80e925321d9c80186a3053a325c6648bef024a365c56283450e0e1c0c37e834083f703a40f8c7a30fae1e3c0edc88515c211641f2412599922fbc33082d881d303542be800120061a8c0748419024a2e1c5e48b6117860c543f886bf140e336441387ab08a2285449a8929044e0554365929916960e2c70b80351bde16941b690f704f607ec46c415591ce2eea092c1550f6603540748419200615f494c882f142a284c0928d3d19921d546cb86f10a5240ac85e41258d462854509812519922fbc41286611b2e34ac562834523a214a44ad82a503ae20fc6fa80eb0d8a21d20aac0e9200624dc4178125942a284c6648d97102214a2074d0030d4603540008419024a2e1c5e48b61062a03a45dd87b31d623bec94c81e5082207f2074c3150d722f5c22887ab142a03a410c8c5f16ea1d1c23484650cba0bba092c12525320a74099c82f142633245f78d9703b60d12092c419000220bc5098cc91b2e1f0c84586f9142a284c50f894f19922fbc4538d971a5619843e18125104a178456291d10e4e1a9446186b90eee2df45ab8b6b083a05f2092c0e517ae0c545ad8b4d16ae29443e684210e6a1074736884302c63bf43fa40e590222d3a06ac88501aa1e8c94c80e5200632a44278c5b19ae14ec15d80fb858a1e543c98a810995039606a9299000203ec4178a151426287c69b8cc71a7a2fbc6c188a720061a8c14e8133170e2eec5cb8bc316963c5422086b7024a17040724133a532285469e829d18fa1a8c5098cc91a560504099806f080e2e3a0a0c8850a762b8207dc0d525321d9c37c81410d4620bc50a8d3d01f601d45dd8b611fba2d2a07dca1319922fbc6cb8d2b053a03ec8e8810882831f5c3d188850f0e08cc66b8857245e150448387490281035606a900302aa2f245e186bf03c1055606a90030d4600044178a15142634f44a78cc9264621846cb8529253207c40aa90bc81ab03543d988850e7a0fec77d41fd96960e2c70b9175126a24f46578cd919be0db436386c50abe09ec2fc802683c317a45b040d5a532035449b81e121322d2a0f0c001253220bc5098cc9142a253c69e80d51b1a0f04991885f200642f429481f102ab0e2c2a840d5a532035408ecbbb179204745a540d5a53220bc5098cc920061a8c14e8d971b1a1f0c31780d50a76284c5f7888510a6213c48185e081ab33240aa80d483bf0fc476683ee83a31404281889081cb2d840f78a7d0d46478418a80e51309067e8358cd123c1060e3e784030c8a0ac20a8c39f02a2154c14b832e82e734dc6638bd7254a31920a8cc1f0aa64acc14b876281f703ec33e83d281f7193c07d8cb281bb1ebc1c340b5904a0c3418b87f90c31028e20981048103154c93e892f040e036c195833480b7083c778403f928628541ff88e70efd000606e8001007e077c0008c49007e07bc06e819e807f016c000803f1a1a3bd43d98d23058a264a01fc03f0042016a01fc547007e016c00f80dd010220bc50a8d3d191228744e78a131b062fbc05180b502ba00042ad8d0d1dea1ecc1c489e90eaa3eec9b286310b9600448128b59076a08e205ad35d175213ac8198baa81530ed405440a38002016c0518877159a0c02051c7b300010206912805b80021ecc77c80a30102000402d803f01ba087405a8b7516c24cac4ce8bc30eaa34ec50a8d3d1c2e079467f8a07179102d664b803f01ba0004354935d16aa13ac1c5807d105a1d5450a8a131a7a3324192842d03ca33fa051c0010f663be401f80dd0002016c040821d016a151c3d9842f105e284c6648d83014605440c187b310c210ec1288f1b07661f0c1d0922f074635ac7c7875514110546051882f142633242178bc31e3610f2051c82f1426360c664842f02a205cc051818396ea172c5cb4173972237ec5b74151905e28744e78a131b06332450a8d3d085e2f0c5368bbd16da2e3c7c1843b0f964094008910105be2b4441f8395020a0c940f29230820b0c441ba40b5843a020402d803f01ba29945d88ba909d620b450a8a13143e34b469e8cc917de229c8a286610b8a01fc49984310ece07f418683c123f6041478a830281030374000803f0f662cfc02d821d01023be459b408196962d0c3978f0e80b703740008eb103ca020405a821d023e016c70b411f96c2057c5aa40b580021cf43d982671d622b34185803f245e2154691815103c20afc15c85531412130475592b30d65020600087b31df62b3401f80dd16962cfc0408b35077629cc10e408180020c2c06e803f245e215469186210aea15e40f080e303c60e6201ac135266500060c18081014e00fc000801f023e07d406e808505e20bac01f80850d6e007c0fa830f10ee317401a8c0117da285c0b98547016a019453f80e908a1072643b8f290fbe01643a48d510f6e1b24183893e83070004010811f007e0a740408937130902062a3808081530e2c4178a15142628740c183091a7a253c34e903717de273c14383271c3202a41e340818002037408f805990ee01640408f28823f489400040f18366)))) (q (q (q (ReplayFast.packedGroup 6 0x33665a8e2a818f012c01c80351d62079406380cd105e28545098cc917de10646c68f831a7a18ec31f850f0782164418689ad1126217a066c0c70f663bec2088419105e284c6648a151b1a331c31d855f17ae17c4506867c818f1ecc77d8411006a20bc50a80c721322cfa063ccc70abe2f5c2f88315141a2d52025c001170e00d45bd882f142633246c8841916ed00e601c80c70752000401a82b7030202142f981ef0c6a0a541ad88611fb628b45158a311b8a05a44b289cf0ac223bc2ea849d0095031e01c81ef01a612ac1d480cd038607bc06380fa819b000401a803903de043412d83a901a6029c25581ef010a000407d89e3145a28ac175890113d6102c0bb839f019a09cc1c2814302d60f5c1018368822b035c19c40d3807200d4000810d04b60ea40698419010a00040c08035056e04540d381ef010a36345168a2b13b2361c48089eb0b02110c0f78035056e00040c0836701621be414a840b1aca0c5c1cf8113019a0bac09d81cf156a1d1c3c0877b04e61f0c89284c125221c7a08ac1c303de0d6c1868bd719b2257451589a1126a3c547ea82d681a700e401a82448177106424b4039905e000405d8b87006a2ec45dd8bc90d72285450d8a1d143e34dc663896517be30cc4e788a7007217cc8298c8717ae157c2b0841b01a60c345a540d3815a2ec424e85f3063e034c8178eb70ba2056434240d3863e02b45dd8bb1085e18cc0698bc30e5203045ba8a7d023622bc08a8b33035a06e458c834f06e1034e0568bbb023a135408d80d2823b122c5ba411b836e05840d183f307de2654169883881a729f408a81b901a6154c51b88cc822b1ae43478061008f1e6c71386de807302ec08e81530072000405d803517762f2435c804709aa10645098d83142a331c5c38b971a5e063c0f04047976210645e48bbb0d722e5c65981e117761ae450a8bd701620c7c5c38a7d06be1a7419f817c807302ec5dd804717861ca450a8cc71a6e00045c3803517622f2435c80391696456498b87ad17ae0c4c015856306424a8a01cc0bb1792011c08a8001006a00e45d840cd873e0d3c976924f066a036c2a784fa813322d4406926e8073054c5c38bc917761ae450a8bd7063e34dc5e187291cc218bc50e89cf143630cc6638a7d0b221a74985831516c23c645ba80391632063c2d3852f1666110c2868e910b2a02641ef81b3141a17fc0b1822d0d1e104408d8f4e80731ca450f88a7142a34dc35c81b900721e6c7138c628073331c69b80990072033208acbbb17861ca401a8bb10d7229f45cb863d142a2f5c50d8c331426166c2c8869d149d01ae35c879b0269011e20c800101762e1c5dd8bc90d7228542c88a131b06331c01a8bb114fa2e5c5eb869d213218e40f0831516960e7c0a98f1916ea1d1c02384d502fa0cfc0c681d30b0a157451c80c10675011e5ba8b97143a34d45098d83142a331c5d88b8714fa08f40c78b1904da06e407981150b0a011c027844315fa01ac455418f869e08b4927417d942a331c50f88a723c23f5469b86b9029622d48dd83de82b312dc29980d311aa267a0aac9650ac2012c2ea414d90e20b842b1413583e61b7a05dce7d006a04d431a8ba702b204d431a803500022eac7838635174e1ae4322864b0c92216c3e688b9106a20fc466899512f6426437c8b7b14ca20bc35c8a151436287450f8d37198e2f5c34e85911b6a229c01b841b0972232c22e8735083a39b405d81630296117c28f41358832053431d8b91210a18ec0008b77171a00d40aa882f142633246cb882f143e229c50e89cf1a6a284c5f78a151a7a331c69b850f0c762974320863f0f9a216c45c8829108624ac46e81350e6a1cdc31481df0cfe407407e8e1882ab18ec5c6882f181e18fc32087cd117224ac466884310b60c7c31d8a5d00022ddc4178a15143a287c69b8cc7139e229c09a873703be06dc0dc867f0b22034c8314135932a39840a5889b0f9e04d40d9853307de10842b3414d883200d45d58ba7029a2ea418287290f15054e91e8d770661053601a8ba71e0e00d45c5864f0c9a1f3445c885b00fe24446f8892b006a00045bd814d00be054c39b82ac82a720ac50a8cc723c1053649588f70df22e2c35c8b7b14ca053439b818f130a077c509831703762fbc1158242829b1ae44158a151a6e39843e7814b8f363bf436f41418f521e3c3c68a11262243a209bc4f1149904d60d9889b0d1d03ee1ad885e81d302c43b240d5883600ac43a88bf0bf60fac2ea40998f2e2fb436e81530055022e397878916c501162fd932e80831ca44dc4035910a03540f7835b006a1e8c020884f01f614ea020d29903860c343d1876700020604442808503e2029c35b900303ea0e2c17882eb028201144808827014a11443ad823f124a2544516800504520d641b680411e6e04dc07e8285123e2372020c6451d2a21940e787c30a861d8440c403581aa07bc442825b01324bec06a825b03de0ea401a80a70956400c0fa840b0082069c5038a2b04a9010620581f501322214946814b0082044c31785430e3100d606a8085075207bc12d801b06b600040c082950df2400c0fa840b01d2069c20c8bd719b2209c4808943126a24a44f6929903860e2c1c9907f006a37bc04581370f96224a074c40b03ea2f5c66c88271246250c49a8929124e03a494c81c30716) (ReplayFast.packedGroup 6 0x39f43b38635174e2cfc186882f00cf0f0450a8a1317ae1adc0924039803200d4000831f00720adc0f7818106b607d431a85f31e020e7c5158a3112ca273c2ea81b10262345424683e100b705fc51689451b8a28ac04e8561009605141914039803200d408f8019001a1e8c01a8001073e28342f8803900b62e1c5d88e9920c62c64060834325da28e41c2832f02de0b2c2bb405b9cfa00e60068019006a00e45d88151085d00e60068019006a18d432281511715006600680190f4600d4000803900b6019c0e181ef03ea04d403e4067800200343d180190072016c01a8075026a019a03ac035053a1a8c006800116c22d3c5aa882f142633245f791cb068e355c10c807516b247ec12f8d8d105e287c453807e80eb1f5c05e405b8f46061408b87531532131498884251d1a01d200cc05b010a00040c081ef001a1e8c3b3835b0032070c18680bb007207d41c5886102da28b45158a3304e624e44a788a7082a3b5c8358f151d9616448ca4039801a1e8c03d800d0f46001c917898f0111006602d81ef001a00e40fa80850032029c35b8fdb0177016c01a80ba823714443ea40dda62e1adc394882f1426332450d8c33142a34dc33491591bda20fc44b810503ee11b203dc4c5077101d62b2807880b700343b380350002016c53e8b8717622eec4178a151426287c6638bef114e01d45e186b700f61a8c5b081c70a6e4dcc11380d302ce3f5405540d3836e0e3c1f740ab8a3e236c290407b8d6e110401c8973169501d6006803500ea006409b932a80b700343b380350002046c09d811d0d46016c03d829d105e284c6648a151b2e02ac06980dd17ad01fe31f8641105201fc46e893303be06e433f90f720c50476006882f142633241e087a310be1f0c08e413b806a046c4178a1317de332450a894f001a1e8c3b386f90fae1e3c13981370d460a746cb813b1f063e14461413b96aa32c459f4137801a1e8c3eb811d8b2e022208dc82f142a284c664803500020064006803900b61a8c03d87670156034c6cb80dd1021002e00581e91cd9037638186fb190a30da069cb5714a220bc39486b7142a284c50f83c91e42331c66488a70c7e190418d81c7107e226c5ed80b7827a00da055cb59105e0c541a98fb480f72e9c5aa82af1751016e5bd8b7f0a620f0450a8a13143e33245f788a7169e3ecc55293731b5e0f341e78511054a20e402d40398f46001c1cf8a0d070a15942a79300803300343d180350fae0bec60e83d10f1e13146ea84250aca15b42ac80dd074e0a3415c828907b60cec00a80d7016e00640d5400d801a00d4000810d03020adc01c87b300f617cc0f7863504b60a541ad8861024228b45158a31082237144b289eb0d3a273c77d85610baa07b42e8849d014e12ac05583e3096e12e435f877d110209dc42140c78bfa41c203dc00d00721ecc365803501a628b449c807b03ea102c06381c300ce0e2c19281e5054d031e006825b03de00040c080d3145a01ec205907903ea00e451988a71b0e25146e2835b006a0a543d9831f1af60bac1bc9205234e3bec20c8411034e125c8f08d6501f2053203dc039001a07bc0698a2d128a24e46e28a2b0002060403d81c301ce0c3409b82eb0446029c08d8bd680f700e4006825b03de034c5168ec500f600d4063831d026e0caa069c00d03de00d415b8d9105e5024e2f986350126198468f8ce50097331c0aa400d809600e43d98035000200340698b8717922ec45b085f3105e0c5450a8a07198e2f0c11a855e81a71a8c069811d196a0bd208ecefb0822047468185f31d8104765aa83150265034e5bd9051169d00360258035105e284c664800d17923c045d5400d807220bc50e89cf143630cc5ef8a1512ca34f4663804b0f661b2c01a800101a629f45c38bb1023a17cc34e8bc30abe418c35f8a07082203042c8830d16960e7c50689c706860d440b78b3303ca04c42bb85d909a212e425b824f0019034e025882f1426332450a8d3d198e00d400080fb023a3c04069411d80721ecc01a80011d621cf477d81e5034210442af85f10be621546928b3e81f73c045bd40c78f6628342b2854f00f2083c110834280b706e449581de8097012c01a8bc917560f044178a131992355c20c8b908097106406386bf009600e43d9803500b629f45d88bc3105e3ac477d8a1503ca104469e88a30be217f442a838922be0f549438b4a80b7031c02580390f6600d407d8efb0822016c41786a3104a1ecc01a8a151426331c4a78cc90abe365c6c685f10eee4dd442a838906d9016e3d9803500b620bc50a8a13198e34f4664811d02371ecc7588efb03ca104408d915e823b2cfc61a8d8c80b728342f885650a9e418c02d8078818f012c063882f023a059c5a541378f6604d63aa8e77011104764178a15198e00e43d981e1141a17c42b2854f0aae158403c80c10a29046e1c48e5f10a9031e01a80c701a6046c4178a1319923634320863f026e012c07d857d105e287c4538a1317de332450a8d3d198e0f042c88e2b10be2d0c3e6830d1c2623b478a889311be072c4d6411b905e284c6648d8d105e00d406380d30072012c3d983c11c56217c16687cd14da28542c88a1f114e28744e78cc70c8218fc34e8bd711020c542948a0d0be215942a790630abe0e4403c841302360a7c56840fb9cfa033495540d39752)) (q (ReplayFast.packedGroup 6 0x24dc019865b2472005c01f829d07b2066c5eb8a1510623404895403f801a00d4019c00f126e000c006801f10f2400c14e8bd7142a00fc418872723fa44ac02885b90a863aa411b84e9259e082a007c00d24e600340ea836b00060a740fc92d110f21f7c794847504ca18bc12b80830d2a20c450a8a1317ae360c8428e6925fd000e0068021000600cc053800d02ba01940fa840b000206040078a5b056e17cc12d86bf0fe2281417584110f66271a019c00d00ea003e00680210006021401980a70d6e00340ae800103024a6415b85f3001e006c12d856b039e01940fa840b029e125447f8a05134227244f7841b0ac2127427f80c110ee48f403385a700a20d3c58691a480cf0a5408980c50d420292032c00d001e00d643b829880670034010800325320adc042800f00020604006815d00360ea443b8123059e3ca403381a90392020c175827906c6073a015c633075d003e0068021001a057400181a7253200ac00781f508160adc00081810be6125c770811304b600cc05386bf0fe20a0c0324033801a4a6402c800f80060adc006815d000206042f9800f034d00ae0068021000600ac1758085001a05740008181034e4a6415b85f3052a096c1d4803303ea102c0528451124623fc502821b043e03e44938fe308460352019c00d02ba000c0d39299056e00040c085f3001f125c770800f022500ae00181a72532125c0158003010a029c35b9299056e00340ae8001030217cc7708113052a003c0fa840b076a22da015c003034e4a6415b800d02ba00040c085f3092e3b8408980850056073c028834f0e9e4a0c01987e906921fb438e8e0f011e118c08a8035114228843c784ed099500ce00181a725320adc006815d000206042f984971dc2044c042802b039e01441a7874f25060ea401981f508164d8c5eb8a050886272c20882471c3900ce1a7839f0ae24bb419a80d701ee1a5c52391248057000c15b800d02ba00040c085f3034e125c77081131d4e029c43b827d00b1003e00680010755000e0068021105e003c001807b00562854663855f0ac2104406080330aa501d652d87b3031500ce4978aed1bc1003e03a8033001e00340ae800300f600ac365882f142a284c50e8cc717de360c4e7855f08221ecc4e393650c62167470e89131bbe07442134075805609bc0064033801e00340158a5b17562ea435f8985062a09bc5aa400f801a00ac52d800300f6418c060805914b60e7c2b88343125e0d4407b80bf00ea4492001c07b001a00ac52d815d00022e045bd882f14262fbc6c1806d00062dfc43b87b30066003c5a789c72701000e006800100062d3c61b821909e5000e0068001073e32b400185530c8e211c0bc8de109ea299a036c82f143e229c50e89cf1426360c50a89651a5a29645bb869d0c621ec42ce806d0022356434285d101f2140425c81a51102223c421818d233e3bf413b88f105fa23141c6813880f7003401585f11a1901d62358a46800700041cf8a0d0aa6000c3de8647040e020486d80db013e0caa015c00d004200aa01ac39f001a04fc0ae80010692041c267821280574a64006887700ce00ac5ab8315105e28545098bd717de24dc61b87df00b23ca410c858f25fd00ae006887700ce48f42f89299000200ac5c08b5b105e368c18a8a1516de2f5c49b862d00b100ae94c800d10ee48f42f8831f006a00340ae802b032620ba015cda30d7229445aa882f142a2874015906280cf48f41cf8cf917da4c840b78350806b1ae4000882f142a284c6c180e5006700045bd800d10ee057413e8299160e3bdc5bb4031839a0a4a015ccc70d3a16445eb89cf190e157c05b841b1332223c0d188d31a9500662f98635142a284c50e8031198e2594664850b139e031c2af85d105be45141fc8966801b006401a800100561b2c019800d052a0adc0f78181038618d42f98f01061a41ec544871314561c5c33981d712ca17442ea8401015e0624447805b91ba03f2006c033001a00ac00c80350002016c5c38bb1169620bc2f98a15198e34f42af841121d21dd40f287530eaa3b5c0b2814080b700cc00680190ece00d4000882f142a284c66480fb0cc2016c31a85f30a1639fc049405b97de332459f83c1061a039c42f8bd70e060492019c00d0056006401a8001063e35c401982b703de06041ad82eb0c6a17cc7808a2d145628c44a28965139e17440d884b3183a1f5c3ed837900b500ce006802b1ae200643d18767006a00040198b8717622ccc41785f3142a286c50e8cc717be30cc4e7855f093a10448748efb0eea07945e187270ea6088c5ba8c73049a11fc24282ff0e22046c342403380ce0064006802b1ae200d41af931d022e1c9c39e882d14263c845f786350065019e00c800d006a20bc5098cc907823c04147815116a900e642183f7110100ae00c800d0f4600d40008075007200ac15b81ef0302021431a85f31cfe3f6c03d8a2a80574c741af8067170e2ec45dd85f3105e110418a8da320c6284c50f88c117b62dd45f7853d114e108c35b814501a62f0c01591c9071a07fa033c767105e39f431a8ba7062a019a03ac075056e07bc0c0808503863c0431a85f314561c4c03dc9650666437c2e840758ece01d453e8b8717622eec5a58467249617cc220830d142a034406480cb118222c41ca842311b61f3c45d8e7a80eb) (ReplayFast.packedGroup 6 0x2060008a7880ff00045e3407d8002076203dc001162d01d60008bae80e300045e7406d80022dca033c0011729019600087c080c700045dc406180022cc202fc00116bd0176350822f10b60d12019c001178100160008005003e0084019405980023eda026c3c3209d012e000804a806b000453c8b5f26a60c3c1c5815b17ca2a94695804326d61efc1f782d50b1624ac181805f00c63c5486183e8800b00d4002404ba55a0972007c7d70f1e1d1c2a1800f103a0ba474e4005843a001201ac001006a2f3a01fcd831992191454a8d190d260b7c0844035800a009e4178a130d9e0004664847700dd003e2a1874710310016000848100022e140008bb9001e001400d8001105e285469e8cc716e639145d7873522b216847ea8173104a1aec8e98026804b00045d78bcf19923e0c53c92ad06ee2e52002c001170a00045dc8001003620bc50a80050042297c4c34005801e006c0028001105e284c6648a15198e29e45e78bc1175e17147c180dc800b0004007801b08f229e41868025091600045d78bcf105e284c956800517290096000882f142a34f463e8a1b17be331c5d784e716621bac8ac8a49064a2f5c710832901a21aec7ea88bb004a0aac013402b80021202007c001090200040078bb8800f050c63f8006801f00040ce80010902003c0158035003e0d5c01080011772297c5af822516e500d643f87df00421d1c2dc85430a5a208440c865f0586313c355402b80022e1400d8035001e00fc017802b0d2a20c450a80011a7a331c69b8bb916e639148ac804a80571f5c015404b80022cc437582d11fa63194611824922be138c1598026807f000400d800f02162e545dc830d007e2dcc722873518be230450a8a1b1a6e331c69e915917ae36d42b186bb01a2032402e802703ee457c15986e4807f000401a801b179e1f5c007810b08f21d1c2dc8543007e014415484b108c60eb47a5843e807f00041868bb914f2139c59886eb106228545098d3d17ae0ca445d889911560134639821f06e500d6000801b0067297c84c402f8afe1d1c40a81c4801f0004240800f00520d5c010801f00022ee452f8b1716be033c18786d8801f00042408001001e2e12014c0011709003e0008bb90052003c00d800123921f5c58b8b73112a2cc4015c7491e2e154a007c0011772006c000800e80530004240802900022e5458b80f308ee3b9a014c02916022cec0799209105e110c5098bef01c60af40ca8219069500a6000801b170a00045dc800f94be2c5c186800e803700045a4400f819e1b62006c019105500166648f8306ed000e41f884310ea1fd42fc901c8003003c365800d0006007c0ae80010036008477a8d0d04b605ec18680050aee316c1458035014e1afc0de4005801a000c00f801b061a008412d800f1a1a17c477a83890f6621dc000818109de335c0fa82c51d62029c3f882170009006e007800d1dea34340bd85f107121ecc010801b0006007c365815d000200bc33d8577105e134462d8a151426287401a8cc71a7a2fbc6c189cf00664c5c20b802b061a281c19280d917222cb42ce8455005100ce0368b80805f00fc0178033001e003468685f11dea0e243d9802110ee000c00f804b142a20c4393872f0e6200145d58b6f165a335c2a18674800b1afc50288270822001495f86f6809700bc006800f1a1a17c477a83890f66000c00f8d3d1dae0794076403f801a000c186801e806700340078ef51a1a05ec2f887b300362ea466b82c501da2854418872717e900be007800d1dea34340bd87b3004221dc00d8003003e00045bd8b7f170213bc0618f3f076a00cc4a18a151916022c418402b802e2ef200dc00f0516003200bc30d093a17cc66390111a1640dc34e8bd7110221d403888d911de03f47379151002700ac025400f801e004c15b8085000206040068003003e05740178021021a096c01f89431396029c2f9856b0d6e0a54186825f11fe209c00d8a0513de001421184ff002e0184078403f80260034010825b005e000c00f80a700670c34503402f801a05740078013056e00040c085f3010a21dc16787df1e520994317802f1286272c342852b001a004c010825b059e0ecc1d487df10ee09940078001021a3ca40c080850006007c1868033006a1edc0fa81c90a5a0e2c175912f039d00ce18686710a460d141518d9a805f057415b8cc720a647cc0e7401b81a20e5c6f94013801a00840068003003e004c4178a15126e261a009c00d02ba004c00d8003001e007c0008877059e1f7c79480350392048c132829d03c6020c13c869500ae20c450a8cc71a7a2f5c97f858d0b2604b42a685f3030d006e001800f001a007c0ae800114b22e045bd830d015200d45a74013801e003402c800d002620941678f290766291c172837b0e4e08645f94013801a000c84c801e801f0034010800d02ba003c12d83a90036000c00f830d0002060404282950026029c5038cd9124623fc4a189a1126a249c4f7825f008a321c27f80170f9e1fd44528839031a062407a8191068a176c11381a4802f07dc1ca8ed68027003c001800d02ba00040c0801f03f20dac1d981f5071649cc0fa825b07520c340428295034e16a42a58bd719b223fc11f85a5128626bc4d0893513de03446438f37002600bc0fb8f851a4e130a007c00d0042003c001800d10f2))) (q (q (ReplayFast.packedGroup 6 0x45245098cc917de48140148a1f114e286c6198a15198e34dc040810b008200bc03391e100a200ec2af8145083604ba028c67b0102005c02a807f1cc201ac0c14041802e00f602a809c804b018c00a80612292284c038808500ea02fc01e80248037018c00a80612292284c6648071043a02fc03786ce802b0004085823d00820204031807108fa00a400a806d015e1cd46d18163259a20ac50a8a131a6e33245f78661017e446c42f8d2b028a02d444940158002005c02e847d00e2018c020834f00a21d842dc85430b0e0aa400a8271096201e4202807f00060eb427b90e10202006a02ec07500e2010405f8a728083000400b808100c601c402e867b08fa0154014807f0152005403680af0e6a20ac50a8a131a6e332473086dd0f3610640338da302c6060a00ac071002a0aa405f80330886010202ec82f1426009620c802480ab02240008007052e263c86987a507e900b60438000802b00043a48587002a31fc02a401f8f1a1e3c13184c5098e051c942401780e6007c02e815d002e017c3ef84f30e7a08640418949124a00b4063401f80ba01cc033805f002e20bc5098d8302ba1f7c55884430b3a007c03a4073802e017402f807300da13cc10c808b00c23a6c5098bef0105022e0f5855280e7005c316805c80bf017c02e8315004202a44c2406995ea022202ec05f002e01c402e8315011604ca02ec07100c6017c00b86f9105e284c6648bef062a448c02e402d90fe00b2032c07d13e626fa02ec315079647441e988c280af222c00040558002150c2dc8527069e014413884b109ee019200ac0010a861d1c2dc834f00a20aa4941826b08c6005406b80fe802b205492880148097000421a80df0b6615ec21e89a300d224ba00bc033002e008403f90d500bd01161068755044209d200bc00100e2005c0498d71014a3c1a006c02900e201d400687c51eb9006e06b812a802f00cc03186b70e52128c02f4005863e0006015801700360004002873d10fe1f7c016c7ff05ca21aa00fc7df10fe095c2a1802d0a5a1a0a00bc00102ba001400d87df1fb2110c00b882f1426360c033859d00e9005e0028001003e00840ae86cb00fe01d44178a15142628745f78d83139e151c014924b0192005a00dc001003e008403f832d0065003e6768f9100f10006038802b0002003c001c067017e446a000c02b000a012c00085470006006c022873d1ba2010c046882f14263324038804f0f861c7405089d6809f02fc42f4045800a012c00085470006006c39e804300aa096417385528087150c2cf84690916496200dc65d0e7a00bc2d181bf0206154c2ca927d08de015c0ee8127017a12a40bc80730d5d000e002873d1b3a205400a82c70cca416c1208a6b032e001439e80030f6a10e480d4003800a1cf417c881c800300ac000800f003601c4040803300ce191488d8963019622341e183c508aa1c0441f810513090006038801b0066151c000804302fe003c025808100da00a4397841d105e28545098a1f198e34f466488a7008a45142e28199107e23dc49587cf072a000c03d804f014d000e1c180a31bdd0006019804b000a025c3a985430086003c00d80a7005202040bf800100f620bc90f830d142a284c2fd90c117ae25646638cc9072a1b0c8a285c5000500062cf865d037e040c02886ad000210cc8e08126808701c400d80a70066010c007804b00da1cbc4168a151436284c50f8d3d186633245f788a7228a17143308199107e23dc495804f00f619848a28081017e3864430830d01d6256402e404f847a19ec0858547017e00a40ef830d20d606ea021c01b0096001401980a700860cb403f40438b3e1d4c2a187a100861f6c929878d103a005428e8261095d010e3a98d04806b00cc033806d1dd23a52007c00f0055008e31784a6801f0014027804b006a1064021808f01220014185882f142a331c00785f10045003e0a485490e7a12d4044840f093613343d08201001d023e20c808f01231cf4044821d1bb20242047c73d012a026a021c4190e7a0874021808d011e02461b287dc811f06fc2a4873d0a8616e40e086ad19da08ec10280888087087439e8043011e024404dc6650111024620c873d01221f72047c73d06c9010e2a185b9083e025439e834d02ad00d6038801b009e1be402584190102019c02f808b006a0e2c0ad8aa517ca3acc1878d2b00864dac1f782ff0b16026c46188f7011e01ec4178a151a7a40dc79b914d03cd023e33d810b043a06ec0cf8028809f00ac038801b0066013c066807e809f00cc02580050f42034c1ee91cd002a05fc20c821d0cf602040148067105e258c50a8a1b142628746638db519922fbc69a85c5105220d441c89c1133e22ac027806d018a1cbc8908535090e104c464404f809600143d083dd014e11e4014867b047a0354027807b0046023c85284df0c0103562a184ba81a701c4015801b006a08f4053404b805601d4038815f0832012a053c0bf014d0016002802a80e720143564001800201ca068c0010851033e000817481970004094404980020122063c0011349031600093088077000401d40c3800211ca05fc00108ed02ee0008e52815f000472240a98002297a011c0010045029e000835c814b0004979409d80024c4a049c00102e1023e0008e10811700049a940858002139a041c0011985) (ReplayFast.packedGroup 6 0x20c45098cc9000a00c4038873d017e217c3e180371e02000c03a803b8086090405e89d70432079400980ce806f0014018800d00f620c45098071199202fc42f87c30e7a10644a080668063003403d883114262fbc664803300e2001400b80bf1c56217c03f87c30f4201a42cb80610446090c017c55300cd00b60028023006601c4002800d002e0004195802f0066005c0008061044600343d081191df2016c06781e5005a0172017c07f1e8e0272013c7c31c61008e00680170e7a000456680570656011403c803d005d006e00681af077e03bc1f7838900330304039400b80ee006c020400180261d54000896d19da00f402840099dee001e1ab8074800b003403d80110052005c00280211062287c453815d00fe285434e8cc71a6e02a4031835700ea030c06885f3008e00c42af400580c60044014882f142a34dc003807f1cc20204002806100d6002400587ce80130024038882f14263324003807f1172013a005c011005220bc50f88a7142a331c05f91e0801320bc5098cc900e21984759841900cd001603880110052003403d882f14263324003807f009a018c50a8d371cc202a450f88a7143a34d4040801706be08f405f8d2b10c2052c002883912561f3c0da81de800b02040d7819120ee0012003c767002200a4006807b105e286c6da8bdf142a331c509807100c6020400b80070cf601546438009007e00cc03387d7239201b4057816300160184148845f0886265c39287230fe9002e0088029002e015400480330ece20bc5098071007e019c8e480af02c6018c0368da3199219845f78a151a6e020411e80bf118602d48e84009802200a4006807b105e28546638063000e005c02a8c8700e2284c66486610ece287c4538a1d1a6a360c50d8c3312ca34dc04086b7238619a40cc8835107e2f6c4f8897b131a009c033801900c2002c00488750782106c0e3879d23e1002600480ad016202cc25e8561017604442ed85f10b3e150c0114019802e01543b3823d0031009e00b835f223603a40874019905e28546638c87143e229c04080bf062e02dc0e385fb0105001e00b8767002200a4006882f143e229c5098cc900e201d406180191f06001c0138033006e0ecc1c08045003e131425f403790be36a4461402780e20044014800d00f620bc50e89cf1426332403a80c31a7e3e0c50f88a7143630cc50a8cc71a6e018c04091c3107224ac0138061039a3f543e78f33141d009e11e80bf03bd0046006807b002e0874008835700ea20c45098d831dee1b3a008c21d004e01c2006c017001a0d5c00b8011007600340328037006613cc39e857100de02843da805f00a100de006806500ce01d4008803b00c2008403f80810e621afc11188331436284c10a8c331b061f1c3e4870f0f6220fc8198455006d019603a801100760184006802100fe05742a380290be620bc50a8a1b143a331c34e8c33139e157c24e8411007200cc03285528073020439890330d7e4c2c111869106321c3c3e38038800b001404c4083800a02aa000cd7b000101f64e3800080e70844000406f83160002034cd71000101961b0800080bf0884000405d8672000202dc2b50001014698d800080970d5400040498ae60002022d0d30001010686d8000807b0384000403586760002017c337000100961cd8000803f0e74000401b841e000200ac2070001004e10680008023005c0068357001a00840ae808100c601fc05480750026019c4178a151436284c50e8bd70d3a34dc6198d83139e0c642ce87b10022110c00a80330fbe006c3a4871a803718c4031808100c2021438d806b0e8e01b4880902511d100563948a4e802701d40068021015201fc031815d002600cc316806d18be285466385470091004e040801706be1ca44168a15143628746638c33139e4c2c2a380290be616444608bdb0d3a127420d80b7110223bc009400d8002005c00a8071001a006c00f873d008a000c0178af50aa5007e00d8071003e00d4019801b00e2005401d8061021615f41258a13199219842e291451052237405f825323f60c6407e401f802e005401d806100661cc400d80710006092c50d8c33004a027200dc001002a005c10e801f0e7a006c034401f802e005401d806100661cc41258a1b186601c401d803c801b01c400a803b00c201d400f8635001a01b439d88331426332405f8860801b005401d8061003e0034019807500e2012c01480030ca20482006c0750e620034025854700da019c4198e6b0b95007e00b80150076006c020801f0e7a015c032401f802e005401d8061003601b439d88331426332450d8c33008201f403880bf013a217c3e1801e808b000406f8acd21a609a2020c0010f4233b41ce814301b624bc7c4403b808a0002012c0010a4e046415a85528037015400087530936222c86980790286036c497936c802b0014085801500c2018c0428071229228545098a1f198e33245f788a7003600a401280af007602fc695885f0082198405d911b02c6051416e82e0808300a403680612292284c6648a151a6e10640338da302c6014201dc005005201b45f78cc900e2042c03a8f83017e355c695885f07621682012c01b00c6005403091491426332450a8071010a042c01280bf1a56218401d86610006191401780330b8a1adc12988290b22016a01dc00500c2)) (q (ReplayFast.packedGroup 4 0x340008017000605741ab8075000a002c037802919da00649254005802e000c000835700ea00343ef815d00f600143938085105e3c5c5098d831dee00ba001c00d00f60004002872700e20024003800b005220bc67d8a1300ea332405f800310be1f0c01d400b80460002004c071000200140428063017e1cd403680072236122c03340078002001405f8071001a01ec393841900ce20bc0798a1319922fbc6c1885f004e0d2a000c005002e0024007815d00661cc4397806100da0004014800b0be6001a005c0090026002c4bb8034801f0024002803300e21cc40308069014a02fc65b400b800a1c9c00b8025003e003a004c00500c61ca40194005801a005c016815d00f620c45098d83000a002403340058022002c002800d0aa60124195809f24f9002e0058029005a0574002800d002e00541ab8ced01a2006600f8018802b003403d800b0052005c01680211062287c4538a1d1a6a286c6198a15198e01fc019815d20660c5c002835700ea006c2f9855f082200e403e8060801701640028017006200040058045086e00cc0308223001a014c03f86bf00f603cc1f3918900da110c3a986fe8017005c002802d001a0cac005815d00e6012c01e8015003a0d4410480b8803b05741bf8381053602e4046801c80630084016c00d005a) (ReplayFast.packedGroup 0 0x56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h58 h59 h61 h62 h64 h91 h105 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2890 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z3825,Z875,Z875⟩,(R u1 Z1659 1),(R Z2353 u62 62)⟩,⟨⟨(R u71 Z301 71),(R u120 Z3301 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3940,Z1022,Z1022⟩,Z1805,Z2444⟩,⟨⟨Z504,Z3483,Z504,Z504⟩,⟨(R u32 Z1174 32),Z4016,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1965 7),Z2606⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4118,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2910 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3866,Z905,Z905⟩,Z1707,Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3333,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3960,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,Z2473⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,⟨Z1277,Z4037,Z1277,Z1277⟩,(R u71 Z2000 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3707,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1516,Z4137,Z1516,Z1516⟩,Z2255,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z3901,Z954,Z954⟩,Z1745,Z2392⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3572,Z610,Z610⟩,⟨(R u27 Z1336 27),Z4056,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u120 Z2051 120),Z2676⟩,⟨⟨Z778,Z3746,Z778,Z778⟩,⟨(R u32 (R u27 Z1541 27) 32),(R Z4156 u62 62),(R u32 (R u27 Z1541 27) 32),(R u32 (R u27 Z1541 27) 32)⟩,Z2271,Z2804⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z3921,Z989,Z989⟩,Z1774,Z2418⟩,⟨⟨Z466,Z3432,Z466,Z466⟩,⟨Z1132,Z3998,Z1132,Z1132⟩,(R u6 Z1924 6),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3618,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1431,Z4089,Z1431,Z1431⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1585 u91 91) u96 96),Z2306,(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2896 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3837,Z882,Z882⟩,(R u105 (R u65 Z1675 65) 105),Z2359⟩,⟨⟨(R u71 Z309 71),(R Z3313 u96 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3944,Z1034,Z1034⟩,(R Z1821 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3495,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u120 Z1202 120),Z4022,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1973 7),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1481,Z4123,Z1481,Z1481⟩,(R u105 Z2197 105),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z916 27),Z3881,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1721,Z2379⟩,⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3964,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2480⟩,⟨⟨Z576,Z3542,Z576,Z576⟩,⟨(R (R Z1293 u28 28) u58 58),Z4041,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2005,Z2649⟩,⟨⟨(R u71 Z732 71),Z3713,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1528 u96 96),Z4141,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2259,Z2784⟩⟩,⟨⟨⟨Z161,Z3199,Z161,Z161⟩,⟨Z963,Z3905,Z963,Z963⟩,Z1749,Z2396⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,Z2511⟩,⟨⟨Z622,Z3578,Z622,Z622⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z4061 u62 62),(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u121 (R u105 Z2096 105) 121),(R u120 Z2680 120)⟩,⟨⟨Z792,Z3758,Z792,Z792⟩,⟨(R u27 Z1546 27),Z4161,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2276,Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z3925,Z999,Z999⟩,Z1780,Z2424⟩,⟨⟨Z474,Z3439,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨(R u70 Z661 70),Z3625,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1445,Z4105,Z1445,Z1445⟩,(R u105 Z2144 105),Z2701⟩,⟨⟨Z849,Z3792,Z849,Z849⟩,(R u32 Z1601 32),(R u105 Z2313 105),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2902 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3854,Z892,Z892⟩,Z1693,Z2363⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3948,Z1041,Z1041⟩,Z1826,Z2462⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3505,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1225 57),Z4026,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1978 7),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3684,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1486,Z4127,Z1486,Z1486⟩,(R u105 Z2211 105),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3885,Z931,Z931⟩,Z1730,Z2383⟩,⟨⟨(R u1 Z382 1),Z3355,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z3968,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1851,Z2485⟩,⟨⟨Z580,Z3548,Z580,Z580⟩,⟨Z1309,(R Z4046 u62 62),Z1309,Z1309⟩,Z2022,Z2656⟩,⟨⟨Z746,Z3719,Z746,Z746⟩,⟨(R Z1533 u96 96),Z4146,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2263,Z2788⟩⟩,⟨⟨⟨Z187,(R (R Z3206 u122 122) u125 125),Z187,Z187⟩,⟨(R Z976 u28 28),Z3911,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1757,Z2404⟩,⟨⟨Z440,Z3415,Z440,Z440⟩,⟨(R u7 Z1116 7),Z3988,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1905,Z2547⟩,⟨⟨(R Z631 u69 69),Z3593,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1416,Z4080,Z1416,Z1416⟩,(R u121 (R u105 Z2104 105) 121),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z802 1),Z3763,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1552 27),(R (R Z2297 u41 41) u61 61),Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3261 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z3929,Z1003,Z1003⟩,Z1794,Z2430⟩,⟨⟨Z481,Z3446,Z481,Z481⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1452 u61 61),Z4110,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u105 Z2150 105),Z2707⟩,⟨⟨Z856,Z3810,Z856,Z856⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2329,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2906 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3861,Z898,Z898⟩,Z1699,Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3325,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1831,Z2468⟩,⟨⟨Z559,Z3515,Z559,Z559⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4031,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1993 71),Z2639⟩,⟨⟨(R u71 Z717 71),Z3691,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1506 u62 62),Z4132,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2251,Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3098,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z949 u91 91),Z3897,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1741,Z2387⟩,⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3974,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3566,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4052,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u120 Z2043 120),Z2663⟩,⟨⟨(R u32 Z758 32),Z3733,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R u32 Z1537 32),(R Z4151 u62 62),(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2267,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3211,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z3917,Z982,Z982⟩,Z1768,Z2412⟩,⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u7 Z1126 7),Z3994,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨(R u6 Z642 6),Z3613,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4084,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u105 Z2112 105),Z2688⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1581 u91 91) u96 96),(R (R Z2301 u41 41) u61 61),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1011,(R Z3935 u62 62),Z1011,Z1011⟩,Z1799,Z2434⟩,⟨⟨(R u27 Z490 27),Z3470,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1163,(R Z4012 u62 62),Z1163,Z1163⟩,(R u70 Z1951 70),Z2594⟩,⟨⟨(R u70 Z677 70),Z3647,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1462,Z4114,Z1462,Z1462⟩,Z2161,Z2716⟩,⟨⟨Z866,Z3817,Z866,Z866⟩,(R u1 Z1647 1),Z2334,(R u120 Z2886 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2891 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3830,Z876,Z876⟩,(R Z1661 u41 41),Z2356⟩,⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3941,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1806,Z2450⟩,⟨⟨Z507,Z3488,Z507,Z507⟩,⟨(R Z1186 u56 56),Z4018,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1967 7),Z2607⟩,⟨⟨(R u7 Z691 7),Z3658,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1478 u125 125),Z4120,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z35,(R u120 Z2911 120),Z35,Z35⟩,⟨(R u27 Z907 27),Z3868,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1710,Z2376⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3335,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3961,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1842,Z2474⟩,⟨⟨Z572,Z3530,Z572,Z572⟩,⟨Z1286,Z4038,Z1286,Z1286⟩,(R u71 Z2002 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3708,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1517,(R Z4138 u62 62),Z1517,Z1517⟩,Z2256,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z955,Z3902,Z955,Z955⟩,Z1746,Z2393⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1884,(R u57 Z2503 57)⟩,⟨⟨Z616,Z3574,Z616,Z616⟩,⟨(R u27 Z1339 27),Z4057,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u120 Z2054 120),Z2677⟩,⟨⟨(R Z786 u96 96),Z3749,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R u32 Z1543 32),Z4157,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2272,Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3236 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z3922,Z992,Z992⟩,Z1775,Z2420⟩,⟨⟨Z469,Z3433,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3999,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3619,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1434,Z4102,Z1434,Z1434⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2693⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3787,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1589 32),(R u105 Z2307 105),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2897 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3839,Z884,Z884⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3945,Z1035,Z1035⟩,(R Z1823 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z527,Z3498,Z527,Z527⟩,⟨(R Z1210 u96 96),Z4023,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1974 7),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3666,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1482 32),Z4124,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R u105 Z2198 105),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3882,Z921,Z921⟩,Z1722,Z2380⟩,⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3965,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,Z2482⟩,⟨⟨Z577,Z3545,Z577,Z577⟩,⟨(R (R Z1295 u28 28) u58 58),Z4042,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2011,Z2650⟩,⟨⟨Z735,Z3715,Z735,Z735⟩,⟨(R Z1529 u96 96),Z4142,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2260,Z2785⟩⟩,⟨⟨⟨Z162,Z3200,Z162,Z162⟩,⟨Z964,Z3906,Z964,Z964⟩,Z1751,Z2398⟩,⟨⟨Z433,Z3410,Z433,Z433⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨Z625,Z3579,Z625,Z625⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4062,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u121 (R u105 Z2098 105) 121),Z2681⟩,⟨⟨(R u1 Z795 1),Z3759,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u27 Z1547 27),(R Z4165 u62 62),(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2280,Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3258 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3926,Z1000,Z1000⟩,Z1784,Z2425⟩,⟨⟨(R u27 Z477 27),Z3441,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨(R u70 Z664 70),Z3629,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1449,Z4106,Z1449,Z1449⟩,(R u105 Z2145 105),Z2703⟩,⟨⟨Z850,Z3803,Z850,Z850⟩,(R u32 (R Z1608 u28 28) 32),(R u105 Z2315 105),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2903 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3858,Z894,Z894⟩,Z1695,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,Z1827,Z2464⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3508,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4027,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1979,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3686,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1487,Z4129,Z1487,Z1487⟩,Z2214,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3886,Z937,Z937⟩,Z1731,Z2384⟩,⟨⟨(R u1 Z385 1),Z3372,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2486⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,⟨Z1312,Z4047,Z1312,Z1312⟩,(R Z2034 u56 56),Z2657⟩,⟨⟨(R u32 Z749 32),Z3721,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1534,Z4147,Z1534,Z1534⟩,Z2264,(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z188,(R (R Z3207 u122 122) u125 125),Z188,Z188⟩,⟨(R Z977 u28 28),Z3912,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1758,Z2409⟩,⟨⟨Z442,Z3417,Z442,Z442⟩,⟨(R u7 Z1118 7),Z3991,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1909 6),Z2551⟩,⟨⟨Z633,Z3596,Z633,Z633⟩,⟨Z1417,Z4081,Z1417,Z1417⟩,(R u121 (R u105 Z2106 105) 121),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z804 1),Z3773,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1553 27),(R Z2298 u41 41),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3263 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3930,Z1004,Z1004⟩,Z1795,Z2431⟩,⟨⟨(R u27 Z484 27),Z3456,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3642,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1454 u61 61),(R Z4111 u62 62),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u105 Z2152 105),Z2710⟩,⟨⟨Z858,Z3811,Z858,Z858⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2330,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2907 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),Z3862,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1701,Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3327,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1836,Z2469⟩,⟨⟨Z561,Z3517,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4032,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3692,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1512,Z4133,Z1512,Z1512⟩,Z2252,Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u91 91),Z3898,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1742,Z2388⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3378,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1091 70),(R Z3975 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3568,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4053,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u120 Z2045 120),Z2667⟩,⟨⟨Z761,Z3735,Z761,Z761⟩,⟨(R u32 Z1538 32),Z4152,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2268,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3231,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z983,Z3918,Z983,Z983⟩,Z1769,Z2414⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u7 Z1127 7),Z3995,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨(R u6 Z644 6),Z3614,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4085,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,Z2117,Z2689⟩,⟨⟨Z814,Z3780,Z814,Z814⟩,(R (R Z1582 u91 91) u96 96),(R (R Z2302 u41 41) u61 61),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3295 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,(R Z3936 u62 62),Z1013,Z1013⟩,Z1800,Z2435⟩,⟨⟨(R u27 Z493 27),Z3471,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1164,Z4013,Z1164,Z1164⟩,Z1952,Z2595⟩,⟨⟨(R u70 Z679 70),Z3651,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1468,Z4115,Z1468,Z1468⟩,(R Z2169 u122 122),(R Z2721 u61 61)⟩,⟨⟨Z868,Z3821,Z868,Z868⟩,(R u1 Z1650 1),Z2336,(R u120 Z2887 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2893 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z3833,Z878,Z878⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨(R u71 Z303 71),(R u120 Z3304 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3942,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1812,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z521 u91 91),Z3489,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1193 120),Z4020,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1968 7),Z2610⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4121 u62 62),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z909 27),Z3875,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1715,Z2377⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3337,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3962,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1843,Z2477⟩,⟨⟨Z574,Z3531,Z574,Z574⟩,⟨(R (R Z1291 u28 28) u58 58),Z4039,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2003 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3710,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1525,Z4139,Z1525,Z1525⟩,Z2257,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z3903,Z957,Z957⟩,Z1747,Z2394⟩,⟨⟨Z425,Z3386,Z425,Z425⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,(R u57 Z2505 57)⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4058,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,Z2059,(R u120 Z2678 120)⟩,⟨⟨(R Z789 u96 96),Z3756,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R u32 Z1544 32),Z4159,(R u32 Z1544 32),(R u32 Z1544 32)⟩,Z2273,Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3923,Z994,Z994⟩,Z1777,Z2421⟩,⟨⟨Z472,Z3434,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4000,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1926,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3620,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1436,Z4103,Z1436,Z1436⟩,(R (R Z2142 u41 41) u58 58),Z2697⟩,⟨⟨Z845,Z3789,Z845,Z845⟩,(R u32 Z1590 32),(R u105 Z2309 105),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2900 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3840,Z886,Z886⟩,(R u105 (R u65 Z1681 65) 105),Z2361⟩,⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3946,Z1037,Z1037⟩,(R Z1824 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4024,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1976 7),Z2617⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1483 32),Z4125,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2201,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3883,Z925,Z925⟩,Z1725,Z2381⟩,⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1849,Z2483⟩,⟨⟨Z578,Z3546,Z578,Z578⟩,⟨Z1306,Z4043,Z1306,Z1306⟩,Z2013,Z2651⟩,⟨⟨Z739,Z3716,Z739,Z739⟩,⟨(R Z1530 u96 96),Z4144,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2261,Z2786⟩⟩,⟨⟨⟨Z163,Z3204,Z163,Z163⟩,⟨(R Z973 u28 28),Z3907,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1752,Z2399⟩,⟨⟨Z434,Z3412,Z434,Z434⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,(R Z1901 u69 69),Z2542⟩,⟨⟨(R Z627 u69 69),Z3589,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4078,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u121 (R u105 Z2100 105) 121),Z2682⟩,⟨⟨(R u1 Z798 1),Z3760,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,Z2285,Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3259 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3927,Z1001,Z1001⟩,Z1786,Z2427⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1450 u61 61),Z4107,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u105 Z2147 105),Z2704⟩,⟨⟨Z852,Z3805,Z852,Z852⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u105 Z2320 105),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2904 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3859,Z896,Z896⟩,Z1696,Z2366⟩,⟨⟨Z315,Z3322,Z315,Z315⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,Z1828,Z2465⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3509,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4029,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1988 71),Z2626⟩,⟨⟨Z709,Z3689,Z709,Z709⟩,⟨(R u32 Z1492 32),(R Z4130 u62 62),(R u32 Z1492 32),(R u32 Z1492 32)⟩,(R Z2221 u123 123),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,Z3095,Z88,Z88⟩,⟨(R Z945 u91 91),Z3895,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1733,Z2385⟩,⟨⟨(R Z391 u41 41),Z3373,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1079,Z3970,Z1079,Z1079⟩,Z1860,Z2487⟩,⟨⟨Z596,Z3563,Z596,Z596⟩,⟨(R (R Z1317 u89 89) u122 122),Z4049,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z2035 u56 56),Z2661⟩,⟨⟨(R u32 Z751 32),Z3722,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R u32 (R u27 Z1535 27) 32),Z4148,(R u32 (R u27 Z1535 27) 32),(R u32 (R u27 Z1535 27) 32)⟩,Z2265,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z189,(R (R Z3209 u122 122) u125 125),Z189,Z189⟩,⟨Z978,Z3915,Z978,Z978⟩,Z1760,Z2410⟩,⟨⟨Z443,Z3420,Z443,Z443⟩,⟨(R u7 Z1120 7),Z3992,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1912 6),Z2553⟩,⟨⟨(R u6 Z635 6),Z3598,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1421,Z4082,Z1421,Z1421⟩,(R u121 (R u105 Z2107 105) 121),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z806 1),Z3775,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,(R (R Z2299 u41 41) u61 61),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1005,Z3933,Z1005,Z1005⟩,Z1796,Z2432⟩,⟨⟨(R u27 Z486 27),Z3462,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3644,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1456,Z4112,Z1456,Z1456⟩,Z2154,Z2712⟩,⟨⟨Z860,Z3813,Z860,Z860⟩,Z1640,Z2331,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2908 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3863,Z902,Z902⟩,Z1704,Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3328,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3958,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,Z2471⟩,⟨⟨Z563,Z3519,Z563,Z563⟩,⟨(R u57 Z1235 57),Z4034,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3694,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1513,Z4134,Z1513,Z1513⟩,Z2253,(R (R Z2777 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3899,Z951,Z951⟩,Z1743,Z2389⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3380,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1093 70),(R Z3976 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R Z604 u5 5),Z3569,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1321 u122 122),Z4054,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2048,(R u120 Z2674 120)⟩,⟨⟨Z769,Z3737,Z769,Z769⟩,⟨(R u32 (R u27 Z1539 27) 32),Z4153,(R u32 (R u27 Z1539 27) 32),(R u32 (R u27 Z1539 27) 32)⟩,Z2269,Z2796⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z985,Z3919,Z985,Z985⟩,Z1771,Z2415⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨(R u7 Z1129 7),Z3996,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1921 6),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3615,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4087,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,Z2135,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1583 u91 91) u96 96),(R u105 Z2303 105),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3296,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,Z3937,Z1017,Z1017⟩,Z1802,Z2437⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨(R u32 Z1165 32),Z4014,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1958,Z2601⟩,⟨⟨Z682,Z3652,Z682,Z682⟩,⟨(R Z1475 u89 89),Z4116,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2170,(R Z2722 u61 61)⟩,⟨⟨Z872,Z3823,Z872,Z872⟩,(R u1 Z1653 1),Z2340,(R u120 Z2888 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2894 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3835,Z880,Z880⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨(R u71 Z308 71),(R u120 Z3307 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3943,Z1032,Z1032⟩,(R Z1820 u44 44),(R Z2457 u44 44)⟩,⟨⟨(R Z524 u91 91),Z3491,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1196 120),Z4021,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1971 7),Z2613⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4122,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2195 u44 44) u59 59),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z913 27),Z3880,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1716,Z2378⟩,⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u6 Z1067 6),Z3963,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1846,Z2479⟩,⟨⟨Z575,Z3534,Z575,Z575⟩,⟨(R (R Z1292 u28 28) u58 58),Z4040,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2004 71),Z2647⟩,⟨⟨(R u71 Z730 71),Z3712,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1526,Z4140,Z1526,Z1526⟩,Z2258,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z141,Z3198,Z141,Z141⟩,⟨Z958,Z3904,Z958,Z958⟩,Z1748,Z2395⟩,⟨⟨Z428,Z3388,Z428,Z428⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,(R u57 Z2506 57)⟩,⟨⟨Z619,Z3577,Z619,Z619⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4060,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u121 (R u105 Z2093 105) 121),(R u120 Z2679 120)⟩,⟨⟨(R Z791 u96 96),Z3757,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R u27 Z1545 27),(R Z4160 u62 62),(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2274,Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3247,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3924,Z998,Z998⟩,Z1778,Z2422⟩,⟨⟨Z473,Z3437,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨Z656,Z3623,Z656,Z656⟩,⟨Z1440,Z4104,Z1440,Z1440⟩,(R (R Z2143 u44 44) u58 58),Z2700⟩,⟨⟨Z847,Z3791,Z847,Z847⟩,(R u32 Z1595 32),Z2311,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2901 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3841,Z889,Z889⟩,(R u105 (R u65 Z1684 65) 105),Z2362⟩,⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3947,Z1039,Z1039⟩,(R Z1825 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z532,Z3501,Z532,Z532⟩,⟨(R u57 Z1223 57),Z4025,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1977 7),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3677,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1484 32),Z4126,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R u105 Z2207 105),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z928,Z3884,Z928,Z928⟩,Z1727,Z2382⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3967,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,Z2484⟩,⟨⟨Z579,Z3547,Z579,Z579⟩,⟨Z1307,Z4045,Z1307,Z1307⟩,Z2016,Z2655⟩,⟨⟨(R u32 Z745 32),Z3718,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1531 u96 96),(R Z4145 u62 62),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2262,Z2787⟩⟩,⟨⟨⟨Z164,(R (R Z3205 u122 122) u125 125),Z164,Z164⟩,⟨(R Z975 u28 28),Z3908,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1754,Z2401⟩,⟨⟨Z437,Z3413,Z437,Z437⟩,⟨(R u7 Z1113 7),Z3987,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1904 u69 69),Z2545⟩,⟨⟨(R Z628 u69 69),Z3591,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1415,Z4079,Z1415,Z1415⟩,(R u121 (R u105 Z2102 105) 121),Z2683⟩,⟨⟨(R u1 Z800 1),Z3762,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1550,(R Z4167 u62 62),Z1550,Z1550⟩,Z2291,Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3260 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z3928,Z1002,Z1002⟩,Z1789,Z2429⟩,⟨⟨(R u27 Z480 27),Z3445,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1451 u61 61),Z4108,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u105 Z2148 105),Z2706⟩,⟨⟨Z854,Z3806,Z854,Z854⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2326 u125 125),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2905 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3860,Z897,Z897⟩,Z1698,Z2367⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3955,Z1048,Z1048⟩,Z1830,Z2466⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3512,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4030 u62 62),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1991 71),Z2630⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1493 32),Z4131,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2250,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3097,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z948 u91 91),Z3896,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1736,Z2386⟩,⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3973,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1866,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3564,Z599,Z599⟩,⟨(R (R Z1318 u89 89) u122 122),Z4051,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u120 Z2040 120),Z2662⟩,⟨⟨(R u32 Z755 32),Z3724,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R u32 Z1536 32),Z4150,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2266,(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z190,(R Z3210 u122 122),Z190,Z190⟩,⟨Z979,Z3916,Z979,Z979⟩,Z1763,Z2411⟩,⟨⟨Z450,Z3422,Z450,Z450⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1915 6),Z2554⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4083,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u121 (R u105 Z2109 105) 121),Z2687⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1576,(R Z2300 u61 61),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3292 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z3934,Z1008,Z1008⟩,Z1798,Z2433⟩,⟨⟨Z487,Z3469,Z487,Z487⟩,⟨Z1158,(R Z4011 u62 62),Z1158,Z1158⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3645,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1457,Z4113,Z1457,Z1457⟩,Z2156,Z2713⟩,⟨⟨Z863,Z3816,Z863,Z863⟩,(R u1 Z1644 1),Z2333,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2909 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z903 27),Z3864,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1705,Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3331,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3959,Z1057,Z1057⟩,Z1839,Z2472⟩,⟨⟨Z569,Z3522,Z569,Z569⟩,⟨Z1269,Z4036,Z1269,Z1269⟩,(R u71 Z1999 71),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3696,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1514,Z4135,Z1514,Z1514⟩,Z2254,(R (R Z2779 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3900,Z952,Z952⟩,Z1744,Z2390⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3382,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,(R u57 Z2499 57)⟩,⟨⟨Z609,Z3570,Z609,Z609⟩,⟨(R u27 Z1334 27),Z4055,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u120 Z2049 120),Z2675⟩,⟨⟨Z772,Z3739,Z772,Z772⟩,⟨(R u32 (R u27 Z1540 27) 32),Z4155,(R u32 (R u27 Z1540 27) 32),(R u32 (R u27 Z1540 27) 32)⟩,Z2270,Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z3920,Z988,Z988⟩,Z1772,Z2416⟩,⟨⟨Z463,Z3428,Z463,Z463⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1923 6),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3616,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1428,(R Z4088 u62 62),Z1428,Z1428⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1584 u96 96),Z2304,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3298 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3938,Z1019,Z1019⟩,Z1803,Z2439⟩,⟨⟨Z501,Z3479,Z501,Z501⟩,⟨(R u32 Z1168 32),Z4015,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1962 7),Z2604⟩,⟨⟨Z686,Z3653,Z686,Z686⟩,⟨(R (R Z1476 u89 89) u125 125),Z4117,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2188,Z2723⟩,⟨⟨Z873,Z3824,Z873,Z873⟩,(R u1 Z1656 1),Z2342,(R u120 Z2889 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
