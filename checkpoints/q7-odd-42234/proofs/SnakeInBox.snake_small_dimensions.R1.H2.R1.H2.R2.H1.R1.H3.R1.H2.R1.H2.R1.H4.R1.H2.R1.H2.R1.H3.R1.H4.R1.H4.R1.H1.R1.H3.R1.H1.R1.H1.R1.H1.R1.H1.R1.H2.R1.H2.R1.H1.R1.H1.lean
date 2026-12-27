import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203773452463) (lf 286739) (lf 286739)) (node (lf 95668787273890) (lf 3473785) (lf 95668787273890) (lf 95668787273890)) (lf 1564735) (lf 123709622493385)) (node (node (lf 117108525670547) (lf 141304224555201) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 123157785346106) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 14967070927)) (node (node (lf 120409073901723) (lf 3195173) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834773) (lf 136355146301546) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013063) (lf 128108474425541)) (node (node (lf 123708011454621) (lf 3211601) (lf 123708011454621) (lf 123708011454621)) (lf 34638710399003) (lf 14027448523) (lf 61030211084387))) (node (node (node (lf 368669) (lf 206716307046456) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 3473791) (lf 128104984289447) (lf 128104984289447)) (lf 8523341855) (lf 12765570287955625001034)) (node (node (lf 10268893331) (lf 3350935) (lf 10268893331) (lf 10268893331)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 1585320401457250336)) (node (node (lf 6241361941) (lf 3522861) (lf 6241361941) (lf 6241361941)) (lf 103915996881045) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 11476967587) (lf 3178845) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 1513262256791076940) (lf 131407411962059))) (node (node (node (lf 1204243) (lf 208915598639164) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 35738221944865) (lf 68725718605909)) (node (node (lf 101715094462613) (lf 3162383) (lf 101715094462613) (lf 101715094462613)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 1026932878649893058) (lf 6778806339)) (node (node (lf 4228112411) (lf 3506487) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 129207314768067) (lf 1071984270166999206)) (node (node (lf 55528894341157) (lf 3457381) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 46734814781461) (lf 13429720636300764741676))) (node (node (node (lf 1220629) (lf 1720444884026638398) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 7969822190145161576584) (lf 3375385) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 1835104) (lf 3959857203) (lf 3959857203)) (lf 127007486173379) (lf 15772442787)) (node (node (lf 35736342749209) (lf 3547567) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 15906480331) (lf 128108608659657)) (node (node (lf 1026919682362613922) (lf 3244399) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100906021045) (lf 14966907031) (lf 69826438324327)))) (node (node (node (node (lf 1335443) (lf 1144045712696787118) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 69823350956091) (lf 119311307448473)) (node (node (lf 117110136316053) (lf 9482770506747171569856) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 1523770) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 981886983952629915) (lf 3227943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 2064508) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119310502125705) (lf 125909316706469)) (node (node (lf 1008911880453079196) (lf 3227987) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11584834534455804051498) (lf 13893198023) (lf 59930565173291))) (node (node (node (lf 1417373) (lf 141303956054201) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 98966247473176) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117051) (lf 12765570287405265141786)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 11953940565911115702338) (lf 123710025179297)) (node (node (lf 10537361557) (lf 3260721) (lf 10537361557) (lf 10537361557)) (lf 846776247694688404) (lf 58829979639883) (lf 13208364209916567142438)) (node (node (lf 12013854883) (lf 3342687) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 114912791199944) (lf 1071986469458690218))) (node (node (node (lf 5570207763) (lf 141304224653501) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 105564391079976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779502624) (lf 53332555767885)) (node (node (lf 101715094462601) (lf 3293455) (lf 101715094462601) (lf 101715094462601)) (node (lf 1369121227842879528) (lf 139652204838996) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1630279) (lf 6913024035)) (node (node (lf 6375858207) (lf 3440955) (lf 6375858207) (lf 6375858207)) (lf 8120639529) (lf 1679437) (lf 1908841)) (node (node (lf 95119098552483) (lf 3408231) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 1531270608053633044) (lf 130307900350669))) (node (node (node (lf 46732801122323) (lf 140754603065534) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 123157382692916) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 69825364451407)) (node (node (lf 50031738724379) (lf 3522841) (lf 50031738724379) (lf 50031738724379)) (node (lf 417827) (lf 126459138850916) (lf 417827) (lf 417827)) (lf 1646665) (lf 57731139264549)) (node (node (lf 53328528777241) (lf 3342661) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280873) (lf 1062963875027697860) (lf 128108608430249)) (node (node (lf 56627600613411) (lf 3482023) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138589) (lf 14497136790) (lf 69826438324271)))) (node (node (node (node (lf 40134926082057) (lf 679987) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 3441021) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956079) (lf 136904298930329)) (node (node (lf 954862087250813074) (lf 3162371) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 1843297)) (node (node (lf 2214830107) (lf 3424553) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 139654889193596) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119310502109321) (lf 130307497435301)) (node (node (lf 2885984291) (lf 3424597) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 16040714439) (lf 13355938164705535475754))) (node (node (node (lf 385055) (lf 140754200232120) (lf 385055) (lf 385055)) (node (lf 128105521160329) (lf 116558433779736) (lf 128105521160329) (lf 128105521160329)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 18143619751945) (lf 3211529) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 128656283091016) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 1013431976446263456)) (node (node (lf 12684861589) (lf 3424565) (lf 12684861589) (lf 12684861589)) (lf 1396146674166186006) (lf 113813212455107) (lf 128108608643239)) (node (node (lf 8338730055520019054755) (lf 3490145) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026797) (lf 5704933443) (lf 1941613))) (node (node (node (lf 82814444134824463330082835) (lf 16980476092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 68725987057693)) (node (node (lf 101715631349909) (lf 3195157) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 128657491050586) (lf 106114751783081) (lf 106114751783081)) (lf 1468229558850871362) (lf 15504023779)) (node (node (lf 14966595743) (lf 3277117) (lf 14966595743) (lf 14966595743)) (lf 66524816023605) (lf 5436448837) (lf 66527500755017)) (node (node (lf 125905692565667) (lf 3539303) (lf 125905692565667) (lf 125905692565667)) (lf 95509714830349899919622172) (lf 14497259716) (lf 139104127590605))) (node (node (node (lf 46732801187861) (lf 141304359002361) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 1474612) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 10404368998033204142098) (lf 3277083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 12101532530700077023300) (lf 59930430971973)) (node (node (lf 10625756950164884652056) (lf 3408201) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184537) (lf 6376005711) (lf 136904835670185)) (node (node (lf 3154436131) (lf 3473779) (lf 3154436131) (lf 3154436131)) (lf 139100905971885) (lf 16711885013) (lf 13503584176538449985582)))) (node (node (node (node (lf 110512261243017) (lf 2039929) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 3359103) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8523341883) (lf 52233044189267)) (node (node (lf 1677910035) (lf 3227907) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 53332555735073)) (node (node (lf 2214830101) (lf 3195179) (lf 2214830101) (lf 2214830101)) (lf 99517816152213) (lf 7969930299079227113608) (lf 1062975421309026468)) (node (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 53331750412365) (lf 131407546245323))) (node (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019871287591070) (lf 53332555817037)) (node (node (lf 10330428900450345598984) (lf 3244301) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 1153045214162190496)) (node (node (lf 2214846487) (lf 3359031) (lf 2214846487) (lf 2214846487)) (lf 4362543157) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 55528894275619) (lf 3342691) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 12470404363979179180050) (lf 68726792478797))) (node (node (node (lf 10403111059) (lf 210015244632158) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 1376296) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 105181121531399715726917660)) (node (node (lf 6789122479188201341064) (lf 3162391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105564995961000) (lf 139652607492186) (lf 105564995961000) (lf 105564995961000)) (lf 13893181639) (lf 15772475619)) (node (node (lf 12819095703) (lf 3375425) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 7315497029) (lf 66527500738601)) (node (node (lf 125906229469349) (lf 3195245) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 118761551593620) (lf 1067481769849749676))) (node (node (node (lf 86321931657363) (lf 141304358969537) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 105565599039546) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 17114603743)) (node (node (lf 120407060603027) (lf 3277089) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (lf 114912455614661) (lf 13134568226422340206628)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (lf 1116998273120764056) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 15101272217) (lf 131407411994799))))) (node (node (node (node (node (lf 548883) (lf 1144045712696983758) (lf 548883) (lf 548883)) (node (lf 126455112851618) (lf 3506553) (lf 126455112851618) (lf 126455112851618)) (lf 4362592315) (lf 136904298930389)) (node (node (lf 117110136283283) (lf 141303956119745) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 125356808634426) (lf 12684992683) (lf 12684992683)) (lf 97322144410151951708749891) (lf 17114587355)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 29140480991253) (lf 138554169589866) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035271) (lf 128108474425509)) (node (node (lf 123708011454617) (lf 3244369) (lf 123708011454617) (lf 123708011454617)) (lf 33539064487963) (lf 14027448519) (lf 61030211084363))) (node (node (node (lf 630813) (lf 206716307046456) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 3506559) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608856825886) (lf 12765570287955625000986)) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 7449468971) (lf 138551351017536) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 1585320401323032608)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (lf 846777897163571364) (lf 1663051) (lf 13208364209916567371846)) (node (node (lf 12013838499) (lf 3277149) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 114912858317001) (lf 131407411962027))) (node (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 139648178307096) (lf 58827831894059) (lf 58827831894059)) (lf 96716463925156082222497824) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 3211535) (lf 119307280507029) (lf 119307280507029)) (node (lf 26941189365801) (lf 1736788) (lf 26941189365801) (lf 26941189365801)) (lf 1026937276696404162) (lf 6778806307)) (node (node (lf 6375596059) (lf 3522871) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 981897982156300482) (lf 1044962122311188646)) (node (node (lf 10773132750418941878306) (lf 3506533) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738221977629) (lf 51132995510293) (lf 13429788191944845393964))) (node (node (node (lf 15944596496403) (lf 141304358887647) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053937981860438178) (lf 105565196386356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 7969822190145161560200) (lf 3408153) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 136354475212896) (lf 3557187619) (lf 3557187619)) (lf 15503777987) (lf 8634112179769926238370)) (node (node (lf 53328528793625) (lf 3391811) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 14027432133) (lf 128108608659625)) (node (node (lf 1026919682631049378) (lf 3285391) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100906021037) (lf 14899937478) (lf 61030076833871)))) (node (node (node (node (lf 1597587) (lf 1144045712428351662) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (lf 4362592303) (lf 136903762026649)) (node (node (lf 117110136348821) (lf 1157564759124213952) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 17114587343)) (node (node (lf 981886983818403986) (lf 3309863) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782356) (lf 2080894) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128106595147913) (lf 130307766132933)) (node (node (lf 1008911880453079192) (lf 3277139) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11584834534455804051482) (lf 14966972619) (lf 61030076801067))) (node (node (node (lf 1679517) (lf 136904835801273) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 102264782405656) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117039) (lf 122610245001371)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 141302345490641)) (node (node (lf 12684861595) (lf 3309873) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 58829979607107) (lf 13208364209366475784230)) (node (node (lf 15235080355) (lf 3375457) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 123159329751244) (lf 1071986469458493610))) (node (node (node (lf 1812127763) (lf 17181941996) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 109962437656616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238511067168) (lf 68725987057749)) (node (node (lf 119307280507017) (lf 3326223) (lf 119307280507017) (lf 119307280507017)) (node (lf 1369129474381430828) (lf 123159932829786) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 56629748359235) (lf 7181459523)) (node (node (lf 10805829787) (lf 3522875) (lf 10805829787) (lf 10805829787)) (lf 8120639513) (lf 5436448843) (lf 66527500755045)) (node (node (lf 99517145063587) (lf 3424615) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 12544200348022960848916) (lf 130307900350637))) (node (node (node (lf 29139004497941) (lf 140754602934462) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3162395) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 128658162139236) (lf 417811) (lf 417811)) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 53330676293661) (lf 3211591) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280857) (lf 1695823) (lf 136904835899593)) (node (node (lf 3154452519) (lf 3359091) (lf 3154452519) (lf 3154452519)) (lf 139101174472885) (lf 14899789974) (lf 69826438291535)))) (node (node (node (node (lf 145138219417609) (lf 203416228479026) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582308) (lf 3473789) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956063) (lf 136903761928345)) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 53332690051153)) (node (node (lf 1946378261) (lf 3457321) (lf 1946378261) (lf 1946378261)) (lf 101716973740181) (lf 128106595131529) (lf 1062977070778040516)) (node (node (lf 3422855203) (lf 3473749) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 16040845519) (lf 13355929156955920744490))) (node (node (node (lf 647199) (lf 136904768684216) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299262110) (lf 14698496154)) (node (node (lf 31338296188949) (lf 3227913) (lf 31338296188949) (lf 31338296188949)) (node (lf 11745452199) (lf 1638472) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 1153045214564909216)) (node (node (lf 846764701413228692) (lf 3473717) (lf 846764701413228692) (lf 846764701413228692)) (lf 1396149973103722518) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 5704933395) (lf 68726792478821))) (node (node (node (lf 10134659219) (lf 140754468831420) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 119307817394325) (lf 3227925) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 1785946) (lf 106114751766697) (lf 106114751766697)) (lf 113812943986883) (lf 15772459235)) (node (node (lf 10671579287) (lf 3309885) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 6241787981) (lf 66527500754985)) (node (node (lf 125906229436579) (lf 3391851) (lf 125906229436579) (lf 125906229436579)) (lf 95509714816837451367415836) (lf 14497259668) (lf 139104127590573))) (node (node (node (lf 10182836931263069331474) (lf 141304359002337) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094042157) (lf 136351522422836) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 102815008792731) (lf 3490077) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (lf 12101532526851584983048) (lf 59930430971941)) (node (node (lf 10625756967207516225564) (lf 3457353) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136901614182553) (lf 7449747535) (lf 1117020816129425608)) (node (node (lf 6912532515) (lf 3506547) (lf 6912532515) (lf 6912532515)) (lf 139100905971869) (lf 14564368537) (lf 13503584176538181550126)))) (node (node (node (node (lf 11275534473) (lf 25233924200) (lf 11275534473) (lf 11275534473)) (node (lf 97318121824421) (lf 3383707) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705583) (lf 52233044189211)) (node (node (lf 2080579607) (lf 3260675) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 1585320401457348688)) (node (node (lf 4093911069) (lf 3244331) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 6644129827) (lf 3391835) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 53331750412361) (lf 131407546245291))) (node (node (node (lf 1695903) (lf 68726792364093) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 128653061865496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019321196232862) (lf 68725987057755)) (node (node (lf 10330428900450345582600) (lf 3260685) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 1859683)) (node (node (lf 4228128799) (lf 3408183) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 120410416439491) (lf 127008828350631)) (node (node (lf 29140078370853) (lf 3375461) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 1744981) (lf 68726792478765))) (node (node (node (lf 12013723795) (lf 210015244632126) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171361) (lf 105181121531399715324264476)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105564995944616) (lf 125359358771296) (lf 105564995944616) (lf 105564995944616)) (lf 127007486189767) (lf 15504007363)) (node (node (lf 14966579351) (lf 3408193) (lf 14966579351) (lf 14966579351)) (lf 66524816023593) (lf 7315628109) (lf 57731139051561)) (node (node (lf 125906229502117) (lf 3309933) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472891) (lf 14967054535) (lf 1135037413930401964))) (node (node (node (lf 99516071190675) (lf 141304358772929) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 15101321375)) (node (node (lf 120409073885339) (lf 3391779) (lf 120409073885339) (lf 120409073885339)) (node (lf 837768498751226002) (lf 138553901154406) (lf 837768498751226002) (lf 837768498751226002)) (lf 119310502125765) (lf 13134550210374361710628)) (node (node (lf 123708011454623) (lf 3342667) (lf 123708011454623) (lf 123708011454623)) (lf 1116994424494424216) (lf 7449731143) (lf 1117020816129196200)) (node (node (lf 127004935774371) (lf 3408249) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401632412) (lf 16711885001) (lf 140203773485263))))) (node (node (node (node (node (lf 548899) (lf 1144045712696983726) (lf 548899) (lf 548899)) (node (lf 126455515512999) (lf 3539321) (lf 126455515512999) (lf 126455515512999)) (lf 35738356244527) (lf 123709622493337)) (node (node (lf 99516339658901) (lf 1157564759124410592) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 126456320278586) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 14967070879)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638464533) (lf 139653681234026) (lf 31339638464533) (lf 31339638464533)) (lf 114912455614601) (lf 130307497681093)) (node (node (lf 864779649745649816) (lf 3342673) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064422427) (lf 14966989007) (lf 61030211084331))) (node (node (node (lf 630829) (lf 141303956185305) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 3539327) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 12765570287955624935450)) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 4228243495) (lf 139650862661696) (lf 4228243495) (lf 4228243495)) (lf 11953868503918762827842) (lf 123710025179345)) (node (node (lf 85837127663781805736280084) (lf 3211569) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 846777897163571348) (lf 50033081294923) (lf 13208364209916567371814)) (node (node (lf 15235063971) (lf 3342685) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 123709085573321) (lf 129207851638955))) (node (node (node (lf 1812111379) (lf 1711436585126035516) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 98967321215016) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568176) (lf 68725718605901)) (node (node (lf 88520954929289) (lf 3244303) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 136353669906516) (lf 35737416622121) (lf 35737416622121)) (lf 1026937276964839618) (lf 7181492323)) (node (node (lf 4228112407) (lf 3359035) (lf 4228112407) (lf 4228112407)) (lf 8120705081) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 10773348923201055662114) (lf 3539301) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311925) (lf 1531274456545771588) (lf 13429788191944442740780))) (node (node (node (lf 29138736029715) (lf 141304358756543) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 109963242962996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197695649) (lf 69825498701903)) (node (node (lf 1269787) (lf 3424537) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 138553498501216) (lf 3557187603) (lf 3557187603)) (lf 15503843527) (lf 1876069)) (node (node (lf 53330676293663) (lf 3195205) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 15906513101) (lf 136904835915977)) (node (node (lf 1368103) (lf 3309935) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 122060287819926) (lf 61030076833839)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 3391869) (lf 22542605918217) (lf 22542605918217)) (lf 4362592287) (lf 136904298930377)) (node (node (lf 810733705035423890) (lf 1157564758855778496) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 17114587295)) (node (node (lf 981886983952621714) (lf 3375401) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363446580124630417428) (lf 138555109113976) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 1335331) (lf 3375445) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 16040714443) (lf 61030076604459))) (node (node (node (lf 1679533) (lf 140754200363224) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 105563317338136) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 14899962058)) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 141302345490593)) (node (node (lf 10805813397) (lf 3375413) (lf 10805813397) (lf 10805813397)) (lf 1396149973103820838) (lf 12175256455500821782594) (lf 131407277777123)) (node (node (lf 12013887651) (lf 3408225) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 123159329734856) (lf 1062978719843958954))) (node (node (node (lf 5570224147) (lf 140754468831420) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 116559507521576) (lf 96218878664867) (lf 96218878664867)) (lf 11806208974138999439392) (lf 53332555767837)) (node (node (lf 119309428007063) (lf 3358995) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 125358956118106) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 7181459491)) (node (node (lf 10805829783) (lf 3178813) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 5167996997) (lf 57731273498697)) (node (node (lf 125905424130211) (lf 3457383) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 1531274456545656852) (lf 139104127639757))) (node (node (node (lf 46731190542357) (lf 1153061708313116862) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 126455917625396) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 12913153249393756454942)) (node (node (lf 50031738707987) (lf 3195163) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 1867876) (lf 3959840803) (lf 3959840803)) (lf 44535120453641) (lf 59930162520101)) (node (node (lf 53330676293657) (lf 3227975) (lf 53330676293657) (lf 53330676293657)) (lf 106115288604825) (lf 5436465227) (lf 136904835899561)) (node (node (lf 56628003282983) (lf 3391859) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472877) (lf 15101272277) (lf 69826438291503)))) (node (node (node (node (lf 145140366901257) (lf 1859763) (lf 145140366901257) (lf 145140366901257)) (node (lf 89464347826474012186542088) (lf 3506557) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228341807) (lf 9150593986187708924056)) (node (node (lf 954862087519273109) (lf 3195139) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 53332690051105)) (node (node (lf 4093878299) (lf 3522857) (lf 4093878299) (lf 4093878299)) (lf 103915996995749) (lf 128107668971721) (lf 1062977070778040484)) (node (node (lf 6644080675) (lf 3490133) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 8781650092566125297862) (lf 13355938164155175485482))) (node (node (node (lf 647215) (lf 1153058409375531192) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1144019871287689390) (lf 122060489179290)) (node (node (lf 10330428900450345598996) (lf 3178765) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226795) (lf 138551887888456) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 1153045214564843680)) (node (node (lf 1302559) (lf 3506485) (lf 1302559) (lf 1302559)) (lf 1396149972701069334) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 29139809902627) (lf 3260771) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 6107586627) (lf 59930565189709))) (node (node (node (lf 10403094675) (lf 2089087) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318457409704) (lf 136354072559706) (lf 97318457409704) (lf 97318457409704)) (lf 13490512067) (lf 15369789635)) (node (node (lf 12819095707) (lf 3309887) (lf 12819095707) (lf 12819095707)) (lf 66524279119913) (lf 7315529805) (lf 57731273269289)) (node (node (lf 99517413531813) (lf 3457387) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 118761551593620) (lf 1135037413930598604))) (node (node (node (lf 10182981046451145187346) (lf 141304359002305) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 3178785) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (lf 12101532530700077023240) (lf 57731139018789)) (node (node (lf 106113677910173) (lf 3490121) (lf 106113677910173) (lf 106113677910173)) (lf 864792845361676440) (lf 6375989323) (lf 1117020816129425576)) (node (node (lf 6912598055) (lf 3539315) (lf 6912598055) (lf 6912598055)) (lf 7084401006900703232156) (lf 15101272265) (lf 140203773485287)))) (node (node (node (node (lf 13423018121) (lf 206716307046456) (lf 13423018121) (lf 13423018121)) (node (lf 101716168335525) (lf 3408255) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705567) (lf 51133398278171)) (node (node (lf 1252017190694215698) (lf 3293443) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 1585320401457348640)) (node (node (lf 6241394717) (lf 3260715) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 87650737709102135901454371) (lf 3440987) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276699) (lf 53331750395977) (lf 130307900334251))) (node (node (node (lf 1695919) (lf 208915598770268) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 1245208) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 3293453) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 6375612447) (lf 3424567) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 129206509461699) (lf 131407143297191)) (node (node (lf 55528357437477) (lf 3391845) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 51132995625029) (lf 68726792429645))) (node (node (node (lf 12013756563) (lf 210015244501054) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728441) (lf 1826911)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 15503794375) (lf 15504007331)) (node (node (lf 14966841503) (lf 3440961) (lf 14966841503) (lf 14966841503)) (lf 66524816023577) (lf 14027432139) (lf 66527500509225)) (node (node (lf 810742502202319010) (lf 3342701) (lf 810742502202319010) (lf 810742502202319010)) (lf 103916399665325) (lf 14967054487) (lf 1135037413527748780))) (node (node (node (lf 117108257235091) (lf 141304224751841) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 116560715481146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644342851) (lf 140202833862863)) (node (node (lf 102815008776339) (lf 3522851) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 106113677893785) (lf 3457359) (lf 106113677893785) (lf 106113677893785)) (lf 1116998273120665752) (lf 7449862223) (lf 1117020815994978472)) (node (node (lf 127005338443943) (lf 3424633) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 14564270233) (lf 140203773485231))))) (node (node (node (node (node (lf 141841429446674) (lf 1076488969238724782) (lf 141841429446674) (lf 141841429446674)) (node (lf 126455515504802) (lf 3187075) (lf 126455515504802) (lf 126455515504802)) (lf 35738356244511) (lf 136903762026697)) (node (node (lf 117108525703317) (lf 1157564759124410560) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 981871590655615122) (lf 3211559) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 2031736) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906183) (lf 130307497681061)) (node (node (lf 1008894837821505688) (lf 3162451) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 94902964506261946789871642) (lf 16040730831) (lf 59930565173323))) (node (node (node (lf 147339658756124) (lf 141303956185273) (lf 147339658756124) (lf 147339658756124)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405471) (lf 12765561280206010400794)) (node (node (lf 86871620378770) (lf 3482023) (lf 86871620378770) (lf 86871620378770)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 11953940561512800755778) (lf 141302345490649)) (node (node (lf 10805813403) (lf 3244337) (lf 10805813403) (lf 10805813403)) (lf 828761849185206420) (lf 58829979623499) (lf 13208337187768711561254)) (node (node (lf 11476983971) (lf 3318163) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 123709085556937) (lf 1071986469458690250))) (node (node (node (lf 3422724115) (lf 1711436585126035516) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568160) (lf 68725718605853)) (node (node (lf 101715631349911) (lf 3260687) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416605737) (lf 138552693194836) (lf 35737416605737) (lf 35737416605737)) (lf 1026937276964864197) (lf 6913024067)) (node (node (lf 6375596055) (lf 3391803) (lf 6375596055) (lf 6375596055)) (lf 3825541145) (lf 1053962173398221003) (lf 1071983720075411622)) (node (node (lf 10773348927599370608674) (lf 3359079) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 68723839311917) (lf 1531274456545771540) (lf 139104127639781))) (node (node (node (lf 46730922074131) (lf 140754603065566) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 69825498701855)) (node (node (lf 50029725442067) (lf 3490073) (lf 50029725442067) (lf 50029725442067)) (node (lf 483379) (lf 139653010145376) (lf 483379) (lf 483379)) (lf 1035941177416278210) (lf 59930430972003)) (node (node (lf 35736342732825) (lf 3227973) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 15906480325) (lf 136904835915945)) (node (node (lf 2751782947) (lf 3342703) (lf 2751782947) (lf 2751782947)) (lf 106115557138605) (lf 14899937430) (lf 69826438324303)))) (node (node (node (node (lf 13020446866) (lf 811059) (lf 13020446866) (lf 13020446866)) (node (lf 57727649128485) (lf 3416479) (lf 57727649128485) (lf 57727649128485)) (lf 8523358271) (lf 123709622395033)) (node (node (lf 954848893111279762) (lf 1157563659344150720) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 1017924579749298371) (lf 9371954918371161129118)) (node (node (lf 1286173) (lf 3408169) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 139654620758136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 2617548835) (lf 3391829) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 14966972615) (lf 13355938164705535475786))) (node (node (node (lf 13691617436) (lf 140754200363192) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289417) (lf 109961363914776) (lf 128104984289417) (lf 128104984289417)) (lf 140200551866543) (lf 14899962010)) (node (node (lf 18143619768329) (lf 3178761) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 125907571876035) (lf 1153045214564909264)) (node (node (lf 12684894365) (lf 3391797) (lf 12684894365) (lf 12684894365)) (lf 1396149973103820822) (lf 12175328513094859710530) (lf 128108608643271)) (node (node (lf 15235113123) (lf 3440993) (lf 15235113123) (lf 15235113123)) (lf 35738222026805) (lf 6107603027) (lf 1071985919098699946))) (node (node (node (lf 5570256915) (lf 17181941948) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421881) (lf 68725987057741)) (node (node (lf 88520954912905) (lf 3178773) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (lf 1468216364308684866) (lf 106993846205060452603936802)) (node (node (lf 12819112095) (lf 3195197) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 7315497035) (lf 57731273498665)) (node (node (lf 99517413499043) (lf 3506535) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 119311307415701) (lf 139104127639725))) (node (node (node (lf 46732801155093) (lf 140203706269886) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 128654940913716) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 15101321435)) (node (node (lf 10404224882845128286226) (lf 3244315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 57729796874309) (lf 55531981545509)) (node (node (lf 10625612834976808796184) (lf 3342663) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136902151184553) (lf 5436465223) (lf 128108474212521)) (node (node (lf 6912548903) (lf 3424627) (lf 6912548903) (lf 6912548903)) (lf 139101174472861) (lf 14564368585) (lf 13503516619794991923246)))) (node (node (node (node (lf 145140367032329) (lf 1851570) (lf 145140367032329) (lf 145140367032329)) (node (lf 89464347826477860678582280) (lf 3539325) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4228341791) (lf 1794139)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 6241361947) (lf 3162411) (lf 6241361947) (lf 6241361947)) (lf 103915996995733) (lf 8560262142083443769540) (lf 1044961022799544484)) (node (node (lf 2886000675) (lf 3539285) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 1712209) (lf 131407546245347))) (node (node (node (lf 148439304618014) (lf 1153058409375531192) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019871287689374) (lf 53332555817045)) (node (node (lf 10330428896601853558792) (lf 3195149) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040452267) (lf 139651399532616) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 9445746397715736690848)) (node (node (lf 2214846491) (lf 3522869) (lf 2214846491) (lf 2214846491)) (lf 1515577) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 55528088969251) (lf 3309923) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 6107586579) (lf 59930565189677))) (node (node (node (lf 12013707411) (lf 69826438225983) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 105180088500219139439820828)) (node (node (lf 119307280490633) (lf 3293461) (lf 119307280490633) (lf 119307280490633)) (node (lf 105564995961004) (lf 138553095848026) (lf 105564995961004) (lf 105564995961004)) (lf 127007083520195) (lf 15369789603)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (lf 66524279119897) (lf 6241755205) (lf 66527500738633)) (node (node (lf 125905692598437) (lf 3178861) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 14295793812) (lf 1135037413930598572))) (node (node (node (lf 10182981059645553156114) (lf 141304358969569) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 15101321423)) (node (node (lf 102814874558611) (lf 3211553) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824099) (lf 1884262) (lf 12550824099) (lf 12550824099)) (lf 12101532530700077006856) (lf 13134568226422340206660)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (lf 1116998273120764072) (lf 7449731147) (lf 1049465172316979368)) (node (node (lf 10847144907794660253730) (lf 3252619) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808194401697964) (lf 16711950553) (lf 131407411994831)))) (node (node (node (node (lf 13423149193) (lf 25233924152) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402149) (lf 3441023) (lf 128104447402149) (lf 128104447402149)) (lf 8523341871) (lf 52232909905947)) (node (node (lf 87421443301523) (lf 3326211) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 1572928) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 12986944728738600452128)) (node (node (lf 4093878293) (lf 3309867) (lf 4093878293) (lf 4093878293)) (lf 101716973625493) (lf 8560262142083443769480) (lf 61029942616103)) (node (node (lf 11208532131) (lf 3490139) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 1513254010252525640) (lf 130307900137643))) (node (node (node (lf 13825851550) (lf 208915598770236) (lf 13825851550) (lf 13825851550)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 35738356260913) (lf 51133398294605)) (node (node (lf 84122774184073) (lf 3326221) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 954875284611965122) (lf 7181475939)) (node (node (lf 2080595991) (lf 3473719) (lf 2080595991) (lf 2080595991)) (lf 8120639541) (lf 129207314800843) (lf 1071984270166999238)) (node (node (lf 55528894308389) (lf 3424613) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 51132995624981) (lf 68726792429613))) (node (node (node (lf 801725406134829203) (lf 1720444884026638398) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167022243) (lf 139649252048936) (lf 129205167022243) (lf 129205167022243)) (lf 106115557105825) (lf 53332690034767)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 434227) (lf 128657893703776) (lf 434227) (lf 434227)) (lf 13893165251) (lf 15772442819)) (node (node (lf 1318945) (lf 3522881) (lf 1318945) (lf 1318945)) (lf 66524279021593) (lf 13758980293) (lf 136904835916005)) (node (node (lf 1026915284316102818) (lf 3162479) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 103916399665309) (lf 14564253847) (lf 1957999))) (node (node (node (lf 99516339626131) (lf 141304224751809) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 140202833862815)) (node (node (lf 120407194820755) (lf 3178789) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834789) (lf 1917034) (lf 33538661834789) (lf 33538661834789)) (lf 110514274869385) (lf 130307766132963)) (node (node (lf 123705863938201) (lf 3178833) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 16711884953) (lf 140203773452495))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc138844c9a770b7c1974d398f2a1e442a7852c9a6f1f8465f4d3582ca10342254d3380d60c2a698c3af088d34be1a882e1075e0c22696c7690e7d22d645a80269a570d5c40f4d29878a0d44693cd1b10812cb659689fc9a4b01bc2e34d238eae348625086f69a3f10041d14b55980e1bda449c89316a9347650188a90b8d346e50888a5914a27f440f4d19878a210268bc06f061534562508d138dee27042e24d11806e1fbc46489a713c9343e12082450c46188407480ed1a1b14ac2938b509a172fec37c4977940e25da1fcc4870abe13121fbc3f900520fda684c8411a0f282c682c8ad14322cea681c05b014d30361f78c0c9a0315942b1871299ff07fc3a14cfb99f633f63e8884a99f731044254cf983021aca67bc5f715b533d62fd85f7155533a66748aec99e3212c3e887d319e133ce368871699e300bc1f7884e99df0d4c676c011017533ae2f88ac899d32acc3ad8a5899cf198456a4ce586da060c0704ce387d60c92670c4db0e7d337e2f985e899bb100c2234cdb895e1c5a66cc351103d335e5c8881a99ab0b4c11e4cd393f62c72668c9ad0d39333e4fd881a999b07e411c4ccb943e3326631881a92e727a44b94cc78f621c4a662c1e50e8d330e25d85d899832ffc4fd4cbf881e216a65ec6bb03ca1d0265dc36b106132e61b5882e996f2ffc2e64cb5907a32ce5f98a0a996317fc4194caf881e21724a7ca09129d32b6369881698eb15c463a48cb85e20f5419148a1806e22844654cab87760e2a654c8150f51263e4c78a0f1359329e24284e6994b1cec40b4ca38fd62162650c2df0619327e32e885c993b0f844284c9b82060eaa64cc3eb109d24564558914922327fc4884c9790ba32565f989ba992732344204c91980e2ef2647c4bb0e253236595893099172cac4c84c898d7a1c8a643c6bd0e4d32163458c838ffe219a640c4dd0e7d26ae5f989aa98ff24bc4714c7d857200fa63dc8a5135d31e6497895a98ef19943508c758ae62162639c94d07a131c61b28830925f283c4974c6f8ea22082636c66f0bcd26f650789bc98d7280c473c9b311cd2f5e5eb885a98d31f843954c67896e1742632c93914362562631c8a513f923ae50388ea98c327f44ff895c98bf1dc45fe4c5d82ba10e262dc85d0afa216a62cc67910d5315e17883a498ab00dc07888c311db28244764c5397ea2172628c8ad14322172627c3e1074931361908718989712f40174c49876a2102489c933042a229e4538912988f204c4968a1b13d53116340853f0c69310e25885d098831f4c0174c3f90f230f63b38c3b86de20ba61cc841186f27ec61aca0f1419228e31d88a3141a2102619c5f71863220c4164c2f97e624b2616c5f1106530ae2f8883098530d944174c278bf620b2612cb471259308e2148b3c9843228c4e44c1f8cc2217260ec65d0bcd306e2f68c198cf2179a60bc6850bd530561f0884c926f22ac49b4c138d0621aa608c92f1146303e4fd881e981b0fb40174c0b93f6283c497830c932b1724454c8a91329302643f8830980f17244e0c9c113d2264a602c30d180726544d98934980325c45ffca0f131d2ff61b4883297f72dec4994bf986c2076411a4bf790b62fd64fc8bf3943628625f8c72317df2efc4fc4bed8d0617aa5f5c63b10812fa6266872297cf25cc4f48a0097cb216c5f1ca19115a27e440f490993ee24225f0c389128b22b44a24bdf90ea212a5eec4dd17a12f6e3af882c92eb22a44ba4bd98c0e20b25ebc9ff143d2f5626e874292db27dc4b64bd38d8a204a5e8c5ef0bd12f3e45689f910412f3643d85f50cf21ada5e5c821171f2e3c4974bc989ba17ec2f44bc791e224764f1891c978b0b841dd830897870b7c19d81ef061a1c9c5e0c92d177f286c4e34bbd89421bea5ddc6bd0df12ee643b861110612ede25e85cf176b0ca45d9c3e907ce00ba5d8c5af10252ebe2f885e6975b0b7c50c8a1f115a22944968959127a0c2c22380ab065d2eae38b87150ace12fa5d4c59117392e9e4008591007d2e9612f87ae974707ec3b38742974306cc1944b9f8d7e1ecc3c74b9d857a00fa5cdc561050a00ba5ccc5610c652e5e2b0884a972b0e5c3174b93886210bc01f4b91937a2e3e50789fa971b0cb43928b8b927e27364f489cc971307cc0fa8b319662001a5c3c0610b8d2e16218868d10dd2e0e1d28b8182ba18ba5bfc1030c5d2df621383a496f7229c4e04b79894217125bbc1ef06592dd6451892f06152dce36c881696e322540034b6f9146263c2e34b6d915a26325b5c7190e261db40ee4b4f800e07045a74b6987ca2d0a5b3c2f716cb0be40074b638f521ebc1488b618ac200ba5afc2b903612d764618b5b804e2d6644b88b696af224c0348b559122001a5a9c6df0a821eb25a8c007169f009c4488a0711692d36503889096970cb45a4c9f9168f286c49c4b459182281c4bf4b438f9e1f340174b418a7e2cfe343862c967b0bc41ea83a49677106442d4b39878a20fa59bc4dd0bc52cd62508aaa89a7134c599c53b091d2cc601b88951412230a597c8c3006d2cb641e8b2b914a2842594c9eb143627e2593c489090e1e9a592c345153d2c8e0e58326964302242ea4b1f953e2c761a2881e9637076438b4b19962e2c641a4834503b2292258cc33706462c5e19f834514c52c565838aed0e962bda589c129005d) (ReplayFast.packedGroup 6 0x2e963708ba49db71afc5d84bad867a2eb26c9c75b1b2534563a68d149db301746d64e538d7a394a758c6d31d612dc61a78b7098d31b146344c3b8eda30ea627c2f1189d36ae3a78daa99ff1b7467f4cf9910233e25d1c6dd17453b5e3b58d9e9d1b21fc7464ed586ca232a737c3611cdd38ce2af8e329da71db44194ed18bee20c2767c6bd0d8e1b24448c007038a224450388fe9d9b09fc16b4ecb8da61f2438a4ec982da0d3c2234ec7805a0ffa762c01901c13b0e29f862c9d83168c28c4ebf8d0218b25e9c4e50e8d27b650789ed17a53af629f86d90fee1e9a75dc4850e8527564f489d49d733abc40f4eb7883e216a75ac01901c53ace3cf86329d470c24498c9ff1261274e50789d29187049c23648b79d4e1f9c01b88c3141222dc75187bb0f72009a758c7c90f4e157c3894eaf941a27ea756c15707493aae12b83a29183230401b4ea9850a098a254c4f509ee11dc2544ea78ca23a961e688409d4720fc41e83cd0796193c0134ea185520a9c1964e9f88423a76333885c9d3701ac1e6830a9d33048418548bd804e269c45e4e978c762ae2707ce0f0661225644a80069d2b19742f54b59804e2d644924ca999520e8a4b3c9f712cd3a4e14d829906593a4612e83a29d1f0184185496594122592746c3db10993a2e02a812901253a2631d883c941b283c506883e9d0f05440c34e8583ca0cc2356c6ad08d13a0e0f986c90e493a062b087da906b1dc42fd88349cff1f8442c4b458b3e2d1401b4e7d84be0e8a6fdc65d1bf539ee73484689cf313542f44e7785e20e8a73ac4910df539ce3b888329ce312bc3894e6f83b2232a736c4d50bc539ae341886e9cd3052c09381869ccf1db44174e65875a20fa731c4b90e2539861d583a302562d8a3ebc7b10f511f563ea802d0fad129637c86fd0d82129272fc2e708320e2a72ec02b00521f6272dc84f1cb318bc31682911c3704ac5cb802e886f05640ae8bae886b10dc01c843497af28444d786511c3621024e5cbd71395395e40f8b8f06113956015802d07e9394e3a5881d17de1c9a728c327064604c40474e4f950e0ed454e4d158d7a3452726c3411c970b9c201832c9a2716bc6894e4993da204a275c4eb0d352e363628b8c9c8f073438a4c01980213ca722c2b90401390e2d78b789c8317c42e94bb189422ec437b8b7b13e138fe01f8b931c7b1a344354e35837e38d46d54e3b82b217aa6fec00b001a37f271cc6bd0d7e2bd271bc12b0c65230650388c09c6b2fec1844e33890e1512718c86f10ce10a444749df940e277a717c2e1061127062e289c10df538b65c5832c9c5721c44334e298f6620f2713c879086526464ff89909c4b1fd443349bf93fe26fa472c9ff11c9384e7098a209c4721e44184e218f4a18d270fc2df1a320ce470b4da98d7a1d3c6d44e1d8bde2cda6eac4011ba9386e08d869c9c331b143f08d609c2f284449e832e9c2b020c1924d4785be0cfc6a3494392c2250a5f8cd5f0d7a2fc2709c9cd0e4538462648e0f812e17aa706c7a50755382e02e81049c13002c27180a70bd5381e3ef87a89c0b0db42344bcf82da1a8a4e3cbcf138d380e5fa88589c030d146ffca1910b937f617d88169bf7332c42c4df99b2e21626fbc1fb0e8137d661b881c9be7103c69d4df185e232b26f7c75f0e8137b640d8cc10b8937ae17a88169bd31b440ec87630e2d379e24885c49bcb102442d4de3968e26326f0c3af05c20c2a6efc6bf0df137763b18712918b231401b4ddb965a206a6eccbf1103528665e78a18935726ac34e4dd79b320cba49ccbcf127126c64d989b09bab025c1974dd38f621c526e8c3bb1081373e04b805e9b9b1e9c40a83a49b97346c41e4b4d800e2d3447a4d4b8d7a352a6e4cbbf1415371e42081bf1b8b285c49b83089b87202c3d34dc1996621026dfc83d1b7b32cc42c4dbb8d3a210461a89ac9b730b7c1844db780c236ba6dac4010fbe21a26d9c083065136c61bb808906f936be24885d49b5b31ec40b4dab837e2eea456c9f9115a271c6b04da9837e1bea3d1c7a30755369e2ff8cba9b4b103c42f4da38f621bda6d0c4dd0eca17ec28f4d9f8bf620ca6cec16d0d39366e037830c984307bc4098725184227b26ccca1f127b27fc49e4d97943e36564ff89ca9b2706fc1848bfb1779364651188a90b89363e36c87a69b1b0d7440f4d439a860cb44f68a0f1275362e16f89eb915a27ac4094c7b8012002c37149fd86ba05b440f869d18f627f26c4c3ad1081361e0df83109b0b0d7c3ae88209b070b7c1854d81984a0cba6bfc7df10cd335e3ab8cd7177935f619f88209af70da44174d7982c61a826bbc9fb104135d666b86f89ae72e4437c4b2990262ca44104d71903e27e44568a19195d35be1a5881e9adb15143164d6b8812307a6b4c6e3102d257e5128447115722ac4af4d678fc21c8a6b2cc8b10892db62d78bb10b922db44f54d6385ce0cba6b0c1ef0e492cae59589be9abf1d2c40d4d5d868a20826adc749103535663f087249aaf1d641a488209aab0cb410584449aa7127c37b4d5188060cba66ec16d19b9353e325883c9a9b1ecc41f4d4b83de1c9a6a4c5b10b662d426a3cb49065d351635f87b509461bda470c939143623826a1c2e7102535061968d3f97ae24f25b8c16700d602d244aca091129225e44b849b16e12d765ae80369a7b)) (q (ReplayFast.packedGroup 6 0x10241d78f73888a38bc1058f1c9b033dcc170865d0cc22b5c56a8ad10be220c45d78f47066e025c54a84091b0227627b9cb091e563dca749cf3905c22c2c7c685bb14ba294c5278a570cc23d1c5248409075e217450f8a1d144a24c449e8c63128e22ac1c583891d9203a40768a270be63a4c52d8f25103a1d5c3a587491496295436c8fa89d270ebc1708831066e1114717830b04e23a4c0dc80750492247446a4f399e7229627b4cf6910393ce65858f8d16123f047e18f390e922c1c7e3c5f110593ce679c8fc315da06fc35f82e1137a24bc4c386fb08f63f2418680491f8d3f2619b8c2b160d3f1e0df86bf137a1be43db87b5125e0b8471783b91172226412281e703393f0e7e185ef1f8e1d243ac875315d238745ee8fa902b61b6c36e868f001e3c4c050801a9f8f17bc1aa82e1103a27ec57686bf1f8b06fc6db4fc39f861d643ae8aac9f870d5440e89fb125e26f4576835505c21afc0df86f906123e3e3d88f8e9b6f26f449786fb1b6e0c327c6cae11f1a2c2c7e0c66115a5341668289f89f7f1f8459d4fbd8d963eee2da89869f7307b40f48b309f1b3e345854fb7875e0c2a7d3c5f30ba1380e701881c9f1b3e347d34fb58b6a16dc36287e105c21d546ac872303da07a426688991f22224c462841d07160ee41db88b51f6718e47d74fb18ea629627d7c59d0d353eb66978fab841e11127d3ceef143e318c7d34fa99c3a2f74640859302b61a3a7d3cf21160d3e9638b8713051e07727d1c85d1f43287c7cfcc631f3b206c5834f9b876e3e660dd83089f2f3da440d4f8d96123e345858f9595a63e4e3308ae09f1b3e345384f918b6e16d40758b309f1b2c2c17085f1105a1d7c7c68a1f126217c44188337105a39042e880610e160c2c7c7c3ad10a53e3642e885908123dcc3f08af69f171f1c4254f899292267468783889f0f106478e4f8580de18dc2e34f83915628927c0ceef08320cec0f78d991e393dfe1b888368aff026c0f281e70afd3df619d8b769ef71064197832d013602640f2857f83d622643a08743118a1f7c26485290b3615fa7bcc30b07163b242238111008a04dc078807511a623ba7bbc419065d3dd636287e1130e287442c4f7395fe3d1c54f4f718da21d7c39f4f6f896a123a7b6c3551ed7207c7b4cf4313f13d9e36887129aab10241a683af1aaa38ba7b2c6f9165e1ed45ad4f63883a106c5ae4f6186aa207a66cc9d9171e33627aec2151eba08627afc075113623527aec29916b20b2a7adc0ed16a13d663058f4a9eaf234c45c4f558eca20b27a9c2df130d3d46253800712d13d3e17389869e9b0b844c34f4b86e220c27a4cf2901dd3d1e425884f1e8b0fbc5a14f4397e63bba7a0c8dd11893cfe7778f3d930e287279dc16f113e23e279cca1d1ddd3cde1708bff125e261c1868e2f0d821b0c0388069076e224c45a8f358c923cce25185c49e6327ec797c6bd130d3cb647a816e9e5710244ec8c2f985e2172794c8ed165d3c9e34e8c770c922d72792cf2506b60d445224f2594920d545314f2398c63c8640f8f1f86920cfc52249d9875e276278ec2e706593c6e12887aa9e332b8c31d8ad49e2f1a2c78ac68d007d3c4e2c2858f0a3d3c46007848d0bd13c3e12f8e609e1b022c1f483249e170d2c1a48a269e13055c0834f0783fe1d1a782c03d0b163c0e3d789b304c13c062c7858b091d35663628d589deb3bbc77a4efb9df63bfe58287b315e53bf60ab81049df72c147798af29df338e477bc7b30ded3bd66578a789de71afc37b4ef195fe1ecc5764eef88322172776caf314be352c57e4eeb8b261a3c01c815b10161ccc2f44ee98dc23b9e17988169dcb1b7c40b4ee3895a1462766c6db0e7d39261798817034a0c8a71ac32506560bcc0ef4cfb86820d0c5134cdd801a06b42a187ae94371b7c507c6e1001d282616a828b04fe1ea2503c487096227da4ffc02b020927de3d389b30fb9269e0d089a693eb0cdc1b58cdd147927ce0df8bc493e30c9c192828d03bd27be2a08539098217424f4c60713c71d9441949d985c20d340df83089373150424749b78c0e26d63b5883293671e9c14287ae934f0a040ee499f837a2eea4cdc74f1c6926664408cfa931721dc768495785563b32013c957004d001e4ab8006806f269c01b489d934e227246bc9a711ad23ce4f188f29177278c45d489f93c6227a44dc9e3113524a64f18928918f27dc463489993ee2262481c9f7120523764fb88dc91a727dc46948b393ee22ca4c4ca0913b125e650489789233282448c490194122402468ca0911a1232650388c8922f281c48b48d9940e236247ec9ff11f9261e5078e488907283c241419d941e06724beca0f1335251e507894680a3286c02849619436266213ec96104f922fe4b088be929725844a548e992c223a2092c9b30249258e4d9899e8aff27a42bf481393ea204a490c9f3102523f64f7881291f727c440946cf93721b3a479c9b50d9d23364db86ce8b73262c2dc48c9930e16e2463c9890b7115fe4be857e8907258c241427d924209f20cec8fb033922fe47e819c824b23cc0924051919a014201bc8c9006d22ee4638036804f22fc01348b99172009a44fc8bb004d001e44f8006913b2274003489b9136001a44cc899000d3b863a4875314b207643a88ab309761c5c76fc6d50dae003c76ec0830bad) (ReplayFast.packedGroup 6 0x3f0c7fe8a1f1ddd400625086fc9fff17ec7aa4ffd926238bc1d78a9e9feb3fd442e4fc39f863bbc7fbc65d1cb12f1e0788bc704913f0e0df8fe5144a22ac50f8fc3153d396e72d8ff716753fee03784a10b993fe63b5882c9fef287c4988ff39c5e0eb44274e5b967629640df8ff30cca199c7f28e5a9feb102454f4e5b943e24c47b286171cb62a7a7f9ca5905c2216450f8a1d144a26fc49888ab1eba3fdc20e8fd71fe638bc18683ad00de21343d88a9f1e6e33c451b8c0586e2301279bc06f1fea3cdc37c4ff3883a21647f98a2511563f5c54f4ff78832185c52c8859143e28744a38a2511563f0c4988f6505c2213c1d6830b071601a403780f111e223ac47a816f144626c444f86490d393fd6372874f19d228f457b86131ea93fce0df8fe49fe317ec2904fc3926224f47e14fef8b621b2c47e4fe980de3b2463ccc7906153f665a183b78dc209543d44035944a22ac50e8947143e24c41d784090c2e38bc7eb83b700693f5e1d78165088d0ede1db82e1038209ac529838919e210245244035943e24c47b28a25115628744a382e108120ebc72d844507160c2c01a8929808a03c4478892905913d9617083b91e5301c41854e5b944a22ac50e8947143e24c41708409075e0e2c1c4830b088a011407882971e5136ae13e8fd91cb62c445868a5d158e3fa432e820d9fae29745868dab0cca199c32e8355103e27ec4978f7513f22d1c5008973128e0b847b28857041a0ee47f6c30b02260e2a106c7df125e29745868355158e0834186832f065a3a8402181e503de2cbc57d88d116b61b4470e874700ea2ad426480ad1fd908363ef8a5d161a0d541968ea103ca07bc1068b2f15f62d6c3688e1d0e8e2ad42648fed8b3a13d27f5c011042d3d9652e8b0d06aa341440f4dab8cca199c52e8b0d06aa207c4fd892f1eea27e45a389bd05c22bc40df87591fc60ee46828f651b563a846884fe994ba3db45864fe78da61f2c38c4fdb802213da7ebc7530eba2bec70e8ab49f9b27ec502892f128e22ac7ed4e5b86fe396c52f8ac9161e0d54427884b1cb20eb41488fe315e633c43e38fd707e936ae0df86bd1b561fb47e64f658d7e1fa47b24fdb85c210241d78fda9cb7296472d8fdf86aa2c1a72dca5910963f7c7f3865d1cb53f9e52c884f075a21742048a9f160e3f8c7f2ccf115d93f8e0df8759179638ba7f0c1bf0df93f7e42783ad0c2e287c7bc8931114a2a847178cf1037e2bba7ecc27d1fb22c227bcca25115628744a38a1f12620b8420483af1ef13f667ec8ac29fbb044c62ac2a318a93f6e185838b088a3b24223804502220b1403a88d3118939664278e5910953f661bf8fcb909e212c1488e5b1f961f1c3e8802f1faf04ac09886330bae3f562c58e329fa72b441c54fcb909e212c1488e5b1f9604c40178b970c66015477e4fcb8522174c2eb86070ace130401784871c6d09f613e8a709f6b19847774d1d9a3a207a7cdc6c70d922cc2612c63f1e6509f613e8ae095a3252c512427d96162b4452c827d1f8230927bdc64d0c922d6a7bac3551ebb0b847cd4d55861a170640685c10df530967b68a5884fb09f45844c058bfe20c213ec27d1f823bba5bcc1b5037635222bfcc2513b115b631b85af05c20d4c0378d25131a265c4b089370c460e04185448180de301469242c38df6127c7ae427d944626c450e897d143e2644170857f158a2b542d786370cc223f469286230c4203a407680eb0ada2bbc13e8f8b160109f62408a1d12fa289468786cd0a4e14a43c38895112622d459783b703760b0c13e456d89023cac35f86c3112a001c47b897b02de1a7c2a5856d0a5d15fe7e0857f15a52d362d885b3112528863248fae8aff287c4c88b790afe288456185af0c6e34945a685ff14792d364168831169a0dc451b875f1f0228e25a6cf811fa5288651288ab143a25f44a38a1f12620b8420483af069a3b241c58e2f06160e2422280e901da06d40dd82c50492247c48d88d7117a01d431c85af0c4223f424088988aff287c4c88d551f9617fc2fd857f06a628f22bfca1f132228741708fbd144626c44be857f0b5e18dc47e86231a4a1a7436680e901da03ac5a6816e8aff287c1708a1d1f7a24f45108abd14622a9c2bf88fd1eea1aec3668abf0ebe3dea2bfca23136228744a38a1f1b2a24f451082e10b6e3ed455f86d10ebe1064197857f1e393f2e170882d10623f2c2d786371eea34947e98371146e1d7c51c4fd395321d7c54d4fcb957a1d7c7c08abe9aab28944558a1f127a24c41708d5496f3287c4c88fcb066e0d4c41885ff0bf628c451785af0c6e2de27e5c1bf143e24c450e82e11c5e0eb47e989871f9616bc3a4875b105a17ec5534fd3943a2b0c79bc80d1e6d3f2e50f89bf1f961be27e8c5af15853d7649889111c5e0ee41db8f5c9f9f01bc5134ad195a22b827d5c65d012e2eba568cad114e13e367de89871e7316dc44c4e9388120d6c6ff4d818f260e143124ad196163e341708f391d2636041aa8ad115e22b3457586611e8e2a6420483af10ba287c512893118c622ac1848fab10392b461aa8759103a27ec49789d91f9e198456b8ad11e8e2a527e7c3550eb23da27e6c6fb165e15645ad4fcb8f6221327e4c7c3004e27726c0cd8115e22b345778aeb0cc217c477788311e8e287c5128337153224c449e88ab1f87))) (q (q (ReplayFast.packedGroup 6 0x3742817d02f1615412e35e874f0df540be8178ae098230b841dd8dd1107e156c5f08657022e04841c589a3861624c44a446578cae268644f89a291e73044185404f8ab60b841dd8657134226944d188eb004e3d7413787bb125a24dc1c78a0501e220740008003009e1d4c47989eaa05f40bc30b80350832412c526905320a1415619e8a26a0a70cdc78f8c2b14b5414617083bb1fda414442e8a1f143a24c461a89471c5e0c2c6e8838b071209ac0c880450c9e22e445e889f1206247c47881c501e235340188248a0a33fb417083bb0cce19948288a11141624c44a28bf306160e2c1c4885b008a3152828c6650cce19747f682e10776374441f864f0d26402c40f8a5b0be239047e385d10bc601843a48491099213f41858a4b126625cc278500b85c227ec4fc892f128e2fcc717838910b609e4805504b8676412a827c1b100720812825cfed130141263af8fc6a06f41247f6c2e107763fb24c0c61705c20eec4c08a11141624c44a28bf306160e2c42e80450cce03c447788d3209601d24c0c61705c20eec6e8883f0c9e2f84824885d143e287451188e51262251c4d8830b07162d6c44f8045206e260446a8033027e04dc03a86a1017200442cf4fe986760b841dd8fe91fdb3a9c5088a0b126225147f64fe98c2e0b841dd8fe910ba287c50e8931127a30d44a3832f1ba20e2c09f864f206d3fa630b82e12092412c61a8fe9146141367538c8d1d35412e332866705c20eec8248a11141624c44a28bf306160e2c1c4885b00ca3152824c6650cce0b841dd8dd1107e193c5f08b5b117a2cbc4ed904910b6287c50e8931128e40dc1c5504985c20eec3f482a307121f044a4893113e52f861708be09eaf3d5c03a4faf8c9e3eba821cb5b20862cba823c6d30e314116144810f07f9410e3328fc318ea193c79d86a0a0831e24124503f8976174281ece2f1eba40ee0da8b50a07312d42e8503785c23d74185889f008a40d647880f08b73000400285b8a06730447ba502f961600d420c902f15c100861708a11141624c447e894507160e240cd878b049200840dd80f100d20c3a5f0cf5d04de2f8449650318f160922817c64b1ba2282c5f9885d0cca199c42d83bb05c225141c482a30716284449889910c2e40a445d8b2f11e203c4038830f0b8e064480d502b80e20c3a790c6650cce192c6e88a1118c640ac7908a5aa057185c815502d85c23d94185806901e140ae3258dd1142224c44c882e107762cbc476902901e201c418785c7036a406a814c5b300d2171a47dc9cd11f5409e1aa82e1077627ec4fc8c35125e251c6e8883f1eea38bc7b2830b0ab606d403485bf116a22e444c89eb11d6245c36580f104920e3a7e1c6651f8500d601a8a70a04b01b405d502383de29b2810c4a109e5125e4608b2f1ef6125c80d8d1c892f01b403388b5092e225244bd01f13d61bec1768896a03f1b0c3608894806b00d457049a98fc22b7a336c8a1135219b201ac035161140767bd8d25203716c42d98894a03324d447388a9126625cc5bd806f002212848088cef0d3213da80bc4910e2d40563698714a0271b447b884e317553fe64608b2f118a226445a8f7b092d3fde0d382609fd317fc7f2c93b143a0cbc42e8c1d812e30726d5c3071a5d09f640f89fb125e3d747b28a03136227e45f981b5060e3fdc20e841b10ae23d201acdab04fa00d45854fdf875e3fa2793c6131ff1396e4f589bb0df100d652c80351cb63f7a466c5fd09ba17a201ace5b0c2e00d421e8a59119a2c1c20c821091eb3f940b78f2684230b8440f89fb125e0c3403780691eba3d9450189b113f22fcc50088a7128e216c42e86670cca404c7a188c1165e22bc47a8923116a23b47bd816f01e21a8c1c8859d032e00541658210a0270a7415182a704220e4410980f10eba23bc4598014a02312843ad85c5101a2ef2806c29d054e084a805c2a316b9233621e82e10c2e06fc0da81bb201a207c4fd89f914062ffc4978bf313623d947fb830710ae107420d8f271fca05bc0378f4318ea328c3f3869b0c922de445e847d930e172423e88cc9e87207c4fd8bff1e850c1e40f89f917e62174332866710b627ec4978f65128e2ffc0da82e12016251c5ff81bb036a06fc17086491ef62de445e8b2f130e1fa43f682a3119a11f41c483070b91402e801900b0b621714807c47d130d402e44d889911e22314078900aa01b33c4577500b85460e42804c8c1165e22d47bd84a30b993fde40f89fb125e3d944fc8bf317fe216442d86670cca106c7a1c8c1118a2cbc45a8f7b092e400c44c40359cb600d47fb8f42a00716cc0348d1c892f16c424b85c49ffb318c4a44f41865e3a847a0809c9e87185c7a18ff49fcb23d447b88c11ef63f0e63a869a9e87287c6318f43103e2a827a1ca1f12623d747b282e1144a22ac50e894708120ebc7eb844507160e24717830b058a064403480f1123b23bc4788899123a3cde7f78248806b0b8430b8a5b149210241d78035103e216c42e89fb0cce199449789471eca0c2c1c5838900d2315272dca590676296472d8fc31ffa3cdc32e885705c2213c1d68e2f125a25148034f379fca29647a18eef0f620b8450f8a1d137e24c479b830c9e8721341d68e2f1e8624b27feca591cb63f0c17090030cba215c7fe8949109e0eb4803c38b200b0394317500394b2) (ReplayFast.packedGroup 6 0x13347098ca29e57083401a8f2b083217c433082e1067640dc7efcc351fc93dce31d8dd09e57083401a83bb1e563bbc50f893105c228f430585d300c20cec1854f2b841a00d41dd82e106a63bbc50f893120ad3c862f888898ebe20ca13ec34f1fbd00d652c820d006a222413e8b089a1f0d3420483af10ba287c5128931127a22ac7b9491d8eca320213ec87f04fa0b845618ad3153e3fb433085af0c6e10241d78a1d1e56261c4a3897d15da1aec1c48d0f0c4208fc57f85230f8e1eb213ec6171e4209f450f8a1d144a251c455891c93c7184c4f1491d92620b845618a9f08120ebc1a68fd7088a0c2c717838b07123d741628045036a2474816427d8c2e0b845618a9f147a10241d7834d10ba216c62d85ff1fca24bc4a38f6504f93c861a98f209ef317ec59b4f2195862a7c2048fde9113222458485bb041a00d443f8f791e42287c50e8a25126222ac80550818d7a23f2805c94705c22b4c54f8409075e0d342238445061638bc1c583891eba05ac1628045036a01d4467891711263ef41244f21806a3c841064fed95a635ac54f4fd9881221727bcc035041a21fc7908a25115641ec54f4f219e423f0442e48899612222430b820d0b7600d443f8fd91ef2216a7ecc035041a21fc30b85bb06fe1f7c7bc885d0cba17c4316862f0ba617442af8487092e021c03e8b13020a00ec0078fd91c653de67bc8a9e9e5b3bf43194889806a22241064f2188123c82791c607207d3c8643f8a9e911310244444f199c82125c3174ce78b121512444ca9f10fe2c222a5cf230c59083601a820d107222247f68a5b0676152a4c0c8d300e9152e57183bb05c2152c20c8ac519ce192c6e88a0b128a2fcc1c5838910b63c8442e454b95c6296c21e83bb05c2260456a8f190cc241646e8841d083628445058a15126225845f989b1178a0c2c7ae81b50a963cb27f6cfed15c13c861518f209fdb3c7c5f1820d0832217462d8667103e3fb41dd89fb186a374441f864f201541463259050930310647f685bb0832260283fc71920fb269c3d650738c7a41ca83dc40920f30ebc7644fad875e3eb2106c20d20f22c1a7bcc34d1ef141e652c8a1f18c63d82106c20d15c141de3708816a0e703a4311420d841a3bba801c4970c653c8e0ab863282df05bc2a9c8bb11f1134635085530d39125e0948055011908361068b068423251c4ad420d8cba08442dd8497041a297224bca59092e0d5c40f89fb140225cc4538661042240cc20c885b15a60d5c4978d33128e1974170837f1e4618bc072839107160ebc15185ef156600443ae83570cca199c59788c5006e2d6c4b6892b0b3a0b2c27a84f7042e11dc0f784d09f9b1d4c0f7881d16923c72791c5d10ba618bc31680610252015408284870abe0c2c01d83ad0a8a15b65a18850892f1994333821105c2125c52e83551ec227ec4fc8947168e106459d8ea11e820cbc1968037009a012c0f789e5130e0e443c587ee892f15b43308ad3092e197431780e50c5a0dfc78f8a27103e17cc4fd85d10ba6251c72f84870abe021c03e83ad020a214401d8b430a89125e1aa8f6113f624bc62a89f9168e28044b989472066197431780e50d26199433382e10832216c1c882a3165e23145ad896d0aae125c78e8f410eba13c40f7800309a131561708f228adb19842b68ad291eb025c2f3456d8cba18bc0728a5906aa3d844fd8a03136227e45a3894720661994333865d0b760b847e6841910b60e2c1c883b905462cbc45d8b5b11f205bc351859d092f2acc78e8e1d08fb07bc57b421184222b82183c761190109f6170830b07160e24034814318a908461088fc114b223d4561885d0ada41cc56a864d0c9211f2108c3070422296413e849715852de63e38850892f19343248b0708fb01bc1a9885d0836107442c82e11a5640cc4fd8bff125e0c340df81b5092e22f465187e716f211f213ec27d15853c8e1dc8e9884fb1934583885d0812106c20e903304f90846170865d0422296c526862f01ca1994333841910b6400c7918948a0070e441c5826d05463dec5974dab8ab62d6a183ceef05c2199c332821114b6293478f881f08322cec80189fb13f22ffc4978b471e823c74750806f1a4a2cbc186818f203508461088ac30c2e2c1c3328667092e106c18342119586185c583841906aa3d844fd892f1b560842839c85d083610748398b06a0eb06d418650739a56125c50189b11f8541c63e387189a670b841dc8d329fbf0b847ef430780de0d4c1708d2b13f624bc183830c892f01bc1a982e11a5640cc4fd8bff125e0c340da849691eb2b0c47a8b06a0df08fc3d448f590ba102420d841d206641bc13ecf61140626c447a421186aa09f4108506f86aa207c5c78f64a0670d54819506d877a20fc1378388a0d7107420d8b2ea0d31efc4cf5067866e3dde1738f76a0cb102482e4035806a29c2831c85d08361074420883d0d363f0c1de855516b941861c4838d05de03c282fc75303de2d2e5a5881ca0bb0ed482dc16d088d41361738fe4806b00d45854e978c963a5a817c41920b100d6570902f006a106482c8ad29e5b3f0c34e88c102323cb22a5d04d00ca19847e1869b165e2d6c44a854b0b6a188282cc63b0cc23744659885c99cf192c6e88a111416318c5f9881f19ce217209fc13f009603c282bc30b20a7018472050519a36)) (q (ReplayFast.packedGroup 6 0x159c0174f858b5e3e12878c0fb0c6543be508883ea1db261c49d50eb850a0ea2874caa508062a3a873c3a505060eaa872c14b0d61438e14f8197048d438662b83a9056a3aa286fc1d90e2943761e2834d037e43627f9c6bb1fe61bda86dc32f2162103446050d9937e24c437c90d7901e0c22869c5d3092e27bc319445b9096213c14890d3005e159435786b908b643560a88184a1a704c42e950d183b2433e3e587c906460c9c866c131005d2d3e0dc8b4ea1970f2c3df883ea1931b0c1718986a18f2d6c85950c5968e27ac197832d0d8e026404d8b88a1870eec32090c18616300c2e350bf86c6232a85ec68b0ffe21ba85dc879180942e60a980a6a16f1b6c85ac6dd001d42ce2bc8149165d42c619782a5066142be03282e5061542b6386870f0ad13c0e40a8f02a14f1d6440e503d896e402a819c18301c540b63348ca2a04f17a42c78ca6a02316446534ff3892217427f7c66910b13e362d786229ebb014c0464f37809e29625c7c06f1a56268e5c7830a84d706441358248858706540e2404f858641044d1804e9ba706cc6e94be191063d624d1cf8d0832268c3088603147a2b0c1a98be09347268c19d8be187760b845f08a11141624c44a28bf3178a0c2c7ae83890716216c62d81b500d2050c15188c5006e226448f8f3697c30eec1708dd1107e194c32a8be1117a2d6c4ed8fef0f8227cc496894517e60e241c5885b18b6050c1518b2e9fdf0b847f189311fde0c2c034903c9fc7252450f8ff293470cec56183bb05c21a444d18a1112623eb61858c1180c2174a4d1cac3077637444d18c109f1b0eec17086910832217450f8a1d186a251c6e8883f20da0e241c5833b022e156c45e89db117224c41dd82e113e62f1418587c1036a01143c488991f1a3fbc32b4f6185120b52027c2c320823eb41dd82e10d222c1c1aa8fe31ec240cc4fd89f9186a24bc4a38bf31ba220fc62a855b117a276c3e0804f1fe70e243c2885a809f27ec61a8dd1077620fc2ad892f06aa31544a38fe3083a106c7b18669204e013a7d6c2c307762c1c1aa8fe31ec240cc4fd89f9186a24bc5f98dd1107e217442c8c550ab63d8c45e87e713b61f027c0ca0b12c218824a5c94b142d3dd607680e900e90b0e1618a589a2f22a4490499983061aca2e0c34f1a2d0b0e2e090410586266458485f710fa19741bf86b31096213c0978f6d85220fd24ccc99916113da627e8485098126662fb833b13322bb40df888308320b847f98d0f925e3f92161c2c31a1d3a4e35986b90b0a16a2687cd0f153d0b0e2e082c3208136a660185c88587220c21e8b091b522acc7a38aff186630143a48a3d06a600447778a1f1f0226fc57b875f15da06fc35f82c29b53220c3068f551f022bda2e0c5c114b1225e33d8677007d17062e090ad0b82429c44b904099f306fc10a4cef80de33ba620c7d11881330e09c817296af04b435c489785c22c1c5848ab306aa1d7440e89fb137a2ffc49788970cba33c457681bf061a2d5c2fc85ed205a28f25abc35505c206fc18680610eba396456985d3158640445de863f0d821b0c5ab49998cba42ba44bcb0706aa2acc3ae8f688b8341042e08cc3160e42ac54f84091d26217450f8a2512623eb22e0d0410b823db200ac8c1115e00522e0c65d160e2c241aa85f519f217044fd881d0eb2266457645c186aa10f427482e1137a24bc7ba8da9158642c457681bf0eb20c3440e806f0b8201a450089f9112e229c4588925002a086610c821505320b2a858c5f5215f33e44cc4da9a07e402c70e8aed092236a457b50a98cde1aca7b2c02713092d5e1708f5d1eca0c345ab88b49edb3db458343078da20c1a853d0412152429c856d0ad21560b845838a9f156610241d7875d103a27ec4fc892f128e2fcc7ae8d2f06160e2c1c48c5b10b606d40a1804502260a8c01b88bb165e225448f88f104923ef407850ad960e2a7c559875d1d2542a682090a9214e330a855c355069a2a82661c2e10d222c1c54f835508120ebc66190ab103a27ec4fc8a05125e251c5f988ab06160e2c1c48c5b10b6111c08c8143054605c2855cb07153e10248554cc3960e0d5454f83af1fc62bb417090ad103a27ec497830b20ae01845618601198542b658390ab9ec22c1c1aa89fb140a24bc7d6c8ab1f5940fe300903e966f17d459b50a9a152217450f8a251262318c4558b0911022c1c1aa881d06aa3eb65838fad153d42a62048a9f214f220458450a586b24192851c65121430efc420509f935e2f5c7d788b4a13b0ef441f509b842e085413882caa1331eec41f5097815e085a84ac359212705b422550918ba2423e243908d8abe1302820d04114e1422e24b85d6a0b7102482d508996b605941628b2ea10f181c6615085916622e282cc5af0b8941060108b0aa05712ec805c5ef0ba13fa6021809c8aa717cc2e94051828a01420b8c55302e100860108ae09e57066c82049a385c2186c720838b00c2268a106c931061500d630989b48043296401a820d1e56106482c83bb2016199c3328fe90c9637445058bf310b60b84505894507120a8c1c58a11126200dc45d8b2f123e23c401085b3203603c40da902a9fd341647f48ab8a017217450e8c352015420e38a87190ed612fa646cc8d1ba1415e1a98d16a06f3234185502d80de2b0a805cdd11fdb192c5614e138fd6) (ReplayFast.packedGroup 6 0x1a8a959c27305914ac635e8724a38b0d3c8e252af8f661afc6a686f9075a06cc19152ad8c7638a2955c19f03bd4aa61ad90a6a54f103c35e874f03de272c39252a5847a08ec0cf81e2a547198465752a18916139a94fc5f30bcd4a7608e8446a5370f146c14a07896a281a94cc40110b54a5e1e492958caa2102949c653093a1712948c345066544ce89984a6a51f4814223528d83a60ca2945c4110fda216a663ca1f143a264461a8cc70b894a2664591a6a50f06cc10a5285876a20fa941c08f06514a061e38444a4ff1504316527d84c21eba93dc017017549e63a3873f04461df293bc32700a6394293ac1630d3949ce24684e6a4e309d4222526f90e6213a936c81b17221bea935c5ed0ba149a608183a8a4cf1ecc37c52658f7a20f26facdf5107902ce059869ca4c7190441e5261a36a111a92fc68f0bcd26ae0b689aaa4bb1224262525b820618ca92cc64b24af128437b925596f6284c41e525389121302928c33b1335493e24491f4a49b018468e524b878a3ae283ac2e320e9331e2488cc71079492604485d2a48f1bec407830ca48b1e9c2c8848ea4871d8c3ee4d0b8eb606fc68589d8a4830f8473b508d964e423291fca8f1c322a1a91ec00b011d48ee12f87aca46b0c9c1918131246948e6178832307bf0f741ef802ea46f0bcc36b832706461c5438b81310ace48d6148802e9cc322844f34b5f8dc21e641478b5f1cc148ce12e83a3057a1ea2918c76717f948be1b4836b003548b607d8132a4570af421d803b101148a636b8718a44f1a14912c0ff0c5d488e2f885d09e7316d479c522185e243f290fc12702093d2631486210282045c7a4521d8b5e2ca290dcb4307e6213a90cc1fd0e81354e3de8d52a42f3ebc34d869d0b36046c5ae5215885a21aa909c875242320042158868a41f38745ee920d82b6029a905cd1b1082464634a9190a4130bcc903c2f5001d481642d8c5b23720a74597520385ea1b64179800f05e23c0c2b0848709161d1c1008de90fb948068d882e9113147fe01389dd0f8147f637690d6998b106459d832d0fbe33128fdc0830116041a883d1070c5d47e616f8339065947de0b5864d0d394076098808c916301bc0b691d723a202ec80e88b1002d47d62b384c0a3e715842a251f18c1202328f7c55f0a8547b6452895ca3d704ac08251e9943e0d1445251e7850209825e5c33f05be2f2a8f2c32506520da40ef51e38db21d1a8f0c873109547661e28846969f128c24d8b4e933f2eec4cf91d8a3bf07b48068724a3bb22047a351db837a47660db8b50a3af06e4171830ca3ab18347aa4cc199821722603c06f180d32366468bc4a2771b643fc913aa3a71fd44344c078eb612846038da8a3a30f040e08310a39f1a142f351cd8cd621728e5c88508d936a60df8da9101e2ef28e4c7e110b5471e0b680b4a38b192c8be88111a49470e2098b5ca38321fc41751bf8c5a46f62c987a6a3771fec343886ea37304ec09e885ca36f0abc16b51b5986a256a0bdc17b0d6146ce15291b2833306640c78308a3670a6422250718da641c28d8c2eb0b66261a2b7c56f0b4115c635185710b3d46be0218b50a35b124c5a851198942446469151ab87c20ca28d4c6411081469e2d786410b8d43ee87d8446a31f025c8c751a5885e0e8a8d1c3c1061246861388444a33f192c6e8519d8be617528cdc5790e45466612e87aea32f0af421c519584ba10bc1d55193878a111281dc1bb20753ca61e18f28a323207c630cc61088d463e0af80da9a630ce42018d30a31b1d9c419518b893622628c4c85d18b619b28c3c7b10f2546161e28b8ea3071b144905181812e306a8bec3c500de192c8be517f906220b43b68374a2fb0c2c498917b9422346280cc06f203145e605b88e1066136a60df875b1b5145de81b883ea2eb08043a351738fce23028b8c5770c5145be210832f22db051c42e516b8f7a3f848b4c5571079459e02280eea2cb108404d832e8deb24844098987115224dc4fd85c9061a1bd441051638cc22174311840101ca0e924a8c3d1113e2542819c6112065414619f9050a2c311e429650c38b5e430a8afc89f12a20f3a861c06f218545764f589f8a2b70fac194515987aa0e8a8abc6c51841455615882d4a2a719744374fd7880e3f5a8a8c41d1d39453e2d785c6a29b112c08d8444a29717f42f351498372406a8a3c1fd228b0b4415f51439102213a8a0c3bb1d7144fe0e083c1061144f620f8ea110b544ee12e87a8a273197477a5137881e0cb289ac0971d2944ce61a86eb107935ce3ac8d728dd72ffc4c386eb0b8944c60b486a297972f2c1844d7386aa06fc35f8d72a25f1d640df8d739ae62072896c15d02ae0e9a895c15901b144a62fb9127910631c2892cb4d11ff23fc0e151238d821b0c4495019837e40641865121847208f415682d69b5312845de830d101a36a288fc5ff223b0dcc418511b9a0600ec2735119901a172288bc6c10d862d4288ac6b5104a1ac2889c0e301be05340c4498f931e1a72888c03d0865443e214887910d54436251849b16a1442e4f58a0aa20706240a591030c5d44263fb8f02a20f162c319510582aa10ca881c151031144062f685d29bbf07046ef50ff8f961f2401750fd81120c9287dc3ad065143e61f883f3005d43b620190ed065d43de7e590f5909e212c1f183e521e7)))) (q (q (q (ReplayFast.packedGroup 6 0x50be01784bd0ba150b6015812d0b521ac2a15c6db001d31ae1af8011104631ac05b542983a60c9aa13cc37189150963ff8801007d508e0ed92350e31508678b85eaa83f13642f253938cea4e4aa0ec1a9034608daa0dc2f3001d506615682d4a2e71fa48b95417810a0c92a0ac6410c4d0b6601e803b005e041c29f82d90faa0a4aa09c5af0c6e3472879ce41244604c487951af8c5e18b407d8539005d464e16f83c506722574498830b00c2256c61a8c631156346440985bf23262c7457751939c822af26d5c40f0e421b1c8d74275878a25745088a1f2326111c59c8d1904ea481408e8daaa82332e465d86130eed503e2f885e2a81b0f8c755540b86960d1451650d58d724354357540998821c2c09885d8a35f0f1419c82df10b6287c50e8a25126224f461a88ab065a0cbc68c8b3923460c2c0cc81210ab646baa03c391071a0bb417783bf077a2d42a02c1cd0e2d37e63f08df91ab1500e0e58322a803096c01f53ff82ba19f4215803ea7fb200443453fb988221429fcc3a902aa041a9fbc3a3075210c408353f587b20f5c01753f390a24fc61f293ef87c600ba9f6c84f10960f9462053eb8a4e2d729f4c3231b620ca29f3c85b18b63442938c27b24e1468613b91a0a7cb0d0417481e7226d4f8e50e93e1928e397a9efc25307454e761cf939ca7bb0cdc1938f1ea7b701f497153d9a7b2294c3a98ae8a7b31d2c3ac8a54a7af2bc43ac8a5ca7ab2b8c31b8ad4a7a709ec8af53d18b6216cc5c453cf8e9607045dd827b06114f3635e874b0ded4f2e19393c98396003a933c6bf24cd4f1e14681e2a78b0d3c85753c3a1f221349e0c28f06514efe3438689007d4ef62b385d6a777076486f87170ace48d29dccb0b081e2a7a9dbc1ef15b94ed6207832ea7670a44147832aa76302141b18e34a75f192c71453ad96861ea29d5c5e30bd617f405351df805e14d43164ead8b1a18b2639c5e7177f014c0534915885e0e8c15b886e887f05747564273867607bc3a786bd037e1bec4dd89c5177e2d1c48a893725621c9c196833123be084c184830d0af60514139843f023e230463953a9902a1d0c76693a78576080260cc5f718314e962e985d70c0213029d1cd97256109863d687a7056e09829cfc7a7273e1eaa9d0c8d111b54e7e370939d856a098290dd21b10954e6e43f8f46a7330a3c017539783de1d5439353958b12122c2a153938a724e4601780f50c5d4e3e3b3874097ab1da45ea538d85ee003a9c5c80110dd4e2635986b50bea16a29acc15326b14e1e0968184a70b05749c144f18eae1284278538382aa18ba9c0c0fb07514dfe12b87a8a6fb13642f1537b803208ca798cf311035459e31386210286459a594c6bf16511de62878778a6f302940075377943a2cea9bac41905ce0cd290fc15300b2487a9b9c5a90d5d30060088c00a6e317ec950536f83f608e29b6c0a501fe017a9b5c5f70bc54da620c9367930e2874430536599663f629b1c7e1254d4d865f9896110ba216431082a90aee344277bc6bf1ded4d7e1738a609aa30ce46a8535da21620f29adca83037e291a9acc05902094cc6435933110cd4d5e5318a2914c24b661a192d8a6ab1d3455953518d7a4d429a9d1c514794d46391934f8e9e296274bce9715761904565534d95c22b0c80c8ab2a69709641d153498c5a4d1e2c0855d0b554d161fc862ca687028c2f3534182da263c69251c780de0d3c8e3533f82620ffa99ec68b26771fec43353398ffa21a299bc2bd100d4cd628e851f0ac61312999c2af04754cc60ac8ba8a65f006411e532d857600fa92cc749106d33161738cc4a4af1d3492b404f8412013a80cc74d24b1404e1a99018971f0d5c5c74f3790aa3cda010c2fd00413be63af90129bbf1dfc77c48058f6e377a401c803007a2012900c80f2401495e35e9256809f21540274da98eb636a280cc75b20313cde17e8f368043215401050c385c2430a8c2c35d230944be1aa912ea0270c1c8094a078912281a66ec81519b945f61a7917c9e0b164c7824d678d8a359a834c74f20d13c1e36e8f06a4771b8491d532b8fea478a795c26f1e553dbe36a8f6e9fef0acc7fb52a18b124a82927c705249d479e0d091e6a173016485c4ce199c200fa994c64b264f30e4411532583ba1c62991c8e9132d4c861ed884ea63f0dbc76b531d86ca3b5a98dc7490e254c6600481d31ca14c5e330869ca62b0f146dcc3391b714c4e03085cca6230bdc40b530f8cc218ec34d530d9c6618b2985c0090119244e00889131b35372e3258dcaa6130eec8bb530780de0cf4185530586d632c2981c33d1b354c063328ca2a5ff0d9c19352fd878a371297dc3bb107d4be60ec836106454bde7208053175d4bd61b98832a5e7103c8fc52f184ee09cc10952ef83520802976c20125d706a440b52e9833e0802973c8791eb1496635e9258a5cb06840ef52e38c12174a970c06106554b7e12f87a8a5bb0eb4877ceaf103543761e290dd21dd4b6e00480929ac7100c6b152d98806417296bc2f1102d454e8a9869ca5ab111c226829b05914b4e2148868a5a321d464c52cf801a1312966c2df06614b2e43a8432a5930f1c41f52c78d86063c37c52c5812e2f72961c7ed10b60a9495852c1836635d295fc9bd0ded4af6005808ca577370442d52b9925e0c4295bc27504f6113295ac55b0aaa) (ReplayFast.packedGroup 6 0xe544288e330c5a197407d82f7084a0abc15a840109221de4a508c531c721d245848ef11616217450f8a1d137e30d437b883f1c032a641e28a6a93372bcc53b8a5f15fa2a9477f82df06760f144cd4c53a94252b43bb84b7005e073c1494c51904e39223bccffd1e5a51e41ca885105b238cc316865d270a00fc2178425080212443a4950129723144629922124920d9c3bc4c538e921244a5c865d18a62c447008aa298a71244a5c865d295e29dc5528eff162e492a628cc5118a62c42628d40b29ea53944fc8c511df554067fe94fb85ee5282a70ca1f18c652fa629cc5329e93ff616c8f2d270a00fc15a82bd29f61b5c38787a92a0238cca3c94e101ca04ac42885f118fa00fc15a86d703620bcc16e874908022c245448b0714e2206c7fe8caaaa0300242e9910728f153fe37e8aeca9f753eca7ec6e129d153ee01c8f2d001a0024a3c8105220e00aca75d4db09813cb616c800d1e5a53ac36b870f172653e401f810102ba18c4719853904be12fc3d48761101553e617b82b929e309640d854ef886200faa75cf2d05b2003420084910e920fe4261923b0c5a057401f8c7d085e53aca77877129e253de32e94e79c722c2ca73885d143e26fc37b94f39de22c22a77c15d007e10bc21294f329dd53d6a05881ca9e719bc319888d072a214aa78c851072a18caa77d23b0cba10043a494eda972528c58554eb84b2197417b87490eca1b740d881b31f462bcc5828ff3161d539e5298ae915d64724a71cd971c31537657b91c915fd3cb6006800929ba1c0426283f900563cb431654dd85b2538c27e850f0e92537438787610ede1daca738e3329d200fc0ae94e9007e05642f254e9857a0ad43d454e7880218b432e815d007e31f415a81b105ba0bcc34194e710ba287c63194bf14b62a2c0278a72a9cf297c5878a7706aa297c57e905f161d537600684c507f2537c01594dca97352e458754e593762dec5f98a0110ba207458754e3801a12fc015855f29c35374a6fc15d02aa18c2a6ec009020a18ca883c12902090b6601d82d9007a441c21d54d78eda53368208a88a20f533416c803b00121a1c31691070a661624082812929ae536e28785d2a9b30b8465554d7801a130436b94d70ba54bae9758746a9af2fb440b85f31a05533600694cd0a6616242c584bf0a1e178a660ccc110355356a678ac2a9a7037c070812d012553463628724a0f32b745428a9b14da41e451c54cf95122a7c5388ae104fa28f2a66c2d9007a00ec59f843aa997303442854c98a1e13f42f154c78dee20f4a4bd4971579531642884511095530e01e803b0871530671c86fb1bbe29bc0df8a56a97f3c7c40e54bd96022bbc77b8b0ca9770d8c87e54b996022bbc57c8b0d239232546ef54b7961e2c4440d8b911df552d657587e115d152ce7928822a963192c2e254af90ba287c4df8c6310362c046ef8aeea94f1db4a5342d98d020b626fcc1ef1bf152b61b49402a93b0da419142d9a93a0b643168589281d52ae5788afb14ba29d4139c2df04e50b66a4882d8a9532c2c57b8df915fd529e10281b085b3527416c800d098a0fe4261856309fa1d9434094a49c7338e457586c515d15276a48949ca94b48ec4018594a93b0b64a4e9107073e0e54a52862b001a14cc26080fb294e00ba6b9caff14b22bb45838d7314e1529e01e803b1c3a1dd421c81c905a60a4aa52d107072a214416c8491247618b458484010cba1d24778949ea947332c42e54a18dba205aa4fcb0b15fe2bb435f885d192a1bdaa4ec3f91d7d526e428884b07b62232a4cc64b15c1525e3258adaa92b0c8c1948367011d3fce35f926c85b30bdc16c86d7102d0b6634394951fe610a417b8009220e0e7c1ca80fb0c5a205c29981a524a61dc416c5495a92614cc9f954938c620e544284ff39fe6524636b93109fe73fcc1ca91069fe73fcc34391938c5a163443350c5967220f4549864b152d3fce34387490c5a10a4447868705ee00ec00684010a6614fc2c083f90982441c30085d3073e205c3589387162602240d2815f05260b045838a7116123bc435d90c516f63fcc54c919306a2112a862ca011af93e6e86289eb083e3e6aa47c55527a55236342803ea917040401f538187be4e02a44c2b90871271e3a589c72561105620a8417165d521e0ec83610655521617982f714ee0eec547548386ae31baa40c6d10bd2179c2c79272a8ff058c34e8147017151f63f28724a8f7158c35c51ab85e246aaa3cd1071c6618ca479c5d700c223caa3bc4ab0a3615742475475805e2ecca0b547383964dbaa38c0190c1e038a177c2ef13d551be3fa886ea8db482440b546b902a0c9aa1fc6d103f650faa34c6d10e7e1d1c3b18200a8cf02942f554658db21fd464054638da21d8ca30c1cd1755517e2f99248a8bb0754195545b8bc6179c2729459814600faa2bc089233951563a387450da21df2a29c6d10ec61d027adc0e91eb5514678b8e1ca89f028402f494b92960e2a9bec5ef26f9513600e8232a89724ac96a544985a208ca754c1af1d51511e01f84df28415116271800ea8870f14223544182da2b9aa1fc7630e8550f62718746973b164c0ae8b9ca04b059c812543ba16e1d1aa1cc7f90fee00faa1bc903117150d62a08260a867139401f48a3876a4174451895a8adf13cc2b784f6a86308ec11c828705ad)) (q (ReplayFast.packedGroup 6 0x563e28784fd2ad55636734846e9f9b2a345868a5d15460d242018fccab1718b492e803b1c6556262018a98aa8355044208e291c9d4d5e9ab8a68ab0f2bdc3f08afeab0b0d94192558383de2962ac0d49f281d546671c951883c30bc40f0557f856a0abc149557d867e29aaabdc2570f5955e6a4f8e1caaef2d9c40b5575a17217920f0c2f703c155ce40a86e12a8955c668c8a9eaadf1a0cab58ba910cd55b67b4956b8d06178aa6fc2f129bd55a6129800eaacf14fc405556584ae0a4aab1c15d007d55862c9880a987330e440d505f8692417aaafc8171dd2481a678c87f19e155760ae868118fa00fc15e8746aab7374453855598d8a0b8468b508d80764232aabcbb3290d555615e8866aaa706c4007555194fa2b2479b8a66aa9f29c4aa6cdd11511552e43a8cf0aa931fec01f554787760ed4531554580be003a7e6ca8d15f62c347e68a5caa832a0c6248a98aa3328444df86f715d9333e5838ccf073f53cc1cf508d807a10ea35bc87f1809114e35b845310610e7e61a8395907a2c2216cc2d9072a42341cf870129d2546425a93852a863e8c0075519872a0e7c38094e9211a0b64aa0815d1f465464a9fc4af001d5466aa0815d211a0e541cf870129d254a4a9f54df87be0ca21cfd4df270a4234aa0839f1f460e5416c9519095a003aa8cd385211e54fa1cfd4df270a42341ca82d9057a54641cf908f0a1e13f49ed85d3177e2f42aa1cb7f001d550616c8395211a2dfc93f800ea9bf42341ca82d907f2537c92d862d2a3254fe1cf8593007d54f63b2880a873f1eac1cf8632aa330af4593800ea11b0e54846870129d20b64a8c815d1e0a00faa8cc395211a1c04a7493832a233b0c01f54dbaa52546425f508da11a4e1421d8395270a42345a0803ea4bb18b4317908f2a02536a846c2d9072a497415e9511164e4234007850f09fa174c0298bd0aa772a2c5878aa114e63f641709521841a287a6ffcdff1615547e1a58a36a4bb0fe4a6f9511007e18b4782859324ba00b49cf5519805a0982a88c2bd1e364e7a8bad4791f3b040c007439585b245d43878f9d072a546401f8681222153166cb91c8a2232dfca49862c872b00f415a82af1c66496c319800f072a03ec259951e9f4700fc2c5925a9f3b4444a62951922ea0b64a909511096a12ec7ce875f087600f400784e71c8217c402985e89f3b548420087491f463e72a9ccb0f2a0e20727ced1750e1e4444a8884bd05b212d4a9095190876003ca9b803d1c6610043a48f9caa6f2ecc6d9c2f51b6554d63c28388aa23548488891750e1e1c0416c87492a221d7c3b694c72a6a19bca6655358cba546421d803d1c6610041b2952d075a19bca99cb0b10ba287c50e8d95186a2b847f6953196062bec70c8a5c9fdb3fb4420552faa2a2c2aa95c5eb0bc617fc85c551185b245d4a9095112a5554b619595010c65544632e9510aa571c04a63523f950a48fc5234f9d8c6203947ce8b08aa53157c24384be9f3b3e744fd894714e253645445527951a2c4452e804f14e9549640d952395162c3c79b8a72aa4345d416c87010d06531a888d1110869547e149802eaa3b27e45f9885d161544463419110aa370ed454f5519807638cca6f551785c20ebc1c54f3d8d8a3cf48e4551594e23cdc5445513a0822a3aa76ca9d23922a6a888c62f0c5a05548888e32a98f205c317862d00ba524aa4fc681007d45d68ba82d928f2040c1ce800f0912205aa49c487001d45d68ba938529262144a3c884b2a0211442e9850f211e531c3165493a70a1004a49843b29da1974a7984910e92527aa87d2490ba62efc041950da88a17a29add35b14c1541e19f8a76aa0b2a249848a70aa075404a3c54ed807a4c328a0cef1228229c2a75cb030fc22beaa49c683292552f61b38324a92745d4a3c81552a0218b42af848729d545d61fc94df29da52f48ba949310962194a81887f0871540ea7683f922ea52f4a8183db10a1540ea49884b10ca537c4468671007d45d6a5e83f929be1de416c840109221d24a869507268a1974a82803f091219c42c991752a063bfa8bac76722e9541632e84910e9254142615507aa1a0fe4a6f840109221d243169507007d52f6a7683f905b2100415e82b9085e18cc3168103072a003c42894bca9cb2c5c19c8aa0a97b12243bc84910e9252f47d187650ee253da7d1c65d1f4552f63a4865d0cde1d1c77f4ffda9ca3ff442e8a1f18c62074a5e54eda9da543aa88c4010e923e8aa86c3f929be5432a87c3f929be10ec1fc950d967e00faa83c65d0ce252dc42e8a1f143a318c61a881b158a2bbc5808b0d275e2b8aa76d4ed298a0fe431694ed2a0e10d2a85d1eb10a1542609593589f473e8c585550790ca212aa76c03907f218cc4ff862d0cba100424887490d0653b4a82c7652a071dc4a7354ed807227fc28782b9057a1de420084910e9253b2a80c055220d53b632e94ed29fb17a402c943aa95f38e4583881b13f626f4a5754b980b252e485c54c790ca10d2a5cd10701c53bfe71c8eff10ba287c50e89bf295f30d45848ef1298d492e778883e9dff2bcc5648ab716222bf477f901915cd3ff677d8b1093ff130c263800b13fd3cb62868563098d314e015802d07f51de627e848509850b6616c9385007e3ff462994fd0ef1314e36b870f29f11de67fe82d91e5a4e1401f842f28f2) (ReplayFast.packedGroup 6 0x571eae38ebf8a7e3afaae3cccf0a2612e43b795c72c4a1aa43878701299a4824191832906fa021403d802f007e0944aa955e5a802554aae3cccf110e5882acfd401036146f629f91bcaa0f10245445329abea18ac099802f04a20b341495045910e18bc35a81272b8d1aa666785130e020b643a4962726521d843b18ebd0d524f8c25e8bb329991aa675e83ad0c2e1a449f185bb097a2ecca9295272a4627ec4fc8f1f186a251c5f98b472b3e18bc32e95070ba61aa4353860506f658ac8228470ab3f0eb4420883f0ab64d7c348861701ca58ac09089a314ee567c53053e3aa52152caec5329ac4e333c289870f0e021d24994877b29b612f4b1795f127c5541e9af83ad00c204c41fe82830f521f7caf288592a0d579670189a314ed4f8e5d983ad0c5a18bc29f80e52bba04aca80803f07fa174c14a82d104ce0a0c3d485f30fbe4cb400e8233066e4f8c9af881b13f627e461a894717e62d1cb1996312bc958ce5468b112b460e2ab18c83f1082156c585885b029258c4328866516b958c6acf8a80ac5f5874a84c4e72a1158ae41f88410ab6195c13c95f9979629c2a84c66f0bda5422a6dd529097e536c3d387ad2bea00ac00495f90076202a994d627199e144c28784fd2c564ca2b16c12b1c1558ae3379508ac533bd458553e395162c3c9f18b3aac4f0fdc289870128d9542631795090bc9589601d95dd2c471a1431756218cde5682994c3ad0e9212ec3b784b91766554482095232a4e291c5408a6106aa4ca2b0fd61d0cea5774317561d8a7e19c431655538f524cb4aa9561b93f6251c5448a712a425866a8b8a9eaa7700741bc8232a61b0e3c1c582a10491333e66786890c5e0b64289930d02a651bc01d953b0976585e2738becac2b54841c5530d8d1200ec9865613807e03e4ae9802eac230f1453c4ccf999e0b643418b4110de583e3fe803e918704ac461560d844211a2b05d5211511333e16c8683199d0dde1bb80d8ac0f03e400755ff80de3302aecd5292b3b57d401f556d88d611bc1b68e68aa771a0c31694c92a51070ea1b81c2aa43100c54f54b7998204846f650e5a2ba206a398c03f1e0e003a289c7310a2600ec2a58e330a72423c4288c0d0a1e143442594b7111a19d4872862ea96f144c2a5908f0a1e00ec71985392ad9268e4d1881c8a271cc43a4959d2bfe5764b038851109649748ee83ad0d4e197433885d300c256c40988539211e00bc87c851305120a3414194b70eea54ec9d6935f2c162a2c5878a731fea5394a90560b94364f6ca058dff9bfe4f74585553b8fbe4cb411983372bca54eab04c6e12b75581eaff960587f2580e337862cabff1cc4a5b87730a1e13f4af084b710964974a6586831119562e2018a92a96f5674ac594b70ef95676398959d0cba57fc4289479075a03945858a8927c63bbab00c88d07d65332affc6832b3957f63258adcabf70d8419355f9820a50042c98630abe32c1c32e95f0abef57d429c95b90f520944ada55f58f4e0adc3d655f396762a0aaecc6732b2a18b4317850f0a1a0fe4358814b24b91cc63a487310cba576458395f1903627e4af7cbf32bdb2c2caf5ceef151157a67778a84abcf2c5c40e55e59c062c2aaf1c2512bbe003aaf0c4c507f200ac31993590bd1577e0fc81b0ab5f29c419f830aaa3b56e400747318e625474ac595d90ee64d1425b850f2b5d577601c880b2b5956be316853f0ba64974ad795db8072202aaecc7312a3a562caebd58f0ee55756287956aaba71ff412887a8aba303fc00755cf938e2bdaac5c7691d7a1b6484795950f4e18cc3fc8157007d5476398877d0eea52de28784fd0db23af42f18685007e50e43d4874704a23fda8a0c80103fa1d1a667c86f2b8a18b2398c2d90e6245042488749199e562c32e951d296d57360ea8322ab9719bc2f155c7910e1ad40a58184aa3b2c243a495a72a3a206a77bcc951ded5696a728a70aa3b27ecad2951ca7bb10645444ccf8e920fe4316866f15862c24a4c8ccea28b0794a545141a7ba562c8a086730a1e176c9df84c10ee620040fe802d10d23c1c447826522894f76a7984910e92130c1fc87690c5a38e43398b07199e206c4fd89bd16121bdca4b47318efa143c39895c727b9572617994a0ab8f562ca3c95a90ba557162c68e32a7bb12443a484c507f200ac016862d0c6656c42a5865d1dfa382c00481df296e569c9ee8ffc9f2f2c1c7cb8a888e631df428782d90e624506ac594790ba61a24a8047318eea1df427e84c507f200ac016862d0c6656c42a58673277e382c58388011e0e205c434826503be1cc444793dd057e2a242308b0906524502ae1ca8f161e2a9440d82e7080627ec4a38386ab83103c53c55bf87760e3aadec5e92b77014c00755b98dc250043d455b78dc209543d655ad81ea03fcad6802eab6b00bcad9c081001d56c631695a90c6556be3178b1300aa56b61db800eab575404194535f85be4d7aad4c1572a01569e5458aef16022c343d98eef192a3bca7fecffd103a568c4fd95a5937a3bdaad1c41915193bde20c8ef6ab43143c28686ae9f7f2a3457d8fbf16053bde77b8a82ab3f0b9c20c8e5f167645bc8368c5b077e3a845ae4ef79dee2a1aacec62d2b160fe2acdca83150e4d6c35f86faab332a0c2048a98ab2f52d459d5595a11e18b2ac9ca8708122a72ac8c1bf14e9))) (q (q (ReplayFast.packedGroup 6 0xbc43b994af896e52baab4c08301160bc425e94af87be00bcab483a2a107054416c908324b6327424887492caa1314261802b295e1d94007923b2cd20eb471c94f315da1bdc5bd8a132cd7492c584566985e20e8c0d0963eaccf192c5605665986a492aa57c15105b2420c92d94af2cc7003cb30c2f12941595e6ef8b2b1a9952beb2b965502a2327416c908324b612443a4800f247652bab2fd2c316b94d8e55f8a4d15264d8c560565d820219d431854f1a9e2596e0fc803eacb34ee442d54f1a9e200fab2bc15105b2420cb01528385e20f5485f9282acab0544b29c70125ad578691d800ea9ff1e9cafa880aa1070bc42af83f907be1c3c1d18c5729be040c589825329251cb650f8a1d137e30d4a7f81b31cca0c8a0a8c1512bc2420c396908f2c9f17c4b12d5b10ba51cb60a887710e5a593cb1294ccac7758ec77a56258a1e57842e9962d2bc2143c2e984fd1dd256f2acdd5eb2c4a287c4df959b1de63cdc535564f82a2578430185d32106593c84795b0aca30dbc418564f8e5a05443b8952f02a2578430185d30106563cb1655e1a106130c28787792bc1593659d964b943e24f47bb563bac762872841d08302a21db4396952eac933cdc538562dab6251e471994c780765402841d08302a21d7c380872d298e370c38794790a9656c4aea962d0ba65916415832a9b8757d48df8dc2a98f1c04aaf8e330b16531caeac701102d563e774800ea8371844893472d82a20b64ac7941b0ebe1d9484784c1098600ac70595b1102e174c3969644ab1f0544438884aa8370b640a895d52836563c84784c12b2a00ac31986890d0e56c477e803f0ba63b643fe9645904a21a2b1cd639153d506e0a8941b10f20b64609541b82a25754380876d102e506c2f89644ac8f100c54d56458ba62a24584806105ba551c57b8a59153e29c41a6830b125a2d1c726541b9bd6506aaead08309861de4aea508382a21c04387876b210654a401596439c16205aaecca112bb157f6afe8abeac832b0ca4cd499161157f6afe8afaac7f0ca4191836b011d382e319854b1c1558f64fd963b986a144ab1ccc49142258a649e8e4ca6cb4d946245611989232cc6f256018cba57aaaecd509161139360f78e4caa132104aa38a611a3229e2a42d56b1cd6164427353e1aa8e58445304ccf9612144e5448c49153d05462898ccf02a2212c42894850ec6580428994850ec6333c0a8884b10a258ec4409509075a1d24a948b0715122c2c40d89f917e62a7c7ec865d0c62039440d93e113f55216a428b06a9b71d24a895485999e52143a49628a90b2c1ca6d85130ec6333c0a8884b10a258ec3808749290a2234a6583ed0abe0984ae1c7ad035a205aa42c851075a212c44094852a1312f4b1c54859d7a54a4aec87a70f5a19d43ef823f0c620394a4295c2a9b7144c667815110a258ec38094db097a212c4288c0d111a46fca84563b8ede12e4b1cd0f92a5d57766f28a629f7f54c46cb8fbeaa0729ec2048a909f2f181492446a990ba564c3f0952482a31aa40a88ccf0a260b643a48f972a065774a668763160e58a6a898b0aa8ab561ca2a55ddaa062214b1484bd176658e411695dd28f158e6b14870f0e021d245858b07097a54dca2f8f0b014e208c4fc8bf32bd61974a638bb70bcd2f9e5f38fdaaa07540c88056298e1e1c043a496290ec62c2cb1d96392bce2c1ab1dd639160e517ca7a5639ab0e58e2b14c749160e2c2ca8a945f06fa502c41189f917e63bd432e94c7064e173c6394f97ac521d24585963b0cba3e5ab1dd5290c5958e64fc8bf32c6f2cecae0885aac6b54b419b881d13f22fcc77a865d0c62531cad55633867e29c2a63c2f3298d58c628684fd0a1e19bc35885e5030258be9ac862eac532c1c3b0876f1616561c3a4881b140227e44e68bf3167648fa9c3d3870d6558965438f3714dd57de02c800eabe32a34540864b14f95496542840915351aa60a886a8aa27561ca42c81b28ab27e49f1cbf3265141160a985ea8d5300ec719854a82a3333c289870f0e021aa40a887611d7a4f8c25e94850e921d8c75e87610b524114a9287a92b7200fc15995132bee515431785db0ba554963fc803eaa27581c0178251007d52162898701199e05443b18ebd0ec24f8c25e94852abe5332a42c5bb0e92185c34886750c5e56b407f87df001e205caaf95252a4e548c4fd89f91e3e30d44978bf326522a3c53b948518aa3742822d5132a4a549ca9189f917e657c4822865d2c5157c67929041150229845478a792c520f14207920aaa2748249f4532996762a220a8cccf0d52144c387870105b21d240a8877b29b612f48df93292c4a544c442822d102e58acaf8862eac57049c70555ddaa02154c734422da39608b42375513ac4a544ca9dc66f0c5d544ea809100a90b2c44a42962aa6535894a8984e72bba205c904953b00ae016c01f932919be062aa9dc2fb007e06b40d495b905620a4ca9d802f2c4f17ccb10c0870ba5577627396250c5e54042e995c78be642e42f55513ac3a16a43379045910e411430286ae82a3144c3808151237f14fc8df415185b2144c3808ccf0d521dbcae39621110a12e40a884fd0a1e1d24a64865d102e17a468180a1001e0bccadc95132a463c7c3ef8e0284a30944504c2cf0525054601d80392bba202c504846f02a218bab10c66f2991) (ReplayFast.packedGroup 6 0x130c11582d909221d24ad3949f1c9e07843b3836f05a2554c1d68cd108d107867278489090a002c40b82f1072e07840498a090956007c7348825104e17a485c80e319a3057c66855d7acce2b7a668d64115c20e7c6684e69980a39a4053846d105617a2ac4d5891421569e0a884870c6603ec2a5865d0912130c11582d9172a527aaccc81705e2564ca608b0aab2753cc50f9589937e2bb47f0cfe11de629baa7bd3b929ed2e56244848509221d2425a84ad096200bcac48767059a200c5ca83ad2aa556261278777102e0e5c0f0829305620ab43a34fe19de63f8452b550b87460aac2354e4f8e1e12cc504d3f5141200ba461c8c31df927fe4ff863284570544243822b0c5908b65818a9d15be28ec5378e4f2b263b22115c151090e002c115822d0c66152ca855519960e332cb45422d8d0608b27fed589150508b60a884870c6608ac24484c30a960b64a8c822d0922197458494f30e922c2c583881b13f627e44de8c3517e620fc42e8e4f1de65662116c00b1dfa049c01491eb09121214248822d0eea1df4b1895d6845b1d247fe888504593ff632e8671007e0b44234833716163ff4ad35519801a002c24386331dfa00a413281270a9647ac24484850e921c3c25795190ec65794585854b2a2a58d458355e58c66049c01496032baf2214237915528321d1aa8cc65d0e92200c3bd8681007e575c5859519160d575e168846904460afaa8ccccb0d531aa442c422b8d065a4411554a794ce06fc52653ef90a212c49f7422b8d06054424386330a9619743a494a704562c2c7d094c0a5070f7c1d1422b891208ac1cb8816845703ec9418681007e0b64115802f09561df4168866f2a3108ae115824f141207841d1559d907e5656585956d94161ab65f994c084570b4ca8c8671007e282411586ad08d55466442956ca507197400587490e1e12d43b184b3005e546417883df06464a0c19b8b0b160e2864a60551996162c1c32e94bf13f22fcca60949f07ae2822a60d3b910b928261278a08a94f054424384890986513632e874927bf2c1c8dfccc9143e5a2c585508385661d1a757c40f154138366578a98972b093cb368292941f0d141a48a488987152c8df959c82a3283c0a8837f210612443a48e0d1d5e0eb4261862d0c5e4444b388b951c660e64a5083e3051a00f49ef959529e61dc4a8c94aaa7bf1c04a5344c39d5e0eb47068a0f02a2420c16c865d1faa496c319854b072e0e642618e8d109621c440b800f294206ac4018681007e0afc1608b0b2b0e216451288ab14e24ee454f83390889130e0a88eaf1c1a3f543198399072e03ec2a58a0f21060b64b3f94a127be1a1c01f95d5102e06940d58e3929e60eb41bf84910e92513426284c3005a1dc41ff8879298221a2a26ce3929e60eb42488749289a1dc425b802f05120afca60d4ab0fbe492c50889bf1b2a1bdca608d6114a551362608777005a0ffc97382d106de51329efc151141e3abc7068fd50c660e5c1d6967f29420e6432e84910e924f7caa9d5d72b0e216450e8c352cd54f7e32e87490e021c3c3af914503613abe706815105b23abc888967105ee4f7a757cfd50a963abcb3f523bac8220f2757c2f72d1d38360a88eaf1c1a2dfc316862f235e2e54080828d0a7e003c37095e49c1b0b640a8923b2cf20b640a8923b1c1a59f2757c15105b239f47579542aa7b202ca9e875f211d3e8e1d087ac9d5f0b640a88e7d2d0e59e2507ceaf02a20b64507923b2aa63e8c7069678aaa70b640a88eaf141e48ecb3c8eaf05b205445079687247748ec31594ae9c1b20543158e0c9cfb0bdc73e4fa3ad0a157c5b2d6850c5652bc5b283ab04ae09740178131001e554c7d1568da9fe5a1e3158b6507495a1631983990f5952be17b94aeaaa7056c02f4a0f9d5e054416c8b7f0c5a18bc8d7853f04ae5a1412b810116fe2e541468a0f2aa55a169c683a2acef07e415f55d795e62c14b2b8b10a9832beca608ae89d5f054416c90832cee5a1cb4295d71d5e3f543a4854b2d1a5a46337949aad1b197417b849116125a3492583ad2d1f0e8c12c949ead1b284450589bf17e63becb45d58710b13abe17b87492ce2094c1d183ad07c60f5c58395a51d5d575eb4396772bad3abea798b091d5e2072a8cd519249559c6316862f0abe03ec017565585ee1d241299671074607941eb8b0729522c5c40e8a0113f2318c4e68bf32caa561c42d965329a25a262078a9cacab2bf453b8b0516225954a68568782a21c049889685a2ea0542b3fcfd52cf159de0a882d92cee3af489d967f05ee097cb41c03f02020eaab40c3e310a159feb3b81510db259f6007967b85f2205ab3cd25b001d59de0a89479020659d6a7d800eace7163c2c98746ace3094c0d8566f878a2a7ab36c21f057d5646ac88a5cacab2c2c42b8275153d594e2078a9aa95f097c1d55083a106054417894af2ca6595428785cf1056423c193881724b60694007565582a2420c17885d3010655a484185d324920544b2982d92caa423caca86330d02139cb31d0b90bd155a6a50800ea95f054484194af0a1e173cab4908f24b6598c3b9566185e20f54a5d55698e1e543e25e94dea95f420c2e9808b05b20544ab49653010652bc847854b2cc2543aab4c15121060b64ab45669995e2a72b2ac083011652be17894aeaad3174cab480830116)) (q (ReplayFast.packedGroup 6 0x2bdaa89c34914b1381e70384d3225a1d243bd951315122c240ec8fe70da61c6440d87c90f6227ec4fc8c3517e64a14af58a9f0cba5464aab45078bd6141c2f34e07acd6134c3a4966d26be1b4c40d841914e22c244fd8c3518c60eec97d87b11c0d59b62698a88acd7134ca6d5655a11618baaf3d5871a09578607c862e8b4322844c285a09c0f252450f838910b608fc7035553828e554aab1c3bb05c20e22aa9c13d0171168627984f50aa21682a9cc16716b95466589862ea25b1c2c0a84d0987763422269c2d909a61f2487f912d01f60bc41ef8eb3075144b616c84d321fe1f2c3e4912ca9af117c9c654a5881e2a8a896cb0701f61d24a5293f5235e18cc3cf853f13fe44b48de54a58f622c5c40e89fb186a52945888aa5167229daa52cb17103a27e45f994c10cba46baa45cc35289b20fc58444d389a60b6437f92d69d5f208c4fc8bf329ba2c2a269c2d90e16513475787490dfe1dbc26951f187ae0a141d144d390062c2c8f884d30fb61584a52862c89a700b41eb828b050a117c1d189ff05ee0404269544da89a0b64a4587db0ac218b2a45cb071d5e0f5c16c828508be0a2c014877b0e16522c2eb85d1011a0db430280d3110a11caa45c2d9050a3abc38686ff16162b0c1eb845f0e92561c40d8bf708025954ac389fb14022fdc4e6842129ad4a662fc8d02a15b287461a90ac9d5f0b643d887491d5e42b65848a7116722a7a757ca111416318c5f995392b0e216caf38eaf161d42ae5538ab4967f03ec1ff4aa7954e192c5554af9aaa62cfa16cc15105b22be43698719248a42ac5bc83e5005e14e492d95e0a1570a345bc4b01934e1ea257ccb0b05b2526c57c948b293d2be616c81510e3242b494c8b0115f20b643a4949b14b63274539884b110242ac550529985b2054438c9299215b07340eb884b293621441f2802f215a003ca45c66f16fd42b6b3385350d5642b294cc2d902a21c6464e958710061d243bd89a7291607440cf884b2936214444083e51e4a0b6c017881d0b4e27e42b48bf30a664a645b2548b8e3232740ee828d10a149a621391bd884a00fa855d0ab208f07bc70c82df171644da5b2c2f707560afca45445f85f249a216cc2d90da6117c8de8b6529d2558a5b2d1bd29fe15043158539295e2d94b46445f82a20b6482386d316fe117c0e891ae88bf054422f52458a82123c3d3859129fd117e22f853f248a003a22fceff29fd0b6658582d92a32117a65accb510b50b6616c95198cba5a2c50f8c631ab62c1a16cc2d902a21c640e98b7f03b63e86317862d01f600bc29a800e8743135424742d98e920e8416c845f96fe527a1d0d5870e92117c1d084011f42216a22fc65d2a310e8622f8151102e1c640eb8229043e18bc17c82f7100603ec08083a1005e0afc0078535007e137c24756678c5e18b407d8535005d5386291862ca9af2acc57b8aff001e1b146ac8d6708ea46c42668b88a95320744fc8bf32cb1117e3a4845f293e2dfc32e968b143e318ca5f8b0688bf1d2422f94a58cba334222fc74923e2054422f81010e32269ca5482f7075547c6ac394e1160d117eb33874902a21decb3581dd05ee00244d383a3075604aca6b802f23e22c1c1d681dd033e269c3bd8803294a00fc15f846108be58d4b3651f18bae47c42e8566d96121d2440d89fb186a5904420566b934e561c4018287051a074458394e107460be4269c203057e00fc269800eaccf054438c564f8d5e118c35854a58b4614cc26c94a4ac6b1ad428a86b2a9c31004a70885aa953269ca5481dca8eb0d8ca3a56318bd6028c30a55e5a54217aa84cc3cb213157561e58840ab4f1fb4460559b83b6537aaccc8c112460b2aaa9c53b001d54ce29d803eaa5b315c1d482b504c5546ea4f8816a9ef178ca73c5f9014d535e14683fea9530a341d3549f8daa1b5c00753df86ca27c2941c6bf15d948fe01f81010c69376ea798ddaa28b10648744377803e0dda841d3590bd53efe68c8a709dff15040074efd83de293277bd4df05e20a049414e698ebe1d942634cd194b22bdc0f794a893ff4fd41d348c390fe212a396c46f104e11a216cc65d27bd099615b908283c30bdc12983aa82a305440058487091208ac0f0862c84572144319854b102e0e5c8f541e18d06078432e8151090e1224261822b001a002c16c84910e92393c01c8cd104ca230c39687710eca2c2ca7389ff1f7d1cb62488749098e00ac705872d0ece2c2c5848eff13ff3bdcb45472d961600b4015874903be1cb4629963f2a291cb65858b0929e639a41b2872d2bd5230e24387490e1e1d7c3b684b329ae230c5858fbf2bd6287c6ca923f0832546ca9948c386ca2ecca96426599a2393c243800b0922099479689ff0ee21d943a48633118653da4ffc03913fd09967278487001a002c25784b3007a16a43b687490ebe527c32e88030c663bf4014826505b6451415f549f8c66230e4418efd1186049c41586b89cd353ccacd8b0a9c9f1a04a464cd1890e593a5cac593101128263388675007d078634181e10cde0544243863301f6197424484c304560b64248874914122e546688e4f0ee21d9c9dc8efe9c9f197424484910e925662668c7490ebe1db4aea8b0b05e2530450f8a1d1b2a30d4a988ae114e259bc7f64a09890e152ca4f41e18d0619bc0a884870c6603ec2a5865d0912) (ReplayFast.packedGroup 6 0x56ec50d81cb16422a248839375188a0794acf4b21974a14fca784017828e13a41048b21147a554c05a96e7002e01b48424b218bea0d840c1801919ca038c05095bb1eee0ccc50d81cb151207940d8c25f036104f616c8b070ee604f46f98aed15ee2c243a48a9f15c22c845388351103a27ec50089f918c65aec61a9169139a2fcc13a8ca325923a9c96191c296431d2440d86bd09d21d244fd96bb137a5af4b4f8b21147937ce09e82d9160e2bdc576874915862c2454f8ae1103627ec4fc96bb17e6328c6f9413d910e0b6458387730eea04f490f865d2ace2bdc57685bb0d2208243a4861716122a7c5388351103a380c4fd8a0518c61fac3f68c3522d222ac13a92c92895559e3008f970ba61744045850d21a9487ead096a0827b19bc09e4df3986a1af442c885d153e1fb458496e72d3504f657b82d915da487c561874905b21dcc3488887160e1dd410486170bea1abc2819519162e025c40e89f917e62d1ca60813d154637cc53a521fa43e2bdaa7cc12d025e0c9290fd4f9110e0b643b985f52c6a1abc2819519243e18ba736ce6d241104f609e8a9ea46b07541d092092da248d400486e12b6e0edcaf19566a9f30b6457686bd05b21d2458387750ee6221c40d89fb137a5a7c4fc8bf30bea53e4b85970929ba0f7c91c94df08020d9c5bf8c5701f6023ab85c1d50396599caa157098b4e1abaa7cc3a116fe58d431791af2c3a003c0a583dd03aa00fc37094f91cf95c1e0248074ae0b27ec4de969f2d415c0e304924885df22d45a682ef11255c0612e845eadff0bdc1d456fd8df62fec6dc56fb85be1af40df833b1c3235544e456f9856a0e92b7bc2e113d55bd612783a2a5734ae44fd4d55937a24bc6aa8986a90700240474cb7a90601bc65b89faade70d840ea823298f731ecb3d56f180c2268ab77c3e304ae55ec40a83a8a29326f44c391490df55bb61d7835108895bae54082e114d15ba613c8fc8823b047496a56e78f7e35d413b883eadcb29847ec8a62adc7423c935544b878a512ab70c57b0ae613c2b6fcd53101a4a4aa25cd190826195c01b811d28955b7618185c8ad6b4274b5a544f900a2cac865540780fa513a81ac4a10d7a5b1432590190f7e501cad38a11141626fc4c88d95128a40d2a03c4a10d7a287c50e89bf132236544a39035977a171489285b1031e064495888570afa501c0a190349a9317342e280711a91569e332866721465ad445a95a710b55b6e0bc9500adb30f740ea82f1064542763df909ca06b20442d99125031e064495888570fda0e441c488bb022a40d2b6bc62f0c5a14e458985d6adab432c45a52e183664b82a1ac00d0dbe50d2b69c36d030611cab68c00f241201ec97f56cf950a312454d56cd94f63124548565f9d4e597a9c0c2f1270200ba6efd65310b5267e3d986bd1c3227244de8c352362377cb4a8e29093619544cf56cb85be23f2b64c10305f22dfc62283ab2d8f1a14787c25d007d35e637082f71e1d26160138b5b130a2cbc2cf8d78ad8741a43df96c2ad8b1ef4b4a96c39656353ab60d06916564b221d0c6df0a820e82b5fceef15015af66af835d13fa27ec4fc8a031c0619443278c3517e626c43f587ed25925a8ab5dc9fb140227e461a9169139a2fcc96492c32d615ae634e869b237223044bf859f0946155437b56b7a1f22142b5ad0a31ec5428632a90a0ad570e941d180fb2d555a6e61a91692d35403650189b113f626f40b692b50d4615449e642a5a01a216c14d82a504255a96b52885a827b20744fc8bf3140227349618a05115627ec8b48c35252e4b24b5288bd16b6316c4958b2f059204f422552c98f7e4b22b59c6650cce192c4609043108225fc08d859f0d4526e636f89b8ad6319943338b2f16b619441e4884083db07b43f692b0ad5f156c37b56ad805e0604b1a56ab84ae00ba94eca05115627ec61a83c9253a21028b4cc35137a1ef48b493ccad4b1af44fc8bf314022734961885702925a9439156a99c9a2a62b53c7ed1d6d4a0629c8568858f0b1c94056a58af219b294ac3cd252949963279264ad47009c5ad8985165e167c8dc86a0ad4318042e8569f8e9212446d18150a5cb0a04972569d9a9e192c5eb906327a62102b4dd29723855a6626480970bc95a5e2678726ad2b128c3de86f6ad27287c63192a8ad2315d48b0568f903a27e45f98d36ad1b27ec50089f9137a30d44e68bf324ce377c7148d4d1ace4b0c8e482770aae048c86352af937a30d49575687824e06126accd670af2356440e89fb13f226f44978bf3100a35148e48149054a431c597807123ae406c7a95685837e499aa70c9d329c22e7ab3fc097017159c626a800eacdf2bdc6ac8afea84700b4a1154db86b60d7451342d985b22c2a269d66f16f10b66583912d09a6536c3e386d30e3206cc16c87492ce207640e681d704c214e4a658a71153e0d4440e89fb125e34bc5445671a25a134ca6d87c70da61c6416c9670acf30fac5bc56718f8e2144a8a966f851a1f1c36981d321f214e413055ddabba2982a6dcb0705b2536ab36d58726510b6626982d9188203ec3e38749160e332cb45865d0c5d134e2698b0aaa3319bc2fa85e489a7134c5834b218c122c82703c1d90da6434438c44d389a6381c3b78a892a32356a867c70d219d59ae042832aaa3327e45f98d052bd6215c1738a5920be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501e4fd8c3514c22ce453c525da4ba4f2631795010bad4a3e5e58a6089871b7c2a084c29c43040c710845e86270c4c7725235956a42acb664eb38d06219a00bc0171615356604392e2969f213c42583e121f2159c2b082d9ab62175a00bc2d915da005c583495f92be47224c2c8111e5119665b4884e802f2bdc16c8773130a3acc00b86589367174c25185d08cb31d2453886bd13663564a3c850f0a2b125c2e944a3892e51e200bc65905b21dcc00b89851d6614543d88a710d7a1d2451e8d2b13f626f4b4f93cd20161ec451e8d75038234ac4fd892f06ae2d0c0878839158648d42518b4f06fe2da445e90af109e254c446843d07a1196616c8773002e261475985150f622d0c0878a710d221af441c87490c2e28f41ab881d13f626f45ff969f17764f34b5081c11586128c5a780270cb240a228aceb3130a0b643b9874902a2145471c8af714e2356680589b3ab0e2b0c51e8aff06ae34ac5008e03139a356228ac1511d66005c16c87731366532c29c92810c66140c28a9662a46b29c451e8ae115862a24695835700de0b844fd86f51aaa268c5ff85b10b6606e40e083b911322d3c45c86490b9926ce16c8773002e3acc4d9888d10952c86317850700b247aa4d9c15107422c8433785f52c3e18bcb4386b10a0626ca8f8c25708bd3ace7598b069ec70acc0d382069d672bdc16c87730bfa0b643ba8773002e26147598f6315fe29c435e8749246a2b0c9ed85d30ba2021c25b84ad2c5a5a7c00789bb05ee2fcc8e48151005e10048f852358d7a206c50089f9139a2fcc73f833f1ab13d8e1b68f6307b630347a2853902a215a428a884b2b62118c75a4f638bfa48d47b186bd06da00643a488510f9a2d0c0be80e30252206c4fd8a01137a2734b4f87230992146462285aaa46b17f43f687eb1ec62b8453886bd06da0064274874910a21ec45a1810f02fa038c03080871586206c6ba89fb13f2280c0e089bd17fe2fcc4d89009279a199c25196a2a15302840074f639102060c30790a89d672c1c75989850e923d8a883c8110b8d3d8e57b8a9f14e22bfc1a8968e9d672c1c7b18985002e0b643b9874915ee2a7c53886bd06a220744fd89f9137a251c5f9969f220e22344258b4316d204c42eb8eb2a43f14e49f851078c1e441c4248b4316d205fc54486b3238719747fa5107953e0eb459093f1151210248834f63802e3d8c446884e9d672a7c5388eb322630ebc5444f63930a005c3a48a9f14e20d4440e89fb13f2251c5f9856d1ec62a2420483af220f0b847fa838b0cba40127b1c0290cde46ba759caf7153e29c45618a890d7a0d4440d840905c227ec4fc8a051aaa261c5f988ab0372406c94796ec930b2c1c00b82d90ee61dd43a4898507d63d8c75988511cba0d8488388cb06460cac17a8e0b05e6023ca49900aa20f1ec471c874925813ace71c83eb22860d8400c88511cba3acc85f832306560bd470582f30112003c9a383f90ac2122c3ec851905a65bcc0698207057211a27b1c017130a0fac16c877506c21d2442887b11ec606cc6be4f63903627ec4de8eff97762bda6bec3eb06460cac1798d7c9d671ec49604d7d87d621443e68b430f9e2e8403f8ccb9dfe56c25d0c0fb1d664e02590c5a72501261600b82d90ee61dd44c28017111a1d24590921b2b0e396432e940b1c052c8600b888d05b21dcc3ba8367003217f490d8e591096213c3428e5d07c243e40c48b972b62038a4c2c7492c0619bc3178ba107f226145908e3897433e5cb5084fd136742e4a8c49858bea19bc736862f2c060fe44c289b2964317d43378e6d0c5e580c1d0853921f25adc3e78b43162603e49e4832893672bdc54f8a3d06ba26ccb478afe936714e487c96b70f621f3c6ba8b13174126164c28af7153e2bfc1a2968e930b0d9c2fa866f1cda18bcb01853921f248d458994bc802f005c585459f936646ba09ec10305f2501a00bc2d915da005c09e82d9160e1dcc2cf8ae114e22bdc5848749130a35f457b86bd161227ec4fc89bd186a45a45f9969f21963a9c42c968b10ba328c7b187df074210045908a88930b1994333833f103a27ec50089f9186a45a44e68bf32196597a2cfc59f09d21d245848af715c21af46658a3d1abe27ec50089f91406318c61a9169139a2fcc4d88bd72dce4b0c651898499971d24665843d0e92206c57b86bd05fa27ec5018c63137a30d48b489b12d3e5a74a2b8ac28b3f13a43a4910716122bdc5708a3d0d7a19943338d5f13f628044fc8a03186a45a44e68bf313625b9c96188c112fe22d42cf86512261441e21e8749199613a43a48af715c2206c5009107139a4b0a883caf70d7a2c24054874913f6280c4de8c3522d226c4b4f945715865b9cb59401785b22bb457b8017161142160fc9448934b009c32cc9a50cb1005e16c8b070ee61d2400b881b0d7a5c1200bc2d9160e1dcc3a4801710361af44fd89f9137a2fccb4f88592d16217420087df074257ac590cd792d92003a00bcb070e92206c56186bd0d2204f416c8b070ee61dd43a4861713f628044fc8a032d1a26f461a9169139a2fcc5a388e715fe5a7c9618b210fd6215c00b8a710cda051c6f9c33f1a752c864fc8bf32d49005e35e87df0fd6215c32e86910c2e17d473683a10cda04d40a391b9002e2c84672c34b14792c862fa83610306006467280e30142) (ReplayFast.packedGroup 6 0x2b2299bc867266e21aab85c33b14e54cde7569336ab3f075c1495225a4fe4892aa9c40304f904ae0958b0692970b9c1da92850806252a667c1db0e3104ae667959f02561dec316858d0c5e539cb854b219526298c6cd8a2c8a0729345288a451492471c513412b802e140c6679635164244b4acf94e7279218b42c68807265a0ac43b780170c5a4a8431795532ad64d6430a80cd019604ac119870d10a15cd62c68544ab3f140c667959f164131366268850ae6727e45a3972b95122bdcb91ca9f1c9a2962b0cd61914e1567e00b954b1cd6567c317862d2a02554c9ac80592d1a42e4015812b293e5c2c2a28851102e4a84006870d2ad60bec066832a9643333c59094e70ee618bc316858d2e155c6e50188e72e2f2b845618a9f14e2471c51e570b8a0e4d6402c802b275613542a24b21999e1dcc28180170c5e141cacf935916423974428559fab3e39aa667c503199e1dd43e386d3225a1c6426989a70f5a14e4b66cb790c5e5abe146812b005d333e2818017199e44b43e386d32d9a552c38c81d916f20fd4b56c12b0c5d58d64398e58999f333c3b985030c5e18b43d08799102e214402e971723d502962839635014a00fa5e3c445088e0a5c09b8bc6ac6b0e84007561faa420cba667c503002e333cad5c8751e8d501e2ab96ae9bab29ac35e8a6c9ab70d4454f4ccf8ee6375400b87731ab627e45a38b1726be333a6ead4c90742141c774972f001d333e2838dd51cd5332654f83af14e1140e5848cc90ef6333c28195ab280d58566298544a80f501c6678cc9002e1d24544961510f65c6ab0ad4b313f6251c31780e52a8e4d7cb0a5407802e140c6678cc90ef6501cad5c5f50a0e39b4a42d72f2a35501e3a48a8910ce21bc43d94b3080227ec6558a7085df09141774cab85c2251c8028caa9f9b16442c6848f001d332600b8fcd1992539ca0388170a06333c3b79484a9cf00ec01c8806a80f140c3b78cc9293e3ab4b9792730bd53326584801710ce21bc9c185030ede333c00b887b280e332440b94858c5a18bc950955300ba539cab54cc98a0610047e68749151233249c186d5102a18b42a28c532b55501e00b8ccf10f65a32664ccc914e2252480294d8a53321ec90a4fcd802e3f343fe8ccf0a063b0c896803f0da6205ca4287cb1fce0a040d18b53244b48940074fcd802e333c28192990ef63b0cb0f94072c6a3f343e487cb10f65ab2b0fd12d0072587c3e59484ac6b1b4c3d385390a82584eb09862ea80f005c66785030da64a64896874910ce21bc43d96350f62501cb6bd27f102e18bc02e958ea80f501ca595485a72618b294cc017199e140c369912d2d9a1dbc93f961d09ce580c2f5956b27264a6440b4ccfadae333ca42972b100e00e4b85877b0a0644b43a485072e5e527c40d89fb161230d4b209723001e5cb626a93aaadaf333ca4296d72e573ab46675723907a1ec438c81d32a9d5c2e281912d0e925c8c40d89fb186a2c24b20851310825cac1d6970b2e595c8e66794852e465b5e40380392dad5c8e2818ccf225a1d242c69723103627ec61a8b092c82144cb9588150e06527c31a80552bf6553ab6bc503225a4f22a42c503290a333c00b87fd0ff644b436983a10a0e205c01f8153014a003c31a81a30f321c62b18c28116a552162818ccf225a005c3fd87fd0ef65b5c00b803f2b3e49fc273963129095b5eb6b96cd83ae3f9a667cb09199e5b32b52c4d92ad5333eb528cceae6320543818322ae5f0164317572581ca0e42667d725002e140c3a4877b103627ec61a9641199e1d2440d89fb186a590442083ad225a5cacb96886708aa21bab96c749103627ec61a88150e065904191954eae5720f43d8871903b2553ab0fc6d32c3d584eadc9613001d381e1b08e06ae531ec456197279a9e2b82b66c01710ce5b344475725802e140c8969725111e597c4365725ae46005cb66d6cd1cd55c8e281912d00764f22b90d0ff2c6937266e492b0ae3f1af44f5571bae3621aa281c503002e5c7643588672e370af4acf8ead007d5aa66448aec8a07140cb545719829e056407045038ee6005c2fa85072ad6140cb73c62f0d624d640bf90b8ad532c24b7396a90e925c6291dca1124755c66a79881b13f630d491d57178c5e054c283571586c2072c19557118d7a2bb2b54c7732e221f540a896a12d515c4e403886ead535c44b549713100e00e492e5713911e005c92e842d10dd5c463b996e70c0218bc92e814b0d621434b5056e7802e1dccb5496e7111d5c3e1698468ae1b4ac4576570b86c2553ab84c42b2e0b10b401f56e78a0e5b3473587fd007e5b460a9862ead9b10acacf803ead7b27ec61a96bb95125ace9428a9ead531dccb52c50709b2178cb51c5fd2d3b42e4317569b94220e52b47c86f2d1b00f401d8432ad0f39345c593969dfb29f477e8f1ca047408c52255ab8e0656ac317565f8c5e175c0aa9500ac6b1b4ca74961f8f52479c38c459f8a7e167a928c2e70776494280cc6bd0c96210450889bf2d2a282c4a2899109422ef480c85c50b9a1efc40885b107160e24089819105dd41be1da8c35128e4a141c487b120dd578e26c8c7b27555686aeb8b02ab3f1a0c0ac81552aa618d2aa0d5412be2525caeb87b3250a2a4c9d78a96aacf5aa452955538a0e5792a78c42f1af2003aa03c9fb186a501ca25d547107d)) (q (ReplayFast.packedGroup 6 0x2b04aa3840912bf05b44af575babba0cdc09580a50bf620b42f385e3012e136426a888b0c5a5d6c369881705ba016c00781a30e2a1ec43cc886f08022c2470bca891c2e512abadd72f1c661514a4f975a9ff73fec5644e818e263a0424755dd82563b5cb0a51c588c208f269ccab30eaa2962684d23703b208f411c82d1040d1aa63548a88991b017402d8c4509ce17aa354c64b161629c4ac38d08845b4d4c1168a81191a28d2116cffb0c9654245088a131416285450b899113aa2fcc4d888ab1f861aa411686670d8a1f84aee8d3914f247145154d3997e6216cb7b841b0b622cbc4bc901b048a34e27fdcaa514ee2c445478ae71ff6290ab0bc0a50da649fc40b8bab03460bec02e805b188a585abadc5610e2548de0e99236aeb3287c49e9722aeab2f041a18a28aea301ec19255fd83a62eaa80bd5291eff57d48f387ac991b5bacaa38a9714d232345734d4b86d600d25e1c1b3202d04ae584812b014a4dac2fb84c91a96220c7bf9129106e0dbc57b8aed14b21d3c5e14d4b9512352c57655e58bee179c9b588772661352e095973f15ee04ac9b585f70bce025c26480a52bfa21dc5618b0b153e54846a58a3d2bca29c41b58832abcb0b9c19c97509a9757941a18a711eee317c49f8a59139a1d3c6a555fd825617dc052882c9eff220c3088f7eabcb0ed417096acab4f05340c24c0786a6301a646c4092d592f0619c833d145904ae584812b191a21e443387df2b4e0cdc1b2836f15122bb457b8a7114b21af44f9874f17823582ad3c0a5025632347e5c879105d32365848ae1191a3f2c5618a890c96144c50b88ab153e0ed44fa4fcb95c2029441985ff15122b0c3258513142e22ac51e92d9153d32366468ac32b4e2b82646cfcb06e63232ad3ca7126be192cbaa8a7922fa28aa9a9ca85157e2b7454d8a6d1ff628e27e5c0a51b3e5cf42ff8ac315c23f2c5418a9914d63fec51b4fcb8c963f2c508954e9f97192c4c88a7126a63f2a77ec5fb007e05540ac95e50c6904aeafe97571dfa2c24bab8ae1151204aca97837320f504ae19b836906d6569c095575786ca0dbca665755a6be29c451e954f07760cf40379036abfb029441995258bf6585277ec33715f62bf4afe95252d9e3bf461a85ff06d64d7c7f256298bf642e42f355a78c9658a432595a71892284450b893d115641947268a26ab4f10643258a9914921af4b61874f03de5b1478e893b128224f461a89b1143e428cad3575391fa09d2ba8c2752d5f24f46a856ad869e01bc106c20d04e9387e04b8e1e992b32545de4c53a14a0c941938c532d5d429602a8129011d41767bb8a5e970f0b744088b8706493fee170917c9f972a447fd8a2c9dfb2a1457d8afd15ba2a6ca928a392d9e46d482e412b958e2b24ac58a4d14622a4c77e8c65214902ae35e96ac814b04ac05580a51f9620942e9862f0ba204a40a88b432c590296055812b014a21c472c574f84fa28dab56c4a12c7115fe52c8a8915ee2bb45388a9f0afe5c8a052c12b01560294ba7887d109e212cb568c40ae9f02ac09580a519e21dacb9e88250bfe41ec940c84f19fa43e2052c12b2502029283dcac32772533a052c0a52a5d3e0e7c1907aac73345c2e240a595ee029409592818ee2585288bd2812d6d267e43f8c988a0f0a3c9d98507064502ae0558af68a0f015c047443580d2445a055c12b01561dac4cf8434815704ac28385f10156267ca6485d0815704ac28380ab2e9e1dc4b1c94ccae9f04acb9d8506ac735a8428691150c5e052c92e4507815604ac21a899f0ee2141c2fd85e3266221dc43c8b09191b3234576499f933e04aa646ca8914b259045388a9f037e0d346464435825610d43b89638ae9b2b0cb6bc4a115652f0e57686bd178558e609596158c5e18b4950952aa69b53cc584934d15d957ce15c8206abb700ecaed4bc3958629645768a3d14e206fc0378bc2886b54bc055c435015604ac3b5973aaa931b5c7734435825610d43b8973b015510d621a80a4a6330d9471140a58e92029498c54e3abe62bca9efc469111540d630185d081572c2481a812b01561dac9ef812b2e7a209499b53df825602ac3b5973f206a04ac055876d15122964b20963910f221ac433842d0856552281ad035025602ac3b6874926332c2c92bd58715fe2964a719328a48b16042ae85a8a06b02ac36996d6a0330bcc98c4c518da61c6492281d31bd6003a055cb09086a02ac5764435825610d43b8899fae7a2094b8e443582561ddc2fd85070bc639b431684d909aa4cc440b8879104e0cd4370961518a10cd6add89f0815704ac21a83690ee2082454487490c2e5cfcb9e85ff0d7a0bf45858ac3156659045708a3d0942495c20c82e72d8a40d480c87bf10ba0eb41df8a1f14464b8445a8991127a26c45a685cd0d3a07cc0558334886b02943a48aff16162b0c4cf8a58814b1ddc09585fb0bc6135426c8e6d0a0e532477488170c5a029410195bb0f421e949ef8435057e0b6cba5c28705120ca2ba4c33b1b2558a6552962914223122b14d62914bd5d1e6328e4ca72f27249cb52e18942324416e89eb137626345de92e10b9132462508325064601840d98c90ae8b067c00755a7ab4e418ab9dd73b281d2cae9d78b2b1de55d0e00580a6ae83106453e573f8bee5cf62f1973ba54218b2b9ccab10fc22adab9bcac10fc2) (ReplayFast.packedGroup 6 0xeb41f2871b012a06cc02f809712be29dc5528ae7148636e463f91c692bf388450f922d05be29b45348a6314de28a4207895e9c435e7c7109652a45b24c449e93b516413886bcf8e7f2d1134e6b9785e692272b0c40b82f905ba2e046e18e212f6217fc2fd80912a4a1a140c5922d0cba212c412871503665ef453b8afd14be2adc5218d3912255ef6bde97c19a722bdabd8ce21102e0be417b8dc32f62197434097c0922707bc48957c1902e0be417b800f170208ac62080fb0c6638cc7d2874916165ef66fc8af714e229648238afe9bf32a6c5248df9153908ae11588510a6a4fc2bd8c00f0bc65c06245862c9c43205c17c8b810eda38842ff85fb01222d9cb0a868503165c04916cc4107ca48b2b80c71310a212cc9f84e218eda205c17c82f71da620b4007837301223884342818b014e17a42428713188221249164e218bc6179c24590b90c69370e5618e2115c2192c6e186df0dc2003c5858b7f0206311432e86852f6e00fc1d697009b87370c71088392f625ef4bdfd311001d5ef67108ae12f2e1ec4ab6927eaf7717ecbdcc77110595ec6b648103188a5ec45bf57b79b825302ab6c65d2ada2c2abd9c2b104750ffe14883feaf631a1401f825d29d2117c5ccc291173155b6ab68d4ead8f159c2634e2196125ec440a8a1b02065ecc62283a92d8e3882bdacefd15c1196632c884aaf674fc429c925aaf63205cbd3c2f705f2003c2a084c321e22d0a6e1ccad05f20bdc00785410da6370cbd38632af5f1f1c9f957ada06e2102bd5cd171a49324697283a28e9b1af43a68c90af535b2c50f57a781f643fa01ac37100695e960ec949caf47100411f9240af3b264447e918b8b8a0bac174918aa9d72c44a75979caf430bac44c579fab0e217abccc1031c425e6431a579d95f62a8c5788b11254e2972bcdd19529e200fa8f8d2e503be0a3422f4ba187c22e848f8800e974332743e68ba0af3314e41ef4b9997321f72bcbc5411b855e5601580290fb55e4e36982f103a606c2bc8c3df005e03eca96578f86d64e02bc6c76d06d24eea9c0c2f107be48e419281db010a00ba5c0d78d2f1e0f8464e8c410fa21f4c07d9381189e438412c8b8108715e3e3e38c9caea71c640a887149cc339843f850e7a1ce098a6d5c2df067236acba9578d90e24fb2bc5c64d2f1305a434e54f188625e1a8cad4f105f2040c8ca5787820252bc01c8689247e550a97ac6130ee24bd291fc541247d53c63fe825d29e21b7cbc2c5410f5d4cfe17c843f21ce4cfc02f578390ba216420087df1af15d4e16f840f06725d4abc0d4e114395dfe080862eaefb11cc157846caef71db486f57798c1a26d279fc2e71e7d5dde49d8330aeeb076491b9773847a08e415682069b1305b40b58072906b0da441a4b8797fe30d44c38d89170d5dc643e8f8aaedf0dbc3b88836a67303e40994dab9b5644da8f5c42b26713b663198ed923d532ce6598eeeaedb0dcc7334f5f867236e418581b91ebd5dae005800d05f55da62b285aa82f3183c0bc86b2aecf22d445c8893120601a4185830f069a0712203c4072a2d5d96038864d0b8d5ab61e296ac916f1fa445b445b90fa116a9d8c3e927612d7e17b8b5eaddf1f3cb77555d89c65572ab9c6df2ae550562d794149d671fd475986d923a63214433868d007e0ad43d794e90ac231f49ca874699fb22048a18cfd181922c61a788b0ab1333a4ac44e818daa3a025d0cba1005d5d8e42a94c0aec35c0c538491386a6244a22dc60308b5411e1a69046aa7b1634a9e550b884a542aa96c2f12a5952e60a994b8a5d71b749754c6b8eba31aa9e1c02d27854ec601493b096bf097c5af575f8e964b0a870c2f121c1013e17e804e83db1d3c0f64ef7805a3bdaaaec6db2ab9518e0069462a75300349d4575d8d0618b2984c2e12611354616f8d50a9e31ff4a7852998cfe4a62b79c2d32de556fe17095bea95b0bcca5650f3852243cabadc74b104141d61aa9074aeab116464c514586fe4512b73c43d2ea95abe33795e4ad231534b4854e585fa5392a14c2f3285145862a69160ac57052cb1551ef890e47ba997c36d265d40563e39014ac9b059434e56298fca07d4a685503808a4c328dac06f1a3909f6a818aab1522299413e8a2ea02f1b4c3e38713202e1c52646c3af1b71134e36987c709a61c52095cc8d025602948da887d2c5232c41b9836b29992b462048de515a2545a9b8c5e726e217aab14c62f2c525852b0bc5610fb157761b98cb0a4af290c53b827d154946d672c812aa0272c2c92b8af69dfb2bb45388a3d1566404c52c4c8d825602944388efc825702940958c8d0bee579441985e7066e025c8da95dd0da65cfc7368816abbb2c2cac3964d151146d664685f70bce025c09580a5106630ccaf2936b236a1b4cb9f881700b60bec0d1871709f25b9a8dac33726be2c2c5449587236a2cec53896af143d3236aee8c8d26a65d5aa76cb8b1c314d4e05288791dfb3bf44164c8dabba04ac0528c8d245e4d4c41485e326925cf43168ff11cda13646568e32a36b1064b2594eca0cb31248da9064a6a70294a92882c9dfb219c99b886b267a1ff477e4c8dabba5d6c5848c8d10525cf2646d3530256029441685ff2eb6577419b8617045a1b4c93f8817175632340d1800ea6a704acbad9617266d08b67fd9353045a29f455d8a931462))) (q (q (ReplayFast.packedGroup 6 0xbc43d7849115862b843d887df26ae52aaa62c5fb0bc61354a5ed0232a8546f63428681237a5b229dad23501a93a0606a836f246a3a047379259045e4d1e9da96149d03035491a836f24b24d1c3408685276a08bc769876d292217fc2ee85db003a5dcc0eb8e81001e0be4081803f23be017c1ec8094a82329d416f94109d03393c2128e4f1d020b44259823b27ea00bc15980fb074d504653a930314814ed606a86850d02197491a8ac320462b8401f842504ba5b2400786df0a822d4c3d787b10fbe2c249abc64b1b7e2c2a9a6c20704754d1e06a836f2c2a49662fd8e72a46b21fc990522d85e2205c811800f02065e6434285e1007e017c18e91dea3e712bc7d251dfadf20ea28e3c5e70bc6028426a949f2f7d45e60079125814217a287dc00f014e39e2862c841107e56843d99496a0ef197464b502385ee41da7fdc2df2d59374e16f917c845b147c28e85630b550356585822d01aa04ac32e95eb1b5b287c64ac93d2e5508b606a822d0bf6317c97a907a94cf0cbc7bb95c08dff2a0455d8a97146a29a41d785c0845b2c2c533861701aa04ac32e86ff003a08b41178ac31116530450f8a1d137e264461a923515da41ec7748369106220bc2ed8af70e92128435e8bbd2d3e06cc4dc800f05ea0c9c03094990b9908b6445876d1b86399c7fd8337161253041168a1f143a28943698931186a22aca8493572be22f146e990c48dff222c2ff83732eda32ec41b8ae10e921bfc5854a6781aa04ac32e8a6721f632545858ef5143e2874511902315ed325606a812b0cba299c6d690fb003a41ec774921b06d22094bb981b316162bb45618a8915ee2acc7fa86bd26aa325288bc6bd17761bec3d88491222d43ee00e8dc320f53bfe54983431461370e3b683692ee936b653380d502561a1432e8dc321f63bfc26485e9014e340c6d650fb9da60da483d427d84fa29ea6e1cae101aa370c533812b0cba41ec5fe8b0b15862bdc3a4877f10722a245768a9f2a422acc51e8ff50d7a05b41a184a1143e288c51289bf136222ac5de86f72f161344709d1a11f91370e3b6901694cf035409582090cba17fc1b98cb11da61d246e18b0b15ee299c17e8ac32b0e388450f8d951d0638e44df8a1d15122bb45598aff05ce12845de89871de61edc8924dc390722c2c5708a9f15ee2b0c3bf874915122bb45598ff50d7a128450f8a23137e26c45de86f7144247dcb744a6795c21bfe54f8ac315ee4d7c5448aed2a4233245598a711fea1af419c84a11c26287c50e8a25229224f445591f91fae46cc59740d59b861bfc2fd80d51337585432e8703af82334206acdc301aa1bfc2fd822f1116399c1b4899b0cba2b843818a9e9337549437f47039616530450e8c35238e2c2237fc0d51116370c38194f315c22b0c87d94eb2ada179cb4e8aed2822299c4cd92590dfd43ee6e180d50e0608bc6fcc88b2f711c0e6e180d5111620b441887490ed61db419b8b0b22f219747108a1f143a28946ca8c35115654c45708df9081e471c17895491976205c51e86d50e0652040b695bb21f5471e53883c51fd945e6416876b2e7908be9a68af681ab370c06a8c7b045e2c2c2fd8af72a4a19747108a1f143a288c811c9bf1b2a26c48115103acfe17aa811d5871c722bb454f93550e463a0c57f8ac323622b849aa8d4523ee2acc2508bbd09961bdc13c8b50845f370c06a822f1d16197434280a70bd2132477f8aed1fe32c2cac38e21143e36549a88af69dff2c2c10495871c42287c4c888e51262365477f8bfd1586561c71c8aed1fe213a454f8ae114e222c64588a3c9fe32bdc9aa87229dff38e43a4872315ed3a2eb4e85e69a7f147424493349a7753146b3422f9b8603541178b0b153e2bb4ac38af71a734a9c52c4c7f95ea4a9c52b46ff8dfe29b45c0ca9b14c62924b7d8a9c94db0ce41a08a4494cf0cdc1b58b0b0dff2a7c20785e7012e1bfc4af902306651bfeac38d3e845f370c06a837319621d24585822f05e20f8472494bd293a003c04281b303aa477c64e865d0f62388450f89bf1dfe2bb2117cdc301aa0dcc658877116162a7c40186ff045e00342468f110bc6025c32e8e21143e24f42078b80845f20545858a9f10061b8c0d7973d0cba1a043428e21007e49cc50f85e9127a025c5368a9f0c663a2c07d818901c608bc53396769703257c5384a6d8cba388450f893d0c560eac533ca710802257e19c8d3a922710e41d146ffab0e0dcc65887711c72205c17b800f2e7a19747278e21143a274c11587b11cba1bfc57f80932206148c3c880e30c6608fc1178225073a0afa37fd5871c4228744e9878f15fd03566e18b8112261b5436b895f001e035437f8abf15762a4c56497371a72197442c8a25115634e43408a671462103c92d8ec90a8a0eb43e8885092bf244c36b86d5102a2e046e185ff001e040c5bf925b0d0217742a2805f0056025237fc9130dae1b545c08dc3001e34e432e895f01aa0dd44da883329021d2437f809710a20eb45368a7715fa2a9452f8ab714860ce416f81ef002201bc8bc4a6d9c42287c512893d11562b846fc840f19f6111c197816d05be28a206ac6d50dae003c0818d390d022054050948100be3b5c3b580d524b638cc9a38ff092bf370c48986d50dae003c69c86810cba20545c0876d1da60cdc1b9925b23e6040c92d88511c66) (ReplayFast.packedGroup 6 0x37066e08858973359fc342822b25da4e6cb3f812b29ae1d7c5cc933f2e2200fa99fc12b2cfe08ac976939b29ae1d7c5cc803f27361d7c5cc8767267d535e70094d718fd4c463fc8d78a5db08ac91a812b29f604ac96b92ed0ebe1f540a894f30eca1d9c115967f2f2e2c249888b67001e040c340803f23be0eb4a46d0c52b125d34576533f840259ca988c00b166600fca22842504ca123c315853513fd4bb609594fb025659fc70096f9007e5e1c64d96c89c03163c2c9873e84574c4470092ed2cfe1a14095967f2cf65b24007803f288a5574132822b074e4cfc9f8422b825659ec315822b091e39a62b38e68a67f14d43194e01825653ec09592d725da59fca46875f1c022e6401f8101267e003cac9c5410a95535e2719576973344ec3fc825d0f5e18ac2a08b9929ad3806b3f812b291a1d943af87670e924b5c32e8a71161256549258e0129e62ce45498aa52b265d8aaced59d16115b26a228c7ea91b4bb4095948d2f3231fcb7c96c928895e66342967ea67f056c0ae933ea91b4bb409594bd291a00e4bc396f919365112a46d2ed291a59fa873d0e707555e5e337967e855b0ac415687408d4b1a94355882caf0f0acc15b8740a5db59fc095803d2ce6163c2c9873f0ece4bb2ac9d4f3143a564c61a84a116722a42bc0caed147a29646038ab2aeaf2bb4b2ed2672cb95cfebbf803e9d8f00ac763573986e2278ab88c53f2e215cdea50812aae5f5b5c2e257118fee2e92b7dc25307515be663f8c7d17521d02b74c2bd10115ab6316862f020231fc245800e96671384599568986de07f41688234ad0721fc61e567f82562dfc31790b7102e0bdca22952aacbb40045585615807a00eca99862ca15b45e485655ef85be29aaa8dd13b007d52f63a1873f05762022a42c76703fa1d0a9d4c4d7275107fe3a081ff034e5a0a856d7b5158531fe3a1932d0e7d2d962c685890e7d2cfe3a085910e8504ae4b596af025512361b58bb8835f18d4081839d2a350616b9c8aae825725ac33785f70256220c6028e8a825725ac337812b0bee179c9b58185035e0bc440b848d2bde317ca428b09167e2c2c5769587153e32fcbc08c7e967f0bc440b8ee92f32003a0d7c96b0cde04ac0c2936b2c2a57bc26c84d5297a200c63d800f05ee205c0d781ab167e10048564b3f85ee2d941d183ab05122cfab2dd307147957beaf7896aac2b19bc2fb95ef238e3a2aaf7c66f2e7d55b65f9956b997e2c2aaa6c9d315ee2bfca98c6c50f21549605e86b0a9af535c8ef50ad961653cc85655099936003a1ffd79507fd326e17c8c9a9f432dfc12c824f1f4153ae3bb882ca98b5c4457b4b61a6962d843894b6b805a15845b5530785be4c1aa55d3b929b94e7e538895f153d42b6ac390ad10b54d468dc8446a6971c5c1478712a68f23f48bcc2df14e13b665f98cbf953e561c65f4ccb85be0ce4bd646b586e63b4a0c2c87d109e212c99083e527e215945cb86b50d5e5974308818492d708bc341812b12d617ecab585e70992136426a933110e2266c01f842f232a39ac5bf87df001e0bdca48891529e60eb405392f515da2bdc9a889c9186a2c2442394e12b413146214886a933700ec5c284312f0e539a4b5c22f0d065852117c99b0256197406a896b045e17ecbab925910661d2466846a9837e3552117c96b133604ac34280d50d5208bc43f88c3109e0fb4b0b8ed88d53266c4b5812b0d0a1a0432e80d519e22c2c38195eb06de3b4c3b68a1f0bfe24c400e8dc315861aa40d982392cb65dca354d35f282229c43548a81146a0eec983496b933604ac32e80d5273631442fd8ccb2eae49644198749299a2c247749347102e27c435d806116162b0c570864b2bd6287461a8af7108220f454483bf077a25aa665ced706ca0dbca974c5181aa4e6c628899b02561a14340865d158600fc570975726963ba46659347102e4e7c35d97c113e20184584864b22f22bdc420883d15120efc1de8b0b12d7192caf58f3f143e288c2d889911b2a26c42e6855916b622d44b58b4d03e63a0c39387eb09d6133a9a3c81505ea4d1c007539f85a23ba4570865d1dca003c584864b22f2210441e83ad0f620c94191807f03aa3a1c01784690a720af49cf4ccba696314406a939b133604ac34085ff199620549a39208a69703549cd899b025619745388ae115862c24325954d22f357bc5054ccb9dca205c27386e122f13146369881701aa266c9a594cd06ca3ba417a94ab225a314487f870d07d2332c19554ab81aa266c09586d3102e4d2ca6682f51dd20d9434088330bb6003c2a089b929fe12cc3888bb32b620caa9a5c0d527360b74369899b025619741b78ed30eda17fc00e8dc31c9e0b4411d823d05660aec0d987a90f622c249a593b595120eec538534b907e2844505893117e657ac5648a4314ee01bc18753478a825e5c70591bd805600a43ee4e8185761eba4cdd3470d0a1a0432e899b0bf646f474080d5276a31ec01f842519a21d24416883308ba0dc487d82f726954ed62fd8ed7292200d43b590fb105a0be4081803f26af11748ef5347933617ec8de80d51d16178c2f383710146136426a972f007e200c007842504b20bdc1d18831102e11840d58b6493373a044cd91bd81aa4ed47409347298a46f4342865d0bf60dfc811800f21f6393c77286df0a820e8401a825d2bea)) (q (ReplayFast.packedGroup 6 0x2c54971976100c253944d18b068a2b1a0c31797e703fe12dcb7a96811ab217bc28a5681805e5a04082473183fe12dc25684bb2dea51bc36c87f516824e14b7c8f690e615aa640d8a01139a5aa457b57f583125fce3fe97d1afa221baa8ec039232a04124fbc02b005227dc3ee85412a3950163b79404afe30cfc1a58a28afdf015c00757ed85ea0c92bf5d4e702aa21babf4d633103d3b161b68ec4a453074c91456f583fe5f9c25b84ad0d0618b49be8544a34b10bcb7a4fa19f424692bf3d00b03fd5f9613f8468a7831b4440b53b5a76a2c222abd6b721f24f022a8c5570aa21a6a581cb030d7e2bc2bf1c4d7091d5f8672a8850afbf10ac3fe886c9fcf076c7f357d79ac22962beace6b10ce10b44474ba581fe18d22cfc7fb0a7e2e942cf57cfa4fe18bc273815317d956b697d87b10f4e49fc31785392b595f169c18432ad031f3cb40573390220e2ab56d733103526663028998aceb1d445595537aa6e003a881c4c909da440aae3c88f266d376e58a8dda83ff1a0c0ff862d0c5e4a84ae356658e961d44556565f988200bc428828d0e290e661cc8b9b10a157e643a8e58ab8f571cb9e553381120caaa70cd5f17224f329e4c2f7007e09645c983a2a4bb0d9c9dd523f836657e27b6ce5d1ed94116b3289fa83ff411491f868303fe51bc36c8b410c5e597c0aa912d2df141160ff868324ba1ffc40094e10da2205c316862f2b8a5f5c02e93c9288a4112a70c6d1102e1a0ca4882f905e2511400785eb096a00fc0519654a4bb07fca998e6b0da2205c341862d0c5e5f54b2f815500ba00fc89694e083ff07fc341862d0c5e423c9e4922702a642dc60b85e709c6003c2f9881705e659520ffd25d0d0659d43ff8b7f216e18bcb56810103fd59d634191f1170a5f1401f525d8d0618b4317908f2a6659d4399904524b959d634197ceaa671a0c317862d23e22dfc08095332ce95f763688b651c661c4cbca8b60afb7502c40f57d99e4a268abebc00d03465cd42b08718afab18b401e80391c664f22be9c80127165f46433842b111d5f3eb2f886eaf9b392c54b4b338db62ccc01f57cb87ae0b3c23457c98da25f1e25a967da92259f2be2c62d16fe53865b286dd15f138160bb8e04a77f53844fd538f878a268a609c1fd28a5266e9fa83a28313266c0c486831c3906264cd8c132d5e1a0c2f88baf281e1394271933110e24efcbe186d90fea2dcca3782dd2412016c007843718fa5be4adc8189014e4e3c41387b1003e038c0308b09153e29b4a8257c38c5a1514317802b26b14efe4cd8683281e138ca7d9542a47f2dcc811919505f2167c00793bf247d5efe0fe87448d0f1a1c53457bd82d6111abd9c2f129be0f7414083a8af63122c766573b8ffe5a3ab8ec33d26115a7636d88168d0f0b7c1e28686a69f4d3c57b4e17869a289a6b6c2e11511266e70b971d10e2304c34185f1281e266cb4e973b1d164df426a9249027a00fc007842f04b20bdc1d18ec71ad95cee341973aad3b4654811859f007d47661e28ccaa31f182c35a503780c2463a343d03723b1167e34387fb0a7e167c31a86df1f3906260c4812d0ba5385eb8e887118261a0c052969d0c164924419935f066e2c245d7940f2e76025c05180a1018218b4245937d007e003c8ce855f0a8a1ff4adc886f0f62100470b569d8d065a745d745158a2a18ba17dc00b001a0bec772579f807e4cb4bd95333ad1a10cc63e9332af3301f42ea52498c164922506c3b5141a24eabcbc60718bd5d3696c8a3c98cb2a24b958c6525b15c767e386832e395c4684787ab2d93423c92787aeacff182c88e559d86d25b6287bd0f70ba12d3e5a7884f21ee40742eb52158c0e5ee2609c879242a304c9a9c687190548566098687221e4d4a5ecc76b17b1304e3448879007e10ac609468990f21a2490a52198ff24862acacbab1f4a077401684beaabb21f4416550996ca122c63f4e69825639a40a8548d905e1a9c419542b8f621c4ca7953578ff21eba976cf1d151142b602f90ad02021a2431750ad80be1a0c85649e386d6278a0ffc6dd05ee00fc5c9880103fd42b602f812b23e22dfc85694fb02561d7c5bf942b16fe04ac02f91f1007e04ac0079345166547c6217938aa15b42b401f812b0dba017c3ff84e50e7d42b602f812b2856003c5cc96f9271600fa5ccc7ff09c21cfa02fc12b2cfe2e6436d86dd0db2017c080815d25d9326e36884dd0bf634fc2f488330192006a02fd79700be04ac5cc86d10db21b7440a967f19361d9c3b28681216e040c01f91f123be3b5491a83ad29e652345844c9b80be04ac5cc86d90dba1b6c40a967f0d02326c00785db2866040c41693571065017e095805f1732542485b81030db21b7440a933f23be0eb4095876517321b4485b872f0ece1b64b3f865d2aba0f849f8925b215a2e5aac4c93d12bd42b641285e9014242b2a84d67f0ce204ac5cc8815216e040c01f91df2cfe04ac5cc86d10db219741d695092abb53ccace550990fa4fc4a6bcb9724b5017e0958b990dba1b6c40a967f0cba535c2c7800f007e040c2f085db23be017c41983ad00c20c7419b8b0b2ec6287c53889311b05535e0958b990db21b7436d88152cfe326c01e800f02064cfe21c90e69937326c63e96e90e89326e99f803f0e8a003c1598c9aa67f2e5415b9508a5db00e400782f921cd) (ReplayFast.packedGroup 6 0x201e6ea97ce88bf117c34182ef007e4e0c28047a181fe1a0c177803f08be1fd4bea445f85de00fc9c2868305de03fc22f8807014a052c73593db0f421b4c80a90170e2612e4b6647a1900e03fc3418b15029639acad582ef007e2cacbae8c170a82025c05187a12e3653d2595c80701fe1a0c58a814b1cd61f7cad582ef08be00fc26491af09aa37543d094f513f62804502892f139a22ac5f88b2a8f43557c77487a1174a003a6eac0a322952fc69af8bf10dfe41e46ec86bd1baa2a647fe974ea0f3591c83c4bf195062fc454251af900e46bc07f53db8f3218b28d7c68305de5f3c01f4b2b957e322455e48078d060bbc07f803f270a51ba07fc68305de00fc9c18e6b100e1a0c177803f162e2cac368958f0d060bbc01f938301fe4f6c271946d14e22a24570905116112cae34182ef007e4e0c07f93db0e72137458bd6d1182d1ce6a798b0915c22bfc5768ab309421d5c59540ff85de39ac341880710d621d4ac7803f235e5f0c3178bed01ca03fc39c94451dce2c5cb0d881ea35f0bbc7358683100e21ac43a958f007e138c36d8c17012e028ca0597db13f2205c5a382dd2c3e2a2222fd1af0f9e095c1f1845f16a653bc73e800eab1f1a0c177973eaad3069c10054e98dba27c2a67c09d06654efe43a8c50a7170a04131533383b20d9c191519581f6310288bc7ff007d424e17b9615001d401e5768ab30d7e12843ab8cd7198206cc03091aa9f431b740fd8b3e9d6312846604bf9ac2a55a228acb070a2a2bb259acb0712972bb43ab8ab2915b2aec59a8ada85df1a0c0a582ef025642b49c58801056a38ac43388ad0db227dca7487af0ebe20942b087dd0bce18bc0149358915b0bbc341814b02563de401c8801215a4e2c15c95ad10ce10ac200803d2f8618bc2f39501104a17fc41496f9003a205436886dd266627c4a6a450992962c22280c88f10d50ec6005972c85df0bbc583438785ce0ec2177c683070e1ff417797d087630ed4803438782960ec417786832fa62a24be882b1007a00e499687df2b8e02945618ae116122bfc57b8fa10d8a41445388bf914b21d4c456881a85df0ec401e868305de1ff4ad58387014a3ac458a8e6b08020ae4157927f222e465457b8a9f15da206c173905f068a27ec4fc8a59137a2d1c197809717da179c27385090a0217f411b9093299d46561d88a88a22f052c0528abf14fa2a4c55e82e7068a357482f89fb13f229344de8b47065e025c5f685e709ce17f42808509047608dc1bc90938366445a1c3c68305de1ff4ad583b1271627dc20082b524fe1d24ac7800f1dd218bc40d80e513f6251cb0c8a8885df1a0c01e83b105de4cdc43a829502962b0c5708af715122a7c57f95210d8a0b9c1a28b1f20be27ec4fc8a05128e261c5a388ab25da0cbc0f98097169a2fb42f389232e0218bc27380e50bfa0e1c51e82c921250dde5408403152d0bbe1d88039007a1a0c0a5938b1002484c20082b92b5a5f0c3178bed0bce0394a8084dd0c2a0ddc5768ac315122a7c57f8ab30d7e335c17383450eae207c4fd89f9140a26f44a38987115635141c583910b6246841d982ee86ef1b44a29881728da58ac1bb43b1885e052c8ca83b12bf239ac3ef868316fe47c401c803d15862c24a4c8aff0d8a3e84a4f92d714e20cfc16f881f13f6280461a8987139a210441e9295075a0f2c3dc93c9116a003c5a6972d2cea3a0a7d0cb1515da4efc40d43b1abf21a0c1d88fa1162e207c50089cd16fe584ca48800f2cce00b43e993f2ac2710bc73587df007a1a0c8ca8b7f23e200e471c8b150e4613245f685e32756029c3b980cb019a3584bcf8a58abf31a0c8f88af6aba70064bba4fa1885e21d44354eb1807200f43fe86d30f8e3ac4ae994352c250ec617883e11f410e1e1d8844504d20e1aaf0c3b116b556b636d97010e8d563e36c95e12759547636c876724310ff6235847127ea2ecc148812f07f9544656e875115555396b328aaf0eae2ba29edc14b15854e46be68a80a6871afcb7b53398ed25efa912cab31a462bb27b6c84f1eda212a761d67515ed356616f89a293ef00e401e946f0db25be21dbd3d9103907fe00c823683c310bc0f04189869e4c220a5c3b70ce607fc3178601029601542e9414badea0edc339927f2b1e5bd41db86730c5e07fc81f9635168249fc4fb803f270a51bc1db86732c6a5bd45a094f103fe1804317814b0d6621ec0c4903f160e2c54316853924fe4e94030935f162e20744fd892f276a56ba4fbc0390ffa547400786e113ed0edeb7a83b70d063b0c17a80831ab24db4a884d5983fe5f9c25b83b71d865bd434197f5001248946ac4ec383fe5f9c1db84ad2b1e5bd26acc08303fe56acb5b90f927b6062c99c8b42876f1a0c1db81ff0c5e0154398c5ef0ba514563ac8a58876f5bd43418ec3031207fcbf386830e6212dc25696f50a2a3564a78800f272200a45839343011a0eda9a1c1ff1ab21a0c3049342876f12dc9c880a509762c54248881b13f628044de8c35139a2bdc1db87df2e1a0794ac194e50a22174aa72c1c9046e08e41698378876f1b841db87b1279a29ac54195ad15e1356628a86832dea0624bf9803e8a2b06240ff97e709761a0c39884b7095a5bd431795f90a2a040407a800f014a00bc5a186e110a24d7c1d68289051a205c0d48d5906f208d42bf4d598976)))) (q (q (q (ReplayFast.packedGroup 6 0x499c0dc8805186a1afc7148d4d280e0bfc1e6898711723ce432b4c7b8da21d843894c179096159435c4bf9808e047c5a84bf78b5e2b625f8c3eb10fe21325f7c87d10952fb605090b7288a1d1a5d4d4590bcd2e9617883252472022c9cc480b8da61f1c80b8ba50b221ccc40592a12be92e9636987a70f52122c95095290ec61c64a3689a6968319e4af24b33927a09d2595c5f12446423cb1241a98352205459f87410ff21e642a5803e95f3178c2f4868b0d1a016c007803f0ffa3372489c7fb0fea139a339ca7f0cc22a021ccd631286904ee09d8b08870f103c5fb8d5c827703fc5768aff01862c2c72c862f0c5a04ec1c38b150eae387455943878d7e18b440d89fb137a274c1c384910abe3bcc3d894ca870f18b4291862f0ba2175c2f980552caa42e41f588510f621e3cac390b71dce51142f5413b81862234b7180c30c025a842e98e330abe12b4b16812900aa00ec01e93f1271a0e6448940ff81fe2c1a081c0c30d02176ca5e40ff820603fc584838713f2206c40f8749066e0cfc1a5834914e228f452c923703b204ecbb98af7003259d21c3ccfd01862c2c32e8bf32bd65a2c42e83db08021b4406186850d0200fc40b8b672936138c1329195074d04ee1f58de91cde521c7ea95b0827304ec09c832e82072c1c584865d018619bc0818b15237d040e07f865d01860e1c5858aed15c2040c3a487590eae296455986850d02137401f82d103fa4ce43ef8859143e318c40f8337069608ec00c8a3c82072b0c57f80c31616197440d89fb13f2280c5f989b12bd621742008673020629c2339c8590fce3a7c3f48b2f137a1afc40282df22923dec25096b8870f03fc57686730e921d5c1c38ab28ce719743428681007e19cc40e868386960cfc51e945f14e119ce14a8aff0d7e030c5858ae10c2e27ec4fc89bd13a62fccaf58eef10b23a7ca4d84250fce1ec40818b2f0df23bcc538891912f220140dc91610b3f091c3c943878d0a13742f79579201633fc2e984ad2b79040e1788c4f102e040c85b40ff8cba030c5858b07153e0d146b840c381fe5abc06140ff81fe2c1a0b8c343147d03fe07f80c30ce605c499d80ff02e2030c3398e25070d14260ed8714870f030c3398c590d1200fc0ac815518da2fb431a85f5254105c607f80c310f605c401d803d0b3e10cc8dd4171818621cc43d80ff2f3614220a5c76321bd044609b811102e103fe58380c30ce603fc8c980ff0296030c3398c59270600fa0d7c7b90f7622e207fc0ff035e030c43d8386835f030c0a58683020200fc08181af0b12580a3d0ca4906be28b207fc14b018619cc07f8c5910ce4e0c01f8ba90b1a55bc5f686350bf242e239cc987197a0cb20a5c0c30ce6052c344d55518b1052e0a58b068d07030c339862e8297030c439887b029614265848387953e334c5449521128e030c3398a89070e2a7a22fc6d128d9052e57f80c310f621cc33991f1007210bc5bf81af09922c2473587df153e2bdc36282ef162a59d4a4f92d7153e052c56180c30ce629c41e282df171e28f42fc91c685df1c8c5f78d5c835f030c33994f717d903fe0618873161103361738a888187030c341814b025603343fa886710f251bc85682ef2f89033634180c3029604ac06680ff0ebe5f7431640ff8296030c34180ff019a1a248568a89200a06ba0e8c7671af506be54f94f30a1103fe07f80c3029604ac1778683190600fa07fc0ff0186052c85682ef1c4d03fe061814b02560bbc341911710dd0336061868310e221ac9c1814b018604ac341887119060bbc01f40cb867a5eb2061cb070d0607445f685e32d46033434180ff035e3ab4433845f0f422a2405281d12eba14ec2f18bed0e7239ac22b845508022cac06580a10186003ca148a7115f2073411e4af996125f04a5f8cab13f51e8634181d117da025c39c80ff1d5a39ac20082ef0da251a439f9549287e1d245388d47297d1ce607f8b410296033439c8b092c82376a39cc0ff0d063ab40e8975d0a76178c5f696a30bc62fb40a58615014242dca1d800f0e7e07ec3be41d18f4203fa0d7c0ff0d0606bc2148ead1cd506be3418739019a03fc2808683035e524429d81d08e7303fc5a0868316662be406680ff0076052c63d93ab0e722b0a599c0cd01fe1a0c2c88e3095f3052c341934501fe00ec17784e50ffe2ccc97581d18d06550a066c0cd2a9603fc34181d108bf3ab4b468e6a83a3033407f86830076117c0e88b7f2755074634180ff019a117c5f682ef2922074459580a115f12c5ebeb8af688bf16442c481af1cd5074627287ff28d1033607f8b4103a203fc341803b05de03347569337259639aa066c1d101fe00ec34180cd2bc62caa066c0ff019a17f4b5240cd8d0603fc0e88b15103627e45a3845f08021e845f685e3012e03340618df314e20f84403c2f106491e8634185890c59117e07f868303a22c5440d8a01139a1dcc9df8e3905de39ac3ef859115ee1c945f685e31ac2079406580cd286229620e8c68301fe13945f6935310ea00ecb9d81d116fe029a0e8c4e517da02848498bf881ff1a0c177803f162e1a0c177803f01fe53c43d08ba508be10b473588071656029426a92270c5e152c007815301ea14e43cc85e7005e13ec0e8871a974b1a0c177803f0f42117c2168e6b0fbe2c54b5484c9162d2cae0a586152e79) (ReplayFast.packedGroup 6 0x30d4826539984860e229c6c3b32bc14e165f992a2a7070ea41d18155232d451650e9636a1d343a48a295c0a6a72ad42508af0952b103c54a534d954619045495337a28a3c72991c3b510854bdeb1b8a1f127a0ccc9ba95c0a32b19ec8a4c5f70bcd424e99180baa03b409c653803b177d31e616f8c78a0070f7c25b94569ffb04549e94ebb995e103cac48a1e9bbf056c2f14ca580ae299e2f8883306de25664458fc6811b25645f9895d127a3bd47d58a6680af424c6ef95dd229221c42f8883310fa40747fe801d17fa21fc9118e41211e400c75d9095090a1394260802b005a023497b80570d1e00e416b8ca5046d42562f490950bc53aee10e914b0982494c75d514b805600b4046800903c5424e6ef95dd229221c42f8887d203a3ff400e8bfd10fe488c25e84b51c82424c5d785e90b1e452c0eb81cd2b69452e25a86d1202a1c547ea8c410fa6400c04093c10d1e003ca0e803905ad424eadd8bbf039a3e840fd8039202a2024a29501d9bbe577480e92230976424a80ed01d244531e61d78c791a6140766ef95dd0be22ff4784914910e221f443f84ad096e40745e88baf09b219748ca868f086e055c9658b0b1822452a997c69d15c14b2e9f891c796ce0e928cac65d1e1212dc43f88710be2174c801868500c2125c7ea91951616452e5448a71147a57ac50f893126be452c54f5195af4e4fc4b5591df087140766ef95dd0be22ff478484ad229221fc8ca940f09fe471c0148e4125ee4074add8bbf00720b5ca0e8851102e1b8472e51c7a32a4bdc2f8808d0ba546562f8909582b64012784c5f12129377e8a4876d0ee21d9c8ca945f0e9221fc4388f0924463904813808700fa025c01785670962003c8e38ddf1615471e81197e09bbf38e490a9587127e24f44e68a1f1c421974a0784c90e46377a784c87110fa21fc2f891c70bd2178c04b80a1014619747848b0b1c42287c49e9214a37729a48dd8a96a42b4ee49cf51bb881e257a784c02916863c240a885d09e1300a45a18f090d1e162cb7791baa38f00b47b49222a37f0bdcb7d51bb85f656dc0075195a32a488a8d7cacf0cc22b728cac7670ee2424e8499026a3275734017514b869e3eda801d0030ba5409e2f89026a29317c490a8fc72cfe1d9c84ac5d12126409e8138baea12717c480290858076056c653940ea00b2efc2e94ffda41e2f7402985d29f3f182cbcc4f7b8c065572266c4cb099a2cc2796c63d2f113b069ea8ac49d5b29ac5668adb0b5e18dc9a04e818cee507a365d1230d961f02718d0c905c61f046b8c6cd130d351e79c88c4841b0f141064d3f8ece20ba401cb650a890b162228447058a54e23bccff71d01146e26b84af0a35168e9f18a0a89b7205424744898bfa027a1fcc6bd1ae9027e04f836d0032037c762807b02ee122426d83f92ce2179226dc489013e507a244c09f00320db406f808900c21224789858f0b0a1d243b48771002e14642488d3e8913027c762817700320db406f807b07f259c404f85e887f3072c842803e873f01ec007409f8bfa5c0c05080a31ae20e7c666800f09aa4eac2fe809f09b61dc400b97031ae20e7c0508ccd001e135496883eb014600641fc803f0d1e0b4444096d287f300f42c282070a325bcc255802e873f168c1cf80a30142027c26d8771002e17f46b8810706da00641fc877905a20ae411996f3039600bc00784ab0a6e1354244848e8ef300fc21d84d907aa0bc41d4825704be00bc00784ab1d810fe6215803f09b23ab21cfc5a30bfa136c3b8809f0ede5c0c05180a1002e1d241b680190faa351c0078e3103963cb43bc83f9210a00fc7568b071006165433b881b13f60e7c75ace9716113ab634585e29a8f17f46b89703013e136c3b880170ede006400684d50912351c28c84ab176600bc0ea96f32afe081a6b8c36d010a05f475a4d479e5a123c2ae85810a8d122626a80a3013e136c3b880170bfa006440a8489076214642c2803f18fa10acb79868f0b4e51d22d1c4db0ee2027c3b797030146028400b87490bfa0db400c8d471c62135428c85971d5a169c2d1855d007e123c16886df076253cc32e8f7b08d20eb45848d711f3e28427bdc8150d761d240af80bd28d60c940d983ad1ef626f461a86f91ae22bc27bdc9ad2c821a7c5704ead8bfa0db47358eb502fa32f2735c36d010a02f47134e31a412003c0e59085007e136428c85a317660c8a6a3c0a30142027c1b680191a8e02f40be8e31007e32f4255800f03964212718c03d1c62003425582072de600ba718d2092795351eb8184db09221dc404f80170e9217f41b68eb500c234fe5618b071982334e2d78ad2802f030c00b4ccd83960bcc1f5949489b7028c2fe84db19a6333426c803e999b17f466982d1265e072c050967089b7027c2fe836d0032022404280bd199a56ec26d84d50a39333600681cb246e333401f84d92669136eadd84ab176600bc1698d46813f17f41b680190ed251cc712809f007e136c669851f0a3a0224add8587095e34fc640409f8ed20db400c94730bfa027c0ac8177001e3ad426b80850a3e14742b18e2797665c3c0174e2583fa0b4411d4ddb84361d0a6b8ce971081351e9a68cff807a00e4168823b18fa11a2669c36d00323ad428f851d02fa158c65ecbb328ba00ba202c2c5080a4252655c35705ca019418642ff937a)) (q (ReplayFast.packedGroup 6 0x11ac44081869d0f205406188750a8e3c0443343fd97661d9c3b482f505e60d847a2808b01122d0c017801d05a65bcc0fe8737001e136c29e803f07fa5aa4216946f25323a1c23456a98ba217b444243fd88e6053c1fe473d9e8a0c64179808b1686022404186d906c2003c66a873d005e0b4c11e801d09ae5f8c901c7990e7d33562b384ad005e007466a473d8db2486401685612406123cbf1873d003a08e27a2c6d92d5248647a293bd2d5f0d849d995570fb93d16b5483610db21f1c5a18f450f9a338c1959715174a0bd400791e70bae12b424296c90e861fdc10d932d02ea5aae099815508d15aa61b096ab2d525abcad58b431e8a1f341958133174a08a4234815508755aae3b1836127661fe40fe96ab0db21f343a38f690bad5aa6b548361007e1fdcb578b431e8a5d5467181272e2a315c17a800f0a7a3c0ab57c76306c24eccb55d3bd0fb95aa61b08175277a32f2b52c83d16214cde68d8e88941b283499b56a38c8234a26d4c06f037e0cec16f8d9b17f636a2b50cac90c822b62b40c1ef1ca559fe43d9210ace31a2c34684dd267200fa13fc27f05a9599e045802eaccb2a6c3a98a48acab198474f9635a7f2485a7a4c2e905d622642958f48ac4b2f8c77a4c1d983a3dda5abcb5721a9587e04b97768e430b9c5a393750e4207cc79c89ea971738645c595b69eaf06e400091d70612047c7ab561b9fee1ebaa9fc36700321dbc0ec925d246e5dd467982f52a7d55363ab881aa7f32164154885ca6771db47e5525f8ede323a8f5d29910ee47ac754c03f0cfa4cea6d1c67b014d33d643b882c95533aa48ee887d109e0eb416f9307126a22a4496893316f601bc17e86911b462aa467a955c9b4721f46d1874924b717dcaae4ff199a61722554c0a90b761d246d18cf510620dd43b3812b1551368e25085c9109620346d14aa995522abc2d7971e9d5321f430691dd2f7202a417e8375106136ceb4688690b2621aa5e4c3651811155e2b385d0850b0a142ab4ba18bce17ec9394707894228ba142c2f10e0e0024656828501ee310464e428585e20f841d482852a59155e1788707001248841f08ba10aae429403f83a9050a54b45a18c9c850b0a1464e45578e0e002417883e123ca00b42ab4ba197921c1c5bf95e310e221fc43e82f107c236cc2f88057086e4b9421c83a9007a016492f4b7f8e0e002c00495e310e2017c5bf925b1dba2e847ea4bc98e0e002417883e1189e015477b91e48e0f488417883e1193a3fc43838bc9064a023c8528e5d07521e7440b4bc9abc61c1c7f890ad193a21c443f82f107c20da45e4963f005600a4754881697930bc41f0828f25ca077c92083a927064fe400681a502aa00ac72e84390f5e00f42a147078e0e32743e987c707c20bc47f887b12bc621c443f9221214a0ea48ef8c572a5a08fc200800d0dae40640e9882708722eac0ac8bc91616561c42d954d14391c1e1788c9d23561c1c40b4ff1993a578c1f08ff118821f440458ba5235620a438885d89fe33fc464e961b2c4a3274b1a961f0fb158d65a196318116174ab15c08b16855896af1887f12ae488417883e1105220943038323174a00740d092e50f9a098c159823aac37578c7f88c9d07c2586c5d2961f8ace488ab0dc2f1075220a4b0ac5d10ba6159c5894ff1993a578c438887f10fa488417883e1005a00a43e782850fa656745d2924107524fe400d88271052040485c85d10872205c929803d216e08b45768baf099219747f8522185e20f841b5832500f60c8c91090ad010a4fe40d082812c295866178810723be10e462b561585e20dac192807b010a488485685ff1e23003c17888171e221b7c05181072a594fe617883e127f1584e4388b0aa7f34fe492055fb8be213743b28e1d2bf33c4c11655e5a5ca0c8aaf1c3e1109d5786620870d2cd538f643c91eb267a00fc2168e3c8d1319e434455cd8f7220f2ae3c30d0612047c13d89508aa315442e255c180221682adbc34903de3e1aad6cca30fd615e4394558f902220343a98d6110ae417aac4c7531c3155fe01681dca0ff1f1c369907eaaf306e479c898685af0a2c16b556f86a209d2aaac8b710b6216420f86651181550e31b85af09013b162fe8ec4aa730764afd515d90421b148ae54f78cba3bba28fd7790ed6147c4164d918b5e3644951420d881e0ce416f820c8a3f209c355851ea6ff1f2c9bf54f1a8725e12a77c88b106152562fa84dd0bc951ce3029038a6a72b243258b10a1574d4c82c8ad699172a4453285bb0d2228bc13e80c310e22aa455a90ab1f0a322c68c54598bc2056c63f543b9c0231fc0ad85e884fb2adc5328a910b761a44517827d00be2aa4a1ac5af0c6e19849a04ddf85e6340ca228ddea83f13746d0891d0b0e52f2a0ec6d11ee24e9e9d387429d5320541ef94df16260ea48ef879d1d5102ce2d78637103e02cc2e353e38b8e2b22899c5290fc61e3a718c8830c1a5dba3c3c4b50bad1b2e1b096d8860330d45ff85af235220f42e2827b023e156445a889f004e23544b489dd0f0e44cc03983011c621b2c4c351338006011c899478797fe16bc2e2855912fa128424987c11c6201cc0238045130e1e1ca0a4e3197fe17142ac90291c62224a9edc003008a50547c693d58aea14ba9e5cdeb2a9240e400753bfa25a40d29d5c6030ba54e7e32e8e1ca09b) (ReplayFast.packedGroup 6 0x5b66345933d1052179a76ac0550252429408385f10d0231ca75fc2f11daa0f541b292e5064a0e8c21383a9084a00fc02a81291d7e041ab69d7a9195d0c7618e85d2ada31394700940ead9b0dc460456c98d021a142ed979f2f7e00fa855c36924b13ff643e8e678c1a20b23a6c4a10b8a26445088e2915a60da48d48aff075a1d345b98af6931f263c1b792591cce39bc5384e67a46a10f4856837f156628867e08ad31cce288458496b9132228445eb883d27a646a2733c5af135e26b44c88c3512fa42ac949883d23523ff4311498fa15a2a7c7e08855215a29c414283691116496488f8e6715a628f4b5c816d131d5b1e92c801cad732acc7218aecad5f0ea41d1815508713ab64d592a284fb3ab4b57827c9d5b28dc7568a98ad5f29c42508a3d153e01bc0b6898f0b995aae72e884ca7fb32145c98f15990a21ac9fe8f14a30722a48c156a9915229c48c1caf715fe0b7c8c1562b8b8e171403788ad2eda28d2ac9cf8514e136fe3308dbeaa3f180ca1785d3207256ca981c2df260553e69449262830f53e40c351ad8b5e469c2e2929300da019c8d6550d84be5bfa20dc7ed0836216aa45c63b1f023a227ddc6c71f755166a1880392f3d51360a68132a73b12b428b417b8cf605ea93ec6db09c6480e2f18677238b17a4a2c85e2a1a305343584c4b8e2a1c4c0ed8c4a9bbf1b449e08deb1bbd420e0ac886e9fe31b443b08f449f9b0a3c0ef4f459c0231fa6efcddf1fe13b0636c87f52c364caa675c6d9007a1fdc93e494b8db21d9c67594ad1d823d1496b894a9e8b1b642b093952405252e67594ad1d821d9c614888310f21b6406c82351296159c7a282f521053d163e4802d1d6a52b43d891e5196701847a28ab9158e29f45648abb107a19846594f459d6a2b4c2d785c7131a26445f98a112d4a20f45468fb515c9252e4a58ceb295a3b043b38c29110621e406c823506c25abc7a2832321a20a3c3ee4f4580c23ad4a8e87b105ea3c0c04787df00521f746f48491158617344c6899117e6284499496a49d831d9c61488792a3a1b6411a805f1bd6205c00795931e8933ae36c80d9046a1ec41f48bb307aa43fc2b096430ece30a41ea83ad06c220cc44188791d6a17ec760912b15a62adc7e68ceb229f198455d4ab79556198455b512b95e62b6c3308acc9f9b2b4c25085af0b8a2644508944c9d832c2c75a95eb143e28744c88c35107e42ac563494b9296376e3b395dc9297088406c8ccd21fe1ec44a54d65901a33024a5c3ad0912252c5834cbda34e19046b2422186c232f403d8221001e0bcca01422189c632f403d82350912036466690ff2d8e1b641b082210fee3b043a381fb001e14f4112c4db0645088606c86d906c2376c39f87470ece07f41108225238a00fcb8c8177085a11cc2fc88849d830a3c0e587dd001e15842474ddb997a08d424480d9199a43fcb6387990db20d846ed832309b6557a6edc6d91d8108a61148dda884f109c1d14cbd86c203646668cbd0ac243fc11a84892d8e0d84bf68fcc843f1cfc10f87469f9b0d84b8a96a906493336015802907d20214a4387dc81b30d841f580b31d0e33343e68b430f9e05f4042947506565c5417882f5001e3f3443a813301b211a49ce8155087604342a0935681b30b4411482271e8a054c06c4fcd88e611b41688229044e44ac7a24ccd86c202cc24483eb046a33349d99487064a5c54b0b96c705ea4824a2284da9cd7511439f8fcd2979333611a80b30912021462096c700f633340078c9910ea0d84743914f288a123c2b08e271cd6034c2f451c583fa0884702803ea29f01ec1b08ec1119648ac84694450e8e38ec63e4ec18632205a743c8150db61b741cf8ce281673264743823506c2220405987690c2a3b04004800b05ea338c40b872f2b793b061f583611d823fc419181cb2a193fc6179950c9d830fac1b080a702b2053423482291bbe0c8a10dcce5103d02ce43a83eb06c2086c72480b3102a0bd49049445297a00ec7008e0881670fac1b08e49110221d4743823519c60c8c40b93c100c2429414786db21c2585cadd95b11afa1974af68a1f1446264463189b101663b0456a914f158902ce5618ad3147a02cc5704d7d8bd6179c26e861484371b6440b8b43043601fc03086d910ea08d41b082f305e20c6400794451afa1cfc3ef8799091e12447f88a1f23274ca45854ff193223fc45614e3b82ba38ea10dc6d924322d0c1f5836106560c94b8a82f105ea003ca228f450e8605d410d96aaa213547c40f4f458db200fca8491089dbb35d45764e878ece335643f8c28846b08d41fe85671dba528411a83fd0ace158400786db1d0d2d961b08767238a30a24a5c94b1036522c4fd473d9296206a1fec3611e1a2ecc8c9423587fa1cf417a82f3102a003c1b08cd51bd23974b5c87d9197a0a3c04487d905a608f411a801d03fa135cbf1873f16ca2024061854699ab0d8425a85671cba1f6465e828f011233521fec3610ec60ff42b38f692d923d1472e8cbd0112173c84a4f45ac563d12b64c7690ec6159c26087d52486281c7a2873501120074b7943fd87fa5ae62b082f505e65aa640a9083801e3a1ea22848e87fb1d8c3b3876905ea0bc4179836117660ff43ea8e5d0fb220e40078cbd05a6022400e96f30e6e1cd426d8e872d52151c07f90830c5d5aa601d908d08d2))) (q (q (ReplayFast.packedGroup 6 0x2a7c5bf89b3208e2bb40618b0b16fe29c441c860b0ba2174c03e805714b243dc0079111090a19742f480971d7543de30585d109220dfca7d827315ed411e823860b1b6b17442e980871b69411e5bf89b38be226ca6dac4bd18824fca5a7d0ad21ee213c30593f129ae2d3a131c3a923be098a536ca9f14e2296457f8a6d05be27b40f790470d8a24ec4e48b0b16ee1c944388db4a51321f49f6525785720812906c6911d6a28845848a592d722bb416f833b131a265c5ff8991037e2fcc49b89ad14220c248659654a3071a4475a8ab301562bb287dc82d1f161dda5cac76d172909f631b866104f93a5e74b92891a31120616f8480a04b2b4c51e8a7121862a2270bcbf323252dbe812864316de238a522ca45145a385c5144a45948a0d4c1a78a48948b298c1ac8a449adb3cdc5154c039ada2b4c51e8a8919923e1460185c0a0fb2b846688ad28e0f171c2e2806f09221c1cb908a369bfb2a4c6928a2c9bc72a8c5208a7515ca2b1caa98a8c9b871fecb074cd18c6e5ae25eacde316ed2c86569866119a1202e54a86d30f8e2c843af8bd50256202c7c58871104a21f469f87c70da64a8483f90110f4d34fe2f185e902b63bac347858b0f4d202e5ea8b21050a486c4388825101632b42f185e905ea48325eacb210f8e3e2c656887124461d7c36984b5204e016c00781ad014e1eb43d480392a792c8654a901516422f542f88cad19a7068cbf785d297ab1b4c3e38713202a405ca94828520f92c863698bd4952b1db4aee8a950daa2dac5908bd58f8e405438984b3090e5bea5b5c00d001617ec26a85e30bd2056c87d4b2180ae2b0c02b821d0256334c3b695dd00ae0874095801d1b862f545b58b2114e12f5610e876d2bba00746e196a8972b1b5ca304a958eda496c570876d2bba08745d38a95172a015c0958bd5202e29c451e8ad30b5e34068c18f8497835b9c5e08a62991b2b4c51e954314e12f5610e8ba72e321db4aee925b00ae5eec438907a974f1db4aee8dc306d25b1a5cac05715852a5602b821d2e321db4aee967d0da64fb45b58a9515852dae3b6925b15c12a5602b812b050a2bfc5388a9516432b4c7c28a3c952b21c402b812b131a2fcc54a8a33148628e43308e7e952b26345f9887100ae04ac5908acf15b22a548e44b218b5e18dcb09866126822a7a1bbd6132f75087602b86d1043a59ec1bb800f28c62b2e0fd8bd486ef087437f828500ae1db436895dd001a138c766979b290a0ddc12046ff90e24ff21bbc6d12dea1f1c2598d0116d615a2120cb95101200ec704421d8da25c643b695dd24b6015c10e8f71290a2e8cbcd801d202e44845ca8dfd001e519ca12907a843b08743b686d11bde577426e87df00ae138c5d581d924b6405c9af8ac3164228d454b8a810dfe0ddc5348adf00de24b449a83af17e625144548389071609041228acb16762b9a565caab018621c456585af2c56172431f84931eb52c8602b876d24b6577426e86d109c62eac0d981d9043a13946f7801d28b20cdc561935f174e2c846468d9b14e132365148c8d14552e9e5448ac30fbe34fc5d388710d1a21ac20094d49a7f24b45f990e91676495a10ec4dd00ae1b443b684e317560764a31800f2bba496c10e8d3f238221c4b3d907a972b3c5c5ca57cd85ea51149d353eb8a524faa22dc60308b620c2490c2e112415f162018d42a29f453c55c4acd959a16bc55e57c3946216bc5195741ae822b226c8c6371b215efe79c88b8af7318dcb1c40d581aa18cc317858b0a8a1b6c6fe57a790d205744334bf797ee2b22bcfc36906495e6e2fd876509ba3de42c991c4a5a721e49695799a71a2cba9b9c02b26e55c16b828f14af135c144355785986a25f44208623075a03941d35777896a1c62bbac1830c1e1ae2383c70714614e9e9d3873ea9270bcca49566b86ce59aab55c3f32d554486368836903b2052c11e828b22415db62fb8cf4aec320cc41785f7111544860ec9120aebb57e42f1422d8bf61dac6d084dd060e161c116575589c6117aafec00d0dae57f2ba7c4b30e315d1636881d902963104424966aae7f21f45f7884f07e63102b9dc76d1af526ae54f89ab1fb1077636b81dcae5b49bc1f98c4123c1146e368851b2ed2161c640571f80fe003a33fc67d0cfd5c6e1b5861111115c6643f8c3aae2b1214a0e4c29910630a2a49c2f105ea524c130570d86d6505a288c76d2eea3b4c38b851100395c0609696ff88da11cc15782d4adf71b4cbd78f7eadeb1d7cbd790168cff19fc01f4b618ebe2d82b79c7090bad5bbe8f7858d0f515b8e3699023195a3e9417c84b5001d5b66be48fa480ef02e405d804300ed1cd600680092e8a1cd438a51d1a3a20c348eb831105ca0f0c8864f819f0220f2916c6bd0d8607da78dc64115a5126644a849916b524e63a589389dab0bc41d44d4385ce350a5e9c7a90b1a1eb25d0c7f717a50af617882bd16e62e8215ec2f1007a09748ef83a3057a42e476a8329064a408c40b922d03be3f3436f85f1005a3c6c8568542a45b00f41789023102e17a40ef8fcd0dbe48b401685431e353b5617891df00aa3b9475fd023001d2e861788ba106460c9497283a30752055476a803e97433afc17896e325ca097c19488170dbe003cadd8055074a5b6401f815d174238eab6cc03b2db210e2b71c3a307525abc0aa90b9007e) (ReplayFast.packedGroup 6 0x13943978b092aba014ca8a868f0072055c0ae90e68e772a7c1b985ff16165454abb84e30d6b178c2f4865d012e0162353c275078a3a8a2eed0530419152e00684e32839141e97e8d1884fb118c22c817708ce58fc01f92e5057d058e31b84a10eb6344a081caed14e22b0c2d7836924b2262c5598ae10c6e5ae468a899115ee28440e888711d122c22065cac316161a4417e8103147a032c03787490ece1dc43b68af702562acc57686bd15a612847c286370b5e09f44548b5512421ec45448e8d02c62c22081d2f51586040c56985af0c6e17fc35a8aed2d7226346ed8af70d7a362a065c50705fa2b0c5858691147a01bc2a591c1161259042ee8ab302c62b4c02f8a89276a0b8406541638cc23e144c68bff13222fcc4d68a110d3a46a40b183cb2c69177628392588a972b0c51e82fd16161a4454f907b1ba642b45848ad3152a496413e450796161a4417e837306de28f454f8ca5158641ec856943515a5128e0478776889317442e99479096e2c4a1fdc60729dd087656e89a915cd023e04780530faa08740a89222843b023c1fd837306d2087402980c314ce023a1fdc0c300a6023c533808f0c0620ca1d9c0c316150c8632e84c9281d0bd640a8e15216d0a2604785f105110ac6531840f14ed0a26047923103c61d9c0618ca50cde3c6210ed3ab094640d20f1c60b06e646320c4c5ff0146473a047c08f0207376c0954095af363202047c09500a653cc04780c300be2c245388ac3147a01bc54f818915110256081812b0ece0dbc144821d012a08f4b44801d007e1a147bc409586de002c004808f02561d9c061805f03c600b40148545012a382c92c801d1c4a4db401f421d82561a04272821c8513040c09582d1244e00fca198681043b54ac31741038256040c061821c84832ce41e296e71b89087600690b70ece511487b94850481040e09590b70ece030c0078fa103f62e8c3a088090072040c26e80c302561d9c7d081fb0e822024158808f00be007411d836f20f5040e2fb80a718d9023e09587672462087485b8103043a023c1908634811f04ac3b380c310060a24015808f05e90c86061812b043a429417a800d216e1d9c9a28e6a85eb4824591800e8513030c29a8802843b0da409592310ece35ec061805f00a60bd410e86a71106314c317421d843a002417a828923ca01841b4925900a653cc584923b00a62c24570899115da2b0c32596d70b990a2602980c302561d9c6bd888b05ea0a24a79836900be0eb4190846124b22c2c00e8b09047620fc0f28a11141624f44a28a891cbe4dd40728dce85130874095805306d2030c02f949d064e04c41fd96c716c908761b4812b24621d9c6bd80c300be014c01681d5043a0bd4a4e8bb30512222c11e860d003908760ea8029005a030c72888031c15084640a80d585e65f3202ccb0b1d7629c2029c9b30256030c02f805300b221f43088bdb106232ec1b88f6c80b3014c02c89b30256030c02f8ddb01aa1d7c36893c1260a5dac5d581a32b29035606189b300be014c35b90e90256376c2ff805919d22bfc54f8ac316162a245708ab315da296406684a10d7e0d047f289bd17fe251c4c391b11a8a1bec2d891db076619341c581130b9901664d9812b0186017c4f192f52a5d014e461805906d249644d9812b1186016491883690ece014c2a580c300be141c10e887d001648248748deb003a2a7cb64862f0bd6039402a873b2f3e08ec1d682c116162a245708a3d02da397c108844880b3014c4d985070a96087443e80d51186030c00592091bd60104004805f00b220a44f895b1214a18bc32e858b0a8a158442883ad16162a24bb18a9f144a33ec4558ae120b628f202cc0c31366017c35d812b00b21d9464d4059a1d22c2c6748a89153e2b0c57f8ae1147a2acc5768a5919f60b9c7f285e7137a261c32e8d45177a16c44d5864d23b5014e4d9812b0a0e152c06a88c30186002c9048deb00be025c02c80530c5e19742ee9231151253a419b8b0b2c965d8a461c54b043a21f44d980c300be41ea06ac21d10fa152c28389b30256030c02f86d11bd6205c02e86330c5e03547ea802b16c108762a589b30256230c3af9281105e08741ba48c3936604ac7ff89b30256030c283854b00be3db40e8884b1bd6396432e87b119d243a435d8ac316162acc5768c971a41152e4d9812b0186017c67888c310fe30f472e884f1932006c1d68c0d172e159470588170d764d7cb018da114b22b0c77e8a6915b65d245554507936604ac85b85070186017cb2189b3025638dc3af90b70a0e152c700862c8a9726cc09585071c6e152c00690b7043a006c015875f2c0616ac40b8da103462eaa2a5c75f216e003c2a5862d09c63d1210ec9b3043a04aa71bc507216a397471b8850a22300ac72e96b6a16b141c4d9812b0186017c70590b52d3a003a85ac507018626cc02f8e0b2e6d2c8e1b48b228a0f030c4d9812b216a200c29a800f0dba141c428805f118651b472a50b5818626cc095805f0ece54bc283884b104e26cc095875f0ece2144b5b83f30a6a023c90494e9102d141e4d9812b0186158440187670ebe1f6472e8291109e209c28389b30186411e02f952e9007411cbd890b5100543de2718ecca08f16344049735007242dca8449b39366488a5bfc131051a0c841fa49b3936658b472049b3a46a)) (q (ReplayFast.packedGroup 6 0x446139834d01862b4c2468401022218ec570887718b1044652c805f15ee1494576874f04e62a7c246840b081a10041a680c315a604440f7837f045629c41b582f12e062b0c2d788c323520eb4648832291871af420080c315a621545088a0b1b2a23f44b092b1190e1f7c2bd886f1142231432e89e71e921fc2115c3410455149654f848d08161034139834d01862b4c52c834102220dfc309805f15ee1b943b58d4b19ea29c457083c505be18ec6658d19100601845088a0b037606d4843893112c22b0c2d78f2900d223f43639767113223bc462852522cd1236139834d14b2017c57b81ef153e0d0441c8613091a29c41e282df23f224ec61a892f1b720c2c0df806115da1dac8438cf52c823462246c273069a030c569811114b22a7c309805f15ee0dac6a582f1091a20cc5768ae10e9218ec46183df24720c94b86898a91870bc4061802b0a92230c1d683250646262e03d92e527ed230e35e81ef068221045088a17137e365445590691ac2321c22384450af605ac844434d94b2017c57b81ef153e0d041398b0b27720d343b58507260a29c2283cb3323f10d369dc82731616296402f8af7153e044457686bd254e1fac3f6850714e20bc41b5834d15a6230c561898b075a0c94191970d00f64b94b0c89a980725aba4c5c6410b5e5edc420866b142224cebce88c491870bc480190fc8a0f0d0416f85068223017c0888b0b0c26230c570848d19ea1dac2bf48c380be5cac49d8c3502222c2c0618ad304e61d6e54f8a890d4f0ed45f5434dae0604aa088c27315123cdc538836b10aa2a7c1da88390c26017c05494ef0d222a2454f840914b22bdcb9582e7068207bc6a0893b127a1fac3f6894712ba0e2c088844684e72a7c02f8b0925ea29641398a711b4e4c14910887110fa2a245858ae105ce0d043ad865d0cc20294569427396124bd417e827310e254bc16f8b0904e621f457088711616017c3538ad30cc24bd452c8a9f069a1d6e5858af72772530439dcd9916ed1a9e309812b0ba21a9c25b93f084e72c2497a8a59153e0d3417e861300be2bdc418882d1e4e1d24576857f05be07bc35e81bf06fe09cc5a7849115a61cec53685af158636dc8ce89c90182321c2648cde8e771964584473794e20b7c89b893b130e27b435e8aff1f162bb2399c3f31c691ad601880330fdd1a9e30580530ba6021c2b64507837e1a9a231caff00a61afcbdc8ad2886b0b7c0df8e5a84570f1416f8dc680bf17fc0c4805f01862b4c115875f0ece1d6c5768a59086a2c24231887910ee2a7c57083410c76141c54485131422264449896b913b22b0c9248a708a0f205c96b82dd14e206fc2834463886a2c24115876714b21d7c57687490312017c2ff8cbb1d6629c457f833b037e5a144e28937178a4ff4544443584561d9c52c875f15da17fc3ad87490312017c0618ad3156621c437f8cbb1d66205c78a8a8926be20c485d8a7115fe5dac2008cc9066e2a7c0df86bf13b25bf46c98d0b125a124424f849515861edc4a28f9f001e545c0c68f5a8457062402f85ff045609f6438882c845717fc41695dd260a29c416f8b090312017c0618ad310f22a7c19c887715c218ec1e288030366332c030822b14b206fc576854b1c822eaa115d30514e20b7c0c4805f01862b4c2ff86d11bb620cc85d882d19ea2bb452c8337153e21c457081bf161218ec28341898eca233404a8105814242da02fcb0b0bfe2acc0c48cbb260a1d7c3ad8aed24922b0c02f84a110fe21f454f8ae11b222b4c773881700a639a46f59209288a26e202fc189260a1d7c58485ff246229643ad8cbb16162b0c02f8a9f2772222c1a081050c822b4c337822b0bc62a2439982e7076a3f9461a906f249504169188a59153e0d0458492d715124134289405f958617fc0c49231003e4c143af82fd15662c2c21e912915c2526413e81050832288402f8a8884fb17fc91893050ebe4ec41b58cbb0bd2037c07084e50e6e138c399807b241209f2082cab3158606248948ae1293217fc91893050ebe4ec457684a11612007c3a48cbb06d62c2c05080a3086a5ae42e285cd15a62034030805f01c60414231832b036618bc83b8bbc886b028c4c6899117e6284442e885b107a19747e087df0f623bc42f18ebd2b721cdc5f6418994e21ad46ed8a59067617fc1b8888919d230245848b0b2a2a10d4200873b17c22b8409e8ad30c76230a09ec5ff06e220cc3ad88891812062409e94fb2aee5114ac085d104ca0544a7887d4918717fc419875b11122bb40df833b16120b7c46190530619230e499893116f62844b42883d15fe1ec4abb84e31a7d200e64983088e772c245858f3714b20cec00f8371087a0b7c5598ac300be2b4c320920d15c2220c0c1903308da01841d697ac886b17fc35a837111122bb46048b0914e20b7c5598b0b1fca26f4497873b079a4ed421a81e31066296400f8ce90eb606fcb42830d15fe0184abb919d01c6037c503814d287110d661a90cb17fe2b0c02f84a115a619042d792630b96261c3de84348e7730d4865892f061220fc420830b0372156c8fe812100c222d44c38e41169a2b0a35aca9f0e7617fc5858ddb10665454a7d875b2cf6511435a475ba16e1cbc892473b94e22a7c19c93b905be2c2c2ff837314b21cec40a86d90da21b7485b8aed014206fc2f385e90d4e) (ReplayFast.packedGroup 6 0x2c1c5768b35162a1d6452c84890166214206fc2df14e20b741f58b07297628f46b78ae105be29c41f582dd2976338c045856d01064b4458589f917e6037c3a4813b15a61984b4582f505f2310462542f9a41e2cd209dc56d10722c1c4288c410275037e58382df14e20fac16e8ce301160c8c0d9880f10a21ec46208edc818f203441e85bd0ded027e3ac8b2880f750fca34405f883e3a8442f4059846a052a00ac5ff018e2c2c03d805f00b204ac5698ac3002a2acc57b809f10fe21f454f93b915c24a8c6c88a1f09420be449e8aed14e22e9c910972a813f031c585807b00b22b0c02f812b15a616bc57b809f106e0cdc1b9836b06e2296454f81ef0e6d027e3a4807b00b22b0c02f812b15a616bc00a8af71062447465d809e818f01ec02c8ac300be04ac56985af002a2bdc438882d1062447465d8749013f0dc487d8a6c80f701ec9828a71196257741b8809f05be037a050c2df015501ee02c8ac3002a2acc02f8af702562b4c58486410b5e01ec3b68aed01560b7416f874d14e101ee05080c721762a7c02c8ac3002a2acc02f8af702562b4c5848a59003e1ddc2928a7106d6037c1738a892f1e00ac03d911281bf017c57b801515660164561812b15a62c240638a9f14b21494538836b068207bc00f85af01be469c4c68b4713d65cac35d92d681bf017c02c812b15a62b0c32080a900c20c04b0f80de8a4b0d0432085af078a0b7c68c8e97100628440388069132223f494986c72075031e43b86790bc64cc460c40a181422c2c3a4805f00b204ac5698ac3161219042d78af70152031c54482e7083214948948ae10cc2217450f8a1d13221c02292cb0b2a2a553c3b68a1121022bb2063c0c714e20b7c1b88b0b00be01640958ad315862c2432085af002a2bdc054852515c2032c8c18a59003e2c8436981ef067659eca698097259a24ec5ff87018602171a292c88318090be616f8b0b15a6032c3308a5910ba0cec39d40c786fe0dc421e8b0b00be01640958ad315862c24320801515660bf489482f107aa2b841928a2100f701eca4f92d681432c2c3a4805f00b204ac5698ac3161219042d7801515662a7c04f8a7106d64ee406380a129825edc9b28a1d075a2a244be82f11f1a0c94b8680e500f63b54a8682571e21028602f801515660164561812b15a616bc58486410e922a7c9dc80c715ee2c2c04f8a710cba19a433585e7012e028450d92d71512584417c87ed11890be662496110e42282a063cb0b15ee2bfcac394dd1a763cf495d8cb5143a132c1e49201035d027e54f8b0b00be01640958ad315862c2432085af15ee3464508893d1b55016600a805f15ee182c9248a711366027c54f833900b22b4c061962116164ee40638151225a2bb425186bd2d3e2d0c4df82751611016602c80c79366005402f9027196203047204059813e2a7c4d98491249229c4305805f0e92016458580c706e61db488e8bb915da21c458483c52cae0be457f40c780b22c2c3a48617013e26cc9248a710c16005402f8777097a12d43858701018e2b844dc8aff0a4a003c40b8af9035a244c3d440c790ee031a4dcca59153e2ccc584887113712cce57b81ef06720f1431d8841164728444f7d027127a271604b92cc93732bdc3628a5903de2a7c19c82df156626e49f6884d127624fc49e8a89075a251c4e6895d2a423f5cb43951707125344b1484cb0af603b41228b30818f26cc25e80c68bbb19e42f140c78c1620c44d9801500be177406390268cfb1b144f693968bbb1acc35c867d0b51016604f89b32492182c00a805f153e21545389027012e01642ee865d0cc22c242f18ae1194e160c43e86ae813f26cc924805f0c1600541b892e7161620cc5f0874915c2027c3b684b5225a545459085251d7d26e654f8a5915ee07bcb9591f9277221c49f694ea9367182c2e8498ba3b22a7a461d17b153d0be604f922300be00542928a1b15da409c05182730fbe370c54f860b00be2bdc585888b254e447452c409f8c161adc17c9621013d0be61b88cb084e7423c139409fa5ce2c2c00a805f17c22b8417c809f002a017c2928a1b102d149605090271f3d0be658484a329e6561c56981118c7636fa04fc05f002a182c9738be1102a027c2e8908f022209ce50391f50f4d044677590110bc5027e02f80150c16027c1b8860b20460be400785412e7a174c2e886331c9e409c2588b13073a02f4be5409f93de382a00ac111013e2b4c02f812b06e226dc576924914e22bdc3098015069a09ca246c64f10790d3616f86bd06761d3c7e24015813e2b4c02f812b249229c416f811106e2017c04f8ad3025626dc57680c3161613a457b80a9002a09ce92c8a58802b28744e4893b121e07bc19d874f04e607b4ad6916f0029027e0888c0502220dc404f8ed715d9027e088887f1612220c570863b013e0dc430980a900be2bdc7118b0b05be10f435e92f514b20cec3a781bf10060f2c1e6834d137a30d449789871aaa45ac7ab97be869b1d3c0f7890f1276272450e821322de07b4ad6959884e707bc19d874f19f1027e08883710c26388c5858a71013e017c57b89b5224e2bb457086bd0cc2123454482f107aa4ec430b827325ca5d441a6448d9e7e16bcb818ac2869b0f5476a8427020d067e0cf820284e742fc1938a8901123f4479f4111a5ea0442115c63b15c1)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a409988292cc5049e2d68eb50f62057c093817513fe09743cd803f0b2a19741ca8a1513624cba237c687030230ca16ac7cb0f921b4c9fa8e7d08de3e9416a9155055654a43d74181802a1d34200868701e603e404087cb21fe1f24369870b2a5e4fd4396818111065bfc41587208e5b4fd43ac872d024e05d41d289ff16ce09743cf803f09be136a3acc2d522aa0aac01e803907461ebc3478d0326e11d3634380350bf61c04200868701e603e439dc76b0f8e1ec436989b5105a117444190410e7639f465691f316cd1cee39d8a808e033c8c3e490ff0d0e1cdc07c80810f8e1ec438047379106180c390c1811d251c065848a7114b22bdc5698ae103de0cec74485f1142227bc2e846878f8e03cc07c93b916122a7c5858af7002a29c452c8a4503de141a292d4a5162109965848b0b002a29c451e93b9153e3fec56140f381f203cc38080f30f8e0204132872101f21ec471e876b002a45fc5848af7148a3ad45618687191629c452c8a9f0a4a2b4a343ca69146a2a5c03786868e0320cc41688790a0700541ba42db9e2e178a079c7c70102099439080f90da617ecbe085ff102e38f457b8ac305b62094380850316ce03cc68194468a07291428d40f38da6205c3808f171c7a1f1c0408eb521fe1ec417b8b67170a10c40798fa5090a1f7c3cd84910bd62c241d38097075a211c508899111ca36542e28503101a3582380c0810f921b4c01e87fd19ba56547d2976b090e466216dc08104ca17fc71e87cb05b61b4c40b87c7267a1c0417b82031c7e10bc3fe825d057d1c8679180810f921b4c40b85f10ba2409c25a805b001e2be40d6939512261eba132c26523d621dc87f8db30e421844793867926e51c8607c91eb10ee17dc8bf40f981f22d045d380150f8e020465682f101f238f4380c51b0b7b33ec51683471491146e584851195c22a2451e8a9f2a4214164518ad284cb21dc1328431085e3aa2132c87710d621a43fe867e83532b1c55c8a7d14622a4c4518aba825b37ac772800e81f31b4c96b90ff0f9203e4045812d06ca2ecc1958711244504b607c90ff0f8e04b444585f11f8e1c2c2e8412d8116440207cc7c701021ec4369812d03521db407c422f8c822b0a0d4c22f11165cec0d4882e845f08bc1b481d90a221844769412d8f8e2c243e48bb306ca099416e87c701021f2c87f87b10a0a1db4386832b00c204b4b7f88831d6a146a282cbb306ca20bc41988831d6a20f45088a0b17e62c2caf58ba70bfe3b5c28297c100c20cac0d987010e6e16f439093b70cc22b3a39bca510cc2293a390c1ef0b791c0651a8661146516f649e8911068e0854056833084cb1f1c04087c90f621b4cbc681a9219e20bc1328bb311060c9475a8cb28a3720f450889910a0a2fdc9f145059d6a20f45058bf314222644af5914f234e2b4a132d78d045f5d840d4c36501f32c2407c8f1b158503e641e8c9514210206061851b0a0a020413281a901f208ba1d0c40108d909960d485bd018602043e385050a361ec436980f91bd65524007927f0cba1c041d08265160d0e8625783a08e0327ec4fc8c3517e620f4af582d9a6a62b9a132cec3103503e636982d901f106a604086d30352150493f84e31c9e09949ab41a98da603e640b9549240d0206061851b0a0a53343e587010f921f1c921808103524f02040c7cb0a361c8416c870121fe1b4c3a6800f01f2020431785d30bb6489c63f47218f8e146c3d887210e6e1d645868a8b14e62b144018a3e8eb31b4c3d887c70186146c28287370e021d7c41b87590e77549c39d8a8f1592290c52f8a7706a601bc984473ba082554439d95f114c2353c0378a11132224c42e68bc326051d6628d87010da61f2c3af875921fe547401f80f52c4520de5408a6915ca28d455d880380de5c723acc53f0fee586c59f47378e421cda3a6c53f19d51cde00a8b0681bf486406f472194e2030c3e387010a361c84a938a8d1622568c19f881f13f22fcc5a3885b1e3a1f7c0f294528e43141428d87b10e4229f4540833f1b951c86282873715c11c063e385050a3643fc3d887010e422c245708a8914e21cde8288ac28e432c2457b8a8914e24bec5088c631a5628f404392e32cea206a380c0c30a0a146c5858b07151229c411780210eda3292282d0ff2c0619bc282862f0a82581a282c7010e42146c06190ff0f921f1c337961d0c5e049c9c488870cde18bc00680c32a921cdc85c85f92e7a178c358850529720db4a9747378bce17ac2fa84e68e43030c28d87212c0614fc3cc8737007e5524609952e8e7735b45144737ac061f2c9c942d98a8212d416c47218e42003c337927e8e431c8487f4701a1fe1c04390c0f92a751c063e586d30e02003c93f85411412547c095875f2f0e4d5a380d53b0f961f243698b13275604ac3af81a9102d146e87f80fb0a3516f63e38b088a3718cc2a0837396ce32b217cc363270104ee0c1860f0d61037e01f87f719c102ce2fa8e8080ff0b7c53883eb22860b7c53882dd07d60c8c0d98ce300c22c1c4078ae101be2b0c05989fb17fe441c31b8ad310a21ec4147807f1aea2bb40e98b790fa25e44066407f960e01fc5768b150eb2036452c407f8e922c1c0e981d918822964042807f0ea61d7400d800f15ee146c55940b3960e0b7416f8a7107d60c8c40d881f01660764a8940b387d6) (ReplayFast.packedGroup 6 0x31043e8808b29be5bcc40b4e378c7657522ccc65f0c72166434d4e358cf24e2270ac02d0fa24c92700c8cd0bfa028c7f885e29bd7219c434842f1e2d376e50f8c6329e9373e5699593030129d60eb82369437286c6e7887d1106005400e8b412446440403084971bb61214260802b005a452c763930b2b762ebc81391950cba50cc6f587672a3a07f45e094f3046e46dc4ab83a715124d7c7009763143e28744988c35289629d47db8aa29c032c449848a769bd7488c6ed84852202005450d84c100564c2cadd90271b9e2d045858883175e488c2428375291a1cbcabb95149bb7005488085f726d617a433d8bbe9b9f00542fb8dcf1c823f1c50d8015206a12147b4901d00561cbc98597ef102d36fe3978dbe9ba72efcba184c10ba9286e2fb80151436373e9b585e91b8b19ec5df91009437005450d8dc49b8f32fc2268a1c9b8b488c80e9100943717dc50d927d24124404a50800e943717dc50d85d09b7f138ca364a1b802a3da42428563241236fc33b8a1b102d36fe2fb9631224e2ebcad391149b570b7c2078fdf1671368e36c95769b3304c41d34937927a2dda221c3af126e250c455830b1ac640dc2214d938c8e22e26c7c6790d65305e409893720ad17669f885d901a2305a63ed68d086631f44008746932b1af42508921932a248219dc33b068e28a26c5c641235934ce1de87bb10892ae6519806f15712496362859f83de5f1224cca11143e3a7c45b444d937a1bdc248922285370f1435f816d289e2ce45088a13142e26fc49890d913aa22ac37b93c503723b2496a844d1246249414d89171126126423c8d330b3d35ee78b937d1baa00fa6b8c4131d3935be32893269adb13549ce4d3f8e4e0a9c3914d3b88264d42690d2611081344e0a890349a1f17c498c4d0b8f7639fc8e490c71acd33ee3238ea499f30b7c623930699eb31f43a24cf191e2459a675c99111fa0ba48d643018c820c02670c7830c4133761748d709997190418089fa820b17a42f180a3020a3d1265dc4b70ba932ce3308f6a82a732cc0a9872c996757dc0a98106996317b427285e280a32fcc42e93f9118205040284cad99461fac8cd48af89421d5c406926d1a4606fc0e081b9169a22bc45a855b0aaa173427b806f0025329e8dc8172992f0cfc16f916e992b1fac5f44c9385be0cfc1e68e99264d3246207956e991f19ac209885c991721f48ea4c7980de3a5a62cc5fb1ffe1374441975d00360dbc8c64c5390fa116a618c60318613066774800e980b180c89392232c6243542b189b897db181c7aa4bdb8ebe405a5eac76501292f0e44191d497731374ae541dd89765da42d58c8f0e3600b40ee4ba38daa003a309c6132d992e5e7bf9752972b16a401d8585270d29160dc8a4521912e462be829d11812e2e904832896df17ec62f801b1ffe36843b284dd2eba1aac9b540338b5e188c31093db01de00cc2974b6b8eae55345b2cb911de52d8633d80a329292d561b6947096671954594c06d1a392be68b4975f16b92b3e208885a9517199c8dc869c94db199c93a430197fe0c048d34a6185ca01a41864a45901a20446aa490b921607da24cd01f0df21bdc0dc849894431b6c36e95ba94371cbc9394a09a1fe312a11ac23521bd27fe1738899112a231420a9398937316a42c186770bc526d643888689367424c2e3498f8b5e00445088a151322239448889b1234e1714a3f806100ce124c1938fb9250d0b161ac82c492271a444c745078672141a43bc8552f6d21ae0368b6e90bf030c57c4847a0f22a1241bc8392a8120a617e97d890070ce463c475982ae5faa19ad2090669128e25180168e9b00345ca473b8ea62e2a39bc6c5226504363fa8d8e81fb5dc40294083a736014a007c083001d03de07b800e812703f4007407980f2003a03ec07d001d017602e800e80b7016c007405580aa003a020c041001d002e0058092820f002c083409180160432004c0090121042e004810a8e5b002408340a78012029a390cae1179e2a7a380c4d90bfa1792343c9ed15fd19ce7d8881c8b2b18dcb26446f8b5e18fc24e8dec84831f1c1208b08872b0d3c0c0424181e61ec43e3808101f20b541208eb50eda577441e8a1113222b0c51e8ad3234e01bc53842418f8e2c2407c80f30bee1db4aee824116d60dcc9af976d0f8e30ccbb08b0b066e1ec487493e11fbe20fa120c0f30eda17dc16a976d0f8e30ccbb08b0b066e577407c87c90f621b4c1ca8717036611bc5388241195911be53a8ac70a4a504416f8d0e84830b741208a9e872b17dc25f800b090a4dac6d185e885ab03cc3b680810f921b4c79195dd0be2174425a902705aa3294880901d177e19eca0742d5902e446c57c4181802a28f2093c061234d03ce0938f2301f203cc34381270ed617ec76b8035105a115439d41759106399a093c1270d0e1f1c04080f921fe1f240ba873715ee2c2400a8a7114b228f45618ad3067601bc16f8bd5234d05d63e38b0901e61f1c093808101f21ec48208b0b02ea060442e8a1f143a24f461a82d514d22b7452882df1ef90b567448ad2830302042f885d10e165b8c33941759d6a296441e8a711422282c49e8bf310ba0b7c19d8b77235d049e34380f30f8e020407c87cb21fe1f2436984010e021d3400a818108de53349fa8e7d0eb23e94aca952900161214048812705aa)) (q (ReplayFast.packedGroup 6 0x18c3ef8b0b136a1004715887116821d246f58f1715120a542158a9f02a22a543b58ab3024a00540c08aff14b22b842de801102da1b1472682e72d0e07bc49d893f128213244a388a711ce085405c80bb0366025c04d809900c2133412281b5071229c42f483ad2c8904960928af682a32c2c03187df136a38ac78b842b153e00540928e391616018c3ef89b51c563c5c21588711bd62a2402981510ee2058c42590f3109d058e2de8ac315ee296456985af0b3d054603187df161626d47158f17055e0ae421588711bd604945a080530e9200743bb805702a20da411981b315862acc5768e39177a270c454907c824b1d9455980630fbe2c2c7158f17242621c46f58a89153e0b9c03187df161626d47158f17242621c46f597a7024a36fc63e86db102a3c1c3af80532d5604243b38da70b7a2a24200865d16822b4c0b1806113e24f0caa2882b23ca025c84a83ad03022bfc52c8ae1158600440b685af0c6e02e44728f8882c7018c3ef8b0b136a38ac78b921310e237acbd381251b7e31f436d88150ebe3c1c3b38da70b7a2d040b494e9001e058a0b4c0630fbe2c2c7158f17242621c40928dbf0ece369c2de8b41105642540b1c18114b22b84561801102da18dc2d789b2824b018c3ef8b0b1c563c5c90988711bd61d943b3875f26be04920a8c8711ed904965a080152f6a0dd4486410380fa036a031c0630766040c3af806315da2bfc58486bf0faa0544a7987670d3e1d243f487e703022acc52c8011024a499c7798d53037a12845618d130be22b842ea844d00c2238c50e83471d3e02ec460816911690496081875f00c62c243ea815129e6270c5bd89751426049441e92232c81049603181030ece296434f8ab3030200443af8aed0faa1d24689866f26d62b0c264902080c72bfc58481030ece2964081875f25061a7c5598063024a040c3af94f303021d7c3a480110fbe4b4c5448b410e3a2bb45698ae102c62b0c20b81b704860aa46878a712d0a558c4a289ba882f18ec2cd865f0a5215ec27a8971186a25f44e98d81108906de5a08ae102c62b0c31d87df25a62a2442a87f313ca00dc0db89bb1416499c6a98845037a0efc45e41b78fbe4b4c54480eb16822b84331863b128a2584312878d2b7e3b72092c06302061d7ca7987670d3e1d2457686bf16161fa43f38181156629645698125036e2dec509883d0c82286c56141b7ad0a3bcc53884a1224e180c561412595da53cc570863b1d12198474c8ebf142a26fc0de89b11aa629b47968b5c81cf180c893406396122a7c081875f082e2d0457687490d3e1d9c57f86bf29e606045598a5915a62c2c1ac801121ba1fa43f3898f1422282c50a89bf17e6499c7798d53191e39ac0db81bd092a231445a88990792191c0b380e700c604924c7cb411616060441e92c924c6191c322889f16b622d446a8b2f1cd6058450f88e500ed105e57f81030ebe53cc3b3869f053706045848ab314b22bb45698a9f15c20d640b680110d7e058c744863b1586284450a88e5136202e47d5869c8207060434f8ab32b0e2c2c5a08ae11612030c569863b15fe2bdc36287e30e921f7c20b8a9f02da0d0c081820900221ddc14d837f1bd6209c4a48ac3131e16bc43587b90f761e0c4d98ceb113e2674678498f8c762b0c41e85af14224d749a382dd131d2526a488e5a85372a7c63281808207060454f834316822b840b680c315a618ec57f80150e9229643b694f315da0a6c41e851b14e2040c5088a15170a0bc41b485f1137e26c4933869d036619746398326882f2bdc34f8ab32b0e2c2c0618ad315fe1b143a487df25a621e454482e7082e29643b6836f29e62bb45d8890d98562b0a20bc7df2b0e2c2c9698a8905ce10f457b80c315a62bfc36287e30fca2acc0c08b09002207bc1a38b230f721eec3c289490be22b0c2d78d4313d6105c4869599042d25263ef958716164b4c54480c315a62bdc57f87e3002a4c645389025158617444f789492ac656fc20a80e916b53b762f8931914e12c8e55987df2b0e2c2c9698a8915fe2bdc3628181068e07bc008843d16822b8458480c315a618ec3f187e51dba16bc56185f1263229c49da85d11646211276ec2e71a8623f44f58417142224344608845042e248c1de82ca8d3f1d243ef87650ed61dc4ac38e39161253cc576801515fe2c2c52c8af700361f943f180c316822b4c0f7869f25a62a249288a710bf64c6234fcae10c7606042748a9f107a05b45088a15137e36544d886f7190e12442648477099e17ec28c896f0b2e2284331869e9d7f53cc57f8b0924aa499a70bce1713f13af650089f9139a2fcc9948eec9d6721f432c4ea98bee4dac2f4867b2e85152e3af854a9d4b1f7cac384e31ee13a8e1dd93069d3b1d7c7b34e99935e284450f8841107a09ec53686612c693a5e41c85f10bee5902734c6d9102e482406a854109c639a426d4b839706477c31786330b1600fa5c1c10117053a4e3a9915c9cff13a439e4e6b991e399e46091731fdd396e2f88e5b207256ec2e94e5b8be2488c25d84b5204e174cbf793c08f0f1e1c193458380ea0004a8141dd89761dac30385210a3a160c0ee4e5996ce4f023c3c787241131366268c4101160fcc2eb8711096a2e2a626ce5b1cb231345d1c6d71745396e2eb8e59897a5ada728c8152eee482271fc2f1193a) (ReplayFast.packedGroup 6 0x13ce1a689c8893301f42e9446385e204b412f8b632a1910d6441904088671ea43d6858d0a85069e3a181a7274d0ae61d193832d5e0ae43a041dd910630ea01acbd903ba00d4445441786d23b4a0eecbd9136e222c1b2836f003607721a9c4910b2e148218ec6d121bd0bae007832485371cfc27285e710de0564b7c424393225a6a065c27d10e238ac4da97a7190a176c67a406380c62bfc05c8b0b04861f7c0658b0914e2030c5698b4115c218ec0c0833d05362a7c1e2816d1a32348450a84011362454a14dc0c315a60604969887915123f1c8618ac28487018c05c8b0b04021f7c57f80cb1612030c5698b4115c218ec0c0824315120a6c200886f0cba0bac4d68c3512fa38a4576831d158620f42d78ce0863b0bc461685f1102e0c741a942eb83022d045708201055b367454f429b830202e458580c315a62d0457087df00c62bfc0658b090c76080454f824315120bc41a1816d0536204417582ad0f721eeca7987831a420eb41e497a5116a296418d8af70fc61f940f788c10136198c199862112c62502156c16d0c7620f450b88ab088e112c1e383c9053a0ab432f85291f010ab631d883d142a26c4505896102da0ab4331869c855b22ec9f588f101de189a14dc18101722c2c0618ad316822b843ef806315fe032c584863b04022a7c1218a8905e20d0c0b682ad088e0eb420b85af102e2b0c616835306d248bca79829b14b220f4afd8a11126e2bda20bc06301722c2c1008a9f03022d04570816d0fbe2bfc0658b0906860ab4225829d088e0f241e380c315a618ec20b865f0cc6230401b88b513ca1ee43f986c526b9105e0c0806301722c2c1008a9f06861f7c57f80cb16122d04570816d055a111c1d680c315a618ec1218a890d3a26b461a841729e620f220bc2f101862b4c18d8af725ae0d4c56185af13d90d4e2f88ba30baa1c24194431b85e24f02156c18115fe02e45858b4115c21f7c03180cb1612030c569863b0402090c54482f1153e0d0c4ae895b127a30d47148aed17d60eb4bd28a5916ee4f0457b4243953e0b9ca9083b525b2256c61a89472a6a210a100c3651f9507de54f83430a35032e0618ad310e238ac4da97a7105a20bc19b80cb19aa0a141b48a9f151210cc52c82b91f8e176c56187450b5e04964928af6819729c44da8e2b10e22d0457080c3002a37ac78b8fc708562b0c6018a9e8173058c584805315a621540c0806324b62b8433081f7158618dc05c80cb14e2335414289ab151102e60fb958700c61f7c05c8c9b190102e60b18b0900c6561c92d8ae100a62b4c0fb8ac30c6e16bc33087df21ee02e4544828516ce29c49e081248173060452c834724b6005417389ab19aa323405c97b483ef058c584805315a62154031958724b62b843308aff0fce1fa40c080151f8e30b4652887f066e006c1ba8a9f2ec657ec1428a1f144628945598a89127a26c44558fb305ce27d48b29798836f3e0c6b5416382c62b0c0c081b714e201bc57f82df03ee42b456985af29f2469c3c08d1683ef060419e82df00de20e454493b52a0a3a8c20c89311fc506de0b18ac31072215457f80152b0e018c3ef81b70da237bc0f281f7153e4ee410090ad05e22b4cbc685af0c825d8477c831b25d25e1c15c8cc7074e4a8c42e90b915c219748a4420183020d0c42a93b915124bb41738a0d076a24f47f141f78fbe561c03181b70da237bc0f2816303020054614836515c248dc752920927762964100834700720ab415c818708d20eb41ea8fed151228441738419127a0cb20dbcaff15da1afc17e816315860054ac38b6f156612840db808f06d2463456985f71d2e16bc5709639122603320dbcaed02c62b0c00a958716de2acc250818115fe1afc41c94f300c6296467480110dee26ec4e18b7b17e625d450984f31a9e13245708c332ec619749b541b5986a46a20ccd68514b1058e42a80632b0e058c54f8c3115c220e457f87e70fd2060400a8c2d0be2299c19b836514b23164538849905be2acc498893d1d36459445b88c1142a30d44d88fe510ae3ebc45a83cb1f31058e41c80152b0e215403187df087a058c53885f1105a222c87b8b6f24124f0450d41638be206041a783c5087a2bfc3f488552b0e1c740b182092772083413a850700d624c40cc81f71b5624240d74163887a018c41982fd0a05054636d86dd001d02e60d98ef880c702e4ac3816302a2018c0da8a9f00a62b4c3b2875f15da1d9c3a48aff14b21afc50d8ae10cc217c45e48a71086a5b2c3d88a1f1d1a57aa0dac16302a202e4ac387650ebe286c05c95870ece29640c083590eca2acc008843d02c60544031805315a62b84330816d2ec6287c4729053017505a6301887d106243d442785d908b5058e57f80b900c6014c56985af1586204440695870eca2acc3af8aed0ece1d243f487e70302296400885f102c629c40df83531b6e243c49d821522ca079c6a341638172018c0298ad32b0e1d943af85af1586286c5708661030217c43b38a590b6a16dc4068aed0e920a145448bc9153e26ac6b5863d0c72287c91191db137e39d20a8c16300c6054453882850199058e57f80b91586561c3af8aed0eca1d9c03180530e921afc0c08ad314b22acc4c38bb1002212844b887b70f6a118cb1c856f0c863d920a8c0b92b0e1d9c3af87651586049600a97808173))) (q (q (ReplayFast.packedGroup 6 0x30d497d83bb1082156c0188279128e24bc17083571d36227c45e865723fe23c448f8d2b03724c344fc80f117e64542187c6c1130d09be1708031186a0eec42092fb0ab60b0c4c382790d2224bc18585bf0cae01260188c3525f609e41dd88410ab6244c6c94031925e0b841dd830f1c5e251c61a92fb1082156c09080310dca0124137889f23fe23c446a833d06ae261c3c48389071e0504022893701e10cf661a83bb10824bec2ad892f05c20c3c01886e5024209bc8ff8049035e00844a38b0f130e10643c4956284df24bc1dd8e2f067e30d401082e1128e41b40d78419161d012649782e107760c3c61a884102424bec71789470b7e012420e826f20da0e3c0a0861d01e223bc469833c883b01242df81210ab6227c46a833c806324bc17083bb061e30d442081211c5e00c42df8049083a0cf619e8074883b30d41dd884125f6156c0d7894705c2233c46a88eb113e432c137906d15e60e3c20e861d01e100c649782e107760c3c61a884102424bec2ad8e2f0042261c018835700ca2bbc89196d480630b8461a92fb1de21dfc49783bb061e38bc01082fd006255f45774937a35201d2018cc350776210409092fb0ab6251c17090cb2192227c45e88f111aa247c2c1930d0c8230d494a83bb10824bec4a382e10b7e01a44c380f10282558ca6c80311e55244e61a83bb1082191c97d855b128e0b8449b8940835f30d41dd80c3035e243e5698689a3522b0a0d7c92f186a243c34489251ab60eec4208c5525f6156c5e28279004e277445c86910b76195c54f81af12261f024a0c2c3130d24960108b068d1300843448b0690d319e443d97df10d11b3643d87f510cd1a2648786890d9a21a643d933d253200fa366c6cd15fd1a26487887b0d111b3619f892f178a030c56981af986a0eec97d88410c8e06bc2ad894707760b843668937130d1b3636687bb1249219e43493ff10cd24964a38fbd0f12249249bc61d1e720644adf490f8186243a492cf5b071d244e49783bb05c20d4469791fd2af1243e61a890e8043008461a83b31682243a161c279286e0b0a010c02116150ece01083b2921f2b847b98ad2921b24fc4e694d115fd19461b78ed280430dc40108603125e0eec170890d1f590cee17e833b20a900864a3892f186a0eec97d88410ab600848658d4d15c206045f58651117a227c48f88f11cbe106419e9563178a42bc1358031806203c2010c83910aa0dc457680210eda299a486c33d03010dc61b88c35107259046e843958ebe30ca1b8cac3072a2434095892f06e2220c17083bb105e1d9c0c0905714b10dc61dd82e1066e0dbc1b88bc50616243c0d9806f146e1d7c3688cf31786244a1cac395153d244e5d5800d2e29243e1dd82e106162f1417e89f31f9e529a486cad3158630d41dd91a8921320cc2e983371d1d0e56170892f07760e542e0cac30b8206021cac2e1077624bc82983950615200e030880285871bb4161447b88f6403a472c647264d238e5ad854f0ab2172e8b385ca90ef12b495e85d4908b3b940074843876a4c9a415c49126251e360808b7c8f0317f428c852109ba005a3a7ce1d17ba056c05347458e264d2c3ed45958cc61652294c6c305da27aa283c89f117223c444c847922cd13ee08d811f0175134e3dc8d0a851b0a3486643998da65d4c1cc85f119a6205a21acf9d0c66487c5c140b98172059e4f18b6e817310d4079816715862c2c54f812b002a2b4c584864126ca2a2426980b9057a0eb443b44d396162bdc52c92a715d9059e0798ac3161610d454f812b14b22bb40c08ad316122bdc3a796c10d7a0d6433586690c82134c27d88c1116a4ee40b344fb83da1fb420889ca89a71ef492a969482cf059c1e48d20886b44a41b280f3161610d43a487650256267c5618ae11d6a3e545848a5915da06045698af72d8616bc35e96c5170e26b44e48a1d14da3cb40f6930116b910d61b28d9e81e708b498e8b0b0e8a08b43f2888301e62c2c4218ac28867373c57040f3845a03cc219812b215a10d45444433845a10cc079c6d30ed60d9491b84d301e61c5438981db097212bca498bb30a0e00ba269c76b06ca48dc2ec8889283a135c27d852918f510ce219822d2e721dac62c4435a08210d48ea44338ed603cc369871508661c4a116c4d3045a00541ba97790a3d08b6585822d0172134c00a801b0a3e1e343c08a5927722bfc57b84c910b607bc6cb8c688f1b1dac368941e8a3f222c3f2422d802a006c3c6822d0ed61e3436980150b7a006c585860d1be213743a18f710a3e17940f287df012e4bda3c6c6d301e61dac38a871303b6074c41584b9005e12bca61878d07be03dc62b478d89a61e32415c12b23de53fa3c6ca8902562c2454f83b52e562b0c56981b512751e062fd851f0bc510ce4d384b9095e10ca269cb0b09a61e04561876b0f1a20ac421c0b915c2210c4c88dce9087287c7e0885890571b4c80a87c7134e1c4cb7787ac8fcb1dac613478d8ed63ff23c0c4d3208d1d16856951489a71dac142874509a6014a3a2c2850ed61a7c3a286d119aa2c2c05c8a892c6e5d6457b4745a8da5cfc3b58d4b003617ec26a975c8d3f1b4c80a87c71efe1c4c8f784b9095e00f48f384328bb34ea49044597896a0dca2b7c5d30ba2021c5a193ee8a531f2487f8bb30a0f5c7cac244f58be2503c2f4815b1ba5) (ReplayFast.packedGroup 6 0x17f4736859309ba13f43ba8473ae62508a1d0c32b017a17a217cc1530bd1038607f85fd06c6206417c84d90a16038407180a3010a00fc01782cf08d211cc215888485f31d240cf80ff0bfa2df4244881d13f22fcc2f18363103219741d08f170d1a10ac236846910c60b3ca0c802f010a04cca7e877505f255240488c3a874320645858885074221720cfc5fd033e2f9c5d982590e02178a3c6d417005d096606185fd16fa12241b180a91032132426e84d5002e482461d9237009a1e3412c4be7833e03fc40c80c30bfa2df42448363015200b444287012dfe0f545f384c909ba13540268c3b002e48da61dc39f215203725f3c02b2c5e1792026d3d9103a27ec50089f9139a2fcc5a38eed009a0b9c59d8eef0832012c8b7857d119b00047a0404d950a2a0cb408a468097251c1738b3b1dde10647bb913d22de15f47a08037009a012c48f89871cbe0e4413690308b2717f473685e5017a0c9212cc2f107aa135426c803f084a477c73b82591f39067e0bb80c301fe17f41b18819110a1c04736878109b2067c2c9803e8f0317f42f1419f86c62df407f81770186067c38085fd02be5c0c24480a9087a137426a84d9007e0a543c094292152179a3c0cb0b178a4f645618ae11512207433382e708322c244fd89f91406372c61a894717e626c495a90a320da410a380ce4f0cba030c07f8819110a2df41b1870107aa0bc4a85470181862f14585419f818620644428b0b2e0617f41b180cf017a233400b819f0cba393cafc84d524123dac544859387aa542a0cfc8cd002e17f42f2934909aa1e041cf9237268903fe0cf85fd09120d8c40c859319c603fc736459387d617f424483631032021407f8e6d06464fec4288be70c5a0a3cb0b40ff90722f9c07f419f89124b441f585fd16fa0d8c61d817d033e0bcc9048ab909aa31042f48fcd017a0caa0cfcc3b07d617f424483631032338c19180cf017a067c01e84d90e024ba478985850b26146438787751d0e1d1a0cfcc3b06c6338c05e83eb064605dc24492d10bfa2df4347803f0bca213c26484dd09aa1164233819f073e074c0d093d924820afc40e87df1d7930ee632836309124b441f585fd17ce30ec40a82f1241239b426a85e901461a3c780908d0ace12bc234828b0fb130ee244836317ce1ec496883eb16fa20646718323010a0a3c6209475034a585c95585670aca30ec62c84dd18aa1d1a62cc1b310324f6471c8c59103a13244fd8a0113f226f44e68bf30df23bb4895968a98cb0fac42841a5834a0e7c36a81de98b317f428b877503a6123c1cf4c55a2aa5ba42344c3b8bfa00f426c92e90a2e146405f87010b2630ec0ef8775034a1d1a61dc1d32e623c041cf4ab98bfa205416e82f105e648247368ab909aa20742f489f9012e028c5a383310d1e07947829673202530ce0f581f514a9303e1cf832484ff0aac13f480787aa201a601cfb115ed2c0e61a898710822c0a5f3c3eb0ada2de49d84bc59ed62a22426c88110992e2e1c48391022a04fa5c3ce77055611a2426c3eb09120d8c0c1884c96fb0d245064b7b8c1e060c1b1832303b651d4591c5a70d6115c690486090ae12bbe665881a9573482440a87490bb239c49ec484d909a11cc14596fe8ae302242b8417983060d8c35981792eea19dc2d3803f17665df2506c48914b127d651094e893e319e459b49ef8ed213742fe810493c70dac444875f19725c6c368925d224237a418e81d92e8a0bc406b95290ace4ecc14d888b1d821f6a4e5c18906e9270e3b2973918b126ee1ea82f118a2542c78b41798cf605e24dbc63b1d122104310862304f6153c08a91fe936b1d8436884dd1902145c2c391c493570ba4bd048e38cd219ac40e89fb186a498c8d4827b0c8227e45f9897d165e238c1e492951355238e47685af12fa2ffc47149ab84f616bc6f68d1d0ab2047c5ad915f135619ac3348b2e9357188c1c0885c933f29c419d9024931f29f454691a914fd1c1e21883a51cfa3b9404943f78e921c4c58a429b8e2e12145d540cb8ece1b643fa951d187e1d040fd80ca829f1004a3740cb8db21fd439f8b410186032c87b891d1e2e50cca37829b170a1004882814f086e17fc54488172abe3ad45e08de305ba5fbcaa38a712bb20fdc09997ad0352264438385af157125d678b945a92e3194c799495d94e25e5c559495b89ba38024a0c87b1b1d24de2eb84bd096a43e45c549258cba3daa489c76f03b20c8c40a8cdb241123ae0108c0e918f1984b454789895a17422dfc4e31d51160e80a87c70e263dfc2af96b68ae312b42ea45098da6142220ec02106aa35da1c7d20907f90cf62b8869c860b0d8446542c398ce00ba137c87d105d075e38a81cd03ae547a0d7c88b03a103c62a08b66809317d45dc4021835e0084585403197ce3612010c925186a0eec018892f05c20bf4027804900422b84078929504de0c14ad740f185fa30d497d83bb1082156c0188279125e0b8432b81212b5d0086027804905fa30d497d83bb1082156c0188279004202a44a3892f05c2467c753889f117222f416188d5123e261c0788d4d0b0656ba078c90304f207140008005118d00860188021128e24bc61a83bb05c22c1c51e804f25f621040248357171e3a6c85782790ab6227c45c8657067a23c44818d2b1a9a07144fc819117e60e3c8a880f0867b)) (q (ReplayFast.packedGroup 6 0xda4890977297731db41b48d9e972f137ca7f44db89b62d9a5c8c2f122b12df670384bd07f92dee1a38b7696c72e4445a4b3f86de4cea591c87f1eb12c867778fab1eed07eeb6881fb03fa225c01f9379175d2c3e0138968960742148134ad996422c2a40cc8190a5d2b5e301887d1ef6213ca048bee8d171a2c9be4ab981022e5a53ac6d3141128361b3945c93eb003c2e949c7a49217c46ef498f90fe0dd2488d6211685243e01e881725de2cfa471c3eb2285213636d97e2905f4d3c576481992f22cba3c6c4e31edd1e06044836703b21e1a380c5e7285a3d72375c28b14e9036e85480da8d57022c5d18ccf005d18a65bf87188bc35b9453b45dd82b6340a2ecc16d06ba318441145a78dc21eb22c9c4b50e2248245db45218daa1b5c1cf41bb83760f2c5e5451d83960c1228ccd5f2211145e68d84c48a171ed4ae344d9a7b237d2262cef1107912ae5878af3138e2bf2239c6852efd10ae19f8e5687cf1eec3dc88b4876318a43128f390c7a22e21d0cf1f2e16296a1c0c1d3217d0b3eaf287a8857f00d40794287913623c2140cb771d9d09c61e197bc842b07bc0088347132224446ca8215042e3a0c1388d8a84b3081ca18422589422ef437b8279038507b691996ae833f155c0174179acce4e920aec82f106217ec3bb4153abd22bf209dcb151bfe2c1a06fc7690db2037a07fcf77151103867ca95ea818b0d84489404d8bfa031402684dd0bba033e06285fd009a2d841b1884d2e062df424480cf075a2ecc1ea85a72c9e2ee426e86771fe22c2c2f480e1102a27d2070d1c50e9220744fd89f9186a2fcc5a38cc5131d033e2fe804d09ba2df424480cf0cba2c2c2f4809701c2205416e85d90e92207470189f90fbe2d1c742874681c301342fe84dd0bd20d8c1928a21102d033e26e8780809b0d8c06281830bfa5c0c40c804d0cde005c5918e6d176604ec12c9519064a02fcb02851c809b03144268363009a0f540bc887b05e2060cb8185fd16fa122407085a701fe05ec358881d0cba19dc4fd89f9007e2fcc21280cf08d22b645888bf72d4209fcbc240e1818a21341b1804d02f221ec1bf81832e062df4244938127b22c2c561881d140227e44e68bf301c22c249ec8a5915a62bdc57681ed11c5038617883d506c62174200878d2fca0e8a067c65d0cf619dcb45885d007e097468f404d818a17f45be84890152054c5d980cf01c220744fc8b4702ba04ec0bc887b16162a2402696991eed05e62fe817882bb17f43558178827717f47368b7a81c32ecc0c185fd09120d8c3a493d9246e30ec25786d526965bfc3c686ab1cd9033e06281830bfa12241b180e10e924f641d880ce81c32df4b8180c5109a060c5e68b09091220740ae80e10cba04ea0aec81d13f630d44878b0882a7031442681832e0617f45be848906c6169c5e68b090d62197407f881d13f203845f993272bd65a8207fd3d90972033a070c9fb13f225f45f995eb14be2b645478afd17ee5a8431182e70702417a067c5fd0e924f6491b851709aa30ea062c5fd2e062df424484e901fe067c06283ad17660f541f483e70a92033c37284b9136a038407f85fd09122df4b81819f018a2ecc1ea83e907ce033c25c89b5141a1d4c57b40e19d6a207499389fb15ae2b1c5728a8d15f6504c2d782e71f76261c6f680e10d92010c7a840cf875a02a40ae881d13f630d44c782e7019e13740a9415d95c22b4c9eb8d1b17d5054e17383ad1d6a207499389fb13f22b5c5638af1186a2fcc5a385af130e2c0c29486eb0d76012cb52932b0fea3fdc5b140e1903a27ec4fc8c35168e21041988a5d03de2bea067ceb527b220744fd8c3515ee210456b8ac715e216bc79740c586c6033c06284d5021103161b180cf065603142fe85e9017e0384084d2090645038625585190aba0892067c0c5005a17f45be848906c6206406781df12b612e406e84d50daa123c2ae856107ee146440e89f9168e038419285e905ba025c198958315ed038605f85e881bb482460740cf86c63922062c19f0bfa038406780dd0212054c0bb868f1e2603142f4415381ba17f42f4810901ba067c07080cf2e0617f4244836301461a3c7898585017e145c1958153005e0e840999237095e57da0a9c3630656067c5be848900520a1c9d9828102a611a455c83a9211904263c080dd833e038406780ff0bfa2df424483631032132426e84d509b20374084817d005e179c05e90a9039e0caa084c81906c602a461d9237009a179c051803f084a472a06ec3630d1e05dc0ae91ca819f17f4b818363057e1a2c78b868d01ba05f401785ab059e13542f09209234a042421580cf073e148491b84c48857482419581cf2a890b3e2fe85e9018a57e206ecf1708561a2c2fe970309120d8c23482cf0b5600bc04280dd0656178428b83a1076348dc2578c3a87434b3c0ef42bf8bfa5c0c24483630bc637541d885e709b242a401f9237085613142d58521018a11a4167915510dd03860cf8b7d09120d8c40c80e102fa00bc2c9850b02fa00bc3a4848906c6206478b82cf085611ac431881d13f22d1c15f84dd09aa13f43ba920908e50afe167836302fa17f41d085e90502025c0a982bf167a079406683308b2705dc3a4819f01fe17f45be848906c6206440e89f917e62c2c442850b0cba1a3c42e84d908020e84143846a8a17) (ReplayFast.packedGroup 6 0x2e4538801505be16bc3258a3d067601bcbd5954329f21bb4576428995c216ec14490ad15a6116c28f8a1f13223e1497a8a3c8a3f2b8458585bb051242b456986610ee2147ca60434f90723082144c45b069e2b8458585bb15120dc450e95ed0cc20a24569445b869e16ec22d828982560a2436c8bd488b71dc422d851f86de367a22dcad325ea2b84585864b215619845148ead14c50d3e41c851f107217ec0ba42bf922637a425c8bb28103020455c95291d3909be09583650db239a440b87671c4a4824727927e83d7103c2d78bff186a25f494991a70b8a20f44208c4900ce09ec28391ff05d23cf20cdd23d00525c020b4c3430806228c58482e70c6e10f42d78ab3152a2bb42508d91161621c40558af703a229c4664806f218104965178a31146e5f0c51a8637015503f695e91f4816f2d5c2b18b94800f001c5a08b0b016e05a4544840918b22c2443e818114e22acc90d806300a62bfc56980fd158616bc92d85f70e9220c419b836914b20044435819b15da1d7c092419b85ce16bc35f8edb26d2350c3db87b50cd207ac5ad8c6081fb21f400a8c04800f05a454480b7161231645a08b0b057e1b9407e8ad315662b5c0c0834f075e0b842048ac30b8209bc2d7806f125a24d48608bf3128a22a4a8b83890b9203ac076861b0336124c4308895000e0a8c3c58b2f0fd61b3a15fc0b702d22a241d782e11612316400a8aed03020afc6298aa915850afe576805315fe2b4c35f8a1b04df2b0c2e085af188d05a65848c5910fa0a147598b4f251205a45698a7105be2bb457f818115662b0c25086bf00de2db205bcb0918b202dc142917910fa2d3c56981691fa20a14538928902d23acc561887d169e2b4c5f787b1057e2acc00a887d08b61d24674826f06de2a7a15fc87d25121a4454c8cf72ca20afa22dcbb11db638e454e8a3b187a301c52b42bf850a005443e85f7106248d41ba40b79612316400a8b41161621f45448a9f23ba020c0318ad308b644a492d85f70e9220c49af833706de19f45358a37155a286c5298419157a2b340088c6500de02dc264809701320afc2f38493093a238233ec87d0bee20c41b78337151244a49af925b01062b4c8ee875f12423f440318b411616106463284c915fe2bdc52c867d1565238632e8861143e3004498903b260502de19788e1016d31962fb8b4116164dac2f4865d012e375c4304921802a3c2222dd129002a21f422d8a891586005451e8ab301062b4c2d786e523ba21f42508c65187a38e4538806f124131965388da914b131868358b2f0cd64d9a62cc01518b22c2248dc899123531665a08b0b18b2318491a93dc98c3322c3068b412aba1dc443e8831066e31645e491dd15ee1d245858aff14b229c470c81ef05be38b262ccb41191621f430688312aba1dc43a48b0b06ea0a1490d8a8915ee2bfcb9194ed14b130864e1888b1ffd303e35e8c208127024c1d24c01943a25f450f89910c86171c0898622968b31d45a246a5abf638746d087650d492eee2f185e902b6278a5c1d5c9001d2dc63038e7289e71af42798d608ca34efc61842bf98021722024c049025505d63b581750ca20afa5a8cb2f012e2dc45ad42b3856655a2581c4dd1682503ca2895fb10c64ce400d49e3814e5d0c19a496b98563f1c1b787768ff753cc4b587fb0ffa00fc581922292d7278ca79446d9ec211b2485c90b1c821b7c370807c9217488c1398b031b85138600684e128d1227636a92d685e70bcc946431d92d61d7cbee86d1215a0c74bc697951c151de6a7d86d10ebe5b62233c919165d119636982410e291186178952d064a0e8c09480550862041a22ec06900e22d421ccc8c107cd0d5e44e890a827702041cc4017a7363d1cad5801707d601441ab87c716861f343e7945f01161dcc00e813b0bae493c2608485090e00347e6836107fa1174233823b0ef2081a22ec13319fe42e478195610bd504ee0458bb50656175c904833708ca1214099813b21723a521abcc65002d03c61b1953280a356ac8ee939b29360bc47a387c716861f34786808b07fa11548d592e52481005e9cd8b0723ba3164630801707b6206c5388a03136227e45f989fb137a0384ad5939b293615b45bc87b1021e2b4c5598ae115ee3e545768fb3194653845dd8491092a06e40e085d7116a22e403088931e720b9402840e18ada03ec87880f11705005e9cd91dd18b2318400b8b07103627e45f980e0802f318462a801d273631648ee801716f215b4428810f0f622c1c5448a71103627ec4de89f917e624bc1708ab315c228f457b8aed22a24c041ab841b29c24f3c46083ed893e22d200bcf47075a56ac9cd91dd002e303c1f690412a464d6c94743ed87da118422e92a498c356ac5854c59a7361d246078b348b234e5427385910f4d31562f9891118aa21442e885d3181a12c42af95c300f9315636f86e1093130ee70e84dd0d0a3d1206cc3eb01b22142607c6d30f8e1c4c25e8c0d16f1302e95c881c97f70d540df8c0b214d2fde1e2831121ae01846d786fa97cf0f1c95b8eb893770d9443c89ba93e727cc5fd9684972f5d1c96c4481837e1202503c87f2435278e9118e41204e09cc50396088e9b4e8c42d40f989162e5a06bc76d0e9a0da40ec8417179a007406b89e325fe51ac19592092ef61c5c14884b301f21f6a5e6c1d90eda)))) (q (q (q (ReplayFast.packedGroup 6 0x29c404a814101862b4c2d78ae1014242ec71e8d011479028600a82cf035e02840a080c315a616bc570864b0b760b7c18e8a11132224c447e82431f0a37f42e2976520524c54363876d145e127481d8a26863b192cab842cf835e0284570864b0ed60054461824385be02540a080c315a616bc570864b0b76264449888fd1f0a37f498a86c50366119451d40a1812a2bdc570814101862b4c04a8a71014221e412186bd05be05040618ad30b5e2b8432597ab0301090e2d7864b15d257bc54c8fbf067247648be8a111416285c034893d11fa258445586c70d92225444c88db11de0804311824302721034a214243813a3544137420191b6197c3318b2f013a42c2050ca710282030c5698ae1035e080457685af0c9602845594201af7629c4576814101862b4c2d78ae10c96005452c845b147906be04a8af681972c3c253409584022b840a082430196025477880c315a620e432581ae84873ffc2fd84dd0bc6218cb38409584021d9c36880950402050459f86d101961d9c00a80c315a616bc570864b0b7620e400e91212fba090c72c90f709c6123c40084912842171404b899711d25c5a121cbc10282030c288420184861d7c100424382820054121887927fa0b3c18e87ff10025c1218ed31910f20c741ac92111e2d0d661b2887910da17ac21689e2863b13942ed970910d90b3e0a080c3133d08060a080c3048621e49fe80150402267a121c141002a006c1ac80c315a62b8416784ef04850b3e2758141002a006c1ac849301862b4c57087f5063a209c3af8a9f0a3e0b3a18ec1410fea005400d8359092612fc39f85db063a51ba277c839028200542de85bb01862b4c54f8a3d0a3631e418d8a7089d720e40a080150b7a030c9fe851a897f005400d8359092620cc1ba80d516e6050400a801b06b220cc1ba88390b7a030c5698ae104860c6c28d42439072192c1214493907205040618ad315c2192c36c86d104850d663b285fb09ba5d7218ec6d913ee1d0472292ef29410b3e32591a9107a144c7df83ad0f620bc416742ad855a0602144cad30b5e5e02121cef1035f090c668418586b229620a0c5bb05120614570814115a602048568a8902561b443af8b0b0c9620e403181af2856106465a41af8b760a240c28ae102822b4c0408063215a2a24585864b035e341caad41af95c22c2c0d7865d0b760a240c2814115a60204031812b0ebe20e4bee90ad15120c74afe854b283a12fc27285490c62574401f82952326199c332864b143a30d441e8841214609ec5ae41af8b760a240c28ae102822b4c040806302561d7c8568a890da22c2c41c864b2bd6370450f8a1d075a0eec4c88c3514e220f4289831d01aa50ac1b2882b0649020609586d1215a02020a0c18515c2192c2d78141035e1d7c3688cc6835f2b843258b0b0282287461a883d0cc216bc4be86210a9e210413d8623022a288c4d88a1f1b2a061437281af08f2009c4b484a709d64c3c57b89b709de359a0d7c141143e264457085af296105065708b0b0cc216bc0c2864b035e05048d385c500c2124458588590fbe5304b4595eb0da6090438987190f521db44d38365100d05065708185035e16bc32581410f62379c74e4141961619849fc885910ba16bc3258e892916282c2bb89610c46050459788ed1dde171c137c045022603ba0d7cb0b0cc216bc325898d13222584508883d108209ec31181150c42153c42e885927f205042bb8b5c830b0a240d7826f15a617fc5708b0b0cc216bc21e864b030a287c50e8991186a25f441e84c510821884311854f0efe045413d91ff1c862abc45e86bd12a623f479f82df079d06165708b0b0cc216bc325885d10b23bbc20087df151206144c6899112c228443108623107a186c262418596162b843308eef151221643ef885d080216bc32581850926267450886210c4620f430dc8410a4603943d883ad1b99124e570864b1616198442c81850efe3a7c9fc85af0c362ab4574929326021714597849312f2262429786212916258c3e08a1504f6210230dce9f0cc24fe42d78e43155e1af49808932830b061472194b48bff2b841378ad305121c7458586610b5e192c2e0834f0efe33444c68e9f26c1147e28f8a108b83287c28fc99119a10d3e0318dbd098909be0d78b0b0b7642b4137834f0a3e018c994451f825639a409586d91296205c2619208869f16ec8568a8914e22b848cf8a1112623a8c0c0426f8b7642b40d7828915c2192c50e8c35098a553c00a801d04dd06be1448ae1161620e42dd864b0b822b4c09590ad0a3e2a248748a17186a22ac30d834f15320b9c96c8a370bfe3f941a0833914a606bc535461ba15a43a4544812b161620e454882e725b228bc2ff8fe506820ce452581af14c90d3e570864b16160a242e08ad30a3e28544d88a0b128a28444c885bb215a43a4544834f09423f0cb1b91510b8a173440885b3153e0ed41c58fdd071117061a78b0b0c9616bc3308e0d0b82390c4c68bff132225844d68a110c461a7441e8841026e09ecb1a45c1a5462a421a7c64b143a30d428f834f15a5147e2dd90ad0a250d3e3258b0b143a30d4262877f108220f413d897d0b5e198431086230a9e04548ff864b143e26447218ab2867701bc180428995c20a241a7833a89032fcc4b0916288b70d1c240433b8b7604ac569883901e6) (ReplayFast.packedGroup 6 0x147e04d88c08a23103459744ef8cfe223a174d2c705d20cb2275c3670ede574a107c11f22bd04de1d782e106a2287c50e8a251262318c4a388ab1a5e0c2c40e83892a2e111c8d18445041e046414b81371251130e2f6867918364cc42f144bf8d92226217bc9ab13d506c617b81b0894f13742f5423986c208e20e6c1cd0ec64dba21ac5d10ba612dcada40e18cb203845b38434846b1b4411a87812815124e904812c88cb27a44c78bec81c3038442484c288b740e42e985d100fa021c25e86d72cbd0fe64d78a11143e2f5c34d883d1082418ca4743bb8db24b5a1b8c1d9188243e4b35435ba9b61e82065ca4f0186297a001c00301950d662ac91fe86a707d4205832c863b281445589f9168e103409c844685ab330c63542cf91ba027215ec35b0ea607bc40e8b4925210a261af8fea847339bc0ec90df27761c5c3d8856705ba4824aab84af096a48f4243848500c2429400e8d09047218cc06c8ecd03ca5e543ef87f512960af41679741158a28c41448ac8857b29045868a8d057a2c42167cb0b29f22b545198a7f057b1064144c34b1a810996290946a8487167434b938d088d08561a282df13f624bc1858a05115627e45a391a31be63b2445c8043130108361a2840f17c6464465742058ffa3c5a101c5270c7e18820fbca03136227e45f98a8a83d727e45a38bf313f63e1c0f3804a83bb1d2c93891a107f1058e34790050bcd035e32795cc819312f425a84bb01860b5436988170b22217a050ca9f168201243018b0b18220832040cc8f205a2302024cac3003700540648aed0036012406b80a103d62b4c2dd90ad15121b64064808116822c2c0b18ef10d7607740fb89bf2dae1bda0fbca112d6507ae0648aed0192035c05086d91de2498c508899103d5020600d80c9010201243a48ce90bee2ff2050c5bb02562b4c32080c9010207dc8d484c501420eb41b28369057a144a0fbc0c90b7604ac0fb8ad28143006c06480490b7604ac56980810c82035c40a91a9098a0eb437086df064a56ec2fb80a08193035c368801b010244a406440d78102006c89480d683bb16ec85680810036220c0958c3d18521d24a0d836500922d045858ef103ba26fcb2e81b303360eb42d1883e83370cac191819b241107762dd90ad1512006c5a082051615035e04080490b76006c5a08b0b01ae17dc00a81dd15a604ac8568c6d0cde48c454485e319d239a4271816324122bb41018205943e2cea101cef1012e0204024801b16822c2c2dd89bf127a59740d9906724ed077606b81dd03ef28444c88aed03d701242d786412e5d0776320808125ae144a0d7c043065d035e04080490b7620e406b80c901021d7c0bac0d5102d032641c8081009216ec06b97c1002a2a7c41c801b16822c2c02480810b76035c0958ad30b7a19042d786e514b228f45598af703de004443581eb12762724b958df12cdd02862f485e70cee49ca005c00b2151020600d80c91106028400d80c9110602041b78ed08103006c04080490b762d045858a711e6e2a248568288819320e400d8b410b760992040c8390b76006c5a0808103ba0992040c01b0bee0054040839506ea2222040c049003600540408ad30c822d04585951501921c0c3358669035e284450f91a9107a29c4a6e83cd083e23040ba41af803601245a08b0b01022b4c00a95150192058cbe08a3d1566296410a8af682eb0f9c57f40c996821b4c120957701f23aa2050c6111e95020600d85bb010242b404aca891682592458540818b7642b400d81dd151201240408b411616018c8a285bb06e229c2024c839003618345a0804902ea16ec04a826480930284544801b0c1a20e42dd8b41012a012456985af0192220c7188fff14e20b841dd8a5915ee005451e8aed0d7a305a064c01b168202845448b0b01923cdc05080c9003616ec0248ad310722d04306809527c206bc8d440c9803616ec41c8b410c1a025453840a1907216ec00d80a1215a2b4c32080c91c6229c454f8d19078a06be508893125ea596a0a0c203040a495c15d8d78819320e42dd801b014242b456985af0282032405cc0b914e103263068b410eca13745e18c9b1b3e49f4a5e8375266a03247404141907216ec00d80a102821d9426e8bc30db2367c640874306ea1fdc5b0932c828320e42dd801b014229c48568ad30b5e02e616f8af7002a28f45768a59037e1af46239302814318345a0809598be02e200dc83915c2192c0a080c315a616bc04a80a115ee005451e81af0bf6317c98c8a5903ee2a7c2de81ef02da006c57686bd269e090c15e83ad108234846dd8a11081a102c32f89328487018c6e484c48037005451e85fb26322a7c0b68af718be29640f7801b01862b4c2d7876b1be25d740318aff09921b1439589c9139e2ffc4d885c506a61a8a0d7c09515ee005451e80a10282030c56985af107206bc5d38a592f8207bc1218a8903ee0b9c71e806315fe1b1447d94d08487005451e8095014206bc5d38a59068e2acc0088af703de5f04570814101862b4c2d7864b06fe26ec54f816d10d626cc0338df100c62bfc10a94d1133a26bc50889c90e4220f45ff89ed0b3a1eec2e282e90a0d06be5598ae1002a025457b80a10282030c56985af0c962bb466893550156345435e84a113220b741738ef11382284454481b323520eb4a4e82bc8143)) (q (ReplayFast.packedGroup 6 0xb7c2f88908833303843d882f90da21d7c74e8715097a0a3472040e181c20be40f181d70ef104f616f8f5e81c302f40fd81e303ae0be40708ad30186014c09e888b031104f617c94fb017a11cc2f8813d1c822efc2f484e322ea17420c4c5031855038617c80bd03f6078c0eb83930dfe03849fe8b09126e28444df819903122c0a0cccce915fe29c40cc8aec872702f40fd8393069f0d3c584439385f2078c0eb8393031211921c9cb0b017a018c0fd81e303ae33a491a8ae10cc2216450f8a25137e24f44558aff03022a7c9dc8a7115da29645598fe1100a48549f2834304e2125424f88b9013222620fdc1e303ae0be40fd86d1143627a44e189ca83f70be430181e303ae07ec1ca8503111107ee49a82f883c70be4178881702a239020ebc2f903ae17c491841d78ece0be40eb836f1859075e17c83930736075c5ea8bdd144239020ebc2f90be21d9c0f180bd003a0e7450d85bf0da207ec0eb85570dd61f6a1cec2f90ece25621cdc2f90ece3f1c1c98b0903c62f0405e80c315a62d04a7d839b1de224dc508893114e23904030839d25362a5a1cec63b13150e6e36883930ece0be40f180bd11163964be48b991d3a1d145c983ff0c210e4e02b82f99586006c58486ff1586006c5849235153e2b0c00d8b09000e2c2c05e8063050a42b4207893310b5038621488791e2902f60708007003602f456142b5a7420272070c0e1017a244a070c0e10cb1058e1598e45074d03de40a892881c302f443f8871050a42b45858f9512665d8a05ec16301c2408c05e82b501ee0e6a15ac5f10ba200ac25684b5090a588427a40bd817a408c0b180e1056a00bc72082f907260e6e5b387a32aed0e4e15a802f0962488a17cc0551dca1b7c29b8fa2856b02f481185f101c2095c2e88e41072620545b384872af50a2e12b83a3074e20545b3957b16a6122c17c40bd8be2058c07087970aae1e6c87992d72aee0e9c15a802f168643fc14585f10ba239042568485092e286c2f485e3018202f410293df10610ad6014961482c7058c12b82b516ce17c41cd8557005e174425684b5090a589c27a439b964e174215ac0e11af2058c12b8ee5102e1b6424c85f1086a3c220b1c0e11af2058c15a83939dca01541d542b582c6038440a82f116ce1ebc24385d10c164af424b8d9882c7174c2eb86070b2e5c42070c0e1073a408c77280551c81038681180e08223044457040e1889e038477286df073610dc21c87af090e488a070cb672aee0ad43d283a901c24fc42af922281c317c45b39577056a1e941d4844f07f603840b18ec7085e3c5c9ca85e2856b0ad41c988651c8256ec5d74393856a11446f542b588a255dc5b3844f2986058c15a803f02b255ccad98b430ada0e4c3d542b5856a477c5b487aa82c7113ca6183fb01c2114c24c85f1086e058a229c94b1611114622784370871113e229856908a2113c615445388522c2c9cd8b0924d203845698ee50dbe14f41cd87af0f5a1f7c5ce85870f62044457086031106114a2b4d26916ce55dc1d482570f3a1e9472095b32b7600bc5d785850b1e15a42e795bc87f70bc477283fb07aa3064ac243fb85e23b9481192d71be23064aa2815907f610e44a98257072647924a9ced50f564ef41ef44399b86465a1fdc7a51daa0f7c2af85d681c3030c23983fb0872038415a8ed507be14e431943fb988a49a2070d02301c22c2431985412aee126436c83fb1297028453843fba04603840618f090be237e41ba83fa8933182c24c41b18dc206c24a2c3df17490d3e570834f161524de744883f14d20f1454b434f8c7619841a7493597aa286a499ca1f132210ce2198ac292531b7c3ce80f70751248631b8ae09227012458447f397462362293c6bf140626c44fd89d313c222e42cc87b50a4e1fcc3c7456f8ade174a47dc351227d1346268869d116a04841e1830a91b3175c49b84bd0e225ada246c6e125bd11de3a586bd06a24f3c0ee81c105ca215c936889508ee3222199cbd709a222d208fd2b5091901ce19988cf035e01cc08f97bc835f011c0d7433391b223047f482a70665110668e91070b663d02134c409240a11044768b5b04d24182466cc5b05ce233402548e188122f8c8c88fd891bb47b496c470997461c24a8746a382da27f4351865d2205230e25e8ede916f205490483152e9d1bbe40686ef198122a61248b8a914721441d688f290fb1b54bbb486b90be199459746b58cce1ad442c4867885251ba42fc9fb13f230d45f988b710b1088e271874721ee088cb064827a4263c5a403c8752426320cbc447bb8db2100493487f709ca2e8439f81e50e922d2a3c5c87526410f3e04c8f9a823709ec4a6897f13ae0f3c011811f02361e2c3e047a187aa0bc4194832506c2077a3c5c5cd09420cf23c4c64f0f7237d2390c7bb077a3ae2381d17316751bb693483a68d9f0b9c1c446c9a27a4f9a34bc161013602d233ecef1250918fe0088076886b1e2421a46318f1227d230dd0a5235515be2b7807c884725542114611805612f42eb92bd092e5fbc1d2460d9eee459404c8b888bff0b7c89e45dba2de3a848c445a78f7a2d6a0b9c13902e5168e43d967f2532445c43342bf86c20afa2c8ce1d1b8a2f7227dc81f1406239c27d8d6e833f00b40cf85d10abe169a2bbcc4313e9152e35e8cad15f114860ec82652a7d) (ReplayFast.packedGroup 6 0x6140958ad3161619840508ac30b823bd209dc0a10ed61a7a084d2091cda13542ee8bd08193032430380e19dd218c2064c01500a6032402b880b1dd21ddc7208c2d0626003a064c0c9014200540298c2b1f8e0da43bb813b03510326046888b00a6032206ac3191089014e0c280a102ce014c3ef80630db203543b380e10ebe0dac6d3924910e207ec8748b0b15a6198477a8a1d128e04249d68029010a1cca084c0a115120b9c11f82b325ca0e24a1e83ad021103860b3805301aa1d9c3ef80630db2247440581e301c103563ef80630db243dca36405382ce014c54a875f0da203549e04241876218e43124053802a014c0f1c5f12b9239040e8d09509c6003a029c167002a2dbc00e8181153e06140508a89158603841b481d10ece21c48748b0b05ce0d0c0b48d4115a60794029951d286103860b38aed002a2dbc5598ac30942061454f8ce901c229640fd8ad30c6e078c66841fb9cd2014a0f1c1810022061454f80a11512264c4cb8bff12e623a445589ad1fb651fc20282ad0b362cbc20182428333178c2ee85e882cf06643af876702ce0284584808d03c62c2c4458da70b7a07ec12082471cd220da123c75f01422caa120c0a115122844505893d17e62cec5908e6900c507ee58580a1030a2b4c31d86612c75078e00a80c303321d9c0d441999612006c0c2808d01422a24982819906d20744616888b152628c4ac58eff018614120ccd3050b7a066406181a98b7a0234050851a83432c2400d808d01422a24ac581a883332c2400d8185011a02845448b0b111620b47e38e97152641945184185811a2b8204ac08d00ae17c4a77408d809202340d086032f2e105c50d408d812a061492480a115122d045858a9f081202342de82e714b206640318d41138e11f20c2ca1b011b023454f80e1830a0602046c60301422a245a08b0b011a20cc54f840901c2217432e94c92445038604689e9014236b2046c0a1151202541738b4121d248bc7918603000e2c2c0c08a5915da2a7c1da86a5011a3f9457b8447058e30d40708161250a144c3f5855b0589068e58580a12a2906864a58006833317dc50d80150da60254b188a090ebe3c2204ac0a1012906260c480c99c7a03247848057231e242a0c4c1890be20664711836f14b106660cc805714b106665a080c315a62a7c5708b090c762c2452c819901422a242018b090be253cc5d385d114e2387c813419981422a249918a1711564b640c04189841206240cc80c9814217c40d086d30482032440b85d50e32068c9e582fb2fdd06862f8877704fa30b44858e4106ea0c4c60c41999c7a06260c48b0904125f04031887103de02845448fc70eee552c4869722831306245a08ae0831307bc0508a8903020d1c5cb81890eaa06620c4c5f103de02845448347172e062454e931914de17440109027127627120ccc5f101422a241738a912632174453290270042587a0c4c0630be207bc0508a8905ce53444e889430662025c81385d0830f0dbc604415d83424e2a069c0d3030d0446233824681c32d0469c8b0a817b26ac45c40a183c6066405e80a103f62c24570805301c220bc56c80a1022207ec584828502ba21c40c441fb83322bb405e80e1033238e40ae80a1269e3bc422689c900c64d3c71c8b1683c7057408880a101c202f40cc8e391682001c5858aed1de24d3c6e3415d822202840cc80e1017a05745a0800716162bb400d936282bb0444050819901c20054561801b16120a141ba8ae102ba21c48568ad30b5e03840508199105e0a1408880bd1c722c2c5768a710cc25b4c5c04111822217c491a8912822348d4584801b1586066405e8063014203840888c3101ce29c43a48af714b213cc5764111833204440fd8ad3002a11cc05e81e3051a3a2c22486811c9e0f5c127926907450a360708f0883c72d9c68185e9090a1742088c19901c221e488792e712d61a340888b671a0639e2088d2d3221e3c5c15b92e7085226ec1d584971c8102860cc80bd03c617c402b80a1011e2b4c088836f1c4607ea088c19903c60284570801503c6015c5848199017a023c56981111de23a245388a171156284c4ea819903c6015c07080a1017a023c5698b0903f6018c7788e3905e2567454f8e4115fe1e4451e823f068605b414683ad088e10041d5875923f50a361b480bd295a11820fdc0bd069d04460f180571612066405080bd1de217c4031808f15a607ec1b78e2302222c2a0fdc199017a078c02b8b0905be3bc454f8339078a414c8bb40a180ae2c2450d84e91c6202844ae41e39586038457b801b1612001c14290ad01c202f40cc8e3903c621544388377223e213c1d68a7115a616bc16f8cf90249078e00d8b09246a02f414290ad15a616bc0708b0b1c722a7c2078a712f5253720ccc19903c6006c91a8b0883c7252456140498092001a0ccc1e3033225248568ad301c202f403197c112260a145388af705be2b0c57f8a590b5e455a0f1c94903c506664a4819903c72a5448941999dae00544a48375050a244a070c0e10f62066436882f92f8e3a720ccc0bd01c23bc4584819903af1ec4428419981c21ec417c80bd03323bc458493f11096075c41292231c8253ec25895bd0e5e55da0ebc0bd01c206647788b090f620be442588711616018c0298ad3000e078c570866110b2287c4988a71075a))) (q (q (ReplayFast.packedGroup 6 0x160a1ffc6db28790fee2f78d6c87ef2054a4943b38dae50121d8c4252f950e8636c9218873b1b649ab439b86ce14821cacb2500d90e4e3e5850886fb1b74565414b8da2052a1bdd511045906869eb81a086f33c7c12143778c5a2b4a1bac63515a50dbe0cb8bc686d7022c05c43698db21cfa003c0072b490d9600383a0869f001c28a432f800e12aa190c0071af90c6600383f680ff001c03f4313800e2cd217cc0070a010b1e0038d72858b001c9f442ad800e526a146c00724f10a160038db084fb001c1be4247800e221a121c00714b508b60038ae28403001c55041fb800e22320f1c00706f106a6003837a8347001c44241a1800e2c320cdc007111d06260038614830f001c5394185800e28fa0c0c0070ef505c6003877282d3001c3be4167800e1dd2095c007162904960e595de81e707cc7418e530af61fc2073c5b70b5e0b7c5e581b91e72249c96a816b02da3d7a064cadd15f618ecb6740c3800e2c345468af119b2297205cc5d30bae17bc8fa40b7930e3eec5bb85b7112623fa052c3450e9620744fd89bd279a1af437c8a05115627e45a3897d05be44bc0dc81c1130e3eec1a985b71e722254477892711720b2431c900d0a9a34d410080ef0c49028678b88651d2102563ab84a11bd9024e7a78d768107001ca058171154101b60038b0680c7124495f405796ce024a029d43328d1012600391d309de51ba01ac5c50b8e01b4886401b800e221c05b401585ce43b2003c01b15ee014c00380150be20d9461692491e4248c46df8bba8037060405480150e3a02e200ac01500a6001c1b28ac300362c2443f8cd507d600d4b8c819b0e1a2fc201acaed000e014c561801b161233540418ad30b5e00d43a483eb06ca4b8435f8053000e281c57f400780ae0124061805301062b4c0528b0b1f26001c01a84e900ae0294585805301865a0c04186b7012a2b0cbda80a1151210645ed806312662182061c0571225029602b8913000e02ac029408d88da11c202bc08d000e00d4274805301422a2450d80a51612015c82080ab904e201a052c08d006a13a402980070be2028454480a51c7a30fc7118ce9066e29645768a7113e62bfa052c08d107200d427480071436028458595150ece299a046c00700a602843af8395014a21e40468b0a814b4124003c0ab01ce001c05080c316162b84052805301062c2454480c914e1039e003812b006a13a4029865117c2180c86940c987662874af540ab800e02ac570812b006a13a40298651094630c2055c053000e020c58480c31616028454480a52d1629c41d98a1c814b001c0618b0b0d2204ac050865d014a02366529514800f0234561800701562c2c569805301422a2405c8b23161240bc53840b9806a13a478440ab806a13a40c48af6800f2b84003808d1585001e0038b41161617dc0298883006a13a40508a8918560cdc2e8935f204e106404b832f12760084538408d95a6014c00d8b0910fe02345768f8b0036001c2dd8ad30b5e02845448af7086629c4aac8afe811b00d42d780a115122bdc0c08a7100de265201acab3006a014c04686131225023601a808d015602e40298e3d00c61d9471c88790bf631c43b8874901422a2417380c315a62bdc489884f075a2b0c2d78a7119f209f205cc05310f2309a055c053011a21e43f2408d806a0234079931f00a50256050935e811b00d402989c302562b4c2fd8913030e2f2456185af017100d6559808d012a2bdc58580a115121064173805301920d9461687490c0e2f2407380352e0628f40558a5915da07bc5bd893f127a273450f8c87064257b2064c1a30157014c1b78b70812b014c5e18fff10fe3082046c60700a621e4416874917da2f64bb793191c7a018c57b8a5915da13cc5384053802a014c04a80a1011a2a2454f840329a9025654f8095030a028454481811c8205b4401409580a629c2047cf5b0481014e00a80ab00a606140508a89019204941b481a1011e2b4c04a816700ae2c243fd8a9f0c764c8c50b88ab2e99059e54f812501920684055808f030a2b4c0508a89158605a40c04095812a059a0d0c12506d2032400e876d246e2f3209dc0c315a5049606480ab00a65f042de8af7153e028454482e700c6100c52c81ef171a2bfa064c12517720322092c0c9024a3c8c11688710fc904962de808d01420494061851a824b023401a822c8193014c57b90ab14b2028454495210b7a028454482e70156014c5bb893f139a38e4031882f1ac102ae0648ac300a603240958ad3024a02ac00a81a1027606a441a812b034220bc56981a90b5e028454482e70486078c32e8d7f15ee07ec123427d946e303c51342479532303c52441e395ee16bc0c2863701422a2417381e3135e0ab2121c0a115120b9c5698185161643a4330885d15ee078c50f41a98b5e06140508a8910e22c2c33094c51e7d04960558015066e49642de40ab81422a241738053019204ac5698015030a02340d486370b5e091c09280ab0686090a123c0150192014c095880b0341090e02980c902562b4c0d485af030a18dc0508a8905ce090c055ca9b152202ac54c4243811a014c00a80c9025602845448ad305ce049412181a8824b2b4c0928a388487028454485af030a05a457b81fba98a167c52c41e3927a23f435e95668353032456141a19612068400d8efe82cf) (ReplayFast.packedGroup 6 0x208c50089cd2c52151c50189b111ce27e44fd863d1e5a1a8c331872705de23140f987831e72120c17b416795da04ac71c882313f62a7c2018a05115627e45a382e724da161469880b715ed028e2f7903d0212072487c81d50652059c05141c98fb219ba0b3c6790d1640f42d588750bde07240b3828507f607843bb81f905221df20fcc68d0d164f242bf41e1801e43e472441c9a07a17bc0e4824d21f2075408483fb09aa3b8c1188322814740f4439868b0b5617bc70e85e701460724b818c7329ce420a051c06d0bde179c2f184d52b7640f443a80a31cda43e40e782c4814717bc2f385e309aa56ec0148061027629c40038f5d0ef2028c6bd853303c22a220e4c0290f2209342f38f5d2b7600646bd80c1039207e416682328f23135443b80191dc51de6170834f1992268a126c8631e2e0b34b388779049a1dda3bed03d17be40ac2e988512d6e01841d693f114e201b40038a8905c2268c095834f0ef73874a2888012ce11de678b886510c659dcb388777afde35a2337c02f0ba604c442845f1805a00ac2b68b430db20f6c0ab455f862620721f7cc0d07de0fac05c8a1f18c65fa21f7c6051102060c3378565109502e660f8773017230341ed83ef10ba216c32e83770a12157c23993590ba2175c2f8958682ab12b4426412990a215b43e680fb06f2162c23e9269259502e642e8c1f10a219741bb8509017215843bb862f02aa310409485d729ba493c71995c50e1601ec48741558a120ddc3b98e5d211e2e6c2e885d70be6055424b924126b217c4a6e47778ada2de40948775a11e175a05cc8510a120ddc3ba856d16f211f409480b88eeb3874a6e477390aa07ec3b8cc9f0edb212c427829106ee386c2844155880221543b6885d0cba0ddc28481552a02175c2af908f181a2de48468e328edb0ab493484252642115424c83770a12121c28080fb128a18cc620930b01711dae24f83768ecf1b443b084dd274d1d96a1d85e28a5b1e4c3c887e70a591d7e9049403001d0bae40a86e10dbe0baa3aec1d91ca22df23aac323102a482438c85dd095e54a23a6c3d50d4a44ec934803f0202315a167cb89118a0b3c9ba4745883e1fb40fa874c8dbb1b746fb45fd88e653fa1d4c8150dbe14141d441578d4a11cc130851506ee055c2fe473f8c9a19244a847358da23772399c25d0ffa1ea2392ce83099a1b1c44c44cd9d061c9439181f509991cbe16983d704ae567a396c6d303061a3c934872d07ae5c3a396c1830dfe11cc9fa8079005d1bfeafa803f09c20dda37ed13b0db212343d3849f08fa11cc934803f27ea015a352c6d90fee1a92376c8a113ba23043258d4f04f6046c3e090a30dd705bc95a45a5912e2ea2005c5a500151ade37b86fd0d8609dc0e145fd807e50041ce453d82fa01e2071c79f0a7a1bb203cc0fb2a1a04cc03c847d0a29002e2fe80191d8a1adc071803f001604c467f46d7a4d211aa35bc0a31d89169600c876f0b4a183c78986b089cb1d8c27281048d4b127c3d3469f805e1a5e07d85088d1f127c342c4ab06ed1a06a178087220119de1eb83d9285d19d623983768ce31f7c9d6400ba5b6002a337c8810d710de607d851486ab0bf41aa83788ca358cc0364635a4d20e92273c89709ce16a401f90d10bc918ce2828508868f1b6c271848e842f00441a38216832f20342d985b106ee148c3ca90e3032e246a317c48b19cd18b6192832903b209f2315c1f326e9185e010937685431b5c72341118542044230ac6d5096a1c4a309c3250646184685285fa8c17001c27582428c1319841fc4607a9060bca301c52306ed17fe0838533073d17ee76a91df02b917de01c815d084d12662778499007d091635f8245037207cc45f45f18be617ac24b84e3170517761bb95a90a2917067ea8e33298e14222dfcc2f0b5916f636e86db00f916b60c380071b05167e3048c668b2f1b74abb416582d605945ae458f92fa251c83980e92e65161e04a8aec8b0b28f40b68ae08b0729643ae8ab28af7207c4fd8c35045e144a024c3a1009115c633c8537170a47c401f4569a07a17bc81193f1086a1f3c42840b7865a07cc8d080b68aaf18dc04a454d8d8a46cca3e45478d8a1f8c5f445438ede1c6a29fc53f1035150638987190ede269a29fc64116590d062d7910b2351090e1a28341048514ee3ab8eb086730b7c19c453985c63d5a07cc4e301f104262f78108846b1d8c11a444d8ffe113203dcc1300f514de33b8cb08a6b185c347410b8c2e042a299c6170e59041e30b81068123185c04845218c2e151a28dc6170a8514563198ad28a1318bc56945059f3a2b4a281d60715a5140629d8ad289eb18ac56940f581ea2b4a07dc0fb15a504060808ad289e714d456944ef8d0a2b4a270c67515a512ae3388ad2894719bc569449f8a7e2b4a24cc68115a5121e2998ad288fb150456944738a722b4a221c6db001a138c9d343398672110a019c64100650cfe19f85fe84471b6c1114281901e0a0207cc6df01f111b632093da88cf20e48624465a4ca5ad2230d5af00d904262b8810888a730ec7d44451937216b2227d22500d90b0e30082c2840716bc10142898eba0a221afc35f19d90d0e1a18696889b00f427040318eba00c2213c4271351112636e8734886f0d9cba2443386c2389a217c02d2f65105e1a8938e80b31b4402c44058da6)) (q (ReplayFast.packedGroup 6 0x184048825f0cba001c40f89f917e627ec4978497051a14542918e0d23ae0244003881f13f22fccb348111195e2a42088c091000e207c4fc8bf310b21f9c35f885d13f6274c4de837f0eae201416f8421114604448c342b1ac2e0ab2141ca6b14ca1d5c15894a284bf097c28483770be6125c3ba4259863e2a5a129ccaf152d04c610085ad270a24b207ec0fd168604c442741cd8ba212b425b8351092e0f8a0cfc0fb1881042e2eb908f0a29021e04388730985021e0cf81cd0216154c80584ad00fa021c81e802f0c0a0a0c5a186e104aa1eb43d48bd30a36128c70e85092bb65402085c1cd0aa6067c80584ad00fa021c030903d0c0a094c103810b07e1094e0178b6727e2094c12c83a30946530c2a283768507167c48893f2833f01b40e686050122154c7d3808707e615b45a1819f1caa0fd4141843528e61b4c3d68bd30a3616a425186b12db6142221ad08f24a61eb21f9cb0b039a181421a90e901223e9c2a980610ca20fcc22d84bd0e9228643028ef529ba197429b85a92a4a179a1f9d35f0ca20c4c1f94435839a3e9c2a98605012219446da8b0b062620744fc8bf32ec61974a5585bd0bc61214abb442797c658da12fd09106ed067e2b693f10c0a15bc12f819e87f71974bb141cd80da07343008091220240ac030849707e20d448748427143e0fec5854427927a318ca7a8a7102564b146f943fba6be194477a865d1c3a04ac1f9ca71153e44c44d143f1812240ac80584ad207a19445858a7107c64d7c8748a8907e2287c4988cc906150fc6bb1939f29b90f8e9f88b67039243ac428436b8ba60d4624b835102620f8c985843486a315b4a8680290869078e24b828c839b01b41a881cd220217b42e881e316f21b4c3e39039097a04c401782830f5a2f4c28d41e38ba2018400e809103c60c4c3c183ad02624af498584c1278e39546d181712ee629c416f8828839b024432883f1220217b403085d1097a07341d6813127e23d749af90e92902597c3a494f5134627e453b8bf307f507361f880912202125c1f9885121d202449af83f10bda40e48808061003a078c3288c412b6607346ed83fb14ee2a941b58a8e839b59d42c181cd15ed0fee2f694dd2ec614dc32e870087e717b42e884bd20724b2c5b394c32782477c27343f18122194418991010bda01842e880fd14e221441d68d5886d70ebc4d140fd9cba03f21a8c0912202128c24b85088123517c048431f95ce102454043178b36197c35042ef93f627e4502894717e622ac222844705de510452142ef90ba216c62d91b9053a19b40b6816b04d228aa05bd5071615028eb378b0a8123024487c903d0122028c31483e1075a01b4b05831315c22a7c2ec8a3c8147028c04890f907e621cc8f085650bda4352051c0b701460b5e0fd921a816f0244051866f21f1028e177806d01220f8487c8629014643a405b4207840e174a05bd03d16160c4c05b882317ea1dca051c09101460fcc1f882c2814702441f090e90c5201b417780a306263aba051c09122020c5c2414091814615b44288b7906d60242051c0912e06028a059c2d70275028e05983510146024216bc5210b161634b4740b3a8be02cc3988090851b14547ea850881670bdc0458091207a00bc2f7900b0c6212b490480b304b201b4048903f16161644874812b1bb6537212cc253237e109c29940b3a01640f401785ef0946081c8df8377217202cc719421d81722c2a103c5dd0b8217420d5c8110c4d062e5738a9715b6294454081eb255100ee1a385210076162c704416795ce2a5c10e8386816f0c4c585882313f22fcc7c99762812302dc3be945f24de04ec2b6808b16f21ddc2bf85d70dbe121440b85ab284200e40c58091026502de3be88510f620d441899111109e49bc09d806d05de06aca2f882313f627e44de8b47016e12448fa8a89090a42542e78167051a218c57f85eb012e358c7798a98816f1ec409d82fd0bae081c1898e3915da208c50288ab13f227ec6ba8a9f168e2bdc544952105ce02da103c13b2b92003c1a385610a425a3485e41ab8efa0d44888885105e2517c40b801d07f6493c0b885d7040e06ac13e82c51c923f320d5c1ab063e072c12c4207827600f401c91df2792041c37141ab85ae08dc0d582068d0b158c22845018a021a123bec2f728be1df42f687838ba221448fa848521291df6880808b27f50a6614c89f9168e27ec4de85271e720ba40f387b516b20b223bccadb29c22b723bbc8510ada47d404585d68c5343e41f087d1097a230c31485d68d1b15dc017466f8bda3ba42bb463d9dca3064194436b86d6042477245aba1725134681457f87c20bc464e856d0f9a2514045827d29be072c07b88168a231a2c8d28b931e2e5144b89448382a2205a146c5d707f6159c8fa8485005e0a349d943fba49e05442eb40a3909e17bc31880a304fa3922051c5ef0c625724051435191b21fcc71f808b18825adc42884bd0c510bde0fd884e85df517c04142cd8eae528a121c243141e0802148c6611c050a1639a84bd2995093638987190e9206cc6054231835e01d210ac663165d082e205851083f30d4450288ab04e208520f0ce39025604ec5708823140227e450289cd168e22ac5598aff15da2bdc51e8b6b1fe61ed42a387b72c52078445a88bd118224ac2068d3501364a4410582c883c3) (ReplayFast.packedGroup 6 0x2a2420480ad05c20ebc0278ae1043a287c50e8a251262318c4a388ab1a5e0c2c8d18d8d2a2e0e241388191038a011448288d700e902b60488087000e29a45f1821c814b03ac203405b80da016c576407d80fa468c0d7828080fb0ebc170892f128e3eec4c38d2f0616545c1c485b70c3e03a430e819113fa226c46a970680b72a7c052809126be016c043800700fa29c409d85bb025620744fd8a05125e251c4558ae1015a04c44c340ad8d7a1b0454288472c8e0ebc05482710159016e5768a9f030e039c04880a500fa0bec0b38b73027a016c09d85b50b6e001c53885bb01ea2f742af4187810e2b820b3c0e70122029403e82fb26be1b6438e8087000e29c42dd8817027a010402d8bdd062620744fd89f9140a2d1c4558167153e20744fd935f061e03d20b3c92f152e2a049c890c9130e0ebc4ec91b30d820d5a09ecb730db21fd409d81ad25d64eb43d7802b0b12146a073c091010e029403e80e715d9010e1d7881f13f627e4501831d03f224bc4a38cdd1f7a2d1c4d885990616257c02189fe81cf29c409d85bb000e207c0738ae1153e04c62da85b701eb27ec4978a0511562a24b058cc904e23b2409e40e7903e27e4544934315fd0296036807d014a15a407340ed9b86178c26a805681cf40f49f8868b0bde04ec0e485210a222d9c25684d509b502965768a9f01ea0244043800700fa0dfc538813b01da17cc05285f3204615ba052c3131c722b8440e8a05115627ec49789bd15ee2bfc16f834d100a3ef44f68db70b6e039c0dc83c3112602943da88b481db01f40488087000e03d453880ed0efe2acc189813b10aa207450189b111ce27e45a38a01139a27ec49789bd15c2161451e8af705be0d4c18b83510d7a4f3c1f1866316a20fc2076cab3012201f45388087000e0c4c09d837f01ea0b7c0f0849110aa125440e8a031362239c50089cd13f62b8457f8a3d01da151c4f681311e5a02943d888a2826316dc331861917121a8c72940f595da2a7c03e80f516e61fd45b38b8509c643dc1ff816903fa3c5c16d85f31c1103d6048807d14e2021c00383130276215407a85f3022225d432e8ab3052a17cc054871d103a27ec49782df11f628144558a03136216ec5708aff1f661afc7de8539130e3f1479c80e70786149a07acab302760b7c38e831310aa03b640e89fb125e23ec50189b115c22bfc2c28a3d0d7e3ef418b8299130e102c206820b0b6e230444a81b923ae3fcc03583ec80fb01f458540adaa2e03b409e407d82ce021c04885bb00fa08b40568651026102b605685ef012201f40c3820102ce2a241d784090ba6018407a865d0b7d03d680584ad0bde174c103903d0a120394a808055162603d456886e104aa19c203ec167015a0244043800700fa078c1298259153229e48208ef5143e318c40e8d2b0e9606da12cc091010e02b40b3807d03c6094c00385bb04b2287c50e8a251262318c4a388ab103a363414182e108120ebc69795172dda0c2c1c4819101da0a5c7ba88cf122e224c7de826a85072a0c51590a70e96291c4f78a8484b3024404380ad02ce01f40f18ef484a7001c5f185e083c7001c32e86611c3a5bac54b8adb150229a412c8add0e961af440e89fb128e261c0c2c61f2a2d01f60c280ad0bde174c0488087000e059c89c8a1f1262318c40e807d14c62a6453c8d2b0e9641040dbca2d13de2a6a03ec091000e207403080ad201612b40b38d8d14e237845418a2b214e1d2c03e8a4706fa2a120c2c0ad201612b42f785d302ce081c81e8091010e1424072950100aa2c4c07a86e104aa0bdc9af90e9275a0eb43ef8a891fa62cea0b3cb0b00da02440038be3036e059c330976282cf02440438007015a2b6c0b38185143e24f4631881d0e962b745ee80972375061632e818482cf021c0568e1d05062b6c56e874b02cd06de056808701220a0c0db85ef2016078c2e941b78b3e4fc417b4185810e094a056cb0b015a02440c282cd0ca216ec0488087045a04c63308201151210240c383af1dea04c40db8a1f143a289475d893d0b1e22ac02182311fae0ad2166c185015a024404380072c4a001c33096eb152e2b6c5408a6904b20c7c1d7881d13f627e4502894717e622ac1c596ed088e03b430f9205203e3d320c2c09104be1974056865126be43a41668201030e2a241d78fd9175a287c0c289311d1e154a166c0910ca2097c32e80ad059a3dac54142cd815a43a4048825f0cba0b345488a6514f604dc7ec42cd812202b412f865d21d20b32056c0ad16150fc632e86630bd613243918d3f1cc10f8e268851f21b50d4631c900c85331afc4fc82df13d627ec4de8805140a22ac5a3844b04e20a648fc40ad815a021c141431f95b61d5c555428d83723ce2056c06d0122001c5f180ad2ec504462f185e709c6165c854403d807a14d2056c091010e001c088865d0cc22adc56d8757103a27e45a391bb015a025c94f40ad8cc228d40038adb156e1d5c40e89f9168e2fcc500897314d219ac334865d23760a3404b833f015a17ac26485a0851b001c40e89fb125e29a456d91d713f22d1c5f98adf152e059c8dd871d05be0cfc97980991f7a2fec1ab41119616021c141811100d90a0e0fd86588223021c08885d703f643d2088c0870122097c32e8007103e27e45f9828302223e9c17b93f1096201f42cb8e208223))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb40218ac300d617d40608839103a28044fc89cd17e62d1c09881c915ee07840db8a5883c7112c959844683c30af40f78097190e5d8c264865d0bc90726060877f0e3a0eec688833f14e106de40e8a05115627e45a389fb27720dfc104818515ee1fb435e81dd165e00dc4a7892b059211148a683d323f20b7c0d6d3d1130d030603580c100da061e0c38b0a831f137499c8897166d061e0c3812b166e0e544928a88830f2a7c1c38187143e318c1ca881c830f561c5448ff50cba2cda060cb0b00d6010c0608187153e059c0364187830a0d3c163806d153e2b0c53894b31e4a27ec49789bd069e2bfc5768a590f6e1afc0df8a4514c21bec886807123a1061626e85f5166e0df43b4867b112e49f42f4933916ce57dc15b91970755030606087b11939030654f806d02ce0f8403585f509ba3274060834f13de0df42f490b921c103065768a9f00da01ac0218e5d030e0614060969314b1061e5768aff0d7e4b0403640c187c20bc402191ab0646016c06083fb292906161f082f123560c8c1b3805a82cf561c095838680d701ac036414f937a2ffc4c396dd177901ae0358b0a82930d14725406b80d62a7a09ec4e1007d04d62d78c2481d30cb44c38739245a08240b4406b80d6010c09a8a8901d21f1c80b86d30e92206c4fd89f9125e2fcc6f287df0f4e54a483881b31a5e29c45bc81d9062a4f040c040e9826a02dc544804300d61dfc348883915662b0c39e89f917e6316c6f28a0511562d1c4fd89bd0626528c57683951eee01f40a380e8826b4ee40358043072a207c4fc8bf3026a1f1c369885b0fbe1e9c09e95292635050e36987c70d1e214437f847327e104f636987c70f4e54a45bc8c9d20e20eb491f41359586207c4fc8bf310b62bb41898ab3103e281445589f9168e2fcc500897313f626f43bf8691107201f409896e101d104c664780f58946021c284847301f64fc42b6407d95da2acc14e8ea1229a203c408807d012903a6250881f140a22ac4fc8bf313f626f401b8d1113b64f340ee87c308de462203ecaed06262acc66b844f280e384a035caff00fa1a44074806a81d7190c59440e980da2c2c54f80b701d22acc03687df2b0e1b4407587490e820e540f2881f16924bb2075c7e90fce01b440d89fb140227e44b98bf3168e561c36887df15120e5497682e722de33140f288cd0992514cae08a5881d3216c056ca1f014b318c58f406b862601f4021806d16162a7c5598a89158602dc5768e7f2946128435f89fb13f23fcc4de894717e606cc0358d451bca1edc3c287e9014a16bc73594b71169029632e86912312142409a81432a02545c1c6839114e20eb416e832880fb01f4036408789460dda03ec04316162b0c03e85af010e29c4003881f13f22fcc5a38075014a3b0c9e08b67242a5d8c2719134814b2c2c5618a71153e2acc003881f13f22fcc6478a05115627ec4978aff08de02465858a9f2772216c16f917323463ca445a407595862bfc57686bf00e9021e0218ac300fa16bc57f900727da021c40d89fb13f2274c5f98c9d0f620c6cac38af729ba5e8ca98407d9566010c5618aff153e1a4441c84a306ee142407d810100fa29c4003881f140227e44e68bf30122310442893f1072e121c9e0803f1d862bdca6e968b052a1b1464a81490cd902465598ac3103e27ec4978bff137a2bfc1898aed09421afc4028a451a8a352403a8985134901f65598c9d00fa1ec41898aed1cfe12845b2408787c21d242c18ec32bfa10dc0ec814b0c36438203ec19f193901d618990e51566335c181853a80d7113c561405ba906429487040538da61ccc3fa8b85091a014a027d7c90e69010e0368a9f00b640ac0c3805b00861b4c3e3804f00d60244538813b000e16ec54482e1075e207c4fd89f9140a24bc4a38b4711560c2c18481b320e221f425e807515ee582c03e407582761fd408687a90a3608fc2c5814f0711010e0488087009e01ac03a80a514e204ec00385bb15120b8402140a594e204ec00396eb15022aac56e837b15be0ebc40e86c513f628044fc8a05130e24bc4a38fbb139a2d1c45585b71a5e02942a3854d165e22540c7939080eb016c368804f102e0b740c3806b012229c409d80070b76010e5448aff1566582c1d78043103e27ec50181f9128e26c40c28fb280d7016c815805b012229c400380e700b602440438007009e29c4056818700ea2acc62093ed10921f4c538881f13f624bca4880b50bae3e9c03084972b66098c36a82dd194206cc38b874914e223cc40f89fb125e175c0308ca104ee280c4738a05115626c44fc8b471402273457b8fa70bae0d4c030892f14e22bfc51e85850a8e01ac1a188c109a102d625a87052aed01ae538813b1f4e01ac51e40ad8122001c02d80b5009e016c3e880ac81cf1b4c3e38851075a4fc425e85d700c2093205dc735160102d63688a71102e396416e84b5114502b609d8e59096a11342908346809f013c0438091154a02b454b8007103e27e45f980b50cc23bd205ac04f015a29e45528091000e207c4fc8bf3010e07ec8e1876c815b021c02d81fb27d901960328099016901ae33186c502da0c5c49782df06a63eec4f688c10b6e18645c48bcf0e4e167427680bb00d622d41e08d3d1b7101d642893f1097a0b7c451404f8122021c003805b0dca16ec58581fb27da) (ReplayFast.packedGroup 6 0x2e12066c65f042902ce178827d0c25010685c95bb085e54b200ac06d00d6005409d80410f8e1b4c04a82010b5e4b5c2028749103627e45a380b30c6e37b4248907103b25caa059c06b002a5cb457040958da61fd4086814b0f520acc995848b08bd010605980150082207cbed881b04860e6c7614041808202cc035813b040227ec57f85af019a2bda020c0b300d604ec10085af012a0054b9683e105e2227458c8d1d00c246ac179862d03b217ec02080a9102e2b8407286bb153e207c50189b113f22d1c2d789fb0b2a2bfc4be8cdd0c46189c4c3865f0a5626ac44a88c511b6082c61994ce8167080404a801501662ffc4fd8015103e5f6c121814b0fa20dc2059c31b00d604ec2d785c509224f04904834701661f4445b8850819b03344f6409580d60054b96813b1242080200acaed002a0774021823715862a7c035813b0b5e2c744fc8b47012a04ac050ca8915ee0b9c798409580d604ec2d780950fea2a24559814903ca03d200acaed153e080400a806b03ba04ec2d7823707c20bc43838dc31bd602841dd891510de04ac01f8401103637b44fd8a0113f2280c24d8bff139a2d1c4d885c715c216541788061064a0cdc2b58deb014206bc57b86bd17121c9c7089290846f08040358015124204ea0eecaed002a0bf4035813b00862b8454f8ac315fe0e5458e85af0c6e1afca0989fb140602545ff8cdd2362261c4d881350b8a08dc24d898311360cf446a8d88802b2bb4035813b008621cc90d8ac30b5e09c45448a9f15fe0e540ee86bf13f60054410809702560c4c33c949483bb077457f427190e6578a137c63704c719842d789fb13f2280c0fb8bff12fa2fcc9b089b1043a171431093f9205a11e440c42598afa3982129c6bd0e96207c4fc8bf313f64c0452290e5049b406c59742379022462a116d16f231108763248550828716bc5ff814283f72aec9518a9283f348241cf8326834f26f4048880517fe1afc52281a683bb1afc7a741a7969a261c172910d0b920c0c7f940ad8d7e1edc056414392fa171c1378f8c81d31a6c0fb8b44816f47a470640ad837a1be2048cd45028501f64fd89f917e62d1c7bb88cd012e02a4190406b80da024403581fb1f162a7c03e806b1616010c0568007016e03a20b3c9852ec903a6570812b103a27ec50288ab13f22fcc50089cd15862bb457b8a711b4a1af46ec892f17fe26f4522885b251642cc80d84772eca3cd486340b7815a01ac585807d14e2010c5618091000e2b84095881d13f6281445589f917e607ec5768af7016e3fd432c8a88816f1fb43f5866710ae291413881dd1e8502b6048806b05ad01f6048806b03f63e2c54f91e91616596402180b715862c7c50288ab140626c44fc8b47140225cc4fd87df15da024436c871d0efe2c2c41c93b9072a02b40f282a70e8e03d42648ab309e25b8403e859d1a2249c433391f71f9102b61ca93b901222c2c97692f3077629c203ec9bd0fbe2bb4274807d17fe26f427491191a4606bc406880f203e241c074409180da2a7c0488167015a363457b881b147a207c305967482cf2a7c4fc8bf3015a01ac58580912b0e07ec6f293ed151102de0358ae0815b2a7c585816701232a7c048806b03f62c2c57080b7015a307c3b8409180d607ec9f6806b03f62c2c02181a7182a001c56181f915c229c4576881f140a22ac4fc8bf313f624bc54f8aff0f6a35c404841a780d6010c3d881a703f30b1c5618007103e2bb45388a9f1406239c4fd892f17fe26f41048ae115fe1afc2278d2313de22c20d3c06b07c20bda0a1c805116904de19b86512776090a06dcac10d7e2af2060c10109c21422035c06d0286069ca9781a702864d7c03580c1026e1b4c3e385f500861dbc1508851202a1c4c1d68e5516fe12bcb2f812f01b607865618a71171e28f206dc01901b5069e03580c1028604dc0d384050e921dbcb5641a78da61f1c2fa83070ec213744da87f7202a49f409884b90a363dfa09bc14321d203040358043034e07e40f08b0b158629c4ac3885b143a2a7c57f8a8915ee1b1409b85af1e9907e68748b0b2b0e36b442d41e180d603040d3814321d20e6c0418b0b2b0e2f920d3c5f50ec2137436892028287030403581a70f8e07e464e81e12bb610e410e814316f21b4c9f883e50972385429994ae834f01ac2fa80c1034e08dc328822d048508de58581a72b0e08dc1bf8043153e2bfc56193b915ee29c4362885b05be287c50e8a251a8224c447e89d31156468c2d784a3032d069e03585f501821d844da927d09722d9c9f881a6846f01ac2fa80c107c20bc40d3822d16162a7cac38a5915ee1d4c1c3422d85e20f84021876f0736076431690a5189e3b548ef94c318ba255c7b1803f046e05642f284ff0766438438d41a78ec213743688185034e0ae210ec6d30f8e1dbc73197ae8403010c56141e18da61f1c3d481e10a8107e606087c700d631ec0f0c4b92f5d0306060806c8263128c2f140f589ba478a060c39515da2a7c585806b0182072440e80f513f202dc5f98c5b026107262fa87490256137436c920282632a240218ac3103a27ec4fc8bf3168e04c457b86bd035b2a2497682e722de06b2098c4dd0db2331207ac0c100d603d40e4881d026227e433486ac839304ac0c2834e826352a4060806b0fbe04c40dbc749025613741b44131a772)) (q (ReplayFast.packedGroup 6 0x1fc0df850a80bf017c0358f930251017e0948009069e01ac02f881b13f22fcc3bf978310ba100407b8075158503de00a82f1167a503485287a080bf00541ed8009069e0144a5f89f917e65e0c4288b4301ee00540288009027205a400b84432aed002602f800900d604d40cb8aed158628f45708a8908320d2c33281ff103e2bdc4fd89f90d7a2fcc5a381ac832f017c51e8a8906963daa02fc01500120d84035813505e2043467190a5167a10040948f93002a528c06c812a8013002409a806b0ca2207c50189b113f22d1c5f989fb125e2ffc5618ae100be199c332892f0ca22bb457f8a71147a1afc16f806f130e0cfc8eb824c80bf19445768aff14e228f416f805f00de2e3c8b28d9b2f16216413b87e7201103a6328881f140626c44fc8bf313f625f403a8ae10cc218dc9fc820301d100260358135032e4d7c004820115c2087432e86671586088c11bc651103e27e45a38bf315da29c457b833f04a5088e1be84a701be42e49bc847d06e908760cb86511789085613b873e8403194440f81cd93f207065f9815c832f1dfc09a806b158601d409441678ed61424080803e80eb194440f826f15c100260358135002a1cf40c489f917e60024570807506c20434af5865d0cc2005406c805c821b00541f582f111961844671407580d604d40b380090e7a27ec4de8a7115c2280c4d88a0112e62ffc0c48ac3021a070403a410d80d61cf44fd89bd14e22b8450189b1140225cc5ff80750cba142485c832080eb2acc5768a3d00ea5e2c4574009839a0434004806b026a1cf44fc8bf30312065c0ffc0d900290736086801500120fac03581350e7a27e45f980d910a257ac3d88661115a1de2086c01500120d84035813503120074178810d19c6429464c8b3d08ae053c0b895f30475070632e805c801301ac09a8167025200240e0407d93f22fcc7b58b3b0832197403e41c18e7a27e45f98189032f580402ec3770a124a84aba4009802a3d1c035813502ce04a439e89f917e61b642f88817181a5dac428856d1512017400485ab29ee0c8202ec01500ba5fbc2848515026612643cf879908b2451a094c01507b604a20b3cac30e7a27ec5ff831314e228f42d78f85115a57fa0a7c6d91b46205c2718198826b04d40a7801502cb40f408483fc829f053c0358651103e27e45f9814282bb3e4caf5414f80d600541ed814f06c2014436583050a3a0bc467182b10bf617dc0078f0d01b2041c09595871bf60dda0a7c1350bde07342e9412982521a5c2b641398bde0daa09ac06b0272194440f89f917e604d40a1cae11512106405c4135826a005400b86d9027255dc1ed881705ba01ac328881f140626c44fc8b4717e60c4c0a186510e3a1dfc5388a3d15c245943dd833f052234443ef8c7702be088a0a1c01507b604a412f4139802a04d406c8016826b04d40358651103e27e45f989fb137a2bb457f8ae10172100420c8a89002a0f6c18982ad0f62397477984910bae125c95e91c6826b00541b083eb00d62bb45598ae12a9a27e45f980b90802106454483051722313c0ae82ab1cf503f657f8af70e762962035c01519fa01aa04fca7115ee0b7c797406b826a01aa048c1c9062501ae58580912b0e38e409580fd002a2b0c5768af715fe01ac3288a712eb60b7c4fd8a011aaa027c4de892f13a646c452289cd038216bc2d88d451126028c22e88b50946065c1dc8460812303f400a8ac315da2bfc035865114e20b7c04f85af0b62128c59b83131566208425089fb137a2ffc4978a451a8a20145a68d4908ba02440918460813f2bb435f809f06262acc41084a1029e27ea09ad1dd0029027e04f86bf14b21bd4030806f147a060c5aa40fd802a33f403580bb802a2204990935f0ca217b42e884912202018457680bb02562bdc41089fb137a24bc9e68f8f08c102ee2f685d12202005444080bb030616f435c947b08a213e42868764817729c400a888126424d7c32885ed0ba24404030809d0cf62efc5ee831301fa208442989fb075a2dd204ec5370bda3874380406b91c6005600a806c80d32ffc0a19029050d005600a8a9e80871a1c57b401580d600545388139000e04d440f89fb125e010c5ff813b040216bc31b85c5092202ec04e907103660c241e083ad1a5e1f1c36983190efe504c0348a03136216540b389f9168e28044e6885515ee2a241a9873302ca3a0c7fc856b0b3200fc22e870708ea2d9a0b2c259043a1a7434d857302c904e600a9178826b2a7c57080bb002a01ac5388007008604ec43993ed109e4d7c1d682011512582c09a8f8b15fd04d657b85af0d8a3a4c4f696f72f8a204c67c8a5913f624b40f28a3d10420c243a48ec3036607fc307801905820ce205dc0bb153d04be33181390d3902ee035813b002a29c4003881f13f62ffc10085af025e18dc2e2849101760276a098069103e27ec50189b113f22d1c04e8afe8177010c368801500d61f1c3fa80bb20e1027616f85950c6e2ffc7c285af1f7a337444a889911b623bc04e8d51216203340a1412f95c201ac439804327da00544278e551b664784620812f1c69010e036801500d6010c09a41dd9f7612fc4c3413582763f44538813b1586001c54f8aed103e27ec7a9880f103e27ec4978bff026a23ec86486c1035f117418681498dd21bba086c3e12a1a072c30d40e5a9ce) (ReplayFast.packedGroup 6 0x204417181ab088e188c23c84110cd22cc20cccc8f1f9222d40cbd173159e39aa09cc1210271058e538871d087a0d3c40e89f917e62d1c086833f14b2050e3df881d13f630d467d87bd117a24ac16588b916b61ecc4fc8b4717e6280445381bf04262f2c64b81e710762cbc79c866926c104860908123062104e64d0865a826b10648b786c8821f0044087412982461be4a0382770cad043e50188e713f22fcc5ad88b911ee234c653807681b301b456180d915d903a62d781dc81b303a4086865114e204ac06c40e995862bb4328810d021e29c4094813b01d104a6570881f28260cec4fd40e9801204340878a711616036440f834f06261d5c4fd9641186a27bc26280e9002d043e561810f14e21944576812b0251043e5768651021d04ce0108a88821f043c1898a7102530364086410f8ca22bb4538881f13f630d4035810d01b219040e484c4821b002458440d9903e27ec5ff892f186a432c06c880f101a1b0c3608971035d01c61e6865500e25eb207bc3cd264e04844d140e78ca6127465b40d9903a27ec4de8c35148a5a548659295116a2d347a940bb8d7a32b464b8af88173332c40f40ab86ee11f4319407f88fa0d1a035c4a3166d005600a8af280d32ba4a5a8d050a31005656d8cb315050026036801500124b4400480152a960024538813b0ca22bb416f806902562bdc35e807f017601aa03fd21d158501ae5708651001229c4034812b15da2bdc0358aff002a04ec5ef878b0f622a2441086bd05be27ec5008a05137a24bc4a3897d13a6261c7de89cd048a4f3c39b85b72c5222547c88415019a09041c583b91a1901ae00495ab002901a600480ab002900260048b0a80a3025c85840178db2088c3b484dd09de3d12004c00900fe005c035805100d202e454480fd002a0d8c1f593c10422578442840b9802a0d8c9c087d1055901a603f8015002e0fac00481d92cd64fea028c015002e0fac5bc8008802f005c034807f01520024035865115c229c4561881f13f627e4501892f17e62d1c4d8833f01b22b8474f80a9002a10f415680b918823f0c087816f0d3a197402840d99d3e2a249948419119902e653882df15c2194400a843d10720dfc1ed82ad188205f407d813300c2118410a830c80eb12742e6401780d2002400b807f01b201d200bc015002e2de460684bd08e641fa034c06b01722b8456180e715fe18dc2d7866114e2194440f8f6b05be27ec0fb8cdd1f7a01a2073c06b15c202e456186370efe098cbf440b981725454004807f01b317cc6da40b980d62b843308009002e194440f8f6b13f22a245f98859118e1f7c368876321ee55da03fc00900d62b8451e834b01722b0c40f89f917e6036474f80e714e2043403f8a8901ee4ca2086c01507d62fcc0ae85af0c6e0bc424040e780d62b841a5881f13f22fcc57f8e9f140626c45a389fb13a624bc5ff8ac300121b949839303067e039c59d80f780fa561a073c27700de3e1400a843d10721cfc69290291f86173440685b111822314450894d13ae22644bd83d10322458401187c50f25036605c8a3d0696207c4fd892f1586002400a80d92cf229c206cd307075a2de205cc009189a01ac0048ae1147a0d2c06c801514e234ac4fc8bf3028602e41ed840101ce21440288c410fa2197407d83792d162164965862f0da21f7c006807b02c61d1a073ca3d14e234ac4fc8bf30696036446386610da221649e094910fbe2d9c87b84b50ec6385401d40d9802e313453880e72a2901fe00a83eb2bc604341788455074a03ec62082ac802f1b4c3e3801524be0a1400b4051802a0f6c284819f10a100664628f390cd900260358015001202a40288aed15c22a2420c8019019e0c4c559954d13f627e4a518bf3168e199c332814326522b0c466834914b2017c06c8af680bf0b9c35e841b21ca46c42d882ce8033014454482e700d62b8400486512a5e29c403f8aff00322b0c02f8f6b13de199c11b401980fe01ac0288651151210645708009002a0fbc00c407f80d601443288a8905ce2b84004801518aa2b0c40f8f6b0cce01f411b40758be6081a028c009002a2bb40288aff0d7e01d406790bf2cc22acc0d98cd7158501d6576805115fe1afc0358ae1002a0f6c004865114e20b7c00c8ac3103e27ec4fc8bf31d3e08dc02f89ef069e1aa452c405f95da207c4fd8bff137a0c4c55981a7148a20146a284a10c9a352200cc01903ae0b1a00ccaff15da00541b688510f623e9c248856716d61f6455982d3051e006411e82330ed20794ac395ce80a32bb4004801500be033c1b1805105e242fc1898ab31586338c0d984a100c2359466b405f80d6002403f805f00e901fe328877f00d62b8400a8c55158618dc131881e80eb2d0c156405f802a0f6c29e405b8932059a004c06b00120d3c785805b00be207451e8ae1151227e407e82e708322fcc5a39165017201f202fc05b00123c2c0358a5915c22a24173841920823dac82f866115ee1b6440b9209042211f42718169068e143c0cc405b80120d3c02f807515da2bfc52c8d571402273470c8af700b60d3c52c8aed00d6355c50089cd1c322bdc57089f917e60bc400a80b908022e44972848322b5016e178801507b6327472e95c900b63f348ad407580be0dfc0048f0b069e005421e8839035252fc4fd892f15da2bfc52c8a71058e))) (q (q (ReplayFast.packedGroup 6 0x280c4d88fc303ee27ec61a8d4f1d4e027c3728af701925a9c37591fe853329c408682978ca223ac544428f986a428c8a8854a851b18ec55d425f99f6097c12942878c8246d2142c559078e47fa13ac81f18c609d2040c081165e15642a788ed0b950a0e5ff833b234d0a0640f89f917e62d1c64b833f231109ce4e986030f1d08ee11d88b484e3008450e893b05c210642ed861684df10244fc831d17e6106c8c442638bda128c02e425f867e325c733425387ce22d4322883c849b18ec50189b113f22fcc631866110b24fe40fb8fc31a22217c1fc424bab12289a06bc37508fa127c5b38634819327ec4fc8c3517e63a9c84c80d7019109260f98248848f1c843c48b5a848b3a2431d812f073108568c08d62840b4cf46f58b93040a0852064c0c91169090e36c8e89048209741ce847d2aed0906744805a847745cc75b88c081933a7caaa40098012032200dc009003508de00491bc8467002416c42238012333210ec0092699085600482f884270024bca421180125682106c0092c81081e00495f084070024a7942018012568a0ffc0090fb507d60048246834700240d1419b8012066a0f2c0091481078e0048ac683af002457d41c980122b920dfc009162106e60048ab4836f00243ee41af80122bc20d5c0090fa9069e0048a5c8343002454641218f7e169a04fc09f15d903b673e85ef0d16048410280ec82432e147878ca881b300245788e8915b502ee5c4872510ae0cb204fc02315ee0024584874b0046048440e89fb017629c409d80d90b760684570877f14e204ec3a5881d13f630d467d86bd137a067c01089f9168e28044e68133117222f448f809f10223ce40dc81f31d060cb40ce82a90495068661a8ef11d120bfc56f40bb80462bdc0048121004629c45848b0b025620744fc8bf3140227344fd8b47186a2b848658ea70175058e75081f5065d04ce3de864f1be9048601180d9024204ec5388af70e9604cc40e89fb137a30d4497810d19f6432c54f8b390f7a22e42f68bf7051a027a099c0d9004604845388af70e9621ec08686790bda306c2f18c51012e1324099893b139232243ef886d080237ca090c02301b2058c104810d14e22bdc585811d153e2bdc2dd8691025620744fd82ff00422a244fc8b4717e628044e68aff0242128c02d837704ba109423e847316ce266a090c12b186a432c090411d8e9620744fc8bf31402273496189fb22d21af44de8c35033e2814455811d2372104c94e8b5903c504763a586bd195a4b0c2a58037079224ac08e9326833f1efc41f82770df10666335842110b9065e3a5881d13f22fcc50089cd13f6063c1df88e4831f30d484e874b0d7a32b457c816b883247320b1c0d9004629c41db89fb137a2bdc52c81bf2096050e248926a824333ec05d4081903a27e45f98081116a0f24472402380462bb2024c0090ed2037c218804882271b64995914103ca3c5c7074023804604ec086812102262b8499b83131de21fd40db4113824204340118a71027620744fd8c3500422a24570863b1d12346408984c48243043401180d902420c4c09cc6791c3904863488a710b7620744fd802105fe2bfc54487f50ae1044e3d88a9f22763c5c43340c3968e2fcc20c8c1d10b9008e58580c314e2008c0048ae116122a7c1e2820d1a51008e0048b0914e2030c54f83c50046044c189881d13f630d4010883f24962a243d880c102331a94a8d4113804601aa061caed0186008c5388113021a2b8440f871d13f627e461a802117e62d1c86592651d4e2a245ad8e9f067e21ac9f38aff0802016c3fc825d228d044e06c85bb0d22043403584a30a6e17b4098831309c620744fd802105fe2a2457f92690c664c4402d40c395da002421e802314e21c7406c85bb01860d3c584952f14b22b8440e81bf13f628044fc8a03137a30d44538bf313625a1486581131d4e0a9457f88b5117a22e44ef892b12ce1ad410c88c10cca21643ef86fd0f6212940089042822749948b58a508187002406c80230d2229c42dd834f161254bc52c881d037e27ec4de8c35125e0bfc865916b15fe030c3d8883d0242195a061c6fd227650e4270816680472bb45858023103d011654f93b904e9008e0868a7113f630d48658cfb140626c44fc8b4717e6008c0228ae10c76198493293f916b6325c7e18b2e808b27ec61a90cb19f627e45a38bf313a60114189833f192e07240c78aff0fbe4fac5cf404580121a444fd8c35219633ec4fc8b4717e6008406c85bb05fe2a2457f86d9067e325c29b85ed008a20f43228b5b165e19a470187df031e09cc2e840458f621ef489d8b5b007e225c59785e30bce19a4271978326f1008e5768b0b14e2008c086834f0089011e6478196808b29646fa8647103a27ec3228c35219622d45ad89f9168e2fcc50088a712fa24bc0df912f054a20348918c9719422cbc022866922e2380a011ca7102c6008c1a7871d103a318c648881d13f22d1c5f98a49067e050a011c00902c629c406c85bb03422974ac88aa3103a030c4fd89f9140628141bf89bd125e25f45f989b11156008c0898199008e05ac090931682270024551852524e1008e01185590ab6153c37d9247101a1b0c36091670c4e23bc0228898808f20744fc8bf3191e281445589fb12fa24bc4de813903320f0c8fe8d8706121bec02381130232) (ReplayFast.packedGroup 6 0x13e03782d519dd00ee251809d22010086086808d14e219440518003103e27ec01080230276014c5408a3500162aec0278e590f6202d43c68eb90ac20eb401d908b01c5014e32880a300060234538881f13f630d4011813b055604ec74487b10c76553c027c13b1cb25244029804f096a21f4abf803a814f3a2405840a38006028c0468a71087a04ec328881f13f630d467d8a03136227e45a380a915c22acc05c863b1c6e3a2416f8ac3108204bc2f982a5052a25d2051c0030ca2256c011408d8ca229c440f80bb014606a450189f917e6029c2c189b1168e27ec61a800300461b940d18b0b0e3a2b84a978a591d4e0b7c89e8c97019206ec9f38aff0802090c3d891ff2276047c0af808c814f02ec00180230da2028c0d18b0b20561d8418384dd0fbe1d0c42d88590576100432e81a90ece0234190814d014d02ee0518b0b103e02a40018023087a27ec4fc8a03186a2fcc5a389b112b6160c5708a591d4e0b7c0dd8e9f227a410c327811f1f8605ba058d2631575028e3288a711616207c001802313f6280c4d88021186a1d8c372871d087a2b8454480c91d4e093416f8aff04f20e8412080d723fd004e16f802108323f92001c0030219002e2d782868007002c51e8af714e2000c1aa867313f22d1c5f98a01139a27ec4978a590ea6004c561806f050641d409d8b0b05be07bc8b296a7259a56b4597809920363e6a009c00b147a2bdc538800306aa19cc4fc8b4717e628044e688a714b21d4c4fd809f002610f403282df03de06ec7dd92cd012e026c04c8c1b161640b4b538f9b118a5664406896d05125a5a032d03f04c5002e0548af714e2000c1aa867313f22d1c5f98a01139a27ec4978a590ea6027c15480130bf20b7c0f781bb20be324c9668401012e05140058ac3050604ec2518b0b0bca5a9cad684c911762cbc39388df16b620347f486531a39002e2fc8c1b0d0219dc05180290f960a2a001c65104122bdc0098691087a002c0328ac314e2207c4fd828302762c2c61a9295147a27e45a38bf314022734497809f0dca0b7cb538c9704f2000c3a880e701622d72001c81f13f624bc98189f917e62d1c64b96a705be30d494a806f1406239c50089cd0176328c3f58579000620342d985b10e5607cc4484003903e27ec61a929500de2ffc8da85c9130e194c0018ece81631fac6568e83101a1b1c0588653236902ee45d88c511f222cc0b9927a80cb004c0328b0b00f321ec2614065801628f4538881f13f6008450188e713f22d1c5f98a01139a25f44978c35013e2bdc0098691087a40ac16f96a7192e3b0c5598e9b04f2098c8168fbb1176231459788f111f22d6c0b9864500ca37d405d80ef0a9e1892005ca71103e27ec0108a89002602a40c1836d00162c2c09d887b08520c042388ac305a219fc4cc400b95ee004c04f8a71103e27ec0108a8901da2b0c141807915fe1b14ac389f917e65a9c61a929514022734251800b1d86134c139407986da060c39690ff07b201e2005c36d0306002a076ca71103e27ec0108a8913f22d1c5f9892f013e2bdc009902b1d86324c5388c972d4e18142dd836d030602a410480ed205a1a0433b803711765c3c48288d5080208c2005c76f001503b625181830d02030435883770762160401f401380260432058c8bd1172241414c401395c229c40588013087a5fc404f86e515ee29641548a3d0ea619cc16f81ef20be10740dd89fb140227e45018c6301ee100461a88a712e627345a389b10662026c1508b0b027618ec1418e89264e2b0c3d883ad055a1e242ac855515fe3f6c0768ab2855b47fc45e962908450a860f78b470662026404d8bf320be1d4cad6841f1f362304acc958f212e0cca058c0b115c10a660e28cab113102c614c813b0c7629c400997f1013e1b9457b8a3d05be207c4fd8a0113f2280c61a892f050625cc4e68b4713623a9c71b8e892a9e2b0c3d882a10ea2091457f91ff06e64ad42aa855910fa13dc0d980b106190916b14854704890a665388ae116160a6400997f1103e27ec61a8ea7140626c44fc8bf3013e2bdcb53930105be032474f8aff165e09e45ad864f107a155498780d684f30f2c41f82790855035e2a4864f27ea20f43d885550e5e1a6c017865d01f6035a155c2831585004e0868ae1087a004c53880a905560d9457b8a590ce61d4c16f81ef20be28044fc8a0301ee27345a389b10662025c0a2813b0c7602a45778ac30be6337c2f384c90cba3c5c394869d0d360a542b9816e85572c2c5708a7106ca2bdc52c86730ea60b7c0f7905f13f628044fc8a03037603dc210841f186a27345f989b12b5a05bc597811f16b50aa657b8a8914b21d4c20e4013821a2b84009813b0c7629c4328809f015210f416f881f017227ec4fc8a03158630d45a389b10be633ec7448e37108204bc8158ab3054a0a548588f1711e90a9631d92170cbe03340b792b516b50a86559902b1585004e0868a7115c22c2c10480a9087a0a941508ac30ca2027c2dd8ec3103e27ec61a8ea7140626c44fc8bf3140225cc37280a915ee2acc98082df1d3e5a9c46288c102de22cc4b380130552047c82184a907961a4c693423185be194404f86e504620cb42308ca103e60f2c0e242a9903e318c84f83cb2de2154a152c651013e02a421e902b15860a86328864b1a4e0f2c40f89f917e6)) (q (ReplayFast.packedGroup 6 0x11620c82e717e62d1c03a8eee806b2c2c00c8691000201145428abf103e27ec4fc8bff186a023484e803506010236542841905ce2fcc5a3815300eb44f462d8074808b006434880010d7a1d2c40e89fb140227e44e68bf3168e5d7c6568a89032e011420c81ac8097012c0f98f86808b5d04173822c8067001c8d4820f234d0066003843d0002207c4fd89f914062ffc61a8bf3168e26c400c8ae915e62b6c54194e3157a525c20d8e9f26020b9c7c38f770fc2210437693d1079d006640f89f9168e28044e689fb186a26f4000801915fa2b245738a8f0d7a1d2c9d790a302660b9c0cf8027116a058c4c389e701e62d3200cc81f140626c44fc8b4717e627ec61a800100322a1456e8abf0066427432590a31d3e04cc7e182e70119006640f89f9168e2fcc50089cd13f630d44de80010d7a1d2cbaf819f195a0064022828f2d7e0b9c03ad16f0cd900de1da881d108627ec4fc8a05253a194c61a8bf3115642747ec8de51a762d8c22240358b5e19048d3852900ce00d2019c81f140626c44fc8bf313f630d45ff8a050e962a1456e8abf213a372c32590a322a23f0c9328b5b116a1bc437986e7165e11942e2885b10222d3415182a7117d0066003881d140626c44fc8bf3140227344fd8c3517fe2a1453e8a81040e2a0cbaf8d4f26024c9c714811b03ee2302000c0190002075c0d081bf035e069c49c95b680032c2c00c93d9103a27ec4fc8b4717e600040198a8902d601a452a815303d60b9c59d8f871eee19a489e8d1103ce02645978fbd112900ce00189f917e627ec4de93d90bda128c2e985d109222a2401b83770cea423c23e850902f218c47369501039e0954370904e8033000401981d7037e06bc35e874b03421a4440e89fb140227e44e68bf3168e106c65682e71dde3e1c8b7898703e60062038c00303aa072c346403382562c2c40e89fb13f22d1c5f98a8900662bdc034c16b032e40b4a7182e708323e1c4668fbb0c1900ce0008a89025620744fd89f9140a26f45f988ab161617b42e884910d2200dc01983b51fb234ec6f28409088a15f414e866c806f3bc471c86f72b2d00ce00184a306ee19d423e838f153d0006010800115122c2c9ec83b713f627e45a38bf3140227340198ae92b6e294a019cc35213a00cc56e81530266428c8a882e7013900ce61a909d051e56dc528402183ae06840df81af039208043a586bd05ce1d1440e89fb13f2251c5f98b47183e216c62d91c922a23e1c7bb803711762334306891f11e211ec5c5826b24d90006104800100460ed40348033004101a600194e52e0601c43a5806915f901c656d88dd146d01a61da8add14722384832402180060ed421e90e9103a210c4fd8c3528be4a142ad82ee80032a240108001025620744fc8bf300d22bcc7da8ada80d320744fd89f9168e2fcc50089cd186a00cc1de83bf008a2bf457386bd05ce04cc9568163130e22e445e8f3913ca03ca022c19715ba19840a94001800600040b294e48003000c0378361041220744fd8a0113f227340388c351de238e4262800100d22bca000c007186a20fc1de83bf17e626f42dd80450dee1be4a0382dd08f6070c45a89eb00022322038c00306c22c2c3bf881d13f627e45a38bf3128e30d40388ae915b6106c980915105ce3e1c7bb8419165e07cc83688ed123222a2038c0030efe20744fc8b4717e627ec61a85bb213a01c41d683bf05d6205c16e807515ba054c0999151013b1994046d13d16b901d640e89fb186a42744fc8b4717e628044e6916f0a9501c640e89fb186a42744fc8b4717e628044e68947264e20fc2ad807121460a3c45e815313ca1994173913d0fde2cea038c657022e397a037d45f0005015eb5888c10665013e31d8608808b000c61a89bd255e2bd45828adf033e0a3a019c81d264e27ec50089f90c76191c4e68bf315ba2b9c0c78ada80472a14547811d1505008654d8a9914f22a9454b874b1abe27ec50089f9186a27345f9909d051d001e17e800380da29c408680210046000c0038ac300660b7c5859185017204ea010c2970006001c04f8023078a008472c82df096a23ca019c8550046000c00393b904e90086036810d004600cc0868a7100460f140018007013e0b7c0108ec3097623ca010c02114e20b7c01183c50006001c09d9327082e18ec030910115c100ee0cd82048067008409d8a712d462b0a010c06d1616000c003810d004229c2011c003153d008640f8c630006011200fc3d71d55002e25186750d3d000e036800b0042168c001400b821a19440054013a7aa00ca005c003004229c458582df0076007c51e800b158617b40098a89103e27ec4fc8c3517e62d1c13c825f029e2bfa00fcb0b0076000c01180210152013ca9780530bf2060c81585370d0219dc00f92690b4a00a41278039074e14cc08395f70205013e01085f9015200ec538800300460db4272804f00a702e4561404f8bf2060c34080130b4a0ec4544403b94e20b7c00180230dca0084348843d00d609c45598a8900a628f401d8ac303c2207c140806f00e20eb41e589fb13f2280c200841f08422ffc49789d317e6239c9818075113e2d6c47c8b2f009e296402b87df10b215d404640758ca601d2046c7df1172240c0e2819503221e5457f80c12871015e3b1807b0dba304c87b80572865014e25185f90221) (ReplayFast.packedGroup 6 0x207c4fc8b4717e62c2c54484dd198903263ef919281731b640168156816f318c051cb0b014300d4570409b819e000a03ec22f1be901e60de915e80eb207c021cc37014d002640f89f9168e27ec61a8001098a3bc411982071eee002404d807c801328d46a78a3080030434021800900f2000403a813a813f027409d4043808602e204ec0a90161010e0048079000204ec021807595122a7c56180a31479010e00180750736002457b8a892c16027c52c400980f200240008043013a3b0c41089fb151228f45598ac3027621a40498afe813b0004004807900ea2bdc5448ac305ce000c09d85af0cf217d44348e6d15fe1b1474989eb14b2263409395388133060c2fc894080870004004809900f204ec57b8a8915862acc2d78c6f05ce27ec434804280eb04ac03c800102762bb457b8a8915861af403a40798012000403c80a11d860272050c0a1207e0022050c07900120004095809d903a27e45a38a89042a2a7a03cc00100f20022018d04510390026086800102762b8431d8009006100de5448843153d00c6b1e881e80132b840508ec3103a27ec61a800102760024053809d0dca02da004cae1013a0284000813b1d8620744fd8c351d122fac13d8009140626c44fc8b47140227343728af715122acc51e90a305ce091457f91ff006e15542ac803114b1028604e80010276028440f89fb186a029c5708c350dca04ec05bc63b17d609ec54490a317fe2bdc56185af0b8a0b9c4f68358814340ac04ec001027604ac40e89fb151202dc04e8ab315c204ac40e89fb186a000409d863b098a1dfc7448beb04f6280c4d889f9168e28044e6885515da2bdc35e80a105ce16dc09784cd1d42096490b40b7986a2a24095897d17fe2bdc0538ef10efe2b8431d90a317d62b0c13d85af234e37b42ac88b5117225dc23680e905da2fe41c1847928290276000812b103a27ec5708c35027618ec26280030bde0382004c10d016e027400080090ce627ec61a8ae10eb604ea05bc0a9000204ec04c8ec30162000c04c8ec3103a27ec61a809d03020d8c05b800102762b8400192371d122fac3d883ad0c2a037205bc09d01524f6405b40bb8456144a04ec09d01733b0c05480b780de000405ac13b01632bbc561409d8006000409d84892e060e6c0958a89103a27ec61a85130c820272051c641284e3632004c0010276346c004409f85ce417a04eca930d4e2aea04cc04d0005024e61a8bff0c8216bc66e8d331b150046003882113f630d45438a81145629ec523878917d63a2400884fb27a50236778881d1bea27ec31d8c35152e19f454040758b5e024a012cadd0c7637d2010c0071506067c8af4001821a2c2c57b80030042009400086e5153e2a241da80751dc22b0c3208d2680432c2c57b8003004a43a454f80010dca2a2401083b505ce3b0c3a98a5909d628f46c688dd04dd01d62048020804b04340128b0a80d3000c2f6963114ea40ac0c0405d800607642a1404b800612f425a870f2a6d00965448025103e27e45f98b4716763e1c38f8af680530ef445a870323fd0096544881d13f627e45f98b47004a00a40b595eb0cd20b9c20c8b3b227a3ddc03494dd1586231404c877f0b5e07746884029903a27e454480290d220112014c003004a20744fc8bf315120004af5865d1586012ca2a805d07d201d403b87b1005101de1068df480eb000c17990a50a1100a600186d30052098423e946c80bb01d40c4805c80eb000c87f8077097248a403a4077800600bc1c98fe70a1213f428795748097000c0d189fb186a0d8caf3804b00520fa4042817d290e5bfa025c04b21fe013a025c04b0f625c9a03ac02d0da643fc239826080d327e45a38bf313f610644668b3a809f1b4c23995f509320dda025c003176600bc0ed80030eaa0caa012c003103a2a240008025039a17b4b18902b000620744fc804b030229d407e404b97e600dcb364035800e013a012c81d13f22fcc544800100de40ac131802515ba45444fd8c3521462d1c4a381530cca0b9c20c8b3b227a41b4688878916b90096000902b0b7620744fc8b4717e627ec544843d0dca01a40258035004a2b82034c9f917e600dc20c94dc806f000c1b081d90f0e022c87f875c804b001c40e89f917e6106c50188e7140225cc45389fb186a428c8a89301165e230447688d1120224644b28247124600dc008909b00ee07a40348025077a12a434c932680d3001c0e38218806f27e45a389fb128e30d482e813f05ce10647c3839120da092201ad5b71495008e08d96a71181008640e884313f627e45028021186a2fcc4559285239249c42ad91fe8043102494e40198006180431840018002008400c90e900462ba45798a9915062af41da82e7006a207c4fd81b504dd00d654c920b016d008e010801921d200040118afd15922a3c55286bd0e960ed41738341103a27ec4fc8a05253a26f461a894723622d1c455819f1a9a0e241c5836f1e39008e010801921d20004011803515362afc0958036806b008400c80230e9620744fd8a0113f230d44e68bf3168e4274034828f0089008e8748a8514f21d2c011881d2d820af44fd8a0113f24a744e68bf322da152a010c00103ae06840df81af0042078c35e874b0d220b9c40e89fb13f2261c2d7804480330064348803515d22bcc541881f13f627e45f98b4700d2)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec61a97290006003400480150002052c2c180771616003440f89f917e627ec61a80150dca008457080af15123fb48a890a300510086071881e801b005400680110002000c2f68dde80233e5c001400d8006002400a800100b2160c21e881d13f6280c61a88e7001a00443d88df51d1220fc323864514a22a0455583bd113e23e401085d70b26174a008c003001a002400a800100b2160c40e8a0311ce27ec61a843d011600446fa8e89107e191c3228a5115022aac1d683bd113e23e401082f30096175a010c00300c2022451a82d506bd00460018007017200340048015000201642c1881d140626c44fc8b471402229c4fd8c35087a1b940618ae10c762fac1d6827b015e01440c681d324520bcc07885cf00220efc17388b916b604bc48181c70042197406688f52161014600180010012005436880590172030c0578583103a27ec61a800d15c22fac13d808b140626c44fc8b471402229c4a3843d00961c640d9808f0baa17cc0088051012d02be3dc8afe812f000c904863b05ce04bc1df827b16b6008432f80cd082a42c478e8097053e5c94aa2402184f622f4495869d00423cec85880af04322962047c00300020054368808b00961c640d9800900b2160c40e89fb186a003405c80c315c22fac13d8a03136227e45a3843d01121aac00780110a92014631d82e7025e0efc5ad84750f1a138c291808f0cba033402885ea811f0b9c31d897d0c4a0084310808f070a20340f8819c81871fd407b40b9800600340048015000201642c1881d087a02da045c0150c2a0054000845f0005008690b8ab2801b000c0048015000201642c1881d13f22fcc4fd8c350b7610f409d8b0b001a37d441f83ad024602e4061870b0e1a175c078808b21fe2b84af586670c9e1a543328021077a2a22010c0071406239c4fc8bf30041030e00180070172002400a800100b2160c40e89f9001a37d44fd8c35107e048c1d6813b1616280c4738bf30b7610f406b81d305e633cc078808b0ace29d40ff8ae1018657aa06bc00301ae159c25a87112a6d035e00180590bae110c00740b98006001c0048015000201642c1881d13f200346fa89fb186a20fc09183ad02762c2c50188e717e616ec21e80b901ae03bc0e9922905e603c425e808b15c257ac01780c38cce193c34a866504ce008645c88b522be234c4608b3b0fd20082006c00302762c2c3d880d7020600340e9922924122edc0618a8882071ec4077c04b0bae000c00786ab09e61e3206bc00300b21b4438a86151896074c904800f0a06551406b85d28173000c05c80ef02065524025410380061aac2eb40ef80061b44389839307ee4f0206ec007103a27ec5ff9327041e173206bc5df274d005600480ef1de2005418980d6802b00241898015027603bc77880010b4608ac6fa4021800e2ac451d863f14ad00560778ef100120c4c40e89fb186a5aec0778ef100120c4c6fa8015045e03bc00a8009062620744fd8c3513f203b44de843d01ba0082079c209000e0c4c7788aed15862accb6f80f281bb1a4406e4015821e03bc0048313103a27ec4de8c35087a00844fc8bf31de237d4000801502060574585410f961603bc7788009062637d42dd881d13f626f461a843d004200c457f810f15d903f654887571531005600185bb00025724a2f80150bda0744880401593f630d400480fd0029043e1de881d13f22fcc4fd89bd02461afc094940722a21c0c45a40219de2131441f8123150e2a0c35f94070041006e00185ed28be440400d85d081df000c00480010db203bc0b4817481df000c000800906261b6440e89f9168e03bc40b95c909260b7427181128207000c2f6963100e214dc1b0945f0ba20074342817b007e07f4a2440ff8c820a3207ec0070c76191c3228a51146a2b9c555909d021d03de00186d92b921ea424982b307fd03ce25086b681df0024189881d01c727e43bf804d80021c74544804d161502ee00186d928d901365a38bf305ce04d2004c04d001240ac05d857b027502ee0008009009a0c1c3ef8427161502367bb8b0a80130134004813b0af602ec004813b009a000409c877b069e023206bd6bd103902ee004813b009a15ec001800900021fd436c813b009a03bc1a7881d13f630d44a3851301760064006920901ae20fc1d682c525ca073c3d487af0ac206da06bc7b1151220ec3d49521047e1b3a004c0d7009a00240718187106e2c2c0e08a0a81c7038c585400981ae3bc4026800100d62c2c0718009158602a44f78dcb0315038e02680011c3a2f7432e80972ec6287c49e80fe813727bc00b404d809a000404d8003057e1d8481586d10276137418387670e8611243d880f6809b000404d804d0276137407180f31de203de2d1807481e704ec36686d90fea4cac03a82b30fad038e09d876928ca3bc44f88074809b000c000804d01c503be00187690db21fd469686dd09ae124a073c22f1079026e001809b0f62000407380d70356084c15f804d1d720eb43b380e98c0e000a04dc00101ae03a440f89fb17fe30d404d8ac30b5e190426285c5092231ea04dc00301d2035c04d800100121b443b082bf0e2a074c3b34009800201ac00440ed841a1312074c001000617bc08484830ba5039e000809b01c7000c2f7874f0c6103861a78df481af000436c80d681bb011458540d78002) (ReplayFast.packedGroup 6 0x16bc3208bff12fa00041bf84112ca640b4040405f95de07ea02ccaf3186a26f47788b051df6031c35f80ad19ba46c48864055808e094a015c0070ca643bc09186b7018e597424d85c3029209dc05e90e480532af406d8128802b000c00082f107aa0d8c00a938107024ccc192802b073e00a409d8c230852041c5c8817704fe11a2014c10d00060d8c00082f107aa005419280612666598401480cf0b06206c4fd804d97fe469c561402980060d8c00082f107aa00541928381073e00a40c180c10a0249a45c3803e8053000c1b1800105e20f5400a832507020e7c9c084f3266600b419181a50966123c0d196ff2a1605dc26f803e802b000400a804d00520432026c00306c60f5409d8c2308522e44972827f065611a404281770bfd00a60018015069e0004b3080a901622bb400180150002033cb308ac30e7a27ec559800717fe26f41a796df094230d421e800106fe00a432a804d1de2492cb2e80790d6d0136001800717fe26f4b6f843d00020dfc52c9513009a2bdc3a687b121de01e4800404d894226f40f786bd2096394c8d884cb23b500a6a898028802b043400180012cc2122405480150276011618980b080672ffc61a8032802b000c24483130002598405480b10006001c244831300025984561843d06fe1cf44fd89bd186a005477884c524961954329915f04ee5d5a00ac0030912000400a804502e2000c1b183d50bf2128c00581d505a6283411e80bf0bcd0056001848906260004b30843d06fe1cf44fd8c63137a30d400a804d01460112026c00300020dfc21e966109120c4c39e89fb137a30d400a877f140626c44fc8bf317fe2c2c5618ae10c96353c0fb8c390047001c3258fc300020dfc0118af6808b000c1ea82210e9900a69938df504f600041bf87bd0942037200ac007098a119ca4b8aa70246575c35f819f1aa6457a000c0010051002676180b0800300540008ce5021a000c0048045009a000419b81d904ca027c00181d909121d247618b1b0e2a0a6c5d582230ace11345d9802f18fe0b4c2168e04809b000c2448045001204ec02681af03c606e404c85af0aae0722026c003091202a40228313016a0022021c04310350116341800080130024014c395000100260048015aa260002006c5ed285d00260008ce5021a000c2448045001a00242fc80150da21d8c02c4015800601142448313103627ec4de8c3515122ffc054800d00122b0c18090a1002a03cc92540158946000c244867500bd00360008ce500020024022800d002a0cdc0148b0b1d86561c70b881a8053000c2fc81d904ca060c014802d0f921c642b184b307ee1ac40fc889704b60492014c00303b22ecc97c966b241243fc017843301f2094471d843a802b000c0ec8337019e1dbc06280292032005411c83ad17661b54a3584b900aa018402e87b10ac232f428a400d800601140048691041200045448ce515861224559810d02562bdc58580071cfe00344fc8bf31dde10644fd8c3521422d1c4de841b15da462435e9169028e18ac1124045801200040088ce4801b19042d785868013000c00083370346011400686d1057e08d43b1814b1bd207645d58009009a088c2b38485005e2ecc03d82d3245611aa006c00119ca0434001800d008a01bc39e89fb186a10f405b80ed00be01dc3d88e65044101de23986d913f22fcc06487a680bf131c03f80ba801b000c022843d0002033c014800d043602dc4fd809b186a03b2006c0030ed217bc006845302a232ec1fe404580020114672404f806a0432022c00309123b0c585804510365154027822321fd013e00184891d8601143c0881b087a2c2c08680b728aa27e45f995eb0cba0764000833704ca1c64a94805f009e576c1ba95012aad017e761881b16161e9ca2a40458006122476180a916162a2457084191036528c4fd89f90cca199c0378bf3168e2b0c57b805f15d900de1a280fc80530d2c0f24021895604f200ac34b1461003608480028013000c3b182388003043468d804500060004010813b001a005400487b10296030c2c180af15122a7c20182e7103a0ed4421929d13f627e45028c35128e2d1c455906d07120e2c78e861d236627ac45a89171e550086001800100120054014881f13f630d40108ac30c8220f400687b10296160c01b4021903e27ec61a800d2d7600a440f8a05115627e45f989fb128e30d400680210a262c2c0578a8910762b0c8508a9f0812111469d8269088d014600d8ae08053346c0148045801a5aea014c003001a005400480010f622c2c544814b0b0620744fd8c350a2620ec014800d0012006a014cae111c22a7a006c029001a00540048001103e27ec61a804502761b34073800302761ec4544814b0b060142022c81f13f630d40224059820a076414d404580422a2402287b1107e0ef441e8123001a207c4fc8bf3168e0162026c00321fe0fa43688763044208e2022c003001a005400480010296160c40e89fb008a2a24026877f00a101360018009002a00040a58583103a01344fc405996162bfc5619193011a57ac32987e7028e08ea022c00300120054000814b0b0620744fc80290d222c2c0228a888097000cbaa85f9026100a6001800d00020054004881f13f600a409d80750f62052c5448583009601460588ab315fe024c561404b812a000a014c00d103e)) (q (ReplayFast.packedGroup 6 0x206c4fd8c350c8200cc41e4023887a0074561802300be0024672405f9c723bc4000837f103a37d44fd86550ca626f461a89d3107e03140cf826d15d22bcc57594b52a61008e00e8ac3004614fc02cc001006b016c212825d0209008e00e8ac3087a008c019c5af0c8200041bf881b187237b44fd827b0ab200ca011c0010f6200d43bf801d158610f40048b0b147a339440e89fb13f2280c5ff8bf31362002c0114035811e0224169956480472b841068a6d0046349a012cae900e22bca00ec0350412000400e805900be00240008083012a205c35d813b29ea37d44fd89f90c76191432389bd186a274c5a3883f004a19e42f6910101ca31ca012ca97004a2b6c56f83c70df21cdc03a405f8002025440b86df0076046c8804059812a205c09d808f0102043c05680f302721b8c3ac8106803b002402f801d28162074ab689f8803b017c71c80350012000404a808f0102043c07180fd008a06cc09a8ce500b240f427981290bee00740b8826306ee034c67f849880bf2bb40008035001233946fa881d13f630d441f8079024626f42dd820900be18ec3228ae10286001a02fcc35107e0eb40008209012a016c02f91df04ba1aec9c187af024a13d40554079821e03f406a804480c720744fd80630ba101c654c8d3715d5017e61a883f024626f437c819f280e036c44f85b90326261a02cc81d13f604a44de8c350bda1be406c40359de200d40008095102e1b7c370811b008a440401d404581ba045a01ac04515ee2bb401a8b0a80970d7408e403580120824000809519ca207408e8c63153e00d404080fd015a2b842f68070808b3bc43d882090012000457b8aed16160114a05811d153d011604a808f0102043c07180dd022e04e409a85fd2466059c2588f0080130024086403f812a1b643fa848d025900de0918ac315da2acc32984a1000d00560c980da80232bb457b87bf15f1002600080950022005436880090e92033403d40158022002476181271805002600080370022002403f8015008a283c6fa881d13f630d441f83ad045e17e404a813b094600fc043850903ea1acc2b080fb020600bc068808d0131011600480010022025496e812e8013000401b801100fe02a43d8800901ce256c2c180b1009500260048c030002005401b80110f6200fc03f809c8013000400a803700221ec401f807f0152049c004403f827607d425185f9012a021c28480c10d661abc07d855d0b0202d4081802f007e0344046824f01ae0a4a008c01100b201e4022822f0191011605480590022017c4f7804480f3016400880370406024404e407596b6036c10582e880bf0164008814880b300dc2fc8001094604440008015006e014c0958059164a37d202cc03702760044561812b002a07d425180010bf2025432a808701821acc357817f248a15742c080b5005e00fc12783a329120abc54f8d5d13f627e45f9805f00ea32fc02c80ca80eb02ac037c08b0361017e03a808926f5014e09d80950f62080c0058257012601040f64011802200de02980370da201e403780150002025402f8043014e1d2450881371149017e00a80010336014c9fe8b0b006e1ec4073805f00f7256c2c1405f802a014c01b87b101ce283c40e89f917e601bc02f8078806f01bc03c80ff00a6005403d803713de032203dc07900a600540cd80010f62080c57082050db22c2c03d89ef141e0d3c14887df0f520acc07a407b80f201bc054804480f3000402980952782005403c807b107a029450840c9802a283c070407b80de083203cc00100a61ec4101913b00b501ce3d881190405014e00a80a900de052c0398a0f00a501ce0a5801502762c2c5078073103a032476c89f880e7005409d8b0b029601bc570807b00f2599458e864b13f627e450281f717fe2fcc5a388ab18b601ca064c001028e052c0a080c9002a283c09d8b0b103a27e45f997630cba02aa0a5c06f028e000404a812f024e0eb4761820d1871051e0378147029304ac04e414780de04ac00a813b16162b0c5708a9f0c96206c0fb89fb13f2280c5028bff17e62d1c4d888ab1f8601ce0548345081e216c039844080831b841d440038082000a0a2c483000502ce0598002800f001c35b413f8bf6000a09ec63d000504e61758002826b1d7c00141338c5a000a092c125000504b6096800281ab035400140d381a6000a039c00700e504c63848002825f4ccc00141298aee000a093c39b0005046e60c8002822f1e8400141139636000a087c51d00050426ae48002820b2e440014103a702000a07ec305000503e65d1800281ef118c00140f39846000a007c00f000503c617a800281df58c400140ed9896000a073c14b0005038e1fe800281bb1b2c00140db800e070a06bd74b0005033e96b8002819b497400140c9af26000a062c00722bd030e19a8002817f3bdc00140bd976a000a05dd4df000502e61628002816f001c9e940b587be000a056cf0d0005028e7378002813f232c001409b967a000a04cc3290005025e1928002812b0bc4001409387ba000a047c3d5000502360ed80028117073c001408983aa000a042c1d9000502061b0800280eb0d9c001403780ea00dc021407f800617e404494570d0212f4acd405f802a02a402f407b881e599203cca4d0ea62afa03bc81d13f630d494b89f917e6323c93191a904f6) (ReplayFast.packedGroup 6 0x27ec1d687b117fe0264415805c8037001400580010146300a00ac00b000a40ac761400b825600160868001001604ec00f8015001253d44fd8c350d120eb40028095026601840264015800a007c00a800b027610f400d401f800a000404a8817026203e42eb400b821a002c002801d964a0056000800901463c2a005c0050016003600080952781002e585801d103a27e45f989fb186a0014000837f29ba10049dc843d0146007c00a800d158646a4931800b015e02da006c0050002007440e89f917e653749dc80a30802007c4638ae1087a27ec61a809506fe17b400680ef04ce00b4046902b017a060407c80ed0f6237d441f86470c8a031200fc0010012023c0518105013609fc07d801f00ca429407480bf0a0a00bc2798086803f068cac6401d96161dfc40e89fb000a1b9400e801f004230d45ff8a9f15864a5c32091a924c60a1482c4021803a20744fc8bf3003e5d8c33080050da600049dc8ae110b600343ef937e803f007421e801f0037006c561401f800a0004051843d003a207463180690141007640e8a051156280c4d888e713f22fcc4fd8c3518c6001402c800915ee28f454f93b9003a4a2c8c48009000202540b0840d0686111c1d68061026500362f680ef00190076945930102da35c45f3801c803720744fd8c3517fe00041bf86410b5e46a45778df520b22ccc2ac80b6802b28044e68009148628e41258a3a800b0014086400b8b5e03aa002c0090016001409d801b002a3bc402185a30049006e00080950016007c00280010016006c0cd93fc80370004002800b012a023c214810500264b940a280988027023c04a808101e2205a003c13b012a1b6401f87f5025a08dc6bc80f7086214ca002c009000e206c4fd8c35002a492c1d68005000202cc003843d1586206c4fd8015186a1314925812300020dfc32980c500262bb200bc09523be0084284401180220002009c81b13f630d49258277137a499c57f40058412001c40d89fb186a004c2628aed045e002c003881b13f630d4262924b1de226f44e980050d2201ac01580288027006c003877f0026002c36c80010012025400b802321de0eb402d87f903fa097409291df07fe1412011c00b0012000404a805300e608340c4810109de30e42f383ad02b20e9200dc2090016001c40d89fb137a274c61a843d158600cc00d8ef124961314002806b006d006e0008007087a2b0c0198034800f001c00d80151de2002c0048001012a3c2c6fa863b003e2b82003c20900360054778800b00120004011808329ea37d401889fb0c8e18ec32289bd15da001c24885d1004e17b45734027801253d44fc8bf30036005477880831bea18ec00597630cba38740284023812a023c040810f01c603f40788097001e12c4271848f0452087c2989269101204a423480390bda034a00dc00b002a000e0008009003604240678bdd207a1b6c05a8002800b048c77882110466525c93386bf04ee501c45a80db12ee00140c8852c803f0514880401b812a033c0a281090db6141408540158002002c008c09516e5002e005813b00220024000809500363bc471c8f0b00620edc26c83ad13f619044de8ac3002a02e40d986f915d9005600d843d0029006e005813b0efe004c008800b003e000400480950035007e00880010016025404784291cfa007c0ef813c8037205c01d86df0dc2306c13e80c2802b3bc400880090002002c78583b713f630d441f8a01114e04ec26c86470c8a0dfc00d80c514a62ba40f792f080170044000837f00163bc471c8aed2a2600c426c83b7024627ec50089f9137a30d44e989cd17e6067c37b9407018a22d44bb8b0b2b0e5a2c00a9691173e2bfa00ac015008e2bd200dc82113f626f461a8e391de20044000837f09b243bc0cf940702460312005c77f0016006c009c0131585006e0088009004e0d6c1db89fb140a22ac50189b113f22fcc61a8c630002008c2f680ef0282006c00c806f0585009e585800b087a00440048f0b076e318c4fd89bd004e17b44fc8bf31402229c4be8c35147a2bdc0cc902d2d4e2bb4450896f165e1af4031819f14b2566409081ef0c8e394c10b8d27099e04542da847f0c4d009e570804f1615002e00480010022025440d89fb13f2280c5028c63186a2fcc4d888ab00b20d6c011800b0946024c12b804103da016c0438b5f0155008e54f8009147a2b84585816d1ae22f9c63b801d25162bda00ec11f00ad0056647854a8023002400e8011027600540118ef1004b020c03e4023802204ec3bf8023002716bc320800106fe206c0198c391bda27ec1e483c717fe30d44be91a7107a1564013889f12f623c48b384790025008e00e8ac2802b00040048095011e020407990a5012d00460088e391de2008c00e82090012020ca7a8df513f627e44de8bff186a2fcc41f80250096048c0638971033e35d400a90e480231dfc011801d001200041bf8a3d28162b0c40e89fb13f22ffc61a897d17e6004432085af234e00cc8d4883d20b22ccc03383c716161564013889f00ee141c4bd88f118b6001429791668023008c004940b103a27ec4fc8bf31402273461a801d1586000404a801121de20f41d6864b00b62b8412e84a3008204940554011986a2b0c0008b0b00a62a7cbb18ae1252e199c3328010809700245188a9315922af40258abe8067))) (q (q (ReplayFast.packedGroup 3 0x3c0d184d702aa51dc29882270dad005e778800901065f6c28b8eb913f627e4320821d0c8e0f1c61a8bf31592015456040158002023c0048095013e025c852813e80230044005c10d000a300c00b813b0016002400080950146021400a8ac30b5e19040528a112352020c1d6924d0131005e086800b000a005400d8c031586021400b85af0c8200740528a1f2ad50076002874900120004765940b249a02ea00bc015001600146018ec3003a00040428009003e02d405d90a5002d007e00080050e9212e408983b300ba1b5428285610a29007600580051806021400a8ac31d86000404a8ae10c96007440f8d271b96) (ReplayFast.packedGroup 2 0x3a2457081090031000e005800d00160014189801100062b0c00a8b250a2e005c325806b15c100560018011001f020400a400380220014189800f0006002c0048001012a1d3c5ee8e1d2172056c99f81850079000e001800a801f0014189800b0e92000404a808f01ba043c04080fd01c602b402280f10586)) (q (ReplayFast.packedGroup 1 0x14189800715861904004800f164a145a004c00b0002025402480df011e10fc4334007800a0c4c001800b000204ec004800700263bc4bed89fb186a) (ReplayFast.packedGroup 0 0x1b40868001001a002a000c001069e0012000c00b000202549e080030276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h107 h110 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2850,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z945 u67 67) u91 91),Z3862,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1534,Z2260⟩,⟨⟨Z454,Z3306,Z454,Z454⟩,⟨(R u70 Z1089 70),Z4082,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),(R u107 Z2419 107)⟩,⟨⟨Z622,Z3489,Z622,Z622⟩,⟨Z1275,Z4159,Z1275,Z1275⟩,Z1830,Z2570⟩,⟨⟨Z781,Z3690,Z781,Z781⟩,Z1431,(R u71 Z1988 71),Z2701⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3884,Z984,Z984⟩,(R u27 Z1553 27),(R Z2297 u61 61)⟩,⟨⟨(R u107 Z504 107),Z3328,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1124 7),Z4099,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3534,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1312,Z1851,Z2607⟩,⟨⟨(R u65 Z824 65),Z3742,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,(R (R Z2035 u8 8) u56 56),Z2738⟩⟩,⟨⟨⟨Z368,(R (R (R Z3181 u58 58) u61 61) u64 64),Z368,Z368⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,Z1601,Z2335⟩,⟨⟨Z556,Z3382,Z556,Z556⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,(R Z1742 u66 66),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z700 7),Z3578,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1380 27),Z1895,(R Z2642 u123 123)⟩,⟨⟨Z863,Z3780,Z863,Z863⟩,Z1492,Z2126,(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z421,(R (R Z3237 u59 59) u61 61),Z421,Z421⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,Z2385⟩,⟨⟨Z578,Z3432,Z578,Z578⟩,⟨(R u57 Z1223 57),(R (R Z4143 u56 56) u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1784,(R u121 Z2532 121)⟩,⟨⟨Z745,Z3620,Z745,Z745⟩,Z1412,(R u70 Z1941 70),Z2676⟩,⟨⟨(R Z895 u66 66),Z3821,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1514,(R u107 Z2214 107),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2856 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3868,Z951,Z951⟩,Z1538,Z2264⟩,⟨⟨Z463,Z3313,Z463,Z463⟩,⟨(R u70 Z1097 70),(R (R Z4086 u56 56) u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨(R Z630 u69 69),Z3501,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),(R (R Z4163 u56 56) u120 120),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1834,Z2577⟩,⟨⟨(R Z789 u72 72),Z3701,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1450 u61 61),(R u71 Z1997 71),Z2707⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3097,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4016,Z990,Z990⟩,Z1564,(R Z2302 u61 61)⟩,⟨⟨Z527,Z3337,Z527,Z527⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1718 u2 2),Z2468⟩,⟨⟨(R u70 Z664 70),Z3548,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1320 u122 122),Z1866,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3757,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),(R (R Z2060 u72 72) u120 120),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3199,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z4035,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1611 u64 64),Z2340⟩,⟨⟨Z561,Z3388,Z561,Z561⟩,⟨(R (R Z1186 u8 8) u56 56),Z4122,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z706 7),Z3593,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1384 27),Z1905,Z2647⟩,⟨⟨Z872,Z3786,Z872,Z872⟩,Z1497,(R (R Z2141 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨Z431,(R (R Z3259 u123 123) u125 125),Z431,Z431⟩,⟨(R u6 Z1060 6),Z4055,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,Z2396⟩,⟨⟨Z590,Z3439,Z590,Z590⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4147,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1799,Z2545⟩,⟨⟨Z752,Z3641,Z752,Z752⟩,Z1416,(R Z1952 u110 110),Z2683⟩,⟨⟨Z902,Z3830,Z902,Z902⟩,Z1519,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2821⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2928 57),Z161,Z161⟩,⟨Z972,Z3876,Z972,Z972⟩,Z1543,Z2268⟩,⟨⟨(R Z471 u66 66),Z3317,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,Z2435⟩,⟨⟨(R u6 Z635 6),Z3510,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4167,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1840,Z2586⟩,⟨⟨(R u1 Z798 1),Z3710,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),(R u71 Z2003 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3101 u122 122) u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z997,Z4021,Z997,Z997⟩,Z1576,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z538,Z3352,Z538,Z538⟩,⟨(R u71 Z1146 71),Z4108,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,(R Z2483 u110 110)⟩,⟨⟨(R u70 Z676 70),Z3566,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1346 27) u59 59),Z1879,Z2624⟩,⟨⟨Z840,Z3762,Z840,Z840⟩,Z1483,(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨Z391,(R (R (R Z3209 u110 110) u122 122) u125 125),Z391,Z391⟩,⟨Z1034,Z4040,Z1034,Z1034⟩,Z1617,Z2345⟩,⟨⟨Z565,Z3413,Z565,Z565⟩,⟨Z1194,Z4135,Z1194,Z1194⟩,(R (R Z1772 u3 3) u43 43),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z721 71),Z3602,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1388,(R u6 Z1918 6),Z2655⟩,⟨⟨Z878,Z3792,Z878,Z878⟩,Z1505,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2796⟩⟩,⟨⟨⟨Z440,Z3291,Z440,Z440⟩,⟨(R u6 Z1069 6),(R (R Z4059 u56 56) u120 120),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2410⟩,⟨⟨(R Z602 u5 5),Z3446,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1249 121),Z4151,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1820 u44 44),Z2553⟩,⟨⟨(R Z761 u8 8),Z3653,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1420,(R u7 Z1967 7),Z2693⟩,⟨⟨(R u27 Z909 27),Z3839,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1525,(R u107 Z2252 107),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3052,Z187,Z187⟩,⟨Z977,Z3880,Z977,Z977⟩,(R u27 Z1547 27),Z2277⟩,⟨⟨(R u27 Z477 27),Z3321,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z4095,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,Z2450⟩,⟨⟨(R u6 Z644 6),Z3519,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1303,Z1847,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2013,Z2729⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,(R Z1585 u91 91),Z2331⟩,⟨⟨(R Z552 u44 44),Z3375,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R Z2487 u110 110)⟩,⟨⟨(R u7 Z691 7),Z3572,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1376 27),Z1886,Z2632⟩,⟨⟨Z854,Z3774,Z854,Z854⟩,Z1487,(R Z2086 u43 43),Z2761⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,(R (R Z4044 u56 56) u120 120),Z1041,Z1041⟩,Z1623,Z2353⟩,⟨⟨Z574,Z3422,Z574,Z574⟩,⟨(R (R Z1214 u72 72) u120 120),Z4139,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,(R u107 Z1777 107),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z729 71),Z3614,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R u6 Z1924 6),Z2662⟩,⟨⟨Z886,Z3811,Z886,Z886⟩,Z1510,(R (R Z2169 u110 110) u122 122),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z448,Z3297,Z448,Z448⟩,⟨(R u6 Z1076 6),Z4077,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),(R u107 Z2414 107)⟩,⟨⟨Z613,Z3472,Z613,Z613⟩,⟨(R u121 Z1261 121),Z4155,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1826,(R Z2563 u58 58)⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,(R Z1424 u91 91),(R u7 Z1976 7),Z2697⟩,⟨⟨Z925,Z3858,Z925,Z925⟩,Z1530,(R u107 Z2256 107),Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2853 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3863,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u27 Z1535 27),Z2261⟩,⟨⟨Z457,Z3309,Z457,Z457⟩,⟨(R u70 Z1091 70),Z4083,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1661,(R u107 Z2420 107)⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨Z1277,Z4160,Z1277,Z1277⟩,Z1831,Z2571⟩,⟨⟨Z784,Z3691,Z784,Z784⟩,Z1434,(R u71 Z1991 71),Z2703⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3885,Z986,Z986⟩,Z1558,(R Z2299 u61 61)⟩,⟨⟨(R u107 Z507 107),Z3331,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1126 7),Z4100,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1317 u122 122),Z1852,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z826 65),Z3746,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),Z2038,Z2739⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3182 u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4031,Z1019,Z1019⟩,Z1608,Z2336⟩,⟨⟨Z557,Z3384,Z557,Z557⟩,⟨Z1164,(R (R Z4119 u56 56) u120 120),Z1164,Z1164⟩,(R Z1743 u66 66),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z701 7),Z3579,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1381 27),(R Z1900 u69 69),(R Z2644 u123 123)⟩,⟨⟨(R Z866 u2 2),Z3782,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1493,Z2135,(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z422,Z3245,Z422,Z422⟩,⟨(R Z1053 u69 69),Z4050,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,Z2386⟩,⟨⟨Z579,Z3433,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4144,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u107 Z1786 107),Z2537⟩,⟨⟨Z746,Z3623,Z746,Z746⟩,Z1413,(R u70 Z1944 70),Z2677⟩,⟨⟨(R Z896 u66 66),Z3823,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1516,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2857 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3873,Z952,Z952⟩,(R u27 Z1539 27),Z2265⟩,⟨⟨Z466,(R Z3314 u120 120),Z466,Z466⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R u107 Z2425 107)⟩,⟨⟨(R Z631 u69 69),Z3505,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1292 u58 58),(R (R Z4164 u56 56) u120 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1835,Z2579⟩,⟨⟨(R Z790 u72 72),Z3703,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1451 u61 61),(R u71 Z1999 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3098,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z4018,Z992,Z992⟩,Z1569,Z2317⟩,⟨⟨Z528,Z3339,Z528,Z528⟩,⟨(R u71 Z1139 71),Z4105,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2469⟩,⟨⟨(R u70 Z667 70),Z3550,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),Z1869,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z834 65),Z3758,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),(R (R Z2061 u72 72) u120 120),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z4036,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1612 u64 64),Z2341⟩,⟨⟨Z562,Z3390,Z562,Z562⟩,⟨(R (R Z1187 u8 8) u56 56),Z4132,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1749,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z714 71),Z3596,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1385 27),(R u6 Z1909 6),Z2649⟩,⟨⟨Z873,Z3787,Z873,Z873⟩,Z1499,(R Z2142 u58 58),Z2786⟩⟩,⟨⟨⟨Z433,(R (R Z3260 u123 123) u125 125),Z433,Z433⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,Z2398⟩,⟨⟨Z596,Z3441,Z596,Z596⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4148,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1800,Z2547⟩,⟨⟨Z755,Z3644,Z755,Z755⟩,Z1417,Z1958,Z2687⟩,⟨⟨(R u27 Z903 27),Z3833,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1520,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z973,Z3877,Z973,Z973⟩,Z1544,Z2269⟩,⟨⟨(R Z472 u66 66),Z3318,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,Z1695,Z2437⟩,⟨⟨(R u6 Z638 6),Z3512,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1298,Z1841,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z800 1),Z3712,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1456,(R u71 Z2004 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3102 u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4023,Z998,Z998⟩,(R Z1581 u91 91),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z539,Z3353,Z539,Z539⟩,⟨(R u71 Z1148 71),(R (R Z4109 u56 56) u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R Z2484 u110 110)⟩,⟨⟨(R Z682 u110 110),Z3568,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R u27 Z1347 27) u59 59),Z1880,Z2626⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,Z1484,(R u57 Z2074 57),Z2758⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3210 u110 110) u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,Z1619,Z2346⟩,⟨⟨Z566,Z3415,Z566,Z566⟩,⟨Z1200,(R (R Z4136 u56 56) u120 120),Z1200,Z1200⟩,Z1773,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z723 71),Z3603,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,(R u6 Z1920 6),Z2656⟩,⟨⟨Z880,Z3803,Z880,Z880⟩,Z1506,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2797⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3293,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1071 6),Z4060,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,Z2411⟩,⟨⟨Z609,Z3456,Z609,Z609⟩,⟨(R u121 Z1251 121),Z4152,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1823 u44 44),Z2554⟩,⟨⟨(R Z763 u8 8),Z3656,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1421,(R u7 Z1968 7),(R Z2694 u120 120)⟩,⟨⟨(R u27 Z913 27),Z3840,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1526,(R u107 Z2253 107),(R Z2831 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3881,Z978,Z978⟩,Z1549,Z2280⟩,⟨⟨(R u27 Z480 27),Z3323,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1118 7),Z4096,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3521,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,Z1848,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3735,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,Z2016,Z2730⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3178,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4027,Z1002,Z1002⟩,(R Z1586 u91 91),Z2332⟩,⟨⟨(R Z553 u44 44),Z3376,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1155 71),Z4115,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,Z2488⟩,⟨⟨(R u7 Z694 7),Z3574,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1377 27),Z1889,Z2636⟩,⟨⟨Z856,Z3775,Z856,Z856⟩,Z1488,Z2117,Z2762⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,Z1625,Z2355⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,⟨(R (R Z1215 u72 72) u120 120),Z4140,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1778,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z730 71),Z3615,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1393,(R u6 Z1925 6),Z2663⟩,⟨⟨Z889,Z3816,Z889,Z889⟩,Z1511,(R u107 Z2201 107),(R Z2803 u120 120)⟩⟩,⟨⟨⟨Z450,Z3300,Z450,Z450⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),(R u107 Z2415 107)⟩,⟨⟨Z616,Z3479,Z616,Z616⟩,⟨(R Z1263 u91 91),Z4156,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1827,(R Z2565 u58 58)⟩,⟨⟨Z775,Z3670,Z775,Z775⟩,(R Z1425 u91 91),(R u7 Z1977 7),(R Z2698 u120 120)⟩,⟨⟨Z928,Z3859,Z928,Z928⟩,Z1531,(R u107 Z2257 107),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2854 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z949 u67 67) u91 91),Z3864,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1536,Z2262⟩,⟨⟨Z459,(R Z3311 u120 120),Z459,Z459⟩,⟨(R u70 Z1093 70),Z4084,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),(R u107 Z2421 107)⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1283,Z4161,Z1283,Z1283⟩,Z1832,Z2573⟩,⟨⟨(R Z786 u72 72),Z3696,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1436,(R u71 Z1993 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3095,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z3886,Z987,Z987⟩,Z1562,(R Z2300 u61 61)⟩,⟨⟨(R u107 Z513 107),Z3333,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1127 7),Z4101,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1715 u2 2),Z2466⟩,⟨⟨Z656,Z3546,Z656,Z656⟩,(R Z1318 u122 122),Z1854,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z828 65),Z3749,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),Z2042,Z2745⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3183 u58 58) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4032,Z1022,Z1022⟩,(R Z1609 u64 64),Z2337⟩,⟨⟨Z558,Z3385,Z558,Z558⟩,⟨Z1168,Z4120,Z1168,Z1168⟩,(R Z1744 u66 66),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z703 7),Z3589,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1382 27),(R Z1901 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R Z868 u2 2),Z3783,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1494,(R (R Z2138 u44 44) u58 58),(R Z2779 u56 56)⟩⟩,⟨⟨⟨Z424,Z3247,Z424,Z424⟩,⟨(R Z1055 u69 69),Z4051,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1632,Z2390⟩,⟨⟨Z580,Z3434,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4145,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u107 Z1789 107),Z2541⟩,⟨⟨Z749,Z3633,Z749,Z749⟩,Z1414,(R u70 Z1947 70),Z2681⟩,⟨⟨Z898,Z3824,Z898,Z898⟩,Z1517,(R u107 (R Z2218 u105 105) 107),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3874,Z954,Z954⟩,(R u27 Z1540 27),Z2266⟩,⟨⟨(R Z468 u66 66),(R Z3315 u120 120),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),(R u107 Z2427 107)⟩,⟨⟨(R Z632 u69 69),Z3508,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1293 u58 58),Z4165,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1837,Z2580⟩,⟨⟨Z792,Z3707,Z792,Z792⟩,(R Z1452 u61 61),(R u71 Z2000 71),Z2716⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3099 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4019,Z995,Z995⟩,Z1570,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z529,Z3341,Z529,Z529⟩,⟨(R u71 Z1142 71),Z4106,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,Z2471⟩,⟨⟨(R u70 Z670 70),Z3563,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1344 27) u59 59),(R Z1874 u5 5),Z2621⟩,⟨⟨(R u65 Z835 65),Z3759,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,(R (R Z2063 u72 72) u120 120),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3206 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z4037,Z1031,Z1031⟩,(R Z1613 u64 64),Z2342⟩,⟨⟨Z563,Z3401,Z563,Z563⟩,⟨Z1190,Z4133,Z1190,Z1190⟩,Z1752,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z717 71),Z3598,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R u6 Z1912 6),Z2650⟩,⟨⟨Z875,Z3789,Z875,Z875⟩,Z1500,(R (R Z2143 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨Z434,(R Z3261 u125 125),Z434,Z434⟩,⟨(R u6 Z1065 6),Z4057,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,(R Z2404 u43 43)⟩,⟨⟨Z599,Z3443,Z599,Z599⟩,⟨(R u57 Z1234 57),(R (R Z4149 u56 56) u120 120),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1806,Z2548⟩,⟨⟨Z758,Z3645,Z758,Z758⟩,Z1418,(R u7 Z1962 7),Z2688⟩,⟨⟨Z905,Z3835,Z905,Z905⟩,Z1522,(R u107 Z2250 107),Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u121 Z2943 121),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z975,Z3878,Z975,Z975⟩,(R u27 Z1545 27),Z2275⟩,⟨⟨(R Z473 u66 66),Z3319,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,Z1696,Z2439⟩,⟨⟨(R u6 Z641 6),Z3515,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1300,Z1842,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3713,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,Z2005,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3103 u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4024,Z999,Z999⟩,(R Z1582 u91 91),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3372,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1150 71),Z4111,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,(R Z2485 u110 110)⟩,⟨⟨Z686,Z3569,Z686,Z686⟩,(R (R u27 Z1348 27) u59 59),Z1883,Z2627⟩,⟨⟨Z847,Z3771,Z847,Z847⟩,Z1485,(R u57 Z2081 57),Z2759⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3211,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,Z1620,Z2348⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,⟨(R (R Z1212 u72 72) u120 120),Z4137,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,(R u107 Z1774 107),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z726 71),Z3611,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1390,(R u6 Z1921 6),Z2657⟩,⟨⟨Z882,Z3806,Z882,Z882⟩,Z1508,(R (R Z2167 u105 105) u122 122),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3294,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,Z2412⟩,⟨⟨Z610,Z3469,Z610,Z610⟩,⟨(R u121 Z1252 121),Z4153,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1824 u44 44),Z2557⟩,⟨⟨Z768,Z3658,Z768,Z768⟩,(R Z1422 u91 91),(R u7 Z1973 7),(R Z2695 u120 120)⟩,⟨⟨(R u27 Z916 27),Z3841,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1528,(R u107 Z2254 107),Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z979,Z3882,Z979,Z979⟩,Z1550,Z2283⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3325,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1120 7),Z4097,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3522,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,Z1849,Z2594⟩,⟨⟨Z814,Z3737,Z814,Z814⟩,Z1466,Z2022,Z2733⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,(R (R Z4028 u56 56) u120 120),Z1003,Z1003⟩,Z1587,Z2333⟩,⟨⟨Z554,Z3378,Z554,Z554⟩,⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z695 7),Z3575,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1378 27),Z1890,Z2639⟩,⟨⟨Z858,Z3776,Z858,Z858⟩,Z1490,Z2122,Z2770⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,Z1626,Z2382⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,⟨Z1216,Z4141,Z1216,Z1216⟩,(R u107 Z1780 107),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z732 71),Z3616,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1394,(R u70 Z1935 70),Z2667⟩,⟨⟨(R Z892 u66 66),Z3817,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1512,(R u107 Z2203 107),(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z451,Z3302,Z451,Z451⟩,⟨Z1079,Z4079,Z1079,Z1079⟩,(R u1 Z1650 1),Z2416⟩,⟨⟨Z618,Z3486,Z618,Z618⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨Z777,Z3684,Z777,Z777⟩,(R Z1426 u91 91),(R u7 Z1978 7),(R Z2699 u120 120)⟩,⟨⟨Z931,Z3860,Z931,Z931⟩,Z1532,(R u107 Z2258 107),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2855 u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z950 u67 67) u91 91),Z3866,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1537,Z2263⟩,⟨⟨Z460,(R Z3312 u120 120),Z460,Z460⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R Z628 u69 69),Z3500,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,(R (R Z4162 u56 56) u120 120),Z1286,Z1286⟩,Z1833,Z2574⟩,⟨⟨(R Z787 u72 72),Z3697,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1449,(R u71 Z1994 71),Z2706⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3096,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z989,Z4015,Z989,Z989⟩,Z1563,(R Z2301 u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3335,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1716 u2 2),Z2467⟩,⟨⟨(R u70 Z661 70),Z3547,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1319 u122 122),Z1860,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3756,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),Z2048,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3184 u58 58) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1610 u64 64),Z2339⟩,⟨⟨Z559,Z3386,Z559,Z559⟩,⟨Z1174,Z4121,Z1174,Z1174⟩,(R Z1745 u66 66),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z704 7),Z3591,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1383 27),(R Z1902 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R Z870 u2 2),Z3784,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1496,(R (R Z2140 u44 44) u58 58),Z2784⟩⟩,⟨⟨⟨Z425,(R (R Z3258 u123 123) u125 125),Z425,Z425⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1633,Z2392⟩,⟨⟨Z587,Z3437,Z587,Z587⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4146,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1795 u67 67),Z2542⟩,⟨⟨Z751,Z3635,Z751,Z751⟩,Z1415,(R u70 Z1950 70),Z2682⟩,⟨⟨(R u27 Z900 27),Z3825,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1518,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z964,Z3875,Z964,Z964⟩,(R u27 Z1541 27),Z2267⟩,⟨⟨(R Z469 u66 66),(R Z3316 u120 120),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1687 u105 105),Z2432⟩,⟨⟨Z633,Z3509,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4166,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1839,Z2583⟩,⟨⟨(R u1 Z795 1),Z3708,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R u71 Z2002 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3100 u122 122) u123 123),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z996,Z4020,Z996,Z996⟩,Z1575,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z532,Z3351,Z532,Z532⟩,⟨(R u71 Z1144 71),Z4107,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1722,(R Z2482 u110 110)⟩,⟨⟨(R u70 Z673 70),Z3564,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1345 27) u59 59),(R Z1875 u5 5),Z2623⟩,⟨⟨(R u65 Z837 65),Z3760,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1482,(R u57 Z2070 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,Z1614,Z2343⟩,⟨⟨Z564,Z3412,Z564,Z564⟩,⟨Z1191,Z4134,Z1191,Z1191⟩,(R (R Z1768 u3 3) u43 43),Z2511⟩,⟨⟨(R u71 Z720 71),Z3599,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u6 Z1915 6),Z2651⟩,⟨⟨Z876,Z3791,Z876,Z876⟩,Z1502,Z2158,Z2788⟩⟩,⟨⟨⟨Z437,(R (R Z3263 u123 123) u125 125),Z437,Z437⟩,⟨(R u6 Z1067 6),Z4058,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,(R u107 Z2409 107)⟩,⟨⟨(R Z601 u5 5),Z3445,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1811,Z2551⟩,⟨⟨(R Z760 u8 8),Z3651,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1419,(R u7 Z1965 7),Z2689⟩,⟨⟨(R u27 Z907 27),Z3837,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1523,(R u107 Z2251 107),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z976,Z3879,Z976,Z976⟩,(R u27 Z1546 27),Z2276⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1698,Z2444⟩,⟨⟨(R u6 Z642 6),Z3517,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1301,Z1846,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3715,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,Z2011,Z2727⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3104 u122 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,(R Z1583 u91 91),Z2330⟩,⟨⟨(R Z551 u44 44),Z3373,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1152 71),Z4112,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,Z2486⟩,⟨⟨(R u7 Z688 7),Z3570,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1375,Z1884,Z2630⟩,⟨⟨Z849,Z3773,Z849,Z849⟩,Z1486,(R u57 Z2083 57),Z2760⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3231,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,Z1622,Z2351⟩,⟨⟨Z568,Z3418,Z568,Z568⟩,⟨(R (R Z1213 u72 72) u120 120),Z4138,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1775,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1391,(R u6 Z1923 6),Z2661⟩,⟨⟨Z884,Z3810,Z884,Z884⟩,Z1509,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3296,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R u107 Z2413 107)⟩,⟨⟨Z612,Z3470,Z612,Z612⟩,⟨(R u121 Z1260 121),(R (R Z4154 u56 56) u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1825 u44 44),(R Z2562 u58 58)⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,(R Z1423 u91 91),(R u7 Z1974 7),(R Z2696 u120 120)⟩,⟨⟨(R Z921 u3 3),Z3854,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1529,(R u107 Z2255 107),Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z981,Z3883,Z981,Z981⟩,(R u27 Z1552 27),Z2289⟩,⟨⟨Z501,Z3327,Z501,Z501⟩,⟨(R u7 Z1122 7),(R (R Z4098 u56 56) u120 120),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3524,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1309,Z1850,Z2601⟩,⟨⟨(R u65 Z821 65),Z3739,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R (R Z2034 u8 8) u56 56),Z2736⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1004,Z4029,Z1004,Z1004⟩,Z1589,Z2334⟩,⟨⟨Z555,Z3380,Z555,Z555⟩,⟨Z1158,Z4117,Z1158,Z1158⟩,(R Z1741 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z697 7),Z3577,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1379 27),Z1892,(R Z2641 u123 123)⟩,⟨⟨Z860,Z3778,Z860,Z860⟩,Z1491,Z2124,Z2771⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3236 u59 59) u64 64),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1048,Z4047,Z1048,Z1048⟩,Z1627,Z2384⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4142,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u107 Z1783 107),(R u121 Z2531 121)⟩,⟨⟨Z739,Z3619,Z739,Z739⟩,Z1395,(R u70 Z1938 70),Z2675⟩,⟨⟨(R Z894 u66 66),Z3818,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1513,(R u107 Z2205 107),Z2806⟩⟩,⟨⟨⟨Z453,Z3303,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),Z2418⟩,⟨⟨Z619,Z3488,Z619,Z619⟩,⟨Z1274,(R (R Z4158 u56 56) u120 120),Z1274,Z1274⟩,Z1829,Z2568⟩,⟨⟨Z778,Z3689,Z778,Z778⟩,Z1428,Z1979,Z2700⟩,⟨⟨Z937,Z3861,Z937,Z937⟩,Z1533,(R u107 Z2259 107),Z2849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
