import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2470377 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9482770506747171700960) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 17046683655) (lf 12013887651) (lf 12013887651)) (lf 12685107357) (lf 12839366270349736509468)) (node (node (lf 253959) (lf 3195179) (lf 253959) (lf 253959)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 7315693667)) (node (node (lf 30238247673875) (lf 3318163) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (lf 15906513101) (lf 16175177957)) (node (node (lf 1286173) (lf 10201636888) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 972894631594852500) (lf 1007667))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148527) (lf 69825364418591)) (node (node (lf 1187857) (lf 3473719) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 1892455)) (node (node (lf 100615985488019) (lf 3424615) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 131956831289446) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 122609976631447) (lf 8389615707))) (node (node (node (lf 1122439) (lf 3195157) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 17046683665) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 8121098343)) (node (node (lf 10330428900450345582600) (lf 3375481) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571364) (lf 1008921229322190992) (lf 140203907735727)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 67624193450011) (lf 136904298930329) (lf 1720444884832075838))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 139648178307096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248542897) (lf 123710025113761)) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 13893214411) (lf 16040960203)) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 14295916739) (lf 132507192107217)) (node (node (lf 123705863938201) (lf 14362001415) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221098) (lf 120410617757850) (lf 141304358969585)))) (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 11274616849) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 69825498701915)) (node (node (lf 647199) (lf 3457325) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 119858847760436) (lf 11611234467) (lf 11611234467)) (lf 13624713411) (lf 55531981545509)) (node (node (lf 47832447000599) (lf 3440993) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 16980484325)) (node (node (lf 237595) (lf 12080685108) (lf 237595) (lf 237595)) (lf 12416639157) (lf 52232641470487) (lf 1666398938913718322))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 140202833862875)) (node (node (lf 663569) (lf 3227961) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 1026937276495052932) (lf 61029808136231)) (node (node (lf 6715326495144419672198) (lf 3309935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 136355548954736) (lf 33538661720085) (lf 33538661720085)) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 2080595991) (lf 15301910628) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 972895731106496662) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 100065759117336) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 14362001480) (lf 4228243495) (lf 4228243495)) (lf 1035941177349128326) (lf 8121016361)) (node (node (lf 88520954912905) (lf 3473785) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 5839167571) (lf 17114718415)) (node (node (lf 8191210140627843104918) (lf 11274616839) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 1117015867454570648) (lf 141304358887647))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 11274879016) (lf 97318121824393) (lf 97318121824393)) (lf 17248526513) (lf 1013431976446263456)) (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688749) (lf 138552693194836) (lf 62125695688749) (lf 62125695688749)) (lf 120410416439491) (lf 15973843146)) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530070) (lf 14430134419) (lf 132507191877809)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 8389402715) (lf 17249067249)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 12214255633) (lf 99517145063587) (lf 99517145063587)) (lf 12685058205) (lf 69825498701903)) (node (node (lf 1695889) (lf 3391797) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 131953475846196) (lf 12550758563) (lf 12550758563)) (lf 945866985711370435) (lf 59930162274341)) (node (node (lf 84023517438318590189256710) (lf 3228003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 136354475212896) (lf 12282405043) (lf 12282405043)) (lf 7449731143) (lf 16980484269)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 12416639145) (lf 1540282755446358038) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 15435874321) (lf 30239724199971) (lf 30239724199971)) (lf 12819325103) (lf 123710025162911)) (node (node (lf 1712273) (lf 3440955) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 12482838586) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 15973802150)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363446580124630417428) (lf 139654620758136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 62128917192781) (lf 16175194343)) (node (node (lf 6375596055) (lf 16107217008) (lf 6375596055) (lf 6375596055)) (lf 9150418326558640242840) (lf 136903762043093) (lf 17181941996))) (node (node (node (lf 684626317392527492) (lf 3375385) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6715398561535624495238) (lf 117657945423896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819341497) (lf 1843297)) (node (node (lf 14161240211) (lf 3424585) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 15435874376) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 7584129065)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 6107619411) (lf 9372026984762097385646)) (node (node (lf 10625473221738958618640) (lf 12214255623) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 6107586587) (lf 140754603065534))) (node (node (node (lf 1679493) (lf 3309861) (lf 1679493) (lf 1679493)) (node (lf 792726454291169416) (lf 123156577386536) (lf 792726454291169416) (lf 792726454291169416)) (lf 855787295642878112) (lf 1153045214162190496)) (node (node (lf 117108525703317) (lf 3490135) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 125358687682646) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 15973564586)) (node (node (lf 120409073885339) (lf 1105925) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 1744981) (lf 1153054011731837136)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 8389353501) (lf 17249050873)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 589841) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 52232909938719)) (node (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 102266795671606) (lf 4094009387) (lf 4094009387)) (lf 97926090784102505085681668) (lf 15839568036)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 131956697071716) (lf 12550856883) (lf 12550856883)) (lf 14966989007) (lf 139104396091597)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 119311441748167) (lf 140754200232120))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292319) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 7584145509)) (node (node (lf 31338296188949) (lf 3473779) (lf 31338296188949) (lf 31338296188949)) (lf 99517816152213) (lf 101553901350691461298487312) (lf 140203907735783)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 33539064487963) (lf 136903762043033) (lf 140754468831420))) (node (node (node (lf 630801) (lf 3522841) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 12819308721) (lf 1585320401457250336)) (node (node (lf 46732801122323) (lf 3260753) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 17046683720) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 8121098313)) (node (node (lf 7969822190145161560200) (lf 3441021) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947542) (lf 6107586579) (lf 7584211025)) (node (node (lf 10805829785) (lf 589831) (lf 10805829785) (lf 10805829785)) (lf 105015911276715) (lf 120410684874907) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3309863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 1153025970560958624) (lf 6913024067)) (node (node (lf 7822122132367603810436) (lf 3178845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 138552827412566) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 68727060930605)) (node (node (lf 120409073868947) (lf 1187845) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 119311307530437) (lf 1153054011731607728)) (node (node (lf 11476967587) (lf 16643981319) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 8389402701) (lf 141303956250849))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 801734203301724323) (lf 17046757502) (lf 801734203301724323) (lf 801734203301724323)) (lf 16980091067) (lf 12839492374438240419868)) (node (node (lf 385031) (lf 3244331) (lf 385031) (lf 385031)) (node (lf 1342097980676988962) (lf 12080185396) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5570617411) (lf 6778806341)) (node (node (lf 47830433718291) (lf 3342687) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 131956025983066) (lf 3691421747) (lf 3691421747)) (lf 15906480325) (lf 16980517101)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 117112082825364) (lf 811091))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 105784551419033653416149022)) (node (node (lf 139273) (lf 3506487) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 123157516910646) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 7449927779)) (node (node (lf 118208171532435) (lf 3457383) (lf 118208171532435) (lf 118208171532435)) (node (lf 6863008549520194945170) (lf 136354877866086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14966972615) (lf 1957999)) (node (node (lf 2214846487) (lf 15033171973) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 122609976533143) (lf 8389615675))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 17046839422) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 127008023044291) (lf 7584145481)) (node (node (lf 88520954929301) (lf 3408249) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571348) (lf 1080978823360118928) (lf 17114718439)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 32439015923739) (lf 1117015867454570708) (lf 1720444884831944766))) (node (node (node (lf 630829) (lf 3178785) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 98967321215016) (lf 97318121824421) (lf 97318121824421)) (lf 17248542881) (lf 141302345490593)) (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 16040960171)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 100617327796375) (lf 14295916691) (lf 132507192107185)) (node (node (lf 15100813469) (lf 14362402902) (lf 15100813469) (lf 15100813469)) (lf 855787295844221082) (lf 999919527894007962) (lf 141304358969569)))) (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 11275477032) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 53332690001999)) (node (node (lf 9961593105864873607174) (lf 3457327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12550774955) (lf 123157382692916) (lf 12550774955) (lf 12550774955)) (lf 14161584323) (lf 7315693637)) (node (node (lf 47832446984211) (lf 3490145) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (lf 6376005711) (lf 15906676941)) (node (node (lf 270365) (lf 12214255621) (lf 270365) (lf 270365)) (lf 101717107974313) (lf 47834326425623) (lf 1728691))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 15033573472) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 123710025195679)) (node (node (lf 1187977) (lf 3277113) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839556) (lf 13208364209366475784230)) (node (node (lf 7895918115861830975622) (lf 3342703) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93089501971846011145191444) (lf 138554572243056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1712209) (lf 69826438291535)) (node (node (lf 4228112411) (lf 15435874309) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 999917878962077846) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 14630469704) (lf 7449468967) (lf 7449468967)) (lf 1035945575865442438) (lf 6912811049)) (node (node (lf 119307817394325) (lf 3506553) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 6107603027) (lf 17114718383)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 1117015867454554264) (lf 141304358887615))) (node (node (node (lf 1679505) (lf 3293473) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 116559507521576) (lf 97318121808009) (lf 97318121808009)) (lf 17248526497) (lf 1153045214564909216)) (node (node (lf 117108525670547) (lf 3408215) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 13893198019) (lf 15973843114)) (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (lf 828762948696850582) (lf 14698569923) (lf 141303419347153)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 6510305309) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 12215001142) (lf 125905424130211) (lf 125905424130211)) (lf 16980091061) (lf 69825498701855)) (node (node (lf 1302663) (lf 3424565) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 84023517546408279781031942) (lf 3260771) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 138553498501216) (lf 12550840499) (lf 12550840499)) (lf 7449862223) (lf 139104396091621)) (node (node (lf 10537361557) (lf 589829) (lf 10537361557) (lf 10537361557)) (lf 12416639129) (lf 1540278906820018198) (lf 141303956054201))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 15436226662) (lf 56628540137507) (lf 56628540137507)) (lf 12819325087) (lf 140202833862863)) (node (node (lf 1204243) (lf 3506491) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 130857387475110)) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (node (lf 11363464594523139899412) (lf 139654889193596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62128917192777) (lf 17114734831)) (node (node (lf 6375858207) (lf 16643981317) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 119311441764505) (lf 140754468831420))) (node (node (node (lf 756683911430455428) (lf 3408153) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 119856968712216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819341489) (lf 6510338129)) (node (node (lf 7748434236364146507923) (lf 3457353) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 16107044936) (lf 11879702695) (lf 11879702695)) (lf 5436416071) (lf 8121000009)) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 5839151171) (lf 1974385)) (node (node (lf 10625756950164884652048) (lf 12214919222) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399648939) (lf 104576584825607806998102042) (lf 140754602934462))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (node (lf 828755251310133384) (lf 125355600674856) (lf 828755251310133384) (lf 828755251310133384)) (lf 1153025970829459632) (lf 6913040483)) (node (node (lf 117110136316053) (lf 3539287) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 126458199326806) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 1941613)) (node (node (lf 102815008776339) (lf 1089543) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 5704933397) (lf 1153054011731837104)) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 6510256205) (lf 141304224686305)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1187912) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 69825364451407)) (node (node (lf 1695903) (lf 3359031) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 12214403126) (lf 7315234859) (lf 7315234859)) (lf 97926681115943859833552900) (lf 15369535652)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (lf 16040730831) (lf 139104396091565)) (node (node (lf 12684861589) (lf 14362001413) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 122610110881991) (lf 16711876792))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 16644186232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 17114325175) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 8121016421)) (node (node (lf 10330428900450345598996) (lf 3506547) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916265447589) (lf 132505178595533) (lf 132507192058063)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 33539064422427) (lf 136904298930389) (lf 2089087))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (node (lf 3825541157) (lf 131951596797976) (lf 3825541157) (lf 3825541157)) (lf 12819308705) (lf 123710025179345)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 8121098281)) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 102157552558725185994768402) (lf 7584210993)) (node (node (lf 123705863954585) (lf 1105992) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276699) (lf 122060489244874) (lf 141304359002361))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 138549740404776) (lf 32438747504683) (lf 32438747504683)) (lf 1153024871049330848) (lf 6913024035)) (node (node (lf 7822230218758660702340) (lf 3195229) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 139652339056726) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 68726792429645)) (node (node (lf 837756402579759250) (lf 1089553) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 119311307415701) (lf 1153054011597390000)) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (lf 11658900734477227884572) (lf 8389402653) (lf 17249018097))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 1826911)) (node (node (lf 647175) (lf 3260715) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 6778806309)) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (lf 1062963875027697860) (lf 16175177933)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 118761551593620) (lf 811059))) (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 123710025195735)) (node (node (lf 270353) (lf 3522871) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 125356540198966) (lf 7315234853) (lf 7315234853)) (lf 954875284410613892) (lf 7449927751)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 4228128799) (lf 15033475168) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 999917878962176198) (lf 8523833435))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 9371954918371161194702)) (node (node (lf 12013707411) (lf 3195205) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 7584145449)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 1080987069898670224) (lf 16040911055)) (node (node (lf 14966579351) (lf 10200743943) (lf 14966579351) (lf 14966579351)) (lf 67623924883483) (lf 1008925627905638552) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3211553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (lf 17248526521) (lf 123709622460577)) (node (node (lf 99516071190675) (lf 3490133) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 131955623329876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980291) (lf 15906463915)) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 14698602707) (lf 141303419363537)) (node (node (lf 15100813465) (lf 14630469639) (lf 15100813465) (lf 15100813465)) (lf 855787295844155546) (lf 6510305365) (lf 17249067257)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 69825498701911)) (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 125356405981236) (lf 11745452195) (lf 11745452195)) (lf 13624729795) (lf 7315693605)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (lf 7449747535) (lf 15906676909)) (node (node (lf 237589) (lf 12214902838) (lf 237589) (lf 237589)) (lf 101717107974297) (lf 1540282755446358086) (lf 1720498))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 15301640209) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 123710025162959)) (node (node (lf 1319057) (lf 3359035) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 131407143297191)) (node (node (lf 7896026202252887867526) (lf 3408241) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363464596172608782372) (lf 139654083887216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 6375596059) (lf 15436128358) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 999917328870719638) (lf 8389500989))) (node (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 10201137176) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 9371954918370892693662)) (node (node (lf 14161207443) (lf 3375433) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 15033172040) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 8121098341)) (node (node (lf 119307280490633) (lf 3539321) (lf 119307280490633) (lf 119307280490633)) (lf 34638441930775) (lf 5704933443) (lf 140203773452495)) (node (node (lf 53328528793625) (lf 12080021511) (lf 53328528793625) (lf 53328528793625)) (lf 94905178124557991190806554) (lf 1794139) (lf 141304358756543))) (node (node (node (lf 1286277) (lf 3195173) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12416589985) (lf 1153045214564843680)) (node (node (lf 117110136283283) (lf 3424599) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 119861129461846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698537163) (lf 130857723052202)) (node (node (lf 102814874558611) (lf 3539327) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 14698569875) (lf 141303419347121)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 8389353557) (lf 141304224751857)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 16980091053) (lf 52232909938767)) (node (node (lf 1433735) (lf 3473717) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 130307497435301)) (node (node (lf 87421443301523) (lf 3309923) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 139653010145376) (lf 12148170915) (lf 12148170915)) (lf 14027448523) (lf 132507057823949)) (node (node (lf 12684861595) (lf 1089608) (lf 12684861595) (lf 12684861595)) (lf 16711622839) (lf 1540282755446259734) (lf 17181909208))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 17114325179) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 56630687899719) (lf 15503769766)) (node (node (lf 31337759301653) (lf 3391859) (lf 31337759301653) (lf 31337759301653)) (lf 11363464596172608667668) (lf 101553310987325458780586000) (lf 16175194319)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 34638710399027) (lf 136904298930391) (lf 17181941948))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819341473) (lf 6510338081)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 16643981384) (lf 12819243183) (lf 12819243183)) (lf 5436416069) (lf 8120999977)) (node (node (lf 7969822186296669536392) (lf 3391869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 5839151123) (lf 7584211053)) (node (node (lf 10805829789) (lf 12482723847) (lf 10805829789) (lf 10805829789)) (lf 103916399648923) (lf 122610245066955) (lf 1153061708313116862))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 828759099802173576) (lf 126455112319016) (lf 828759099802173576) (lf 828759099802173576)) (lf 1153025970829459616) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3391835) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 131955757547606) (lf 16174686383) (lf 16174686383)) (lf 630853) (lf 68727060930661)) (node (node (lf 120407194820755) (lf 1106053) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 5704818709) (lf 1085498367919390896)) (node (node (lf 6644129827) (lf 16107044871) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 8389402709) (lf 17249050865)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 69825364451359)) (node (node (lf 1695919) (lf 3408183) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 116560447045686) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 129757741613220)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 138553766936676) (lf 12282388627) (lf 12282388627)) (lf 13893198023) (lf 139104127590605)) (node (node (lf 846764701413228692) (lf 14362386518) (lf 846764701413228692) (lf 846764701413228692)) (lf 12416622761) (lf 122610110881943) (lf 140754200232120))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 16912449553) (lf 96218610196643) (lf 96218610196643)) (lf 17114325167) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3277119) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 6913040457)) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101716973625493) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 123709622493337) (lf 69826438225983))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 2751766537) (lf 136349643374616) (lf 2751766537) (lf 2751766537)) (lf 17248542905) (lf 141302345490649)) (node (node (lf 46732801155093) (lf 3162451) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 7583899689)) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835849238) (lf 14430150867) (lf 13577312605488510795824)) (node (node (lf 15100813471) (lf 14227767303) (lf 15100813471) (lf 15100813471)) (lf 105015911211163) (lf 122060489244826) (lf 141304359002353))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 139649252048936) (lf 32438613270563) (lf 32438613270563)) (lf 1597507) (lf 13060754226330580041762)) (node (node (lf 7822230220957683957892) (lf 3277149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686377) (lf 123159932829786) (lf 16174686377) (lf 16174686377)) (lf 15906480331) (lf 68726792429613)) (node (node (lf 981871590655615122) (lf 1187973) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 118761551708356) (lf 1007715)) (node (node (lf 11476983971) (lf 16912449543) (lf 11476983971) (lf 11476983971)) (lf 12685107381) (lf 8389304397) (lf 17249018081))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 53332690034775)) (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (lf 13356277955) (lf 59930162520101)) (node (node (lf 47830836387863) (lf 3408225) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 16175177901)) (node (node (lf 4093878299) (lf 12080021509) (lf 4093878299) (lf 4093878299)) (lf 11511308765289750265880) (lf 1761367) (lf 679987))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 123710025195727)) (node (node (lf 401425) (lf 3211577) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026932878448541828) (lf 61029808365639)) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638464533) (lf 139653412798566) (lf 31339638464533) (lf 31339638464533)) (lf 16040845519) (lf 69826572574799)) (node (node (lf 6375612447) (lf 15301640197) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 999917878962176150) (lf 8523833403))) (node (node (node (lf 1630343) (lf 3162391) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 98966247473176) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 8265145767599913156766)) (node (node (lf 14161191059) (lf 3227973) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 14227767368) (lf 7449468971) (lf 7449468971)) (lf 963883583311200390) (lf 8121016393)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 1728595) (lf 16040911023)) (node (node (lf 14966841503) (lf 10201653272) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 1117012018962530456) (lf 14093884496544365527102))) (node (node (node (lf 1286289) (lf 3244321) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (lf 12685025441) (lf 1153045214564909264)) (node (node (lf 117108257235091) (lf 3539285) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (lf 14698520779) (lf 16040681643)) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530086) (lf 14430134467) (lf 141303419363505)) (node (node (lf 8264866511433774596240) (lf 14630838362) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 846779546229620890) (lf 6510305357) (lf 141304358904033)))) (node (node (node (node (lf 548899) (lf 3260675) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 12080783412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685058221) (lf 53332690001951)) (node (node (lf 1433745) (lf 3375413) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 126455917625396) (lf 12550791339) (lf 12550791339)) (lf 14161600707) (lf 6778560549)) (node (node (lf 84022336846697872777953286) (lf 3195235) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 131956428636256) (lf 3691405331) (lf 3691405331)) (lf 6375989319) (lf 16980484301)) (node (node (lf 499741) (lf 12482723845) (lf 499741) (lf 499741)) (lf 136901614297269) (lf 12617996332616565440534) (lf 2039929))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 15302008932) (lf 56628540153895) (lf 56628540153895)) (lf 12819325111) (lf 140202833862871)) (node (node (lf 1450129) (lf 3391803) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 139650191573046) (lf 15906218155) (lf 15906218155)) (lf 43435608825923) (lf 15973802182)) (node (node (lf 7896026205551489900678) (lf 3457393) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363464596172608782356) (lf 138555109113976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62128917192783) (lf 13503521126143398363182)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 123709622509781) (lf 1711436586065690684))) (node (node (node (lf 79791760605864921497911300) (lf 3293463) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 116558433779736) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 9371950412022486253726)) (node (node (lf 12013756563) (lf 3408201) (lf 12013756563) (lf 12013756563)) (node (lf 91277957943850287122169894) (lf 15301640264) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 4899528773) (lf 7584129097)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772698647) (lf 5704933395) (lf 140203773452463)) (node (node (lf 53328528777241) (lf 12080701492) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 6376087579) (lf 140754603065566))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (node (lf 828759099802173604) (lf 119858042454056) (lf 828759099802173604) (lf 828759099802173604)) (lf 17248493745) (lf 9445746397715736690848)) (node (node (lf 99516339658901) (lf 3473751) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 123159664394326) (lf 11879702701) (lf 11879702701)) (lf 14698504387) (lf 15839346858)) (node (node (lf 120407060603027) (lf 57349) (lf 120407060603027) (lf 120407060603027)) (lf 855784546461073558) (lf 8043744303020015894674) (lf 132507057660081)) (node (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 8389353549) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 16980091037) (lf 69825364451415)) (node (node (lf 1695879) (lf 3506485) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 139650057355316) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 15839568068)) (node (node (lf 100615582834835) (lf 3342691) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 126459138850916) (lf 12148170899) (lf 12148170899)) (lf 14027448519) (lf 132507057823917)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 12617996332616565440534) (lf 17181909176))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 16107315312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819292335) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 130857387475110)) (node (node (lf 31338296188951) (lf 3424627) (lf 31338296188951) (lf 31338296188951)) (lf 101716973740197) (lf 101553901283135817486237712) (lf 16175194287)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 123709622509721) (lf 16980476092))) (node (node (node (lf 368657) (lf 3490073) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 17248542909) (lf 53332689952801)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 16912449608) (lf 16040468655) (lf 16040468655)) (lf 12101424440460528091144) (lf 6778593321)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947558) (lf 6107586627) (lf 62129856946257)) (node (node (lf 123705863954589) (lf 12483354682) (lf 123705863954589) (lf 123705863954589)) (lf 103916399583387) (lf 122610245066907) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3260711) (lf 1679533) (lf 1679533)) (node (lf 828759099802157192) (lf 131952670539816) (lf 828759099802157192) (lf 828759099802157192)) (lf 1153025970829394080) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3490139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 136353804124246) (lf 11879686313) (lf 11879686313)) (lf 893005) (lf 68727060930637)) (node (node (lf 120409073901723) (lf 139269) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136309) (lf 1531270608053633044) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 6510256157) (lf 17249050849)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 69825364418639)) (node (node (lf 927837191354318982) (lf 3424567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 117659958689846) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 129757741613220)) (node (node (lf 118209782161559) (lf 3408231) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (lf 14966972619) (lf 139104127590573)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 119311441649815) (lf 8523849851))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 16912621692) (lf 100616656707747) (lf 100616656707747)) (lf 17114325151) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3309887) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 6913040425)) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 132506252353741) (lf 140203907735759)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 34638576050203) (lf 136903762026649) (lf 1720444884832075870))) (node (node (node (lf 630789) (lf 3244315) (lf 630789) (lf 630789)) (node (lf 3825606697) (lf 138548666662936) (lf 3825606697) (lf 3825606697)) (lf 12819243169) (lf 123710025179297)) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 8120770601)) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 14698586323) (lf 141303419363565)) (node (node (lf 10805813401) (lf 14228185172) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 122060489179290) (lf 17249067261))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 32438747488291) (lf 100067638165556) (lf 32438747488291) (lf 32438747488291)) (lf 5570601027) (lf 1876069)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 125358956118106) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 13429734148748914294828)) (node (node (lf 981886983952621714) (lf 10200743941) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339638497305) (lf 118761551708308) (lf 1007699)) (node (node (lf 12013854883) (lf 16912539772) (lf 12013854883) (lf 12013854883)) (lf 12685107373) (lf 8389304349) (lf 17248952545))))))
set_option maxRecDepth 524288 in
private def p2470377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6439889ae9817208c4b087c0981308a45f5c02d00561b0435d89af134e0bf45f58c07930e30161988c039122300640c8bff92861e425fec41500f12fee5f4879097f30c441c5836a97ef207c4724be78fca1fc45f34bf5921a225a5f9c95711c12fc64bc89710f361e5c35a8461098a166c0e4809e97df0e943cd4bed8f4e26ea5f5c39d043a09ba5f4c94117c3258c4b04bd18c7216b2442c88502c92f1e402887f05050a06114813701fe0a045e3810913162f844d98be517a12f9e4dd879f136d2f961ca836b0f2e0c643f8898f0f4626da5e8c22917a2263c18c839506d52f465e88be3911e208c4568bb5130e0c141ca836d083e1e5c1e387f107e226da5f0c2290db61b244d78bd513552f7e4b8802717bb0c7418d802497af24fc43a4bc7850208a409b81a901fe016c4bb800112de2eec4d98bd71316044c5da88491096261c404880d10ba20dc0b18165060a0f143d4888f104622b45e3808b05920f1c1f889b717b71fc45ecc3950f2d2f1e4c5822917762f1c4d94bd7845208bc4d589930dba26bc5eac7310d612f4e1dd879697a32ed45e7c3c5130d2f360b187a902c92f2e1e38bc9904622b25e3c50717892f0e18c8bc306dd2f164bc8971072a0db421c8437013d2f0e4bc89710886110404f43c5860a0f0e016802b06610efe1ca879887770e84198898686571c243d9428185021b2c4c9428183520b0c14083c507760f0c1df832a978323b44a38966865726ac1148137005a00ac5dd89b313261b744d786b10e461ce44dd87c112c2208c447832b130e2efe1d08bbd8ff61e5a5ddc6df1325232e41b893f11952ee60458bb9106918562a88615097216325dcc80911020a0a5dbc54b0aed2e165c28890910b2184408888505052ed6188838f06d52ece3fc87948503017402d80030002058c14088611763249c4424baf860a0fc41964bad8dee1be40324bab81da15fa5d4c55d0b62169a5d3c69b0d32140c38b8078974b1a6c34c850309492e662928b9897471d3c292809e97430a443784b9f85c62e7639d809e97371cc43784b9985c6027a5cbc7e10f9d2e56277829100492e4e27e87b097131f743e74b8592ae250a5a8c10d02162d42491c93112452da65b48b8516292dce102869c96d7032c3c64b6996e62da41478291145627ac4d287a516d62bf427784ed16da009404f817906422e425c2c43516d22dcc5c48b130dce2e125c4cb69052227ac4d287a115fa2db45c44b9187c6071c2ee4b8996e62da41478291145627ac4d2879f0f422c5457e84ef16fe00945c0c1790bb92dce5b4829113d626945b98b810f162db457e87a5162a2e2421a83e2971f207448e4b8d82120d625c4c9a513d62da41488b8116da2bf43d08b1317121e9458a83dd17092e264d289eb16d20a445c08b6d15fa1e8458987a5162a2dcc5c44b8b8fbe1ed25c0cb6917022e1e1ef878c97032da45b98b870bc62bf43d28b150f422e045894b898dc61f7c3d94b8197021edc37187d8970f2dcc2f08afd0f4a1e8458a8b13170e1f343da4b8796d2178457e87a116262dcc3d28b1517062e163ef87d097071b8c3e487b297030f643c64b7396d20a3c1488a2b13d626941eb8b73162a100c58987a115fa2db42f18b7f8c7e18f404f4b7d903222441974b75904623a42c64b7396d20f5c14889eb134a1e9457e85e116db15b42b5802496d32da451589eb134a2db458a8b7d16ce1bc45ba83e707ca0c7c1908b7300492dd64f58a2b16da2c545be8b670de21bac5b489a516f62dd458987a115fa13b404f844716e20fa25becb6d162a2da451589eb134a11241f283e90f160c7c190802516ea1bbc5bd8b130f422bf431f85e296f710345ad4b759456269427784e515fa1e84589840d081601e25b6cb69145627ac4d2879f0f4a2c4c57e8b6d09de2dac1f38b71863e0c840124b6b8f3e2c4c2068b6a96db1bbc5ad840d07ce1e2c2f04b69945627ac4d28b69032a2db40bb8b6f16ce2c543cf8b6b16262d6c3774b6f8dd61bc415d84fd00f12db65b68b6996d205e41908afd07c21e9421a8b1496d328ac4f589a516ea05dc0b88b69004a0c7c1f08b6f0dd61bc45ad84ed1626027c3cf8b7096eb2bf43d08b1316ea2c443db87030e122c3c3668b0a96f32c3c3608b0c96ef12d45664b75934a27ac5bb831f004a2dd45b4ca2b13d626940bb817116c213bc5ad86f116261e7c5b44b77934a27ac51583e1037e2dbc37586f109fa2dcc0128b7502e213b403c809f05720b7c1014b7595fa1e943d08b1516261f6c3da4b73945627ac27784eb15fa027c3d28b71888e2c525b7c1bf145627ac4d282e3013e1d242908b150dde1e7c3d28b1315fa05c45ad4b6d95fa1e842018b1296d728ac4d2879f0f4a2c4c57e840b09ce01e25b4cb1516cf1d2c3a4809e96cb20d45b1c065101220a2401c80300212d8627786ee96bf00440328803129e209a5aec96311352d6e388870f00f12d66276863d0bb52d5e18983fd07c52d5621187c096a713a42484b51846608d45a7c0110116201c4a88834969b20245a5c83501152d2640d8958968f12243744b458ace15a40124b4384821ad25a0c11f0b512cfe12386b4967b087434d4b3b95c61b045724b3996722c6c59186b916512ce659c8b170d822c6259cc6bb0d9a2c8259bc17b002601e259ac0330186064c0bd808d00f1) (q (ReplayFast.packedGroup 6 0x56c07f897912e2016c4bb8027000225bc4cd805d077a107c1e0898f02c6217440488351092044c1db89bb0f3e1e9421489b7133e022c20185650a0e0f8c1f28321051e2e5404f863b0bc50ef602e899b000604dc0e5815b01fe25e44b883bd10f626ec3d387a5131e267c21984310aca027c5b3c637111b13b42f1487b92f225c421a843d087e263c04f87a30c8226dc3ef8b670f9d0ef61db89bb0f4e1e7c4c789b716ae100c4c383e318360c644c543b79872267c3d487a1131e26dc20187df07ca1f4c5c187d085db1c7c03c405d876e107c4cd8137035203fc02d802d005600044b783bd00ba262c0898395182621241b4898710120c04198885d112e059440f88e5176e309c4cb405d883e000c09b81a902b603fc02e805b12ee00b40158029000225bc1a88c2b1376108c214898f02c62d5c42d885d130e2014404833110c6223441a888f1122074c0458823103218444b0887b187e30ec4c1826105da310636e8992987f1fec3df8727135d30ae0e5802d00561f9461c899f184a261c1988897103e23945db8c2a987b1f9461dc3ab0f2d307e42e895110910ef61db841f133604dc0d480ff00b600b4015800112de26cc60f898b0226304c4248987101221740b183bd1809307e4d981a901fe0d445dd89b3005a00ac60f8c06985f1ce43e84c1f883e072c0ad839d183e30ec20f815b1872267c1ce8c2f08ea104c6164c3b9376108c5ab898e987325e44b8863903922d9c3ec4c37873a072c617847905fa1b044d74c3592ae2552617c7df185b17a44db4c1f883e072c0ad897912e2016c4bb800112de268c0e98863100a20cc42d8163084610844dd808b0c5e1fac28381c908f20bc404f48778b6a20363fe87948eb72f8444743b793360edc4d98003026e06a407f805b000225bc60f898b0226211c424884b100a20244068863111a217441b816302ca017402d8977005a00ac0148877130630b44d581d3185e26ec3048c35130e0c14198888f1122208c40c896110f61f1c130875b05820bb261acc2f137625e44b88977005a00a4013896f176a304c127824d08722d1404f8507098a022c2d485b1132e2edc46f88e1104620644b0887b0f8e0b041304c2f872a1f9421d836906da1e2c127823a985b260c099805d12ee00b401580290d4230b44dd8c2f1346182461a8987060a0cc44478891104620644b0887b0f8e0984392872d05d930d61ca8971004e0c445da8c1305be094c00f81f706820d14208845701f230ce2d88798985f00b401585b51862261c1828331111e208c4b08c2f0f2930c61c7879a985b072c4b883950fca10ec1b4836d08f20c6c169825290ef0e6443b89ab048e0dac5ef84c3167d21de02d8977005a00ac4b78c2d1376074c3048c31130e0c14198888f104625843e3872b10ed30c64bc897112ee009c4b78bb51826090c11f8439168a027c283808b0e5a1f1c4b0882311be2edc4cb8ba90b62148c2d44bb7805e00ac5db4c2f8ff21f0439289ae985b0e645f84c2b932e30a62d88794983f306c4c38c1f13060e843cb87fb13261b744d74c278b621e6a612c7e518470e843cb4c218aba16a260fcc1b130e0e945f78797183b16d42d889a3132e1fc42fa89b6983700b4015830306620d5c60ccb5d111d2fc63f2879697cb10d45ab43b7800604dc0d480ff00b600044b783b71316044c424884b1012203442e883702c62f945f889aa982f18243e14c158c0a169a5f8cbf11775304e188838906d12fc61238bf9130e0c145f84c0d8aba16bc31785a697e300b4015824717e12f965f28c098d92260a5f2c1cb072221cc4dd843b0d8226bc17e87e908f10ede1db8bbb9776260a5e1c63b0b5921ce4bb896f0f22250441189610f861f042898876876f0edc18083030616261c4c7839d07fa0d0410e89a70da6264a3ebc39d07fa1aec4d3821d06810ede1ab82c39826226a140c2fd08f508ee4bc897104761904321809e847725e44b885ad098a1ab404f843f0fad08de39186b0800704dc0d480ff04520a0411d81091316000c161823717ca26ca11bc7811316260c1148c088007262c4c1822900b6000c000896f083e0b2411b8873101221740b183bd076e0db41cc89b3005a2fe44c3887598060cb2161c0ff035204dc140823b0212262c4c18229005a00ac5e189b307322ed41b6836b130e0c0418c8797131e21d419a82c3111e26ac41186b112c21c8c3e587c113752f0e07f81a9026e0a0411d81091316260c60683010452016c4bb800112de2fe41b78987060a263c0b18bc3088a217428389bb101220d43c8808b12820b2c6054c0d826e0a0411d81091819304e41189410f2130364c58983045203fc604c02d00562fc65fc8c0697d71ccc3e74be389de178a43ac3eb07e226dc30ac7f10f690b0e02d8977005a00ac001800112de0cd44478823115a23a41e382c3046e21cc43a8809101a217441b81650c2a022a43bc72d01152086410889884770a044c18229026e06a407f805b000600044b78beb1316044c424884d17f22024408898710ba21dc0b18165046e08ec18287a9058630244d98be307892fae4cd8281130604dc0ad80ff06a62fac4d98229181a2fc44d54c118756303e17e827497e304cc4b88979004e01440e583ab04ea0bc45f84c0d87561e5c3fd89af0d86264a5f5c98304522fac4d586b11326) (ReplayFast.packedGroup 6 0x262c1ca8c4507822f3c4c7491d92f200bc016802b004e17d44db87b50f620fac2098417082a1bcc4c38079066a1c742bb8895134e1e0c40e891d0d2532363c3857697a71e5c5e983a10606261a645c5b5134616c44cb802d005617d44db87b507d6104c2018987131e0cd41828c6d91260f2440d88b098d72f143ca4c4f890e13225e2c99b183a313c4cd80ff0ffa1fc44d189b718ca1f944dd87f1136e1ff44d1897912e215745d485a90a4617a42be899f090e18ec264809f18d6262c1278bc498d725c40138423131e2dc43c64c4f933603fc3fe87f10fca1fec4d189b7137626bc62785b118c9313e4c98c650a6600bc014855d175216a430284ad09ae313c4664b9f86060cc25bfc17907d1217638a80789013104c3da43b98e021dd202ec72b0f7d000e07f815b00ba000c0848b7f1315000e0d4805d173e21744048849000600ac014800112de044c636805d1336000c1dc83bb86e22f9c3cb43b98f021dfc017802b005205044298819112223842bb89970b622f9c1dd405d800603fc02e810913160ee463589b2990f1c543bd4c6f8e3231ba62dc43b18250ee602e81091316056c07f83b9083e0e541b4878b17be1e5c3fe87f118b6268a5a4cb4911250ee602e81091316000c07f83b9190e26ec3f28c88990f03fc001805d0212262c1dc8c8719130dc43cb4c878ffa1fec4d18c83935e18343e189611046241432c853313250ee6014802b0282214441189611906306c4c3883510a62064448802d072a31144c783b9066131162178c44990b091c3584c838ffa1f944d189bb02c718343e1405d800603fc02e816318d731ac5fcc3850706260c4c38bf918f7091c63d89aa9903190463fc74d0f9d31f626b899298f71b1c4c94c6b805600a46354c7997c2241241ac02d005600a40a0833506a730fc42941639366016c0d4800112de01741a581131092202442e816502c6266c001835306e220d43cb4c7785be027a616c7270e52022a1a9c02b00520504429881911220f144c3883506a616d42d889a30bca265a41ac7fd0fe230b44d14353871e1e6202ec99b000606a4015802913160d4c1a68351106a017263ac857103e252c3c84c738c22318e32c850d8a1a1efa629c3a10f3120d60158029106a31ac4d94c3f92ae224241ac05b12ee00ac014800112de1ff43f289a3137610a4211816310ba202441a808b0c2230fc4b0882310a205021a9c003005600a46318c53069e0d4c02ec14110a6215c40c881f1122252c5e9805c9717104c5c54bd3805a00ac5e94c718c4a169a1ddc02d00560eec3cc4c5398c6000c0ad80ff18a60dc41be87971365314e015802902822144411889b06ae0c0c1858987131e314c5f289ba98df1c6c03c4c63800606a4015802918c60d3c0a0885110ae208c40f8961129631bc4d18c7113761f9402e4c7180b625dc000896f0f861f04308860905962f6a637c7fd00b9318e00180ff005600a463189bb0fca31b64d9837d18d71e440a08c699296319e486885698c7314c1bc837506fa260c4c389b30ffa1fc44d189b718c631962fa899698c716c45f74c53805e00ac014814110a2214c42b88231032207c44d896111c2252c6294c619036251242dc94f10b531663e185130f81314e3e183570f2218143c389b30aee2ea44cb4bdb8116059441a83b592a2217202ec7911365000e0d4815b01fe04dc001805d0212262c1da8b7f96fe10ec21789bb179b1e9c4c74b7f92f225c45e689b70f421e8c3cf899f131e26ec18c83e918a61f4c1b782d916fd2f364bc8971179a263c3d387a91376267c3ef87d10fa61d2c5bf4bcd863231625cfc05b00022f321dac98b03962e7c4d183b5083e10ec4dd860d18ba26cc1ca8bdb136e1f0c4b08823111e1e5c620c395085e263c3fd8457135e00b45d7898706222ed41a08c611882260a630c247043a26ac35c89a698bf313c4474c5d8c1a31521dac9a31316056c1da89b3072a0da43c58bdf1896316e4db85e9133e13bc2f04c4b8fe21e5a1dac98b005a00ac01487911286252440c881d112221f41da8c13130e0cd41f5847508ee0e441738c46876b262c4d183b502b6312c4c78c5386320da423283e29897314c4db43b582b60ed46258987189a0c04182898f18b3100c1f14c4d805a00ac6024c438e661f421dac05b12ee00b4015800112de1f7c3fa8791137626bc4a089430c1a208c40c896111221f0c3df82cd0e4e022c41a8c131012261c42e8331066a0ed40b14b9f9316072c02d8977000219440e98863100a216c0b18165189a10ec4dd861718b226cc3fe8b9f136e00b46218c1b175e261a5cfc7fd005a00ac5cf8987060a310c1984c59887626ec20f8c558f222fa43e14b9f8fee25e44b884370872027c013841306220e2423d834106d60ac40fb826304460bfc12987130a7a2e7c3b84c4d931600b40158c4d13660e543fe83c108ea261c1f58c43066931366268c55136d315e2c685110f7d31564c58c53805a304c4c38c03175d314639387be989f208c4b087c2989b262c016802b0fee312c4c383051809312e209838908e9312617e8478988f09844c14c4586320da2621c897103e23946158997187316ec3ca4c2b805e00ac5c14c1b871e1e5a5dbc633172b1d243e74b838a9215da1e0c311071e0da21dec81d10f90ede3c4888f12c624ca02ec1cb0352))) (q (ReplayFast.packedGroup 6 0x2e6263dc6dd15a922f626288bc98eb159c2618c750d5e16b439e873b024e027a63ac02309861abc35a873d04a1319656685b515912fb65f68c6514d21b445674c658dba1b3c5394c478e7a1de261bc0ad0162288c51585b50cdd30b639c8a32980f2b6436b8b1e97db2fb458c471f8f621c7438f8c069843303438d80af0162286c3bd86d70e2628ba606c035006e265436b8c098d3626a238dc7b10e361c64603c079082e1ed2602c37f009605025fccafb0b622baa5f6cad30dae29da5e9cbbb15a21b5c53a4bbb8d7a1afc5344b9d88761f4a4b8c413068525be2d98c2092c31cc435749198e7a2e72481c2f704ed238611f836a91b3121c34d48d39262234a45ec73b0d5d22b611486b6912309341b5487d8e721ac243dc42302c521ce11486b090af0eb43cc483d97c2254a02dc9b300b600044bf8823875a1e5a40ec733172d016e4d98bd3103a00044bf87f100b5207e411896102c5207600083ad12fd2066306816310232f042c647d7928e23b209bc96311d1016e4db879b0b7e3192002c5b90f35000607f813713660004084898b17f20004084898b026e26cc07f80050f221f5c02d89ba8faf1e043be802d00561e9c3cf898f136e301c017802d08121e444a1881912321edc37987090d26269a32bc08b085a20e449388bc866b087434c4005800204244c581371366041c07f800513761e4402dc43b1826261c016802b0052250c4a4894b1032207440f889110fa215c198833502820c041f581cb06d20dbc1c882291306098417386db107a11da002c02b00521e444a1894b1032207c44888570282001432b8986800b1e444a4881d10fa2504411896100b625dc016802912de0c446098389083e0dac3e187c102c608a430f81d310c620144198005011626ac1608247188d08ee38187b0800304dc4d980ff1336000411d837107060df44c3898b188a304c4c7887b17d908ee00080ff026e26cc3c8899b0f021dfc099802f005a00ac01489431296206440f889111c2215c19885770282261c4cb855d0fae26ec4088c83047520f63f489ae90231b2435d8983134e0e7410e8be7131e1e8c5c589b68faf1e9c4c7853986261e32000c0ff026e26cc000853913160e0c60088910caf0f144c78c4507222eea29cc13713660e0c286c02d0056000e1818c04800304dc4d98003131603fc4c3831107120dac000838518f6260a285c21d06ab1c0434c4001826e26cc001898b01fe261c4cd8c13087626ec20f805b12ee00ac014800112de1e444a089491296208c40e881f12c2234c42b87c3028206c432b811303a6211c4a788628503142c2864005862221cc20f836907163022001c0ff026e26cc4c3883d000600144dd8281101226da140c37d133600ac0148c750282072c14089a306aa1e4225ec39d18910d5660689970c5e00bc01580291286252440c881d11c2234c6484281805200ac1be899b18ea050409987911282208c45685f5132e08ec36482811306107c61b899f0c721f4a11dc99b0aba072c4bc8971004e26ac61689af13261b7c0288983073a0bf423c8275087a08ea140c1cb0d921f5c3608983135e017c1f583fd0792263a002c987107a001202fc39d05010016014802b026e26cc1be899b01fe041463a81410396017c02d8977005e00144b7879112822524411881d12c221f446983550f821f0c289865703a6218c4348805102220cc46488d9120621cc25e853918f90d560168029083e0d54211898f07fa11dc23a82e7073a311a648c5771326151c2d6866d095a323e29584d6907b04dc4d98987133603fc41e89b70fbe1fdc20989bb13460df43c88971005600a401389411292252c411881d103e258446988570282195c3e1841f0846263c18983e10522322e5a2878c907b04dc4d9883d1376320e3f489af185b1b644c94c1d85e211c25f3c31307fa0d023ebc6c913060c0418587d7131d20f64c38029005604dc4d9837d0f22252c40f88570282252440e88d31282208c4b0810500b625dc017896f107a268c0e987ff10c626bc402883312061f043df84290116143c2858c7c920725dc4b78c2c907b1eec014802b026e26cc1be87911296207c42b81410396252440e88d31282208c4b087ab01fe194440086570f86107c211898f07fa2eec40dc39d05fa11c232bc02f0052181432b8609133e15942d684ad18f9205e48183bb8116205c41e41378776042409b898b17ce2f6209bc0ff077604244c5881b026e30746444c7187e20f2260ec371005a00ac60e89870ffa1fc43f287fb188a268c4db89bb135e263c306830507e20ccc44888191326241c620c5330cb130761e0841f0ffa1f943fd89a3190626ea40dc3bb0212262c07f800317b2206c5e9c7fd1345206e4c58bd30f261fc43f28c45136e26ec4c7860d1036261c609841f02c62584411888f18812f4e4c58bc5872a1e6a40dc02d060a0fc45d7888f1126208c40d88ad12c225641e587bf0f5e247613c87230de61baa1ddc0ff13362f141dd8be7123a268c2da8794979b1594638491d97ce1e043bf802f005a00ac60e85b1132e15dc472881f112e0cc44c383a1123a2f4c43d898b137631145e64c1d97ce1e525e2c99b178a30746444c6b86e21e6260ecc1d179f0dc43cd4bc59336000c07f8bc518d616d42d889a3132e322c20f891d923a239440f889717a6) (q (ReplayFast.packedGroup 6 0x11c435886af1b8609143cd80d1098613046ee4e038fca380657386d9158d37fe0e083e29bfb14fc3364df581ae04ea5d6c7050e0e01e2402c79f0e4e1ca45d68df1100a37d2419c83301152eb63cf8df10bf62eb26fdc4e10dd137e631487d28d531aa41ab4df7854a0cb26fac7af07f20fdc2fc80649be70b3416583569be310ac6f7c6130f852eb64028bac9bdb036c1fc832e9bd706341974de999ae1e1c1ad4de793be287c4cc87230e4a2b8c35786b1098a130c1228241013e009431881dd02e6379609181c8905f0194480882e9bc715442c64de18b96169a6efc5e915b9377604f81d90b89376e332877a9bb31dcc28087789baf36ac5424db1837611e26d7c30302120dd41ad8ce10b2903465b8802507c603443c64cfb84ea36bc23882450f162dc467d84c30d5e16b40dd8db09aa7354c1ad4dd583c611da6e9c79f0f5d201e4038010918f24fc4634dd181aa0cba462c9511189373e20187b29b9b1c8c35886af045212b41ad87870b25372e4a388ed0b21371639187bd1b89372625685949b8f030c0c980fc9b8b165425686b29b8707fc0fe83e09b831c8c6dfc4ad0d5d3066181827704ea0814114832d18320d6a6dec109149d36ee3a286ae9b732f0466b4db792ae25543d74db58e861f625a2c78b168a36ce14883e09b63149c04f4daf87c6369c2384dab843a2f9a67dc1b708d633ea6d3c1b50322079a5b6c3911b4e2b9c5b6879699172b8435e8ac696db322c56d839106320d9c50f89df188a090c6d38ae71b562bac11f8b6c9b3b0fac3d74b6d8722311407f831913be26643fe8d9d15be259c306894711da16445b68da89b571f946d54dad89d61242645c9df07220c641b38999047e322a6d5c7d10fa6149c0e2809e9b53154456e4da787220c641b382471b4b2b8c6d1c6c7158d342e4a0896311d225144a389671a161efa6d0c3e907c206545b7485d8e2e2172464c94f1191367e3a18ae29b3b1fec3f887fd0fca2b945748adf15d61e7c66281630e4a107c5718d9b848e0d9a6ccc30b08460f226cbc24d06dd36562af87b51946364e2ed82bb032a2e4c03c4d918386071c5d44d8f8f2233642ca4d8d885618843e14d8b8c161964284858c9b130d141a0819b01f1361e21c811b06d12e965d28d85806e1a6a6c1c03504262d126c0c5010a8124d649a87889aff084c34c4c77808a31da6bec033006e16026bdc353065d35e61828303153135de2ae85b10afd35d64fd809e9ae7070c2d64d71832a1782419c94f1065337e3c48cdf0b1935be01980370b0535b621a87d89ad71ce46a84d698116043c41c89271099359e182832c9acb1f6c3e74d638fc21e526b0c7fb0ef533163cf8cc499cb1e546728796997325f44e18cb89abf2dc45b64d558e8635521dcc0b1015e1cc41dc48e3928e238a48dc94712352db65b6878c9abb104c1a34855928e21526adc7f10f2935663f287d29aaf1fec3ca4d558fca1f3a468c94711a1229646188a49aa703fc2d64d518fd21f3a6a7c41f08ed353604680671a97033c0bd4d498f1a2f764be89c317b9351e2b2878c9a8b1c8c3754d4386021e326a0c3a908e133ee0948c9d01920f8a665ccfb1475330605780ad083e33046658478998302bc0568cc09a7f13c43744d3d8e621dd269dc2410d6134e66948a329a6f107c1b34d3586321e32699c7fd147533c63ff8cf09a6324c44974d2f840a1a62696cd030b1934ae18b878c9a531b1c50d4bf58aba1692472c8e517ea0cba693c6cf146d349639284b51a4720443df4d2199c20d622b7c01f004615ba46fcb5d11bd2d461ac8b5106ad20de41b808a9a3f042425a8592985b1de43638c2c9a3b1d0c3e74d1b811620e4493886903a1346636c8a369a2f1f7c5ce4d1585860d62485c90d1215344e3c584ef16c20f7c2f14d1185220fa2687c4ad01fe1652686c55119ad342e3bf85909a131bcc34c4d07815e02ac3c8837d070a284c50586c1193628ca682c55f0f19340e09b8904980330044aa4cf199e228da680c7510dd133fe18983e299fb03cc0ac4cfb8da6286a67cc42f142d33de076834699eb047c4b74cf38e461efa465c8cb011533c636c8a1a99df03741984ced86ae33ae4b3889f928e227a490c947124133a608f839302ad339e38187b299cb0eb42e24ce380d225f40fd822099c323c448688a299bf23ac4ab893499bb0c443c64cdb8e861f4266cc1371281335e0848590999f333c1974cd587d60cb2669cc1906b1334605780ab07323262667c137111d33362b6817a99970e545094cc9874a1e5a663c24d0d6d331630687be99870c2c1ac4cc1883e108c23b8403142d32fe2a98802997b1fcc3d84cbb8a9a153c5af4cb9862a0c5c0124cb79136258c42844d18b26134409e480792a2201a5b2cb65011532d6084859299670c0c1ac4cb1874a09da657c0db065d2e0e06e8b82995b18142ee4827904e0192655c6050cd92d361c18790905310d423b4805969a20a2401c805100532a625a858c994f10ec23c4ca581ba0cba5b3c56516cd24a6045872f10762404494436183ee0d841a24ca38abe177238dc7f50e35328638c87b0993f19cc3988b22990f14fc6434c9d819604a264dc3911933091c13a4bfd882e2ff264bc50109fe1a5a64ac73d1927092c3584c9187220d9a641cc830e3a1ec2641c2ed0f6131f63e787d3087e) (ReplayFast.packedGroup 6 0x243e49b878891bb24cc3c4488b92721e2233ec90f0cf9222648b867c9077244c33e4839922219f2418c9150cf9156e46e855a859f222c16742a791120a9a045c83b011520b641c808a80cb20c4032482b9056019240ac82d00c9004640a80109027204c008480f901e0042405c80b0021375e36086c715a531d600e8c7498431fd46104d978f222c4263ec04718f90d8618d836090f71e9c43d4d878636365a63dc3931b0d2e8e36d8c7a8a1b0ddc2864b55808e2e8a088c03b0221074605281d083a702940e940e18056038225dc7a716a9083e016820e822700ec089410f8076043a11cc03d0471126601f84ba805f00bc24c449b805e126a29ac0a90a690136014804c8a6f02a429b404f8052013a6e3c79f0f8136ae1d08be69b4f0e746d54d8181623602627c047189d32760218c9c8a8b02c42a244c7808e131a265c0470995132602384c8895300dc25440538082014a2a0c0b10a81150e058854281ef00cc07b40fb806603ea07cc03301f103f601980fc85ff02bc17f4051808201420f3c0ad03cd2e660238b988253010c094412b808604aa097c043025d04b6021812c84a301141284131808604c2252c0370949089e01a822684ab011412a4253808a094a253c037094d12ae01b84aa844b00d41124223806a088a110c035044125160568da6923300cc6e348ed8632366a46cc70b0d31034606889df143e10c4219809f11b2251447682fd12321de46afc5170d5d33ee26286b6968b19b433381e50b8d23b64768b4496db13146dd494596da23640688cfb06e20eac2288ae70f2225144a389671abe339c5744d5f81a210d4575841f0f3e357c3e04cfb91b233ec5748dcd88061ed26c1c4ed0dd133ee5b68ae311b203442178a9d086a2bac20f879f19f62b9c6af87c112ce251c4a28d8315c2375c3c84da383be11ea6c1c6bb15cd357e57382fd1bcd33ee46c879698bb149c28c877898331dcc28d877a96db23b459d8ae691db30ec46cc8d918322b8246cc0d1086a2bac5b687f515d21e7c3ff8adf11b223b457389df143e10c4219809f085e2a7420f8dd7117a317456d4c1991da2b9c5b8c6d3158d2db64768b459c022b924aac6cd15c124be27687450dd123b646c80d108ba10bc54e843515d6277c50f84310866027c20f8a1d132e27744cc87fb0fe21ff45728ae915be24bc6d58a8512aa251c4768dbb095a13142608adb16e218343c685470b1925563cf895912ce20143e0492f8ff62b9457086cf158d236657188d91b462b9a46ccae30ff6226e7048ae491330dd45c640d193be287c4cc889b11b22b1c70a8ae311320b9c17e82f115ca1b643678ae715c20eac3cb84690fe21ff43f28ae915be2bac299895515b633144b48931125e1d7437986970d32084c13180d1090e1ad24aacdcd168a1a6413186b50f1a130c5b84899958e385457188d912aa30ec5638e1515c6236444c895595ce1b647084899958e38545718e1715c2236444d8b6d153a277c50f899907561fc43fe87e51b562ba456f8aeb150a1e7c67d83eb08020ffc03c889915b633144b2895712aa1ebc2f486f315ba1a5c34c849f0426357a44cc3030f36277c50f89990b72293c028837504ee09d460c82051b061ab407f832d0b5a226430288c312da1efa67dc7f115d21f9457587fb15ca2b1c1d587fd15be2db43cd85331c2a2b8c44d89df143e266423881cb19f62b6c3068e19998a31e663c865899f71ff41d585b900a233ea70bc6d30d9e2b9c3fd8ae49c2b1b0c3638ae515ce384e1d58bbc91d323a43c84e118e622b926e6c70d0dc61c2c3a28dcd07c9383e10d827691b3226c5b68a9d143e266446c8ac71c222b8c3e88aeb18762b9c36c86d315ca2b8417e87731bae1de4389885d15d2100423b81e31c1e22f46c04e11943e266436186c70d7a2b945738ae105fa1dcc1d5885d080211ca707cadf15ce2b6c706cbfb1989373604f816900f123666e682fd08d22b9446c8dcd05fa382e5728ae31c131b0c5634de58dca17826e6c89b16da2a744ef8a1f133237345738ac70db21b4c3638ae515c22b8c3f487f50ffe2bac5748adf0f3e375c3c88945128e259c3df8cc50c0a182456d8add117a1ac43578e09048a0904261846b013e00940bb8de49baf0dc41bb8dd69c131e7c4ef8a1f13321efc662860915b62b7445e86b10d5e0914261809f16e205dc1f14893928e224a701c947128a1e426eec21b0d31373650f89990ff61ff45728ac70d861b3c5718ae11bba10041ff8db700f1226e44d8dcd05fa380a703c19108e938163068dae9b9b226c3918a1f1332373420083ff00f23764701cae5158e1b6461d8ae69b9b226c391847307562b9c56386d90da637345724de78e462b8c59d86bb1b9b1dcc3808ae09137226c57287fb15ce1ffc17e8723143e2b1c3698ae10e021ba43ba851509f2150244dc723113611a47018aeb0e4a2b8c46cc9df13321ac43578dc304c62b1c3678ae111b2034244dc89b0e46100450f899907fe01e456386cf15c236de38586e909f61a5a474cdb71285226e3918b6d153a380c575872515c638146f387fd15b62b9c474837107520e74527889b150923a63918e0315d61c945718e050ffa2b9c3668ae11bce2b6c5b68a9d08e236ac0f28a85149e0ddc44dcb4d021225044b1889b11d23732702ce011bbb277c50f89990756)))) (q (q (ReplayFast.packedGroup 6 0x19cc3df87231cd226b45198e9e9cd303fc6c38cc1072a0da43c5831d1ade1ed44ed8e9317f9367e5898d65934a28ac74f488b9cd2107c7368ea711161ea457f8a6f160e359436a8b049acb35941718749087e2e3e513801d0032006c480488b911639ac6cf8a6b15ba2b6c5428ae70aa20c141c08791128623d45c787ce9b3f367c57b8a6d133628844f08aed150e2bbc1c0820d0a9639ca6cfc5491b3e39ec53186d5152539ee2a485e5133e27945128a6f160a08341c08e738f223a0c4a14d9f94e22c445458381060a1e444a188f51ce61f3a445ce6b111629ac56e8adb150a2ba41068551060a35945c788c3111e10ec54e83731d1d2e3e3398d9e91173a242a48b8f14de2a24583820d060a359444586730e862c025c7c5e50a922c4c5388a8b1aca08341828e731117222c3c48b8f10421ec43da86f307d61a4c2ba83329ce719cc73e4e6d9cbe3a9c7528e6d1cf61f0c4b38c611d463aa42f28a6b1ce62b9a755c30511e93aa65378b051ce739cc3c84ea394e22c447398d969cdb3a8c72f8e6c9d133a245764e6d9d4a39b4748c9a1144e3a7c5834e6d9cda17945854e6d9cda17945454e6d9cda1f0c2f28b149cdb25942f28b1314e208347484e699cda1f4c7348ea795722acc2f28ab69cd33a947348e6e9d4b1e9c3d48b089cd339a4751cae91d43266450f8e9f8f623a1e3da841716b539a67438e689ad310946b4484b909620da74acbd915493a1e7438e950bca29c274ec5c50f313a6e18d82529d3338cc74bc8f512c93a56106854b1cbe3a242f28b15162626945158e9111d625942c685911c6612b407f8aa3072a0da43c5831b063a278c7498bfd0f693a4e5c984910a061ec2748cc3f19123a3e6b38e8d87d61ed2745c1d1102a21a2744c5e515dd3a1e72f8b0915fa29bc5768c890a92083451289e5133e3a0c4b28e331d0b2f645504e83860a30fc47a83311ace19d433b80df01b20fb440185f3104d3a0633988f49cff2a243038a869cfb1d0c5864e7b9c9a2cc273cc3ed16bd39b67368e7795ce2c4473ac5e5160939ce1c086d5151939b67368a711ce329ac2f28a6e9cdf2a1454585e5151139b636a8e6b95c239a658585e515fd399e63985f316c93996732837b070229fa732ca6306ee2992731c7a70f4a2ada72fce5f1cc22bf430b8aee9cc318243068aec9cbf2c5457d86071611397618583569cb72c442f48b049cb31904321801c8a630a446d0452f8a6214bc5b24e5781ea10441a14e5582121652729ce5314ca0e145244e5386fa0dec5224e51953638cc5584e4f962a17a45844e4d963e392e36a8a7c9c93217403c84a30d39391e16e82e10405391612586b69c872aac5608e33166139061488bad0dd538fe5d686e89c7b027428f8e3b8de20abc1494e39808e010c2d4412f838a04ba71bc1c102f538d6048808d0c99361601a8d849c67108c3e14e318a4e1d44717c0990c9938b601a80330689192618a878c8c8b192404d86449c57025c049864c9c531e8c3cf8ac49c4f15843c64e25838a04aa711c77f0f021644710cce106b5387e36886db163538761a18349062a088a029c0ab00a5386e02981589c2f157c25084ef0b061ba415785e10e162cd270ac013002a0c8a708cb0b0bd22bfa704ca5302122a82700caed0bd22bba501c023040213c4378495193f6280c4a84de7806e12844f14d3f862e158c3c64c83824a0da2501c7af07e22a2c4ffc5e9151127ee3d087a3156d27de17f82b513e70aa437549ef920217a449c49eb891212744eb49e787e21e8c37a89cb16921eba4f1c323008601141b649df8bc2275c03a817a93b7011c02286b693af1ba4157872093a71a744b1c1f912c5273e37586990402258a4e5c20d175d271e1a28343056e088a4e1c55f09de139c253857c92eb13bc24842af8dd20abc3784963855608824abcb47094634fa4a8cab90bd22ada4a7c7f7190500964d88024928f26744a3493f933224fa49ec98d127924ee4dc893a9273269449c4937936a24da49ac9bd126924ce4ca89329263262449849279302249a48bc9ad122d24564d4891492272614489490f9322243a480c9a11201027e4be809e918325f4460404180620102029c03100a501460188050809b028c026404f8146013a026c0390099013e01c804e813f25d404f401d803a027a00dc01b013d006600c809e804b27dc012494793c6009249fc9df004924f64e98024927727fc012493993d6009249bc9fb004924d650180249267276c0124931939e0092493c9c70049245e4f98024922b27bc012491393960092487c9d7004924064f380249183270c0124095812a0092049c0930049011e0238024808b011401240418082009204bc0970049010e021802480cb2304032401191820042045c9010115204e480881290d72404435484f9202213a41dc927107520b6493882c902b249c40a480f924e203a41cc93f1071202e49f880a915324fc454486f927e21ba425c93f1095210e49f8842904b24fc412467d92a219f247dc95111f523564a888d491032544440486d92a221b2420c9511081156e4a7855a90ff253c43f4847929e211a486c947121d23d64ab893491bb255c47a48af92ae22ba461c96311b922d646188b490b3230c42c48f7921a23da478c90d11e10b3e49882ce854f24c41534789927a1e22488c93b0f11) (q (ReplayFast.packedGroup 6 0x1ed43d88d930bb9289e18283b30abe1ed43d882bb18be01ac71b8d77144e2cd46564c5f8f621c2462f4e378f6a0fac5118e35194633040ad81631b2b3bfc1e44c5f8f6a1ec415d855f1ade365462f819b00f22e4c2f08d71818638da62fc2bb0abe35bc2c18503094e01e42448d70944f0aec1f58d6f0b6235dc2be879901aa066c281837100f20cbc6608c5e82bf289c0af8e6e9e071b7c541415f82be367a77fc8b512d939d606e8efd14a9057e513815f15d6179458449a18e121a720afca2702be39c473a89a09ddf17dc2f98b629dbb0e04741c3051db939d67388e750bca1b547778afe9ceb39c45748ecf0daa2b824d0c9a115d2179458349a19d4a39d44d0860915ba2c147418f029df71c9425d4cbb840e082c65d4e839e0e182432a8eff041a28944f2899f06fe037474188531df53c1e30483050caa15cc77f820d06fe0cc444b8c671df7301456549a193423bec2f28ae69e0b16a42d384c3097e192c04c82529df73a942f28e331df32f6454e4e759df239d45734ef992ce3be43048add10aa1e542dc8a531596037432a8c049df33be477d8f039d9e2bfa780c54d0a9e200a77fca531dfb16e442b4efb8dae2b2a77ccef90bca3b3c5704ef99df20dc41bf87990b7217945274ef9841a25941828ef911ea152c36b8ac69df3259c449830506620f0c4b5890b12ca1e0c3ca85b91ce63a8406e89c51d053b6e08f81529d6703745224eaf8c0a03fc5d445598ab2202a513cedb02be3abc75986d5144d3ace51386d71d6630a45974ef7946227c45b24ef58dbe2b3a779c55d0b663bc608f85a69ddf3b3c5834eed8aae23d276dcedb1d9e3bae53d8ee9965e3b9e36f8ad69dcb1a6c34b8ee385720882770cc970a813b7e08f83689dbb0fb4105832c9db730a40af46a7872a2a6a0afc15f0d4e3b3c76ccae9160e17945894ed79c6639ea5bacb7512813b567198ed397b229fa768cbd915453b3e38487b09d9b0944765c0231d9307dc5d24eb997821efa753cd2515991a9e0af8e5f1d4a1a9c75c8b0715f22ccc2a88bd9155a38cc4b387d719ae3a9a763cd2515ad3b161df8a9e9d87108c1ac4eb99d723ab2760c9650f7d3afe29284c69d77335c5544eb99d723a4438987b09d731b74759c99514363a7a748ca3713623a7a66ac7130d311a9e2b8815f0cfe397c7528cd5160e2c4c54a8b2f15f229ec5998551060a0e043c88943128230fc47a8be10d4d33567598e6d1d223ab472f8ebb19aa259c6308eb89d1303c42c24d658ac212842484cd59d4a335461f867f1d2e26842b88d650d4f0e041e287c3084a109c3df87830f2225044a58137121616342c88e73007e121435385111d1220dc10388389d770c147528ebb14de154466f88f5095a25943df86a50e461abc53a4ebb860a3a9466a88f50aa2268266ac9431d71145e28b854082bf057c513cb1d1352222e5178e9e82bf19141d9888b0ae2397c752815f144e2c1c5898a95165e26dc57c8a7b166615445f4820d19a9289e5138e91933a3a42513ceb31cbe3a945138ebb13413af6213842516c93aee18285511186250475d8b3117d229f275dc3050aa223d44b287bf0e463aec53c86bb19be36fc53a4ebb860a154446189411d732fa474b4e93860a154447a89650f86244447888c3111e24147498cde97d30e043c84a279aca397c7528e6d17d226864d08a271d3d2fa65f48eac903f207c4a04cd5928625044a58c3f026e2f84485858d0b223a243e14be99d2e0e043c88be919a93a5e4da8a3b1d3d33563e1841f041a1e0c18285711d7230fc74b8e9f015a02bc51d84770702335274bc7c3004e26d41c0879112823a5c4a54eb98f86109c33a86730f0623ac483858d1ce61b5c4654e97826e242c2c68e939d1216420afce5f02be267457c8e9194463a7a0afc15f1d2139e61858e9682bf15447528d9f02be107c7498a9513fa28f44db8a7b16660c14106816312ce224c3eb890d0b2219d433b85eb0bce39e4753cea914bd3a4e759841f0aa20c147498ead1cda083433b8675083e15443c7816312ce25ac44987d7121617ac2f3858d0b2239cc01f805b1cf23a9a75bc5bf07361e62753cea91d4d057e0af8eb5952a3ace50789891d3d3ac60b08b5e82bf057c757ca7b1d5b2614734ca0b1d3d057e7528e6902bd3a4e47a89650f8639b20afc3050aa215c40af88c3122223d4482888f11e2259473985910f863a4a0afc5e70bd608342a886750cee057c4fe8a3d136e2ccc0b189671d52224c3eb8a5f0b2239e61bf81031cf2359a0afce6d0cee19d410683050aa21e3c0b1896712ca224c3eb88af0b1a164401f805b0f6a0fac1998d67079202d41b9837f02be201c424810e9d5316fc42b4ea7940e3a8e4c08e9e9cd3083418285510f1e15c47528e691186244447a8cdf120a223c47889651ce6164402d8e891d271e3c02d820d060a15442f585e717b22abc1b98cd70216359c19880e107da3a3e421882a9d1306bc739803f084a1efc288882d1066211418285eb0bce209c1f683331ace02d41bf80e09cd339a45998e7d884639ee5ec8aac9cd339a461f8e6d041a39ec66083950f3216fc74f87b513020fac1bf8d669cd3154447585910b1a3a947348e6d1cf7108c4c68a131d3d232e01f84250f7e144446584989ce702a405286589cd312b44b28e691cdb26f45218e9e9cd3) (ReplayFast.packedGroup 6 0x10942138dd0989b0c143068d8f1e8e31344d94d8f807e00ec6c789f89e8f17e41f887af0bf617347a24b5f9ace3a0c1038b5e9e8b18344588425084e0c147688e7516c63a0c14d888f079604dc0b28f438aaa02ec2c84bdf8bf217ec212842717be2bdc4cd89e11ba31e444a18c3f1d062d8c5a586111ce92f7e211841f076615945ef8dd113f227744e886d5072616cc08f89ed06d20c6c18e8de70af92f7e4d9899713161b542d98393023e269c1b48bdf1e8312842be468196c620bc5a589250e4e1a0437f4f3f860a3a0c1978815016e21840b24dd18aca108c18283f11ba2109c21285fb1da215944b388b107e21ebc37985f9083e173418283b3023e3cfc3df8e750e462d8c741829b0dfa20841e5894d02ca1e440598ae7136a2c6c2d983930dd6385c71c81fd06d937465558a9d0f2216cc4a18c3f1ba215fa73ac9671212219473a8b4a9e7f109421386050c223bcc5a58ae716c63cd66018edc9da3259c484886110b620b44318eb58c2239d614081d10cb124760af891d178f17d458a491d860a057c1f883b31c523ad42fa89a3145229c448e8ed1010e39d41bf8a551dfa2bbc2a48621178e1f0a73ac30507e239d43e1896712ca224c3eb88af065e0f2406e8573035229542c88efd15dd39d618283f1035a18841e48aef1162224c73a832e9da3247453885cd1da2322451489a3060a0fc479e8f350f813cf618283f1058e0f1c45888b51126257c6b389cb0f5e08146848b0a9da3247453885cd1da12f1e4b38965121a30d445787af078e17f42ff81f505362f1a79dc88705053b464f489a314523cdc1b98ed09e730c144ac8953112624345e483c9078e07d414180610416059406c83329e6f0c141f88d9718b23cd64b38965112622bc5138e83079217f4797885b104d365e18283f1105a20cc4308d970f5e17f42ff882717973a0c14d8bcb111d365e182895912a6224c5e48f2f07912476538830507e22c441c08d971286250461a88af17c21ebc1e3891d0f813cce13c8d4481bf037c1994f318aca16e47784f2f860a289c1978f2d81b2059275ac3b302be38a42118eb50bea3b4262bc61f18ad3cae288858c9e53187c408805c9e470efc5244ec59dfa3b1275aceb50bea29c2788c6050c1a29b42b2811f06d216b418d831d122629a426186c714e93ad621284270b9a17d44d18a2916220e043c88e7d87020c141f88943186a30fc45787af1dba359c513832f09ee081c06c882710b621fc0b2828307952e4e3658b2282bf057c75a4b358f621ed42af8b931669399e5488725151d367e14d83ca984319dc33a880691171834736415f9b3e057c4458c2114f62ccc7918e6714bd15362a6854f100d399e06e830506fe399c5978f11065e225c633888f17c21e9c73e87c30caa301456b4f278176044a788c0dd0f4e0fbc7888e7d17b22ab47938af90c1a15246dc81629e4f083458e82050f4e26dc51e89fd0ae23c9c79487c112ce238c2bb84930d353ca63918f29164a1c941aa8b2a9e531abc2618ba49e4f17cc65d4f1186fe03741828331111e2f845ae83ed0f4e26dc51e89fd1cfa1f0c3e086130c222f645568df31e1d399e06e837f0f4e26dc51e89fd060a0ecc5a689431282252c61f86d517c2242c5138e83065e0cc458e83eb06523c4420f8427084a1c8c3de8f0f1cce017439381cb164a2cac23b82fb05ea1c0437586b11e4b07f41494d69884e35a2791ca7b1e460e0459783731cf53c8e2e68a7b1e46208c5974c15913a25941ac87c301fe3052791c9b7147a1e444a18c3f1d061e9c4fe813305960134212842712822f844a5890b144e0b02165c791128630fc7418a271296242c4a08be10f4e0b2c1944f218e121a6278fc54915f53c7618d831d12693c6e53986d314d13c662b28e87049a16b431b8e6e9d0f09342628e6e9293125c2bb42cb884e1094160ce8703a2399a026c3050f22250c61f833101ba03647418a27078625045f08949077a22bc3e087c30c26184478782c1058e0b2c13083cd02ca1b7c42f882500991a0e2bb868311853c5e0ad85dc9e2b0b1c5b24f1391ea15dc240883086531e444a08be10f86184430987c1128630fc51388af17e6082c103820d005a0c142f98eef197620bc5a588f50e5a0b1c4188481078e0ca42bb471f936a28ec38f8b1a9e231e444a08be10f7e1f043098611084a3c3e7778b4a9e1b0c144fc8a391e1a223c5ae8bc906b2212c05d83c89e1b0c14513832f01b227e451c884b1e1a2272425c3591be6212c0884f0d915e0f2465683c69e0f124c34e4e879dde21926b8c4cd0cb130863d88d7118423ab26b8cf071ae23a1a785cbd913193c261d6839514912f1e5e388269e0f1c244d44eeb806a00dc6044c218cfe30845f64ee385121baa736c5490b21289e18283ef01be0cba445c88b0f4e39b4599488b82be289c4458eea9d4306ec23b4e6f803a00640224e698d361a5c0fb8ee29c6f0ed444082830796364e05b81649117222c7504d718e1228ba445cd930f623a5c36a87090abe35bc4454b93882e2ff45c985030bc235c42c14d938abe35bc7344a2782be289c5748b331b2618346148af89b272ba453d8d931dae2ba41828967113e30a457c8bd9155a108c1ac8ea90212297a6c9c37306fe2ab475b8a5e944f0ecc5138a4318be2baa513ca271d4132b61638bda966b))) (q (q (ReplayFast.packedGroup 6 0x184c18283f11d1e25644a9889317922f8419783c9078e1f0406b8cac9d1f1844309830507e21ebc2fc8bcb16c620bc5a589251d1e1f044b38965112622bc79f83c89d1f0c141f882c70e520f1c37f88b11126272a5e5c3051795362e50e8997060a0fc46c5860d02c6259c44987d71d060cbc2fd80b50bf23a3c0704d8b9ea6293a46dca1d132e173457383810f221a8e18283f11286250461f88af17c217ec1e487c30bf2184c79f44d3923a0ecc0af8e2908461a8c53284d317b229e229bc1ed052e0a0a269c5cd1ec20dc41c18a6b084629945228f670abe27244c28a09084a109c20f884912b2254c4ae87d717c2242c3df85f90bf625bc536810f89a631cc28881d10b2a16344318555108e043a269c4250846109c41683bb10d2236c0e886590eb214dc26985950b1a02f46b4484994d629945228f670abe27244c2898314120c141f885fb0f5e17e47ab87bf12ce25ac44987d7121625bc536850910822d8c1528d8a8a1321244328b4b03a214224b7c5b312dd3d5e37985fb14ca29147b389c9130a260c5058a090e463d5c5368e7516c61bf47b5ca730dd6258c34c4e75909239d45a587d70a223da62ca858d017a043a7b3c6050c1a3bcc5364f619392260c5048425084e0c141f88f610f22250c4a0894b186a30fc4578be118ce17ec3d78d67065e17e415280d71bea2d8c40a8827105e1efc5a5886110fe249439381650dfe0f2c10482829ec327244c18a0907e21e444a18941129630d461f8be1121617ec3d78d670bf20a9463146a3923a0ecc0af8e290d4632247b04f6581aa0cca6c5c33301c202d605a85550b21318e5b18c631695142632c8d8b0a12155408785949ec3057c1d98e29123a1a8c1c08ae708462aac1bf8a5d116628e44fc89b306e21094213830507e23b4444987d71eb2257448585f90bf63d827acc3b31c520dc41c0837f15ce3b443eb889308462aac52e88b3084a109c18283f10bf617e47b28907120a22bc5f08f590f7d3d961bf8381147227e44d98f619ebe2b547b0884116c63d347b1c20b06653d864328b4b03a214b432c4f5f87023d447aec0d51eb7096c199496f823e0da44b7836d06360c742be848700893d661d98e2907e21ebc37985f90bf62b9c76887d71126108c5558a5d116628e44fc8a3b136a26cc2128427083e0c143918f5715ee3d6c58d8f590dd61ba4029827912c613b41e5869d02b615ec651864d038a07640a74f5b841a1bf41998b63102a2d2c422851101c202d42ca4f5995ce157c51d89b516363d4470b80f101ce15f4375893709460a2403c4f579de6047c31d863706d20db418d86eb05b239ba768c42315562974459855f147227e451d89b3084a109c20f85cd060a0fc41d988b112b2259c2fd8e750f5e1efc76885f90de61c8c5b1829b0dfa0f2c58d815b02ca385c65185e101661bac28f893703fa0a341b6811b003522ce302860d1de62bda351c4af08461a8c5ec8a108d47108c2e686a311663d5c5ec89d09eaf0fc418288931bda359c1038e83078610942138f5712a62f242fc8c4c9eaf0fc418288931bda272c7418d670786109421387af0bf23cfc413882f106624943088f57079622d44b687bf0e4e1bfa7abc893078637b42fc882710fe3d561038282916717344594f478b6216fc5284c638c220a042fc8e8b0cb122ce1f888931ace081c182832f1d060f0c21284270bf617e479f882716c6205443f8865108a074407080071066184414183cb116622d4485896d18c51a8e2e688b112b2259c340888f112e04dc63386a31e8e00fc01d803913ba04f409f80d50caa35dc2ca89e09e8f00042fc83f10f5e17ec2e68df51e8d00060158029000204f27a3c7bf0e460fc43d786f30846173433e85070e4e2f6455486e90ee2139c2a0467d884a109c4168b4b10c219f2793c4f90a8137d62128423084e0c14308860d0caa20b45a5883510c221345b1829b079605947938df48d471a8c7a2c9dd1d522712351c5cd0d02223c4ac85f907e21ebc2fd8967116210942138ed11e8e39d43df8f450cfa3aa44bf467d8bf20fc43d785fb084e0c145b1829b0dfa0f2c0b280bf0016003446186a30cf93d162e68997149e3d147a9cefd15b53d1e2128423084e0c141f886050c2218345a58f311e8e25fc77e899a9e632a745278f3115b51a0618283c31e7512be3408959112631843eb88d10bf617e425746818bf617e47a58681112623443eb8c61095d3d465738f4f8abe15fa257cf4b060a0f0c7418815108a0fc419780d516c61094213879115ce27e42af8b4b0c2215fc2c1849315aa14b47a680d700962d7c25784d69e9b2b9c0708a5d017202d42d9859115ed3d2e51c8bdf8dbe2862340c30517be1a04015802900020f0c7a4c89718ce04f2340c8b10bf20fc42fd8425084e17341828681001227e43c88943187e3a0c626cf3f18991a062e68f3b10422534447896711620fc43d786f30bf217ec21183b30f222b9c4da8aab0abe3d243df87230d020a5437e8b1b1c2e1e34375831b063a0254149468192ce1efc39188b10de6109421385cd060a205443086eb04f20f2c0b28681017e230a7a4c425084e0c141f886050c222d2c7a3cb6305360f2c0ad8ca29e7722c42fc85fb084a109c18283f11ace3a0c79f8207189b20bc79d83ca97bf17e42fd8c4d17be29744e2897f1ba3) (ReplayFast.packedGroup 6 0x24760c2815f123a300e53889518bd229ba48ec185060a057c1f883b31c52247457e8c0312a2223c5e48d7a92a3300c5ed8e8515be0fc41d98e291ace272c1028b0b12a2254c5f087c31852397a4a8c3b31a122542742c5ed15f9380e4a18941115e35ee5f083c90b9e1f0a601c42315462f645edcb110dbe2b324ddc82f124a1b6c37f491d830a0ecc0af8e29123a17ec2f4899f13ca28943518791160a26ec447882117c2257c74787c2937717a451289e5133e17ec210830507e20ecc6b38e83040e3aa45298f530f86259461a88af12a20f241e384f71af52476211868b0bd23a12345c5e909372c14512899f1806380c79d44218bea377a0c2c91d030a29f4575842106e60e041bf8aaf16623adc5304421923a0614575855f14fa29044dd8b150b9a0c140af83f1076638a421085fb09362cc4345888f112e20845ae8bc918ce257c1e483c70f5e0a6c2fc881510c206a41ac8aaf1d6e298456c804b027e04f40e68d92835306a405d81648d172bac24d868b1661231e2fc8d7a8d170fc4182832f01aa0ecc71485fb148228044dd85f91aee15fc2c18afb0b7e124c5308ad901ae012c5af855309622f6c741882f110e359c103830507920f1c7b88f3e8937300c1f88305065e3a0c1d98e290bf629044dd85f91c0620ac458884307921e4456c8f3f016e252c0d481a101c2319c025813e884324740c28b150b9a057c1f883b31c5210844ac8953179217e42fd8305112629f46b382071d0629044dd88fd105e0f2c44384d288432bac53e855f10762cc42e683f1076638a42fd87af0bf21bcc79e8895111e225c469813718ce108414a86fd163e1a64110847f83f61e32210caeb148228044dd8b631056231c7548a610f2a2fe456c804b1ef211fc2108bd9155d11fe7b38b4b096614b42c6868b08fe126a7bcc1af034a04fa296c52d0966135a7b3c1b30c162d2a79eca41140226ec1828d671d060cbc103882f01aa221c6bb857f0b062bec2df849314c22b6406b804b16be154c25884d311fa0f2c5edc8b111a21f5c26b86530b1923f60d58f3e90771b7c56c44d3858a0a0a0c2c91d0b9a0ecc0af8e2909a629c456f883b11fa28a44d189e9060a0fc478a895912a6224c5e48be1065e0f243e087c318b2061405b8f3d035a2f6a78ac30507e21ebc27b8bcb110a06240c683c918030cbc44988b090772b7c41d88fd87020dfc5888ea914a920ee2118aa3084e20ec5ec8b10910b180440a88fc907730041f886d51452268c18287af1c0622c441d818d18060cba41dc4f7060a0fc430088f911fe23f442d80651d060a6c44783cb02ca002c00680bf0d9220ec46144d3923a1734182815f07e20ecc71484d3110a29ac50489831e2a0dc47b387c312ce25944498c35115e17ec3d783c9078e17e414d882b108621bc3468a791ef229141ba8bd914c93de62df87988d1b0e0c3464f778036244a346c29b1eda038419981ed0d193db600580b706661a36346820e9ecf0dc43068a6d1e8a30cc53c4f459cca0e0c7b38a449e2b260c504830507e217ec78a87c312ce259444988af1ace0cbc1e483c7052e07b405b85f9105e205444388611ee2059278ac5fb1392282418283f10c26184478a895912a6224c5e48be1065e0f241e387c1016e32b278ac60d14da184430985fb1392260c50483f10f5e17e46c58791185229e26c5c3051286250461f88af17c2359c1e387c1054a3c52442c30507e20ecc7148d8b110a0dc41b9838106fe3db43e1896712ca25ac44987d7115e242c1e483c7186a173418283f1076638a42fd87af0bf20a6c2418f450f323d0e2df8f471ce625fc7a144838b9a2aac4d989f9147229744158815108621847b9848315ed3dd619980b701c13dce51d89b50abe3bcc4b7863b0c6e10dc6ba4f6f803624da7b6c60d11663d1c3cc48b3955622cc52e48859b16157c2e6830507e217ec77c88851e9717ec18283f10f5e17e45e58cd30f86259c4b2896b112622bc48583c31ace0f241e382071ce635ee4178f7499a71e3c18283f10c1a35ec6698f4b142228842d88d77182a03545be4cd380b60f0c669898a9e97184c1f887af179617e42fd83051d1e2054003803b13a221841ac8165113a22bc1e44d7b8caa1834302830507e23db47a580a314423bcc6bb8ba9140a035407f8d7b027d3d2e32a860d0c2618141f887af179617e42fd83051d1e2054003803b007227844308ef302ca27141e4813f10aa22c277cc5cd060a0fc47b788850b9a0c141f887af0bf22f2c7a58ef91ee53dd679f88871ee13be677c89b30a1b14344c54f6f8b9a0c141f88f6f110b25644a9889317922f846b38e83065e0f241e387c10f86081c05b82c70c2622127b7c5cd060a0fc43d785f917963d2c7b78f738f86259c4b28893115e0f0c6b383c9078e209c1038f3f10fe3dc604382829edf0fc4302860d0caa3be47b6c83513363bcc4bf4ef98d463a3c3c889f89b17236c6c583731df13d0e41388151056216c42284839e8603840b283330352081c2ca85910906202a7abca1d132e173418283f11eae1f0c4b389651126227c4578359079206a42fc8f3e9eaf277450e89970b9a0c143068e8f1ea62b6c61a8a4f0aca16e460a4d8b93ba28744cb85cd060a0fc46c585fb1ea61f0c4b3896510aa224c45783c90bf23cfc0d481a1027e012c5634f538c22)) (q (ReplayFast.packedGroup 6 0x28e43df8b290e4e3cf44d983c49197163424286dd11953c4e2af878d0bb60c7418d84ef13b537d66fa86450aba3c4a6fac55f0f1a0c7418d8df513b53c4e3c6831d0636276c788c4c30d5d3c3e53b8f0d8db229a2777ce3d09de1934738c1c10bc10d8e26185ad06c61ada6fac4ef0de20abc1498deb849e1ac26bdc5b31af5374618d878c8207040c403855311ea363e242858c9a5b09241b34cbb8326030c07b42c185821e42656c04d0c0a18243418b2f160a26d451d855f0bb6328c27384ef17fa1edc1538b5b094e31b60c9858298d330fc60a46838d063b9c53d468382be3dc4341815e93ff211c08946838db61b7c34147598fea2aa2341c7f515a5179e18289fe810b3d541e5404d82be01345898a71010a2c4213ec27d02bd0ca6182832f07920f1c06c81ad195909f653880858fea1b6c587404d82be09f40268e710f4e1f0c3df832906fe02145748997143a27745738add169a1fd40c2894315ca30fc3938caf08c73cf41e2c5e716c502162f28b050bee17cc04243299e321e9c3e185e50bee17cc4cf89e5144a2c141c08be918c23742160c94b121639ca026c6090c22267c4f28a2514de2b745828329030a01347778f3c84fb1e9c0af85cd08c61f0c3df8427084a09f453d8a091306272453c8a6b0bee1fd453b872716960ed477783c507062d345c282c0878b1e9c3df872514ea38cc5328a090f86109421389c90e4e20b4434898514161c8c20f83b3148a07441c98bc314da15243ac86af0cb212b469642c187da0c143c88d671e5e250c14b88af079509f6160827d1e310a9e38487b684fb0dfc3d387c3084a109c3df83050bee17cc06e8085165e26cc4fc8a390fea2ca43938b4b1dde0fb410582eb1d062254447889717ee09f43aa82a684fb27e44d9872304f209f4375854d0e121a0c58d408581ba0dfc3d387c3084a109c1828b4d030a250c4a58bf3187e242c1e283311ce608341038f79105e021402e8cbb1e250b061608f1893ff0fbc6f5452f83a214bc32c42c18f4e1efc39187c3084a109c71985cd060a17dc1608b2f136627e451c8aab14ba1fd459487270e4a2d2c4168b23076a3bbc4348f7f07da082c0e88af70a92270419980d902ca35a42c888eb115e23d41e58c2104f23dea4e0c7a70f7e1c943e18427111e225c09b88c31216163432c84850a66232a160c7a70f861094213841f0f7e38cc1d98381030a2fa44a1894b187e242c1e28e73058225cc4e089fd13a2363c4e289e10fea0e4c4fa8bc30e4a27c2231c7a7060a181430986110c1a27fc5048983139229e45358a6d0aca176c2ee815b1232118c5228383169a03744a18c3f115e0cbc1f68eef1e7a0a643e044638c1a29b44e489851306282c50486110c2618143d383b318d21f0414c88b118c21e442318e6485330f341e48299058e3c3a634c4231e2229924ffc9ff1e320dfc32a80dd18da028c51c814118d22fa2636c37f0c1a184430986050b9a1e9c1828329165e26cc4fc8af70aca17740ad8df50f821fd4594872916963bbc1f68c6d1d0537d619489f9136617cc2fb837f0ca618443d387bd1e7a3bbc3fa83ed1d062ca444a888f112e0bac6988bc918ce37d43ae49ff8c1a184430986050f4e0c141d989ff143e266450e89dd15ce293c56d8381030a2fa42b289431282176c2ee88af16ba056c48c8463153a108c25d8e5d1be60f341158bb888c7159408f84630b5927fe2e689ff1e1a28e451e87f51efb1b6c51a4f0d8c1a184430987a71efa2cbc4d989f91556108c1b984bb1e1a0fb477787f516961ca45944f7d8c220c141c0818517d2250c4a08c3f16ba0f147778f7d0846274479e49ff8c1a18147c08bdf13fd3e061d989b51476297457b8565023e176c2ee85ad1232118e246851d00a6132408f8393029e118c5e14f7f947626d41d9841f07262f0a4ffc60d0c2218142e68381030a2fa44a18c3f078a3bbc4ff841f1e7a25cc4e289e10726159408f85db06d216b418d831d091a011a194c6110c263de421283289efb013401d803d06be2742026c38117d2250c61f83c5009932be18283ef195d3dee375870916350ca606e837f0c22184c3d38305169a3de44a18083187e0ca41984f7981ba0dfc5a681851286252c61f8c67078a3c3c01d803902793dc653486d90fea29da788c41f07263c4278ccae915ce1fd436d8ae49787159408f836906da361c18e824f13c63c642618bc29e6b1b7c5634f038aca3bc276ac7f517462ca2747c009050527fe1c08be9128630fc1e2804d05971b7c4ec404d87021e9c165804c845b0e043c88b85144d06161c08f3482bf057c0c28a8b13fe06140af83b31c522a5c6018a85141a261c5458a630b9a3a3c76a896712ca227c61a88af0bf217ec5ec8a7f0616108c7b3882710b621fc781837906b239740d4822b045a0a0c1e64f6787e61ebc14d83c69e7b109c2128b4a9e073aa45234ed5830a057c1d98e29152e300c5428e8f15163b543068c29150d3b0e1858ec29d1f0614507ca0f1525300e2fa8a8a941f3c0c53149cf941e006400e801b126124764e7878c830b057c0c28e4f030a057c601891d06fe0e041b9818502be3a3c57e8aa31622295475b8f058bda2b7a747c91d06fe0dcc0c2815f08423a3c2f48aa11d6e294a747c91d0702057c0c28e5a9af7157408f836d06d20c6c18e8f0513c5) (ReplayFast.packedGroup 6 0x23f4042452d8aba157c72f45098aa61632088c04d0d460fc43d3830502be142430286090222397c2ae85b10a5a294c779857f15420354211837318d20cba296c609144a27944cf87a706fe17ec7a98423178a2a82088c60d0c2618241f887a7060a157c29688db13a60dcc66985fb12b2254c449889f17920cbc1ac83c9016e044460f81a893a73c243068cac91b718347a384231e121e6a41ac55f153e2bc43c6831d0636251c6f389d316c119f6015802d066519567798a208a5b157c30986090ff60fc43d3830506fe17ec296865519a625644a9889317920cbc5d78e8307920f1c06b820702ca21845d88be10f821ca414146558f7a0dfc2fd81330c1a184430283f10bf2195432988350cfa1d5c34589e08eaf3cf475e88db05d61be444a8d310eb919f63458a208a5b1e9c1bf85fb0c1a18244fa89af146a2bd47a985b108462f1455445098d4601340af85090a5a19f42f48c4d14a519f61d685e914a514b63fd83f10f4e0c141bf85fb0a5a19f44b388930fae0cbc1e180d501ae17e42f48d7713ca28947008b5f0aa6363c486467d8f4e1f0c3df87270cfa1a062f489e48cfb0dfc33e8855112600042f48a250d0119f62f4867c8a5b17a45814509809a057c3fd86a307e21e9c2af852d0eae259c4b2896b11261f5c61a88af121617ec3d785f91c2e2f6c3d383f10f5e1be42fc85fb0abe17342b883050a123d2c1e48f431eba15fa284c7a707e21ebc37c855f0bf217ec18285091e8e390a284c4250846109c2af83f1060a1424721c57f01aa3d6c19745098b7e39cc284897f16c5385e18289af146a296c2df857f01aa21241998df5905e08346c5c9250dfd1d5e3d38e331e121d5c62689c48eaf1e9c7198f090eae32b67a3879a8eaf1e9c7198f090ff632b43e187bf0e4e1c943ab87d70e461094213879b0b7e281452c882d109a1abc2568f688eaf1e9c3df87270f86109421383f1121225642fd87af0eae35ee7398d1b0cb132b652d8c4d8b7e1e6a296c55f0b9a013435183f10f4e0c141bf85fb0a5a259c4b2896b112630d4457890b175e0f0c7418f4b040e17e421384251ce63132296c5cd009a057c3fd86a30f4e38cc2968d7b13a232b44f04d7b809a1a8c0af87fb0b9a14b43d383b31af6362c36e8e509b171e9c3df8d7b0e4e0dfc3e183950cfa215444980010d02309c5104d7b8f4e38cc5548af5195b0e54613452d8a5a27d45edc6dd13b114b61bf87a70f861efc29687270cfa215444980010d02277e36e8a188d033cf42fc88da8cfb109421387a706fe17ec1f8890912b239cc3d788330d0217e437c8897104e319c000452d86fe1e9c18287c30f7e1c8c1f889af146a2b4c025867d112623443eb86cb175e272c1978b21040a081c58c80d70d5e1a6c25684930b1a14b42a984628cfb28d44d783f10f4e22c44ac8f3b0f5e22544478bed0de6234c33e8697092614b2351c04d02be1a8c3f88a7a938315242c649518a9a23d246dc37f195e3a0c5b141cd839a2d9246ac5bf075a1e6a465c6051945212618283ed1ec51a8e0af804d0fe21fec346cb2b0dba2b5a345cd771976328a341ce1709de277c241ce710bb5043e3f88aac809b013408784830bd72b9c26dc5f51621120e087804d0906396a257c7010d2d120e0878a79009a12bc1b98b1106fe22cc2b8837107e21e9c18284db12ce259444987d7186a22bc2fd85f90bd63d9c24183c88bd7043c0268a79095e136c4b28c35162215c47ac44db821e013453c84af06e62aac1bf8a5d06e23dcc57b8b110bf617e43d388b30f86109421387bf0ae228e44fc89b307e20c147688e7511261f5c4208b6304160ccc7a68f5e895f2c4425785f515cd12be5888a7909b6396a231c8071e79043e0878bdb14e1043e02684630702043c24dc5f514d5043e2318381009a25442b88381130628241bb838306e20fc43d38305021e259c4b28893186a22bc2fd87af0bf2126c7b383c9078e20ac421886f0d19126e2b887a7083e109c2128848821f0e047a2838306ee39941b887a70f861094213841f0f7e157c2b88a451392261450485f90bf625bc536884912b225743eb890b021d118e5fd804d08c625444e4898314121e9c2e68f610f86316430987910f4e17ec1f88943186a1ebc2fc8d8a88c701342fa87a708c6126c2f488db15b9126e3d384210bea12ba231c04d0f4e118c30484db09361e444cf8a250d45136e2fd85710f4e12bc77c44638ae21e9c3e184af0d150f162a483638b1a12d456a427d92c61bba031c56d063a1e32026c04d12ce31840318a7b17d22cba031c15f009a018c76a8a78839f108c5c640639ee2259c6308be8809b01340318b12822704fc06b811280c709f4588404d809a15c43d3815f076632b43e187bf083e1c8c3418a79165e26cc4da8a3b13f228e472187f516521c9459181cf14ba0e4c1b18b051af62bdc2f587a70f86109c21287bf0e4e20b443481d10aa23cf446a8841060a118c4e0806307da082c19980e1001a058405a84db11d623742e943638abe2f0c789878d063a0c6c77789da839f0ecc3d38e430f7e057c3fa8b290e4a2c8c4da8a790e4615c46fa8f13160a073c2ae878d063a0c6c1b189da839f0dfc3d387bf16521c9451c89b30f86109c57b8551039e0f141058e831d26223c09b88ca839f0c140e789c1195d0f163d387c313f2))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc06e8549111e225c09b8bf70b1a133c2bb4c6b8ffa31aa784c96d14213bfe4b6898a9df325b44e8408587e21e9c3d78bc50eaa1bdc2128ed10d061c9c0428eff0f7d1d563d385e7111e2f843aa87be98170dcc6054edb8846302e554896d8ffa0efa41cc2b305fd09fe00689530a9a302a006c54907e21e9c18287af178a17fc2fe86f5102a20ac5b18861169638044b389650fae243445783c7079209fc0b281a9001a164c25a883886a7037429783531809173e30e861b07e21e9c1828bc50b9e17bc2f883c916c622d45a5896d1c0136561f887a7060a3cdc79f8d951c01365e1f887a7060a2f245f083c91c0231640d68d9684b73af412d80de84bf097c3ae4ba3902e2e8c76d4eef835239b26b4c5491092259c4b287d7186a16342598ed490931a0c2a484230f4e1efc39388491daa03644ac8d691b953b6e1f887a7165226bc51a83810daa2fa40c28943186a30fc3d785e71daf13dc6c5c82f1b153b563d38bc51da121264248ed18bfe17f475e4ead8bde17c475e4ea38bfa0212749c8b512bd39d636d8a389c6f05840ae80e099a70e4c76d472f89661cba40bc83b19a6205c53d87ef1d59205e669883b1c6e205c3464e178ffa30de0f2866a9343121c25349499d262d2a40bc7fd0c0a194473a88170b6a252461b899d1d3d252670b88170b7617043fe8605134225241bf8ea292933a4476a889717ee3a8c74f8999132a152406e8948902f1ff470b8ed08c47205c3114ed199d23b4276ace910f6a08341f58d669da31b447484e939842230a748c9a91d3d39d63fe8e909ce31234728c51d098d390e33586710a32150a71bccd3107638dc3fe87a71dae259c3eb87950b8216ec2da8a5f15d22be42a48cd71cf538de5f68e178ffa3b3a669ccd314f620ec3fb8eac99a72e8c6694e018f4e109438ec7290f810bb638e82ec9bcf293c6c7c1e5072611d24d0c0ad016219b247ec9a111f934b601980370b0a2662674c0ad016219c2669cb29195b1b7c5694ca58aba15fa634c1e50b6e33a24d0c035006e26824a7c03f0076164a06fc30507de037a47ec32b082e253a444c3eb08e90046008888882230f2408883c69077057c47e87fb1075307e5e285fb0bf2209a600c31b1a5920ee41d8a9114c61b7454141cd8a6617e432c85fb03992f161f9892b8df21eba425c2a50f5d1cbe212842712510a66495872e81770c2c1ac884b01760a625e1c22f1cb92ee624484fb094d2d265488a0f8db22a0a47eca0f1077057c026883a91b73c743c64215842a1a6246bc6dd165920ee53e883b16621fec59686dd15b1211e258858c904b2094415450989621422402c847100612c47b4454f8b6615fa026c15f009a1fec2a7475790c2221c5b086ef09ce231c102833301b215cc0b2890d010e1a8e0fa82828a6b0c142e78d770792035460042eb884e109441988d70bfa17fc75e86f905d61b7429a875c810b20bc44383f1060a0212341c3f10f4e223c4108be112be1efc3d787270bfa17fc37c8ebc8a9f01845878a710dba2b32088cc590f82081c0d682c717710186351806109360184351804d02be04442a787fb14ed153e3d385e914de157c4e4898314120c142a787c302c631643e086050c2629b439487250b622fd45d4883714ea130c07f8bd70f1a032c48981e9063608e4532835f100a30d444e454f94de157c4c18a0907e20c144b38965112630d445785fb0f5e0f241e38f670bf21bcc37a815b04f220ac40a882f10de218444386eb19461784290854f02ca002c05b820f0665153e0cf80870c9a0a0c6bb81ed1ec90446030804d02be1fec2118a65072a1a8c088860d184e29b2088c42314ca0e541f88a770846299420f87ab0f4e0ecc2f48a6f0abe04444b28c350f5e1bd4539878d063a0c6c6f38ee48223157c4c287bf0e461e3418e831b0d06278a030c6a3009a057c08880610ff617d43ab454d860a254c5e483c7058e0f244ac88930cfa022c4168b4b110e218479c854f0a9a059410380de8eaf1d5c47e860d0c0a1e9c2f48add11b60dcc2fd8f5691fb0fc43d383050f86259c4b28893186a22bc33e85fb0f5e0f241e38f6716be17e42fa84210de609e44158ae510861bd45708b610dde139c46382051ee9231e252869c8eaf1e9c2f487570f8617d41bf8b5f0f4e17ec2f4899713ba3d4a3abc37f16be0c142fd83f112ce259444988af0cfa2ebc74183c9078e081c463452f86fe3292030c4230ff60184302860d0a5e1d5a46dcf3115b91d5e2fa8f31084114be5af8bc50a5d194e5a4832e8a5f17ec3de86110bf217d432989970eae2b92030c42311b63c245e2852f16be1e9c4a98be10f7e25643eb889311fa01844248423083e0ecc2fa8421143e266454e8ae5149e1c9c3928f3d15c621045e180e1016a2b6a47ec52f16be1e9c4a98be10f7e0c141f88959112619f42fd88fc978b17d44ee4b5f8bea28724e9ce371e7923f62fc85f51d7a1c9c572452f884a109c1f887a70bf61ebc2fc85f5132e28744ee8ae50df23af440a872710d21efc4b5890b0a5d236e212842707e21e9c182837f0bf6236c4ac895311262f245f0867d175e0cbc74187bf040e037450e89dd15ca1c9c79e8ebd0bde38da46dc7a7060a0dfc2fd842507e21ebc2fc85f50bd2265c50e89dd15ca1be475e882f0e4e221c3df896712ca224c4578085975e) (q (ReplayFast.packedGroup 6 0x3cf2089c4770ede19c206fc7f30f6900363d383051076205c1f8805b1412260c4e48a770226037c0b08f0d14f207d42e085b50f86380462c8a4514da29a4310861701ba022c006888712b2254c4498bc9066614dc1e341619392260c50487a70ca229ac2de85bb148a29e45a6829d128609743e140df939228241f887a7060a058406f8a7903ea1f0c70087c118b21c8c1a9895912a6224c5e483c7079206b404588870a6e2f3c5d7435387e21e9c3d786f30dea3daa0fac571130628241f8830512ce25944498c35115e1ebc5e283c7079217b42fe85ff0de61bd413c8a6f102a20bc3ab8a7281bf05844e48a0907e21e9c18281f5090a25644a9889317922f841e383c91c0231640d68b4b076a21b444083530a6e39941c1833301be291406a80d903ca334c0b2861714d9121630289c9130628241f887a7060a1ebc5e285cf0bfa17fc5378815105e2d8c4308871090a224c63087911cca0e0c5228f0314da188430f8b4b1c02259445783c91eda0592242c7a71162259c1e48e0118b206b45a5425f81ba2d345c2832e83eb05844c18a0907e21e9c18287c312ce259444987d7186a22bc5e283c7079217b42fe85ff14de2054417886110e206a41a98e6507062914736825e82c327244c18a0907e21e9c182865114d63c3453c816104ba259470087c118b21c8c0fa895912a6224c5e483c7079206b404588870a6e31ac5d744818ffa1e620fac9c9130628241f887a70f5e173c37986f514de29cc2af891c82c329ac4e4898314120fc43d383050f86259c4b288930fae30d445787af178a0f1c1e481890dee1bd44428815105e20ac2e88161108a21c448681f5041e202c5d78333090a035471b8d77026a165453643538d9a0cb40f68297041d0a761f8830512ce25944498c35115e1ebc5e283c707921bdc37a8189102a20bc442884510e2174448681f5041e0cb419983831c6d044e53b89c9130628241f8830508462994089896d0b8216ec2da8a4514d629b453480dd0a920d4c3de861f1daa25644ad88e3112634c42bb83331da21be414e84d50eb90d4e2a480dd084a109c1f887a7060a1a0c19982eb01163b544ac88e30fae24342bb858d03de125c24084b510610bae39384b31a450b1e1998f2d079509fe3668a7284bf29b43128f0284b707bc10741139e1e29e2088c549010b1644041ccd90f21016e40b8305107619445d1878f01060214088880d0b8216ec2da811312fe0dfc02d4113860a0fc41a987a704b60dfc4e28a4f14a2293408986210c2e09fa12dc30507e20d4c3d38f130226096c4ac895311262f245f0852f07921f044e28a51035a185c2a6425b87e20c1412d85ed0bfa17fc447852f138a29443108d9484bb0fc43d38305186a22bc3d78bc50b9e0f2437b81891109096e2ff87a7178a17f4417888707e217b41828bc917c2365c1e38e011d1d044604280830ca204442e085bb04b60dfc36e8a4c84b70c141f883530f1e016c789811304b6225c4108c6712be3b5401d8039138a037409e425b87e20c142978e83138a3b42089c61f0dba3192088c083010a0444328825d022625644ad8d3112a62f842118ef91e12097c37c86f7060a0fc4449867d06fe0b1c30f825a858f108c29a425f860a0fc4449867d0f7a1e9c12f828105d5097621284230f4e3bfc784811312b2254c5e488931d06289c2f68ea28227108c7848ef91dfe181476a85ed0c3e1ff461b87fd0cd607743fe82c7077e2a7c5e68565193a1e32088cbcf010610942118427010a0fc4182865113ce3be478484cf022225644498baf065e03547a782c70c36185c419882d10c6213429a8ded03a6097408945358a6a1ff4762411390aa044a163c96d1541044621184cf1e123be477f84250c0a0fc43d383050ca21ebc5e286f30dee04440c085f10bce06340c58189111e225c5e48c6707960b1c30f8f3d11020a0c0fa88c30b1204ec29a86ff8ffa3aa229ac7fd1e45133e4b68a9c858f108c20f83b3058e35dc5d480c11c2e03da163caed153e0e5441a4111910a186c75e4085810627d44d78a35010a0b1c2e085bb14b62b941bf8110858f28d44d789f5099e302c088c3f10f4e0c1408883f10f4e0c143d785fd0bfe2f2c4178b63124a1bfc4e5888f17922f841e383c90f8231640d682c71695133e57284cf06fe0dcc52d8aa90ffa3ada267ca3513ea0fc43d383050ca2133c088c95912a6224c5e48be1175e3a0c08844cf95ca28d44d783f10f4e3c5430b853515e9021651a89f501060fc41828651084e109476d85c10b7616d452d8ae515ea2b4c29780dd0c3e225c4198c6710c630142ff81d281070fc43d38305101a17042dd85b5099e0d4c04287c312ce259444987d7186a22bc33e87af178a0f1c1e486f703122054430808306fe293c52885ed1ddd020e18283f10cfa0624417888710562ebc1978207016e0a0c04380831e7e202c2f685d115b6211c5634085860a0fc41a9808506fe27144bf8a4f14a235a4526408588460c141f883530f1e194402d808512b2254c4498be11e3214bc4e2884914a13c6654e87558ffa2f621a9c0a5140a28741a98a18810b0214789405b805600a402d83c31e9225fa042c5ed07e21e9c3d78bc50eaa1bdc2138815010a21a401d8039138a27840e98e6d027e21644794f138dba2b1a267c3f1060a296c5728af515a6) (ReplayFast.packedGroup 6 0xef633b830711e90a0601f8b6305010c261cf8be6859306f409442818a1e06cc5a5426186b20b241ad420b8aa612c42c941f5848e0e64139411381ae0c2419741038ff62f6205ec103001a20ec05e81130d060ecc3d587ff0846107c10589b514762aac0fa8a5d0b6e16f40f2839300a62b9c23c82b305ea10740cd814f0236045c2f68b05040e14f43138b44840f006c00e804283eb28e44d983f1084e1e9c182865106fe07d406e852f111e225c4108bc918ce257c3d785ed0bfa17fc56a804b180a04f40e9886310ca216c5b181a91b3d07d61bf8a3913f226cc1f88425084e1e9c182865115ce16bc56a8af7009609844ac8953112623443eb8bc917c22ebc741832f195e081c06a80d703ea2c142af858309260ef426b828113a50ef625884b308c50986025837f147227e44d983f1084a109c3a987a7060a1ebc27b8261111e225c5e4813717c2319c1de8c05027e036c06b84850aa207d430b88c30b1a19ec39787be890b13dc300888511f20a6c42d81a907950ef60c581d310c6219441988fb0c3e12cc6f1860084c31e9c1f887af06fe1d5a105c3f1084a109c3d3830517d2250c61f867d0f7a082c2f686df143239f2105c2610b7a3cd2089c683001a20ec1d981030f5602f43ff8ce90846107c089820b155614d452e420b8702044c41d8103017a0fc4211830500a6082c4ac8893065e1b7c06a8a9b090a2932150c1e502b1082e3d383f10f5e1bcc1d987ab08461b7c54d8a4d0726079434c8159056e066c20e4113801a20ec08187ff07e2109421383050ca20dfc089825f01ba14bc4fc8a39111e225c09b8c670bda17fc56a8b05180a072c0e9866b10c61814312883315ee12cc4e04113801a20ec08180bd06fe0fc4182820b15ce2b54089895912a6224c3eb8baf065e081c06a80d71e9e2c144d981f5194a2bda0facbe10f4e154430b81f50f7e37042c6411395ce1e9c08987a707e21ebc37983b30f5604cc56a84231556107c5c987ff0d320adc110841d003e361c0cc8e250cd5082e3de8102822715741f887ab07661ebc379857f0336107415b8698817b040c006883b0226082c15080bd0d050a86211841f077a108c20f82a0817b15c41f88423084e107c3d383050ca204cc1bf825f01ba14bc44b88210ffe2fdc633895f0f5e1bcc2e38ad50b0e153405e83539e0e15da105c6830846107c006883b04160d4c1dec7ff0b9d0d4e211841f001a20ec150c6df0ffe162a105c1130ae2040c1f88423083e00343d3830510760dfc12f80dd0a5e28ec44b88210ffe319c4af87af0bda1bcc5828ad5180a15340e584770ce219ac17a853d0a7e18ac00e88c68227040c006883b02261a0c211841f0ffe082c1a985cf0b7a098636f8a4c84170dfc3ff83f10f4e1ef456a804b1062225441083bd12be1ebc267820b05421b2c1308b2304522f52267c82112be1e9c1f887af0de628e44d9867f0846107c3a986cb16461a6426780db1dad20c61bf8817975e201610283548f7b0dfc1f887a717d2250c61a8c3f0f5e1d5e5d786f31a5d044e08986838d062b5436b8b1a8d071b5477a4113801a20ec3ff8423083e044c2c586df0b9f2aac6c78a5c8b172a6c6c78a4c878700cc01b858486a7379c54e4113981a0dfc0898821129a0d4c3c88ae686a720ec00687ff0206044c410894d06fe0f0c1a9858b0aba15fc06a87a707e220844af87af0de6108c20f854d0d31162e3d383f11042257c3d78821129a2fa457b837f112e319c000888f0de604dc3ff8423083e1a6434b84a10a9a035406b8f4f0afe2c142b18617126e16340f481f7095a1ad40fa454d904225345f48b93099f012c410894d112e319c1bf8be9180a04f455581cb01fe11dc6c382fb04410f0e2a3857f0afa124c06a8821129a225c633889511a60dfc2118427107619441a983c30b0e02f6025837f180a04f40c581d3017a27fc43143c380960dfc5f48c05027a2bdc0e5858b191e19c21a9c79115a909762d48523189d044e41d800d06fe040c20f8baf040a044c34c41f58c2e163401f84b5096212cc518846282271ffc67481128207108c006883b02061fe40fa8e7a845b16ec1df41f588461fe46608f0b0ff23a7a081c00d107607d42a68ee90206133a0c2c4a30d2d040e3f983eb0846109c182838117d2061436a8943128230fc09b83c3065a0cbc1038103045a037406c835313da26a45168a2f14ae2ff42db81e509e614fc5678af10cda209c302880482070fac1c0830517d2250c61f832d040e0f0c4a08be1026e1b543f987a707660d4c57089ed135228b451785af0b7a2cd45788a5715fe097408187be8a9b037c774425d95c22bfc2d7861715e107d6006883b04ba07d459784cf8fe63a5a0fac423083e0c141d9838103ea0fac12f84cf147e2ab452f87ff0a6b07941c98479056610740cd8e1a899f0c141c083eb04be1b5421183530fe633a452b84cf03ca135629f8670899f2ff40188033131a2604242c1e5072605621a9c713197907d61c086d506a62c745f48943187e107c21181f501ba0c141988205147e26e434c81138ffe044c42e43538daa0d4a089c1e302250d4e3f98ce91d221fcc38987b284bb003412e89b514761c6c597429d818203da12ec00d10763b9c3f98d2d19d21c6a0facaad14be1ffc6c7416185f61dda081c7a70aa216442c681030a22))) (q (q (ReplayFast.packedGroup 6 0xca449d87f108cd01b64c68013002a005c194893b181624c43f8806d06e63302036c013002a005c194893b0fe2263404f89bd0b9e25f44808c5f1332302c498899100da0374233c8231301057e4c8842306161834423406d8fe200540098017181624c418589bd00da26040af889d187e20d20afc9bd075a1fc46058423061600c401a835906ae03fc1148c6b0c2a119c136815e80db1fc400a8013002e302c498830b00da20d6746832e80db005400980171202108c185806d111e2d741ac81091a8e251a2e7c0150026005c60589310fe22644211830b11a2173c6ad85b50b822674493810901ba1ed41ac83eb0b15173e00b8015002624fc2dd8d2c8653264404f898d106a0ca44c485cf17ce26d22e7c98d013e0ca44c489bd17d21e9c211830b12f625cc3c88943128230d44578be116ba371c7198c5906b20d5c6f981b10116221c3d3830b08463d9c0368033002e00540098035068a0d1c1ce83eb12260f1c1158282865319444de8017002a004c46885cf126e0fc43d38423061625ec4b9802711d21e444a18941186a30fc4578be11ece371c7198c591c06179c27b83291109173e46883f1137a108c1858017002a004c40685b50b7617044ce8999124e042406e85ce91a300cc018837106ea0ddc4c082a1136920d600b8015002626942f48901002e005400985f51372157c49f409f906a32f44ff8435087a10fc468809e93ff004c00a8017106a333c49b89ff106a1f42667c7e50fa1330661d8984997b20d43e780150026005c3f287e9136224da632c10d0b2127fe3f489b193fe009244ac4c90b5920d600b80150026263444a8c65106a24dc04c8031006a27fc4d88739122e0954364898505fa09c2652c43f0fd6323e31a87d2983f1e8c60f4835887e005c00a80130fca1f4c3028643038a06ec4ce8c6b124e335c47988a5021200c400b8015002600d45f3893106060dd41ad8229106a051c4c24835845e20d2635c03300620eb40a74be780da00cc01a8be698cb151c036878c912b1d2c44a4c4391862502606c40307c1302e0368033006a35725f4c06d06e20ddc716898897cf0e841a24bcf85ae0bfa5e5c7a7084e37ba5d1c38304bd2e4e39386110f7d2e161e9829285d7187c1754b7d87e223a24c1c243086e0db2036c017002a004c4c1802500da24dc4ffc6cd1dd5260e00b80150026260c4ff87f5127527fe4c189ff0ffe269259ac4291be61f02513c28f0dd527fe3c589b9802e005400985f51ade24fa4c1c017002a004c51389bd137227fc188839f131a249c39987cf0fa2071c20f843d1306027c320894693ff289c4ff89bc944f26e41b88017002a004c036893706021e2c01b8035144e35bc4cc823b12761e444a1894117e630d461f8b7d0d3a26a45c28985073a0ea449889271bda17f459a4b859352005c00a801300da1b5449b4b7d96fa1c044d44b7d802e0054009806d126e24ec1b886f311d21e444a18c35031e17f44a08c3f17e60c0459a8b378daa244a59ac37112f625cc00b8015004e004c1ce83a91262249c23180dd104e0cc41048f0111861a242bb45758aea0cc2513c017002a004c3cf87a71276243c3818dce93ff310c21a843b1c2926b60188035135926e600b8015002601b449b8031006a36144d486d51371274e0e381c107c9270e0e1814e937326144d6c2fd04ed260e00b8015002601b449b830102120df468a495b8b6a24763fe8c5291f319d433b880280db004c00a801700da24ec424c7f10f2e30341d5898480df0ebc3cc406d80da21244cc8c0d130a23e43cd85b500dd23e6036884913321e2c00b801500260ebc1cc85ed0bea24044d286250bba16d416485a680db0c0400b801500262674036891d12b626642a48983126226b449380dd1b0a26a44dc89b10ff21e5c4ca84970aee239c41083ab11f20cc24dcc013002a005c03687fd18761b4448949ad875a01b42e0879a930701b44afc7fd1845256e3c585bb1af9253635786b50e8e094248ec013002a005c036891d13120c444c687fd18a61704493837919922612492c6c3004924761b8806d006600c448e898105431704150491d8026005400b806d06ea1d5449e48fb8a9203746678cd691f3083448948e5883e336a46fcc0d1225234600a8e3c912b1d2404f48638d9e00923edc4351ab1051e1d5827280e310f43e8406d8f1635bc4cc8013002a005c036893b00df17d44d2406d80da1fc4431406d8f1635bc3f883bf0b8a0e540a383190f1635bc4cc80150026005c4d2897d00de01b403887db166e22542ee85e51201231e3a28e3a912b1e2c322864d10db147c2f047db806600c40ec811b029d051e3c58d6f0fb621b468b839508760efc3e885270b8a225408d8147013e0b5c23c4895806600c41b6814f05c2076404f486d8fb6218e3da80150026104c2018322909b1d2c3e848498f1616c46be484792fa005c00a801302120d6445188f119ae39b42a8893f18be240241ac743135920c62d78ca48f7b1c3438580788eaf03cc1a1472f87d60d1a341c4b709722d3a20cc419083601e233ec35b11be15da305c54901ba23942bb46018c1639522e7c3590b172df444e454d87c60ab41f4432d8f0a0cb229ac55f1e9e32ec4e185e0899f0874386870b06820d140cd807889631e8c5b48ab8890b28ac00d80191271118e1fb86fd0f5d) (ReplayFast.packedGroup 6 0x323275bc17907cd3a8e047808d012217d42f68a2b0c522e3a74fc7f10f613a5e0bc85e0905302bc05688289d2316d46744e8f913a2e32746c3ab04e92dae0668b6a9d0f02bc0558247072e09d233ec13717c219f4393877f0f7d3a0e2b08f409cfb131c3574e7b84521ad2737c15902ae03040984d29943634a45198e498da61b645178e41877228da71fc709147d38e6079857e9c6f09041384e2d8e16127c3748525092138ae2178e2503262d5a712c3890685386e13184709c2f0bf43b94e15882e2d6a701c3990f2d37be01080f89bcf0a443774d9f868a0d040cd8d9e9bc70c4c1a08dcf880a101c03c4da1862a0d141a086990d36066c2818d9f857601e26cbc6990e0236565908d8f8db22b426c4c28f07c20b8c3754d85880205c40ce48f791ee25aa2acc55d0ab135f62b6863b02ea17722acc5b10af9155e2ab855888372d6c20d87b49adf09143584d698c86357621f87d29ab71f7c6acc74f00e134b6509801b0032007449e4d238fea0bf43bd4d15862e0c544ed83131c76339e24686ae99b3108c25d88ad86ae1c8c456486d8abe21b46514cd3819a3892493ca070036007400c8926806f1e2c01b4ccf818e03ea5e1caf317862ad2660c345018e2fa220cc7430d5d004e0098418840f004c10342ed80260bb23dec0130f79133e00984ce92df004c4b74cbd80263a1a65bc0131cdd31be0098e4898d7004c74f4c2180263902298c0130a61025600980949817004c7154c09802638fa049c0130125010e009804293c7004c4f140978026025a022c01300892ff60098e38808f004c02349db8026276a42ec01310b92fde0098da0975b004c5d64be9802636225f3c01318dd2f360098bfc8e37004c38d4ba780262e9a03cc01300f12dbe0098b6e96b7004c5ad4b7b80262dea4dec013137a011402386b5122e245435e8932970b140c25349bd8e1226f259bc4a70b0527fe3d286170f7d26f63d889bd0f6d27be27d84f0855b0ab45c249bd8026104c22b84650806278a4dcc2ab05251ece4dc87b30fe224dc0128013008a011c36086b5122d26e63fa87b388261ecc30ac01311822d6c38180250e12106c4dc8615126d26e636689149363004c4d849b583e208e2359c7310d65143e2c9850f0b2121262c88849027526c63fb8e9e935b0e4421788ec860f08241838330935310ec4d2c39106d92676084813a845b1ff411640318e8e289a013c7dd0fa1005e0de812a802b1d8433640139b0a26a40188027002e0054009839507222cdc49b49998aa2181c2c64995824e0dba4c8c61f00b926361698478931315444c4403786ce0dac21c812a8063265401b89b51b0a26a400a8013002e00c436b89128063005c00a80130061262630b8590930b14f43b849818f4a185c3e1497d8aa2181c2c84031806226b448b80251b0a1ae44d440358d720092018c027006200d40fa497b8a92164a4b9c6790cf6202a4a8c5db1263149c374492b8e9218f43ec41a7834a069c3e1483584a60b8441a49018726237e08f8c4491a3047c2db8bcc91730a4c37848638fd2218a44bc1dd0cd1218e21d87d09093072c655484790de083a41ac2d90dd5207e14786f08d1f0a3c22383e88cfb187c259858c8c471f0c62c86228ca70a3c1f444d18c0e335a1e1c0dd0a92182c197888f112e04dc63384d0804f004c00a8017004e24ec01b88491369009e00a8013002e00dc4da8027127e0f0c6b7855f13dd0f0e2dd83c28b9f04f465b835a813f08bc019c4b51b5d009e01389a90ae2005c01a8ba4804f00540098017006e26d40138981075a265436b8985135a218a013c98d002a004c00b8035006600dc4da8dab1262027c4de802712261b5c499402781ba0dd43cf83030062005c00a8013006a0eac13989ad0452009437a846707f20fdc2e78331041225ec4b980270bea17f44d288270ffa3c043ce85b5133a265408484970cf9173e00b80150026223c5ae835b01fe04242fa85ed128e269448085b51799119e32987ae836310ac1ac81b10f850ca61fb892a820b10ac082835885871e4466c8592806f005c00a8013058600dc49942c3802e005400989b0806f1b4c4d48701006e00d434f41eb8fea339a0afc9110f122fdc41085770d1e0cc205dc55f0b0501b61fd88151171018611482728067263404f8991065201b40af8981137a005c00a8013126e24ec605893106ee018405d89a50586079400a8013002e302c498837708460c2c019803106b203fc0a783a911bd02ee3d3842312f625cc0138791128625044578be116ba058c5e587c118b202ea030c0150026005c605893106ee26f43d38423061600cc018893f03d6269403083a905860d6407f81550b661e4440f899c83d7004c00b8015127e16f4696415f802e00540098937127626f4211830b06fa07ac49f815f134a34b42d78d6f133a151c2af810912020d6430b88a311e2335a0f5c013002a005c49d8c0b002e00540098937126226f401b8035181203741be87a708460c2c4bd8973004e2d344a18941187e2f845ae83311c661f0462c835906ae07ac0d88df302022d2c610895082bf26f432887a7006e00cc00b80150026302c4988b4d12822f84719852d0b0501b60098015002e0ca449d809f137a26343f88c0b1262173c4d2806d08ce0dd40af89470bca24fc2d8855d1af9119e0098015002e)) (q (ReplayFast.packedGroup 6 0x5e064801681ef10ec3ef8cda8163000c00c801d0036276a057c00318ed02b600d8cb681232ba4599888b15f1023e42c88e6811b1df43df40038006286a035c31107123c4a034c4231cb9019e00f821717d1000e00183b9016202bc6b082ad1052023c034809100ce1d4403586eb04022304190829280d7290c41482ad00d61294048808f00ce1d446658a2f0122255c3c64067948601ac15684a51052332c51783b90d32019c2b1878d1d3e0232033cccb145e019c460821716fa16c46bb879b075a03da046c0af015a023c046806900ce32e45ee81fb044223041d58321083a3672156cccb145e0ee452180af015a023c03480230912000c65886ef05260ab418983d90d3208841d584709963290c245878c90530ee45218cb10046122c244878d0fca20a400186ee9053023c0348293055a20a2658c3b90fca30ec6128cb119c6332c51780030d3132c6521806b094a0ee43f28795147715e43c649578abe255a519c55d0f190ee651d8d191476332c51786c7077228ca5bec091004607dc26386b49487332c51786970007332c0018a2e94570c642228366944716545e08162943f047c1c98d4e80071bcc0018e3e941715bc3c640a18f462df2001c003143e02842fa8a2a88cf1e8c1f88466919703741ba832e815712842c14003999628bc4658a3b1486282c0018cb10b0615fc04780af01561e345118cd104aa3a32668cccb145e02bc055821303fe09c2658c5610ac623041d58cf09487232c51d8a0b1e5e290c03380f70ac63522521cccb145e02bc0558cb0942f184402e4a1381e60e8c1a24a0781e61722465cd390007282c6658a2f119600842508561167a281c50b80a114760244047808d199628bc59e89cf0d3608142be85830b92035474380031425285e033857d0b0616cc07b4a078ab23cc2465c8cb0122281c2638418940f282c50b88c1140e33445218a3a99a335246bb4a439c92286a50bcccb145e02bc05582131c6d281e0488a069197282c04888cb0ac2281e2b1855d1e69232e521879f1416023c04680910f1a3cec4e788cb0042008c6a68a1706463ce46688e8712b228ec5038c61169935366658a2f14861e34048808f011a282c79d89cf119612840108d4d07aa0f6c50580af015a019c2388583075203da6a6cccb145e290c3c68091011e02345058f3b139e232c2508021014228ac03385e90afa160c5c780f70bba16cc71a48cb97ba353450988cb142e0c8476a48cb8f3e0284515808f011a024479c842312a617a45f08b8f11961f0a79dcccb145e32e42508b3c996308746584f3987e21eba79bc39d0681000e1bb80029e63332c51780911e62160c2508f359182131c5a14f31999628bc0338f310b7e15ec59e80f69e63019c3cd8bef075e03da797c5bf1e5b0ebc3cd4e4186421e32505ca0b1e5a28cc6658a2f14361b747204f2d8d96286a795c1ff04a13c8e0ff878c846f08a411b4f1d8fca1e5278cc7e51d513c561d787969e2710ec1b34f0d83f2088a785c2910dd52f462b28bd09e1308fc1b34f078e663c0e3f48eff886a1f4277cc30306b53bbe3f28cda9d8b10ec66d4d2788763242665cd2719953a8e2c185850aba172274dc4030f6d367622784709a4f286c6ce87fb1a4d367650d8c3b0dae282a6a4c0c50f19226618188989a67008407b4d298632351a683c1f7044533c605780ab04ee07dc13a4ce984ee09d40fb8224985b12342644b738ad21e3251fc60d171a338472a4a378de62dca511c579094235224f5c5510c2e32a24bcc5f10bde2d8a327c4a113d5062e3a886ea814334cc050413b803e05ea050ccf1143e3b1451f80b1015e02b4674866d0b76181451d8a1b0c9e18a4521879f014228dc7518943128230d45f087bf0f861c8c20f877708ee1bcc6ce40a19d8a28fc05880ad0cda193c3148a430f3e33c450f8ce90b5e288c2dd8a3b0c0a16f45038d0712822f843e1841f1296319c4a18c350b9a286c32880af014225e423c847706e20fac3d786f70df222140c6818b028204ec025810914160e44509464f99e2287c67485bb1476286c68c8cf1143e33a42d7808d012202c4056866d0c9e16ec51d8a1b016202bc6164cf199e23a6c2e08d28835f1f0c0d785909d4702bc055808f011a02443c886c70da61b7c1b88a33145e282c64d8277142608741bb89ce9d3734cc6744d299a5228ea6a7c3691d360db267cc7310ef133c669980b1015a19b46788a431d8a3a8c51f4cf19a663b1451f80b1015e02b43cf8cf9146e19b43028cf10f7e1c8c3bc4cf199e202c40568d330cda181467c8a370a92259c3eb858d095a286c6548961146533e66788cf90ae234cc67485870b8d33e63a98ec5147e1e7c6788d330a92281c05880ad0cda286c3028d251466308c2a480af015a023c0468091139e33e4509810919ae0c0c1ba88f3078622941f58d4f171933e6048808f011a273c3dd80af015a33441ca800d19f211e2699cd291a653bae2b5878c9dd31ca42148dc69dcf0e446cd45138a263caa62bc13717c2315a5c0c56d17013b6e10b83468e5b1cb46e34e9192ce1efa678ca2319e228ec3fe8e9099e333c45118ec5147e02c4056808f011a024433686250bda2e3a6a6c0cf1a9a3b5618f88c09d8b1fdc7624ed189de176a762ca1b0f621c2451787031a4d32361a280c117d1097e1c1825f01ba) (ReplayFast.packedGroup 6 0x373c7464ffb838606f41f44131837a03240984ff980ea01dc20e4ed18ad63b427fbc21d073a0d227e6c01b1f9913563ff84d49feb0bc47f9c43708f13fc67d083469f2f01e47c98f969ac308446b04fef8f1a0c5418b80469fdb084c5d24fe189262cf27e4c5b31c713ede10c83489d6316942d384c5023a081a0aec15d1d613e9e16f82509f4b0c7418d89bc932b3e9432186411d8a1f343e480b10c8619047d3824f132a0c6c7ee86b6932b093c1b789950b4639127d3c31d0032093c7924fa59f4e3e945ce4fa7803e3f247d3844b089a3ee27d3cfc9063a1f643568f249f4b3edc3ec8ed51f4e361c7ee85ad1f4a1e2c022836e9f6f112c22687cb1f6e3ee405880971fc20d9435b4feb87e226e474983c89fd30c6c0494fe7823e0e4c1b640278e82009a7f2c11f1de60e5c72c8fe384860db27f0c01d097e3e927efc11b06d93f7626180469f4f049c7d34995932a0dbc7928fa71fae010a4cac44d13293f6e64186b49fb31adc39d873d00353f162628439086e3f127ebc4c30d6d3f5621783e29fa7091c1c88fd199623b9a7e7c2d50eed3f3600c801d12693f2e29381c705c6006a7e4c1250ad216b27e3c439015e0c441c48437040e0daa7e2c01b1f713f0e3a38745040d3f06437882a9f7f1ce43f487d49f7b13bc7a34fbb86220e2c6cd4fb98986131400c80469f6f093400d874d19f53ed600e80190036251a65ec24f197a16b27d9c41103cd3ec603c84a30af93ebe03a81970a8619a27d6c2b105fd3eae2de857e9f53085c1a24fa78e9a1d3c1034fa59cb2159c2d64f278c563c9a7d1c3a903ca054a7d0c317062a24d27cfc54919bd3e7616982fe9f370e4c6224f99887e1f427cbc0ef06853e56123836a9f27104420780789f2335dc2ac819b0a0601e27c6cf8d0bb93e3e2af8ca31f1b176c0b884e700f12d4644f890d0cf22d427c5c6f11f130abc42c4f878b622fd27c2c037047e01124d4c2471352046c59f8b5519093afe10883409d5b16ec40649798d623afc35a44818b76120230ec7a91286250461a8be10c3a25e4393861b0f7d25e65178eac8c3b25045f08e01128630d451787a90f86316430e897916953e0610b8698991f1fa47c087410e7e006c21f8c8e9f070a3400d4f818f9e1f440e38633087a006a635c7df18d53dfe26386b69ef71d3c3e8440d88020ffc03c440b881a102c03c4f798db22b227bac55d1eea2bcc7bc86b50ac23afc3584f798aba3dd457985630ac2251c1208a6d0dbe2b227bbc29104053dd62ae86c715913dce21783669ee312d466f49298f8231644944f6f96b61eda70ac3dd1e7d000e0018e149bc7000c6f1441b8006106a6d0c0031b4126c600189b08027000c00942ed80060bb23dec0030f7923f600188fc899f000c2674cbd800632f262fc00318bd31be0018c6e98d7000c6354c2180063082298c0030a6130260018c088037000c00d40198006006200ec003003939660018e5890bb000c42e4bf780062fda5d6c003175931d60018c7497cf000c5f34c7d800631f25e6c00317991c6e001871a96ab000c5aa4ba780062e9a028c00300a12e660018b9880f3000c03c4b6f80062dba5adc00316b52dee0018b7a9887152462187909edb0adc1124f6b800601441364f67872e3b7a7b2c003003a3dba6bac0030c7a18fc6ba4f638a06160a6cfc003043a0cd434d85031b3d3d862d1812e9ebf2a8c1178b0c9ebb2fec4c04dcf8006373a7adc2bb05720d2270ec0ef073e387200ac75f00293d66001801d1eed32c6001836b0d6a32c43584d97843a365a7abc0c1025137fe0e38dfe9eab3d4c2b6856b12761e7c49a4f539ea62ccc3d08b089ea71e7c3d28b069e9b2cac3cf8b2c9e970e741114f49960a1e9459840718e9601c27a3c6ef0dd20b741494f458006006c00c801d121d3d0e001873318113cfe16d82929e77000c3f88c6a9e730eac3cd4f3587561fec3ce4f318a3a12342784f278006139c03c816b0bb93c96092836e9e27084c7234ef7804204aa76ac74f0fb11dae335876b0cd13a7e17182db0dd53a360b883e69d0f1aec5474e8586fa29fa724c7ff1c2d38fe39f87ce9c7b10fc21e89ce8247048c0494e378a2a3c9a71ac96509753486211830b1a4138ce211830b06bd38b641d8a809b3b000c33081e3175a1dda6ccc2431921358612082729a9b148c057429f853e1d726a4c4ed1a7313bc2634d1b95020c2c53f4d19957e2aec35c8abc99e31af435c8ad299c72a445478cd98d862a0a103c0030032081a210c4211d0a2b7a668c54919be1e2425c84b7114a2d42665c1c5190532e63208b9490930c0c2a4810901ba0dd45c688a318ce23c4424458b8b162e3265bc0030036007400c893a9963070c5cc4c8385c202b263bc1270b4d02b600180ac98c70c2c66c40bd864a02f202dc25700b500363dd800c809b0c9402648fb860623ea616c31d19052f76001819300f12f163cf8c62817b095c05e405b8f76016a341c03f0d050036192800c96fb1e8c7b3404d8f76013226ec4dd1c5923ee1ba88fa9487029468d49ab93563bda0c2c715030928be3d18bc492df15744b74a1b8a4e38f24dcc7a31e71260e39e8d6e92af1e9c71948e78f4e3662460c7430d6d222e1c889828d470a6c351485985b23c92414c51d18590ee60fc89b88593032416442ad8006006c00c801d122d)))) (q (q (ReplayFast.packedGroup 6 0x45d6188838906cd3d6600c8f58a2e720ec55c517180ba3af43e1516f8bf63af28b6cdcf062645ae1f183e102e245a614580789e1b0aac78647f38fe61ee28b3cfc706d1459629f80788027004c153502389ce408a009c2b70e12085c00984e71e8d458e55f84bb155145862ff85fd104d133e10e84cf0d39457e08b8042a2bb03bc1a44a37987e30d44dc8a37175d456e54183771535456654283771539455e2b28cdca2ab157c07a8582a2a715b46954ed7831a3b5a799c8b112ce0f1c79987c0a2a30fc418283c6a29f0e041c28a46a29b05c48a5c40d1fa945267c685df0f161b941f34fd586323f528a3c63d1c7d45161ed84e90bc5450e39f87769d6f0c8475b51419bce0a4410184ed0dd60b843a844e38ad617742ed817109c601e289fc66708d619a2899c963226608827cbc39f1f2d3d9600c8f64a27b15ac2b68092944f1cdc513513b803a081c44a513989da1cd437451378862446a503c57d140e160a89ac16100f144ce15b83e4a26315ac00e81770bc544be56f8533158d44b6535822f153944ae3998b46a25310341f2512785ba0b6435b51258fca11dc5e787d0a24718dc31d801ca243189c315801ca23f2a8c2fa8a9ca23b0c4c1fe83a107c20b44239511b85ea11da88cc2fd072211c288bcae70a922bda88aca85041a29aa889c5491951146628c85270eed44162b5848312a242ec00e423d85e208f25c3cb870ddd36ce18f8db2831702540c54d11a20a1782172c31f1a2108f611e82e4a1131d043f49088927b010c022837106ee0db449e5111863e1e32887c5230a4e1ada5a2c7ff168944368798ae4a2170c4c1fe901ca213379c04b91078dd242ec3a8510587ae1bba717c09d1c5d050e0a18470a207157c848857ea203025404b8093006943fe1278366a1fb38c437450fb801a2a445478a63148e29fc117872506f2108c67684baa1f30eb40ab4d01a17625446805035a06a2a4287bd0ef15c543d68628af8a1e72cac878c5f5161d43be85f8b249bf31e2c2f084831a9533de3f18df8926f33dc8268315126d43b608d82069f4b3e943c650eb815a081c1b650e993722a3a873cabf001a2a42064c0c90085439656190e3957217d455950df838a437a870d00f1661437e0de85de9e3f3c7c57550b5a16a1efa86ec66108ed436e0788faa92a313b44a850d9808601144d250d786220e2c1a050d585661072869c4ed0c4e176a868c3cb219f0f1c0d58164a19b2bcc66b8a5889a70f2c26983c8a19705ac03c509d8f464272853c01902de429c03c4e07832a381a864ca9b19522a9a863cae315b632a45634e739ce628a2862caef0bea2b6a861c30b155543060588e4513b51a0e08586828183030402150bf8bea2c3285ec39d068942ee37482dd0ddd42e61bb8383149142de55d84bb154942d685987251552255c55f50b3957a255c553403580320ab400d8034a16326e454950af95522a441bb832ea15b2be45748a951706297a855cbe110f542a604c8750a14f1d2c14386ea82eb05d40494fe9863a3fa2852c6f51371428e10c8340a1432a9435c8aa8a13f26e4545509d87e20f2a84dc5a901822ff284ccf830dd5425e0b58175212e01e2848c5db2122178284bcee30125425657c8b2519522b5a68dcd791a3509261b4836700860924103509388462a72848c1c102f5423e39e82f5205142365f08cf2a1172b0c2118aaca1130bd43bb5067891215ac3778e9f168e0f742f181c720cd421e55283771519421614586eea1071e34190831f17f9420657c8a95155a226452f507f8e661baa82fc31320bd41f60e18206806720ec55c8a9914ce2b145408ab1157a2ad4525822f0c1a00ca4bfc97f15f5314e3f28c52a0f7223400c50798f1a192418b8092a0ef1fc4767507594fa2a5c2978a60a0e720ec562507195d2152457c506f95662bac0068a84a0c7026c831506d956a0424525506b9f263fda810c311204141a63ef8ecea0930e3482450678a4e00724e3c311138d41967c983429f9f0b8c7e75063813a113a830c66f08b61e6282fcdcf068d41162b29044a0bb06fc049856d0bb9416e2af90599772176a82bcaa506fa295a74bc56d1d2d33de7c9831719ed3fae1828fea859316b42d285b9059140ae5608b31205629e282ac4fb09121292829cb2f20a31b04595504f95862ccc53d805b15292f0e54f8bc314d941367c98346a0972b045498305079125fe55a800d150d0006000897ea0930c441a25047955e0ddc54b49c78712271a822c637003a00645fe5043890e131a820c019004940fe1888970a07b18f481dc5db207315ac2b6809682f7030c0bd50378ad615b404a5035964229dc5698aa914b6027c57a50338b36131a818c4470892006a817ce290f4e2b0a816c7c30f8240543929016a057016c54950298ffe1dda813c1c7037e177a0bdc19302f524c628f893098e30c146384f239e461ada812cae50a922bd27afcf5f14e1408e5e687b6a0433e4c1c48340a03f2ad42a48ab2a0134024570501d873e1d5a80dc3a51d7d40665998af90c1a2c4a805d00b15e1405e586860d15e540565968af50c1a2c3a809cb21096a2b4a808cb150bea2baa807caf70c1a2c42806c23f0405402e3068b0aa01317d4585500786060d5a802c4ff0949400e1898cba806b00d448a500180f2139c6044fff86261bac3828bad1ffb) (q (ReplayFast.packedGroup 6 0x22741f683ef17e642b427a80648787215c68d922907862bcc56d8ab515ea2a7c5438a5107e203741ba832f111e2f845ae92210ffa33dc61d841f17850f0e9148e3d0786478655e8abf1a3f1b0c55843c390ae47442a483c3151e2a5c53f8a471cce12ec4b38a830fae347a1e1c85723a21ff468d83c3187643ea1e1c3f110ae2abc530837502120f0c56c51d19c522b8c5758a85153a2b948498a4f0e4a226467587c09c7b215c3fe8d1b19ee47843e7841f087a1d2471e801b0032474400e89271a5a24fc2c5c0dd06ea162a11ac235164a2ba457c854924622cac8e38b332032489e8178ec6846b438c87a8235217e2b8a11ad231245a38a42e69235046a15242fa89a314522a8c5878a8b23031c9421187c112ca22bc61a896707e217fc2fe9226846b38a42e68997143a2b7c5428a9d15ca424c1f8887b12ce25942fd8c35115e26e460f88e710b621fc0ad9181046948d659692338d862b62917d22f15d548b63f287d30f9e10f421f8749245948c69148bbaa45f2b7c5428a9d2126293c43d8ceb113148b600e801b245700647fe5229a43e4892037c5c100dd489e19489b9104e216c43f8234a44b1c0434b869920aa09f2911c7010d2e1a6482a821f042e3d1a910cefb15f5487e38086970d32415410d82131e8d487610b8ba4a4274154879d0bb24252eee5dd8b1d164a33c635e8ad6977743cc43b8bbb19e2484658b8acf0d862c62678cbbb1a3243cc3fe8bd919e22b8c8798ad1092e215c9088aa690af1ff42e08856a4232bcc57187fd14b2182c6118a8e8c170c2c1f883750c1533c65dd8cf0846b227c18588e7121a0f1c0d486a3046a38ca5ddd0f324220dc45dd839507420eac1d688771a362f4c55d8aa515e22a3452b8acf02120fc41e1521b94ce1b5c5584bbb95c62b841d58bbaa42f1b5c5364ddb85fa09d413b81f71eda089423d82b91bb532d625a8cb4a42b0bf413a827703ee095417082df0ef2199423c4061840a0182908d0f30ff21e5a879d0f3238e484490a837107420eac68c921721ee40242fa92198d7e29c290bcae1150a2b944f38a6aa42b2fc48795211903a43ca301cb0b0c062c32879d0f324162c5c59086cf15a146d65998af9203246d2879d20b21e646be58e86b91655455e8ab82c8a1e7482c8794be9a35e2b8201bc3110ada15ac01b91f517d1482e5df8bbd075648449054cd186ea334207cc0c3032603e2909c3b90ddd484641d8bbb1575483e3658a72a12b406484a520d95b21b5c53e520b90762af2716c7a70a922062524c21117d1243e1b9837f1491236e71688db009a3b443c6831b063a243a46dced111b548263fe85c1186d481e41d90e4a40b1b3c56c42c98aca17742ed88290591480e8738b2ca4030b7c12a51ff96561c9459951fd96321c9458f50a9813642a285bd0b7163d47ee2af85bb0af932d61178cb4a083006c8204067862a019a8e3c7e50fa61f3c3a491d6a33b00648e350f3a01246bc35c90f2996b32d40848379233a23ca8fcc8f1122147de0f285c102ae39bc0e18474a3eb07dc0224819896a20628f9c9591ba504a60108128a127424c55951f18b6a15942d288290bb547be3a491e4a3db0ac415b8476a3d714fc7c951e986e62a4a8f3c43d0fb1479621e843f1ec9478e5468673151d47863f58d5ca14f1ef437090a69b071d246c150a782d6177a155c2ab16c1426684c90a70129477e27682aea3bb13b44eb51db873a08441a451d9821a32ca832c39d20c9475e21e843f196d475617b84709fd71e8c7f551d38e8210f43ea51bb9702024a7a1c7330e023d0c8dd86eb213205848448292a25b2acc8968e5d153947464e783f11e8945463d1915082f7328c05d81bf02f5473e1dc869c91ff13b447f51cd887e10f48a38f64a3971d043e851c98702272a8e3c01b003a24528e2cacf162e2b848898af0a3872af455a8ab1203e32a2225c44b0fa147060f1866ca37f0ea423c51bd888e14c404a505ba0b6157c2ee817b0b0546ee5f5863d0a813d0e03a8f42a20b13bc88249758ad625d28dcc11900853d0e2738f428f9b1f3470a85e298bf373462f51b7a12202ea8dac5491d8146ce540838314953b063d38ec11d571e9c7554f8581e23d3a6f2c5651f091ece209834106920c5420987b70e1e2d6c3888de501d2424427787b29bcb05c46f282f891ff0abc7c746038d722c3a032c06511fe180a7c2c56b0ada3e12659c377196546c60cb8199068546be35c8ae4a35b1ae457a51ab817203828d4c7f50f7211ec0ef8be6a34f2bac5d18a60a34b078c8c151a38e0a45ea8d0c31f07cd3a860e38ea0a33f0b6c1f14d9d85ea1cdc6ce4ccd8bb633342ef519d914a0d72242c01d090909b6206843108ed08661ce821904d9466e1c890d99e1230b486c519995720c145455197959218345664f0986363c228cac4b51ca9464e206916aa2df462c8b75191883e463e17e839d0ffe3e4c23942bd8e0e0af28c6c55f0af9462e37e83f31ba546264dc90e4a30f118c4135185a272461400d4fbd80463ef28c2c7372131460e3ff805ea303151c2ee517f8752079423d517d89de0aba8a4c17122920664336517b89ce379a7fec93f0bea24e2202c2f909ce1bba17cc3131ffa01e215ec40505f20a2c10c82bca2f305e41908b8116ce0fa431d828f003114c618f8530a2ef379c6d984e70819) (ReplayFast.packedGroup 6 0x48a40288325163a2bc45678a5707e2444c4758c3f0a5e376c53948c3864a3cec71e86730ffa1e1457d8b331f9a2c7c1f888c315b2444c4758c3f1f3e1c2c3de854303c619c42e08a6120ea23ec7fa8aae9f3f42ec760d0550d2d337e58c8d25159d230e9148b1e876f0b1c3c48629076e230c79d8b2491871ff45718af30a922af459387a7060a230c44783f110ae296406e8c8999120cba1dbc2c70f1218a4313862b0c0a0edc5628f3b15663d1455a832519a62ac425a8f9f0602346c1ca843706ce090c3658a66876f3cec18282c70f1218a430283251c7a0edc9228af88eb7444c56b43b7864a18ac31386290c0a38f43ad87a30ffa181442b83b707561e7432f805119be3ed41788479015e09d266fc3050a92337c25a90131d822b621dbc7a307e20c14192800d1e3e0edc83a475b8f460fc41928e3d060a215c80f90c7060a2bec5288103153e255c3ad88caa18f152448888f12452471280fc67f064a407c56480511bb6485a80fc7a3060a152435e88c311ea254c4b285ff08c617f456c8a19132627648b84e3d95d22b6c3fe8e3d17b2215c8e84e3d9c7a48a45704e3d90ae19fc0288e3d1bb70eac6ed8f348f130b1c3c48f3b21ee3cec87a877d0f06407c339922f218e181491b82351d4f17d47538b0ea46f1e0c3be8b331d8e2caa863c60515d62b9439287bf12ce1f5c863522f8e360c9491491c29b631fec1d582fd18ba19340e38db0a387402458e51b587721baa80fc63d0c7e3cec3f280711ffb006400e801b1b033ff465b4cd18ef222d66c087728f131e24426cae31e7643ba3c4c2c70f12431479d8af88f131e24410cf3b21c91e264108789116a181479d8549109a17d45878ec1162921368ff91b4904322d444d47898fca18fc31e878900e23d123c4c63d0c7e33443c483ad17e11e2631f863d0c0a3cec87a87e50f1232dc8eb884c8f13152418283f10f4623d43c488eb104239b407f85f514aa121466b852f1546222c5384cd18fca01c491c48b58e36181445a8ac3203e334471491c311d6040c6bc88f499a318f431f92411e8922d6192871b0c0a0c14668922f246e43d418288b5248948de917871b0c0a18f431f92411f6a32dc2a487a319be12d491f522f875a1fec917883b05fa317432681c7246d48be31e863f248248e2668c3250e361814921922f02063342922cb330f4e3e7c25a8ad699a343d46688a5516262a8c1f888fa99a30c142fa89b7147a27f45998a5f21162ab43d38cd0a45f1fec56d922f1c0620ea921c6050c7a18fc9208fb5124e48e49218d2d072a10ec875524391f60fc438d8cb6a48310f492052398032007491c52418fc2472a91fc019003a006c4995239803624fa822c2b30eed2dde0108023064522d63d183050a9217d45bb8cde896f154c25b8cde858f019459182c7116a3cce59489918d862b5245ac67316360c9491442c7a08a019491c8b1b11fa01948228ac1060a2bdc573854916462cbc3d183f111861e244868953111e22d44c88b310f5e1bcc163499195820c142a487a31186254c1f887eb15821e8c3d786f31b0647943e942c792ce2b041f887a3060a27e451c89b30b9a1ebc2ff89911e6617f475e8f3d084e0a9414d83b5058d48e60328b230d7a2b52822c06515ce2c8c91c8673208a48f6588923b8bea2cba91cc065246b2b9c91a8ac0a46f076423c523596222bdc2a48b230bea2cbc91a8753246e41a459c523796624384760c7251d8148d658885f5165e1c6c5945231965e41169068b1aa05b1eec816458b8606162a01bc565006d3c9631d90449c3b104470e4e2b863a3c92203c4071c5548b63a187e30f9e18a431987d1038e02bc35b80b105b61bc474f84fd1e613cce3d38f329bb71ffc6ed4f43a2723d0a503c55f140d42b61c490aca29301cc8a4467d8c3e19f205ec7bb01793ca625c8f28806b007401a4e1d80e6387202dc32500b536763318d9ca14f18ac853511d8862447282ec1c720b93fb60118fec982f1e9460b522780462532233c30508cd48862de8f84a37b1d2c8de421985ee086284ec305213931c63d18c70a0370c5480d4f9185763e427fac3911fe9474e2af85e09c570c44715503f8fd2474a819c389207d40be29190329f530c547d448fd8fee23f2669c7bb205d16862d08cd293df12244f741a18342059289cc7012271484e05b84d280cb3cec032520d8e1247d634b91c7a4261a62009c70900261a628abc56b17493aee8128af514b6405475d50cda19a2a9a85fd20d163d36f63bd8c190a810fb66de8ada80cb01948f883ed072a0b2403243ed80ca455c1f650ad843a435c234827697772eec36586c314ed2eee56986c514d1236e67b821d112b09dc13982f104a90fb60328bbb0f2e2fc43cd85b900a21594768878d174a07ec1f6832323ea278c230827511b50fb62b280cf01962d9c44a406580ca257c1f64e3d95c60fbe56386cb14d50fb603283a117e20fb41f783ed1c1642fc1f68e0b21e217d43618acc9b43115c10e90d6997f155465f4cf7842e36821f6cbbf00cb01940818bd90fca1ff41f683ef964a2ba457c8b2b166640642a4922687db2eec0328bd90ffa1f9490380631da22e941098ffc8787300c5424235a46a2c9a032cbbb0b9a346c11a865110ae0f0c56189b7147a2ba457c8a95155a297c1ba8109238e2ccc8458ec30b16))) (q (q (ReplayFast.packedGroup 6 0x18dc31d801b1e49368610d869e9b13012c680c0dd0b9d238608f88e08957140c2554cf1856e362265bc0af06d52f1e8188d0083cf11e4239819903cd045608a8cb715e62f1c676caf11c261afc5364cb7822a2f1c629caf1235a2bca5e3c11520ee43d249dcced0f8123662fa8484822b236438d90f7022a1e3c009893b01a22d467b88ae09277236408a893b1616384c90c493b91b2045438d85f5127524fe35f8a7c927733c458e4939963e47f466248d9822a3cec3018be90bea04540a5d1af164904563c7801320ee23646d5814b02061fec88e821f042e44e425787011ffe24ec49c85f5127e045491c493992720454242493b9276045465b414b91b20e843c7801306260ff41a18dab043e369c5a887e518a610d4892814b1d392d4646c83a10f1e004c18983fd068636ac10f821720ee0ff41898e8d22d62f7421984311ffa24c627690390bc1236646c91390e0248943fd82fd1dc21dea46cd0770f1e004c46c87e5086a1a3c74c892b1cf232dc00e922a91b31e3c00988d915c6034457286c514d5236683b90f70f1e004c746840d11b245ac190878b1b66368481e893891b324c45e3878f002610c4219841f11b23b1c2a48dc31b4240b454589a313d228a45518a71090a259c18183730a0e2d42746ce8d1f3d36862fa893091b324c4808878f00262364190831f0f163b1c49885f51b4224e430284ef1eaa178c81dc1710f79236649890110f1e004c46c8ec7126217d43c780131b4218147cf840d22d610cc218848509da40ea7cfc70b09ce3e7c81c91069b432c3c3928da10f7d3b1e76389309d1b1c2c8bd48d98522084c8a088d90f7a10347464ec78f3e4042498c54920ee2ccc80c8b2b1d8e41dc3c7801323fe2cac2a486c514f624c43c5831f064224ec81ec4ef1eaa40c63de81710bc13d5627790fd1a2524c683b901916661e3c00989310f7a1c2c200916b083e1f144b387d7212924c634c821304363d547cf840d00f245ac6c48171086632dc27689310bc5370e2178319072a3bac0318c4506ce010c6e19177204710043de4fff893e419c8b6430f861e202a19fc313052240c47ff8735003605dc1f391a31b9d04560bc856d0626045481e833f1bfe408a81ec1790ada034c0978b80822b039408a80d2a0631cdc1478ffe9cf31a3c00d90311cf12fa65f48ae2a04715b47c6501f8ad613bc6804fe380e6087c5d349359d2e24d27cfc70b09ce34027a1c3131b9e378c1a1821f01de01e217cc70b05f13b4e347892b1cf20ab23e6c6f120721f32753c31906cd3a6631f84490fa5337e2248e788d1f337c19081790d1d39e60bb82e51ccf026431f91bb1c5b13bc8984cdf8e960a3c8de84ef0de1322e2768749174240f226dc7c30f7e107c3918530878b01943158627131a3cec1d087fd0c52181426d8035078a2b8c5798b27162e2c945538b210a921bd4859896712ca1f5c61a8cd71ba629641f581e508f60b5423a43c5878a322c8d68af0991742845f4854919be3882341c10d0d050f1679d82c715f63c7c1e244db80ca18ac31383a10ffa136c6ce82ac89b701943158627131a136c645498d87421ff44b683111f8e0d9c32f898d21d5136e032862707421ff431584db1f6a367617a87371b3a11ec6ec8f9289b7019479d8629058e18142a483c509b619cc5678aa522262f044ab44db8a92388455286bd15350f1658f8ad9155e19cc7a143c180ca18a43028a8f150e2a1454b87a7078248a473387bf12ce1f5c8898a82878301943148a970c0a478c3d38a85150e15243fe8857148e0f1476942c78f461e9c599401387820b1c5498b1109b6004c91d8ae689b72b9c26d8b2f0e362ce2710c7a706163a62705c5eb165d306e3e991ef0f9d230e3f488c3228e35d48f291ca91871fa48e687d287833cec87b82c71c5a0f0479d80650c0a19cc61288c315f22c74911923691870b1c7168c251e76306c46190e49b43259c3eb91131599306e1638bbf1c59226e0848e20909b2a146e58a8a878321347168f3b21ca3cec6128bbf00ca181444d88c316262ccc59591ff0f4e1efc4b387d7012203fc1e086b9163a1b1460d8da114f5230e79d90f51c161e8c03286050a923a9c808489b9e76309444d8af915d22c4c599908b1185226e79d90f5184a01945df8605113615243d1901121e21c9469287bf1cf22a6a7b8c6bf14d53d0e1858f709c5b2a2c79d8a851b9717d454a48c39c5a2b5a1e2c30b23f2335a163c5cd058e18141db8ae715ee26cc51c8b2315821524461862b0c4e18a47b28b310f4e0f143398b1b11fa2cbc7558b290e4a460400687bf1556222c4b380ff1b953aae3ff82f50e021cdc3b943c595ee2c8c3148b310c0a152475588eb0789230e1db8b2315ce0b1c461867316363d0c91e87090e3624c481191069e872c6c5889069247538f63f48f4291870edc91a4789872e3f8a1dbc2c70c0a0c943c48629076e1df44618ab5157a2acc5628673157648a455f87250f7e259c3eb91131561230e3be86290c4e18ac3028f3b11862b8c57982ad164e2c941f88e3d164200347cf87af0de61bd48838ec1162d3e7e4ac89530fae2f8473690b301fe222a71ec2ad15e62b8c3fe860510ae0bd452c88fb154e0e5421b8d9d08f1230e79d8785064a19cc71e88c31f3e1ff461d800c99bf19cc3c1877d19be2bc27cfc32510ae) (ReplayFast.packedGroup 6 0x149c3574b8395ea40942c64b7f8c9a3f7422f4b6796ce1d1c14786f1029613bc0234b678c56448400c804485af0b5c16986b085bb0b6416e86b096a72a345788aa51132295a4f1c28b0e0e1baa476c9e3006a23b44fbc4ed0e8a2e82499c5210a3a331a476c8ed13c640e4499878d228a025a4f1c8ed006a10cc4ba498d8ad615b4022497588be02bc5cc86b0926715b4720491789822d4a48ac7f1187523b601a88ed122a2e0401a859d0fde15ac0228034922b2e0401a8ed11f1a0ffc6d98045808a011c35a4767803a006c3b348fb951a0c0c55248ed97021d147688531012d1f6e00e801b008e1f6a3f7c5310e8e006a3edcfdb2181175e1cc88ec88db2b845788b1f2016270222fc6b519061aba1e2c5210a3a1aba032c6b10a4a1ad201ac115006a18a43ed8064876f103423a4035822a00d431291f084db3e7c75b831f0129052e1908b7e806b04543c780350ff209b41db80650296189c31583a124460f146ce8f4484db00d45df8035022a1fe41368433085e10c4236806f1a521cd422f446d822a1fe442b8051122a175c29e862708be11b460c885d03c600522ebc5d72471117e29e86270ef2117c33645d7924e3ed491f82ad139e34b47ac810901ba0dd40258303045e173a136c0350bae1cdc136466597a623ec567426d806a175c08a82f50ff237643bc826d0cca1e522ebc035022a175c48b806f126616743f7496d9baa2172236c7f90cda11b43cb45d7806a045448b806f0ff224cc2ce8d290a7a175c3b849338c4e18ac694406f8ff2376c0378050922f0454081885700a2489448ac7f90756485479a48fba41e2c5a424c79f0f8620f641e8dd28fdf1cd469445d7a2922eb21e0c2b904490b560118ee483171c045134035822a1e3c01a83b700ca189c315814b131a062c1e28d18831704543c783b702960e843fe80650c56189c42b805100ce3a740c583c10bae0b5474f847b03c61ef22ebc47508e6078c16b82d10f7a1baa1e0c44f0ea227dc239418b9f26103c273870b1e8d052e1e08a80806b04540c586270c5621243fe84cb0c0a37342eb803517d21fbc218911d029608d43cf8c530a92215c5b38cd711d62fcc61f8ce317060c0c06e88fb06ea124c47a833107d61a2414789751b663adc48a45d7822a1ff4746840d0bae0c4c6d583a11b4e447410f8fad068601e40cb847a8baf04543fe8e8d081a062c313862b1092181461d805312da40d42eb85d509de1e34888832112661b0c48b45d79d1a10343138e97178e441c07d85d70f7a078c0ce496d8ffa0eb48fb48498ffa25b421783950cbe11e475382d321d5116e14587bd0ddd0f460288276878713f434b418b822a0f0c0c58be90ffa2e047689101063e2f643f789e3083e10cc218803509da177c5d083d10a3619b40f2845b01f22d9c1a18c5310922a0c54686bd151d278e5c08ed122020c7c08a8be90296464c8bb8db30a021bcc1f583fd227e278c2e08b6723e6224c67188cb8606232a5b3ca5914b61ae452b418b822a2d9c2768e8d1b861ff461d92090316151c3c59193083e10cc2188fb51a5a48fc1568f59196a249a5b3ced11702442481d85de93c72c9c56c86bd163d062e7688b8121a617747c691110f1a0f7c386818a924b1a6c15c86968fdf4284553459d8b3a05dc5c082e50125167604c809b1c590f0e3f78dcc822b0454164863900ca1594888868f0786399c89d43c38aca1e3449583db16cd0b2616483c324160f0c79d901087870b241e18e13244648921e1c1150592019479d859d0aca1e341e189e3062e19241d086370f36166c492809509de25d4883849f0d2a3e4c848834893c741bc82785f522e50f0e79d830105920194302811507561e6c2dc80511d3a278c178827504ee08a416c82e1040a1bac3798b871dfa43941f883c29dfb38a43d7895912a6224c5f090b515d6298454b8cd381ba0cca5c3cb2516662a545568a5f23fe334c84583751275278e31d8637089e448c00d801913c5167679d81150592019431d8637072a16745c387fb1c263bf469481e785ea10dc0f34d29a47e3d6436b919c970f00d421b8c2d1802440477584ef203e37e45b2c07500e61c822cecb65022a15943c6831b00c633740818395059201943cd8ee50b3a4154492843706da0b6417086f096cb04542b2878d0636018c0818395059201943cd859d1116249240fc9a713da28b45b24767808e010c2d642c98ece34a408a8565170e40b4164881f20ee444483a50778c7618dc8bc8431003141d648989330dae2452816cf3b170e40468168be8970f04545c387670aca1e3418991111dca41545e342c9859204523b3c7672021419e54a8aad06062a545568a5f207b0dd467747679c263ffc0688767205b180c2fa902ca0632cb49028b1ea05b2c7459588958d9e2b5a3b3c1150aca44441d58d290f1a1e6c3b383210b723a34028840d112a086c03c8171124a10c414783e4924b18ec31b9123247e24941565011822a0b24694cd2902293ffe3f88dcc996f047c1cd8cb71dbd3ff6179824304e93e7e8cf83e6903f13bc8918737103d3dc653d86d715ad081e09382069eab0bcc13a4f2581ba05025c3c565095e1c0482a8b870bc11d9e3cb8ec700a2159425787010f1a4154513831f0dd209543b382749d8f0ebc0024e9d874a236a74ccbbb164229d436e8ad09cf3)) (q (ReplayFast.packedGroup 6 0x24ac230845d145e107c276817b218e2cec8ef8d830de21bcc1dc88591e7e09bc67b8e650f2240444a18941186a2d7475b85f522592cee3e682bf145e1d243e787e9167128be05887cd09da1d2446cd1df0fb31bc442c86b08f9b05ec15f863f18d616743e687d9145e10fc46c4a2f82f631ac15f863f0b3a1f348778fdb1bad27de51791608fb30afc31f859d02f61f348eb8fdb20a243ba3e6d239087e3f6c59d459d9b6a1d0c7a2444983fa0942058c63f0162322c66f40b1886a0afc5c0859d0c7e02c4769892b0fb2007400d87330d820092058cdb50e8611243e780b109da27dc8ef87cc9c7b07dc12a4e1f953e0ddc5434d8195520ddc548497b86ee25ea287c82b104e202c287810b04c135d60b283ca9abb08741d1834092f70c0c6214803807e00ec4bd89e08a1f20cc401810b0a1d34e669d898c996b1b6436d8a6884ff387c13f8a7898cb18f45948b7996321b4c569463d8c7a3b5456a468f95aa125c58d463f857e41d231ec6cd1df9183e5d3821b00f10b7e3078c64857f05ec31e863f057e357405680190036011c16f88c100690b7e31f863d057e006c6ae801902f6360415f863d0c7e006c6ae801905be1c6c01242df857e18f431f8d7505be18e636082ac85bf0afc31e863f0036357400c8cb4857f0afc0bd80351dde05ec01a874b0c7a18e416f82db118234e437842bf857e42cc347863902f63de40098b790bea05ec31c8c6b1ef21a3c00982bf0e96218c8634b798e96218c5bc42bf8d1e18e40bd8f79002618fc15f8af30d822bd471e86bb15e10afe859868f0c7205ec7bc801318d610f43a582bf0c0a152486090cb0fd20bd46ec87730ef2428429583710f2225044a5813712162704736894f0bea427a865c5f5218f2cac3608b24a1831a3c31c817b1ef2004c31f8b0d0d821aec5878e3d16151a0e2a48943128223d409b867b13821a0c73650b38d1e18e40bd8f7900262cec0bd868f1ef22b8c31c80130c7e38f435d8ae09ef305ec6358e0b1a3218e48598f7915e942ce3a58deb0e9618fc31e90b30f22117c72082dd1cca1bc42ea84ef1fdd42ce859863f0c7a18144a08137138212b422f50b39a3205ec57286db1c8229aa850c47308f210347c982bb0332107284fc549164a2c4c55684b90cb2335c08685f71485426658686c715993eb67d68ad10da62c5a84bd12f15c9416e8658ca2a06b090c6935011964a2a3c0508abc9d0b42e47428a469d3b03144de4d8f843609ba461cd8f1579223616883b882f7223474e88c302f53cce21e874b0fa905ee0bd888d1d3a3ccc5914cdf99be3d9274ece9d206a1ccc808909720b61c0489c84af1b6e1a64375912b194642641dc50978abe425676885db0bba139c0b58bad212d416e81a90111d3a416a808ce9d20212f4676885dd099206f45e84d959bae365283dccbf11e941de4198c1ea0eb1d2c8f34e9d8c5218f444690751aea41dc74e8b28a0ef223483a8ad502f61b0c59144b78cf212da83ac62902f618fc31e90351d3a48fc36382aca06b375c81a503b84f2434281ac17b1b29407e5dc84a70dda13fc80f502d9f5a1b1c3648701066a29a280fc2d10ee930de2de8c369c1f0bdc7075011886a3f6e3f487d29fa3014c0a74fad8d761b1c5674f8d81e60d2274ec7410fd20bd46684d8f951e0fc4592492588ea435423c48ff8d82363a0bdc17b0c7236d42af8b590bba06fc4ba417b82f6249476887430abe2d6473e417b91fe157c74e905902f636d27a2c43f01613a7631e863f11fe117c26384871d3a463277ec6d9159d3b563678b1a9d1b2cac3668b1c9a331fa46ac49258c7a18fc68c892509423a3275bd09f15713a762af902f090e12348db4917922e007274bc31f137938b61ff82ef08e1350625091110f1a0c840224b5583b23502503c6d30daa29a2492c6290c7e18f444689250d363a3422f8a07044235745aa8d6e93b710341f048ff8abe1e343a191110d1e0c8447f89db1aba38b2746c63d0c7e3752733c7e10f2d391639c8b969abb18f431f801c91ff18f43a488fe98ff008401183231c4d0e9e2df83a70f35302e5dc86f092271bcc7e7488d8fca35744468d591226007400c80ad0036302a489c63d18fd22363f28d5d111a01c400d863d172922362af878d1aba1f9448980cf00e2006431e888c9227157c489863d012e13a42ed49139aba1f94038801d055a391461e89129c8b1b2c91f4d5d8fca18fc6ae4e418e8e35ba6edc74523b93756263845e9b9b2e94772822100ee12926e1c24707323f426d5cab1157e1b745334d9d878a123422f4ce38e8e1bc25e3c03502962f1c31f84491b692f4e39c80b0978f052c01a8bc70c7218f468c8bd319c53466011801b098e1d3c7224ce382962f1c01a863d0d1e007465ac0ad1817011c4604bd38d1e00625e3c14b006a2f4c5e3803502962f4c2b6817920f52f4e2238ed4978f2f1c00d89f700692f1e0a58035008a1d344ba8ed500391d363a68b6789821aba476d22d0069166e64a801a829723b42cd8177038e0b9489e88ed0b3618ec04d814b098e1234241414b91da166c0e3817705ca00d435788950126052c3738482912b13bc24147ef912a2c722cdc8ed006a166c2b5856d0aca1fbc60589f70c99166e47680350fde2e1c22f864d0986166c84147ef806a189c4ba845f0fde189c5b34b878a46) (ReplayFast.packedGroup 6 0x25c43c5831506260c4419c8615025a1ecc3228e5f008a2de473188c70392107c3e189670fae318475d86cd20ae1e42463c0191b3a231a4b8cb5b01d2064c38488110fbe1fd4209839d06821e34108898d0c2a123c35786b50dc6091c1f3897096f329845578afb15d60df4084811090231fc461140958aa22042001c003012e140c5bc80950482084410186e30d61345617e826e96f303b42b18582937b3f1c7dd49719206011204ac9710127024c04a49718006389a481c63d16f1025e1ce8e571f263bf204ac097012a0062022cb3114ba2c145558ac115ee185c2a88db912ad000e0018339062a03d407980ed073a01144de897112052d6637086ae937b140c481c07900a2240a4b8ce410f1613f468a84910d5a01441394003937a39040018f6312e126f63c585630ac242f4108804492e30e747ad906b20ca1c843988d1480070e743848b5b00061c3c4b8834923b62d643c58317137a0ee42c1848718161ad43a28263190607548a4c19d037e11c28a3c1d70e022c7c8a2d13f1661450658f913f8da62b620ebc2fd227a075c39887750a2e1aba89ec7310e0a1dd427c86e883af1ffc0eb513b82d617820ebc2fd03ad44b6382853f0ee1075e39887731bb21de429e89830032075c5ea82410e0e1cc4378912d12c1075e39887790a7a1dcc5d6898300321c1c6ec86b103ae090404c912f052544b6798898d225944be206843308ed44b67938f30a257091c5ea4e3d8b7e380c0288e3d04e9435657385ed1609424639e873b0031400e2e3866a9fd31fdc5e684749f131cec3f48d1d1e0e147c8878f8917353ed623a84791c0e43527b2c7e517b13d6615482fe98bf008c03b8c5e9d732fec4ab4ddb9772176c241864712a2140c6ed4d69a122400c2f04d2d83ee09425e0c98117822622408c61710222602694c8590de131266428e2b048e2cfc5cc81c306d6130c7f44b7f8c86190400c465d8bb6120c32e8b7e97fb00ec01e8ef913a10b363df82cd0f852ede1d48c488fc732943f18071176e00625e9c5030af9273e1c7834288131fc420443ed95ba2b9454e83ed0f4a1c943ed49278afa15fc2818bdc881310243da42ad92f2123c35a415d8fca01c465c80ad9ad20102023cc13107500760ae84d28033006c00e8019008e02b435a923f055a01043638f648fb7262430b8eb8813f15443d286171a49010691f801b003200740208025013e1b0c156409f80321f6a020d23f013e2f4c15680ad003a006c00c804118221b2c7ac409f815a007400d80190082304404f8bbf139d027e1928fcd0036007404f89271b9a4672493c67f1a5112166708ef8813f1fec04f8c390909027e91f87fb1d52249c00c801b003a2ff47da8f59020634b4023860d013e25841564bfd8b6215745fe41e181e207840a84e3d9c7a09da5d5c1c5025616845d551258b7a3d0288ecaeb0bea2cca45ac3111b3d046608e81190b36010a16bcc4705ae1cf445a51098b46071422f51078d9e2c0a789c3111b8538ae59f84c3048e01946428e2b008a0c6c6c38f13040d44061888f96a1fb0e643cd50f78ac202aa87ac7fb1d5124d68828934a1e3004c5508b030e66218a875ca2500262902865c7a121954346306860721972abc0098aa09f4316c42b285590afe09747d08f570c762fd2863c5bb1e9d43062688a569cfb0c5418b8fdd12c1339e67383c51cf9393e7278b32a1672bbc57c85e915d9138e2718aee928f15ac2b68045048225e2271caf90bd22bb42718b81128d428e4b3889f1d85427e2568a3ea0eb2bbc2a48ade9e3f18340b18bc1138136a678f80131a0736a46818adaa0833974836835ca02338245764da99a0636a2623c2d7188d3ef62e2879a9f6f1abc39d845e8ccf18bc3334fa184ba313c04d8f569ef32a8c3048aa09e8b1fc46144efda14601e212ec5b10aba09745d44eef8aba15f276cc2291df13b5610f80789da707dc4bc4e9786423a5a75bc4211db138165628ab515322ae45408e0514952e0e0e2864688db1f5c5c186cd08d9378e13a827305ee08926c1cc85167e10e45cc4d558f161242323c6470026193210cc21900f1340e2a5854915d9337e12282f104e9322e7c98fb700f11d463a88e3a98bf140c7a34c1b8386113a337c51b0a4e19ba5f5c0f50742395c3c580ab1f412f466818590972b0e8472b40b18b4e04740584b5986260d0c6f180f516770ae403c4a0380ca3dfa476c20114061bac27e86f08f972ee488147c983fe1e2c03286b10e8e1b84241801a89a3154426844679582119c549468f8f921f2c0e442ab8e921d0c26441a585563ef20d1c1a503460d6231cc7f718bd18a621591d882f71a3c573401382f6004c476863916b2004c3148c1a8c73004c3148b59172a2d6431c80130c522fac00986291e66329459d49f38e0e27cc3b9463996b2004c3148d1d00e2329431c4b598fd6004a59dc01d208128be0b284d292ab292c4658a80925711143e948d98de623a23e6c1d9237d0afe3a0844a802705ec15f80131aaa00d23b3c48d098d1676478859280271674009856516b118fe4aa8ae48b3b004c2b282bf0c7e02c42ce856517a1167615f863f00261594058843f1b6902c600c8766802705ec05887cd00261d0c2ce84ed11b1167605882bf02f61f34009863f0b391f363e6892b08760afc0588c6b0f9a1d2431f87cf0fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe53b878f0c4e3e3c5c08ed103ee2e9413f4ca187d207f416c8253127a00647e18b6685530c642388ca105520f82650c31905fe0b441f04453948a079453184530f7211e423a87b905662f3c7ce8ca10fa229f2650c7b9001a3a9c53347b9887610bc53e800d14cd114e52281e51fe6114c3dc80190872046c23a84790566014c0a7819b1f3610723dcca7b03ca14f4338866d0b7a189c28cca6b0bda29ba229c1e51fe6328400c853d0cda147c29384531fd21c6437444538e061ee422985189943079421c8ca11fd13fce17a8ff29a9f18d45ce4b8390c61ce439f8b831a9d0e8e1d1915ca35f1fdc3dc4e7f950e39fc3068013152d348608483791a42335a505c1ff141546b666491a38ffa17127f7c4c31fdd4686011921ca33f0c548cec317012546363848334a2f303a404946358c6618d28bbcee5129a37342609042a2e708a416a5171895a2cfa8b5c0ff0fb5458e2938646a2c3121c4a6440b881643ca488d20d08171c2420587b68c6b18d400c426d84da3e7c10083218642024a2cec59d12213f7e1cb8fdea293008c4bc50e9a28e2c9a839c5bb1765416e1c1837516622abc3fd8e02847b2b143de870b0e1a0c942af86f30bba3b442ed905b02b605bc37086e509da00647f58093083e08f483950b78ffa20ea858c6970d3243cc4b189ef0a421baa813c2910d2e42f44f78de69b2344443c68ee506421284049488d8ee21dcc29e89ef111a1bb216ac0650d6a25e482182d4927f1cd439b80188ec73c9c241475f8ad21e32228ca5b15522bd40848bc080671c043828bad0e061cdc39a87310ebe1d8c3708733003200cc2288b25163a06e423d86bf14f644241d58b2e8f3b0c4c1f344518e661cc43818bad0e021b8439b873500321c14019843903721d8c3af87230de6114458f8b2708f61e746c8805f127d36465628b27163e107c54b86bf14fa0eac71490b713711e7639b873512e1114639987310e062eb438086e10e6e1cd400c870500661e740dc87630ebe1c8c20f843308f6364481384510de642c44dc8a8ca1631bcc35d90e9075642c2874c6bf0de626e4531502795761aec56083ab0d7e299a6c8c1b9038e06fc0ce9027002a03d475b479d83721d8c3af8723083e2c5c219847b08a21e7402f83a114ea1b54591479d957a1bcc874445192a62f846e340338372071c3b1875f0e461bcc813801508724524208840d08a21e7475b8d910b7e38f401951499ea60fac20f840d216e1ebc5979109963a1aec59250b792a62f843e090b716621aec59350bd8dd614843774cfb8e8a33ea27ec6eb0de213f4278503d8a3a1bc22b4c5690ace024a819c1c70031406e1c88c448ca711043294b7386422dca567cad3159e1ae45684f7b8e4a27fa640cc810fa63dec32180189f8f1d2400c4f7996063d8e3618aca9e8316ec7d8857f1e823d6e07580929e9310341f14f3f860640f279bc61320ed2e067688b810125377e6ef8ade97c715ac5f14efd85224682776caa312ae2ae275fc7ff23813aee33c8eec9d2310fc21e8018912f18c444b4e77898616943168e6b8b5244242d24e158f7a087e34c8697043e128c03c4df981ea15fa6ddc2b9044534ae5c3845e99831e2c6604b598e8634a446048b9813a1d1445c4a4989fa3cc45ac414b9492406c0a58c230ffa01140018eb68297308c3f28e410006052c4c68d2b012622544634a4986720114001839d08223e4c1fe84fd11c637e43c6856d14922632471cc230e1f1ff475b4339808a000c0bf814d1f260ff427e83391d8e215c75b8df9128e1e3219cc04502fe1ef4632426b93f61eba0a6c39d11c603940a68093062a3afa0a6c70f11c6123c0a683390f19053638784c1091a123c471804502fe1ef4001839d1b761d1c356801904e605345f7848304d536ee358870f091a008c1228f37062638ea387cdbb0d5e238c001804502fe1ef425586e10e8e00641ce870f06821e2c6aa90788e1f0394108833901263bac3874db988660f826cec74519171d1c00c4b5b9c820062471c39d008a05fc64584fd0f7a000c1ce88e30685270e79f82db12e310cc00c48e3862637e4387ceb710ae09ae387826a8f672cb459887118db22b62387c90321a909ae7468b2e82ff01d4039841101de3fdc3904045873a104c022870f16b61c440ef80ef1f2e0d248ed903306260c5c04987b30fbe067413584711c2a06fc227817f09de338a135c2f104d6231c0de814e8f6711ec23a82f104d6270c463463f9fba1adc4b880ae88372cc457b87db16090116022841a8c2b15b42b5809288db2aa41be8a5a808b0114209839d16b611b4074863f06821e3410885670c2918fe5ad846d01d2035438487f70fea1f7c4088003073a1e2c18a831306220ce430a8fdd0f661abc39186e10922124c31f8967216e238c6ce8e630f82458c7bc84230d9a2b026cecb2d0d9a2cc2471c72311c635cc3668b2c9ae7398c3df48e396623d24679463f9cee238c31f85771cd6152c3668b0292e3071c6b9446d9c822d6c209839d06920d0c8ed8313062e18547ee88c70d6a07541319148808b1fdc3fa87df1022104c001839d16b61c24720897106920d0c8ed903306260c5c30a88c703aa06740df816b08e2397c022826316f21ad43588e63095a1c8c2368e9092e3000c40887091c822d6c3ef87f70fea0e740c980e9032e) (q (ReplayFast.packedGroup 6 0x80a202c70d00da1ef4202855f21a625fc049816f01d617844188f271ba925fe2af84ef094246da202c97f01263b4489084ef0809280e5018b2e92ff15b486987bd02de09b42f086e10e0201b40b7856d0bba18ac312860512fd280e5498b3115822aac21183f1109125fe00c80130ada018c3c6845f1ade0c5c256902b20de25fc73285d58a922dd43c8426d8e1a1ef4136801f004215b40b785dd21a63d04312862b1baa00d2136c70d04da024c2b58ed109de44847a08035080b0b74671426d880a09b410b83150f1a157c8ab44058e1a01b43de870b17ba05ac86380350f921e342ec84050e8a3e2c032426d84da157c2b280350baa177c3708ce68bab18ac31385d5080b010417ccf8319c509b638687bd0bc217748698f270dc2189400c82f9006a488413690c685f3008c1258a0284db1ef40cb90d30e161c0407d85bb0a861ff4338406d80da0be45e3406d880a01b431586270f7a05c400c8be309de1c2c206826c97c72e0481b85e080db01b417c85eb0e021c2403682f917c6443436c85f515992f8e57280d10db629aa5c0c2e51f962e8217cc7bd02e22e02036c2f90e121ef40b8870b16262cbc0368ae91703157c1fdc5e109de0a8e190878c80db2a545c0914d155a0ddc3c88943187e17cc51e89b7076606041fd82a300d90fee54a8aad06ee0c0c83383fb06612e060b88b8122962ab25c0c30306ee2e8c3c88a5f128630fc19783fb81aa0fea202c7bd02e21c2c5c0840d1df90be63de81710e1a1c2c6e782f91dfa1b9420285e317c615b404944058f7a05c43858dcf1dfa0c4c7cf8dff1942006217cc2f90809328618990390f192d662a48c5686430c7c19048bb995a29da45bc5870ca2181c6509014855f0abc5ac40b590462ca456980b510cd21ae56988231652219e36f8a76816b208c32885870b86334405a8aa90c53091c6c189a51fbe3f0c64240b59a9e2cb46688823016a21ec4b38c611a2d02d66dd8b2b0696161c3288d4f202a2cb4668857110462ca455f910b08062a441bb83031a2e250c4a0894b187e2f845ae8137121618a405a87a516063dbc07883fb83be361205ac82316522a440998a3513ea0b3405a90af06620a8c0c783fb116e22ec419886b1d6902d616680b5031a038441f88431066219c75a4dbb8b0e19446a79015165a33444118b29026628d44fa89af0f3e345c4a18941129630fc5f0890b0bf6363416689570bf22f1455f910b15220ddc18183f71bee23a26a7c013160631ac2f48b2a9a2f2ca43c88c6506ee2a44688c00306693346569882316521b1c59042a180a60a8265ec0f10afd32de59587a11e9a32860098b02989b03cc8244823875a31344114c2d961e17d4572482390461fc43fe910c973345dc76582d49123130c735463f8046130c4a6439b8736047c31f878b112215a231fc39b0b723bc45a0863f0b4730b42d1463f8b722d042628ef1038e32dc5cc831b063a18fa1b2c97500ca2e1c1b28cbc991b104423845a39fba168c6c34c01838e25d25d5c3ab1e6a1fec17e8e3d013a33425cbc6c30d9e2c5a5c1c4b303992dce2d88f38943f32642308fba932b45246f142b1a1221ada112caa321a22a7a0fac3991ba201440fa8c99056208924aac31512a9244631787ce8b330eac2cc474b8aca157443b8f3b1d6d16662b48b430b321e6a320ce131075102e3c58dc28813190471f43378e921d2c00c427d8e120f0c790840b04fa16c42ae879b0f1a0cdc0fd8e9d1d2e3d3c858427d8e121a5c790920d20aa102413e440b8e121a5c790849f0912102a1e1cf45132a2dcc1e18fed01250f0e7a289110e12127c64b83c30a0926567a2920c92ab0c4418b8fdd129924f6263848d004638ea42ac855027d1fb6537861714f91f56537854b14d51ee68498aea8f63486c55d44698e0611a2069c0d30125198654c89551565197e00c86470e822e5a24dc6bd159504865628305152d010e090804288d31fb43d842d385c20b4c3b943d78fca3bfa15fc1e50ffe11ea0f3c09903cd0926188843b06ce092431a87d50e7e320c0ee84790ed219b2124c43b18b60c4417a903f1fe63004239862f0cc2197c0cc9089175621746dd8c8c83a30afc6a7411785ea10f423c40278492298c1c18a451cca0dc478781d114de045c533883b0fd210ec0138a6d057e265450f4027887629c42c385e914f6345c0138b82822f3994217837114c60e0c52283191e1e045c1eb90ff18f60d9c00c9091049a2d9c49e43d794ea09fe3638a6883a309245318383148a39941b880131076299c18c842f03a2045e08b836883a309240098e6514c620ec533842f1e1e07447ea8171175a09fa0e8c24914e2004c53e8e6514c620ec533842f06e20e0c52283191dbe29b43068f0f07d61004206840314f6126c0e883d71ba6254c4ae8be11216331432c87230a56114c42e8f1a88a71dd4234877087af139c379855f0026176c2f084830c9a149c1eb86ec83a3298c1c18377049229c40098a7d1cca20ec533842f06e2291418c8edf14da100c53d849b0abe10340e88965186a0fac0098a7d1ba61bcc2738d1083a31e7c3068163059a069c21688bf10d617ec0e8427f9b66441449e424994c60dc4732838308a61ffc3f58a7d001a299c3dc8a450632079415483ff080231ec7cd8367022e32840be831906ce09fc18c8eeb0491) (ReplayFast.packedGroup 6 0x666544800d156d06460cc81911df919364118a5a8bd71ff42dd81e31c8515b672c85a488a31f9403887cf0fa61d2421f8040880b1f941df434996d604b2191c7011d310c5e86690c90b2232a40848a4c859334fc71380928197032c596423d8f7a1c2c11e80f5172a0e847c9878b06921a542c1423d8e12006c471416f96562ccc57c8b25160e027c56b40cb88a22c0a00dc01300da006c01280cb02de1014164416f8196009403680130e1a454c42683a118461e6c67b898d012613bc32e40cb804a1c2c0658cdd0ada15ac04982172041032e065823d004a1c0400d806d080a17ac6eb8d971d31032e11e8025003601b43de870b01962c442fa8ae712fe455407a8695126d032e0098701019603a63888b2c8197009400d806d0e1a03a455c85f51566157c4bf80cb20f221346ea40e9804a1c24380870d0f7a1c2c19183710c9a0df41bd88ff004a006c36c8cf701d2254c5f089570c0a3b44049856d0196465a074c02500261c24380801b00da080c3de86f30f5e0fac37085f501d2024c4bf8ac681d305bc18b80e923620672370ca55029a29c2326caa906731b6454d432380261c24380801b00da080c3c88943128230d45f0832315522a8c50889d113162e4c7008bcb20ed0c8e00987090e02006c03682030f22250c61a894116ba2f84012830b08463ae425d81b11d8631641ab86051be600ec1148ed10646157c06589788647443419189a314522b7c41989f6864717d44cb8a1d1e6d08f600980250e121c0400d806d16662cbc5618aad20a22c9411e8eb920321594065423d86fa0dec52f833914f5032e06584ef1da2130c89180eba24e338a065cd470c924672012c0130e1201b401280cb0abe25fc03180eb047a2cbc3ec8a9481d70094065855f0e1a01b44bf80630036004c3de878d109a1f24191816f01d6328c2bf8d770dc2193211ec0cb0abe01b44bf806300361bcc11e8aa315722a2c5888377014108f638480cb0abe01b44bf806300261c0400d87bd0de608f465e85b3118e280c4c88e1f22b61b6405a4a039662403c50149918f2202844a08a97150e42ac53f48c7957e2b0445cc6d9156108f6065855f004a08f43e4878c847b1c3403680cb12fe157c012801b0f7a22e4049816f01d6328c2bf85c9205e35f422f406380c62dd2065c709003608f40658e0a875f360c71540cb8e12004c036801b240e01b400d802501961c3442687bd1c8201040b58f390b8a159431d85dc8197032c384801b00da0eba426c4ed0e8a34a403243af8026481a065c23d004a004c384801b00da080c386884d01962ccc5898b2f15d23b1c1d78fed0f3639044a3878d117201044638b770dc31ef40b5913b0bba1b8481786ae917313b445c40cb8e12004c00d80cb1113447458a40cb8de61c24036801b23121ef44448b1115be3b1c1d78fed15de251c3c681df132218147688ba512f2024c13380e30196053a4c8c95317c225643eb8eed22e22702444c6f30e1201b400d870123122574485895317c204cc3de81810bea2b9c5598ae513ba3b1c56d9097158e2f2c700860d0cfa35ea11ec7011692004c00d87090e021e3c400802500da080c3de823d16662c4c5618ae9209e0c143ec8b3f190a39042928019118e297c6c181d5072222245d148c7967e12b4123839718922be478f841f1fbd1f665618b330406422c55683770f2225045f08b5d0f8208dc72e423d803601b487186f30e1201b400d918912b2318411e87d9169a230e36c8a4c8fb300943c780130e12006c41d823d0de601b438088010f7a028436c837103be456c6c1824718923fd47848fdf118e25e211ec01b0e0230b2012c7011b2a004c3848701003601b410186f3047a2cac5968b29157e2a4416489b9009a157c4bf895316e62f8480a90b51ba2018c012423d8e12006c3de823d1186157c65e85bf0fb108f611e899097bb422c84049918e12006c461c0351c1508f600987090e02006c03682030f7a1bcc4bf823d118620045978b3115822c8c8158a930e4a26e44a98be10f7e12ec3e086051556107c651839103223ed2461c8c30b6239e434548c38026264455e8b25164e2a3c4619017001a212420f842307562a9c78480630125264600992330026080c6498bdd1a3d08f6036897f00261c24380801b0e1602744c884c917c638bc11e8b2519271b0c56b423d8abe01b44bf87bd194605bc0498dd102b6004c379823d157a2c9c5478aa708463faa11ec06d12fe1ef400987090036080c3798d1f17ba08f454b4be38abe16c46bb8fa11ba2426a5eec72517ba259461a89b919b12f762af87bf09761814651868b02de08945bacdd10125264610186f310022cbc5988ac1164640ac54987251372254c1788be109761f04555841f07224282202c97f0abe34fc3248092803709b400d8701080a2ca46eb8b2091ff0dc447f8a77116a2aa41be817f14b523fe1bd83851552440452d440584da006c20287d993222c8a202c01b11fd0be60b78092858f33dc8bc834284070b1c7148ac28037101417c84ed0dc2080c649801a84070be437084ed04061014011870d1e4e15947648f7e85f31014386806d05f21f642028745214e006a17cc28d19c5080e20287bd0abe434c101913b04970be400d42038e1a157c869840500463c9c37286e10036092c101857d0b5e3dfa101c6950f92))) (q (q (ReplayFast.packedGroup 6 0x353c58785bd1769353e4118b290aa2375c5908e2912ce353c59689ff1a4f1c8c6424bb583ca03b43c589ad048e0e4c721857f093a121c07880790d6e0bdc3918bb51ae62cb25e7c22d165216f457a8f75179d26062a88e2912ce375c59082471dce349c20f89811659390e3c5857c9c531f5c2c684ad167e404a5e7c11f18ee3bcc445862d00310bfe21d839303ca2e5423a82b305fe2f3c22543459c520d1271fc0e10016484a682cd05178d0cfe2af916d067e139c38285e1220a05e201bc0370f1938ee08484ad1cf638ca4e7c311139d38a687b919e9c17467c702c4a10d3916063fe8c2882533d5c09484a70b0137de0cd83e49bc717c44154dcf85c641f2223c7d10f9e111c31a4dbb83ba0062487c90f148e0de453f4dab890e3b926cbcecd05a9361652980dd15b918665468619152135f60298c689a7f1eec41d46198da2298a083c5510c32041c2c8415581ca457c0aa4c778c6231da1c6c38d0ead102629e8d3e815b490420480ac9af718d43e7476983ba1ffc3b4853f225d35a6291851d0bb534fe3f491429a5b18ec31b80189a53073c675cceb10f526163ff9091130a34a2695c7ff0c5a18c4694d09100320bd43b94d1f84223452689c3971a25345e5a185a90b4a04746954b43968615a208cc4c3098a0462689c11f167e3e5426180ec835f18840d74cd9886e10e400c4cbd8622459a656c7ff1f2611d423981e3194f0bec03c4c618fd21ce477f4c398e721a643f486b105a634b2618c95912a631845f087910f862c143048b1097c72f8c0de801e97c703240de817c976b1fac6534b838b5e13142d24b41834e074a525c5b71681287e1bb8303036126565ea89f310b1263e17e8e170eea1ffc71b468983ca1ffc5db45758d1215d249ecf1303e924761cc8c488f63006c03181a50d311e1e3fd8ce48d171f94762438f986216c4127c24f01f63372127c38f062209341b38bb50257070c095423184621ff4127439b8b762472127c7b1156630e4118c7b115662ae41188abf08d22efc56185e9156e004c127868b0b620e6a345c2311aae2afa1cdcbe30b7e25846568bd4849f2ae41188abf08d22b0c2f48ab717c62efc3d88ab30f0e16c41cd868b1cf2093c5ea478797c608c455f87b115662ae42348ac30bd22adc2af829e8a1316fc699423195721424562893d046217e43c3493d8bf61e1e79d8ac28a132ae40098ab70bd231ac561423184621d4c6d5429f80c63b442778b870906191a118cab90f622acc5f183ab18763cbc5b98c4b00a22b0c2f48ab70462287c64d824708c226541b3897f01d908c65f183ab1e5e014466f8c4b16ea2b0c5588b73156a292c55c898f142a275454c906d1706000c1188723125e24f435742318a661834662896712ca25a44b5889f0fae30d4698890b0a1216542c884b30f0e155414f882b039a202c214823106bd0a7e37c829f1ba52e0e54c906d156a2ae43068a4b131e28544ea8a811a360dd465e8cc512ce25944b5889f0fae30d448582610b2a0ca45c14cbd8f762f8c39186af0d6232b625682291c0920863918d728f6315c43d88651104132860768dc28f632ae43fe87b119922efc6d54c8da33e351a406d19f0f19023e2bb808f02791ec655c87b110ee2ad23d8c80d0b821ff45ec8a81149603742c38a991a360424540837515622f8c61d8a670f62314602591730b9d2fc630f8c5097c72af45f183ab0f2e1fec8f04be394ce1b2c55846659c2619925cac1e5072611e25bacac30406004c4fd477f826e2f8416f877f1be112f617e87e90876316c5ba84bd036e3eca5bac43b072211ca3e9cba708220e8a0d9c6350fa506b60d681b320952dae4dc8e9322a108567d8821501cd288e021816701a5280e2de89918afe3a0c073498d8b6e3bc24a3c0fb0f1924de589853316550c5e2c38316926b18345114917802624d2481c737203d23fe076878c91c703ec7a0456d8f1e02f22b3c5670ad90abe3a182ae839f0c2c0e748e18f1635a20a5cbbf0295231e2b28946909b0c6c47047c9a05a375a3adc5671ced19862b58916806f157c01b465d9a260c82329c3190ca5158e3c78902863b1d0c37440fb8ac20c72076c31b01f5024e076809282db05b4049416782ce024a0b9c17301250496092809281c7038c04940e781ce024a072c0e5012505e60bc8092819f033c04940c5818a024a063c0c701250c762b180928187030c04940fb863a024a066c0cd012502ce05980928043008407d40fd804203f20bec02102f904b6010812c803f007c0be412b803e04aa2ccc39b1e2616641ca8c4903e90fb65278a530bda297a191c7bd217909ae1ce8c8c847b1c2459280cb0e121c0482940cb80361ef438587090e021bcc11e832302de1f2475b884d01962c945838ae915f22ccc8ff861713fe259c3eb875a8197215c06587fd1c05032e13587fd019509ae5758ae307da2b6a065c8c7019609ac2f68aec84d7107c68183ab03c611d41f5840d04d6256444987d70cc20c5c21186171541032e32e80ca918f17b4584465d8bda1972426c709003605bc3ecc7e31d6d1f26384801b02de17ae43b8eb682df0c8c5b987bd0e161c042f5816e8e932c0c386c5e9161d05be191801b0e020eac5f8816f161e2bf45868acd15de027c58a416f8e021c2400d832307562fc40b785e90dc32c0c32ecf631601) (ReplayFast.packedGroup 6 0x1bc28c82a10bea2c2c4dc86f323e90a860378c35214a30b43fd8c3500de429461682a1006a30d41d989b90de61cc42974519854200d461a83b313721bcc28c90a515ca1cc43fd852f932a1baa28ccc3513721bcc1d991f515c101be1508035064a1ff428c806f15c230ec5ec8877173101be28c8c3f186a0c9433f90a515ca215c0378a4f102e0dfc5354519854200d461f87d507e20c141b883ab075a0e545d7832f102e081406e897714ad0a8621082a1187e146442b87d506e20eac1ca8baf040a205c29789778d362e940119160902f0fc4182832f175e0c944e58eb322291f563fe87968a5f17b457045198ffa30fc42b83f1060a361464442a1987e0fc418282a115ba10843fe885714a6313c29783739542380c53742a1854230fc19283b30bda2b841b98103153a17a456f8857149e0dd440b43738f761eac8378cf51d6d0a861508ae30bda2c02150c7bb0f460c1435c867311ea340c1508b030d7e1f540a38f348543152c57287fb0a96340c4578c3f0f460fc43d58305064a0ecc75b85d1028e0f2479a841f222a14641508d6706fe293a1a9c20f04b61bd44fa907b15e908561a98a1d042a28e461f83731e8225dc5d74f459e6a0eac17e85bf07a125de1028e13141208341aa8a2c86e7085451c8353143a30d47a28a11146a0d4c50e8215147230fc61a89b90de61bd4516897706e60dd45048f2f14093d161168a290bd226e451286f30abe441447f4f418ff63d045208f4d009a380c79a8a110b7e3d127a6c7fb045a28447548f4586ea28127a0cf191c2628141bf8a089af701c46bd421580b2015403e807f00ae01ec10a8bb1903e1b4c50c421586a6287461f8c3507e20c145d88a2521d626e43798215009a34bc4bb855f0b06128403f807d00f6016402a805706ee284450c80ed1fa61b1c4d54d2f81aa34bc1994215986a2ec44dc86f306a62874512855f137e0e0c50285bd224a488410a8f4e937f30d44dc86f3137d2ec661a89b90de617a45148bb11e5b28d4793c6d914312ec64df838106ee0e0c5048a11140a0bf43ff8b95183233624dfcc3f12ef34bc5d74353987e17d42f68a2921d60d4c51c897701ba28142e08bb31e5a00324bbc3f1060a0cbc4bb8857140925de1bf8cf514110d4e2f68a250bea28a461f83f1060a2e8c50283530a9215cc510832f11a20ddc508435397620c141f885ed186a26e43798c3f17e61e8c47a897701b20ccc102868706a628b24bbc7a3060a23d461a89b9144a01f403d8055115e25dc42f888302ca1a8c84e49778f460c1447a8a090de626fc4bb8057187e0fc4437825b1ace0ddc5088f27101619ec518910501da3f4a793c47d0cf203b47e98a3084b71a1c12d4bb1986a17b487589b90f1e01f403d8055115e30fc3d183f1060a0e0405e832f22a231c406c857302ca23d44308bb10d453c6e00989e49e2705e41f34f0f8d9229f277fce1311ad3bce67a88d69de300c400c4eed91ae29f41c08b309dbf052c19a403786220e2401b4ecd8db22cb2765ce790d313b2624186470bb53ad600d86989d4f091c1374e9d8c2a066c89d84ef01a53a5e87f90ed06d13a4e15b819b00f139e6109821b00f20be46514da98722222c1b48d2d19b235a42d64c078e6e1bac143900097d73d4c5e38202976b346c87d4b9180363e0457d433d867a45e43de869895f718543c648d795f629f45da8b9111ae2a5c60383a10f3617145f58e1491af2b6453e88d7217e29f41928ad90e020d544b186eb0e6236a25c8ce7921ea2e4273dc4a1054539e657d8e779e762222735cbc7003647d272cc83b04612ed656c8a7d176a11a446b4b9197222b625dacbb515f622225dacad914fa235c2d88d56825315742d88f870b5207140944afb976a2cb48398bb5165a2ecc56c8a7d15f636a63658b2695f729f456c85c114c2012c2da8da915f62bac5da8b2d177e2a5c85f80dd06fe0b547348493011e04240818aae9c872c9c53e86cb15b12ed65da8ad89c5307748974d4f8cfe2b641478c0b0e8e1af459342b3837e007a150c3ad03ca11e423a8ff9056601e40cd82a088871bac377852109e111061f084430882006267ac7fd187533461908d0482a3039c0a84c91991a157c6e888231922389c76884ef1436120c4708d77218e191a648c55f11fd32362af8d34989f0fc44654bb58dba29f25c8c8d714f92dde2b2886b978e1ec20a3c5b50b6216e40678421178e08c408a89551075033e2108b91022a1594435805108422f1c08a85651c82351c69685dd16ee033c0fd8241028d2e4608a8051074a260666f8d2d1da232324aac9551a8d24f639886ea90d7247449e486788160a7a425d17901a51d4633f878f1c9a1aec87446398c723e7c2ee85e10a3e006231cc17717210cb61fb884b0659168e4118b29072618e457a8cf5023e3bcc2918cd9197a3b7c2d1831b1642313c41487511dca1aec58c475199ea3bcc2918cd907263b7c076831b0b46047c7cd888b1fca1d4231cc8230726219c5818013165a21ac31c8b0f016a33441238d8306da324407f80ed18ca26047c284a105da1a5a31cc86b10ce2c0c0098b2d0abe208c1c98639130203fc4118b291bae3194590912501da3e524c0ccb715a62ca43638b21167e12b42ca87d712ce349c3df486795a6208c594886710462ca42a88dd7164217344c08e2912ce)) (q (ReplayFast.packedGroup 6 0x14da3b0c55911e901c63f580710ec125be41890d492231fac3a18d7a8e8300743a087618fd635ec6528fc68e8300743f580708ccf1f9c3a085af0ec2199a481cc8f01f51d063f3891083671f9c3a081b2914727e44d98b4e903b1f9c40bc7331af51d2628f89ef0d3904ee17e839104ed0076009801d15fa17ec0088e5b0e9238443d58eb7102e04ec40e48898db22b2a40ec99f186a1e8c1f889b909ee1bcc10a88af187e0c145d7832f146e0a9405c84a30942209c221885b2075205e3a48013186a1e8c00e8afd0bf6267c0088e5b137213dc10a8c3f060a23d440b8baf065a26ec2ac4817802604ee192838106ee0e0c0138aa121e2294c4d487531009007600e8013002230d472d87491c221eac75b89b90de622bc19285e9137e0dc41c083770706009c5518a55135210ec4b78b0d02761ccc6eb47d58ba2155c0f6909c803b30d44dc8c3f003a2ebc10280130e923424708401d87e230d43ea85e9134627a43d185f10026004472d87ab1d6e26e427b8215115e0c14192837107020ddc1c18027154629544d4843b0fd225bc5868b0f21663aec37c8551105e23d4443867b00391f5600980111cb60c943ea838106ee0e0c0138aa114a626a43f4880596021f663608b028fab30d43d1801315fa17ec4cf87ab07e23adc3a48e110ae226e427b86f3042a22bc61f8305175e0cbc152882f1056209c443884310b638fc0898a370946128481d84428e93004c3a487e900261d2461a89b90e661bcc45787d1027632e47484749986a26e437a874884f323e447a40118f96004461a89b900de1f8c45781a10de609e43a486f51c21197e23186f9163115661528fc104b504ee09d87ce84f31f8c3f0881d0e661f4420f81c722a209e43768c0b0a3e156432f47cb834201bc008804b186a1eac58f89b91c9e1bd48398b2c834301bc02581a106e62c220d0c06f0f561f6209dc7d1083e071c8a8864704f2147c376406f8022012c61a801311ae01bc79c813b17aa06841208614827704ec58f41a18026235c720873112c235a47e68483212a13bc817406f8022004c1d980350abe01bc3e5857c80df00440258b1f187e30d4037813ba14a2cb2037c5bf14c21f5446b4011809630fc0378011034204ea3ead05b175e08147a2413b802600d42df8a6107e2032c34c86970276081455783751acd06860088013009601bc0a38c3f0f5606842dd85bf14c21f545578375175e081475a47d58026219c46b41a191ae33d444440118022012c03781a115961f9461d8a6f0d962c04253ccdb08a20a0e5c38c008023012c03781a10fc60a0c61f87ab1d6e17a42d885bf13d2268c5518aef14aa2b341ba8baf040a00440658698802315443d1830511ea30fc1ba8baf03de08141f88113021201bc2d8867f0d421a6c250897904523be445188f1041600420d0c7ab03410dce2f68aea850701bc02587ab1eca06865848e4f0bda16ec575413b894215e447f413984f207f469b83c680df012c79c8f1d11ad012e02587fd00de04e42dd87990756003209cc04b20e601ba025c13902761fec4d189e900de22bc61f83f1020643d46148aa3159a295457788e7084604241ba915111322ebc657811303da228c1028c6711e23d144c4820b14e2202c025885f034204fa09dc1390276201409c813b00de0fc461f8d6706e2309c1828333005619fc61a87a3137213dc2fd85e90ea615c43dd8215115e362c5be829b084e108c1e5815b016e059442f884301c20dfc141810315410a0e25784a10abe328c47f8db114c904ee61a89b909ee17ec09c8753042a22bc182813b134e1fec6c58b7d08463a5209dcc3513721e8c27b85fb0bd204e4037821508c604ec4cf882f102a1fec4438845050608141068f4514dd0a0e2b888af187e1e8c1f883051ace0ccc71f837506fe0dca09dcc3513720fc4379813900de30fc18283b30abe4414141833301aa160c6bb84a71772240c82c807500ee3b248e984830a4e04ec1498c0a850730d44dc86f30f460fc4882806f0abe118c27b85fb0bd208544578305040a00b410682090d0e20bc40a888710c2134c0ad85dd0c0a205c3ea8dd10166059404384270506454240bc4231c42454405f85188fab3d14532452f86ea428c4ab413980de08544578c3f186a1e8c1f889b909ee04e48528463161e19344d785e90bf62c0c41788151922221c4308aa911ce108c1ba9151175e044c28cc5370543021c0b24139986a1e8c1f889b909ee1bcc0378571042a30fc182813905422c344d18b0b161e0ca40268acd16e61a6457782050666063404f8884854304e461a83f10f7626e4379806f187e0c141d985e9242201345b986e10abe34bc2c184a309423b2c34c8e311c5e46d209ccc3513721bcc0378325054217a409c8aff0abe44140318aa50846013446a8b7316a633ac578413987e20ecc61a85e913721bcc0378c3f064a1a641028d6706e2309c09c8b030c9a439c4338375155104e603783f1187e30d44dc86f30d3208146b38371184e1e6c182833300561e8c2fd83b30bd213dc2b88215115e0ca460f881510fe211471f837f06ea04e434b84a112f215e42518519154229941128a9b1d9614cc81786590d5e42344824519848e1ec453742a1986a26e43798c3f07e22c2c34c869711aa08142508a551ace0dfc1ba8a7119422a8a037cc350766) (ReplayFast.packedGroup 6 0xa5606b8c3f026a0a542f3813a852b1ffc1928371217202dc013413b8f460c1410a800f005a30d41f889b909ee156447a82a5105e221c32888af187e0cbc2b9888501b2174400484d2826b003c61a89b9054a13dc016825b042a30fc8e483810bce362a06cc00f186a26e415284f7005a08543b08de281af14f43ff8c3513721bcc39a8770802b079400a40b785fa336423c81dd003201447fe40158a7a30643bc8c5d0029003e61f830507e20ccc015825b042a30d44dc84f7031a003c33f8d8b187e0c141f88333186a1e8c0c689b91ace1d0400888af05362df41e581ab016e04d42f68cd302ca217c45480d71662108c09d40d7987e0c141f88333186a1e8c0c688af13720a6c1e580b716fa06ac09a85ed02ca0ed466985f50ae2107c14a80d7001e1bcc06c8d6706e21d0410a87ab064a0e040138139058a29541f691391bca3aac3b18018858b107c15085f50ae2107c3d187ab162a3adc4f4910522563cf407690ef1ece3ca48624139864a0e040138377058904d661f830507e20ccc3d188af186a26e414d83cb016e056c5be81ab083e003c0c686f301b203546b383710f560c9409a838106ee0e0c01380e1107e216c0b285cd0bd204e4162caa30d1242e209cc139149e3adc150c2fd04f31ffc5ca4139876604e434c86970426128407680d322be010c52a893f0ffe223209acc3f060a0fc419987a3115e30d44dc829b079602dc5be818d1ace1d040088b3115ce108c09a80e11082229c09dc0bd070d04d606c8c3513721bcc0078011060a22bc5be87411662108c5558425187e0fc419987a305360f2c05b815b0356035c06a8d6706e20854099837f00a229e409d912b0272084c34b8ffd1646128447a867b0cf203b445180d30a0e010c00c40d7801e30fc18283f1066630d43d1818d1372359c12d8011042a22bc1d985470ae602e406b829b16fa0f2c0d585d102ca217c42180e107060dd45738b05155625fc47f40d78cfe063427b802b1b15003e61f830507e20ccc61a87a3031a26e427b86f301b203540158d670e82004410a88af01ae15cc05c827901c20e0c1ba813506fe27e45988b1b15ce2aac53c8463225620bc591888705420f2484e84d31d7a003c0f8872b058a173472d883108350b1639588270f0622142ad8a170972259c49086aa854320544308ae70a8e056c2e8888502ca2c14328819f220a177443691850c8e0064092888a84f330d43d183f1137213dc3a08215115e0c1441f884510b62054231829b16fa2c7c1e584270ba2059206bcc3f060a0fc41998c350f4606344dc84f70056359c008821511ea09e41c180d713f22c6c47c918684f31e8c18288f5186a26e461f83f10666063427b80d90056359c12d874100220854457832504f22c6c4f68b1f1b160e04843829b16fa009c89583cb162e02dc33d8679101e204c4308845110e1a8c2f680e084f330d43d183f1031a26e427b802b042a22bc1828463077a20544178861108a221c71f84d30bda0a8206ccc3f060a0fc4199802b1ace096c0088215115e30d43d18b2913ea26e41c184f7031a0b1458c865f102a20bc4138845110e38fc2b980d904f10b1612d83f1187e359c0088b290706296c1bb8aa9060a0ccc3d1874107660c9490180d506e222bc1628c350e82096c4c483b3064a480c4dc86f30d32084c30a87b0858b04e42bf85b30b7a40542d141398f1603ec10981392019096e3a08011042a22bc61f8c350f460fc418289b9065213dc3ea857110fe17342f8825b1ace0ccc01580d516c620544178845110e38fc1c1813513f22cc472d896f15aa2bdc2a882eb1e7a2f0212dc87f115e30d400887410ea61e8c19489b909ee08542f8802d105e221c16285d110e20c1419283b311ea096c12b86db205521fe3ea8571186a1e8c3a089b909ee0ca410a8c3f064a21fc4b9802d132e095c1c0883b0bce1944442499790fe25cc61a89b90dea1e8c19488af137521fe61a801113721bcc37a87a307e21f542b884f7065208544578c3f060a26cc5828b1b220a1a6469782051ea2359c199818d102a20bc4428845110e194471f813306ea172455580ed1a8d1f5661a82150022268c4d987410ea62b9c4fb887f10b61e8c2ff8b310faa0fc44dc88af187e0c1402d8997066615cc06c82a111ea1a8c1e449a38faa30d43a0875313721bd43d18329115e25cc4d18aeb00b626ee4cb8189213a0b140f688471105265e0168c3513721bd43d183f109ee0ca410a88af060a2054417855910c221c444388f5041e0b1405f8996934725cc0168c3513721bd43d183f109ee0ca410a88af187e0c142ff89f7105e216c43f8871058a0a841978381041e002c4cbc1ed219d0a8661a87a30bfe26e445783050ae6036447a816503560a824b9cc350f460fc43a089b909ee1bcc1948215115e30fc18283251ace0ccc1b88381070600ac0c68027102a20bc4158861108a221c71f857301b223d4150841f0d4628045849047220a03b46cd8973164d1a8e21284270d4635d2150d15118e20a8435147d5986a1e8c1f880110e821d4c4dc84f7065208544578c3f060a17342f685f121aa2bac4cb89dd102a20bc4158845110e016c3b08d6706660e0c71f4761986a1e8c2f889b909ee085445783050faa1d824cac53722a1262658189778bda2b92162c7a307e20c141e4909d058a)))) (q (q (ReplayFast.packedGroup 6 0x489a089c9e513fe278206bc1ab031202fc59880d71afe450206bc0d7031202fc598913f0d322c7a06bc0bf0f66062406b90f309ce08340d580bf1662048410d8112824302fc30a80d7158a2a5c040894307e204840c49105166201e417c820f042a29843c8904701da457c0694215817e2d34598420f817e2cc47ad80e3234d08360d58189017e2cc40c59147066a2c9c35d8b1e835702fc3d98189017e2cc472187310dd606ac4b186991c9906ae72181890e621ba427386eb125e441406b80bf1662467c7c9820d00e60bec77182870c2a00640ba905d212a18140e2862b037634b406981ab08e203941c48b78841b390c0c487310dd6441406b80bf1662400442c820d22f239340fc8698841b1cc480086e909ce3e4c882919f041a461430a82f906861774069839f07123d8435b420d80f23e4c0b581ed83aa06720d6c3111c4906ae56280bf228e1cc441d86eb180e3b8c8be8f930772024c7f8418d873e0afa0c5c0bf0f65062600d8b1f027702fc8a2413589da289c00c41259e1e2c9a06bc0bf16621ecc09281132272062c88280d71f9a0c8427384332325049605f8b310036044e3a88b1e817f3bcc05f40d9817e036458f826d11ae02fc34c82130436238a06cc0bf23f6157c2dd867f1772434c88184831a9e010206bcde7122d02fe05f8f3911ad02fe77f903101ae02fc73b88d70756312c2d880d90d2e1a64250826312f1036600d8e4e81af02fc73b8eff11ae0eac6258b330b7e0144530857117f216c464c827704ea2abc10281f70452042407d80d7152e0c0c1ba835b113a30fc0408331158a393c06a80bb1a82376a06bceff11ae087481840bf9cee16fc02888d7075608d43fd82fd18222eac1708e3c817342b476f88da816f436c42e408180221d040048b31010230fc1f883051dda0cbc0078a7d1dba4724016825b042a30d476b89b8810f0a8400a8cd881031d04004825b165a00445988ad90d8e43a2005c5bd0b6e445a004c25b000e02dc007802d042a22bc61a89b9054a13dc005808122a207b46fa8c3513721e8c27b800f054a00b410a882b002227e418285590ec2002447a4081801e00b461a89b90f460fc427b82a5042a02dc003800b102a22ac4228011026630fc1828423017a15641c3832f11ea15cc8d5400b8022096c59488af187e1e8c1f887ab060a0c941d981810bf606242f38b1107920dc43ff81e5083e2492003c0b7001e08144578c3f0f460fc418283250172001c2fd81890bce04d41e48027083e0bf409c8279041a4262003cc3513721e8c1f884f7001e0a940168215115e0c1440a882f10c2221c06b804d04ae156447a800701b2002400581ed078e0f2c21381648013003c61a89b9054a1e8c1f884f7042a00b44178887102a2184457830509a602fc0b2808703562652003c7a3000e020400489e90bd228ba06bc00f005a30d44dc87a309ee0a9410a881510c2209c05c80b7115e0c1419286510ffe079409a8559027623d40138bb7083e454463881ed017e1744442816501023c0205ccc3513721e8c1f884f7016e003c016825b042a30fc182832513ea016c06c8b0301722c3c06b85710bfe04ec2ac832711ea42bc468902481af096c5878b0313ea0ecc3a08325240630d44dc83f109ee003c15286f3005a08544578c3f060a2b9444285bd031a0624857909d179e07b406b8b191a5e3d3a06bc2a5005a22bc3d1868709a623d444385550aa6204a05cc25b00b627d406c8b030f560ecc3a08325240630d44dc87a307e213dc00782a50de602dc099802d042a22bc61f83050ca217d42fd910d102a20ac41788270abe21144378887017208241a98e3f220a42bc076811f1b5102e637982050d322c6205bc25b002230fc1f88305016e2ca44fa8a5b00b603641c18ba3022502de05b80d7009a095c05c81250bd227a406c412587e21eac75b8571187e049452940b9801e08141aa85cd01ae30d41f880b71372003c5f980b920121a440d685f504be29520d6cc3f07e2293c092c3830227044c0d640b9986a02dc4dc85cd01ae013412b87a307e213dc00782a5005a08544578c3f060a15c409290b9065e179c40a882f0ab2211444388f51c7e02e40d641258abe15c461a80b713721bcc3d1910501ae01342e682fd09ee003c152802d040a0854182839101da09bc11f80b3035a271452a8a570bf60824343882b101623d42a98a51024a36a20d6cc3513721e8c1f884f7001e0a94016825b042a22bc61f8305070637b440a882f110a362c4308887169a0824269894102ca2f845e540d7986a004405b89b90f4613dc007802d040a1d0410a830514ba396c58885cd0bf6035c53c855905fa23d40d68aab07220f420d6c00f005a30d44dc87a307e213dc1528215102a218400888af064a0ecc47380bf02ca06a40d6852e841b0e4475340d7864a095c41d40b7801e004414a80b7040a08341aa8b1a816f004414a8a5d01ae29e405b8aab06ea083a05bc7ff072202da107c2950022297461f83f1060a0cbc06e81131bda27e4328800f005a085445787a31556239c211915103da0a5c14d882b110a21bc40585d1041e19d447a429b87e20c14008800f052a30fc52e8ded02260cbc06e8ae7115e2aac473842322a207b414b80d509e617bc582829b10be220c28c429b8abe27e4016886f1016083c23e867f166d) (q (ReplayFast.packedGroup 6 0x154401d86170b2e1f5c4b38587022602a435087230e4a27d408b89ed0d7a276208bc7f9019612bc3b8853d13de1ba2085c6170c0e02fc3f189e8815302a4063c9f90d8e2762054c6a10152031c4fa86c313b1031e839803481531a8401a8013140227a430680a911de23cc3eb8923114a259c04689f508d227f487a879f138a058c20f80c702062742063c013140200f401d803f1b5e38cc4e6833f0461023601e803f0e4a023435540a9802628044f4860d007600fc2ca40a7861a0c3a052c007026e39b40858be116b21f0c16683511291028e4fd87a9160d01fe73f8a8a80fb0a44145817302d2139403c407b80fa062403d407d8fea11a438f407b88d22b5423486bd16450166118805912ce259444f801117b9016625d82250f7d015e13a827704823db202ac69b090e2e92027cb7f1d61012e18c8dc28053001c0148825009d001e0538a09000e28e40258e131469012e03d807d00ae01fc02a8059009626ac3618a18809704fc3dd80a71412001c51c81b3147a1e7c1078a21009628345f783a5014628a40a381170152241420f8be11f761efc508872308462854357853906260ff4298848f018e0d0a051c0071472029c504804b141a2fbc10785c10b7646b2025c0a71412001c51c80a314220e643cb87fd000e28e40538a090146284487e820f144204fc0d98a3d0f3e1eec51481470152241c20f804b0bae2852051c20f144206cc51e813f0f76029c50480071472028c05283ab046a3cbc756879b140a051c084837510aa242211ac20f144206cc51e813f000e28e450e8235144a2f1c50a801107e2108c4b2858b10f6281442b8a28846b06cc11a420f800e28e410788771451083e0d98a3d014e28240038a390756309c5af41b3800e28e40d98c4a81530294054811718f2058a0d9c0a71412001c1d58a38827f29040038a39014e30f4504400780ae016403d807d00fe01540038bb0826b100c0f540079e5a04d40538a0904be0bf43ff82551482001c2048e17190610fc0d94007814e282409a87ff04aa290411f8a1d12060bf4643825f0452083c5088007016e28143338a21027e04244288b5d1df20d748c88a0c84ab04d40538a090ffe0bf46438255147a097c114820f1422001c3cf82870de621740f1879111d225041f58b5d230611dc506841f200d0a1e3ff80a714120bf412f8229041e28440038e1718321dec3918c830ed228541858423127509563898bcd0fe508fe0038791026a029c504825f0452083c5088007014602944a0894b16ba319c17e87ff190e08fc0348a151b4e1034506917f1e4a281211fc13521d623f411ac5ed147904d651482550fd21fd45208a3d0bea287411f8f7504be08a41078a11000e1e4411a89410c0a18245ae8a2500d22854651828702ee176c42e813484ab1c0412a428782e2328a12aca29014e282417e8dbd047e28840538a0904be08a41078a11000e1c546ec82d30ef613fc34f8213043a1e4411a856904aa28344a086050d5a0c0c5ae8d5284f3020460a426d8f861f143c086a884bf286436386d914622f5451a424981022ffa10ac16d00f104fe1078a11000e028c052813e841f0854510820f145208fe08b8235800e0b0210ac07b00fa015c03f805500b208540538a09072231244d586c71431085602b805900f601f403f80551761045e303860d21d5001e7968117000e28f450c87f5014e282417e86d3145a1c4c6918c971b79001e10a8a0d06ee28441c18a05022e28a411a8a41000e08fc5af4007822e28a410a8a0d046a290405280a90cb21e7c1bb8a11070628141b880a7141201fc03e807b00b2015402b8909120e24143eb800717c228543e187bf135a237c21689ab144222fc42786a51ed108fe302860d0ca908d63dd85e921d508560538a0905fa0dc410a8a0506fa284411a8a3100a2326211ac0a714120dc410a8a0506fa284403f807d00f6016402a8057116a1aec40f4215814e282450c82351f261b4c10a8a2d043a0e8a11aca1900ea08560538a090da628b442e8334822f0dc40538a09041e28441bb837d141a28140f28f2d05fa1ffc344818d083e0fac7c9841307fa14fc51e8117148219b430281c71092244c22741178a7e1ffc08b86350cd9083e1078214844f1cec4de4215814e28247938a3505fa286402886c7193628c2107cf2d014e282417e87ff010d07ee18c8f7283570e241248b9d0c6a07947f940a780f601f402b807f00aa016405389ab0d9628620a3ca29148239cc30681471441029e5ef80a7147104fe084813e814f029c5df89df1469029e03f807d00f6016402a805703f628d405386d1103d029e0fd8a351cea029c0d58a3d0d32006c51285ed0bd228747568a28841b381c5f141fb814e01fc03e807b00b2015402b8355103e1b5c50c40a784ae01fc03e807b00b2015402b8963014e207c11382b90da224f451a40d78e0224f2053c25712c6283406b80a7095e28d2053ca0d04ae258c06b81ab147a029c05486db14723b9434b8e6903f61bcc35880650e461d0c3a380bf00821d744968c350022374c50a83eb1b71035e34a81ab147a24f412b820f0026035c5b086ef041a157c82a420d85460832107c6eb0dde1d144f7420d801a28520d5c1ab145a3b3c3f887f51efa28e20d5c1890da228d20c4c7f50e621c0c374877109f22f340f541219b56) (ReplayFast.packedGroup 6 0xdac09583668227154430b8d208217430c56040c78de2147c27e40c199f6322a051cdef0181023e0518b74807b467c01e408d83b204740a9408397c616a2027d1b902a500fe8dc85a6807b03941a1403b85a23d6201cc3c7079a061c0d440118f3e432a007c62d0c620062002c00513f2276404689f1001e00ec00889cd000606aa008c08f13fa02344f88083139200e4008800513f21e4401cc04f13ea020c4e4808d13e200144fc83770706274409089c4801f276400289f90db2003a008c943128202045ae89d5135a2ff2007c9f513b2003c01e89ec801f276404689f1007200fc34c8697092606cc4f480c72122042c007852b1dc2135c45e88cd13c204dc008400f80761a5c2508699030a003c3b8877502260bf423780790442467c16340c793b206cc01d869709421a640c2809b1dc2003c01d810b018e272410d807903aa059a007c08d13e200ec34c8205030a023c4fe800513f23e4c2068453139a275439c800f1076250c3c88b4d022d06ce04689f100761a5c2508699040a06144ec808f13fa00144fc898503ba06cc03c810b01f63d6c0b38fab1f2610344e289cd13aa2d3400789428217084c08541679eb6059c0ce41b383ba026c3ff803b000a0bec15b8fe3043647b423d8ea119b230dc1d841ab8dbe272208bc1ab1389044e10d810a811f1c6c4fa804f811e276201dc03b13da00f44ec403b810627244ee808d13e2013c4a08b5d026e00ec1d78802809f00144fc804f138a020c4e48b4d0f2227341b8837d047d013e0d989dd011a27c404189c9128204dc40189d9007a27b45ae83a9189200ea01ec0050da627e201dc03b009e280401e89d11c66275404189c9022e369c08941b3800a27e412a81b313e9095604189c9000a27e44ec87910da606ac4f6423f916a27420d5c08d13e200144fc812113a20ddc4e6821d0fa504861238c851b063f7c8484117810627240278a01000a27e401e803b1c660ddc4ea8da71399042e4e480c7800a1b7c4fc404f809e2724041c005059627e2027c9d9009e27a404189e1011a27c44ee808f13ea1ce46b78b7f17120482047c0050db227e2027c9dd011a27c404189e1018e273408584c3009e15a412082ab0d61013e04689f113b200144fc804f138a0e0c047404f8b6e013c3a78d6e811f004c4f2854b011a27c401c803b01ba023c09e849710a227b45ae8bfd1c5611341b2410b800a27e404689f10c5e00e401d8b430b4a16dc4e2838301ba04f44288b5d167e2ff2063c08d13e200144fc89d90da61b644f689f5043a1ce402a86ae8107004c4f289dd000a27e406389d101060ddc4e685ed171627f2041c587000a27e40418802818f161c4ee800513f2200c478894b0f2200144fc808d13e2031c18889cd07020e0c4e489a91389031e21d8371011a27c400289f91dce0da41b389c9049a0e144e28e9701531d348af404b8fd606ac17f4005800a2762008c03b007e16544be860d04a900160088117000a271479780a8800b042c500800513c2012c30689e91d5a045a025c00513c2004401d803f0b2a23bc469804b139a08fc4f486cf018e27b211fc39b022d012e01f800513c2045c01e8daf13a2012c11689e8809700fc00289e10216280401d85950fae259c47788d3002202344f880390a66135c36786dd092627b44e486970096321400d88208217004436e8c3d1391004600289e1011a27c401d803f13ea11a44fe823f1402004c73389e50aa2042c2c788eb074231844e6801113a908fe00289e1022e27d483989e9007600fc306859511d643d44e2846913fa00144f0803d007e2efc4e680111b5e08c44e883191a0a1a0208bc117138a0eb442b823f13d1095678d8a00847f277462581218bea27f208bc0050266045c1b8879b23461e5a08bc13313ba00144f08117139a0e844af8fbc822f152401c803b01ba04f44288137129d001608b8c3b1392276400286d713d9045e00289ed13b21b3c08b4005800a0e5409089fd08d20f0c4fa8bdb1391048609089e513a209544e68303047e1e543fe85e913d109561d08004824300141d0808d13e209f44fe800506e227345fe889d002208c46828bc706420c7c5b98120847f00141b8803d007200ec2d885b90f2627744e285cf01ba308c4e64005807a00ec3cd8c2713b216d44f4823f13ca004c5e38a0113aa00144e6825513a238cc45088d3018d0956613823f16ee2792002cc27047e27945e389d50aca00144e289dd01ba0c1412a87b113a1095601e803900760dd42e7423f8f3616d44f48c270bca2772063c039007e2efc4fa86dd0a6627247f084d681531b744e4408d811a278406380a91852277401e803900761e5c3ca89d906e216e436589c51392380c66489d1139a0c0c68042358fa21f3c74f8b7e841f1ccc65c8e910fa106ce36c89d883130e5c4264149843a0e7417e8cf704ee09bc0a38ff721ae480402881491035051e10e8411174d02a6063811701521ae44f640a9815227243fd86c513e904fe1d08c26822f1fec4fa40a9811a27841e189fd0d422dcc4ee80350bda2792046c08d1402031c3f280a913ca154401d803f018e042c2cb88f3114a045c4e486cb13b1045e3cb83711c063324089cbfd13990236063803f015227942a8803b0c2e165c47789230fae259c08989e9011a27d423485e913f9044e01f80a913ca))) (q (q (ReplayFast.packedGroup 6 0xd74174827b059d018603080b908b22efc3a581031aae18fc2d88ba508fe373222ccad7017229ec3658b248173384c030c45910ee14640d2891d07922ccc2f58bc7211608c476380511fda2fac5748c3b01720eac7078cdf052601844b387c100363512030ca5f155a2a541ba8893113e419c0308e5c8bd711642f54519806a3ada22ccad70b623ce4224cb2b0dba29ea16cc2d908910f2661e83c90fc214647228c2f1cce475c22c8c5c8a330d94592440b907211d21e4cc3d034b1a3453d411594b62c3c57a8aa91522134400e88ea80c70c5476d40258c0a114472f80bf004a157c28c801b1d6a195c0d290f30f1a08c4273919f1cf220ea012c60508a2397c5e382310c8218142288e5f178e1954031802523e9018e3028451017e397c5e382310caa01fc2a5811520163b4433c90a512a62f2403183c90449018e2058062879318142288e5f022a02fc5e38231001225941f8842309760f243918d388cab152c30284511cbe2f1c11880bf0f3e0e84768919f1722402c37a865f07d610447c987af09ce254c5e48ccd0bbe026c86f815b197a239c11245198f76397c302855f0f1a1464768919e8a33402c3dd8e5f0caa157c33385190a961bd4118807f07e226e44a98bc90cf23cbc0fa822508460f2233ccd3f046114665df8e1312c2040c63f8519098d199e11887bb202e1ae480a8641977e190232ac7bb1cbe18145e38f8f0abe0a2c33390170d7240543fd86548ccf0a8c277855719c644c232fc605022a0e84768919f06821e3457d81f70559152e2a58b0e8cbb38dc37643c98f76397c3028f170f46350c1e446078c1a181c05f80130259195e5e3855f0cba1e3232ac3ed0abe3e3c888893f0e0e0a2c8be865d0dda3c4c71b90448c5f0e7c7c645d79e761c6c2eb46239d4a398c562461d897e36b2022c413008a1eda2f3cf3b0baf3194153c7090d2e128c5e682a6888f111c7a945d1a05214f429f8e29003108361ca8c45085e08347ea45cf8bf60e1a253c6bf14dd04b656584a714de04b436b8afe8b832f8409b87c51b8227020fac40b03e9129e0968aff1596384c883446588521c7205cc3a11d8e014405c412d894e1fc43fe8eb7094e1fc43fd87e50ffa2bf47a980bf11aa11943c985b115da1b8409683a519ee03ec70a8539082203d411889cf154240444a684230af312b449a412d894e1ff43fd87e508ca16c43708aed1cbe2a242bc85c1025a08c22e0c4a70fca02fc3fe8afd0fe22c1c7a987cb12ca1efc43d8723190a2a82096c4a70ffa2bf43fd87e508ca16c43708579099e1e4c46a805119be2a243228aed14a602fc4d6878d05462a84180812d09420dd434b87bd149216e425684c1147e006420f816903aa07222bcc4a70ff61f9423285b10dc202fc16a81991cd215e46c84465894e1fec3f280bf1e721e6c1d0845d08ca06646c88db301f5129e61d8a6f1596129c3658b00894f129c2e0428385063d9461287951876356464085cf1b2e3cac51d8e688b831e3c2e885c1160117465658b0518761b2c53745c1960a30ec3cb8c2317b20dc41d685d1107608c42e08f53187602fc6118bd90f2e0dc41d685d114a62a8454485d718522bb472f901105aa08a46d78ef9095a227c357896719e5175e61d8c2317b21e5c1b883ad0ba233943a5863f054517465448aa10606294c5378ead10ee2b2c6c2901118a1173e16a86b516fe31f22e0cfff160916e66aa83208657027404c8646855f1f7c1958b390fbe347466d843523ca147c29182ae8b473b4c34c45a1979a46ba2cbca530c0e29522c7c7f11d51162e4ab8eaf1d8515ce0e38d4c822f0c6c08b454f8aba153a2adc5a11b0d0e36188838c8ab303cc71c8fa901f5155e3a286f08a9b027404c8dd48a9722dc57a4519813a1e3479580648a1f2bfc8608aa489fb042424284d089f303ec40644f78c8e3ccc00c44d389863592267c49701f50a762d38faf053912e656486cb15e5125e1209148874b08745f783a5167a15ec1a2447d8aba3f221c5c38b116911be76a9020812f025c1ce84a3099d113607a904c885b22f48488deb00311096078819c8837071464e4409950626e4558429b813a0e4466c8c1c831f063c14d43ed87da157c44a43ed82ee328c190855f038e0fb21e8c1770abe10cc1e8832119460fb624181c502ee0f8c2a684e705ca3a7403c43d180da44121e5d0b910e90f1e30a81790bc10f0e5888af721c2181c0098b04877b399453c91e915550c2610b8308877716fc2f48a5485130a2403c43b3950e15445444399976a08c21c3c25f030d0e1653687ed14c62914534889919c246521b2ca7b0d962b5a053caf31602296408487da800b001405340a5800a0292003c0071b150d760038e8a86a700140038622867f00140038656864f00140038f36861f001c341430d800a001c28742ff800a32fa168c00723010b2e003800522dd0b1e003800512510b1600288f88583001c002861c857300142ab42b7800e307a140c00705010736002800703990aae0028f00854300140038f3c8537001c4424297800a001c5e24295800a290a143c005100d09f60028007169509d60028007106d097e0038005106509560028007077508fe00280071059022e0028007011506ce003882a8357001c5b14187800e209a0b3c9670fae465435e8a568257281c77a8a72822f) (ReplayFast.packedGroup 6 0x51e090859715fe087486b8311025a2c147e98147100917063698aca8b332bfc2cbcacb025a1b4c5824331928a4462090c12d160a2a241c18a5306ee2a841c08a6f025a2c14198812d160a2b2c36c812116050cc61988b008aef2224581457585fa0afa223c12d160a0f1653786df159506e60dc89fa870f04b458283318d8e2b2a161c12d0f222c12140c6bb15fd096657f8013163d052e3c889410f3e315c2fe8386827b0c0c3cf879112822d745f08b35128630fc61a88f5065a17fc1ad8359027a29442fe82c30502044209ec7911296319c4a18c3f0606037479f813d04b2052a197c31f1eed0ba684886b084b7157c2a38f750f22250409b858d0b2604242cb4045873a011211ac6ef0dd642a42908c8281d70fb4882832102f20fa4436828f003101c603885bd154608d400985e9154101c60088071153617240088aab04b62a9407586d9155109de00886c7155509ce3998d5084b700443698aaa846b31ac55642198de61ef447480f50e5d043e3f38d7a81d71c0439987e90469004654d80eb154e00443658a6481d703ac554801114ca1b7454d40bb91c202ea075c01108d22ab401b8a9d00b32f5416c89611aae16c41e28b9a802309dc0878011154a1b3c54d4011806e2a7412d83a514fe004407582731546086402884cf187a2abc1d58cdf0f5617a4096832f05d20162197c7230d5e0f146b48ec884ef384c554427386ca00dc7568a9c84b72a9c7098aa90d862a6a10cc3ab184e2a7401b810f922a2ab2075c8d5021e3c5454e8037155a0d9455185e5025a03ac4048a7e821f2a7401b810e81d7004c5e38aaf009a2a6205dc4ef1da202ec50d848701d600620f7ca6f002629f20dcc7ab1ea61f9c3998446829717fc2fe8c3f17e615dc198832f0aea07bc1fb88470365017e29e853f0ffe463c7c9805f0372078c057821881f3250c12d82c1151101166d3821d066a22d46cf869b0a061e2c180919f20d61284244848701f2014446d827304ee178402286af04520bf404787230e86052c2e085eb0f722b9c54e8a4f0b322baa2e0caad14be2cbc56185c1166517ae3d985ed15422c145298ab70b83108c2ccc37d127514be17d912e84c30c0c13045198752368a287c1890ad113f61c4853f0a7a336465644b185fa45fa23fc4710eda11d222cc7ff05fa25b470b43c5878a1d9a0edc48d0de1060e0ed811b02ad00de01b87fd187611640c18bec88b311642b880370ffa00d45e38bb30b6a1cc45ea896113e621646a48b9a88b317b409642cf90ee1d5416744498462003405f43e79dfa0f8c1f3828b138508361ca842f041a0da41b3840117c60b9432982528843143c57840ad8fca02b21e4ca0b1f4d0db6291841883a709345b3915e83532a0c06e8a4c834300d44aa8035118e052c3c69105233d00de2fa8037075a2ef4587818316161b3c56641838ae217b4082ce6b025900de2b88051020a2a2c2f6812d006e41d401a83a11302255201bc5710bda04b45e38231002602fc0828a8b14aa00dc551818315de00942e28d2117de29c20c1c035019e2552082c0510ae22954566836d079202fc2f6812d178e08c41f881a110a622740828103154504161928571025a2f1c8cc823101ba0dd446581051d86108c72e888f04522f2460888e714e230140c181a903a60ed443243c986da1fec2b88d63015a17121b6c3c906d90f461eb87e5072a24ac0fd8c450a4e332a1b6cb0f064a29542588571017e17b41b6812d178e08c48cc81a1113a25942108aa307a20032210c375039e108c0828e0106a50f462cc85c521f90db61b68acc8793004c2b8842086db1b0c586436593620182167ccf51d5a2e6213dc17307c50696166827c80c3018458e8f711c262cac03087ee817333ac761406180c20b3c592406180c22be456b81a5155a0d9453d80b91d5a257c42b8ae9152a0b544878a5f060609ea05cc36514f6069455680b9025a018457c8b1306da2efc3c390f5152a0b544878a5f045213f21b6cad708920d960d28aad079202e47a9812d1666018457c8cf516263adc46a83a514be2a542688375021223cc3ed88a50e4621cc77c41a5879202e47a9812d00c22be45998395020606946c18c85048e0b7e391916b06d902e605c855f05be34d43d842eb9d5a219a16fc0b91d5a0f241678b2511aa297c02880612032157c57c8b33155a042416f83a50756337c54a852f15860ba668283ed0642350433042df955a0b7c1678b2501723ab446a8a5f1626157c0308af907922ccc53d837905d20e8429c8cf70462422c4a6830b213d0ba61e4806105aa39a482784a119a10b7e1678b2501723ab446a8a5f00c22be41e490191666040c7098bbf177a2ab454a82d506e204241148e231b5e3be4256889f0d5e3edc4b3872307a2422c3e342cf859e384c1b242cf99262caa05cc06115f22b5c5748035178e02e467a87fd12be215c53d879717b22a5416a8a5f06e22ab468d827b845204246c440b9806a2f1c1e48beb15d22ccc0308af9162602e454a91a104f6422c78f84ad1dbe253213dc0b9152a468430a886a81732b5c03080350f0e24dc59583c920322c4c5e3823117d641c45748b33001a3ce446385c502661ec41188ad700c22be41e48b3305d626dc556908b10f63c7c2e0896712d212b448287d70be617dc35a86af0cb20b7c1148723052a)) (q (ReplayFast.packedGroup 6 0x284c80841218152107c0428b01025a2c1458481fd0522080458386c1160604844a08be11b8e1c8c3758701050108060fe8085160204b458286bb15fe1c2481341fd810a2c0455b81fd09362bfa054c12d160a02a457f80850bd502a60548085160208040968b051fb61f62100c085004607f455b85311b660b940ca801f0f7a17cc0c290a883fb07f41538b0683fb04b4582814717fe0204544808503f32c0409687c9160902a605481e99b660b940e08195003d02a6054808516023de455b87230c0a008c06f893f0e662c243228d730aba259438d8b07010241e454440a98046031c10081f90a62021458080a90a3e1ba40f48c6b0de62adc0968b05160e023c0a388e901420fac544834104320e742538afe83d3037c0f440a98046031c10080df015207a65198644815314c455b8023018e07f4100828d003207141b78aa10616067c0fc860516fe2bb405486e913de31ac55b8085160204b45828b07011e051c3c8894301022a24324869d0a8e3a0457f40a9956e0c2c0428b0103d2037c57e812d160a267c3798c6b160e023c0a3879111d2028425b894107ea0fcc5448b5d026e19242a385f90619021601180850e8602a46da80c703fa0a34460910f16fe131a054c0850e86008c0548085003a2a843a180df025a2c1468e831b0f16157418f84ad064e2e8418e8ab70de60d9c58381470142117422b825b0eae2a221b3cc6b01090c9e0118e50863f1064042431b8e861e347918201207a23b2042c6a10046037c0968b051612021420f831b160e3d4c0a3879112822f846e387c30e46397c29682a3156e03dc5508fc5198d0c6e042841f025a2c1406f8afd1612008c18d879112822f845ae8137063e2a8419382a3156e0d9c22243278a8e3dd4296858d02c61f14256878111590c7e0118fa50a8e3dd4296858d0f8a12b43918cc686370dc418f8aa106360934658431f825a156c5824085961204b4582808515420c9c583831f0ab70df41bd837714a629bc5448413042218ba18fcb09010a2a841938b07025a0c7c55b8b0506ce1e444a08445825a2c1406f8afd17c22d7443d806915da3dd41148cfb11da1e321b3c12d160a2c243918bfb09750c7e18f829118190c9e0968b0501be2bf4350899f028e1e7c3c880f71286250455b8c3517c214c46d984db1be21c8c39883eb0c221f045818dd308521bdc37c85ce810b008c18d8d87049a03fc1b38371010a2c1c1938ab70a620a443304085825a2c1406f8fa50a8e3dd42968084864f0dc40968b050f22250c0408389151103de1858423028e04b458280df15fa267c75c8c310f22184c308894117c22d7459a8327058d02a606381c703fa443c7c1401d803a2adc22280f714a60e4c7cd86231456093405440f781be03dc75b801d156e0c64222867b02661e342ad80fa803b037c07b8b07025a2c140a3879112860074544831108763b9c223467b887636d2330cffb1f85143e287898c85330ee434c425584aa0a620e8c7e703a113860968b0506ee0e041c18aa114de1384529462387260c6474b45f3a2d2110a2d0c6db14dd13861238fde81bf037c21e422785c6071c293801881bf037c56542158ffe37f42d041b985fa321a07cc3031669037e06f812d160a1cc42f940df81f217dc58180df0b32116422340df844e2a2406f8b070bee2c0c0dc853f081a2adc0408943159603e40968b050dbe29bc3448b4d14a506e61f582150de617dc58180df160e06e40a3812d11d22c1210ac5f716061ffc3b840df842a17dc06f8b02842b17dc5818bcd0a7e1c64229407d851e0a2c03e801909c213ac10a42c3851e0a2c0968b05033e287c00c8aa109c213ac10a914a8243051c16140f9844e048407c443d8bee2c0a07cc227151204b45828623160e03e42fb8b030a7a1a041248ab681f303e421e86231ea62c243308b030cf60b0a07cc12d160a10f45848623160e3d4c20f8227151219444cf87ff16061b041618943128203e45f08b5d156e371c3e18c59085e1ca45508303036232cc1ab827506a62f5c2c488f503e61b6c11c467b825a2c14583841f044e2a24328899f128203e45f08b5d156e371c3e1842f0e5218145508303036232cc1a98e0903ca19b2330c6610ef1188e341843d161204b4582867b0fee107c20184550c4619b43028c548d0704b4582867b179a14fc2bb4681886225c233dc7f70f6910f6330841f044e2a2421d8435087e10f46bc8ab7003226c455087eb044e2a245838741113a0d5c114867b0ef204b45828b030d821ac4580467b825a2c1429e85768cc304b4582857705fa111a32fcaed1542294c8088de88ca71ffc29e853f00323e4c81f843d05ea4372113c5f716061ffc11388171611089e3298aa1025a2c141e285f7160604b458282fd0cbe089c58081490501194e0a3812d160a2fec2fb8b030ffe194c0dc86610e461f0425d841f156e0ff433d82fd073a11ca33dc5f7160604b45828a6f0d921cc458046678df606aa330c5f7160604b4582865f05fa0f1232fc5f716061ffc0968b050ef237647c98acb031a1b7c028805f14dd195e0f18bac8cab36cc3af465393622c1a2e0c5c115fd19060f285bd09aa33f47c9918300a517de0968889160917ce3638b008bd71aec5804147888e04b40908b050b2e2bfc0a38aa106fa294c565821d025a2c1436c87d31605) (ReplayFast.packedGroup 6 0xf6437886ef0aae089c39a851b019617a430185bb0ffa4182096c5bb0cd103362af911112621a0201dc03b191a0f4406640df9e5e07d2066c0cd1ffe0182066c0df072a07ec0668bbd00760c640b78947052208d2066c0df0632033470987fb0419033606f80cd000e04862f4860281bf00ec1ca81fb049a03ec69a40cd845a00ee5e3812d02423ffc030803701be0c641ca81fb0076083441a87fb01962fa201dcbc7025a04841ca8c450076457c18c878d091e31ec7e186ae80773ffc1ca8c45085e2f1c096812101be0c6400b83e90f1a2ef4066803b1dee06dc3878478825b1d2c69a41218ade374207bcdfb00f1037e7ff8061006e0342060c57d0a12160a042c231158100be05f8b30803b13d40174007870e2c0400e80f715120304583812d160a051c3c8894301022adc0cc81211606001c38085c0800f267c0d380df15fa04b40608b07160a051c1c38b01003a1e444a18c3501ee2a240408ab703323d4c2fd8b09000e374c1fb81ab07d63adc042812116061cc44a5890b12822d745f080310dd21bac03e82c31faa2a841818b3504fa0b1c2838c73083e2e3c0b981cb0392123407f8ed90d6d001e06f80c11d6e021407b8a89160e04b45828147070e2c0400e87911286020455b819902422c0c39889e31ea630d437986e9000e118c57f8e370431001e07b8a8901822c1c09680df160a051c1c38b01003a1e444a18081156e06640908afd034e17ec4cf8597000d069e0608b0701be17e457e412181822c1c06f8afd0bf20e1c58080df02422bf4584861301822c1c07b8a89025a2c140a38791128630d47a9832912822f845c985fb01022adc4cf81ab04fa3ba40de8aa08243030409680df160a051c3c88f5315fa2c244a5890b12822f8409081a718822b2a090c12d01be03045838b051ea6051c3c880f71512250c61a832915fa17ec4cf8121034b17e40d54199886a36d2090c0c1025a037c58281470f2225045f08afd16123d4c5c981a4803b04b40608b07028e0e1c58080f715122c140cc8b090f22250c0408ab718c22c0c2d08387160216640cc80f715120304583812d160a051c0908b090c861e444a18081156e250409b8b5d15da00740dd81c70c0a1d0c35786b1095a08a42ea858d0cbe2b742a383a91a8236dc34d840d1c3506662cc8121038e181406f80c1160e0e1c58080f715121eec3228199156e020402689651c56255c5504199887a16641c38b010242071c0e080f70e020b9412d87310dd241544c791330d3d048606f81210c960e1c5c38b0082430e1c5808121025a2c145bf874f1ade0f12090c0df22c6191c29183870d5e2c02060c387160203040908aed026a2c24146812d160a03dc54485990332071c270831b1c562a8475c8ab70376071c2018dff0642130c35a8f2104c60994238431b818216640cc8387160204845768135025a2c1407b80df10762adc20189d312c633542bb4199870e2c04060812115da04d406f8b870c9504d66ad8b7e824303041c38b0101be161c32287df11ca0e1c58080df0182161c32287df19b60e1c58080df0b0e191400e8aa1025a2c1407b8a8906ee1e444a08b5d06060d5c114843f0c8e148c46040c1851a0e1c580812d160a03dc54480df15fa0c5458480c115da04d40cc838114de26b473181211b06091c4d28b3f01fe15e2090c31b12ce1f5c1c38b01048e048407f8dc9167d0c6e1c38b01135a349c6b94199825a2c141c38b010f22250409a80c115da0c54584828d0e362c0c0cc81bd935a16820cccbe1026e0e1c58080f701be2bf473181991ae6058c1238723083e1adc68789a4826b2a8421e838716020c54584812d160a03dc5448377051a3ae409a8ab681830e1c580831516120a340968b05063606f45508eb901822ada0dec0df070e2c0407b8315063a20ec55b842f080606f2146c3871602037c30283151cbe0a3418dc387160203dc544812d160a0dc41bb838107062a845378a53048e047c4268fe70ad23f142d6428d81be0e1c5808605062a397c58480f706362a8418e883b051a2ada18ec38705922c0218dc12d160a03dc5448387160218143c8894116ba2f844a188af01be2bf418a8b090c22184c181831b156e398c026842300d23b0c59a825704fa09d41da8bd7007326d401c431b870e2c0406f8605062a030472f43158fbe3472164c24719f6336477389a501da049c7e18fd6851b037c57e8e610c0a100c0608aa1085e06f618c86548183100c1c38b01025a2c1407b8a890502030426284c302e503066d9856906ee16b407f879112822d7477c82290d6e03040de83e50dc63a6a0b9cdb306420f8c1f08173051e2e3a140cb6d0d01096e0428701095e128425183210be605b47a442198d321dd417e8220841f1ba471b877483f310a439640f781ee07e2100c08501f507ae1fe8313068e3d2c1a140f78bee2c0c39880f71a321fa47c48f99171d03de1008aa103d62c1c58486a11ea603dc55b831301be3adc04282c8840310f40fc912b088d07ae0f5843c83fb1fa410741eb882607aa090c41f025a2c141b789a518260c645378a890ada2ada054c569052242f2042c12118d604b458281470f2204b4582808516020a045838121015210d455b843b154225045ae8943028e04b458281210152107c0428b010e820c2c54486c906b20c5410b8a6f1466))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa41168316836b001c3f180bf0112069c01d823106ca020447589eb0019069e01d823106ca020444e87e3017e2b6c754822d0b762944008879908460dd41d58bc2832f001c006803b04622a2c5868aef1e7615440308025010223ac6544193806e04fe4088060801b00345638089806e056a006c00d159205740068ac9017e04fc0068ac9184e00ec1188a8301121fc4030808112ca22740068ac906e2162c3534089807608c45418089001a2b24619816587560132044c00d159215742d88147007608c41b2822d12b61bfc0088d1b15062934211837504f1003601d8231001a2b343f18365045a1ff437f839b0b7602fc0088799149a346c541842306e20204747400d9e7602240b2868b017e00340b9c0bf072a161c0a38f2f0f2e091c0288c9b05d6118464282df000d00360b2817301120e545de8587007608c4006824f150505ce01d82311e323aa41d390b682cb02240818e9915a201840448395007608c47098ad3159e30f445a80bf15061c9405cc08112ca3312044c607028e00ec118801101123c642c780bf00c2108c3e1896501020e9c54140898022022401d82310616181c3c78a69149a04241bc80b9000e15444be8d2111e600bc45287e5171a0d6c20f822f19b62b4205cc03b0462004c05c80d8811300ec118830b0c0e051c7098a4d15a6264c0848173000e004c79d80d900c2108c3e1893512ce259444f87d7186a22bc71985910aaa154c15b85fb10b6232417f823303e212641e6808902c905ce01d823112fa1f5c4b38c3d10f602fa0b3c08102b73cec0304147807608c43c787a90f4e001c009802e828b17a403041438026001a094c5a5083616a205dc4ef0abe120c05d40eb80763962066c9e71615032e065815d187a29b2065c15d0971031e040889c8187168c16a854d04a1030652a8aef0212121402040a7948a13445364041804a3434577403b807601045e380c106ca00dc05380c3010603443fe8c2310ee365a061c0c3008203041b2803715c60d9401b83ee818703041b2803700820342053c0c106ca00dc02080d101820d9401b804115c229ac01d8bc701862b8c05386d115c9029e39887f9225a1abc05386b0818703041b2803700822d42060cfff00822f1c75b40a785b23cc43784083851e00c45248ce280833cec05380c7008203ec172855f1b66056c1f581e90402151c04180c300c21e840128451017e032c0608de681971bcc41e84da818302fc01287a10e46136406585d2814f031c02080fb05ca157c6d98195003e06d40f485bb0ffa19aa020c2a30082389c1ef80a70dde122463680411c4e0f7c05386ef09120c4c06040cb91ee1efa053ce270626010405385830afa064c28440a79c4e0c4c24e84a1019601e415a80cd014e15fa066ce2700820f5406385bb0b7e251423b879308e1032e061804100e605a449f8f3b0e41010606180c70546389c18980410dc60f94065849d2251032e2c1857d03361422020c2a31c4e01040658583093a051403c40cb854601047138313014f23546994041818e030c1519111010600ec066819b01e2065c1f280eb0f6e0d2414786e7019612842bd8ead0252018401280070f421c8c00880bf0c8a072449f80410e8a1efc0538c5302ce2b3a065c0c701860a8c71380830b7215f429285bb099600643a180ca819b0a8c06684890b05033606182a31c4e1bbc1e980cd03da0cda066c0830076030c151857f22221bbc06680071c4e0f4c85d80110f6e06742c184a103aa018405f87a50e4624fc020874518a6051c3ed4129866e1a3c3ca4083818600ec2ae814301060a8c2ae85b10afa01d42508489090e04a485d85a90b4a3e140788fab0ace0474293864a81071574151855d0286020c03c8d770b62389c24e84e50626187485d8d33003204745d481bb1d8e014c87c4145864212248424083818e15742d8814307fe0a2c1f083e5064242145b0848d0105050e2ae85b10186031c5e986e31f2214e415183e502e601e415a85b10aba15f46bb8487197616a40a2814282e701cc49340c3818e14c407d81730642030c2d881a6819719140e440c3818605cc1ef83210626031c29880cd051e03ec01d8f3b07ae3ab432281a70b7e0d240db857b1a6601d40cb81c9003213ac37485b90982032c33289d6836f031c29880fb0b06031c29880fb01860a2c066817306420f4c75681a70b7e0f5c3228f3b00c2009401d83df0602001c1478011093a193c2448487168e01e470987fb033a09440ea86b7003214a43b7847306e2138c2a88317028e23cc452835b0bd23d7a0d3cf3b0afa355c3274173818e14c44a3416f98a633b457941478b7604241dd412d8aa247e42c840cd851e0a2c1f68f8f0032147c43683c707be3baa061c0c70a6203340968e2701860fa2096c0cd018e14c407d831306421bc4244857d0b7e34cc65d8df6819b031c29880fb0b0639ec60540c7819a0f6c4a380cd07b6389c1ee91110abe0acc03a84431e761a0406380330e8a032c5b240c7a222157421a855f1e763d4c05f80cd05660f6c34081910402151c71383dd02b62e8406384d90a2a04b472f85d311ba259426d40cd828e0a440668121a17a1a02066c0cd028e3bf4148800716f60184340840108ae103422a832316de2eb42808fcb0e8a19b4090414781f60a8c79d80610d0203340038e2709d6) (q (ReplayFast.packedGroup 6 0x3d4c00387a1007608f4047819912222da43de8083001a2ab45978b7f0d5e2be425685231332191c478816912962f943c88377152900ee0068037000e1e845978e8d006e023c7818f52806f004c101803700760c840bc829100821bc45fb84ed0d0101060068013040600dc0bb893f00821e7c3d94041806e004c101803b02f20c840bb8171008201b46f385d900b1010601b8013040605dc49f8e8d008101668bd895100f200646788e4680830034017879f165d00ee0098203006e173401d8041027600340098203006e00ec0b8879f165e44145d68e8c80832c743cf8258806f01040098203064200dc77e86150c7100de02c8013040610342738ba1006d016600982030642016427686e70d020fa202cc5df0026080c5c083c68083008c01b403b82ee05c42b584ef00da116c85d807909ba006201bc61500260fec1014035963a00963698ad680371b1c5414011801a335c57b400d8f1e006c0068c25005d00360068011006a3cec0308025000e006c01d83a7011201641cd81470462108c3e189670fae010479d8061004a01fa006c035001a006c1d3838e804b00d42af801b007600341d3878d0c9202ec8cf400d806a0094003855f001900960ad8025003600d41cd85e916190036012808915e6006c01a839b161a00ec1188013074e036452c800d074a29d466e806f002100360128037001a2e5c5904059806a006c1d08c27003600d41cd80a6804b00343658025006e1934361800c804b009401b8bba804b0094350801b006a0e9402c816f0113006c1d08c2700690166350801b006a0e9404480bf006e0e6c0068147007608c42a884b5000e180c3618c910022108c02c4089806e006c01a83a10026001c3f285511866314a012c0250d42006c01a83a1184e00dc01a801b14da0e946294025803600d41cd83a1001a00ec1188587096a02b405f8089083e108c008831106d203fc2c987d712ce3cec0308025006e006c01a839b017e00340a38d25161e1af401b801b006a003403086c31272025c53b40ad984a006a044c00d0b0e00dc00d80350736051c0448b0f1a4a029e012815a811300340a3881880df0de46944059821224d201bcbbf003500d600d8bbf003620440308037001a016441180350d9e2b8201acf3b00c200dc01a8adf0bd2041202cc01b0326006c09f80351bbe006c0d0803500360e847de403592be006e01d803506ca006c01b87e300b21ff40d34035806a01bc48a80ea806b01bc05f8059003600d401d823100c200dc542808112ca02240128ddf20de255c463829f00210226030801b01123b1c067408980b2006c0308037032e01be00d80131d6e00d418a80a700de30f43f2801300361d0c66d8f990792443c27b406f8fca3b1401a405980de006c5de8d57075a1714056805880df00d4167801b08d2018401b800d19ea29ac36b8ae080b3006c2348061006e1fec54280bf0f2e00ec0b282308083010452a401b8112006c01a80591e5e30f406f89151d5a02fc008806f00c1016601a80c102060162060c0c11e761e3c01d90e7005e1f8c5878013028a001a060c0c106e2120406080c3151629c41bf80eb1e322952061cf3b0185032e2058478818700ec3c780610cf204d2060c01b007608c43c780c10b76030c79d80610cf200bc00980070bd2033454540c38b76298c5388f3b0076018408a8448818300ec0608a6301861f8c22440c3807629c4065867903dd030679d80c1007608c43c7806113ce030c33c8a8b026b00bc08ac01300fd030e0448a87003600ec11887e3045a1bfc05f8011148e108c0848bc10a6a001a060c089003600ec1188a8d1e760184040844911d6004c3f18f19080a108458540a7826a0c52044c15d0b0200ec0538230803700d401d8231059e006c3f28089014f2dcc41d408980361f9405f87f100c200d446a82cf007608c4037801101122bbc0b990b6811300d416788d500361fc403087e5017e01bc00881b700ff17a4003406f804a00d401d823112ae259c4b2889f0fae02045438a471c76395200dc035059e2354614879706e22f64008803b1a3630ec16a8229003601bc03f800d006a0b3c46a8c290f2e0dc45ec80110076346c61d82d50452006c037800704621e3c0349041005e107c834828300c23efc04080c1022a23ac36e80a680ff00ec0b3823080df2a1c03f83b3148e226c66b401b806a2f6461d8c2905aa39a4250801b018500d601d82310112004c01a806f1c2641cc41d406f837606d403741bb81123ab401a406f81123cec030800d004a01bc54786c3152101be0098f3b00c202fc01a800d028e00ec118806f12ca42d40db8b97192106de2af803b0f6106d60448013017e00d401d88d5184e2dcc1ca8398832f00ec83740898112001c065cf3b02890226044878f032e161c0da8adf036e032c01741b78b6200ec11887bb11aa06dc1df8f39216d06de01d82310022108c2d8919915162954777837504ba03fc1ac816782ce22720dac5b5011216040da8bb315c906d63f187fd00761d4c0d3cc3b20dd065e0038197007608c43f887fd0ff61f940308a8b161a2bbc58780bf010225947bd41978112001c01d8231032e1f8c05f81a7150e2a1454783b310ae185c11685bb148e004479c84231a420e120d3c7e3017e0d940448007007608c404088eb034e154430b81b515c6) (ReplayFast.packedGroup 6 0x2b41ba80a7001a0ec43fb83c3882e14621d8c70101d6036409c80ad06ea029c00683b103d20ece5c38745027202b41ba80a7001a0ecc2de820d0bda0f1a1d9c745027202b41ba80a703ca357c33443b18c5a07a43a2803e85e707c40b8808484ef107c2118471081a0212116c651036e21241f583f10bea02141d680ba82730f0c5548139076106f689e8540827304e432883d1001a0f0c55482fd037a1c8c10741bd87a2088c0818139079a2ab400683b307862aa417e8a7f1d0a0dc40de83d3083e371c4b280810d8e2a645538681086642446af8774837b040c74281d903960f4411181390ca20f0c55483b3001a08b41ea801921220bcc0de81850a8108b61e881390ca20f34556800d07862aa417e8277154e1cec45e8775045a08942958e1884ef09dc11143d38ca2040c556803705fa29fc23883d7044a0f4c45e83d487af19443df8965223e020454c818508190f4e32881030c0a089430483d307ab1b1c55343d3851a260c00c811d0392169c2d6817702d616cc2618ff900f212946d043d187862aa438083b28273040c1e68aad001a0ecc1e18aa905fa29fc7428371154604e43ff82bf0372107c2068a99010225946e387230e02385a1e6c7bb001a0ecc1e18aa905fa040c53f8e8506e21d64389839b18320f34551813903ca085415f43cd8ca23b821e4c07902e20b6a1e3cce7092e0a7c0fa403f8b6e3c4435882410ad200fa1e2c6d904450f0e11186d902050efe14f82fe877b0b1c0fa43bb9f6203c441843b587fe10047d843b38446040c36982188763004c55743ad82e210921d5c2a903e908563ff8bcd082e100c5f3853f20c63f3c8198214813b026404e8974874f16dc33543a5856e1ba21d0c1d921210e6e3fa82fd1a461c645f38bcd0a310e060b88006864b0c941c0802687332cfc821869686d343fc1038368872f05e416d43958c2e444a1c7c24713490e1e3ff853d0a423afc89a41b98ffe06e21c2c68108e90dbe3ff81770596077416d828d03310d9e29e82c70cd90d960bb82cb07c61e2c16d4363820a11d21a4d13700310d1e3ff82fd03ba321c897432d86ea029a093c94d08be049c11e42dd864200642cd82dd06590d0631f8c75059e10b203fc2fd00fe3452179c73d048a0bcc35b877504021a5a19bc4a10d2d0cb60bc83e8864f0b3c15a801886470dfc053431f996a22ea18dc5af1d060a8a18bc31706350c76742868900190c6e0098a90862f2a0c36c80ac85d30ea423d819b02a502be05782e8861b003c28742ff858e0be615b81f480db1e0c03642d18f3e0b4213dc42f04f501067858040848718b412142eb80e6116a00fc5cd003d05f62e6817c85bf173427840078bc2001a16dc5dd000d05d60ba800682f305e400342d785f2001a16ac4e9000d05ae0b5800682e305c4003417782ee001a167c63b000d0b2e3158006858f189c00342c38c4a001a15bc4ed000d0ad631b80068567137c00342af89de001a154c4e7000d0a7e30a8006851b1594003428b8abe001a036c78500d903e61bb80f885071df4196427b87260aa213cc09d05ad09ce2fc82ca8377467c0dd40158ffe0052076c0ed144507460e884bc84e31e943ed4265886e366212eccd90c45096e1cf864084b31574267424f86321102121c55d170508f61c48cbc847713ec62f41e18b7a078211ac561224908ce2188e2c8463143408741978026065a117d099026908b670f80c2844f46cc0424223a2b6033a10cd087011108368ac80ba8407411c0174201890e4012013c027027507f68488c8483eb176c00341f18bbe001a0f7c5e3000d076e08f81890ad22634525800f04861e240f782db05c6076c07641ef823e0e5c1b541ed81d607a604786c3019d07563d387c2837b0bd43ba405980b2034a0ddc07922f2413483282228013255c0048964801b00341de41b7801a0f0a0dac00d055d069e0068ea28217003408541a1801a3782005c00d001506660069002832f00348a34193801a31920bdc00d08cd05ce006817a82df003431e4167801a48c20b2c00d23c905760068b4482b7003481540bd801a02f20a3c00d116505160068c9e827f00342e1413b801a29e209ac00d1621043e00689b2820b00341d84103801a2aaa075c00d1651037e006880081b3003459740cf801a2b52066c00d0b91030e0068af6818300342e340bf801a172a05dc00d15cd02b60068a92814f003452e408f801a2c8a044c00d1635020e0068b3880ff09c41d48050808f222c21b804680fb2a542f48a8a80df1b4c54d4059818a1e32009c00d00b201fc03e8b1b00de2c8c3398013000e07f457b8551103a0f0c3998863006e3c1c08588f511d60d8a03fc7dd047501f602c881d00de01f458686bb161501f60378059022a4422037c1fd0fd220743998d6b1f123e64323406d8cea19dc18640598e66043c03680590e661c0478586e900fa004c21a87e91c2e2f947ed91330e9101b613981fd0e661c0437480590026147c19589ef239d018600680131cb62cba02cc70120fd00ee190827a806f003401b80070f423d4c01d8743164a2cbc39986c1196d00ee00680371ea6001c3d08b2f011e00ec7838e8c80831bac03e86e8807700ec01b8f531ada023a01dc03700761ba428f89ef0d2d00ee0068037000e1e84597803b0e0208f465b8041190a1b6c53d4041806e))) (q (q (ReplayFast.packedGroup 6 0x1a6434b80b303660d7410284a3108610ac03c80e1045a1eb419941a58bf6241c4828c3517c219f43bf832908ca067e0d2827c832b2f8433e877f08ca0a520b5c745074902c637489e3055201e204ec98f0dd101f600780b080c3018401982bb001a01f404e85bd066e35fc07d80e70afd01f6030800d02720ddc01982bb02d601f4145809d066e35fc07385830a9e006c11184a3151e1b646ee8a9100f21a640ef82d705b61094195840d077224f204ec09d043105ae38d826880c309a4106800d02720ddc15d837105fa018415f8a8b1b960bf48d4406182720ddc0308a95179a003401982bb073613fc11186d30d2e0862030c20d02720ddc601820d02720ddc18b82bb063a1ffc0f28215152a17b41b386811ff204e41bb82230ffe00cc00686c70da6385c547821921221a5c307816b059641540f8403380c20864019809d8da6088a019c19f002600cc09a800d0576067c16880d9013a17d4106409d801a0aec0cf82d10066080c04e813501b202b41b8806105fa1bcc09c8705175a077c0788277032a21241f583f1010a17a40c041958c0a182429681f5177216120b4c42908560a5a04ec033026a003415d819f05a2036417e8139015a02743f482030bea02ec2d986f306e21c145d681df04ee17a4116409d806604d400682bb033e0b4406c82fd0de604e41b880130e0a2eb410181df0a32065413b83eb109217a43028169036d00ce0cf8bad05760dc400680610432067c05682f305fa0b4434482bf0ffe0bb404e81e501b2033c2008033010a0204467834d0cda14ac67486bd0092023c6df84d6869b196c3bc409d85fa0afc34481e5019e13543b5840d038e2074227809d0d7a023a179c00d057601840cf849302e60bcc3ff81e50b7a0bb426a8e8900f10bce0cf801300c20aec0b982f309260d321bac82903e90d362d98eee85e7080c00682bb00c2067c09c80ad026a033c10c849505a203640878037018606dc1798909120e24143eb8c3517c21dfc23185fb02c60b340d5834d04fa0d7e259859485e70aec0cf82f303be2eb2179c2bb033e003416880ad06e2033c06c8135040606dc179837501861bcc23f841f012a0d7a1bac6f306e213342f48659039611fc20f835f845a2eb2179c1b705e6080c1b8800d0576067c09c82fd05a2036437983eb08d62124382827685e7080c00682bb033e04e409a82d101b2033c01b86f305e60fac6e9895912a625743eb8be112160d7c06181b702c6107c1a68bb70b2a072c6b8435f857601840cf8173092616cc2c2832d81e22eb2179c00d0576067c17e851917590b4617e8be70fea0f0a15dc1391d0a0cb40564263818604d40db8bd10cb1067e0308192830305c477e819d053e038c0b2c2af000d01861688060813f21740ef840108fd01863808139015a0dd4053806103be1ef2030c709013e059406f80d9006e02b403086f306e206044b28c3501021ebc04283eb07090606384809f02ca037c09a80d9006e03ac1018139015a0c0c030800d06e237c40cf82f10032060423a82630846408c0424263826a1f0c30281b70c121ef414681b582d60b6a0c0c6f3083e1a043e187c118b202143048729047e09f41f889b91fd62dac3de88611102256429b81811126364c199419f826a00dc23d84790576107c34087c3083a18140db8609032a05a614682da82cb1c2406c809f006e03ac1018139015a0dd405380610de600341b881e502ca0064178819f12ca06d4238841f02d106d61b886f3015a1c2401b809f01b204e41ba80a703ca01840b28019001a0bc40cf896501d6080c8118085084605a20cfcc3501021ebc04283eb086211c20b4c7c10e461c946b7808e82cb04e40568375014e079438480d9013e00dc075820306060184379800d04ae067c0b2816907d6374c4ac8953113e2f8438587bd081a0654042842316d607547008efb18b2181413a81c917ae03fc4da835e82d31ef41b88139015a0dd405381e5001a018404f820301d61c2401b80d902ca11c404c816912ca06d42db800f1f5e02320dac0c3036a12ec4ff8365010905a609c80ad06ea029c0f28081010a05a41b2842507a106d6392808f0e461abc358904304c61a6a0b2c19f06061bcc20f8681038e021404083f113723fac5b58965109225643e08c591c023bec4498723047e09f404787bd10c2220401f81810a6e030c19986171b25027e04f87130369027e0308165001a0dc404f82fd0e2a1fa4850409f81b201840b28143027202b41ba80a7001a0dc417381e50fd611e417886350cda14042a1406182721c0404f8143062e0ddc1ba80a7036a036403086330fd630dc1e842ed85ee0aec8bf406182720c5c1bb806085cf17a409a41b585da105c0da409f85a2033c168870101d6027c328800d06e21ef438480d901be0f4c2f485f5056e02ec12c8381000e418c703409f813e0b463808269878a360204fc7bd026a04e40568375014e079438080eb0406026c379800d06e201d403983b105ce23f406c83cd018609a473785bd00160834067809f0766023a04fc10f013e0b4416382b705e509a613480cf00ca0f4e361808e879b003409a88fd01b200dc09c80ad06ea029c0f282030b6e18b41e3808f0e4a0f3420f8423010a10346d983bf0ad20eec1e8c5ed04190f363e089691a6219a4295875c878f131468b43b18272) (ReplayFast.packedGroup 6 0x44601b80dd001608c43c88943186a30fc2f684630bfe0c1c146878d060233bc342815f055617f40c3410d951a1b4c541406d82ce0eac03680d9011202b405d80a70186040c3ff8731054e04ec17e8e170ef22eb40b9853d03c602943058084814b10041b6406d82ce0eac00580a500da2b8457487911286020455980d10daa29aa036c167014a0eac005806d134e2c7409e8b1e80db01b40cb8e4a80db02941d58025006e002c3c88943186a118c2ff8941026e2d745f082310da605e456485fd12f6287c036402582ce0092052c3ab0016261c5468a97150a291c543835f14fe04243c8810d02222504052860516ba073c54087310ffe069432b8198827b295c5788aa50a92042409e43ab857602240fe83a7854e04ea0fec7ff05fa0e441d281fc857744ac095403782ce00da0afc0dd02bd0a9e36b80ce82cf1c6c15385d70176064c33f87ab11fa04d415d8166825b1e9430b812c874b077421c847886db1a0423b431582e244a215dc5e505750a9e153906901060a9c18a8d5b0fbe1d0c7cc836d00310e661cf81df01de0562153c2a715b20a9c766439789420b5a153c2a70ac6463418f42a78ac60a9c2eb8396854f26c41cc8b0f054e17945724399863e158c3848399074a182400585630e120a9c3d2879112822f843df87231d821ba21d2c9b1073502d62d980b487371b6456643999b2a3214164874507310da666c8368854f0a9c2b14397857648321c2ccd91d2d02d605a8af486170a3419382f880731e9c77d80691d860c2c211803885f30be416d817700310aee20183851ede0aec14f438588061edc7b78381055e0adc37283210d023032094d0830f1a130c0944377a29e009a02dc05b05ce01a21afca850a922a1a052c7a5150a2a1c30b80a4869f3ae463186051ce207d214ec2430b5e157414e426d8a9218340b1810d0f8a17543c085131be609b412a42318462261a1a6cc2b13350cae7438a8c863b05dc16582da85db2b945488ba314b50ba614682c30b490b9e0f9823885bf0b2c00c42d185ae0b6a086c621021a044215dc1711df90a5614f83968433147416f421596161b4c56642038b4a130c84141c18552001c019c03302ee24fa0dfc9330aad069e16a83bc832303340d3857f09162e120bcc06f1549051630f835e827307942de84d4822f093408b41218a7a30845d081910a3e19b2059c02318422e8403a82de81573e5c0608670812f0874705809680f7018c1a180fb0156467a030c00703ea07046a5404f80822d5a018c3fd02d600c4340801902ee33fa019c17105e630840bc400d8e4603ac39281a5011d002e0198061009e002c0db81210286080c06180b30272033c006872300f61cc401b808f0f7e12d44b387d712420a542ca4033801a002c090814300c2033c3c1877d009e06dc10180c301661c8c3df89670fae32a4173400d816600cc006800b05fa083a005c0b3001a00cc724806101660dc400682bb0aea079409081430d12085406c80ad04321034042808112ca418c01b841f0ffe00cc101872305c61f1c00c8605037e19ac61b81f10016415416881450d2e0222168c72300c202cc1b8800d057615d40f2812102861a2410a80d9015a086420680850102247c01b80cf009e030c09c830305a20b9e398808e85a312d42ce8295869e1aaa10cc7ff1ff20d9c340412180c202cc090807b01b104860308219010a0b9c0598033057600341b885750d120f3c090421980c2013c0618139015a02cc009820301fb185c004404f8166004c00680b300c200cc15d8371052a023c168804f0432023635e80ce809f16dc34487ff03ca0a5417e8e17009e3aac00a893f1b9e003c04685ab05d203f426442d180c2003415d80330166080c056813905da0b42179c2af0dd10b4617e82d10ee90bb603d813501b21c8c49f87350496076408e80850d020bb40e485e902ed0bb609a80d90bd20b3a168c07b01b20bf40568e3705a201d429d82ed010a092c3918c0885db0bf43408c09127e1d943e642d19c6e36f43b286e8852b0bf414a82bf92c244f428b8d3c852b07943ff8e49212218c41d3426f8cde1742125c0811c69038614683aa8167018405980e1136204d211dc16b05523d1c00381f50382092a070c0b300c203842f380ba81c3179407080b3006600342b886511d3605ac2a287b7179a105415485051e8e08ec7f684a8841b0adc34041ed819e1b0c07540b380c202cc07080d9028617a4488813481c301840f640b380c203ac01982bb001a080c059820d0e461c9404781930dd21a5c0709054841b02cc101806101b200dc06780eb00660aec09c800d06e21b0c0c9808f01c208342f6826f052a1f02137c00d057600cc03080d9015a0dc44b2808104dd0a5606c85ed084609be116808481c316f412c80e08427084c120826e84d3084c120832e845b07940998681045a0ffc8ea422d83ca088c154840d030201e2111d0bb1bce006414f82cb03e904ce15b8de7077d02ce0198061015a03641018135001a04e415d8037016604ca0d2c0311e161ba415b82af05521a0400c8195881a00ea099c0c302660362027c3371afe039c0274133826a064c2f4828d0bea02ec2d980e1866e15fc6bf80e6816703ac06785330606043c09985870c1a17ec0c981a50bd219642fc85f50396065405d8953111e0cdc1948ddd1afe)) (q (ReplayFast.packedGroup 6 0x2af43648a6682db1c040b6833706410296052801b80362a3a052c0a5031d0afe39181e18e02083a0c7c30d0d8e058a052c00f013e0294250832102db1c043c68d7f01f50296257800e813f092455e86c7156101fe18c842f0722027c6bf833701f6457c07380d30d2e05b4251860e801f004c0f0818f005e0afc0c78089074e02940c7912b02060afc3ff807f001e030a0f0c18f00ad03de4f180f68263079409c840d00f207840988424814b02940424359885e079409c8393076d01fe0c780ad057e0d6400a400f831e03640568081113a005415f85af0aba44ac0818ec300d203fc11485a700fe003c6958c9507810d6618182fd01b20204211889d06ae0d645c6822901fe029c03f85bd027245fc7498fa282df0a2c18e82ff02de0062052c7310ffe0bf470b8779014a2eb215fc193002602360c9818f011a06dc09a80d9002a081402bc0570111081610282a7832a0212102c02f015a0364004883b2256040a0cac5e9000d0236046819282df0a3c67182af054505962f4830a811b063c00a8089011a023c01782bf02de0214398896102ca22f41538f110d0202cc09d82fd1c8244f40ca8fb882df063c056808901b2020444e89b912b2224c5d789cb040a04ec895810302de01a215fc089054e0afc09d426581b202044b281d50012107c8cd8102840f0c6480d8265040d0afe17e82be806f00dc23240f9806e03e21efc03717e10f7601b8b3486a700dc50f41af806e0d4a0bfc037035d059e0b3817e859b00dc16643db806e24d21ecc16722390c3e01b830e87af059c85043d5806e25ea1e9c037096d0f4601b84da879f059c80c43cd82ce44321e2c16721c90f0e01b8b928123059c04843bf806e310a0d8c03703610ca601b8328877b00dc60a43b9806e24321d9c0371b19017601b805c876300dc3df43ab806e1f021c0c0370f85037e0b380de86db059c55640d982ce03621afc16714bd0cc60b38ae8862b059c595430d82ce2c92183c16716250be60b38b328577059c57c42b582ce107212fc0370f5d09560b38a7a82cb15740b280330d020ad412f420d8dfa199a0e0c1c105f20abc154828f04a9070614581f4800f0a2c0198165041a001a0b2c1c1006610341f181650641070638281c0852f18140f7428180660f8c7cf8681064e097e15b81ee84ab0c844ed4215855625020c7c0251f5905ee3ff84b1027210320b9c7ff127e1dc43b9853d02e505be114807e804b0094009819282d31ce43f48e1682c7059c56b402582de0092086cab5135a2a7a050c75b1c820c8400780190b4e048c1488ffa80df185c6864025804a4502036c16b1de100960b382bb021a04ac0128b1d16320bf4036806f057e02841838aba80df059c01b8b1900da2c2c8958aa5163a269c3508af11c1a1e4418a8941129623a45f08b5d026e1dfc48585fb07ee058c07c82550bf205a4288860080db0054145830102ce00dc00a8b1d05021ffc328912b11f62a9417e89a70ae22bc43c888e9014225041f583f715762d748bf8a5716a6063c084841f09e60d6c1b28477045226140f18b3b00fd009609582bb021a00940c9830d05fa01b415f8791128630d43698307081101b601b912b061a005414587910462250c4a0894b186a02045f08b5d026e242c23183150f5e0fe410a85f9030e01bc6f880f9052e097c3088c590f7e107c2888601156a01b43828bad070205c40bd4215861a085218ac2fd0de644f40b585411a790c360c98025002a0a2c895828106021b4c5648a9b0f2200dc18187ff05fa250c4a08c3516ba1ebc20483eb096229345c6841f08ee0d940f18bad13090c1e036830b0e0a2eb4218828f06290aee0b3812b05762c6458f8b1d060e17a45854307802a0c1c5788f7506010c1e0b380370ffe2c74140912b154a185c3c888e912820fac09b84b11a1a295a15dc12b0576065c59642bb85761e42180c5af0eb61cc44b08e411a763ee400781230b4d0aee012810d02560aec2f48214857f1bcc15f42bb806e250c61a846312822d745f086d3032600dc2f8912b05fa1ffc14087af0bde0fac4c98409153606ac07c8a1f04fa141c30d86810f7e11dc39181e3175a3922155c037026e2f842a8861713fe315c0d782cd04a90a0637987311c9109de01d8018836b0b2c0da41a58a2209520bdc6e52251029629e81e3014905e6147830a82e70bd400c40dd806e2d0200ac19302ce005406e8135017617d406c413d86623f5206ec13d02ce00548e18015004a17d410a406d8e620692024c7ff03ca31a47f9830d00a500560248089002a015e046808e806705c45d6803280933eb400ac01301ba00bc044806d019e05cc0bc800b020605ec09d8167015a0c0c39880d90ffe079417e83a90d1212c4896801504ee1de434080570a5602140248081113a233c1ab84d7045212b4359417b819e1b5c044417982f2033a06ec035021a0374398806d006e1ffc09584b11c2e0fac46c403582ce00d2088c2c3051a169a06ec00b03fa0c92036c01302ce01b408880d9011202b405d80a701ba1cc4067828100161b5c09d87ff1a76385c78885690de60a8c0bd4281819e02240bcd12b02bf1b5c09d4111822204f65b88ae08223059c08682bb00da1cc40888b1d14ae23ec5d183f115760a042f6853105860a340fa82af05290446036810d0576009408886d31499) (ReplayFast.packedGroup 6 0x6c003801d0d92009a020c01b000e0e0c192801d14b2001c192800b06e206d40038383064a010400ec7ff05fa001c043800a8037003c003801b01b202b40178135018606dc02380a706fe04ec00e810505fa0364024808102da0212024c0c3026a00bc06c8965057d0076056808f002a022435e80890ae2043c06c82a70ce60c1404083f107a625941c0805d054209cc4628959003a246c44983b90aaa0a1c10486930666036c1064047808e006c047800700160b4409a80d900920412023c0570037006c0038383008e001c1b8800b064a3eb40078049027e01fc38082fd085e083c49f811b03b23f7c0ab82670d3101fe7d6800700160c9490f804980fe0bf438084af066e1a646bf84a322be039c10d80fb0c1e222c14980ed127e197405b400f801e0294056800700160dc402480a706fe04ec0da8056814b003c003800b06e201241bb80a5151e06d435d8a8c814b001c1b8800f001601241c18047814a2962020c6bb14ad003e007802f026a02a40208047000e002c05680a706fe04ec09a80d901c6089c09281058bea02ea020c00f015a001c0058041009b04d4023c5e901b101060178901008e0214020804c8153003c02b4047823e24040238084801f006c003800f070602a452c40e3885e0b5205bc701127e1dd2054c007070602963638a4c801f006c003800b1202047c0078325008208bc2f4818e808306242b4811f064e0dd42d6400f8016222c02383251501001e0098007001e01041b982f88083003c05280410d42001c3a980a903e102be2f680ba81531e4410a82210575027e0fe87ff03ca0e4c7f9809f013610e408d83a508ea3f4417d819b04ba0ad204fd09100321ac4357853d049a13043b8915f10ba038c7e84091a25602a2007c041001e061405280910ffe02bc0ee809f016e04141a38433081a0d8a098ca99049229fa082c00f012206e402040b783fa02a204fc09f037102960488041001e02940fb83470151029605287ff117a006422f859b188e260c1008ee4814b1ffc45e81850aba07e48488019085a25d435882f513060b4c05b810507ad027e0bd820700a604c2020c0910082023c04f800f019e02941a3817e808305dc04f8007012205e40c780af0f22250409b8041046a08844f585ed158d08862f68ada8083003c1a3879112822f840298131068e07743ff870104420104655413183ba1ffc1ac81390a5e04c211ac5ed15c5081e3ff85bd06b205ec0f2813900a6103409891370e2e0bec137801882f3001c04880af03f2063c2f68da4808310cc0ee87ff0a7e1da4206804108ea452c082409f813e021406c80ad010223ac047802f015e001c04880cf02f207c40fcc63103ba1ffc2d7866a83e302ec0f0c5ed01b105e64f580c2813f006c04f818e82ef05e459340af812202940074007801e001c04880af03f1052e1228f54815f052c057836f0ffe42440f081e3040d02be05781e503c205dc165815d03e21da467341e18ffe42440f0820790ba1dc43b9853f194d07863ff840106ce0d220a5c7ff015e061414581e1029634d4206831d0d02424400c845905ea041423940af851a22f41038341063a02bc16e4207917a0a344c1831d003107e6048800703ef06e400741e185161ffc0f28c37016e08d4501836705961a6426381f7056106be3c8894117c22d741a980f9035d06e606b87011d560a62003c0070122003c058c701006604cc34080b105ca24fc14f831c836b1ffc17e83a5014906c60408965113a0c14211824b036237cc0d74007800e003c38091c7095d04f6364827e800f02440078007011e033c09e817f8d9604ea003c007031d05e63638ad8800f001c00d414b851614f41638ebf03ea21741598386800f001c04f413d83720a2c05281b50c1d029638081728123029400780910153035c4b18354814b0bf4048800f0e620782048c0a5015202441d38091027a0c343648254827b029404885f515c61b245354091814a0244054c0bb026a17d406c4091814a02441ec8b1481230294007826501a202a43c8894312822fcc5f0834d01222c34545830715de41d42f6814b15461c0409e414b8f22250409b8be102fe250c61a85ff187e07e41ea8283029504f6217813c81230294054826501a205e43c8894317e60d344a0813716ba2f843a985f5061a0aec1e7809106da09b41668351061d05e6052826501a21e44007842f12822f8438085e5027b02c4019872322960b941d882a9053e0a5a054c265014a03440bc830715162c3400787010f2225045f08b5d01522a8c0fc83530bda161c0d7841f01621cdc18540b180660b9437586e901620bcc14782b7080209da054c701085e081c09e919b015213742064179801e05e43c842d5851a081c09e919b081a0b5425f849f092105e64a08be10e021794146803302f2181416d417987621c8c0bc86ea827b10bc480813c876f00cc0f782af056e0c841f34265814a487c00740a5814a003c05682650723023c168c13b0d96033a110c701076208841c04265805e05b417e813501b20214040896504ca030c15fc2bf1989099604281258aba1c042578d7f066e128c132860f0c0a182416840a5814a0494052883b07220e9e58686c914e10e460078791072225045f080070c121c0460b83b104430f4420f872313c601041108e0518de0c8420083e28723)))) (q (q (ReplayFast.packedGroup 6 0x40c007824b010a17a4054400f81b21c8c78886b1054608a404280c700d10016000808f000e07b2000c00500022444007400580ca0074002800b001e0c94314802c803f16f40f2839304f607ec1da824d01f50016002809e802b0e4c622825d03f609348af829f034d001600a8007003e00944c38a91152e2a1c523879112822f8409b83df000a3d7430b82c1020e01bc166833e800b001c5488a87148e1e444a08be107be04dc5ae8987001e095c00086a1002e29fc01b83b30212073c0458275150221e4541820b000a2e341ad841f045208e41568dc503e6342c1df860503822a12012c00701d2007c0078015000e00940138791128204dc01486d9153629340378ac880532bd452d806f1551009e1a58247190a360c4d2872301fe0924138810c804b003c0008025002e009c0b78028804f092445c4017848e360c59f8979134a0ab473880171dee0b2c0f74025801e000400389af15ea296c3c882491286250455f8c35187e2f845ae8137135a2aa4181810906a6226407c8ded004e3be41148dc50762187c13e81ab0bfa05bc572401f800e2d2400380e9001e0054314801f007e012405b800f004a000403ec25904d2280a024c6d915362b2407e8ab0807f007c00780250002092402488b880773f7c6ce401f801e1a840038af50f2225041558007001e00941248abf0092000200ac0070002003c00f83710016005419283770162186200ac00f00020ebc0ed8247002a16bc121855d18ee336400c90d91e120bc42618f6b17ea3db414d866308e5007e00f8a0f0076007c0528711000e0c7c0078001007e1b642f68ac70b5e090c2ae809101422ac201fc5ed153a16bc121855d014204c201dc01f141e003c000803b016a029400f8711000e0c7c014c791128630d4194894b18ce25045f08c3f0462000432882570db22a6c5268ac703520c0c6f6807f0bfa219401480dd028100ee00f8a0f0076007c0528711000e003c000807d063e0ce401f88b9016f17b4068403f849600243918605007d01f600085b7001e009400382430aba0eec03e831f05de0ea41228d8e807700042db800f004a001c14682e90222130c26291b900fa0c7c1d482f10425007e052800f000e00045488aa9165a00ec00f85ed15ca16bc2ae809102522afa00fc007014a2aa4596803b001e009400080b7240625dc2db81e5048615741dd83b500a61a0403e8073050a02641f2801f02fa03240a840b7800216dc0038aa900762a44007802507520f1c4bb85b703ca15741dd809100fa08cc55f403b800e2a44181800f0b0e0004328828d03622b4c55f80b7016a0bb40d783eb083e1b7c53b803b063a367201dc6af1a7635bc788803b1f7102de161828d0b6e080a05ac2c3000e0a7441840b1875e35f2052c00f004a0ebc04f400180020196003801a805717a47824001800200ac08a839a8057001c38681428003000400ec007169100060008007005a0074015402d8706001c4618a5a803b0004005800f064a091c01682ad1b062cfc0328fdf1ce2191c2f481f48003001c5a4802d000e1e444a58c67128204dc5ae8be1128630fc61a800f0316007400080b1014a2c3c5518a5515de0c0c774835307be01bc6f6823f04fa21a403f80dd15be267414580d5019a15fa052c0070f22252c633800112822d745f08943186a062c35080b506520f0c46180a51296242c4a08be1044a2a6c16681cc816b001c3c88941026e2d745f08aa914b6152c57a830307ba0d4c72a81a5076102c60078007031600b43c88943010202c418f401d813e001c00e802b87362c3a00ec02d000e1e444a18c3f001e062c04080b1005625045ae8be1186a00740528338803b001c3c885e91286003c0128081003a2afc05a828b04d22642058c34b135a32140868ab90e463832054c28d015102967748353014900b6016809f800e0c7a016c00f005a0b24005402d800e2d24003818b0f22003c01283af1286250461a8c3f17c22d74015802d013e3ba41a9839b014b0ca42fd80a481531e3419082af09a502961e1819e813f003c1d7833881230c0c0408423077900b600789430102001c5878abf1c820592015c02b005a2e7c4c5408787fe36cc14a407f865217f42ff81aa80bb0c7417f801880930ea40f2822d0f7a10040c040478c42109c0ea402787ee097c15283ca803b001c1e6401b862a1b640b1400f9b2a001e00d800f000e002c0fe8027003a01068a7832301590076003800b001e006c0fe87ff06e2027c0f280151fe616f40298183003214f4338401b8026006c00780070122002a00dc01b005e001c007800b2256009c056837f026a03641a58015028e081200dc00f000e002c8958325062e001c007800b22560c941bb837110762a0412e81fb1f361cec0e9400f8026001c005837100360104056800f014e0dfc09d81b50082015a007c00f0082030c00383710016006c023801d00a6012404780cf005e02ec2a484b5000e002c1b8801d0ffe07947f98027015a1c0402e88eb12ca27042c983950c0a03fc0588fd1010a246405e83ab0e461ba415b801919b2072202ec0d9010217b4058808480931ffc0f28ff30b7a04e40c18159003203c429e866f10ba44d2023c01b03ca0074003800b06e200542de80530306056419681728083006c003800b06e2011c1bb81b500820caa023c041151e) (q (ReplayFast.packedGroup 6 0x26409f800105fa075c5d680ef03be09ac0a98e411835026602c801080db212c000402b802201b4015812a80ff09541bd836c8057000400882fd005601fc3ff805100be33e203fc01b012200ac03f801106e2025c028814b00b202fc04088bd003202642b48891024502662b481a10bda0c9a03fc36d06fa0d7a015c01100360dc403f80050002026473e802a8133047408c8fb68057006c1b8809700560c1c19885e50091025e00082411a3d00ae45e8b5b0ad2025c26185ad00560b3a04bc00101ca034c015817480bb2eb402e4091802201b4008812b00020c447e9408f811a026c216408d80020c441b4408b927e2eb43bb40658002096c17a808b00ca47ac0ae408b858e0b7a043c0011f26463c8c1906305c636ea040ca9d06fa293a03fc0010b6e07942ba84d51f2501f6538837b154501ee000828d1f9101d6551837d14a901be000839d1b3d01160228000809b000443e8027007230e48d0821703fe217438a844c8037013400d801500da00d4026c07500de013400a831f00ef00043de8411029a011203ac00100de013419a831e80df013403680148073000401387e910fa00e403740738002009c2b48fef024d00de0008389006e10e423a403780021a5c7c98c97093e114c39d80372121005e00083890622009c0298017070a22f409f406f84a2026413c8653188d007e00081851f2600fc03c80f500c603ec688801f0b0601ec2bf84a1073e467c16b80cd01a622f42cf812680db00fc06b885917a901a6000800302d1019600087ff073e06340f282f505f60d9c23a801903860b2c0a7815d01de4592030c001051603cc70e901d0b062ee4030404d8326000402680690e0a2eb47c98065025600048d2802a80d300540eb812a80cb005402c812a80bb00041c483111cae1cc43ff825b09fa045c8478161138e0a4c03c809309ca1bb202dc00100b6157439885af048620c42be8bb90dda0b6435b8fd71342024c27f88971f05016e2ae82fd060222f40de8d3c809b064c0958001009a0054011839d22560bf40cb913d1f26075c5d6870700b601446078d6110b22e6c15781ba80b700043c8894116ba2f8417e801507460634108911f078a0a7c1a7402380021cc4145805900821c145d687071f2603d470e819105fe160c3ff8b3703c6302c01182931386446a020c00100821bac1798f0d233e413407a828901250166000873100060272026c01502560126000828d0e62260c69d89611e223ee48cf812302ea0162023c001051a1cc43248f1109f1010e000829f04223302020c28b00ee08ea01fcfe3000100ee3ff81dd0596066201cc73910c500de021823c805b00041cf8cf7001303ec004402980d6316c00080f306c2271a013c50b00010086000807500e6078c055401f803a000414581e3082203d40ce858300c60e5a00ec00110ba087a00bc001071233dc1cc885d08de1a5c24f8154802b3654008c0011f5a0524007c13d15a21b7c53a400b80020e7410e834501ea1ef404b400999ba0002003c001073e16cc2ac400588fa000600e80051222001400e80090016000401780110186001c020813b190a360c00b8723071e03fc1384007805a00040038005003a0024005862902b6007c00a800f01750076000801d026a045406c401d805a00240058005000204d4003837101d602b401780df0022030c00e813b02b601042178319188a097487f80ff0196072c0ef80cf0a66098c2a887bd02d5004600080050012002c01080410021008600280070012002c0008d131202056a004c009000a2444010402588763b9a010c009028600040264011859204ea007c00103c1002600080090049003600780ce80130024010802d000a0034000802f135a040c01380c30aa2185c01489ff12ce1f5c00880a703c201f405d402984ae1a8400380eb015a03643948727005201f405740298186185c2a88303014e04240088bc1025a23cc21588a501163be443c82e6804f00040028009004200b400680d904d215a418d80ae801300840168005000e000401780ad01b2056c042808112ca009c061861713fe00243918c850205009e06c8081113a0ebc081824b046e01a2010c02d000a0034013816f00521034010813300da1a041b24021805210343de81e302e206740c08020804f000401380c3000a1a840068007005e03ac05680d902b6021412b8305010222744b280471c020f7c045823f10f2218401b810300123b0c02d80390b120ee44584037990a360c123803b002d009e0168005001a19440038001005e02b406c8587004e056c04283af0362040a016c007032500a638582a90266088a010cefd199e00840628f9f00b9009e161802705d60abc15b8681010d009e14682c301c20f22012c13b0002001c07586dd019d0036000813501b20414000800701d6033c006800f8dba04ea006c001026a001c075808d000a033c299802f015a043c06c800f018606dc00e810306060034662896712ca25ac44f87d7186a242c2fd83290cb217e40d1835d0212051413081cc801b00040568007011a001400781b701b200bc09a80c3003a040c004808504b21c8c1348db7081a009406680d90bd215fc741800d1eb61ef2012c001015a001c06c802f0012021406c85e9001a1ef40ef83ac803b03644d68c85010a1c8c05c400f84b204d401780d9075e) (ReplayFast.packedGroup 5 0xae005804b146600444a38291049a045c0df832f0056093a027c075011d00c64f1804f1e161a04065806b01ed00060188000809f013c000405f80be0002065c1eb000103268ba8000818f367c00040c589fa0002060c25b000102fe0d6800080c7018c00040bd8292000205cc18d000102de1c68000816b0cf4000409381260002058cc4d000102be8cf8000815b37e400040aba3420002054c79d0001000e0018000814b0cd400040a1a216000204fc9c70001027682f80008137408400040919f260002041cf970001019e033800080ff101c000407d9cae000203ccda7000101de59e800080eb0e24000407188220002035c0f5000101a6079800080ab2d5c000404d86220002025c313000101161fe8000805b103c000402b86760002014c21d000100961ce800080370e7c00040118002006c00583fd062600446ae831e80370004008839f00163d0c18983fd06860c24072849f0e2a1a5a008c1930256002c7d6800105fa0c4c15e913d1f2d003e000828d07fa0c4c140400b8002004400d83710016003c729806b00d200943f5891119ee094c170844a804b01a4008800b0036003c7298371063e000403587e903ce0094033803904a5009600083111cae0614237401784aa1b7c0b1400f8016005c0088069063e0134007401780160c7c000800b0022012c0348025002e003a012c00100d2002c008801b06e21564016802b00e20dec36c801314ed006601480008017002c022801b0016006482b80110d9a004c236400b801600440128069000208746ca8b3d0d3201545d281670a061d347c9807908be0bdc21f8b5480d300940c9400b8016004403a8069032501d604180258026004200cc0010716004400c8001062200940e88082803300040088311004a36540008311206a31ec00c843b0fd21cfc3e8402b94d20dec54d4011802200ac18f403d832601d4000402b80020044015803d00eb01dc19a403d8022064a015cd9500230004048801100360dc401580751ca600f412d81e500fa00fc67b807f0e76424404d853f0e2a1a5c0ae849f038a03947e8409b8002079465680791b9e03bc7e8407f8ffe01fc29f87150ee101fe0008cf7195a3e9c358407d80ea04aa01ec00100ea024400d8e5300a601fc0088371005601f404d813f073204ac01f8cf710ba01e434b8c97093e039401e81590742114a04dc12b0bd2007a03ac00100560244008801b06e20bf403a87ff0102014402f87790ef64244043800303ba030426a408180021ffc17e825b0d1215d47c9853f1bb242440e3815c80eb0044013801b012200d404d807500b217d4040409b812200ac008801b06e2))) (q (q (ReplayFast.packedGroup 4 0x21a004c00b002e04ec09a8085005e001405380890012040c08583790022006469480c28023003c0088379084618244ab896712ca227c61a8357198617e48c585fb045604040c381b305720b147104019808e0052004c017000a005403a8019022e002200cc01500ea013403e808d0aba1cec2628cc7013e024c5d6861d09d612743768f0d01350016009800b001e030409a85e90016003c00b800502060284042802f0846030400c807b036e21241f580608033005437987310081005e02c8014800b002c0608135003601a400a804d016e02c4895809f18f600b46838019000a3f64064836b005e030c256841f01fe0f6a00ac00b002a02f41c840158016015a008c00b021d003e06c800b801e002c0088079002d004601a800f801e0c7c0058011002a000400880670022003c00a831f00de00ac00a40118256003e005804b001e01dc3c6848b001600a400a80a500ee140c04e804b018e09a405a400f8326009c04c800b01a217b400880250086002c00a8051181e025c4d680450096003c01981d7076e01540548bad09561b940978573092201b200ec06b003901be000800a80cf002c022801100ea01fc05f806701463112000c04b00de035c380873105b212bc00086e90d6e36dc5a382188063278c01880cb00d62eb2059c1210165) (ReplayFast.packedGroup 3 0x1c4048853f02ba0b2c04540078016003c00180bb0bea04d2002c00b019e02240af80490029000e0058015000600740c2809100c600e401780bf020600fc013813b003e001405380070186044c0008084800f0054001801d030a024403188bd00e5001600581030106028400380af244e021406184ad08460252001c013000a000c00a87ff00121cc405980308013001400a816f00050016005800f026a0654001c00b000604ec042802f000a029c00a80110206002406181130045002600880090aba16bc0568015175a016a008c003001200540268075011e01f402e40038012005417e912b00061ffc724877b0a7e)) (q (ReplayFast.packedGroup 2 0x2c0f440038002002c07540018002002400387ff002a0014001804d018a02ac010885d130a077401b4009802a013c000c007000a005400081b8800b003c0058003017617b40058089000e001400480cf00a2057c3ff8003002a0bf402f877900764242004c005000e1ffc00180150036020402980650172) (ReplayFast.packedGroup 0 0x300160034000803d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470377 : (runProg 6 (evenMask 217) (s2470377,get4 s2470377 0) p2470377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h46 h52 h58 h59 h64 h96 h100 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470377 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3311,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3977,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1510 96),(R u46 Z2351 46)⟩,⟨⟨(R u7 Z292 7),Z3519,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),(R u52 Z2542 52)⟩,⟨⟨Z477,Z3756,Z477,Z477⟩,⟨Z1216,Z4134,Z1216,Z1216⟩,(R u70 Z1947 70),(R u117 Z2780 117)⟩,⟨⟨Z633,Z3904,Z633,Z633⟩,Z1390,(R Z2167 u122 122),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3995,Z892,Z892⟩,Z1545,Z2401⟩,⟨⟨Z315,Z3577,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,Z2594⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,⟨(R u121 Z1261 121),Z4154,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2000 71),Z2805⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1414 96),Z2209,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4013,Z928,Z928⟩,Z1571,Z2425⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,(R u52 Z2652 52)⟩,⟨⟨(R Z553 u44 44),Z3858,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1317 u122 122),(R Z2059 u100 100),Z2841⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1444,Z2268,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z4031,Z972,Z972⟩,(R u96 Z1622 96),Z2470⟩,⟨⟨Z443,Z3708,Z443,Z443⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u117 Z1881 117),(R u117 Z2729 117)⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,Z1356,(R u121 Z2098 121),Z2888⟩,⟨⟨Z778,Z3959,Z778,Z778⟩,(R Z1476 u125 125),(R (R Z2327 u110 110) u125 125),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3981,Z854,Z854⟩,Z1514,Z2385⟩,⟨⟨(R u7 Z296 7),Z3531,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1037 117),Z4054,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1673 65),Z2551⟩,⟨⟨Z484,Z3760,Z484,Z484⟩,⟨(R u57 Z1226 57),Z4139,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),(R u117 Z2784 117)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3908,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u96 Z1402 96),Z2183,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3999,Z898,Z898⟩,Z1552,Z2411⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3583,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u100 100),Z2613⟩,⟨⟨Z521,Z3824,Z521,Z521⟩,⟨Z1286,Z4162,Z1286,Z1286⟩,Z2005,Z2815⟩,⟨⟨(R u7 Z697 7),Z3926,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1418 96),(R Z2220 u123 123),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨Z935,Z4017,Z935,Z935⟩,Z1576,Z2431⟩,⟨⟨(R u65 Z405 65),Z3642,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),(R Z4103 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u100 100),(R u52 Z2656 52)⟩,⟨⟨Z564,Z3862,Z564,Z564⟩,(R Z1321 u122 122),(R u57 Z2067 57),(R u117 Z2846 117)⟩,⟨⟨Z735,Z3945,Z735,Z735⟩,Z1451,(R Z2274 u100 100),Z3245⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,(R Z4036 u100 100),Z983,Z983⟩,(R u96 Z1628 96),(R Z2483 u110 110)⟩,⟨⟨Z453,Z3716,Z453,Z453⟩,⟨Z1167,Z4121,Z1167,Z1167⟩,Z1889,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z609,Z3884,Z609,Z609⟩,(R Z1371 u123 123),(R u121 Z2106 121),Z2895⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,(R Z1480 u125 125),(R u46 Z2332 46),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3324,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3985,Z873,Z873⟩,(R u96 Z1519 96),Z2390⟩,⟨⟨(R u71 Z303 71),Z3564,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1048 117),Z4059,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1687 u113 113),Z2560⟩,⟨⟨Z496,Z3769,Z496,Z496⟩,⟨(R u121 Z1246 121),Z4144,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1977 7),(R u117 Z2788 117)⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1406 96),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z4003,Z909,Z909⟩,(R u96 Z1562 96),Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3593,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4078 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z526,Z3830,Z526,Z526⟩,⟨(R Z1293 u58 58),Z4166,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2025,(R u117 Z2833 117)⟩,⟨⟨(R u7 Z704 7),Z3932,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1425,Z2252,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3432,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z945,Z4022,Z945,Z945⟩,(R u96 Z1614 96),Z2435⟩,⟨⟨(R u65 Z412 65),Z3654,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),(R Z4107 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R u52 Z2660 52)⟩,⟨⟨Z575,Z3868,Z575,Z575⟩,Z1334,(R u57 Z2076 57),Z2857⟩,⟨⟨(R Z760 u32 32),Z3949,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1457,(R u46 Z2283 46),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3495,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1000 u116 116),Z4040,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u96 Z1634 96),(R Z2487 u110 110)⟩,⟨⟨Z460,Z3722,Z460,Z460⟩,⟨(R u96 Z1194 96),Z4125,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1900 u69 69),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z616,Z3896,Z616,Z616⟩,Z1375,Z2117,(R Z2906 u116 116)⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R u46 Z2339 46),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z3991 u100 100),Z882,Z882⟩,Z1525,Z2395⟩,⟨⟨(R u71 Z311 71),Z3570,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4063,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1715,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z504,Z3776,Z504,Z504⟩,⟨(R u121 Z1255 121),Z4149,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1993 71),Z2793⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2198,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4009,Z921,Z921⟩,(R u96 Z1566 96),Z2420⟩,⟨⟨(R u1 Z377 1),Z3602,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,(R u52 Z2648 52)⟩,⟨⟨Z539,Z3839,Z539,Z539⟩,Z1303,Z2035,Z2837⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1434,Z2259,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3439,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z4026,Z954,Z954⟩,(R u96 Z1618 96),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z431,Z3692,Z431,Z431⟩,⟨(R u71 Z1148 71),(R Z4112 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R u52 Z2664 52)⟩,⟨⟨Z579,Z3876,Z579,Z579⟩,(R Z1345 u59 59),(R u57 Z2083 57),(R u52 Z2865 52)⟩,⟨⟨(R u96 Z771 96),(R Z3955 u100 100),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1465,Z2320,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3505,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,(R u96 Z1638 96),(R u57 Z2502 57)⟩,⟨⟨Z469,Z3742,Z469,Z469⟩,⟨Z1202,Z4130,Z1202,Z1202⟩,(R u70 Z1935 70),Z2768⟩,⟨⟨Z625,Z3900,Z625,Z625⟩,Z1383,Z2145,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z824 65),Z3973,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u46 Z2343 46),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z840 u113 113),Z3978,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 Z1511 96),(R u46 Z2353 46)⟩,⟨⟨(R u7 Z293 7),Z3521,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4051 u100 100),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1655 1),(R u52 Z2544 52)⟩,⟨⟨Z478,Z3757,Z478,Z478⟩,⟨(R u57 Z1220 57),Z4136,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1950 70),(R u117 Z2781 117)⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,(R (R Z2168 u110 110) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3996,Z894,Z894⟩,Z1547,Z2404⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3578,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4069,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R u52 Z2595 52)⟩,⟨⟨Z513,Z3789,Z513,Z513⟩,⟨Z1263,Z4155,Z1263,Z1263⟩,(R u71 Z2002 71),Z2806⟩,⟨⟨(R u7 Z691 7),Z3923,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,Z2214,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z4014,Z929,Z929⟩,Z1572,Z2427⟩,⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1786,(R u52 Z2653 52)⟩,⟨⟨Z554,Z3859,Z554,Z554⟩,(R Z1318 u122 122),(R Z2060 u100 100),(R u117 Z2843 117)⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1445,(R Z2270 u100 100),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3469,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4032,Z978,Z978⟩,(R u96 Z1623 96),Z2471⟩,⟨⟨Z448,Z3710,Z448,Z448⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u117 Z2730 117)⟩,⟨⟨(R Z601 u5 5),Z3881,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1362,(R u121 Z2100 121),Z2889⟩,⟨⟨(R u96 Z781 96),Z3960,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1477 u125 125),(R Z2328 u125 125),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3982,Z856,Z856⟩,Z1516,Z2387⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3540,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1039 117),Z4055,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1675 65),(R u52 Z2553 52)⟩,⟨⟨Z490,Z3762,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4140,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1967 7),(R u117 Z2785 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3909,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1403,Z2185,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z4000,Z900,Z900⟩,Z1553,Z2412⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3585,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u100 100),(R Z2620 u59 59)⟩,⟨⟨Z522,Z3825,Z522,Z522⟩,⟨Z1290,Z4163,Z1290,Z1290⟩,Z2011,Z2823⟩,⟨⟨(R u7 Z700 7),Z3927,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1419 96),(R Z2221 u123 123),Z3158⟩⟩,⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨Z937,Z4018,Z937,Z937⟩,Z1578,Z2432⟩,⟨⟨(R u65 Z408 65),Z3645,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),(R Z4104 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1797 u100 100),(R u52 Z2657 52)⟩,⟨⟨Z566,Z3863,Z566,Z566⟩,Z1322,(R u57 Z2070 57),(R u117 Z2847 117)⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,Z1453,(R Z2275 u100 100),Z3246⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3473,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z4037,Z989,Z989⟩,(R u96 Z1629 96),(R Z2484 u110 110)⟩,⟨⟨Z454,Z3718,Z454,Z454⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,(R u117 Z1890 117),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z610,Z3885,Z610,Z610⟩,(R Z1372 u123 123),(R u121 Z2107 121),Z2899⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R u46 Z2333 46),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3986,Z875,Z875⟩,(R u96 Z1520 96),Z2392⟩,⟨⟨(R u71 Z308 71),Z3566,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨Z500,Z3771,Z500,Z500⟩,⟨(R u121 Z1249 121),Z4145,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1978 7),Z2790⟩,⟨⟨(R u70 Z664 70),(R Z3915 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1407 96),(R (R Z2194 u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4004,Z913,Z913⟩,(R u96 Z1563 96),Z2416⟩,⟨⟨Z368,Z3595,Z368,Z368⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z527,Z3833,Z527,Z527⟩,⟨(R Z1294 u58 58),Z4167,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2028,(R u117 Z2834 117)⟩,⟨⟨(R u7 Z706 7),Z3933,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2253,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3433,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z947,Z4023,Z947,Z947⟩,(R u96 Z1615 96),(R u46 Z2437 46)⟩,⟨⟨Z417,Z3656,Z417,Z417⟩,⟨(R u71 Z1142 71),(R Z4109 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u52 Z1805 52),(R u52 Z2661 52)⟩,⟨⟨Z576,Z3873,Z576,Z576⟩,Z1336,(R u57 Z2078 57),Z2859⟩,⟨⟨(R Z763 u32 32),Z3950,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1459,Z2302,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1001 u116 116),Z4041,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u96 Z1635 96),(R u57 Z2490 57)⟩,⟨⟨Z463,Z3724,Z463,Z463⟩,⟨Z1196,Z4126,Z1196,Z1196⟩,Z1905,Z2753⟩,⟨⟨Z618,Z3897,Z618,Z618⟩,Z1377,(R u46 Z2124 46),(R Z2907 u116 116)⟩,⟨⟨(R u1 Z808 1),Z3968,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R u46 Z2340 46),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R Z3992 u100 100),Z884,Z884⟩,Z1526,Z2396⟩,⟨⟨(R u71 Z312 71),Z3572,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),(R Z4065 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1718,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z506,Z3778,Z506,Z506⟩,⟨(R u121 Z1257 121),Z4150,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1994 71),Z2794⟩,⟨⟨(R u70 Z676 70),Z3919,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2201,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,Z4010,Z922,Z922⟩,(R u96 Z1567 96),Z2421⟩,⟨⟨(R u1 Z379 1),Z3603,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,(R u52 Z2649 52)⟩,⟨⟨(R Z550 u44 44),Z3840,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1306,Z2040,Z2838⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1436,Z2261,Z3211⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z966 52),Z4028,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u96 Z1619 96),Z2466⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,⟨(R u71 Z1150 71),Z4113,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1875 u5 5) u53 53),(R u52 Z2665 52)⟩,⟨⟨Z580,Z3877,Z580,Z580⟩,(R Z1346 u59 59),Z2086,(R u52 Z2866 52)⟩,⟨⟨Z772,(R Z3956 u100 100),Z772,Z772⟩,Z1466,(R (R Z2323 u110 110) u125 125),Z3291⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1006,Z4046,Z1006,Z1006⟩,(R u96 Z1639 96),(R u57 Z2503 57)⟩,⟨⟨Z471,Z3743,Z471,Z471⟩,⟨(R u96 Z1204 96),Z4131,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1938 70),Z2770⟩,⟨⟨(R Z627 u69 69),Z3901,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,Z2158,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z826 65),Z3974,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1505 u32 32),(R u46 Z2345 46),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3979,Z845,Z845⟩,Z1512,Z2382⟩,⟨⟨(R u7 Z294 7),Z3522,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,(R u1 Z1656 1),(R u52 Z2545 52)⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,⟨(R u57 Z1223 57),Z4137,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1952 u110 110),(R u117 Z2782 117)⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R (R Z2169 u110 110) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3997,Z896,Z896⟩,Z1549,Z2409⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3579,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4070,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u100 100),(R u52 Z2600 52)⟩,⟨⟨Z516,Z3816,Z516,Z516⟩,⟨Z1269,Z4156,Z1269,Z1269⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨(R u7 Z694 7),Z3924,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R Z2217 u123 123),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4015,Z931,Z931⟩,Z1573,Z2429⟩,⟨⟨(R u65 Z402 65),Z3633,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,(R u52 Z2654 52)⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,(R Z1319 u122 122),(R Z2062 u100 100),(R u117 Z2844 117)⟩,⟨⟨(R u71 Z730 71),Z3943,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1448,(R Z2271 u100 100),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3470,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z4033,Z979,Z979⟩,(R u96 Z1626 96),Z2479⟩,⟨⟨Z450,Z3713,Z450,Z450⟩,⟨Z1158,Z4119,Z1158,Z1158⟩,(R u117 Z1884 117),(R u117 Z2736 117)⟩,⟨⟨(R Z602 u5 5),Z3882,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u121 Z2102 121),Z2893⟩,⟨⟨(R u96 Z784 96),Z3961,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1478 u125 125),(R u46 Z2330 46),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3983,Z860,Z860⟩,Z1517,Z2388⟩,⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u117 Z1043 117),Z4056,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1679 65),(R u52 Z2554 52)⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4141,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1968 7),(R u117 Z2786 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3910,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1404,(R (R Z2191 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z4001,Z903,Z903⟩,(R Z1555 u32 32),Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3589,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2639⟩,⟨⟨Z524,Z3827,Z524,Z524⟩,⟨(R Z1291 u58 58),Z4164,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2016,Z2824⟩,⟨⟨(R u7 Z701 7),Z3928,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1420 96),(R Z2222 u123 123),(R u46 Z3178 46)⟩⟩,⟨⟨⟨Z163,Z3427,Z163,Z163⟩,⟨Z939,(R Z4020 u100 100),Z939,Z939⟩,Z1579,Z2433⟩,⟨⟨(R u65 Z409 65),Z3652,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),(R Z4105 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,(R u52 Z2658 52)⟩,⟨⟨Z568,Z3864,Z568,Z568⟩,Z1328,(R u57 Z2072 57),Z2849⟩,⟨⟨Z746,Z3947,Z746,Z746⟩,Z1454,Z2276,Z3247⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3489,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4038,Z998,Z998⟩,(R u96 Z1630 96),(R Z2485 u110 110)⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,⟨(R Z1187 u32 32),Z4123,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u117 Z1892 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z612,Z3886,Z612,Z612⟩,(R Z1373 u123 123),(R u121 Z2109 121),Z2900⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R u46 Z2335 46),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3987,Z878,Z878⟩,(R u96 Z1522 96),Z2393⟩,⟨⟨(R u71 Z309 71),Z3568,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,Z1705,Z2586⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,⟨(R u121 Z1251 121),Z4146,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1988 71),Z2791⟩,⟨⟨(R u70 Z667 70),(R Z3916 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1408 96),(R (R Z2195 u44 44) u59 59),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4007,Z916,Z916⟩,(R u96 Z1564 96),Z2418⟩,⟨⟨(R u1 Z370 1),Z3596,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1754,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z530,Z3835,Z530,Z530⟩,(R Z1295 u58 58),Z2033,(R u117 Z2835 117)⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1429,Z2255,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z950,Z4024,Z950,Z950⟩,(R u96 Z1616 96),(R u46 Z2439 46)⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,⟨(R u71 Z1144 71),(R Z4110 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u52 Z1811 52),(R u52 Z2662 52)⟩,⟨⟨Z577,Z3874,Z577,Z577⟩,Z1339,(R u57 Z2080 57),(R u52 Z2860 52)⟩,⟨⟨(R u96 Z768 96),Z3951,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1460,Z2313,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1002 u116 116),Z4042,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u96 Z1636 96),(R u57 Z2496 57)⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,⟨(R u96 Z1198 96),Z4128,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u46 (R u6 Z1923 6) 46),Z2764⟩,⟨⟨Z619,Z3898,Z619,Z619⟩,Z1378,(R u46 Z2135 46),(R Z2908 u116 116)⟩,⟨⟨(R u1 Z811 1),Z3971,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R u46 Z2341 46),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3993,Z886,Z886⟩,Z1532,Z2398⟩,⟨⟨(R u71 Z313 71),Z3574,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4066,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z507,Z3780,Z507,Z507⟩,⟨(R u121 Z1258 121),Z4151,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1997 71),Z2796⟩,⟨⟨(R Z682 u110 110),Z3920,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u96 Z1412 96),Z2203,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z4011,Z925,Z925⟩,(R u96 Z1569 96),Z2422⟩,⟨⟨(R u1 Z383 1),Z3610,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,Z1772,(R u52 Z2650 52)⟩,⟨⟨(R Z551 u44 44),Z3841,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1309,Z2045,Z2839⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,Z2262,Z3231⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u52 Z967 52),Z4029,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u96 Z1620 96),Z2467⟩,⟨⟨Z437,Z3697,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R u52 Z2666 52)⟩,⟨⟨Z590,Z3878,Z590,Z590⟩,(R Z1347 u59 59),(R u121 Z2093 121),(R Z2883 u64 64)⟩,⟨⟨(R u96 Z775 96),Z3957,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1468,(R (R Z2325 u110 110) u125 125),Z3292⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,Z4047,Z1009,Z1009⟩,Z1640,(R Z2511 u53 53)⟩,⟨⟨Z472,Z3746,Z472,Z472⟩,⟨(R u96 Z1207 96),Z4132,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1941 70),Z2771⟩,⟨⟨(R Z628 u69 69),Z3902,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R (R Z2164 u110 110) u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z830 65),Z3975,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1508 96),(R u46 Z2346 46),(R u96 Z3309 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z3980,Z847,Z847⟩,Z1513,Z2383⟩,⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1034 117),Z4053,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1670 65),Z2548⟩,⟨⟨Z481,Z3759,Z481,Z481⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R u117 Z2783 117)⟩,⟨⟨(R u6 Z641 6),Z3907,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1400 u32 32),Z2170,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z897,Z3998,Z897,Z897⟩,Z1550,Z2410⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3582,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z4071,Z1079,Z1079⟩,(R Z1742 u100 100),Z2606⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,⟨Z1283,Z4157,Z1283,Z1283⟩,(R u71 Z2004 71),Z2814⟩,⟨⟨(R u7 Z695 7),Z3925,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R Z2219 u123 123),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z4016,Z933,Z933⟩,Z1575,Z2430⟩,⟨⟨(R u65 Z403 65),Z3635,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1126 7),(R Z4102 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1794 u100 100),(R u52 Z2655 52)⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,(R Z1320 u122 122),Z2064,(R u117 Z2845 117)⟩,⟨⟨(R u71 Z732 71),Z3944,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,(R Z2273 u100 100),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3471,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z4034,Z980,Z980⟩,(R u96 Z1627 96),(R Z2482 u110 110)⟩,⟨⟨Z451,Z3715,Z451,Z451⟩,⟨Z1163,Z4120,Z1163,Z1163⟩,(R u117 Z1886 117),(R u117 Z2742 117)⟩,⟨⟨Z607,Z3883,Z607,Z607⟩,(R Z1370 u123 123),(R u121 Z2104 121),Z2894⟩,⟨⟨Z787,Z3962,Z787,Z787⟩,(R Z1479 u125 125),(R u46 Z2331 46),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3984,Z868,Z868⟩,(R u96 Z1518 96),Z2389⟩,⟨⟨(R u71 Z302 71),Z3563,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1045 117),Z4057,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u65 Z1681 65),(R u52 Z2557 52)⟩,⟨⟨Z495,Z3767,Z495,Z495⟩,⟨(R u57 Z1232 57),Z4143,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1976 7),(R u117 Z2787 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3911,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1405,(R Z2192 u44 44),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z4002,Z907,Z907⟩,(R u96 Z1561 96),Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3591,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4076,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1747,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z525,Z3829,Z525,Z525⟩,⟨(R Z1292 u58 58),Z4165,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2019,(R Z2829 u53 53)⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,Z2250,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3428,Z164,Z164⟩,⟨Z942,Z4021,Z942,Z942⟩,Z1586,Z2434⟩,⟨⟨(R u65 Z411 65),Z3653,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1132,(R Z4106 u100 100),Z1132,Z1132⟩,(R u52 Z1802 52),(R u52 Z2659 52)⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,Z1330,(R u57 Z2074 57),Z2850⟩,⟨⟨Z752,Z3948,Z752,Z752⟩,Z1456,(R u46 Z2280 46),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z999 u116 116),Z4039,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u96 Z1631 96),Z2486⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,⟨(R u96 Z1191 96),Z4124,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u117 Z1895 117),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z613,Z3895,Z613,Z613⟩,(R Z1374 u123 123),Z2112,Z2901⟩,⟨⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R u46 Z2337 46),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3988,Z880,Z880⟩,(R u96 Z1523 96),Z2394⟩,⟨⟨(R u71 Z310 71),Z3569,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4062,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z503,Z3774,Z503,Z503⟩,⟨(R u121 Z1252 121),Z4147,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1991 71),Z2792⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R Z2196 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4008,Z919,Z919⟩,(R u96 Z1565 96),Z2419⟩,⟨⟨(R u1 Z373 1),Z3598,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z533,Z3837,Z533,Z533⟩,Z1297,Z2034,(R u117 Z2836 117)⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,Z2256,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3437,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4025,Z951,Z951⟩,(R u96 Z1617 96),Z2444⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨(R u71 Z1146 71),(R Z4111 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u44 44),(R u52 Z2663 52)⟩,⟨⟨Z578,Z3875,Z578,Z578⟩,(R Z1344 u59 59),(R u57 Z2081 57),Z2862⟩,⟨⟨Z769,Z3952,Z769,Z769⟩,Z1462,Z2315,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3503,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1003 u116 116),Z4044,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u96 Z1637 96),(R u57 Z2497 57)⟩,⟨⟨Z468,Z3739,Z468,Z468⟩,⟨(R u96 Z1200 96),Z4129,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u46 (R u6 Z1925 6) 46),Z2767⟩,⟨⟨Z622,Z3899,Z622,Z622⟩,Z1379,(R (R Z2141 u44 44) u58 58),Z2909⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R u46 Z2342 46),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3994,Z889,Z889⟩,Z1534,Z2399⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3575,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4067,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z510,Z3786,Z510,Z510⟩,⟨(R u121 Z1260 121),Z4152,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1999 71),Z2797⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,(R u96 Z1413 96),Z2205,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z4012,Z926,Z926⟩,(R u96 Z1570 96),Z2424⟩,⟨⟨(R u1 Z386 1),Z3611,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,Z1783,(R u52 Z2651 52)⟩,⟨⟨(R Z552 u44 44),Z3854,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,Z2051,Z2840⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1442,Z2265,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3445,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u52 Z969 52),Z4030,(R u52 Z969 52),(R u52 Z969 52)⟩,(R u96 Z1621 96),Z2468⟩,⟨⟨Z440,Z3707,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R u52 Z2667 52)⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,(R Z1348 u59 59),(R u121 Z2096 121),Z2887⟩,⟨⟨(R u96 Z777 96),Z3958,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1471,(R (R Z2326 u110 110) u125 125),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1015,Z4048,Z1015,Z1015⟩,(R u1 Z1649 1),Z2541⟩,⟨⟨Z474,Z3749,Z474,Z474⟩,⟨Z1212,Z4133,Z1212,Z1212⟩,(R u70 Z1944 70),(R Z2776 u53 53)⟩,⟨⟨(R Z632 u69 69),Z3903,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1389,(R (R Z2166 u110 110) u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z832 65),Z3976,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1509 96),(R u46 Z2348 46),(R u96 Z3310 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470377 ok2470377)
