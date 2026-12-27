import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1672688 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (lf 7315365933) (lf 15638143173) (lf 1071986469458690218)) (node (node (lf 954848893111279762) (lf 3449251) (lf 954848893111279762) (lf 954848893111279762)) (lf 11289668610479358230546) (lf 1080987069898670284) (lf 140203907735759)) (node (node (lf 2214846491) (lf 1966192) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 1826911) (lf 208915598770268)) (node (lf 99517145063587) (lf 7121298999747529801888) (lf 15772442787) (lf 3293453))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 15772278987) (lf 68727060930637)) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 14497259716) (lf 62129856946257)) (node (node (lf 12819095703) (lf 125357211287616) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 17114587351) (lf 1720444884026638398)) (node (lf 56628003282983) (lf 13624729795) (lf 1062977070777794724) (lf 3162395))) (node (node (node (lf 5570207763) (lf 3539297) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 15906480325) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 1376296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 1108007568621101206) (lf 9445818464107210014896)) (node (node (lf 123708011454621) (lf 126458199326806) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 123710025179345) (lf 17249050849)) (node (lf 10920724719606218129416) (lf 125908377182403) (lf 132506789404901) (lf 3195179))) (node (node (node (lf 29139004497941) (lf 3457387) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 16040714443) (lf 62129856897071)) (node (node (lf 1946378261) (lf 117659824472116) (lf 1946378261) (lf 1946378261)) (lf 855787295844221082) (lf 15101272217) (lf 17114783959)) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 6778806339) (lf 3326211)) (node (lf 102816082665643) (lf 15503909063) (lf 16175145129) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 972891882010476680) (lf 1941613)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 5839151171) (lf 131407411994799)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 69825498701903) (lf 1711436585126035516)) (node (lf 125906229436579) (lf 9445602264933327044768) (lf 1603340847750594596) (lf 3244303))) (node (node (node (lf 385055) (lf 3408215) (lf 385055) (lf 385055)) (lf 4228243495) (lf 7315497035) (lf 110016382146554406048989228)) (node (node (lf 10330428900450345598996) (lf 102264782405656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846777897163571348) (lf 118761551593620) (lf 13577312605488510795824)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971885) (lf 140202699579551) (lf 140203773386943)) (node (lf 127005338443943) (lf 1613893) (lf 61029808136231) (lf 3359007))) (node (node (node (lf 5570256915) (lf 3424613) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 7449747535) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 864792845361676440) (lf 14564384981) (lf 811091)) (node (node (lf 1008911880453079196) (lf 139652339056726) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11732417495893935505438) (lf 123710025113761) (lf 141304224555201)) (node (lf 128104984289445) (lf 125908377247941) (lf 16175145191) (lf 3178801))) (node (node (node (lf 10182981046451145187346) (lf 3408241) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132504104607913) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 6241394717) (lf 128654940913716) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 1818778) (lf 16577798329)) (node (node (lf 15235113123) (lf 131957099724906) (lf 15235113123) (lf 15235113123)) (lf 11806208975238779502624) (lf 6913024035) (lf 3482023)) (node (lf 129205167038635) (lf 1035945575865442498) (lf 61030076801067) (lf 3277117)))) (node (node (node (node (lf 17716936713) (lf 3293515) (lf 17716936713) (lf 17716936713)) (lf 12684992677) (lf 1044953874766004360) (lf 68726792478821)) (node (node (lf 1252047977422446610) (lf 3506557) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 33538661834773) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 12913153249393488019486) (lf 17181941948)) (node (lf 125906229502117) (lf 6644342851) (lf 128108474425541) (lf 3227925))) (node (node (node (lf 1433759) (lf 3342685) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 6241755205) (lf 132507057873069)) (node (node (lf 101715094462601) (lf 123155503644696) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 1540282755446358086) (lf 141303419363561)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401697948) (lf 53332690051105) (lf 1153061708313116862)) (node (lf 126455515512999) (lf 55531042086981) (lf 13208364209366475784230) (lf 3227941))) (node (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 12550643867) (lf 128654135607336) (lf 12550643867) (lf 12550643867)) (lf 11584825526706189451290) (lf 15101272277) (lf 2023651)) (node (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (lf 140200686117039) (lf 1013431976446263456) (lf 9482770506746634698944)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 15638257833) (lf 3309875))) (node (node (node (lf 99516339626131) (lf 3506545) (lf 99516339626131) (lf 99516339626131)) (lf 1080969475564880040) (lf 1513262256791076940) (lf 69826438291503)) (node (node (lf 10805813403) (lf 1523770) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 53332555767885) (lf 17248755897)) (node (node (lf 55528088969251) (lf 139654083887216) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744829) (lf 15504023779) (lf 3178761)) (node (lf 129205167022243) (lf 13356277897) (lf 13355929156955920744490) (lf 3408193)))) (node (node (node (node (lf 368669) (lf 3342673) (lf 368669) (lf 368669)) (lf 1433647) (lf 13893214411) (lf 68726792478765)) (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (lf 11363446580124630417428) (lf 1531270608053633044) (lf 9372026984762365821102)) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 15101321375) (lf 210015244632158)) (node (lf 1026919682631049378) (lf 97322144410151951708749891) (lf 130307497435301) (lf 3293463))) (node (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 13758980293) (lf 139104127639757)) (node (node (lf 119309428007061) (lf 131951596797976) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 122610110881991) (lf 141303419347153)) (node (node (lf 106113677910173) (lf 138552693194836) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 1585320401457348640) (lf 17249067249)) (node (lf 31338833174565) (lf 14295802051) (lf 8781695141208057757862) (lf 3424553))) (node (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 11216124826914795126824) (lf 14966989007) (lf 62129856929895)) (node (node (lf 12550627475) (lf 1474612) (lf 12550627475) (lf 12550627475)) (lf 105015911276699) (lf 14564368537) (lf 2089207)) (node (node (lf 6644129827) (lf 128658162139236) (lf 6644129827) (lf 6644129827)) (lf 864796144299262110) (lf 1153045214162190496) (lf 3219847)) (node (lf 32438613270563) (lf 14430036163) (lf 15638241449) (lf 3473717))) (node (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 15101206733) (lf 132507192090799)) (node (node (lf 12684894365) (lf 1835104) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 68725987057693) (lf 140753998905528)) (node (lf 55528894308389) (lf 106115691323553) (lf 15772475619) (lf 3178765)) (node (lf 3020251173) (lf 14564253833) (lf 131407411962059) (lf 3522881))))) (node (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (lf 11879686315) (lf 15637979273) (lf 1071986469458493610)) (node (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (lf 12550840499) (lf 5839167571) (lf 140203907735727)) (node (node (lf 2214846487) (lf 2064508) (lf 2214846487) (lf 2214846487)) (lf 68723839311917) (lf 53332690001999) (lf 208915598770236)) (node (lf 125905424130211) (lf 9445602264933595545776) (lf 8634112179769926238370) (lf 3326221))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 15772246211) (lf 68727060930605)) (node (node (lf 18143619768341) (lf 92369177608216) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 14497259668) (lf 62129856946225)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 14967038111) (lf 1720444884026638398)) (node (lf 1324114368627269666) (lf 15235342531) (lf 1892455) (lf 3195163))) (node (node (node (lf 1812127763) (lf 3195235) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1062963875027697860) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 102265856147496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 1108004270018969750) (lf 8892402629997261095088)) (node (node (lf 123708011454617) (lf 128657222615126) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 141302345490649) (lf 17249050817)) (node (lf 101716168335525) (lf 14295867589) (lf 15638257893) (lf 3260715))) (node (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 14966972615) (lf 69826572574799)) (node (node (lf 6241361947) (lf 123157382692916) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 1777817) (lf 16577781975)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 6778806307) (lf 3350935)) (node (lf 129204361732267) (lf 127007486173379) (lf 1908905) (lf 3440955)))) (node (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 1044949476048404616) (lf 62129722712165)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 5839151123) (lf 140203773485263)) (node (node (lf 4228112411) (lf 117660227125306) (lf 4228112411) (lf 4228112411)) (lf 95507501207548606221221916) (lf 69825498701855) (lf 141304224653501)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 1603336999258325028) (lf 3260687))) (node (node (node (lf 647199) (lf 3424599) (lf 647199) (lf 647199)) (lf 7449468967) (lf 5436448837) (lf 132507057873125)) (node (node (lf 10330428900450345582600) (lf 105563317338136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 828761849185206420) (lf 1761367) (lf 1657386792661942320)) (node (node (lf 53328528793625) (lf 139650862661696) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971869) (lf 9371954918370892693662) (lf 1153061708850118878)) (node (lf 127005338427555) (lf 46734412128323) (lf 1612349146651181126) (lf 3178785))) (node (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 5302214727) (lf 9298240007368016167116)) (node (node (lf 1270031589472165906) (lf 123156577386536) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1531963) (lf 15101272279) (lf 811059)) (node (node (lf 1008911880453079192) (lf 125359358771296) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691405487) (lf 141302345490593) (lf 17248952545)) (node (lf 101716705222793) (lf 1026937276964839618) (lf 16175145191) (lf 3211569))) (node (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912544936) (lf 1712209) (lf 69826438324303)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 14899822746) (lf 16577667257)) (node (node (lf 8338730055520019054755) (lf 138554169589866) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11806208975238511067168) (lf 7181459523) (lf 3514795)) (node (lf 102816082649251) (lf 14027382981) (lf 13355938164705535475786) (lf 3277119)))) (node (node (node (node (lf 17717067785) (lf 3342667) (lf 17717067785) (lf 17717067785)) (lf 15906218149) (lf 1663051) (lf 59930565189709)) (node (node (lf 87421443301523) (lf 3539325) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 51132995510293) (lf 9372026984762366017742)) (node (node (lf 86441664369572614550798358) (lf 128655343566906) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472891) (lf 15101321431) (lf 16980476092)) (node (lf 810742502202319010) (lf 5033746499) (lf 130307766132933) (lf 3277077))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 7315497029) (lf 139104127639781)) (node (node (lf 119309428007063) (lf 125354526933016) (lf 119309428007063) (lf 119309428007063)) (lf 35737953542185) (lf 1540282755446358038) (lf 141303419363537)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 53332689952801) (lf 1148553160883421374)) (node (lf 126455515504802) (lf 1459212463857246274) (lf 131407143297191) (lf 3309861))) (node (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 102815008776339) (lf 131952670539816) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 15101272277) (lf 2023603)) (node (node (lf 2886000675) (lf 138553498501216) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 1153045214564909216) (lf 3162371)) (node (lf 8560118009301034123400) (lf 1468220762757849154) (lf 16175145189) (lf 3375413))) (node (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 1080969475564863656) (lf 1513271052884099148) (lf 132507192090855)) (node (node (lf 10537361557) (lf 1572928) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 68725987057749) (lf 15638143161)) (node (node (lf 55528894275619) (lf 139654889193596) (lf 55528894275619) (lf 55528894275619)) (lf 106115691389105) (lf 15772459235) (lf 3211529)) (node (lf 837765199746654370) (lf 14564335815) (lf 13355938164155175485482) (lf 3440961)))) (node (node (node (node (lf 630813) (lf 3375445) (lf 630813) (lf 630813)) (lf 3288719403) (lf 13758980291) (lf 68727060930661)) (node (node (lf 86871620378770) (lf 3441023) (lf 86871620378770) (lf 86871620378770)) (lf 11363464594523139899412) (lf 12544200348022960848916) (lf 9372026984762097385646)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 140202833862863) (lf 210015244632126)) (node (lf 1026919682631073957) (lf 13356277955) (lf 1062977070778040516) (lf 3375385))) (node (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 15906480331) (lf 139104127639725)) (node (node (lf 101715631349897) (lf 138548666662936) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703129) (lf 122610110881943) (lf 141303419314353)) (node (node (lf 123708011454623) (lf 139652204838996) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 12986944728738600452128) (lf 17249067233)) (node (lf 31339370061861) (lf 15369543875) (lf 9076843046387410583718) (lf 3457321))) (node (node (node (lf 29138736029715) (lf 3359083) (lf 29138736029715) (lf 29138736029715)) (lf 11216124835161333678124) (lf 16040730831) (lf 69826572574827)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 14564368537) (lf 2023655)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689390) (lf 1859683) (lf 3227907)) (node (lf 58827831861283) (lf 15503777987) (lf 15638241449) (lf 3506485))) (node (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 16174948557) (lf 140203907735783)) (node (node (lf 12684861589) (lf 1867876) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 68725718556749) (lf 135255501242552)) (node (lf 55528894341157) (lf 106115557171361) (lf 15504007363) (lf 3195149)) (node (lf 7315234859) (lf 14564335813) (lf 131407411765419) (lf 3547567))))) (node (node (node (node (node (lf 141841429446674) (lf 3342661) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 15638143185) (lf 1062978719843958954)) (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170915) (lf 5704933443) (lf 140203773485287)) (node (node (lf 4228128799) (lf 2080894) (lf 4228128799) (lf 4228128799)) (lf 68723839311901) (lf 69825498701911) (lf 208915598639164)) (node (lf 99517413499043) (lf 9445602264933595545760) (lf 1876069) (lf 3162383))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 1053955576194228418) (lf 68726792429645)) (node (node (lf 31337759301653) (lf 98966247473176) (lf 31337759301653) (lf 31337759301653)) (lf 103915996881045) (lf 118761551593620) (lf 1657386792662171728)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 17114587343) (lf 141304358756543)) (node (lf 96218610196643) (lf 15235375299) (lf 61029808365639) (lf 3244315))) (node (node (node (lf 3422740499) (lf 3375461) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 5436465223) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 105564391079976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 1108007568553853078) (lf 9445818464106941382832)) (node (node (lf 864779649745649816) (lf 131955757547606) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823216705583) (lf 123710025179297) (lf 141304224686305)) (node (lf 101716705222823) (lf 15369609413) (lf 15638257893) (lf 3309867))) (node (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 16040714439) (lf 69826572574767)) (node (node (lf 2214830101) (lf 125356405981236) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 14966939803) (lf 17249001705)) (node (node (lf 12013854883) (lf 138553901154406) (lf 12013854883) (lf 12013854883)) (lf 11806208975238779568176) (lf 7181492323) (lf 3416479)) (node (lf 102815948431523) (lf 127008023044291) (lf 1925227) (lf 3506491)))) (node (node (node (node (lf 13020446866) (lf 3162443) (lf 13020446866) (lf 13020446866)) (lf 12685025453) (lf 1044953874094915720) (lf 68727060930667)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 837768498751226002) (lf 1744981) (lf 140203773485231)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (lf 106115557187765) (lf 69825364418639) (lf 17181941996)) (node (lf 125905692598437) (lf 4765294659) (lf 13134568224772871192612) (lf 3293455))) (node (node (node (lf 647215) (lf 3473751) (lf 647215) (lf 647215)) (lf 7449600047) (lf 6241787981) (lf 139104396091627)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (lf 846776247694688404) (lf 52232641470535) (lf 1657386792527724592)) (node (node (lf 53330676293663) (lf 117661971955796) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 1843297) (lf 1153061708850118846)) (node (lf 95668787273890) (lf 55530505150531) (lf 1612349146651181094) (lf 3211553))) (node (node (node (lf 10403094675) (lf 3506533) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 6375989323) (lf 9298240007368016167084)) (node (node (lf 10671595675) (lf 125355600674856) (lf 10671595675) (lf 10671595675)) (lf 11584834534455804051498) (lf 1777879) (lf 679987)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 141302345375905) (lf 17248952513)) (node (lf 8560118009301034123428) (lf 1630279) (lf 1908967) (lf 3309873))) (node (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 62128917192783) (lf 69826438324271)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 35738222026797) (lf 1654938) (lf 17248887001)) (node (node (lf 1351717) (lf 139653681234026) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 7181459491) (lf 3547567)) (node (lf 129204361715875) (lf 14564253893) (lf 13355938164705535475754) (lf 3350935)))) (node (node (node (node (lf 11342651529) (lf 3178833) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 58829040083011) (lf 59930565189677)) (node (node (lf 118207768879251) (lf 3359103) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782372) (lf 1531274456545771588) (lf 9372026984762366017710)) (node (node (lf 10805829787) (lf 131953878499386) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 15101321423) (lf 2089087)) (node (lf 1026915284316102818) (lf 5570617411) (lf 130307766132901) (lf 3211543))) (node (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 7315628109) (lf 130307900350669)) (node (node (lf 119307817394325) (lf 126454038577176) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542169) (lf 1540278906820018198) (lf 141303419363505)) (node (node (lf 53330676293657) (lf 128657088397396) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 53332555735073) (lf 17249067261)) (node (lf 1384489) (lf 1459221259950268482) (lf 9076870068535266394310) (lf 3309863))) (node (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 10671579283) (lf 138549740404776) (lf 10671579283) (lf 10671579283)) (lf 103916399648923) (lf 123709622493337) (lf 1859763)) (node (node (lf 3422871587) (lf 139653010145376) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 1153045214564843680) (lf 3187075)) (node (lf 8560118009301034107016) (lf 1468229558850871362) (lf 16175145189) (lf 3391797))) (node (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 15101206735) (lf 140203907735787)) (node (node (lf 12684861595) (lf 1736788) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 53332555767837) (lf 140753999036632)) (node (lf 29140078370853) (lf 106115691389089) (lf 15369789635) (lf 3227913)) (node (lf 1053937981860438178) (lf 14027382921) (lf 131407546245323) (lf 3473729)))) (node (node (node (node (lf 630829) (lf 3391829) (lf 630829) (lf 630829)) (lf 3288719399) (lf 15772262603) (lf 62129722662989)) (node (node (lf 117658348617879) (lf 3473791) (lf 117658348617879) (lf 117658348617879)) (lf 11363464596172608667668) (lf 1531274456545656852) (lf 9372022478413690945710)) (node (node (lf 12819095707) (lf 117660629778496) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 140202833862815) (lf 210015244501054)) (node (lf 1368103) (lf 13624713411) (lf 1062977070778040484) (lf 3424537))) (node (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 14027432133) (lf 139104396091621)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526453) (lf 122609976533143) (lf 141303419117745)) (node (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 1585320401457250336) (lf 17249067201)) (node (lf 10920724719606218145828) (lf 117111747289283) (lf 9076870068535266164902) (lf 3522857))) (node (node (node (lf 29139004465171) (lf 3391851) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 13893198023) (lf 69826572574823)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 1843417) (lf 2023639)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 1144019871287689374) (lf 6913040483) (lf 3260675)) (node (lf 10994520702001000833058) (lf 14430101703) (lf 1974505) (lf 3522869))) (node (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 846764701413228692) (lf 1884262) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738221977645) (lf 68725718556701) (lf 140753059381432)) (node (lf 10773132750418941878306) (lf 141300197728441) (lf 15504007331) (lf 3244301)) (node (lf 7315267629) (lf 15638077637) (lf 129207851638955) (lf 3391811))))) (node (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 1044953874766020804) (lf 1071985919098699946)) (node (node (lf 954862087519273109) (lf 3375485) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170899) (lf 5704933395) (lf 131407411994831)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 53332690001951) (lf 1711436585126035516)) (node (lf 125905692565667) (lf 9445602264933595480224) (lf 1603340847750594628) (lf 3211535))) (node (node (node (lf 13691617436) (lf 3359063) (lf 13691617436) (lf 13691617436)) (lf 7449468971) (lf 5167996997) (lf 68726792429613)) (node (node (lf 18143619751945) (lf 1245208) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163571364) (lf 14295793812) (lf 1657386792662171696)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 17114587295) (lf 140204310257855)) (node (lf 127004935774371) (lf 1017924579749298371) (lf 61029808365607) (lf 3277083))) (node (node (node (lf 5570224147) (lf 3391845) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 6376005711) (lf 139104127590605)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 14564384981) (lf 9445818463007429755056)) (node (node (lf 1008894837821505688) (lf 138552827412566) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216705567) (lf 141302345490641) (lf 141304224686273)) (node (lf 101716168335497) (lf 15369674949) (lf 128108608659625) (lf 3457327))) (node (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 16040845519) (lf 69826438324327)) (node (node (lf 4093911069) (lf 126455917625396) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 1818826) (lf 17249001657)) (node (node (lf 15235080355) (lf 139653412798566) (lf 15235080355) (lf 15235080355)) (lf 11806208975238779568160) (lf 6913024067) (lf 3449251)) (node (lf 129204227498147) (lf 127008023109831) (lf 59930565173291) (lf 3522875)))) (node (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 1044953874766020744) (lf 62129722712109)) (node (node (lf 1252017190694215698) (lf 3473789) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1482805) (lf 51132995624981) (lf 140203773452495)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 106115557187757) (lf 69825364418591) (lf 140754468831420)) (node (lf 125906229469349) (lf 5033730115) (lf 1603340847750348836) (lf 3326223))) (node (node (node (lf 148439304618014) (lf 3277149) (lf 148439304618014) (lf 148439304618014)) (lf 91277957943850287122169894) (lf 7315529805) (lf 132507057873101)) (node (node (lf 101715094462613) (lf 117657945423896) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 52232641470487) (lf 141303419363565)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401697964) (lf 53332690051153) (lf 1153061708849987774)) (node (lf 126455112851618) (lf 55531042021443) (lf 1612349146650951718) (lf 3277089))) (node (node (node (lf 12013707411) (lf 3539301) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 10537361555) (lf 126455112319016) (lf 10537361555) (lf 10537361555)) (lf 11584834534455804051482) (lf 14564384921) (lf 203416228479026)) (node (node (lf 2617548835) (lf 128657893703776) (lf 2617548835) (lf 2617548835)) (lf 140200686117051) (lf 1153045214564909264) (lf 17248821441)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 15638257833) (lf 3227955))) (node (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 1080969475564880044) (lf 62128917192781) (lf 69826438291535)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 35738222026781) (lf 14899822746) (lf 17248886969)) (node (node (lf 29139809902627) (lf 138554572243056) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421857) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 129205167055019) (lf 15637995717) (lf 109411845445267746617638954) (lf 3375425)))) (node (node (node (node (lf 11275534473) (lf 3211601) (lf 11275534473) (lf 11275534473)) (lf 8707709976289488486564) (lf 1486230763086635074) (lf 68726792478797)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 1531274456545771540) (lf 8855513644349823500462)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 17114603743) (lf 69826438225983)) (node (lf 1026919682362613922) (lf 6644359235) (lf 128108474179749) (lf 3277079))) (node (node (node (lf 13825851550) (lf 3375457) (lf 13825851550) (lf 13825851550)) (lf 16040468655) (lf 14027432139) (lf 130307900350637)) (node (node (lf 101715094446217) (lf 128653061865496) (lf 101715094446217) (lf 101715094446217)) (lf 31339638497305) (lf 1540282755446259734) (lf 141303419347177)) (node (node (lf 10625612834976808796184) (lf 131955623329876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808193998979228) (lf 1585320401457348688) (lf 141304359002353)) (node (lf 26940786663461) (lf 13758931139) (lf 9076870068535266394278) (lf 3408169))) (node (node (node (lf 801725406134829203) (lf 3457383) (lf 801725406134829203) (lf 801725406134829203)) (lf 11215908654132681343016) (lf 14027448519) (lf 1957999)) (node (node (lf 12550660251) (lf 139649252048936) (lf 12550660251) (lf 12550660251)) (lf 103916399583387) (lf 1777877) (lf 16510632114)) (node (node (lf 3422904355) (lf 126459138850916) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 9445746397715736690848) (lf 3195139)) (node (lf 1400875) (lf 13893165251) (lf 1908965) (lf 3424565))) (node (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 16174948559) (lf 132507192090831)) (node (node (lf 10805813397) (lf 1753174) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 68725987057741) (lf 140753999036600)) (node (lf 55528357437477) (lf 141300197744825) (lf 15369789603) (lf 3326217)) (node (lf 1053944578930204834) (lf 15638143175) (lf 130307900137643) (lf 3506497)))) (node (node (node (node (lf 147339658756124) (lf 3424597) (lf 147339658756124) (lf 147339658756124)) (lf 4228259887) (lf 13893198019) (lf 62129722662957)) (node (node (lf 117658348609682) (lf 3506559) (lf 117658348609682) (lf 117658348609682)) (lf 101716973740197) (lf 119311307415701) (lf 1974385)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 14967038159) (lf 1720444884026638398)) (node (lf 56627600613411) (lf 15235326147) (lf 1044961022799544484) (lf 3490073))) (node (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 15906513101) (lf 132507057823949)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 1108007568621101254) (lf 9445818464107210014928)) (node (node (lf 123705863938201) (lf 125358687682646) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 1585320401323032608) (lf 17249050865)) (node (lf 10920724719606218145800) (lf 125907840311491) (lf 9076870067985174806694) (lf 3162411))) (node (node (node (lf 46732801122323) (lf 3441003) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 14966972619) (lf 62129856897103)) (node (node (lf 2214830107) (lf 116560312827956) (lf 2214830107) (lf 2214830107)) (lf 855787295844221098) (lf 15101272217) (lf 17114783975)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (lf 1144019871287591070) (lf 7181475939) (lf 3293443)) (node (lf 10994736874783114616866) (lf 15503843527) (lf 16175145129) (lf 3359035))) (node (node (node (lf 810733705035423890) (lf 3252619) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840787) (lf 16175079633) (lf 132507192058031)) (node (node (lf 1302559) (lf 1917034) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 12839366271999003951132) (lf 2072701)) (node (lf 10773348923201055662114) (lf 141300197728433) (lf 15772442819) (lf 3260685)) (node (lf 4094009381) (lf 14027366537) (lf 1071986469458690250) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p1672688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf41ac4b318e022cbe5368494903f220440f4849910221223cec8810f392ca6594889c965b1cf437c4b2b8bfa13ba590c61b14d62c2438044c7898e2c82073c0e70a712ca642b85aa964f17f41734b2580aa036a591c6570c012c863718982905b12c42d5885710592c7e14686d68feb21b43fa4a5d8db6297258eca6b15ce1c7258dc89d0d5621b6437886c96331b8425f4b17850e1b5a50bc571031e171c2cf48239046285c14b4b15867e1c6a589c60b15a51e263c4802e907f14fc41ec83f10792c46306870090b7216c2f642dd8846265c16e84ee961f186c2c34b0d82da1622585c2f70e092c264f68886960f1c64582c6a5112b2254433c89710cd2c0e34d85fe96032a1c3824aff8e022bf6543871895f7222441c4af98cb215942d54af786721cb257ac3390d4e195c3964af380ea0ab2578cae50dad2bbe0bc89ea95db18242c349f993f200ba575c3e10b9a13342074ae9899a1bea573c89b10ab220442a40b3817202cc02b4ae5800e00242c1481d9052222c43a4765903a1d9441c853895c70ba4382476b8ed6208c56a49b193622b52570c1350a712b7e12a86a695bb120c24a4adb8cb61c6256cc2e90e252b5e15f86f695ab120c24b4ad38abe1622568c42509cd1fe621284ee8edb1db43fc476f912a1dbc4228588959f199c2d54acd8a0a1c62383c48309e6125c536870695971d9c55f41b7836e1a9a3b3c76710912b2633385ac958f12243a94ac58c221c1a561c55f0c260ec42c34ac18b921cfc37b4abf8c221c0a55ec73f0e192aee2af89b38c16161a3abc8850ead1d663ac83af1365268609985f3934200ba214c5f30bda10a420b4ab980c20a5a51ac06514691de63bc801e956f120c55ac065092d2ace13d8752943701943aaca1b0b0d1d4e3aa875292f725ec40f4ab186021c12557c065052d2ab62c3897b1091203650785888e3f0cfc38f474791062032198c39d08720f2a197c33100420cba322c7470c892aae029809a864b0c9c1924aa98cfe06ac2db4aa5954a2a9e323870c954b28b43864aa38e561cbc1a989e2954316d454fc5bb0cfe06b254ec67f0d892a6638686470c922a6254dc5710b3d191638686450c862a660138a97864e1c4254ac46108aa1b12549c3df0b69277633f89dc952309843624a8f8d8e08dc35f4a8d8c12166a545c2c10df12a263808a87941a221a33ac67513a92a1630486a89507283c14e4a8193fa12c2415c881105526c64d884b0904f225c41347eb93da21121a4c02f06921e2c43287ea94af15cc36b4447888e295a3c7c283061a0a9a3b1c02f0ec61e3a53fc2f7059d29f640e888b107129ee18c871294f303641734a778c7e009a191c3230e211ef63b687bc94eb19bc38c47b991021ee2539ca0d108929c61e3859a94a3190c5284a6f8ece1f5a536c767103d29ae32e8a698aba16aa533c55d0cba16b2532c5050e39298e347872a94c30f842da4a5f847e00da52ec5c90de9296e3ea87f094b314f452bc4490e31295615e86f88fab222c3ea4a538a261302423c88b108d294632280268f3f20fc3cf4a4f8dba27a2526c5dd0de9292e1e184a094930d7c11d82e48f43220c3d04a478bc6284a229c71d08a61c6a522c2e90e21290e14182e08f4722143d14a418c3627aa51fc42309d928f625884510e3128ee331871894730c641704a378792009a51ac48309311eee17887048ed31da43dd4a338d9e1f4c44b88729463147c517c42109dd28b632480269457173c514c2c30ded22264458888944f1b742658a258e9e1bd2511c2bd0ded1f763b687dc9443132c4fa4325864a009a50fc76b104528763a186f894371264425c84b10de208250cc2991046285e41f87da942b222c40e4a13857e1bea508c58b141f26ec3ec4a0d912e2252505c2cd0fbf1dbc3ef4a0987c227da4ffc02f13fe1e1a503c5c30de928163aa87a10195280e26b86f494030f4425884530b5527fe3ac87a3019527f64158881113527ee15e874d0ded27e63c4880990fe20224fbc4c7098527d63a586f493e71b8c1f084cd098527c63d387c390ca1f0a4f7c27705ee0a524f6c89710a127ae2ae8588863f0c8418f802693d3132426049e7871e109c20b83b5101a220c3ff49e58b3e16742208641004d278e23289d693c307c430349df8abe182c2f649dd8cfa00da4edc6db0dad27662af86110bd5216e443889710b5275e121803693ab1b6439c872a939b15d44e649d3887613b24e8c43b0e19273e16a84e8939b15dc00649cb81ae00da4e4c35706aa00da4e3c5770dad215e437885692ff25fc00249c580b2125a294c6e106ae14a439949c385c2270609284e8937f00344dec0d909d126ee3b4884a936326c441349b98a4e26de2928036936b1b7c2bc86d693671d5c00249b18ede206a4c8c00502f626424d7c31d131926b614489ab851600324d4c6010c0e08544d3c43b004d269620e80269347036400649a18f0e267e00f87590ef526761208036933719642d649998eaa017c3a9c7530009265e2bf84230c0926562bf85810019264e0028991803e1d4c4418778931f1b6439a872a931b18ec31c8026931710844c4c52509cd261e30d898586021c0a4c1c3e1097d0f5e1eb8981883e0e9a4bfc02f0eae22143c3497d8f0e00ba4bdc7010ecf1d9c4464979873e0e742ff497783020aaa4bac0f3004d) (ReplayFast.packedGroup 6 0x31a626b84a298cf19cc2da4c658f9e2282631c4f509e2267a626c277189931861c883b49433019450c8ab498bf1be44798c5d858a229a62dc9210b86248a62cc4c90dba1bd262bc1370a7d31560d0819f12fd314e175829698a3167c2cd82130325313e12a8364989b0bcc625c1750529204612a8810985f120c44d889f103e20ac61787a8989320f429b4c4794ca2f44622c76d1141310e12a82b306c9310616286fc81bf0a5c1678bd106ce037c01e8101187f032c03487910f4930f62b286670fc230ee44c8718987315c42e186db0b6930de3df87530ad6077a61ac347068a17ca619c5c90ded114636d845098530ac414b49f989b630a2228c5cd0de90f561a2871908a227e41ea4c318aba157c4888685122530be41e84b1100e14da616c3b5000b00144024807872e111424b849500be10ac4034c2b84ee1f82614c2c50df1309e36c872e984b1c3438883271319201e1da87ff100e1d4c2b483d498470d1459e4c218fc2226260fc137183b1d843d7444b88960f5460dc0051015306613b8a150faa1f8414c8b3b0ac2158c033805f05e61d4c3bc8c1789e20ec424a4c158f5604da43ac2eb10e9078e0f1860298271164231840e982307c453b4c0f88de11b42f94c0d80fa0c841544c0b873a13b2604c8ff0c2223ea603c119028d30165de85fe980700d422f8607106607ca600c46308be0e9a5ffc12301392ff623183e8959315945644bfb91e22fe65b3871c97df2fbc5fbc96d0c22257a5fac90115b623fa5f9c6590bd52fc608f80da97df25b45f5895e97db2d1c308858697d7157c2c3488b911625a4308895a97d3119c34d8be7806214aa5f2c58117c70a1436b4be18afe1b5a5efc3b908112f76091809e97b715ec2da4aa5850a1b5c0b082a6912f230415c88a69117183430d8958910b23ec43e88d8840709b410782030c0121fe1ce83bd10fd220e58587010c362392440c2f70c3621f4537870290ff17fc4198654901f0574407487d82f227ba43dc2ab055208440ca487989ae21de2e686fa90eb09dc159887382f20a52437c423074d219626b88438bae1bea419c5ff0412181a408c13505720db2407c20503251ff60bb89ea8fdb1d24552401f8fda007a002c7ed00091dde3f68776805f20cc017475f90661d7a3fdc83310211e6641987988eff21943bf476190ca1d823aec8650eb90a0643f82808eb721fc3ad47b190fe1ec23c8c87f0f211dd643f87748adf22142b747e7910a203a3e0c8850f811efe44187be8f5322043d447e1911621d21ccc88b07311f4644587e08f1b225c3c64113912e044a3e7c7fb0fcd08be437822e8d9f21f436747c790f61b3a3d4c8770d9d1e3643986ce8f1721e4367456f908615ba1ccc7fd07310a063e782808f071f44140422f8f8e08ba089c7a9022500be3c6802e8eff1e2c017401f8f06007a3bec77d003d1d863bf801e800b1d84002475f8ebe00123aec75d00091d6e3ad800493c316044f04b418aba2d02578c05515e12f0e2b98bc2973b0b1c5ce4a298bb228a25c9c2c7172528e61418a38955315f45544bd98bae2e125ccc20517310d7636e835c973f1d0c5cf4bd7857a1e3a504c6e314112d0e21c8b4297ab176437d4bd38302062c0fa4bd1826a0ad41b34bcf804a0cda5e6c42109cd2f2e0ea815b03652f2644a871a978f119c22c86c486270c4c388486190de21825d9c015018929863718a60945717dc27647d791021f5a42ec88b10b91e1e07883848ef71b6c5154619976a19ac0178787110a1dec5d986190c2e007a5e2c3c50b412f0e31a85ff0872166a5e0c11f05c12efe02d80a8977b18bc3188026977726343874bb983d20b7a3c2c785005d2ede10481f4976b13e4184870497671c0c3808309060e13dc00f4bb18a161c72030c06106120a5a5d7c0ed052d1e0600f88330f012eb6306870297571b0421f86c4975304641c44ba7911220a25d2c6dd099e1be25d1ca8716211d5e3ab8004900721fc4014ba180b20a5a400c88510012e7e189870e973b178c27186fc9737178c37b4b9982ba06625cbc16502c60b7a5cac8950d4d2e4e00a84e301852e4627186fa971f1a143994b8d8cce1c625c5c1f105bd2e261ec84c2970f0a0c16f4b858dba2ba25c1c6dd0df52e061dd859a96ff0ba41c14b7d87b212fa5bdc5210e652dce36e8b7296f30454078814696ef177c37b4b758bb21bda433c61b16dd2146433885096e7178c5744b718bc61bea5b7c6a70e062db6444886896d70f142cd4a7785ce0b7c07a89a88c9b190453b464b8c96009432648079106201a5b4c71b16cf0cfc4794b65804600843274b638e2227a627484e7042a03d44e8802686bb048409289e886b70d74018835a81cf223441d84f901ce1c125b0c50f0e392ca63658b290e352d7e281853d088a12c25aec023004a0cb25adc91305e224925acc5df15ad21d643a86ce96af060c2ce4b558d060d543964b538dba13345264b518ba616825a7c27711e12d3615988f2969713242514a0f82f2283c5774b498012002c58f4b478aba157c4b04b4581ea13b23c2c8830f09283e507829496870e742124b418b561fac2c34b3f81f6294240ec6cf103a12c259ec02f011e1e2c4328796967709dc14a484b892a212c2c54b3981462b5259bc6d90e721bd259ac6110e011ab612a86ac8ed701943b588909667)) (q (ReplayFast.packedGroup 6 0x10429f87a9181e159412d8011034514c617b87d7167605bc13b8297189a0cfc1a2834716162ed438184f719aa1de44cf87610f7e1eb43c9813700d201043c287a90a12024416887e50f9e20f44508a588123179c0ef40038fc6223444d8cdd0fb21f4c3ed87690f3e15bc58584f705ee1c0c5da80910e32000c53a866311ea240447e84d714b9000e1a283470efe25f43d3800281230d141a382770a121414298877f12fa1e9c3cb899f03f60b440658091177d15be66e87d90ed21f4c4468b0b09ee0bdc3818bb511361f8c19f8345068e1eac66f8cd10e32000e58584f705ee1c0c5da8345068e09dc4cf861902ea07ec31381fd05a2032c024800100061e342d3856e99bf0d141a3827705ee14042848cdf12f933764468cdc99c70f1c2d0466b8cd6077a2f4c77f12fa1e4c63d8069008200f43d485e905a13386333825b0347068c0df4cdf933e07ec65382d099bb226c3f18b0b09ee2ed41a2834704ee0bdc59d8c4d19aa05bc4cf878105a225f43e2850903be186438c4cdb878e128266ccb3b189a05bc4c940438916010c2594cd7878212822d3c5a70379335613b8c4d052e1d8401e87a70195334e5d084a299a3226c41d87ad19a225f23d5c89b10761e9c3d0877f0f561424668c447026e14f21d5c3ab1209331e08285388757093c1d58cc711f1333e13b888d110e1f5c3d487df059e0b340ac85e903be00640ba80cb199b017c14d4ccb84ee0bdc6648453113622643eb88890fa231fc6268b0b059e13ec66187a10ef1332613b82f70efe1e143d38cc916161c0c27d84fd0ef2282e62681fb14161f4a664c277111a221c3eb87df19860b3a663c4f31616221c506871d0a12142c38d82f704ee1f7c1668227059e22343eb881f18461dfc4be87a70196019c14d849702a23272662c0670535330e13b8c7f052e017c0654cc180ce32fe14d849702de3272611c48700be125a1d5c24f075623e251ec50d14792a062868a8114e90eae4608b6707560adc2798b0b05ee229c4438a0d112220f41cb888d10561f5c40f8277197e05e414d805f174a14142418c23096532fe5d28505090614dc25888070f1932f64538b67174b2e9447b44498a721c6429b812708920e141c48785041a1eac19a80dd026d0eae2798b0b112220f44438a0d111a1f5c40f8345068e09dc17b8b3b18fe313414b816f00be0eac1cbc509072d0eae3c283ab12f9093e12788d898d71c343888c6b13d132ee36d85be997323ac32e88e6996f23a432d88ea996b172c53043ab8ef20eac3ab4cb3882e32c63f3897c995f158c2b08756995b1414642424f91f2093c4814ca198c62ad464ec485090e1d5a048c043012132561d4859e98eb15cc2ce4c7182c607ca611c3471845093e638824f120930de1758c889833138c6484a45890625221eac82315a908ae110822b03790eae24283ab09290e5e2238536849f230412782b311e631d413b88c1186e0adc64a870d193a30644228827141a1c741a38a45090612c43c685a5072e0f52522ca970c8a2634522865b11ee2e9445c4c3798ea1c3438c889b109230dc64ac179192930de64a8c198c122a5c2c4855f131a23fa522c943174a22da127c8c1186e093c5228c190a021c5c13b871105d22cec3e987df059e031c27589d1064930663868c9d0e1a30643228a97131a2fd260cc609113622644248c18948b230461b824f04ee32842808717148a1f8c38882e919570b3c653c0c709d13286460824f194e291444d871d067e32ac650892099571c441748b3b0fa6209c4608a4511361c7419f83470c1209dc50789231952247424184b10f1a15841ea4ca9899a1142653c2cb0e1e0ba459d87d3193f28345fd424f82f2327c1278c7517f1329632e89229947032c4f881de994318cc31e892515b6249a64cc92118b6174c32e8926849f05e464f824f068e326264fc70d193b2a5c54c8645131a256c32d8958849f22843b688990fa2226c12788f29937249432d89269923175c37a4a458fae291261bcc7511821c6444d87d7189a324461b8a44974b0b145d24c198b121b2460c4c37868e1c64014889b0fae313463f8277113e20f444c87d102de1c441748297059e0b3402f81010a7213c42478779186e1ea264cc8a10eda320c4794c9191821c6444d87d718fe32645b38c91148b291459d4c918e3205e43868711064e324264cc8c10e32226c44c87d111421db412787d718fe09dc38882e9052e0b3c02f806501961e9c3d087ab026e227c41e876109e214e264bc4e308a1325654c88fa992322744368c90992713342084c918c12294454c895b191f1a9c352824b181d093e3eb8c7f04ee0cfc175836516760a5c16782cd0492093c0b7805f019632363d287a70f86077c3ad8c8b890a15ac3d44c8980ca2f4452d8296990f26340f3c58103ce1802642c4830965320e175812d06cd320624187a898ff09dc17a8067052d31f614b80e1059d31ee3d187c103be0b4401e80ca98f315c42e0859c98ef187423786a498eb14044f44c7382f2163a635c327064a274422084ed18d6129a638cc711205037e450876d11321f4444d87d704ee0cfc17580de98e331c447a49ff844e27fa4f4c71113d21c3261fc03d187d31c61658b6298df117c5a14c6d94ca319663282ce96c71c44386821516c631a407d802713a213b4635c04d17e1) (ReplayFast.packedGroup 6 0x10e001874d06c609243f28c491136226444e889f0fae20ac42a88890fa221b441e890118ba0bdc381861b0c462c2c27b8bb5091a09dc2248101059e04242518059053606e40dd816f105e19742d785ad0d56159c236877d10121d6c02183d2905f336467986fa88930bdc3818623161613dc5da8277068e0d14224825b0946303c02c8297053606ec3558663105d11261a28347133e112267bc2d102de077a67ac4f709460164020899e99e7175c47d482f85ee2c2c5da882e99b31b6c47e4c4998ba1d3448087190cba21e447e47e580061d3412482f704ee0adc03087e5113622643eb88890fa227bc14b8c4d16160404381816f00b2016c27b8347068a2d2c66a877905a21efc04881df0fc218344a2848919b11f9612480030e9a1c6438e890115b6198c3f287d719e51f9615b89ef02de313417b8277052e0d141a380610f56303c6788c7b09ee31243f24cf3868a0d1c13b82b700c20bdc4468b0b105f1c0c3c284f70c461de2179c2b5105d0926460800305e609244814b83899e2e0a661c2c510ef1b6c43b4ca3879a323624184b097f3173453042498e861cfc5fc889b113222843e8876d0492321c479487789c621da124c7d704ee24dc493833f05d60acc6418365052e2cec16782cd189a092401e816f191a330a5fcc27712022fe428588f3067e0bac15982550e360d94332865b0fe61fc43eb87d1189a0a5c59d82cf059a00f4070816f1945260e266898290f31b6c43c4cf1856e27fc626899e990f0cfc621c2eb188531f619f871c85e7240c678848d00061d0c17980df0e350bce0018743091a0b2c32b82f318fa037e06f88f298fb1c74532850104b6139c27484a3094210e41ce8cbd00f201bc4ba80db006600346438b4285e7000c3a188f3091a037c63e871d018e1404274404184ee0bcc0204cf18006240c3a18b6699df135c66d4ced969632f42744cdf99be139a60ec62b0b3504de29c8537020604dc2378c1c99d70cfc674c2eb17a1037e15980de99cf160436b4ce5823e015a670ccbd09d9337e08f84ec99bb04dc3bf87ae99a314f42168538997b03cc026807e98fb09dc1758bd1059e1f443f84c57819e003260fc98d0e252ebe13b8bae982b17145304c0b8c661c4a5d7c2f5175d2efe09b8c0f0a792ae621a899e94b325f4505c7c103bd27fe13b82f5157120be13b8c368f9b075c30047b5981e315a3d6c2f90e0607ec16647ab868e0d144be47a58c4e1ff23cac33f0f25000e00188d8885f1c741a283470e0a1c0429b839705f210bc2f9479385e219b609a83668bcf028c29c40e5872e14e43c280e51829000e001890487570444281897c8217042c66a4003800623e21cac27705ee2c2c38184350bce093c07180ed059e0a5c3eb87e2849f13fc3b0882e80070eac1278003118209dc17b88f5072a0ac415b866d0e3a226c44c87d710561f4416782cd1112075c063827705ee2c2c5da870309ee07ec08486f90946128436886d30db61b7460588a700b201bc27484ed0536003422f816d0a5605ac01881b08213042412d466d8a0a096c335c6f90dba23da1cac4b70729040625b81008bd317a425bc27705ee19aa1cac27705ee040444688870fae1f7c5068297059e1c7401e850b01961e943c8861900d1040613b82f716161c0c27b85e70bd21c7444d8899113e1f5c3e8883d16760b3c166899f0ef205bc66a88170f7e00a4015810103be1834239853c82131de43b0877d0f421e4c021806901960a6c084816f096e12cc1ca875a8cd72ed444688870fae1f7c63e4061976a29bc03046198a12142c13b82f70bd2223444387d70fbe283414b82cf059a1c6c02d89fe8bd31424285827705ee2c2c38184f70bce267c3c0897d10c617a438d889b11321f5c3e88cd5059d17a613b82f70cda089c33282cd0c521f8c3eb887c8bcf09dc505400380062302298c891107a14e2224c7950f5a25f409b8530808f12dc2588047011d000e1d5824f000623d419f82b705620d141a3833904ee0bdc37f82cb16ce229c26d89f9174a1bf436d850511fa179c446888711221f5c506883d14ea11244be84f709f2267c251817500b20a6a2f3c505056e229c26d8345068e09dc17b8b0b176a13dc25180590bce1c6444d87d710aa0a6c0ba81b9133e16bc1e8897c8bcf19742d3c5dd120115be01d848b096515ae4cf81a312f914c629e8b5f088a122c04784b6814f1dfc2f48793000201a2020c1750535000e001804105ee09dc3eb829700b6018459d816f189a1ee41a283470a62223c443889110c21f7c506883d082a1c640538cd50ef20b443df866b0f09029e38c833f068a0d1c13b82f709ee0e5c29c8537005e25f40538c0f0f6a1f346708c7a882b0d141a3827705ee142438b878912fa1d6c4cf8c7b082a185c2b585ea8a630bdc13b87d7052e016c030805910fa313459d8345068e2c2c38184f719aa1de43c08cd90f0a218c284853105a21f3c45087190c32198c31445318fae018427b87790f7e05bc04887a9091223d45a588f680831f5c17b8277052e14c4448883d008213e407285390a0a32f212dc4c909b622ba020c531112220f44438a0d0fbe1f5c626833f068a0d1c02081a38a120e5c22384f7183e14f2020c2f70fae2cec0b78277052e31343dc877f005e1e244be87930f5e1ed43e68775133e31ec034813709ee))) (q (q (ReplayFast.packedGroup 6 0x186c44688870fbe21240bc85890ac231cc3eb8277053625f44008caf00ba029c00e83b2808f0bdc381861b0c1a188417c8b0b01be0d141a3804709fa33f40d187610f021e9c3e286630e32227443688990fa2226c42a8c6104ee038441781df05a2032c02f829b037206ec2d784450d55011e63082770a5a093c07680e301c2197438c889b11321f5c42a87d1053620bc168804714b1038666c82b70562038462f4047837606e40b782b70562318413b86630e32226c44c889d105621543e8886d05a21aac0ef84450f8a16bc3cc8cd9008e19ac070c6fb0e9e316a06fc345068e0bdc13b80df111a221c3eb87df141a27bc14b8c4d0e322b6c0b7866312fa1f040ef82d101c231ea06fc2f70e0618343108b0b05f20d146328c350cc61c6444d88990fae1f4406f4c65868a0d1c13b8baf01c61f643e987690fbe283416887190cc61a8c52c816f02a606f23f2c2f704ee332c66a8c651999186617b82770fbe28341678ccd08a6186217acc350fca0bd23d1c7ab04ee330461a401b8f4609dc00d842b0936017c63d80cb02b20b42678c62119e1340658582f919fb13f427d8c3499e3183406f4aaf8f9e224a020c04111811f1e50f87c68fdb0ad4557404184ee1dfc3f68cf119fa25bc494833f05d60acc0204cfd89ba33f267fc33f189d19ae158866a99fb1d0428082cb0aa61c3438880f919f708541964cf199e2240a67cc74f19ef050c2a9424b92fa1eac1254cf58fb226ec5894cf189ba1d3c280870d0e22153c21f8324940f1b6c50347ed8fda24044798c61856631823f6c77f1202240c3f68cf117ea226c4248cf111fe23ec589c179162533c63a78c2499bb182c47f4cdb8e322b6c32e89608fdb1d3c54b87ec95772aec5398ada80830104627478b93761e2a667c86d0d4933361a286650e3528b63238a2c999315943f04cc5803e206217ac27705ea331265fc3b10c3a31ca60ac57118290066086801898c30cfc6278c450e3901063f987f10fde1f5c3e88a0d189a2cec16780410599313e1758c4e9893248c263891c987f134466d4bbf8db6172437d4a6f85721e52125c665049629ba5dac4f905f61c1217cc2f9169b188c3814b399056207c59c8c84836f299c30d81b713d5179e40f882b107a2b542f38c8496370be43814a6f96361c6a505c2b9026a0daa432c61f0d4d20be2b4819f0b591dfe3bf88d88cdb0cfc33648098a622c2a219c46f08661a923dac55d12cd1ebe02c84a28eff000c48246a9913222241ca4619821a3322048c159012117a63eb8296896f22243e88b0b0e061eb41678621082b038c1274003800623e2124c4fb09fa1f0c61a422782f2333465741d989c6210a06fc7810f8a0bdc13b80de83470bdc3e987dd141a224c38c8b0b0e06198c27d84fd0c4630d2020c4530e3605bc0868227003325f432d8a0a8007230412482f704ee000c00c804111ea13cc58588870fbe2834167871d005f114c38d810d04ee221c3ef82cd044e0b3c44687d7005e1dfc4be87c50f4e333c2438c9d019605bc662410b8bae1672080ca6f161501060208b6680c30adc55740418e9a0104030825b11ea240413b82f7161622343eb88870fbe207c2848345068e1eac3c487a3197e017c03380cb05a204040ec8c9d0eb61ea41c8849482032c2c1a380670a120d143bf87af112220f419f87b481cb29bc14b406184ee0adc03082f7082a09dc15b80610e2e142427b84f30a5e1aa449b40418202042c448883d110e283444687d7067e0d141a381a30082039412dc4f311e9068e0858891107a221c506871904ee0bdc44687d704b623d40d1801b00ce0a6c0b78179096e0e5c3d544b7903e200464e87a918c2126a0d1c33f068a0d1c0d18cdd0a71096e27c825a88931eac63d8c8b0ead096e27b84f3186a198c49b410b867e0d141a382f716162ed438184f709e624dc3118c350ec2198c3d78719113e20f45df4101868a0d1c17b8277056e0184080888d110e1f5c3ef8a0d13de0a5c626871902de019449b8adb0cc631ec3d5410184ee0adc030834505ee2c2c38184f709e624dc3068623186a1e0433187c50e32226c44c87d70fa2037e4f7810b19ed006612482f704ee123400c80df0a162d9c12d8b4d096e040444688870fae1f7c14b8c3f059d096e13b82b700c2186206fc48d16ce037c38e4043891212c200cc2490006010c3a685e908922404284850b06c60bdc13b825b1616223444387d70fbe283416782cd0e36199432d802f0efe1f143d3856b0196006407081df02de0a6a2b5c001007a01040ef425b8a0a096c284850b05ee09dc27b84f90a5e128c02c856b0e36226c44e87d710da0a5c14d87e583761aaa2b5c2f70cca25f43f28703111a221c44887d7141a20f4020856a8fcb188c4cf44498a0a096c62e890108922c2c44688490fca186c47b86dd10ca23ea3f2c50511ee21e45ec88fd15de23ea3e1c2510c461a9a224c52f09f213dc38b85090f5630d42248cf48bd3142c3a682f704ee0adc03089010fca17a444688870fae1f7c14b89ef189a0b3c166805b02de032c3d387c3141a1c6c332865b03bd1f9615b827700c20bdc3f284159616223444788870fae21843ef829713de313420a47e58e2e09dc15b80610a1213dc29786a98f5630d4678844984a2188c3ec886d0d51105602d816f082904265858afb0a6d) (ReplayFast.packedGroup 6 0x25f40de81fd133d08ae0d0822b0b5905de0bb829982e2264a077c483093205e468283af05320a74365827b01de16243ad82010ef934160b982790531340e2ee8cf89a0313742284cff8bbe1bf2080c10113dd33f6342872c8e6f1cdc3964cf989ba1bd267bc2fd02f60a72678c2eb04ee283a66ac50d14e9334e4158cac999f199c38d40a9826a02a2666c4f312fe1b3455a4ccb89a61cec37c4cc7868233061a185f2996b1cf437b4c8b89e62b72641c7430ded31ee2738c6788ce17fa083c68b0a4a1cca082c105020e1c72632c23504dd1ac639986b10e5d318612a830116dd317e44487f0989b0c641564c4b8e9629725d8c2fd18952ebe2798b0a974b13cc5584b2183de181a569c24306bd29660f7835505cd294e18083649337196c38d49918b9e1bea4bfc30100ca13cc14b87d7111a2ac244ac5df059121463a685dd0df903960728702906b06b42db4823835a16fa40cc307169920561c784168fd30dd42a947618a0e331a185c7610fd20c2a405c23704d9200619e8c82868f0d1c5d8442d885610b456e40ef81de03ac56a44df8286137c2a947ef8a2e1cba3a4c7490e211f960f786008fb319cc65a42e3824a047c17147c38e9e29522b0c5610ac61d4a3d3c2c70df11e8e2aa86ed0aa11e6609a8765156d1e3e1a7873d0e5d1e2e611817b02e6019c3b1c3b1075e264a38bc78d110d1aa622f84ec8cd704640a446538a0a2fea30cc62706061c222d7c17b15a5165631b8635004d15b6160856b80f60aa2288c0230042194a25bc5dd082112be1e783d112fd0ca6194832b004d12b65b187110e1a0c6c18e849b8882009a238c0d109d911264468702888f120c032882309310ece23f840e872b0e6c1f442f588fe1562103c6d305c20b9c103833684470b8410382e682a7088c0a981dc85a3290c172823b176d0aee0c7859c84af0c04159817903bd092e2ad802b8056161a124c289001908a62af865b0b0e089e56f81ff908e21a20fcc55f0f162c4a0efc8490fae1624365829483771c7c44a8ade837304640a241b7884e0eca0d1c78b0b0d05f62b182790f5105be0b9899082b315e46334111860e189c381410d8ac609e43f0405d8c36157432e81590e361c64088810d00ba16ac5a08b2110a621542188847111221ac4f587030d4a03bc0ff8779088e1e1202ec65d02b21c6c08687190aba186c0b7886b10d2212444489eb0b0e1c04381843101de07fc02e416f8cba056438c844f0e360434088855d0c361a943c28763102a202c0b785871376223c380842d0a5e11c20b7c44f071a10ac1e9850508e1056632e855d0c36226c44c889d10922154444886d13d6161c53381b70e021c0c35381ff029e10c410e80ef133e1e043e587b304ae26140be405d933e0172086c65d0c3608a410f8a6710a21a9a076c2bb0f1d038608d809a81bf15ec053c57d00190176227811112f9016e02d827b052d011e00a840c808315944cd402f8b2a165c221402b8752128200cc019118100760a881f903bd006e667888e803301043bf80471202006c26e801905620acc15b801d05ee09dc01588870fbe283401782ce8057006415982b1056e00742968b0b05f213ec27e801f133e2064015850f0a1a0382015c0ed11e5007617b82770a5a00ac44c8ccd0e36114c00e81790c361c0c446888710921f5c3ef858905360b3416781590ac2043401e897e803b229c00e88f480570bdc13b84b6803b197466c81a319321bea00cc01d05ee09dc0158019003a18643f787d319fe007458584fd110213ec17b87030c1209dc03089ef052e05b424787e5021a143c16787e30f9e1ea4450855b0e3603b44908c990b3900ae015802d1995007617b82770a5a00741ca8019911a221c3eb87df141a27bc62682cd059e333438d816f00310076354845280371374023890100ba14b406f80a7111a223c43688870fbe283400e86230c421f5c15b87170372143400d82f483732d9c076c8a70e9e2e9200ec7170d4a111c00dc347068a1d8c41a878904ee0bdc3eb871704921eac40f851109061ea400e842b0036126c645856d00be1d6a00ec2f704921f0c3d1401b803a006a053c2f70e06186c05340df8e2e0d1417b82771102029c446888f110e1f5c43687df141a31fc4f78297189a05bc02f80df19e21a9206fc345068e111c22440a78a020bdc3818d010c1a14345b3874f19ee1d3c2a9813b11ee23ec47f86dd14a615cc55586d680bb011c02e82b7114e1404053405d808e240417b8277110223d402e833f11ea1c5c1a2850105ee09dc2968b0b0e060be4310860d049e03745d780ed01d2038c3ec87d30fb6215c3ef879f05a2037c28687ab0f82077c0a6815902a61e3425684af094612842d880a919b2229c03781a312420f0400641a38e9e27e206fc8f71696293c025807f014f33e45b3405d911a1f5c669404789ba0bdc13b852d1202011c38e889b11321f5c44487d116161c0c17c82cd059e188430680e30ec21e044cf87a70f8a205c02e80a701be077c01480e188e2092a06fc7d702de056414d848f0f51029e015802d0ad6032a02ec0e30a5a093a023c901008e01744438a0d0e32198c13b82f7111a1f5c4248345068e25f405381790c36089c2c440a7808e221c50687190cba037c63080e080bb221c50687190cc6197406f82b7068a0d1c63082f701c2)) (q (ReplayFast.packedGroup 6 0xaa443d802f063d269628c8de2903b05940af81ce8d77120c40e46b786a61cb224dc035004e108424d82710c96085a24dc6bb0d6e085a0fecb4b1a5203ec24d410589d2139c06889a481d30c043f9888d1136294c1b38985156207f408280e9157138ae2718a8a9c530d9452d82949c4f1d345a94e258dba132425f4bb986362ee20dcc5590372153a711c4d70bba2cda710c2bd03f5320e36d85cd1905282e12a8a0a9c3f06041534e1d8e221c3432183288813005c20441ed83da00da70dc6910e593866188830f004d385e3898e15863a0c6c0134e138e221c3418e8a2c8e8b1d146914e1183ca0b7a707c467006d379e16d8de69c1b19dc33c803689b301bc26c430b84020c2a2e5c5cb0cfa0f7c2dc4d558abe35520ccc2110331016e15a805a9c17149c01b4e09831e0aec2cf84411a79381e25e8bfe9c0b1d2c5a94e03842a084c1574e018f2a317c6b14dff89e62cd26fec12d0a0e14c26fdc5cd0816101c27180169bf326343004df788c2139a6fac04b013537ce1aa82df047a1cca5e0c125178137c636986d50b762f6c6f7c241035937b63908ae71add37ae30285ff047a07ca432c25310c937a62ff86030b02379e11d81f29a4334843864c258e8630926f2c213004d264636d8990965b1b645964cff85861d3467f4ce58daa048c6724de3883a009c06684e89bc31b6c2e785b69bbf1a443994daf823636ba6eec1251ba5376e2e085b69bb317142db4dd781a20b922f0c5e11a89375600a80c49ba7047427446818d021caa6e8c0150811366e1a98d9a81d713cc28284831136226444f881f1056222441e8add15aa12c438087051a120ec407583d10c4e331257dc6c50d8211ac3048afb0a6d373e0e5801697670b1c5d94dcd8efe236a6e5c05d11d5372659c85389b8f236c6e2cb15150e358a6e1c1a703a132ce26584be93bf2bf459a421b89e62cd4447886113be2764436888d109218442af8aad15861a9435383af08da086c6594dc19ac636fe5438c7c9b7b11fc26e854e9b77248c48f89271242246c48e855d09e6186c6dcc4830e2e1c026dbc90f02f2230a442c885118136d615988c09b67245430d890e9b6301946c44daf80a2036a6ccc72f1b321caa6d6c93311ce25344918ccd116933de4758cf711cd36ae0f582de88ab139c21bc455086e12026d4c33109cd1d9609a8765156902a603282b50151369e0a4814b01ee00540604da581f60cda627c87514b6313a6d1c68b0e553686346872c9b3f090c34b4d9d881a103c21e83ca9b370d4401b4d998242278a6cbc3a90819351e00a81d49a8b00540e94bed91e625fc453480792fe22ba12bc257119d1a5636488068453182c114465386c6194a00cc7150031000e14780028b7b17945f645af8c2a16ba2dcc5bd0b711a4e34980350d290066147801880071c54001487f873e21fa678c55f1a8d2ec61598cf092ff0ad44bf444b85662ec21c9c3930895300e2338c02959f15945674ccb8b0235120fdc6d9199506de1c781b6812307ec0484c71847231c2688c15d1a21038602880e09b2b0acc4404a93952600da6c9c2890dad36463a1870c9b1f141456d4d8d911a179c4484d8b8ba627ea6c4c2f701c9361e17b87029b0b1b7c36b4d83835a059436b4d818b861b6c37d4d7f8e9a31026bec6d90e7a27e26bdc15d0329136626c84a288930c0412b844884b30d9c1b6821f04b1158e2798aac829f158c0a785889af327e452a807e9aef002403f4d7589e61c0257dcafb0e012e9e282848309e612c45d387009ae707f4100836c9ae31dcc0084d6f8aba16b2666c2b5199935b6308855f157e1624174816d054d2f2632d8bc915bd35ae316870c9ad3013c36b487f878221fa182c3051acf13f4382438d849a0e32287c08d0a1e12ca51ec827141a28f26b2c89b1132207c4448a8d0929358e17887029ac302041564d5f8846139a57acaf506c9357612a836c8d471a8c1b44d5b87460fa26acc33917a1355e06c82e49aab18442c440b98172021a662ccc508e5354e40b8472955b186c5564b318c1a2cc26a8c2e90539353e1cf83ca9a9b03642764d4b95ce1c6a546c3a9151a1c022dec6d10b79031606180c50096027a03dc07b094535262078395082120360bc880d10e92e1e18c8b8699fb1b7c67e4d478c1617aa6a2c1f10c0934f615582a701f634f26a1c283054e350618a8317004d34fe142857705560a9c2ce859f01f6110469ec215004d34ee2e78a129a730afc16080169a6f034407e4d3584f6264a699c017081534c615e8c5d156e2362697c5730af223ec02e88fc9a5b148c695c0d509d134a626484a09a4f0174482456b850615aa692c04b0945348e388870d063a2942690c98d06561c4268fc1a90b6d04e63a68d1f070a04e40134d1f8e9a099c1c14d1d898e2824091809a88a70a14110c2870019041638d8453020a08844be46a98d5213a253ec0671a3229f456a4d1b88de13c46844d19826613d429c4d0581f601fa67bc65911d10e3612985f280870e340214ca180ca04d46828cf7015632843b980128f171e2c56a4d178876109268ac20d04dd344e07a80da9a2308140f94d0f81ee0e1a686c2a9055a0afc0ca4d0b8a1e0d0c3904d098a0a14da683c3010e1105be1d883af02dd1ff62ae8177053208ac683444f896a113c259429993d61ff414c4d0798aa) (ReplayFast.packedGroup 6 0x1fa275bc07500e60cbc10b80269d6b0bcc45d4eb392da18344b84eb187760032755c03316863a4a750c27705d60b3a74fc77f1231395601a835886e30dc472a819b1c8a0364746c3b900193a261ce800c9a4b34945044e879b6e236a733c075001929be5378c7c9cbf25ac33389649cab0dc4722811d0e4f2f74743437186623a4c1b88e670e4e395438687250e860d7a393ce6706721c9c2ee8e5f1b51208e2e786db1045397e28083a91cbd399e1b8833106720d5427684e705a61c4c1d485dd0b9a3a824c4c6e50dad0dc61b889888e4f0cc4749872693130cc4749836106621c9e4c4803686e31c9c1b88e6686df0dbc2ac4e678662139c393835b0e4a1c32393c331033613b4273850106720ea42ee87271cbf173474f4bdd809a3a32393c3510a2e148439385cd1206271c1d4888b15e22f741cf800c97bb1b5c13a8dbb11f6068e2c381a3137639cc4478d62936725744b589b312dd175644587028667008c01283328337066c6ee80371cce2f7474485d497bb15dc2cb8ea68bab399c0cd85d51bba00dc1aa8e4505a61c4c5a184e70a020344144834b046a08ec19c83a91cd23aac4e38bdd0bbe3ac44ae897312d625bc38e860b1cbd3ac64458ead0e3a226c44c88491112161c3818eaf92420c044724ead92be23bc4b8892b17de1d9c4c34bdd9206241438e88fb113621245ee4eab8786009c0c282169d531bbc3728aa49ccf066c6ee8e67006d2dbe47988f111fe23041788b6e9d3b09544904a6f988a29ba748c88b1d3a2572733ce671d13160474c4e67806217540038e891c8917560cd8e911cce15dc2cb89c91d4e00dc06b812509d62d0c0f886010b8a175434d4ea7851208fc752c1eb02d53a8e1ab80369ccf3a440cd833907520cc466584e7024a00dc1aa85cd0bba399c750c5011d3f271c48288fb0e3a226c424858711163a764b5860b12dd399e38982d309d9162e4e388fb0b163a74422896b1cce259274ec58b108a283474e8229119d3a7602e8ccf12d108a64b189610452248a748c5d71d213a6e38e871b06e619741bc4e99848608ec3004e9180160f2c19880231d213a5e46b897312be259c48c896d125625c412a865905e2219a74ac8c11416229a748ce911d27049408e84ea9d23001c06d84ec9d1f3a2c3bf8919121e244402e89149d1b03cc06d4e8b8efe245a733ca0d199d066e733819b0066001c3548e8981b603cc743c40109453a1613b8a7e9ccf399c2bb859702152dbe12a86590c1a2dba741c0c1018603dc0424e81929a244449188e719d222d273fc915124e23ac4a882f3117139f647a8e7b890623da73cc9370906251273bc9350aca24ca73ac93711d628d445c4e739216120c4844e7188020fbc25f4e67833600d4019800b000e0f2c198802301b6399c1b04e6d8b0e1c0472bce5712610dc638983710e19399e29284ea833717740cd4cdb806a00cc1af4bdd938e137e2c585bd11d205e4468449b92b2199c4ab419b851200d435482db1cd2066c2bb859704e31764733419b8512066c73486a905a61c4c06882db0936001c1d484df0a02147c22f8ccb0802100c2f183c30946009c138816d12062404445890517ba336a70fc2bf1c3d163e15f82a689bf0a240cd8e690d520b4c38980d105b6126c01a8033000e0ea427384130832117421080271c4a100420185e3094609c40b68161030a1b5c03f86e506be240c26f8e6d1202271c445890519b6226c44c884910ba163c4ac865b0bd539b61b98e6d1cdf25cc4a3850512a539b6482837900ba396672c893e86f32534282894086e725c44a2850512a109c601a8033042e09c41b9837917ae031403f4e698afa276a0cdc5d7033539866228a0a8337126c00583a907960cc40118025087a100420183ef0b9a178c0cd8e60968f25bc4b9894712d625744a9860b0b0e286e5398d8e938f2d1c4ac856512ad066e28a851f0a02332c19c84ed05b60b4c50d816d033629ec481888b138e398c38e8bdd913621242c788fa943714041448035000e39a42ad871317ba02041568e6d11da25bc4a3896b12ba24e445d860b0906286a5eec03500660d7c5ee8bd7058a02140604e6d91160ce44e38e630e3a226c735c8490b0e23ea734c2891ccf06c40b54e6599b6398e4a48955191624ea730cccb0d2611a272fca730b0d39764bf88b29cb713cc47c4e598a0a252a72bc4f31295271e40d8821141a26ec38e8bee89370a2436c89c70a4a395c36c834f05121aa416d82d301a2139c36b841908c2058439585e30935395e72a84191c2d395627582d30e25394e4c2870112363946279891e94c71b7c5314e4f8dc6130a726c523006d3016013841d1809392e14186010c5e2ef46ebcd411bad046e08d8051013d39262af81a29c8f008c01283348cd3068433485ac989b0a0c6264e458d52390e5a184ec9c831aa42768b43094d370e0c08dc29c7f114c36b4e3d8daa0aaa696c3e707ca00dc69680df17c600322e3c5710b8e16da55cc3e1157138ee198840a98c318346304e399626182c1134aaf85ee361c55782ce8e6f1a0c39b4e3785e622d271ac3e500190d9e180836693af119c09289d684d71b1435f820f04d538ce12a8b6e9c630f9c01b43218642051a717c017081d38b60e981d1041609ba6f1c02707921282136c20b04d92ae62e885b894a71354251402f8556)))) (q (q (q (ReplayFast.packedGroup 6 0x234c475817902012216441888d0fae2212358c5d714aa3bfc1d485e30d62245c4ae8f9912c91ac60cd8a550bae178c20086b11dfe0ea425180591422243c4618e871222245446d890714820c041598a82942328444b18957119e248c6ca88e694233cac4ad88d3124e28444754f2b91b223ec2ae861b1e551ac636c87390d621cb429385250d0600da79dcf0b05513cde0b0887a9dff100436c8eff1cd7128c5f28e669c8f1cb439785250a4e128c7858f3f1e752dbe5b788fc94ab066c3f786d90752175c1e5833107de008c01284010bba178c7768e6b0e7a2954397872d1c8e149c4058383070e0b140a34e6b9e6e3e547cb8931127224cc73589369f2f3e5c4ae896511aa251c476855d02f2212e241884a9f2f3df4446881f15ba24fc4a08e6b12893cde3f78f631f2a3cdc4988939126624dc463891b11be186c5d84f379e6e3e147cb84f312ba3e6646a892911da28462ae8179142221d27cbc9531296232c4718d95123d3e5619980231f0200947c98f0b055a05846864f938db21b5a7c8c8690d4d3e3e7c086d69f1b3cdc4994f8b9e82251a7c4c9031f0f396c47a4f8592de13cc4a84f379e6e25927c1c2ad054e0b040404f8189da337c59247ef8db21cec3f74dbf9b7e1eea7bfc7bb150e2c527bec7051d8e236c55889069ef73b1c7a288da9ef31c143808b5b0c1a24543dd89269eef2da44784f7598fa329438c4f73962a237226ac4d500f53dc64b58943129e322c49a4f6f8e3a3c043338f609edb36bc2744f6b922a00644754f69922600644744f67941a3b9e77387189ecb199c47f4f63922e243427989089ec3244419f8922948b291449d4f5f9e661c6278bcacd11f13b7e78b8b151dbe24327aec689006d3d6e00c88d89eb301e42514a5380f2294a63dc42118f5097612e82169da707b47694c678842319a652cca5124d3d5e5068f551e6624127aac71912093d4e07a8b249ea3164436b4f4f884214542734ed38c0226747694f4d923624a448f8c8b12393d2e27484ed0a4a2d0a408c8ad118e204448d4f49925e24f44718a3511613d1e4858f4116153d1618089069e871cbc7a1872c8f0f03d43c34d0f81f6343a7a1c68d13713d0649e84f312593cfe34680369e7b3cd401b4f3b96863c7c29287309d3b3a744664f398a32036a79bc4f312993c364988f0d12713cd62ff823d0c093cce47e8b0f8cba24023dac95f0f6a2c3a798c3cb0662008c01284ed19be36bc5f880071bd61b442618be90a56180c01a81f29e5f251c49c88ed146a22ea78ac4e70842128c26c8f1500621a6a796c61b1b0d2e3e36f8b8e81b713ac2a8811501b53cae2c387671b0d3ca60c582a69e4f23ec792c05d12013c8e02e892694e729cc7834f2184be0e0a786c93700ba24ca77fcf0d1dfd3c7e2308b429e3b23dc28288f89e37130c025c04b00193c662c081ed0c013c5e495891d159a247a785c4e71e1613b278ac4e912ea01340f3800c9e27128c027800c80e701cc0064f11969e2362787c943129e3c045324f0d9c8a128c785c11f17b93c2620083fd0a9d3c1e47d88ff18122faa782c90f067e2482781c917067e24a2780c913067e249277fc4e709b200cc5a14de99bd21c1459a8b5a99d3245c4a9892911da33a445d4efd9dfa197432d89609dfb258c33389689df70af415444698a2a11a2778c9c7111a223c42488610b0e25644ad8bf312ad39d61418ef09c1f08ec11a821692f339d44a242db873e0e743028e9912f20b6c27781251c1d3be637184be9def0d544db4b0f92be25c458789729deb1b8c779c9ad0dad3bc614481969ddf268c1724eed8a422c62697c2831a5d3bae74c81e90c021814210869a9dd3332c0064ee791fe199c47e4ee591fe18344804ee39622249a770c1e500193b7e566890a95331d0c54c4edd91ae23bc03088bc9db72b7447b4ed99272120c4a34ed796163b564758b1111d11c9e01987269da705ac0064ed1921224ec00c88de9d9f236417b89089d9b1dfc4784ecb962e0032764cbe500193b1e17b82f111b93ade02b800c9cd715745564de9921e1eec4904d4f9d221c04735888c86e33a441b84bcd968613ba393c03506c108a6467822912ad0dc642388890e0226ca0f1c9bf1d8600320cdc371179a164474c81e303361c9c0928ec31d6134be6a082ac979b37a46ee81e30e4e2f34761819b1d192f366f481e306e2066c121835504763a645e68d4f0daa036420e82e50802128c03980270636177448189051a5e2402393c19b06e2078c4de87269bd3078c1b8833109ce275c6a7c60305b613b25e6c24312f200320f1c37103c6164474c819b179a04946018036979b0dc40f185911d32374c5e680368e4f357c00641e383c637741b083711bba078c4c5803689b31c9c27441e383360dc46a78ddd006a090c11d82351d32078c4bc86d1083a003420083ef07fa13642518bdd00ea012c03984e913ee009c6f4852b0bc6065c10b836f03721d0475b436f8e9e0dba6f4c075046a08ec1a887250e1a3adc2f181969a9f0cc474981e3006e139c60184671a9e00946f441e38486078c6f44ae795ce333a762c9bd1d12139a755ceab06bd3b0e01b845f1a992bce1438af286e3175c1b84ec19d7a241275fc70509e624d45d689369d7b236400c88f09d7709dc5574eb9898a12fc26780e0996f32dc47747e986ee) (ReplayFast.packedGroup 6 0x137e1db84de92f3140401b8467073e0e6c0058823120a0ea479d889b11322124444890307763a444e38e6c92d30ee401741e585060c3415e81e48f0f25a473c8e4912b503b6017839d19be145401b839f0182066c3f784ed01a2177407685e30fde0e7c1d483bb0a0208a436d86d705061e1c5fa8ead12e51e1e748889b1132212444486e512ba1e1c4ad46e58dca2fac474478792b223945f389208453241411483bd91f63c9448140ed8a020ea43a7859701da173c161825f16fe26aa076c3bd01d91b965f58c7311a1079616f8231070503b62cb800b00120794141830d01da0b7c102819483cb165c280800b032e17342cb83a913560edc17481e48b2f165c1df84df9c3207960f28026877b1d3c00484d3077a128c26f81e1004d16463c38bf08ac7343c6bc44df9c3235e436982de87df25ac492894f116e23a45ad8f0117a10c6e36f8e1a84e313cc6df425d9ede1c62103c2d50dad07960f0825c8183337c63d8f3c805f00bc1d4820703ca0ba406084e709d23b1479c89cf08262d0c16b8e69063608442ee803504e23a44778890284e3164413840c183ca081c01783ef033614046378d4d09da337c06882d505ae137c5cf831b0e1a1cd437286ed0dde1cfc4c48f510ab6003473481670d26030428f8037048a178c13940c18636009c1d4809f0786021420180c1120a3bf447d87191136212440f858719ba25e226fc02f03ca081c63784ed05aa337c26f86d90a4a00dc7a88b0905d20ea42b14b098db21ce45aa44df805e07941038c6f09da0b541748f371cd20b5c28083a90bba137c4d5c9c71f0a3bf438c889b1132212444485d51365137e17485910b2e170c0b5819d16110796103802f07de066c38981e51d8a3ce41448e1083cb31bc6a68cdf03ca149400682891b5600da0f2cc6f09da034466f85010752177479b8289172e0b7c0f281eb02d2009c01b846308ce147c28a8cbb0bae3a444e385e307862d1c5f787011cae357426f8845109a283450f8e6489cb3d9438c4207805e3e5410389bd09ce13a408289cf01ae0844210800d0b023b4a103cf95005e066c7cc8207063a0c6c7cb8026840f3e540cd802f1f322e542eb819b005e3e641f7843909ca2c9c1988e190802128c4d580fb040e1b5a7cac02f03362e2c4df819b005e2e2c7ca8b949f33332c2728468964f1b542728b269f2f10e45ca4b8b85122e2a7cac4e513560b827c9c4ed05ae1812234c28908d13e464d682de9f0b257c4b685bd12e52fbe4468887109228345f78f3b9dfa1c62778cef10ba93ce627384e9087203440134f3798de2e5279ac0371e63035c1734f2b85161b5a78ac519006d2e566a6800c95b72b6c32d8b948b7f118c23385be9e130c6c3894f0783ca05aa770cefd15f9216e306885b175935767c2893697cf0c045d646b192d224946ae88d088d307c417343ef8802066c01783ef094601d403e8283078635040138ee105bd0fbe017819b0d62353453d83a917ce0f2c1fe83ef004600942ee85e30b9a11a40068ccb1e0e0ba41868e47938e3a441b885871376211c44788691c8e23544b2896f12d624a432c8ade9e0f0a0c16f815d1f05391e55f8709159723e4279893486e3271c748895712ba256c466892112b2395c32c825506e23e42234cd4d14f60a0c3f78ec9001a332c4e3869308d200dc0f582df05d20c3472382731dfa08a4122819d0b5a240c42988890ba916f656585bc9d93035c28c84ea9d4b0a0c7c94b0991fe23f4480890300822c245d64e4792e6259c4b888d7125625b47598e338cb238ca6cac65b12013586752803681db0a0c18680ed1ac12f9e017819b0d6235345f34d4f8bfe3cd434d4be78b2e0a0c1e28d411a5e0b7c5218ee112e91ac61418439066235042cb82df148634bc06c897503ca3a22017c6b1005e1c343a08be70bc63b325f3c02f0bae1c4c195832908723e0438686ef0bc626247858f371c7900be2e6802e94231dfc7b48f6b121e230c46d89070cb638e2017c5dd005d036e01a8be6805f178c35880db0bae00bc747458b8da61ba47238211055100be200802f0946318401783c30802128c03e802700ea0fbc06d86b11e2a162c36e8be51e35162e0068be903cd036e2ee86b10bc63b0401783c309a6128c0cd807d004e036c15e831f0e9e1f0c1c186d304160a9a06dc02f09a6128c03a807d00f60ff40dc86e51d923182017c02f0bc617746ca402f8bae17342f185dd08020f2c01183ef06621ac401780db0da2139c2768f3115e22fc206dc3a900460cc406d82bd1f023cec1748a550ac73a444818703111a2124783415b92be25cc4b38971127625542ae856281b700940118333142205b40ca815d0c0a271c74b89030b16353c5b38f62805f175c2e685e30bba10041e5802500460cc41fe86b1033600bc19980db142205840ca402f8bc6100415e874f0f863c243698f0b09da00bc0038bf081b70cc41e5802500460ccc1398a11032a05740ad80070c0a3ce406d86930a2a091401b4eff8eda310e48088c1188623ca723c6d30dd20aaa6cac6b11d812c0e48189051eb62c0a630cf0b1c8a2d0c0198bdc9607230c4888919122a236c48389130cba3182541c8f10032241252acf3518f62c0a508cf811e160ab2358ca110b9a1ac2508c7350e191ac60cd86d914aa1004358873d1c8d2216478888512b6)) (q (ReplayFast.packedGroup 6 0xcb407a84e881330fdc7d28099006d27c64f880ca9fb723d446c8ab5114d3f66726841d0bfd3f5e472855d11cd3f566fb8d9e9fa70ccc2124fd1806600c434b4fcf81c213a272ac0331ca92fce6ae8f8d1596139c3068bf29f9b01442744daf8dae057c6d74fcb9e8e23826d7cd2b00192fce20988338aca2fca2a8c8c111fe19646474121884220ca061c1170242030a09fc4e90aa236bc09f80e09b671c043828db30c360bc44934fc98c3624027e3c96312ae3e3430d87009f4f15cc3794b7b88423e9a58fcbbd0de51b863708b7a8f9b0bc444487d11ac60b3430487cc902f205c2584acb959625aa1d2c00900160e9458f4de99bd23d8c72b8acb0c22358c48d8dff123d3cf61aa8f3c9f8b3b1c38144d989b213a45ee84a6818315fc21180c09f8727bc46c4b2b81b22cac5084fc19f0e3df27dfc6d305513d267a486069f7714e47dd473186a6149c3984fbd8d0200da7ddc91f0f7624326f3c06d001935be3928de709dd087642b886d0cc235bc10e86a6826f04dc642499783d23eac4cb4fb980be05ba7dbc7110e1a0c6419484410876306e78584a687a7306c1e94fb58aba3ed24d7c9af0e213ed64f5816f0b0d3ece2418c3a9f63128c7d784a08eef1ddc4024faf997a39127d6c00d1f5707a45084c3b985630ea4bcc979012a00323f1c33f05d609dc3f14a2b81a228ac1324fa986321c427d3c83302093e964bc800c9f4701744a84fa1941a3d7a7cfc0f701f20aa27cec6d316fa114a7cdc8a911561eec45d4f9988f2153a7cbc93700ba24e27cac94500ba251a665c62f199518160ca816102ba1812783c2891e0d0e661e783989f0b3b4c01b800d1ee707bc5084f7184760b827b7c2770f1939063888d6b0e1a294459f80f51c8110262a2814308113d4670c834b070d3d365728f2a9e9315fc0064f3d9822003279cc90d04ee238a79bc8db18fa237278ccbe100191d9e70c8d668b5f16bc3b381109c930ce43048aae842f18c410b46e58a12142c5da8e490ef21b9438d4f01862a062c14182a69de323a417b89129637189c58d4ed38b021bcc01b86791e31341668284a69d873e1c3824ead8afe108c4194dd792221eec4914ccb883a332a302c265083a1812336c0d109dd09961418dd7004d085e18a826503d2062c10b42b9857219b240bcd190a6e267c2228473902e11ca73ac0d9051626f451882e71ce3148c0f78036982316041448c109983332c5c5841d1c3114ee1a08cc088e725f4239812d0a7539b63128e110ece35d23d2c7a50ece386a4bcc57f084625e2732c0f70945110e317841d08f60f0c221406f80de003272ec77f121d3936194871294eb29d461a871c9c932ed461a4e479a820a0c6b3c2e105be03446b34e1b8c4e0c0c381486f8afe21ba0d0c1a10ce235ba0a0c027028210126b3c1e9004d265e4cb800c86130c246b344d189a21282576c3a915da00ba6bdc2051af533061828cc09c230ec43128586902b04cc29f444d889a20526b6c847111235b23fec27b0ff936b60bc8d548aa721742a989d89b5701d42534d579aae302a6bcc4af0b55355e10886330ae60624194841d1bd533767b988da997714642744c7b90c22272639c5670b550fde26283f709812fc603e84a69647315c27447e38fc6226c166871b03ae2c8a5f7c2f704ee0b322c9c593005d0926508824897d707c40064b9f8a0204125bfcefd0e352dbe1878b5b84120b7a5aac6a9006d2d1e24188f4951310946a64a739d8626f2340c5250d01272e14482e7048a272a508c28b1aad273e2098d4c93572a2438d497987b20e9a4b4c4e909ce034420d80268aa7104c27343d787ae0032202c555080a154a3f2c6790fc9202e01b878781ae13a2379c4210cee17fa372c6710f09107e20f80368b2f290c172823b03e9137e14189cd0dad100e108833688030af443d43b7806e035c277439d8dba39c21b8cb67120907de6a082831f05068e36e8cb28337108c006415b91d22ac4492411b94223a7a078c12d12f9021633389de805f00bc004839d073e02f404284e680f7136c03d40bd8e261c342768cdf13120b5468940858bba00bc1ce839f0182002c004819b075202140ad87ef1e96149429385211e162fc46898037004203c40fb83bb0802100c1dc85e30b9a06541db8273138e3a441b88587108e21a44268a1f023606bc05e82450cae3d3426f82ad04ea1e1c0d18adf11a9137e4e38e9106e2161c4268a1f11b23c442cb8f2e876f1b6439e838710161cb2123cebf129e3de45d68d5c84532dbc480415b810a1774280802f073a0e7c060819b07520ee411483bb0b9a056c4818a731e7508a61ce800907520eec1fe85e30b9a13b4114874f17e2164407886f30ab1078628f8e4c832f119c34c40ed8a2a3c52042c0ed005e0e7427680d119be17741cf80c10336065c33584df0a4a148401b83b90bc60eec74880090752100420183b70b9a009c4e383711c8e07842c382e905be213442382831cea287c434811b010a240c10b80bd1b5a091c48086a70cb23dc22cbce53111a212440f86e51e9a3d2472e893089bf065c017839d0bba0e7c06083bb0bc60ea42e68228832f00bc1ce84ed01a2337c0cd89690a4a1cf401b81e50bc6165c005819709bd25a6076802f073a13b40688cdf0bba0e7c060896912f200d429585e30dba165c1cf86d71cea) (ReplayFast.packedGroup 6 0x1d3437e80b509d2139c06381151f16138c5bc890309e6106446f41158e9a1bf408a84e304d22de454a838b071203d408e833514be08440e644199ec609dc27982f7127603241348389067231b205ac74d013227ec15e86fd09d2139c34e841901691a760798fbf08330c7c20e843b08f6106435f86c7046e1a72079c04d01e6020205acfbf016a2f7408e83849d1f0b1c37d49c584ea1b344e282a89d0f12bc2584e7f9cfe23c2403c80712e624ac45e88ef1b6f09dc4bf4807868e09dc3ef8806868f23844768e2911b90a561588e87068e245c4838f7d0602223440f87d7199a22a41638f111b6e0a521a3ce8705621dfc163884b0aba0d1a743c90901920b1c7434c7f94da33324f8c97312523c0c75a4807928e39bc494879911751f7e7be888d0f52120c403891c868f24145b38347117624a417988ec868f2d9c7888f7d1d8e223444387d70f5228343ef8487199e0d1c38d82cd059e23647e18671003a31fc4f84e87927224ec456891b11be3df462f8cea9cff241473f89031fda23dc47980eb0ca539fe49c893b125a246c714c5051b7d380e488896512ce0de46df892294333c44064877f1ce6236c7438a191151045637e84e31e2203243bf8e731186236c74388a9022a2862064c77f12110266064809916c61bb425184e9094203cc017898d18c1026606480991bdb1cd44f44dcd921624b449e891d05e622ba6c7c25511f605e471441f9924207e44624d5d921e230c46d89071c72244a69ecfe5117d101673f89368133175c04c43f78e222a9c1944099819202641fb87410e221c3410a8cc7065a03e42024cc78e220c944e884e687ef178c04c8ecc833f067c1fb484b9242243c472895f1262252c459833f05e50fde3bf891083ff00644af419f8d3e15740cf83f7184a37343bf8e9f121639cc4618e87121a241c32e8505105a0f3c1e8884b05d21c4c3048fe303fe2bba425c2550566141432e884b09ea13c4663484b84aa0acc282865d0aba212c53e83b1198f34f45078e290c3e331a69ec27b04f21c643ad889b0efa187c0ef43f787ee246447788d7148a25b413b81f887ef1a7c6e6877f1ed2242c461890d14362c4a0cfc69f1da102662f188fd01921e8c04c89010646264c0cf86dd07ee133427384bf0742117421280231ed9264e3a084dd0e223e6419443238e860c8a26cc2131c061364153409981921e8c04c8d21184a1d04480819f91e223e447988c1033e241447b87f98cba14140dd419f91f623dc30f861d0aba241447a865d16ce2c5428284831bda20b444d889f033e0f3c41587a9107a32b40228d1913251e8e39f8e1c89b3013c04040c9819223f21feceff11250ade17b88f0822b0adc45340c98bae240c47d85dd0192178c3fc81151d1e135c2ae89010c363c4447883fd11b23f14763888d10922bb457784a5118a01646da80e487fb3c4459682b111b20bdc50788c0822b13441fe87a309d2045426c4b19820623ea3fcc0c90bba1fe436c8d5d0bc60fdc2668b191b321cec39e8903020323ec46c88f10202186c7e2888d109234f26aec0c90bba240c47d8f11120223d430d855d0bc623dc241878d108a236469ecaef1181040648a88d31aba23ac4938179056604023fcc5e30ff12f8e7b589708ff303242ee8ec08f8708fc0d9472792de19744b945fd92b619744af45f98aba23ea2c5c917127225cc4a988bb125223b478182f28803240c02e88fa8193175c064439d8aee2f8a0a0c2bd1659032606485dd09ae0504139c64b041700bc25041af9dfa19644b641418bba04ec01783c30772195410a821315e600341428be50dd234f209dc4d7094104ae18f81139f3e0e12064c5d712060324095811311f504ae2f186dd099a0fdc58c8f9d09ce0f741ec8d990dae1cf4377812b0b023f4c754412b809621ea04cc6dd099a12fc1ec83dd1f3a0fdc1ce8be50dae139c04c81af009617e42fe840106b60914139820b041a0ab2064c903019217740958141027623ea0a0c6d90fde1cec7ea872a8277178c2ee812b019204ec7928e96827713743a782bd0f863e643698141063e00842c582a704160e0c1c58727028604ec0408bdd00121fe2095c8fb0192137408986d90fde1cec3e1872b0d1a0d6408b84048037006c38041138bba040e79289048193240c2ee8fef1d22032448a891312162424739890f121a3d8c32c821b0e02141c4468891105620f425981030a7103262f188fb0bba363c4828fef1d22271c0648de9111a223c4488893109220f43b688f311ea240410e82f11c21032636c8e91138e1cf46138e2b0e560ce432b88f511f223dc48084f31b722ab4380827f075e0ec4446888711fe230445388490436023414c8507025603240894fef8bc623c447d85dd1b1e15744828fef11ea240430d88f305e2358c433888d1122224c424883d0eda384670888f7026715744248587075e120c3d4827f04fa230447c82990eae095468c813307560da27f7c6d90e7a309c7f3872a9b1f17747934ba392b625644a58e57127e2e8c6c74fed924239646df4eb98dba3ae42744feb826a02aa76fcf0f0cce3b7a24dc49b12bd3fa649a866712753f9e3458d9a8e633f443984fb9892e019c7dc4db989e636e2433c24d0cc2219a7f2cadf11b93f8e48a88c315be241a7f0c46108493f7e60584e91fbb084407a80269f4b))) (q (q (ReplayFast.packedGroup 6 0x236422d840b075223dc15b8447856223d42238c5c8d9b091c06480990d9a35fc3ed88fc9aff15cc315859b1d9a2de63a68cff04d20fec36347db848e3c4436687db165324344858e7312322c3e4898a958a0a30f23edc0990192091c36687db09c635fa3edc77f0e9a28a413482c30da2139c2748a9516f22d0c1c5859b01ea1932366c74d0db21b346134247848e240a1eac4e10679091e47888f3048e0f54620890511ea23f45b387db04fa09fc480865d1b8a3dfc59486210c4613f43bc8753079e23da3edcb67161e0bc43ed4dd3920a3bf464acee51b890a76032881f0fae28d464a829c8fb72c5444c87d119550f5604c873b0db233e219ec2c70df903a619f80e886770bac13b8483026a019415a82f30fda0f5419e833b0fa61f6c3ea8827107a1fc45af836d12fa094c63142479206091c47e4dbb9b7615cc6e94e298f52380e2b288fe848f091c4784dbb91e613cc3dd888d1b76207c3158e030b35091e12388f511f213cc47987bb110e283447b86531209374e2798dbb0f7623ca6ddc887141a3b7c482480797e636bc4038b2f9e7219d2403c4f31b76201c2b9862b0d92166c1d48b2e8ceb3b1c48f88e30cea25526ddc4f31efa201c4438565141a3c3c4b64daf916222ac45788bd188b13cc7144bf3925e24b448d893b11be22b419f8b2599d63114532433385820762123c8f11b761b64064809911ea0ccc421845517e634e412380b701762c9264ac16d19292cbe5978f7c964b23646e985730dae3c4419780991b5e13a40638b25019e0a344c5803702be1a342ce8e490e65380e1d48eda9b5f357c2b980991b5e16742ca80cd01f9374e788890111fe23dc47c85650c1a36e25f9c40f08220e542328e550e650cce06486d91b7623d470184e30de2091c1ce83330ae6357c7654333873a02645f984e906661b541438b250046008432884e71d12166a5f9cfd10f9f374c39942479d8e1f3c19c873309d239ec4538247020e3cfa123cf11048e2234447881f0fae218446c8bf3156e1fb448e4e7b81323f4406680d50ae6357c2ca800d0dae057c2ce47cf8f9e3c447638caa8f9f1f3c4498fc09c230b1c0ec4e038db2309c39582431a4d36ee39c8c2713aa1a0c693cdd306b103260648902988313744404ae98dba132c2608cb30e763662400c74f09c23102064c8fb019223f2074c2f104ee03a2081ce7900ba2912064c0c909ba2004574873b02052ba640080990dea240436c8d2694030cc420383a108ba0fa24bfcfc91f8922161e6846b080d2006064880111031d2c23f854e9003137406447df89ba1bf2366c6811b3519d619f80e8882b0ccc27441018f5a105416740c99206040433a80c905620af41618f871109032606486d902021cf404c86f68203240c47e88fb11f219d408086cd057e34e404c87df1b52115464947df91ea13cc478855d11ea23cc6d9890105e2223444788911126186c424883d0eda087470846cd91f623e447e80c90132200433a88f509e636cc446881f109204043ef82750d9a125c02c82ab02da290448047df8cea23d42798db3111a1574248ce7b0f51040633a87df11ea040424888b3121e24844a58db711c9124644088f50562124448689511e72238c458861b1b61040633a87df11020b1c08044918562236478884f30922241c4bf88a889233c442ae8ec716162404446861b0f5203942488aac91030ac4488896312ae239c4ec8881058e233a3efc0c9013220043ef49d9922224cc4a6892311ce36dc45a48018db22ba23efc8f901921b6404c87df122224cc49188e704ee25fc5c888b48fbf19d406486d9013220043ef86cb0aba3f5c6dd897f172222ca3efc6750132032436c880109e63df4448883d111a2154415881f10921f7c36689d9122a243c46d8a410526125a4ecc6cd09e63b1c13b827d04fe23ac47288dd11c21bec2718c8b10ce280445283af026a1d5c29c850712f920064848931125a246c46f89371d8e15744c3827710ce22344488893172221243eb87a9107a1db44568a410912122c15a8bd113fe04d40bd81730eae200460783ab0a791f7e2798f7d111a1ea424188e117221f7a33ac0c90db21ce461386811b36240c0648739184e1b6404c86f705620ce433a89d9058223e46f488930eda23c46ebc8f30f26229a4ecc0c90e72309c4ea868301322cdc26686570cea271c6f48f1106b2276408e841309dd2b164838921124a3b1c56249d9911a223c3d488611902120c49f89d91285320649889d9126931b6640889a955f254c4a5894d1f462552064c0c911f91b964b989471cde3eca2f4c2771b71032648180c916310a567cb8930819323f447c80c91205045617982c7117503262f4811501922abc37284f3052a2362372c6e512752abe36e82c109d229fe26680e1098117a6064869f18da23e4481825b1cfd03a615a80650bd203a208ac11511f11b9648489311236237c13b833f09d2031c53f8aaf0fa21f3c31286271132224c3728c7c98db3e347014a19890631f434ecc2b11310456064811512ca259c7c68f611bae221c5068a650d3a250208ac69d02290cce07982a905560ccc7ee469d81322e1208ac9031f0e032434f8e7e819302643a680b5022a0ac416182c511f2032420cc6dd066b133437a40c98192240c2798a18822b23e408a80990e9a1b7437b41158132) (ReplayFast.packedGroup 6 0x32b468d84f509620f3c45381350a1e022c47d855d0f5209f4257875b049a08743be820106d120964a8891512c624dc73c8945124e22e41b9895b0aba04d463e889b113e207c41587a9107a305c258827d04fe14f45af83cf0eae354a0cfc2af022a018405a82290132067c3ee81371d991f762b986330b3616740b683a9184a264c3ee8a0117e6329465c865d067e38dc4a647dd9212242c48388a911b6019415a8a35104a1f746a88c0a940318cc2b9859b075230945f98b6906e2226c09f881f11b228d4453419f822a018405a82290132280409b8e5d033e2f8a500c2af022a018405a8c250452280442547df84ee1f7c48f891d0a0a3eca500cf1111e20dc45f98e9b027e226c45084830f521db42ae8e809327101448a43fd8ae618cc6ab859c855f04544824137858e138c37d86d10f5618cc2cd859d078a3f7a05ac229022a018404c83fd0e861d0405a82af0dba133c5c184c1097e0b1c16083d907ba04dc08d42af91fa08a404c8061022a0ff43a180b5055e241477e8901132623c45b4889910ba0b040ec86d109ce104c47f88330c122dac72649938132018411483fd0e8202d43d5c4e309ce10dc50042af80c20ff43a081151e2224144c988fd07fa08a408a80610e86241477e8b6911321f441b882af123a23846538ea0855f0ff40308743022a08a44828efd16d2226c78888f5090638a205aca7f11e20454114806107fa1d043a18371120a3a6c48088a10eda2a5404c87ab0e821d0c47988f9114e282c460818f057e02d43858bc5065102d605a82ae8f570dc44828e9b11421db477e8e811c061eaa54aca9514ff13a436e8a7e952b23c4114811500c20ff43a189c7120a3bf45b4889b113a240447a88f711f623f442a8a6b1056120c1e883cf0f5209f413f88a711fe1d5c287860b043a25f24c9c911121a242c7398b0e8f57264c78888f117e60dc43d58b68944f10ec32749d996d2227c41e88f90a0a14e4453813511e5264e49d879512311f7e19f8b150f5731b409f4405924e0cfc2024795929222f4477892b12aa0cec4b8445593261c443868215198e3e921fec9e900c10fbe44b88f2866b1cfc6b540c98e7e0322114c0610e7e27a209fcdcd11c104566f68060819318f438640a191ea236447c8c37114d018604c80c900c21b7405084cb144e1bd437d874b022a0afc09f85731f3a1b5a09fc2291205045603086dd0142132c26080c901321bd43a586fb144e2ba465981150ae61b5c029828d02be167c1f5813e822b0ac408a82c7160504564818f11022a23c477e8c9511e5045649d88ef123222f47598db08143028408a8061066a0e5e16182bd1d990cd636e80990e7a0cd208ac0a100c21b740648099022a34e41fe86f1097e0e5c22a84e719263e741ee8a5716850e5e48180990192018436e80a107fa1bc41f78739022a0b04158839711f90fbe6af83ee872f23d4478890511e623e4279839708331eec62f8794826f04dc27343fd80c2026420c411580c21b740648099099a1bd426084bf07ba0f6408a875109ce04dc2b986d700a600340af81650b3e16741f886090c6e17d4399833918ca073c48188d9068b23c41fe8fc4826f3f345a18425139a04da08ac0610dba133425f83d90192026437a80a10e720fbc1a289171272254c49488ed12e63a2c781811487df13042b9862b0dae1674029815f00190d160508345058e3b321a2c34511e9091e123893a872f22ac45b86671efd0d164ec8345121a2cbc4584345848e13cc7be888d111e221c4488893103e2184506883d0eda0e5c12e83ef0a1615943338cdd068a241c66688a8868b283438d8f6f068a12144be87e7193a076c2144247925623bc4b9891912aa36dc45e40a180c22f6406440618132091c03082bd01421d3c3ef41378876166a05ac0f309d1028648188f70f560264064824700c202d447a82bd0fb602844868bb30da20762050c8fd048e02d447a87ab12021f6c05083630cba3c5c44d8899113e20ac444883d026e23e2245c48b158d28a60c48d3e826f0be42798505176a04da3edc8fd1202197478b889b113e20f445388f91f0e14146e447ab8132091c03082bd0d9a24123b5c18f1c121b3e2cf83bb08a502d604c824700c20af405a86cd8db232d2205c27709062c2c6b2888d1d36335440f87a90f56308c2b385690ead0dd63b58b0a856f22c454a88b6827b259c09e840a80c3091c06482b7120623c41ba8061120a02643a78f5b08b70b0c3ef437580c202643a786d90fde1cac37b83751fce367c22d855480c30264366806111ed1b3640085730c563e9c2cd84dd08fe0e545bc8e2e80c323c447e88f51e222364241809910021d3c17b88a711fe01942b286cf0f1a1f7440d8061053628d4460816d075228a4368859e856f240c06480990d9a0adc3ed85731c922424486890b17662462724c8f701921b3415b87db0ae6091c04c813d11ea332647c8bb3890613cc6b28b299e662b3209ec77f0ae6255449d88ef09e62c2c446881f1cc62adc56a83a9117a01642cd8595027a2a8e2718bb28fb73c443ed8b2912211f6e47b88fd0fb624bc49d88df126e24d47f48acd05ee2a1c5d647db8906102c77e8f17113222246648acb1dad102e4aa8eb312da15946dc42b78d9a091c06480990db21cf4613872b0dee28a455183511fce0b1400b8f110d2e)) (q (ReplayFast.packedGroup 6 0x1448185190a2a145c280813d11ea1d3c1ba8103081604445ce85d703fd04462f1811088171d3c400845b02230bdc13b828f003229145198edc820709dc081878d0fc2221c44c8b0b0612361c08884fb0c3629d44b84375827a0ade64e85dd03b7137423f8cff002e352209ec2770a5a040409e8949123a251c6df833f05d613ec27e8c7d113622643eb87a911121f442438485091e1eb4166829b0efa05443ad413d890609dc14789f10f1a221c7e280370c12049c34e8904824f1d2c2ee847f151d042649087ed1165040613b891b127624e41758dbf067e370463e8435113222243e88100800b014c09388fd0d961404147855d0aca076c0848737000a242c484890d1232243c4898f63185e1c6432e89150ba635fa002c1db02120dd42808005129225144a3865d15fa3d1a002c1db021215741ba828f0efe23d42b485670d96156c28087df000a25543ed8952800b0a3c3bf82b70bb204f44b9872711761c6444d8c2f103e20ac2788f2f195a0ed40458004827b0a3c09e84f308150dd614783318bba1dfc134c74d058609a45e3852b024a2ea215bc95d1cae0dd4459410991e2076c06d85650aba156c280828f0d2a2fa43bf81090f6224fc4a189470bb218cc1988d110c0104260ed828f0d2a1dfc36484450aca157436581090fbe0a3c3bf87951096264c2ec87dd124a253c19d82b682130a3c3bf84450aba14043ef86cb051e28646d781090ce91a560ed855d0d2a032419a89c68d2b0a3c222877f0bbe1f7c147884b100e1f4a222c9090efe1f7c5f941db8aca1b64292852703b61cf434a8717088a1cde54c8c25138d1c5e20289128d2b10144a144458db21cf42228565006e0d44396868d138e25ac5658375183222da222ce77080b202401b41db8a4e14940ed87350db215942ad80370bf223fc1e9c6330d1a3a6439641db91ea140447888f71206157447c81098d920a3c2798f7d0212223440f882b0d2a12c20a7c6d90e6e1242093c8fd00a6140414784051912049c0ed890b129224b44a2865d0e3230ec44d8899113a121c242884910aa22244368fcb128e2a646c8893f0c12299c53586a5029e11141e941db91e223d40938c890a02076a372caef11a5076e24181db184a24040d78c3b1209076e24181db0e2e2544632895483b71c9c37241278a4e149464481db024e242c48a803719421cf436c83510e5a1a34454897b088e2a5c0a3497b9226245c7b1860d12f62ada093cc890a4a149c0ed8ca1024d20261a88da0824f1cf429385250a02049c54b8c07006e111e6c88c2515321cf436c83510e5a08dc1c38325087613b45788d12824f09dc39e86d9178a24f44a38f8b006e22bc17b835100ca2c2c404872d111a049c11b87d718520e220edc73d0db2242401b827706a21cb432b82370d1a076c54c8d91152e24c43048447028e3286162885b89c62cb2223c389070e0ac416182e9141e231a0edc93504ee24bc496893712720bdc42d860d1d7e076c446888f10921ea4430848b10661ffc0db85871262175c22386cc991332244784c9d858a138c4284c898c8a23d447b8bc591f2240c38bc4830e2d2ec6292852715ef00dc36c835109231ce4341872c880b23c4029849111ea0a3c57b877f080a1f7e27180150bc6304c295812302322e4a34ec69d1ee910161478795080a19743ef4af780a6124464485250a4e2bdc4798bb10db2240c39a8c1897631b64481873512022e7413b803711f623045e28bb10672182c396868d11fd2bde24888f511ee23cc57b8900961f0ad44534af7914e0cec47c4a1992a624a44a3896f067622ea248c49111e11cde3158e988923014c47a85010e6e12424f8c929128e28644b9449184ee24145fd849111351f4e4f889528e6f014c64488f5192a1ce429385250db22bdc47986d904ee0bac3e9893d006e22bc39b8339161d1f4e24182eb04ee3dbc3e987ed114d2bde13b8953125222ec01b82eb161e1a0c57b4c958bba138c59b4c8991e223d447b84830e2e23e263ac43f09011ec637f8f8b129236fc48e405f8ef21df43a987b100be0a5c14d82b302fd31b603384f5092d319632e8c3a98bf305c61b899f18c6019c24b4c378c3e05ec4f54bc585d62f12605c7151d352f263058bc8835f1a7c0d74be3856a32825e2c2b31b1d2cbe3718d2c962b0af446c4a2b9456009a587c2b519112a061e88a808813152420445978506165a581c74d1b7929f627a8a7c85a30a0c16841e586960792574c2891ac119a62b28668958f002c6f84a9584ee3622329c2cb0ca529fe3468f3c835f168c0d74a01824a3bda4ecc2851c3d07f610a81fc904b15c46ec444d8dbe377a213c42708990b5616a8f528e2f09dc2798717161510ce21983b48f5711b429b43318c6631d2157c12d0a663a1a146c507025a14e2114c3410ce21c820cfc5051719057e3158fa6822b3df405ac88d00c33c443d440538132018411480b5033e045402983fd0dba133437d84e71a7210dc198841080a708a403080b50132067c08a86dd033e133426086fb09ce10dc0298331192602c47e740538dba15cc319810b0dae014c0af828c833f1d044f44115816a08a40308099033e0ff43d5809900c202d40cf83fd055e04546128229104a23c447e820186e223d447b865d16d222843b6889f107a226c44e89d911e623e441584830a0a) (ReplayFast.packedGroup 6 0x1b44664412b92121d3415e85d31b161bf43688d65033e2b3438e89130cae0ce4315812b07f6166a089c8f70646044c481412b8ba61d3415e89fb0d7e1b4c31f812b0c99044e2ee88f50402014c09e80db06c214ac233845908c61d3415e850113f609a45e386bf0da6099c64e8d33029e11041748113004d080647a874d06460af4029812502320e1417488f71206014c2808c9d029f23e40a0c4f302821c1209ec0530a4a149c09e4141911a22442f388a6827b1cf40a086d9057a00dc1a8872d046e0e241c184e3064102fe029850111b6238446f8483016a23ac05f813d11dd02fe02988db11c202d447588df11c6120c36c85250a4e1cf46cd80370e5a1a344748f11017e2a5c2238147162a216a05fc8df11da1e342798887162102d65d8833080c323f447880610aca157436586c900a6140400280b5017e09bc0a788fb0bae0ff44b6825d1c52226a0a7c05317d215742ad850111ea083c0a78201123e24ac49482718bae2eca100c5650d96156c1b8820112aa253c4a98c7d0f9a2262137c05311de237c15b877f1fae23a42eb87df0fb902fe02985010a4a149c05f826f0e6a34841fb89c684df014c28088f711ea23cc47c8201920615a42b3855d05e213cc382888d1122207c415883d19162b546428537007610b461640bf8db215942ad88e111be238c46e8fd711d200dc10c80bf11da1cd41e940bf8ad21b2417884f30e0a2234448881f105620f456a8c8509620a3401d84ae816b014c28080b5017e1e8c10088f4841f1ec44a342018aba053c47c85d31b76240a0a7c95d12be2484138894a817f237c15b80c91fad02d602985250a4e15942fc855b006e053c47f406191fa23c447b88f9041e001402988f500c202d41a3830906e2140410085d7120224147af889b114220ac3b68cad011223cc74a82c109c60ccc51486d1017e01b403b826f001902fe7df80bf065619aa137ca2d17010806107800500a623d403080b5068e0c241b88be911f6240447988c104de080416083590c123f6436a85810afe379c43d43598ff22412137c905179223fa107c00500a623d403080b5068e0d6415f805301b6175c0c78a290366073468a826f054e083c36a82ba86b3001402988f500c202d448087df040308044824347890614044778f1118423cda184c0b50612014a05ac06100a6140436c80b50e6a23dc47c88d91a420fdc09988f3120223fc47d88c10c161964241882d15be0f3c435887110921ea441e8ac30b1209fc68c817682670afc5cd40b580a61b6403085010169045650a88890fc22b8c4e240b5920602d446c8e5b11ee23e448081150582076447d88f30c3636cc1788aad111a22444498867076220f43b68132822b045447940b591ee120c05a8a4709c623cc47c8f87022b229c3dd81350a6102d605a88e280c3014c280811506121e8c47788e11e6e120c03043098a02240c47989051f0e36fa15bc8ef11c623b42798346822b04543d188d8822b014c39c86d9192a177437b82b11206149429387390db204542488036822b0ce44eb8359046a045430486c0822b04546b18e510e010456449876d1bae23e205ac4f30229017e6788ac3082d00160298005016a017c47841098e8218cc386405f8a2e145402f89050e9e137415b801902030b0c2f186fc80bf1b2c28b8501051e017c3a087110e1a0ba410a832d01f20424080893312ce248c7ba801911361f5c3f6829d973a22d2080c6cb0aba1594080829c821303246b589c6820304043a08111021218cc47f41098bfa248438f889b00321f5c5ce8108853b39dc31989308203257c319896c80bf1b2c28b85150a3214b4280810100be00dc4b3892312ca08647b08dbf1b821c7427d84fd113222243e887ad17de07fe3c087c50121017e2ae85010a5a145c080828f065e1b2c2ad85150a3213740ff89051eea006444d88990bc61f5c44487d1053a152c02f830912520bac3f688bb058e3752184c28f05ee3f14304859b0b3a0f141dd816d031a060c14d8027001a016406780fc80bf15a42b3855d0d960a3c4ae8f051242256c44182f706121eb427d805e853b1f5c2f184dd0dfa2e74158836f11ee240c17b829d114d0dbe4ae82f7021107fe2b2855d03fe17e419e86090c5625ac6e08924867b049c01b41ff806e257c4b6862b024d02d602980050a2e145428080b5126625044888967090630ac44c833d0e9e0dbc4b28a99184a36443228749042a07fa1b7c9331282120c15b891105ee259c13b878d110e30ac44c89631b0e30ec382830910321c7421a866318690cf663e89228207177c19e40b580a6001428b85150a3214040818e73123200dc05a8e73056e245432e871911362d3c3d440b592320a3c05a87410e1a1c4410a832d01f218243a0891909ba04442ac891508d6197458340b5851e02d448a813d8cba1c64030c061113502d64838917051e049c30480b51309040e02980050a2e140408187410e1a1c4410a813d1532309432281ff864a289c220843f0a2a13742ac836f06f61bf42f1840909da0fa40048590827b1d043868711042a0ba4147832d01f203ec09e88f504ee07fc52284831cf2247432e871f0032226c55187d70fda22ba0ffc2770fc222640ff890485eb0b2437e41ff86e2240432e8722827b1d04388828f0e1a085419680f90223137417a410380a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ec42f886b120223f439a8041041e086c236846f090614d429784f50e220ba410e86590d4e20b412983cf003e1e0440987c5082e17bc0a985ad10a6211c12681dd00023ed210ec8d105661ac2107c6d9051a36d410782fd05fe154210dc6ad0d4a1964468420f95ea094c1268255052a2342020c735041e13c427a871105d206d436c85e3173a1bdc1588af504a609344538065026a2f444cf87730756004c29e88ff015601043cd808d104e3212107c6d9173a0a3410d88211376087461b829d026a083c29f429d916e0a5632c80410d49086e55b88b70cb21a9c3528253049a01020b7c9c70e6a212440f879d0fae086c0b789611626233c5f1829c82df120c63687350db2161c2c4829509261c44174816f1f6a09ec6da829682df178c37b82b1052e09ec0b74295984605ba10dc483103e31b43eb884912c61c441748aef11a63ed402d8b9d1171083e09a828d0a72303c28082ff1ab21cba016c1ff00c200b447388e111be238c46e88e511da23ac02e88ef059a23ac27988e91daa33dc6fe821a805b07fc03082cb005a083c033c965077a25ca023cab1150e2b32016c1ff00c20b2c016894712a6259449c892912ba25bc241855d059a25ac74880470cb2217c4358c770d4e1a94129824d08da01042838a7d105a1e0400f83cf0f8a204c20b85ef03ba054c00085ad0fd63ed2020c46d0cb21574241897d181e1f043f3806714fa31b43aa8427103617bc4f681530081011e42a87d70f3a207c424895d12ca25bc2ae895312d626cc5898af9075223545f183cd0bc622ec2718046805b07fc03088f5052a24fc490894b1cae256c2418301059a222c4ac8d07166222340168706859b262c166402d92b625645f3888f1122218441e828d00590b364e48309006e0abe17d828b01b22962016c82b12ae271c15787a9005a140c13c82cc852b07fc47a88fd0db2240430d8295111a394a1a3c0310a4e0c144df42958c361574424881f1482161c14a891d123e13cc3c5429591f2186c4248aef103e333414a88c9115e0cc627183218bc63a3a14ac4f3103e21242418c6d18460a52184c0310a4e035c4de8469001a0c1621183b685f71a340f78a7f0afe108c30342f988d20032166c4b10ade12ba15bc55d090620b41e8883b10d6226c68d82291a161e14432877882fb157438c889b1092207c0be87a9186e305c69a420f955e1d4415b8f0d09e6083c4ab89211cb217f457e8ab0841f13cc107894106f2248c4b187991562186c45a888d173a095a107c05d041e3e5215bcaaf12ce24ec522892b12be25c427983010c361c244468849103e1ed47dc8a40855f256c4ac888b13ce20ca14ac61b1f6909fe293878683ff01840ff826f8e7e348a107c4f3041e03ac5328761021e334c41d422d85162f041118da500ad083e241826f150203ac5328acd045a0d220ffc8d9120623dc47a820f120a120c0ff89211296396472b8765156222cc4468891103e20ac41e8c8b096214dc1d485dd09c622120ffc4830d3e09fc4a689231f1a2ac44468887103e05f45068a3d184629941a081fe84ff23e4479826f8a0a13cc2418ab1111a221c448881f105605f4506883d184608a429b82af0a7109762ee8b90841f0184101c6d902832c2439c86811c160502100c4210cda2c7a0ffc50509e6120c558888d1122207c41e8c1719161d6423941bb8f1a30f4443815a829f108c5f541418e722c247518c26825713742eb86fc8233014c28b812b11fa0c8c08c413d852a24ea095c0530a2a04aa089c11311e104ae2ee813882272364089813d025623f209ec74107ed04ae0a0813d00a604ac47a85170aca14540a7890306e214047ba889911e61f4444486cb0f5a156c3dd8d6305e20c143e684fb059a1a6c10c81fe829f24946e9896a828304f402985010256145c28a88f511ee05042b984831eea226444489010fc223cc481827f04fa1eec6b1830505f2175c27d86090efa166c6a7875b0752104c1cc41419eea226444488f312063b946b1413d80a614542e981398e96137423f86fd1a723522095c0530a2e2412093c4dd1085044e47e88d900a6145c28081130f461d0438687111a4218245b28329088210fc4828efd12020dc447988fb163a06ec26e83cd118237440dc411380a6145c089811992021004482411380a6145c28a85190a0224144798037120637043048126817f13cc50a8889151a322a02fc60b0cb226ec430821d1962017a05ac5731839018647e8061000a02fc39b8903000a018405f80b50256044c0298be90e6e036c2b2855b0a022c6408c8949128a3e2c4a1865d15fe18243008d110215046647a88f900a62fa406d82bd0bae28a45d9896d0ed6080c6018bc30a560c7c0928119070104ae0028061017e02d4089855d0e6e1b2402985010272242c4868f63123204ac4874139800a018405f80b50272044c2ae86c90ab623ec47b80530a020af42e98d8b193a23e427981411aca0ba417d8fbf00b2125c50a881f1072223421789048273044c2ae82bd0ab6014c73b89310c56057c2e9859b0a560f14092831f0271044e2ae82bd19e61b3205ac0bf0e6e1b242ad805311ce236c47088df11c63f5c05a88ed0aca13cc47485d71aca044c4778cb91599044e36c85250a4e1cf420240bf91fa02fc191890311ee04f40898b1911ea175c48287db0666) (ReplayFast.packedGroup 6 0x504030800100ee18fc2e982c1145204b436883328377045444c412d8b3610e409641759a86053e31f83c516a105060598061000202341418751029e24140a0892f123624dc49a88c712721414306816f84aa2b6a0a0c14111f1053e15f810d0da204da0a0c50517ea226444489031dca35d209bc5d70ded02ce0308001050615cc05985d3016a18ac3f2859d031204dc7238d4105b60d7c5e089be826f1074096c3bf172902ce00080610ae602340594077858201da087c5730c6a107452a410d8bb20afc7044077850635046a182a9032201dc01340b3920623d447c82711209023e2eb8d64811b023404780b2820f3aac2d040b3863229ec51686470c9203441328a3905a207ac4e0835e811f18cc53d400191ee000447e403b84f230b2008c36506d60ba429a8a850e25000647c80610002004401d88f5011e24a446e80b30db2080c07889270cb22492059c6570906161449585050ce2199c6528c99124a15cc315815f016a1f942ff8601017e00dc1d4882901fe053c64584b10072206c2d284af04f21e32047c0610002004401d865711ea023c48180b3020e1494293803716122402083c9d5120102ce46c865909e6120c059881f1916333461183a9020e15cc47f4107816620ac40f865f0cc21b6408384b3096a141c2578fdb029a175c7088c50820f0c0459e812d051a043c41c884111121db43518d068167197c330883b111a0a3468386a10c4618844d0853e811f23d4008808f120a19bc33888d90a0a13cc5588799111a224440f882b107a308c656828d1679023e03080010022240c01dc0c9011a00ec4b8808f1df900ee046808f035d004647a800100c20044446889b0076247c059892909e62b3449586d901e224941018ee281e315cc07789c90a4a1a2c09084210e5627846b7860681df0abc08380ee8167247c0468acd1255023e31985730bae166c1e28e16807700ec47c4041844607d201dc8d9000223d4008889b111a0184078808d174a240a008c8f311b223e447a803b000201042c281370906207c6368855021a1ee4460808f0566095441784f1016600444cc8498821b0f3c63940118ee21de40088175038102ce42a87d70b0a04341da8141100a09ec225801e811f2154460882f04aa0acc241882b103e1ee42c284951846043405987530eba04b43b887970022023c0df844f18a904de40f88550f3a019415a8135156e02a451a80ab09e2022c086816f105e30b2020c00111ea00ec34f8041037606f416385d910aa20ac4828137002a138c65688ff01122b245c98da7033a00c471641bd8ea22e720ddc1b510aa1e7440f8585114e019415a8135156e28d405584f1021a05ba0bec505120905be00987770769010602088d881671d4c3ff8c2d086611bc41f887080830184000808d120600ec00088f511f2207c2798c23191621540598041021a05062c28c2d105e2302086c3cf072216aa059c6d909063844023c81f1fb500ee42a882b103e23d4241800100c20b2c02380b3021a238c47588ef117e174c0648505195a20bc47684b109e6322c56683cf15aa0ea46b2803b016a156c3af87830375043647c88f501660004086817d12050436279810c816b174c05a410d86021c144438a0d01e32b3448240b380c21b6408680610002023402388f501e2050405988f8828332544b740b3903e322c1d489010db2174c59b87390d021bdc0a086d50aea15dc00680d9016505062cf859b18a2203c32689c9051204c606882e681e3018400086d9008e23d4078814112a103c604689030db2215440f84f3199a322c61188b911460ea42e98b090e7220bc05a8681116e00dc2b2866901fe35e2023c81f11ea0004078804711c623ac47780c90a0a23b42798c8b159a0ea444f8131107a2b84452404781e2000447a804711f205bc0bec0c9120105be481881f19160ea4098c5d91c22138c5ce80150da21d4420886b90b35011e47a80f10002240406488f9103e240c2798ccd008e22f2078c8f50002018404680f0821b050447540f18db2384448188f9103e120c2798fda81df0c2401b408d8e6a384a020c62108de13dc3528b6d1a0d000646c88fb000223ca016c4f5026214e2000c8f711fa23e40b788f5000200b4020808d0a0a197453e82b711820acc12a80ee811b235c159825501de1fcc41d886b011a140c28380f10cc225f4086861d0c3e1a846318815133d043612a82b30aba120c57786ad108a213429785330f1a287c1b6829115a903c612a82b302a61aac304853315b20db2046c2b304aa03bc41d8179090629f404686610cbe04345778cbf186e1a844cf80f10a790436422884f104e1ef425885a90379023653e82b304aa03bc43581790aba120c0a98c770d5620b430f846d079e267c3bc8773021a1edc414885304560704642897d011a0042086c7e1021a2aca077c1790906212440f87b90fae32fc0778c5f038201946b8404191ea05bc0ff8001005a010448285050cba29f415b404182fa04dc0da8041114d05f642a855d035e16ac1e6820f0a0a21542ae85ab079e120c40f8c6d02f9083e42485e3036a15744b680410c1622f42c3801509c6365a0b7c1ff120104de2f187df026d054e1138aee800323ec46c802d00c21cd438689af0c1207fc47988f9000223da020c81f0f3a1f5c5f1400191ea271c165816f0fe6)) (q (ReplayFast.packedGroup 6 0x174c5bc401b91ea23f447c80011532017c03186d90e7a01841a7872f0a021cb432b89030b0a23fc2b284f3090623644808ee5166236e400d882d04f209ec23783cf1859018e47a80011532017c47c89050b0a3bf428287191136226440f8889120613cc75f8ed515aa0a44617405f80c203c447a88fd120a23e403180010ae60184047833900be3304059846880bf00042b98063011e0ce4030810f1c32359c13a828b022a182402f800c822b14142798db9174e169457f408f89e6120c0478c0a816703442ca406d858a0762031c0011532240a02fc42305ba2fa42ff4001800223da022c3bf05b6391a000c00111e900fe6b688988003017c0308203022a02cc000805f0f461a7c036806105060b2c47e89030906271c47c8045058223ec27981b71b721c0444688871092207c5068c8b182e2b541d7803f0376235c45e8063053106ee0cf88fe836f184447f41158166000402f87a300da271c030828303020454499892f123624c449d8fe9126a24e42828acd0c22277c44d889909ee13e4424888910ba1c0c70d8c8105d21df42c7880302da06dc2c641818db21ce45ac411591fa000402f87a300da0afc059869f00c20a0c16588f9008b271c0c08045120613cc380888d1092207c56a8059161a0aaa022c181008a253c3088952808b060424189c7051e01145fb86110c4a189c2798505124a04540758829107208a440b4045890624a44b98e6f12d6397c5408719187a1854309889b1132227c415885d107a32b42588d19008a0f3c3be877905021d1c0ab84288303120c4e3894b12be257424d84f303762b3202fc8f5120201b40598061000206041268e9111fa23ec47c89030906062c47f865916222cc400d888f11220ebc236805f107a0a3447942b792ae2484466895d1c66256214ec94b0e0e2572126c31904371cd4388418180da02cc10d8905016606040008061063223e403688fb000e271c1418a7b0c122d947c1816d02ba2e1c19c876f0499060603680b30302086e7488aaf027a240c2798701110e28345948904831713cc481418180da02cc030800105060c640c08ae50316086a126c505049908164a58951129e2f24465418b80da02cc0c0858300c2000418c8283057e163c154818b0b2e25a43ef80f283030184000831900da0a0c0c080d914221b5c2cb82d1040a1c3c37382a683030184000831900da02cc14181810437086c0688f8304a706541098a7a849b3bf4390421b8506165c1728025004235ec0fb418180c20c64141858f031607042cb8a7b088210ec06b84e704360032036c0610002060410e820300d90876141858103e2094c7258677006e035c1728ccb1a8101b60008061050601b43688f19042e036c0308001050601b43688f1914e6085c0928b271a99085e06c8b2b045613ba036c001030202cc030828304a6085c10e80d914e60734036829d049a3774521429d9a860a5620e8d4c84e3120c4d8421780c200040c0825305060afc10b821d14e6024c2c78d430c5e10747c9409381b20a0c0368093054a2f04082409381b2015c5ff89bc80db01b40498056843b0184000818104a6087400642538cf207bc725421d884600040c0806119be00dc1af8b1f0046391a0c0c181059a01820c0c0b300c2000414181810da215fc2c081bd155e1d44006813d01b204cc7158903039a13cc10e824d1656290c06d8bc106bd093606c82831a820a8c20e805717fe13ba10ece3d1a86016420e8ad509de206c2808f56839b35ec0ca8211142106f618c8fad03790606059806100020a0c0e681f1030205ac10e81b1047e090453b421d80c20a0c2c78315062e26a45f48104827b04f4499418180c2000405981cd043a2abc0f8816d0302061430282650c1210ec4f0865717d213ac06b8ad317160ba44818703111a221c4248a0d159a259c4f5895e843b07c4003828306322e1c4ec82e501a226347c18eeb0c090736030800105060734126821d054e0ab416080f305ca290c0f78ddd06bd08766a08315083a087400680d9044e13bc6338d4e849b0184141824d032a35ec10982111dd60b7a126c0610506062c10e800d01b2089c0828c670a56353c5e0822b883a3502113c9d30ca90876211820f0caa11046af8cdf04373004295420f884629520e6c283063234840e682a70dce1b5a0e6c283039a06541098eeb177107360c581bd94f618e451541758a4e26fa0a0c63f16d502ce059806101e205040ba85d70aee15d40308001139a06f40e682c103fe00946a689bd08be10920e6c57500c238f46a1806d137a0f145fe85a1087e34ca0dec0d90db20a0c15f8b75137a14942938725006e0b9c1188239039905d60a0857700c2000405980f1139a064436c8061050603644de85970a4e0a9402b83330139050603080011d4a02ca096c02300421942078c6d901e102ce0308001050602cc0a085d3037a05d40968577139a03640ff82230c82064418a8ddd1c1e29ca0ffc283137a03645ff85970546015a096c1ff025a002c0c489e500460c5c0688265148607ac1af8033084a3a4a096c1ff025a07020ffc021032227920e0cd41004e03442cb4175837a000405981410ba6018451481c1025a15d40ba83c508f6063c6998bfd137d07061418d411a860aa40c880f30b2d04b631f812c837f120c48188ff11fa13cc6b2819e837b) (ReplayFast.packedGroup 6 0x24045fd889b10aa212447e88fb02de23fc305811482df2f9447d8a6b0aba05ba054c067010e000436e83331d9902261608b82810f019c029850100021b742668a471e2202f4480890517f6226c3ce87d710aa080c0448087109502260338001099a1b7452380bd120a2f641588200810f23d40438a6b079a130c04480a884072434497891f1162238c17587ec840323cc78888f116ce02820ecc2c7170507267e38964810f021c491416f879a130c04a800d15da21ba075c8c31152095456f8a0b026a00b43558d730686303a043cf61116a239c179891080cf000426680870ea2011400080eb1d222abc09e81c91206019c36e84c11f9e23ec36e8e2b02dd0726043875100021b7407340eb810e1d4400086dd1921021e02280010dba021c7a684cd008a021c00086dd01d606fc28085230136130c1e681c911f606564828efd1dce226c44e885510da29a4491819512c107264e381b50392259c49d892b12be25544b888bd035e291c2d588ef10a6216450a87d50f3e2f8a0e4c1b51dce226c40f879d0fae21542f18a13039224cc4988a6b126d072677e89c703920764535892712a223ac5f188b883b3253449188b517c6239a0e4c5ab12ad06fe7e784c0836f10341cf8d9c83032b9c56740eb808a021c00080eb120a1b740db81bb05060c640c08253054d06ee77e814711f506de77e88fb0582051a0cac963119e182c56f418186322a920b7c16f11de259c495897111ae25b40d78e3882df3bf40a3c8d911fe23cc4808e39118103ae00080bd858e178c5c1408d91f623fc3058900810f021c07588f4810f02f42bb85750daa02340228001099e003406c89bd1a9a147c25d842500ae008c04340eb817a023402280010dba051c07582c9108503ae36e85750aee003406c80eb0a3e1b5404a805717b2175c05b8d4d168610dc649415f81f6021a0a3c0010dba011405e85750aee0034075851f0a021b540468bd5058e353468b80d90e260c74043805701122414773889b0f3a02a646c88f311f202a445340eb9f9a130205ec001099a03ac00086dd0dae0a2c1448045028e140436e86d705160a2400680bd02971824482811591fe23cc480816f118102f608a80bd0e26106c70a41478dba2df400641378742139a075c001011a133407541158b361c4c1df8e1481d7176436e86d705160a245ea86f5001a0b1c04180610a46052c04d84c30736166c516870b1a6d018625f84c107420384277404591ea011400080610dfe2abc27980eb0afe16040068905137a036451885010a46045401b82e91ee503ae02280610dfe000436e80eb026e05066c9800c826f011403086ff155e083c3048d5f00cf2414280806681d739d406c8a3101d626f208acb011ebd03c610a833681d7148c01b81ef1d32284410a822680cf35d47d0888680c3000448180610daa265406c806714620b947388b2a81cf178c37a408f935e1c32033c2951c29018636e86d7008f0a24145800d08460304238898c808b000436e8a5705160a2400684230ae6295405984ec8003000447b401b8f8e2ad2000c00100c2006c022804705062f5c1868067069e06046bd82de80cf011c00082bd00c20a0c18682a9008a1d340f28bd70036019c04782e5193a03ca047cbd31af5019e1868bd7043a019c0ca8631132d011e0228061040623f40478001008a191447a88f9120624142798483193a3d94023408f91fa23d447c8045003600043228061120623ec0be80670e9a1a7c64e85dd11b2241404786f70562120c540855d09e6317469888c101d6019440d8821142a207c532827113da1e344dd87691072039c7368761079e1ff2047c6d30da213cc241869f120a011c32b8afb04ce30140118767067203ac5324047959a011c44d40678e9a177c16182690dee357c3688201020a13a4318830f01ae3e12022c00100c201145eb830d057a019c39e834f0d9a07941c181c904d9019e0228001057a0184141830d0552016400d832300ce04f4557895712c625947c6861b15aa29b46ba4067803600040228323027a2abc15e806105060c34154805917ae05b414783630596019c2798ad51036208440f8a0d137622340478a410e0218941b9888d09e61c1438080e70615023e4af85fd1599019e00080450646240a022c01b0002018403380450db21cf41a7872f0e621cb42928697046e018c47a88f9011e23ec48184f311fe34c45368dfe811f1cf41a78b2d07060e2418884e3028d018e39e8312808b006c03389c701e23a44557813d008a36e404784f30e0222344438849141a018c477895f05261622078c00100c2024e3a1831280cf0184166801b00023094022805f920a3c9c47e404580ce006e000806100362f5c18681890322017c2e98d8b0e9a1b440f280450b2e070406c863f0b360efc0064045832206240af80b50c5601140068093006d017e000801b057a017c36c873d026d017e47a80011532018400d8bd703220af4141830d0552017c481805911f2023e2798ad51036207c506888d0e023acc031c5051e75017e1868283021e359c4ba834d069600dc21084ec8037018400d82030002006c54c806100be23d447c88fd120613cc3a685d311fe24143338acd037e226c368881f1a621bda02fc5d30ae6057c05a862b0fca167402f880f02820eec70c8a11006e00341a68cc080bf))) (q (q (ReplayFast.packedGroup 6 0x26f40ea40b3816600020d2c1b3000207242eb827b006202740ad828b01b2015c0af814082b72734018803502b600340d2818315d1056e1dd859b02b618244b48501120a3d7c4818295913222244798291930a2362140c2a1001909ee00081c90bae02cc0a280370a2a26f44e6827b0522060c09682810b3e2e5c1e28f07004d0a465ab827a850304b4078427b9d620f5a059c1eb006e145405941eb8a32026a0d9c0010392175c0d9814504f600d4148813100120a2c06c814104460b9c19b8023084a0a02098c9cd05320a240f582df05ce04c406880f10b390a4601a857303de0a44120829505320a861458a78852b0a545c542999d623142148c1ef0ae629dc1458290852b0a240988ae8852307bc2b98c110c0e3a24628427b8bae07240a281b1006e14544de81d50167108405941d5939a0a4414a827b07760f142cc81d5001909ee2cf8c51101e09ea14ac59b0b3a0eec4078f9085230a442cf859b025a100a148c3bb078a26b400681310b3a075678386508263203c09884028367175c00084dd002a0f5416381b3006203142a589bd013e3a0a0d9ce2d0366060c5cb8d1503a90a0616b84ec84f70a2416f42798506290c16f80d101b235ec7c1427585d2099e38e8a870e0507de10981f684a705141af424d846a1b12115c2c31e41089e05e82018e82023a0e4c7411c2506060ad89a70b3502ce6af89bd1dd202cc2754167832207da0b0c6370209056e2cf82130b35051606b8cba817b24141de88fc8137026c06b89bd05f1026e0188033060901b63a087110e1a0c4c18e8e15087e27442aa854f1d9213840a2400180021b74022852100a61e3c2668eed09820f341ee83d91b321cd439c806d006e0d5415786e1137a195c0068289012a37cc74882e9013602f409e815b1246258c467896512c22b7c2a9886882b729a4429888912061c242a98aca827b3a4415b895a812f0d3c397406d806614a41ab83091fa10116000804500a6140403080971c4e01b409e806100021334022874306460404766406d80c20004022806c812f000402280530a0201846128e2700da24147af889911120ef40e4406d872e2f62035c8e711de23b46e588e4808b000404b85230a3e1404022806b00c2389c036813d827a2abc748890309e62414770870080db133436e8bd9012a01b42eb82290dea0a2c06c803701730df40a040978002133402280610dba06fc25f84c1058a327404b83dd07b23f3401b8693001a0d2c0f5828905be1b7437c86d706fe059c4e540b58516036401b8057028203ec05c404580c20004713804480d7024c030406785861d345bb406180c2014c2808067000201ac3d185dd0112241447a8bfb113e20f444c888911e6240c47c84f31f3604d47dd406b80020184029851f0a02019c36e80b50e7e01ac388870d16ba294407a84ed074a109205ac0b51d9a053e2ef81d8816b091c2c588f917f62264444825b1ef901ae19a806680c3019c2ee8001099a1b7413786fb00c20a0c69c82c10dae01ac0db83dd07b202d40df8f4d1206160c2808523006e05840a782e91a8211ec64983a9044e25b42de895e829f0a0c7c180d1028102d614186d7041e003406c82170a46381c01b805705460502035c2c10506133436e839d0aea06fc006851f0a46036401b81411a820a840a7406180ce000426686dd0bba1bec1378061059202d4035890311f224140c085011dce226444488f509e6056a0c0c4cd0dba177437d8da9098212fc05883dd07b2324c23d8ad080d709bc2ee84cd0dba03ac28f852300d6025400685750776314204ac5771b2501ae14580d9012a00dc02b806b0c9a05042018d4d16862d420a0cf7105c903ae26084bf012a0f644e68140816b000426686dd00ce177437d8061059209bc05a820f01d6140428f852303020034482824d120506062bf842303c219e459040eb9b5225e426040a98456180a042c4f303010186482806101d6000436e80670bbe133450981d916a61cfc0df88f90a0202a447a84f30402248c4908085124902a64b2892901521392030c0010dba019c2ef84cd03b2083c5a9873f12060184280851f0a4608a4126ce750516036401b833904760b9438e82e9113222247614229801a026c5c4420189e60802030c061137d089e0b78f67110d05be38287031596184472b415b82b637fc0b78920843b13cc10088f2841f0a246734201914e23640c0cc7f156105be3808ab102b6184447240eb920a000403385df03b2032436e84cd148e02d40df85011dce161444f883d1132222444d881f11f202a448d89291156249446e84f30e021c140168ab500ca0c1c30b8485093a007c40283b4815302a444d40b58dba02d452b83bb135902a640f890311ea229c66688d8810f240c55888d880cf241404380eb0152005c000806700a6148c28f85010dba2fec76688a10eda240410088f116ce23ec02e8b1d12060f3426684c30406026c6fa8aab000e1b5c43d8ae50dde3482075c905010e02a400b800100ce014c291851f0a021b745fd889d113e2284436883d0eda05bc4808201099a2f642eb82b10dea1d441fe80eb16ce23fc10183cd0301080e207840d087a1202075c65d121200dc4868907043203aa100c94d12463d844678a0b116905be1648bd88153241400084cf010e019c02985010dba02a476682c10df6) (ReplayFast.packedGroup 6 0x35c0928bc105ce11a408982e902ba195c482871911322224481816f0e06182463c40878002066c061826f013608ec06b822d001a0794000809b033608ec13786db0b92030c28c85010b6a195c48280870e3108ee36d85c903b602a411d800d006e07dc150423b8db617240ed8009006e089c33f82170e96080436241db88c6119c2da419b800204c400086db03363cac0ed823b0062035c0068a3f0d3209240f288228493066c0ed823b00021b6c795800d048707940a1423b8002026c36d8f2b0dae08ec120c5cd000108ee36d800d044e03ac3a083a10e220b54276419b800204c400085cd0335089e2958e3501d5066e0cd81db0136000436d8227047614ac07580a91cea38d211dc2270002030c04d80d7045a0034119c42319bd08b609181250459089e0cd81db0136000436d8143044e00c406d81f701520a8471a422783b6026c01b80d7024a07940f5c9ad0083010417341e58742337a0cdc0010186076c04d86db0a3203ac0548f15033607dc0f582a1001a0e6c2cd860903c9066e34481ef0c0e0a840cd4217846e08cc2db42018a82151c37a41f7847208f42db41eb81363a4400080c303cb14044818905052a2fd20edc09b00021b6c01a85bf08c6119c2da85cf1b05045608a8936820b04140f486310c0107567e488fa83a7008c5e741078abe196c083411993b60002043c899111223cc4818f87010d02a60758a5f13c616da04dc119013602a400041cb84861a620a3cd95028d072647f865b0c16157c083c5eb18f61c6a054c6db0dae0b64274409b813626f400085c90db6037c054867d0b6a0f8c083800c83830a7449f40a98002172436d80a91552202a054c9bd0002172436d84e709d2035c05480ea83770f7c6fd41b387c626020d2c28902cf39a400041638e861dea0afcf871fb504c61448e68820f0a244ed409b8002041c04d8131006a00cc20f84e6813700044de80df00021b6c04d85cd028605161ed8ef2828716ec2da82410d3104c600086db1de5026e4de80010136357c0068f5d182104660838000822f0f6c56341158cb624d2089c5b70356058c79a410f8df60fe40e94107937a037a075c5bb133a16d2061c28313b502ee1ed83bb10dd02a61d0800c80db118422e85b480a716dc23285ba800301b4000851700a61fbc39d84dd01522722047c5e3058e351203bc74b0bbe0f52036c001000a381400080050a26014c03680bd0a26132c36e80eb037d00160008077000a044c46c874f057a04ac08c4077800201dc0478c9d0bba076c28a8b02811f000403b874f09ba0404047828317ae0c3415e81e504da04ac1c582a91af6050c07982e4811f000403b874f09ba023c1a6834b006e1454054c4750a9d023e03b8093017a000403b874f09ba04042eb88010dea005c369808f0a2a14646a484790a9238641c382df046200da047c4dd0e9e175c37a86d30da204047cc8e1909d20b7c068880f004e2dbc08540778002137403b874b0bba11fc054808f0272145444040a98166146408b8556811f023c00084dd00ee17743a586f50da61bf43a2847f0176310428a85191a9202a42ee81cb006e1b14363823d0a2203c416f40bb8e96310428a8519067a1934068811101f20b82047c00100ee17743a5847f011e310428c80b395a609341af408f8002137403b85dd0e961bf423f81eb188214546a4808f01530bd405d8110811f17740e580370cf21b1203bc001011e01dc05e87411f5101de0478077015200040e480b3025a030c6a0865102ce082450840c38002023c0618077015202cc30489050876045427340b38bae0a0c0af86d10aee2734199812701b207fc18a81910282041a054c0010402043c05480b31a8219540108fab03ed02ce20e8ec91a9a2b4c1af89e104763d22054c283016616042bf800d01b2085c28a8519006e2b4c11d80a90281043e2b9810f016618dc13281ef0bee3b241af40778186023c03b8279063202f203bc0c3011e000426e85d7039204c40a286d102be069423c83c50822005c03b8904834b0a0c6a08b5b0ca1057e2ce859b031206441e281c080ef051436885d700ee008c1e281810b36139c30481158a0204520adc5650bd9051614180010666049c26f800701b2088c0ff4131821e391a061c08f0506000426e85e3148e0afc36886fd021a1d0405e40b39d323bac1af85190209023e000808f0672051409880c302b6057c059890482bf1d04388870d1c2a0b4c4e9415b800205141134131828a04c40004145811e0ce400084dd0bae07240ad8903120a057c5bf8899028a22241af803504763b9438182e91422273414c800b1d4e0fa40d2818701a2009c23c83c5080d057e2b9833904a6090c11d8e990c0e182431b8595084603440d282e9173e099a0adc0010392175c04780c3028a0d7c04e823b02b60a2c06c8a1102be015a0d2c2490281030e26e8015058e030c1af8035034902ce7488efd01661c6c44c889d111221b43818eaf03660c0469e88ea83673c8c49140b392ca25744b7892911da054c46a408f800202cc09880b3011e02f20d2c4dd0bc600541ea82c71a921534062408f816600043a0808f173a06ec4824131817a13743a08711063a385423c81b88167000426e85d7039206cc0d2801705ea02cc01a8d490a8e26f409840b3834a00040e485d7016606c40a280370a2a)) (q (ReplayFast.packedGroup 6 0xf6c0b28f12826304c4137c4d70276318425141d399ea21d2098c4d700c604c40e989bd1d1a12820e9c1d300c604c436c84d70b9a14942938037032e0364136ce450941074e03189b50db2083c157828b03a600344dc830484d306a42dc426580ea037a131c3a117b5097e36c87ce84a71b6439c8c32849700342bd86d683cb19ec4ea41d583aa03120bac55f101903e649488d512ba245c62788ec81330e54101406381321cd44818cef00c623cc07c80990e721cd436c817503c904f6757813c83cb135c0f284a10752236447d88ff060216f20f2ce91050603bc36b890111fa135c47d88c111fe19640f2886915bd0796423824a83a71494345842116f613bc2bf89a282eb083c0e982af02ea00dc2bf85250d162dea0eace650291074e019834682eb0abc0ba800d006e03640f240f981321ce4031873519de23cc48181d511e2135c47e88fb0aba358c4468849005503be26b8a4681331b6407386d903a6026407780f914021caa07cc68b139102660e986d91e861b6403180991c462d8c46c8903067203e448088fb0c360d12126c4db059102660e986d91e86074c36c8be516c6388c26b86f501321ca425084a310fe399a124cd6311e1090e26d87a6847b0afc78041d39c46074a11dc88d11b2341c562423798c212820e9c6d903a6136c11b8239895a128211bc4db0dea306413942318b2612820e9c6d903a608ac26b80f904e61bd2115cfb70e2212b468241d38db2074c36b804f00aa08aa073c4d701cd08ae7a584a683a71b640e940638e7a018c115822d8a4a298a115c73d00c601fc0f1c1cb006d01fe1a8831a80c71cf436c81e300c601fc0e5873d0db200dc40481d395ca03e62eb8a0280c71cf436c81e3046201fc031822b03a6072c6be873d0db200dc1a880f90e5e1cb400b8521046e356c26b82030ac608b2031c73d00c631aa118c99500fd08ae26985170fde1fa40fd407f83961cf436c807f006e078e2928df70e5501fe36c873d0396078c11586d705122d8c142800703a635f41a8872d046e08c4687807e8457202401b85251b45078e36c873d0396078c36b805504560a2c5b1804f03a608c6501822d894e164c325802e8457202401b81e58a4a28ba07cc2c30e7a1b641a8822b04be1cbc1c480f9180d078e00683b90275074e0e5873d0db21a0457b41cb8e7a149c1a98c2683830a1c4ed41a58d12347a0cdc6db130505be3a086f482271d0422a40b980da0e8407540b58c12166c74840b38d12181a02bc09b04fe026c00086db00ae1ce45848fbc80af015c04d80010db61cf41a7878f063626da02bc0010b9a026c05a85250a42140405980010db6044c0cd80090516036401b81410d220d54157831b05d20a84111873503ae08c411c81f702de16e42ad8571079a043c04e81ff00ae24d449c8931017235b43f8409d858221da02bce9101b20a2c04e805700b207040e581a51205072e4a18acb04e1069655f888f10c2273c2f8410f857e043a089c57d051200dc4e486910225066e04d80b50a4a000436d8037032f1a4400683db17b502d604d8001032e26f405a819b0afa0a2401b898914c5066e00085c3137a037c4de80010136065c01b8001001a36a40d9419786aa113205ac1a50169057674e8364817324bc4088936816b026c00086db01be003405a80a9089a00da05ac68f07c616d2059c09b0fde000428b873b14c6272204dc001013605742bd857d0af202cc06b812503d502ce00080b90b9205742be809b0db602cc0cb874d00ce27ec37b86f501be066c28f84bb0169066e29580db035a172a0cbc0b3017209bc00085c902ba15e42be857b0daa026c36d80df01b2072c01a867f01b605040b781970b72297c0f24197897a12e402b82a30df505be0e98a88816315c436d83e1099a06dc26186fb0162005a059c0010172172404d874b0166066c07640b380021b6c04d80b90b9208043a58515016605bc01b82a104622a720b7c00101be057205cc0010b9a05bc000815d0af215f42bd86d501361b6c0f1851f032e003425c8e3101b21bd405c86fa83c708b4000815d0afa15ec04d80db03c508b600085cd02ba026c28a816f0e9e144c000857d0af61b6c40086f70dea288c04e80b5001905be00085cd02dd081e4e88d4c82df000404d816f040e118c1f0852a840f00040ae85790afa15ec36a809b032e00d400680d903970d7c0204197832e297c0e585b8832f065c01b85b9001a079611c82a0832f065c11e828082df000436d809b02ba080428a85790afa15ec36a84dd0dea1bec3a0800d006e03646a6814118de10942088d3903a5057604d815d0a3200040b785c9010e148c134812501ae00c436d81e50ce611a441a41e58002021c0b7815d0062026c28c852301ae04942e4826903ca1b6c6c981eb806207aa0f2c5c90db6002c0d683db0b75066e33f8263153a2eac2a48f5082df026c0ae8087024a035c0b78469033600341458767083a337a0cdc16f0846337c0ae416f81360574092800102de00c401986990db60a242e6811282df00042e6809b02ba0004018812501ae01044d680330db6090a0aec0010b9a000409880010db6026c0ed80a9006e07dc150821701d6021c006822707421d3c0ae83870a8a1bd20aec0010db6081c27640878136140400086db0336172413781db010e0a2455480370a32) (ReplayFast.packedGroup 6 0x1b6c1f686f4835b04dc0c48c790c7a18242e48a2905820ac42b889e50db627ec39c86f10d5e30540d6829f80fa128a140c703057106b62b8859f011e23e404382d511e6240c70088a6811f0ea44b9892b12aa24ec522805709e6023a09bc2d7035a0f9416b81ad073604da0d6c5710b921b6c11f82bb05b104de14f874b0db6172416b87390ae2285c2cd82d90d5e0a040d680db026d0a7e16b85710b921b6c56b86f705b20e6c54d829f13b50b662b88a9f047d0ae645d88d512520ae448b42d78ae21b6c76542d5921624245d3891685a723e447989051206229c20c88f085772d6435782ba856f177c50942af952a3d14072429d8446369417041d983b214046764299853a224a0ecc4c90f5e3c440ec87f30fae23644798c5311e107665fd889b0fae07647818ce883b33c4446c829706020bdc48340478bc607642648299008d0a861508bf4808f011c1e38d288543228414ec76d05a1011e26484a10bc6076436e84c914260a8414e82d313ee293c1e6850107861d0c39a84c909460a8c2918059197a31bc023890517f6226c42a82b706e223f415788e5163a23aa15bc915121e29ac48842af856e2fec44d87d71e220dc447e82af12422c744934047808e38545248d6685a7132436e85e3142607642518ced024637d2168c8f911b2229c4798ceb11e10b361d18988856f22f445a88b3117222a41b88b1c855f0ad462942a399c2128a150c6dd01cd0a762ef873f18b10a666928d1c852b1b6c000425f82f2186c0ef425180ae2462124c74d149901b603684248477048c11ac0630a5508b615e8c0c83c71b6c56041d385060aa46a1807d1bc9072e36d882482cb23c46c388d882bf059436986d500a616dc34485f519be00da050c063014104b60ee85f08143147c37183e1028501fe4828063825a01fc28b873b00c6000411680a103c504b603f806300ae145c00087ef0e76349c050c6df0d221caa047c8f5092a207c446824880ff018c02b808f00fe00040508b8f0db21a14395873d1a4d028603f80630002079403180010db20a7405085c3025a01fc27340a180c6000403f819b0532072c14e86d900c6015c000807f02be309c39583390db219ec74888f3192e23e4480865711ea02844818de9111e21b414a8250814319ec74888f50b9a1b6437b82b111e6325c47c8ad71e22028415041b38b9e2b5a0afc29d00c63e240af418b831623d20afc73900fe018c14e8da904be0a640e58057000206cc27480d5001a39a447982850cae3a4436c815f066224046ae81d311fd057e481823b103e39f40af41b38cae1ce41ed857b074e104c0d9888f10c208d2150c90b121e245c6188db884bf0a6403f825e85330a640318001011e01fc531803685330a640318057011e2cca14cc6d900c60004047807f05321cca14ec07f1bd90a564798901011a229c17988d90266230456f87f51415094656f88c2847f15c42e085b4846b23fc47d8cf11201043e2be887a81f3183c12886a6811f01fc0318001011e173414e408f806a018c000869100fe113411f86d90062015c412898f13aa3a4411a8351067213a40638bdd0b9a02a42dc86d50afa23c4479890111f2173404789031bd23aec44988a711b21db43c9810f056221ea047c08f10ee027415880f91d7623620cbc88911e2240c0cb88f2851b0bc465542818ae2376a10cc4371c7505de176899e80ff26e429088f7051a018c28085210a4a149c10c807f055e000436c85790502124467e873d0e6a0a840bb88f300c6000436c828b11f213cc3dd888d1122207c415883d191614dc1d4846b194637ea0bbc90d122a241c4858f63052a0f34646882910562854444883b0f5605da14ac5cd01d50a3603f806300020a041668cfc851715e42e781a48503018c00085790db2149c29285cd0151065e7c387ba82ef243448a89171ec63464645828d0a6e0a546078197169901fe031817700021cf403f417780c605dc34180010db2124439c85c9047e08d452e85b907e62a720cbc4f31a320a340cb41f989e63df20e8c9071ede23720cbc3030be505de0cb81771201065e03180010d221b642e18571054616dc0d481ab18a21b5c0cb80551e9505de47f806300021484292852700ae0a840fc85010b9a02740e888f311f61b6447c88c1114e04d40bb831b0e6a240c6f484f30a6105de305855f067202a450580df0fe61fdc01c8849107a05da0e8c0630002173434886d900ae291c15f8ad7051606a413483f903a21cd4143816d1d220a0447d85891376223c47888f31ac6240a0fcc8f1056e074c48e848303f1074e47d88d903a6230215bc6910a0206a41348de1079a156c78882b70d76247215bcf110db20cc447c88d9056e2fb4166c73512050ade5ce831b114e0ce417941f99e2207e446e42a380c6000436c85270a4a0a8a0bbcac30b12161c68c8176854715c42e280eb07b638fa150c06311e909a62e8826882ef0ebc0bb42718e2209c4386429d806200d436f8b8f0af202a214cc68f006d0a56218842b0a6d0a2e2e881a9032e15f42db428987b60e9a140c55b1b0a271a13fcb5d0e2509ee44485d5120509e647c88a71fd623ca139c63b1e11061e2bb81870b3909c65b28cfa825b15c40368b430b3604b40c041b39ef2240a098c57b036600da031c6d909ae018c2e681310af21a144da85b50b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b471c88fa815b128c07084a11c8a32f405680af040e1d0406b809301a2052406280471181027e32d88e505ba22fc023809f17250bee1e48a2d1c2d08ae6ee8040840f015c11c871109b63854103822a84bf0acc4c3830104be2232126c74b04990be63f88c86849b1bd444a86f88453002c00486dd099a0f6425f84c3024608a20fcc57107c20b7c61c41759252246c0fc891e82271dfc46140c98192172439f8e410001032639f8113157a294438883271c3a348c31686090192093403188ef12be25b448c892b02ea235a126c73f05f21c4470e8abd0c5a093438a86f514a203d41938d230c860bec270806085f71cfc17c81131c3a1bdc55e8a510e220c9c164424d82261cfc70e82f90dee2af45288711064e093437a42f98e7e390414a4113957a1cfc3888b3f02261b6436d86dd18d20012089c73f01ce044c55e8a510e7e1c441938d2300c618b470e80f50c860182100cce501bd018603084ed09d2117c212857b1691044e39f86f51a46134c08985190002145410089dd152200da177c2d112090aa615f82a885d7236447d887311810b7e26685cd07c2066c23381e485bb38e446c41dd83ba1f143fd8426840b243419f8204839b07342da42d9850a0b62128c251097d0b6e15e8c82832715dc0c9407180e2003216bc51b05ad0b6614182871d1237aa16bc51d006d06062e1818085ab2f3425042d38e821c32166c757075a267a15dc2f7141d0ab638d8a871f890a062bc89da847b1b741f381db1c49089e2698de30946335c039421b87b60ee420341ed806e06ac0f686890489079672781e51df1084e2ce859b032228da104c8bd0cb622da066c0cd09d9074e5cc81ce837b31c430341af89ce337c2a18226823b1234000407584360384251807500662f7435440758b46128c03e81af004a01d42b68481037a003408e82a71e52084c00b870f1a920b345ef411d8b46128c03a807d035e009424081bd001a34e408e8d4907461ba436b41bd8ada002c4ec818507d2005c153840f0dde1c420d7c02704121c4a08ec3b901c20af469c840d17be1bbc235870f1776182448081af120a2c147bb40e181c200240038fa90e6a026c4de8d4d1b5606f463740e180ae29ec7d4831901c228b4323807d03a631343788599095103860708a7b1f521cfc1418319023a135c10480270c9e01f40f88d0c84131104250420380fa263208ecfa901c229ec39a87430e820a0c18c8b8705ca047410181d3087611042738d2901b60d7a101c28305ca1bc40cac4a1094611044ba40e194f63ea439f87350e861d0414082830632009431d82090c9208f40e98b8705ca005c37786f10dce035c07084a106be1b5c01a80df0132080c47d8a4f079a14040ca428186320b042b5805684a3304c101423f8bba0cc436d801483ff135c12441d589ba17741d94089857e022200ac4db002a2e7416381d5006600c46a486bd179617820f2c6e3097a048c07541e38db615c461c81cd9bde16ea09ccd491826153a095c6dd0db613742eb847f0e9604e40958035057a34e41358465081d04063a784dd0201062e282807e82fb134c25140c3826e030c0be806312a905f6061817d0a020794482417d81860ab404785c90db627ec0be80631256257c09a8539107222243dd8b3512320b644b6417d81120b0406180631179030e37f8089057e0ab404785c90db627ec38a818b047e030c0e688fa81870b0415f82b10b46140428284c7189222bc20c890b0506030c73485790af600340be831503fd073611f808905820ab42e486db13f623cc45381350a7220e441b8889141a2cd438e871917f623fc19c8657050615e46088be11d9505f60e68af282ef0bbc0bb408985aa23dc09b8253011205f447c40898502078c43c85c90db6094c156813713f60b4c044891f12aa0aec6df890c8113172436d89fb026e0ab412981e310f20a0416982d71256252404488bd026a14e441c88890f76094216cc57901850b5e2e486db13f604dc156825303c621e414082d305aa015c48e8dbf12150b562668bbe85a7254c4948973128e022445d81350a720b4c41b4281813a0a02169ca0d18fa015c48b42bb90f2015a140c13711f2172436d89fb11e6023c156825303c621e42558e7d0502229a15cc50513bd0ab615686db057e078c09b890301de3e1a156c2ad0576172436d84a309420b4c03a800d0af60ae2169c2851cd10aee26b82ac85730e6c55042ad80c6065e3d1818b8b921b6c4fd8137032e022402b818b11e6225c169418b831608fa0cbc057032d0a0647b81350a7220dc5068839111220ec40f88fb11ea24144818a3d182e186429d8a64832f1e8c2e486db13f604dc04e88f5047e065c45e88a9115622bc62288ba847f04dc47c4197821a08fc4828a65032e226211fc9471e82252448e890b112e10620d6c50514ca27f464641378b921b6c3a58cf8821b0dc4478408f8b921b6c09b818918f206b411f86af0dea137436d81ad047e19ec2e48137145215c4005818918f21abc5a986f50c7a18ac32b863f00da182416082850b3e04344fd88f90502023c15680f312060ae428084ea85731c6444c88891aea23d2156c2ad1a5e0ba447a8f7711322284444876d1aea0ae2140c49f120a0ab46978f7705d2226445088890eda0a020d6c3cd05761d2c0d642bb8ae2172409b81890b3e) (ReplayFast.packedGroup 6 0x202049c00104621bea042c4a1094639141e18974802302142ef801109a61d2c37e8011058e0afc026408d89ae33fa030cb8d00c22b3a042c00900c600e405e408189921b7462c86fb00db0b0c3a840618a020f3471240398022135c01c4051914e236415a88f2808323e40c588f68073004401c85cf0db60024031805513221bd4161805100c201040268750808319fc33e804080c301442e786db0dea00240318991058601843a886b300da071c2d9840e80db173c00880510db61bd4004806313220b0c03087510d66086c35a89dd0b7601b436b8d2b001a12841f8881c80db173c00880510db61bd4004806313220b0c3a889dd023e09b2030c0510022015401c817d09a232f478f84ec80a300444c882c3001201542e786db0dea00e4031805100c200dc02085b70b6a069c0e283db001a0354036851905a901b600680630dea0024481875100da0fac36186090a2203c45db8a1102ca224c3b682ee80db00346b484a480c30f7c2dc81c7081e11d423b87508083010401b40518022173c36d86f513220b0c02a80390012018c01a81a904d22ae46f080df00a21d4406d8261137a0d6c250824507e2074a028c17d09a232f4721404181be15f436a80d51a5604941008041046d01360be8faf09a100e626d82c7132100460008011058e21da00dc2df14c1004600086db0022019c031809b000200e400d80110b9e1b6c0048a21048e162c14c8de88037002401c807f00220004031809b026e212c2c58de9111a221c5068f0f0abe184400d804d17e62422026c04d127a247404288e0809b283440f84830f52074479c8ccd0a0a3cda00dc8ad115222c445285e9115d004601c80630136002400889051d22014448180611e22006c026806519360ad415740519172014445d4061923624ec4848115067e0ab2028c8bd041222a46e288aa8037237465b8dc711dd0046161803900c6026c00480510e9e2dcc48280111206006c77840518ef60002026c10d055a23c200dcf1100223a445d1855f1d9e006c17b88e31b72238200dc8a911b63d8c739801a807300042e786db00c6022402a82bf0072037c02681db02860fe41ed8dc30019013601c804d00c213ba026c0010112173c36d8063014e0134011808100a1018601c80010112173c36d80f300a20134000803901e6014406f8da90511014622980af00190136031841b014d00e615f800100aa1b6c2e78ad700c6026c00482870072150c3a784148073018c4828001057e022400489031f12240447f88f911f6196c5b982b911ed00464828f1d17ea09ec44c40098192024c00086db00c6026c00480110e82138450386f915160b1413840118012032404980010db6018c04d8cc3013a21dc19882b1021a3c4401c811b1da21dfc2c2890d120e236c461890b1d3e3dac7b4810f0cb6227445082550a0a30bc436876d002100e60648093000217340cd80b10141002606480930002168c031809b015a002401c80c500da1d04030805108a6043406c82bf120a2dcc48080b9018e013404682e9055102e60318093013603140648061120a24042768413027623ea046c10f11321f4405c88f1059e023447d88ff04fa0e4c08340b991ea02e447c413b821a0722087c99b1e1d036604980c9000202b4062806d0e82018402880630012114c0e080070136043c37686f110f63c2c00b810d0162036410c410f802e018c049809b021a032400085cd016206dc06cc3cd11ea24044798905040a23ec47f81ad1792232202ac6db1a7501460368741018a02b404980010db6036427684e700aa014436b855b0a020324049800100c6026c4f9810d1e22241409f8bf511362d1c3d440d9818a01b43a080630126026c056800900021b6c06c842508be11742748051098a032404980630136043409f890511f2141415040d9887609fa030c06d0e820314056809300021b6c031809b0ae2070436b805509da13a40308c6f00460602036c0ad0012024c00086db0e1a043c2e18571154e28b403680d8821f032404980010db6018c062809b04e206cc38689e90a02052a062c0930002018c6c887430ef61c444f48017064a2744220843f19be2bac3bd81bb1a0214aa056c0930002037c05686db00c6026c7c78093000202b406280df01b103d63a08d0081b3024c00085c30db607e42768cdf09ce03d40ed87110e8208d2062c0c9015a03145b28b450e250316056809300021b6c031809b1f02092c05680630126026c7c08166817306b447b40af857e25da056c0c900c6024c00086db015a029c20d800d015e1c4c04d8d9116ba114c73440ad815e1c3437780930002170c2e7871305a6364436d80ad1c9a0cac20d808108a6043c36b40af8192024c00086db00c610ec05385cf0b86193c5b282150e221d0437784d90e8602b6064809300c6026c08d40a7815a098c053806c815b118434c8fe10062037c05c409f81f60844152832c812709bc09d8093013e24941038741123e03244938063125602b448e85050752391406882fb15762482056c09300c6027c49589250192038402384c91a522d2c7d8807905f6051c490409f91fe027c0648900813f135c03f82070e82024c07080c90942128c72280d101ae32f40a482fb013e2e4c0a388fa813f0384103874100fe128472280d901ae128c65e809301a2052417d809f0cb6)) (q (ReplayFast.packedGroup 6 0xacc0a889010f02261c05a412b80b20a6c0b6810b0b4215cc63041198b9e01dc400897e81bf3b1463784ec819b337c11a84e6816b1ecc0bf409d81f603342118eb680c315cc06f404389c6010a016c9010002173408b8905005a02d409e402d8002014c04e802d120a240c1f7805711e204347bb8899114222243b688f300c20bc40ae40f9834219c41a08d4a805b00b4038c0f1000100b61208001057a2e14038802c816b15e408c4071822e0a02016c05306460004661811700822414748813d1eaa226c44c889d113e20ac436883d00e223544b7893912d6251c76c89531176143c01680f9191d01c64448e91057a2e8c3808d6d1595014e2eb812b028e0af45148bd900a601c448280010ae203c46c081e3079a0fb405a890311ee23e45d388f4825704ac0a34071828e01c4095c00100ae04ac47840718ae6175c15e8a29000e16742cd8191078a0eec16c831f00e2009a095c77f025634020a3c1470292014c48283ef029604f402b88f1021a2da444c88a111121db448088f312060bc45d6836504aa23420a5c5d70002045c2b981188293051c04e8000828f241402b8ebc80872b741d48537110a323201dc89f107a226c415881f15ba346c0218c23007630ba029c14700a6025a0a3c5d701c20ff40044117822e114a09cc07b000101c60388efa82571d3c3bf40b784720002011c4dd0046312c0004023804613742ee874b0dfa11fc09584a5016e12da095c74b0bba3164083802309ba1bf423f812b03aa02dc0be412b872a00d4232826a804711fc3a585dd09ba005c0ea84110736008c09583cb020e316409c412b8e96177426e80d902560bd20a1c2bf17a905060318750819f033c4fe850e82530d0c0948366827f141468485390d422ce44468d74827b365447f413b8ce6180209bc13702822d5209bc0d7138504b665e829c804b0f1c2eb84d70822103422b8024812f1dfc02b88f080c3186c6b1403f8e2a1dfa015c0b3181223ec47f802b007e041c26988fd19fe005c03089050cce11fc0ea84b7079a0ea45a0406189a633fc460810711fa388404b806103f500fe3a680f3007e040e04688c080c323c478888d905620aea01fc8f911fa388c26b8851120a0af446c8061108e36b2015c8fb11fe157c0598c09007e040c164812d11f2030c47e8e2309ae241403088470055018644c885300c2067c47b412d9182005c47985dd020e23f4269855f166e241433387a51b8a04b44298857108e217444e8d550b0e17ac0ad8b8d199e05c411281dc825b2b3c1e681d4820700fc15888f30166229c47f88fb0d3e30240da82bf11b2040c00888f882070c042af81350b5e2614446888f112621243eb81df10c21db42c3805b02e62f4412c836d0f921f2c10f87bf0ea602ec1c789ff025900fe47988fb11fe302401f85df020623f409b88f909ae1bec59b86d30dba241447b819f113222246b68290826f1d2c26986fc8207302447d8039007f230447f88f30bba388c26b8879120a1bec37e88fd08921b4c36e874b0cce236447b88f9007e2b32059cc0911f623fc2ee8c9d11e6388c48281030e9623e409b825d17061b4c05988f71182112446c8d6d19b222640cf4137858e04da081c4db02061bf409bc8c10582112446c411f8bba11fc26e86c70dfa373c09c4023804611f40dc411b805e134204bc6d90e9a2c2416b8096822b331429e410f8db6133465483e10e9e094400b82c313210426270816e820f134c62540fd89a62892079c4d708a1006e2e6801a81e31d3c68040ed8a1a28ea06fc5d714e103662e989f4804b0f1c63a848114e21684012819281ab132436e80c9029e0adc03385df00a228840ec409f89b63d64163800901361284251898d013e0cb4017820d1a8d034e26686dd148e005c6548aeb0b9a0f8412885470345033e1a18b60818b19941a0871a817732bc2c4858702e60b32025c57b0afa012a05cc027030e01ba00acc9d002902ce03b823e81631bfc09e40ad80c62952006c00d03d5020e0448196800b018c002405382120022027cc2500110036069800c808b26b452b40078b2a018c056800700da014c0228bf100fa013c2cc84a30da61bac155405380da02b403186370ae61b6c2e18b1700a6020c15e8a231b0228a40068423035d020e056806d0db6013c2b98b170b86018c319862b000e18243a886f51206043448280bb001a062454d83ed1872195c7c389aa809f15cc02786d7073a0882036ccef00c602b40038ecd0c5618cc0318007010601b430480b111f21334059890280db26440368a068167096c0208701112220f444688f511ee372445340b1810618cc315800700c6325c661875080a7108434381bd00a502be0d280a0810733bc000404f88460f0460d40078c6e02b42ca86330ae6020c00380cf09d2089c00086db03821b5c680804f0e9e152c19780fc810718dc2b98083001a357c21180ed044e000436d85c303ee02ca041c595015e020c058800100fa05f2058c2850ae6276a057c6370c6a15cc4ba817d00021b6c2e1815f0dad020e31b859509da3d3c4d285f5006e02bc0008a53010605f2057c1ab0395020e6778082815b018c48281610b2a034427686330a02240c053c609084617dc4d682e705ca0ce413a40a1806e1a1c549409b89b600242518079183d021e043823d1dea0f940f24081808e) (ReplayFast.packedGroup 6 0x23c40028a830642229c480827700c6241403280e91242186c02880e480d71bfc246803b00c6137401680430e9e040454180631a0201aa016c005148e00b201dc0630075010e246805680771234000848d120a00ec02186ff005a015c01f40438076123404180968077123402b803b091a23c40218001007215e400d404391f201cc5d7888d103e123400a883910520a3c2f184f3008239f47ed804311ed01ce01d848d11f200141988001007215e400d804100e6020c46c407391ee229c279890100ea23ea01dc48d000a384401d806700e6000404788d880e70a3c10e88f88077001470886ff11f200ec3a88133043900ee0028e110bc623e4482848d007a0b0c2668041000215c4039890100762362039c091142e0f1418f403b8b0a13cc45388f7007602fc0398acc8117240c07a80b680971de440f80cf01160e344be85610cca0d043d4804b0ec6126405280a306d5027e00284d716e100f60028249003a00f201fc03f11e101860038060813b002c057408d8832142428584f709f217ca03eca1b1b5901de2bc8b8b028a073203ac61b1b1a1c02039c839027d00c601a80310469012e0aa8157045d012602584a280671d0c16440219eb22632006c00509a60362005c03101ae0034005807300420a0c115402180e6003400580d70042037c25040218f0e136c66f8073001a00cc5a184a7009200846bb40738466003606b84e9001a26b4092812300e6337a006c9ad01ae1e1c09282e7001a05a400286d680e7035c1708223083a11a404e80268093002c01881f519be129c171841b1c2a03ec70c8336808b0f040228e44807b33bc029401f9c9a080c25140058db2241436e86db19b2007c48180c91202197401e88f1000a013c05b8b6911421db4024804d91e2013c1b880c911b20bbc04f8c428093007c48180c919b21b74369804909ae292c194404989ae01d201ec01f120600f418e86d3009100f600f8903007a032436d86d100122634056403d803e240c004841d04e6009a00fc077003e1b740668295009a01cc06589010056383436985fb1bba00f479888f0807b0a540268c690196240401580730bf6108c36e88f711f6195c66c801f11f21b644828acd11362154221889f107a226444486790aba010436d86d30da2005458d8bb511b2399c03e8139004e229c0c2816b033a06c42d881b507a200f409a8cd1022901ce053804d052a032c480802b0db2007c36886010bfe10742118073004e079c0f48c6911e22414733806f11b21dfc00a808d0fe20b42039c29501962404026802b0da2029c2ff84230c0201dc66c88fb0aba1b64482801f0dba23dc06e807311e2038c31286270ef2031c0a6848b18d201f446c8f110efe1ea40da87e30079031e01081f318ae036c27440738da61b4408281f1047601cc06340a780ee013414a80cb120200ac36c8905003e1b740208609177a033407188f101a2029a071c6d9120a007c36e80410196240414a86d31b8223cc046822d0efd01de14a80cb1202013401586d10cee1bcc090842109da135c0ca404d99de0a5200fc0cb12020a54071807701ee001c00f804c81ef01dc06589010e960a54269802b177a128c07b811080ef032c480874b0dba1b6c03b811e81c7032c480829509a60a7c36880e300562ef43a584d50dba1b6c08f40e38ba6193410940cb852a1bfc66c86d9120a1a7c67783bc80ef01dc64e8022815f17442bc80ae816f00042698741016d031e62b8eb6816b015c7bb40918bb6063c15386d50d9d01c62bc87d880d30ea4268404981a204da014c59d03060634113401f94a6193200ac01500fd00761618bd4802b007c47d82f7005200743ea8277002a0a6c02c8c68802b007400a8179007b040c4794029911200a47968900805323ec00fccef003b222400e88f5175e23e200ec071000200543ea888905ee1bfc13b828f059605d448d801d1e5a249c2e4874b09ba1bf4158829710fa019446281191155007600086db0b461f5444482f71242316c2b88d870c1216740b68b3b0562049a00ac7d11112261419f860917de075c00e801f0b0a3024014800104ee222455889850c121f4419f8bef03ae007400f8585181200f43ea88751d0a038c21a87ad0e2a0a3c1658015049e14b40894015867e1f444448985003e16146048277051a140474280c715621aa43048bef03ae007401480e3086a1eb41b187d505ee0a3c16585df002a035463e88a10eda01a426984db046a3a0407f855d0fc21de40248a0480d31bec25182b1174100562ef82f704ee1b4436e86011c1a146426b84a300b200545878296807b123400080298af204ea00fc01d0d3e222455887d1067e3a140718985086a182413b87ad0faa00a44f7878102da218c31485e5181231e408e8889130a09dc3e8833f0f5a2ac421a8e8501c61f54014878113de2fbc3d9815102fe06d400f883111122ac43e8833f1d0a038c4c28435000614b427f40299b6a222455889850c12007401482b504ee1f5417b82cb0bbe229c47a88fb09b604ac2514029856a1bfc2468db5114e01dc7c4401d91122ac43e8833f1d0a038c4c2843517de09dc3d687d505ee02d401e87810efa1de43d987c50f221e844808987003a2cec15a8069091e032c01480910fc100760a8817f1562038c14782cb036a3dac5f3801d0052032a05ac2970536))) (q (q (ReplayFast.packedGroup 6 0x3c400a400b80c6003c0058903001a010402788f900ae23cc48280071182000c00888a6801b002c4818905001e010447c80071182000c453800d01c20b6c4798011821a39845fd400d9206001c0018879006603ca005c905001e1a7c0068007005a004447a8879057a002c01f400f801a001c48080c91206030c01688f5001e1dfc00588f0801f00340038003000a1ce4129867b0d6e0b22006c013001a23d4016800e801b004c00689010006001c00b88c1000a03c42e6810f10f203cc47c88f7057a0df41bb87430e7a23640128903120a2a0c47d807700fa23fa009c013002b022c01688f50006001c00285cd10f20b2408b817d04ca1b5a009c00d0022240c00285cd001215e405080350d12085c0fb80a901d62fe40f68df907b600c45914011805a23d437f80630ea203ca006c00700060324481802d11ea030c00682c910f1003600281fe800f000c4538005000e003447c801111ee004c48080c90112019c48188d9005a23d40318019001600546778038802b173c002828b0af20564779839b0261004e00188a7001a23e400888f7000e0014009890302c6005407380ef0e6a236400c8005013a002200cc90511e623c40868b24802b003447c8003114e001c009890302c623cc09a801111ee01042e7800511ea39f400a88d90366038439a88f1021a241432980cf1136227444f88a1105620f43b68cad19a234645af838d00120da41fe82ed02ee012c47d401591ea001c009890302c623cc00888f7001a23e400188a700ae0cec47840138d3e00b447a86ff001a001404f80e705860502008c07f0e2a001c2e78005002224040648067120600b447a84c901aa004c2b8808680270324481802d11ea001c038802a80231c5400680070b9e1a7c04088f5005a240c008816311e5004638a800d000e173c34f808111ea00b4481800500222364004828b03c22cbc75c4011801a23e400188a706c6001c2e7869f010223d402b88f1021a0bca006c007011600b447a84d3001a006c0248a08801b001c2e78005011600b447a80fd09a6015446c8063120a000c45388f313220ac40838901001a23ec4c388930eda04a44438a0d11ee0314076897d0116001c01688f5020e2404269805511b2173c00280fd11e6003447d8987110e2834031890511ee03b404580070b9e001401688f501fa23cc269805511b20c0400188a7020e240400688fb130e22343eb805b195e018c4828887141a03144c882b111261db409488490c3606d43c4877500260044034858c8023022c00385cf000a00b447a80fd11e6134c02a88d90602000c45381071202003447d8987111a1f5c02d8caf11ee1e74424861b13220ac40bd81730eae12243d48293015604bc05d400d811600b461f88f4800f0014000800d11f2022c03184d300221bfc05e801d0286001c46c400d80020034161809e801f013c481400d8002000c0028015013e039c2f180ef09ae0ac446c800f001a240a007c52d0e6a241406484d70082000c00482a3094612842108059197a0264274800f046a09e40058c9f0f3500560008047000213244818003000a03bc46c800d80c60032001c02311b200844798cc3003200543778003000a008c46c802111e635f43a684db143a024c05e402380f6000a010c019002a1bbc001809f002a000c26d82311182005447d80211206097c2d340158006136c00280150df5008600c86ef118223ec06489010e6a241400184db10ee23f432e81530c12082a00cc00309b600144fc824315161bd447988c111b2177460c890111f6097c481800309b608e2001c00110ee23d401682c701160b0400188d8802b0b1c46082c511e60b0446c800509b61bd400c8903002a018c482874b1202097c47d80430079006600281090031005600284db0dea0b140318f590946128400c89030ea2005466b864d079202e200ac063058e0b0405980151d99006626d84a300c60b1c16082b1000a002404d802105d20304037820f1e2201340308a5b05d5000e0318057120a000c4784015801601e45de84431da638340138ead00dd00360008007120a23cc00a8041001a23c4180828f0dfe128c25083b9135a04b419c88f9114e311c47b40158dfe001c00285e30dea1d4448288f306020a3c06a8019120a1bfc00285e30dea1d4406a8229135a005419c8085037e14041338609181206346714019845226b400285e30dea1d44677820f002a1f0c66d835d006e383413081ef1dde178c002819903fa073c36183f507fe3c6c2524015825a128a006c9050596005444c8bfa800f23cc003800109a60034147803b09a600143a586f50236294c5de400780c6001c02f4011800a0062006c0070022003200cc74b0bbe1bd2006c00d00c624140038c09130a2234424828f004602c402e86e4801b001c6048985111a255c12b8011000f000400c800d0bb2001c2b98028801b0004006890100c62414000800d11fe04f43068dc50079010e00a82f8803300040068063120a006401ec8f109a60014268804519ae02544d1403b800a0932016c6ff091a00ec0318905000a1374021884301b2014c01e802d0002015c4788065016a226400a88d880cb15c40028657027a171c03681c30215010e01d8005008601463a58d0280871bfc246803b00c6137401688d90dfe123401d806309ba00b4021806b1ef6) (ReplayFast.packedGroup 2 0x400588fd0dfe0ef401588fb000e230400188a7000a23e426b85dd03fe1bec47983ef05921e9407c800f11e20a0c5f080051cd5003e0468a6e801b33bc000c001001700340058007000617345c282c9001e03240618902801f000c00680070b9a002c5c280d30591003600580030b9a389c087400b8016)) (q (ReplayFast.packedGroup 1 0x324480865d001a23ec00080071182000c002804f001223cc26b84a10786007c46c82c902a61bec304802e801f003400588fd000a1bfc1de8051001a) (ReplayFast.packedGroup 0 0xfe002c47e800f1206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672688 : (runProg 6 (evenMask 217) (s1672688,get4 s1672688 0) p1672688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672688 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),(R u100 Z1839 100),(R Z2748 u125 125)⟩,⟨⟨(R Z469 u66 66),Z3861,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1237 u27 27),(R Z2061 u72 72),Z2840⟩,⟨⟨(R u7 Z688 7),(R (R Z4073 u27 27) u91 91),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z873,Z1634,(R u121 Z2532 121),Z3378⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u109 Z1892 109),Z2767⟩,⟨⟨Z527,Z3886,Z527,Z527⟩,Z1306,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2862⟩,⟨⟨(R u71 Z729 71),Z4095,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,(R u109 Z2420 109),(R (R Z3236 u59 59) u64 64)⟩,⟨Z905,(R u65 Z1679 65),(R Z2593 u122 122),Z3441⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3764,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2792⟩,⟨⟨Z577,(R (R Z4033 u27 27) u91 91),Z577,Z577⟩,(R u124 Z1417 124),(R Z2219 u105 105),Z2907⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,Z1543,Z2466,(R u124 Z3302 124)⟩,⟨(R Z977 u52 52),Z1727,Z2674,Z3519⟩⟩,⟨⟨⟨Z433,Z3806,Z433,Z433⟩,Z1196,(R u71 Z2000 71),Z2813⟩,⟨⟨(R u6 Z638 6),Z4053,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1477 u125 125),(R u124 Z2268 124),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z828 65),Z4153,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1586 u91 91),(R u57 Z2496 57),Z3327⟩,⟨Z1032,(R u100 Z1780 100),(R u100 Z2692 100),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R u100 Z1847 100),Z2753⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,(R u121 Z1260 121),(R u57 Z2078 57),Z2845⟩,⟨⟨(R u7 Z697 7),Z4079,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2390,(R (R Z3184 u58 58) u64 64)⟩,⟨Z880,Z1638,(R (R Z2563 u52 52) u58 58),Z3385⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3718,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R u6 Z1915 6),Z2776⟩,⟨⟨(R Z550 u44 44),Z4018,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1318 u122 122),(R (R Z2169 u110 110) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z745,Z4100,Z745,Z745⟩,Z1525,Z2427,Z3257⟩,⟨Z931,Z1693,Z2613,Z3460⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3778,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1168,(R u7 Z1968 7),Z2797⟩,⟨⟨Z583,Z4038,Z583,Z583⟩,(R Z1422 u91 91),(R u124 Z2252 124),(R u57 Z2926 57)⟩,⟨⟨(R Z789 u72 72),Z4131,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1555 u27 27),Z2470,Z3306⟩,⟨Z990,Z1736,(R u124 Z2678 124),Z3545⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3827,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1207,Z2005,Z2819⟩,⟨⟨(R u6 Z648 6),Z4058,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),(R u124 Z3087 124)⟩,⟨⟨(R u65 Z837 65),Z4158,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1611 u64 64),(R u57 Z2503 57),Z3335⟩,⟨Z1039,(R Z1798 u67 67),Z2713,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3668,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1100 70),(R u100 Z1851 100),Z2758⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3878,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1275,Z2126,Z2850⟩,⟨⟨(R u7 Z706 7),Z4084,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1510,(R Z2404 u45 45),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z889,(R u1 Z1650 1),Z2570,Z3415⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3749,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2783⟩,⟨⟨Z561,Z4024,Z561,Z561⟩,Z1375,(R (R Z2191 u44 44) u59 59),Z2890⟩,⟨⟨Z752,Z4116,Z752,Z752⟩,Z1530,Z2439,(R Z3261 u125 125)⟩,⟨(R (R Z949 u67 67) u91 91),Z1710,(R Z2620 u59 59),Z3491⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u7 Z1977 7),Z2803⟩,⟨⟨(R u109 Z616 109),Z4043,(R u109 Z616 109),(R u109 Z616 109)⟩,(R Z1453 u61 61),(R u100 Z2260 100),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z798 1),Z4143,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1569,(R Z2483 u110 110),Z3314⟩,⟨Z1001,Z1763,(R u100 Z2683 100),Z3560⟩⟩,⟨⟨⟨Z453,Z3831,Z453,Z453⟩,(R Z1214 u72 72),(R (R Z2033 u8 8) u36 36),Z2824⟩,⟨⟨(R u70 Z661 70),(R (R Z4063 u27 27) u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,Z2340,(R u124 Z3097 124)⟩,⟨⟨Z849,Z4164,Z849,Z849⟩,Z1617,(R u121 Z2516 121),Z3351⟩,⟨Z1048,(R u100 Z1829 100),(R Z2725 u61 61),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3696,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,(R u109 Z1880 109),Z2762⟩,⟨⟨Z513,Z3882,Z513,Z513⟩,(R Z1293 u58 58),(R (R Z2141 u44 44) u58 58),Z2856⟩,⟨⟨(R u71 Z721 71),Z4089,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,(R u109 Z2412 109),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z896 u66 66),Z1661,Z2586,Z3428⟩⟩,⟨⟨⟨Z368,Z3759,Z368,Z368⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2787⟩,⟨⟨Z569,Z4028,Z569,Z569⟩,Z1392,Z2201,Z2899⟩,⟨⟨Z768,Z4121,Z768,Z768⟩,Z1534,(R (R Z2458 u44 44) u64 64),(R u124 Z3295 124)⟩,⟨Z953,(R u100 Z1721 100),Z2643,Z3510⟩⟩,⟨⟨⟨Z421,Z3791,Z421,Z421⟩,(R Z1186 u8 8),(R u71 Z1993 71),Z2807⟩,⟨⟨(R u109 Z625 109),(R (R Z4048 u27 27) u91 91),(R u109 Z625 109),(R u109 Z625 109)⟩,Z1466,(R u100 Z2264 100),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u1 Z811 1),Z4148,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1581 u91 91),(R Z2487 u110 110),Z3320⟩,⟨Z1009,(R u100 Z1774 100),(R u124 Z2688 124),Z3568⟩⟩,⟨⟨⟨Z460,Z3839,Z460,Z460⟩,(R u57 Z1225 57),(R u100 Z2048 100),Z2836⟩,⟨⟨(R u70 Z673 70),(R (R Z4069 u27 27) u91 91),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2345,(R u124 (R Z3101 u122 122) 124)⟩,⟨Z860,Z1621,(R u121 Z2525 121),Z3372⟩,⟨(R u6 Z1063 6),(R u100 Z1834 100),Z2738,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),(R u100 Z1841 100),(R Z2750 u125 125)⟩,⟨⟨(R Z471 u66 66),Z3866,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1249 121),(R u57 Z2067 57),Z2841⟩,⟨⟨(R u7 Z691 7),(R (R Z4075 u27 27) u91 91),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1496,Z2387,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z875,Z1635,Z2537,Z3380⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R u109 Z1895 109),Z2768⟩,⟨⟨Z528,Z4015,Z528,Z528⟩,Z1307,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2863⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,(R u109 Z2421 109),(R (R Z3237 u59 59) u61 61)⟩,⟨(R (R Z924 u3 3) u27 27),(R u65 Z1682 65),Z2594,Z3443⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3767,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R Z1952 u110 110),Z2793⟩,⟨⟨Z578,Z4034,Z578,Z578⟩,(R u124 Z1419 124),(R Z2220 u105 105),Z2908⟩,⟨⟨Z784,Z4127,Z784,Z784⟩,Z1544,Z2467,(R u124 Z3303 124)⟩,⟨Z979,(R u100 Z1730 100),(R u124 Z2675 124),Z3522⟩⟩,⟨⟨⟨Z434,Z3816,Z434,Z434⟩,Z1198,(R u71 Z2002 71),Z2814⟩,⟨⟨(R u6 Z642 6),Z4055,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),(R u124 (R u100 Z2269 100) 124),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1587,(R u57 Z2497 57),Z3328⟩,⟨Z1034,Z1784,(R u124 (R u100 Z2693 100) 124),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R u100 Z1848 100),Z2754⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,(R u121 Z1261 121),(R u57 Z2080 57),Z2846⟩,⟨⟨(R u7 Z700 7),Z4080,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1502,Z2392,Z3199⟩,⟨Z882,Z1639,(R (R Z2565 u52 52) u58 58),Z3386⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3719,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R u6 Z1918 6),Z2780⟩,⟨⟨(R Z553 u44 44),Z4019,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1319 u122 122),Z2170,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z746,Z4101,Z746,Z746⟩,Z1526,Z2433,(R Z3258 u125 125)⟩,⟨Z937,Z1698,(R (R Z2615 u52 52) u59 59),Z3469⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3780,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,(R u7 Z1971 7),Z2800⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4040,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1428,(R u124 Z2255 124),(R u57 Z2927 57)⟩,⟨⟨(R Z790 u72 72),Z4140,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1562,Z2471,(R u124 Z3307 124)⟩,⟨Z994,(R Z1744 u66 66),(R u100 Z2679 100),Z3546⟩⟩,⟨⟨⟨Z448,Z3828,Z448,Z448⟩,(R Z1210 u72 72),Z2011,Z2820⟩,⟨⟨(R u6 Z650 6),Z4059,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,(R (R (R u109 Z2326 109) u110 110) u125 125),(R u124 Z3088 124)⟩,⟨⟨Z840,Z4160,Z840,Z840⟩,(R Z1612 u64 64),(R u57 Z2505 57),Z3337⟩,⟨Z1041,(R u100 Z1826 100),(R Z2721 u61 61),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3670,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1102 70),Z1852,Z2759⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,Z1277,Z2135,Z2853⟩,⟨⟨Z709,Z4085,Z709,Z709⟩,Z1511,(R u109 Z2409 109),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z892 u66 66),(R u1 Z1653 1),Z2579,Z3417⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2784⟩,⟨⟨Z563,Z4025,Z563,Z563⟩,Z1386,(R (R Z2193 u44 44) u59 59),Z2893⟩,⟨⟨Z755,Z4117,Z755,Z755⟩,Z1531,Z2444,(R Z3263 u125 125)⟩,⟨(R (R Z950 u67 67) u91 91),(R (R Z1715 u2 2) u36 36),Z2639,Z3495⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3786,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1178,(R u7 Z1978 7),Z2804⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,Z1457,(R u124 Z2261 124),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z804 1),Z4145,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1570,(R Z2484 u110 110),Z3317⟩,⟨Z1002,(R (R Z1768 u3 3) u36 36),(R u124 Z2684 124),Z3563⟩⟩,⟨⟨⟨Z454,Z3833,Z454,Z454⟩,(R Z1215 u72 72),(R (R Z2034 u8 8) u36 36),Z2833⟩,⟨⟨(R u70 Z664 70),(R (R Z4064 u27 27) u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,Z2341,(R u124 Z3098 124)⟩,⟨⟨Z854,Z4167,Z854,Z854⟩,Z1618,(R u121 Z2519 121),Z3352⟩,⟨(R Z1051 u69 69),(R u100 Z1830 100),(R Z2726 u61 61),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3707,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1113 7),(R u109 Z1883 109),Z2764⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3883,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1294 u58 58),(R Z2142 u58 58),Z2857⟩,⟨⟨(R u71 Z723 71),Z4091,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2416,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z897 u66 66),(R u65 Z1670 65),(R Z2588 u122 122),Z3432⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3760,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2788⟩,⟨⟨Z570,Z4030,Z570,Z570⟩,Z1413,Z2203,Z2903⟩,⟨⟨Z775,Z4122,Z775,Z775⟩,Z1536,(R Z2459 u64 64),(R u124 Z3296 124)⟩,⟨Z962,(R u100 Z1722 100),Z2644,Z3512⟩⟩,⟨⟨⟨Z424,Z3801,Z424,Z424⟩,(R Z1187 u8 8),(R u71 Z1994 71),Z2808⟩,⟨⟨(R Z627 u69 69),Z4049,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,(R u124 Z2265 124),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u91 91),Z2488,Z3321⟩,⟨Z1022,(R u100 Z1775 100),(R u100 Z2689 100),Z3569⟩⟩,⟨⟨⟨Z463,Z3840,Z463,Z463⟩,(R u57 Z1226 57),(R u100 Z2049 100),Z2837⟩,⟨⟨(R u70 Z676 70),(R (R Z4070 u27 27) u91 91),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2346,(R u124 (R Z3102 u122 122) 124)⟩,⟨Z863,Z1625,(R u121 Z2528 121),Z3373⟩,⟨(R u6 Z1067 6),(R u100 Z1836 100),Z2742,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3641,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),(R u100 Z1842 100),(R Z2751 u125 125)⟩,⟨⟨(R Z472 u66 66),Z3868,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1251 121),(R u57 Z2072 57),Z2843⟩,⟨⟨(R u7 Z694 7),(R (R Z4076 u27 27) u91 91),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1497,Z2388,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z876,Z1636,Z2541,Z3382⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2770⟩,⟨⟨Z530,Z4016,Z530,Z530⟩,Z1312,(R (R Z2167 u105 105) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4097,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,(R u109 Z2422 109),Z3247⟩,⟨Z925,(R u65 Z1685 65),Z2606,Z3445⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3775,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,(R u7 Z1965 7),Z2794⟩,⟨⟨Z579,Z4035,Z579,Z579⟩,(R u124 Z1420 124),(R Z2222 u105 105),Z2910⟩,⟨⟨(R Z786 u72 72),Z4128,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1549,Z2468,Z3304⟩,⟨Z982,(R u100 Z1731 100),(R u100 Z2676 100),Z3524⟩⟩,⟨⟨⟨Z437,Z3823,Z437,Z437⟩,Z1202,(R u71 Z2003 71),Z2815⟩,⟨⟨(R u6 Z644 6),Z4056,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),(R u109 Z2317 109),(R u124 Z3083 124)⟩,⟨⟨(R u65 Z832 65),Z4156,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1609 u64 64),(R u57 Z2499 57),Z3331⟩,⟨Z1035,Z1786,Z2700,Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3661,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1097 70),(R u100 Z1849 100),Z2755⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,(R Z1263 u91 91),Z2117,Z2847⟩,⟨⟨(R u7 Z701 7),Z4082,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1508,Z2399,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z884,(R u1 Z1644 1),(R Z2566 u58 58),Z3388⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3721,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R u6 Z1920 6),Z2781⟩,⟨⟨Z555,Z4021,Z555,Z555⟩,(R Z1320 u122 122),Z2181,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z749,Z4113,Z749,Z749⟩,Z1528,Z2435,(R Z3259 u125 125)⟩,⟨(R (R Z945 u67 67) u91 91),Z1699,(R (R Z2616 u52 52) u59 59),Z3470⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3782,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,(R u7 Z1973 7),Z2801⟩,⟨⟨(R u109 Z610 109),Z4041,(R u109 Z610 109),(R u109 Z610 109)⟩,(R Z1450 u61 61),(R u124 (R u100 Z2257 100) 124),(R u57 Z2928 57)⟩,⟨⟨Z792,Z4141,Z792,Z792⟩,Z1563,Z2481,(R u124 Z3308 124)⟩,⟨Z999,Z1746,(R u124 (R u100 Z2681 100) 124),Z3550⟩⟩,⟨⟨⟨Z450,Z3829,Z450,Z450⟩,(R Z1212 u72 72),Z2019,Z2821⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1483,(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),(R u124 Z3095 124)⟩,⟨⟨Z845,Z4161,Z845,Z845⟩,(R Z1613 u64 64),(R u57 Z2506 57),Z3339⟩,⟨Z1043,(R u100 Z1827 100),(R Z2722 u61 61),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3689,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1103 70),Z1858,Z2760⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,(R Z1291 u58 58),(R (R Z2138 u44 44) u58 58),Z2854⟩,⟨⟨(R u71 Z714 71),Z4086,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R u109 Z2410 109),Z3211⟩,⟨(R Z894 u66 66),(R u1 Z1655 1),Z2580,Z3424⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3757,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2785⟩,⟨⟨Z566,Z4026,Z566,Z566⟩,Z1387,(R (R Z2194 u44 44) u59 59),Z2894⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1532,Z2450,(R u124 Z3291 124)⟩,⟨Z951,(R (R Z1716 u2 2) u36 36),Z2641,Z3505⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3787,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1181,(R u71 Z1988 71),Z2805⟩,⟨⟨(R u109 Z619 109),Z4046,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1460,Z2262,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z806 1),Z4146,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,(R Z2485 u110 110),Z3318⟩,⟨Z1003,(R (R Z1769 u3 3) u36 36),(R u100 Z2685 100),Z3564⟩⟩,⟨⟨⟨Z457,Z3835,Z457,Z457⟩,Z1216,(R u100 Z2042 100),Z2834⟩,⟨⟨(R u70 Z667 70),(R (R Z4066 u27 27) u91 91),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,Z2342,(R u124 (R Z3099 u122 122) 124)⟩,⟨Z856,Z1619,(R u121 Z2522 121),Z3353⟩,⟨(R Z1053 u69 69),(R u100 Z1832 100),Z2729,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3708,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),(R u109 Z1886 109),Z2765⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3884,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1295 u58 58),(R (R Z2143 u44 44) u58 58),Z2858⟩,⟨⟨(R u71 Z726 71),Z4092,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2418,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z898,(R u65 Z1673 65),(R Z2589 u122 122),Z3434⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2790⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,(R u124 Z1414 124),Z2214,Z2905⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1537,(R (R Z2460 u44 44) u64 64),(R u124 Z3297 124)⟩,⟨(R Z973 u52 52),Z1724,Z2645,Z3515⟩⟩,⟨⟨⟨Z427,Z3803,Z427,Z427⟩,Z1191,(R u71 Z1997 71),Z2811⟩,⟨⟨Z633,Z4050,Z633,Z633⟩,Z1471,(R u124 (R u100 Z2266 100) 124),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z824 65),Z4151,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1583 u91 91),(R u57 Z2490 57),Z3323⟩,⟨(R Z1025 u5 5),(R u100 Z1777 100),(R u124 (R u100 Z2690 100) 124),Z3570⟩⟩,⟨⟨⟨Z466,Z3841,Z466,Z466⟩,(R u57 Z1234 57),Z2051,Z2838⟩,⟨⟨(R Z682 u110 110),(R (R Z4071 u27 27) u91 91),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1492,Z2348,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R Z866 u2 2),Z1626,(R u121 Z2529 121),Z3375⟩,⟨(R u6 Z1073 6),(R u100 Z1837 100),Z2745,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R u100 Z1846 100),(R Z2752 u125 125)⟩,⟨⟨(R Z473 u66 66),Z3873,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1252 121),(R u57 Z2074 57),Z2844⟩,⟨⟨(R u7 Z695 7),Z4077,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2389,(R (R Z3183 u58 58) u61 61)⟩,⟨Z878,Z1637,(R (R Z2562 u52 52) u58 58),Z3384⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3716,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1126 7),(R u6 Z1912 6),Z2771⟩,⟨⟨Z538,(R (R Z4017 u27 27) u91 91),Z538,Z538⟩,(R Z1317 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,Z1523,(R u109 Z2424 109),Z3256⟩,⟨Z928,(R Z1687 u105 105),Z2607,Z3446⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3776,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,(R u7 Z1967 7),Z2796⟩,⟨⟨Z580,Z4037,Z580,Z580⟩,(R u124 Z1421 124),(R u100 Z2251 100),Z2911⟩,⟨⟨(R Z787 u72 72),Z4130,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1550,Z2469,Z3305⟩,⟨Z985,(R u100 Z1733 100),Z2677,Z3540⟩⟩,⟨⟨⟨Z440,Z3826,Z440,Z440⟩,Z1204,(R u71 Z2004 71),Z2817⟩,⟨⟨(R u6 Z647 6),Z4057,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),(R (R (R u109 (R Z2323 u105 105) 109) u110 110) u125 125),(R u124 Z3085 124)⟩,⟨⟨(R u65 Z834 65),Z4157,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1610 u64 64),(R u57 Z2502 57),Z3333⟩,⟨Z1037,Z1789,Z2707,Z3596⟩⟩⟩,⟨⟨⟨⟨Z141,Z3663,Z141,Z141⟩,(R u70 Z1099 70),(R u100 Z1850 100),Z2757⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3877,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1269,Z2124,Z2849⟩,⟨⟨(R u7 Z703 7),Z4083,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1509,Z2401,(R (R Z3206 u122 122) u125 125)⟩,⟨Z886,(R u1 Z1647 1),(R (R Z2567 u52 52) u58 58),Z3390⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3746,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1132,(R u6 Z1921 6),Z2782⟩,⟨⟨Z556,Z4022,Z556,Z556⟩,(R Z1321 u122 122),Z2183,Z2887⟩,⟨⟨Z751,Z4115,Z751,Z751⟩,Z1529,Z2437,(R Z3260 u125 125)⟩,⟨(R (R Z948 u67 67) u91 91),Z1701,(R (R Z2619 u52 52) u59 59),Z3472⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3783,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1174,(R u7 Z1976 7),Z2802⟩,⟨⟨(R u109 Z613 109),Z4042,(R u109 Z613 109),(R u109 Z613 109)⟩,(R Z1451 u61 61),(R u124 Z2259 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z795 1),Z4142,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1564,(R Z2482 u110 110),(R u124 Z3309 124)⟩,⟨Z1000,Z1760,(R u124 Z2682 124),Z3557⟩⟩,⟨⟨⟨Z451,Z3830,Z451,Z451⟩,(R Z1213 u72 72),Z2025,Z2823⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1484,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u124 Z3096 124)⟩,⟨⟨Z847,Z4163,Z847,Z847⟩,Z1616,Z2511,Z3341⟩,⟨Z1045,(R u100 Z1828 100),Z2723,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3690,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1105,(R (R Z1874 u5 5) u45 45),Z2761⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,(R Z1292 u58 58),(R (R Z2140 u44 44) u58 58),Z2855⟩,⟨⟨(R u71 Z720 71),Z4088,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R u109 Z2411 109),Z3231⟩,⟨(R Z895 u66 66),(R u1 Z1656 1),Z2583,Z3427⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3758,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1146 71),(R u70 Z1935 70),Z2786⟩,⟨⟨Z567,Z4027,Z567,Z567⟩,Z1389,(R (R Z2195 u44 44) u59 59),Z2896⟩,⟨⟨(R Z760 u8 8),Z4119,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1533,(R (R Z2456 u44 44) u64 64),Z3292⟩,⟨Z952,(R u100 Z1720 100),Z2642,Z3509⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3789,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1184 u8 8),(R u71 Z1991 71),Z2806⟩,⟨⟨(R u109 Z622 109),Z4047,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1462,(R u124 (R u100 Z2263 100) 124),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z809 1),Z4147,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,Z2486,Z3319⟩,⟨Z1004,(R u100 Z1773 100),(R u124 (R u100 Z2687 100) 124),Z3566⟩⟩,⟨⟨⟨Z459,Z3837,Z459,Z459⟩,(R u57 Z1223 57),(R u100 Z2043 100),Z2835⟩,⟨⟨(R u70 Z670 70),(R (R Z4067 u27 27) u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2343,(R u124 (R Z3100 u122 122) 124)⟩,⟨Z858,Z1620,(R u121 Z2523 121),Z3359⟩,⟨(R Z1055 u69 69),(R u100 Z1833 100),Z2736,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3710,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1118 7),(R u109 Z1889 109),Z2766⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3885,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1297,Z2158,Z2859⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,(R u109 Z2419 109),(R (R Z3235 u61 61) u64 64)⟩,⟨Z902,(R u65 Z1676 65),(R Z2591 u122 122),Z3437⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2791⟩,⟨⟨Z576,Z4032,Z576,Z576⟩,(R u124 Z1416 124),(R Z2217 u105 105),Z2906⟩,⟨⟨Z778,Z4125,Z778,Z778⟩,Z1538,(R (R Z2461 u44 44) u64 64),(R u124 Z3301 124)⟩,⟨(R Z976 u52 52),Z1725,Z2646,Z3517⟩⟩,⟨⟨⟨Z431,Z3805,Z431,Z431⟩,Z1194,(R u71 Z1999 71),Z2812⟩,⟨⟨(R u6 Z635 6),Z4052,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1476 u125 125),(R u100 Z2267 100),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z826 65),Z4152,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1585 u91 91),(R u57 Z2493 57),Z3325⟩,⟨(R Z1027 u5 5),(R u100 Z1778 100),(R u124 Z2691 124),Z3589⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3854,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1235 57),(R u100 Z2054 100),Z2839⟩,⟨⟨Z686,(R (R Z4072 u27 27) u91 91),Z686,Z686⟩,Z1493,(R Z2351 u45 45),Z3158⟩,⟨(R Z868 u2 2),Z1628,(R u121 Z2531 121),Z3376⟩,⟨(R u6 Z1074 6),(R u100 Z1838 100),(R Z2747 u125 125),Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672688 ok1672688)
