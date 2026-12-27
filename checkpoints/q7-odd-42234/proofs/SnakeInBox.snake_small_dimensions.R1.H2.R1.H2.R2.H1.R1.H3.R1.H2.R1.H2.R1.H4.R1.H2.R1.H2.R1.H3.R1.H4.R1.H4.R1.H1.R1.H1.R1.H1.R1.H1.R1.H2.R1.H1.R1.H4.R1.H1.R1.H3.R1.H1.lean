import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192058031) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 16644104312) (lf 810742502000967812) (lf 810742502000967812)) (lf 139101174472885) (lf 8191327264458147414166)) (node (node (lf 1433735) (lf 2072701) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 117659824472116) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 100615985488019) (lf 3244315) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170915) (lf 128658296356966) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 436900846807679008)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 16174948557) (lf 62129454243881))) (node (node (node (lf 873787397950718084) (lf 508967238280806448) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 14228267092) (lf 127005875298467) (lf 127005875298467)) (lf 4362592303) (lf 12691900407449987481624)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 8338874188302428700867) (lf 139103322218701)) (node (node (lf 48932092846101) (lf 3244331) (lf 48932092846101) (lf 48932092846101)) (lf 103915996995733) (lf 5436448843) (lf 141302345375905)) (node (node (lf 14966579351) (lf 14228168788) (lf 14966579351) (lf 14966579351)) (lf 279256166205636634) (lf 14295916739) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 57728185999397) (lf 16912621692) (lf 57728185999397) (lf 57728185999397)) (lf 864796144299327646) (lf 423388948615282714)) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (lf 279253416822489110) (lf 14832738501) (lf 1859779)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 846779546229620890) (lf 414377900465750036) (lf 13429788191944845393964))) (node (node (node (lf 1417373) (lf 16577650871) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 12214255656) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 3293453) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912544912) (lf 126458199326806) (lf 864788446912544912) (lf 864788446912544912)) (lf 14027382981) (lf 1008928926708973774)) (node (node (lf 6241394717) (lf 3162467) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 14966972619) (lf 1892455)) (node (node (lf 12013838499) (lf 12886007872) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 48934106587207) (lf 16980484301)))) (node (node (node (node (lf 548883) (lf 1080995317913796782) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 1187864) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 9076798001593970114710)) (node (node (lf 1695919) (lf 8389361724) (lf 1695919) (lf 1695919)) (node (lf 3984766962290204688420) (lf 128654940913716) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 5570617411) (lf 123709890978005)) (node (node (lf 819742003734659206) (lf 3211553) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 131957099724906) (lf 12282388627) (lf 12282388627)) (lf 129206509478091) (lf 141302345490653)) (node (node (lf 4228112411) (lf 1089560) (lf 4228112411) (lf 4228112411)) (lf 106115288719541) (lf 1728595) (lf 1925227))) (node (node (node (lf 303109) (lf 132507192107217) (lf 303109) (lf 303109)) (node (lf 1035927981061849222) (lf 14630920282) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4228341807) (lf 15101272279)) (node (node (lf 1812127763) (lf 141304224686273) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 13758931139) (lf 9298167940976811344076)) (node (node (lf 3246879176145877762056) (lf 3211569) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103915996881045) (lf 6241787981) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 14630821978) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559979) (lf 14430134419) (lf 1071986469458493610))) (node (node (node (lf 9739988966106397196292) (lf 2023651) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3837174991453258285064) (lf 12482723864) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 122610379350219)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (lf 12027736550504384708614) (lf 6376087639)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (lf 135802505339063) (lf 1695823) (lf 15504007331)) (node (node (lf 1008911880453062800) (lf 1187975) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 35738222026797) (lf 121510330785989) (lf 132507057873101))) (node (node (node (lf 253969) (lf 8121024568) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 14362001448) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 68725987057755)) (node (node (lf 954862087519248516) (lf 3244303) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (lf 118761216065732) (lf 1004422578034032798)) (node (node (lf 10805813403) (lf 3195245) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 16040845519) (lf 468430992672604198)) (node (node (lf 12013887651) (lf 14362402902) (lf 12013887651) (lf 12013887651)) (lf 95509714816837451367415836) (lf 423386749323591750) (lf 62129856929895)))) (node (node (node (node (lf 1335429) (lf 1076488969238724782) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 12080783412) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 48934106603545)) (node (node (lf 270353) (lf 141304224653501) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 102266795671606) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 18143619768341) (lf 3178789) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 141302345490641)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 105565532897460) (lf 5704933395) (lf 495455339820105770))) (node (node (node (lf 1351813) (lf 141303419347121) (lf 1351813) (lf 1351813)) (node (lf 57727112241189) (lf 15436226662) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405495) (lf 136904298930389)) (node (node (lf 3025491222364862709779) (lf 141303956119745) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 13758931139) (lf 9298154428528259072156)) (node (node (lf 50031738740763) (lf 3309875) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 7315628109) (lf 7181492323)) (node (node (lf 53328528777241) (lf 15436128358) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 1744981) (lf 68727060930667))) (node (node (node (lf 368657) (lf 1859763) (lf 368657) (lf 368657)) (node (lf 58827026571307) (lf 14630469656) (lf 58827026571307) (lf 58827026571307)) (lf 292768064666533936) (lf 122610245066955)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 123159530176596) (lf 62126769446957) (lf 62126769446957)) (lf 14430101703) (lf 6376054815)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (lf 7010591510958326464662) (lf 5302214727) (lf 15906660517)) (node (node (lf 6644080675) (lf 1105960) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 119311307415701) (lf 15906726061))) (node (node (node (lf 385055) (lf 141303956299961) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 15704342568) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 131956025983066) (lf 3959873587) (lf 3959873587)) (lf 118761216065672) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 62128917192781) (lf 131407143297191)) (node (node (lf 29139809902627) (lf 15033491552) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 423386199232135190) (lf 7584210991)))) (node (node (node (node (lf 1597575) (lf 62129722499121) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 12483436602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592315) (lf 66526963769429)) (node (node (lf 1319057) (lf 140754468831420) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 119858981978166) (lf 12684992677) (lf 12684992677)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 48930482233367) (lf 3227943) (lf 48930482233367) (lf 48930482233367)) (lf 252230719546621972) (lf 981897982156300482) (lf 141302345474265)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 6107586627) (lf 131407546245323))) (node (node (node (lf 188423) (lf 1085498367919390896) (lf 188423) (lf 188423)) (node (lf 57728185999399) (lf 16107315312) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372703) (lf 1794139)) (node (node (lf 14161191059) (lf 1157563659344150720) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 1745093) (lf 6510338139)) (node (node (lf 10404369013426501156891) (lf 3178821) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913945638) (lf 15906480331) (lf 7181459491)) (node (node (lf 87046200935750735069642768) (lf 16107217008) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 102816351084699) (lf 51133264076821) (lf 68726792478765))) (node (node (node (lf 1417361) (lf 16712130775) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 16107044888) (lf 58827831894059) (lf 58827831894059)) (lf 292766964886405152) (lf 999920078253867210)) (node (node (lf 83418980732527781374738436) (lf 3178765) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 136353669906516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 4093878299) (lf 3211609) (lf 4093878299) (lf 4093878299)) (lf 9076653869361651826838) (lf 14027448519) (lf 15839543460)) (node (node (lf 6644129827) (lf 12214919222) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 972894631594852500) (lf 16175177933))) (node (node (node (lf 1302673) (lf 140754200477880) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 100067638165556) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 68725987057749)) (node (node (lf 47832446984211) (lf 3211543) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 128657893703776) (lf 3959840787) (lf 3959840787)) (lf 50033081278531) (lf 53332555735073)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 15101206735) (lf 1108012517094375590)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 122610110881943) (lf 132507192090855))))) (node (node (node (node (node (lf 155655) (lf 131407411994831) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 9076798002144061571222)) (node (node (lf 1695879) (lf 68726792364093) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 119858847760436) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 118208171532435) (lf 3277083) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 436899747296051232)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 132506252353741) (lf 66527500754985))) (node (node (node (lf 1089541) (lf 508967238012370992) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 4362592287) (lf 123709622509781)) (node (node (lf 1812111379) (lf 141304224751841) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 139103322218653)) (node (node (lf 3246879176145877778452) (lf 3260715) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103916265447589) (lf 5167996997) (lf 9445746397716005191888)) (node (node (lf 14966841503) (lf 14362001413) (lf 14966841503) (lf 14966841503)) (lf 270248416591036442) (lf 14295916691) (lf 129207851638955))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 327704) (lf 57727112224777) (lf 57727112224777)) (lf 864796144299262110) (lf 423388948615217178)) (node (node (lf 14161240211) (lf 3195139) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 6510338127)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (lf 101717107957927) (lf 15906480325) (lf 1859747)) (node (node (lf 864779649745649808) (lf 139271) (lf 864779649745649808) (lf 864779649745649808)) (lf 855786745484361882) (lf 414379549934518292) (lf 13429788193594314162220))) (node (node (node (lf 1679517) (lf 1117028512710705334) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 12482723880) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 1810525)) (node (node (lf 810733704834072708) (lf 3326221) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080961229026328720) (lf 128657222615126) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14564253893) (lf 1008928926708973726)) (node (node (lf 4093878293) (lf 3309923) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 16040714443) (lf 56631493189671)) (node (node (lf 11476983971) (lf 14227767303) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 48934106488855) (lf 16980484269)))) (node (node (node (node (lf 548899) (lf 8855513644349823500462) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 327697) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 1777753)) (node (node (lf 927837191354318982) (lf 68726725247036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 123709890977997)) (node (node (lf 963857191810515078) (lf 3244321) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 120410282221763) (lf 123710025179345)) (node (node (lf 6375596059) (lf 327685) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 5839167571) (lf 59930565173323))) (node (node (node (lf 565253) (lf 132507192107185) (lf 565253) (lf 565253)) (node (lf 1035927981531652230) (lf 15033171985) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4228341791) (lf 136904298930391)) (node (node (lf 3422740499) (lf 141304224555201) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 14295802051) (lf 8265136760400524181660)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 7315529805) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 15033171973) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559963) (lf 14698569923) (lf 1062978719843958954))) (node (node (node (lf 9740061023700435124228) (lf 2023635) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3837174995301750325256) (lf 12885426200) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356260913) (lf 121510733439179)) (node (node (lf 46730922074131) (lf 3260675) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (lf 13893165251) (lf 6376087631)) (node (node (lf 120409073868947) (lf 3195211) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 5436465227) (lf 15772442819)) (node (node (lf 1335331) (lf 196615) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 121510330785941) (lf 132507057873069))) (node (node (node (lf 385041) (lf 8120893496) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 14630469672) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 123159932829786) (lf 3959857203) (lf 3959857203)) (lf 972891882010476680) (lf 1843297)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 66524816023607) (lf 8781650092566125297862) (lf 495453140528185382)) (node (node (lf 15235113123) (lf 14630469639) (lf 15235113123) (lf 15235113123)) (lf 106115557187765) (lf 423386749323591702) (lf 7584211051)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 12214255633) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808193998979228) (lf 66526963769431)) (node (node (lf 401425) (lf 141304224522429) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834773) (lf 138555109113976) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 123710025113761)) (node (node (lf 10805829783) (lf 12214255621) (lf 10805829783) (lf 10805829783)) (lf 136351858475188) (lf 6107619411) (lf 495455339819909162))) (node (node (node (lf 1613957) (lf 132507057660081) (lf 1613957) (lf 1613957)) (node (lf 31339370061863) (lf 15704342545) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405487) (lf 16711885013)) (node (node (lf 10134659219) (lf 141303419248833) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 14295802051) (lf 9298167940976408625308)) (node (node (lf 50031738707987) (lf 3227961) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 14027432139) (lf 6913024067)) (node (node (lf 53330676293661) (lf 15704342533) (lf 53330676293661) (lf 53330676293661)) (lf 105015911276715) (lf 51132995625029) (lf 62129722712141))) (node (node (node (lf 630801) (lf 1728691) (lf 630801) (lf 630801)) (node (lf 58826892337187) (lf 15033171992) (lf 58826892337187) (lf 58826892337187)) (lf 292768064666533920) (lf 122610245066907)) (node (node (lf 46732801155093) (lf 3211529) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 126458065109076) (lf 62126769446953) (lf 62126769446953)) (lf 15503843527) (lf 123710025195735)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (lf 9076653869361651925158) (lf 6375989319) (lf 15235326117)) (node (node (lf 2886000675) (lf 12080021511) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 121510330671253) (lf 139104127639757))) (node (node (node (lf 647199) (lf 136905775325369) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 16107044904) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 136354072559706) (lf 3691405347) (lf 3691405347)) (lf 118761216049288) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 12396644407632502292496) (lf 1108016365720846534)) (node (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 119311441748119) (lf 7449960551)))) (node (node (node (node (lf 1335443) (lf 62129454063665) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 12885426193) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211759) (lf 53332287332377)) (node (node (lf 1450129) (lf 140754468700348) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 123157516910646) (lf 15906218149) (lf 15906218149)) (lf 14161600707) (lf 123709890928845)) (node (node (lf 48932092846103) (lf 3309863) (lf 48932092846103) (lf 48932092846103)) (lf 270245118056103956) (lf 1053955576194228418) (lf 141302345474257)) (node (node (lf 12819095707) (lf 12885426181) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 6107586579) (lf 131407546245291))) (node (node (node (lf 319495) (lf 9445818464107209818288) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 16643981329) (lf 31339370061861) (lf 31339370061861)) (lf 105015911309487) (lf 52233044189211)) (node (node (lf 10403111059) (lf 1157563658807279808) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 14295867589) (lf 53332690034719)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945622) (lf 14027432133) (lf 13060772241828601151522)) (node (node (lf 106113677910173) (lf 16643981317) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844221098) (lf 414379549934633028) (lf 68727060930637))) (node (node (node (lf 1679505) (lf 16712130743) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 16643981336) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 999920078253867162)) (node (node (lf 99516339626131) (lf 3195149) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 138552693194836) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (lf 9076653868811560468630) (lf 14966989007) (lf 15168209060)) (node (node (lf 3615787041520735256611) (lf 12482723847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738221977629) (lf 990909030104334484) (lf 16175177901))) (node (node (node (lf 1433745) (lf 1153058410315055288) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 102266661453876) (lf 4094009387) (lf 4094009387)) (lf 9445602264933327044768) (lf 53332555767837)) (node (node (lf 47832447049751) (lf 3227927) (lf 47832447049751) (lf 47832447049751)) (node (lf 92484965266054652776169490) (lf 131956428636256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829174300739) (lf 436900847076180048)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 16174948559) (lf 1108016365720617126)) (node (node (lf 11611185315) (lf 16107044871) (lf 11611185315) (lf 11611185315)) (lf 139100906021021) (lf 119311441649815) (lf 132507192090831))))) (node (node (node (node (node (lf 286727) (lf 131407411994799) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472861) (lf 9076770979996205891734)) (node (node (lf 1433759) (lf 8389492828) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 118209782145171) (lf 3293467) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 136354877866086) (lf 12550856883) (lf 12550856883)) (lf 113813212455107) (lf 123710025212121)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 16175079633) (lf 66528037642281))) (node (node (node (lf 73733) (lf 508966138500743216) (lf 73733) (lf 73733)) (node (lf 819750800901554310) (lf 14362484822) (lf 819750800901554310) (lf 819750800901554310)) (lf 34638576148527) (lf 14564384981)) (node (node (lf 3422724115) (lf 141304224751809) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 138550679928886) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 3246879172297385738248) (lf 3309867) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103916265447573) (lf 7315497035) (lf 8302034753247350751392)) (node (node (lf 8191210140627843104918) (lf 14362386518) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279255615845777434) (lf 14698602707) (lf 1071986469458690250))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 2066251531580122365960) (lf 12080021528) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 864796144030826654) (lf 414381199000682522)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 128655746220096) (lf 26941189365801) (lf 26941189365801)) (lf 12027664488512300269574) (lf 6510338079)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957911) (lf 15906611405) (lf 15772475619)) (node (node (lf 1008894837821505680) (lf 1187847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1548349) (lf 119311307530437) (lf 16175177963))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 12885426216) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 53332555817045)) (node (node (lf 954848892909928580) (lf 3162383) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1080969475564863632) (lf 131955757547606) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14564335815) (lf 1008928926708908190)) (node (node (lf 6241361941) (lf 3228009) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 14966972615) (lf 495453140528414790)) (node (node (lf 12013854883) (lf 14228185172) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 52232641470535) (lf 9298240007368015970476)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317913600174) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 1187880) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697964) (lf 53332287348821)) (node (node (lf 1187857) (lf 68726725247036) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 139103322218715)) (node (node (lf 963870385950048390) (lf 3277089) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 129206375243971) (lf 141302345490649)) (node (node (lf 4228112407) (lf 1089576) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 6107603027) (lf 59930565173291))) (node (node (node (lf 1122437) (lf 141303419363537) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 15033573472) (lf 26940786663461) (lf 26940786663461)) (lf 4228309039) (lf 16711885015)) (node (node (lf 3422773267) (lf 141303956250849) (lf 3422773267) (lf 3422773267)) (node (lf 4058562945784431853606) (lf 119859250413626) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1614019) (lf 9298167940976811344028)) (node (node (lf 50031738724379) (lf 3162419) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 6241755205) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 15033475168) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648939) (lf 14698569875) (lf 1071985919098699946))) (node (node (node (lf 79174032212100) (lf 2023603) (lf 79174032212100) (lf 79174032212100)) (node (lf 3837174995301750308872) (lf 14227767320) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738222010417) (lf 121510733439131)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 117661971955796) (lf 35737416605737) (lf 35737416605737)) (lf 14430036163) (lf 6376087583)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (lf 100617327796375) (lf 5436465223) (lf 15772442787)) (node (node (lf 2617548835) (lf 1105944) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 121510599237829) (lf 16980484331))) (node (node (node (lf 647185) (lf 66527433523256) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 15033172008) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 51133398294605)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 114362498449544) (lf 53332690051161)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 1712209) (lf 495452590436827174)) (node (node (lf 8338730055520019054755) (lf 14630838362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 396364601467912214) (lf 7584211047)))) (node (node (node (node (lf 1204359) (lf 62129722695761) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 12215001142) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 53332287348761)) (node (node (lf 663569) (lf 139104127525053) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 116560447045686) (lf 12685025453) (lf 12685025453)) (lf 14161584323) (lf 121510733455517)) (node (node (lf 31337759301653) (lf 3309861) (lf 31337759301653) (lf 31337759301653)) (lf 270246767524986916) (lf 129207314800843) (lf 141302345490593)) (node (node (lf 12819112095) (lf 12214902838) (lf 12819112095) (lf 12819112095)) (lf 136352328261814) (lf 5839151171) (lf 495454789460115498))) (node (node (node (lf 1105927) (lf 1153054011731837136) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 15704662122) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 16711950553)) (node (node (lf 10403094675) (lf 1157563659344281824) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 14295867589) (lf 1826911)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 13758980293) (lf 6913024035)) (node (node (lf 53330676293657) (lf 15704563818) (lf 53330676293657) (lf 53330676293657)) (lf 105015911276699) (lf 51132995624981) (lf 62129722712109))) (node (node (node (lf 9887797121271134814212) (lf 135255098540210) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 15435874328) (lf 58827831877675) (lf 58827831877675)) (lf 292768064666468384) (lf 122610245001371)) (node (node (lf 46732801187861) (lf 3227913) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 128657088397396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15503909063) (lf 123710025195727)) (node (node (lf 2214830107) (lf 3244369) (lf 2214830107) (lf 2214830107)) (lf 9076653869361651925142) (lf 4058707078566841499718) (lf 15906414757)) (node (node (lf 3422871587) (lf 12080701492) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 990910679573217476) (lf 139104127639725))) (node (node (node (lf 647215) (lf 141303956054201) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 16643981352) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 68725718605853)) (node (node (lf 47832447000599) (lf 3326229) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 138553095848026) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 53332555800657)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 12396716465226540220432) (lf 1108016365720846502)) (node (node (lf 10773096719422698307588) (lf 15436144742) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 103916399665309) (lf 122610110881991) (lf 7449960527)))) (node (node (node (node (lf 1597587) (lf 508967238281003088) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 12886089792) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211743) (lf 66526426865689)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 126456051843126) (lf 15906349229) (lf 15906349229)) (lf 15235342531) (lf 139103322218709)) (node (node (lf 48930482233365) (lf 3162411) (lf 48930482233365) (lf 48930482233365)) (lf 270246767524872212) (lf 1053962173398212802) (lf 123709890896033)) (node (node (lf 14966579355) (lf 12885991488) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 14430150867) (lf 130307900137643))) (node (node (node (lf 581639) (lf 1153054011731607728) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 16644186232) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309471) (lf 51133398278171)) (node (node (lf 12013723795) (lf 1157561459784024256) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3293509) (lf 102815008792731) (lf 102815008792731)) (lf 252231819058266134) (lf 14832771277) (lf 1892579)) (node (node (lf 123705863954589) (lf 16644087928) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221082) (lf 414379549934632980) (lf 68727060930605))) (node (node (node (lf 1417349) (lf 16577781975) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 16912449560) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3244301) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 119861129461846) (lf 132504104607919) (lf 132504104607919)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 16040730831) (lf 129757540286628)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 990910679573102740) (lf 139104396091597))) (node (node (node (lf 1695889) (lf 136905708208312) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 105565196386356) (lf 7315234859) (lf 7315234859)) (lf 9445602263833815416992) (lf 68725987057741)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 136354475212896) (lf 12282405043) (lf 12282405043)) (lf 58829979639883) (lf 436900847076180000)) (node (node (lf 8117414157133615939732) (lf 1106053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 132506252353743) (lf 9076870067985174806694)) (node (node (lf 12148056227) (lf 16107233392) (lf 12148056227) (lf 12148056227)) (lf 106115557138605) (lf 122609976533143) (lf 132507192090799))))) (node (node (node (node (node (lf 286739) (lf 1080995317913796814) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 196625) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 9076798002144061472918)) (node (node (lf 1695903) (lf 8389492796) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 126455917625396) (lf 7315365933) (lf 7315365933)) (lf 5033746499) (lf 105181121517887267174711324)) (node (node (lf 118209782210711) (lf 3178785) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 138553901154406) (lf 12282388643) (lf 12282388643)) (lf 120410416455883) (lf 123710025212113)) (node (node (lf 2080595991) (lf 196613) (lf 2080595991) (lf 2080595991)) (lf 94300641436780481776779288) (lf 8855446076609906966672) (lf 1621361844068098088))) (node (node (node (lf 172037) (lf 141303419363565) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 14630469649) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4228341815) (lf 136903762043093)) (node (node (lf 5570207763) (lf 141304224686305) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (lf 1459208065340948484) (lf 139103053717661)) (node (node (lf 3246879176145877778440) (lf 3178801) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101716973625493) (lf 5436448837) (lf 9445746397716005191840)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 105016045559987) (lf 14430134467) (lf 1071986469458690218))) (node (node (node (lf 1122313) (lf 6577340466) (lf 1122313) (lf 1122313)) (node (lf 3837138962656239321096) (lf 12214255640) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 860289795624386718) (lf 423388398255423514)) (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 131954281152576) (lf 35737416622121) (lf 35737416622121)) (lf 12027736546106338197510) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 8707854109071898132676) (lf 15504007363)) (node (node (lf 1008911880453079184) (lf 1105937) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 35738222026805) (lf 119311307530389) (lf 139104396091627))) (node (node (node (lf 918828892453732484) (lf 8121024600) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 14227767336) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 53332555817037)) (node (node (lf 954862087049461892) (lf 3211535) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (lf 14564335813) (lf 1008928926440472734)) (node (node (lf 6241624093) (lf 3309929) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 16040714439) (lf 495453140528414758)) (node (node (lf 15235080355) (lf 14362001415) (lf 15235080355) (lf 15235080355)) (lf 95507501207548606221221916) (lf 47834326425623) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 1080995317645164718) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 12080021521) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808194401697948) (lf 66526426882133)) (node (node (lf 139273) (lf 141304224653533) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 3615931174303144902723) (lf 123709890977949)) (node (node (lf 963870386419851398) (lf 3293473) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 6863008549520194945170) (lf 136355548954736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314784459) (lf 123710025179297)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 5704933443) (lf 495455339820105802))) (node (node (node (lf 1220741) (lf 141303419347153) (lf 1220741) (lf 1220741)) (node (lf 31338833174565) (lf 15435874321) (lf 31338833174565) (lf 31338833174565)) (lf 4228309023) (lf 15101272277)) (node (node (lf 5570256915) (lf 141303956250817) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 123157785346106) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 32437673615379) (lf 3277107) (lf 32437673615379) (lf 32437673615379)) (lf 828761849185206420) (lf 7315497029) (lf 1859683)) (node (node (lf 35736342732825) (lf 15435874309) (lf 35736342732825) (lf 35736342732825)) (lf 103916399648923) (lf 8043744303020015894674) (lf 1941613))) (node (node (node (lf 237585) (lf 1859795) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 14362001432) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 121510733373595)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 119860995244116) (lf 62125695672361) (lf 62125695672361)) (lf 15503777987) (lf 6376054863)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 6376005711) (lf 15906660549)) (node (node (lf 2885984291) (lf 327687) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 121510599237781) (lf 15906726093))) (node (node (node (lf 253959) (lf 141303956299993) (lf 253959) (lf 253959)) (node (lf 129205167022243) (lf 15435874344) (lf 129205167022243) (lf 129205167022243)) (lf 106115288670369) (lf 68725718605909)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 118760544960648) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 62128917192783) (lf 135805726941383)) (node (node (lf 1351717) (lf 15033171975) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 423386749323493398) (lf 7584211023)))) (node (node (node (node (lf 1335431) (lf 62129722695729) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 12482723857) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244535) (lf 66526426882073)) (node (node (lf 1187977) (lf 140754468831452) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 117659958689846) (lf 15906250925) (lf 15906250925)) (lf 15235326147) (lf 139103053766861)) (node (node (lf 48929945346069) (lf 3162407) (lf 48929945346069) (lf 48929945346069)) (lf 270246767524986900) (lf 129207314768067) (lf 123709890961617)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 136352328261812) (lf 5839151123) (lf 131407546245347))) (node (node (node (lf 73735) (lf 1153054011731837104) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 16107044881) (lf 57727649128487) (lf 57727649128487)) (lf 106115691372719) (lf 1117015867454570708)) (node (node (lf 12013707411) (lf 1157563659344281792) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 1679557) (lf 53332690034775)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 14832738507) (lf 7181459523)) (node (node (lf 87045020344130017658339344) (lf 16107044869) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 51133264076869) (lf 68726792478797))) (node (node (node (lf 1286289) (lf 16712130791) (lf 1286289) (lf 1286289)) (node (lf 58827026554915) (lf 15704342552) (lf 58827026554915) (lf 58827026554915)) (lf 292768064398032928) (lf 120410684874907)) (node (node (lf 83417800140907063963435012) (lf 3326217) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 131955623329876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (lf 9076626847213796245654) (lf 14027448523) (lf 15839543492)) (node (node (lf 6644097059) (lf 12214255623) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 990910679573217428) (lf 16980517101))) (node (node (node (lf 9961593105864873607174) (lf 140754200477912) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 16912449576) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 53332555767885)) (node (node (lf 30238650327059) (lf 3162391) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959840803) (lf 126458870415456) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 53332555800609)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 14027448525) (lf 1071983720075411622)) (node (node (lf 10773132750418740527108) (lf 15704342535) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100906021045) (lf 135804653084887) (lf 7449927759)))) (node (node (node (node (lf 1597603) (lf 508967238281003056) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 4362592311) (lf 66526963769369)) (node (node (lf 1204243) (lf 1153060608667254972) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 128655075131446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161633475) (lf 123709890928797)) (node (node (lf 48929945329673) (lf 3195179) (lf 48929945329673) (lf 48929945329673)) (lf 101716973740197) (lf 1679437) (lf 141302345474209)) (node (node (lf 12819095703) (lf 14227767301) (lf 12819095703) (lf 12819095703)) (lf 279256166205636650) (lf 14698586323) (lf 131407411962027))) (node (node (node (lf 1122439) (lf 1153054011597390000) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 16912449553) (lf 57727649128485) (lf 57727649128485)) (lf 864796144299327662) (lf 423388948615282762)) (node (node (lf 14161207443) (lf 3162371) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 6510338135)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913847318) (lf 15906513101) (lf 1925347)) (node (node (lf 123708011454623) (lf 16912449541) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 396363501956268052) (lf 13429734148749316948012))) (node (node (node (lf 1679493) (lf 16577781943) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 12080021544) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 3260685) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 123159664394326) (lf 132504104607917) (lf 132504104607917)) (lf 8486466157489704943750) (lf 122610245099679)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 35737953558581) (lf 13893198023) (lf 15839297700)) (node (node (lf 11476967587) (lf 12885426183) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 1761367) (lf 139104396091565))) (node (node (node (lf 1302663) (lf 140754200232120) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 68725987057693)) (node (node (lf 84023517546408279781031942) (lf 3195163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 138553498501216) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 436900847076114464)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 15101206733) (lf 66528037642343)) (node (node (lf 12148121765) (lf 16643981319) (lf 12148121765) (lf 12148121765)) (lf 106115557138589) (lf 9076798002144061571270) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p2473924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31061018338986b0a640334c318cf22212611c7af1041308608d89869837216c43e4c178e7e215260ac14b0189112e1be886a8237112c4dd811b070a262a08dc44b023626ea5ffc8f712e6241a5ebc02b004e2f5a5e4c2ff07d60caa08dc11b10d523b639e877491a301dc46888ec8897112c07a89931792046c5ff4c1387a60e825ffcbfd17d62ffa5fec85b17db0d7443e4bc9889603d44c9811b17922fb45fe899b180f0e3461a4bfd980a06d461889aa97df164c35b864097db30cc4c94bc993262f244d588b11146266c4df8bef131e0e2c5f64bc9932630140da8bfd13352eae2d28c208897268c225862d06ba2e9642c887c8897268c31689a3183a268c31689a3023603ac0158027174a266c45888a5135626fc60d88af136e21642ce8605097a135422589ae974b268c31689a3023603ac5d2899f10b22eac5e489aa97cf0e2c43e4bc98056009c6114bab804e00940da8128974b268c42c811b01d62df42ce8027004a04a40da89ab0e122c6208dc11917ce046a4bfc14b078525de3ec806691931e0c434418d8802226a08dc18d1376268c075861d133e046c60a8b8b09aa304a0c6c9a3031a266c30580eb183a216430588b1115e305c4d589b7133e2e945c589af097a112e3f6844b1326301c3b587811315112e1c6887c831b2f244c9818d0c1630ca0c6cbc91326268c08d811901d600044bb8c41031a03fc47d88c911d210545f1898f10b225fc4bb8421083201dc4cb85491756080c4c58029004e0094122844b06393106623898f10b2262c62089af174a310a620cc47131e21640148027004a31044d5861b174e267c1758b8b09a2265c5d5831d07ba26fc450820304921e044db4c4787162164622c60b10f92f264d18bc910b2303630588769793268c08d811901d6107c6068bc9131d310e4d588a317de26fa606c859131630344d78ba5188226aa606c9791302008c42c804d13161124305820d181a31044d588bb0c36267c2ce887d097217642798327105e1d7a620c8ad136e30fe1698456987b1ebc4434c3b8fae30e625c8756986f1f6441f4c1f8fba307a61ac85b10f130c63188beb133d2fce2188bf297cf03d44c980eb0052009c30586170c2a046c4dd89ab186622c44518c31133626fc20a8be317cd30ce42d8876986322c4456899b136e115c169898a985f1cf4616c4d50ee530ae15e808a985319a437e4c27871621ea612c6290c05308e2df8b8d0b12269c610c6d30c05307e3ef8066983b216443b4c07971613546034c1b97ae267a60cc85916f9305e30e861b135622c44dd4c1590ba304e4d788690f06262a608c4b90eb52e9630d8ba4981f1fcc3b64c0d90b2228c45089ab136e186c4cf8b8b097a13544d787ed0672210c3b64c0b896a1752604c2f10671249e49388fd92e623f2603c9af041a262a602c027004a04a2601c1a3088923fe4ba88fe98030c141f883bc97ff18cc4cf4bfd871a216c5f5899f17f718cc43e4bf98a0a12825fbc5170cbd2fd61fb83bc97e70c141aa4bf186521d725f3cbe7131d2fbe014802717cd2fb642d8beb133e18c443e4beb8056009c5f24be98976019a5f3c3dd06392f962c585be97c7216c17e838b06a92f861e6888897bf1b7428a866097bb12bc2ea4bdb8fc6019a5ecc4cd0c092f5e33c85c297ab1a9444b4bd390b218ac5e8c8b110ed2f3e313887c971b00ac0138b8c979b0e3c43c4bcb8c5a21da5e4c029004e0ba418c4bc785fa0e241aa4bc58dbe18225e1c5170cc12f063158b84977f100c0334bbd897a18125ddc8590c5a21f25dcc731176f1fcc3b24bb58cd222225d9c41908a12ec61848307004124664b88918975f22945d6c38d10f12eae182835b130225e421e843b01152ea61758ba78052009c18c4ba5933e2e8e26a8b8a974312f45c54b9f897213ca5cec7cd11312e6e3198876973312f42f44b97871e22bc43c4b9589aa1de24a2c97112892e4e39888468d8f164c36384c30bd12e461c48b88971f12f43b24b8d8b1a16fa5c5c59d0c4a18125c4c40108f92e1e17e885b07160d5a5c2c8ad10ed2e0e42e84d50c5a1de44278604924725bc4914b8185d60f4c18a4b7f8b1a211a5b6c53716d92df62ce86270c052dee174831708a6044419d4b798906148c28084a7129225cc49c4b778eb61d642a187db00cd2dc62b38b7096eb09bc3d64b7390ae21525b8c2c101152dbe3a4802096db14e444b4b6b84c20efa5b4c74310a92d9e07d80f916c52d9652980d315092d8e109821516632cc40064b61818e16f25afc1ef0eb92d76063831896b70ef40d1865a96b3052c32d4b5781ea0cea5aac20d06712d4e100875c96a316b42d58020969f1a5c0334b4d87f62cea5a5c30b061a00825a4c7a70f5a0a7429c8066968f239c462c055118a236a5a2c7e90ecd2d0e45f800c96831d2c28b87aa967f1d2c3a68020967b003402a88bf12e623624a8c94912e6254259dc7d50fa6019a59cc2ff07d60ef259bc3dd110d2cd626a85fe9667132c28884a0966301dc461897511cd2cbe4738076965b125c24987a496571dfc4344b2981be1762593cb1510d52c961b5886a96471dfc4334b21950e1dfc5454b1f86ee2a4a58ecb1b15260e045304b1b86de0dac5324b198972175258bc36506d629f258acb15162e2b343098ad0962f18643078ade962b2b64573860d15f9) (q (ReplayFast.packedGroup 6 0x2d2e24987569017350c03d805900ae26144e4807d00b635bc4058d79147a35ec6be880f10ae1d5c3ac88771ae6228c35584b30b92146442a87ab169609c26bec07b00fa20326bdc07b00fa35ea6bccd6f101601ec03e8d791af71f34406480b80f601f439f873d101535e66a18a29013a025c6bc8a31187228842c684f1097a1354512860f0d9217a26bccd6f00f601f43b0880e9aef0c0c42a4d7380fa016c00f81df0a321eaa6b7cd430e0a027404c805700b61f5c6b7873f1ae635d661c86aa9ae7229c3954d718fae027404d88a1107d35be3eb809d0136015c02d8d6f0e7a1d5c41f88a709721aaa6b7c07b00fa20426b6c59d0bfd358e25185ba9a87358c6a1863514792e2604d8099071e2e226b5c01b003e16ba6b4c8430671359e19d8b67067123a647480769a87182c4358d630e32350c6b2ca0917230e0c1b8837d143a28545c88a109a870d746b187190cc629046a18a09070628726b1ca2900ae016c35585cd0c4a28b435c860b144a164c04e8097195a17a26b0c4271999357e39e8a309abb0f141e04d5b803a052c66b4d598f6222126abc0c7062d3556429851716820ee43304d538b2633da6a8c86907022832382cd510e0a01f403c86e70d121ba26a8c7051a9f18946a24d4d90b2189c43b4d4b90861d9a6a4c80f0f49351e17f83bc9a8b027404b8b9e9a87026c04c8d0908f935063d788849a7f0f4c4444d3d8f0a21a269dc785141934e643e838d117534863f487310ec92ef60758bbc9a230ba418a4d05860a0eea65fc0df066130be30f8cd88e0b34446828a2100b6015c3828a2d0d5630bc51c8d21197d1e7e3cf83c29a6f18644334d218f8e027404d8d350ff220fc51888a1147a18646908866997f169465f4d35813a026c41e888f107134ce04e809b114220f265fccbf147a2284687c859179532fe30c886b013a026c03e807b0fae20fc41c88a91022287442e873d06ee0dac42a8cbf142130be02d80570e0a1aac3248d050b4a28b46888a210cc601f403d88131a1e28544308d35147a34cc4068d2b185e28c269ac8610c5a34bc5188d351a6628d269ac7ed0e62027404b84f1097a1d943c08a0c9a6701ec02c87cd0e7e1eac42a8305060e09c2687ca210d6a343a698c4d51461343e6878a3d0c3221ac1b88a089a1f343c5188d2f813a025c696c4d50c5a13c2687cd0f1a562eec51e4d2b8c322c8a687c35d1a1e28446958b2b147934ae1c78a09143a34a630d8d27836a1bf2687c35d05d22cac51e88590c5a21dc4528a1d1a1e32aa692c1ef1a47034c18c4d1b841a1d9a382cd050e0a1c2468d8c1d1479347e17488469a37288468286d31452163468d8d1f142134863c18a0c9a3f198c5048d1d8c3a323268dca210e12344468d8a151a2a026c04c835d06d62e2450e4d1b9722346650e8a091a2f187466c4d1590d618745044d1380ae261408280e49723026c04c8b909a23341402d80570d661b4c3584d0580fa01e437387051a09343e1068a0c96df27244c2874716dd34165108d05147a2824512860f1a1b2d0c4354d0b818e33a2684c3c5111134165128a210d6a198c6818709141234145088d078c22323a682c58b184e28545048d0181ea3402681c07d00f21b9a680c6110bd533fe3078cfc984f216c6134cfd8b1617aa67dc0c701a60cb45084cf98186053a67bc0f50bd533d6169881e99e7162c2dd4cf18b5a0532677c38d142933b625185be99d71afc37d4ce98b1616f2673c1ab0e013396110877c99c708843bc4ce18d1a226a66fc58d0b7933762c68cdb8cca16f266cc38310d5335e28d866099ab146c32f4cd38b1619e42de4cd185d232aa667c09b013201ec03c887908f6216c2234ccd85e20cea665c38b05fa0caa664c415084e11e41f88a18998f0d744354cc58b2a2302661c0f51983105c19d4cbf85fa285265ecc31145932ee3d7889c997306d465bc41908a532d62c78591167932ce1808303004132c64508878995f0bc44234cad897a13b2655c41f067132a6305886a918725d44614ca7836a11625a3cb4700ed329625e85ec994718bc5104ca181ea0cf264fc2e9067532763ca87910a4a140264dc0cf062d2f960698be499331fcc3b34c97836a1c0264ac37705d60f1c18a4c938b161afc2f448d991b20152648c8391471323e2c58c8d81a616f2645c60b10cd2d0e1c28a0c918323045a14c8987ba2222643c0d3062d2f7e2d28bde92a3095412d86410c7e04b409984ff09ee2cf24a4c9510a01103e4b98948881b103c030840c990b167c32d4bd59152320c5df87dd17a9320e44d88990d4e307a61bc583186d320605e8108977f10145df4c7f8a7e14ec3ab4c7d8b4a16743584c7b9002087c3ba4c7598ea31e635087e1112d31d65ed8c7498ef0704351872698eb225c44c86a3177d31ce5b68518989713746254c7190ba169c26d8c6f0ee6182440087ff020e022a637c01f09b61dcc3bc8801044931b6316863515bd31ae400883c98c7317c3f087e318c531a64d88c678e7a1d6a632cc5f0fbe1f74631cb4f00ce3186202889a98bf225c44c8403169d31762d286610cb2182405d86990299316e0c9819f08f12d3e34c8b4e98b310041964c5789a61dca62ac84f0bb1314e1bb886a98a320fc15a8834989f0a6c0334c4d89a6312e3ff877298931ebc3ab4c478c1e2faa621c6b70df9) (ReplayFast.packedGroup 6 0x2932715c36316ad38a631485fe9c4f080c25e87789c4b1e6c3ac4c4b90ba312a616c85d1859388e3ce865e9c43187c2254e1f90ba2152702c6c9159d239e30b886a91b738243fa807711ce25d446d8e050f721edc02a4e1d8c3e21aa70dc4ad094138664438ada9c2f12dc3af4e158f9e1e9429a87569c2706741de4e118f921f2c0334e0f96762262706c2670775239647280769c170a441394e098cfe381e1f288889c0b221c44283e507c619f402a4e03819e0f9418b4e0182ca0c5a470c05512be23826ffc6c90b2617a26fec669159d37ee41b853f1079379617480f51bc937e625e85fe9bef19a46ac48c39186003249ec95f127936ee6dd87009beb1d5c25b86b2927725c449d4df384da0eea6f8c84519ed37be3f6881e9bdb0fc444c4deb8c2e21b26f4c1e503c60eea6f3c8510e7e1d0c13983ba9bcb0d8c19e4de38cd222126f0c6630df9377e07a8a4c9bbb0f146edc7b1110d37661e288869baf0adc1e14dd584261cd43b34dd384de0eea300c84b0c0137461b288689b9f12b43ab4dcd8b0a20fa6bdc30d1af5372e26685fe9b93169442a4dc7832205a40e24dc590821d9a6e1c513094137062c98ace9b7f22cc6dec585107936ee2b684f09b7312dc3ab4b4987860eec0b68b489b6f1f343d349778fb625da4a0c973128136d61788427074136ce110835a9b63167c349889b190a36be32c829d02da2db40334b7d8e7a11062698778887f067c0d18b7c86b31104042843e86a30d64426835099c71d2442f8ce2976729b457d8aaf05a62eca67cc30510aa0eec1e0843d19f136b621e8b709b570aec1394da98d4e1a940334da78d421a8c0334da58d7a1c042a685e89b47018c032840a9b43068c2214d9f8c1a33ca6cec32f065605dc0724d9b95660f345624d9980661d6a6cbc2f1082e0ce2615c0431855365601780330bb1364e17582e9152136462ce86270bad33be00e801f19dd363e32d865d093e146a472c97311c93616249851a9aff18cc5794d3b805e00cc2ed4d1385d60c521a6c1eb069a202c3498a210d1a28b435f86630b1618342de85eb0dfa04445044cb3822233a21a6cb5106992ec6193875a869b1c1404e809900ae016c359834d0c6a1caa1a6c1eb069a177c04e8097139201f438c84f309e212b426f4b3f930a2724659434d967e0d345168745101607ac3318bb114821a4c3e68a2119f71d5c66bc58b0c1a358a5d8c34d00ae016c44086b316a318cc6a2434d967e1d1440588570e0a027404c86630d1a290431a872b1162287443e89851392221464487af14220d343ac4b3f967e215c0f5866310ee2d4445688af145a287435f8a09173318546934b919ab228e25a8ca35167e2d445208a390f622dbe331888496a307ac405809d012e1a343498a2d1442162c30686bf1ae52cfe39e805b167e015c31a86330d652cfe6b881eb10161a4c510858b0d1a28b4305885700f601f440686bf17321dca1a6c31f03fa2d4442a41eb944a0d3451e862d144a0d3451e885910ee2894382834d147a216440585a50c06335c0828b910bfe2cfc42a868d145a1a4c5108a090c36344c0758893114a28740da81eb068e0cb467d8a1106ea048a59fcb6f1a762ec20f5c07900ae26144e4807d00b621440f58b3f0776053269dc4990cc1335e382880b144a16941a68a3d10b2180c03c89c900fa016c0848c81182e31725c8cb91069a28f4512805700b6189c31586b2972335145c84b3f967e21525c8c705144a0d3451e885910161694520809d0132015c02d86630d661cac45688b11a752cfe59f849d19ad0d36512805700b62e441a68d4f0d65350e3128d42869b1c1404e80991abe202c3448a21069a28e44598d1883d701ec02c8985139207aa6afc6290e5534ae39887f31a352e464058693144228941a68a3914122e444548d1714392e46405868d145a1a4c5108619172221aa62ec01d0176335a1a6cd7f0c4a202c5108d850d1a28b41a6885d18b90d36510880b1b0a1a345168d2b06991e8e3d183c29a5734ac6af4d898fda1fac5188745146907ae0f58b3f04e50d3640585a51b122154382880b0b4a18241a68079139232026c6c4270675362626a8d889b1703040a64d89901636143468a2d18ba28826c3c7cd1aa90d364058d850d1a28b4510834d18bb34ac5184bb1930a27245d84b6f80f2015c182830902990d363828861101616946c284d50c1204145b7881300f226144e4834d10aa21842d28609020a0c141838c5d0a2e00821a6c07b00fa21541a6880d0ef936166bf805700b618a43594d838e7a360617e88549aff34c45048d7f144218744334d7f90161a24516861f10cd35f618288549af702ec1de4d75836a1c0a6b9c5e91adf12f42784cef861e2152664c09b013210546648cef08f534ce3f38d329993026c04c8cc89aa3215c43b4d438b3a217459a4d3b943a28e45f08a19191235645088a351a6b0bfc60b480b9a86202c02d80571a8a1ac2405c80b1a7634d451c4d3b9aea35bc51e8d431ae61a744558a21143a34ec5128d311aa135e61c088689a63027404b877f1a6213c269dc60f1a76219a6b9cd4300ae016c6b94d759a861c1404e809900ae016c3958d729adf35bc6a1805700b621dc4518d739a8a1aaa6b7cd430e0a027404c809700ae016c6b7872b173e1aaa6b7c84900ae016c44788a31ae9))) (q (q (ReplayFast.packedGroup 6 0x12cc2504eeb85d63bac76b8a6a9dd70bac423859315d63ba65798ee78c263b961bd886a9dc71f5c770c73d0ead3b7e39e8c389dbb10ac2148b469db721441aa4ed985d63b5e2c988469dab26f451e8ec316153b4e42d887b071a292a768c13316793b3e1ae83169d9b230c47c80fc9d97295c50489891d853b2604a80910e013b1e42d838d1d8b18cc43d4ec39d621a9c3528ec196763afe5df88989d7b28a400c8015002e258275dc5e91283250437d4eb9894e003449f4941891615342de85bb019a149c4a04eb785d6211a75ac8c712013ace0c180a902aa04d2758c8971136101459d4941894e24e44a088c10e6a131a5ffc183025a04cc0db8bff01f93abe467890c9d5b131c00689469d572b4456786b715993aa647f8b2e9d4f21ac752cea507020ddc52f4ea594ca0dec53e4ea39d460dbc1bd8a789d47297c1b28a609d433a7c57586c915bd3a7e35c86bf15b93a762ad856509e13a6e740849d0c093a661378b489d2f26ec57e89ff14762c3c52d86fd0df606c40d58e958ae215bc5a34e9381c20ffc1964e919d2229841c28a469d230dc41b78a429d1f25dc0338e8d89761d72745c2bb057e07b2744c21f0ef93a1e1378e110f4d3a1670887a49d0702242b087ad13e209c2740c0450082181273fc1a1021d39f60da86fe9cf7159426f4c998e62326273cc419084e2a4a73bca7115f2295c56281b506fe114a73ac7e90f1d39ce0ce814c9b3300c46cc4e718ad2203c737c0850dcd39b6018802f065d39ae3a686e386022152370c6e3010e1b82734c08300fe1b9a733c5a10e962152732c1a10215398e25a84ea98df36cc6374e618e8e1dca72fce5f14c20da45214e5f86fe0d9c5234e5d94a203d454c4e5195ba19a456f4db39b662b7c30b8a5293c3278472888849cb7395c35785d49cb300cc2598a049caf17640bc85d49cab0c0c2d188549ca704141aa4e51910e0f4c54286691505393e17182971c9b0a2c3d34db38c26187c5274c7592f2184c4e84c7192c219a44bc4c6f95fa2b9c30a8a5a98032a14540861315192816187804100860d42500c04500861df24fec5e7067927a60ef89e893c3278444249f9882e0d9c22849f58a2e12824f8c7a505221eb24f6c1b506fe11624f4c28d04012796178841706ce2d524f0caaf0cd22ab24eec74718e127664558c7493ab1d1c6374021937200824e8c9a513a927364d089d0939326744e649c7932a27224e0c9c1138d25e64d6897892eb26f44ba4973936a25ca4b8c99112e125be4c4896e92d326c44b44965931a25924b1c99912c525864d48960930b217c6d9497d88623002045c9850115257e4c2895e9297260c4a5403f805a00fa01ac97b006924de0118936809b00b40264049811e0122025c08f0095012601b8048809700dc025408b92fa022a00cc0190115005e00b808a802b0054045402193fa00824eac9e9004127464f28020939b278401049c993b200824e3ca05004125e64f8802092eb2804010497393f200824b8c9d5004125be4e6802092d327d4010496593a200824b1c9dd004125864f6802092bf2724010494b938e0082040c081004101fe03f8020808b011401040438086008201fc03f004100d601a8020926f25e4010408381060082020c0410041015649b8054801b24dc00648d7926e235a47ac93711e923364af88cc921f257c487490592be241203bc96f00ed233e4b788ce919725bc46548c792e2231a499c97112c924c64b88932922725c448948fb92e223ea478c97111e123564b888d4925f25d44b4492d92ea252a48fc975123d1cee4b9873a91c725cc471491d92e6247248bc973122d23de4b988f68e77258439d48eb92c61cea17dc92f05f5238e49682fa91bf24c417d407791d601da02ac8e300a9237646e8054919f237c02a400d919e0032466c8cd0019232e465800c918f231c0064e4b8efe39263c18a7296eb1d345ba4b7b86c62dea638c01918e131be00c8c6e96cf00e45b34b6380762d8a723cb2715f931762d68c5c9ab716b46ad4c659152319245fc029117d385639f8e14981f1cc46074dad808a36b26d9c3071b652fd617f8bf49b07217c6c14c7b8e9231ea63bc8ab18ed0b6604982d885af024c16b41b7812206da0dcc0910371036601380d885ab024c16a41f7805207da0fac02903e903fe01c80fe81fb00e407e42198076086210bc03b042d086e01d821a898b00f426244c9807a1322263c03d098d129e01584a696f300ac5bc4573812a15ca024c025009115d604a85748097009402540d7804e035a21fc859087d39164528dec9c870e3c5e44b89914a2e22640c04119012e8e42e8ba289bf011426f4587813a161a071c02f01c5039e01780e681cb00bc07242e381360b8a170c09b05c10b9604d82e4838702640e141c78132071a026c03f0099072604c81c8838b02640e24b71808a2dc2084c0410211042e020810a821f0104087410d80820432115c04304550896021822481d300bc0744229808608a2113c043044d080601882009b8f02646e34d858a6a3612652c33f0676080c4228ca50ef522fe3998735001a07d445f8973122139060da837508a538fe0bd86b31c7b01942094e3b8c2621aa71cc36510d538de26e877c9c6b15a42ad883c9c6720dc2ae883e988331043bc4e318a522072717c5150e8a200c3d24e2d99ee) (ReplayFast.packedGroup 6 0x21a43c28b111a862e8c6258f1e98e731cc6a78a8c9e3b3b8c4334d4f9a9e3b8e30f8a449a9f3b8c52f4c739e3a353c53a8f29159210641e38c7306e6114411f8d129e5328f44de859d097218942ea86a51b522efc3f188989a9f16746a7860b1b2a12e46a285d51b521f8c3af82991131353e433886b0f06353c3bf8ea5131a2f545394c73878e10644de8a3d14ea31cc1b98b0b08a2344c1168c989e4f325411f84509e3b167478e8f230c1636541758b0514de28c41bd84b90baa17646d480c70fc63c9618c81ef0ebd3c7678e8f238e7a3c866a18ba3185a15a478fc1a10dc93c765828ee514dd3c6e3ad87571e330a6c1004f1794ea3c2c5874f1585a61142789c37b10d13c461e78f0f83e60c52782cd4d04ed3be616989ec98e71f346398da9112d3aee01d82eb174e081c11688c71a260f4446e4e4785a6208a639c7e30e7e226414c828f0eba1e9c3d584b30ac631ca5ffc8470c7e19045c987330a42152c0968503081e236247ac3c5113d09de750827711ea2b6c57a8aff151e280c4df8ae90cca0bac4a0c60d0b163aec42348f591ea2c544a08ae714d23b94540494191ea2c54750894114fe297c5428a8d1506162c33285eb10d6190437e838506de0e045ff49419d4223d458a8ef9128229b457e837b1c8d3be65358ee515e525061758593108e17a401e8ef910d60dec533898b12813be601e8ad91376250633289409d9b1cfc3e687a5112e22645b68ecc921725441cf48f59d4223d45668a691346288c4f38add15022b7c2c682eb0cca3be45718b9315c2215c43b860b108e16f42dd87370e72254431f86410dfa035406980cd0946232c46084f70f1604c4633890d11b207bc0db83cf059a0a2247acea11df2242c5448a7f150a2a0c2c5860d0cca16f42dd85e90bd618fc32086fd0142120427b812d0222129c06b88f5127d242e77c82eb1216182c6a88f050b16183457c8f0d97262bda782cacf15a62b542c98b9292170bac77c8ea11e0a164c4858ad113de26ac5158af917262bdc42b887906ba211c2f587370e72294c06980ef19d20c5c46086710cda0f3c46c4d8d9b1a2a6a782c2eb159e2bbc2c58b9315da215c43c835d14a2034c2df83191cef128c0f78c6692170bac77c859312162e4c5388ecb153e301c5628419078e39da77cc73f0f9a225c44c87570a823b360bd86aa92173a84485885710f20d7439e859305d617a42f5803d097a30847738779057e211c2458ef9044a0cd46038f0508320f1c2298d13062e39040d681d101423b32782ca4b1e0a2aea77cc2bf007a1cf46cc801f0396077477c875911861f343eb8943101a1524263490b8b2626bc2f4803d05d62b4c332890a9e0b034c66d490b9282211a13bcea1121609dc57a8aff151e2ba453b85931e1a182c6a88f05160e3b2c5524f0d9e0a2a94784ccf714b93c166038ef5959610641e38e4114b93b2e21383611453083460442779d4209dc52f8a8515062a0451486151489363673c8c089453164c5148a7d08322e6c42b885b150e29e410682f106ce0ce2514cc0714f233dc522427787320bac13b8a6d15d62b7c2c98a2915820f1c1b988471a261cbc5d981ef189f1f5c3ac4a29945a26b47618af917263bec57b427785d63634305827714d228a455e8419078e0dcc2288d13045a3c12514c60b10fe21dc603835d10ae2a5c570842716a909de305861504ee26a451484b910ee2124425875b0eae395c3f08c4e84ef0bac2d885931d963bd420c83c7108e0e7c1d081d9025a04cc784887f06ba114418b82a304ee036447989230e62097a785c2d306e61142784c3c705d621fc43b835d10ae216c2288d1314de2a7411683389deb0bac7698a651cf22a4c6a88361067208345614ecb9d962e4c43b885714a936367508d8d14d23bd455e84191e0f0f1c7208a4e9e0b0ce46198a969deb3bd41758c07152e109c781c36116a93bd677d8ae09b1b0bac2d88ef514d6363455f8f0188320dcc775c3c7062e0e84720845302aa028c0c0813701b223c44804d8d945226a47618aef1dd62bb442b887906ba0e3454c8e5d1b193bae53588651dd6303c1068a991afe3bfe1c6887e9dd728a443284bd1afe3baa77eca4319ee298277dc85717353be604f80f901de010c1108a469deb164c2f484bd1de93bde25c87cd0ead3bd63198b511dd712e402684ee9dcf1cf442b87729217242c57f8a8f16262ba47738a769217242c52f8a8d18023b8e7538ee315161e144334ee3932228445ea490b92162b9c534837b10d21e143c184b915ca3b8c570490b921629b453a86131dd3112c521490b9d423bac3978ef512163ba277acafd06f63bce69e8c3b15f53bc63eb875692173b9c17585b1137627fc485841906e60f1c720831707420e7c6898451025a04cc0e781f3058e03644778eef923a230439b825e921721043978ac91daa1cc439b873918de2c145648a3b13fe28f44de89bb05d617a42f580eb1dde3bc442f8bd515462c3c1b08cf701f603e419c88c70412242c474856f1b4a1bec0b081b69de312f4582877904063bc46718aa306c20ce2778c4bd160a1de43b982bf137a28f476189ff137630ec40685490ac63bb44ba809f1d593bbe25e89bd147a3b0c51d89ff13761054215842708522a8c42f89850ef21dcc1118c3b101a15242b188e9118e027c4ba8eed8b42)) (q (ReplayFast.packedGroup 6 0xd34512889b0b4a0f147a7865a9d531a646304cc99a1e2692201c899112e0f14201834d062e2d3c069898891ff3dd40f981f100520bac31c88ff085210644ce8a1d1436277c55e88e9165e16946d78f8511320f1418b80cd1eca3dec46348ff9eea18e447f8cc9133a287455e8f850b4a36ba664c3c708a6114404882d31d521f5c4fd48ff9eea07cc0f882eb0c720e6444c8897078a0d3434c831707420e7c20580cd01a604dc02e890311fe248c52581ef08a6114404882d3058e08b411f8b2f04be32644f989fb0e7a2dda037cec105d63c44664842b1f0201bc6898319078a034c44d8899069a3e14777c98918c501be2158f8100e201bc0348f111eea0bac5d381ef03e23e4c7ca8f8b11360f1418b83a1073e03340698181030e0cec77786fd0c163b4c50a8f8e9ddf19dc2da88d91dde211a7c5c2eb174e198c1a689411f221ebc63187d7005a00cc7c54f95912e0d347cb4f9383e23e0403780691e223dd41758ba7143a3e4c7c287cd0fae226c5628ac7078a3dec18b83a1019a060446388dd0cee15c437f4f939f023e361758f9299933b047c684271f2a33246038f8e9f2f226444b8403169e00cc3af4f95885218e47bf8f7505d628747ca8d13078a226c7c288989f2b277c50d8ba71f261ebc3eb8ac71d2a207411f88209f2722641e2831701a6292a7c6c6391d823dfc7ba82eb174e3e4c1e28d13062e0e840f880cd01a604dc480890311fa241c0db8f951f1a27141a688c7112e3dec3e68a349f1b318c0f881ef1eea0bac5d3803312f6260c46388cf0b1e19dc4238f8d0e5e1d727cac2eb1436277c46786770dfa25043058c1d15793e4e31c8ec11efe226c44c834d1f0a301c6318031006626546338ecb13613e361758ba71f1a3e461188c0718123e3e4ca8c629f1b1ebc631802d006625ec4a087d71f1726944dc881d0ada3e2631684f29f0f207c40e82c91d293e164ce8f838fc62d3a7bfcf7505d62e9c20c83c71c821144689831707420e7c16382cd03e2033409b89011206248c12f8f7b1396231a7bdc58f1eef1cdc4234f71878e106431c8d131f023dfc7b84ec1931a28347bd8ec1085626345068f771f030f1c0d684529d830bac76083cf1efe3ccc18d4f7f879e263450682eb04f20e7c631841914c93dc67ba82eb08320f1c1d0839f1a260c5c0518f709efb162c4234ec19d8226345068f7b9eee3de61ba8a429d8326345068f751d82344c1e38f7798c629927bac2eb07a23dce06a83169d830bac31c8ec114ca10641e3831707420e7c0668f71839e04dc4808f6f922607d2760c98d141a318a754c2eb08320f1c1d0839f062e1144051813705463aa2162c277058a3b047b44f6d803200540214f6b8f2214943ca4f6994ee2c4c7acc37b1eb13d9e3ad875703ba3c627b2c8ff123e097c1d180a3026d3d8e39e8f618f8a1d627afc4b90bb53d7639e87589eb321ac30f8a5c9d833b042cf86931a763d647af837b06e63d727afc69311360f142cf8d3b05d618e47758f571ebb2b247adca3d18c53d66349889b078a225c2cf8d3b05d60e645068a751b5e3d5c7528e73880a2efc5b685430cbe39cc2ed4f57862e21ac063860b0bad0b1613b8639058a29dc7ab8adb05d635345748eeb1596301c5528427067603d452e4eeb85d610647754f5786f229727a9caa51aa23b2c5834f0180aa257434342c5858a3b067608a669b5f226c44b8daf0cb53b064d08a2105d618e46318f0115753ac675886970d323b02162c2eb07321a4c44d8db1058a3d4a7aac5611b093d4e349889b112e0a741e2839900ae340c2058c851e9f3324767c12b074136c6349889b112e0a742cf8d3b1b6231cc0bb806716da197c739c0b51ce531ce2cf8693181b18cc2eb42c5878a21643138d9110f6031c767427784ee31cc1628a7f14be2a145478d0f151a186469b886b0f061e147518a8715161cf426a87d719c61d6444c8299040123d61068caa858b31cc1628aff181a2bf45688aeb0b1a23d47a785bd1ea318745294f4f95a23d360698a5291eb29b4175866306f621a443587850b722bec18b87d711e93d2e3fc8772981b31cc1628ad115d6163453682771e8a30327a4cac113ca2a6a7a3c60b1aa13d161bc8a52981b2bfc42c82eb14a6034c60685bd0cc60c5c1e2889a9e7b199479ac58d19190b1663982771e6a3cf41624f438cf619dc4624f1185d63c4279ecf3506f63cfc79e4f4186f63cfe30c886a9e7b3cd41bd8adb1e7721a43c1878515a62b5c42e873d09aa30b43eb88010ef21d5c3ac84ad03ba273411285a91d9b0c2442a42c5858a2b6c57a86650b1a323452e4cb583e207cc65a42c585d60e646878ad9137627fc51d8af30b1a199435c88470c8218fc397812d026604c427a828916163b343e68899112e1eac0bd828f05761aac138854103be1d72144c48d12a21ce427b84fd0f16230c46088d9165e0f3c0f982c505113ce62c7859111813cde7658a929e6b29ac53386650b1a290c646c61b19193cce0698a429e6310641e38e4114853cbe79488470b37166c4634f2d9d4621a2795ca2f13e62d1a6a7c7591a9e2b02794c7371e0b16644234ef38416081c5984d4f83de3252639cf0518e62bfc5368afd150a0dec6a788c915ed353e39e8ef298e73c1413b8c73151e29dc589837b1a9e23245834f1f8e7e1f1461c4d4f8e7a) (ReplayFast.packedGroup 6 0xbac1e98d3f110e14c4788895b02b60e827fccf4508322b042138a9b15a22eb47638afc92b71a14467895a975b2b441e982eb1a7e198c7ab478b9e9a0bac03783d30f162eb45338a0b13163fe41ae8d3f1c12221c1d0839f0cfa09f446e88f112263ff453a8a4306c6298442d8ec49ffb0df47fe4fff802e25927fec27d1ff6036418d81cf03e93fee00380a303ea0c6a7fcc98b14160bac1e98e091a2634fc1cf8279039e19f47facf6f11b93b4e038825e975b0bac1e98bad1fea0d741b0837b06e60de476983a1073e18e417583d31a7e3824443867d04fa296c4e58fa71fe3182c7e98ec9130e237446788f112063fc27fbc01712e93b4e35f8a5b1fa621ec7698859152d3fd65d6859f0c72382446d8fc99c120bac1e98d3f110e198c33e8f111aae2e9c689831707420e7c0f880c70bae182c76488c511c23eec4a9892500e201cc0c0825f0f623fda6abcd3f0cc60bac1e986bf174e3f245118d571b213f267048fee91b718e417583d31a7e221c331867d1e223f247fa8ba71a260c5c1d0839f118a236446781f1018e028c7dd8953123a23cc03880730302036412f87b11fee187c46d4ff78aea1c027facd3f0dda1bc47f78c05130d2eb67f58bad06c20dcc7f9ca95180e2aea7f8cfbf01b204dc18d818703e217bc2f58489118d2eb65d68a951c12287c4cf863905d60f4c19d8d3f0742061c33e8fba975b216c31c8eeb175a2aea7f7c6c505d60f4c69f867d1f760e827f5cad906f621ac30f8a4c8f173d3421384190f16299c5308a651fc63b1c53a4fe39fc63f9e1be8a429fc73874521478b9e9a01bc3c58fe31fce109c1bc8feb148d3fb6063831a9fd710643198ed29fd302842cb85ea9fcf106455d8427180e2a5247cc8f912122cbc0db87011b4a15342cb80fd0bdd3f963f98b049fc701bc7a6878b1fc30de41bd8a5a9fbf07cc18d4fcd8b3e2c623c5c0031f9a182c20c842705d60f4c18b80c70f1618547ea859f1fbb175c7edc6631a7d3f661c68fd790b62fea3c5c3d305d60c5c063860b0832109c3c58ed315293f3620c84271f9a286c50f8a13071a216c43d862714463f4635f8ec89f9b106421386391fa2380c4ef8c0713ad380e1e982eb062e032470180c71e22344c5d384190852109c2158d3f110e19f47dd8fc307462e9c701867d11b2247433181f11f9e211c2ca8fd51b223f3454b4fd5952a2aec7d88acc9fa318e47e84fd38c4e293a7e8c3d31a2607c417583171e222e9c214842b1a7e3824443867d1f762364467891d11e60364053884707463f3e3c6825e804b009c012811b02493f366038abc9f9712e43af48db8c162b643c5c59f099312e42ec4003885210ac17583d31a7e382444386630cfa3f245d38d131e220c5c0f888c511c2233c063894311e63f2c30586ed0dea1e2c30f80d90012029c423800309922cba3c5cad90b3e175a264c8690c261e0c26488eb11b61e2c2aa4fcb85d60f4c18b80c710d62b642cf8f5e9f9328ec50f859f1f8a21aa7e3c0c71ebd3f163058b189f87344c7888fc183e22cf27dfc597015217aa7dec4b30ba93eee1758f11062e233c0518903026d3ee60c583a09f6f0bac1e98f751e2234fc1d086811f6a23f446c4f519ea22bf27dac2eb1eea0c5c06681369e9b01bc2528a6d1e8a3d327d9c6cf0bd53d3617583d31e993ec61c68bba9f571b3c2f44fa79da6291a7a8cf5110d5129633c8d3e84ef23942528b2e80df09dc0378fa69ce71a4c44b889b0b3e39cc6d74fa7951e297c7d38faa9f5f2a2c3f68a869f5b2a243f58a8a9f5728444c88c6314fa3eac1bf8a449f572a14508899118c63e0c1e28a7d148a3ea60da84529f07226c7c188989f4f28444c8841918c629f2252c8d9094a230a7d2c4d50c113e4e35f8cfc80df09dc1cc82eb00de2bfc5168a6d1f262b442cf86931b62226c57e83c506f63d5a7c9ca6d05d63e4c56083c706e63d367a683169f471cf439f8af70fe62be27c9ca2d135a318a162cafb0fd62be2037c2c500de29747c98acb1f3b10642014f939f263e745894fa19e8632342c7859111853e7e31686029f3b186c6038aa51a1e2ba47cdc6bf1f33162c67b4f9789461d6a7cac73f0eb13e4e30d844a9f23078c1384f8d918e061c48081369f0b03e4460406f858a01bc13b4403878e3902037c06f08063e14506898d14ea318c7524f85880601bc1bd83731dde2b227adc22109ba3db2201c06f1eb6100a7bfc08f012609327b8c12b0cb53d6e79f8eef937a3d6a201c06f0c7234cc2014ec18b2203342de44a58b1e12942dd4d339a663cfc5644d339e223dd41758ba708320f1c7c0845107420e7c6898317058e08fc0e780cd1a6e04dc4ff89239202240c46389231ef6097a201cf7114c901be760806f06e60de45258ec106f22824777406f9d8201bc2018f7f1a663e327bfc06f07323dfc76084031f0a3e327c7c62d1aa13e1668983c5078e3e1444d4f8d91323e2e1e28d129eff015c02c834d0816226a664c7ed1585100e1758403199210ac3628f928807100c699cf7f18c634cc3e68a390fd628d27bfc7cd0fae26d43f589b89ecb18342c585e9007a2502664c6391efe3e343e687d711ff2b143f58ac680df01bc35f88ff19913d3e1c68a469993344c1e283c7113622641a68f851992318a47fcec100de1afc36186c50d6a0bac47f8cc918c6)))) (q (q (ReplayFast.packedGroup 6 0x4cc098828916163a5e3e687ab1b8b27a43ac4d33822201bc5d08ad91eea29d47888b1305d618e469988a9161e3a5c36286c314b628ec4ff89bb01a6186c6e28319160a07bc0f88c4f0f021fb47d084a31f0e2cbc3d7820b0eba1cbc3b34e9794ea2b6431c8d3311522c3c7ba82eb1d2e2c147568a5a9d5f12b43ae4ead947627fc4dd80d30c360c5c18c83c5189e16cc6468b930cc6380458545b3996a16cc2b886fa9d2f29d456c8f7505d6296c6e2ca3b13fe26ec069861b063207bc39e8f97189f170c2df867719692e865d08a771e822b6a5d0ce211742290a5ffc5ad1d992e861bd8ee50c323cec58a411185d60e6408886b50d721afc5d08a7516262bcc5738a5b06f240c25d0cba11eb229da5d0ce211486413c79141119e023da4589811114b5199e39e8c4e849b19ac82341b78dfa1bec0c181b70ae23aba088caf3147626ec53a82eb00de0de43fa8f111f3a2b244548b0f0cce2c1476587810fda2a8c088859d10c237143058b190cc61a9c4478ba10632032408f811d0492093437f8bff0ae2166475d4ba18b3a07bc25c85d90eba038c39780b317421d926e2c2eb06f21fd47888b0f0fda04442ce8781147626ec3128b190cc63a5c37d820b1b8a2ffa088cb0f0f0228ec4ff89bb15ce31bc2c985eb108e03bc07987350e66044446082c911b215c441146679d5a29d2088cb0f06f228ec4ff89bb1d2e3a54333870111b2044476288c09d5b1d841bc8af313fe26ec175873d09723c843ab8c6715ce31bc3e681ef0b262c2c76c83190bd617a47948739019204446d28eac9ed33c04791ce211e453c9e1e38f269e47290c1bd8ee510d236cc3c18f2314a93c067b48fe31e02296a78cc3731dd53c060378fe314ea18e42d882eb06f23bac56488a920a63c0455184271d960cec58280eb17453c065878a750b3e1a4c69d86391e322c143c087ed1f8a2c3c1bc8f110fea28ec4ff8a3d137616c41758f0120a1414e0378fe30b6218e453a83791dd62b244548f110fea167c3498d3b05d62b9c6378f0120a62c1478c8aa3084e2d5a829cb0f1e2228ec4ff8a3d13760bac3c087ed20a341447c387af113a0f145df83a10a3e3eea78cc59f1e313c065878a3b137601c40d58e970e0215c47805051961e28ec4ff8a3d137616c421584291d2e3c0428f8531177e3e1c44e87eb0f9a2c2a78cc85f0e7a12e442a8c670eae0c1c78c4fe39fc6413e2cf86931f8a3b92826c30720971d3442a5049860e2da265dc3c51975411e0968640a08b0bac18d80d9001204cc2818646a087088c3ba50418e7a30b281fc19d0cbd01de03b890ca07b1c0429486fca0770c241838517139140e624585e8a06f08741a9503582d602d4071503382d6176a818c6250b3e1a4c69d85d50bae321432c80c702d602d40a684930a6a0c5c0438079078a146c59d889c87a30bac1e8501f8d7229ac5678f4115e538063e6889c87a30f447004f1d836e3b1e74a8700923f2cbc48f825e9d8b07c418c47f585d60f4464d478b812a02443814277849e1e9a037c06f0f16297c542827714fe1fd454186691d8e2a1413b8a7f14be0e645468f1d13c11fd63c5806f04ee29fc50789d3131e2a1452f8639203e3b1c33e867f1d8a29e41788427205e231446c88fd123a29141b6833b181203c40769003040a08241d083a511822cbc441825f0e6e1fd427d878ea05f0f54443902384fa0e7a762ca7f10b629148118ec4a05310ac2148b2ea0470d741c6902114f93b1e4448be1078a29f48118a451a9a2a0430a86fd034e40a47638a79205b0bc4815c36d16ad40a620a842708ee409e1c68a78a04b1bf437d81b70a563aba811ca450d6a1afc54088590c4e306443d80eb06ba408453e838d1ac229e2810c4192029407e3c58a8514be2a34522901d870a387278ec7af1e3a406e3c18edf150d09de5428a5f04ee40745468a4506da406c53c501d84ee297c80bc385148940561e68fa884ef2a1452f9015151a405c33c8a0f13a6263c444888507aa0f5c522861b04ee1bf437d852b11b2406c53c82f10676302408882051e7216f280dc67917c2301c53e50199422005400c801712e109de5428a5f202a2a34522861b0cf222241eb83d5202e283c4e9898f0d8a1b0c80c8a7905e20cec60480ed040a082413b5019950a1afc540867917c23ec453e5017883229f42138c0714f1405679f8a84a017302453c4e0382221bf23c5c78b00de402c701837914a6380c1bc878b00de404e8028a509bfb19e46fe4e038f1601bc701900b94da40145354e038f1601bc7018f5720162b4417583d31a260c5c0f780c720232bac175839913c234fc3d786631b222b7c2c9900f908e1cbc3ac500ba00e2baa7abcaeb15fa3d5c805500d8972319a805cad1200f19bc69f4e038f1601bc8038e03200a40245799005144e269c704900705d60f4c1cc8d131e2207c44f08d3f1f920e841cf85310b1223847dd8847124a01c47e7500990d621a4309878315ba3c8c5764e03a00e402480285b113d6289c7018a50a013401c8028af31eaf0e644f087af1a7e198c17583d31a2607bc7ab884f0eb1270e281894f00aa270c0065007894a2b3c802c6691a7d400e0c380a9026d1af60c786bd165d3fe60c48fba9e9b028c05383a3108e0aa47e7478b9e9a18e4037878b14da2b442cf8ff91e8a400651589ab1ffb) (q (ReplayFast.packedGroup 6 0x355e2528a4d200a0de46ab82eb1c120f4c6278c1b17023c4469f888707420e7c56b81f10cfa1ec44708fbb124a3b4a486c419121a129455d4c1b86f2321a486c8af121a306c69f86791499306e6ab8c1b094a278a6abca1f0cf2186c3c54c1b9a7e1b0c33e8679133e306a486c4271aae3d3c20c8429084e10ac1e98d3f1c12221c33e8679133e287c4f18a9515ae216c3de88cf121a311478e4d5785d60de4704842907a634fc443867d0cf219a44cf8a1f15ae1ec43de88e1124a16ce5c08ff91d2d0d0e126800300de0d0c2d949e18b3a167c75045b38b6216cc8028f19149516ce2d883790b66401478c8abf0b3e3f222d9c4190b66401455f45b39cf2216c1bc85b317f51bb62ca85e88b67167c1e982eb10ea0c5c0638fdc8687000c126806f115e0d0c35c85b315e2404c35c8a2713d6269c36183791c1227847f745b38d7222bc2cf85b30dda296472883611aad39467a78e511a7d0f3e00380a3079e097a728c6bf1fa630141e982eb0cc61bbc2eb80c71ca20c5c18d823b104539463f688f88ddb1afc7e9859f13961bb469f42cf859e1ef440f4c4f804e00a418d4c058f0223e2376c67f140e1b0c62790288b671ae41bc8d571a7e0de435f86c30d6a198c33e86ed0de230142d98c1b1d76279a60dcf23205116ce75d8a228687093400183430b66404a4f0c3991a7e38244f0867d0cd21ef44d38a271db916ce1e982eb06f2382418b8ba71a7e031c06486630cfa19a46c889eb144e39447e186150b2a40e44234343800601bc4578449049a18e42cf834314b23bd44e583d3110e1ef469f867d0cc638242cf86390b620bac2d98fc907420d847f885d7018e0c6c0148241045e08ec0f888f90fda1dac3b388230e6602542b786f511ba25144638fbf098923e646d887c8b670f4c44387bd0b3e34fc331867d1c120bac2158427085216cc7e989870bae3c0406383170636090411d88230fda306a2d9c429084e10ac2cf83d305d623e42eb80c7062e0c6c014823b1e02090441187ed0b653c0604a8e9491f3182c76488f9130e231277ac35d1e9e109c7e44e97874607c412f4c4f8cc619f42eb8987018e0f3c4624c1b91b63f4c43e48db90ae216c54e45b38c663c8460d8a9c8687167c31c800300de22bc12683d305d60de47048b81174e0c5c7888d3f1f92221c0f880c70192198c33e842b0852175c6c8860b1d923eec46c83a3123a3f3c12f88470f6227ec57285951f850936126806f000629dc4528f3114c90936001806f0686093456d8ef5115e2c4446d8af50d7216ca46dc8af162216cc35a86bf15d2169442c88af162218b42ff84bd09aa2c1c3c087ed0ed6083446d8bba8b6716cc52e4b8f8c1a248e2c585e88b6726fc51f8a0305d60de4069861b0fea16ca144cf6d061204041aa424d914a22844918b8f1eb20bac55d8abf1336286c4ef86b90b1a1994423872f049a18fc32084f5026604c41448e9715892e3e1758ad715e227ec4db8a37158e1ae42c6866508320f1c423872f073e254431f824f161213d43e687aa924718e45c789231eb2292a491c2eb15ae27ec4db8ac708320f1c1b98f8108a20c5c68983a1073e3c4416380a303e2248c7da4b8f85d60de45c78f110fea2e9c7ce8abb1436277c069861b063207bc0f88c4f1f42128c7b486b50d8a1b0c35f8b2f0fe22af442c89df14363cec3af87811e013da60698379174e277c50d861b0b670c6462784a303de16cc423872f0eb53d5e184830713913cee55e8ac30b4a3b363168b34971f3e74563434385d616c47668343140626fc57a8f3b159610641e383731a260c5c788839f07423e7422881f1025a04cc1638b8e9e77000c766834300de29741bc82eb1eae109c19d8ecb01d603d479d4f57954a236c7eb4f2386f21fd478888c4868716c4001806f114a22841a18f231eae3d6620c8f0b878e3c2a7abc8a514953c8e1758af113f626dc5638419078e0dcc2298451062e344c1d0839f1e2206cc16380a303e22e3e06c88ef123a2304794825e868701bc00188a1114a3e7450e8ac7009a2e3c3f683431e453d461c88f20971f18cc7ce8ac71ea23d5c3d78edf158612e43ab84ef0e5e2e3a7abc81d0ada2e7a1a1c85b11422294563899d0fce1fac3f6834315893d465638781158612e439e8f4189e61d5c277853f1db315642c3434395862fec3a2885b0eea0d0c11088551cce168c0214ecd800616c431c8ed91d9a3c645658a5d05d60de47ec8aa506760ce407580f5041a3cee5748ba3160d3b362cf8ecd00053c8e1c88ac31e43215c5fd4f018f5e3e1a1e7c2eb079e3f7a76cc06f000610642138ed91596236c2138fd715493b662cf8ecd8d263b163198b189d77364481a8c849a9f157c28d4bada07e196246dc38d114a2a92088c7c50ead000e46d811114ea3f8457e8003094a2b62001cafd14ea000c8028af291b7044446d8a6d06f63d5c5d68f5115a12eb62d8837b0b3e2eb2699c4a514cd236e46d8ba186f63f9a46dc11107a63cfc5c0888703de1ebc46d8fcb14cd236e79f8feb022234fc3349009000738242d8800311b50446037811115fe29b457e837b10d21e0c3c28af715f61cf43eb88a91a9d04460888ba114ea34cc1bc8a5a9d5b1d744f487aa9a6704445d08ad9147627fc4dd8b1314ea0bac7ba8d33203e2bcc2c68665108e18fc320872f09ea) (ReplayFast.packedGroup 6 0x29ac538859317263f7c537500b812a024c4114bdb8fc22f6a804d00115de26d463150019fc63fc639f87cd006200cc3ae4f279e4e3fc27fcc02f0066268434e85dc9e4f026404e87050e593c5e52c80d315ad3bbe34e8ed58b3a175a6bcced51f9e35e45878fd3159135e67e78d3d1f9e2b1c20c8f271af13b5678b81f71daa1ad47fc8c0116263bbc573862918ee28f44de89d89ddf1b247778af29fe3026404e872a935331dc00789a90d1a16947f8865b037e05327fdc03d007217b27fcc6b5161e2c447fc8ae50c5231dc4dc8a3913b13fe64dc8a3907321b245788e731faf2b5c77ac60f1dc93b5678b81f71fae3bd476a8c0114b53fc634686d30e4d3fbe2b98fed80aa255a7f5c6470c7e04cc096866d16793f8e5ce8fdd880a276276ac2eb03ee0e641bc8fdd147a013478887f51daa2b9c3148fc915b2306c1e28eef173a2bcc585858d108e2e4c3978b052082135442e877909e20afc2bc880c9dab28ec4ff89bb06f23b5456c80d30c22323c2c58cfd063216fc42380ef03e212142968b3c9dab28f44de869d1daa39cc579859317262c147efcedf0fc22efc44d4fdd86f234f27ebcb0f16223b9452c861d0c2e2b5c7e48ae49fa710647e64f179e2e07da7e7c37b06e62b227e6c3c71e293f26314869d1f8b167458c4fb581a616fa7c0c62f0d123f3259ac62916693c5e7c08ef511563c5c1bd886906f61e147934f1795920f1c78b4f27961e3c9c5634f8188323bd44558ac91d4a34f45634ef596262c44600c37b1a7907de03780031dea30040fb8f8115093e8642b887c9f0f0dfc8104f81915e29f45f08669150619e453f859f1d2b198c76241f798023bd44408003150a297c03788bb151607dc35a86b90d7e2a0c54085a51d293de63f882c910453c761678f1d11b219f43dd88849e3b19fc1eb88889d2b216431685ff097a135454387810fda1dac10690271775335e183903683ef01bc77a88811176000c5458c01150a07dc52f42cf87aa0a263de888683ef283c4e9898f05123e047bc82cf1e3a29e41788cd7150e3c64106876b0ece3a54604834109160db45dd8a8101f603e426188cd118624544698b2f03ee0124164824699af0bc466b835d1d2a0cec522820301d603d45c18a809e3b216c1c68bfb1e3932ce6598cfc99af3c8453f8679110a1ebc39e8bbb0eae335c5404f7985121e0454388570e7a3de41ae838d1d2a291453c820305e20cec3bc80f509aa2a027c0c7e70fd61fb45448a870e8a215c61687750ee62a0410184bd1d2a3c845c78a7e9d2b0d741c6900a8513283c4e9898f082a10ac213842914f2216c1c68f7905120b3c74a867917f629fa74ac88907ae21f474a860b0df50a2642d8a1113221f9c3f587ed15122a1c3a287750ee6088411184cf09a60a240214f798f022a1c7908f1d90fa2eec53f8a450c162a0433c8e0399d2380c67e4c019dea22040018a8500de22e445a8c010d6a1ae435f8a83150216945468a851f02297c3c18f79150e3a8c6a18f1c980330047c0ca8d14be405c4344c0188922a34507898f150a297c3c18a871802209c40087ff2036406453f817f0cf2186479f8889110a0e141ea83d72049300652f8a8d0f062a1c39e8c2d1802405c4354f7990c2284452f8783150e13544ee8ce30c1204144b84f698e7e30e277ac00300de2a3c77a88a511422a2c53e8f3b15093d1607e85ea9e77106452f82d3148a3cc61bf8f23836a115a77ac003151a2a145478ef514fe297c0378f231d4a22a454587851a6d3c8e0018a8d150a2a3c77a8f1d9e7e29fa78cc735040e1d9a6e2cdc50f4d3bd60018a8d14be405c0018a5f00de2a3477a888f203621a277aca8d09720d0c600886a9dd7097c1cf4c558c6612e462a875a9a6716342dd490d8366059437e43438b3a18942ea424d8b3e1a4c2eb400380de000c12689ab145629b41a18aff121a22bc56084191a663bac568407780ee06e2775c37307a60bac7ba8d3f0742114c337868103023eea769c0c7099134ce2d8837308320f4c51589ab05d60c5c5c08ffd018e07bc31c9010921b0934037800306862bfc5368afb121a34cc56883d3145626ac1758d3f110e0e841cf902f0cde1a0434187af0f62233c4708af91d77240c492873f0eb207bc18d80cd0b6a04dc42380711d2f07647e74d339e8a34cc2d883d32002396669f863b85d618ec1d04d338b620f4c51589ab05d634fc443902f07420e7c3d787bb0f62056c4ad88dd11c2015457c863d11e224944a7873f108e076412f80750eb207bc5c08379208924364868d329ca30f4c6abc2eb183534ce126800300de0d0c57f82eb07a629b45688c1b14a516ce470892507a60bac2d94bb38f762072486c00300de09341a188bb084e3f6454d434394da0e6445288a115820f1c1b98bb2849b09341a18d3306860934001806f121a40146ab8a73115e29942d88f791dd5355e8028a6b0b3e262c50583d305d634fc704888707420e7c81786630cfa1ebc3d8812b049e237446788e114e2244c48189250e7e1e9c642865f0ac6355c7fd81369aaf05fc03886e704be36440e78fec921b0d0c001806f08322994457824d083229942138a61071a216c1e98d3f14e6109c5308415073219a4535859f110e1ec4538873f10aa0c241838e591e350d0e126800300de0d0c4868d57115e12948028f191575))) (q (q (ReplayFast.packedGroup 6 0x1a7439dc7d7112d13e6520821b809a086a225c2df1075086e2c28b9e822b07dc487811f14e6086c08a898b14160f4c1758d3f110e0b3c1cf83a10cde1a0434187af0f62233c4708ebb14e104564c58a0b0dd6112c53a88f9022904860e7827904bd045653389cf1316282c1e982eb1a7e221c167839f0742198c0ad87bb12b6233c47088dd0c7a04cc4798915108e07640fa88c717020c6c24580c718ee364408a81210bde29a2225c98b14161bac1e982eb1a7e221c167839f07421eec0ad88cf11c2256c47989150c7a211c0ec81f5062a0c6c1be8c768437109c20c8a6114ca086c31a8fb8879f187422541d183a207d210dca7514e63f9c1e982eb110e1ebc3d88a710e7e0c540f78758823f243c0fb898d023e0f3c10d863509f20dcc1b0873a91f30f4c1758d3f110e0b3c72c83a10f76056c4ad44f991f213e469f8ba907a619bc1758fb689f32ea427c88f98b6628bc6a888b11fa6286a2d9c7810fda402a27cc6eb09f1086e31a811f079e16cc20c84270436409c81886b507a634fc4438f330cc619bc3d886cf11f2106473c8ac5157e2af442d873f0b4a215481d865891f322c439381bf1162236c77f8a97153e21645d585a50e7e320442a45b38b661064213873b86f21cea2d9c11f0b660f3a46dcabf1f722a622d9c4270832086c813903107a61bac69f8887059e1eec1e885b28e77292c4588fa68c772aec7dc8a948b67256c3658edc879f047c4fd89b7146e0f3c2d9863114b22b5c1bc863a8b6728dc4db89fb0b66404c31dc3d31a7e221c34086831e2223844b587bf05d63dec18b80cd1f8516ce2d9837914b116ce3758a37136e13e61e98d3f0c763ff21e7c635203d047e31a83d305d61bac7978f59023e313c69f8887059e0e7c1d087af0f761ec40ad88f9119e238446288d911b6240c492895306c2409c27c866f079e16cc12f8f3900e2211c09b80090e761e042b98f788b6707c40ec831b0b6a211a1e7c07300ea0f3c09b44f99eb20d84813815b11f2236417586eb0b66256c3c087ed1e3213e247cc06900d601b450d821b11623b2c6a88f2a91b70bac1e98b8103e207bc0ad8c4f11c2249412f80711f7618f4807422f8ae6208a08fcf2f023e0d7421484271eb20f4c1758d3f110e0b3c3dd87b1204e40c410d822f0cea3b4c47088d90fde249460285b31e32097c1d184f9826618f4460823b8e66211a117cf59084e0f4c443821b2062409c3d887bb059e34fc08f8429085613e43418f17119e238448189250fde0d741758c050b663c6412f83a3026e033418d822f04761dac2a6882289f33d6410d9031204e0d7417586eb12b605940ad8c050b661fb418d8f19074613e448f45b391b62fb227cc23b045e09041ae87ef104615343b588f8823f109c7ac811f0437286c7dc8a12823f0f4c44387b10f7634fc33182cf1eb2109c818902708520bac1e88edd119e237447087ef11e624644928b81062e16cc0f880c71e9a19bc46380d90b3213e4423848b0e66155410d88151032092c08f81130bda3f546c88abd1f722a5a818c9931f72266a813c9df1f72275a797c3d305d61bac4fd89b7146e407c69f8887205e0e7c1d08f2f20270dcc1b090129e5f056c29888e112d623741e982eb17020c5c3df81f101461e344638f2f1ef6256a80fc4270832404e5508ac71f7322c477f4e5987a639627dbcfb91f6d3f8660d8a5a9faf182c772498d921e0f4c4c6860b1fae3b94587498d921e0f4c4c68fd7910e1ebc3d88fe1170234f40f78f9516153d162c580cd0b723d12799cd3f059e3c5e34186811db93b4e33986751db931de099812d01b12636587898d15ca31dc56b83d305d6306c52c4c7786f60f4c175859d1da60c5a4c6cfd706f60f4c1758317018e12e47ed85dc921f07dc4878f1714ee409c31a86b511460e644c68a65202640dc53586c914d2407c53383c705d63ccc18b498d931a283435a8c76a04f0bac8138a65078e40c43188a4314ce40e61ba8c86a063409c53288a3206240de1ae835f10f6216c5305031a04e29941e382eb062e031c8148f3314cd40a6451869d0bae212c43b50279146409c30586310c56290c5338a690b1633dc6038a60a04f228c17583991dfe2984213902717a629a2813c8a31dfe29844c68a0d1fc629c4813833b06ba21ec42b8a6f1726162c2c98a671b6229aa813c8a31dfe298407a8a42a04b162c533501f91461a747778c190e4e02cc0b880e2a037279455050138d1a1c9c44b889b02e60a742054f799ef22cba7a9c59f0d12175a79bc4bd17713c5e48781f71ea63c5c5888f5915953c5e31a8f371e2d4046351889a9e6f228c6a8887710fe216c1ae8fd31e6e2b0a78bc8a305d62b1c20c83c706e6344c18b8451045a30245508c330c623c5a7a9c90f03ee35e431a88b11dfe3d4a800c58d172539ce45890010f9a0d3444b4d79916218d47938877109236644ec86a318c1243e0fb86eb1af229d47398a651d4a10641e382eb192a0c5c435839f0742114c0e7827902ae060408e81f50372243c48a4e739af229dc7398a749dd3183c4334e7385d607dc7398a691f923ba45334fdf8db61b647b64ee98c5222ac4c68a0d1fc6318c5388a6b0b1a2e4c4238a6f0e5e410426a885d0ef20afc40686d918ef31dc4ec4e7385d60e647398a670c1e3ba2739c8ab131a283434e8e731d86) (ReplayFast.packedGroup 6 0x26b44ca80130022003c30a89a9139a41cc4b085930d6e33da4d4c99501ea1854016899d036a0d7c069812290f72654174802d133a0d7c62a907d01a60c5c43d89a518aa41f430880d3005a267466f89a898ab18d4016899d001e004400989c118aa41463318c8898ab00b44ce83dd132a0ba41af8033005e177464389a09353004c008800f078a0f744e088a3113521ee31589a9134200b44ce800f0022004c43d89c107ba2654174835f190d21ee3158859005a0c44451806f872221ea016c011001e004c03789bd005a2734017803118a900b603789bd005a26b44588033006218d43ad884910ed00b6008800f002600c403789bd12de2654019802d0dd6422c4e888590c5a1d7c2798877105e4142845c6bf20614226457887ea10f22c46e8c63510fd01be0378d99005e00c46e8899107d60cc2842c2250ee937464ca80130022003c6e84c6990d200cc0188c689ba3259401980311ba231a63c18c689a77028c09a428987c60a22638c0130022003c4d68d3b18e141e63af87e50e7e1d6a839c033005e1a4c4ccc59f0bb524d6467893480df26544cc907300de41e44c450838c1e21aa83cc0130022003c4ba89c1084e0bc41b89079139a420c4d68ff90c46421a83cc00f0022004c4e09079002600440078975079e25c2841c0130022003c83c8e2112e1365631389a98b3a3652037c011001e004c83989c120f222944ca89a900de2662739c42705e22d5a4d4c011001e004c83c89711332109c17890851352422c4238011001e004c45290831ce625ca841c7311aa226c24d4d07d114a004c008800f0b1616344e889610c561b4c4d4507d8026004400789cd0c623fe2839c999132a420c844899120ee41cc4de5077932a41dc83e886aa11b1a04442507d806600c483e884f0eb541f630580130022003c6ca907d1341422617880130022003c1e99085211225d443583171a7e182c0098011001e198c2dc8c771399422e31589a516ae25ba844c42700260044007896f210a0bc45e9908796ae269208ac311022942161b18988a10726640098011001e26b48418971200a258469f8d3b8026004400786791a76167c4e650839b3200bc0098011001e00c4839832f12ea0d7470e896ea103120c280507f88ba1c9a1f3c8cf126a0f9a839cd99005e00c4839507d8c3a25ba83dc36f1a7941e66cc802f0062100419850779b320d741b290759cda2642839c38f065d41c61f583baa0df0ad41714cdf8026004400786630d1a337c4b0415f88ae057c22845298a4e14a46794161a0da114c0b0815d19d141b60b3816319d141ae455889aa07f00cc018903ea0d309b43d34d3b8026004400786630cf234ec4e6411982322622833c7f9185941964358974a0c7068c0ce83bea0c31de44008224a0bf0b4c6f7505d87ba0c5a82dc8ad20ad416645890578c6a21da82ac2d313f1414e2c58d00a0a300cc016805f209f13bc76c84f2991f183464750478cf22f826ccc8511b3141161698964a07f1ebc3ae503b878a40de33c8888a06318347cc5029834e1bf2813c5610cbd407e1c2886a9dab188c76a50138fa21f3c033500f841a1ccc19e8ffd81f2231a7f9c3c506613f8624d855909bd3f7626084c316613f5e203840900cd30d644c88970eb205ec61a4db19b621a4c44d889707f20fec2a180669fab19946464fd3828a197a7ddc7c510693ed62c586111f693ede2c284f09f4f124426f4f7982de0f027a6c84d077a0f0c14784129e970ef414783c29e670a9c0e9825c9e5f351c1e082b91c1506be1f081af08b13c5e443888507c20f7c2948fee9dbb1a7444b889b053a3b74033853f0e461cb42328f11832e070a76ec17720513b4e5168017002a25e2765c7451e953aee1c583529cb30f4c18b4e5183320422640c7470e9225ca0c7c18f165d313e06482ef062d2fa64578c069757175c2ec817b17d12d163988b448c7712d41a144f9802e0064020421b89f20f4c175821b0c76306c7eb8a5a8c772eac20c8a4b09f207dc08a88b31e4e0f4c69f88870cc61ebc026863a9757086c72884f8843707dc10d860b0c5e3b9456c421b822a07dc5d584191576287410d4bab822a07dc5d58c4f149931de01780330bb9313e4598f27043518ee4598f270b0a13c4396883f106a18ec2b381bf05ba0b7c00b8200975707dc08a88b31e4e01341bc84f907a62e040f788b30b0a13c461e863b9eba20fc41a875905ba159c39f881089f304540fb84f90c7622b42138aa508322b2c31a8efe91b718c477f463b91b622b420c84271756106445684271ff218ec62788ad1e4e2f5246dc635115a236c627cc331cf1236e4568d511e4e106421382eb1dfe265454e8c651fc6236c8008a9e975718c47f9498b97262b4a27cc11503ee13e44c58bab162618bc56d83cf14b92eae1e2841905d63f5c5648bab1fc22b625d5ca3d137a2f524c6c4bb0ead262e305898b1dca2c4a27cc11505d607dc27c898d1626262c1e28fe0931b26341e78bab14b930162c1872c9757229c793837b079e10641cc87d717561a840bd8c0508160a647ae88c9158530164c48bbe97571f5c5d4c8a7112d26364c58a5d0c3a3b924c5c8a7123f1f5c44c490f8b1a190247cc5850e4513e620c8415022a07dc27c8adb1442268455d87d71fba229c44f8da705be11e438e883e89f304540fb84f9114e)) (q (ReplayFast.packedGroup 6 0x3c0404c75801e39a2632c00f1d0901fe007807e8083003c0204083801e020a021c00f0085318e0078e80808b003c0224a01801e2802629c00f1d35307e0078da892ef003c4bb4bd5801e369a5a4c00f16912efe0078e109733003c6ce4b77801e307a5a9c00f17a92d3e0078c6293b3003c4ec4b4d801e2efa59dc00f18c928160078b4e92c3003c5bb494b801e2d4a033c00f00cd24de0078b3a9217003c5a6432182f605bc1df40358642214c01a8ec512e900d619080350fae0084502885319162c62190c00f006a257c3f18da8806b242c4ba803500422814190869d18ea219a485c9371216274249bc00f109a214c49b490b86421a744af86a5121627244bc869312c2198c35b8b9912dd242e00788a51d7d0c8644b889d1216228c007885312be18cc2eb85d502ee0c8425a806712e20fe400189629217227444b890b139200d401089751296182c5028866964b14d428c4a05801e21344288043008a1dfc847494b90a6175c1e282e7018e0c844b88377062d24de3138e809217003c200845b08ce0fc45024035801e257c5ea9099139200d444b88a112ea31d466c896e806b2c9400780830d4a1a4c28c896112be36a4331909912f22f544e4884d05ce214c428807f0082011401a894b126e0f141fc828f12c61eac4b986e50d72106430489d10b26242a592c00f164a25c484c895f17aa272464188a112ea31d46294b25801e1a4c4af8da9213225e45ea89c9109a214c03f8041008a020c17e8407138e1b946418609114227444ba86131649426634e8ba898eb003c63a5097851a09c283ec00f20f9425614982e2a1271f7c44c509182ea071248fc16f029d153e4548401123d063e2a7818ea11f1de44b4507d8fce1fb45008968a0f3161c275507785a63cc263ac60b18ea214c4268e80a0eb21743be4fe3801e3f8a839c58509d9419607986d10bd53f8e4558fe2824703d40914ff38c6a35427f8c6352111236e45888da9f531d1440290689cdb06640854d998332053a63bc8a320ad26264c4822698e319e46834989857e26224d6c593135931a625e856d09d926f62be8834937306d409149b588462d1a4d6c6c90bd5267635c86fc932b164c35b85ea80bb19e46794033914a21e2018c4bd0c6a13ba017c58b0bd9008e32c80138ad21e92008c0850215003e0198031005e003c4dc87d70ebd003e009800f002226544de805d12d200bc7f889b50046216c01980310fd21d7c3d789ad10f222944ce49ad806200cc3af87af005e3fc44da8013001e00444ca89bd00ba25a43f48023071a26764b2899d134b1e0467a49a1857a089a02ec0330062319a017c05d001e004400989c1132a26f40178971004600cc0188be90ebe267402fc7af166d00be0118d99005e00c41c5832e80bb0174019805f006241e24cac0130022003c4b28c691b320d741bd907485571fb43b542a585560a924c8c1d5039a0c52152c2a508a123e617a8591108d2066381854f0ae904660508b3c8047004c008800f004641dc4ba402d90321162011c02d133a265420f8013001e004401189911b3200bc018896f06620f1408c8e6d11f227443158fa9135923e647c81190d7e18d44d648f9805a26744ca841f0026003c008802313223664017803112de0cc41e281190c1639b422981b5135a18ac31889a51f32268208cc00f0022004c0118991132a0464178896320ca27046cc802f006223e41988c711a1123e600780110026008c4c8899502320bc44b1906513823664017803106620f1447c80211fe6221a47cc02313223664017803106620f144ca800f0022004c08c82f112c641944e0888900462644016899d132a107c007801100260464178896320ca2704736866318ee2684337896120ee26f44568d5112ca25bc4b4820d11f21b4c7fc89a4a0cb36640178031207f0fdc1984ff981ea0cfa08cc02d133a265420f81189fe71ec481f873f12e5046608c8e6d804626446cc835d1cd93dce33788888233265419d8119067126c62c6866f0b790466016899d002600440078f73023225bc0da89ad20ca008c4c8802d133a26546cc802f00260044007803106620f144b28451041a0b4c4d889b91f8322b46a84f7380462644016899d1b3200bc0188ff308a53c3e1ec8f0e84ff0f6418a827f08a13b1e33c8c889b2b09b41e14989856e1e9a011c0231311337e1608444990f0f7420f82e906be0c5419c822d130531563378c889353082419c498387ba11424bdc2e906be107407d833a90f707cc7e040f187b63dca011c00f0022004c011897501e20f3c4d040f1805a26744ca841f0b6203c44d680130022003c0118975132a00b44ce835f16f60f7443589c10c163fe2078c0130022003c0118e2112e9008e4ca802d133a107c011408b87ba321a011c02d133a003c0088013004627041ee887b135a06d44ca835f08a5008e0078013002226a44e8862d005a26744ca887b135a003c0098011135227446ca89a119be41cc72083db07b22284010861b10b206d462a80eb01e2008c37e86b50d72180c2d289608047260c4bd80130022008c007866512c2169430286030aca1ad436f808b05423b1a839c00f002600444d489d110b200b4188806e99bf00b44ce841f1329315643d89ad001e004c00889a913a236544d0861b01a600b44ce81b5132a0d7c09149a990f6) (ReplayFast.packedGroup 6 0x32f4520512981d63e4a68acd151441449e0698363062d448e1e69054997b448c51081eb197944961e98886a24728345a88a3d1a8a182c890d01f1411447e20f8f6ca23b0dbc434493587ee22721f4c93507d1446e13787a6999b105c666511980364462867ca250b1612f40f58a2d00f601e403e8a2509be17a424d8499219d44660ee8b9892bf16a42d3895ea22f0ba419e511585d238aa889c01d01c50a0e141828708b14446298852b0e05443e17e8ebaa21b1ae430d910b8cca1bf2884c5a522013e4e3068f92a20f07ac0fb5105a1fa2152881c2c711c943f62d685ab12bd1c163e3889683d707ac510870516a228f2382c1eb144218bc87e8099013a1c9403e80790e0a3f14374510190c235f287fc80f0f4d43f60f58a210d12202a87dc3e121f31a0c4444db1859636c287ac63f110a13d487c50e1970e111286ac5ab10a935ce1b482e920b9343631a887c9947034c18e4b598b5a2d6251ac1fd066107ae0f5858b1412184404e80971a1a28f41a6863521aa35ca0f5cca314821bd404e8099012e01ec03c807d00b628940f590f5147a18ac8708725115a1b4c51c8ebd0cde34bc40784f3095a14646ac8885146a43e63d787a4a1b343642dd50f78c3a21aa87aca090c3a2d0c43550f38c521c92878c3cd110d43be42985a921db03941984b43968628226b2c3df08a1328e6b288a3194628f282ec41f16ad3c9e28b86589acb417451e8d6520ba28f46548f26a1d7125442a505d8c6a3c9a382c09d01321c143924ca399462822382c6d30e09328e4558a1d1946289468b8fc91441328e4558a1d20ba345c651402d805a1c02873c35d1971362619780b3173134c60d586fc99231afc5164bb7915206325c8c49d09bd28c614184508e0b417451246f5976e28f439e8a310e7e28d4397809d0136025c37a88670c1613cc278874f097a1d943f387e919211bd639e8a310e7e1bd45208bb7147a027404d807b00fa1dfc51c87d721cd1bd63a1874112be1bd4382880b00b601f439f8d5b143228d402b88810e7a2e443598663013a026c6ac888517c228e43d78a1d1a3322cc41f4b918dea07ac2ef807d0e82137c04e8097097213b2508c14b07811bd65db8a3d109e027404c86f51a321c945168a110c322c645104a119a322844510884f1631284650880c70dea213c03d807900fa016c39f87410a3619644d88ebc94231bd404c809d1a321c945168bb7147a214442785d7144219e45048b9106ba0df45088d0906592e4637a8d19109e026404e8725145a175c5108bb7147a18645c84d1994122edc51e8b43176e32a451e4b91976e21ac51e46f58dea182c5db8a3d013a026c03d807d0e7a1cfc518881110ce1dfc51c90eb10711bd65db8a3d20ba289439f8a35172228b468c8a391b1234c43d88867110a1bd440e4d198e7e027404d807b00fa1cf487590e697231cfc5db8a3d20ba2894427807b00f201f43698ebd16323c9c51a8a210cde34644598b909a332edc51e8d19144143ae04e80970e821d3c27684f30bea39ea7f6cfed0ae9340e4a98574976f2edc31686351a061cf439f809d012e1d0403e8bb70c5a137c27684a3144a0d344278ec51442162c31a8a2d00b6146c305807b00f2196475e86650b75433e35a86b7219d43a63378884a1cf204441c4bb78e7e1cf404e809b012e01ec03e8bb71472204441c874f09e543960a5865ea1c719e46ac4bb78e7e28d439e8a310e5e027404b8a0d0f0213c425e8bb6a1c318ac79350df9bd20892869c0bf017a215282ed0d30c1e351451048cb85d24172156c42d0fe20b2410482ac85f7232c17d50dd8b423ef286dc4a30ead43662518c4911091dee424877aa1af217c42a50d5813a026435a86bf0e4a28b2869c09d012e351427884f3144212f4251858b013a02642f486b50d7e28b439290d18cc616ea867c6591d7943362788fa709e5432e3e784b10f4a159c25050c98862431c0b58b38a18f0e2419650c585fe0bf454990c3879a2a424fec84513f943065488d2b156542fe1ab89a106a942f600e80e4a17709bc3d550b3865e0cac0bb90b2a1730bfc19590b787e60fd403350b586021d0c197832b0eb21d6c0bb854321670a7403350b186160c344e350af910a22243dd83d711b142b642683bd078605ec1478066a15701342764f4f871e3d3c6838a78a15304ac48750a58b3a4292853c7430eb9429631385d4a14716b42d589c68b3715140bd80668b3316642cd50a1a13a1a8c5ea8b77213f0fe444c509d9136225c1fd8b76a13716143178722837722bc84d84770376019a84dc8af05be11d284cca15002e005400c89c6a11f1d043a189c69747350c5d181a10211409e2c288b30e59404e42f87750ee6133c11080449fc301544b687be9fbf167c8138c849faf183476e4f839412005c00c801512dd3db6174835f06713d6e2b8867719d53b760d9867b0df93b0e429884b06a60d5c0cf810a9d7f13cc7f084ee9d6302e40734e9b82ee038a74ccae114522aaa6d8c2d1168d1bb624086ec801f003c6d84e8f801e3f5a743c00f1fbd13e600784f897b7003c5ed4e85801e404a707c00f1c1d3a060078ec2986b003c61a4bab801e2eaa734c00f1db936be0078dae9c23003c7c14da9801e3ac262fc00f18bd369e0078f5a9b3b003c7b64cd9801e3a3a645c00f1d0d320e0078e988103))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3a4ecc05713b12d3602b8b4c9677015c59d4a0580ae28124b0c05712c12dc602b8b7080cf015c033493780ae24da485c057121545b614383e6923f0f041dd819b123d45ae02b805b002a006400b80450eed45a602b86950d22019a8b3c375189d459614d83309fef015c00c8ff6a2c7015c60f87e4a2c3107c563515f9536083457b515d9092212c89f515b86d621a28acc5a90211455e4568d0ea16f015c85b4fed82f61042486c6fb121a3fb2855c0572155455602b89370f4d0eae02b83fb07f20eac0338a050a1e19727ffc05700323ffa667c05710be0d5c3bc8ccf0ee9454e0b78d709c27068c7095151909a21443bc8e61229f0afc112514d80ae1a6c34f8066a2971eac3d282bb04e1452608681a4a28f015c00b80150032258a8a2c2b904e1450e0bc832c9b53015c4528da8a283015c3eb8db9186944de3069136a27f015c25c8b190eae1d6c72b85450536019a89dc7570ebe44e63a18200a25b157c24c8518a257007c2898272a243015c28780670d1e04fc32d5107803a042a87ec6290e4d35c60cc8d70a1df1ec454450cf828a0f02865c2670f4d42ee26885fe9d2f068c74b4911922e244284bc3df05a2114269dc6450c7e062c69d505d833e03127f5d0cd009b015c0264fdd884e0bc41a04f9f83ee29ea7c8c28b05c13d1605681349e57093c3c84f0f8c5617fa779c60d19253bbe3f98a889ddb0a641dd4e898b763a242e04e978daa4062744c61101ad3a0e1c683529cdb29ec1788a789ca714dc28d4e518c1a1adc37d4cc186be33026fec6610cb205bc0a64d9d80c21aca6b8c0bb029913e602b801509f135166fe8ad10cde2baa697c5570a66161a4dcc0d306ea26e2692c177082534561e181e3044d33ee1af82e916ad33e602b8017003200544e04ccf833e2dc265ec2bf00b532d6083860280b7015c02d421b8622086a001c311000514163a58504944b16748774a1986d24172404c8491449201e1848a188ef7015c0b580668eef1dec3bb46ad900e022440446a98d52018c3564cb38b1a3faa0dbcec9036d32a60698f449947185467b4c81807a3f7262bc6111965314e0148cb4985700ec77945058a0a432a5a8c9af1e55022e1ba808a94830dcc787498d8fb2263251ec617203d28b62b48e82944b213c62949d590ba27520c7c095031d28863a48e88943321847294a158e9a42ea506c6231ddd282613e8e96938b1d04776480b856e3e4237ac1df212d0d3605d8e5083d71d14640409d89de1564279409980ae005c00a801912d1025e02b8017002a00644e4408d98ae01ea03ec0bb1cd901ee02b80150032005c500407980ae30aa02dc0171b39016656d8f9315d1015e04c807d00f601e402d901900ae0dd4504405780fa01ec03c805b203207ac516809d012e44fc51e8b511442282430d80d300ae289431684f3141a128c0464057a27e28f45a88a210b16177c03e807b00f2016c80c8a151412034c0f58a2d0c3627145208d7110b60d3465186f5013a025c2df831d09460f1402b84ed1c02006c00f84df101a404a02bca15013201f403d807900b640641e38a19060a1bd44e28a4110aa0f1402c805721fa202c67c8e0104e5328e37a81ef0eb612e451084a300fa01ec03c805b203207ac5168a09141a186c069808c992321846e44a15813201f403d807900b6406450a835f192228f46548c911a8a026403e807b00f2016c80c8a1506be345451e4c91941228545a88a2103d628b4648908b1449324604c805b08922e261c88bba943b21647cf49c5997a1ebc4e28a2103d628b433c807d00f601e402d9019191202624c0c3dd06ea328a04cc07d00f601e402d9019143a260451e809914120d8c50a8c07171222945204b89930228f404c835d1a5d026603e807b00f2016c80c8981147a2d445108a1d0dea02641c68a1514120ba45c48a41197a1ebc69287589713260451e8a1d069a229404d8a1900b6441a04dc3f1113502664c08a3d143a026c04c8d2f1482229466783f108f92d0e33c90d8967f19e464649819302283251cc1ef09461d7a4c0c981148207ac5168cbd0f5e271451086192241271637a8c38930328744e289811471271604e809b225a22a441f498180fa01ec03c805b18024062046c07d00f601e402d901903d628b44e2808d130216fc2e188450cee19ec65a831880b72cfc51e8b4300b52cfe02d835d1776289459f8a1d171233ec5204b3f941a016c89c8c9106ce285202dc05b143a2cfc5c4838f148234be5dd8cfb14492cfe89f8a3c92bf109c604405ba2721bd402c805700b644fc51e8b511a5e433c2568b3f22762164316885510ee257c0fe8759225643ba89dd13f147a44e4648913aa19f2d44510834d013a025c27984ed0c5a433a697d139192234bc89d513fa27221aa89ec6791b3d33ee65e87af0dea1d5c67d84b9144144ee5128a0916a2288450a81eb211628b289cc1eb145a44e451e8b511442186c504513983d628b430f8a0899230bf40f58a2d16a2216c1c58a211776289450481b5220a324267dc1eb145a1bd465e86790f5e33ea895d12d225622443f25105803607f45cc4c9183d628b437a807b00f201f464886fd0cca441475e4c9183d6324289bc679226b162c86c4d1186be3442899c41f226308347b6512f86162152895c7af0f9a44aa071c01b01c544b63d787d72257) (q (ReplayFast.packedGroup 6 0x48fe00a80209afb216c6be523d808242fa91dc20d16892c7e58f8aa306be2b2258fcb17163d48e617e8c58a46f16ac2d68082a43702d490d523585e248ce2c58b92a46316ac2d68080a45f2b6c7748ae88823018c0328410a42f2a4c54f921714c148b618582bd245709a40f65229963a21a2913c2c105721e9a912ca75156e047c5465223916620ea910c7b121e1487e5309077148d48760d1819b0cb9486e0b5814ca43307dc55c4c1385d6304a90bc2d30fd2466a90ac7310ecd484e55a8ac715162bec2018a58a4232b5c2c58ae4a41f2b543988ad2a2bf457c536520d95ae2a2c5f28a58a4172d3444e520987fa481e1c4832aa40b2aac2c58aa8a4073a944344fe59fca2c2a900c867160947fe57486bf15fd47f657b86bf15c147ee57286bf15f547e63a48b72a3ef2b0c57b91f594de41dc52a51f3961a326458351f195ce1afc57e51ef913a225c1f888bca3d747ac8f68a4d0c2a2b428f6c60d0c22294a8f5cadf159a186c52751e995be2b348f3c6790b7547961fd8066a0fb0dc458c41eba0fa1fb43f581eb12d1478e42e8604a3c305140bb83c0a3bf083465051dd96c60ce2632c0670a1e31928edc2ff0f4e1f245df90cfa16e433a8ecc19f03320f0a808cb070cde2bb2793c5ab1e4d2766455901113b130164598c04a127101c849503f85fe40fa8ebc59f1fbe361432f51d590760abc7c851d399e616ec2c68adca3a318bc8e351cf90aa0c0418180449da316a40818608825b04b476851cd857a08928e5c73d011947263d88cf4a38f1cf489f51c5833a0c141e18e13051e09ca8e1c04306b54706183807ea37f0f0c15b835aa177189485d51bd8e1a1c242ea51bb89b601128dcc3dd08a546de65e8778a353137421c8437235146d626d877ca36710c41de51b1856620ea8d7c56903460b0400b51ad820a16a430451ab887201e417e8389086e13e41ab51a9802e467a8d3c83d106a0a5c17051a5922623728d1c5172295468679583baa33f136c26e80150089467600c8015002e27428cdc7b1103d369e1118da70c1146663c28a6e9ee32f841d086631ee1465e0bc80e4a32b01342784c0b9816019a8c9c7490e8e0102890c77504460232488c4d10c010a9e36b912084f3073415382791221464632f8659033a1b9a8c7c2b105c5181e2a288a50c0e11e40ba806705220efc1dd8dc703220c34346814e8c0f151414b806702de0c841de82af06160b8c3e382728c03180430343fd87fe0ff40334315862a196a8c6c59f190a0c5632c81450a1e019a152c3dd054a114418a827f045a244610c891103e9046620f87330231359e42387331acd462e42787ad13e2202a8c4c5ab0b5a25a2788c8af1a1d35b642c86271ad938361fc8e0c8e5b1cb4788872282330f741af82e906720cec6448b3704fe0c5c4c881650a6204628c3c785103900ce42b8032a30b2294740518387163c82614c1b5185145fe83b8a688fbb226c44b87dd1d1d45e625d917783fa1d721b8d17f06e221a2202c84707361e421b8c59d22ee2b8442785a1080a2ba41b88aab0b46274476f84b90f5e1d6c8929178a3030454540517f8b3a29a41c28a4e9f9b01342754f8b84d6005a202c59d06e22aac2d185a113a210140fe8a8114d20dec0f781fb183e3f347c5889c9f9b07f454087d7022910162ce84051f9a1f5c6cc8a8106e22aac08f8a689f9b213c44e85c90eb910162ce837115563664540917f02f6101455e918115ca460c1bb8fcd14d1460e20c8aaaa3031f5c44b88a7000545fe4278bdb0eb136668bf8407081236628bfc853066245fc2e58bdb113945fe42980e1066145f61f783ed00cd45ee427875d097617248b8c89d21430fec1fc80669d1b226c44b83fb17b536de4278db69b33213c0338bdb1d19304645390a086e345c42ce917715c2213c60885a11b320dc42d189d110a612e476f875b03be0eec1e18a6902da34f44bb8ae4982316742d185a113a2213c0ee8c109b3316746cc8a9722e245dc57085a30b422744429884b109e1dd43bc8b71086a066c55e8c1103de077c1e083c51a2245e60fe8a809b3316748b8917715c2168c2d089d11096213c1108ce30eea36b48b8859d0b4616844e8917715c2338c427822110961dd42b3837110ca167c429898510d645e40ef83bb078605b46cc51798c161674429884f03da3a2c137826309f220340d0819318de16148a68724a2ef16748bac78314d145c643483718b3a45c41b88a96a2e316748b88a8106f629a28b9c43106a545c61ae859d0b4616844e88853109645cc1a9843122e145ce1ae81dd179245c6534838115790dc61b88a4e94630a1c518516f86ce0bcc1028caa8377053c033819b07f2098c1dd405780ae06ea2cdc0570b3542b602b90aca167015c85950b980ae42e2850c0572141427602b909ca16b015c85a4fe380ae3f8a007c057001d3a3e02b8e8e9d0f015c7434bdb80ae2f6a804c05720113a1602b8e849c1f015c7074e8180ae3a0261ac05718692eae02b8baa9cd3015c7344daf80ae36ba708c0571c21317e02b8c5e9b4f015c6d34cd980ae3362645c0571915320e02b8c8298cb015c632401780ae005a00ac0570029006602b8018983f015c60f497780ae25da6d6c0571b592f5602b8bd49693015c5a44bbf80ae2efa4eec05713b92dde02b8b7696a7015c5a94b4f80ae) (ReplayFast.packedGroup 6 0x4d8e2199362a74b0f8c44451ad90c246b49d253ab856e0d429d4c511003136760328d9ca74f1d043a180811bcd4e9642493950c114e8e3308537216e4e866a383c1057209ca9cfd10902114e765838a7716262b2c9cdc38111914e6614c8412a72f0a641df53958e821d0c02053938b5600640a48660a7232b241ee8a8ca71f2164304521594d22b845718a97041a48529c6cab717c22b229c5c8530c9a3d2a9c4d0b705fe43b29c3c8591e1d4e1668483ba8e3b1c7423c527d91122214944937307ba49f29c1ca67041a2a529b9ca8919122b129afd26d05fe0a349af43ada54e099c327851526e63d2c1d683bea70301140208600a6ff0b7c8be829ea6fb0a3c3d5537ba2fa0efa62fc8a518bd4de65578be1158141d615d82b720e94dde17e8c90a6eb21846c053738616098c1e153718dba1b7c00c510f90b6443a9b7c56910194db636a86d700314dae17f8854a6d32a6c33c8a94a67b4cf457c536785fe0fac1c7936587760abc23a536385ba11e2741c30510b63a0a9b0c84d0775328654a8ca114994d7e85b83baa6bb2a8c20f8ac8804716ac5d6802325a20062172c2e5058543fe6318c748f470ee43d5465590a219543d14dd38616374a1d6c30d075a020487f535b82ee031299fc30b267d4d6654f841f15894d5e0a483c2a6ab0c3442a53538fd6207a9a8c30b0e9248ac10f8016a69f098c0f6534d909a0c2c9a451f796064d1c8fb534b85d22e4a9a4c081010601fc92c4c47988e267a8b0d16115414d1e561841f153947a68f48ae8a6474c8c56b534595862c0c9a1c3dd1bb54d061318066a67f09bc1e1533d8cf22b5299dc017043a48aa99cc65307854cde0a486d70cb948ae9158016a66b285404193338f4a4b444074f49955e3d245365301a602042a737c0891cdd4cc61118352a65f4b5c85f532d822a2a1c52f8a4514f208341b6932b884e0ce290dc59f257a475c6c2808724354ca608a8a8714be29f44f28a78a64f4b440118d48a03729cc80d8ac6a5a74b4c5695325a5be2ba2991cb110cf22bea969d2d3160d362e429865f175a362a930d26124ae0c044ba532195523ba4555531f911249e453d931d99122a9a973d27925ce29ea98dc889110a366c3d88ab517c22b1a98cc5a50da6196298bc05b09f20d4298ac5ad25c94c4e55a811515154c46559811515114c3e05d8040a1df43bc545530d83ee2aba5e2c5a517894c2e4258baca6132ae4557867915514c1e558841915854c060d09300a60b2a6c35f8a96a607107c55353018332197297fc6d70cba064439440238a2a008a009c515002533266648ac6a5fb05b46c552fb8a2a1b5432c52f9873e062409b52f795c233dc52a52f595c64bce67b8a56a5cb214c425835b00b64b9402152f1949a299c77c8abaa5df2b4456f8a8517ca294a976d2eb15ce2b643088a5aa5d74a0456686171499097e1d183a10552097a974caab25be34fa973c3dd154d4b96429884b043a0d6a971cec914554b864f28aa2a5bf2b7c33c8acca5ab4b5454a52dd85e22a8a510c07b1442280296dc0f919014b6644b920b11794b5e0598040a5ab105c55d402d836a00b2969c67915ed4b463d282bb0f554b3e5748adb151e2f9452e52cd810a203a8e0c30923814b2e2b18d84a5932a9c20f8a90a58f0f4c1d152c58c0a02cc63142658e9a09943d552bb90c24aec42a81050e9a010295ec659257a197a961c36b119139b66c98e6ca5830d541a98041043a13e295fc42715294af60ce921aa577218430252b995fa296c30d8ad8a56f2ae42138aa4a56b2ae420c8acaa5674acc3f687eb16014ace58187f316114ac61c7832ca55f216c42a52ad85720acc14f520da41a2b9293ec7b1158d125e24b84930b561eac9138b2d076e19840d1927ca55721742ff52a9860a435a953c2670f554a962229271834649c2951c85d10aa0c341858c62a4ef21443a69276a4db0bfc93652a1a44e099c94fc7a70f564a7628a880ea537067c27c5299953e1ec45505297940a0fe470852958c921e942b4880ea5270dbc464529190aa39ac181807e969f22945a7528f8d1e019a946c84d06020c0c631528b9a7e4a265458d5915114a1e0bc817b066149ce0439272a50b2aac07a8a4888bb117422f872aa4130bf490452839552045453f52818c3a183c527527f85e22e4a93ec569003149ee0cf819b00fe0c24062527987a60f3453e5277818a01fa93acea51cbe2b228d8c2c12361309e45d8c26a4e702242235271810e066c6c28660a4df38041fc83fb0752019c29a87aaa4db42dc198526b954229cc5638c87151549162d29244a4d3066c03f85ad0cb5499e44e926587f20fec25b8066a477271c4b9802112ca48ec4b4524996b2492432c5263802a1584872c5ad21c90a964c882a4a4c30ff465fc303197d4946908858b24a1497e444867915aa376c56b5235a4be48d4540525f9b26045492ecab3240a2e4c558523594f629e45448a7f246a2a1a92dc34d0c11430655890c114c54966406807aa0ff117c83f4e99952e3a64534525787fa0cc292acab7151a0bac1d05253957204545475181a3022aaa928c7b115c5493e06d80c4804b00944c3524d85d60f1c1d0524b895a0202924cd850926020a923c2fd065d3bbe7778a869dff22bc77f52458dba218400c801518c5490e55a8e591515490658687f3160d))) (q (q (ReplayFast.packedGroup 6 0x51ac1fe850f0a7216042838835107e539e15a881081cb02d40b580e4a9cb21f430594e0a9c7358453054e185ce21145b0832ca9bf32042f454dd85c220e2a6dc2eb011553665478be114f9535e96a9470a9ab2aac5548aaf191e2922a69cf9914b953465f08abaa99f2b6c5338a4d1f0e2aeaa66c5450a7a20faa64d4c929972b445428adf1a0e294aa64d4c503ee481453d94c7991a2922a62c1f71551530e1ff817928d53c1e5558adf1e0e2af2a49d49315694bfe0b681731b1e19742ab87289d533844a288e8e99e333843468ea9169a2db429f92ff19e153060fb8ab0a8ef228c3468ce1112e3a3c29c853f25fe51daa5fc0eb19f952f64509093140a1f72a5dc115150d52e658387b115a630c457b54b7a1e22b0aa5ac36106f2291aa59ce6d265a29eaa58c7ed16214b3604392cca95f2ae457f8a5d15962a3ca56d2b5080551d6a3a8a5c8dc71d0c37154ab8b3e1a2431885d4a9535294554523f802e48faa53d28d08ed3aee180910493130bf442d8989170e3aec0cf9227088552965338a9513ca2aea960c1dd008540968128a68a3570bf48d592c0a947007408452bfa57e2aa2a50c7f315a9527e149829908f151463f09450a93b0d8454651538cb2454c330540b81ea0db419e47d585ee502a132ca050c961f54132549b9efa2b9aa4cc7e303f61d72a4bc1ff0eb952562b1851aa927406c581549196022b1454f89e514e1523e57c81b514ad523657d8ad7158e2a2c4dc8a588a232aa490285bc829b021c00e8511029a1982a45c29902da019aa44ca9b152a29e46468a46a90f3a143cc868f027e1972a42c733094d317605d8c5d0cc214dc32d54839e4e36749ec5481851a2d02974d2e915014f6628b8f2727b2468aa3fc4f51ce91af639987351186320435e85e89ceb1cc473a547d8a2a27c2a3dc34d0cb551e69088caf154151de031854519e151d656d8ae91a0e2a3a970d2e11609339e2d68ce6a75b1cfc9d654738a6e1982a38caa9270651be6048a9499432b4c9c18ca084ef0f34878839f0f5e09daa36c4c1118d4cf699e8b0c924f2b2c57f8aa515d229740da812285af04dc49382d680471d2c28b8022a76f01849db546b909a0cb29bcc6fd26f127d62d589f4a8d32ba49928abd17c22aaa0dbc1b719f9519e0c181b893334af44cc5465926e1a64485889aa8c72b9ca30c58b1d6d235e46b893ea8bf40d48eb545d8c3e1874568545b9a5e161c2ae87a49dc73b8c542545984ce2842a2bc1a10dcd51560a58082a8a7108478054518d2e225aa27c50f2141513649b889c9c47051471190cea897141c28584dea89309bc0f6528d82e205cc1964dcb909a372c94654479492292c5f08a5ca88b1a2c2bf8722a8871f24a11534f86164d3aa20c30b078150fe15c83bc99e31964678865ca87b09841dd4fcd8e1e3f32a1dc58b15293b4e00c8ed2a87345f42198478a86f006c072543595560bac5405433955e0bac5425431860a10c4a17d17d280550b62cf85d4a85722148929308a347007c3a591a286cb0d9454254298e96145c4f8542795622f845615425828a4a3c9e781730e51508e2878a14a767273433c8978a0bb0c349d9905d00295086867850f0f55507e8a18066a19f0bfc8678066a83b3a3c44d541ba1e22b22a0cc37f1971505e2d2814b061a4ecc5ef83c30dbe09b400a4c838e9a0c2c6415415942a374c287917c99cf0c349d949b5884226d22bac055118a255c2ba47f78fee130c3b24575965e15d46735413844e0d42a08c4c1091d503e21e843b1fed46368b4918ca81b0bfc85b9402a8170be464054098122024c22b4fff802a3ffa8f2d4031c1a4792a03ce8f113950161fe8476a8070ef41dd814527f9201e1c482fd10c2134426691ab100e4b024fac74b13e9500636186c5165e231433f83e111114ffe1fe82fd086243241dd93fd84ce019a9fdca0506294fe628785469acb0b346b250f987ca43e24dad0fb13694fde0758600a7eb29a435f8a6c8bcb24b44a144898aa6179424484c4a7e70fc444f53f1832205a40e153ef8b0a4fb63148722880b10146ed53eb820a133402253e9a3560d521c1c3810706290a905c50f24154f9e06f8998a7cb4f940ff8a051c014f9614c87cd0e7e07f4747850f22954f8e502889ca7c3021c36b8d8e9e573cac1e053df8d7e2af29eec7d70d1a2ea29edc6830d0223629ecc66102de3a1294ed29d0f4d4a7e3998764931326249ec821d253d2d7e8928b810f5e2d7a6bbc5ad1aed46268c48d7712d14ede2cf80e1276d03260648c2aa7b3078c4c453d787a60bac1cf500f8e6a403a80bc37b202d4f5612a88d8a7a745f48d953d1966e2b229e7c3150cba214c3ce83c0a79b0b4c9a953cb87da4f2614883baa3670c148d953c7a2d232129e2c20d067d4f0e00b8272a7830ed42888660875b1cfc14c92a1075a380294bd297112d4efe21e843b002d28461868a10a77b24d40ff8a04a77742dc1de53b9942a09bc0f685150f4e0afc40753b7a2d2176a9d1c2ff02964e8c5ac53b58b56196c32c81450a16019a690cb0d1a422c429d9c14b16b23d2c1de866122d24a3c0bd85370d652cce599808288db1c8c2368724a72f27a49cb82009fef00547fb53b18b5616b403f53af86421aca858c305216141a63fe90689be7489c6f9528f8d164a3a776ceed04014eb628a87fb0f49) (ReplayFast.packedGroup 6 0x54368439219071654346facab91bea2b2aa86c0cb10b2421ca8688750b4a180c075921907160d74a1394eb2a322a9c5488a63083e4f12a8cd4e9208e1042a74cd611525454ea749152aa1b343c06554e998ba361428d939529c94866a869218a63b07dc984931ca10f2eec0654df5a9ea2c1a208d4f715ed032e0658411071e421c6fa54e58a721d5a6fac41101960e3c85a8df515fe2ba48ff805901d65394552885b05fa42faa72cadb0b162bfc3068f089beb032c208838f1bea42d4a728ae1264a2b94a8a8a9710b62b945cc94e92a2f356457155158fda279c51189a3155622241ea83d71ab2221457187af0f761cfc3ac88dd14d207fc3c08d1b1e32468c39989d1013e231aa72c0cb082237d4a8a9323871e216c43e860b1e3a162c5cc94e925664c8ca728af9155e2bdc39884058f621012a72c87d0c16162c33c90d90e5e211c68494e4a6472bec99191fb1c062962a8ac0cb082237d4a89d2f71e3b0e3c78e4f85959a38b68f58e2c9e3b2b4c56b87ed159a2b444f18a1f133e2aa47c28f1d10b62e64a748ad5241e1ec43c8825b080a33162cb8cc4a9d31cfc6c050b583fa42d297bc58b23d64bdc5578a9114921afc67b52f7a3d6162ca748a9d23fa4bdaa74d1eb29d20bc45238a9b26d25442a74c58b108e1cbc86c913726d2294c21380f50bda1d8c1a04f8595522b4c4cf8a1f13c62b4454a8ad70fda3c7453393830f02346c78c8fdd0e663e126fac0cb08220e3c5cb94e91092530c4bb8df4a9e715043ab44118196104460388b12432032c2088c0711624ba40658411180e216c1c6887d0c1622c4a798a7f150a291433c95118d7e380aa79c0cb0822301c45894f3298f2aa45579309240a531aa79c0cb0822301ca34c8b103ed38ae9698d3e882351a42088ab915d22a3c5528a5d06c639ca208ce6d29e610447158ab114f62a44524836301ea298ca87c20d222d38ae736932c882339b4715841129e72b345558a971502293c1e991269c571cfc3e293ad0eae18d42c28fa723291046736925d1cda10445438a9d14aa109c71544118822162c73694f317262a22a79c3d329e6291c60d8a60a9e7162c2138e2b1f1952ee89b8aaaa9072b845728a690f024852a34c1f714922aa45579309240a41166468a7a882329fc54a92bf045f445452640cb8822032c55c8b07159608bca7989a1154908be0658acb15b62ae454782eb078e40e452e40cb8822032c11789a190b60e2c686422f882226841178ab11ee32a9c55a8a910fda107c5318d698f0208341b38cc99ad2346a117c41113421bac7b88ac3158e2aec4cd8a1b13be2af45498cc90b160bc4423872f0e661cd45328781041a3f743b580fb01f2178c2618c811186436416489530d0208ba7b8c41101962684a348f71153a2c0c8918a6e9ee3397c39f83cd29063dc42d685ab1cf20f3487887af0eb2406c22881fd2089520e73c884305e251e478a8a609ee339e41e68f70a8d3520ca5d927faa1243c494c82f119d5032ea34927f019629245548aa714f60dd41ee950f0e7e3e5e069861117ca3e5c18e550f956a376c55940cba8d2032c6dac11514f9032e6da927f10b651a4a87873f17fe04545438a8b14fe263c4e98a0f148a162c30890f117c21ebc3dd87bd0cc61a0c3ab875911b23c9c25189710b7e072c0ef80cb11821eac260873309ea123aa87c115244152ee92890f09b6b51a47368db5132e285c55889db240a2a9c53d950f152136d631c927929762b0c5638abb1336286c55e8a9314fa162c73c88890d061a04144912511b223f448e8db4a97752ec08a8a7913ca297aa87c119108d488654592211511542658092211605520e56b922115a951a64d08410a4ff2b345558abd1502536c5275105a2860da45224f8d9726295a4d0c63529f110462088ab9160e2b2ca7a841115fe01640758f8d07160bf45f18b87220a26827c6c41115b62ba42c58b0715962bfc50189bf157218e454782eb23fe4ad44a088470cf601643998735249a02a47c644118822509a89ac6792a221cfc93f4ceb908e1cc4a48490da5a21bd43d54411aa1e10445578511a6122aac35f860d154e481450b8997110a436439f85111b3e17a44448ceb1566149c26183df0f6224327f6c60d22691046a86946907160bf45cc84111fda196aa34d50f2a1247aca348849290619e4a88cbe1226b19e489a8abca8d35434a87950928d2520e56f8ac119862a6aa34d50923d649fc39f94690cf2162486c54698e7e1b8ca418855060625947c389c8a4ff19e4a34888917c2162c6cd927f1525543e56894cf155154360fb950ba6124c7aa84ca53208e292aa83cad1157629fc7ce8a4c80bb47ac8f4805d25dd3e5e0f78f96aa0b1d043ab55039986294aa80d2d5152a2aec526836929fd33ee67d8a7aa9ff2b4455d9015149936d61788db5108e0e7c8018a09042a3f72a7ec85b071621e2661c2f106d2330aa7dc58b1cda211aa7cc8ad0b0a1cac39181750386021c7f5514386be0d8c5254fed8cc2367429b8fed22861acaa6bc35d071653b4a6b54f79536279453654f5954a53ce4f28a76a9e319e498f54ef8c5a0d3430154ed8cf22f8473c8a9314522992a75d4d71551522e6578a9aa84f2c1c969942688230394196832f0822522a5ccc2fd0b5a16ac76192c1173153a64578b97071e212c32d865901ca)) (q (ReplayFast.packedGroup 6 0x2acc17682ef26a6231c3da88dca85b005c4e65425a63a000c55c93a1914251eca7453678a7e161a98ec88106224c72804c881264a2f8455e4a39808e2c149d0942526ce28e4188922494731cc458587c5156e18e48048b1307a60bac5738ad914b6034c7da8a39063550969d08047062250949ee9224a84b011c58293670e6a1ccc5898ab715920f1c1758ad913fe28ec4dd942517c21a0434193aca84b011c55b82eb148229d29d6c8d911ba230448980cd062e0c6c1b981f4a743011c0018ab6a6ff2bf42528b12a6cf011c9b2cad928c62ada9afc0d50cf616f2187cab706220c3a35ec8410d7942be16790aea4df1f349374151803605429a6c3811a7939a64518e68973316945cc5331861a4cc2922c6df24894cee3758002912b068c44a46078c0e391291cc74b247146b640991ac99cb217c672508787ea421a63cc8a721262f543ee49d99156276463c8b4ca3bb0cec07d80f923b906de30681b68aeb3b242ba41ad812206b278bc0951e2d388e7118066a0bb052c82e411980760462977c061284906ee8f592ee82a306ec0a84e698c6239a27d5c4c31f553f363898fcca3570e248d5533190a24d3298ac43326c9471617f93a09b4f21846d34895810a4712303c8950c0d3d6e3068f5a9e9f0e347a74f2f85fe3cba08fc311023d4bf636b9486a58f10cc9b34b33a46e2cca93bc06526fd49a6032935ea437174c90d52518b624942931c1a324d1495642c925aa473213c93b522b8b564c52909c30726754846185922a9373186c4dc5151803e4542728c6651ca139661758e58a35b1d84959516390be4cc28a9c84f235944ae17592c6a20b498c5ac4b3590ba2cd2672c74919c942ee2ce90baa19315148b1508785fa4322804c8ab2011322e3a68c8aa10311248824f7d8e8652627abc69328592c7e1888b1e9d870e2491c4ddf811244aa291c5232101263639e898c9b6f0ebc97e4b2589262c922cdc29d0b3536a6048809308b11bce3e68f94861f18e418741ad835a1bcca6f46c18d820d160d686fc861f2c544dd89ff160a2b6457e8ae7151a2b248f8858b05d60f1c20c88471f261ccc39a92551dba400c7df8eb481971f149d640bd8146097a023c0cb008e31a406580471b6e36a42d288590c5a180c43e88590e7e1f343ac8dc9017a0d140f0830e9b6f228c3468daf1096415a6d4c047019631a406580471bbe2f9639f87cd0eae12dca2d84a31b5247ac5548aab14922f9453d4da98f9a1cfc3ab84b7186a1d640f784ad094636a47be885b17fe4b047ab88551d86013443a89e909e236dc2b38fa69eaf0c1c7ab897112de3e744bc4f7daa0e47ac73c8f07210e2f945258a47078e3442787d213156931a639f87cd27ca1d6250ec419249902ee9088b931611011e8a9804710b2169432d9477143a02ec9ca8dc9068a2eea023d15301963df445188a51bbe47ac78794ef29aa2aa45578aab240a2a9c5248a7b0d7e06d4069837517ca04a42f487010946011c63454ef90b60e2c17e8b990cb619646c080e51a5e491c19687531d1e512c85554d59efa032c45181f6a9931cc475b4f0f81963df44518f0f01963df445188a51bbe39e465194c9157a2b7c8bfd17f149d53266ef80cb1efa228c4528e7919464c442c594d505e25324a71cf8d14a9535645188a51526487c54d54c9998603d47c98ac0a8ef169442c94eea6232b3455d8a4d19862a52651cafb24222b9452c91fb19462a828a9d1531efa032c4478893140a228c6ef81ff0eb21d7c427885106560cc4026887501ca19846978d850abe13c297fd1eb15a22b3455d93111499454e97f8f7d0196223c502866311462294a3b85a522a607ec9f5c85b0c5a180c9f585fea8ef47aca3b81f729a951de5408a85148a29f4988c6bf1a4d484e563841924254bfe0658f7d1146377c989931103ee53045488a63246b1e0469551538b4a21643ac87410c5a180c2ff84d122a53df66ef80cb19e23df442d8c0729fa21dc91a88971b5e226c42985ad0b4a0a746d1840b02da4c4c6c780870112110c085835b03ee080c5588a6315661e0464c52358cc618b4a644cf18d1a51dc6708897053a33c46d192ff08153df66ef80cb1efa36bc2d28ea924693df606586970d322d3c7548bdb186a1cbc42488770c5a39b478795071cf23df47834ddf81962284a71873f1bbd538e0658b3b297a2284a71868d19c2225c6d18b7702e605b4394857d1b1d538e06588a129c6216c43b947b914238443eb889728f62812a74c8771092377aa71c0cb1142343c06592171e1d51ee14a8299107e139c3af5217a97a07da843ca85148a422c53c4f0f95522abc555920514922a4435f8d009e0f3c1c5404ddfa8a21f5c61a4dcb94f22a6c2018a469983377c56640cb819621642d290871e1e18ac5e984bd10ee21f430188ad06ba03ac660838b242e1cfc6e58854a42f4acca3d8d6129c62a945508a9d0f02485aa3dcab12a3a2ad2660c0cb10b2421c315887d0b4a180c6608345244304149ca88549983032c2d28859210e18ac30180eb10ee22b443e8bd319821cfc42a80bd061e07843ac87d1251e51ea660ce6d06ba494c6608aa714f62ad49a18ab2998353a491090f119824a62843c0cb0b4a2164843950d071a0e3ca60951910ee17fc45784bd262607dc3f6951d9522298c106951b8f021daaa8cc62d0195) (ReplayFast.packedGroup 6 0x1cc47378511161a015c73890b51c2a28b41fe86e70346065c727847280af0e3c02b4511861e10441ea84470a2228e40238e71169e39bc398872f2a264c9457188850f5e1e9c37a87588a230c3c20883d5088e2d3c42088af0a22301c2ad451195561444557455b861e10441ea84470ab622bc1c78b4f10862104397887f0c16179c99290d88bcf22bc1c7887f0c162d0c4f789ab14562a6c5298a6d1f56109c1b68d668ab70e3c3978047241e015e3e280cb0eae1b9c25b81a307fa015a223c3d5169e21043978a8114fe2a14547860d16850f561ea8ad315c22a1c2c58b4f160e111c5f485e6888f2d9c55843d59f3e2d3c22383d515562aa455c85e725ed0f565a7844707aa28e457f8b11296201640758b870406156a51cc2fd008e39c45a78e6f071e3c742f38adf15ca4c9461888891ab21ebc1e28ae306561cfca1245e7969e4c8a1eacb4f088e011c35a83d515d22b6c57f89bf147e2c44a588aa50b1618347d580590bd203ec07c84c116c6156e3b3878114ed0f562238b4f0ab6288c4d189e7159a2b949928a971112221417883d507ae1eec46c88471e72072ca8a455baa26111e5a78447155648145578ab90a234c24554860d172e122e42490d8888f22bc603804714721b9c2b4855b091622bc5a7844715be2ba441a87af1861111e5a7848b0b16179c2458a39008e39bc22386e70ad2156c2b288af071e2e5c71a8835109a0b7c85585110a860f14a5380669473122c4578b4f071e011c0d181a1032e2f8c23b83c514722ba499288889473162c28885e7995e2a92288c58b206e522a245c8af008e122c3738c07008e1ad454a8f85257e2a541788acd01962b549c18c0f0bce0d02245c1a303422f8c95f8a9505e24e0c66083408823011c35a830f0822210451c89f315ee2b4c4d78a2f15c22ac45618a870c1a14445818e6f1b423e4c2f48f5b1dba03ac2458be3153a03e4537916f20aa231c1e488dc94731044420872f061e1cc451c8aab14f62aa45578ab30c1a31a455c930921b128e6208873110862104023830f186639bc6d081f7147231a49078ae315f23e4c0758be319d528e60238e710e5e1ad445d8a39201253f47f68ac1226e2b2a7f6c73110861cbc73c8fed15f209dc57f4feda08e4ba2619c0471cde368480194bd147240246198feca01340245744fed8e5e44a45608fed159544a6421884129ee39e43069135137e28fc5018aa514ee3eac1b38d66a00729fc9d090028823011c187841115ee2b4c5708ab1150e162c7378da11f2603ac5f18b67995e2a72288d4bd284d1046023830f08222aac53d8aa9155e14447378da1225114465558aa9155e183450b8997240a011c35a8a910a222ad43f68f930bd2130c2608b6714c61e043b3451195522abca5e8511157110468d68410a3bb1e0453451ad808e39bc6d081f7221e2f8c732c22700363992894d12917c510462088eb5957a2a5c4f28a6888233ad42088ac09d6b0c3c0238eb523be53ec2c5920b1cf21ad431c860d18d2406c8d68fab29223e4c7fd85e925c63d6c61084c126fe477490fca65246a2a4a8eece5f23ba487a9bfc2f905ee0bc446388c11526253476e93d51939482e02386b52415485e4238d0929c123be47780d6a3bf011c90b8e6f1b421ad480191df17c603ac9bf805915fd4dfe5f1885b071640242c580eb10fa182c2f551dfa3be4d96a7a8acaa41747ac8ef8ae929a62a928efd0090b1632bc549936917c1400e5428a8f0cf2536275ac047061e29fc7378da1294a30ce1c5910f216a089a51cd4cf15a10c3e51c81d915b22c1455b830f0dae1b547fb8c3328c61cc4585811511660b743e287fd106d30ce0ec830f156e2b64573858b160a3adc399873518664f7408a4c33959210641e382eb13fe28ec4dd8b1321e22f842988683205e4eb2187c1d9156e2c1456c8a3918661cbc3988b0b061e39bc9bf87cd1676004c9999295241530ce0ec9364861f0c3c0ecca3903b21b5c36a8c3310863ad45558ab1228e1cc43998735200622c431a8fb910fe2a445318a4906ba477a801cab3285a2ae45548a17132e276c5538c5120062ad2a16c68d11461f3444b500387ba2cdc87d8c89051214c49d64d9391c224945044119823232aa628c7c518a130ce51c81d90daa1b5c8018aab240a451c61992050c6a3ee46c9884698672aa4a1688a3062218d44238c331cd950b65538ab907ba0c4431a942d156a211c736934310b62acc43e8a490e7e0d747cb542d954e2ae402f8c50a4bb21dc43f885b0721400e51c81d91d6b1b5408a8e2b8c6a16147f54c51915a2f962c28c5083b328e435a863924ba21044218be513e62bdc56989af15c22ac43068e2b169e2b0c1e393071fae3e4c2f483a1073e122c7df900303b23ad2715cbe5156238ac5834be590861ad45f28b4f0006276c555899715522abc984894097cb1cc442186b50622531400189db1556265c5578ab3285a25045f29308a85b4e84a858ab8a84b1bd43d352e994ba414c552525da4ba2b84569858b1d6e2ac292ec31124ba50949748b4f15d15096a12942d14922d3c557858b26123232a16d461284b50941889282a84b2cec00194c6a63b005400c942ca4bb28e4a128003155e2aa435a8aa715562ad47eb860d263a2ae450b8997240a276c1888a49191a19dc531878105a617a42608be524ba)))) (q (q (q (ReplayFast.packedGroup 6 0x12c24288d70fce1fb43f98fa315f62be43e280cb0eb241a43d287a71da60a340a483d518ca16b418684111c2606849ad48d790ca015c0258485059a235c56587f3158a1cfc89b48d7859a012c46b86790c1a162c7638eef0e7e436246bc86500ae012c24287e72962490439f87c51b8912169d092b3075b1f3439f86f30eae12b425b83ad21424f8a20dcf4b04e5090e89d87570ebe13cc14c828d1efa1d04508803e83e7106c165845680970b340258a7d158207cc5328781158e4e8456586790463341c52541f39582277c4cd8a7d088e3e4c5328f191496044e6838fb501de2d8a025c2cd03e6012c089878114bd044e542898f13a6283c52f8a451e320b4c306858b0d7e17a426084c31f2606d41bf80ef20ca40f46158eb90496044c2df404b83e608c43c08a6d03e608c43c082cd0b16183435f85e90982090c0698375036a341c7da81290cee012a118c2cd088e08c45368f1906e628ac4f789ab14a606ec683852d1d72129c177893f148203c402a4231859a07cc1188242888f130494f42318b1618347fd8beb01a60dd40da8d0713723ed4094867701de08c40258f191d71090e763858b0c1a3fec5f58a0714861afc0d6404b8096235c2534231898212143b241f3859a162c432805703e62a14545860d27423e4c54780eb0cf233a486c80c7109e21443a08743182a25c20f9c447059a07cc49e82cd11be162c3068ffb17d60dcc12193a114b24834a4691fb01a606d468380ef0dda08c2121c58b0c1a3fec5f5837300b247fc52e9475259e03bc37680d3036a08c633b84a7025224e412188c105da348a0f9c3dd1d8e26ac4f78a2b14da0dcc52980d31a0e313c7cb9039063a1a04341873f05da07cc1188af911ba51b460748df91be24f657d93a115fd237e3068865127a4e8452c920d23f6237c683493d8c1a47fca3a92cf11bf1bb433b8787094e24f44b34447859a162c4328057073227b44e9898f150a2a2c52f860d27421afc7c98f19151e17a433c913d098233a425190d90142044439788cd088e346c46f49ed859a27b457d8a6d27420dcc57f83dd145627bc4d5858b23d6294c7d580d31a0e41947cb831d0d021a0c39781f3118a1d9c1058b2e93db0b342c5860d1ff62fac76389ed27422964906948d23f629cc68380ef0dda3c645b1c6771d7127b651f8b1100b247fc52e92cf14ee03cc07785e90dda128c2618c2b022247ca343c14507850466174835f0232347a166c86500ae2b4c16689ed11022aec53f863914ce0dcc16991eb0d0d28c65338373152a4e0c668468795a21afc55d8a4d036a11641ec903d07b6287c4cf805512ba1a1c97f49ed95762b4453f8adb07ba4bc235ed45121410b3653f8abb15ae4e8456d83dd059a1f9ca50873f0f8a032c83487590f4a1e9c98e81ef07aa34442d68d7d15290b365688ad70d7e4e8456d83dd13c6287c4cf83990c72322459b8e090cfa299c1b982cd149a47ac0da8c4f13da39043808283058e08dc21185750d7a15343b642cd943e267c51882cd13da2932518c8e100aa24944b5894f0f7e1cc464c8bb90fee3ccc2608c9c835b0b4c3c083731fae18342c585e91e321304411881f1eb62d8c51882831482108417781ac96c7238446c896b11821f041778b92967719ec51cc1b10df928b6287942321ca27424c9c5172725262628b87ac920b228484e86970d3242845bb88988fab0c347098f4b1a4a03122f3c85b060a34541ad455ba5a63222288c74b21a9111e5c99372882302140a4865b0cc214dc71f8d9d0d660f040bc905d07aa146c00f827287ab145c137807e861f09dc1ea86351f7252ca13bc277156229ec1ea89a11ee109de187841104ee2b0c58390f10f5e0f5458195090e7e29bc4c49123153910464518ea884ef268420883d5008e210c36a86d71cf252a413b8a2313462af4574919d17c243c41e690fb205e0a843408d93073d09de39888410daa111c9b28e790d6a210c81782770e6a1ccc4cd89df14362a4c563851101f2230446390af0d021a0c46e4511908217c43b18fdc84ef210c81788410e5e1ad431c8be121e20f3487d82770cc61a043d7839f0742203c01193330eb204ac15086510a1e07fc0fe8a0900ce0204492891d01b6027c18180c5120a03ac09b85f100d21d8c46c8fdd1325111e562927f161910464d083d5008e1b54a548eb508221cfc2c58caf28f2211c54989931426275c55282f905ee2f8487890fb059e1a043d788dd0eae4ccc46384a309ea5042208c58b195e2a4c552929921e10f5602386d51c550c3e02386d50dae263c5078a8714fe29f480c82a108320c3c42187310e6a2a24a168c51151e2a2c1e68be121e21ef4340868311b22474775430f808e1b5c36a901905422a0454386b514fe162c507898f148a184442385e920ca1f5202bc30f00ae2b645738b05151a2bf41ea872f0e622c2c634913716250f5602b8ae7160a2b6455b8b15061e2a341ea8afd08222cec2008c69161e2c2c7c980eb088e0bf41c48ec3065642d40ff90bf140a212c44e92bd0f5e51fa223cb05154648d453a441195b2162c5898caf0cf22a8c1c4921687ab015c5738ac923e22b642c58b150bd212f458a8afd14b618dc02681b51b75044639f811080af0c3c20883d50e5e2d3c02b8af715a62b8489b8b0680af10441878447071e0f545a7872f008e) (ReplayFast.packedGroup 6 0x219402b804b089e23a4569899f143e29fc56b8a67152a4e0c3f683610f020ba419c842f085a445c78c92db0ed523a6025886500ae2d3c22788e9135e27cc57b8a87153a4b4c8fe88f985d22502474c86500ae012c46f917d11f2500c18688531ba623a439f8c8112f2145c2ad87af1d0a05145b7865e91f3219402b804b086610d420a858b089e320454289ab13de28ac54d8a6d1da60ba41b085491acd237e47c88de99031cfc89b88e89347051474248df8e7e1f3c28788df246e4cca47cc7cf284523a62c5804b169e219402b844f151e2bfc4df91ff147e2a9430682e9108e01642f487350ec603e407d8c81085a0ce41b08a768ab7145c6aa8e710f49113e39f885b08620c141c6851117fe2fcc1a980411bd250541f78e848097156c5668c9715d24c942278ae315c21cc455e8adf13ce288c4d1804b062232a44748a9711f230c487d87b70f72237446c88f114d208348b78c0f118e3ce424085c10b76186c06b4ca995d22b8c6ac8ae4992f219402b82cd0095113e2ad886500ae012c07f8abd05fe1cfc2278a9714d20d9c20f8d11019604443e28cd1192e2d9c3ac919d092e27441d483271951125e258849728193446570820d15ca1fb43c08d4b067133ae17a88c699a30bfc3a6826f192e476c3fd801702920f04a2190b6997710f40808be287530bfc0438ca90652284470983a89953052c2d680c51cfe417264bc7fd04da476a3e9c2ff07ee1f4ca2c8e0d0086020403f804121c11f4e50289350fa6388a1d4c14b0b5a0bfc18a8ce70cc20ea4287941e98a31d0c3a0908f004225cc4b4c965246a25a2516c063145930563ac875b0a864e24516c0610fc925be2d685ab004225cc8518965246a4622377c73f05fe07f4a24455b90ca015c02582cd05fe156c37788e923d628b460a884f0e821d0c4b7814b18663d2c3ed81ff1b3a0fcc93192ad220925be3a18741211e25bc4bc86bf1f322732619c2ff2746052c73f91c5064a031260ac2ff16ce305400f81fd12c2018c94383f5028a433c6a38269088a021c28d921c982b2d9c4dc8b6296cf01840ff896096c742dc0338145238928b6025855b0dde219402b90b5145a01944dc884f0e8212dc2c090ab1cf64e8c0224a2d85fe42dc85c832d03fe27b607291c493731f646dc49678b162d0c55248e990ca015c17f838b10b642d4474884f0e82259c0ff8753009a42fc03e9395238a4e8c85b8e7b0b0213b24b3d0b912331f6470b48e990b60e2c17f8d7d17fe42fc2d580408ddf156c432805700960b3445d94fd23ee1bbc55d8ad715aa299c56d88d78f621bc63c093cc8ddf1bbc5608a9b083e397c48c46ef8b1647ac35f8ca323ee1bbc67b92f5246a290a377caa5253230c22adc86500ae012c16682ff0e7e113c2ad80cb02221f14834875903fa07fc25b940d216e019c24b84451c2601fc2d680db20b9156e025886500ae0bfc39f82cd089e156c377884b0de2237ca06841511d20d7448c88d7157624f656b8a6720ee293248cd15f11f73fe452948e9a16e503417f90b9065a07fc07290cf00ce09b40bc80db088a0f5432f48df8e7e1f3c28792d126664c9c94a85050cc2052c99a48d78c1a162c35f8cf7226e2972378caa5152a44dc54d46ef8e7e305c28885890b5a27344bc89c12766183486c455b8e7e0bfc0fe826f27721f4425fc7cf219d113e39f838b10b62ffc28890b524790b3617f8ea907ee03fc166844f111e1a6450293bd21da16b40a58a1117ea0984242d2a50ebd113e1fb893517b61f843f18145219e2fd47978269088a068c0438d8e859b03fc1fb82ff071642d419593bd17b6051479740ff8e7e1f349de87588097012c5408abd01fe4c94107cc8915d103fe0258acd15022af457089e71446268c432805707324e8424280ff083e0ba41af820f15c61cc47bd88f901e23db413f82150426231c49088dd04ba3daa107c73f0f9a083c94b8893140a099c95392a104a7193c1df420f8f9a38040118a2d214103fe02593a115ca219402b848515022af456f91eb041e03fc1658421149e0dd479140ff959a2af412986c30d8a279c51188e911f63b0407f89b9149d094e37e81b5149d083e54b885b27422b9456f8ae1159a279c51189a310ca015c31c86630cee19ec1078ae304a61b1436186ef0de236c41668b2f0842208465d8454859b1bbc51189a31e861ed441042539346288c4f38acd15be19ec33b82cd089e36c412984210df20dcc534444f884645fa129c7310cf619dc59788e91b6224b47a189190f6a4d4c73a87910f0214042438253042e1db2166cadf0ade293c8f58c96841f0c1439f87cd0a2238045ff944f2669012e166804b150e2b0c4328057041e1214227420f95ee083c227c55b160d083e9d08b0311ae1afc7eb860d145e27cc4d7858b083e0ba41af897b1eda0cec2f48f5b04fe03e446e844f041e0b2c46386f90902367a227ca2f135e23742f489f316a23c0425f8da50df6231c37c844f1321235e35f8fd70c1a28bc4f989af0b163e4c7ad893d11be36c446b842112ce367c4c7cec1128225c637682ed1d71259e4b386f98cc6114422b83c50df2308c44e496786e629ba46fc0f314a9235e306858b0bd228bc4f988e911be251446b8d9e927b36940da8a5491bf18342c585e9145e27cc47488fb128a32a42df88d78dda131a025c86500ae)) (q (ReplayFast.packedGroup 6 0x179c1e18f4b19ce0ef494793b5260201fc1ea81e327c2443c03184129b43228c3468ce1252e026c1fd90a10a7e2db43949337038503a604384108097012c07480470dba01bc788862d17760e341c79313298207dc02687ed14c62a4464b820d0f0212f43b549db81a60c6a074c04b1b421b7c36e80e900de18b442c85a5177631744ed8877061a052c00a846712d13686025862d1b4203a442c84029b8b52845694b47936627dc5198b469b7715143f24da5808a01043044da1809601bc6d08dbb1b4a1b7c31680e910b216942ad89da9b7718b442c85a50bfe180c26884cd0ab616949c092d7282e10cc82e4da58dbe1b74a0b8433002936865a7806e9a2b0d8c6914d118a8a1d5a65bc087010a052403f939304e614dc9bd4607914a181c04d4b8988864c5a037cb89008e1ad4037804b196e52f46888d149b2708345324d1590b218b443e942706ba53ac6c98d151e92535c30d8a489b272bfc52e861b1a2b34546c98aa715822a4c5258a6506da53b26c9cd151b26359e33c8d67288d364ea7b8aae9acf06d49bc4d15a6ca2ae2688ccb700962e2402386df0dba21641c58c9f0bf221f265bcb8900de4e8490c4b8980de012c31688590b4a21f40748b8905fe215417f862d10b2169439f86e30e82100c87f86dd0dbe052c00a8969216e0c8c48c4b8981d22e240254ca9895a3c6a62ec743225d25a6a1f83c081d3012c316885910fa44241c583050c5a21642d287410e86318c9f580e912d12f6641f8835056a0b824edcc6302122f622adc30b2095100e2d285ff0c06156c2688c5c81170ba4045406f809a100c025806f008e1b7c36e86b510b22e24a498c810c5a2eec1ae8877117631a44ed8e79292251c490f8c97097a2ee460787811486457c40dc61b036a1c0440d8456992f13c4277853b0b0d276e3f68aa9228e2abc55382a113b5320657b8ac3260e47d25f6c33b1ac24c0a5e5cabb149a0da454a44038096216420188bb1795100e03780470d6a012c42c8c810c5a25a41508ca9261a2fb464b8f0f0806293453f8aa9036a2cee1e38cb688074acc20181f713b7265c4ed8a6314921e041698cf520ee06d430d8b3b10460a0c2118f00993f327c5c34ca987162e9264fc07917c5325e0fb8aa69903012c42c862d00de011c36e85a50e7e1f346e48bff26660c1c28b8c6288074c1c52a8a8708062ac2037c04b0c5a01ba62ec34d183b1984729865a80df01bc45d8c1d009527f63d78891234125a636e86df002e4912166c89d0a8e4282121c35f193d01be037862d009501be12187430e822144166806f009621642d28c63029625a436e86df002a23e4074c14b0b4a041421d80c5077a05dc07449698b4a17fc3018c5d0abe1982121c04b0c5a090a4b3c30d061625cc8588969004123e61c8887c8487012c03782cd0b4a216442a830b061a259c36e88f90d322f6c34b858718c612b412148f98b4a216442a830d0616318c16688f917b6051432f8d851e3527b65618a651a562b124e8ca9f15262a849e68a6092cf21642d28c630bfe25062488f1a91f31d5c44e84b12141156e2d285ff0c0612641a6866080df012c42c85a51a6a01ba24bc29d0825113ea329296875b0104021835680df0eb445d804b0e7e442442c862d00dd0ea612992a68227212c43c404b8226012c4328057169e156c72183eb071e07f40ff844f17d222bc5cb92c710920ea48e28b6302961f644e884b10ead0ea60ff81fd019604443e2919d092e0ea403f444f8226012c43280570ab62d3c574932515ca545c534844f11be2a5ca068415149e0db4688455b8226012c5a78ae9264a2b8443280571502156c5f488af152e0ba45348361041a22241e28339082a23e4428830b061a3c6c25689d091f30eec1de89e9028a052c6e3896108f20b7c9d3455b969e2ba45729517169e2ba422788df152e156ca17841514d20d84688455b8e7e0c2c18689d11a82156a089c04b10ca015c5a781131c860fac1c781fd03fe23e45cb8be9115e21249638941238a2d8c0a587d918fe1d5c41a84b1010620424a0c1ff03fa032c08887c50946125c4a08967227a27341d4931c92cf25e41d48ed2928327041d48cf891f3012c089838f10ca015c17f83eb065a390c0ff81fd169e27b406383eb05fe237ca0180670ef610d421991eb02f223a467c8ed319a64c72474c515246e197a089c04b02262fa45a7886500ae23a447c8ad314fe2b545338a9527060ba41b08b9313fa303a47ccbe90b1623e457b8a8515f24d2c54d48f997d2250433c8967135e27cc54391fd11f22a724b3cbe91282259c3068c811f362912640c6790b160ba46838f8c92cf19e430688af17d2259c4248f4f10f125062c591ff154a340452e48e9969e1cfc06581110f8a128c834875913d226e4256917d14222504640913d263a23a44e64c819da623a44bc494199f22704474c4352829044e474804b169e219402b894102262b5c56a8a670f023264101938308623a0a4a0cb0329722c02089c04b169e23a4432805702262a1457d8af919022a6c18289409903162c9a5494180962d3c57f8af910ca015c42d843123d60e345f9835301d633f435a8ce7272a35f42d589791bba37a2089c60d0b161afc5f58ffb1f2617a426081130cf2497c9448ce906262502089c60d17d6162c5478b0d17260bb40898a5c91d3) (ReplayFast.packedGroup 6 0x215c12988bb19ce21e4227808701121104599808d044207744018c150721113e023885704a622ec43c8ce70e7a113c1c882ff16e616ac242940d08ba12dc68844858e7a215c60a81fd26911176a0684b70f9e31fc9fc444f99ce1cf47c69013010a38d44064403899e12b44fa42778b56007c793924884a7011c39e885704a6021c044844109a6472c2ae827721562d6425b8b33214237a2187c5630abe1dca13bc697140a42849c592a921bd094e023873d04ee03fc12942778e7a215c13b8a051ca64e2c256933110a909de0f5814517b6499c3ab4253889e1f343798277112627a412987aa84ef1f3470092650ead07ae32e8d8f0a6a5392023c04b03b21b4c02385a50da64e1c315885918ba13349f584031c9e01120ecc04b10ca07ac0ec8277061e0cde458871e83d7012c31a81eb066e42242c2838f1c561b5422e8484866f012c0f588b1066e1c7e1c78dd0866f012c0f586351f720cdc2198435082a22c431a8dd106ba1c7c36a8e971ffe026480490988e3f10cc21a845d20fe15e47808019002e00547ff809900421e0491d46bd8c6a3faa343c2af07750cde02581eb116218d443b804d109a0cdc24286d50dae43342bf871322fa11e41dd82af05164f0a242c635116221dc4268849288a45f47eb83bb028a27a403393cb0eb10cde46f942e83d7012c31a81eb1c561b54a7c41eb83d61c7c4b3868700961af42428a2d066e42dc3f28eef0522284219bc04b03d61c7c4b38687090a1ebc35e89b30c6a147c345857f096e14e44b984e921ca111425e896f0112212c26f865908fe1ad419b448585fe2d8c424884f0e863144686814b18660fcc0ff896909090cde4e88887110a059c4d792b3066e08344f68c0f161127b63c089a513d90cde534902514e217c46078337172527464e88aa08d0f012c39f88df0d0e1f4494790cf04da1e7499b84448d0f489c95086872842111494785ad07aa4cda4b3c71f03d6012c31a86bd12ce28c44248b631c2e15fc25b8e7f809a13ca70bc2ff216e4f243f24b638eb21d5c0fe81ff096e2d8a517cb0314662c224d7c9af13e628bc5708ad3158629bc2c583df22de17c47fe88dc9bbb2b144d28a7094671cc43c849d1953a29843c089d094630bfc0258d0d12de006c2d6814b1e9630ca4b7c04b0d7a0bfc628885512de07f460a49b3960e2c4453b8aa5246a2c324b3c8df28191c7e0f589a100951a1e91392a1088a4a3c36b831483d707ac3438415009618d435e89a30e3e49f4331926b12e61114518908f01120ae44b38887078a2844628904b003e48b426f872d03f60514033857f096e13a24b3d29921de1ec492889b314660464562471f8e7e259c46f873f0e3d268e5838acb154a2a3c53b9081201125ce36b81951c2d259e16082b9244e1eb43d78e850a2e05146ec872d92d2284418580808e3f111404386d70292203c38f87af0fa24a3c6ec93ce8e3f1b5c950928f1fd907ae025871f0c6a0134343843b087a216c3968967009a25cc4428663220a07ac36a857909e21c942af93f10cb907ae00c81ea92e743bc4b9857909e6128c4d187b115ae2b947da8a5893472b545718fb514ad25ce00c8017002a025c010934312e5259e5838b11161a33e453b85790f023cdc278472d860a1cfc2888bff0e5a1ebc3e8928f03d61b5428a89a283d7026400b80971ffe00840f589a48e5b1cfc3ac933513d24a7238fc63511461a3444d83fb214215fc3964687809618d435e804d24ba1a1c04480852072433438d871116b23e3481e468780961af43438ddd04561c7c7cc86d519ce259a6eec6bd1bba39fc67386d5002939fe35e8ddd10b618d4741810b0bce48ac9f8864d0ca615e43924ddd8dae3772343c04b0d7a1cfc46f9055200635f418285ad1cfe500c75a8687028a3a149dc50a3957a2a4c8298a4aa11f2a1c9a28b009e9b28b424b4b33966612b4041471f8d7a18d436b814919ce04340d281bd1e9a21dc38f872127c24cdc25b944b09d1400e82a8f990daa400a82ac6d71c6940f6628904b061609a41dd83c30d0e051424b8758a073022439f826d20720afc81e904b12ff0c344bf503da07a374a825d24b1e3540e6136873f16920c3481c503d86161a1c908503984da1cfc64187ad1e36124c04046bd8d1a1af2801c51513461a3c7b8928e92cf314481e8967200612b425b87552072020a801c75b1e3627a480149678eae1d6425689e912ce0eea81ed03d0eb61d5c5169398a07b12b425b896701061a1c3ac9039a69e1f92343c9e90d0e4e62804c2e916a9044e45682df251e1ca432c846f0225400e18583ba94632b4c55d8a3114fd3fee426884904da2d227fcc35b00fa0f0a7f6c14916b24cdc9f0865b07aa213c3d34fd7909642b432d4f9b8f8a1cfc8344f99812e467484c8f831ae640627c6c85b19ce3a0c085922a9ee31cfc1338e850f553d3e451844e8d7b228c35e889a9e47394c3ab853900cd3c76a1d8a969e1f0ba489349a39e4e2d6439f933513461972780c8df0e7e1a3c9478e8504ce4a84953864f26f53bbe0ff93889dd74a3c18a4eb5860a0f0c134810b0bcd39fe2d592371cfd3a0e62e83051afa1d049ca91c29cff01049724e538eb60a6c3ab4e178292385c99b4e4f861a305a71ac9930292339c99f807e9327021404389929c2f1c9429993e09bbb05240428305087a))) (q (q (ReplayFast.packedGroup 6 0x1c2c3888876890b0adc15d87748227011c42b801100bb15a42b287728023011c39e8011008e215c02e8485115a1ffc2be830f107a20d414b928f0e52197408993f0890b004424286b391623fcc02344859326007c00d8047002201743598089010e368442b8441044207742228de9090a3d343ac4993808e017491b808910ae11046be82248d67356c28a880328fa48dc947865880bb0044023805d075722b47f940e984ce1f2c3d3405d8022011c02e807b91623fca02ec05d061601ec023885701d20eac9a88085029220341e081e30ee90eae18581dd03be1dd422e83ba81d3011c42b805d00f627440088635003e006c6d08047090a3d343ac875703f64e64270928f02e61c9202ec07b008e215c51889d100ba133c022407b808e004403d80e90d66011c42b8da1075613740ca92fd0c6a28543ac87570c96077439284e10ef11ace42b8da1075613740ca8b750ee61dd432581dd18ce18d4208c4e10e490eae71a89ae81d336ec03dc0111b42011c42b8a311dd601ec26e87d113e901ee02388571462264c9aa807e8023011c39e801080bb052c0748b588023011c02e885700f631ec0088087140100461d5804710ae017403d8905002213740a48411137207ac0fe86b302f249b2208c07b00224efc02e89050616011c42b84dd086a05241d58cb70782077c0f184110ee906ee0dd8ada88231d644138410996f38fc6c78b3380c638f21d5c07b00ba011c3fc826f0f8a1e9a0ddcaff0c1a2ba203dc04700ba215c518807b0ffe0c3c3b9866109b2515203dc05d120a0044023885709ba10d421e814907561984186807f0932454202ecd1100f600445998cb719ce10c472780470b4a1624044808710ae11040ee8e4309a602342ae90ab094647ac8f492cf1b4a06ec02e86bf1f09356e28a8d5a9c9f2ccc6ddc30b23f2011a6adc80316e932de599830b008e215c42a8ce7182a193465b4ce780222ccc023885700f60224043844504421102672c5630abe339265bc30b0d2e28148508c5184c60f02599c01100f6011c42b923704a621549e0808280f7344403d40e9a8e6356a03dc01101d201ec023885709ba10d445d8877166611744e8877509c62dc60ee8c669667011c42b84dd029210d49df830b04de0f04599921d0b361eaa599c8bb008e143c85b841190ae0e4443c43ab808e27b420840e98022011c42b80e9086a1372074c07b0022011c42b84dd075627440748a318b5616b461940e98292011c4f680e90cc2126499843ab8292264c03f85ad07551376227807916e21dd21d5c04713da215c32d86611c7e14dc28b86b3186605e4186831592d2417203dc0470e7a0044023807b061647e418a845d10ae1dd403c814907551176160880c8757011c008807b061647e418a81e30782428434b81ea862b0c2c1d5826504de22741e08145126d01ee42b807b04a716b49aa407b90ae30cc2d58855062a0ed434c866108ba3142008c04710ae00444828ce709ba16945998c4b16c601ec12944dd8022011c42b873d189a1372500c7ff011925be8ff85e915d113764828ce7008e215c26e88af00f60c2c63d801702920ef4603887908ca452203dc90519ce011c42b807b186616ac18a8d9d196e133c22744dd920a339c023885704a60c2c63d871f002e1fe40a48f4b077a0f0c0f184dd00c605ec6c744dd8826443c08681c90349094e4828ce7008e215c03d8c330b560c5412984992726198440081450eea1acc15885450a7a20e218ac6590cb605242278499008901ee6738e3513ea1fe45df807b140205149188bc284a724146ce804710ae1de43b98043100232f42d58273029227b471f83be8023011c129860719ce344400885a5062a021c26e939f271d0c560238253002234442d2860719ce215c62e8a312376196c18a89d08023011c129860719ce34440088dbb12dd385e26990aa9b7702246ce88570882385c6dd87590eae07742a08273275d385e42b880319063b9c26c8a009a231cf4023496f802225bc688830b008e215c38f880d05760f0c32691f89a2325bc02382530c0e339c42b93491443215c508c4cf13a127b617f8b7292df00440238253062b181c42b89f50f9e3a14a1781450642214c3ce86608023094c023885716b225bc0088a1114424d245108b59008e215c22092c11bd21d6c25b917c8023011c18a85ab10ae2d644f6934904a6305442989d10e3e004425e880d05760eec1e28ca323d6344470b8ddb15b5385e6ed8d2e9b4b4da4a444d2fa3fe4ba45744d119a5e2b524f6c31504a630545ac80471c6a26bc2d5804710ae27b218acb59008e215c32c83151a224cc48fc93489a5f2be46498ae29a23215c628c49913a10c561298b59008e215c793831507da374c619c043008a1de260ac8a501352d8e18591f896671d1c3a48da49463215c42a8d7d061646ec92a4a218112021c2d593a90cb128465ac88031e4e320c04149f599ce38d47d48019002e27b6022897293a31de43b982bf101926be6418805002d25ce8db8a2092df011c3a287490e8e213c5ac86592492011469790aa92cf133c8a848df95ae1fac56a471f8eea087c0f1935722d500468098985002220321d4c6972142281434c893704ce0ea222ec9371aa9113e3bc8cbd0ee5094e02388570e7a094c2d2910918ba21541868da523764542129c0470e7a) (ReplayFast.packedGroup 6 0x451e0f7831ca27722bc43b4a398cd628e289acd4515ea2bfc3328ada92231b64488512f9132225c1fc8bd4a2531cdc3df512785da1efc891c739108d44261e28f72a20b0c3c28d50ff899e12b427650ed80ce2f6c6dc50df90a2214c2504c4395b62ba457a8665188512a625480190996437a71ece3d156d2d165878b05168a2c2a870c58d0b162b7286fc57709d943565788afb132a2b92857c0a502c62cf2856c38f1d25429e319915ca147228c44c88970d423a3a658c85719610a6e17f832d2172038414d8066a11f215c476508d83ca2134429885108821dd44028799175a005a842d4812345387e39e8e1e830b080c3bb4183830a060c19d507f95c2420c569505585a6057c7f54e4d94ce420c534436b86d63cfa3e5c7cb1c9a20da825c1ff0eb140f600c923ea073093c51950258f6e1ee446e500996562b82801ca65070a292a7fec447094d3fb63dd908c9fd706e422b4fd783fa1d6203bc2d3041201dc22b4fb38e7a473a7d3c8490eb13e6694390ec9f1b4c445544f85829230727a7c7db10713d3639e87729e935174526861914a53b367a48af69b6f1454424884b28fa1eb46db801b04e1109616793db215d08561788dd5088e331476688c1042a109407c83409e6f078c1124f1d841a092a780c13707453bbe0fe8a309dd70a34139402f807a00e401789e69d9b239446080f91f65048e0918a4c9d6b2aa430c8aae9b6350246d888c50792114274bc3c911893a0e39e844e9cc32aa4a808ada9c9f0b4c53b4e3d995e2a8a6c6cd8d155d38d65688ce915bd20c641882af0f4d36866d086609bfb25dc61c4ca7955e29246538aa69bf70e4c2394dbb8b3645926dbc0870a2a37f26d2c73d1ca536862af84991839363e0fe90a6824706d41b481228a4f14b429386fa9ab7133c2504d2f8e8e1d240404d118e7e394a680c2af107133c63a181fb0eb1339e5ed8067113a0a643ac4b1d963a21aa670c7470e9201fa66acb1114ee33d45654cb785fe49b41f9828d078131ee24c8e6098eb3e9c64b4a2186e6290a508c73f227d280654d9503155d003e0078f5693eb0c0c5b949c990ae3b324d7c8a310ed25fe5748cc314b925e64518cf092df2a9c55a8a631566472455c4941861e1264227490595562aa49028a911a02292244ad0a3157520f640287ac80870114021808118661ddc3a2880c8e1f2ad46048aa084a71d243a3919312f2010c4e68081139227045c38ec7203106ee023873d0022044c0dd82530e1e214c70989b922f91c3e0088253008e06ec0d18149010a215c6be870f0ff24cfc842470f808e094c04280110292068c6be870f10ae44bc389471f9a5e2b6a389c08500fe0c3420d470f90ae007c11284cf0ef10ea663d801684a7044c02381bb115e215c008805d089e094c26a86e684a70174129801713e9094e40082dd18d637ec389943883770044129814903460ea499f93b10022094c36f8113034605241d4933f0c0e1b5c0d0870f00fe0c340628e13285e031c1e2850f175a198c4448adb15d206ec674470f8752145c0088253008e044c0d18bad0292021442b84cf0ef212842a0917d27a6437a1d4c01104a6068c02383a9010a021c406885706161c7a2fac28b04e50ea60088253008e02140d1814908364cc40438a2084a7004402382530bea16ac2d685a5075231d46ad86e68beb011c00882530752215c02e844f0bea1b9a1d4c04710ae1b5426e844f135e1b5450089f484a70044023885700ba496426e848504a6214c99c4253808e2d8c02388570022017426e9259090a25fc4c9844f0226011465b84991162094c23c870f10ed094e0238857022645f4345865f075e2152089c011008e215c089890500ba094c00f830b18f6005c36b86df0292068c70983c3267e0f140ef81e30ef212f41d485890e16221c3eac7af1eb91c2e0dd896e8753011c4f68e3f16663352129c04710ae0044089805d120a28c44f682530ff23b2c0748c65028a0ea43ea84cf1865194e54b8f1d0bd10ea626e8a0122d5094e0238857022628c44f689050022094c04286d702921f5461983a909322eb46ce8e3f04e6418a1d4c0470022044c1298085112a215c112877884a7215c02e84dd04a630cc00a848512fd094e42b805d003a006465b8801132622b4385883c8227004402388570226094c18591f90ca6344404281a3267e203438f4253808e215c4a0825300220ea42d585a526923d3c63a43a9808e215c4a08253022600446708149034601fc50883a917ed28464a0811319c2011c42b8253142201fa670c0470022215c129885510ae30cc65b844f11461a3424c8ce11b6e197a4a0c1130022011c42b894110a6194c6738d11010a068c1e1933f03c620343ba4d1190ae005c13484dd0785339e4a0804710ae28c24a0c04716c625022fac5f509b64a8a65bc6e72376113a4a0c941022600440238857196e339c373844f09ba505c8dd4ce7996e250402389ed0022215c0a481a30faa30cc28b8bad1c7e0ef41828047099e454402347d58342068c3ea4cb79282044c008804710ae274465b80851cde121426e897f237532de02381130022215c92c81490346133c998841b88360f0a4a0c04713da044c00888570dae113c26e89f5090a25fc4a080449403201413687ad12fe145c02249f58dae4db400a8c3293270ad415887748e17)) (q (ReplayFast.packedGroup 6 0x161476984ef101213e425c8047139a1b94306860123392026305801700320054022803f00b61ddc404897510ae21dc41688570032005400b80429013005402d801709f20064022860b1012467401f860f09de12e44e64809901221743bc4f77a07a13bc27884b90b0a273430c8ed29cfb006400b801510d639f404b838112c939f64338019002e005473e80990f06259273ec019002e00544b28019002e0054772836f2032271c42f91aa9ac318bc34e8b1899630184133915496531f4486545958b2a3dda4d1c9a3174606eca57804715fe35840818b2897472bfc89a8cb093472bfc6b0859d13462ca47d08e7d1746175a594c8bb1f1d268e5528acb083e268c57f8b291ac145ae2598e569653189c2ce8b28a29f17642a08d90965344fc3a0874309722ca44e04e7d95fe358452e8663159601346a18d2d0d6a15b473e51299ac22bfa5d1c8571746037c8944ba390ae453c1d58b9715fe2e8c6b0514f90ae44a61c89127915e2e6a6b0c6eb15d2297430a8d60a21705ec358453b8a76150439445fd90ba17f40d0844e81a303442de5103a12a11ca5dec4d51a5a30b42ae89d08edb0cfc5de876ca1c3215c39e8ee72187453c3bc50618eaa39fa814c54106624a1c2e986aaa0430bc4814902120c2184453388f515a5418652a88f5148540a653488f515c140861788cf71dfa3f7647a8a549e9b21349dd4ef1a19a021c74e81c38e461cac0ba81c29c57216442b86350b0a22b47158dd101120e3c02691a71d97159c2784e9f90b62f9a74bc3710bad39e62cd817b0e961d742a0849326fa019a730c5a10966176c2cd875c862716347b988850b760a1c0b1852f11b2233c02a88f3127e25b473c80d70626398489488469cf300242534e618b7614bc7609127118139763188f529be301843574dc187963a5a6dcc6b915e935866b08a5c940328045604d61959635845524ce18e923384697808322d5363656f8ae90cd22b726bdd369154935868ff8a189977185450c482d905a13c250ccdf114311c0e5eb90fb110a1bf4381878b08ae14ac14186b90d861b1446c89eb220629aa658ca5d15962b6c57a899d836a186c4ce4ca599ee2a6a635ccf7152a06d467b910b153130ce54990c3154930261e083bb0336337a5f1c4150776194a5abca95159a33044d68ace924f31ac8708acc8ca739e496445c598124a1419f43f59cba2b72089ca99083e2afa081c857020607f47ae81131e9a209c43b863510ae044c7a68103216a0e2c39e801f03fa3d744138d0f10ee182c3eb87c50fb244144b087af06ba0c04943875b172e1714329812387ea031c072892702461ad432e8e9e824722546188a9502462b321fac33124da0f147308c3107e9194e2e8833124da0f143294113897a2d5c456811296af1cf408181fd0eb6215c27188768227040c0fe8f5d0fb21f5c3d790b507160d7439e89610602215c5cb882711da080c820811301c20cc493683c51b1a194e44383f482271cf43ad84a30226329454d4113a3d62d5c089926d226a3a8406385c30ca62254091870a96af47ac8148e7918122a4c5529021148d040e39e8103003a2d5c8098c330206209c5f14b578206215c5ab4c6ba1c23702619c10310ae53f45abc4cf16ad1c2e5278adf1a4e2af20e3cacb0cde2aea081c73d10ae071ca7e887716ae18cc31a84e31de2215c39e8c33038e53f45ab84bd10f20d7443b860b02062d9c5cb89b900ce036c27184d309ca0444633832318d6005409d870b196203ac0cf81931af605f43318ecb1ac240a4557470b8b1216b48e291350e1531ae4c98c6a96af1cf48308f4c838f1cf45b38db9115a228439e88571866395418188550b5a44d40818ea1017216245cb81c71e9a1de42e28b95100208941c58cbb23d60cb41e286fd07ea4364445cabb036a29321faca5d14ee2b2ca0c8ab8838f22b4450873d10ae30cc72a830310aa16b43548103018602e42c48b97097a222c7ee8771038e05f41fa91350e7a215c8f5808d04461c2e73090d90e15222e25e88ad11421cf442b8c331caa0c0c42a85ad226a040c75080c30172162404291eb16ae08945f3838b09c60cb477083c50f5e17a44458ae8a0532aac6498aa896af22b442b91eb114244d43548ea10e7a1dd44138f5d0eae138c5ab8fa1064640a40be4db992ee36e40334fdd8eea11044008014972b215c7a687ff1d05040e39e88571866312c5ca810309aa113a768c33f1fba4c0a765ca93154a2f845484103810a040c8204b958e7a215c5ca4cb1860604ec92748fb8b862aec5678a4d036a2672081c10310ae1dc411288fb1da12f8e39e8dce91f7068c5f145c590ae3d343ff873d0ef232f47658adf16ae23ec54d838b29fa088465888270eae4b2c25684a315fe0bf41c5860b15be0eb40808be30b8a2b446798663243a35122e2c5c50ba249ea47dc8570e7a29b45cb8ac10ef2080c20f836711f52d5e42b8877115a2f9c54d887d14a62b7c07a838f1582107c1ae882716ae0cfc42282030e7a1d5c3bc84bd0bda12e48f54ca594a62b7c07a8ac1083e215c8f58ca49a4b3d2c69283bca3470c5c1ee83d3154d46864b48444a3272a145608a9b2313107c1214c51861631424cac0f50c2a26528bfc631135d45960ff8066a2a31764279884f0b3a168c41690131d7d452625c86331d8a177442780c70eb6) (ReplayFast.packedGroup 6 0x330c52a4c2991122c4a5d8caf115ca296457d8b110c2a1adc6144b8b85160b8a5c3c62f16312e0e56389cd939a34f45324b1b83ba08924e6cb1b152526668b48998938f00e401d911713ad27068978bdb0d460fec44d4975952630cc3298450928b0e3c458887e927b398c25c90a717360134279871b1d8a17744278bb091f71cfc3e68753912e1d5c3a8c541186916be31589ae898f150c2ea449d8112111214dc49d0ec216bc14d801b012e228445288a305fe0fdc263804d0ea623ec4b48d470ea21f3439f8945182e35f4437893c928b006c11380b9017e0cb45c38875127b11143ab808718e923ee2d784c7012e228c1fb82ff009a0a6c0a080b517b60cb449a88750d5614f42a084f28ea70fdc17f804d098e16bc14d801b012e228c42c85a910aa305c3a88141016a2f6c196903f126a21d43a986ab0a7a13ca3a8c2ff07ee0f048e280610ea112762d7829b012e229445182ff093a21642d48855098e1cf45618a5515a62bdc57681b522191d4603282910d5624d224ec49d0ea11f4e1c5832c8ea3025c45285af15ba228c56f8ea1098e47ac56686650e15127604b88a30b5e3a8414d88a505fe0fdc263849d15861cf44fa80b9065a0e2c44a44c78536025c17f83f70b46037c65f832d03fe21d460f85d6893b0fdc17f809711460a6c2d78ea1013e006c4508399093a0cac19681ff01ca02e46a391c5082a305c42d84c6893b025c451829b0b5e3a8404f801d003622841cc838b10e2127426390e1082a3ecc0618bf48b5f0a6c00e801b012e22940dd859f12ea2d6487293e70fa63d52263c92723d616bc49384c714a22b3c8458a98898f17a449e8edd0cca394436086410c7e153409a84871202251426345af994a294a24eca5515c22b4c54e908b15ed0a6e04b82ff07ee0a6c19688750ea10a6e24e89350fc61f341fb82ff053606ec3d780971142229445180c701ca0f044b48d47238a093c00f87431d7607f40f1838b10e21d6c2228b690946067c2d78b8310124acc5198ddd145d202652a8aed15a62bdc30d866511f51d461fb82ff009a127449a8097065a40fc43881fd0eaa1d444048855093613ba14dc49d126a025c1fb8bdb0fc2038414d903f10ea258e3aa85dc923f18cc7ab449d812e228445288a305fe0fdc4478975123e270460f86a70d4a0a34131804d06560cc48148809071621d443885cb12c62154043849d20f127067cc81df051a20244e08179065a1d0443890eb0ead270640480670a8254124bac6930375258e17f814f12d211146a348098106020403f801489f3189c26a8d4301333a7464b409785fe0fdc44c889b173a2f6c3f1816f250e07f48e24045880e2262021c5270b7500fe21890b106b500d64308b8a80431f3439f8eac803300547fb88091cf90056021809709f200fc80c8c9f2132107c00b8015003200d401080451ffe0d9c87080990fda0eb63c0805b841a332201fc03f1da60eb44518cf90086025c00b8015003200d401084f900b63ffc08a82d306e6258c64389c72162216c1ad841513050eb64ba919d0086025c01f8ed3002e005400c803509f2016c7ff8cbb138e0eb47c189c710b60dcc01082d31eb2258c858835b082a260c22889c1078a226c73486631a0e273265dcf830086025c20f8975222a4672021c043007e3b4c4588975233a21fc7c1835d071a0e3c7ff9099203203d443b88572a1e0262021c03f0c6a3b4a01fc9750dd6005400b8019006a010c8ce86bf101232ec01f8f8319ee4262021c857008500fe4ba919d006a005c00c8015008a00fc2c589cd0c66325a65dc4f900b62e1c80c86eb006a005c00c8015008a00fc64b8f830c6627340238f3d1d7925d6316897498c719bc86c4975802e005400c8859008a13e43008c630b4a25d437240358032005c00a803519763eda01ac019002e005401a803f008a18cc7bb4035806a42648ce801700320054022803f17123b4c4e6908b1f053ede00b8019002a011401f8b8909f2016c5c1862d008e1b943004cbb90b240f24b9c6bf1975094e8539126806b2fa400b8019002a011401f8b891f06025c76981b5002a005c00c885b04a640f48ce84f900b62e1c80c837510123edc35f8973138200d41ad84431bc2427281ec627207925ce19a89729f6f3b4c04b8f83036a13e402d8b8720320dd442d83350032005c00a88a119f225ce001896321620d6c20a91b884a7025c27c805b170e406400c8017002a273412988a1115a33e47638ed284a7094c687919c84a7005c00c8015139a3e0c27c805b170e406442d8045007e3edc4b98b8910a23b4c129835b0886323c331909c9f6f005c00c8015139a3edc2c5801700320054022803f171232347694fb7808e3af400b8019002a2734022803f0cca3b4c5c4c6351f6d0eb600c8017002a216c1d683051711232e1af88caa07b167463148099012182c00b8019002a011401f8f77897213ba731d0a717f5202600b8019002a2734404919d0c223e0a404c0190c16005400b880910b2318c2d293810dca00643058015002e202442c9381008a25d601f896590ee1c44278482d8afe398a404cff7105a2024434482d802e006400a8965070a3e0a404c60b002e006400a8045007e202404c882d1fee1dfc7bb482d9012026400b8019002a20b4010878112c920b6305801700320054022803f09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c0fb8f071b96292467d8aa6832f2034273891f008e31ec649801f19c234bc70891eb03761b9c7378bad032e04fc9b790130b1205f48478f8d018e4b046768c669c23139c48f804702da224432e87591cde07749b7908e9a5f139c48f8047101a324c63d88571d52226c43c816d07221974737901299c3011c656c8a31fe5324e63d885700fe28c432f8bad0cb205b4227805d1c22136c45186e698f71d1c3a4807e98e7182c6568c9292832b8c52b908b153d2036273891f008e215c40680630a1601fc3a485351e4520364068c7b19c24412406c563101a52540428d2f1281102e0bb82990652102a48fd171123e486c63951718c661a4c2cf85d523ae051425d8bdb22e14e2e1e0896904e5427e7468c1f0fc6427a9c4c8470e6252445594faf857a08aa02dc76114fa297c7d7841f00b54e0620f8450a6ff3514644537d822a2ac29bcc3dd14fd37be3de8dee94434de45258a2114894de69bc837906ea29929bcca7d06fe297a9b2ca45022a29229adcabb158232345254a8995122be29abc13d07852a265448ad49317262c56a5143a102450c53e4a8994ae2bbc79e8a88a6ab29545768af71faa2a1a9a8caad1552292479e8a7aa3770bf418191bb0d814d3e5658abb29e22b02732c3551cca0d4a9a4caed0b1a2b4a9a2ca6b0b1a299a9a1c6651a654bce9798a9ea673021c0428810a66f2afc20c8aaca66b031403f4cef80de197c32d85610a361d1c6774dcb9526372c548418595c6295c8298ad4820312f40c2404182020102450d1db14a91d4e57086c915d9139e45087d709ce1d4c4248879112e22640bd829508c6019c29e8bd88ea71f5c45087528ea31d4444b44e78fae228441f84e718fe30d2273c7d7114220fc4248877112e2264a66817b00ce139c14c875e939318b426a89c90ad217f294bc8890c820f1409583bea3e7217c8b18353044209ca235c83908d620d286bc7430ead430e259875c9ca315142cd91f28d0f3f9c52f42e3860a1a1c1714db18cc63422469c74521ad1b0686187728adf0c0494b420986ce105c1698e510d8215bc2b88db111a62cbc024820904894cc61b68b54a64f1e0453a53238c5a135498ec04d22b14c5e28b807ea61b1afc54051598132325c2ff8601010e4562981c62d1a5a1354820855d192d3ece26d8fb2a5ff12c403352f7921a0c3c59252f19ad61b8a810ce5f20414b1e45190a3258e10245ed4033871e00ca974cd27158d4b9614982e0a5b716a488052d386024b2e181807ea593229c5ea8bd9113e160c7475029a0522272963c89911361f8c5ea52b981b601fa952c7e3209506ae6b58c5c81930de4093812503560322951c6b90e014a864588bcca53f21642d4936aa53b43fc26785870aba3b9a94bc2ff0606452c249807e9ec31cfc7b0472d88ee11f415982e280432db42a0802083d31cb44b481e9061b0c3403f4a118c66284294acb250ac61e9a944c01f00364b043ac47fd8ff61ff400c50138036338c8098567101949fe2d48e1ea4fb06540c9835aa4f721e4935c87d24cf18d445d525994b22a84572925581ea18444d6449d810e1272928c85710f1493e54190e914fd492e17f83c0a4931aa40be5247a26a2222922c84f24831e9c2b187aa9c6f200c71b523f8f4e1eb429c85188b5316a42d3807ea47b343c8f54a01866a03d44d68aeb0b3e06ec500523b90a6117c1c78467206a0ef26cac43b1b29110e0438089088548ae6948a44a43b0f041dd819b0889486655e8a932062292a906c0d30b85482e6b591f8a3ef2b4435c8acea3eb1a5402351f3877a4f2c0b78066a3d318c460585d71f7a478e06e807ea3bf45f41de51db808e2b4c6838663182a40428e4c3f1077534561748d14a3871a246424b599e4e2d6403f51b9871642d46c4885b05fa42fc74f862d0215362642d82fd071642fc042819f044e443a059d0b505fa491c7cd90bf01664b5c6c4939520bb12cc3ad4f9b8e7a319c3ac8543216531968c7847a838b4a340e24bc38b562f0a1eac26f2881032e39f80cb0f8a3e6c07487a50f4e006463283d50b5a2d649fd817920b93c163998f04a36f4e3458942c38032087c7c58805058546b63a4821f1d161dd28d5c74709b6469e95586d90bfb478c2fe92aa98174534605519d83261c928cbcdbb0c163ffc8e350eb8eb21d5c0ff84bb00cd432e070903d8d3e175a7ffc5a30b4201fc0fe900c9b77182c9768fff1e9240f442785a70b5201fc6dd81fd20821d6402687e70f5e13c42b68829213a20743c28a430c3a299a858c7eb14ad427652c861d15ad36ee2d28af315b216a42d3807f10a6213c0fe8ebb19c61d641ca87af1b7643a458950998ada208a6ddc4011156063444c91971b762f5281ed2ed10ba3ffc30586052556068481e4f499e924ae283cc88714b940f639e844f80ba113a80cca51135a293a7ffc4d525d93a1e3a28539225a3a1a7fbc43507753ede401880500313e668a282b91f0710d400c4f778eea11044064f578b5a3b4e2d5807e9d7b2a643328a9a810722945e640818fd62c3a03fc07f0106020400c4ead94b62bcc5518ae71aa71b246a94e878f321dca73ec7f90e8a1f2441c8e698a661e926eec13f0cbd33e607085da999302141388cbfa2fa10d423c4cbb95b219bc5794ca590021ffc00c4c9f8b0a1ca263ace870c1130ce5588ac3153a) (q (ReplayFast.packedGroup 6 0x1dec0b6816921fa22dc062826b109a0a9c0fe81970ada43ca153c1ed24ae3ebc8c78dfa84d71694369865b069a30920cbd2252626065c5318ab10fda461a0cbc11514f2297c9498a86818b1cfc1838c90802f1f1406e80110e7e03147c0826b0a2a1e743cc82a7002e16940cb4017802e087c476884d10be07b40fe8314854f09ac3cc80c50fa24a3c742873f037a1b5c153884b11da0774633877308831384271872484d703143e8928f00221cfc13584410f5a202c25f80870daa36dc8e544bf802e4c2c4764441818a200c97e801684d709ac41e40c59f020312208c59f0a2e12cc4cc40c5818a0d96201807e86930d9458940c58fa23a1406e87c500221cfc0a1928f0b5a196c36b86d30692213442f831501b6043c0624365951a449455b43498b5a2ffc42a8303062b489494191811d46420a06ec7d1251e004474287cd0e7e037400d85ad0286196c8f4804710ae27d442a8ff3016e22c438a840d02f903763e8928f0e7e037403f85ab1e4e145c9b691e9008e215c242883c81bb004474287cf062a037418081fd21660e3c1c583590692011c0708e5c869307f4180873f10ae2dcc8d68dc906ca043467d81bd03490c563e8928f00223a143e7873f0ef604fc72e804710ae423442a86570692200c8c5844081bb1f449478e850e7e0374425859f008e0d9432e85150f321dd477383150c6a077400b8c67037a10421b2c6d70daa19441a4c0151f1620f206ec7d1251e197c97d82a70f32006418a804701ba397218ac21f211d03763e8928f1d8a039a009c85b209100463e88e85028a004c00881bb0b3e45a425f8e5d23d2037474d83d48023004418a86d70daa3a140a287d1251e00641a48517061a1f3c0f4917d078a365400987cd0f8a17dc5888a8f154a2b2c58f8e4f27010d265e192310cbd0c563d78315097e0d2457e8c3115b10d2625f83150f9a1f1400980111d0a1f3c3d7873f1a5e221c0a287af078a0f543248349110a30c41b28d7a869305143d7834916de23a2324c145078a0f546c581a30c9223a437380190b4a2fdc0f4464983460f14324896900322f7c59346498c920c341d98b270f5a0b049b84d8b878a0efc1de826d061a4dc45934d2f8f5e2b5c53f888707ba2aeca188f2d0f0a299a5e1d33f235e2dd22fbc7af0a2e1e741868dd9078112fe0088e85028a1f4425f431580261f340088e85028a1f443e78aff16260c5456d84bf8b3e45a432f8fdf0a2e1e7418683c30782478460b81a3175617dc3734315951e051418a84bf154a4f4c1a48acb17be0ddc8418ae8897f186471c4349828a0c146ca80191c2610f40bd83c30f3a37748728ed2862b0f548be8acb06ee3cfa008ce85028a1f3c3e687af062a4cfc1ea83c522fa05ec32d865d0b4a14549df83491d0a051418a933f07aa05ec32e8515277e1e6432d884b0f9a1f143e893c700221f3c8be88b702e6004c3d7873f25de1c9c272860b0ee649d49ce886b27a22a321a4c88722510c56742814517860c343e887cd16b234bc03f859b02f216b418a40139d0a05143e887cf216e0d241ea879d002619845e185ad00fd004e3e883490f363a140a287cf216e0f5417f89691c26006491b8bdf002623a42b28c1727fe530c9438b1b071e1ddc43143498e7e12fca1040138e7e0bfc91b8013182e1f3c74290b7281a388c0bc946b06921272697cb59246e1454330816f0296019c282807e861b0c2c1864d2d913a1d7c1e2914699f70064401808c922318a44884cef94e60e1452c409b85ce026c5458b0f19de2bec52c901d14e533be62c88ab0319281630c85bc852f1ae4320409b85ce0bac1748ab515420fc4218897d239204ac04d88ab15f60a5c502828b1b8e11ca502c663140a307c5788ad7145f1ae4487429785ce0bac55a82e9154210c48e483f1113a1f3414887af049e0ba455082e723e64acc517409b88620fc404d829711310636200818d113205e45ed42978a8a11dc23a8175052e019a676c6eb23f51bb618c85bf0dda21ea670c84910a20d5c0f390be992712b403f4c7b88ee0acc84a400f9ea6031c4658b111146003a62fc5a100fd2cf6320863f02ae120c59e4c4198820fe44858c1f112d310644d86a71c1d2db642b84d518810d3e8d484390ef2113c1a78da69463068c26e49c98b3e45a42ea85d723ae12d43bd4979994a1dda48fd143148e29e41ba8a92901b2a044b98a848fc7272461641978da62cd20a6c851060246ea060c1970d2e1a3434c8a0509ce247c023885703761cf43f1875719e228c4026885501824c0c40640c194620304248814d13a10306518910500fe0304330480d9cde017400c936f13a21dd424891c1044907ae23e8475032a42420cbc80d114607ac0cb85ad123e011c42b81bb0e7a2ffc4fa88550182197c32d8cef1eaa5392406c1eb032e247c02388570e7a3aa443c8bff072107ae0cb85ad123e011c62f88a5113636bc0268b4d16da150c29f8bad1a5a385c7f986e6832f2d3c48f804718f6203442b81bb032e2f6c6c58ce7113a1d6442a8eef1b45065e48f804718f6203442b81bb1926007c0cb805d088225e432c865d0406079411092c10b4a05ac0b68653066207dc51085c51521065e273891f008e01340318ce10b0e34b448f880d008e324c670885718f606ec98081970cb207ac429813f003213748d6898503fa) (ReplayFast.packedGroup 6 0x33dc56f45ab95c22aac53489e5157912860fe81ec84d72b6ca7f8aa881b73954733807e80af3a143e7805705fe42dc135838b065a036c8dc426b84d61cfc02b87cf216e005c74287cd0f8a1ebc1b2929f094216ac3a9477b8e4a21d4394475382861b8e34f87ed0dc61e044d28cd5157e43a455d46e394ee299c8748a6a8d3f2c1c5699011110916b60b481bd234116ae070869f0c62258c93644a18e7e015c3e790b704d60d9494f80170f9a1ebc250884b0b56395462f45ab859e44a2250c05704d61f3c39f90b706ca4a7c3e69129002e1ebc50882ce86cb0bfc39f826f03fa374c916921c84d71cfc02b82ff0f9e42dc3e680170fa23a143e287af215a0e3c721928d1d760cb43aa836501b61dec458807f07820ef43ce879b1f3209ac42584cb094109ae75d936b093616a4370856b0ada3a8489a82cf15b62bfc5748a5d18ae1bfa02bc05704d616ac1c78bfa8b5709ac02b87cd0f8a0c0c45d8b9a889b320458143038c6224f2135c0570f9a005c3e287af089a09ac180830300fe11fc17380570f9a005c1c785ab137e280c5838adb15ea163443c887d1162182c89a8aff1b72211c320863f0df616f42dd87350146148475c45ab80ae1f3400b87af071e21e445882ce84d7015c3e680171d0a1f3c3e287af04d621e422683fd11620cb406d91b908fb0b3c55c8b0714ee297495b8aa505e24cc2226d27b04d70d741c7838b1bea2214097826b0cde2bc45358781089909ae9c1826a889b2bc4535905f157d04be8088ad280af1f3474287af109a216c02b86630b3605e4196838f110a37d202bc84d1096005c74287cf0f9a1f143d7805721661d5467c884d251a216c42c8927025e0ff41b288b11d4247ac1678403954a3c24574436598f611f2167d135110904be42d88590ca637d416786b50ea63a841b2856d080604bc3f68887103a20843c0844d14c9100e42d885902850d96394886f0e490b3e42d8859120a43c444a405790b6216442587cd002e3a143e287af06ba0e3c026887310e2194c02b90cb028637d4097856d1de104be09794b71561050e56b925915e104be3f69471103a43a4091c78114d5015e3e686530f5e44a474c8ecd186630c45089470802f1f447428011002e031402b8123009647d42cf93b701c204bc3aa85d7109a21cc197412380ae031439f88571aee048c1c790b506c9048e3e88011018a015c42b812f0e7e35dc49487cd0f8a005c74287cf0f5e22ec43c887729fa3d1c894835d080601fc18081fd0dc64a1c63384e31dce1e64442812326d24c945008a5280af031439f814305fa015c6c1885f0b5a16ac03f81fd044207b43cd88ec80af005c062873f02864ddc63787c500223a144cc80568287031400b8e850f5e22dc167814318de177c442860b0cc63d240708e9682871ebc3e28e85002e031445b8143059e2666435895f90ce33bc208c7850efe29ba167cafd18620b3c56c412f8e7e167c2088e55025d015e1678056828722dc062801700223a143e887cf0f5e24a46378143156e2bf46188ad908224edc070875524c2506a0a1c86b06ba031485a80c51d0a1ebc4438885078a198c1b281430606036c946817c916f1f3400b8aff16262a9445b8adb0c32257c43549298b4a24a24afc36f14ed24a639f89290a2e4f6426d937120ea20f2494c73f10ba372437192ca916f031474282cf89724eda062c0c5059e167c3e891691d89031639f80c5059e167c3e8801108221d9c3e28017244a07dc9898e911a7a298a3b3c85f17fe413403f4349a4a630c494142cf8f9a005c3d782cf151e2a146188a7e859f1f343e2801124a6005c3e680110f5e50aa062c7cd0f8a005c00887af059e03141a48aff160e297430f8b2286930d2425fca7b155e38845244349a24a2a1c7718b2285ab2bdc7108a54818b2c440628ab4859f0b3c3e680170022011c56c8b13156e2bf42528a8c859f1f3400887d10f5e45a41a482a78b3e3b1200bcf81002d04be371807e802f03743e282a7002e33bc58740c5a24a2a2a00bc2a7018a037400b87cd0dd6004474281530f5e1cfc16a8b1313fe26ec51d8ab715b22c1457387ed0b164c9c53a84bf059e207440f8233116e3fb444288dd0ed61d9c2dc84471e32231446384c30bc6210c597812f016122de2c58fab21b21a047f744bf8592207a16ac0c501ba005c3e680111d0a0b545698ae10c1e466490042d58c721dfc375922f0efe4c843d788850fda1dfc1678e310fda1dfc0a982d5188e402c774895a85ab2b349408b22854f031406e80170f8a12fc16a82a720122b9a16acad916562b4a153c7af0f8a1f3474281530022037400b80c5054e12fc375858b21062c4c4dd8a3b156e2c143f690f1116e3fb416788c51252254c16a857325da3eaa16ac81d10421e0416a48b7841629d225fcad7161e420c57242a781ba1f1415384bf161d03163e8928f1d0a169498c86d3018a196c28b8715828601fa25fd09d10d50a9e153801701ba2c1418acd3d14dd0a9e06e8011054e1ebc3e6801101ba12fc74283150fa24a3c8788b2b110e449456483c5151a0bf41c490b5065a2e6406d93172579192685a85f7a5720cb225fcb2b16250c561538b2b12be2a8a153cb2b156d09ae55492bf28dd065e3c28ee8818b037400b87d1251e004474287cf0f9a1f143d7873f0b4a4c64369879d0cb6))) (q (q (ReplayFast.packedGroup 6 0x26762738ab9054e058c2248103263d1d9e3a28766905f26745d88aa7105e29ec1538a00933b2ec4553816310ae139c55a8633135e26725d8cbb102c6215c5e8882f009a329e31984b909de13cc2698d9497a318c45e84bb182c6215c893482f860620ba20ec41d0352115a417cbb1071e2a9c026882f1522058c65381031569329e5248aaf02c6204c4b984f915552ec67908162905f460c0b145c5833e042a153c2a70b8a2aa44178bb10c623a7a5d8cbb102c6171455482a710ae45fa5d8c5c515520a9c41788db15724b9c53d85c515520a9c41788db154e29241ba8ab38cc64522417c2a715222acc45188b115722a9c5d8882f14f52ec62e28aa906060a9a559c1631fe60a9e5598ab50b8a2aa43318aaf09ce2ae433482a715592ace2e28aa902c62acc5538bb11572229477d4bb1955e17145548669155a167c2e28e9515512ace2e28aa9133b2abc52481b51026058c02684f91556185435f899d0ada1c024cec633173d25be3d78ede928b077410045c58cc616c42e286eb0cca4c2455686eb0bdb2d3c06084e7156a380463483c514f62a9c53182d306e6329a2e2c5b102c6215c557899d0c6a26bc74f8a49128a2ae4548886f0ca619bc556896f1556481494286110b8a17b439e8e26933b2abc0b1899d00f62a9a4cec16310ae18d44d78ab90cde2ab44b78aab149229ec7da8e77130125be26a85a50da64aaa417cc8714c5058e558882f1552011c55681630cde199455c8aaf114623ec31a8ab310ee1cc442d8859258e39b476b8aaa82c720bc0238aad155229244b78aa702c62674557416392de2a9c5248163156218d43f68bb11d3e2a443298369075a298a5d8c96f154e29244178aa914f6341c55588590b5e28066448ab892df058c409882f008e2aa44b786351af22f4c4a28fb917622ae24b7c82f008e2abc4b7838f26a125be4178aa914922abc30d804717762aac7508e0282c72ad44178047155a2aa42738ab90cde35dc2c68a4912de2abc30d8c8d02c629ea4b7c82f008e2ab455484e7157219bc456915720ae2aac6838e2b14f520be6c58fd914022ac46c5885b105e18c45c28ab51af61fb44518a630f0225ba417caa7155e362c3198d7b097229240268e9f09e613bc0da856d0ab236544178c39109e1d0c5c88ec5164e198c6ccc6b50dfd365625c93670b0e30e43af80652271362e5588a631b162ad43c08a012181362e5318a911562083431984b9009a04442778ab31b0f12f46074d7ba14e2e6a5d2c62717491d8e3a0807e867b210c3b1833c9acf1a4c96c4997a5a60cc20b1c5b10206011c55686eb09ce2ae42c68aaf0cd216ec4d88311132e285c444888502c614bc8b684491acd35de35c8aaf22ae1b245554d559b3207f40734d3184420102697c6c51a6133e618989b099ab3a148754ca98c4a44fa650c04102764cd21b3c0e710a901de1b38076967b009c59e4c939086403a648c6150e01320630d920c98f7009c8574c758d7e17ba62fc0df2575311e3bf9326986716a463a4bff8b6248f25fbc865043500fe19a803e90630ad44184713828e1c4a5efc5a925892f0e6c3830c89430c042504b558b4e46aa593c5a927d5168e6aa830c8b430c146ca4309a85a0302132c2651ead039e2d0830881bf0c1c073407f81be01fa0a0c14100fd04ee09d807e828f051c03f4105820a01fa0a5c14b00fd02de05b807e8187030c03f40b9817201fa184c5a300fd02d605a807e81cf0c2403f40bf817e01fa04fc09f00fd007600e80e6829f00740a7410d803a043200dc01b029d042600d81088217006c0854a11949a29447b98a5c88fb29ac3378a6688cf4c6c0e383cd155a19bc55441c7838e2afa1a4c1a70e490d165958e4910d10b8e3328344859f0c3460b416982e605a41ea408b9402015e04587cd00ae1f4474287cf0f8a1ebc1678b11160e29dca5892530f0233541c6843127a645f40b482e308e50b3e00b80570f5e493c04582cf002e1f343e287af0e7e04542338b370691119e2c4858d1afa2ab21a4c349071a43a455f434990b62eec68691eb226a4362167c08b10b6015c3e787c50f5e2b5c569928314ce1fb43c08cf515760e349e98bf3177601f2045ca010f5e005c02b87cd01160d2423382cf116218d45e98dd110ee0d74853924f08fa1b8e54c90e9152911f617486e308fa43a456646e394d62d54576447da1d23282233ca8f160e2a943718a768693015c04584151422119c50080170f9a1ebc1a4863508f9119e3e7873f22fa374c2338b2710a90d265088a01082a022c02b80170f9a1f141a4885908ce4afc95b8bb19cda4cb49b2918114f62ab45ccc66f1a0d119e4268e850f9e1cfc8be8dd3077a3c6c0a08c9286931f343e287af0e7e21f443b8467116207dc1a48dd3182e2c9e654830c9423280420a808b00ae005c74287cf0f9a1f143d7873f109628445e9862d177616a40fb887708ce374c1a4c349155d28464258eb110a635ac78d84ad00fe030c238863523be11f2238c87d10ee11c423388b12491280631984b9142216744fac04d1d7d1b8e1748f0281171f143e680571332022c00b87af0dc5022e5888a8b14b22a84563808b15ad26661c88e6292c74774570492995fe2b2c0da8a5c920b04f499f48b797622b1a439d0d3021921be72f8a4b14ca0db454945ab8b562a5a40eca9b14a6) (ReplayFast.packedGroup 6 0x42c44a08b0d0fde1fc44b7838b153e4d6453882d3212e11440d7841d168e366c33982ff15de3c2472e87470e9201fa4b7d2b310ae1fac5d88af917a223fc7d687eb12822c34959896f166d2ec695987eb128242c46a688df0c361bac99e951117622b8a6a6cd4d009a1bac65392b29a9b42c495988571a9a23fc1c7887d0c161bac3f589410c5a18cc57188df267a54426a6c6eb0fd625049598449117635347d694fd153e25cc7c78ae29a9b1fac4a086eb089222ec5868ec71af6237a4a0c7eb1a9a23fc4a092b310ae45fc16290b11e5a01343198e9f194d3cb69ac907714e125060608f2511be353447f87eb2162250445182c5291e44324a0d0b101823c9446f87eb2566215c43c8f2d128232b457c494195c619944a08c8f07163eb2796cf8f256535360608f250fd64acc42b88a5180e21dc3058d4d11be3cb463b8ae29e5b163436492f29a9b229460392b310ae21dc30580c11e4a45fc6a68ea115c6164c9794f2595e21fac5774f0394b22bc457d8ae5132a2a82730cabf0cd22b2a6f5c76907162a2a32ac85b060a14442cf885b1afa41345ac814b0b42197c7ef801924c619522d3c62b0b4e21649c386050db6528a6c9c16311124c6c1e292b125152eae3ab83ff1d092d6e3fc87a6962f4ae499a46e78dce25a432d865f0ac20062373c14916b5003e563800f0376167c56383dd14b21b9c6be8aa122c22dea373cafb158e29644288bab162e1b9a5d5d051062240d40dd859f18191b9e0dd859f20a232147ef865f1b22176ca2b86e72472361258bc3dd0622220481a8d25082a3902007c1bb0b3e0c4431894ab0d12397400790351542475c39f8d7c91f340d46924769822a058a199c849066623e456443338e7a2b0c4278a930ed229f458b82e906661dfc56384b90bb2395c06389771e490cce54987690e7a2b0c42788490e5e12e42ec8e571b260cca3b4c7631e050cce525891f066637ac55e433397be12f43b4432f865e07fc5d585d9065a12cc969432f865e398419940bd81b2001c05e4f27897218cc27984ef0ab23652784c1bb10ae167c42a4e7381ea4f1213bcabd0d7e2b044d086b50d7e2b0413b8aa710ae2a4c686835d1ce6292a13bc2ff037639742cf86892956470c8fc827701693c1e2428f9110711f4e17e87d29e07213c2644e6190a239849694407983e101c78147638e861d8a781c6a7183e2f6c0ff8f030662214486192d29e07307c0ff86a717b6174c7814ef1a13e0bfc7788c1f0d26223c0ff902906623c0e3ae8f7d0ec53bc684f89350fae22f2777c6692749252e03287e112953b4e3a4885493ab27541864b1d901a2a3458e8a5e901b0e445228a7914fa20347694edb8376058a406c85710fa18b431a880c9da70e445228a79133229fc0238a83177649545404b1d9da62a1c5228a7d1a2e29fc58e86171dc60dc48e84ed38f0648a2765c20d181d016e5438a5f15161e0402d47db8eb61d7c3a1874112ee1f6c1f7814127153aa65788a591e7a2a2a727c3dd1bb60f7456a8f7315dd235e4408e4f191211f4754866f15e2235c5774ea995ae235c56a4bdfa226038c5ef4d69a5662c0423e81c7025e0b4c6b4866f2706326456a4d69a3362bba580cb011526298454e8a9f25321bc2580cb01268e107c90f935896034acc44287b1158a2c046b48a709d3705dc1df429185220efa02dca7d150e29e4840805a9d334ca40b14e978cea237274ac301241539de1bf8f149c9f2c1c7278b029cab19bc5f04e4f91022c040978d589c9329440698ace9c8718ac7dc4e399d962042718c5850c6a01347784cf98cde33e2713c25d09f61e52711c6d9217532d643086db1969384e2b388109c2303d4a874e0f8c6642222f2cc9d0bca1312701c6751c0d37ee0a593349bb31b6436d80189ba3329403c87769b971b7c36e80189b9320dc71988109b6f0e3c0fb4daf808e040c6d3c1bb1b1707dc0b149bd916632944de8ca500320b7441b4d7785e6448a667c66311112f3621b843900312ab617e93e8933b22cc1fe847708ea0704417c2df00cd1a7e2bd88348bef0fac17f9087071210c45f9835303320efc15b81e31dd62f220ccc5f70332006a2fbd30f0332053a2f6c857008e1a7a2d7c8491db50a9e3ed8c3884cb333c1a941638b5e2a444ce882f15520a9c0b1873d149235dc5e688a3155e17dc53d82651e6a2ab2132cd77179a228c0b1873d0b5e2a442f680c104ca1d9a5e6ca4902c63e3c5e68aaa9aef2ae42d78a9102c61cf44ce882f155235dc5578d390c5a52ea69cc8571a7235426bbcab90b5e2a4415386351d3e3ee498f4bcd8b5e2a444178aa9054e058ca7e8ff314f6323c5574767802e1d9c84287588bef4a9417e838b21da42d4026806308124a742fb45af82c6215c2d78d771b162f326bbc82f155229246bb8aab054e341c53d4d8b9aee4a1455585af105e2aa44588f93155d35de2d78335133a058c63bc8570c5a3e3c26a88b126392ec602693028b5f0a9c0b188570b5e2ae45d8873d09aa1f8c3bc85a9110a1ebc9444bb1905e2aa45248aab0c2248142d78ab9054e058c5b6c73d21b116be5538a4902c6215c2d78aab12e631dc55745af866a26740b188570b5e4c8a500c73d16d92676500899d154d28065008163115e3542500c82f0c5a48141538a490c6a2abc554816310ae26745538b972089)) (q (ReplayFast.packedGroup 6 0x648f594891946532c37d856d089a29fc1178acc889b01348e984a309e6385c63984f88613020c0b181f70413228c6bc8302831b020c1848da681070a6c0418c690181020e14d86f5031a1cbc42488510e7a1d043a18083258e082474f838b217e182c31680eb25ae249c7509019065a0f142f590d518da2af477c8a688413003c0b1804d089a3b3480d9491243e08243169159097a1d943c08a61268a32ba104d1eb124e3a84a41902118d6291a0c6d2a521da10240c68ccb05361d6c25692d306560e3c19892b9018e4a1c3ac87af09461bd40b1804d258e226c438885525e2162498188092712406ca4882f1243e1bc4530418da54a43b4204815300c601340f781fd103a4b1c94e818d0412216c17e8e9f0716362485f862d220d0826963829b0dea01345d88208831b0e3c04188a5031a51aa104c00f02c621bc1044bb190b218b42669158903b0a6c95286f503fa43b4204815325a64ae4958832d0fa60d740fe81ef001e0a6c0b192c7041221642d488548413194c0a191eb124e3a8440e80252622225401782090cca1be41698a6a84133a8476486fd0e1606d477e8a470412294237ac73f0de61f344868757164a12dc25680890dea1d4a5b9c0471eae2dca5d7c73f1dee116a5b8c30522a213cc81a857b1a4a168421e8018968f0c3442a496785fa259c9694ab58a7a13aa4d7c7cf1d0a0ff44d0d2b92561264e06387d292df06d41bf8126911b1ebc4464963914623ea4a0c1bf197d22de0cd801a8ea71e9c3d585630a3116ae20c81151e2a297a181c7ef0c6a1d4c7f9887710b60c0c89790a31d310c0e7f983031af6011a181c7ef0c6a21dc42c885b1fe621fc1ae830314b245845508a73160639cc57243038fde18d443b88490ea622dc2bc83030fce003c3d28b250ead0c0e7f988b70ada0c0c55f8a6b0b562bb2181cff3116e15b41818acb14ee2c1c2d5c2d30f02208a181c7ef0c6a21dc42c885b109a21247f98753116e15e42bf887f1282016c181892712de16ac4b18757216e35a45928df31a9125be42c885b10921b2444a896f152a291c3088c6292df216442d884d109621248108163216e1d643ab81fd03fe0c9c256806702823d344b4929b2669250631a887710b621344248ff30ea621fc1ae8d7b062225040e38a6515262b0c3ac8889075a27a41e28be292830f744a08f73190e2a523f5c7eb1579250623e888891bf1de40f186c0857b0eec604921d057a1dd23a9c7af116e15fc31a87ef11be3fcc43b925d10b62164a0e8d7b008e1d4a47fc3bb087a10ec00c48df916e18d43f7925d1fe64b1c2bf8d7b0116011c51686b0916f18d402688b70386021c3f848b78c6a3a743f8c6351fe621dc42c90cc8fdf22b431a8b851c5649723f5cacd18aa2b723b4d0f102c5048e0238d6902462bb2387c66f1ab113e64b1921488b735ec73188bb071e0b160268f2681e703cc0778b30835f0e3442b90ab1c2e133c5e680df22c60d4c1aa8d310031040642b88ed011b18cc8e384b916e2039a007c1af14b2003c58880c11e4a02345508101058a354c57242c5a5661f9c8204101835e003c5888a592566215c30589af058a186c30a88df15ca013427c408da566215c0d7800f162202348bf82c514b2013408086150e1d04060d792b30202013442b800f162202348bf82c501823c9435c8a59175e23fc0da87010ada116c387c4f915c9116e0d7804d001e2c440608f251ade37fa080c633011b4acc42b81af001e2c445d780c11e4a296446f808d29fa3a7c451860b058a199435c92e8811b3eb40d7800f1622030479288df0b1a29649598cad1faa0b12007c00f11be06bc52c808d1f5a4acc080845b15421c3c0dd8f250cde341c63b8ae48e1f29641b182e901a6490a22dc1af011a4c4c080838d001e237c0d78a59011a3eb406981bb1e4a116c30589b088b73e849594101801e237c0d78a59011a3eb447f94db07ba2ad40dd8f731e49023600781af2566215c3f3808d0e7a1dd4101810111fe116c0dd90410285116e52c8aa106d2458438741018fce4acc42b873d0eea023400792a1071e0b1485a810125a608940428993057a071423983c524bd0236440808d083b3a7c93394fc811b4acc42b87e70e7a410c1c590b51d3e182c17e94fd001e237c0d792a1058a040420e92b108b62f1c020808c883b031c96b80b9178e0d3c6698ae482034acc3f384cf1dcd003e959800f11fe04041c78f20820306bc9598857001e23fc5e882c5083a2b948fd8fad1e42296430a87e706ba0e3455080f5222e04042f7441da566215c00788ff179e0e3463b400f910211249598857083a21dc45d800f127a3eb220ec00f1f5a112444081af14b2189c3188ae5058a22ec4b994fd1541003e2248881035e10743138631116e003c3b4441d88924acc42b887d110221dc45d83110fce0e4439e87750442039c8e841af8fd629c43f58bb115f235344d092b310ae1fac5d88af91a9a4a8447f8a9f0fe21fbc4a08b0d216225bc46f935906fe0b4c20e81af212e3fb45a34d4d92de237c3f590b112822c347d680d31a9a19bc57781bb02c639641bc8a709a9b1fac4a08b0d26e61fac5d88af9256622c46a887eb176218d457c496f8fd62ec457c8941161a4acc42b8bd112de4dcc3f58bb106062be24b7d2b310ae1fac5d88af90c6221f41ae8bd111fe) (ReplayFast.packedGroup 6 0x2e442b873f010631dc0628163013206ac7428f1b21c212b427182cf028221dc7d0923b08e103160fb94691fe502e605c80c517760e4406e873f01de06363f184d519c616a2091c08b0131037604180c5017218b4026800f030a011c06e812314ee2c445658b0705a61e040d68d208247048c46b8ac68247048c0c6870f1c9e2aea0c6ce4f157d048e7278ac481bb04ec54740c5817228840268083018a03740dd8031024604ee53f8a8321de43a2018caf515b62ba452e861128ea4b3c6ff9135094600c2091c7eb02462b5c5788c55158d048e72781c704622aea06ec16324a6079498940c581ba216c05c80830e7e048c02381bb018a1d9c20687591dc23ac47ab89e903f6243425b8ce30f4e019c32b864b09c620140be8d39037a33ea091c0b90106048c0b192531b6a4a0c08a8e551505048e041873f01ba216c05c8d7d060a35ac04c8f1b0f5e022c74284ad028202fc2d08cfb087a0f0c1de879b078a05cc77381a5097a1ad45108e190246291454086111245048e4438a1115b63e5c57440dd8172020c4068391022a058c0dd80dd0132022c42b926b24a1026639f809881bb020c05c8391009a037431a8d0d1f4221240ca818d024502e60268083083a21bc05c813b008e06ec0c281630ca608bc13b830312fe2a92181c3cd1bb611441698a7084ef011c13b8894845f29645638aa119862b9209dc0b90106107402680dd027621640c289b3032a048c0c6866f109e2c041178a7316122a8458184bd1d95048e4d9812315e106564d98ad714ce2b4c3c08d68831b26cc437858d0cde2c045398a5922c22a845818885041a436462484a3067e045c2e0418590b21cf45de413b8106107409d814395ea2a9456d8ae924aa297209dc083083a050c02680b901ba1bac007813b07ea06145358add134e2bbc36787b1157e0b4c78b8820830b1b243379516827702e4041841d112a04ec0c2847d0cc6013406e8635001e21bc16987b11bb626943718821078a119c2f6812f083e15b4686873d08ae13c40d384d30ef61ba4518819d010a0efc79b8f76830b2bbc3378ad48277221494c81431ab2061206ec8bb226a2e8c68789271d4211346518d5915f102e6041841d009a1cfc184885712ce02e445d930310ee21e409d86a901ba058c4f681ab21c2133c271832701861d5c3ad8e85064625a41de817d032a33ea06ed1eb22520374a80413b8e7e005c7eb8b7281bb44d406bc92721b102e6041841d0612259c42b873f10de013431a80b901ae07f43ac91ad0f5e037467d808702761de40c689650c02080c0758ed10dc62a9209dc73f03fa1d6406e84d51d29035e041841d0172058c0268635068e0c2442b8d0d0606259c39f886f16e6438426784d509a644b41b283270662035c0ff80670276006440284850eea1e9c10187af08062a946cb8aca8807221487881c6864f1cfc19392b91d0a1d6206bc04d068e259c06b4365924e1cfc1e2832322161d6c3ac84e10f5e3a140b9877b0d6a221c201907915b6184457440d78e7e0cc40ff890d00ce418438d872102f902e60268635068e020c20e830910ae1cfc0dd89ed0b1242dc1b290e1253e12f426784d3013e02e406180d6868f15fc08ec4b709e5035e1cc89670e7e21bc18890b7196e0af44b483bd00ce089400c84150b5a054c476817f028605f43cd86631dc2128c08e88851112035c3dd8a1b133645b208ecadb15d2297430891d281af502444290970f760d1c1fa91d30b82009c46788f301ae184408e8c3f14d10fd67028acc868f0d1c5668a4d152a03d42f84347a3a6170401388cf120623cc09a80d7121e184456e43098e7e022c3ac875703fe07f41fa84b700ce12b424e8309216e05046a3430990de020c39f808b0eb21d5c0ff81fd07ea011c0268163061237d432983470f4e159c2ae8be109e218d46a243f5808e2c94999430982c6011c4059145221e21bc6fa8653068e0c24a49434794ca2a4c5148ac286130f34184847d17c10c2616989f912e908be31689650bfd07966da92790b55063642b873f21c21de47738e8303ca4a2497e920a81df1cfc0458047013321c43ac408381060634184822f01de343c5dd862d1116003c104804d07224c0c1a38ad715aa299c04c8ad2868f0824445800f0c5a013498183f5068e297c53593451faa290a1a3c2091116003c3168bbb1a1e013498183f507222a24754809926924d5204cc3050e621e043b284bd013218048a984f1192e0d1c2bb90a1077627a44fe875887eb013457d8af914da2b0457b82d30f021cc43b281ad897a426427840ef81060634184888b001e082411789271d4220748f58a210de206b451589ab13de2bac5368ad114a62b7c5428b65135a19b433880ef0dda25c47da41ad9442249c440866b0cee19ec3328a2713d62afc5358add134e2bc45778a8314a239241698f9307ea03bc0d683050dda3ed457686f91086128c770841513f919ae510892715ae2aec4cf89e314ce29fc5668a4d159e0b4c0da90650cd61c0477c86f907b2514a445c73f0de61f34438c9e90eae4a543d5481d831a0824117830901063a3433186f09013367c3068beb1eb6263a378cea1124e0134a65844da3d61c2c37e86fb0bd215b425e84ed094616ec445422f861208240c68083114a181c60a88fb180e343c20a8433086a198c00789271d42)))) (q (q (ReplayFast.packedGroup 6 0x2be09784e507a60bac89288891bb60a2429880af0b62056c33a81211a260c6c01388cf11c223cc49280bd038f0df41bc8a748243056c1e988131bb60a2444491250a62139433a802911c22494090863d122a0bac423811f03a1056e05785b107a6222489285310512139418881c7085200a40ad837b03ee0f44375895a82b7071c21483d311120a246ed815a838f0e64188812f10264892057c4e5025e073c4dd881315b2109448e88fd21f20e841e98889224a0bac08f80af038e0c6a0e7c3a110260a241e98ddb111210a408f815b815e056c8958121039e3dbc49040af805244941e988890a620a246ed84e505d6233c47085ab12062454492884703ea048405781cf25f110a61e98889224a14c41448ddb09ca0bac689831b06fa009c0b288cf11c2240c4798925017a071e2da80cd108e071c214842b14123c020e3d3d71826071c50443a187a604bc4098889224a14c41448ddb09ca0bac31c8f730cea32ec4cf89e3119e238446e88f3124a047c1548d1306360df405e42a987a6222433a91250a62139417585990b5904861e982eb074244ac15481208b5b16ac4234471a24a16c43dc83d31112198c29886eb09ca0bac5d38b81062e0f444ad80c7204a3ca42eb89130c1616b400289cb08e207d22d6c53109ca0f4c17585ad0b32211a2d6c7390f7216b22f6c9ff13762cc22e6cb93160916b6794878d0b59166631e8599039e44aa2d6c12d074516ae14291a503a1017602e8a30825f04bc08a44a5916235ea097c12f000618c41e982eb115a21fc1ae8b81062e07bc0638631170a2124425903d12c10d8e55f8be91531071e038813681bb1cfc06e412f87a60bac18881c7008e0d8c09784a50e7a44943d7875903de2d9418d412f825e071c1e991250f5e011c18883990e7a1d640f78d1306ba4944457928286c704bc35981c6825f071c097888106220e649a7804710ae0f4c39e91250f5e1d640f78d1306ba34320e3c12f11020d8c0e38d3e86c716ac03d83d305d60d8c5678a51183629aa2d5c881226a34fa1b1c12f05d60c441cc900715762b4c9418be9152a40145688bd3149a249c1b18b9317022b540f78f608aa71d145ad412f8aa6204c64484191826056c59b85310f5e0bac81784e507a622042d58ba717020c5c47081ef12d61efc7ae85ad0b6216d40238b93025d16b659b855310260bac20c902f191214c42728c1302b616ac5d388e112d61efc9eb878d00aa257464484191826056c59b853105d6000c42386eb0c7a1a122d5c449062228822a9cc890832304c0ad8b370a624f5c175902f09ca0f4c2a980270146238446e88d9122a249447888fd0b56344c1ba80d91caa16d409b80711412211a2d5c1cf03ea106418883991e164c4a2a9c31706360dcc01481cf1fe913962728a1b012602441e9841908a913962728a1f0aa628ec12981148aef024404a86bf0c261c022a9c00309ca287c2a98f81144d154e1e98bb5145615dc2c98a2309ca287c1e982eb0aa6031c7ed8ed48aa7154c18b457785d6211c397855309ca287c25c8b5e8aa70dec50544e589ca034c50344e587a60bac18b8a0706f2282a23ec4b90c5e17642ee884f0cc622343ae447186f20f4c1758b8103de306c62787f51f86278c4368783201a27ca233c8ab1d011136255841da2261762201c14b07810fd67d4801886cb0c341e0432f8ba61734197432790a628d42d4430985fa481a181c0e70c4a0d0c2ec8e57009a01fc03384cd15690b8e3ab8e530fc909de0708bda849b355425c84070bb61d8c0708bdb17e2227a118c6bb05c508be26285510aa618fa0f2c8cf11ba240c46384831a7506be7ab817b02ee377428b9334832b007c3a68752830b0a640bb80668287167c42a81e1016e093445d887681bb037c95740c59eae052c32f944f0dcd020e56d8acb14ba2a9457480f50c2226b457a8cc31db500c604180b9013200c41c78bbb216a037449380c5066e44d48f58ea10286216c17e8d890bee42fc88380eb25ae17ac6c98ae882873a8489a8927028647ac6518d5925ea2a7a062c0b900620e3c5dd80dd124e42d404180990e7a01ec7d080c5226a47ac75090e1097a138c62485e9110a2ba206ec03101720e3c85a8bbb0106026402381bb0e7a01ec7d08163018a438425e84e318921c7c06e81851de6299c52692bf205a2a520c2ca9b14da294c077c2f1084e40aa06ed2df110903164b3838f1f3607fc06e8ee1035e14fc3f24031817203140418099009a02e40778185006201ec89a819482772b5c6ac8ad481df020c04c804d017204ec56d803115ea2c1c5dd858d071a03ba09dc083017204ec4589135013206560ca81ad95ae2b545678df715a106565448d591d522bea09dc0830132013405c8c071a1e00c409d811502c6065454a8a4715322e6454b4195924e0ba44c594e3032a06ae5708b9315c5065617491db01ea18444d68b9315dd03be5478b0d26962a9204cc0b901de0264062c047037603140b1409981720264077c73f071e42d4077808b0eb21d5c0ff84b7095a15bc1fe89a100cd03be1c790b512ce3e8407790e1099e138c4d78ee081df259c1c78f9b03fe215c9508fa101ba3b840d784e526ce200c77340dd871e42d425b84ad07fa019c95c87d281331cfc05c812310ae0374603838d031a22c46c58bf3013201f43e793d281bb) (q (ReplayFast.packedGroup 6 0xdf2138c2471476037469e4247848e065c50784e7147e0eac51588af140e00d44268d0f224e288c6388a1e848f01340cb807b1e4e00c20e8c8af24a1065e4b3803481bb00d418d8a0f05fa284c1b68a06811b0aa4507403581ba065c04681d1147600d4425885f10ba284c511836f0aee28ac8e88270806b03740cb808d03a228ec39e87730ef2329440081dd163600d45118387032e037404681d10e7a1de43b98ca51002077458d80351446080c3ff824714750dcea4f8200848f287c0f782470d92289c7ab8854848f183c049808f048a33fc772835d070203ac5078aad143500d60488095020e2f142d48c33006a3e945138a2b143e1ad433286fe83a31cf442b83ab09ce04045ca8779145628fc50f808507462c6c0c68a22811b1cf40f781d11476215c3bc808d0061074651b873d0f0a074442f907b14250746049808f0ef2080c123419789aa288c0e88a3706e6287c018819714750dce0e88a370132024c04a8edf0f5e0e841b98a3a83a3135451181d114760eac2738a2b147e040450f83a38cf218342c58b6c82033bec08088271dbd07460e883a189aa288c06e8387870e182c3178fd114550e1e8e380e703fa283c1bd88e7140d0746267873d01ba13545118a1f03a23bd450741d1937207fc0fe80672572420c1ae8381065a0ffc50d40dd83a228ec06e837d941e319c25c8a1f079e281a112cc010cce28da0e8c22503a228fa0e7ca370132073a112c0dd141e1f541548a1b044a0df44578f8e86fb0264049809506f9089604c8a0f0faa0aa450d83871456288c1128a1f10ae024c04a912706f90e1e04c87d5012602541d5837d946e0dce007882086370de450342258c1a0892154c3dd06e636a20e8c09909ce073c51b40dd81ba28ec04c81cf020628da0e7c813001e024c04a87d51041037606e8cc71f35050e1c28a0681bb21948cb40998132050c06e82a91476074442f81ce83a302640a180dd055228ec18d88670c1628ec6dd837d03a2288a1bec74516aa13542ce8d432522113a18dca2b10ce187c50342a990ae0e3c950887d050b182c51592e30d7e18b451140dd828602641428a3b10ae4a8406e42858f0a28dc09b8a23147a281a0a1c7451436050c51d83811a7a28dc3e281371872288c138d083143d097e20f8a1281bb037451f8099020628ac503804d2606288c30a8baf143e089633c878a8287286c0a1821b86fe281a0a1c09910ae286c06e8a3f0e8a36a4a0483c5079a105420f8a171ba6284c86280db0fa603946a340998132037451f87450436050c1e28c3d0eb1086e10d8a37141e215c12f41438286089212fcc011475089610d8a3701321d140498095044a1d643f38c22844b02643a28759002e3a1c3d64143941e037451f87450126024412f8775044a050a12fc0990e8a3892112c745090a02640f1822504be099c8d9827110061e6c65e875f028e04f497f42718e8a1dcc1388e85028204f426c801884e31d7c3d284910a6a052c896425f83c609c43e88758843702647b1414394360f741b9845881ff1f142a9409993d2283c04c80ff022228da07fca0f13d202643a28093012a300451d88571dc23d9c3d787750fce208204cc7550aa628dc6008a3b10ae1d140a18b4101fe167c04c40ff968e03fa0a1c7450f4e1eac4018b2481ff045450b40dd91f6037450d88a5115228ec51b878501fe3c4c50740ff9fc628ac2008e01080e34dc50f40dd8e8a1f343ab86f30892037451d838102864a942b780ff03ea0fdc49a84070a822f5450f86ab210605e451183271c3d07d637986f501ff03fc9f2414381ba23ec3a287cd0eae1bcc507888b13d238bc3d387ab0ff2201429a811f117a006450b868d0dae2f0c93791e481bb1f34379874510ae139c4b181f5111627a406e8b41028602e20fac8570e8a1f343ab86f3053631a497b40dd8f9a1bcc3a2888b13d21e9c5a0880503ea077458d8f5701b907d642b87450f9a1d5c271877883a3185c50341cfa23a284a0e3c73f2095056e17e90c6826f1d14833412190321bf206cc267078102f639f8017187102be28b830c814f18bc8134005800604bc0028a5b015e04bc1e980a703de0bac60d8ad906f20c5c063847c815f04bc53a80058dd60f4c44480af1fce0f4417584e5014e00a41e98889224a14c42d588470b120a1447089250dd60c5c2da895b01b218f400289e308e2097a057c0a7224a0a141e988890a6200a405784e505d62fdc1bd8c13062e0f447f081210b6a02f206cc0a7224a0a141e988890a6200a427282a91d2d02f631e895a814f0bac1e9831b004e344c05784e5224a22242988165014e03644678fe1120623cc0ad837d108e1e341cf83a30312028c05e813682b70bac09780a709ca02bc1e98889224a14c418d802702ca03647f085cd0f5e296c0698edf15b10486892812f05d6211c10d878d27ad036617583d3063622240b291251a2604bc13e902f0746062405180d90cde276c09b890112620484213841902b504861e98ba11a2503661e98d130622048409780d915b1056e10d838681b344943d7812f0f723da458540a785d60f4c18d888902ca4494689812f09ca16d405380d904fa40bc1d181890c7a04dc48088f102b5036605385b50b1205943318531018e009c46788f301b20df47af8ad882b7071c06c412186f61a1a05ecf7301b1) (ReplayFast.packedGroup 6 0x10ae853803087a3429c42d885910ae011c54a8a990cde249c54b884921b2184452343a3915e0cdc5ff848a841f2a041078abc87430fac7fb42fb805e0bea1bdca150a6e06521b8c86b1d590dbe1ab85c506a50d8696e8ab686371eb42b0923e854f2aac8418aa884e342f496b424988660efa0ccc1990c09049e0449273220502461578b8a807b29a43c28ae4807715a441a4039807229a469e8ae48073420c4348a670f0a2b5a01bc58d0cca2812017c02f006e27fc4e58385139d00be4e7803b006e27fc01e802f13e61e144fd873d1872049c1538977007238ec4f740398072277c048803c831b4b4c3244127806e27fc01e837113ce00bc4f9873d195100e601e803713fe00e44f38371024e27bc01e8623005e471c4f94127806e27fc4e783811c3a272a01cc03713fe00e44f7861304e100e6093803d00723e044d689ea824f00dc4ff8617139500f64e7803713fe00f44f190f71395024e6529120807b00dc4ff8385139500ee1d08037805e27cc0c689e710ae00dc01c809313be00ec19b863517a2273c4e98fb913c6272ca5a80d30c22049201dc9ef0126277c01789f30076274c1c78f21024e278a01dc18d13ce27bc35f809313be00f401d8b8f13c5049e0c689e70d7e00f45c7403b831a279c01789f310ae00ec77d91270c66229469c89cb1bca275a049c18d13ce09244eb809313de049c4e54271807200f463a4127806e00e40da83690c2a049a049c24913ae00bc4f9863504e2274c1d5809284e300ec88f42498892092413882a98fde00c2138c24913c606344f38037007227bc30689cb12de273a124c18d13ce00dc01c8633139e3a7c4e589d3049227bc30a896e849300bc4f98f2106ba32b450183dd156632220c6c02f13e61cf40c689d717760d741388bbb071e277c1ae803b00720c6a017c2a9049200bc68789e685530aa44ff42ab8b0a3eea154c9cb139e0e144644249855227fc15589fb06de0dec4e9803b006e273c1d181ef03fe10ac1b084ad096e4b4c033864906ba09221b0c37b13a60e8c0fe81ff06c222cc4f7836f055227fc01783d113cd10ae1bd89d3074607f40ff8361116627bc1b782a913fe00bc4f383fd096e0f461818d3713c50e8e1b0837b13a60f441bd89d306de10a425692d306560d741d144298eb61d7c42887430e8225dc95c833087a324641fe43878e8236021b0c9df055227fc1c3836086df0aa41b789fe87470aa41d0c86913fd0e1e1c089ce86fb12e43b185d886f70aa44ff836106f6273a155c03b007a1dfc155436f8f06273a1b0c2a913fe23244e742a98552273c01789e710b21d8401d803d06c227ec5e081f702c6303c4fb808b02223d844f4873f0f4e1eac3fd8493164a16941674361807600f41b042a9939e00ec01e82a913de22b44fd83618fda546a154c02f13ce00ec01c82a913c6189c5d28e9f06ba0e3c4eb89df0637107c19f42a9939e00dc01c89cb0c360aa41c7896f13bd0aa60178bbb13cd00be01789eb0b2600e401e86c90be10a1601a86691bc6222431f8641050e14940ac8fe084bf128c088402f807200f412f89ff005e27bc3098c74805f097c4ff85df1f02278c307802e84bf1d84023859f04be18c43448b1884e3271c4e9425f93de1afc01c803d0bde18544e5424b8e7a217426a8c2d0ef213a463381dd0aba16a42fe424785e633aa10dd30d1509073e1378267028e04f42868066832f021404388ff2439050e45480dd8e7e4502059c4011131029e57884e715e5026689a91eb1d42248c3854095929e140a01ac035141502468a681c1014d023e42792890b5101b620385db097612cc747899680d71d8c2ed40698282019a01ac08f1476050c01a40538f06219a028c30522e5013e17e8401240d00d60478a3b00d201ac028806d009e014c01a88c916a1023e0478a3f006a01a4035805100da013c0298b5109ce16cc51b408f806a02640598a0f011e288c0488635012724f40184091910228ac0488a2708b6011a048c091012a19a435b86fe811f2eec0598a0f00d201ac028806d009e014c01a8b51013228dc3c08093011e0d741c5824b041a284a059c0b30c6a0a12059c099146e01a4035805100da013c029803516a21e0405981ef146e024c04a882510461ebc7ca800e8167026451b806900d60144036804f00a600d45a88781032e3dfc5fe8a128133026450d80b301ba283a0cbc06900d60144036804f00a600d45a88093011e0d8478e40dd80d201ac028806d009e014c01a8b511e222fa450394b51446384450940b38132286c0488095066e3c445158a0714461afc648409984360aa450780351b5250241e283cd082a285c12f82ff1996443c0ee822701120adc47f408d90b60e2c0594035832e283c1238a1b01ba28ec01a84e7055228fa01ac09901ba28ec0cb803510a2024404a81cf03c23c6c100875500ca01840468a3f01821d446738a271146198c51582258d721bfa046c2471436065c04641cf81ba073c51d40dd848e065c06e8a370f0a480a06ec197141e091c50d80dd04e2089418d4271832e283c1238a1b01ba09c418dca3f07ba36a2138c197006a07844288f1b0eaa214c3a888a7145607dc2bb8a1714464aa44ea424784e228dc0cb8a0f048e28ec01a884d10a20c6c0f08f1b04021d542568293061a037c50b86c109c23464001431b832e))) (q (q (ReplayFast.packedGroup 6 0x2bd41c58b3715050236053844906c622ec0468101011a11241b180a71176294457581b514d60dfc57a8aed058a2a0c1ee81f702c6044c1828453082a0c7c3a1833f1f960da64f48eec867f1d043a1884f12ee1d3c8f181410bb6166c1de431f814e0b1457a8a8300be30e2089c4491532044c89842c595da112404a82c51532044c2158add0b3a189c5e7833f10a24b4c18f905c867f29ac106837f012a0cfc0758c170c0a361c57742c5812a21946bf8be6811b11241b180a71176294457581b514d60dfc57a8095159e44d4763861b17c22a0c0b1810305fe02340fe82c507162eec85f8add1d4252fa162c0a715ea29ac1bf861b036a1124162408d814e2bd4224808d058b044c38140a786c61124162829b266e228c5758865014e29ac83b8a50858b0d8c45184e708920b1405c436394a2230c1b1836915e2343c56e87ef08550da61b18abf118a2bb44618a5106d2107c3f683ad14d5231652888c306c62afc6878add12e63fcc57548c391862bd427388c491872a6446188c4918f02fc16748c386c653f454188c30fde2baa461c09510ee0d8c55f88651d8e35fc56745e7833a179a1b1c449012a231c578836320ae230a463c813118b35ec01848c395d635ec6878acf14a22b7475090309183437c18648bf85fe41c2204c17908120cb2450c0e30bb522365838af714aa29bc7c38ac29117292c7ee8a4690ff015449f436f860e0dba43dc0df020a42fa2acc4b909de13cc2ac8b911d7e44fa438c67f0df9216e04a82ff04de0d9a42cc09522fd215e25c89f51d89209627382090589207607385da903316749ba480d80ca37c2404c0171f2920161808ed2900301fc2eb47fb8e8a1fd640187ac8fe322941c8448b891629f23f5d2ad2879122e53c848b15011efe5298adf153603d48c9478b8bba176460f8f7d01cd1dee3a38d5a8ecb2ddc44f8c1f05be07aa3adc09510ee22b44d1429380c23d3c14989608e43471c429873d18722c4454780951d0a2ebc0bb816b17a20f0456592b51e162ae2389c85f0ee91b9e8b292088aa303843b1949700cd150e427917701cd102e205875c8a73312c65290430031121e2a18755241111c639887ed0eca154473a4081801e020214ec305053a0062227ca550c2e2b82201d0b712d10f462cf8dcb1b4235b214ec43d08350a463318fbc835f21ac589408181022c2a008c149010e167c1e88011061a0a747a583c3109245a49e38bad034206bc28d87130a72077c3ac41af82920ef47a5850f267e06bc0334011852200445a0802304ce45a2148c4b30e82007c1e88149010a106c17f8291278e007c042859f22d209cc5d685db20c6142c850817722fa104a14ecc5d059e1c4a148d3970eba0a7414843d18292068c9e3859f08060f440a481a3278e067c2cf9271096600441868cf12669100e0a481a3190a4f1c2cf85d307a3021c7298d110e823e121d1c7410e86100a189cf570296197a15cc4150671097e66890b704ce052c92542478f721edc28141d99d4629d4a4e8aa280f3006403c82b9094102662cf86e6812b0e8c123844f04be076442c8ea107a2216c89490a7124e44d48f58cf714a22934529898719a6026404a831288572bac4b98abe8747091c227825f03b221647508d8d0e16429c8f5425f8856216412f84871502113c574824703b236342388633124e0e8c566447190b2097c24384711501121e12f8859149e091c56f81d915ba3cf48538acc84bf113c390825f14ba091c2278aff132a0f4212fd0a7048e07642279135090e1c842c983d105d20c4442c8ea110ae00c4a65900502c622845c9825f2062048c56a425f848e21648f581d9089e44d45268a5704be33ca390c3d103b221641238ea115d6429c567903114a1121e0ec848715060e3c2158e0f048e07642438acf10b23a841e8905314a1121e390875b0855025689a8d59110a2224320863f0f7a1eec0ac84870aa2015404a476788b600c23adc38f10b20f4440990890c1618cc3ad89ad184203d437a8cc08eb7091c22783d115fe265452e4721848e0f4435eca85132a29122b2ca810b262a0a123c721214e216442b804d006218d445885851fe22e2412386bd0aca11bc3954721a14e216442b8031115a38c238fc5b50a0517b62738030848f22b42c28b891b7e159c3f8402f805e091a01ac0350bd916ae01a85aa8e0300d47f041e5805e00d40f246f9805e202237ac02f006a33e2079c02f006a03ca378c02f006a2cf2376c0351b81032601a80c88dd300d4017887a8dc700bc01a8c7a862700d40178312842b00bc01a821480ef00d40178076884b00d421246bb806a409235bc02f19891ace017803527591a160178eb8823300d408c43e7806a0f9a2bac02f0ae919d60178035136919ae01a802f280104b601780350259192e01a916c87d300d41f4418f805e063a324c02f192518f601780351965184e0178f388c1b00d47a145fd805e00d462945f7806a256a2f7c02f11990036017800c8b9b00bc46145c5805e231a2dac02f118116ce0178035165d16b601a802f11c91666017803511a115de01a88ce8adf00d44704055806a01522aec03511b9154e01a88c48a0700d446c44e9806a30aa272c02f117d133e017803512a1076642c8857214e0762245c973148911f69ef8ac088e30e3c84443d190b60f44552844f89ce) (ReplayFast.packedGroup 6 0x31142de42e3825e19e42d8858d26b5055e30590d880df028c0ab81348097012c097806f083e204c2d88047011a1ae42c688810cf2025430d84490d7e2e5c0fb860b05c6474c5c685bd110a3dcc297864b01a61bd230dc04b025e01bc20f88130b62011c04686b923d619e42d88b8d112a083e37e81b50de9012e440862d0d7e04bc2d8806f008e023435c8679041e220431686bf177604bc037841f1026012c1ae85b1008e023433c861b02c6194c4468be105e2292c9988a648c371ae42c68679073222147b9863f0c82186c143852502b2261c52187010aba222c27f802e8c37163430d82e30b762e34694852f0c95083e5238d291525035e3a286c10ee61de418581e3100632f46848ff680df01bc09785b10cf200c439e81031e2247ac0fb81630376035a037c12f110216c433c80310e7a040c0379137041d01be39e80951a1e135482090e10ef2209c944404b825e16c433c804b00de02342c68ec726b5012e09786790096322490c412f8b6204bc018441f8b6200c2097c5b1025e3c44037812f1e22107c5dd838b150a2b0462a808c883f04bc5dd835d0c5a3c4456080951536107c32a8a8502062bdc8af86e510861c0c4278fa30ed91c0e54d86e505e2058c2d8812f0caa2a1408180471a8a35043ac81fd253d1b960978655150a040c5dd915f1e222b0454d841f06ba0ce232ac12f1e222b0454d841f17760d741748f6d1402457a097c12f0b62011c6a2809514a647ac32a8b97299519562d88d45011a2b7c560937f111226b454283c501ea2a6c4c98e34825f2b7c8f686e5158204bc081865515091b96097808d012a2e5c5b289b0825f16c40dd810302c604bc54246558b624dfa0e4c1710391185627f84f704aa1c7a104c2090025174e2e289208b472b14563921f1585051e0a383bc85c719c42de81570c8104de1828627012a2f9c6878eff009a167409b8b710a22195482685d3020a37ea041c57300aa255a02cc49d247d004e02c8d0f0c5a1afc00988bb0106167425c913f0bb246f43a0874325ae3062041c0310027016431686bf177602545e08aff01060e2c52e8a8f00262b6c17184a300de44d4640406f8b4a01bc39e87e285c7004c02c862d0d7e02545e08929009a2bfc1258f89008e15b489a8db90dfd004e02c862d0d7e02545e080831252013457f859d09722c640098f890cc62c9c2b68d988107016431686bf0eb5016604a85a320b601642d1810305c6020c8ff8aff154a2a3c1748adb15d226fc0fb86151ec9168e01882e38106016431981011e421afc089845a8107016439e85a3009a0e2c53b80830c66040425c845b1b4a319c1a3914d13d20b8c39085dc8107168c1c58a8f00b2020c52e8ae915b602e43f78aff191e07dc30ad13503762ae22d1c05901062b2c52e8ae9012a3c8443c8d0d15b622ec57f8103151e323c89a81bb295a058a041c38d17d23c84018405995d2025402c8a5d01060e342e786bf17f62bfc8ff860b008e2b6c2d18c571885020e04a80830c6a01341628876810729745748aff125218540418633008e310a041caff00b22974574809517ce01345478559008e2b6c2d18c8e80b32a945748a5d01ea020c2e78aff0d7e18cc02c46bf8b9e025489d87668b9f025482c4083954a2ba452e80f5159644a431a8083127a462454745a38cc644d42bdc63310ad11f615b8f3686030774113425f8e822d2a0f3c301146902be3ec94f28097012c0f38095224e02ba00bc0950d6a3a84025859f002e202439f85a3210a21540b192d303ed012e750804b0376058c018810303ed086e1bf81b883cf079c75040cd819a035438f41e783ce058c10d930508fa1afc44088bb27ea07dc08186e48437079c0b1809504be011c002821b07162fea12fc1e702c61afc44088bb0206000c10d41e78d7e220445d809508fa06ec12f87030b3e1ad402681e710ea0e2c4e48061089a15645b1857b029630720f3c09503761c0c23e859f1afa21f42e781e706dd173e2cf86b50ed2321433093c70cc614dc2e78cb70e9d1da6182807d02961d1c85f4703812a06ec2cf801118ba1c0c17f936b021e1d043b18dfa8e074c1423e87030435097e2cf80110d6a46343fe855b00ca50a45ac825f0cc61d3e644821a8dcb27948fe46bf9d421afc04a86e5043621dc0818633008d1b96372930508fa1c0e64393f48dcb02545cd94fd1b4e3a8235fc6e50d7e1da423e46e5812a3a845cd81ba8d7f1ebc35f8afb0f622be47b480b88d7f1ebc23e8ced0f621afc57186e502c63da496f8be08dcb1ad45718ea10b4702540dd859f0b46305a057c88108b502662cf8693289a05147e980af0131135e26b8dc288cf119c8c2873f0f9a1bcc3ab84bb09662d346b387531c020a3460f41518d4a307c34990a102a231422f3c84f0bad15ee269857b09e110ae911857d0b06250400c41378c6602541828e670b3a04dc62f904d09a22c9c08286e5010a10f42f343ad91763bea1b1c62d184d0cfe2ce8627214a395c357408d86c6023455f833f115e00c219fc363011a2afc45888a5115e116a18fce530eae13cc18f8c7f0fc90c7e3ab84f309de1f3c76c40a7809a1562046c3630892013404680a7058b22b405c863309721564279871b2149029e1b1808d115a00c476f808d0c623e8422487af014e044e49e8390814f02343188fa1014e)) (q (ReplayFast.packedGroup 6 0x39a211fc4331f05049e21c899c811b0a8c0468af310d621a40938acf14d6023411f8af2860f03948d942d787120bf45e68473038a064c0428aad06a2217c18042c381ce2f7406242a3811a2bcc535838514a108fe3c1809915d906065b38bd882bb0f1c1758377192a0c5c434839f249a114c13f8451047e0574151818101460b5a0d7c7350b89049e0468af30c3a2942080c30b289102f637081a481331cf404c913f0c66474425c8c67187202f44c68977020207f40ef81e1024e06142ed859b1ef1061681a81850781049e0fb82c28203040439e8c39017a25dc04c913f0c66182c65484b91e364edc4068eac82031cf425c810105fa0c1c78d410190be1cf404c8854817b1cf404c804d0972369461c8359017a2f6c60f85db23c6040442f904882031cf404c8ca9227e18cc61c80bd17b612e46d28c1f0bb603840ec87cd0fc201341ac860b23a2319c0f78101163a22f47468e6d16b90406070839323c607844f48171030a40d460f83c1024e076428d919106e102f639e8099227e01341ac863323a232a425c8da518ce30e40d7896703fa0c7c66a87cf020222d407085db0b3605d40b7832d266a0d2c3ba80bd10be02441ca8cc9021d0d2e1a591cd231e11e41ca43598132474425c873d187243fc6ad855726cd0c7e25c8c6703fa02646d2873d1872432451685db1e46356c03f41af8e7a026402684b91b4a319c61c89451e3627a400f81e1017a432451688a0817b1cf404c91d1097230e405e81010eee134c91f4101900621549b3876f09d9026625c8da518ce1cf461c8fff0b3e27a404c81010f1617748a68545035e1aba080c101109612e46d28c671ffe251439e87790c660764317860b097a16742c489e10bd221ac57342c3897e2ada0d7c8530f5e198c8a6859b02de07dc1e088851571040642584b91b4a319c7ff894511da2df42ce80e710a607bc39e8c390fe206bc3eb898d02020ea44138829105649f473f835d0c5e07dc1cb8cbf063e2ae20d7c8530fe20d7404c884b0e7a12e46d28c671ffe25145be89e90b3a039c0f78c39009a0b0c30586330c5e0e5c5e6835b0216476404281af0f9a404a0d7c1af063f13745468b81156d0b0e25c8da50e7a1e2c2ee914d063d0266429873d1872212c25c8da518ce3ffc4a288ed0b8e0b0c04c87f10b96031c5be89e90b3a039c02680e3206a13cc0bb83c10ada36541ac885920d60e5a1acc35d0fce1ebc1ac8fb90026058c6f58e590bae29f4169882086b30d74912918110d6185c9b242c3897220a473f40998b8e212c25c8c671ffe27a442981ef0e7a30e416187e10132013481a904f03b20d641e189d91cda2d7458e42c38b8e3ffc16186bf13310b0e25c8da51096319c7ff894511da41bc0638b7d01ce214c39e8c3903b20d642c387cf1d0a0b0c0c28171120a0e4c736925308e6468c58e45879ffe039c39e8c39145a038a26ecdb310d50d662e385cb097236946338fff128a23b45be873d1872137473f819b018e1f9c0ec89e90f5e15b463f88290b0e06141e08e6d06b241ac92992252486461c2eb8a628fe31cf442f8265097236946338221128a039c6c145d7822a297a277c1a1233912d607385d50bae12d48f18066818b039c400402398821a4c011830d01890eb696980da8067215c01983ad06fb013404a8bfb0c6612e435f855909de0e442ce84cd06fa473a1d6c857009a094e440820909ce3c9c31984b9080e35542ea411381220efa04ccf210fe23bea019c11301322a540258aa5114a3e3c04c8a9500962a940898253006629e2129ca9701322a540258209148e044c5528b4f1d7a341a04cc1130132013403d8f21071e3c9a089c2530412012c54a863102263c82129c0990172094c552804d194e18cc6aa91c684a7012c54a8881075902662738aa500962a5408182531ea1008e34980991122008a42bca95009617b4552480d9d2221aa404c2fd11a51f963eb866703fe4b221c1d00115b10b8e1c190028003002400082e28edb18a43b647e38e7a03fc3fc8f068edb218426a8ce316aa16a408286048def21ac37b84528ed30b7c65f43a38e8621444f48201074620323b3c5db018e34b23adc4b90c5e161473f474f89ee19b431f47218712160c2be8bcd13391c0e30e901e8667189483e41378622012c55d86330e061c8455e86e5026e16741998ca8826f012c55d859d110218cc5608311009a07dc0b181370e9e0c14319809510ee0c44440888509721ebc8a88e57013a31747e59035053a4e644b4474f8b3a198c730834328be175a390c04b157618cc2ef80a68e0722040258abb08b61b9637282c59af6013416246f584de374c5998194835306a421184528dcb012c32a87ef15ad1956409803085a30b446f740a181420cea31ac08b083d012e2d8804b0457025431a8b85006108a6114822b1f5e0afc641461ba2ae00c220fc73f253e09bc37787a7057e08aa17dc0e507a90b8e43f84a6841f436c2dd412f825a0bea025c41f00962fa420f8813009604bc04a82e30c36023432a838b188a1ae433c8bd7041d195609782e30c36023435c867911120f74915461b825e19e42d881bb17c2058a171c41f0b620b8c6d7808c85c716341718399009604bc33c809511124c7c1e282fd0c350b8e097858d009619e404a8163060a22241e282e314fa186e1c5832d018e) (ReplayFast.packedGroup 6 0x2542ce855b0c4e008c13381690baa364409d817190a20c3424992a682d30254011859d0c4e022c05e83f904ce019402f81691e96214418692a7168212642d386ae82d30254011859d0c4e022c05e83af182d02f613383bb077e214418692a7168212640cc408b812a16742ad80150f2e1e641b38b470956016626688c0802b008c64180e700b2099c0458851061a005431380bd02d245ac03341698a8a131a05ec7a5165a143472b8066802b016404583b9061a214404a802319060044136826701ce017c05e87a5165a14342898067002a395c31888730dc206940ba81710bb502f6045830d032a124402c826d033600540b483b910a202540118c830022039c02f81d10bb617543188873039202f20e8c08b00b209b40cd80150772214404a802319060044133805f229a1514033817510e602f20cac0590f3a022c0ca830c833701643ce808b061a132c0cac4ab21bd05a602c808b061a214404a80231906004413380e702d218cc8c284b30baa396c2a285370f4905a6318914d1f79022e0118c8300b2099c04586330871022e011805904ce307c009808b1b620ef2045c059012a008c64180e71cce099c0a080b500ce022c2a081558c661762045c0950046320c1b38e67016a0552008c26d04ce00448c69169003215847ef83130772144202cc0231906025402c808b10a22624186408b9cce052c1e140598046320c04a8059011604ee73380b50785022e02c802305fe0c3488990351d35016604580590a8a14dc3d440598046022c19080588117008c64180e7181901660118c8301ce025439f8b4722aa12cc2ed85d90c621aba011c09500460ed402c80e7182d016604a8023076a399c1db855b0e9a167c45b80630ea6016411f813b1006022a09dc0950ab6167402c859f004622dc1da823f02de05a404685890e9a399c1db812b16ea0c6c27a855703a23a84323405980460edc04a855b0b3e0ed4733874d0336017c66f805880470254011813b03d2156c3a6826f07aa0a440ca8a150eee489c9228535047e2ccc2738ee1101d0a460f483d512161ebc1e288870025089e137859b06f507a609d805f012a039c0f482271cce1d2c1d982910c4e10fc66f87ad0926126472b8bdf0bb10a4604a82271cce0ecc1d382e70e9607a409d8023011a017c019829109ce45fc6208ea1093a3804331888f244e1e9c3d5880f09ea126431f85930aca2af41af8cab04061de2148c095044e399c1d9874b03d2039c09d8023011a004c1b187ab0f5e0cfc148888486c7089c3a581e901ce04ec011808d09260cfc72b8f22867f017c00983990c1618c400b891f0f7e19a4245870b1dde0092113c09501ce0b3a0f4c0e7012a0b3c11f80951cce1d2c28983b30f561fd404541a38c4e453a09dc023053604ec42780e710b60f541e281a306f612fa0e8c6310e49068e61e80128277025469a4023812a167c2ad80230b3e08fc47485150d2245a4330917d04ce068c1e0885128f9008e04a859f0022017c2228cdf0046197c28b82ce804702542cf855b0046004c3319169285234240f4405f812a0c1402f813b0b3e305c0e8804d071a0e2c09d80c1060a017c04a859f10aa18cc4e48061089a1d0c39e84c9029623e42ac843b07a10746731805e8327125c37a41558c66179a012c6b90b2618fc32089ad004a1bf437d81551d66148447e8502827704ec009805f05362092053c633014d04063a681008277220409d805f08b6220409d819300be12e4319804d0ab23e242c0833e827704ec0c9c09900bd04ee02f88db0589017e0dd85ed0026012c0c9805f0276074453f413b80be02540dd813b06c620ac1c58d890fce441c46341d18026112437285d680bf17b40098193089202540dd813b00961d140e881030ff203a453f90430ee60b8473e912d00be1e920e8c4490171064e04a85ed0026012c55d838d17e6014421881bb02760d8c415830500fa46cc2d083c3078a089c46981d1017e0244883819308f622c492343638bda004c02583631f622aea1b1c61b089217b4009804b037644d442b85ed02760c1404a838b06c6040c74f87e70be6305a315c09510f904ee2f68013037604ec3e984490c5a18ac05c8fc10dc918b60099135009602543168be710af4de444447d38bda004c09d804b15aa06ec55d8e43226a35645f48ad6827706ec2f683050456004c0258095226a04ec42b8c8914fe0e2c0818889078a42d43e98d89217e441c96b485780962fa455d482b9ad64132414d1130bb5209e0b18ab6903b1d8c036480d89fe13dc38f48019be61eac3d3921d0ac623fa3f8c3db062d1f9e17e8357223242fa036c5db00da12ec3aa94068f17154c68147778e9a446a005c21703a6002c64e40a1814a028237bc3cd0dee2f823b7c625099101ae4278407097601aa35fc4d100311a9e3a090c28c2f0bbc2e245d7a26a32222e5c47708e622a404845718ae22eca2e3c38905fa0d4a2c3c5a904de49120a8c6a702a106766e9933f033a05b400d450984ce2f52269c5850c52070a25fd0b709761d740fe8329103912d63118c0a8873039c7de84b486ef01fc1cb40c581ce3ef4062437184da1cfc5a4435997ea039481f434b906e1c4441c42a587ba3db417482a4863f4bac43541a38582068c2b48018839f161441a406984da099c0e780190a12377c03442a38a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x8260078c2883d3003c6dd41d7801e465a0e8c00f1e9107260078b448377003ca0741b3801e4b820d6c00f2935068e007939c833b003c9ae419b801e4e420ccc00f163d065600792ec8327003c912418b801e47ba0c3c00f1f9d05de0078c6e82eb003c1ca4171801e0e5a0b6c00f14e905a60078afc82c7003c4dd4155801e2b220a3c00f117904ee0078636826f003c585412f801e0e4a091c00f1545040e0078b0e8197003c45a40c1801e22e205cc00f162502d60078ae6815b003c56c40a9801e2a32053c00f14b50256007886280f7003c5824069801e3d24007806915fa2c4c56c8679089201ec35a86b9011a169404a87fd236e0524330865b1112143c3d08d9d219e4e4204ac00f15fa2c4c03d800f15fa1ae404686b516262b6433c8be10196209a03dc00f15b219e402c89bb0f12204c44288890df60f7c295870080d3003c57e8b1315b219e44098b1515ce47c402c9037001e19e44dd83df1de644f429386fb0a9a1e2a02fc63f0c8a062c7a2405983661bf202bc00f1c79012e00788691689011e2bf84ec80670c340a340318f4e01a43d24017815a13fc27b812e8027101c44d400f802e004c0078163012a173c0188b9703ed005e009800f006601ec00b40338026025489386330c560e34007838f1cda4cb40b1401782c636dc79040138066015c00b80130716398c02385ed00bd004e00b804b09ce0df4009404b809a012c12980b8809700cc22d80b88027004c02c804b1795017e019800f02c6004c89a804b29a10166009804b0066003c0b192d504d5005e04c801680af003c6c54033855202641624011843a3762007c0b500be00cc007801300960ba402b80590022029c081400f8152048c02f8033016a0ba402b80590022139c0608607001e023420a8f0309f2164c88a94e28153017c05a80a900ae00445628ac3026e004c273921f158d048e02b82090dca1294104804b00ae02d402f803305d2016400881038376249c4c540b58152040c05a820900962aec318893d14f9040e05a82090096025419b8bd114fd02d605a84e70026012c04a81030246449c53f4123812a2e5a081c0b509ce004c02580a91576029e02b8059014d02d605480570022017c2d1801100b2017c01980b501820a6c04686bd150102d605a80130206012c00881bb0359040e1c78e6281af077c77540b58026012c22d8a7e81531124054801309ce02e402c8057002202a4104805f0026139c0608f03001e13e41cc805f0066004405480130182023402b805904123a842c9844901ae02d401140d78536139c02b805f00b502a602f80a901ae220402b837c81af0044025844915aa1ec456b81bb00b2017c3f791eb16ad02d6331857a8153012c02f803300ae01640088885110e059c1ef80a903763714567899f15aa2b34907878f0ce613fc76b802f0ab902a6442866300b2015c2bd405981523c440548059009602d202cc05900ae004402f803315aa2b4c533923515ad02d600988a51a1d02a65dd835d00b206ec04680570022017c01983910536186c00991350096267c56a8ad314ce2b4455d8de323ee23d43dc8889108a0bcc17a83e10117203431f405980b212cc3a0859d012a189c72b85d926d6444a02cc59d012a31742ce805925ae1dba02cc059061a167402b805f266a01fc412837c80b3167402c80b50edd01662ce809518b9015e04c80570096016202bc05700b317b4009405794ce015c02c8a7f020602e202cc0571576017c643803280af017c02b8f8f115e31da02bc1bb00be00cc4938acd00620eac7558e2c802f040c0184011802208ac00b8013002206ec3c4808b002201643b0805700be107c0dd81228117012c8fb8ad1133e023449386550509016600b80130096004402c81bb226a017c04a8ad301ae022c3fc803081171d1404a87751c2a11f489687ac80b3005c009804b00222b440dd808d00be00cc02c8acd132a293202cc0170026012c00881bb226a2aec6448a7f00b2040c02f863480b322ec687402385d20d7c8c48d1f195630840eb86410c7e02a40c3848d0b8a240403787f10269005e00887cd1c8a139c05c401588fa47341df4011804600442c4859f011a039c6e9933f02da04ac00a8017126e27840458a14802f0054011801101ce4cfc2cf8dd302560f14046858900b2004c61e8a15002e022e27a8646802b008c00880e7267e167c6e9816d00360644113819d012a18c48bf87250e4e22c400a90b70a7e14cc50a4015a67e374c0b6819280230254167801500460254733874b0772022c3d5849300220c848194011802a025473383b90e96022c3d5849309ea156c00882ff025604ec414808d00b2198c75086428277005404a8e6707721d2c04587ab09260bfc318841c8117008c00a80951cce0ee40458321126e1ebc5b780128117025473382ff002a12ac2ed816b2225005604a8015004605d473382ff01161e6c1df859b0966176c0bb911281170254011801502ea399c045813b02aa12bc0b8806682770254011801502ea022c73382ff222500460088b40811718cc04a8023002a45ac0ba4059802a008c04a859d0ab60164045814102e9022e2ce862722d5016604580950b3a156c00a80230276019c0d1816900b205d6186879f168d016604a813b00ce399c257850d00b105a605a8e670e9614343d1413b8116) (q (ReplayFast.packedGroup 6 0x2e42e482f10ce61ebc045826b02460ba405480250362101c05c85c905e20b9c94385650f5e022c135812305d202a401281b1080e02e42e482f10cc60fac03285411b1e155c8e242f18a42145c03381ff24ee098c93686a700fd06c6012808b04d6048c17480a907d60bd417980a708920b9c0b4813702c61ebc32c893501721724240844d05e206c433f82470b6a11fc26f83bd011a14cc2b0823e89bf05140a5874303fa3364131927685e3113435a85330a72051412f90eb0e86052a0d8c1370f6e0ba4178816902c6222432581b110e1120609b84490116048c13582e901521ebc49a80b902d219a43db82f102c614f444481590c950096045812305d202a413587af004a24d40b684df090119ce31c8557825614f614b8168890302b40b482e901521ebc49a80b90cf204dc3db87b903a20bcc05382e70901137e05682e901520fac053853d064e137a29ec0ad02d202e433c81d1108a2d82012c1d1014e022c091826b05d202a40b6836d07d60bc40b481370f5e198c29e85570166040c3da865f004a02d419385a902f250da32fc51508b6172ea1b81e68aaf02b42ab844f09bd14f605680a70116048c17480a902da0b9c0b487af0a7a02e405985cb1c3e422c05a45cb820604dc91a807a8a7b198c0e880ad05e6029c17381370f721edc240c4df1c3e01ec10688450b7a16ec607888909021b8a26fc0b5050a414a045c84510860b9c3d785cb0172172404583890cbe198c19780ad03a2485a197c3891d260cbc373853d131a150c6c78387187211ae02687410ec6056c23584ed0ace137a32fc38901720b9c3d7865f109e19cc74980e722f21b9a339c84f017205a40568ebb0b52198689b80b48cbf1ebc173865f0cb20e24026865d015a3aec1c3866107fa53821c3cd8310c20e1c1d94661827604762c0811c8cbb0e2432e465f871205a43348679015a113432ece930dce12ec32dc5db0c9f1d8c61c408b8b9602e42e4884305ce05a409b80a905d6209c218864f011619a433c80ad089a195c9e9808d0786263427a824f001e1e5232cc60b03a23f140bb408b8c9e172c05482eb104e02e4053884502d204dc0458c8d015a195c68491b28caf113481a8f5e8cab1e54328c4f50a71193e2e580a90172029c4228169026e193c59f80ac8c9f198c05482eb104e0b9c0b487af01160a3621885210a2e45f49e9806707760a3413186458d4e052a045c2ef05da02e43dc884502c61ae40458e030171172e3d785cb104e0bac0548389080222743318407015a0744a7045cb814e0b9c0b483f1086225f444e83bb0256371c33182970b960fc444e897d05ce10c41dd8389015227a4322826302961d047574297908a0a5a326c14b0a161d0442a46458cc6211460f8c8d015917d621883bb00a24c5423a8de90be9190e27b80668c73492c4b480d68c6f021406b811a8c6b22a49f9463389ce128400c4631915218b644c889709ee2d32109c25b0426076a315c379014d034633d80d08c4f16c40b48163016a47ac7798edd09821c7a30dc2eb015221140b4816311323a3c44b866309ee1ae42eb40b3915202ca303c37f02d917b687380a68bb3061c0b645d78bae13fc31f45d7908e243c17b812c8b9f0dbc05f83568b9304dc3d881028b5734f452f405f9aee2e4c17a880d00bd169e337858d21e916964f4875c8b472e4c03d426590be1d2411082648b3f207c295882280bf211402f40598cfe01622cdc78120bd00c63bb803080db3554036414d909a05321cbc85d072d0e0e42e83828af701847b845658c721aba2adc6390d61156631c86aa803718e400d414f8c72053a2abc6390d5114fe31c8d6a8a3318e428c451d8c721472046c65f011914e632c808c8a67196c046414b82960232293c71501191486348808c8a2f1a5404645158d320232289c64f011904fe09f808c828b0514046414982920232288c6570119143e328808c8a17193404645078d26023227cc50b011913de34b808c89cf1b7c04644db8dae023226bc6d501191326369808c898f1a3c04644bf8d1a0232257c68b011912ae344808c894b145404644a18dba023224bc5070119122e28b808c88f7143c046445b9eae0232227c5a5011911362cf808c83cb1d1c42e801f09b61b02013c02703c911163e287e2887f10b44d4441f82221f6a20ec74920250f463348be0869f217c1a743b98c5e302a1dbc85d1f6501b6203806c876b16343a743b390c221ea066c02701990ebe04c85588757217c29c419781be328208dcff7032d03ce08d80f284a70fdc12942d585aa01ea1d3c749251100a601486e8805700ac34243338bbe0cca1d0c74b09ad01e63a18078872f1d1c8da432f8b920cba1cac0290b550e4e17f83a087231674654438f860a23fa1c6c7ff0d3d0e2e42f904287071d1471b437d8c5e20b21bdc74510790dde2ce876e86171a9431d4151861605421b3c44f00f500f601e80b4838f1f440e343638e8612821b0d09d02050d7e75a8826867f3b8c0544337964202a2190c68702d90c6e32e808c86272c8c54542cf8cc20232082c7410e8604120e4c10300f605b43c081c8858b20e441a82dd01810aa61098612801f003c7f2429b801e0dda148c00f0705076600781d8850b003c8f8426b801e0d8201ac00f0069094e0078ef08137003c04d422b801e311a113c00f236d) (ReplayFast.packedGroup 6 0x3440534213849e47241dd903b017103460688c0e83e31d0470d40d18d6a163c2c8858910c2058c25e848922a6250c9b585cd015218ac0f88d22809348cc05a402982da04dc03d8123041a3264013807b02da1e04081821302460094068842d082a0834224800b015a04dc0b481630f5e0904054824d017219e40148e070f6e1ee435d856f11aa24ac02482d9172617f4122424da00218c2014c7b70cf2222464683e50b22163c0148d22848311244138137001602b40b187af06220fac17f824103ce0cc40ff88bf1a8e153c06b8dab01720b143db858100ce054c0a2864b1ee509060728b388427048c090816c81a305b403d81a90245009e0b6813700f61cc400580ad004a05a40b187af2002009c0918427041a015406880b90cf22e4c4448d2b06720f5c12082470426184a068c62d115234ac3c0810280ab048c0aa8e5f0671009e09b8169004a002c056802702aa01542958531014e07446ba402783ee0e24013405582da05a40b181f7004e0e240aa83db014d009e03d873105fa06b442388610b122da41c3400b804a1ebc0138055017217240058827013230e4068807a8423001405440d182da07dc068812303b7109c0d4c20d067204861b680a681a32144427832f0cb9002e04c805501721724013802502d204dc3d7807b001e03442268121016a0a1400582f1014e05b40a882ff0cba048a0a8c20d2815002e3db87b90f62058c0548e090b2a2e4c12386bb122e103c35b893302a21e1c3988c991baa1fdc108800a82a3165c39881630052081c0ed8c0f04ae17842618575014d04863d784b918723f2c3128377009a027442887430ec6034e11f836881a301ec05c81690f5e19a44448b93078a16242c980b5097230e47e586250aca0e8c2ea4055804e04dc01287af00aa0fc484f889d1152141c0a880e7013201ec5c98593016a033e03d8103026e05b40e492350406048c2189101060a2184082835a80ab015441380270f5e227420081f680ab209c20381f6804f029c01380b902d203440548253080e09344138659028e033c0aa8419036a114c1e5911100a903460aa8169036a009c05c8137004a058c1ba80d30242209c14180d11c8210540ce8305013201ec00787310352326c24041a98a3e19cc7b540d1804e02e40908827026e034c0aa8169036a058c06883d8824305547ce816881a705541ba8169036a204c0a3909f1676209a02ac81302c60154143848080ab05540678cb8804f00940b487af004e198c4418669089a029c02a80a90972196a02ac44d1f8e05541ba8316804f029c09b87b70f721ec40aa816902c61ebc0da802700a9033e3038154804f05dc1bb8c390ec60b1a012c1370f5e0094053816d004e033c069812102ee193c1bb412182aa05a40da816302421064210882704a6034405c87b90cd61bf2090c15502d206d40b181a9104e094c06880b90f621ee402ac88907c201544ab8120835305a40da8163222206a2069c0a7004a05540b6816902c614c4069882707b710640d4c37f036a0a0c83b901508a60f2c24040d38cc6196429880cf004e029c012815502da0dfc4228169026e058c12980b90f72220c33f850301a6063e04c807a81a705540da84530352067421085ad1f5602d440c87630c4a179a067c02702da00940aa8169014e06d4421813702c61ebc05481f705da0bbc41380d101a6198c32c818f00f6033c11ec3c507ba227405c418f8132009a094c44d2551033e1bf87f308a606a4210828308b204a4067855d0a06171448e8e270b5904a6094823d0639034e09b8169004a055405381b5004e07dc41380d101520ba4091804d02da058c069856d058e02e484f814710260f640c7860b173d0f661ec83db0901063e1bf81b508a6108437e8283031e24bc3e142c781520896644815481a707dc4138171014e05540b481b502d2026437f828513c2173c88040d18f5e147c29585310f6e02e4850889d044a141a013c0a7004a05540b6837f02d206d409b80ad03a2034405481f701a60a0c01385310a5e170a013c2c7102605a40aa8ec702c6120433d8026858f05a40aa8ec70172209c3d7810303161ed43d98663004d03460568025108604dc3d780d10b92040c0a380b90f6a1ecc30d40d19026074405680a7004a05540b6837f02d206d442281630c86114c143911108ae0b1c34980d109011a4e33c866b1a51190e34981ff03fa0744056802502aa05a405381b5108a0b9c3d784150832209c32180b90182479c2518bd90eae15b42c08741254642dc0a586388c8724d45fa8663025605bc14b86428d2707440128169108a02b4053815502da0dfc0da87af0ebe128c8f380b90d26114c1e290d111391a4e0aa841508320d6441346918a2a190a347c14b26691a3612983f70d170cb4195868981ca18e22e7c10519c115962ce862509720d0c6c78e57080e0c0c032856483bb039c8bd801f03ba05c42e746878e82373a342c44f1c3d19ce12790a10775186e04b861b104d009e05c884502d2058c3d782eb05da0bbc01388130ce5009e4138169028e062c44c90a1004e13da339d35f0901009e9af85bd004e16ea2abc73d137114f6298852f19e5137e3da87b30a05120602a896d0f8506c64098285016a05a40c586630df1022e37c80a8804b0b9c3d7808b024609ac17480a907d600940d88663080e))) (q (q (ReplayFast.packedGroup 6 0x3ac02f80f70172172417f8199027a0eec08d83c1093a01e40d4c1450296019c27c85830962151a09ec1990f5e000c075805f01ee0bfc127813d1eba3b840ef8639028a4bfc0a5413d80be02e40aa8137036202b40918163027906663d7800301d6017c07b80b90b920bfc0aa8137036202b40918163035207fc14f8f5d049e04f603d800f0e622e4c44482f305ea0f8412385c10f2a103c2da84fb0a4503de25f893480bf03ac0d880ad0246000c375813702c61ebc2c6805f017204f40aa8211020627040ce80f7015224d417f83f70cc61c645ea86a10e1207fc93687eb018e48742de85c104c6128c3ae8849109e1d0496b8603032903de2c68d770f661ed41748199223e090c4238f2901e2033426f8553063216d44848395045a03dc0768fea842303ac02f80b91822000a0d4c28b05b6487209ec0eb00be02e400187af07e222ac44c40a1a6c6006202fc137036203ac05685c90f7206a40b1824711fa028400187af00be22cc2c2883f05be26f402690ff061a155c21a917d00ce04f41de405f826e048c1cc858d0cde058c02f807a835302842e480030f5e054c0d4821100ce095c2c188b3107e20d416e9339003215a42b3853b2155095e2c188b3037e013425b81cf107e011c16e85670031084645982df1b9906a60a985c90006028445980eb0f5e26f40df81a90ed2019a0d4c5570b9102860d880ad026e03ac1cc81551cbe028208bd0fb048d02860ce81550cde1ee42c6812302c61ebc08b888900f60f8477082471aee128c47e85c10142203469d41178f72048c0b1815511120f8412388fd00bd03ae09b811701721edc3dc826b104e06c4056812302c6109c0f28117017209ac41381b1024604dc07581a9108e1cdc39c878d0e7a109c05681630f5e0e941cf815911061d5c12384a30b6a028c2e041a981d604dc13585a2827f04fc18d40eb800606c4056858b016a048c08b825701d609ac3d782110506217403d8827084e06a40b642838b1602d4264858911660a0c1678533095e131c033827d05be18242ff8c5b0e2e528ca4a844a8507162c05a84c90b120a0c03184c70a7209f492d42839ae23092108c0ad0b1602d42c48827084e0f1476784c9104e02e429984af07fa084213ec4991a9d045e0538827024603ac00184270f5e095c459862d04d606c4056813702c6045c0f282872045045e3d7800301d6095c4138123084e06c405688b30c5a163413585310a5e05b41b685c10b76045c19d425781d6000c2e489d9017107962c68f7b108e1ce43c6812d074903ae1358827036202b4091813702c6055420b80eb0152247c1e381e502061ed43d983391ef63dd4126c9910d65079607580a9104e0794120c0050171079600187af114e0794102c4bf112d07960d880ad0b1a209c07580a91d6e209c0aa80eb01520f1c091841704d604dc3c6839e81d7209c3d780eb1eba09040b640eb8246209c0aa841704d606c405680030dd604dc0b1816d1cbe03ac08187b50f660b4c19c82051ef62fb44fc815f08ae1bb428189090b6a03b4a3340eb82da07f40ff815504d6209c0d880ad000604dc12087e50172079496983cd01d63dcc22d424183660552075c1551cbe07f40ff8123104e09ac0d880ad000604dc39e87e501720f340f289b900ce4ae466680eb266a2224337852683cb02e43d78ee102aa397c0b68123082e058c23f84b103ca019c05a8153048e333407c85b5040a0ce2109cd85063506c600187af0eb6172405c8d61109e30e2013c0df05364cba012c1691a520552005c4b71d1d000e3d780270e7a000c054800b1fae0932005c025001602b40138003015206c4413821303a20534120424d804a002c0568027000602a40d888270426074493f82418f5e09042518ee0848333cc05a421382d2058c3d786630cf202e444e840102aa106410941b1800602a4013800b015a05a43d782ff1eba07f412081b10cc619e449a80b88483162c93f80b48363009c39e87af0eae128c00581d10b7602b2001c027001602b43d78003104e09042e481030172062c12681b10e7a113c88082539c3e0794186424d86221cf4122c7590eae27a43a8854111261564030816f040207841e04241804e1cf4012800b02da000c413824110ba02b412285890b1a2d1c0f289dd09ce0eaa122c16d015a05a412685310cf60912126c0ad02d232340534241815a05a405a91eb0b1614f49af8241048b204c0b187af0cc619e405c84810c6a29040aa424182d2058c05a82851ec9084e44087af0cc614c433d8897113a051c1e28813073e09f42404075817219e41134055826e00a6148807a804f01ec00580ad026e009401388270052012402a9001089e2184182910118ba1d0408283b3029601d429984a10c6606ec8df407590c2113c62e91010e82052c1828105266a080c19280751c7d01560b68123033a083402a4203889e0c14430910118ba19344b4829d0c6613448a940d19d1a226403ac4f7214100a6013882702da04dc03d8731001e002c056802502d200a421883050092177c05381d1172616342c780d10406303c120807504261792101c58910c2080c910835a848304dc03d8731001e058c3d781c9181e09042a686fb0cc619e431a80b8848313144a18947125a166464e8d2f04fa1832068c827015a16440b181690d86163c36284e90092) (ReplayFast.packedGroup 6 0x156a02fc1a100be070e05780b9016a02b4331805102aa00bc19a800302f612bc0e68c8911122f8405490c5104e07fc0dd926d01ca3d2a0bdc58b0d922f8441381bb191202a444483c50c8204ac6a340af815a02d40288155000604dc0b188a7097e2f544e08275104e1b2420c8c7901520bac1da81e480bf00bc00187af00be02bc3b688a7022f20440e740af800601443148085114e16140e1405f805e0684056866300a2055400181370f5e02e402f81cd015e006415082270376045c15d82af02f61c6c41b411782c6045a0e9c4bd1c5106f61b1817082f70a8405681630f5e045c15d8d00822f163494b80eb8d961b342d68116815f000c3d7802f00a2068402f81cd0172198c0aa8085020e02bc075855b0a8202e44308227060a06ec1ad8889078a379c180875c81d7198c07540af805e041c0d0800300a202e43318155015e03ae0de816f034a06ec5f08826815f1cf402f81cd015e156a02fc66300ca018463e805f0c5232d202fc0b90032089c18281bb04c24e12028c1d300be000c459817b193e03ac3d78003116605ec01781bf00a2209c4de81e3086e11846e441e3838216c40f180a907120bf419586e703fa056c85e92d70b5e26e20f1c0a71166227c05c83d31aae05b20bdc66301d6000c459802f0f5e05ec0f189bd179a06fc23b8389014e02a43b68d070169073625784c700cd05ee2d8800311661ebc2c281cf107e0b740bd80b5032a20442c286630ace42ac2518cf282f722cc2c2883f05ba01340e786291c7103ae02f800311661ebc07585850c5220fc234872a81d7017c00187af01d615f40e687af000603ac0bd857d116638cc41a82df0ace019c2a090aa83c7000c2be88b30f5e1ffc41a40eb81d6074e05681a18eb6000a075c05f005e000c3d780eb01521c841fe81a1039b22cc3948469107d068645985411dc230dc41a82dd102103ae05a80eb104e029c02886631a0d03ae1e282eb014e306c0b6405f805e1ebc00188b30076017c075801901db0b746e6403b8afa00ea075c8b32672073a02fc8b30e7a26f442f805d037e06845e3898506e61d62028c003116600bc3d783050862017c028819923660eec0a280eb00ce0b7c13082630856006422d85690ac614e2075c431060a01441dd91b3033222cc0328583039a09cc00c81e31bd2135c24b835b0e4614e42f9807c80a310c418288b322fa160c0f180ed07860524075807d0992113c028853903a6125c00c40eb91660d542318c3680bf1ebc017800300be45f407581e3909226e2075d17d0b0622cc075805103a637649f641d385ba0afc41d4051a2fa160c2188305116601441ad8465180a17e439440eba2fa22cc07582dd186d03ae8be85831166074c39481bf08d203aa0e9d17d08620c144598c3708c62fcc73281a1137903b68be858307da10c418288b3039a09cc07681e306de0d6c232810b03421ca20e6c2dd057620ea076c3ed04e637640f1872908ca014202fc003005e1ebc02f8431060a46cc1dd80ed05be0b744f48de70eb103b621888b308f207040df801b13d23e9c21888b308f206fc0e080eb106e02241828cbd05760d6c1df814f261d03ae4598e330031017e21888b307120fac5e4847503fe07f416e8273117d00be00187af01d6017c01789d90172172407683eb039a046e25784c70235073645981a90b0a073c41f82b50032135c09e856308de14e485a845a83630394a1b91c48237019c16f88b31c6620fc11f871c81db048c05481b1015a03b408d41a99166136c0df8c9e827b15f426b872881db048c076842f085a1054054802f0006276405c85c9026e058c1e283e5048e16b42a4813c8333052426d83bd10a614ca09ec8b3027a00640df812f08ed04f616e812f08e903b6001802f13b202e40ec812301520ba409b81b1015a058c08d83e50672091c7bd833b014e345407681cd0b69046e78780a681ab162442085910b1e14e427a87951e66074c2e9402f824600bc05482e9123e017c0ce8155026e03ac0d880ad0006058c3d780d5017212fc608823d02061ed43d983391ef603c412640d581520ba40aa81630f721edc0cd911f11963dec4c880d50d6500be02f819d02aa04dc07581b1015a048c00181630f5e0bfc07b80b9005e198c25784c7216e019c0ff8f5d06620cac03d80c706ba22240cc83e1108a091c1548338805f1ebc00180eb00be03dc05c8155026e06c40568163005e16242c580b5099214cc29c90fb048e184c0e5825f029500be3d7800301d6017c07b80b90b920bfc08d802f018e0cc40f381ff035218e208dc1370f5e000c075805f01ee02e43dc85c905fe0e640d880ad0246058c1e290b70b0604f425b8ee11b1e151c08d807b08b613e45c9888902960bcc34183c30a66091c6018211923a0a8412e413da16e160c12783b1023614d4046831b109e116c26d84d703fa078c908411b826e3b842a3807b001e13d43988794805f1ebc00180eb00be03dc05c85c9026e06c4056812302c604f434186bb0236093c1088ee11b1e01ec007845b0e622e4c017847f045a1e5427a808c842304dc08d82ff042208b44b48d47093a300c109422d828a172c0a542118246058c23f849509261244017808d172611f40a4897900f5046e17f812302c60eec08d83c1093a01e40a5847f005e2e4c03d8ee10922374209ec7af0006)) (q (ReplayFast.packedGroup 6 0x12f406f80170076017422d885480bb16c405a81951bfd00ee0fe8192802f037c95481bb214222741de8637097e1a8c00d80c2802300042e480b9005e000c3d780890022217c39e8b7d1dc208843ac84b7095a035c06f8017104e4aa485080c30781005e1cc87af03264a947478bd5113900460008081026e002408185c90172000c03d86ad002215e405a858b0f5e209c897803b0cc612fc38486c90c7e13d42b584bd002d00ee41387310b161ed40b187af113a24d485080a9096e0b3427a84970d922e4c17682ef0c7e191c3ca867109be23f448e813500e20972008c13700f61cc400080810012000c2bc80b50b16040c3da85c90172058c3d78011035a3adc17b80a9280e12dc1158547088e13d424b86c90c79004609b807b0e62000400480b50b16040c3d987b50b9202e400181630cc612fc36485d68013000c00484d10af218a48ca40098002004425e813709aa01ec5dc800902050046017800110c2004439e89d0802300042e4800301721ab44ec802f0002000c314816d00ba040c0aa808f0022041c082801900be0554413841900750046430860506b6180400885a8811f0bf418280a91eb2209a02fc08f22010176000802f082a2f3422e815500770004040813702061ecc3da80030dd6058c820807b00122ee40b682d31046029c2a6857306fe254c0af8552802f2ee4004c78102d90006001875b015a04dc017805102aa017c02e807b015e1ebc0018ba90172000443087b90012029c00780170e62058c87d8247123a074c607809f00762ee204fcf330ca900ee1e6841902da0dfc11b8450802f005c4308629196a1afc2ff4017817205543dc8163054203ac05c866f044e10ec182858d10c2055419a8163172608241ee92970c7e243c15b801706b60754082815680132ea405c86b51bb213243ad80ad0b1a19bc113843b252e0abc15d834a8003000c08b87af000600bc028805f00ba2ea405c80090d6a04dc007858502da000438681cf107e00eca734001816a01ec2c28155066a058c0bd9195097a248c30890fb048e23dc2c58b930be20004055842301f9002602e81370f5e000c017805100be02bc5d48155066a003c3ad80ad017205b40bd8827016a01ec39881630f5e161400484bd098242ac25184ad035a43ec35d88f1014a1714177809f01521d0c7eb40a58b16072c00382ed02e219bc744400982c601ec05c80b50b161cc4607820b040e06b400084230012108c210858b01721cc40b180a5048e238c2d685b507ba3eac27d88890b6e123a052d0fb017100262c587b7001202ac05281810b5a24e412384a70d0617020c0c6cf0be100063db87b91772303c87d82370472081c123898308a2238c44180a5000217020bdc0b500f61cc40b183cd08321d6c05681ad21f60be417b82470b6a111c2608c0f046e08e42284171829614ca05fc585030102be05787af000600bc028805f00ba02fa08bc75b015902fe0448ba90172213c0aa87590eae07bc06b8495022e02fc0fe80a90eb602b44c080a6822f213c3ac80890602213c3ab84950eb2214c425835b06ae110c3ad80ad022e07f40b8411790a6116c0618d5d1ee502be02e8003005e01443d780af114e02e408b80191022061c05c88531096213c3ac80d702f6209c31b91d90532079c116417b909e05ea0c3c84f0376209c0bdc005015216145b394dc822f045c15982c104bd045e429884b109e16143ab849502f620e415782b1022d05ee429884b05760afc08bc35b06a606f405f40af80ba000c3d78be5022d023e42585a904d208740de8cd6810b3dcc056405d8f5e000c0178051015e1f5439e825700ba2d9c05c823d010a035c043816d0152061c0f7838f1702209a02ec0030eb61ebc001802f00a21cf43ea825704ea3b84141885f00be0a1c429808f0ee249f4271824d00ba1c92047c0ad0f5e000c0178051015e1cf43ea8257010e02e442f877919c6023c0bd845a850f1ebc017873d0faa3b8442f82870ef2360c4a2428790be124406f88548507161400142758e7a095c04282e104bf161441c4257994a0e2c00c857d25ca20e20bdc17b016908f63d7823d1eb9093642f84e10ee20d6c27184ee847b00bc0f18003005e0144057876d016a0a643ad80ad0172021c04280d7045a360c0fe845b02f719bc0bd422d810e1034209830503764d5a0f3c32306a9078e39e809390be024a057c05f0f5e000c453889f015e0a6433340af800616143d7800300a2229c5ec405f80061ebc02f81e3114e0e3400181e3097e1a740568bd5114e04dc02f866300a201ec05781e70d92068405a41e78e6209d40b181e51822209a0f2c58d076a175a057c00303c61a7402f86d9015d078e028805f005e000c0f2871903c507560e581d50b5237e460741e381720144001805f0afa198c01787af0eb602b411381e3095e07340f3819b0411084e68380a683cf198c0ff83f3040610a493680b50946031c2c585c083c702240f182e11072159c8ca41e5817215f433187af0eb6089c18281cf1c66159c0f281e317b1079633181cd05160a5485583c1095a052c444874316ce066a0e1c44f2201068604384d280bf0684001805f0e0e1c2435a86630f5e02b40e184c91bb216340f28bd505b620fa0f2c7af2362014405c8227252e0aec8ea417b815a01440aa802f02f602e20f1c06500c2) (ReplayFast.packedGroup 6 0x166c411852b088e06e42b985490a96203c323812b0b4101de1488077004505062cd816c80ef004c0aa8103010201dc03d8001018726940b6407780020c1439e8077045a14fc0b682d3104215b40a08f1b096e12b485080c3078225a406b8e0b0eb1050639e83f7254a47148768141009a43fa0b9c1b502e506e64a98955125e08f452087c0810714a404141b58e7e1f3442f8ee10de612dc256890d061e14620b9c4bf0f9a03c40da873f1dc21bcc67384ad121a05cc06f88d308b6143c2208ce282e3217c39e82fd030a07f48d6841c80ef05c414a402390de1bac009829102aa040c05680b5033a048c011882704d601dc09b80f719563b5c66680f903ea02a41e3811f04fe344c1cf84e504f1060e0d9816c81ef1f3425f81b501e23a3c0c940f18afe12dc14140778b16058c7bd8d77199a330c07d80f90b6a241c82a816c8047004c056858b024606740aa8163073201dc3e6873f043a045413a86c900f602a48c480231a3e1cd439982e901f219c4336827f0e3d01de1cc8123033a004c056810302aa058c3758881000204dc04080f1015203dc36483b520a605b4169815f08a2115c1f4827b0f221e4c42184fd1956060c03b40f18b1635dc174897b0486447c88a8595108e03c407c85b50bde1cc4483891b03e606e461f821885171cfc3e68cb10f4e2f542d292651c01045639f87cd04ea3b8437984b7095a428418689e9100103de25f82ff07ee045407b83bd12d20a2c7974295836a49947704291802600e2145c7e11806127400f851b06350a1e22784c90bfd07ce16581f302be519a12cc59f04b10a0e23d854684ef113c59a427585fe0fdc49a8509100107e62d4889d17aa1a8c0fc8a2484bf0514033425d89b6006212cc0831045095e0a283d4849b09bc019421d8e7e1f3407584bf036a03cc23d90a0836b12fc44e418588b636020b8c22d08b60c1425f89c117b622440a283bd277e135c672831a822b087407b406b88b605c2009c115002601ac11b8115097201ac0b480130152055484f81470fae30ec7e5884f10a2029c0c28375036a0a140bb8de10ecd091e18291d906b5045603581151582004c53e8e21149504560358013022a07dc5578c2f1491045608a87d7002601ac7528c391f96214426e818586ee0c2c4f48184847b0bb430b41158132004c0358ea5028e427c11e811526262cac558423d950a2a2c79d8a7a84731754352904e846f07dc413423588f602340c3c18702921ff2035cfc900d508b639e92a8843b05145ed4217a26605b2035c62f009a0eba009c0131d1e1a94035420b99ca1fea009c20b002501b613b806c80d73a3c1fb8d550fc212ec035840b0bb5082e6aa8d608027082c0a3801284171f5c2038d55280e01b440e889d00c601941948cd880ff0b0c03f85d10bf62fe20f3c22106dd07963c4800102c61e3c30a879083c3079412a8a32808b011403d8bd50fbe1a84453873d186901165ea87df114e0784608882705d6011405441e18e6212fc34e8b7f0159077625285388217007c186843110be0884085835a83ab1cf426a86c083a730c40b441cb88f61eaa0dec3eb01563ea411f80190292351a0c3c1450302322c0a5418189161d2c3d2417b88f64cca0abc847290a1702092c8510e96052c1e0411784ce4a9c11f851326f503f6252823e800f001c09a40f3a5a2285400c845b09b614e2075c4a50af6285404f40ab8e8a200c05540e98f4a03a423d806681c7116c29940c98b160ba46ac86831ef635dc67e828901f21c7a057c005104d02ae25287a4814b019c0a28532813f073422d808f894a135c29c408987da0fbc605407188f614e202fc1450119017604c838514a9005e255844d170d0036006804d002e18bc1d7401782ee2e84435400d8622026425c8163026e000403d8103014e02d40b687e906f21e0400b800d13b205dc0b4847119324d4c103820b046a111c07980c8801b000405c800d0bb61774226862f1bc605a200bc16d013201ec00081370972031c01d89d9001a2e1c42780e701c628b400b875c8077040c3c087e9016a029c0bb847119324d4c103820b005f08d4092844701e5005e4f4806300c208040f081850325004619b886c801b198c09b81031ab202e2004c23f077900063d78003005e00042e480b9001202b4081809913b205540b6800d1ac2212c4298d5501523d640ee8826801b276434e88610b3a188c506904921ba009a004c7af000600bc00085c9017204dc08187b5001202d4008801700f61cc43d9833502c600ec0dd8827001a198c25f86c903c900364ec8155001a227201dc7af000600bc00085c9017204dc08180090022005c4ec81550d5a01ec3f487310f660cd401d84bf113a003441390a107f212dc2bf854709ea13e402e824f0f29017618283c30292052c00c821d05c9003603d87e90e6202d42c586eb02c606b475b82f905ee02a474784b70afe08ac2a38c99088e1fdc27a800d0bde1e544ab891b04b215cc723821680771ebc00180010b9202e409b81030f6a002405a858b0022005c03d87e90e62058c3648b9305ce00ec44e805d104e079417c82f70ce2137c2da822b088d01768508935096e15fc2a3851d003e1d044a5403b82c6198c35081e5121e209c09590a10779005e3d78003005e00042e480b90012004439e885f1dc227443ac84b7095a)))) (q (q (q (ReplayFast.packedGroup 6 0x194c752881302ba0cfc435406f8016004c5488aa715520dac55740458ff20762021c07700061f1c037800300ee1f1c0c390a107aa116c0228043180609b40929226808742841df826700862272022c7c7030e428402282cf04ce122c1b240498f8e061c024806f89ee11ec11a8a1508b501262d0830521420f541de83c108b610f4133801900ce129428a805e808b020c29980438a2a019a001c00b0026074406a813700ee002c0098003015a05a40aa81630fae010c35c86650b1a012406880a9014601ec0078045172608c403740a381aa002c0b48013015a010c332858d014601da068c0ad0b1a05a433286b9026e0bf4068807b001e1cc40228b93052e209c09583f71e550346056858d02d21994051c7d71ac63b82024c58d0cca1ae409b815502c6048c9a184a31aee3b842de890f076a18fc118807b001e028c37884fd09fe1cc43c885cd04a216ca021c0d500ee002c009800302aa0584024882703ee209c09b80ad02d2058c068807b001e1cc43c8825b04aa05cc76e80430c26140c33b8d29014d010e0b980d100f602b40b4884705f20e6c0218627089e218482485ed070d010e33b804282e71ad40f0828481a3217c333873d030901260b080d5026e01dc0058013000602b40b4816302e602a40ef807b001e034439880b5050a01242c58fab0bd21e3c2608b79047a367c4a686770a0105ce0b080d5026e01dc0058013000602b43eb83f7126a198c28a84f700ce197c0ff822d06b201ec00780d103761cc43c780b50a922de4679416181aa002c0f9882703ee035409b8013015a07cc1358f7b104e01dc091819d001605540b187d7062205b443781b322de3334770814d094602d414281611432162c07c817283e701dc06a8123002602b40aa81f30152447c0b6820d00f6199c0f78d15014d07ce00582ff02ea1a320f2ca6711922b4a037c58d0c7e01bc27f823d120101be2c6806e81ab002c00981d101a9077e0ef866681a3113c4309049060a44043a08105029603440358633087646fa068c0d11126080a0f0c44f10c2360408290490fae182430184e3070e1d7c19181ff0d2222720efc73d10be4aa422d822103be338c38981e31b5a091a0a6c14d0d09076642e88ec830b07f40c2406f8b7a01bc48741738b6a23bc2df414784ca116a045c7dd21261a42041c4f700e101de005814711f605cc0aa810300ee05cc040800102060554041808b02da0b4c0ec8820811705cc0ce800b02d2040c0aa816d05a63cc40534083801605cc0408001002602b4081816902aa051c05a828503c2022c41380830832206c053408b9d1a025c331808a83c333d40b641d98ada047c02690ff01bd06ae5608af7273629b20d0cabb0c322b020b9c00b002605cc55d8ac1158e34dc3c28a6482e7002c00981731a2e294c1718f3e82e72b446178a4c81ab020c43540d19d1a034428a8bda80470764435400b8016035401140458b1a04dc398800102c60784423867105ee0be40f24023808a002c01180d58f8e229c06a40238046002c60888a70fae08140098abb0b1a05cc5618ac518f22a9ca648a7c8047002c45387d7040a05cc60881f300461634753860f035616140e7883f26720ad400c8dd9034106aea1a81aa83e7002c0b9801315a606e69cd8a66808b002c4538137008a1cea0dac73100ad05ce45387d702831cf43a88ee081ab31e4608873f173a225c6d18bd5097e0a3c14c92410f5639e428c405b8292136c299402398f2002e011805b02aa040c06a876d02e61f3439f800b03260a2c88092cd0b52161c9df814082e71db403b40d580b6055409180d500f605cc10b80a882e7016c06a815502e61f3439f82750306209a0b9c05b01aa01ec0918103021304dc07bd23502d9035601180f702e60422005c8611b0216a40fc800b1b1d016e011805b0eda03540dc93131d4a06d20dcc02300b60bf408f811505c606d61a28ac3269a29ba08acac714e62c0c1c0834480b70354011811502e606d498981d900b62cac9be41b581aa07d408a41738e7e1f34314904109aa217412588030de62d5414384b70a32243208ac0d5004604244379493068a0c52084c62909aa1cf442e91a713a216a404381091221035601180d50f9a1cfc08a827505164b340a08cdf244e44042c3880e828308743e68629028238046e98bd50d4616a4706884d0179050639f90a107f612dc4a5801b267d0356171802301aa0c1408f814102e32cac18a4141868a2c0a08fc4d519c649fa06ac86f01ee03540a089cc81ab03dc959811f0732008c0098ac7136e2c2456b916115422c0c545873105d20ce4423827f0b1a12fc26480d481ef008c314824b16aa12dc18690a101ed047e01183f705fe03dc5c1811f02832cac54e8a6f0f0a456a08fcaa114e64b0c58140f789aa1cf442e88df0579008e011808385c605540b6837f014d01de03d80010281008e01186eb00260a440aa80ad016a162c03b88270832020c0b9807b01ee07d405483c705d6047c6898eb7143a09fc09984e48107055408180010102020c061807a8107055441384190206020400080b5002602b40b1873d032605c4952816d21da0b4c0a9882108a206541e48dff0a9a020a03bc013052202b405a858b020605540b180230dd6220403b87890f9a1cfc10e811504ea1b2403d816d045602a414587ed05a6) (ReplayFast.packedGroup 6 0x2e45da802681a704140fb882702d202e40698f1f00a2378c0b940d381a6209a082c18b0356062c435861f1486292c9cd8a54804f0c14430859d220231743a08105004e1a3a0c7caa715624e6c5314173831e02540b98849031d062e0c584dc831f12e42268c5d1e3621443a0841f029627a410083ed0781062e0fb80d3030d00fe218830510c216748809049051a1d04082806b0cae00fc6eb863281a7167425c862506ee0e448ae8e5718ba2f7c42884d101a6107a0c3cab11192298a0b9cc39137225dc0a293d282cb10c468240338e8a1134255805b011e3edc00c823f1ff600ca0b0c001166d01d6218830523660eec6e3809108f100ce136837b09162d1a00ac74510ba46cc00a877d07060e5c8cf823f0065000e001807482bb000c2ad4069800601a20a1c003044d050600182088267000c0d140cb8006032a060c003018102e600180b88263000c565412b80062a3a06fc00314b903760018ada81a3000c58840cf80062c1a05dc00315d102ce0018a76815f000c05480af0171026e459809a815700a41de8969047e18cc25282ce813712ac264909a809f22cc3fe8835106e15f4027409781560fd2045c00315962ae495a815c81071e9c3e58837055e0b8203bc7450ff21e9c2c281cf107220c47c8406d80660062029c16502ce0c72010c1c10041013e16e80188077074c05640378006090201ac00302d240dc05c4029828a2efc0c34023889e1324314858527de1c9429988b327e100861f78082802305240d48f4b0399000e03b802300da000c0118401004238040d08011015a008c00180210b1a100470086630e7e1f340e8820e8043004401180ad02da008409181370052026c081923500f6259c34280b5050a47ac2c58cf7014d00a600880ad0b1a05a43328029104e04dc0b680210246058c35c8037020600ec657813302621cdc39c863f099e13f41568034806f000c2a780228053004405681690046025c01480370256034401dc665145d00de17f800308022fd431c845f1791004601180030a9e0042011c003006e008c01d816d0042048c09b804f020648d40c7403b83a2000c01d8037828600da01dc023046e008c0108123005202ec0108023024605a405480ad026e00ec22780530042008c0918169015202b409b803b089e094a029c029019e000a01dc2e90cca163435c8f7b1aee3b042dd83b5005500a600188a90fae037a011c00300222d4c0e880230043000c01d802105fa0e2401480031152022c5db80b3081215142ac4029800610044548e930ec90086001803b16a6014c01d809b0152000c45487d701be209c1758021026e05040144053800600ec45487d701be3e7c06e803b00062d4c00188a90fae037c0a080528043000c4548b9d0e0a00845a64053a676298c1af80531561037601d800311520374001803b15f22d4c00188a90fae037ca19809b15a2163478681418fae000c454814081bf37b4001404f96a6000a01dc00301be013c1c481fd0076047e2d483868077004406f803b00063b0c063806d016a164c0b480ad23d6336a01dc011023e04dc00080df0006013c0fe8ec3018e0e240b6810308b6360c1c3807b045632649a982330075047e00880df0006013c0ff81fd1d86031c1c482fd08021cfc700806d0cc61a4405681dd0b1a05848f585bc81bf004401b8081000204dc0b980b503260c1408f80df207201ea0b9c011006e04dc000808102d2000c0c9897d060a076409580df17de093c3328a33031e02b2092d053014d02ee00880b5015a05a47c980f5014d026e00188a90c5a1f7c5bb869118c1020e11f8478806f1cfc3e68011024a064c01b8245031500de3e6800301061a4427b81848023000c0b98011035e1004027838903fa07fc04d803708b61a440368d83070e380405d8b02806f00440018173035e3b0c063807715f600dc0368ad6802305cc03b8003002206bc761804f071203940fe81ff03be116c3488d83070e0234299856128ae39bc5e6941283bf05cc0018011035e3b0c063807703a2077c433878519ba299a0efca5315a21c0c53641dd800610043e6873f1c02452c20485370ab106be03b801103a206ba0ecc00312fa0c1406f814502922f6c0c586910a26142c13082630032052c26581f0835f01bc435416180060fc42188dd325b50046036812500ee000c026806f097200442ce816082e701dc7488173008503460018401012e034417f845f077a03940a2926917b61a440c541a18d2207fc37941858e7e045c252857a82e705cc036c40700061004036889c82e73a4403b8003024a05cc008cdb30132003400841738b3a013403b84b902c3189411c412588ce000a06fc0030862472206ac44f0c660774299814900310346001840105fe2f243448c5881470d34167408380060fc4041944d04ae116a041c00307e22274a26805f091612943ce830d047e472203bc9d9000501be80b83208093132413b40258a6a1462009cf05035e211a005c2ff02ea1a2a001c00300260354056800b004a05a2021c1d110d5009635c8665004a029a001c00300ee002c021804903ea07dc41380770006010c02481f500163a9403784dd089e218460b406f80921cfc3e380df0916243437940438006002c02181f5046e004c001804303ea002c752806f034221aa037c0770006010c0fa800b00de)) (q (ReplayFast.packedGroup 6 0x2240b6822b00ea0244106804a812300e401f805f0b3a188c044812310c232d4218859d0c460ddc58c8e23206a45345b5801880eb167431180a9030201d4091914d05d2083415c80bc80eb16743118ed521ba40d418683d50782478c1338c0a80bf00e4057403f807205a404880ad007e0a1405a80b90012040c02f80a8807f002401c819302d202e404880ad007e01d481b83c501a2172461840d190ba41040ea8fb7086a374a00ac01504da092203ac0090072064c04880ad019605a405c9037078a01d2048c099007f00e40b48009020602a40b180b900f61fb40b6822b032600fc05a828500be02b478c84471c120a242b884b90a06157435b823d1726211c09b872f0c92048c03786630cd2195c22681191ce214ca037c0390172050444283c50f5e16940b2403f801200e40c9816d00f6032c0b480a9017200fc056867900de0cd4174820d025e222419c83c5082a11dc23a8dc7022501be0b480b90cf2032c0918d0900e900fe0048039032605b403d80cb015200fc091812f05d2083419c8415007202e40048377097240d41a1866311120f141df809108e900fe2ce8009007205a405c8305086221840c085c91bc600fc82493cb2192189421c405f8cf21be201cc03902562e8400480d1007300e402f800900de2a2c54083210f0a034c04c816080df2e8401cc16100be0264004803880bf01bc0d585ab030a06ac0b088690f0a0264521805f14cd06ae0b08009151606140d58a58830b058402481848357017c04c8ad681a3034469e80b282531cf4094418580de0584435809903a10586037817102c1045e1f681171ba601aa02fc58d00bd060643083050b3a305a0b9c2891fda43e42a9416180122c0c0b08a8a811f016c0478018817b018413387d126c202f20b0cba1068904ce0048133150e0cfc1894071889e01c2099c2d500de00241a241198e7e10c41828b4904ce04343e78521097611ec1518546821b097c9e94009801203b619090170c5602a2069cee914fd033e1dd841b22fa0524254814a810b1f143fe88388047133470d400981a60024011831f01d9017e3378d1c8013017c00485850c5213548ca405f8046002406780b900be066c3ad808480bf033c011805f01a603b605c80ad0cde02d410980a880bf002402f8021004503764648a64819f03b406780dd150d04163c18a42819f00243ad80ed0046033c07681330012008c076875b030221a43c18c5514c9033e0678ad318aa2b0a010c08b004103b6004875b00be008c082808b20fe002404580ec820b1d6c010907f004203b63ad81ab02090086026802b0c521d6c2c288b309e20d1c268815d00320b74010408b837e22cc2c286db1abd017e057805f010f033c43487830165017e02f8a8710d21e0c52f405f800a061a015c6290b0a22cc8138723038237644bb80ec80470024011802b01520434024808b00be02d40aa80a7010e05246b98123060a06ec7a581cd01410436057802b80460024024802a8143052426d873d00b60c6c425849f1372441403bc7c500ed017e652873d0b0a0284086805e8143212c626811880bf1614652873d009a43fc4dc81730526019c0a2805f014214ca08cc84b0752116a086c2930399028626b851a8117012404581bf09b610d40a48011034a0c34182810c811722cc65280a10382022a050c8b3194a01b4045c977106a20dc2c1882e80db22cc26383ef027a0282015c099063d008e00480d30116008c05c8163015201ec056802b02aa01b405a858b0232048c0b083050e7e1f1401480eb20d206ec00c8f4b267e073422d805a80db008c05c802b02aa02a40458009030a0582015c0d3004601ec054808b001201b400780ad01d202d4036813700a200ac05341a1896e12b48be93d302ca05149a0814a83170ba40a8402b8b161cc45c98fb51a0e1e3c17682ef0a5a120c0154131910a1e3c33186508047034c0118a7f035e008c543818b01bb068453e402381a6037401181b920fd008e069802315a60f3c52a402381ba008c098939b0165008e00480dd10d21e0c53283dd199e008a0dcc181035721a48419174830b1f14014873f0992113c29982cf0cc607342458267061a20041e2888902650376069818b063d01b639f87c5005203ac11f806d267e1ff422d805b095e02ee0c281cc811702bc04580d3035602ec06e418f916616143e2804f1b9a06fc26d82df031d06ae0d58a7f035f420c54041ab800a0a9a0c7c1cd0e51022e409818b031e022c095418f801218a42c2818b09924b9c0c78a7d14f6068e20c8be108a6198c1a441a1a736297a0c7c18b000a063a0c5c00901d322cc26493ef01d2131c4bb40e9916613249f78dcd05be0732069c75b0011013e3e2804e8013062c0b480a90172034c05686790012089201ac035015900260c580b902d2034c056800902e603a205dd0830175062e069804282e703fc4f48f6281a70264004c0d303ee05cc05c80a902d202b433c8225015a05a405c81d101d205a405c8679104e058c87c8c3111120f141f18008830306e455d417382e62bdc4648a6c82e7034c79f81e4820b232453340e980a230c2004c8130f121c04295852f0df616ec35a85890b1a0022036c029267e1e9c3d280e9030209b425283ef00d9002601482cf09161294186800881a7041405c80a901a6055478f8160804f) (ReplayFast.packedGroup 6 0x2f605e802b10d21e0c26486290b0a299453183cd034502f601580b7017621a43c18a6314ce29948238a6c8177005c05840b795622b0c98386f715ed02c604584dc815f001400d83fd0dce48240ad84c702d607f407140a9889e1cfc01b409d800a0bf41c48e9301521b9a015c02b013a21ac4348e4b06cd02a600284bb00ca1f3c2a183b8814b001425d844d0a42196a04ec02b09ba1d6c18f4063800a1c841c4804d013a018c1ff818d133a12b45e684cb09d90276002804d0e4222cc4bb86e7039e373425b82dd09da0444709406f800a0bf41c48e930dce12ec4bb8c390b0211aa023c047000a22cc1c480630382131c4ce813d1799011e002804d00de1c8445989770dce37340e784af096e0b7402385470abe2042029c13b009a0474002804d07120ff43739209031a1d0425684f3013a014c3ab406f800a0e2485a845b0e7e071c08889b91b02019c25683fd257251aa01cc00507120bf42268038805721a40548005014a022c02680430c5200ac2c2804f068e13cc037815d095a1d540bc92d324ad029643480a50153022c43580270efe0d82052c0e90086022e00283910ec60dda011c00507123aec002873f0b520e244308629196a01341d98807095a008c2ff84eb074214347e68711179a501203ac00505fa21841c4805b0dce01942e38bc7020e0714632406f916618a42c28dcd039e13c416e8e12809f022c0274061800a0bf443083891d761f9c2d4922080bf00140e3806680b700141c482fd00c20ffc946872c80a720cc16b4041800a0ccc2a28564807f00142ce82fd07123a4c37389770976363c1c340399d2625dc37385210cb900de9ba80048067001431780c4804f2b4c30e8a54803b001422788610c5232d44038286801b148431d4009862200160068039015217640048039020602e4006819b02aa02a4002802702da064c1698099015a00d459b8c55130611643d785c9082a069c04b84db060a1cf400e8fb70292069499f83c30082116c3d084ad0ef5009e01c800d02aa02a405c80050ec2048c0ce82a4803b2ca41b88c83039a116c04740138cf205a2002c00d02c202e405481550336009c0b0800d015217640b080a9003a00140568037104e004c05a803302c2007403d80a9001a02b401b88270012040c3f680b902aa066c7b98163110e0a247f687af0b92205c40a80eb0e7e4ccc27a89830cea130c36785548067058405c800d02aa01ec004810305a202d43f6819b0152058c87d8fed0aba111c11e81ad0e6a1aca009c305015a02e4006819b02aa02a40048887191231542e486630992113c019848b0a7100160b08009020601ec00e8005016a02bc11585b1001a055405480b90dd6002459b8c890f5e1724331873f0026380c029844d01d6023c0f7805b242619142d0401381720024081800d02aa02a459b87bb19120b443f6819b02c617dc2a9855d0d92164c4ac8447047a0c5c00991670c423fa2002c161001a055405480b90012001459b882703021722019c73f0992012c06a806b165207ec745402d9a2e295200ec00d026602e4054815503360074013c123033a2dec053401d826602e4006819b006a00340aa80a9003a0dd4053401d82d202e4006819b015200dc41380270012040c0b480b9001a066c0aa80a9050a22243318659014e00b459b400d81da002401c81030152058c05c800d0e7a007402f8399006602d436480b7015a1c3c09b803f02460ba487c8006807f00e43648074806700e400e800d006600fa003c7890cde16343b090e90f761ef42b78577108e169c481890f0c7e3edc246817f000e23aa019c85d0e7a02e404c862909aa02b48d387790cde16a46a083a6803b00e405b80ad02da00cc05a800d0012007402f81030152029436886cf0162048c174843f00dd02c639e885f060a10c402680b1044612147fc40b1834210c4182873d083a033c7058756814b00e401980b5016e02b42c5803f001a002400e805f073204dc08180a902c602e46ac86630d061a041448ddb0a0615741e288fd0176048c17480a51aee3dec2dc85c501f202c419d8189027102ee39e885f086206840b2819913d212140858e0b0ebd02de04c800c80df058c03780b8814b356434080c8806700fc024800c803b003401f805f006602448be801d01d6025c11f80bb03310076048917d0fa23a140e681c1028a00740be4091895e1cfc3e7847b01d603ca044d17d021a099c0b2401b895e0222006c0090072040c03d822b01520034056801b016a1fb40b180b9088e0a2487c8fed0aba24ec2538fb5014d00761ea8eb1003a02dc4b4808e81131f3c078407189921cfc02580650af61f4424584a5047e045a00dc0090072040c03d805f001a02b401f80a9017218a403880890246006c2e490e88113163405c82e921f2211c3998735017219bc2c68163028243a41f187bb019a157449d81568037002439f8431220216a46418dd3267e4b341f7801a80eb02e43378141078a42a48d94071801200e408187ed0172113c26480710b9204dc398813080e3012c03880fd0af501c6227804b07da02f2037c1730b65012e22784c9039a01c4052400d8072002401f80a9009602d40b6800d0072029c057807b015201bc0c5812280df12e4317873f086201bc3318b870bba039c81a933e809700e4004807b007e040c311859d00be))) (q (q (ReplayFast.packedGroup 6 0x30406f88b301f246cc2fa80e5027500ce0a8816c8063009c0b1402d804e02e2015c66f00de2212013c02b1d2200b4013402b804e00ac08382e3005b04fc435402b8132009e015802d05c621ac0188075004e1874082402b805a00c40158037008602c40108195006621aa058c02b0182037c008806d12ee02fc343811b08b6052c059406d838201b2021c02d0066010a016c031006e00b4171875b0161035e22680da80bb03840b08dfc805b00c401b875b011600b474880b08083067c069403f807e0102018c03110d20b8c019c1011d2100c6434802b022e035c0198e9105c600c4078403390d20b8c43481170b620d7401580df022a013474881870862017443380331b65035e01582e301ae04a474840d780560d7406f80c10216038c74881610862070c8d9816501b201f49d580d6822f21a41ae802b01be3a441718119018225dc07181611871041e01580c110be03e408c815b023e09c45f940f181be030442f80f9086204640ad8173004a2fcc8b1808d212a4b5c1398473077e06440a740cd90be1cf43fc8445022213843b94071819e116c110813c80971cfc06f8071009603341338c09165103b622d82290279020e39f847b0f9e05ec50a82cf0a0a052a03fc11d01be04341dd814527f90176430802b01be030407c811902b6041c0cb80f101da00940c3805d02c2463c04681930b3a01fc06581ea80531f1439f90690052014c04180d50c660b3c29b811c81571674311815700b9009603280ab022d007e39f80a9220216a42c3801f21ae009450a410180560304183815a81bb00a401e80412366025206dc12f0bb503660158185018205cc07c843123660c0403e835080a7014c06680d8811f1d140c280df010e06840478e51039a037411f40d981be00a406c8052802310d400840b381be25a40738532810f030422d826f07aa374c28887fb047d00c601580df03121d1442f80db04de0884043820b020202cc1c740158e8a03040188777002906263a2885d0b3a062406d40ed81da07920b8c0c102e210d41264185886609b40c2412f8a42145c09780ab00cd00160d880048017002c002407f80fe00120d2c5430009068e2b28004834306f4002419b8aa200120ccc3ad0009036e06d8004832f171c002419385ae00120c6cd350009062e243800480f301e40024189900a00120c3c6e70009061645f800482b7056c0024181860600120bec18d000905e6193800482e70c240024171872600120b5c1c7000905863b1800482bb4ae40024157a19600120a6c1e90009051e9258004827f075c002413d8dde0012004c00907cd04eea358004827347140024133a4d20012097d26d000904ae9048004824f0ff4002411f9d76001208ed0b7000904668438004822f42e400241159d260012089ce6b000904366a3800482172f240024107978e001207cc38900090386070800481e70bf400240f186560012071c32d0009037e17f8004819b0fcc00240c187d60012059c323000902ae0ff8004811b07f40024083800a113c06082ff0e7e00a48348083100218cc3d082ce80830014020845b1a6901d6533878315a5014e0e6800505fe00a4020845b011a023c23d840280830014014826f07aa1d3485b87c9039500fe04a803d800a113c1f582ff015500b60298099005900de72580df160500ae01582e3000a00fc015835d008202cc7488cef1d7603b401b873d03ae01d4433803d0f0a0334337870f19d233cc53880c709462eac0ad40cd8e7a116c066407580563a4401b876d00e900de015803f19de1044020803701c503b65338385149900de002802b06ba3a440208ebb07661d042d4803680eb0014015803f1d220134020835d0196016c37380ed0e7a01d409d84b71e8101d6002873d1d7601d42d4834e81db01040e8802b007e257a06fce4b2331037640184a513e10106002802b06ba013474882fd1d261b9c019804080bb167425a4033800a1a6c3178099066615fc1be803321ba39ec0fe846d06110106015803f008236cc04c88671c9601745374041800a0d7474882fd1d261b9c020800c807f00fc748802a81a72c5c002403f80560b8c06e80b7007e014c06e803f00560d7406940dd81ba0b8c01540b381be0e1405940dd80563a4403180dc81cf135c12e40e3832a219a06ec02b1d2200b40158e91007f0014015835d007e3aec08f40d3819e034604380e6819f1cf406640a3800a217422784c90d0a0edc96986090916028a037c7af00dd0336002885f1b010316002873d10be031422d822103fa23b471283628193053400240c59012001205fc5cb0009027e0028389028e360a043c85f03cd00ae002802b010e027a05ec0050e7a2d9a05dc1cd09b604fa00cc0050e7a2d9c4dc8067098e001439e8b671372019c0e088b3035204f4652801905ba36f205bc00507121cf40f189b9024d027e0f4886a810f0264015406f8b1a083a016c06f00a500ae043802b01760d14015c02d0056027c5588ac3016e0f343ad8f7315a5027e016802b013e03740c3939b1caa299a04fc02d013e061c1e8939b0eb629b204fc02b01b900b6016809f017705c4581409f805a00ac5958114805b02ec015809f158600b4569409f90d21e0c05e80bb1c99021600285850e7e1f1400d8111038e02fc3ac84ad00ce07f495c845b013e065c00c88310109) (ReplayFast.packedGroup 6 0x177c03d822b02da001400b80ad0cde163400a81230fda00640c28dd9014e0db4007802702da08341158d1b0ed612f49fb833c8033009c007802d00621eec3de8123041a1fb4413826b1112211c1eb87330aa61dac4a1822e802f1cfc25c862f0eae3444742914d01c2177200ac02d0002009c002800d002a172401480f901e618bc08a804d030e01942bf837d0d360ee405584390936023473d846d02e50056013802d001e0014006807b0fda112404e80ad02da08ac3378015016a1b2487488890f7a1eec78c8012802b02740114005804e003c03d8019026e001407b8122800b0064006801701f200540608119004a00140ad4015804e00b4007800d002e006409b807b0e6202b400a80b50b161fb420288268033003c013807b001a005405a8017015a05b4115801d0002006c00b80af030e006402d804d03161c3438884f2803b048c04a820d003a03b40c6401d804e003c016803102461fb4413826b084e0d043b5842501f6178c10a4019824e1cfc07c815b030e04ac044811f121a122c0ae4015804e00740918015026e003c01380f6802b009c00e8123009605b4106812100290036007802d004e00c403d87ed089205a400686b90cd2378c3d787b10f7a1eec0b6822b11123c6400980ad0346029c05a81770b261b1c2238bef147218fc7df89c2802700c42c6890f02b20024096839d04750036013802d0062003c0b484490026048c00680ad0cf2008400c80b5050a47ac444888520da1ef482981b68043000401680270b92036a00cc0270002113c0068013024601ec0b6820d014e0db400a81850c660354041805f02de00f407e82ce802b009c0598122801b009c009812300f6029c00680b5050a05dc07a85eb108a00ca006c001004e113425c807b001a18941bb816d0336395c1068e850391004e0008027005a032c0b4805b030e004c0568679002a02d48f58141078a342c0ad4015804e00040168169015a19e405485c91109004e013800f096e01ec3f6844d014a003429080a702ee05b411587af0f9e02d42ed881f026e031c16484711932081c119802e801f00040138102800300b40138013015a000401c8020800300b4013800f017a00640e68013002a055439e89b900ce00dc01c8001110e43c41e28827028a00f40508139093a01e201cc019002a01dc0074037801e02f439e89b900ce006400a885f019a024c62680bb04fa36140269072803300b40138013002a05540348001007500560138015016a00643648013015a00e40928122803300dc00c800e807300dc05b800e806f009c0168013015a05a4007873d0cc20056013802d002602b401b90e9004e003c05e87af00a203fc3fc8045002a202a01bc0c9001d00d6013802d0b4e02b2014d0e90159004e04c800e8023009c1428169014e05dc693400f804e00b40078011015a004c01480b50042009c01680310e7e1e2436481550cde163440989b902d6019c0a98f7321d20f7c38085250c7d00a6013802d001e0044056802100521f1400f873f002626e4343816b023a019c0ba817c804300048744013805a009c00780130002378c0b480630246008405a86c9002204940564021804e00b400780130002378c0b480210051004e0148011001e1cfc3e28013006a1ff46e78170806b22cc1554029804e00b40078011015a19bc0a1802d004e00440078029000201546f1826b00c605a2014c027001e00440148013016a1b24056858d00c6048c053819519ed00a6013800f002202b42c6807b005204dc398806100ad00a6027800f0022004e013802d015a19bc08884a303a234ca008c02d004e003c78f80011bc61d6c0b4400f804e01ec00980b5005200d4056858b0022055402981370002003c01b8027005a00c43988155015a037c1cc8123110a2e4c340868305e6221c3c883c507be093c2818211243900de013802d002600a401a801102aa014c09b8001001e01ec3988037007200f421d878f110a039c27a866302620c6c427845b028a02344b0403d823a04340a280e50266019a01cc5850fb212bc25b868721ae42ac73d806a806f009c06d81688023009c0098035005200e4000802701b605a401380370246030405680df016a029c008819501ea01b467e8977017e1ad4343811b00d500e601480c101b900d601484b900ba035a014c02d004e209c0148155079a00e4021803502da02140d94039804e209c01481551e3e010a014c027002602d401c80ad0b1601ec01481370002036c0b48047036900e6013816d104e01ec01c809a805300a439f8013031e00b401380b5015a162c0b491eb168500a63e2873f002600e4226809502260664259848b1a22452a009c02d004e01ec227803d007e00a409b80010e62022c056888500ea004a01fc027007a05544138043004e00f40aa88270152060a01ec027007e02e401e80e28173009c01f80b901c7000406d80e902d1036e013802d01b330c405640b9804e209c0b6807b0152026e091826b03b500fe013809b02d2029c013802d007201ec05c803f026e00040078885005a00c43988399089219fc33e88870f2209ec00440b9804e05b4091836d00f60834059c82704d64caa058c02d00621a04341855280a7009c029806880eb009c01684c9089e014c09b8001001e04c2037c1551caa209a021c027005a0004878403780a6)) (q (ReplayFast.packedGroup 5 0x48c4138885002a05b4056867902d2012400980b4801b00b40038027001a005e00a8028801b001400180010e7a003442f80f3045a116c046822103da09a47bb400d804e00b4413816d002e03e40aa80a708320f340064017800e00b401380170052000c067859d01a1005e003802d004e209c00b800301e6027a00bd0f102a900460028027026d001e002802d0002009c2e44005804e00b40018031001e00441cc816d0e8a005c0aa82d3003202d400d86c9000a048c0ce886f02be359400a80ad006a19bc7f68fb7121e15dc003817f12060bd409a401b8006005c00880df00e2006c3e78e85023a01fc0a2896907aa051c601845b0f3a0b3a00dc0030022025c0a480df0e8a3b840b58759096e12b4033808d00fe116c02040198006009c01680170022037c342927f031204f413780ad0442087c884921c802f009c001801b0032048c00b80b5014e04fc6a9401b8006009c0168019002e004406080df010e068404787af0f9e3a140b4807f028a10d411f83d5021e129406984d9138a036200cc003002e0044060885f01f246cc03e8bf2802f000c00880c101be49fc70f818905f605e2008c011002a009c0168003015a19bc2c68745029a436200ac099000500460018027002200140918827014602d4013816d002703bc05340118022009c001802d0e8a026405681d10055004601381690006009c01687450132032433080ac800b009c01680030e8a026406280ad0b1a19bc09f90d88007009c007807b0006048c0b6820d000a21bc11581550fda352c655400d804e003c73b81548007009c007800502aa01ec3f680c30002009c0168031001e003405680030dd601ec3f6800502aa1ebc2e487bd02da08ac1698011016a162c00980150cde1b247b9882307c218fc2a58258802b009c04880eb037601fa009c027005a00c4007815505a6209c0a183cd08321a0c058890904b2114422a807304350046000802d004e17243d780a9003e01ba006c00f004e000c03d87ed000a05540b689a5004e000401684b90c5e1ebc2e481a51a22055c1dc4003801e009c03d800d045600b40138169000a02b40018c310002003c0138031005a01ec002815505a202b40b487ed0f5e17243dd801f016a0a148f580590aba24ec7fe913c801b003c013807b0fda00140aa816d04560b4c40f8001004e003c01680a702da12e40b481550f5e172486b8d11030200444418ef8800b009c007807b002a048c0848027005a003c00a8123000a003403d87ed0892005c056866f02da08ac00c80b50d9243a468d88890f7a1eec39a80128033009c0168005001a005c05690e9005a003c013800d0c52) (ReplayFast.packedGroup 2 0x138007005a005c008802d004e00140078007000205540068ddb002a0f14878800b104d00060008005004e00b40188011001e001c00a80ad00060e6422480811bb635648718fed02ce002413d82810f261e4439b88210a9625242b94003805a001c0138003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473924 : (runProg 6 (evenMask 217) (s2473924,get4 s2473924 0) p2473924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h76 h84 h100 h114 h116 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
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
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z892 u84 84),Z3974,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1520,Z2218⟩,⟨⟨(R u71 Z309 71),Z3158,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4053,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z512,Z3445,Z512,Z512⟩,⟨(R u121 Z1251 121),Z4153,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,(R u100 Z2049 100),Z2654⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2883 u64 64) u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3994,Z939,Z939⟩,(R u63 Z1543 63),(R Z2249 u36 36)⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4073,Z1110,Z1110⟩,Z1687,Z2369⟩,⟨⟨Z543,Z3521,Z543,Z543⟩,Z1301,(R u6 Z1909 6),Z2481⟩,⟨⟨(R u71 Z730 71),Z3918,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2098 121),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z4012,Z966,Z966⟩,(R Z1583 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z411 65),Z3318,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4094,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2389⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1949 70),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,(R Z1479 u125 125),(R (R Z2142 u58 58) u170 170),(R Z2778 u50 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3041 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,(R Z4033 u84 84),Z1032,Z1032⟩,Z1621,(R Z2328 u125 125)⟩,⟨⟨Z466,Z3378,Z466,Z466⟩,⟨(R Z1210 u84 84),Z4126,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u100 Z1826 100),(R Z2429 u127 127)⟩,⟨⟨(R u6 Z648 6),Z3765,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,(R u71 Z1999 71),Z2594⟩,⟨⟨(R u65 Z826 65),Z3954,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,Z2172,(R u114 Z2796 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2854 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,(R Z3980 u76 76),Z903,Z903⟩,Z1526,Z2222⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1079 u150 150),Z4058,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1655 1),Z2356⟩,⟨⟨(R Z521 u76 76),Z3470,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u121 Z1258 121),Z4158,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1881,Z2464⟩,⟨⟨(R u7 Z700 7),(R Z3904 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1402,Z2064,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2888,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u84 84),Z3998,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u63 Z1549 63),(R u100 Z2254 100)⟩,⟨⟨(R u1 Z379 1),Z3305,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1720 100),Z2376⟩,⟨⟨(R Z553 u140 140),Z3546,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1312,(R u6 Z1920 6),Z2485⟩,⟨⟨Z745,Z3922,Z745,Z745⟩,Z1456,(R u121 Z2106 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z2936 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z975 u148 148),(R Z4018 u76 76),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,Z2304⟩,⟨⟨Z424,Z3322,Z424,Z424⟩,⟨Z1170,Z4099,Z1170,Z1170⟩,(R Z1770 u36 36),(R u63 Z2394 63)⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,Z1355,Z1958,(R u121 Z2529 121)⟩,⟨⟨(R Z791 u76 76),Z3942,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1483,Z2148,Z2782⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,(R Z4038 u84 84),Z1041,Z1041⟩,Z1627,Z2332⟩,⟨⟨(R Z473 u76 76),Z3385,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1220 57),Z4130,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R u100 Z1846 100) u116 116),(R Z2434 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3811,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,(R u71 Z2004 71),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z835 65),Z3960,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1506,(R (R Z2191 u59 59) u171 171),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2858 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z3984,Z911,Z911⟩,Z1531,Z2227⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3199,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4063,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z528,Z3488,Z528,Z528⟩,⟨Z1269,Z4163,Z1269,Z1269⟩,Z1889,Z2469⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1422 u76 76) u84 84),(R u57 Z2074 57),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2900,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z955,Z4004,Z955,Z955⟩,Z1561,Z2261⟩,⟨⟨(R Z391 u137 137),Z3309,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u114 Z1725 114),Z2380⟩,⟨⟨Z596,Z3560,Z596,Z596⟩,(R Z1320 u122 122),(R u6 Z1925 6),(R u57 Z2499 57)⟩,⟨⟨Z752,Z3928,Z752,Z752⟩,Z1462,Z2117,Z2755⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2943 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1008,(R Z4023 u76 76),Z1008,Z1008⟩,(R (R Z1609 u64 64) u160 160),Z2313⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨Z1178,Z4115,Z1178,Z1178⟩,(R u100 Z1777 100),(R u63 Z2401 63)⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1369,(R u7 Z1971 7),(R u114 Z2574 114)⟩,⟨⟨(R u1 Z802 1),(R Z3946 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2158,(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3085,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),(R Z4043 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,Z2336⟩,⟨⟨Z480,Z3415,Z480,Z480⟩,⟨(R u57 Z1229 57),Z4136,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R u100 Z1850 100) u116 116),Z2439⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,Z2025,Z2639⟩,⟨⟨Z847,Z3964,Z847,Z847⟩,Z1511,(R (R Z2196 u59 59) u171 171),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3988,Z921,Z921⟩,(R u63 Z1538 63),Z2235⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4068,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨Z534,Z3501,Z534,Z534⟩,(R (R Z1293 u58 58) u154 154),(R Z1900 u69 69),Z2473⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u57 Z2081 57),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2908 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z960,Z4008,Z960,Z960⟩,Z1566,Z2276⟩,⟨⟨(R u65 Z403 65),(R Z3313 u127 127),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u114 (R u100 Z1733 100) 114),(R u63 Z2385 63)⟩,⟨⟨(R Z604 u5 5),Z3632,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1941 70),(R u57 Z2506 57)⟩,⟨⟨Z761,Z3932,Z761,Z761⟩,Z1471,Z2130,Z2762⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3028 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,(R Z4028 u76 76),Z1019,Z1019⟩,(R (R Z1613 u64 64) u160 160),(R Z2323 u125 125)⟩,⟨⟨Z443,Z3372,Z443,Z443⟩,⟨Z1187,Z4120,Z1187,Z1187⟩,Z1784,Z2413⟩,⟨⟨(R u6 Z641 6),Z3726,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1373,(R u71 Z1991 71),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3950,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,(R Z2167 u122 122),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3100 u116 116) u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4048,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,Z2341⟩,⟨⟨Z490,Z3424,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4142,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1863,Z2450⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,(R u100 Z2042 100),(R Z2644 u116 116)⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1516,Z2203,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2844,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3975,Z898,Z898⟩,Z1522,Z2219⟩,⟨⟨(R u71 Z310 71),Z3178,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4054,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z513,Z3446,Z513,Z513⟩,⟨(R u121 Z1252 121),Z4154,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,Z2051,Z2656⟩⟩,⟨⟨⟨Z35,(R (R Z2884 u64 64) u184 184),Z35,Z35⟩,⟨Z942,Z3995,Z942,Z942⟩,(R u63 Z1544 63),Z2250⟩,⟨⟨(R u1 Z373 1),Z3302,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4074,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,Z2371⟩,⟨⟨(R Z550 u140 140),Z3522,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1306,(R u6 Z1912 6),Z2482⟩,⟨⟨(R u71 Z732 71),Z3919,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2100 121),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,(R (R Z4015 u76 76) u84 84),Z967,Z967⟩,(R Z1584 u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z412 65),Z3319,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1763,(R u63 Z2390 63)⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,Z1350,(R u70 Z1950 70),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R Z786 u76 76),Z3939,(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1480 u125 125),(R (R Z2143 u58 58) u170 170),(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3050 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,(R Z4034 u84 84),Z1035,Z1035⟩,Z1624,Z2329⟩,⟨⟨(R Z468 u76 76),Z3380,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1212 u84 84),Z4127,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u100 Z1827 100),(R Z2431 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3773,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u71 Z2000 71),Z2610⟩,⟨⟨(R u65 Z830 65),Z3957,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2179,(R u114 Z2797 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2855,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,(R Z3981 u84 84),Z905,Z905⟩,Z1528,Z2223⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),Z2357⟩,⟨⟨(R Z522 u76 76),Z3471,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1883,Z2466⟩,⟨⟨(R u7 Z701 7),(R Z3905 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,(R u57 Z2067 57),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2889,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u84 84),Z3999,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u63 Z1550 63),Z2255⟩,⟨⟨(R u1 Z382 1),Z3306,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1721 100),Z2377⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,(R Z1317 u122 122),(R u6 Z1921 6),Z2486⟩,⟨⟨Z746,Z3923,Z746,Z746⟩,Z1457,(R u121 Z2107 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 Z2937 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z976 u148 148),(R Z4019 u76 76),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1589,Z2307⟩,⟨⟨Z425,Z3323,Z425,Z425⟩,⟨Z1172,Z4100,Z1172,Z1172⟩,(R u100 Z1773 100),(R u63 Z2396 63)⟩,⟨⟨Z625,Z3663,Z625,Z625⟩,Z1356,(R u7 Z1962 7),(R u121 Z2531 121)⟩,⟨⟨Z792,(R Z3943 u76 76),Z792,Z792⟩,Z1484,Z2150,Z2783⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,(R Z4039 u84 84),Z1043,Z1043⟩,Z1628,Z2333⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4132,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1847 100),Z2435⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1382,Z2005,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z837 65),Z3961,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1508,(R (R Z2193 u59 59) u171 171),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3985,Z913,Z913⟩,Z1533,Z2229⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3200,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,⟨Z1275,Z4165,Z1275,Z1275⟩,Z1890,Z2470⟩,⟨⟨(R u71 Z717 71),Z3909,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1425 u76 76) u84 84),(R u57 Z2076 57),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z956,Z4005,Z956,Z956⟩,Z1562,(R u100 Z2263 100)⟩,⟨⟨(R u65 Z396 65),Z3310,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u114 Z1727 114),Z2381⟩,⟨⟨Z599,Z3583,Z599,Z599⟩,(R Z1321 u122 122),(R u70 Z1935 70),(R u57 Z2502 57)⟩,⟨⟨Z755,Z3929,Z755,Z755⟩,Z1465,Z2122,Z2756⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2944 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1011,(R Z4024 u76 76),Z1011,Z1011⟩,(R (R Z1610 u64 64) u160 160),Z2315⟩,⟨⟨Z437,Z3352,Z437,Z437⟩,⟨Z1181,Z4117,Z1181,Z1181⟩,(R u100 Z1778 100),Z2409⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,Z1370,(R u7 Z1976 7),(R u114 Z2577 114)⟩,⟨⟨(R u1 Z804 1),Z3947,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2161,Z2787⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3088,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),(R Z4044 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2337⟩,⟨⟨Z481,Z3417,Z481,Z481⟩,⟨(R u57 Z1231 57),Z4137,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R u100 Z1851 100) u116 116),Z2444⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R Z2033 u36 36),(R Z2641 u116 116)⟩,⟨⟨Z856,Z3967,Z856,Z856⟩,Z1512,Z2200,(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3989,Z924,Z924⟩,Z1539,Z2236⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4069,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1681 65),Z2366⟩,⟨⟨Z537,Z3505,Z537,Z537⟩,(R (R Z1294 u58 58) u154 154),(R Z1901 u69 69),Z2475⟩,⟨⟨(R u71 Z726 71),Z3913,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R u57 Z2083 57),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z4009,Z962,Z962⟩,Z1571,Z2280⟩,⟨⟨(R u65 Z405 65),(R Z3314 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u114 Z1736 114),Z2386⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1944 70),(R Z2511 u50 50)⟩,⟨⟨Z768,Z3933,Z768,Z768⟩,(R Z1476 u125 125),(R (R Z2138 u58 58) u170 170),Z2767⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3029 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,(R Z4029 u76 76),Z1022,Z1022⟩,Z1617,(R Z2325 u125 125)⟩,⟨⟨Z453,Z3373,Z453,Z453⟩,⟨Z1193,Z4121,Z1193,Z1193⟩,Z1786,Z2415⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1374,(R u71 Z1993 71),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R Z814 u145 145),Z3951,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1493,(R Z2168 u122 122),(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3101 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4049,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1638,Z2342⟩,⟨⟨Z493,Z3425,Z493,Z493⟩,⟨Z1237,Z4143,Z1237,Z1237⟩,Z1864,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u100 Z2043 100),(R Z2645 u116 116)⟩,⟨⟨(R u114 Z878 114),Z3971,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1517,Z2205,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2845,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z900,Z3976,Z900,Z900⟩,Z1523,Z2220⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨Z516,Z3447,Z516,Z516⟩,⟨(R u121 Z1255 121),Z4155,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1879,Z2462⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R u100 Z2054 100),Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2885 u64 64) u184 184),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z945 u84 84),Z3996,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1545,(R u100 Z2251 100)⟩,⟨⟨(R u1 Z376 1),Z3303,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4075,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,Z2372⟩,⟨⟨(R Z551 u140 140),Z3524,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1307,(R u6 Z1915 6),Z2483⟩,⟨⟨Z735,Z3920,Z735,Z735⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2102 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z972 u148 148),(R Z4016 u76 76),(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1585 u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z417,Z3320,Z417,Z417⟩,⟨Z1164,Z4097,Z1164,Z1164⟩,(R Z1768 u36 36),(R u63 Z2392 63)⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,Z1351,(R u70 Z1951 70),(R u121 Z2525 121)⟩,⟨⟨(R Z787 u76 76),Z3940,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1481,Z2145,(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,(R Z4035 u84 84),Z1037,Z1037⟩,Z1625,Z2330⟩,⟨⟨(R Z469 u76 76),Z3382,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1215 u84 84),Z4128,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u100 Z1830 100),(R Z2432 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3795,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R u71 Z2002 71),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z832 65),Z3958,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,Z2181,Z2803⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2856 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,(R Z3982 u84 84),Z907,Z907⟩,Z1529,Z2224⟩,⟨⟨Z315,(R (R (R Z3183 u58 58) u61 61) u190 190),Z315,Z315⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),Z2358⟩,⟨⟨(R Z524 u76 76),Z3472,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1884,Z2467⟩,⟨⟨(R u7 Z703 7),(R Z3906 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u57 Z2070 57),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2893,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4000,Z952,Z952⟩,(R u63 Z1552 63),(R u100 Z2257 100)⟩,⟨⟨(R u1 Z385 1),Z3307,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1132 u151 151),Z4081,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u114 (R u100 Z1722 100) 114),Z2378⟩,⟨⟨Z590,Z3553,Z590,Z590⟩,(R Z1318 u122 122),(R u6 Z1923 6),Z2487⟩,⟨⟨Z749,Z3924,Z749,Z749⟩,Z1459,(R u121 Z2109 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R u121 Z2938 121),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z977 u148 148),(R Z4021 u76 76),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1598,Z2309⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨Z1174,Z4113,Z1174,Z1174⟩,(R u100 Z1774 100),(R u63 Z2398 63)⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1362,(R u7 Z1965 7),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z795 1),(R Z3944 u76 76),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,Z2154,(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,(R Z4040 u84 84),Z1045,Z1045⟩,Z1629,Z2334⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u100 Z1848 100) u116 116),Z2436⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,Z2011,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z840,Z3962,Z840,Z840⟩,Z1509,(R (R Z2194 u59 59) u171 171),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2871,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3986,Z916,Z916⟩,Z1534,Z2230⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3204,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4066,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1675 65),Z2362⟩,⟨⟨Z530,Z3495,Z530,Z530⟩,(R (R Z1291 u58 58) u154 154),Z1892,Z2471⟩,⟨⟨(R u71 Z720 71),Z3910,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1426 u76 76) u84 84),(R u57 Z2078 57),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,(R Z2906 u116 116),Z88,Z88⟩,⟨Z957,Z4006,Z957,Z957⟩,Z1563,(R u100 Z2266 100)⟩,⟨⟨(R u65 Z399 65),(R Z3311 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1730 100),Z2382⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u70 Z1938 70),(R u57 Z2503 57)⟩,⟨⟨Z758,Z3930,Z758,Z758⟩,Z1466,Z2124,Z2757⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,(R Z4026 u76 76),Z1013,Z1013⟩,(R (R Z1611 u64 64) u160 160),Z2317⟩,⟨⟨Z440,Z3353,Z440,Z440⟩,⟨Z1184,Z4118,Z1184,Z1184⟩,(R u100 Z1780 100),Z2410⟩,⟨⟨(R u6 Z635 6),Z3691,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1371,(R Z1979 u167 167),(R u114 Z2586 114)⟩,⟨⟨(R u1 Z806 1),Z3948,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R Z2164 u122 122),Z2788⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3097,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,(R Z4045 u84 84),Z1057,Z1057⟩,Z1635,Z2339⟩,⟨⟨Z484,Z3420,Z484,Z484⟩,⟨(R u57 Z1232 57),Z4138,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2446⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,(R Z2034 u36 36),(R Z2642 u116 116)⟩,⟨⟨(R Z868 u50 50),Z3968,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1513,Z2201,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2880 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3990,Z935,Z935⟩,Z1540,Z2239⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4071,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1682 65),Z2367⟩,⟨⟨Z540,Z3517,Z540,Z540⟩,(R (R Z1295 u58 58) u154 154),(R Z1904 u69 69),Z2476⟩,⟨⟨(R u71 Z727 71),Z3914,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R u121 Z2093 121),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2910 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z4010,Z963,Z963⟩,Z1572,Z2283⟩,⟨⟨(R u65 Z408 65),(R Z3315 u127 127),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2387⟩,⟨⟨Z609,Z3639,Z609,Z609⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1946 70),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z769,Z3934,Z769,Z769⟩,(R Z1477 u125 125),(R (R Z2140 u58 58) u170 170),Z2768⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3039 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),(R Z4030 u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3375,Z454,Z454⟩,⟨Z1198,Z4123,Z1198,Z1198⟩,Z1789,Z2419⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u71 Z1994 71),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R Z2169 u122 122),Z2793⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3102 u116 116) u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4050,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1639,Z2343⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R u121 Z1246 121),Z4144,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1866,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z682,Z3898,Z682,Z682⟩,Z1391,Z2045,Z2646⟩,⟨⟨(R u114 Z880 114),Z3972,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1518,Z2214,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2853 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,(R Z3979 u76 76),Z902,Z902⟩,Z1525,Z2221⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4057,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1653 1),Z2354⟩,⟨⟨Z519,Z3469,Z519,Z519⟩,⟨(R u121 Z1257 121),Z4156,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1880,Z2463⟩,⟨⟨(R u7 Z697 7),(R Z3903 u76 76),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1400,Z2061,(R (R Z2673 u36 36) u50 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2887,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u84 84),Z3997,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u63 Z1547 63),Z2252⟩,⟨⟨(R u1 Z377 1),Z3304,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4077,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1716 u36 36) u50 50),Z2374⟩,⟨⟨(R Z552 u140 140),Z3545,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1309,(R u6 Z1918 6),Z2484⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,Z1455,(R u121 Z2104 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z141,Z141⟩,⟨(R Z974 u148 148),(R Z4017 u76 76),(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1586 u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z421,Z3321,Z421,Z421⟩,⟨Z1168,Z4098,Z1168,Z1168⟩,(R Z1769 u36 36),Z2393⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,Z1354,Z1952,(R u121 Z2528 121)⟩,⟨⟨(R Z790 u76 76),Z3941,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1482,Z2147,Z2781⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,(R Z4037 u84 84),Z1039,Z1039⟩,Z1626,Z2331⟩,⟨⟨(R Z471 u76 76),Z3384,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1216,Z4129,Z1216,Z1216⟩,(R u100 Z1836 100),(R Z2433 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3799,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,(R u71 Z2003 71),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z834 65),Z3959,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1502,Z2185,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2857 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z3983,Z909,Z909⟩,Z1530,Z2226⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3198,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1661 u161 161),Z2359⟩,⟨⟨(R Z525 u76 76),Z3473,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1263,Z4162,Z1263,Z1263⟩,Z1886,Z2468⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,(R u57 Z2072 57),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2899,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z953,Z4003,Z953,Z953⟩,(R u63 Z1553 63),(R u100 Z2260 100)⟩,⟨⟨(R u1 Z386 1),Z3308,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),Z4082,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2379⟩,⟨⟨Z592,Z3559,Z592,Z592⟩,(R Z1319 u122 122),(R u6 Z1924 6),Z2488⟩,⟨⟨Z751,Z3927,Z751,Z751⟩,Z1460,Z2112,Z2753⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2942 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,(R Z4022 u76 76),Z1004,Z1004⟩,Z1601,Z2311⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨Z1176,Z4114,Z1176,Z1176⟩,(R u100 Z1775 100),(R u63 Z2399 63)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u7 Z1967 7),(R u114 Z2573 114)⟩,⟨⟨(R u1 Z798 1),(R Z3945 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2156,(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3084,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1048,(R Z4042 u84 84),Z1048,Z1048⟩,Z1630,Z2335⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R u100 Z1849 100) u116 116),Z2437⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,Z2019,Z2637⟩,⟨⟨Z845,Z3963,Z845,Z845⟩,Z1510,(R (R Z2195 u59 59) u171 171),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2872,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3987,Z919,Z919⟩,Z1535,Z2233⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4067,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1676 65),Z2363⟩,⟨⟨Z531,Z3498,Z531,Z531⟩,(R (R Z1292 u58 58) u154 154),Z1895,Z2472⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1427 u76 76) u84 84),(R u57 Z2080 57),Z2727⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2907 u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4007,Z958,Z958⟩,Z1565,(R Z2272 u76 76)⟩,⟨⟨(R u65 Z402 65),(R Z3312 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u114 (R u100 Z1731 100) 114),Z2383⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u70 Z1940 70),(R u57 Z2505 57)⟩,⟨⟨Z760,Z3931,Z760,Z760⟩,Z1468,Z2128,Z2761⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3027 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1017,(R Z4027 u76 76),Z1017,Z1017⟩,(R (R Z1612 u64 64) u160 160),Z2320⟩,⟨⟨Z442,Z3359,Z442,Z442⟩,⟨Z1186,Z4119,Z1186,Z1186⟩,Z1783,Z2412⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1372,(R u71 Z1988 71),(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z808 1),Z3949,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R Z2166 u122 122),(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3099 u116 116) u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),(R Z4046 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2340⟩,⟨⟨Z486,Z3422,Z486,Z486⟩,⟨(R u57 Z1234 57),Z4141,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,Z2448⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,(R u100 Z2038 100),(R Z2643 u116 116)⟩,⟨⟨(R Z870 u50 50),Z3969,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1514,Z2202,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2881 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3993,Z937,Z937⟩,(R u63 Z1541 63),Z2242⟩,⟨⟨Z368,(R Z3210 u122 122),Z368,Z368⟩,⟨Z1105,Z4072,Z1105,Z1105⟩,(R u65 Z1684 65),Z2368⟩,⟨⟨Z542,Z3519,Z542,Z542⟩,Z1297,Z1905,Z2477⟩,⟨⟨(R u71 Z729 71),Z3917,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1450 u61 61) u157 157),(R u121 Z2096 121),Z2739⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2911 u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z4011,Z964,Z964⟩,(R Z1582 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z409 65),Z3317,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,(R u63 Z2388 63)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1947 70),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z775,Z3935,Z775,Z775⟩,(R Z1478 u125 125),(R (R Z2141 u58 58) u170 170),(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3040 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),(R Z4032 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,(R Z2327 u125 125)⟩,⟨⟨Z457,Z3376,Z457,Z457⟩,⟨Z1204,Z4124,Z1204,Z1204⟩,Z1798,Z2421⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1376,(R u71 Z1997 71),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3953,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,Z2170,Z2794⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3104 u116 116) u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4052,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2345⟩,⟨⟨Z500,Z3443,Z500,Z500⟩,⟨(R u121 Z1249 121),Z4145,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1392,(R u100 Z2048 100),Z2652⟩,⟨⟨(R u114 Z889 114),Z3973,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1519,Z2217,Z2838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473924 ok2473924)
