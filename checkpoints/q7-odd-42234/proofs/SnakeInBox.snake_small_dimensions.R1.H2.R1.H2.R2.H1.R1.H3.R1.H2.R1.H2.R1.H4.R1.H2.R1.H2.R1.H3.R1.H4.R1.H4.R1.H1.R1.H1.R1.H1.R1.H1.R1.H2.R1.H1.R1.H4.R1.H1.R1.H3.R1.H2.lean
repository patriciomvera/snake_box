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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722695729) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 16107315312) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401697948) (lf 14564384981)) (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 14161600707) (lf 121510733455517)) (node (node (lf 10805764245) (lf 3195179) (lf 10805764245) (lf 10805764245)) (lf 12282388627) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 4228128799) (lf 15033475168) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 6107603027) (lf 131407546245323))) (node (node (node (lf 73733) (lf 1153054011731607728) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 16643981352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228309039) (lf 1843417)) (node (node (lf 1812127763) (lf 1157561459784024256) (lf 1812127763) (lf 1812127763)) (node (lf 4058562945784431853606) (lf 138553095848026) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1745093) (lf 1826911)) (node (node (lf 972878685320429716) (lf 3342661) (lf 972878685320429716) (lf 972878685320429716)) (lf 103915996995733) (lf 7315497029) (lf 1925347)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 14698569875) (lf 68727060930637))) (node (node (node (lf 1122313) (lf 16577781975) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 122610245066955)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446959) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 279253416822489110) (lf 6376005711) (lf 15839297700)) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 121510330671253) (lf 16175177901))) (node (node (node (lf 918828892453732484) (lf 1153058410315055288) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 30238650327059) (lf 3162395) (lf 30238650327059) (lf 30238650327059)) (lf 3691421747) (lf 118761216049288) (lf 436900847076180048)) (node (node (lf 6241361941) (lf 1089576) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 62128917192783) (lf 1108016365720617126)) (node (node (lf 12013887651) (lf 12483436602) (lf 12013887651) (lf 12013887651)) (lf 106115557187741) (lf 135804653084887) (lf 7449927759)))) (node (node (node (node (lf 9518817198302440767492) (lf 508967238012370992) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 16912621692) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 136904298930391)) (node (node (lf 270353) (lf 141304224751809) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 8338874188302428700867) (lf 139103322218709)) (node (node (lf 10805764233) (lf 3178801) (lf 10805764233) (lf 10805764233)) (lf 1482805) (lf 981897982156300482) (lf 9445746397716005191840)) (node (node (lf 6375596059) (lf 15704563818) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 5839151171) (lf 131407411765419))) (node (node (node (lf 1122437) (lf 679987) (lf 1122437) (lf 1122437)) (node (lf 31339370061863) (lf 105565196386356) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405471) (lf 52233044189211)) (node (node (lf 3025491222364862709779) (lf 3219847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 14832738507) (lf 15504007363)) (node (node (lf 10625756950164884652048) (lf 12483354682) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911211163) (lf 51133264076869) (lf 13429788193594314162220))) (node (node (node (lf 630801) (lf 2039929) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (lf 292766964886405152) (lf 999920078253867162)) (node (node (lf 10537312403) (lf 3244303) (lf 10537312403) (lf 10537312403)) (lf 62126769446953) (lf 14027382981) (lf 122610245099679)) (node (node (lf 120409073868947) (lf 3195245) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 14027448523) (lf 56631493189671)) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 990909030104334484) (lf 16980484269))) (node (node (node (lf 253959) (lf 68726792364093) (lf 253959) (lf 253959)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 10256632915856606773254) (lf 3293467) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959873587) (lf 50033081278531) (lf 436899747296051232)) (node (node (lf 12684861595) (lf 12214902838) (lf 12684861595) (lf 12684861595)) (lf 35737953542185) (lf 123709085573325) (lf 66527500754985)) (node (node (lf 29139809902627) (lf 14228267092) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 8191327264458147414166) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 132507192107185) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 12885426216) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211743) (lf 16711885015)) (node (node (lf 1319057) (lf 141303956250849) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 13758931139) (lf 139103053717709)) (node (node (lf 12416458901) (lf 3162419) (lf 12416458901) (lf 12416458901)) (lf 33538930286613) (lf 5436448843) (lf 1859683)) (node (node (lf 14966595743) (lf 16644087928) (lf 14966595743) (lf 14966595743)) (lf 279256166205636634) (lf 14430150867) (lf 1062978719843958954))) (node (node (node (lf 73735) (lf 2023603) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309471) (lf 423388948615282714)) (node (node (lf 14161191059) (lf 3326211) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (lf 12027736550504384708614) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 15906513101) (lf 15906660549)) (node (node (lf 15100813471) (lf 14228185172) (lf 15100813471) (lf 15100813471)) (lf 855787295844155546) (lf 396363501956268052) (lf 132507057873069))) (node (node (node (lf 1417361) (lf 8120893496) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 138550679928886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 1810525)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 14027382921) (lf 1008928926440472734)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 9076653869361651925158) (lf 13893198023) (lf 495453140528185382)) (node (node (lf 3615787041520735256611) (lf 16912539772) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311917) (lf 48934106488855) (lf 7584211051))) (node (node (node (lf 9961593105864873607174) (lf 68726725247036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 14429642899) (lf 3277089) (lf 14429642899) (lf 14429642899)) (lf 3959840787) (lf 12175256455500821782594) (lf 123710025179345)) (node (node (lf 14832378013) (lf 12885991488) (lf 14832378013) (lf 14832378013)) (lf 11511308769138242404392) (lf 132506252353743) (lf 59930565173323)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 9076798001593970114710) (lf 1080995317913796814)))) (node (node (node (node (lf 1597587) (lf 1153054011731837136) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 15033172008) (lf 819750800901554310) (lf 819750800901554310)) (lf 34638576148527) (lf 16711885013)) (node (node (lf 1543675923) (lf 1157563659344281824) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 13758931139) (lf 9298167940976811344028)) (node (node (lf 14564139157) (lf 3350935) (lf 14564139157) (lf 14564139157)) (lf 252230719546621972) (lf 5436448837) (lf 7181459523)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 14698602707) (lf 62129722712141))) (node (node (node (lf 1122439) (lf 135255098540210) (lf 1122439) (lf 1122439)) (node (lf 3837138962656239321096) (lf 136351522422836) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1581121) (lf 122610379350219)) (node (node (lf 12013756563) (lf 3178765) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 14430101703) (lf 6376054863)) (node (node (lf 87421711769747) (lf 3293521) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 15839543492)) (node (node (lf 123708011454621) (lf 14630838362) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 121510330785989) (lf 139104127639757))) (node (node (node (lf 1679493) (lf 136905775325369) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 14295670933) (lf 3162391) (lf 14295670933) (lf 14295670933)) (lf 864788446912544912) (lf 972891882010476680) (lf 53332555800657)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 9076653868811560468630) (lf 16040714439) (lf 1108016365720846534)) (node (node (lf 15235063971) (lf 12080783412) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 423386749323493398) (lf 7449960551))) (node (node (node (lf 1302663) (lf 139104127525053) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 117661971955796) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 100615985488019) (lf 3309861) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 129206509478091) (lf 123710025113761)) (node (node (lf 8117414157133615939732) (lf 14362386518) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526455) (lf 16175079633) (lf 495455339820105770)) (node (node (lf 810742502000967812) (lf 15436226662) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100905971885) (lf 66526963769431) (lf 1080995317645164718))))) (node (node (node (node (node (lf 155655) (lf 508967238281003088) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401632412) (lf 136903762043093)) (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 15235342531) (lf 139103053766861)) (node (node (lf 10134659209) (lf 3244331) (lf 10134659209) (lf 10134659209)) (lf 12550824099) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 16711622837) (lf 5704933443) (lf 131407546245291))) (node (node (node (lf 172037) (lf 1153054011597390000) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 16912449576) (lf 26940786663461) (lf 26940786663461)) (lf 4228309023) (lf 16711950553)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (lf 14295867589) (lf 53332690034775)) (node (node (lf 972878684649324680) (lf 3162439) (lf 972878684649324680) (lf 972878684649324680)) (lf 103916265447589) (lf 7315628109) (lf 1859779)) (node (node (lf 53330676293663) (lf 12214255623) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 8043744303020015894674) (lf 68727060930605))) (node (node (node (lf 1188959098322862084) (lf 16577781943) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438747504683) (lf 117659958689846) (lf 32438747504683) (lf 32438747504683)) (lf 292768064666533920) (lf 122610245066907)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 120409073885339) (lf 3162467) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957911) (lf 5302214727) (lf 1892455)) (node (node (lf 2885984291) (lf 15704342535) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 990910679573217476) (lf 139104396091597))) (node (node (node (lf 253969) (lf 136905708208312) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 47830836371475) (lf 3195163) (lf 47830836371475) (lf 47830836371475)) (lf 3959857203) (lf 1663051) (lf 436900847076180000)) (node (node (lf 6241624093) (lf 12080021509) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 62128917192781) (lf 9076870067985174806694)) (node (node (lf 15235113123) (lf 12885426193) (lf 15235113123) (lf 15235113123)) (lf 139101174472891) (lf 135804653068487) (lf 132507192090855)))) (node (node (node (node (lf 1204357) (lf 508966138500743216) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 12080021544) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 15101272279)) (node (node (lf 401425) (lf 141304224686305) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 123159664394326) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 123709890928797)) (node (node (lf 12416376969) (lf 3211569) (lf 12416376969) (lf 12416376969)) (lf 33538930286643) (lf 1053955576194228418) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 16107044869) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 5839151123) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 6577340466) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 116560312827956) (lf 57727649128487) (lf 57727649128487)) (lf 106115691372719) (lf 51133398278219)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 6510338135)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 15906480331) (lf 15504007331)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 102816351084699) (lf 51133264076821) (lf 16175177963))) (node (node (node (lf 630829) (lf 66527500640313) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 999920078253801626)) (node (node (lf 12147925139) (lf 3260687) (lf 12147925139) (lf 12147925139)) (lf 91880723694654925561987088) (lf 14564253893) (lf 1008928926708973774)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 14027448519) (lf 495453140528414790)) (node (node (lf 6644097059) (lf 16643981319) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 990910679573102740) (lf 9298240007368015970476))) (node (node (node (lf 385055) (lf 8389492828) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 10256777031044682629126) (lf 3178785) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3691405347) (lf 58829174300739) (lf 123710025212121)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 132505178595533) (lf 66528037642281)) (node (node (lf 29140078370853) (lf 14362001425) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 9076798002144061571222) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 141303419363537) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 14227767336) (lf 127005338427555) (lf 127005338427555)) (lf 4362592311) (lf 15101272277)) (node (node (lf 1450129) (lf 141303956250817) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295802051) (lf 139103053717661)) (node (node (lf 14563942549) (lf 3227961) (lf 14563942549) (lf 14563942549)) (lf 31339638464533) (lf 5167996997) (lf 7181492323)) (node (node (lf 10671579287) (lf 16912449541) (lf 10671579287) (lf 10671579287)) (lf 279256166205571098) (lf 14698586323) (lf 1071985919098699946))) (node (node (node (lf 188423) (lf 1859795) (lf 188423) (lf 188423)) (node (lf 57728185999397) (lf 126455917625396) (lf 57728185999397) (lf 57728185999397)) (lf 864796144299262110) (lf 423388948615217178)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 13893165251) (lf 6376087639)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 14832738501) (lf 15906660517)) (node (node (lf 123708011454623) (lf 14362001415) (lf 123708011454623) (lf 123708011454623)) (lf 846779546229620890) (lf 414377900465750036) (lf 16980484331))) (node (node (node (lf 1679505) (lf 66527433523256) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 53332555817045)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 14564253833) (lf 1004422578034032798)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651925142) (lf 14966972619) (lf 495452590436827174)) (node (node (lf 11208532131) (lf 327697) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 423386749323591750) (lf 7584211047))) (node (node (node (lf 1302673) (lf 141304224653533) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 131954281152576) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 105180088500219139439820828)) (node (node (lf 12282224791) (lf 3293473) (lf 12282224791) (lf 12282224791)) (lf 92484965266054652776169490) (lf 12175328513094859710530) (lf 141302345490649)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 15101206733) (lf 59930565173291)) (node (node (lf 11611185315) (lf 15033171985) (lf 11611185315) (lf 11611185315)) (lf 139101174472885) (lf 1777753) (lf 1080995317913796782)))) (node (node (node (node (lf 1597603) (lf 1153054011731837104) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 15435874344) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4228341815) (lf 1777877)) (node (node (lf 1812111379) (lf 1157563659344281792) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (lf 14295802051) (lf 9298167940976811278492)) (node (node (lf 12416458889) (lf 3178821) (lf 12416458889) (lf 12416458889)) (lf 270245118056103956) (lf 6241787981) (lf 7181459491)) (node (node (lf 14966579351) (lf 327687) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 14430134467) (lf 62129722712109))) (node (node (node (lf 1237127) (lf 16712130791) (lf 1237127) (lf 1237127)) (node (lf 3837174991453258285064) (lf 138550545711156) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738222010417) (lf 121510733439179)) (node (node (lf 14161240211) (lf 3195149) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 136355548954736) (lf 26941189365801) (lf 26941189365801)) (lf 15503843527) (lf 6376054815)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945622) (lf 1695823) (lf 15839543460)) (node (node (lf 15101075617) (lf 15033171975) (lf 15101075617) (lf 15101075617)) (lf 35738222026797) (lf 121510330785941) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 141303956054201) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 123157785346106) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 3211543) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328720) (lf 114362498449544) (lf 53332555800609)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 16040845519) (lf 1108016365720846502)) (node (node (lf 11476983971) (lf 12214255633) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 423386199232135190) (lf 61030076833871))) (node (node (node (lf 1433735) (lf 140754468831452) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 14161584323) (lf 123709890977949)) (node (node (lf 118209782145171) (lf 3162407) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 120410282221763) (lf 141302345490593)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 8855446076609906966672) (lf 495455339819909162)) (node (node (lf 1368103) (lf 15704342545) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 66526963769429) (lf 1076488969238724782))))) (node (node (node (node (node (lf 286739) (lf 508967238281003056) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 14564384981)) (node (node (lf 927837191354318982) (lf 141304224751857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 136353669906516) (lf 15906218155) (lf 15906218155)) (lf 14161633475) (lf 139103053766813)) (node (node (lf 12416376981) (lf 3260715) (lf 12416376981) (lf 12416376981)) (lf 12550824083) (lf 129207314800843) (lf 9445746397716005191888)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 16711688377) (lf 5704933395) (lf 130307900137643))) (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 100067638165556) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405495) (lf 2040025)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 128657893703776) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 6510338139)) (node (node (lf 972878685320429704) (lf 3211591) (lf 972878685320429704) (lf 972878685320429704)) (lf 103916265447573) (lf 14027432139) (lf 1859747)) (node (node (lf 53330676293661) (lf 12214919222) (lf 53330676293661) (lf 53330676293661)) (lf 105015911276715) (lf 1744981) (lf 13429734148749316948012))) (node (node (node (lf 237585) (lf 16577650871) (lf 237585) (lf 237585)) (node (lf 58827026571307) (lf 119858981978166) (lf 58827026571307) (lf 58827026571307)) (lf 292768064666468384) (lf 120410684874907)) (node (node (lf 10182836931262867980292) (lf 3162383) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62125695672361) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 102815008776339) (lf 3309923) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 6375989319) (lf 57731273482311)) (node (node (lf 6644080675) (lf 15704580202) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 990910679573217428) (lf 139104396091565))) (node (node (node (lf 385041) (lf 140754200232120) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 53332555767885)) (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 58829174317131) (lf 436900847076114464)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 12396644407632502292496) (lf 66528037642343)) (node (node (lf 8338730055520019054755) (lf 12886089792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 122609976533143) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 141303419363565) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 12214255656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4362592315) (lf 16711885015)) (node (node (lf 663569) (lf 141304224686273) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 14564139159) (lf 3309873) (lf 14564139159) (lf 14564139159)) (lf 31339638579221) (lf 1053962173398212802) (lf 9445746397715736690848)) (node (node (lf 10805829783) (lf 16107217008) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 6107586627) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 2023651) (lf 1351813) (lf 1351813)) (node (lf 57728185999399) (lf 117659824472116) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372703) (lf 51133398278171)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (lf 12027664488512300269574) (lf 6510338127)) (node (node (lf 32437673615379) (lf 3244363) (lf 32437673615379) (lf 32437673615379)) (lf 828761849185206420) (lf 14027432133) (lf 15772442819)) (node (node (lf 123705863954589) (lf 12886007872) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221098) (lf 414379549934633028) (lf 139104396091627))) (node (node (node (lf 9887797121271134814212) (lf 8121024600) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 990912328639266970)) (node (node (lf 14295408787) (lf 3178773) (lf 14295408787) (lf 14295408787)) (lf 91882494582086001678942224) (lf 13356277897) (lf 1008928926708973726)) (node (node (lf 981871590655615122) (lf 3342701) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 14966989007) (lf 495453140528414758)) (node (node (lf 3422904355) (lf 16644104312) (lf 3422904355) (lf 3422904355)) (lf 35738221977629) (lf 1761367) (lf 1957999))) (node (node (node (lf 647199) (lf 8389492796) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 10671546515) (lf 3211553) (lf 10671546515) (lf 10671546515)) (lf 3691405331) (lf 58829979639883) (lf 123710025212113)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 15101206735) (lf 1621361843598311464)) (node (node (lf 10773096719422698307588) (lf 14362484822) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139100906021021) (lf 9076770979996205891734) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 141303419347121) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 14362001448) (lf 127005875298467) (lf 127005875298467)) (lf 4362592303) (lf 136904298930389)) (node (node (lf 1712273) (lf 141303956119745) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 1614019) (lf 9298167940976811344076)) (node (node (lf 12416360585) (lf 3277113) (lf 12416360585) (lf 12416360585)) (lf 270246767524986916) (lf 6241755211) (lf 6913024067)) (node (node (lf 12819095707) (lf 16912523388) (lf 12819095707) (lf 12819095707)) (lf 270248416591036442) (lf 14295916739) (lf 1941613))) (node (node (node (lf 319495) (lf 1859763) (lf 319495) (lf 319495)) (node (lf 57728186064937) (lf 128654940913716) (lf 57728186064937) (lf 57728186064937)) (lf 864796144030826654) (lf 414381199000682522)) (node (node (lf 12013723795) (lf 3211529) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 14430036163) (lf 6376087631)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772796951) (lf 15906480325) (lf 15235326117)) (node (node (lf 12953329821) (lf 14362402902) (lf 12953329821) (lf 12953329821)) (lf 855786745484361882) (lf 414379549934518292) (lf 15906726093))) (node (node (node (lf 1286277) (lf 66527433523256) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 116560715481146) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 53332555817037)) (node (node (lf 12147990677) (lf 3293461) (lf 12147990677) (lf 12147990677)) (lf 132504104607919) (lf 14564335813) (lf 1843297)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 9076626847213796245654) (lf 16040714443) (lf 131407143526599)) (node (node (lf 11476967587) (lf 1187880) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 423386749323591702) (lf 7584211023))) (node (node (node (lf 1433745) (lf 141304224653501) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 123709890978005)) (node (node (lf 14429708439) (lf 3178789) (lf 14429708439) (lf 14429708439)) (lf 12282405043) (lf 113813212455107) (lf 123710025179297)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 12416639157) (lf 16174948557) (lf 58830516477995)) (node (node (lf 12148056227) (lf 15033573472) (lf 12148056227) (lf 12148056227)) (lf 139101174472877) (lf 53332287348821) (lf 8855513644349823500462)))) (node (node (node (node (lf 873787397950718084) (lf 1085498367919390896) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981061849222) (lf 15704342568) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4228341807) (lf 16711885013)) (node (node (lf 3422724115) (lf 1157563659344150720) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 14295867589) (lf 9298154428528259072156)) (node (node (lf 828750302433935496) (lf 3195205) (lf 828750302433935496) (lf 828750302433935496)) (lf 270246767524872212) (lf 7315529805) (lf 13060772241828601151522)) (node (node (lf 14966841503) (lf 1105960) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 14430134419) (lf 68726792478797))) (node (node (node (lf 1368199) (lf 16712130775) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750325256) (lf 102266795671606) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738222010401) (lf 121510733439131)) (node (node (lf 7748434236364146507923) (lf 3244301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 138554572243056) (lf 35737416622121) (lf 35737416622121)) (lf 15503909063) (lf 123710025195735)) (node (node (lf 120407194837147) (lf 3211609) (lf 120407194837147) (lf 120407194837147)) (lf 252231819058266134) (lf 5436465227) (lf 15168209060)) (node (node (lf 8265006124671624773776) (lf 15033491552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 121510599237829) (lf 16980517101))) (node (node (node (lf 1679517) (lf 140754200477912) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 7822230220957683957892) (lf 3227927) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1080969475564863632) (lf 118760544960648) (lf 53332555735073)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 35737953558581) (lf 8781650092566125297862) (lf 1071983720075411622)) (node (node (lf 12013854883) (lf 12215001142) (lf 12013854883) (lf 12013854883)) (lf 106115557187765) (lf 119311441748167) (lf 7449960527))) (node (node (node (lf 1695879) (lf 140754468831420) (lf 1695879) (lf 1695879)) (node (lf 3984766962290204688420) (lf 123159530176596) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 15235326147) (lf 121510733455565)) (node (node (lf 118209782210711) (lf 3309863) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 129206375243971) (lf 123709890961617)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 16711622839) (lf 1728595) (lf 495454789460115498)) (node (node (lf 30239321546787) (lf 15704662122) (lf 30239321546787) (lf 30239321546787)) (lf 7084401006900703232156) (lf 1549304248956297300) (lf 1974385))))) (node (node (node (node (node (lf 548883) (lf 508967238280806448) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 16912449553) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808193998979228) (lf 15101272279)) (node (node (lf 139273) (lf 141304224751841) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 15235375299) (lf 123709890928845)) (node (node (lf 14563860629) (lf 3309867) (lf 14563860629) (lf 14563860629)) (lf 6863008549520194945170) (lf 129207314768067) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 1116998273120780468) (lf 6107619411) (lf 131407411962027))) (node (node (node (lf 565253) (lf 811059) (lf 565253) (lf 565253)) (node (lf 57727112241189) (lf 102266661453876) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 1794139)) (node (node (lf 5570256915) (lf 3195139) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 47834057990211) (lf 53332690034719)) (node (node (lf 972878685320413320) (lf 3342663) (lf 972878685320413320) (lf 972878685320413320)) (lf 103915996881045) (lf 13758980293) (lf 15772475619)) (node (node (lf 10625612834976808796176) (lf 12482723847) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105015911276699) (lf 51132995624981) (lf 13429788191944845393964))) (node (node (node (lf 368657) (lf 1117028512710705334) (lf 368657) (lf 368657)) (node (lf 32438613270563) (lf 123157516910646) (lf 32438613270563) (lf 32438613270563)) (lf 292768064398032928) (lf 999920078253867210)) (node (node (lf 10182981046450943836164) (lf 3211535) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 62126769446957) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 120409073901723) (lf 3211625) (lf 120409073901723) (lf 120409073901723)) (lf 135802505339063) (lf 4058707078566841499718) (lf 57731273482279)) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 972894631594852500) (lf 16980484301))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 58829979623499) (lf 436900846807679008)) (node (node (lf 10537361557) (lf 12214255621) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 12396716465226540220432) (lf 62129454243881)) (node (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 9076798002144061571270) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 132507192107217) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 12482723880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211759) (lf 1777879)) (node (node (lf 1187977) (lf 141304224555201) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 128657222615126) (lf 15906218149) (lf 15906218149)) (lf 1459208065340948484) (lf 139103322218653)) (node (node (lf 10805747849) (lf 3326257) (lf 10805747849) (lf 10805747849)) (lf 33538661834773) (lf 1679437) (lf 9445746396616225063072)) (node (node (lf 12819112095) (lf 16643981317) (lf 12819112095) (lf 12819112095)) (lf 279256166205636650) (lf 6107586579) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 2023635) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 119858847760436) (lf 31339370061861) (lf 31339370061861)) (lf 105015911309487) (lf 423388948615282762)) (node (node (lf 12013707411) (lf 3293443) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 12027736546106338197510) (lf 6510338079)) (node (node (lf 50031738740763) (lf 3260747) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14832771277) (lf 15772442787)) (node (node (lf 12953329823) (lf 14227767303) (lf 12953329823) (lf 12953329823)) (lf 855787295844221082) (lf 414379549934632980) (lf 132507057873101))) (node (node (node (lf 1286289) (lf 8121024568) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 136351656640566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 999919527894007962)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (lf 91882494649641645491191824) (lf 14564335815) (lf 1008928926708908190)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 7010591510958326464662) (lf 16040730831) (lf 468430992672604198)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 52232775720983) (lf 62129856929895))) (node (node (node (lf 647215) (lf 8389361724) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 12282159251) (lf 3244321) (lf 12282159251) (lf 12282159251)) (lf 3959840803) (lf 58829979607107) (lf 141302345490653)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 16174948559) (lf 1925227)) (node (node (lf 10773132750418740527108) (lf 14630469649) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557138605) (lf 9076798002144061472918) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 132507057660081) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 14630469672) (lf 127005875364007) (lf 127005875364007)) (lf 4362592287) (lf 15101272277)) (node (node (lf 1204243) (lf 141303419248833) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 123159932829786) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 14563844233) (lf 3277117) (lf 14563844233) (lf 14563844233)) (lf 270246767524986900) (lf 7315497035) (lf 6913024035)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 279255615845777434) (lf 14295916691) (lf 68727060930667))) (node (node (node (lf 581639) (lf 1728691) (lf 581639) (lf 581639)) (node (lf 2066251531580122365960) (lf 131953475846196) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 860289795624386718) (lf 423388398255423514)) (node (node (lf 14161207443) (lf 3227913) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503777987) (lf 6376087583)) (node (node (lf 10404369013426501156891) (lf 3244369) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 30239992635415) (lf 15906611405) (lf 15906414757)) (node (node (lf 15100813469) (lf 14630469639) (lf 15100813469) (lf 15100813469)) (lf 1548349) (lf 119311307530389) (lf 15906726061))) (node (node (node (lf 1417349) (lf 141303956299993) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 68725987057755)) (node (node (lf 14295474325) (lf 3326229) (lf 14295474325) (lf 14295474325)) (lf 132504104607917) (lf 118761216065732) (lf 53332690051161)) (node (node (lf 6241361947) (lf 1089543) (lf 6241361947) (lf 6241361947)) (lf 9076653869361651826838) (lf 14966972615) (lf 131407143297191)) (node (node (lf 12013838499) (lf 12080021521) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 396364601467912214) (lf 7584210991))) (node (node (node (lf 1695889) (lf 141304224522429) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 138551351017536) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 14429905047) (lf 3227941) (lf 14429905047) (lf 14429905047)) (lf 12550840499) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 14832607389) (lf 14362001413) (lf 14832607389) (lf 14832607389)) (lf 136901614297269) (lf 132506252353741) (lf 495455339820105802)) (node (node (lf 12148121765) (lf 15435874321) (lf 12148121765) (lf 12148121765)) (lf 139101174472861) (lf 66526426882133) (lf 1080995317913600174)))) (node (node (node (node (lf 1089541) (lf 9445818464107209818288) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 16107044904) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4228341791) (lf 16711950553)) (node (node (lf 5570207763) (lf 1157563658807279808) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 1679557) (lf 9298167940976408625308)) (node (node (lf 972865490509791368) (lf 3227973) (lf 972865490509791368) (lf 972865490509791368)) (lf 101716973740197) (lf 6241755205) (lf 1892579)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 14698569923) (lf 68726792478765))) (node (node (node (lf 1630343) (lf 16712130743) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750308872) (lf 105565330604086) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738221944865) (lf 121510733373595)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 138555109113976) (lf 62125695688745) (lf 62125695688745)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913847318) (lf 5436465223) (lf 129757540286628)) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 119311307415701) (lf 16175177933))) (node (node (node (lf 1679533) (lf 140754200477880) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 118761216065672) (lf 53332287299617)) (node (node (lf 4093878293) (lf 327685) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 1712209) (lf 1108012517094375590)) (node (node (lf 15235080355) (lf 12482723857) (lf 15235080355) (lf 15235080355)) (lf 106115557187757) (lf 122610110881991) (lf 7449960495))) (node (node (node (lf 1433759) (lf 140754468700348) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 7896026205551422750854) (lf 3162411) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388643) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 2214846487) (lf 15033171973) (lf 2214846487) (lf 2214846487)) (lf 12953526453) (lf 5839167571) (lf 131407546245347)) (node (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401697964) (lf 123709622509781) (lf 62129722695761))))))
set_option maxRecDepth 524288 in
private def p2473924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313e2c1858515e53136209833a98970ba44154c49894a136a623c413067131162f98850914f25544534b01960201c2621c2e1067531060d18411088d30fe3ec874c987b0ee42214c3b86d60b8c1dc831498730b8c4f04c378afe30d635585d2917322e40264af9903a2802452c8a515f130ce1e7886e970716645c1492984920934318862f025604c427784e715e510064a9892887ff100402d83fe8693074c1a4832c9863164c3244b7f911a30c45b587c316fd30c643f887d0d262e925b5c3f716d530be298852d0e7130b62cc85910d3930ae3f582130eb530966128c298d1a1f1c43d4c2597023092613c1b90d1e1c22612c87b10fa1a3c5b54c23964214225fec4c517f93086420859b0986307c3ac85f10fd61fa407e8084983f006c26187590ebe1fac10c4c178fd62082609cc130f8e1f2460b4c1d930a306e38f873c9833304c3e287c3182f2c2c0308c1587ee21fa609c87b10fa0fd4585c68516153046310870c981f0fcc1954c0d89761d62605c0d70d16172a604c36b10a1301e41182a9103130161478060980720dc1a94c018d8612e42f74bff89762ff63f4875897f71e5439c4bf98bee2e225fbc21506a92fce25085ca97e307ec19c4959851a018200fc98f12b2007c5dfc35b17e9007e4ac898f003e2efc41f8bf312cd2efe1ad80df004a008c5f8896f1112264c5f98967171e25ac1718bbe97e70d7c4af4bf186d2257a42bc66710d5007e4ac835b131e258c5f8883f107a215c00f896712ee25cc5f9896f112a25fc2fa8bf697e70d8c4af4bf1931e25645f7c35b177718944314bab8e7221cc2e14b778f2a201a4acc98f0c4a25644b3883f1756218a4acc95916ed2eae4ac8963004a008c1be8b7596ea259a4accbef070625644b78bf317e218945dd8baa97eb18944324bf397de0e0c5fa8bf297ef0e0c5dd4bf597de25644b7889512fe0e0c2f985f512e6007c431495997de25641c18bf397e6218c5ddc01f17752fce30e8bba92b325645f8c5f3176f0e0c4324b37907e218a4accbef0be60e0c431883b1306007c4b985f512fe22444c5895f004a00843b38bb6803f20c44ac801f01b22cdc195828d06592fbe4bb8b67907a0e0c5b34bed81b607dc03087c70d2222025f5c72110712fa60a480bc97cf23644a988ea97cb0efc1c84be3897a137a42ac76510a916d601380230b692f8617b83dd06512f7e38f875a97bb0f141c84bdb907e2f661ad886297af0dec5de4bd58b0e1a8c3184bd3906a1e325d3c599174d2f460a483b4979f1efc0304bcd8ed2213a5e5c3f310fd2f262f9886296ef2ddc4b14bc78592111a5e2c79510d92f0e3de8bc189421ce25d2c7c317492efe1e2831a977b20fc42f4bbb971225ca5c7c425171d2ee641f885c976f0b2411f4bb58e3e2ece25e875897630ac40424baf86ee21825d6c5b312e52eae1c088609753181c2f54ba78d7a17aa5d2c7c500c12e8e41e885c974320f45974b9f89421cf23a9c7d90ea52e7624e85c297370ba419c4909921223864a988e09733067421a48e392aa238a5cbc2fd07c60eba5cac61910c52e4e283864c97230fa41d74b8f85fa0d4a5c6c3270e7d2e26013802317112e2e2518060971315fc2d84b87907e0bd41bb8352970b0efc4374b838d8e14143274b818f9201822dac6670b692dfe348887a96fb20f4304889510b92d16013802316892dee1c0885e96f3183442e4b77804a008c5bac2e106312dce17a837306a52dc636485f096df141c3274b6d8c122cf25b5c3f500c12da641e8b678c1a218a5b2c71316c71f643a54b61906a0ca25afc65710dd2d76206844096b70dec42f4b59804a008c18c4b57897a2d0a5aac4a109c12d4e3d9887c96a3186442e4b4f8ebe2d3625285d296970e04449885e96931c4c4154b4789421cfa358c5870d6212ac2e94b458b0216c25a1c5910c0217b25a0c3f308c52cfe17a883f06ee0d5259ec89110b92cee42084bd0c1a1d7c41985ec920b253c4824b3985c60f1418a4b37906220bc2e285c7065605dc2998060966b05dc34d85290a6e1e422dfc4a30b7e0cbc1f88b3387de0182598c58110552c862948b20965f164430185ea965b0a5c1274b2b88d2144c278848f1252254c48d4b298e7a1cec29a87c100c12c8e2ac8b22964f098c3c94b25907620e2591c2b501092c86295887a963f1c9441c4b1d81ce039458dc20904162b9e5738008963302fc2d74b1783ce1cfa58ac3af033a1922589c1490c912c461028338915322a406088a700112c3e0fc873e961b16842cf801c96171a0c0304b0987da1ee2583c303060a0072582c78d0f260a4429580609607183c2f64b01918e2bfe02688a911752bf63e7874c95f722940608af99146002257bc72d0a0e1e4257ac72d0e5e0072579c009009a228c4a988b895e3254c45147b98f761ee40304aef85ee0f741d74aed879e21b2575c4bd0bcd2ba6259850109112b9e03888a712aa231a572c8c700e12b8e23e84790f152b8642688510eca0d945394adf81ee17b256ec765109d2b6e560885095b303642e34ad786ca214256ac76510992b4e5198765146d2b461b58a3e959f2b2451f8acd86de2832565ca7f0eca2a0a564c36706ca2842563c4a10b852b165618a3f06d62892561c36106ca28a2560cac1158629e42fc8a7c958717ec2fb8a8a95832a1454985f51551) (q (ReplayFast.packedGroup 6 0x1bac37f8cec99cf27d433a89e883c701d4028895d1332078a65bc6eb012a0244027805319ce32dc4288cc30be61c3434f4cb799ce277437580950122013c0298cb70d3e33ee303870c99cf27742de85990dd6013c0298ce71a02210467d869f0dfe2baa67dc6eb19f62142680c9dd19ce325a67ec7130fb2326a673cce71402013c0298cb706ca1a7c44b89e4992f27e464b884e968327b46738a010b7a19e433f89f513d217ec67e884513ba21440498091168133f62de867913ea19fc4f485fb13da339c5008093012233f44ee885116830d6c1b2836113ca27644468b4099fb16f44f685990dd633f467fc60f0bd533f607b89ec98db00640598c6c99f717cc6634cf981ee277257ac7d30fa227e439389fc83c7078c57a826699cf183c6734cf788360cea05cc0b9029533d63d98cc899e71c7c678c2f51071339e2de85990dd6339c677c84519db03dc2f54ceb85fa20e2673cca313ba213c671c36713a933863e789fc98f7174c25284de98bf024c048840918be31ec2304ca18f9a328262fc0930122317a66dc83b10b9331e2c8884115d532964f28a01170a27846198ccd13b227f43fac2f717d516f62de87f500a6013c65c869c8feb1fd46638ca51401331e6718cdb140a16f46708689111e27a44f28ce713da328c6634ce986de213a651c095011e1d9465184de99cf17dc655884c99c316f4027805319c1338e2de86eb012a024402780530e1a338266dccdb0b7a013c029885d110e338665c869699b716f437580950122023c027805319b61c345aa869699b720b4027805310e6221c6704b0788f21ce23fac5bd00ea0144027895d133201dc0298cdb0fea339c5028ce919d61fe441d87390e76217467188870d2e126c2dc850910721e44583826499d701d403b87f699d301d403b8ce899cf336c3fa807500ee339c674c7b30fed1fd603a80770e421c7c3fa4ce78b7a27c404a808f19ce27e45e089e90b02137c25284bd13da17dc35985d299cf336c03a80770e861fe2672c2fb1071338e03b805300360754284879099b716f437580950122013c02987bd19b61c8466f8ce197821a5a66fc88b0e1933763de8095012622144114cdb8f7a0254049804f00a6336c38f87391046222c250869699b701d403b87fa99b316442f34cd7891616b22d1c0170036168a66ac8270671312619d8b1d0671232646480708b7b18844f8804f00a61a5c2de860113ea1a942f989ed0b0e02540478c490ba5334e20d8c6299a30edc1d94ccf803205246364ccd8f2e21aa665c0bf062d332641b850715ee0eac3274cb58122023c1c1861d1969331e4278cc586de2752578c00915e223aa375ccc50dd601dc03986d10cea1b4a662c6eb1987180465c4cc1907a180c42e4cbf904e1d3265ec7f90f1532ee17b83ae997302540478b54996f0244047835b06c227643028cb581b2049a659c79510d532c61e2886e995f1dac4274cad86b6213c655c76b13a9329e048808f01ee0df40924c9385c20c52629c2fd07592ed6069832e975f03dc5a146eb99262ebc4f48053009e1bac4fa8697176a28046538c528f0f1e1c1da4ca98bf62132653c7ad012a024c65287e3104627e44428a050bf6325c4264c538b32314a652c09501262084439881c9943025404988851041314e6298a05191f22145bcc83d16f1314e2fd8851012a024c03b80750f7a208c40e888d0ff62794420871f06d60d9441c8c5313b12ed6029804f0dd61a5c31c8baf0b3227d464989e900ee01d43fe8c8f13ba21146508a05194a1fdc64e8bb513f13286422860d194227e46538ca513f9329e3e98713012a023c26f84a50e961d9c4ea4ca580ea01443d987210f2220e417e82ff04c9323e64789e8994712f44fc4c8f991e27e425e8095011e183c26f4ca1812a023c64fc4bd0c1a137a647cc8f193a2da45024c9d8bf62b52647c35b191e27641c18add1409323e1ad82e115ba281441e860d10ba22244f28c8f188d326e102874c99330b844154c978ed2275264ac0f706f20492375cbaf0d7a27c44f486eb0ca2160404a8091011e137c27085e50916047c05f85b299272ebc029804f0d3e1af434e4baf80ee01cc36886eb175d32460ac86e2991f08144ea4c8d890611f426d4c878122023c1ad8124975f27a44f68c87140a2ebc32885f70122023c08f8c8b817e31da643c08f175e0244643812499130edc4374c87975e0254048808f00ee2664027895d190a1bbc1c1811f01ba006442e883b098e137a642c07700e61b425d7c07700e61b4406f89e913da15fc3508baf190a28125d7c9e90d421bbc5d789d90122023c027895d190e03bc1be80dd024d321e06f8091011e01cc4cc89dd01fe0b84055812706b60e1462689e4975f02440478baf190e28141c18126990f037c64189ec990b17dc2ea4baf81be27b40398999015603fc5d78a05190717dc6404baf907e2eba640c57f0ba931fe164880498fb15fc2d64c7b86f6277263cc6ab0dc131de2bf85ae98eb08543b14c73842a1d7a638c67910fd31be32985ae98db142c3274c6b8a161932634c57f0cce16ba633c2e1188d3196049809100ea01cc42f8461107e10da631c2e9067531861bb82f50651317e204841b08be0f8c4f04c5d86e6118a62dc35b10a1316619c82230881315e2c488a498ab102c19d4c5385ea2772628c85713e9) (ReplayFast.packedGroup 6 0x24be4be892e92bb210c68c4919884a2e5a042c95d123100e601480388043021c0188020802b0054042401380260212008c011010900764e4801c934326d400e499d936200724ccc9ad003925564d2801c92a7274400e4951937a00724a7c9cd003925264e2801c928b268400e4943938200724a0c99d003924e64d4801c925f26e400e49199332007203dc07b003901e603c801c807f00fc00e403d807a007201cc039003901f603e801c807700ec00e404d92320132004c9190011243e48c890e91af246446b48af928222ba495c941127123ce4a088f291ab250446a48e9928223a2038c94f00e122c64a788b0915b253c4564913929e24ba455c951115524464a8891291ef254447b48dd92a22372468c95111a122de4a888b6920325544a448ff92aa24aa47dc9551201233e4aa88ce8e3b254c38e42f392a60bca46cc95311fd232e4a988fa9187254c46c471d92861c7245fc9450e390bce48882f280e3232c038404d9186013245ec8bd009922c645f804c801322c400448af915e0022456c8ad001122ae45580089b371d946ccc769143d2c9e3978b268b7f00bc2df4c21802a308260fc015183d2c760198b1c963700d458d4d7d95b62aa2636c5a118d9333e2d08cce9833223460c48a3804a228a696c7211af90d2617f83488ea71c4c3a94d23807e348a68cc2ff1a5933ce1bc8d1897230bdc5c84c2b908633ca613c72b185530264478c26965717e460440eb806603aa167c08b059d0b3604582cc834f02240d341a9811206a2063c023018d0b2e04582ca83df00940f741ed804a07b2074c03301d1083e01a820e841b00d410644ad806e12b2258c037096112be01b84ae891f009c2474565804e2caa021c08d0ac9008601080428acf02342b340c5804603121abc83d06ad365e4448d509b2b0e045f04ca78c22329a5abc84116ad131e01f84c68af702542bd40dd8056037216dc09305b50b6604982d885bb024c16e4b2d84da2cb2591c03f1645087e01e821e843300f410c40ff807603fa0dec0910379087601e821c844300f4110421b807a086a0fcc02d03f1353e0158d4e9a0b149c68248a38e2a1c5c00481ed1146254c47a4d9382ee1a7c6c8c05f080d363e2fc88509b1b0d844284d8b83761c3a6c4c81b0a9e208a5f8cbf10ebd361e28d88029b0b141439387ed0f1535ae3c1873a97fb21045fe4bb390822eca463c7850c9922ee42088388fbb35bc3ee8071118e255445d8d6b0f3e1e740264d83892a12226c0c7b51aff127c3a04d7d8f6a1e2c29387389af7065c1d74d798b0e29e26bbc7af0f6201826bac7b910f935ce12d83ac918b23140384d71850a099a6b7c66d1adb0f5c4374d6b90da21ac1eb83d50cd601326b4c161062d230602689411181359e32b8a7a9acb206c29888209ac718444304d6194f62a046afc657199935760fd80df0679229e45380089ab70d6c4274d598e72127c34f4bd397a60eb248fc951123d355e13083ac9aab24d448ec9551239354e3e988049aa30f8c43e4d4f815a059c06e4d4d83ba076c1d64d4b906a1c8439282670759352632b886a9a8f1e5c4364d45876e21b26a1c2090e2e1d326a0c5730e0d34fe13183ac8bd320bc2f44d3d86c2213a69dc4950e7134e62bc88229a6f12d42f34d358b3220e2699c58714f534c624f8738960b0ed41d6816916092f3e3e08bce9247254c4914d2f85d2106c1c84d2d842a0d62695c5930cfe21fc6188d298c8e0a440b48b2100c1349e38f8b2f89761d7a1abc199033a2cba1a7c35710620d3a639c72b108631ca692c8270e952d7650c8aa714b60b245ae4d2388622c8a690c6930d220182354c68d0d1e0182229c6a90dce14fc2e9444d88a611341a84d1f80ba017c1fe4d1d833a10ca68dc5f518f9346621680f306a5345e52f83bf14e13456017873c9a27102c19c4bb1807a2ec2688c02b005e171a687c87b104605dc14483fc9a1b0b8c1708a3c9a17164430185c49a1327340424d07833217c2242c6490c96121428548c592a62312682c4790a1532d630c8a9e969b00ac01785c8961b0b8c18a431f8c4a2d042de8b4d18f61bac04a8091009e014c34f831f0c3e1c3218fcb41063e173404a808f133201dc37f84e109be1254263431f961a0c7c4fa87270b7a2d043288cb5141219fc3d989e91a071ce467dc57f0bea335a65ac31f009e014c433869f18f7186465c431f961a1c9c2de883b0dd6025404886510cf2282430f870d112a2794431895d133221ac619879513b20c7c39d4b0d961a20ec02780530ca231ec504885d19f62244449869f13ca30cc65a89d89a0333345004cfb93fa2c3463d8a0914021e5c652c65110d531ee5a085bd169b025404786790cfe27d44f4857f0bea1aac63d4b0d8e3e014c586804f0c3e186434f4b0d99ba2d042de867f13d215fc33c89f50be620ec03a80770fee1aac5a68758863f0c7c0fa8b0d10712d064f68b41140a18344f68b41140a329c37585bd13da2d045028ca50b3220f42f589dd19f62794209886306b6277406f83831886276267dc889196f0e144304ca5994a2d0450289ed009e014c30186090d3d329665c86eb13da2d04502883d0b7a166450480950122013c02986510d3e1c34448889519492d064f6804f00a62d0465b8cfb19861a7a663c601198d33ee3758095012233ec2de88450b32))) (q (ReplayFast.packedGroup 6 0x36f41dc8c591619249e1718e4b0b0e249c5a48a1d180a292c727c83f1c9b189442e4e4b8e421ecc43d887d0e7214cc723c1770d2d249e6f489271c33189466d49278b0e260c2e9803705c629fc3298e03105509b6493826d147638645114e45956630145284e199c2e29446028e3b1565301620d835f040a2e6a136c26d141628bc6028a2c996b36f45cd4c058b0e3014514840d16a220ec41f8a33144a08141748363067130164ec89651c1628d45eb8a2505d22d2470f8a3293e31ef439d426d85c632d42f9826d142a27c4534840d07720da42208b0d044639124f8c5f310ca21745eb835b1076290c546841b162109b62f9826d12fa27c4250885d105a20bc39e87391b421f1c602426d85c616942c38e2f1c3210341dc882b071e0e440e7812b0262391c432835b08820c5c14b826d018e234c482871304a1392616483690881391e1dc82e310ca21741ad883b107e11045868a1b1492088c19c4e1985c62ee45088dbd147e336c1af8339040a29ba65ac2e31bd232d450a8e1914d210341b483b908822c34111861d1c8b0ce45dc8a429c3338641718bd71486106c721c35f1621386671d8a8c996b0b8c2d28e19142e32d45358e41881a0da471fc3b9062e0e442218151013605f471ec135018e38e646888e49c6f0dec4324cb5909232d47174e1985c616942c38e1912be266c71b8a11081a0ee441585d30baa0e3c1c88471039e04bc0958131114a22b446688df018e03a41ae83169c6f25844ea8e0b143a2d2450d8e1f9076384270cc58705c6169470f840d06d20ee44158b0d062e174c2ea8391004a07a404c803708e204ac70c4e1f9c3e1c4471b8e391c7720ec5a84e399c3e1c4c7198a6e9c6f38cc5388e3589421ecc39c4e338c3238be1c288649c5b1c7c41d8758924f249c715caab14762afc54a8e2b1445249e4938a0b14722e5c5e1cdef178628dc713c76b10992f0e4b289d916fd249e4938a93142a0db4427876b0ed212845488e271519249e6f48e2f0e2220944938a1913aa258451085f90ba62cac428884d094a28446f587451c16286c42187590ebe0acc5e187f70a9e128430d84d6924f37a471787111c66249c7164e3395520db46578bc3154d249e71582e30b4a263c4e58927081a0da41dc831707220e3c5868441025604c40e181eb057a031c4668d1991b2229438c8250924f28144c888250e2229d470d87130e321c6c55889270be6128460d87390f8e0a3c68c8d211c63035c2e54927956229d450189cb140a26444c782e30ba6175406f8e33124e210c5bf8a4f15760d7c07380e5067222ac10088ef1192158422986e102ba069a493c4a515621d7c0fd892718e6293c1af8338924f1294558875f0eb20acc4c88a051c16272c4c78bc30fee14ec2aa8e31129e025c4934e33894a26445028e0b1406272c4c78409083e106c20e8a4f108625743af8759042e2f0c3fb853b0aaa23244558097129e38c62ca849b091138be1718e2f1c3a285a717c2e31056161c54b8e2d953e38ae2fc8e2986da2142713c7bd1c4b1c7c39c4e238e3e2f02710c41f083a2c0270fc2e31c3b161c4154e1b932228147058ab69c33031c45688d29c2f20fc30e837d10c138560988af29c270d6c18b4e118c3a32da707c08d01121b9a706c83f06f618644304e0b9bf61a4c3488e098f722dac43e4e0793e200540088013125d38162e98e0392461b82700c48f00122482491c4710a7e16bc2d680c10a32248a6ffc2e3105537f645588e49bf721ec43f83f70f71248e247891b1246229438b84ae9bf30bfc10d4be782fe04ac09881a717ce03a26fbc1a71beb22c44784913834e13cc48988f09be700dc2a18927895e00244934df191c62b9247fcae511fe13ca6f7c8511bdb37b41b7836b141537b6508836d145137ae6f5836706da28926f5ca0b06c228326f4cde9152e1acc5454de98d4a1aac544425584aa1e3a6f3caa90cae2a7a6f2c54d0aae137a6f1cdc1090617b26f0c40b077e11026efc2631609377650c8ddb8bf228526ecc5630ac22c026ebc0db07e20caa6eac82f0b82374e23c864c9ba32f3c0308dcf89461cfa6e6c2af056607926e5c2130ec537261318d770f19371e6bb878a9b8b020c2a98793137a09926e1c5570aa612226e0c03f007617b26dfc557098d30fe3898c3e9b7b103420d8a3e9b771f3c3bb4db9832e052a68ac02d1a2936de52e8a4905d2106c1c74db58ab61fe46d9c07f0da136c6016802b065936be39786cd85f220e2365c6cd01021b2a6d6c07d00f21b426d5c5950e5a20e26d4c7290eb1369e17c883903b20ca268cc991140a01824d8c9b11a3221aa6d2cda10d36170a6d1c02f093627426d0c5c702ea170a6cfc2fb0b2e20e26cec0fb06a5346643683c51462195c5174c6985b60a2c612c27f0f19308606c8120983f25442fc899c972f28c451685f914712746183803b007a0d3a4e6c03f007a1d8a4dcc1d5137127261be8a24936326c443549c588160d8c22049c18a0e12224dec78b050a1e4a4dcc28103f126d6174840b06c62c424d8ca5b0cae29624d6c729184126a62fa8c68934b223c61249a18e52307a00ec98d003926764bc89a0933325d44ce499592e226624aac96912a9254e4ca895292a326044a8494f9322253a4a4c989129125164b28944928726144a1494192c2250249cc96d1271) (q (ReplayFast.packedGroup 6 0x1ce40e98e649d5f238c47d8251072a026c09a4ead8e3e3aae3d5873a9d5312842e44ea18e3e1cea739c84f10a21da42f985f9156639cc54a4e099d423822753c1a70dc93a862c9867f169a3a84754836d06d23a9a754c67f10fe0edc2c98b4d05c6189c71f8e1f1d4f29d4752ca0518253a8633f887f076e21ec2c98b4d05c60e244ea8a211a52387c6f68db987ee2dac59085350c9a36e42e44e1f862e214405f85f30b89235e136862711ae2a1c5118e1f06be3a8270fca871c7e29dc5eb8a51180a387c5594e3f85c6103471f4ea19c2e2942720ca5119b6301455948d791ae38267048a1282a310341dc82e3062e0e4422084430136054415e80c711a22322694c87f10f634a43244e0992ea27a41718627182639045334dfb9bf61a0c3428e0891af0b8c1c4867f10fe34ac46b8ea09d47154c6824ea18cfe21fc43d8291076e0e240278c8507fa30c4741cc5f1c9704a41c84d2b8cfe21fc43d82910b262d346958e1302e60184590864d1b7302b46dc4e138b2619fc5e1c6190b89235e1db883d0c06342c43080bf1c2509b61368bc311ae28ac5058a3114762de451c85fb195221443b4876b1bd628cc51b871f097a1ef4639873b10fa0a340fc4927840a311a46bcbc304da249c5558e831552235c54b86a114fa28641b6858105c621442f98a191056213c38887690ed62a8c5538841097a2ecc3de87eb0ebe17bc39d81d301ee086246bca7d152e286446b836d0b020b8c7258319062e079c1db8b53154a2d245518c1b1d3f122c2d94e4b94fa286446b8a7d0182030c54b858113e625fc4dd82e3105618c4317812f0576392c55248d794320b8c328836d109e21443b585ab154e0c5c3de88d69d2f1f8c3ac4e8396f209b2493cbc304da3a0c74b89269d3b19a43328afe9cb30b8c72c4e979d060db474c8e969d370db474cc5fb10a13a5e741836d150e3a5642787690ed629fc54188410e3e12f45d987bd0fd61d7c39c873b092a074c4cc82190b3a3a4e1808838924f249c5bc8abe9d2311ac2474c4f83d207ac6274e8f8bda17ac26184bf0d9e01fc10d492785c60e245bc8a85131e272c5018a9f0b02194c352882b0c6218bc388812b026204bc27182bb156e249c3d9887d10f61e440bb8283055e1a5c132853303aa1cfa15dc47312521c6c27384ed0ee2229c45288b915ca0f040f582bb04f93a362c1858511493a2e6028a3e9d132bc40d34d6386b6358a741ca13142e160432986a51d062884743c5fb0b5e214437180bf06b637ac0d0860f1d0b03dc0904e83942e284c32985811d06284465bc83d0c2232da741c83d0d4a266c4af82e30b9a10341dc882b07220e3c3178131025e073c23988a70c22236c43080eb06b60df419d8a0c9d0339d4415858f8b1e22aa737ce6f109d39fe128890511a539f66f5884e95bf211456f4e7b93ee26fc5804e798e7639545364e778b2218146764e758e3239a62c6882a9cab079c61d4bc39caa09b45e18a3b14462afc1b68e69179a2aca735c7210f562f02734c71f109e1dac55e8cc716ae2ff47354bc39cd2282c4b289d91472308c51a8bc314661da43ec87130e96213c2528deb175f21145d74bc38b222f0c2f98e7389422d5c25e85c7020613725e1cbc3141539a67348e75144239dc53a840d077239cc1b4844104622c3273bca051322164425086010b861a446908b6b0f9221f273ac5911cea17cc68884a11972170c69087c90e820a3443e4e75909a21443b48cc30eca37b44b08b7f143d39ce1dc840d132228145108c2306d22adc2208b0d044630fa72fc3b91562286c72f836b1ce330ec737c231088139a62c88e691cda17cc68882e31562286c4fc836d0942170c2e38d21017e1f2418c81e70e8139a67348e6d8e3e331c5ab8bb30ab639ae0cd86ce9cd32ac47148a1a9ccf1cf439c8e65851e07e2731ca211c922aea730c2c90881397e5588a1b1cbb0db44274e5b81ee0d4a72cc3c11caf07ac18a4e55998209b2611c7b31846348443d4e5385922022611c7c90e4221f414682830e7e1e343c8849b0aaa308a723c82b0c5e18c45a487150a2214f409584f3080222e246bc3b7110509b66f4826d11ae2a1c5508aab1476273c4c98a950ca638161718be78bea15fc702882a91af235c5608be7152628547148a2c97cf235c5608de91c8e28ac5058a31147228bc2bf86530baa214431886e306ce0dbc5f34e479bd2235c5608e531c8e2864554836d1af9394e50b8e29153d391e1718c598b0e20ac2e980371c8e21441b68a1312be3162723c037150a263c62c4e03909a28e262cc6531c05249e39087b30f1621ec43e8b211c8d235e6f488d714f228544bb89eb13662a245168a8b0b020b8c3298e4b151e2d24546883b10ba17cc41585af0b5a1c6438d89290c5e18c437180c30182122c45688a509ce1dc40978c1b11e222e40f381a707820b0c13e48d79bd2392c4938a35145628c4517857f0bea194c2d785ad0ba6175431786310132119c273812b091e031446b8920924f392c17189270be6336c62c857f0bea2a9465acb491545316653d8a7f1502161c5a4492785c6392c6f48c590b0e249c5528b4915461c7c41d885f0ba612943af81fb06b60df41c28cb5148d31661718a7b142e2a6c2bf8b49153220ec62c885e9ca316c418c848b03ce306a62cc35b05c60df41c28a4514d6) (ReplayFast.packedGroup 6 0x27d450c8bbd14fa164c33f8d2b10fe2aa41db836d1c3d2ef650c82e307122ef453683b906d239bc58681e716f22a2c2bf882b0e2227c45ae4edd8e3e1c8455187d9154939be50c8bbd14da0da41dc840d155239bc61d4bbd93ea260460948d7954e1f44552406984da235c0348bbc9daf160c2c288a69d8f1c8439d4e4583b609925deca231c8a0db455f835f14a20d6c5de4e459446189c74c8abf1c8a29dc2068ec51d8d39165118e99157e0e1442f8bd710763912189c0e5114901a646b826d00d20c4c76b89d512c228846098dec9db7210c76cc0f71da13b5e189806906da0da467f8a749dab21142cc8d63042a17c43638eb49da3183c25e85ec99431a843558ca09ac708542628eb4862701a46b183129d97021c045823e9d7f0bfc18084b513a13a9609486489ac73a6467fc9911d490c4e034862712f20c4a653c585018216ba246c583091a16b2650ca930b32317e42280f719fd25e64ab8e9914e9255e72c8ebd05c62d6420683b91d8a11041c8838f161a0c5c15e82310386030465481351396232647288e711562414761825086273afc50840699ac601a41af83691192358c1af83131c9e2772189c2e31ac60c4c1af8ca110fa21ec1fa8c5e86270d7c18986ab12ae277465389ec92af3b544bc8bb886270d7c765879506b6255c43f83b706260c6c05f8edb011e02444ee811d024e329c06f85f3190227b2189c35f004a08cc0f5822f062620147688cdd14013b4676a8bb90be625e47078c770afe174c3348665105616c4238804d1242123a4abc35f0ca20c7c76a8bb90be625e42bf8b8912ad3b2e43e887b07ea0c7c62fcb0b1c9e25a2464ce4f147d01a66b180691192317c6508ed098bf01a41c48c5f1ac623247658ed09da7183466d4ecb961a0edc1dc8ecb10fd3b4643e8eaf876e2c3262fc04f00a20c7c1fe887e91bb1f4c53748c9804a0b8c46e88c9083e1abc62f48dd994223743558eae99433b446098ca10f6628043e889fc9da31ecc3de89890fa22632757c87b11ba1944741c5f50afe255e2e9803717cd232631389570d421ab435588c892af3b1c4ab87b30f7a265e53887d114e5255e0f382e3132e28fc602873b0e3e29ba034c0690d56255c58683b7077221fc43e831f1dae3b2a4bccc130c2225e24abcd6300d21aac35686af0d420b8c4648ed318260c7c4f6887f0b320edc741864891bb21f443d83f5063e2c2c65b897891933af40f581e9004a0b8c31388dd083a10344b889e513c626ac53488c915ca16646948ecb10fa0edc18b80c11d5e3b0c45548dd9d7a189c46e895712e227945348ecb0b3234a24abc3b90886110404482c91c121ef44e348dd9d7a07ac0f482e30c4e0e2443e887b076e0c7c342831707220e3c1fe80c1026a015c47288e711c6237448280eb0676255c534895b147d255e0f384430882022416482bd044608c45728251187e26fc4e3871f165101a66b182e316b239644ab8069083e3b147688b0d076e21fc43e8651063e3b2c5f38ed798263b4e5bc89789da3107c035806900c6396475e82e316b2079c0f48c5f1da63b4443f83b7062e0e441c780c102fa061419d8d190dc617cc5dc89dd1da9346633285a7117234644154ed185c62d64328831f17ce3b5c3ca8c130f7a00a40178ed09da721ec18f8ed898bf07a4762806900c6396475e82e316b2279462f8ecb0f661ef443f8a7114e60edc7618317072203040be88ab117a19942b186e498bf3b14171887d132e0edc51f8391030a0cea4abcd6312ae106c7698c5f1db72f5c76a4ed990fa21ec1fa8b0b005e1d02769c41d0c4e3b1c75e82e313ca36f47698b0d076e21fc765887c9da726ac4f18b59132e1e543de8a731bb2200c1188806932f26ac5ac887b0ca22f9c534895b8c222ee24abc6271ac63b1c75e82e316b23b641db8b0d062e0e440f480c1026a239447388e111d6069c76d8957132e0c7c455887b1d861ecc4fe4957982607a40f38ebd05c62d64017895712b622ac45885830cca20ac76987110e7d3b6e17189e3135622c433286e317ce17cc5d18a689db3189c6b18ec710fe21f418f8ecb17ae304c016802f12d2306c60289849da70b8c5ac8ed31daf089c5eb8b9b1dab25a46094ed38f2a304c014802f12ae2f9c3de8ed192f22634401855f1d9f18342704ecd900a200c15f8dd89d9725c4764c7c916153b1e75e82e316b210341dc8441161a0c5c1c8838f057a0b0c11181e9018204d45cd88e511ce24141288ec31156393c4d14ec38b063ac638c882a9ac73ac43558a15107a358c7634ebf877210343138b0d1d8a3b0c75c4eb19d62107c4b089d51d8e3afc1ad82e307720d741c88a0d030a20fc43085f30c22320450a4ec79d62107c4b089d51d7e3b161dc81a308853ac675883c11d862efc5864ec3878225844ea82e304de0e3c609840d14213ae675e82e3081a0ee41c8838f161a0c5c04d8eb89d8315fc4154eb19d6225844ea8ebf06b60d745de8a0c9d6325844ea8ebd1d622c341dc8ebf9826284275ec2e307863aee06183169d630b8c3138eb1142210341dc831707220e3c0608eb9838604d44728eb791ee07b2758c96113aa304a704c2e3081a0ee41c8838f062e110404d8135052e37c246bc26d11ae38247584eb5802a004401e4eb38ef2145c3be4eb1950e288c55f85931ce70db47394e658e7a)))) (q (q (ReplayFast.packedGroup 6 0x17e43b48a891cda2a6279fcf3d1e7e3cec20d8f499c2e291279fcf3d1e763cfa7a3c4a11e8b16442e34f4386f23d0607b884506a53cfe54f8e1f871226c43ca8cb10ca20b8c1e28b0d03ce387c419873a9e7b343c53d8f3b8cae32c2798c185014204d2706c1871de511be04d809f072a20ac14e8f088487090c313806908de286453e85931e623ce41af836d06d2291c5548e0d14d93ce64f9897f1e6f0b8c1e28cb110da148c72c8f359e4e055c1c84f3194fa106c2068a4714da3cd41b68f309e6b1034536841b148e29f436b8f319c1a2aa2793c673116224fa36bca7d078a0b8c65886511c3d11be12182e300d20f1436b846f13a6257c6588d6f10da0e441c7866b04e63bfe45e88d111ee3bfa78dc01312813bfe1398dd5018e0c6c0e181ec9bab001404d81ed06352d6e75b88bc88df0b8c1e28b5b1e360d6c1af836d06d23c9c1c8838f048204a42c982e3078a32c46b7886d0ca219ac139846f0c3a21845dc85c50b8620b4418883b107a375405f80cd1862193418d89550aa6079c36881e500fe087a237c5930c4e293c4c789cb140629d445e88b111a2239c7988a931dfe11ba799c31b0136031a798ca051322164c3ee8f2d1a131b24363842b1a113cbe009894e9e4f1aac785861d10c22ee441e8a429e173c2c5274f1b96b6164c3138d6f1e02332e6b782e3078a32c443686510cd639646658b59161a0c5c1c8838f03d202fc2e285f31c1e2bfc4608ef3126a241c035806d02fa09443cb8f26999732c432882e3078a1aac5ac8f1b13d6332c6854f1b9ade3c6a780c2e3078a32c4328866b1cb23c045ac8317072222c404d8f2b91a6031a793c5670dcd2d6e7778b5b06be0da4791ca4117ae299a237cefb018e04d418d818503d217642ea846f11552d6e5ad8a411e4335bc4f389730c4e0b8c1e2833b19620e440c2866b1de52d6e41f86271c7e2d6c5334f1b8d5e0b8c1e28cb10cd63bcc1c84eef92ea27a4542836d10a2213c56087690ed6166453f8eef15051b5e12180690836103436b8a13141a284478d8e0d14413c6e20d8a0d12c2284c20483891e460d6c78d841b081a107420f8409119f284c5068f2b0b26266c4b0895f13a60b8c1e28cb11ade21b4328866b1e5a285479088cf15fe09e47934f2d8c0a3c4a795c6a10d561f7450a4f23883628342068409142225841c4837910a23c6e2fc8a151d7f211407b8b431d7e0d4a36bc24300d21b5c78d8f2306b618744324f29817e0c6a793c31b018e3c9604c858b0ba93c8e2068a6708362f5c5204f2191b623b457281a70dce114c29f858b01d2176278fc2d710453c763ec8ab09e3701a412186d71e2f32c4328836d150a186c78b4f1983d60c6a78bc36d150a3c562c98ac69e27211407b835316860d3c17f83010b8611dc01e4f0b8d421aac3ee8a928daf000c36b8f0a9e2319446584f0f907e2e5236bc3c505c60c5c05f85f308361b5c5dc8a409e17103420d8f0b13c6279c4ed837b107e218430189eb1e1b1aac7074f0b8c4e0f1458681e905c60c5c72c8b59083a107c6588d6f10da19ac77988b91162236446980c7013e20ac1ca8f098ee60942783ca4119da29e2782c4a10e811f764228e768daf164c258c4a10b8d000e20e841f05c60f146588d6f10da19443358f0116b22c3472c831703d22bfc46088b1017e24944698f050be61b5c36c87dd018e001c04f882b000612c457247dd950a164c2e244b1909e17e43b484b1117e1f743b885469e0b0b8c1e28317017e21445428f038b263aa2780ca0313ce164c4288eff8be62b1a77ec1e915e53bee2c580a10ba93bde24d85c29de70b8c72c83171162026c47381349a57069c229424385c601a41e28d2b1a1e25fc4f98a191de6090c0358ef705c60f1477d831719620e442d385ab030a17545bc8a8a9df70b8c1e28ef983120e42121cef3143227d44f9897f0c4e0b8c1e28ef9052a3bec1af8369148e29b441f8cb7151615fc4158711196221b41c8838f0cde19c43ca87730482090c4588aa515ee239c3c681350f22025c2aa895105fe33cc0094efb93e625fc77a4ef99de628644f9897f0c4e0b8c1e28ef51def0da45368cb7151615fc4158cb110da0e3c33786710ee6073c13988c1120e094277ac2e3078a3af472c8cb1072219bc77188e111713bce50c8aa906da3bc65548a1913ea26042d2884f1afa1da43b5859915462a9c777c71f10823b445fe8edb176603d407889a10fd6004c01d4eed81860c6a676c83f0b3218446764ee385c63af418b8ee1818204d2695c069083634ac6878e4f148d3b7e35c85d49db31ae42e94d2b9a56343c50c4d2b883616946878a4715520db44278d7d0ed216644228ed91545343e3338cb084db231476f8ae480d30e241368069141625944ec8a3b1a1e28ac33f8d2b10f628e46dc8a2919d21dac3de8a369b7319fc43d887f0b2636e46944d0f9476282c7708a391dc6343a775ca370fa628ca774ca350fa228da773c0df0675343e4ec89650712304c5148d0f06c6393c5124d0f93b225946098ec9076e28a45188ee708820b2451b87bd1a1e21ec2af865116f21b842fa8a2c9dcf1aac5bc8a2c9dcb07ec5ef4ec990fe3b2443e4ee393b225942068c1314513b8651d8a310bf627644b28c131bdd3b7e45c848d114d39be25e85f0977b1aac640406984da0e2417180691556) (q (ReplayFast.packedGroup 6 0x1b2c5108f0b157d054617180691ce61b2c5108abf1322281454f8bab15623014527815106d229d44468d2b04d60f040f58d21063602fc30d8bf282a330145278a0313962afc2d282e31cb234ac4468a75081a0ee4762815107220e3c2208b0d062e01bc095813103d208c411180c7187e39fa695ca031396263c55f88a1157610e43b387d31a562d244158df519222adc38b87150ca2195445c88c11eca22944a587a7076e04c4766841f072134ae41285870e962a4c688c4a5175d32464158df50c62391c38b8715026204bc74486e4975728840348bab111a29d41dc8369161a079c4f8c71f13e12eae51082e300d2228455d8bab1526164446a859114420d7c76d8a4e91ab21047688edb11a92eae21c8a9f05c6161c4158711192217cc688835f149e34ac5d54d11953e161c6fa8439192217cc171882b1406272c4c78e591a22165c2ca8d2b129e293c0df84e89beb19647bf44e98b0e106c19c833b0402174407280e71bb213a432a862f1d4e11cc57844e995fe22e457288a50faa13a42a34d2b8b2e16544a78837105e28141bc8cf3042a0d442158d2700253446171882b0e222eaa648c2e30b0e20ac3888743140628144c8898f0baa174c06f847119220d6c1af8a4f108634ac688861b1ef534463288f7f1a2134ae42188370b2e16547be83549a231944690826b034d32462c385d30baa396464881a70caa2bfc67bc8ed124a12bc0368d2a834f1b8c370817f034e158c6fa48d581be33dc52746cb9ce61b2c511836d1c52213c2fc8769152a39b455946cb9ce6169403483890d96258450b88d50ffa22846888a1b0eca2b7473e884d06b617cc2fc8a150b2233bc42280f71ee22d0c21685570d9d23561718a1f111a28446f6840d077230ec1c8838f08820c5c13a812b02620a5c16680c711aa2432688c96113aa186c250871f18361ce414788730f8e38c403046cb80d20db4714884f0be617e43b4876b0d9634447368a49155e106c4468e5f14dd34462c88d1100d20e24677884501ee2d0c2ab86cf033a3a3c1bc8f8914de103472f46cb8ed60db43658f6b1ed239c61dc8e709f131c7c5d5c4a1175539ce2c98f59144639cc55f4f8786d238fa648c2e3078635a464883169eb319fc7ac4f8585fe3e0e39788389f030bfc58f4f7f825618c27bec215129d3dee41c85c306020bfc249894e9ef30b8c18d80c7000e04c427986369eef085c3ad4f758e3e2eca7b9c1970c993a9e6ec8ea69ee31814747407180e223c27b7c21106a13dae534888d15213c2e3528a9f0d562a4c3508f0b06be18147b54f6d840a2ac27b4c40d1ed13dae2c9867f169a170c2e28c310c8e02fc0b380ad029611e42938317010201cc1db850b0f7222027b4c41b1ed2223453487dd1b7935a61718d689ed329343ee8a909807211407b8c0319dd3d9e3528a1714f63a6c54f4f658f6622026b4c3c31ad13d260d38dd90dcd23ee57288fb04a13b564208ed09d7f023404486e893a3210c2cc80f706a60d3c4ae8301042e274476a84c316e138ce120878c996f17cc5608be58b3233ba121ce29194101a60348243146232dc5158be5145e195c7198a31145e195c65b8a2b14160e2451c89b1170a1e545148df7109a213c5cb835b1bd6385e4228ebf0fba03dc5a1842b085a155c7a74be5848601a465b8a2b1462189c7a48e331c2e2894174841b1ec618745f24f63878e21b47b0c273071d2f9620d866d0cd6275c4b188b911c22194174835b070a0cec5148f3117c9385e70b8a2a9ebf107c20e8ae49c672e147194f5d86f62892719ce3314513d6e37186e1034e14746fa4f49848601a465b8a2b1e9219447acc5931e793d2651c8a0b071221ac5c28795145237dc426884f172e0d6c6f58ebf0fba10ac21686c71e9d3cf630d8ac69d7f259475f8b969bef1da47118a32996f275c4b18a310712199c65b8a2f0d4a16044d8886f170a18c4317827b0a2e0f24097838d009a22c4415893111e211cc3b884f30a7a3a9a65bcf4914723cf4518866713ae258c5058f59144a0d8c514886f10d60f1c1e48cb7145a1aac2fa857f1a361754371852101ce37da7accf5914713d2679e8a310cce275c4b18a0b1bd60dbc2fd884d10de21ac3b483c7079228cc7a48f3f8b323b6a79eca311e7a3cfc51c4f598cce2e145eb8a289e9f276400880150026251279fc667170a28a41c28f3f0bea2da45164f3f8cce21bc1e483c7170a21ac4eb89631e7e3d2651686ab0afe346c2ea86e30a4222c4478817f034d3cfe5c28cb714513cf674c8a309bcf2e6c512491388e61b8c37081a70a7a23ac489871b1149090e12180691eb23cfc1b6835f048601a46f38a97148e2aa470b8f4e9bcf3cfc1af824300d23cf46f38f3b1e91379e79f836d00d2090c6f34e8f8b22211407b834f06a60bfc1808e8f13a1244e2d686e30dc214644894d678cce359a6f3cde719613cfe12180691e7e3d6650c8f539e76285a79fc24300d23cfc70f8f5314fa0b8c1e28b0d062e079c05f8f57952e0b8c1c489b119621e543288d0b1516161c7aac82b0e221cea7a9cf4d152d387e54b8aa91c3e3d3a7a8c4a118353d3e53e8f4d8cba32c279fc24300d23cf479f8f3b1e962a7c79d89ef12f635bc79e82e3078a0e245868e5903d226c46588ccb07220e3c291857d11823bcc415890700d63c227a5c851109e) (ReplayFast.packedGroup 6 0x284420682e307720e3c1c8899b12be189c15e8a150d5a0d746fa8a0c8d5b0b8c1dc840d071e2c34762826f1d710af61dc82e30bea15fc2e98efb190220ac2388185039e229c45588db11ca03a41ae8ee28577169402580690006288c4448a111336257c15d8a17057a32dc50642bd85c60ee42068391026204ac1c7835d188e2c3418b829b038e09bc4bc42bb8c3a0b8c1dc840d072204a42d286270b2619fc71f864d0c9217142e1835d08f2154c0668d05141a250441f8f848097000c034804b0576273c5038a871bb629dc1b482bd0d4a1abc3568ebd1c110af61b4840d0772264c50389cf05c6396475e8b0d062e0e441c7844103d2026c15e82231a322e6c5f38a51152a37d61be8b689bb70e143128d631566301459b8a509ac70e14695c83b177523562fa88c98afe174a15dc889110a23246958b5705c6299c535896f13c626ac35285810ca620ac3888df50c5e18c42718131025e0aec46a8a709a570b8c5418a9d138e262c4ff8a730d4a1604329840d077220ac388838f125218bc1208ab509c631663d987909193189c4648b5705c6299c62c86a10d5629a441e859919da18442f58dbd147e037c684c35f067531666848c5906be28fc5f7c83f17dd316675e8e591356278c4b782e319ee28fc602833b067229bc06f81fb167629a42fa8c589a1336f467bc37d13a320fc5dd48c985c62a0c4e3898b14e610341dc83691d8a110418b8b0d07220e3c72c82bd013607a44648ee292272d2453844e98c1a2baa025c2e30b4a012c27489cf13262a844898a77081a0ee41b48b0d062e39641c78391088207a40958131057a25e2489c003009613a41c289571566301448944e98b4a000c0348889110a27442748b57881a2d3e1dc8e4889d31694444888513a20b8c5358cb71b7a28fc1af833b0672301472c80df03f607f4537883b0d4a26ac4f1896f16ae29a42c3882b1bea1c442748b4e996f20fc650c61d19230df443149d185c62a744e3898b14e610341dc83690886110418b8b0d07220e3c72c81a5057a026c0f48979818e233446c88a51cea0942467c54b0af5012e00185a505c6189c02588cf1f0e29dc1c28f0f14a20d7c19c820512ae2aca467c593119e000a4abc83b1729238e17183c11e31012e0348003081a106c4718a770096106c489cf0f14a1238e2c988cf8cfe1b5e30c8ac68487154428541519ee6191a025c37b11122942001c04b02a2000c5428d0f1551000e0a8804b1552000c12146cb8f561ce2001c1510096288400185a51e2d000e55480031a1e2a12001caa91442000c121cf3b153d0546025815114320db470f82431de229f2121c5a506da164c36b4151809605441b68243048f343c509424382a20db4034804b10ce227421c8f530b4a0db44af89d306c237ac1ad83c505c632c46b7886d0cd6090c7b183911dfe0e3a121ccb10ca2164c2d289610812107c20e8f2d1bb6233a0a8c04b078a3a6459c886d03ce1e540a88f05142505460258cb11d3205447778d6682a3012c65886571e96000e6b785a500063c02025c06900962aac50c8aa906da213c3b4876b15462a9c38f87bd111a39e2025c06902a21b2c5108abf04860d6c1af8369149e29d4446804b19423d9a025cabb14ea2a1450189cb131e2884171824715621d9c3e988e31582391c54f85810ca620ac5a4862f0c62324438b87150262012c1628009101224c42b084f291c729d44e5898f05c6238c54f85810ca620ac6fa862f0c62329c097891291c72aec55887d3139628144c8898f1c8e2a4c2bf882b16921c4455b8be70f6619447b28b6b093e13fc454c73f13721e42123ca851406272c4c78a2105c6091c54f85810ca620ac6fa8956848f1d0c53a83890c4e22a45608a93150a091c33480c318ed22a6502899112f234244e84247950a280c4e5898f14420b8c549857f0ba63204415847119ee238c7988cb7078207ac1ca831b048e22a265bce9d034d090e0a880690d962a1450189cb131e2afc51082e31d7a090c7b38a9f0b02194c41589578c5e18c438884e3026204bc15d8ab711ab1ecc3c8826d93721cea121c15100d21b2c5108abf05c6255c35086ab1526090c65b8a4f11aa106c7b68338848701a40a886cb14422afc54289571406272c4c7826d0486293a4bcc0f706f216645028991108225e44e885f119e60d542158d6284db1ab43578ebd1cb20b8c20d833903fa08045728e9d194e09b24bcc84101ee0c0417f85f10986253a4abca21150a189c4bc888d157634ac5588c050fa6293c7238a931582255a723c3791576288455887670b3203dc4228e470e221c4c55b87b310720c0417f894f15ee26e424a873e9c8f21142cc8a050e961d3425281fb0be20d541a786c90d8e0c0417f842b1c8d255e1718ebd12ae396450189cb131e15fc2e98c81169212ac0d38ab70ca2199474e8f6511723d7c1db88e11e620e42695c2e31a5623545604d2b950a34ac5104e47802a253a695c7430c4e255c75e8e591406272c4c782e311aa316454948d58b32235262cc57f0ba62f9c4158e9d08e233da365c6cb14463a6c54346cb85c61b2c50985fb10a237b46f5888d143e327450d8d2b1ece285c62c85810ca63a1c50a4d2b8e3e210c79f8a150d5615fc2e984a518e6399c24a89411757168474946cb86da38a42fd8e9515810546171838902a2))) (q (q (ReplayFast.packedGroup 6 0x282c034889f146e07bc35086a50d5628bc51685991ba937de3eb82bf101119ae67d8de7117219ac3d0886a9bcf19b46ecc3c910dd375641e860d0bce129425e8a330ece1f4c3a882051eba2da268cc2ff1edd07be03489c910ce227c0018a3713b228c40f78a0a99f70f1c45ac7a310d907be4eb899f12c637646fb8e491a32375451282e919f628cc72382050ea21d346f3834108e22da451680e701ca12ac45788a711f222d457281ef00420afc11c4cfb870a255c515866710d61e5438f8b690e7233ec5164e498ece358c5194e17870a2eea6fbc7cd0fa21f4c51a8a330e4e20ec5d9875b0eb228b40fd84a51bce255c46a8a2a9bcf0d6c1bd8de69bb3106c5128dd5907e0dec5dd49d99392219c0018a3100d2227444c8dd50d421a943558a2f145a166451c8a3107123764505876913b228cc6f58cc71c9137561c48dd51bb328e4518884f195221341ad8deb1c2e28aa6eac4391472275c4b18a3114161da45198dd5101a1fac3f48df71e9e28ac0bd86670bf621bc43583c707923d6a6eaca0b14721da4519871f12ca2ecc5cb88511bd6210c3ad8759042a085c25b84bb007a37547a749d9908a27645058769146612f44d68c730be203ec4a24dd5860233ca5f7c721178127260018a31141601a451d8dd51112221451b8bef0d421a943558a2f145a166441e860d0bce129425e8a330ece1f4c3a8820513922eea5f7ca0b145228c45f78dd89c0703a42ea4bef94520d8c5f78a249bb3103450582c9088e068c22083bb077a275c4cf89631c06397c5158e6d1012158c6ec8aff116a008411e82010406272415d8bba9cdb10343b38a3310762eec38f89c905d2311c19d81fb01be1d7c59d84a511aa28b272fc2c913ae267c4b18e5f1012158c6ec8aff116a008411e8201040627244ab8a329cbf0b244eb899f12c61d9c519883b172a388c4e4879505d2311c40382011bb137560018a39146228ec6ea8a2b141601a472f8ded111a28dc3b58ca89cbf000c51c8a3114763754724ce991455391e38b81ff0e99380e3e687d10fa628d451987270f6609b6136878c9bab000c51c8a0b00d20e246ea835b1bda37ac4468a370ed6380c70bce17172d37560018a0b00d228e46ea88731bee213a6eaca39094237545cb88509c7f09441c74e1f8ac614844014e0d8b0216b26edc1a502c21b8a6eac5910c02170a5e4c09901d524c62c9867f0b89091e2c9867f158d000e0348003009625fc4f98a19048e2aac498889314da10345e48dd514f901c603881a89bab0da41e282e31d7a32c41c884430cba19bc0be8ef2979316941b4840d078a27cc4bf82e3062e2ce479b80bf03ce189c7ab4931809601a400182471556286444f8aa7179224c453e83c513e625fc1718cb110da0e441c78f630cba19bc33887950f2e22c44608aa51b47239c48387210e76079c18d80c10b4e04d4415806b166f073c784493192621a846658da306b60d7c523861d107e39dc6f483c5071232c44368651166e171421680cd01ae052c6184da3926216941e28f390c5332c41718629072124c62d283c513e625fc1718cb110da3d8c1c8838f0f2a1e843cb81571e4e22f4460804d154a18b4468890712621c8441581cf04a201bc39d81e71ef12f2603480030096091c44f841b148e0dec02580030836274452342bd9182241c1e282e305792d763d08802966f1e5c55289b18e42164c2e285c31072033417f8da2848f28641c48889110a29b41dc836916b9012e02589b1048e26c4025800300d22cdc79d8bc9143e224c50885a51c7e0d6c1ae8f0f14192f2679d8a170b26257c4e983c505c632c46b7886d07220e3c7b186510cd61e543cb8129048222f445888c1143a23dc47389070e421e34618864d0aaa2f246ea8134979305ec03586d104a2342c0e18f28966f26c40018069081a2844449804b081a284420d8a0d06f620fc1e28cb1143e106c50684090712195c50b859310da1e5c50e872110720c0417f8da31ccd26c6025800300d226c459b8bc91126343c79d8f8714cd2f266878bc90d561a8479d8a7b1c1a0d7c7904bc9878a0b8c6848cb11ade21b41c88f63179219ac3338795117a2a0c468879715021c8439d81e71e652cde2068b371a1e299a59bc41b11262cdc35086ab1bb632c2706cf0714f5376e3338f071acd2cde1c28b36923b247476b882b1d2216ca5e4c9e70cce376a59bc40d083a106c20f83c5196235bc436866b0cce25cc4f389af14822a0c41f87a3116223c45e48f48857b2ce470682bc9363012c00189b1166d332e2c885931bd12cde2d28e1f1e763e1c535861d0b26332c1ad835f166e28fa70fccb71b7938262c485d291c7001404d88e304a1346616287a3100934260118025063533b63b389789363012c1e2800305c60e246768d19070a32c46b789b10cd6195c3d1897b13de22e44708e0907223cc47878d091489382632b841b1e1e29126edc08d01121b9268cc0690006012c67688931e762a72676c0030096164c6588c598ca21b5a4bcc2bb10c51ab60468dd8857b0e540f48250857720ec41f8a488097000c17180690096288c4448a11081a0aec50982bd0d421a943558a17142a20f42cc861119da17ac50680df06ba0cea15ec88914220ee4206899b12be274c171838f04820af450b85810ca620ac31789290e22138c62c8a1c857b) (ReplayFast.packedGroup 6 0xc5c05f891d150609f45488227149a33bc2cc8f4d1539089e1b683c505c6089c18a4b47881a29cc20d8a4d06da0f141718317017e2d1c54181bb1b7209f45484b4786da0b8c1e28317017e24767398a9d0d663d1c54843c383de247431083c292b706ec6dc43c381c60f1417181ef0786256c658886d0f2a1e5c742836d06be2a4c55b8a4f0e4206ec07b88451b722e9c05f8a9f063619740f38b4715093a1659c8caf03ce3b1c55b495b83de038c1e183c505c61b544ad836d06be263c4e58a031d0a32c44368cfb071e0e443ca87a10f2e09040ab8aff11722adc46d88e111b21c847628f271e621e342bf85db0f2215544158471039e1c741288743052a1fe2762c587025e04c441580e9039e176c23888a49d0b107420f895b06da280c4e5898f06be0f141718e85150a15fc658886d19f63ae4338866f0f2e1f5445888c111ce237c4838e030cba3b1418d4e038afe03042d58e029d8b0b8c11981e9045e094440483950a7e3cc42ed4eb9996233ec753c6710cde3882742c95b06da280c4c783c505c616947318a9f0b0e20ac3888cb110da33ec33086630f2a22e445888d911a63a1418d80c7000a11ba742c1e7168d396633086631c41256e1e282e316b20c5c72c895b1d0a32bc658839114062a14338866f0b4e16ac32e88b90baa23847984e859d0a32bc658865d15093a1620e8e5905c62d641e28caf196221b45018a850ce219bc3cb82bc9c8304c409580c687872aec1e18a9106da0f141718b39062e02fc0dd8db9149a106c113cb9b044e213a6dcc3791d090f0e1e1836d12b70f141718317017e128478885ca81c707bc0718e411446188c6dc8a11077210341718391110e1b5475c831708863a9c0a9809b02fa28540d4895b11d6283446180eb06753ae61ad835d10c220fc5064ea7943e36e450883b9081a0b8c1c8838f110e266c36a8317161a110c22080bf02a6026c0e1826f02fa0b047538a130afe20ac0d488a3177223ac50688cb041e311a753c8870d121714417885c9b73188c17183891b722df450a4db9910e25844ea8e8f143a0e14430883b143636e45a48e9b8afe284a73fc9b5149937de6fb8ae49ce7164c33a85c49c83038c0f78e411ce62af45ab8a769ce7187c73f8e729d171a3c43f4e7f910e336c42e8865107e0d6c73f8e8b14dd39ce4438a73081a0ee41b48b0d0882088c5cd8a4d0c462ee2720c0e303de23cc30f88951c6e390272fc5811691302644a8e5f0f660c7c43d48f3912a187c4be885d105a34544d2868f1829038e0f786d501c628846048a111bda10341dc82e318760c5c1c783910886070c137815302fa07b40d488f311f130260718a2303de223c5108e730d423a6c50a8607181225844ea89a49d3725844ea8a230d66304c50b4e898bee2132739c2e303de3a2450a8e731d36284a74ec6c50d863ad274dc607111e25844ea8e8f1826287450b8581169220ac50d87111eea12f4420875f05661fdc3618c0913493a26447896113aa0b8c1c48db9142615fc2fb8e8f143a2d2450d871f1902174c42880df094a0d6c6f58c73037618847338121091602fc2d84db9911e25844ea86891b72382c50b8a1d0b0e2d247448a1a9d230234045880897031f1c5c04e8783760de422e4e5f9d1e33fe39087b3005a00bc39f497d99fe25f26eac02b005e25d434485ca99ff024404a86eb0e1d33a62c885c4992b06ec3058c9481c7038c48ece79123a2aec73f8a74923b39e46578e7914e6103472f8ce881c737540f780e30d4224744e48abf19fe2a4c3038c09140a26444d24cff8d6633fc54f497d8122025438642359812002c4be86790b3208d432481b30295386e344887e93b300dc01985d6923b1a8455d8abd123a2a443038c09131a28044d2491d931a28041c486b3153a36e41e1ca8304fb17dc71440e39baa07bc74389d905c607bc4e48991140a06ec31080e3152639cc5428235153e160441587111d1e2adc5a48ab11eea12f4420875f05661fdc361856d0e1908d633c86bd0e11038e0f789c907120b8c70d8a850afe280c4e58a051322263c36a882b1d1e33fc55b8a9f0fa23b0c5a4871b04fa12bc3b884e709da1dd411a880510060afc02180e3126a030c32f891c846b3a4411a8233100e0f0c74ac0431d27013449d4e918afe3af47488e2101c608c411382a0895f18dc31781310256196c579427d878207ac16282490f3609f21e1c2e307863bb2071caff1172249457288a5095e038c2ed4e9185c6396475e831915f622e2747cb5307ee269270dca0513221a2470d8db9153e161c5a48ab11d13388c3e38b6b10fd3a1e55d8abd140226341b68e87109e38a43b485f3155e1c7c0dd8e89150617dc54884bd10821d7c0fd8b9b149a3b6c6398c950b3a166c01c4e898d12128471185cb0f8e1f2406b80609d0f26345008409083629340dd862106f211741fa8b6b0d5215cc3874e7f881a39da6eacdd503dd39e61b6836914e939de1dc8e609ce7181c3448e718b222b1a736c6131cc719d478a4aeb8c0e2baa6eacdd513b2223c731836d109e0db43b58e5e9cc729d41dc8e629cbf2aec7388a729bab10344ec888f14ea37b46578a7293b32afc55e89c986da32ba0f7c069000627244ec81ef1baa28c2724c83b10c537564498a29170a195c51786671456164c62c41ef93b2272443380031462)) (q (ReplayFast.packedGroup 6 0x152c2634e03895212ac5734df787f20fec030495990fa21ec39d817712b136e61f583ed1a42018429a887a9b47050c3264d098af2137a676c477098d30161d782830769300e14d81c7049d2f9665d83b3055a35c228dc86d10d60f4c1e8851b1d292f66413831497af27d4009801112a12ee63938e96974f0ddc1a84b8b86fe2f82599c89317ad2bf62e285c702ee2e2a48ecdd71665089e3898afc83d307bc31081e8844b004c00a803a83d3089411381e888df06ec09342278712219c11383fe83d3038c0f781e9081a106c204891d174d07a60f4840d0836102407181ef08de2e9e53a8897174d11be112840d08de36f47a6836d14d6213c42887690bee29bc79f8a6888df0894113c1ef01c6225c2bc8cb10ca2362a0f4c1ef03d217cc3098e29150907a6112840d0812038c0f781e91b7a299c1138f1109422b1c2e5882f106e0454081835283d3038c0f78897083610240f4846e974f3a1c527471d805600bc2e5446f9d0e29020f4c579112e25f4113802903d206ec411870f05ae1a2c343806083d3225c4be8bcf0d1607a2112c0e303de1c741128891083629442068a770c3e38da112c46f1122103420d8ba7081a224420d8dd5044a2ee4448897d16fd11be30f889108de2ee65dc8dbc88df224466d897d081a106c1718e3712d2292460c8e8f08de397c5254ba78c2a3c8a5a3cb4914fd1c760f786210e3925e625187388e3b103407181ef0e3a26445028abf14ea222c4bc8b6b0d1a15dc6c5471d881a106c20483890e3a2d1c5288a77112e06ec1bc8461051210140bb8b558af21c3a5a3c88b12fa0db4206841b07121ef45a3868d02ee2d541fe828d1d422f345374b5596d600a4015896903760de40934b478f7a26c6445887a8e3b103420d840912f21c720f4c897179e06e40f44979911623ee3de887c91c7160431848178f7a21ea38eca5114ee225c74346b185ae207a113c57916a907a622f88170e1d038e0f780e300de287c0f4822712be274c1e282e3196221b467d838f0722197433786710f2a1e5c45888c11b4628721e1c1c304de0942113c95f13a61b541e282e3196221b467d838f07221e840ab88b111823c9c46988f90c5a20ac0e781ed1c820c6a0f4c41b081a283450881e90c3e0f0a0f4c2270c42287c0f486a1083628344cd895f13a632c475c865d0d72285c5f28a1483d3284c4cd895f13a60f1436a8cb110da33ec3d081e90cc6238a113c621143e089c4e9895f0836283420f83c505c632c467d865d0cde19c450b8aff1182236c47c86b1142a1af45f246b18afe380c415831b038b07140f642279426288450f822706b6106c506840912c20f14658886d19f619443ca87a10f2e287438e8979142a23ec206841d0836107c4cd895f13a6198c57f88db12160b2c3588e5892f3164478946b18b0e1ac442588090a7e14f42ed8637026203a2358c6b11c46286a47dca1311c7398c50b471d8ca2106c50684091336257c4e983890fa61f5450d8e59108626c450b4227878a0b8c43687950f2e2874390831503ce1cea037c0e303de01bc11346298ece1f4c748446f94d60f0c52242bb912a3842112ca67078629020f4cf270d6a3882037c61f078a0b8c36a862916ae08946848cb110da33ec1c783910f2a1e843cb815708de22c44608aff117225e44738907126a0d7c5a382bb0cba01bc0f482511d1a01ac4158135000e1c743b380431bed07a60f481cf0636169c415406f80da01bc471813485772d5c1af8b4702ae11bc45c82e30daa0aec79387670fa6391c47d446f80c6019403389e308de22546028cdb1cf525e617183c5167207a40f381571a122304483825100d63bcc3168f54857b010c40442258c520af41ad841d08362d5c1e282e3196221b467d87a10f2e2d1c5d3846f044a198c72c88c111721f544838ced0576391c128839511f704c431688a5045f1c54415422596ae106c1e2886d08de2e9c5a387970f4233ec65882bd083a107c47d86711d4e22c446088e7120e1f541ad82e319da0aec7238251072a04d4060831b044a08bc3a8853f101123ee5ab846f174e2d1c1ad82e30daa3c9c0b0815719da0aec3e9831b1c8e0e544bc88fa85770aec5ec4979845e0894119835b0faa202429f875112f10af620d8b57057a11be4f183c313b50af61e2886d0f2e1e846588cfb16ae106c5d3841d05c635a445888c111a6241c59c8317057a07a4237865d018d2e9e4b383c312dd2d1e4d583c3134518a61e282e30daa271c4c589ff168e32c44368f63071e0e445d3836906be18a25d3c1570a4623044a588bd078a0b8c59c83170f4a07a404d877311563a047618f26968f106c2068629949a29cc1e1c8951c6d089e07181ef0786188411389c9140a1a845a3862906b60d7c73c8a4f174e1acc5498c03108a33bc07b842d085616742cd85ef129e12e40094ba7844e27241af8a4f0d422a7c5f28a930d761ae454f8e790376280c4e5898f078a0b8c658886d19f619443d087070abe2e9c33888b115fe239c6fb823306363b841c84629968e36e41e286289b73089c4e48a03131e0f1417186d51e6e3be477a4b47844e272450189cb131e32c467d8db90836293c50189cb131e1a845d38ea70d722d1a6dcca9f0d6a39625d3ce6315092d1e5f28a92844f2aec113891d8be638a2113cabb168e0db41e286a105c6) (ReplayFast.packedGroup 6 0x2c4e64de38016378a690c00b1a412f3e0058bce8d53002c3544b0580162c126bbc00b1aed2e960058ba496ff002c5bf4c138016304a4d2c00b13492dae0058b6a9833002c60c4b0b80162c2a594c00b16512c3e0058b0e80c3002c03047b980161ee2584c00b16113cfe0bb816b07613a3e293850897db05a40a5492f801600f401d808507e623ec00e892f1112223c4a7895106fe3a3c17a835506520cac4218943193a2fb44cc4e8f925e222447d89551d1e253a789c28104c924be005892f11f60fcc03d887d05160b6a77cc28705b524be00583f3010a24bc5c0887c925f0fcc77c84630702253c5e5892f10f93be61f9817110fd395e3e2887c91f722341f988fa925f002c3d98949007a00fc72b883505be20c417a89551df21a4c3428999125e16045a4875f12853be60058085174a3a3e00e8f171281395e0058085170221e4349868f02ea26644a8832b0bf6316a3b1c8410ec536c6005888f1d1d34f630f8cda9a2b03f41a94cff8e4e1fbc7804b33832605324c6c98d043526464478c70931b0acc7a449658b0e25924c4c571103125c620b8b0092cb1acc2ea40578b0e1a8c2ea402f8cce31f2016c88910bd00ae2bf85d68053191c007c55b0f1500361bc80f7171d002e017802d0056002c4c687bd0e81002e007800b001a25944c88057128600ac67f8989005220fc017802d0f9e1d043ca8b3310be22244b84b33805a00bc3a08795005633fc4c4800f001600344b2899100ae250c3e7802906f625c64a0897112db1d9c63f40598562086a02bc02f005a306a015c05700160034007895312ca26440158945005200bc0168b330e8225c43ca8aec80af015c0178059005a25b25a6c379037611624b2c00f001a002c4a08d3d1a2a0d6c1b68f1292c31f4c3a8429f853e25820e4c1c903820c524b0c29908811ba617685851055150637485410acd06f604c8af28053003c006800b005206f44a7402980522594015cd15005600b41c1832c837b25840de496987d20cba4b0c02912ca34541ad8db0837b213c5a6896080d3197443740558b0219742d7404b9122336a014c04b12e225a420980290be6012c4b8896906ba003c006800b0c4a3be2014c96900d20b84025897106ba015401580290676037c0de811e987b0f2c72b427587960c5413a8440837b06840de818f0316012c4b8896906ba3454007800d0016110c61e83b71e8d3bce3028f449dcf199c619423584c20ed2034c04b12e2002c006800f00d2254c1e78235133a182c4b482e106ba00ac01484130676037c779811e80d3012c4b889690016003c006835d1dce221c4458069129d3b9e025897112d2104c170835d1dce3cfa7a4c2ab0f193cfe005800f001a08d44ce860b005600a479f81229e8f0ebc49c4f3f8016003c006804b046a26741848b79070d3ce613087929e6f0ad421a4235801e0034005894112d2012c4b8823512a63cce1e7841305c20d7418a833904463aea4c2c65d186508d611a8887009625c44b48413001e0034005862312820b841ae8339040a2612791c40f1dfb080419c4ebb879e1102208c2e106ba1044073833a989b07ac77e4975879a3aea11ac00f001a002c4a7823512ea17dc4b4804b12e20d744284c3d86ba102c61e471d81be313211ac00f001a002c2d28617046a254c38e8651009630cc4b84f1986ba110a78ac6511865012e02589910c4a012c4c88385001600ac0148123024e06bc5b480fe9e13225460ec61f10c9012e0258d15005600b460e896507ba0cba6eac2190eb530764b4800f001a002c60e4d3d909e2d36017802d169930764a0802f005a34f45a6c7691839260604d8132916b0f5445a496d8e821f2c390873c922f164c2e4446f9162245a034c01d1e32213a025c96912da11bc034800f001a002c4a789531e2a25141b0804b1d322d344c04c098bee21425a6c00d0016003c78a894506c2106c174833b01be3c22025c00d0016003c78a8945046a012c4c042358016003c00689990c2e3752034c00d0016003c23789531e2a22244b4823500d225b211ac96d05d208d4311882b001a002c0078889169a30244a44b4d8e26261666d8984846b2d34444800f001a002c2bf8581133a24bc30486bd04692d36007800d0016266430a8dd488df25b45a6896908de3c8c4b24f2d8cde21aa237c2e9001e003400583c508de3ca44a78851062e32c42f9800f001a002c32885ab0e3a2662794c623112a38ba071c30901c511be015802906b60d844c8862308dd2d364b6800f001a002c4c08f23128a3cec4978cb1001e00340058667169a164c4cc4f239a2a00ac016837f06593c8623484f087b322c448b83d89e3300bc016876518393c5e1b38cae9e2b3454015802d07e60cba789cdb112c93c3e1ee83ac9e170aa416d4f09805600a40dd8621023d056e223815b08813c1e782844302ba056463b4f0582c6057c63b4f0184c21e325a6c00f001a002c3288667169a266277fc7e317653be6428894e9deb06740cb83b09de706842214ef18592354a777c3cf06293bb61e783169dc72244770c61f10b93b5e16489c49d9b1eb43c54ec58cce2e1268ac8351a293ae616489409d4f199c4374e9783421b8a743c5530c993a160c881bc9d0317fc6744e638f6e1ed40304e59840a1c5419e8e4181ca22aa71bc3831c430364195454b8902))))) (q (q (q (ReplayFast.packedGroup 6 0xf6e23783da992f098c3c64af5809e27d42f985fb0bf22bd44f489ed01b233a2631c40b18c512064f6857f094a013c4fa807500e601dc4f684c70ba6120423f8f9897970b8419e4bbd85ea2e9a375c5f51779049e3d6887a809f013c4f4812718f62812093c04f13d2184c0938091012a1c1c03b80730dd639c43694b41908a33aa4bec7f90f1916f600b814a824f013c4f486750b79013e0278095012201d403980770afe16044f68b411c0e182c35e8706809f188464b804f13ca2f2c5048091011e01d4039807712fa225444b8a0514023e745a086eb1c0e19742d780bf195a049a64bc04f13ca2f2c5048095012201d403980770be625f444a8897140a28047ce8af513da1c1c3758e07194619742c08d5b1d3d013e310804e97c70f4c5b1c67110dd013e0278a051f3a27b45b18be3192d3a7e04a8091011e049c09280bf0bca3a7c26c404f979628242d28623009e0e0c7d9883d107e3e827d9c623179628242d2804f198b0e0c431404f80ea01cc03b8f4f009e0df44ee8f3313a9013e048808f009e049c09280ab01b92f8e5f189ed0bee33144284be3812a023c3058be29f630d9419f4df986a637e41a74d4f8c5e21ac2718d4e9f5b076c1da4f738b3e20e2768c61f10c52c4e2d08b129d5307d41974d4f8f2a1e2a5fdcbfb0b5934061df886c99c70f442204bcb99c6221c5e58a0499f3141c3234ce38c4225f25e5c88b17951bae04a80910dd61c1a643c76b18fd2f2e44789e5140233145e546eb8d7a1baa5e5cbcb13da18847ce4bcb8c16328c4274b6386ca33e46434af9911a2f2a241c483098d27f6065811c8e6309dc22046eb9f3a27b20f1cb63140a1c7c4fc872113fa1c4404a8093011e078c42685f309c2137c39884a50e961f343e78af883c71c7c4fc872103c628245b18a05012a024c03a80770eca28043de8fac83c71c94391808503c61bac2de805300ee1c8466789e113fa013c433871f19c61a7c3288095012633344358b8514021e544f28ce7912e208a671c1e31682173403b8723098e025404784a109b530e60a483b295eb16f45a085f90bee339a0f1cb63140a20cc04a809103c62bd438389f5187217ec56389e898732bd461c89e910662b1a61ccc39017e078c419807500e601dc02987210e46142c32380551c0d30e60f18091012a2bd438389f5106617144f48b63140a17ec0478c5b024d2bd60f1883300ea01cc03b80530be61c8439187250a1602143238e0715ea27a40668ea895eb1c8c392808516c6281457a88510122023c1ad811d01de338c4ee4af5817e01520f1c1e30be62d8c5028095012601d403b871f0e4227e43fd884d0eca28047d8881c83c72d8c5028f9d13da1c844fe81e313ea30e45008af519461e5c426886b0db2200a61cc721012a024c03a80770e3e3ec47d641e38e422d8c5028f9d13da1a84419807500e601dc35e8e07158e25f44fe89e90cba078c44b8d0083c727a42c0865d106a279461c81e310de2e141db8f7313c130e64fe8b63140a3e744f68867106a20cc4168091011e01d40398051009e01dc00b826701e2047c0658ed11a9e3d3c20389f9076630e45a44fb1812a023c391873109b613842ef8dbe9d273a4c2b34c85926a159a5b1cb630c1a187c642871f0e420254047872300ee2d8c30684c709b6122c4f6831f10661b5c4f4857f0c3e27d4029850b0be601d403986471c0e194c2d64f998d421a8c7cc4faf8cba21aa7d6c7fb10392d8e390871f012a024c047807500ee2d8c50087fb103a1cc42704fab829219327d4c66719992d8e39089fd0e3e27e43888095011e27543b384df094a2d8a7d3cd4d04313e86048808f00e63e827cecf9d0bee32e44f44eed85c23bb2150c4210fae0afc10082a09f4b165477b4fa389161ce27d0c127024a02ac07f4bfb89162fec4354761905a1d827cfc84310713e7604a808f1972137c27089e9094a122c2bf80950122174c35086ab13ea1c1c7cdc6510b593e663238e069f2f03642e24f9589be33b42704f938f6a12643c5855909112bbe2128f9102ce2bba7c8c37306553e3e17b82f5147e0efc51e4f8d87d23e2e17b83ac9f130d5402c83529f0f098c3c84f7d865a0ca40b98f7c9f0b0bdc19483e787ca0f9c0304f7f85f21c9419683290e761cf40b985351efb0a440304f7b86060c144aa4f7990d621bc3d083c911713dce1d98f718252238a7b6c5911ed93dbe392873e9edb180c2e14f6b8b42167c4aa458f8a6e05dc030458d8b1a163a7b4c2f71c413d9e152881c9ebf3d6c34786a9174a3d761f5887c9eb721fc43d83ed174906ae4498f5b08ba06ac0304f5b91260b5c22d4f5793ba004c008801512a93d56391872512a9344e53b8a651a2629427a9c579112e1c3a7a5c04d129a1e92743c5931d0e30c27a4c5f51c113d1e170835d06713d162b1866518f138260d286690dc5152e270854b09b936e62338e088017002c6dc491d801624726fbc00b1bed3a760058e9c844b002c1124b8180162e02731c00b1cc535d60058d749c17002c70549598016256257ec00b15f934a60058d289d93002c7644dfb801637ea75ac00b1d6937460058dd09847002c6114dc9801637226efc00b1bbd01ee005807a9b5b002c6d64dc78016371a03cc00b00f100ee005803a80fb002c03e403d801600f26e0c00b1b8100fe005803e939b) (q (ReplayFast.packedGroup 6 0xd9453483dd1ed11cc613d873083570d8c17581fd188d013e02781aa8b1f013c2c74f7d809e3df27c2c04f1f093d7e0278f5e9eb7013c7ad4f7f809e3dfa6d8c04f1b61002e027800a923b013c48e4df7809e37da74ec04f1d392e060278b809cc7013c7314d75809e35d2705c04f1c152566027895895fb013c57e4d29809e34a2764c04f1d9137460278dd09847013c6114dc9809e37226efc04f1bbd371e0278dc68027013c0094011809e004200ac04f002934860278d20979f013c5e74d23809e348a354c04f0d512c160278b049aef013c6bb49ad809e26b25d2c04f17492dfe0278b7e9827013c60949a5809e26925b5c04f16d530660278c189617013c58545bf809e16fa594c04f16512c8e0278b2280c3013c03047b9809e1ee2584c04f1611402e13d83d8a013013c0298011002a004c01f875ca00f013c340867d00c13cbe02780151e5d40162098a72a007291c1028aa2a00320b44178fda9fff0d944274ffd91222de21f3c04f07cd3fee0bb84029d270a4414783309bb71b846ed8e929ff31ca439589409fef189426b4ff5809e1ee43c64ff38c1e179a7f8c04f07da0fac1ce8061161613fc3254f1b809e005478d4fef809e37dc3de8d309403013c42183550ebe28043ad4fed82d630327f5ca49148e293c64e8a4c9af706746bd4da9906220d43af8da91fd30acc10c4fe7809e1a1c34580609fcb1e443c582af04c93f8e02780130022005449c4fe18f161e3c39782ad04c93f7e0ba832a9bf7013c4448dfa9fbb013c3de8d3112b13f3e2fa8fce9fb7013c2508ac70e721cf46d08537051e01827eac7390e821c940fc4fbd8aa211fc2844fbb8036140c1334fa1809e13fc030867b027a19227cec6070e1130360c98c0c9f271e5c51a4f8782860eca789c25b0f1923d62bc87069197232c47a4eb583761c324c0c6350c5e06244c04e7b85ae118a722c1990179380e20d82e9068137ce07680789bc707bc5134dcb84fe0b626e2c0a50265367612087789acf18242f34c378bea30da681c7d91469338606285b299bb0dec1a84cc38c3e135a65cca2705d22892655c5290a1531962fa86a30dc131561ae8c5498a30d741b48a0c989f193c323816b029530f602d869e981b02cc0a54225809e00441124bb19ace29f432e8a96966f1334268853896572bd4327864702d614bc34f4af58a9214942bd4a0982e6101a502c04f0026005400889529403066459149e58566014a4eec0fd0bd5014e02780529247209449141e9861207a2001c309000513d639684f48fe720b44f247f1860227723b0c04f02ce01823aec7610eb91a663f880830fe51a5634a805d0d3112be2c084ae834f383c0d349fd806e380a4fcc025189d13d627a8f9293eb260c73d49ed86d230f24bcc7bf12f111b62368df293d3156c6e249e59066378a4d0c841134127863958dca93bb21146ce49d58e5e3e1a38ec273166d078e1558e44812707547894091809e004c0088015128502160278013002200544ca4077981a01d60278011002a004c4e64073809e2ec2029c0131d69014654386eb1529013e029807700ea01cc0288f4f010a013c1b58090809f0214027809199ee2812027c05300ee01d403980511e9e013c4fa8f9d13d2330c59589ec811f211469a408580a601dc03a807300a23d3c4ee835d010a281462280851972014c03b807500e601447a789dd06ba3e84502408593ba0214504805303c63374500808f03ce1cec4ea82c9012227e43b38ce08123014431281e313ba023c0f3873b1f76013c02980851412337403b807500e610e441d8cdb10ea10d40f787f713c23e9c3ad408f80ee01d403980511e9e0b84029835d0122023c18c80bf0c4a1c7408f408598a21e5404289e9009e27d4333807700ea01cc0288f4f1866014e0298a0513ca0e14049448187c621fa049c053140a279404980911a0628244448c6507c6118a18fc66717f5014e02989d4812b122c3a0405380a6282402789f518a21e5404289e90bf601dc03a807300a238a47a7408583c62f02029c9e5010a014c5004085812a024c7de888d1045014e03b807500e601444e48f4e80a3120418f8a0513aa01441b789e480a3014c0fa805080a727f4042849503c6014c39c49fd863e281424089d506ce27741ad8091011e03bc4fe405380a20c7c5028af50e6e32ac4264051863e281424089d506ce277417a835b03c6014402983290e760fcc7de8fbb0f950c7e240835b16d20c7a681cb691a0627b263dc41b173512067ea8a0516ce3f54502831f9fb22bd463d89e9063e025404784810c4a137a7ecc83b1faf0e0c5dd4fd595ea2142655c1e30e723ef46558a009fa7199c68d4d0398a21e540f187391a0612844f44af5809e27d457a8a0518f627a42fa8b6713d933863ca8fbb19c220127e8c83f06ee2eea681c04f13ea078c62886670f2a340a7e7c6671f9b15fc5fd4c9386ba324a7e5c4131f9308147a34fc7860620e27e2c1d30ebd3f0e4dc83ac9f771e543d98fba9f83209c6234fbf85ea211407b837506a93ef63ca87bd1f7731445044fb98032052a7dbc1d30e793ed63558be69f67037c3754fa193d23e760278e9913e93e661e288709ab70efc76b4c519ab627a40278c509d3f126c2e44e2f878a21b26adc61b197133a62098f46995b0d9c4274ca3912638ba237c3e91101) (ReplayFast.packedGroup 6 0x289c5128a35145642f451950d78bee266286ac7f700e9434e757832ea1a3298c51c82e30721433e53280e3147540be8178a56a19b1e5c54750cb85c60ee41c850c9892a01ea863cd0508f201f2862c2f50659340e6818a32a1872ae43ec8ab299d7004400e4ad1907e33aa561cac3149e0d7453a4ac395862b42860c2f5181d42fe2cf85a100f9052e056814aa17b0ba485dc57f169142e62cf85a100f542de5438ca9155542d65438e891529100e02e805f0805429651f8a4b214a2832859c303056242c612e81e4a15f0ad4156878ca15b2884531806f147142ae44b881ea1531e5c680414b82ce052a853c1ef14c92f761718bdca14b0b243e7903081bb048c092816d01b9428e389874ca1432a0c2bf8a90a13f2a043898a7ea13b400c50c509b96d6220284cceaf212f0dcc194509594ae15fc52a509386fe3882848cded109d3c7678e8ab6a11f2134558508d952a1aac555508b95461aac546508995221aac55350878e562c92842ca930d562aa2841c88110f60f8c450508187da018283fc35b06c20d547ab507d908217b283dc14302e60eca83ccb1b067141de29b878a9b8f018427f8dc6a0eb0bdc3c687af1aee3e1e1f38f86a0e706640c983b49d6b2acc32e8a989d17225c75a4cf98b3e33e24d2c88f1d162692838c52d0a661c3a837c42b08c141b658583f5084a0de422d4e5787f2395a4b4c2f712d141ae2c98e871a0a1932834c67f0b263b2443d87b3170205a40b98e870c9a34142e45067903e0a8c6e550658922136c2928488a0c7018475785eea0c314cc7574c118af2304282fc61320b53bce06c8ef29c2b04ac70a505d8e3e01da82dc71f1fb541660cb82fd076a35ec1418266a0af28643b58aa6a0a7414c1da505581ee0de41a7505385560d62828c3c51a8d413e37986ef0b854136261803ea09727943af5035898a10b42159034a09310941d75047854e207a822c55b033a0ad4009504381f616742f85041885a01cc17a8373085608941aa5035802640d281fc7ef0fda089281ec7e90fd6089281dc82110320a2c16c503991ee22f281bc5071fc940d626184c5002200fa819c0150022004c4ce50318f2e2012816c76b14353a965c283910ca23a925cecb9d00c1409e3958729007540763ad821700ed3e8630b8fe70b89232e0fb8f7d0e7d0a6e25c85e884df1b047d041c183820a6c13788caa0330a9416d50139112404c1c2845aa02714dc145806102d63cfc1d782a306060b6c3d682669cb70de45c745ef81aa0caa21ec5f90cce21bc60486ab087a1b8a2f4c5e90bdd300631082f5108a3efc07b8e5b19e630040394eaf87e20fbc0304d8b9b16192273bc5931862362e323814309fe018214fc3cf053e110418a82750446232e10788cb03d906f62098715037931264158715189135ce4198793137a078a66cc59f0b42250a5cfc83d0c063362599c3eb1ae506f61e7835d05c20ce419d8c3315da09d418b81c902c2148c0de4269850609a248ec76b100516e64448e0a889b21fc43d87c31bed112e0fa873e87ef112c1fb884e871720ac1c5877887ef164480c8a8d106616541fb8a951666295c2cb899d1c4612843ca873d1c5e4072225c591106e20cc1ad90131486409c225884d20322e7c5008a8c889717cc2c89013148639dc53490270856165c2ca899d085a004c7578a9107ee2a545998a570b262a242258a2d1e7632c45458651112e15c46c5444b8b22404c5218e7714d2409c21585970b2a2674216801306b63abc54883f7152a164c5448837105e16e471083b7089a112c48e886f16be15ac328870f151516e62c8835b0b2e16544ce883703a616e2813c5912026290c1ad85970b2a267441b882f204d3abe757884f0ffa16445998a5706b640b4817c0e3145940b641b85910b2e16544ce80d9205707d4196502786a20d4c50a836d145a03641a450138b220d9c50a4eaf8b221dac50a4e778b22404a6e7c25f002516e606c832c87ef16445998a570b2e16544ce83f703ea28b450a836d03ce07cc69085b91d5e22022dcc1f5145a1ef407143f78b220fdc2dc87bd0b7628b45998a5700de28522dcc833110216e439f43f78b222ccc52b85bb145a373c0bb83f714d2409c548902b06d639dc50a502b881a295a813c7bd10f6222c0014dcf90662e0439d45bb8b760fe41fd8dce8b7720dc19790270b762e044405029876606540a65027906e036c197502587c20f7c0305023910240861f6901f87d60182808c87f10f60fb45c0500d89ce2c026e7c83300c22e046e74f5f91163d7a599d0110b2240645468833173e1654599900d0b2e267441b84a11c461cf40ea83ad076a28540b48caf179e2a425cfc5910b2e16544ce883303a62e7a599c5911666290c8089019151a165c2ca899d106e20bc419875b0ebe2c8c214819514d22e7c0f381d507660edc649901d83ea28b2599c5912022406454685970b2a26744178833042a31cc3ad8d23202216442cb8595133a40645468c7310660854417875b0ab2164c41b895d203a07541d683b502d22cca80ec8371066373480dc0f3044940662c890178ed22852808c84f201b16448088a4306c2403451650118b224044516836d142940562128350a0230d6c2c885970b2a267441b882f20220d44212900ea0270dbc50a501186b6074c5f0900f942a0dbc534500d86b6))) (q (q (ReplayFast.packedGroup 6 0x1212923cd9d076549163de86791361490e338866f11714906327816b1cc548fe077803aa47b20141148c3ea4772a447448a82a46717cc56c8ac0a21f1c543a54ad98b262b624c6c98d246608448874b179c5e2ce43ca8b16a4731944659523794560d845204995a0c62652672c5a119c948d666c8ce51285486e2c980db243548ce0ed898ca4630f14171838e9cb31c5c72c51778b2619d48bb522fa04a4122916cd8b0c9620dc3c283b2a4570b248e15229959e213a913c3df050a0eb2824c2fd209148968038c30a447081419f5221874e1404327497d8e420a34888897d1ec94426884887aa43f10c4217801298730c1461c521d88de07dc585521ba00e172290cc4b50911485e0a48b13180a0ebc327900721fe05dc294869e95d32ba403e52039372480c0fc521586fe418a797c0111e5d484e2cf85a100f13dee17e8f7a9e031f9c7804d57a15e355a87fc67721fd48463058e8aa41b14143f2878aa3ab109c8ea5043908a410c906520f8a02005261ec05f1879483641692010be1482e65d83b3055a099a904cab314462afc53b920786de2f32902c28d080d480e14683b0a4031c8c392803aa3ff167c00a81470c9d47f653a83cf1471428e50a8a8d151e290c10290a2a307298c5c28a74a2ff45fc8c151fb906e18f460251f987ce0bdc8c551f799120eb28f2c70308bd43c6437886b21f247941e790f0a3eb284c1028a40a3cb28d46198a7092fb445c12d863f0a0a4794602897d076147ce01f803b0bd1431e32791e5180a0c1486351f185061e428f7d025076147b652d8b8514d947ae15782ab0ec547a617a808ea3cf211467851e58606095c1da51e38c3a3e5a8f0c6c70d9200525dec83f1779477e2ad87f6a3bb1afc3608014a3b70bdc41c51d9948e199c52051a9a3522a928ebc2f707ba0e041d682a308b5475616a845e99bb0bf441f8cdca26720c41d64bed97da44ca8e9ca290826289280fc881092e407a8e8ca4f082629d2014c59f02a200a48a18014a39f0b7415b51cd87561e4269fc3031a7d25f6182839f00f625f28e5c173017946ae18191aaa393292c2098a70a38f051c1da51c5860a20e28e1c7d110094706181872b2162084c00951bf84ae07928dec831060646e28ddc2e1169146e603d807d00f243528dbcbf912e546d68028a4ca36729bc2098a48a31b463454151b194de2abc8d7c3cf1a8d46b612b8060a357098c1da4119865e046419451a98cce2a028d3c013042242c28d2c6430769468e0a386c10c95468653f85f71519467e85c8266a16342c4009519d93aa01f48cdc78b22861fe26d9c0831b65466610b8350a32f29345068b4f147d465620d8338a327282c64d8a24a323164c89b906b1a0a02040a5518f81c628cc5058a29136a289265ed143005232f273fca1f1cfe29ca8a2d14514fd45468a88a94a31b2af43338aa6a28b4514559518b87060ca205cc8370c9a054405c5189942626d452050d3a1be434c17c894ea30f20dc87e518594aa3a2452b517f909e0dbc8bf518394ce3a24534518190de43bc5138c3314a545668779159144d45fe50a917d9d12284a8bdc5990d7a191a8bcc351020a0d628bbc6171f2d45d60298225069d45ce53080e3146d45c652f80e3146945be059803a9f273e4c51b4b718b322dc28b6c82f02a145ae5328a5b0cce29528b4ca5d081a29ba8b3c41314a5459606b85c480531414014400f8a0a003a46ec8dd14e5458e1448404a2c305a405c515f8a0a1afc323402f94ce29dc536802f14d145761c78187026909461ca8391053a09428adca5722a232c28acc3cf14a5455e0428fff1ead2d665ac8962a2ab20dc417821106b1383e70789f2a2a726d452751519516199c53c5147a28e29028a7c2e9149d278603a89e113994536105914b81ca27f28a4c87b21362282055c0ab0075451e2058a66a28b199c55151438f160abc3c8514180fe1fe289fca41227b32a4523513b94a6104c51e5139878a0e5212cc72f04b21e4289bc6472256193289ac365179944ce0a5832e9973343465c513186a60d4401d8211044944be20d8a40a25b41ac498912b832e052a894c1bb1ea5449e42285eca24b29942068a76a247448c3e987d11559448e55787d9156944861c0832aa23f20fc41c511d855a0a9c14950f18f2e29ca23ec47d08f2167c3c890af15c60ea4327819d21e1446e42085e6a2330bf47cf511784b61e42874c19d21d14456420883922270c141818dc0a1cf0bdc8735111a15e096c887c78d0f2214143fc510d83320892885ca4b0f2e2932884cb0b07d63b22883c6390f16156c3fc510594c632c451c510386ce2f32880c8391b5e0bec03c4c139112304a87fc67b00c143f641882f905f6370287dccb121f328dc6668a34a1ef05d40bb832e886f020421b509985ea426287aca5501c628aa879c2e9169143161ba90c4a1e3156c00a50ef878a0efc51450ed9d5e0caa823c2b5208d10de0418436a1d72aac2fc8a94a1d302040ca8d050c9d0e6e7b283eb07da0e6c03085270f21439e1f3832e9fc3293450f8a731e6628da12ac2b504aa3f82872c88121c70fac1f6849f00c13eae2d08faaa1c3072414f50df9d5e2ed617d8bb4a19b42842bf90cca1bb2ae45288ab319fa288a86dc86f0cce2a046a38a82a17b436c85e8a2ca1b7343407190d994be42545a48a5ca17b) (ReplayFast.packedGroup 6 0x29cc533896f13c626ac5348a3f11ba15fc174882b0e221c5438b8a110ece0814701875101ce03942e884ab13fa229c5fd82bf126a19bc15e4d259fbe4bdc993932b1ff634945248aaf1ab6286a692ce7f06b6188c431882f1d4a209c17482ef05e24b0c4b389db134628343e987671a022e1469287a10f4619c445c88a50952290a73fc721077e4cbc75285a10b3e36f41df8d010f2a1cec73f844103ea3ae2997cdbd104e0ba49618e6114193a966de83bf1d494cae995932f266b4cb4680910b05d24c925dbc623176d4bde7ef8c9125ed4cce0718a28992320fc3118c90a65f433468052f7a65232e497b896b13be29744d3909514a6289c9978a3ca5ef189c87792f714de29cc533896f13c629a451f8a290afe36f4998c86f0ce219bc45a8e2f1172238446c9320a5ef4bdc0718a25136a282a997c1bd105542a651b90a914694cb655690a9155d4cae54190a915014ca67ef93279122187c2bc885d0e1a1c1441681b721fe2ca45e792b9850e208a7efcfdf14ca2acc53b8cf726293f7e7ef814a9a2f199c95c87211a2d4c96415871325b14b568a180930f213f7e99193251fbe296c6edd16b14ae1aac2fa8a53212a277c4b5886b17f61c8496a8d1b0ba621bc63c8a5f0a3212ac1e887971bb53f7e99193250c4a0e0c431882d105e20c441f8fdf02524c9c5368a47077e34ba993cec514d23f362fa8fcc9fbf3f7c32452b9970a3f363338fcd14d1345e33392b910de2e142bf8d1721e628fa992ca552313299c312838310c620fc8c4532383de45ac8c0532185d234bc415838f1e621c741058e02a63f20fc1bb885ea63b15fc65c882aa63712942af84d6a633208c41087b10ff53cd67b18f349ff733ac53f4fdf8c9e30f42948ffb1fbe1a7a98bca47136a286298aca51262726d451153118cce46028a3d14714a94c3e6258a4682972acc8a2927e8227224c5a58381105e2194324864702263abc27f852b0aea13dc40c882305521fea089d2bb0226052c0ca845ca61b334c5064b1985be20a458c832aa6170b6440e530994762e145145147a28e4afa983c5370a5e208a982c1ef14a94c0e1f8817525754c064378a86a5b74b6c53052ff9d924a946fb52fd81aa2e0297dc1ef14b94be64428e571616113297bc0e314654bd6559879714fe215c55140dd844a004406e52f38fa62af28a0c08122814bc63e988028d9b1c9436652ef8b2619d430a85c299d74bb452a4ba7802633aa4c6c2f5107e263459f8ba7033242bc21952ed942629044da8a66a5d7074c01e4e9b9d362852974c2f5208244c2897d12f14a94b9e3ec8a80a5cb0a1c146845ea54b1f1c95252e386be28e27f6c6471fda193a3ddc79911710966585863b0f760962970c0e506754b7e7608a92a5bb1f240f9873e971b2c2c43981f70e7d245e48b921b17022e3444052db9cfe2aba96ccaad14e2292c4da8a1ca5af29c41b28a4aa5ab295484a85aea5a705a403052d19cc61e0433d813d0c954b3e0db870698db1c5424740b3816631b432785290c914b3667c8c3d24814b2e1408af6a2b7456c51652418a0e33e49209036a593138c6ddc7131b7526f628289bca58f063c0cc8124a58b192438381b718194b0e8508c4b149941de27f9076a2a7454c55852718b4249c2906c72124194b06294864ea57f29548fa8b9b9736290295ec367148538ce1df8d01071e1e5471951a9950e17dc54a4909a3522ae2166c13512120b32014c72d0a0e00a290dc05b24354aee418832a9383167c4e052b9952a45445348b8514ad4ade078803a9e07035c78141a7834e320295ac17f03514ace89b8916a5631ee43428b0910fd4abe54992ad8afe37fa955caf50af6153c3c552a98556076c11052a7829201f2952c68310f54a8e27f9020a543035c73950fd8f722202463c143118e3e1a830c60f1de6418424990fca0c33bcc7cb906121254a7e13181e482db05b40b7832a9a6f20c469b90fca53b138c29c529b813e031a7cbc61b1f2d4a663d7927ca37f0c0c8df529786060eca937c1430c9a154c93783aea52b0ab41d74bd7802a2f5a949d025084e117a948ca5705c628b2947ca5b05c628c2946c2fd084a4a2e812925ca513164c2e1528790d638bc8b5503780361cb481b528586c228c2941c57d0c914a063968507137949fe52e8b8514dd49f627f89d4a4f713fc90bc17500c1391618292171c8a004293ccf8709fe1e427c3c2f71f0e018293bcd0114e941b658582d720d949a649a9268a4eb16640a48305242e2e0c1da86c904c200426efc72f0606377a939c9d51a7e13fc8125271860a485a4b8c41512e11f863f084ab0e9549be21384291e5d49b62548474a4d710c42178f2ea4d32b942b381a30dc939de8038e76a4cf1cb42839218a4cb289c006c8450019498e17b83e724b94986044808b088d3c6e0088f1aa10349745999080a4bf37dc4404dd98ce2376292ec3af075a050c92c525b86e60bd442284b9096a41043f8913093831cb44e04aef9d5e0bd42128aef075a496612d806099c719dc29c474f806e00d43a742c38586338a5b1c3d716c525c65f18970a4af225c608c1bb182149561f18882a4a715e4303870487170e2c6a35251a0820d4a465c05f1195426e27f909aa49f493c0fb8b0b1ec9493e14687b30e4207d46fb84ff1fc949360fb924b96162202924c0810d82)) (q (ReplayFast.packedGroup 6 0x21e48094f458bea3d125f2c2f717c901be184806ea3231b049684b8d971a4bfa8b0c42723ad2ba685f8ae8a27317048c850cd8b4a4332868c2ff234d42c618190b098030dd46004da9803636a2632c65318c934de41b8d36a183185c95050618b224182854c8432331410e2cf9266a05720cc8214fed85c644e2575c84115d531d63958c7492b7182c4ad4cc38af2330a6e4c72f1b913eee39292dc9e4319fc9444ac386122b0a784c37321813a3e17c902a9c3f020c7dd45138a263c824bcc71f12f136de1d091609a5311e4747458f8522163a62ace1f091d2df6044808b08910d0e3d98ec684a3189c128430783461b8a128cac1131e272c5588a8515522a4c51c8a75210a15fc17183b9081a20ac37587150e2e43447048f311df637f2089c7ab241902d604d82508083044c62a8cd9022631545be80410b3220f430685eb10c620f439087b30e7634d405a834303ae0c1a5bec8870cf234a44178ee0808331540898cd9022631546fd8b7d0e421ecc39c873b093e079c955862522e626e43c687910aaa33b426f804103de294c50782c925f6378c1b48767047d336639087b3249e1cea62acc55107a166430885eb0bce12d47844c5599ee3152649c40d21953156911811318aa221c4448b7d19260e0c6db8a5d130626fc4fb8a7f154629bc5468aaf22d2422c5568a490bea15fc17486eb0ba63d1470480e701ca3dfc66c864902520e441cb83bb0496093445e89f5094e22aa6dbcb7d022631544448c93244636dc7f68a3d2152297a7f6c383177620b4417864709c64b646dd87951a62497a6dbca61156a1c4c9614c93997243645be8c55022622246de8fed14de28cc52483b900de3d1c64981c11b6d3fb662a8113111236f465c92231fda2a3c5348a2d0e26432c415812925053fb662a8113111236f465c8fed0afe4c9295fc7131bfd488e0898c55161621dc439922307062d860fb8b610e75488e67b811318aa221c5be9173217b45c40f792fb147a42a650790a58ece33f27f6ca671456314495f4f0989723fb262ace4f18a9359e3b38c3e98ab2df40898c551a52166497f90bc98ab044c3418685170225644168e4c96fb044c42dc8850c4a2174416885a96574be40f7485ba54a1ef44ac4113822620f42cc885b1ace18245be84a510ba218c2f5889106b6037c595837718aa1c8469b883898ab448c62a8cd3261a29445268a490ece429262aca5d24462982595c113107a216c30488630b3217ac595834301f6480441c4b2b8226166441e885b0c1217ac06f885d1122218c5be8d6716561c8441c80b5060e075c39e873b09921edc87f92c4965732e41ad90cf1656294c5138a61235e297a595d2cd2152340462a910a90b7044c2cc883d1656216c1bd838125f63c2442e85e7112612948b981ef0fa6488e51e8a0f040a451e3b387509e131834089485b96563c241bb885b121329944848a7690b7044c41e8b2b25c2216c2cc85eb01be3c241bb835b0296451c97b8a53147a283c2099222a5ef4b3476282bca59b334c51f4feda59a3fb2970cb7902254b360598d050a1648043354f09a646429a595cb690225242698a8ab2857b4c5c5514113857a24241c08f09022519ae29587388227242415e83811efe044c3358ab315562a5484692f300a2037c5958a51107e0bd47c44b2b950e15fc55585f50ba612a42528abd139e264c18480e5177618944178b2b1446135c3b38e470916229487dcd1b0b62233433480c48cd70af4484838102263dfc3358a8d22a22a4462b905199ee290a6f3cccd151d315e3e989b313d625dc52b886f078e0f24666886b151e1e543d087210e7622f450a81f70ece326c72390370e2a267404b88aa8cd733dc335438b8f2e0e2a335c2bd1212044c18983810cd6296c7e78995905a2eea335c113062615fc3358aa314923f3c1748711105519ae15e89090702044c189866b0afe3dfc21c8cfb1bce25fc4dd89f3148e0ba45a4882b154a1c4438a8717177620bc966899512a219c4337809715e519ae530866b155d0c4e53c8cf70625162e2c58c569eff07d47bf4de799f6199c2fa86ab0b6a379c0d34d598e920d02335c57f154e29347e782e916921c8455a431394aa29fc4b989e7135e29f45208a830fa619ac50991f50ece326c7238e030e2a0c4a4cac83110de21ac1db879525760ca439c80cb03ee07d424f899482270af448483811696044c4169303179e35627fdc5330e71242667b89089d7322540f74d2fa28a32c2484c2bd1e52429c97089090e4234bc52a8a5b1f9e295a697ceb925c224243908d2f14fe3f3c5514d2fa5c2242439086271a5e15fc7e7897f13e6291c5538a3108360f149984d2f8c4e25cc4f38a7d14562904541912f078a4c04328866d1c5e19ac69788e111b204a49419320921332e486c8eb91212260c4df8a7f228a3fec5514909921228ac5419051150124262bf8b49121243ea970cea505793fee7da8a329fbf13544114eb9a2a232c45164ea58c4a328a15ecfdf057a29945598a771d4a4c4c73f8a509d4b0af454a8fdf2652324453b8a6514760ee41718a870afe2acc4e78a5108160d74970806f10562c3413a88a2857b3f7c97b82bd1cff20fc1bb8ed0857b3f7c99382bd14ba34965298a61147a1f4c2098a0f19ab1d9c102836311bb335464d42bd9fbe4c9c36a8d2514de) (ReplayFast.packedGroup 6 0x34b44f48eaf0da206740c88c6908b1013e1c0804e86270944083814b057a0f1c0208db5182636cc389871106264544547886b0f2a1e34049873a86270c4c0208db507023f3c5528d2d1fae3abc4188471865207dc90a43c79d4a041a027c7ab02261ce4368849f033a3abc02742bd8296304c4128711145a28ac5188a3b0bea0c7a0a5c14b14fe2a342bf8cf7057a29720a5cde30702304c0a58a57132a29520a5ccf718263a9402086a102962a545438aab1326281c55e92f314a215fc2fa8ed900a2174c07380e509522c6c3a687671445052e7528c13029627ac4bb89b314f22a448a88a4310de21ac17483c707921e8445c882b1d1a06fc62b414b9d4a0c4c2bf8fd7105a3f3c987410780821a841288107104a297c4df8aa314fe260c4fb8a8d14ba29bc51985f502962abc6d98d1d0dd6174c7a28e0901be11c45c38a4901ca286c0d58ed711560eec45e4a5f820e209438882510e262cac52b8a2714aa296c52f85f519b229948b58bfa9657041c3898827104a01041288b2b1b6634740f78bbf19b2427c5478aa50dd6037c5c39324977f01046da8711113e462468b931f177e29b47e78a76977f227c38988270e2236f45df8aa51c662aaa5dfcdbd104e20942fa8ec51326281c4e78a511db22efc6244b2b808236cc68e8b2b25f2462468b8d0d1a1d345e9338a949a1f1c446878a6d1f9a29da687c827104a4c5c6de85f51a2e264c50389cf14a2288c76c836318912cae515885b1bf5041e0208251020e2a8c53f8a8d14ba28cc2bf8db31a3a1bac06f8b87057b312c524414ba5f2052a083c04104a2041c52b8a2714aa296c15e8db31a3a2caa15eca5714aa296c2fa89df12d6425402086a1147a0af453087d30dd6174c25584a9163a283c3b3874c857b295452d92f91bb62992083c10705790d263b38a14820f20fc0208db31a3a07bc1bb8bbd170e086c1a4810710c52cae7d98b86857b0af44daca69148626d450a42bd96560af45364b2b84a20104687931d16561bac06f83830c4a3f5c7bf882d1d0a032c06a92231b593a1695d812107f63a12922c0cb01aa2504911cb811a75483650890a5147d2cae595889f1bf6456e1c18bf4a13720ac6448b189e6323340624b2b80822cac6d98d1d0d4237ec7988b8701be426c0288aaaa1372e1c41f837724ce15fc06f88630be61752798cf311fc74c5453b4f31a4ce15fc6258a3f23b22e126fdca311476199c9844d0f808209445158db31a3a4bb4686c377177a3dfc10d4251a446073c5428ab114c6094436086bf1e5e34349578713156e038c44b82d50f561f9c40d4d0d839e09445318a85152615fc5588dff0e2a1c5c686924501c5343653a840d07720b8c4e58a03131e2afc6808b850a4619c47b188f684a3073c5318ab1150a488c68687110e262adc1288db31a1e1ecc60c800f2336441c84d4d0d839e4832128c251039f488c0e786c10d7e37ec4138d0d14ba3f8c38987150e2e3ca452f90d914ca29544ef896b134e294c6fe8f3114c1436633c88870f6621ea798c3cf15da2f8c61988b50a4623da686cd0d1d4a038a686cd0d10b6038a686c8270d7e1b0436a86271a1a3cc44c189f7012229bc559829522d22e14680866f0ce23d8c9188f359182241c38e4f318d7e1b0407187130e220c2477d87950f562ae46808a709df722442bc8d2f10461cec009828703f106f60de8c469bfb1eac6974dfb839e37ec84a83091056324465c4dfb839e37ec60980e3110e19e443f830910f60a441fe816f16ab187c5aa4dfb839e038c75282e30daa189c68692ad13d625dc4d98a69152a2e1420683b90cde19c441585850b06169c7b1838f063622f40e188aa9a5f2244603c579180d34361718a6713ce25cc54383b9170a103468085231e69073e91186a10c4e343441288271bf626fc5518a7f13062a3452e85f51a5e304c53783b922d23d2437585d307220e3c2388efb1e62073c6fe4d2f9bf629746978ab29bf7209c3508dfb1826000c4d38a5712d6295452d916b17cd37ee41286a106124c14001928914ad34366868a8d14fe15fc6ff8a5c9a1b0c249508d0d22b6304c54a4d0da5564b141c289951bf622247278d0d21b1265652d85f50afe29948b5899517f54b1695692ab9d4a0c2487a52838022005494152a1a4461a840018a57212a2954944ca5b14a617d467b89df12d6343451e841306ba104419c833b0ba6082c104914aa507004c4cc526f8a6215ea933c86722a22e1453452238082499c9119257061242b2911d26700820c2491192452159488e0208ab124461c5c38a8abf14c629d41dc82e3150a272c501898f24de2e14337867111ed49be0208a6305c627b451048f7917222f445288f701820c5c18d836903d9499e020800314c5343e5548d0f157d488e020920d950a4abc531520b818619a42d7425194c60c241284f7999f63de21cdc7b3073541fe112907e971b0dbc6574917971a245a8ccc3052331416633f9058a3af1b540015013833a404a43cc8791b2d31d64218c74984741a46114c299116395c354844c934b223c4d28c2916d541e619d80e701ca41e20d3c5f5034d146e046851aa37b0f8493748c7918e0182722c1491c8906f601a81bc924700dc491507f80a641fa76cc4ab1db1469e1b992e8a33320d48de512d85ee482a82cd12d1e41404e03f905890f3)))) (q (q (ReplayFast.packedGroup 6 0x38ce2d0859f003a25247b58941214a48d26fec72105ee07d494f4d7f80b607dc5944d2587ce01840a1912c98ab1efc698402f98aa2124027802f17d21efc6988d1d905a3f5a681c7bf1afd3156424804f005e129c62a4c698ece48aa62ac89f22b52fa61c18afa977f1c843da84ff2286466c65e910709ea193c0a4919c95f70bdc1f38f85065607dc06a8060932b17d45fd49458f6a3e1a253c2f725fe0fa410384a710b621cc90e918a90b70fa42378b810f8e1f240a18f8717222f9412e8435033a020424244a7840e0fa417b83771efe0ca490e8b8102862f92103c7210f66487439d402f805e28b4534820722a210fe6198a94840f00bc53c8a2d14d22a344d989eb12ee2124027838910b62514103841305c20d7421f8a8f0e263b0c37489751e8e09d410582091156240c45e824f1d6510fe39087b3087e442443b8b0b04b6445c88884538c7e0ec221fc7b31eca00a46349020840f4144017cd1d005e28cc5378849009e081c4a2843e840f2a8c103843f932a2aca103c85b155e2bec3558f490bea27dc4df89830afe104c170835d08223d1c19d85d31e8a09d407288bd087e081c16088ab04da119c68d443f93ee260c45e85d3137e27d435684a708a61b84455826d087e072257dccf7149126d66538be71b7225f61728e0084db19442208447076e1b745bb8880805f2124027802f128a09b43e687d30fb23b745538aa50f56044c39d8f010f161e345eb8281028e1b2c6e385a1060a23a46bd819b239509b6424804f005e251468e826d14ee1f6453887211f9d09b668e802f04da199c2fa857f1dce340c3908bfa84db2124027802f128a1f3497990c30e421eac136494590b6448c459c7b30e420d0c39c8495093e25f4810924a8e973014133446b9faa1ce43a084e1051a0a047dd8723187200e2207c40f0582111a0f5ccf714a100be68e857f03d628a453685f508d628443b38a7310b600bc245810714e233dc3898c99147d11ae53685f513c625bc514857f0d561bac2e98a111c8e33dc51f82e106be039c10280e5067210844fe41eb928a07ac2358767141511ae5058cf7144a464c1b182051f8107ae4a281eb0ece28644a281eb0ece34742bf85f51712274c35585d3095612a45df874a83d707ac67b8a1906d2291c84e8c6683d734744a2857f0bea27645c4920b047e26d43a58c551a4a0da41648e470cca11ac0f58afb0b6108fe254910e83d722cc45c802103d608fa235c46b091e2fa449082e713da0132692ccf713b531563a58e4718a926d62bf85f517120b841ae8d43124e0b844e986ab082626d262ac57f0bea27645c485ad194e11ac452891b18a92fa67008e471a861d2e67b8a0c88d712a4235874a928b34742bf8849009e34945188a370bea216c3758a3b01be199c63b8bfb017e20cc41a87230e4a2fa44a24d259a3a15fc692897f13e62a9c42d8aab037a37ee67b8a469a4b34742bf85f5171234926edc143076906f6170835d037a3262692cd2510b627fc84485d3095612a467b8bbf149934962fa8b890afe3b9c503908d0ba633dc25584a9177e294268eca7f14ce28ac67b8d1794260da452091f518cd343e7648d0da54a4082675c8c11172252c45287a705ce2d22634c4ff24fa3eac4ce4c5783461b9a5dfc2e108260d7483c4b2b8a0e47fa58dc5070f25297e4428f5b0d061a148108ba510f927a61828d7b180a282405e49b586ba10447a3833b229a174a4cad145186526363968f7291d301fc0a386490c9e14a46c98c3d0d3e0ecc0ba8e450d96142c00d82668d97141c131807882973ca40a58a5d144e0af473f8d248297052c47486cb14de2acc6808795057a2abc9968721143626346ad8a4891d3221c97f46cb9cfe1b2c15e8041104e1afc3608dbd19d623a44f5897714d22a548198b851a020efc5f18f63052a19bc79a838e91d31c4c41286bf132a3f8c6de86a1104e3d8c47487170e2a25bc4d589e3147e29cc4da80e5114a22ac7bc866f0ce222f24dac8250bb61d2470148e9904e3d8c41287110d42189c5c28d01077e2f8c71986510cde1e541c783910ff200a48cd873b02520a5432084ff03ee07d438e806100f6241c46c80cf012e0bec05e88e901be04d42ed80630e9222e47018966932b29c499a8ab88d9739fc15e80410d7e33ac4da86cb0e4215fc62592c3105628fc4b389db1346294417882ef170a34045f18cfb0cde1e5445e8739233622ac24584e324d91b2e2bf8c4b147e29448858d00857b22445db414b80821afc360896313ae28cc5158a291e9e0a54206814b104e1c4c38b8a3521b237f451d8a37077e2e1468087a30cde19c445c88d91c7d052e5168a2b0afe312c67b8a24809f09440278a8515262ac451c8aa902961c443898ab719b23f3c55f414b809e2a4c5588a8514c62b041288a3902962aa415e8c1907e6336455d8ab70dd6037c36582f506e63c241948f7f03ee3e24585882f110244dc3ca92c88d972ac452783c7a14a288215eca850afe2afc6258667149e0dcc84d414b809e09445318a39152629d4542814b05ea2aa437580df1d8a2afc97f88a1057a20b4392831386ea3e2215ec7bd0e763fbc926414ba2a62882083c7210d95013e128810702961c44609804f154629fc5468fcf1565013e0838251057a0e040a58c130e2201043898db306262ae40278db51efe) (q (ReplayFast.packedGroup 6 0x11e403d44a78c3e33dc68690a7043e376c6288e4d0d7e20b4417883124e23e142534d0d8cf234327c2d0d90e92314492e86bf0a0a457c7d9858f24e246726edccf7043e187c44390a718a21afc93884a70a0a3e1433d900321fd129e75990c3094e425424a849f0e6e376c03e50958e7a399c4dc9094894f1ce439d84951372129c1d650c3a1861cf439c8e3f2409430e24a849f094e01f4669873b1bb746fc3e54cd39372376c9024c519e9e02447ab8f1b010a314466950bd85c22c42853c6c1028e3e0c0d892711ee63acc87f91fb218e0a3a84ec25d0746467c326509586060eb268bca7f14ce345c515508b906220b41308b04a0f3051c58991a32492192436588330f1941de1538820a0eb1e5c8e1505185a24a4a801c72104b6398c3c84fe3910e22ca686c8871a1a21fa7eac28f0e7214ac0304f8599f22c4c390919d1f0a192a7e6c1f723f13f0687f8d8a9f67141c67c90ff0b1e445a147c73d051e1ce27b9c1471ee6468a7c1cb2b028e49c48d58078965701fc0408b2a9ee71c1c2929248991f221c33c8c71221240842988b3f8c461c12580d2e714fd02ce4c389c313f62c02017c02f016620f470b4879911221e4240447d907a03dc1be847d1e812bd62199174816700bc5b3802f167e02cc67b8c8f214e07bc6f18af51d9f283c7998a3c967f00bc306883d10c60e0c059802f167e297c306883d0b3236d436386c91d9e3d6c6e087231ed712547334f5b8e4a3f1a767c599060a05240788011017a03245e78df51b2648147d58d050e8137d694a83b29bcf2acc51d8a7714463f2c5284db58bd6179c07884b524023f1c6e04b3f805e02cc2cc8b3e9b2b1cb428391e10fce3ce2669c2e1124d32ae411881905520b62621ca191e6628c25d1c3031f052cfe306883d020e2fac24a9112933b2f3c39c457b89be1374296857a816702cc0208b3f005e20f47eb8e4d22e6227c85e86c70e421ecc1a18d352336075c0fc863913392e1e19d8cd322cd2cfe6fa802e963b2cfc0398b8695eb07bc529499d851a3d92059c02f0c1a02ca4a4c64f19561922059c0b3113e2e8c017494386ba0d8c505446b910214e481040ed86ba310a059c0b30c1a00ba059c46b01da00bc41e87230b321c946e0814901661b1c3648011106a03c405e8b691c9a04544a18fab1a0a2bd47674943961621dc1298c38816716642f385eb01661544327446b805e183423544a7860a0c0c4a48f7b12860072235c02f01da129c2cc883d10720c0c1828b1d0d8e26743428b810d0615ec6e0849508d526762cc883d10720c141818dc1094e26745c081430c9a34147334d6794de284467e8a709893292c51f8a4d2456283258ec83d0b3237042f389a988ee399a4cec7391102126481049538522101a459d2b1221111f60398354822700ec01e835481db22cc44f8b79005d01462299116805f01440178849009e03b46ca83dd03ea07dc23e8893169645844168113225a34940a487bf133a254624c8738822707d408981070f563daa23ec051005e212402780ed18262a548a88a911bce1d245f440ed80a200bc60991511092013c5168ea518262a545488de718262a547b98749148603b49458409142a0d7c7ad40ed8e420c0c182899d196636d2028c02f1092013c60980511b2a0f740fa81f713522d2c449882d22c203b48968d2502921efc61787391032126403e87fa81db07d408981070f56122c23e895312a23f4c4cc80ed250525464a880ed17ad254e4a980ed140926a601780511092013c6ca81f71f6626a453f8a831502284c3b38cf723ea30fa4d4c02f1826212402780511b2a07d40fb838105ee0f741958fb3225a052458e80bf189226a45538aa5143233dc8018d66963b2acc5438aab132642345038abd1572288c4a9857f0bea3b64640876708ca07ac58e8c3e9f670bdc3a492149bf7141485f864c80a300bc752805099bb2a948dd8a4693b30e1442f405180a200bc6098849009e31244ec8a831502284c3b38c3f03f647d42128cdc98932abc97a8aac93b300bc609805113b228c45528dfb177f15fc8dd49d98bea15fc3558b8913b22efc33390db21f231dc1878be6977f15fc51d8ab916920b840f540519092013c0178f7300a229fc4b989e714562a0c5098a4123ea1f4c1af876705c20ce421184211796391c8a5875080a300bc424804f18263dcc0288983137e2a8c5198a49228a422c1708be680a32124027802f0e9240945df925d060a20dc69f80510e423ecc4a885071b6a1e547318143194a19325dfc849009e00bc2138429081215fc7b98fb3146225fc4dd89f3148e28645eb82e106be14ec62447498e922efa7d9c7211f9e01427c2c1431cc52efe39087b509fe2efc85f919a8e931ed493e40518afe00bc6098849009e3dcc51d8aab132642345038a510bea0b8441580510ba61c5c3a480e501ce27f4210833906be288a6dac507199236d43c54f738e4220fc21282fd06f626345d58b8f06a200ec6a6927307c2398a7b5d03308fa03b44ce447d893211f49314f5b951a081454887d30ece32fc19c4f5585da22aa79ac2f70e5e098c79a90750fca004c0a383b325320f9a076c1490b420bdc06580ed01793cd63f3826120e93b7683b80609d671c943918f55003a25244a1c941214a250a71fc05d1c7d3a1639d873d0a6a47e271fc05b0f95) (ReplayFast.packedGroup 6 0x481426490ff02de1c1a0e7c259008220ec7228c49039e12dc01f4259808201d412c8485199e010441d8c8f11d227340c791910c3e275439d87390c76074c38384c90ebd333e41d8c8f11d227340c78b270eb21d6c31d81d31836187c4f0c4c90e0d23a67c18c38890b3e1c12cc075191e010441d8e451f8209644e687b713c10966020883b1c8a2cac8e2807880eb010438f8074839f05246678b1280eb010412c883b11d2309c03a80811df501d67e68041107609644748a5f00ea27340a3848518aa073c0fa869f02ea439a242c8e900ea096452f8303008220ec4e68429028e3f3424283b303aa076c7f8875a9d0b3a145434ff18e76203470c44859b2612146c8c05d1b213f36474825900821f8c13187ab0f193a1655585f5152923a602082591076391447487e90c121d6432784c1254d23a612c8a5f00ea010441d89cd085210c40a388e90c9e0c1403c847f1b51096674282591ac601027b9c5051ee53e1e181908700813dce3f68b2684b301d47b98041107609640418081086a08545974c758aaa154463a4f7380ea0964020883b217e22cc41c922100f909667428258999f4b04667425980ea09647b94f8583a6306a7b9c04110762734214889f1c320102474c0411bb623a2722c59f0b4234724e6c74900e62c8c3ad44539bea391212cc0410e3e01d402084530606421c12c8d6710761d6c03981471399359e15a87f6939b010403a84530606421c12c81db0766408434181ce84b30c0c7f8825904c622041d981430f71114e41d8453116716848e24453907634742cf8839139a0e9c342864f1166359a03ac453008220ec38f8bff00e93bee3f4807693b342342e98a9480eb010441d80751126276203aca5f008220ec03a8303184e261c00987e3028e30141d78efb00ba05dc2424efb9fae101a03aca5f24e2010441d80751a3a167c4e68efb08fe47fc32787eb02861d6c34f82a50a6e14bc40e49cd8c8e19240a3874908fe00fa03ad2711f0627843f18d7700ea27340a190b916dd3bee52f8c3d008220ec3af8759007a1fac4f2859f04ce051c6ed8d9307613ace25d8ff69d0b1c7c0204e7f9076390625b8c489bb70bdc5924453808220ec70b84529acf11fc6244d1d807a00fc3af448191121202686c303210d334e04180810b3e483c32349e1a4e23e0c67f8015002600fc4f04c498ebe1d6415987f69873377c3f7801293c3412c4f04c1d896e36a24e0ca830fa22a024c3c75b0426076c8e3900880a31a0c8108b0b0d0a1ee412d805091671ee466447498ebe27943ac4453808220ec229889f1c991b2e38f883b1d0a07d48dc44c7896e12544e0445380821c7c41d84530102020c59784bb20ba153c2638ff71626127c57490211a9918262aa85510eb1131e3418b0b204247ec88c8fa688a7010438f84c7040e114a263c71f1076131c585828f23f612548cc8838898f073c0a18b8121ca1ce2229c8b30f660d0c26388771372114c3c844c78f663d948718738839f192c24285270cd50106017814b0d7a073c02042dd88120cea0e7c5990d7a182441e8db4829700bc42482dd039e052a253c8950702307219bc2a307590b760178f29005e187c16e88910af2217441f8337057a129a19bc3370d82063c38644a7805e187c16e889110ba20c44168891264e1afc3608efb0f822f3c87f814316aa05bc1d743379e6e41dc21a42dd894e30e416e86cb005e34343a483371f9a1f2a19bc02f094e30e416e86cb0e921e546868d170c3e143c33b8573093e14ac7b984d71f5610d42528ddb010620bc263864708ca1a8419b47499a3a39fa19bc74910da21ac0b18e4122460cdc10289870ea62ad24c3c76712da359a19bca151d3628742ed8753066e2d223a4cc4914991b2e01787210e921b2c3db90ff1f0e09843c291a308691b2e8579111130e49e421a90ff0b421b2c8d142dd9872129c0178d0d19a61a6416e8d169cff1cec39c81f503ee127c69242dda2463f5c417882d005e187c5f4838300ba017c28786770ae6127c7bf82dd1faa1ce426b821d0c8e1e542528dbf0d4211948ee82b7048239fc5578e33156939fe891886d10d6058c6248e7f1c83260c4df89f7151a29fc5378a1b0afe0f440d585db1c8222f273fce3314e225b450e4e338e261de2624ca49141a1d9c6244ddb85ee3acc41c8e3303ea3a1268bcab3157a288c52890a51571334e3a492629873129c73f802e930f42bc888843521fe1b046c544a799ee129c204802f0c3e343484a8ddb21e219447f08f73086a345c6698083055a261c43683b718723acc7c2801b2166131c7d981f3028601842b99079893e135a4c3d10b1f261e5c866898713f606f45384ddb8e4241e43a487211bb542565598a7714a228ec511894321793dce360818f1ee541e615a82ad215e1e4c3ca8e630a0e050c6a28fb39bea30e4181807a9bb710d404086c1028e1fe46ed87950f6e43fc6a2922c9bb71b0488890ff20f1334e51991b11559314671f895295d32ba424a807c894f00bc686861f19ee429c253808318a2334c00c8305029237d460283b5080e017487f850b2139334e7598f85060609741d683b519a6050c4a9873a98a3020c390826118a20acc6ed8f8517a30c145e84ddb9bb634fa7c2d0c91ccd31461308721160a0c146284ddb8606334c8584c5184c21c846ef87931cce))) (q (q (ReplayFast.packedGroup 6 0x3b47f180e5115e22ac47e88bd041e1e6463f5107958a213a379c59320d219fc45086f3209e4164251906b02862b4287cce99181243c655386bd152143961b28e98984b1ec4612881aa1b707dc39d4ba7802a2e9a86ac2411c6543363ce879f1179432656e8a8ca18f08fc2474f2d8f423cb2861c1a9088d42f654085f7151d42ce0fa873a80e30b241008071088d243e02182cb121e24ea853c82d0e7538e671c80c49293051c4a4509d8f82207276fc71f0eb1313e282882d105e26f43c98c4f002e099220cccfb24863de2105c2e91a8608fc2c58edf114a082c20c80e506813fae0ed8218847b081411e4f8790a221347c38feaa0ef290c1b08a2ca0130d8460443c1914a22ac45c88e504920f047f9c13507293fc614082669fc70b1c3cd88049f9b0bd40798bb8805700dc019802b13650b163cd82c510093b7e46288a501ca3b7a7e3ce8913653f0605f89689f4f29542fd8a5a9cab39545194f8786c22b4a7b9c4b51fe53dbe5518765154d3a165518aaf15663ea45564acd86ca2b321ddc3bb15fd39fe38f87489c8b296c2fa8a569c830b245114ddb9896293a6eac81505461e326e3c45f0222116a6d6cbcf1781313e0408505189d36a65618ac5147135962b685510e0e043c26c4d1d8e3e0a3a667c1f51edd323e55e8a37078a2982638c47f1b7d147e28f85190dc131ae25b848898731c841474c27854620725dcc37506a52c9639281f30e752b465c0806111020a3439d4a5f88ba458c230400b801621fa4f4cabd144631fc53b49d98e3e126c7ad8839060a34724d4c4b709ad261e17b90e707ca0a041d9487985f62c92274c83b09d12086443885c8deb182423f87488c871fbc3c9403d807e00f403d8d1d0eba1c9c3fb45df886a1d2a028c0410e3e01d402885df0c861bd441b8d7b18aa409237ac0750c8601042ef819d028e01fc41d8ad10dea1f8c8d58dd48deb0104321807f00ea051c0ce8ad10dea20ec7e386f980fe01e4182874a8deb20ec00d8219096e1d7a365cc270025190e02880410bbe224c41d8075039e1d2432184bd0da1190e0e786430026323a321c7eb05aa305c6b286f92525177e03a85df028e067432191ab242601d42ef86c900a206740a38643235621e4360819b0d9601e418280bd1af64a2c05f83b709fe0544328886f150e2a547428c768d97190c28380750bbe0104028819d02a2051c03f883b096e1d7c2448533204a48bc7d3464380ea177c0ce80410c8601fc04087f710760c0c4c3464380ea177c020807f033a051c3a59199010239fa2efc0750082190c2ef859f0b4216643658dad1ee61b422efc04100ea190c365883b039e1d242ef86d08d97010441d86bf139a1d2461c86bf199e323a321c075008220ec0e790d5139a23a432188372349190e0208d0d008220ec03a81cf139a43544748bd1167e1d24028803f1b5211fc44a864308be1bd442e4643808220ec02890250cee19341d0883880a301d4020883b00a2297c0e7864300360c0c61380130d821b240a3819d1af60ed48d583b703aa076c3af84a50d9615f4410886d11671e5475048219d0a2762365c0411bb6364c6c88c6a8c87010441d807500a2073c52f8e451bb6190c3f18bb9090a371c0a186cb13d212dc68e46f194ee104c52846cb939a333c8044643808220ec0288e451bb6297c03a864300fe1b040a389e91a3a1b2c23f8151187a364c1338ef48d97010403a80510c8601fc809883b04321d7a321c83b039e27343218d1d002223a45e846439076073c00c80151b521fac59f88910de22082028c075008220ec36580510606421c3218fc100fe06748d587f7130d0146020883b135222cc03a80510b3e16648dc8fe31b590146020883b135222cc365807518e2051c0ce80791c8201445c94e4193521b2c6388041107622cc720807898e3010403a883b116631c441c4db789f61932638c83b1a3a36a43a488870cf211fc6388db70c9926a63658075008220ec4d488370c863e1c7e0807f033a0ed48d581db0fee1d6a7e0c83b002609744e683b49f0f26a4020883b1c8926a60208d0d1351177e2ef84c3222936a6368904d0e9126a64d486cb00ea010441d8f871b521b443a489cd24ea41326d4cf87135201046ed80751076051c0ce89e91a3a141c0a88d93075e0bf402084b71b5201024f4c19b033a27a27c3c9a90d9601d4020883b18923e1c03f8db311d227345e8904c9f0f01043658075107643540a3819d096e46643a5c74b076926a60208ddb0d9601d441d86c10e92273464788e917a226a401f4ccf8fde09843c98bd10a0e00fa647c6c123ba004468e4b3f85520a943ad46f18de21bdc42e48e985560abc3ad46cb808220ec03a81cf8ab6155c3ac407580821c7c03a8041039e1b2c44887e90ae2208440c828b21fe2cfa365c0750d96225469e80408d97333c00d8017008201d40e788e901060204647883b165e08540e984351a9a1b2c628873a9df715b47594ccf8082073c85f808310762cbc568821891d33dcc28287ed137a42fc87f8646839f01d402081cf0c77224469e448584b61ec43c641cf80ea01040e78259912a34f20e7c1cf06060964020883b090a18ec8e0807f028e1fdc1d981db0eb518ee18181d303aa1d6c6b383ac890b010441d81cf04b2312403a861f0036005c64780410d96314439d873903e6) (ReplayFast.packedGroup 6 0xf40488013002a00443f9801d0ece25023f9c5f300260054008803f0072137c2bc8bd709ba00f411284a10082266436785f50bd240ca01ec5f300260054008803f0072014c3ae87f3129e20ec42e881310760054008801300791fce00880530026089400a803f0be61fcc81980390bee137425089988fe71fcc420875e974f2e9c26e84df094215e44cc85fb17ad469600a8013002221448d2808506de25028d2c84d002a004c00891a501221da44a051a5802a004c0088941002a004c0088e2906ce3d3c4aa8843234d468e3098689158d3c4e02d825b1fe93ac63db8f129ce7185c73945898b123ac28cfc49b1b4146762e385331a1546664498b50a327181c25e85e88a5b14b4299870a9a831a1c6a04d139a2629941748a50a31721042f2819b0e91327e25e8c9f1766153c624518990761c7c7168fe99fd21d7a81eced5176603d481e517f85ea48528bac3f70b891f6e27687db0eed458e2c781770e5a458a8b3c58f02ee1cb439f91638a6611e48f88060a2c3165424d85c920ef163c39f50698b0201a443585ad04f6057c29088b9116201344698921129a4584062830f20d241dc4155161800e123a834c5ad0a42329c83488a4a2b706940aa8448a2a314cc34d43bd8c2a39ca1ddc3bd077545363528aa0a2972a2c54a8657151144fe8ec8a509027204c26f513b87660eb40ca8f369f0f10241d691369a6734cc7c38a78a26f36f489d5115948a104c5354d339f0e34ca60bca770cba299a59fcb3f182d444e6bf8bcf1a620182888c83b1dbe1fa473f4a09980a28241d751078ada1c12005c6890015402e435886f0a2e055480550fb882603b287cc1f700c143c6449885ca1bf2ec45508aab0ca62a1a14dc6c3053542de43e887b07d61aa283bc7190f4941a617287a520b31c6c4155037876e01a2804c49d0b95400625b849509b53f8e0308b811a613f7e41a88370911376e6ed8a62844f2aec5588227156d3e1e2c0857f15113d6600c80fe9a1f21ec298870e97db153c2ad870c976b02740af8af295c318648004ad99fbe1ce2562c88710fa21ec3468df6922f20ec5ef48bb906a133473347bb906e3bda399c3cf1cc11bce21c8309230113960ee8831106e20d4597875b0fde1e040a88012878f4b2c81b43358e3e22ea123c4e5048e2adc5278abf1576269419a87bb150a2aec55b89a5149e1ccc55d8ab70de60f1a3ddcac103020f1a399ca39078e1a840c08db31526477c46484a50eba0dfc7bf82188de72aec3508ab705c23b0c4d28aa91406272c4c786270e3e06046d98a9323be15fc7a28be711923204379882b2416194425280e50e361d641e0882f1062298c8de8b8121050cd655f89a50c360cd2379c17b0846039c36883410aae07ec3ae43358cfe3c84498905920d6420c0b38b80848f139419a8abd149a26945538247150617ec428836186ce287a123c33509ca2af452686f3146e0d841238850866b139419a86bd1cda26948d487bb10990cd639983350f7642da19ac73309ca245c3b58a0d122e1dac3b283351436060456081811b66477c428871f07e60d6c7bf924504324aec3ad4335922e0cd45608181125f3dbc2fd8aca866b245c19a8f8715950cd60c08335150228d48048a8e866b214491b836120ee00ac4b18a310afe1bac7a280e5066a20ac761871b114a380487d4917a27e21344278367143217ec50941818e3e343a0bfc18102fe0cea399cf5914a21ccc3ddc76b14451cce427884d06c217cc2508ad914751bce33f859307e61bcc440882d0e461ccc3668bb5125d091e2f982468de719fc2c983f3122e2204251849b1d4641ac39b8b8121be24bc0a8814305f22fb2272c4e50de62adc5278abb078f0f1c55846f389ca1bcc5578abd14e629341b28ae10be6091c54185f70f751bce27286f314a229dc559836515b91bce3798765149229bc1b28ac50d7a39b4764ca8d181229fa562c8a11ede41a474c8a7e8de71bcc35e884f158a45dc8bf46f391424bfc88344e58e3e139455d8abd14e62934379836521f22a0a3ddce9921e1139638f84e5157e294453b83651d921af454a8c090f753b261b2871f15563a643ddca870b2621442f98fda89cb1c7c3a186f309ca1eec4c789cb150a2adc52791d114ea298c1748ec911421b5435e86bf0d822a4c797857f052a3f8c19d80e501ce0ba419c8ec318961c6c45788ad11fa23c410791098592056c86147bb8f761c7c379876b22121af45088a0d06ca443a884c71f0de6228497f8ac510a22b04687c6c7108212f462447bb8e3e1bcc3a18d0f131e272c5018a85156e293c8e88a7514c63b2445086bd0d7e1b045498f2f052a3f8c2bf82e918963b0c38d87ba9fc729d4527836314411eee3e88fe3188e0cec07288af114a23f410782c918fe056c3dd4ec9949e0ba453a91d11d924bfc1db8a39071e3b5c561831503823d1a687c71f0de6441c97f88a10d7a45fa42dca690bee299a272c71f0de60e2468788a10dde1af435f86c110b64424888898f1396280c5428ab7149e474453a8a931e5e28e43e8857f052a2b0c170882b06723b0c38d827512ea03b420880e5115e229c455890715ca22f4601879909ca1dea888c76b158a443e5098c09142944263a19107131e272c5018a85156e293c8e88a7515263cbc51c87d10afe0a5456182e110560ce4761871b12ea)) (q (ReplayFast.packedGroup 6 0x37b41ad8deb2032223c5118897143e038c50792cd05fa06ec16d83b707be40941f08cf31cb60d44077908b029a0cdc96582fd131a44c2965d0ff0ad21afc8e3c6210e0d422e1da81db0556086c3a58727178a471a19bcd4714390b6e17e845905b609fc1d642db85fa0cdc16d50198376282c96592cd08c2117415c828905b63c2c80c92cd143e038c50782fd07c642a41a88a231436422c3b287d320622872966c42501c6283a965c1bb22524b2c1fac3f50d514b2e0dd91290ca2282c51192cb08ba10946588a0ea597288c89492c98ca23222894c621225139ee421821a87eb0fd473d506f85aa41ba962c1bb0c421c3a7cfc7271f3d3fa67f48758a4fb0be493e52c3911e220a960c767144100b61c2802ca567126403052b19fae20b441892951fc60fec93a52afa5aa182469452ad850e0b62955c2f9254f0bec03c52a181aa4a82952c88b0d5232ac44185771bed4a861ba832aa53321f443f87c90d514a5e0678078a52b1f2486d52938b463d6a945c3830c463922944c0df12c94a0e87c832896f722545bd51db907a16748ed527d85ee0bec7f2847900f149d61c185ee9d571c84755527388ba118c15382da803b2c84299801c9f673ecc6fa81e1060b0c1403c52718aae066c00a526d9a5215543c649d993b2399a933c01b002e4bac39d525d8fca1f9c00a524b8b3a0cd20c6c18f031a0d62924c85f10c6187c44f494181022502922ca2f1f5e28aa921c2f7076548de41992358f1a15543c8522d8f1a1e4c29585088b3b16742cd8078846b10bc11a522b81ae05dc2e252278102020c219522387660eb40ca8434a10f168c843522194fa1a9453d521d8d020102909c3af244e05ac030520f8c2a2e742e28ef701a3034403c520587c60eb2589ccf9162601e27bec71f18361cec29a8f7c96df167c5b7520184c64a5a734c7151cd1460e8c18abea3ff1cac1098dcd0eb547ee39484c323f3446c361918ba0fa462c88d4b9d9fce2e728f9c18d0e0d47c639d873903ee128c03051d981b6472e34585c49ea3165c2ca807903ea3d428e3d03f0f1633fc27c8014a38b1c7c8e0c1cf0e91455e393852b1f7a455a8dfcfdf065146f64188328a37310a41d651b18fda1fbc00a47638852005203ed04d0ec601f403951a78eb62cbc3fb51a58b42341e2cf807880fb0674683407b8fa22aea03cc07900fa01ec00a51578f021d62893c13d0c99435e812842908bd41fe3f587e900293a7674e85f0a067196c45c502990de2afa7e8c27f05b53e5e1ba8f409f1b184c5634f7b94e63c6e78d8caf14213da65378f4f8ed22842797c1d304313c868038f969e372b2451f4e0790d61dc43174dc1a00e4aca684c7951f5d307e01980351796268a5ebc83110c12e9e2fc86e2968742dc5c0868f07da21fa59dc38301b92c7639087b3140b21ec39c89998a6625624aac87f0d1e35d24a0c083086924e61bb832a9153194c63b47f38c323c822bdc2f707d20e0c7b483290656014406a80cb0af60a0403087f310fa14dc43f47f385ee0fa41c1832b01aa3da402880cb0af60ca40ea828111123f44454807f04ce1ee43f9872d00c23fec23748a985ee05346fa843519751fce03e807b00f200422bdc2f707d240a47c642259bca15ea091c2f707d221f443f8b5317021f240b590f703ea44b2048c3f910f90216337879d10d500fe28f85ac807b2dcc0f74039908a2d0a00ec7b30e4222a200ac0111e5e00f48d240118fe6021411280391e9e2c747ab84130026004400a8123003a00fc78d8363231202443e988dd8ece044e10288dc80a7209c64d403980722f5c0898887140a1fcc042801300220054091801d044a014c78d80e305920da449c8f3312aa3dec41f835908123aea089c7f30026004400a8941022625524a0c7f3010a3c6c1b4803917ae0b8477087f3010a104c4a08f1a8fe700e47948bd680731b540088013002a048c01f80390c4a15ea091c0150026004409187f31675048e00a80130022266401c803f0c32048a4ccd0330c4a004c00a8011133200fc01c894f17ae00f426f91110abe0104703865318f12cee0098015002200fc01c894f044a014c59d860d00821b3c2f447f3907a1fca57acae12331250641d89408fe7180c3f9494f8c3e3422089c37d022525065888090822700540098011107e044c17e8af490270d7477647f38b22370201ec03d0be6004c00a8011007e00e4091c4a109b903765708b94807b00f42f98013002a004401f8039044a266409190330bea2f5c684801d0fe6049406e81a103762c740428f571e360b241b18413088d1fce01e8013002a00441be8f5707063d3c1708f1b070a02141ad803f2312249c0484123802a17cc0088013007a20f46e0859923e61b3c00a85f30022004c01e883d23e600fc01c885d0dee137a01ec03d0be600540098011007208940298f2f0fe620bc41b81230b2226642fd8bd7109e0d6c09283550376455a091c7f3106e20bc0098011002a3cbc01e85f30072089481985f71332213c1ad907f024603647a747f39e5e1fcc01e884e8fe717cc0098015002200fc01c822506b61fcc042836506d625547a79127024640cc06c90d68fe7004c00a801112820d6c2f98013002a004401f8039044a0d9c4aa8125224e06ec60f403d8be6004c00a8011007e00e401e80910fe63cbc3b28ba68fe7) (ReplayFast.packedGroup 6 0x20bc2cc85050f02487c229886d150e2a5455f908d1906037c1c3811c88a7398c0a18347240205dc3d987ab0f6e489403a87b5204a226c0b786210e1104764368121023a134c3ac9094868f398c0a18b6f060a1edc3d98b131df201e42c781750b42114a007ce6302861edc3da83e7068e48043c2800f0c9e2dbc2d08078801f1edc1a387831cc6050c3da83e724020bdc6fa8d7b002a42fc5c1800f1bf6155c5f58aef260643dc79783810eba211a1a3c721128a49e2007c72105ee42fc0078beb0f6a398c1f39263118e05d495d834712813be658990bf0a0a193c0b5814900c213d403c430586060c124d4c4951351384e0dd91c680ef00543f680768537181c14d4e058d4a18c21b0c6a511c5077e416883506aa077c7c443118622186c541807d157617e4654885106b60d845268e0505ea0fcc50f92a106521da4557871f03ee3f8a702c07d157617e462eca371c52287a5d3c49500f10c4636a861b231a2af42e690a1150601f455d85f921122264428835b06c229342d7886f174e02fc18883b7034228dc62e83311aeb11741538ef886c301f41b08aba986b1f1c25186910a712fc606b86810b89131606c90c480fb01f41c28bf500fa0e144448895157a2a9c70b80dd16d220b45418fcf152101f650f807d155e33dc526820514e62fc426291b51e8e28dc1c18fd717d20374416849f1506010439c8d0915392fde318862f02a611a45794bf180fa33dc96d44c5957a4ac42628a368c2318441f58b091a4221ea308c87f0d2635d2262ca7300fa2abc67b8a1f149a46d47e4407d80fa2a4470c84c50be6184455e8887154e17d45418b239c4612844398e3117011846591861106123864433889f19223f82591c4c51c3201f45488385112a2a9c2fa895715051fc66b1889e898b1314308cfd9146d13166b1830900fa20ec53986111506131454e87f10c4620844c28abc8fe32a4454e8a830e3e0c2441d8aa70ca631f424587f12526399a3f8ca9d0ca62a4435989c713163814530461194e60c2403e883b0c3a39241be8a4d05c2184455388211fc22af2308ce4906b62a4430881fb188d184638f883b0ebe3f6c252857d18691316028917280fb01f4078ced5066e03c4813407d80fa34ac1ad8383070a293451b82e11066401423ec83b097a2fc203ec83b06fa03dc03e883717ee167203ec37d0c2233bc56f84c50fe2067403e883508f91fc63f88e1280fb184456f84c519de067423e8b2305fe0c0403e4e13a09a17944ae49cd833a27326fcd07f0eb90cde19b8bb28fe71af457544e9906a0be46fc41818fe601040c088871a79060626a87f3008201446b18fd91a560d6c1be91371972060487a81ef14b6294c5138a0f12d6269c52b917322e21f4416486ab04da2f9a0c0c4d50fe601042cc818109d10ff60b9828d064e0ff23f9d0230fe644e470950238c3219fc2c985c320d6050c2518b812045484e1d98df504cd3d768088d210f923d72853c8871685244e51482e112254066158821e82271d0c5148a0b1dd6104c089500d882611027fcc4e325a93a5e0718a5c9aa71e8c6a94e7b82760ed25a3cb471501383609d8d7b075e06642f44df985ea0bec8268fe8997b29dc533931114d92f46276900c95d30054079842d1bf1281650b8581142526663298e0c910b020403f87fa83c302f403c40f982d63cfc1d781e104cd00ee07c803a89ab22143de84d5133220b442f887b10fa05dc144845100c214bc65549998f7a221450246a3933221ea26ac7bd110a208c26a8c2f12b113563de8885104620b442e887b10fa4c1c0bb806109aa0a343a043378c1a12f4274855b231503be0dd889708c5015e19b901901de285c19b8a191bda37ac1ad82fd084a3d0450a86a30b0e015c9028a230cae0d3e4378631076e04a41d84057866e28646f58ded084a0d6c17e8f41142a17e40778a17069e210c72d80df00ad0d3e1ad8deb05fa37b4212833714323d0450a85f901de285c5e88ae903b60d3a574cded1bd61094077833706b62ba25e8c2ab069d2ba650c8a1705fa3d0450a85f904360d3e944834e81df0cdc6f68deb06b607bc50782fd084a2ba400b80ef17a20d3c1a982ab1cf52ba619b8deb1bda07bc507842506b60bf45748cbd20920eb40a189b9179e0bf43a090a7092a0d446a68078997b32f419b8a191bd637b40f78a0f084a0d6c17e8f41076e40941f18a231d2e3fe44364455903a115440c4ff98f2a3fe429384fb00f244c639287389ff31e542c9864702a21b442a684a30a713a5e7538a12997b0cdc6f58ded03de283c5748651197a288c6448ded066e07bc5078deb05fa10947fc83ad13723a5c845c5330e813a5e6f68deb066e07bc507842505fa41240a18ae90ca228641ad8f41142a1aac2fc806105ae3a5c22c506d89361cfa7fcc5370b1e484a65ec88d20d92ba619b8a1906b637ac6f68a0b197a4b340f78a0f05fa3d0450a85f9143e2b5450d8843215233cc72d8351002a03bc10a8ff915d132f665e80f7108a396c80c4cbd997a0bf480cc1ef141d32f650c8a17142a282c9668a1f0bf2015c56a80df1436210c1a94337941637b46f5835b0376406444788971446287c96680e3141e0b6c1db83e1204a0f7c19b882d105e210c50d8cbd142e21bc56a865d0be62e745094cbd943e43fc6a38a1d09fe398c65e43379416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e0f18721019e0bd40278c2b108616842cf807903ea08540f2878317bd023e56a8ab2809f00440f18721019e47a40a087ab001e1edc73187b5011e013a067c1e30f661eac00887b71cc61ed43ca82cb019e134c32181410b9a1914418886b0be6194436680db22e91b368a2913f231a48545648adc8c8b17cc3908d35068e461a321c7950f56398c00881e30596033c26987b70f6a023e428884d011e13963b587651435134e554885709a62a121a3c4952085004e3908593068e367c009404f89a6013a067c2cb03c600440078e630f6e1ed43ca84e50282033c5318aa910ae2a141a3921b01b61cdc869927682832b042509232819f21441ad81e31efe078c731879510da21ac1db8651027a050417d80cf02da05e2165c7b300222aac55f8a5105962a1c2fd864310a113962cc84e48c870d9c51144e58e4213942839241098647848f5864289cb1c844208d350d9a4a9a269c4a12435078e0f182cb8f6e401c7818e62857f42b4128c7f11c31078e3d980110f2a078c51d8a3110ae28aa0f1c7b30f56003c86780110f66003c3ca9286825b164c36b40119cda0042009c6cd00f1004600887b30f56003c3db87b50f2a078c0098abd157629840478e2f146d023e50f836f06ce29cc8bf8a4c8027078c047801100261ecc36a800f1cc6053c3ca872104a22afc4e5898f1406298c5428ab115261f4c2bf92c114420afc67d8803100a08a41658f2d10d622f43a8874d0b5608fc7238aff115612ac2e8882715ca04b405442cb8afe3b645fd866f1d290afe15f880484a3078c047801100261ecc0078e630f6e1ed41288a7f151a17dc816908e84a3189c3b286d5216a1d948c2879510d61f4c3b28d0119f638bc6c387d30eca053c12891b71d223a24793425194d228b490a8a1505ea4af20f1c08f0022004c3d584d304a2078c8648a9284a32a1456e8a7e83c71e543d587b31cc6053c00780110026023c0f1803509a61b542bf8c09157e263c5018a63156209443e98a391a0229d40dc84e50c8a3cb467d8aff121624d4165804309563b642ed85f301be03541bf81208597200c403876705951916501898f0d761ae4462841889cb080c51044d395062aec1c3cc091521078e00887b30f56003c3db87b50f2a078c55e8abb14c221b46808c8f070e29ca047c7b721fe398c2cc917b0d7a023c3248507098f050403c43879506214460485f31522485435e8d3683c7078c0098011156209be6578a1a83c7004400781e30f2a1ecc0078011070e09bc3db87b51a022b747178a7522fe28e2229cf7f252e0caa1c3cadd157d09be0f18add18f6293a0f1cadd14c5047652a912f173502f63b58e88811f004400987b721fe003c73187b50f661eac3ca85990d7a19240b2808f023a20c47ce889b242a02f208ec5990d7a1b3405ec60b0e0e157c8569173017a283c52e87d3123902f60718a251416440c519408f8e420bfc04740138f5600440078721017a39b40f185050f0a1e0413780130b321fca009c01304262f7c418884303ca07d408e426f83c61e0405e87b721fe398c39081ad0d8209bc4178bdf03a6306c3ac825f8992132c38341e3817a1edc87f800f0e42097c1c3879303c6114c04086bf189e4172229c01322da2f7a1c3c0bd0fda4644009425f84be190a05ece6d01790d1e2c985070936370205ec0bd027b131c03c40bd8f6e398c00887b30f56003c3ca8721028243fc2d086490d7a04f44188843023a033c05e81b702f20edc1a3886d157d0d1e35e86a110da134a09ec5a1175620e417d811da15a43d48178deb181100463db90ff001e398c3d987210022005c2d081410c92483c020883b10f220e469e80af112a1bec1ff817880231edc87f8721002201e42cf8cf90a0e47749078041107623a43214011823a1edc87f800f1cc61ed43908761027a0ef4020883b09ca20e432280110fda35cc597411d8f6e43fc7318721023a20bc2c98041068e192c28287810eb638b403a861f03a6004c60d81ad13c10d1e36086bf0c8200460088dcf0c8504763db90ff1cc619348af826f0f02005403a90c1008101d61098916801f398c007805121820e1a007c075023a1b0435f8e6302861edc87f8015068e141c18287b51f6640941db8235001e1ecc3d58453157a28ec5288a771586390480644d3952a037c6418e73150d0d1e26990b90c9904763ca811d070e0d1c554885715090d1e1c3811d0f661eac00780751cc61ed43ca8721118e21b40a18795076e4804368834710d6215c942913e868f050c3ca8347194a37ea368c143076e48044a2819d15de37ec36880150b322e4c7d94aef833a0edc5778df5002a2e0c56d4aef8c720c141d28adb0f260ad48f04945876e0ec41d78261060a478456d48c78f2a2a0c515886d079e299c9468e7d0bc31dac50944d3a356411459344538f2a141c3c283051a8a0eca1c3c0751cc6050c3db8386823b003c3d980751cc6050c3db87b515562afc08e8a87070f164c803864d1d0e141c3c28305076a0ecc83d8beb033a2bf42f086d0823b28ec0a1811d070e2944917834714ee2e0c1b58c0915290e1e2fd8d8c868f050c17e8235002a35ec2188177076a1e148938fab1a0d0476900902514ee0dac74c4075801e398c0a187b70f6a1ecc3ca8721244a01d41a391ab240210241db902502ee05cc0b786490c96) (q (ReplayFast.packedGroup 6 0x2e126c3c867155a04f46664d7580a249125d5c65d1755277642286c513b935561ba8e209a6b198c6b6415d87a621bc0ae84429a0f1b0c36280148ebb41fc039875c99f31b24363801499eb01047ec8ce580a2315e0f780529313225c83f898918ad316644b86c30d8a315e83f801505aa206a591c2eb20b12bce7df80f7042a167476a4a61893a172c52cc65110dd269e215842d002925ee17a925092d72114820830092af225c757845d08b606e43ecc2d700c116862b78818832716840c980168b4345bc0c9801885d320f441d80411a6620fc418886d10d6255c2d083b702c61f643898e3316920ba417082ed0eee090413881cd00a614544b5897b13de23041ec89070872093c14a922292d7145432e84ef13ce26bc4b98af292af2a047d78a9a828320ec020814090431f045e046f394020d4232cc60b15bd014e0298ce484b31e546a4412d8e3e2fea029c053025a3f64513412d80a620ec12c8a65005a04b4529835d05c20ccc02991370cab1c7c23e415f8c462082096c15f14ae096453282e114aa04b4029883b12d6269c31288211f6a296a12cc0531ac609622b0c61500950966529812d0de5057e0298259144e04b46b18a5302be014c15ece3b0c3a2c8a12ccfd900a504b60968c91025a28f42b08887112a29945298259057a289a12cc259167629522b0c0531a7a04b62b08a6104b229543288a5b09aa299432b812d14b1158612c8a5514b619642b0865512ad196612c8a550ca2014c41d814f0cda19640ae816314ca29642c98c130302294c39387b9107200a406992ab147a44dc78c8a268ac3096452a80530ac2294c62b8a65111238ea62bca5b04b2295432b895794b2164c12c8c5914a9158652d805304b229544ab835b08723f641be8a0f144e32e451e91370592310462b85610faa201c3ca8e2298af283c164896b13be269c22083cb15fe3c8c572491d83a607e212cc6510b4a096436a865322d6247452c46af8d5e315a48ecc13030213545308f6519b20edc5138a53141e0b2448e8ce599ee28f212cc0531fb2296c0298ce504b2294a672c0531076187c4108a6519223b3c51342bd9e66283a0afcc3314c9014e0298f2902be296a029ccf7147a294c15e8a0f06c6297410287670fa6014c62342bd99ca010452c8a5512d6277c4d38a6109aa299432e8ea523022d9c5d582bd1c89339667b8b3b14ba283c51e8a271f96134c5294b5195c22d42664c72300f1323e32e918082bf134c52a804114b20e1436a86a516d22fd4722888902be299263dc1bb06f21182627c5f714ad305e33f914898174aac197415f92d6160432985af10de057c2d6886b0a42277c13d88b911c218c404d813302fa1b8a5fbc48f1aaa159a2ddc5bb03ea05325f8c6c501ea464a5dac21500752eae8348054974f18047ed4b9b891e16ca5c9c1f7093e4852597c03b02720782577c6170b8a3e940664ac98c1633ba4f4c14d107101c61b1807093c3008c5fb4945904e396248ec35d2019245e0118bb48bb31aac2ec490b8eca4b02484c59d1d391cce1b48732918f21240f448798ed233f23edc7130fb5217e1548dd48b37166c7b946f9828a1be242cccf506090bee17c82fa8fe7164c5f847f185ea4a823b0c59b23f51d362c98f208b2f3324182423585fa08d2180c2f51f2d0bfe86c8180829b165418040d385fe053203cc0d300f104fe09f8078827304e403c4145828a01e207dc0fb00f103260648078819b033403c40cb819601e20a4c14900f102be0578078817702ec03c40b1816201e2180c59700f102b60568078829b0c0403c40b7816e01e204bc09700f1006600c814c802f005c0a640ff802e03fa37dca170cba284a368cc1714d51b3625c860f0bd1191673192368c870684383451195ba366442743078ca60c1a1bbc0d70d162fca0f1c0d70d16185c5f94165860a2faa027c16f02ca4802017ccf703c6134c3ca8011005e1ecc0f1851106ee3ca402745a1948a3ebc520459f942e2c4454c437794762acc528837714451446288840903c600bc00887b30f561e542cf85a11e52013c86745a18f6a1c848128d3f0c86168441c46439062398c3da8721204a34fc1d78e67027e2e9a2d0cf6b0609167e0f1882f1c2d14460f184d395c2385a1bbc2e11c85078e3d587b31cc60ddc03e80110f2a078a1bbc4a115c22d4430c8c0b113d0d261a48a8c856f098415b42fb83ea0792165cd9f1b5601e2017c7b517d200ba0f1c1410fa6078c3b3896d13d229ac7d78a6683c7288c5098faf142d05065598a7f1d6a21aa017cb3b005d047644f8b50805f00bc3d980110f561e5408e814105f20bec03c846505be00bc3d980110702078c4c989cf15662a1c550858110be218c44a85f321be2aac8a6882b0c6218bc37085af0b5a1c5c04d85111c01078e01787b300221e541c0885f112a013a0a0c02f0f6600443db87b50f561e5490a811da4920d6c1c08377121221ac09e811d0cba2a7450b8767028104768fa811c82832a7450b8ef114d504f675a8a7e805f1edc73187b50f661e544189215005d033e6ba8462809f437c435402f907e2424418886d076e49d2009c767142d00463db8e63001e00440f1804f019e00bc90e85932436036c00987370b8a20c442c832c819f013c0f187211076339406783811efe04f2067c04f0f661eac008889f1c31) (ReplayFast.packedGroup 6 0x1d3c6f341418c3e21940a0838302361c3c1be8cdb0096158485b8dba8ac3012c328807d0c3e379c2b0855317da21743a7c82d0f1631a22b0cde70ca221744168831230221bc63483b71aae35ec00a41418c3e05021dec61f10ca012c1de84e107060df408d807d0e1e194434685291a7a36ec6f3805f18d227540fc8d80877b187c432853320e21c14174c11b0283379409ec61f1a7a217441e8f94809722442bc81410096017c29a8caa8097187c44888650af2012c5aa8705023606c40db8de5002a2f3c697404b827a187c448857909aa012c7fe80410d3a016c0db8cab0e1a1eac0f5903b17da1fea15fc05f0a6e32aa0a0ccc3112215e430f886509c2046c3868557176e012c7fe8dbf0906006c733413d8c3e224443285791dc220bc09e85c7022a138209ec8911dc220bc4168cc10ac2187c43285790926127409e894f022a046c1de8fa10e1a05040f5c08300fe1b4a0a0d03b17da142498c87fb102209fc3c8413d99da020c2ac903a80eb0ccc51991d31622282a009c0750b4a07ac0a0807503d6004c2d28d631e5201045d88995152d004e03e80750b4a07ac67b80131fb2244c3cb813d00a2014c6809332827b1e5c53591af2489004e020813d00262a620a0caa1008201447ec90ce80eb01f467b8625057e1d3c794807514ee2a1c59d84a11476288c6f38e2320b61f5c60d8efb16ae0ba203ac2bf0e9e3ca467b8141167601d4489ca4b14e228d47998a1c80eb189459d807d1e5233dc03a8a3f235e289203ac79709422cec4be80e300a646bc7488fdb1782399c39e857d106e31440ea8913244644ec03a8a6e92fb128459d8a2902263404711905b0fae306c77d82e980a6314441b8d671f85050603e8a8114ce1e5c680805315da35d47eb82e902811d3e47f8a7c857f01f436a88ff057e358454341eb8b0225f436a86530e9e09444ca81eb157246ec559499580fa2704435882d107a1e5c7e78a8e92fb01f44be89831329270667b807d1c2e31a24cac99512fa16942c0862719ee07ac5558993139e281c51d8f2905c229dc378835d067207ec761882b169209d44ba80ed0e221c6c6c3847d1076469c54a82950822039407188a5206637c24cac97d00fa33dc7ec8d1713071974666497d80fa33dc5528ab91e521974538886f079e28d49458c688e9f1604329897d1fae2d9c3a7882d15722654547497d94763e4c6a4474f80fa1b5467b8fd91f523a14511876721b90afe424804100a23f6415f42c5830225f444489c1058a29ac67b8369148a445417083390b3e07ec41d871f0ebe11f42528c3715110b1667b818112fa22244e0886702be1dd432986a50b0218c431789831692429490684e709de1c4c3b3874f12da0b944ed896705920da4162915b19d5260e4c189f7137e29248d98a6f05c20d7c19c82c90402310413a897517a11dd631286530d4a160418485a5030220ec38f8e4906b627ec07180532526399c318862f0916346c3ba8a4293f720ec25e8c9f1892042c0e786cc8eeb04a460f871f10760b844158775054227ec72084bd08fa20dc2ce875f08123eb24fdc30905c22d644f58a690592456c4f68c4117a127064bf89bb152e29b42c08cf705920da466e8a4715460b84209871f067211f40fe8a8b1d8643ec4ba8447256a0394578497d830225f454b858119ee38644cbccdd154525f60c08e4f12fa29145fa8e1905c20d7c1c291150b3d25f6727815f0b021a94329862519b62174432883d06b6307c318862f09ce13bc4be83498692428a4bec6eb0bea346c5c48be7014225f247fcae116a2385c44f48d783421c3a1bdc37b10763fdc75984b7134e034c854835106a62ed400a47d790762f7c3eac61920b612847c2814c8fa3032c0f04733870a2e520afc07d224620ec31288630fa2057c55c86250faa28741c2837d132e472439947d5a24620ec6628ee882bf448c41d815f1a1e265c3e887cd172a0d6c1be838314963ba41708ee5188d057e0c08f030faa1f5c3e89123107627040af88d71c362a3c67b85f50ca61a942c089fb1386292c4cc89650a3e36e407388ff0c5d386e89187cd01e1343e891883b0059002e30a888710c21a240058e1b0b96343c8104f03953a1f4454d4ef994d6195c53b4ecf8fc61e3258acb151bea1924326855300292c560a38b149d6b0fcc74ec0cf065130861bf8c209be32f4431a862f02661ad46f84e9581c6014a748c7230e4a20cc73ec0cd0b8d2bf672c81f715fa171c195849b255539661968e59066102d60638005016903c65d9883301e139ce4748dcb103924e617a89389cb320d48b092aa87f334841fc8e5899931c946644e598d2634845c081f71cb20cbc41a906d2555396669081f70d262e042e0873f1f763322722c05f0f8e2c3a721c8411daa183c07a91c52235390638f88411daa183c25e8f7501ea446c2ad904a9bab1cac41c4dcf93420c12089ca33141628dc3b3811299ab1cf43a087250e462f3c3e083e1027e484a09ed12318d21bec368813d0592335432e91f5187e2a0266ad031153531a666a8a3f141a2924525910b18d1335666a91b3082648348e44cd5a24621ac3cb8a71155a335450e4285850a0ec2089ca29146628944a181129b832ab47e58a709b77463c0294d9f8cc622f2315c62b1b75366615a910c9a1f04446874d879566361c5574d8d8cba))) (q (ReplayFast.packedGroup 6 0x351c31182e300d2198c4b989af1162230445e88d3120e01bc1e180b506350f0e1e2886f0cc638bc291862305c62c5c5a8429d878a0b8c1c88fed053a0f0a5a8c9cd10552bf631183c51c5e21bc3318afd21992d361e2886f0ca20b8c18b80bf0c2e171257ec5230c460f141718afd162e20aa57ec71b0f3e2bf2573c9cb131e2b9a57ece750ee62bf258bc62d0b1a070c7f64afd9c2a0e524e6c279207207120e7c1cf1399219643280e2920b22545a84865920a000c30a83c505c62244432835b16720c5c0f380bf0c2a2cf4416882f23962ca2562c06b026909b6390826c920b2b14020883b1c2e2b14482886706120e2465e804110760f1438f8e2f0f2a1cec0f38b0d15e30d6c7684ac5920a2b145358f2910ce437c6584ac5920a3d345338f3b1e5229f254dc7271d9d19ce619840d17ba055c576852305c6000c41586d50c5a19ca482cc33081a2f740ab8aed0a4648c41718f630c460f1448280230136230445e88b9120e234447080c71b1a169c09a806b0e3a20aa482c31706360da401281c316b5188e31189e3011602241e2840d0889188e31189e7120a280c57a80e28dcf022404686ab0bf21b9a482c0030c46279c4828e6d13dd24161e28b5f13e62a6c2c389eb0c46279c1e282e3120a02fc7888e80920b241418b4a9b85c620ac38889050c46279c2508b16920b0db44e9462399621694333865d13e627bc4828a03008220ec3118b3d01c524164e9865d1c5e21240328063008a0f14171836d03d20c5c9188bdd0182169c09a882b11ce241438e4a8f911e382a545c2d5112e06ec07784610b1e411a525c05f00b61a724fbc59d1db5273e17a8fbf00b23d0249cccff002924c618283b291bb30f46694775906e3aa42ce474f8c363082353d2b703c1195674792b68a8b1ce414787ca899f036c5c043078d4e0c1a256c4ad0a86151431744cd916222f447388ab08d226021bdd1a502ee05cc893850703c10cde42190a920360d4a17fc9a716990b1600d872f077902be2c9883903ae02bc498889f10b909b6069911e84a346940a4864d25462c520b8c1710282004a100ca83150229ec6af8a7c83bb2a345a48a8e8283024c10081dd008201440a0805283bb024c0ee82018e420e047bf8201005e1cec39c81f7093e125493e8eaf0e9e0182100c3811efe253c7248201231212dc26588dd1c4908064a783811efa07dc41d8b7b1c920804712837b099e49bc3f68e2c84030e047bf849f092a3abc0309297127107760498d6301e105060f78eb91a79047e19b84bd18e61672078c02f0e420802058c573093e1382049c17100261c840588fd9005e010439d8739093e12545f483bd25aa024c0418d28816305c4009872104da20ec12880b10ada073c30484bb0fda1572058c26d19ee05c4078883b00261c8403e80b10eb6399408f8053219e038c99990ef14163b5c512411f8e4201449498d291e720862058c26d19ee05c400980f104a2077425b8d2b06b620ec390807d0c4a1fbc00a81b1023e01440588164823f014c867933321de0502058c5a30162399c6f984cd023d077641d872123121d7c7168e7f03ba499c8c8908681e3004c390883d16f2227c07884bd17e21fb4825426d82e2004c390802f008208064fb873a82e34ac417f811b02e227ec1008cf70caa044c1368a1b141a28148dd8a1c84db195403e8cf704da0b146e08a4a8cab273c5b4426d96d20d6c5338a2b1482104c1708fcb0caa29fa100c2ff02364ac44fd815f02e233dc03e82010eea2a2c5338a41142628ac209835f059209b2545c07d0ca6285c54d82c5145d1dd603e8aa514322a2c53e4201823605c495882ff13f633dc6f4807d02be1dd41008aa514322a2e1628a3093f71c841a187b313ef26e439c926d0f211dd667b807d0c4a0bfc08d8de902e24ac410089b5145a2a2450a8a8f0eea0d224dacd1b0bea122c370931b119108066998a671482279c5408973135e284c5158a7914f6104c1af82e11e8e1044164862f13da08040ad8bd091e7346c2fa8b891e8a26d20b8c8f31112365c1f184810f922e040b8838524e523ce958805303de046e44388f30235273e38f89fa85ff4ac417f8ce493831c841a187b325aa1ce4694849f092a020c04983bc932b1c8471a88fe92fb0c1441c494f85ea307495549138b2a17142e180d70f72407a477c0d915f923763da8e631d5e1d3e94b91208da323bc0d44561910e2c722a8c195002d0ef63c687910aaa14220a0c40d01c63984505411b8096187c0a08d3d10ba20fc08d90b7158a36ea08dcd3d02362d44020411b809601f4025861f10ba20b40a0811b0ada0ef43e6815f0f1634a439c43bd9a7a046c2af83bd14d6285c2a88a98877b34f408d855f077a29dc5118ab30aa30b243b38808877b012c30f885d107e34f443283bd0706044a1dec61f10ba20fc418882d1a7a0504432835b16a20c241de86d1142228fc537873b10de23744dc83b71f0d0ef61e783bd00d23ccc52043bd8df621ba1bec75f03b63fa2174c3ad2276488c158875a8283187c432837d176e34f4025802f0026044c8538e94827b0eb4218842f0029046e30f8cdb0096046c09e802f002504f630f8865027a1c14174870e827b046c2c792988237187c432804b077a0504382870d0ca2046c26f8d3d10ba04f441685510ab22edc03e8959107e) (q (ReplayFast.packedGroup 6 0x2f3c373837713e5086625b871f028212f44f589e7043209f44eb421998aa07dc0fa8061252e30241ad836f06560fc44f141418282280c10c862393ae0db465789ff183612844f38e9913e630244f5856197e241fc7ba4391939227c44ff414182820e44503432d93fe02bc19641418432275c459836913c605042b088931da51586057808b011a15820a0c0af13ae22cc1b489e30c4627cc4f5814113ce20ec045808d23321582311c0af1166022c046863b0ac327fc2a0c15f100d05062fa814086d30f3c1b48b7c872302bc26a832d13fd086610c8fd914050cb63fe815f0116023445988068433086462d8f7c843308641ad836706de276c4f1832d04f310744f98371180227aa10cc21906e227ac06c89e70bf627cc5f88f7520fe32bc4ff42198116213c3b589ff0e3e3df439d8c5506fe0dd43de90e713c6276c5038de113bd02be057827904321504501856110860e422b0c0af04f208642a08a030ac221342f98a03129e188c31689eb06e20dfc71086639d5e1a1c804462d8e4e1d8425e8591198e44048e046238be6280c39389e70bee27ac25e8bb317e2470481f85e88ac327cc426841d8bf617e420e89e68a8320ec1c08b7b10c6107e2f989f31c1e1aac30689ea8433107c10c8a02883f09e405787270ed627fc3d5894f18aa0c6c90a42798e4e278c10c8a0306de32bc4ff87ab04f22f044f5826d9812279a132c41313b508667ec80ae8283199c75f40af828202bc503872704ca08641db8bc50e75099620f89ff13ae20ec136421984320992136c9c91405099620f89ff02821c9c045808d04ca1cec3e68b7684cb0504393873b0022455c3c9421993ae02bc503872701160224132875b043209b2132c1410e4e35aa10cc72711d205040ed821904ca096c82485410fda1e0c4f28741028a04ec95945418e4e1d642a08e63027e04ec26080148a831d043c584770a4e05247de426583b609943db873a883f0504756426d93c60f3c1b48448840f1eac54d41419372275c0a08207020e27fa103c9d713720504393808b011a2724501883b1c4a39943ca875b0f9a201a0a0c737153627fc4e48a0310761c9c1368af7040e164c0a0420792fa081a136c7270f1a1e443f68d28840f038c4ef40af963a02bc4f18889111a280c4ff876b040e39744eb42079b6227cc1f98f6507f232a44f340af8e4e1ecc39c8343087202bc501836f04da4a5493e820707360fa423783f90a661aa44f38697181205d44f5877506690e6e1a189c1040f081c927426d815e2c7439387b30e720d0c4eb89fb137236143c687910fc61fbc293806f114200544ef86790d8221641cd9080815f1ecc1a18727107613542b0841f13f626e41368af7015e024a20fc83b0e4e1ecc39c83430af63364957426d8f660d0c39389fb13721e3457b87ef083e074c79791a504d9107e41d87270f661ce4265875e883b41844f543c385061aa21cac4930b8d0dc62fb8370872332b44ed437181b2279a18dc72121b50a7617a8f9084f31c9c77f41ed8a821b8a0f4c1b30e06497485541c586fe03ba0e1c25b0765055e2e3922b22a102d62838304814f184c7a9409f816a21940e28e2f078a21bc291809f04f20094053862305c6272c53a840d24622f740e18157118222c445c894b127e07a44158e8d0ce507a613c87730f49071643280a7016a272c04f80250c460f14717886f04f2148c0e281e92462070c7a58773013e009471783c510de148c13c862311720b8c1848afd105607bc746841c83d3027c0128e2f078a21bc29182790c4602d40e288b1122a234c432843905c6106c0f489cd06e20c5c41585a72535071643280a715760f1443382e306120e240a7866d02ae35a4554839106b6225c0dd840914bd02d61e2830910de07143368d69016a015a0e2c00306121b5405a805705c6188c04f8025078a21bc7178523139a20ac2be82790daa0c5c2d38f27038a2d344d740b5813e38bc13c83c510de148c01280a70c460b8c463836d17ba0c5c6b48f4b03da169c05a41c5813e38bc13c83c510de148c01286230786367a09ac621024102d63168f26813f0b8c1e2831b0046029c3118e2f10de148c0b0809f038a22c47a588e711a620ac3b9838f072a061c04d80b5026907b6717886505c620ac0f487732461071617183c5063621bc0b08e2f161a21941398f63072a061c04d81c50cba04d44728911053a106c20681ec853b0f1458680c78612031a0e2c3c5161a0c240638865038a2a120f6c1e906e10716717879510ca1e7c5f78ab6813f0b8c1e2831b10de058471786230b4e027c0e282731ec60e540c3862d1c79071604f85a702c2148c01188b11e55031e1b68056816b01a406340a78c460f141718e2f10de351c45a852303da16940538663038a0c6c01188b11182234c48380b4838b029c1e287fd1a8e22d44378e2f0a46188c33180251182241c14e862d11f20b8c415806f0389107636a8f2683db2c5c053c7fd116a0f146a3886f083a01bc05381571fda0a740e18eb71205029e0128e2f078a21bc29188b51a8e188c17188b11182273447388f9120e20ac0f6829d014e070c8ae441d878a21bc7178523116a351c31182e30636008c0b088b11182239c4698907016a169c060882b158a107420f871d1fe52b169188bdd158a1c7258bc3c50ffa21bc7178523116a) (ReplayFast.packedGroup 6 0xda662a8d7f24290cfe4d7803513963f1c01a89cb005626fc19e836706da268c579899e867b00d4339411f8916183c13c4035806a26ac794811f136626ec3558035135600dc19e88d5135d0cf601589bf10761cca01ac02b137e00d40198cf713463f644cf82e106ba0cf211dc033006e1762092c04b02e1047e01589bf0e3e047c4d18b6906b60da45b4838113560d6c01a8033067d00ae1c889cb0056268c20e803186ce266a015c031005626cc07b884506e220dc4cd8769047604941ad83550d9a00ac4d9859d006a30fc2a9855b13862c9c6b94371805626cc3078adf096a12e4069899b024b00c401589b304760d6c1b78f41134e26aa018c02b136621142f98031137617ec4d783f7175e128425a8f811cf900c62f9841d06b600ac4d980f700620a6c1b881b10d8a049438684d10bd10dc601589b3006200541b883011bda41541528c7a86e3269c03989ab1f7e0dc211dc76910a500c61c889cb0c3e271c2a08629133e00d4018899b0dca079c0fb871d083e125424f92ab00c2114c1ad823a883f18a44cf841f112e26ec2a08391139600ac37389b28e3b18a44cf841f112e26ec2a08391139600ac4d98eaf093e1b9e7798ca9135d1b9620f8629133e1b9c314899f0a821c0c24a92ab06520d6c37247038e7a1d0441a87250e462f3c94b832e8dcf340c757463b8e4633c220fc9ab0722272c31d841e8a830e442a089ca8cc700d401986628dcb0e44339c84f1395198e2098fb08c770dbc4cd46298722272c20f862386da266a30fc035006e1d944b045418ed2266a20fc391139610765e6899a87230e444cd802b136620f43a18035006e10744e38b6d03de014c3a989c3005e041c75589b90e421e343c887e508f234a42cc8164883b00d401b87d3228d0cfe209833e872300ac5b389b2805700ac4db8587006600dc35985da865b00e432b8d4910de18bc318827b0a2e05547a5402b806600dc19689cb005626ec2fc85d880570cb44e585cd1cda26bc2fb802a86e30dac4cf432d8e8601042c9832d0c2a19d45634369983e267a196c9bb0d561d0c0208033006e176c4148cb71346134c01a80331356104c1a0427d8e4a1c8c73e42798e3e210425e8bb30ebe135c60d81d30a9e16748c5426d85d63d52132ca410bee290a11ec26304b6051409d84fd00c1086603f8081027a488a0a0c88d025b1c847ee40bd87e621f201cc03913a502be2ce8e40814f3f9c0dc80a68113203c622870e810f20cc933859c80cf0fe42e484a3093637dc605406583621c3a031ccc90b91012609f80608073021c5018089017a0db41b3836f13ae276c4f180af13d600e42f985f70bf20dc44f389f3008f198c6aa404587ea3d4a01cc0871406018c032804700ce0114024803913ea02ce3b4884c815f021c501806300ca011c0338045009200e44fa8769109a021c501808906de278c1b389db06da275c13c841d12b627ca046c2fd2029022e17a83f3212d02260438a0300c601940238067008a012401c8bcd13e9021e0438a070072018c032804700ce011402489f509aa18a44ff40878112021c4eb8b3b02e1021e043861f083d021e04489ff00c601940238067008a012401c89f50ece021c0f389ff0116023440588090f2a3b1c0af4087811227fc0318065008e019c0228049007227d43b380871d962f6c4ed408780c601940238067008a012401c89f50116021c1af823c8113022475289e2811302241ad836313a2276a044c36913ae00e45be9261076e0efc20489df04ca0bdc6308bbd03a6086c04182ab027900e60a089d70432278c0968a03007213541b48a06807302bc0968a03028200e441a8089011a09b40eb8e6703f21cdc02f805b0166281c0c086a315a227bc443865113e61a9437240b38432278c0a080b284db04b41968a02825b08640a0812d13fe1dac848412d8282275c10c89e3025a09b41c8827c84db05044eb821913c604b4136827d940e0f3c5be426d828200e40eb88351cce1cdc41b86a3111627cc0f786e713be27ac88c8dce843308644ff814113ae358c5018039106220d413681d71cce07e439b8495050e0c1406989df1fd21324673800284db050431142199ac6280c0968cae8283253c01c412d807202f4501835b1a5502f61b6836713ae0bd44ed40b386d2275a01cc141016602f40968a03007220bc421884113b627ac1b386e713e6417c1364039828202cc05e812d14061c7c3ac875f20fe1fac0e98f2f007227ac13e80b3028202f4096871f0ebe1d6483f87eb03a63cbc01c89eb03f61fa410c8a0284734b940fc421993ce079c10c86b313de469441c42198bee022c0438237190638a41ad836f01be275c4bd89e28073022404680fd16e2167448480391cde27bc4f989e70d42194c372412d8e3e20ec31d84d50c5a44443af89f3140e279c03f812d1e5e047c4f540bd8e3e079c05e8a0310761d7c3ea8170817b27fc38f876b017a210c78b89da817b022c043875f03f608e2059c4bd13d608644ff80b313ce05c405e8a02816708644ff80af0116023471187950166150450140b3843227fc0238067009201940228063015e02cc3b58e230f2a27fc04591c2843312f44f58219140618ec26a89f3140e18b44f3812d8cce17d42bf812c8c5b38ec3eb880d1c45086610c84bd13d609f613e85f30c263c344f9427d9c46)))) (q (q (ReplayFast.packedGroup 6 0x171c067ce8f029902e6018862101720e542b98117112e0c8470983470476033a190c117112e02e41ca80310d0e0d1a134ca150ed62a4208bc0b9072a15cc01892c50d0e0d1c1bf837101720e542b984c5067e045c96285290a6e18840dd90710e1a017c22a84d717da49c4369812104d21f8c2418dbf00363f92134c321064e09a444284b70eaa1d5c0f280ca898b0dfc08b80b9072a15cc0dd86210e1a4b1429b83dd08ba10a400a84538ab6206205cc88f01710e563108eaf01fe0dc40dd803106fe0d1c2bc8f53067e292c17b921486e30e5492b8370872b0dfc35f86c1002a045c1b8d17700620d1e1a38a15195e2a421a3cc09067b213c509876b15050a2e2138f8b0546116208bc621037615e45458f52808b00c4022884e81ff08ec8494045808a283205cc3f306fe06ec08b403783e2032a01acb81249900c601a80ff212600c41b38037148e02e452040ff80620d9c01b8a47076e0fcc1f78a5101fe1d345af8a4481ff00c41b383f314a200dc1db913f10dd02e665480458ed21dac5248369149900de01a81bb0c420a2c01b90931a823aba01bc03106ce290401b8897149a1dac01a8621008a294405c80ff051600c41b38037112e00d4310804514a20dfc7bf83470ca20cf4709434790de21ac1db910b06560d1c065428b80620d9c01b8897149a1dac01a8621008a29440678a4101721af407fca450cba32241bf8329065607dc0fa92150b3a032c24f8723096a122427e910b10d502e65208e89148500de01c802b00620d9c01a8621008a29441bf81bb12ce00dc0678a41017229347a980a704ca4b2423182d721fe2eac52240cf8376418406c90930e9e0fbc0cd8f591f4203fc05b40b980621ff401b836706fe00d4310804514a206ec05c83b71d5e15cc52c870e81730a2c067927308ba44740ce8f570a9a1afc525870e806f00d431081bb06fe1c3460885731d5e3a7201ac03106ce02e45208035227a00e4015803700620d9c05c8a412556259c1bf81bb0c420dc43fe8579112e30447a98a8b23ba029c522826517550dc60188367006a07143ca8a4d0c4202e4955894f14921f4c24a884d100609942af84b509ad00de0188367017229041bf8a5107e600dc52381bb111e045e614837081734aac41b861b017100de0188367195200d63b4894f149100c6506803105ee283c01a8a19006e186c3078a13142a3a6c61b8c4b19521d144a78a1a806f00c401a8a190476284c9558835129e286c64e84950e72287c3ca88fb10ae288a01ad2ab05ee20dc1bf81bb0c4208ec5098035076e3abc1f883f30642288c0908c0d00d2285c33b8db6806b188411d8a0d022e06ec17b837f006a0cfc01b888f06e321f4145c463051649ca19fc6210376225c7a98e8b08ba029c21b819d0da508ee9558837017303641ca4037942e188421c8a13061200dc51185810cba08ea01bc6a10d6634dc50a4035a5560bdc4c88037006a017433b84fb017100d624a8034822f07142bc8a1f0abe045a0e2d2ab092a20d439c41178f2a253c50d876525e100d641a873900221512018c37f0062284c01a85f30bee17ec50a8a190376045c0e286bd067d071601a85f30062284c2fd8a190376045c1bf81c5067f1c1c19ec5731d5e11c211dc0391446287c4af886f10d63cb4318862f04f6055480588bd189604c4468891f08e603145cd41c5942e00d42f98031142617ec50c8045144640dc01880350be6284c2fd8a19008a288c0dd81171ea6287c2fb8a15142e281437d86a10d8a1b0c00a81c510960dfc22c82b905520a8c11d9075143908ee684878f09c618ba0e2c2b5055a3334435862f143a1e54271878e822f0dfc01a8031142617ec50c81170cee43fc75781f70651045e01a85f30062284c2fd8a19008a288c1bf85f7142a029c50f8651142e292c81b8ccd143a1c84194832b242a07d429985290b3a486406540a78af23a2c5458d06808b06ec1bf888f008a3ad201bc621038a15e474582d523b900d601a837f06520cac0fa81f7019600dc90a404789ae045c26d40378e46315450f8ad5143630bc8008117135100d601880339d5e0fcc51183b7093e284c436886f0f2a194433386fb1c4a28640dd85730c42338c38384d70d7a31c2018c37f0c3603648498c0f076e3abc5308a22805700d44e5802b006600c44d14033814e0bd419f8047047626ac019803720c213146aa89b3051a1d344db85870bad029e0158035014e272a023c02b006a272c02380a78c46267a023c0351396029c4d985f9137617cc015823b13560cfc06c899b06ce268c17a8046814f00ac11d89ab067e114c830899e8057266c19e803513960cfc01589bf0ed6271c38f8bc106e220845e780a71b1e26ea053c23b1356029c19f4453806a188c4e54371806a272c19f83f7136600ac4df871f174d08ee01a89cb0476198c4d1423b806a272c19f823b07ee26cc0158edb137d08ee01a89cb06e226ec2fc823a86e30dc419f80331cda25944db4371933600ac4df8843067e17cc1b887cd0e3e416c2508bdf1f6e05321b8c035139617cc19f802b137e388c1bb8795179e321c4e3433f933626bc01a89cb005626fc19f876b138e0dc474c8c09137615844d9441fa4ce1d7a20ec84319e60e4683f901c86d31c7c4a7836886e300ac4df871f006a272c1b3836d06de268c4cf89ab05ea) (q (ReplayFast.packedGroup 6 0x2a540a581af14d21a1c8a58c33145a20c441786e70c3a055e71b80d902ae478a373c83d038a2a540a581af14d21a1c8a58de9186628b41c18a89107e20ec418882d1a6629e45c2886b10de18c431780530f2a0edc09484e3075e0ecc95d8329128202fc14081d50b6644b4245810723351b9657090df136a2a1a355c587029620f43438de9021220c44378631076e04a41d784090d5516d617085b51d051b0e7528170835f3a940d746ad91fe05c2355cd590bb51a7e5168587145d1a1e5708193832605c2339c3ef051519ae26a817084db0684223402b805609b201cc03915cd198e01c89cc8cab00e47a544cd805600e42664639805623ca314c02b00722eaa311c02b007227821ddc0390775187e01c802b189917be0158039122d0f0601c802b0781082e0158039041501c601c802b00e1106601c84188bcb00e4866458b8056162a2f1c02b007223da2ecc02b1c0106f601c81bc87b300e41ec45d7805600e4934458d805600e44b8456f805600e470a43db80720f6a2a6c02b0b19150601c8f788a6b00ac4a244af805600e425744db807227f226cc02b1d191316015803913f1120e01c8f2688e300ac3564457805622ba004c02b0011115601588ac887f00ac4534437805622aa1f7c02b11490e56015803915c90dc601c802b11890cfe01c88b0866300e4460404d80720132190c03911790b7601c8afe851700e445c42558056228a112c02b007224a20a5c83d10762b840a541f180a6304c6de84d5232e2892084c83f021229440e2c4d5035f2b840b8410995c204240b841939d4a012a084c83f0212289441e883b00822904522865d148620b47e78c33148e3ca451f4109907e20ec0208a45148219744168ea5147e2e140298c5517d1040e516843f14d102e64ea85290589029e7f38e80808b453c53140378f26154c916403394ae302452a4031806202e41bf8033006b06ec30780a71ea500ce05c8031006a00cc75781bb0c1e0dfc7bf833f092a1c8c1479273090e1bdc69b4033806206ec05c860f06fe08940194035806202e40dd837f0ae6127c019c60f1efe135c25a833e806300c442780371d5e02e48308035008a0fc424f86950c1e00cc2ba8bcf020e315426b85390e4612e428640338172183c83080371d5e127c13c803301eb1dac3b48aae806f02e41bf8109006e12d40d7403786fe04248de833101ea00dc05c860f0bda040c0c981afa5560ca20c9c49109b214948df410981ea00dc05c837f03ea127c08084b50e4619ac2444101a5560c8207ac0b906fe20dc2ce81f5065100de05c837f006e20dc2ce832903e2485201bc0450172183c1bf8037020203d40d786cf1bca042408792bb0bd903d6080803701720114307837f01ea04842f680d5106246f40308287050207c422c833f033a006412a86ce81eb040401b80b9008a00d483086950c1e0dfc07a86cf1bca153408184d7032601840bc8f7f092a45ba0c9c37f0662011402d82871d260a040c98459038a09561d98436820302e4307837f1a6e11c201bc0b9008a00d4307837f109212d425c8255051606d403081010bd64aec01b91bc8203040495b81f106610a2e1bf837084ab0dfc36785e5035e0674090845d08b203543ec8898844b3dfc24a833e81ff064c2f640458172183c01a80ff04aa3abc1ca83ef0b320114018837f08aa0cfc22b801505160b7c41885ed044a037c16a82dd08b10a2e1bf80ff04aa3abc05c860f006a0e541f78455067e115c00a828b0b32418411282d508b20ad424184878bde0182241c05b187a4a047dc864d1a0a121c46544578c1e41843638d3711ba485222ac37f1efd0fbe07a86c90bd10e5605c860f06fe0e5212ac0ff04aa08921cac4b506e33dfc19fc0cb256e0482168c60f207a12f44d0907d0e564ada12ac5750172183c1bf82470242127c26b84b50ca9091e02e8bcf18aa127c0ec874081ff00d405c837f044a091c25a80ff017212d4955837f21da06bc05c84b9002a0b5425a92ab036a0dfc2ba832b08ae2f3c411424784aa06bc2cc860f06fe091c16a82d10aea137c26b8109021e14d42f6882308ae4aea168c1b50b32183c830837f1d5e1a7c03082d106624aec0f885ed0212303495b8dd309b90b462cc860f020217b44168d7e84ab06bc2cc825505a2091e67c80150ade091a168c2f707ba0dfc2138df51f16094c130825d1a4a0cac0a48575021e3234832425585ee0f7425a84b9002a109c6fa8f8b04ba0522123c60f0bd2042426f42258172418401882470b32390c11242478172418401884bd044b213c497885081ff3dfc06540358172183c1bf83f3067e166460c80ff036a00d408782d10c1e089425a85e31b4e032a01ac3f3006a0cc207fcc1910ce02e4307837f10920dc46078d37048e095434280fe86e302e41f9860f06fe212406a825505a334dc01a832884ab30641f9886706fe091c67c80ff0f720a2c585863905a2095422c433f867e02e43078371106a20dc41892ab1a6e12d42f680f50d9e12546e1437186fe4bf4607433f817241841f9837f11020714607832901aa1a5c299873903b3076439180ca8643032c195411785463f4207fc3f31ec902e605c8031022e03fc4248ada81ff186c06c80ff1d5e12742e3883318a9045e018811707de0d1c30d80fe822f00c41a3837f0c36036411d9215093a) (ReplayFast.packedGroup 6 0x30cc51f47ef89de00aa3f5c7271fd21d643af830303b61fb44f28c8923711f663ec80551c2d1f663ea88670b4a199c0b8871f1fb21f647e781028fb31c7c02a8b79097a3dd48c4875f101a499a3eac5a50faa05c23ebc5a502e11f5602a8ea519ee2eec5368a470706310a3e6c4ef09ce0924339411b8236059a3d2c43712051c3e5388a73241a29ba0a2c145075d1bc632f85af02a618c223ec043009a24ea15ec9412459059e0b38b790c1a1a4c15e889f08fa16442508fdb0b8e413c391872501562e8223ec171057b33dc02a816716da18343498a510de20af413ec59104f90af602a8fd714760b8451181670c1a1a4c53b8b6906b62a1c0f78a6500a20af4493858119322acc388847c82cf01543e68ee30e1e3f640b38cf7211a2aac5288a3b05c22a1c54a899303de1e9474147cd82e2059e38786190c5a128447f8d1d1836288c59d8fe71372172c0b380128f4b437c0288a648e1f33dc02a8fd71c2e379a356c7f3179e1f2a349cf2900aa43c4356454b8c32152a2fcc2ab1fd516e60e9821a8b2f2b3c1a345958e462c1a17cc2f91d510fde3df8ffa878f343402a871f13b1004602a86a11bd216542c980110e1e1c841fb83c71072014c95581ee8b2b33d46f440c18182030c33943f780aa01442c9859717d5052e5398365149902d62c9867f21fa050c6d180b502950a0654785b90e421ecc1a187390946126c5b58c17077a3d941408d20847721241fb85f90b2a377482b823b1cba2e5a2cac849158217cc3e5884915821a4c2ca84930be636845e74693909208ec5cb83f70bf22b042f987a50f9a1a4c8758bcf0b1e1e5432880d702d61f547cc8a5a8fab0c1425085c710661cf44dc83b28d271a4c5d247cd90922b042f987cb89423a445e047a590922b043d280cd10922b0406b87251b591e964248ac10be62fca2cfc8330b89088611092a90fce1e3211dc849158203642f98bf310922b0406c85f30476167c2e38833029a07d483b832e8b3f21242508ac087ef212456085f307ee09f6250827d1fb50d9e53d84e1153e213c74483671512300452244e18f4a0af453584dd112605c225fc47f097d13763d282bd14d62254444889311fd0a3e147873909c2137461787ca89bb1ce427084dd0f6a233a15ec2bd1542285c2cf8fd9145e3ccc3e6459f9532167c50b8055167632843ea8a2e8b3f1e9415e8aa10b3e2a74448805521be30cc7eb8a2e83bf1c9438f81de8b3f0af421c87a500aa1ff444f8af108721e9415e87fd113e1f5c67b859e8faf285c15e8aa1251632445178f331489167e54c87d3142e1d9c5229115040a32fc2cf47d58872291488a8fc8857b4ac43ea8a9909aa10e415e80928fab28bc50b8fcb0f9b33dc52247a580aa393225fc4bf23351d567ef83048e9f0bdc787474d8b4636ba0bac17507f60caa3a5cb6b25851d1602689208e67034c07d8f888daf015417b826313d1152e25080dd0dae152c08a85ca8e3b05342e441df8e4648fc0ef470f80223b1a386c2f91ba901e603c85c4819f036406788ee8df703646158375019d1b9e3f687928dcb21cc8b287b88db337cc0f046ab8b96171c6908fbb02991a563948c6a8d0f015430a8b3c8b6b016c84e82871651059e82d88370e3e2f0455e8a3b00aa398c4ca817302ce0aec1d98a77224a2d3c532451590861d6a225d0f9213110ee419844b02990ff61fe873e85332ff483f8f77002908a63b282990e261f4c4358b6515ba1ddc28a8543187e21344368e33100a200c36c8271087608a448742998fa6201414c8c3e80f7057c03d452b8e461c94065426785fa099c00a437b87ce37d2142ca75186628e2133c4310e9505463288ef6821b043408285c680f701ec55b400f828e02042c985b5001e0c143438c05076a20b4803922502a2066c133850b0df214ac0ea873a84cf051c1d78c0509fe46ac1bd8060801f099c0078af70052096c803426789361c8c00d85b5028e01fc3a582f7050a489400d807f0b26401c13381510b923bd427d902102e6409420346879eb6059437c45c18b26126c0b2906a850b480c39f8291050916d60a3819d244a164c2e085b5028e067491281990b2643a424d800f060a2c940f045c1828e067461892250b2617042dac081051e30e43918948855b46940a4864c838b1e7c3ce828a835f37ac51092e3149d055e00a8073055a0bea0a5c593162904260fa8b8a80ab20f40a586871bd2071437380551556189437240558dce06bc343814b021220ec02a897f152e2a8c53685870b6a055c0de8a308b6b20f40a586871bd207140d7810900aa29b43738a970b0e20ec551897f107e20c4417882d21be1a5443581bd23da21bc318862f0c4a1e5451883b70252138c1c19275075e37d41d992bb065210d414081d501964b1c0308491166e122202ac6e70d0e07140d7814b107a37a408486ab14d63be45708a670bea16d402a8a29017e0e0c64492ba8d572b8435541578c3a0714343814b106220bc0ab46ab8dce1a1c0e2814b21be2e14435886f18660edc1e883d30d5628bc53d83830bea322c95d46ab8d0e07140d7814b21be21bc1db8053107a34cc6f4883f106218c431781290a2e0ebc6fa843502f61aac09988e511ce234419f80c5004e2eb2355c6870296071486f883d1a661b9c084883b05da039441586eb0d5629fa373c83d038a))) (q (q (ReplayFast.packedGroup 6 0x128c39f81f5064e1c72067c61706ea033a166c2f9029a3e82068c14d1dee034211eca7b059a08f2044c08914d6117c2e244dd84c21c84582445f81121514535428f90361bdc40e4231879e06467a382e121c102260448231153904561bc82fd066d0226147811508be2a8426e865106ce225c2708a9f0322022222fc80f1022225c3e18ba516d61a3c0dc845f0e1618b615a819d0ab6005226eccb30229064608a81b9179d045644b8c1109c22a7c26e8aa1051e285c08a876915321f8c89486510af2225c62c8190822b138454f8115145e397450b44dd8af2225c9628579112e3c7c35444db8af22062147ca1709c22a7c11e876915321c7c5d984db151108f61b3828e8093098412d823d002a13e470f8048870b109c3b1428f89c2213c54f411586ce138454f828f148a213c1188a9d09ba0dcc44b84e1153e285c3b48a990e3e210c62a8b3f022a10b44ab428f86660a3a166ca1709c20b3454f423186ce13841188a9e86db21441b3c35b06da1aac1b38a7b0c2e033a1b3c36d0d560e142d28a170c5a0d9a1c2c4e1153e0e1453546ad84762132355c4e1153e285c1b78a6b152e0db41ad862d195220ec53d462d942e13843168a9e8cff273c42280f712d60c0481a859d1b8617c21b6c4e1153e28bc1b68a1689b7138454f8a1709b60d6c1b7836d14d628bc41d8a7b1d1218b63b58769153a0da454c44db89c2136c54f45c589c22a7c5448a1706de136e604884f14f60b363b480b115310646544882310320aa42ad8015032206743fd886f0e3e0edc1668a6b079e28bc1b5cd7f19550b362708a9f08ba0d6c604885914f50a5e07284da846332bc50b415987720b8c1b58c3b062e213c1c790cb088609d4220823102b20a5c0be809b059916de38b84368a8b151450b84e1153e213c6578769153a158454c454589c22a7c1c2c36f142d0a3e2708031153d07ae181929e822b41fc82e40b18e3e02c430d8fda821f41fc5ef40b18942347460d871f17823d442c989b90162043c35585cb1fce14dc08a869a821f043c41784a11a3a306c7a8891d0e3e1d7c30c81af0c2617cc25285910afa332c2e988511525045641b87950ca23f9c2c7816b03de0ecc4358a64821f02c441784a11a3a306c7a8891d1a4e26e42c888370e3e2f041c2810f0c5a186c2e58fe70b1e07bc09e8379093a298a087c837070a02c441784a11a3a306c7a8891d1a4e26e438f8bc10c360de435585cb0ca2163c09e9181219d02c641784a11a3a306c7a8891d17be349c41b871f1782043c05880d722f2398c6b3410f81ae2f3a058c5b709421c7c5e087bb0b6e12847a885910b2620bc38f8bc101620a3c08a8bbb01ae398c2e240b18e3e2f0405880d71cc502c62db882f0942347460d8f51123a2f7c69385910b261c7c3fb854503d602c40878d408b8b06bc71585c115762a7c5548d5f156d170611d8850893b08ec6f743858e3e210c37984a11a3a306c10a891d029a30aa1a6c34d14010946421871f097a167407e80fb092a1bd424441f18fc6207208ec19b23e503460a685c30b8a1274068806080f3053403c40298c2219fc014830504a102d695582ca805319fc05a88750051004e08e861d00aa004c431411d948201043358a5080270e141c18a2500aa187442e81f114a2004c08e889f0c3a1ab21bbcbcf10b1047643285c100a5004e0f8861d0fe604743e5801306ee398a08ec38503e21fcc02a811c83e3015430e885d0dca19fc0f846e58c3a1b9425087ba8dcb18743f987ca83e318742c985c5070601540c086e5005203345d181f08f971f2c0b847f389aa29440208a410c3a291402a8ca3172a21741c18891148e195c3f9488785ea3e7a42cc61b0f951ac65e786b090a71ef44f881f72549189672f8a848003001c0008624907b181c41e484b8e3e081c3f18e72907f06ec1ba83dd084a117444b82da907b211425e8c730ec2167407d85ec902b20845588aa3102a3a6241dc61b019d205640a8ab1104301547eb481586de286a1b2c36508261b6e42886db0885202e16b90d68f772e0406b86aa8d1703542958b288d0f3cd4589462b89ce196c31744dd86e615dc2b889a712ad116622c881508b90d7e0208a670c320d7c13e8a6886bf17340208a670c32152c91c87ca8097012c65b804b0d0e202c51f8a1106be29bc10282e100961854184805510ce038c19c80530812170426e862b005e1c84406814d13d205943dd849b0d163f9c39f825b24061e348a08018901b098c69f8d91058918ae5388a7314de1e5c5a4862b10d5202e0258f150c2a39c42a545c18c2a015433a92ef0b2617047d28f5b0291012e02087ef00962a0a3f7c7fd02e11f666198a66858f0b1c6a947d781320cea10fc02f0e8901062d281930081087610e821f20320acc6ef47d59ffa05c23a2c72123b6098c6fe878d0566087a349c027004616ca312c745091d18367d185ac8beb17d44648b8912463192020ccf70081054e04d8153026501063ec87d70ffa169402084e110ce183434985f3168a18a2306c60d0faa1f642d2804109c21a94433866700aa18947eb89b5020518363ea87d90fae1ff42d2804109c2219c306869316d20d6c5b386a50b02199c43580690c5e18c413d851702aa1fcc3f78a6f12de28a48dd832c8fdf1a941e7841312c6282c5198b11065a1fbc19047f3944a) (ReplayFast.packedGroup 6 0xcb2014c00f02ce0104005802900a2437c67b805514fe1fac01b87e302e100de39380550eb634b42fc8fbd0f2500a600781670082002c5338a7d12e6014404490df0ede33dc009838900aa48846a4886f18660edc1e883d314560bdc0148d330e9a29e4318862f0252145c1d78df505160e0c21a88e108020cac0bd80cb0266119407284f30a86176a014c00f02ce0104005805121be299c6198a2b1fb233dc10f401f91b62f22008c2e106ba43ec64c8c47003e072c318862f01420614239843711ca054c1e68132801f002c3d98d9709aa024a005c029001e15f42c9836d029a34fc8d581690252002c00887b9199600dc4ea4011801600a4007814d2356164c69f8129076e0db42be804f02ce2f144ea8011006f138c31b400b8052003c0a691ab0b2634fc0b48017031602e42e280550c2a002c3838709112a00dc1f385310a4a275201bd1ab1a7e05a43f9400f80aa059401b80551b560eac39680d10f2211e42718ba3001e04a403a87cb0112013c3288de90c6501d601b80551b560eac39680d10f2211e430a85c7017e01d2068c029006e01546d583ab021a3cfc3dc8795194a059a01bc055006e00a415680d10f060ec42c7810d89361f2a068c055005200dc1568dab01a204340a88497032a0182086c055174600a401b82ad001e03446d582f70e5a02fc30e8075057a043439683b10f222cd423c85c2801f003c57b42bd8c22244c43b8d2104b60ec2086c25b00c2125c587407580aa36ac17b8cf7002604344a1810d00aa0aec08d82f705be33dc0098eed078e01d2086c0550576046c17b8a29078e012a082c55b0a9e1c1a068c61900aa00a401b919f0559013e01b802900aa16445d1804f01a204fc15640d18b22180c8cf404f81a201542c88ba3006e00a408280610c5a043402782ad860a1e1c4be404f80aa04140308dab092e13f4027410d815a36ac39684fd2399041606880550b222e8c301802904b604342e18d0b020a065641a830508f2445a086c0550052164430180d101fe0fac12d805f032a301441a8305222e2bdc8b1847f0d3617b42f3810d0dde21820cac0550052164430180d101fe0e845f540ff84b60eb41d88835060a445c57b847f01fd034602a8591174600dc3bf878113d225f4249804f896a1d5201bc037009e0c1441a80291bbe096c0a680d10f162b8c27e80610c3a3682068c037009e0e7c182802901a2138415640d1809e0c140ca84770052377c0a687cb009e0c140ca8477006e20d402a80291bbe003c12d814d1fce187406842ad8c3a244a0cac0370f0a013c18284931fbd03462e18da50a6e14a43c5404f8052377c01b825b009e1864068404f805200dc12d8d2102ce013c96483ae809f00dc02a80291bbe05346d5825b027e02b4030804f0a66054630c85c6809f01540148ddf13d236ac056859e801f098412d800f1cee401c00a85531d0e0ab41d5898c806f00a46ef8055006e013c41a8b1b0609013e6d58149076900de0148ddf00aa00dc02781059b5602b41da404f809e00a46ef814d106a0c143c984790f95013e01b80291e7e04147318ddf17a61e341f39021204a20d439680ad141100de0278037020b14dc294878e806f00a40278f3f006d013e0148ddf029a2f0a01bc0291bbe053402a872112fa3fd424d85c90b8e185434d402980aa00a41d38037029a2faa01bc05500520e9c6d583a917461cbc2c9855100ba0ef40828385006e1fb4017403780aa2e8c2c881050b2600a42a883a7070a05ac027836d0afa1cbc6d583a902522c9c01b84e30a92203c6f48636820b00a41d480551746164c1d38dab0e5e065467b8f37057900a602a802908be04145d1872f04c648040a882c513aa1c7485792370a4e0e146c884d51c4a1fe20a8c10524022c243ca83b710da059a05cc2630b1e02e2082c02919ee01540a686d70dce36ac39683a502a2180c1ab8f370f2611e423f85031eda171c5cf85ed0d9e1bbc0828bd682a301543738dab074a0e6416f872d0dae117c014808919ee004c0a884d5001618446f489411eca194443990af0f1a1e443fc84e308fe18bc2c3869f14d20d7462381fb0ebd054602a86e71b560e94396814d02ce20343c887950c3a0544435480d8dce1cb40a684790c3a36847ea46e780aa05340b246d7829a01540b2838500aa36ac3968503074a1e44373802e8c5b180c8ce445f805215ec3168833029a1b5c90083b7101a02e422f480f8c2a1c1a406cbc502cd18b602a87f4805301542c98ba30052164c1c28dfb0a0a19f4803864f204a096c31683b3106a26f2014c0550b26003c67b84351e6e00a4326850702c900a602a8593174600a40b38651200e4a046448fb28fef05dc20347f392a620322cfc6190b3d1f5e058854a83d71cbc0f547cb8c3a170a029c05314c51f0e664806689cf13bc27386728aab355c3c8878d2446155409e43cd879a0c5a033c5c900ce128c39b925e8ec70b74642471d8e5e325a37bc09d0fad1bd61ba82f51bee1fc494146db877e1b6c5c246018c0212c2031c83307f2128c03143138e4a1c7c416923f06251b96391906c89c318444398bd304b634821b3c2e7086d08f611d8ad4811308f42708a9f01122a5c1b38e988ac7158c5ae46ab8b3a098c91b436d89c22a7c044859104760db22e2cd3f2356065c0b480168a8b096c354445f87ce)) (q (ReplayFast.packedGroup 6 0x3e602d80f880831c7402040678b76019a1a2c345069508a63cb822889d320c427443138e460c4a33dc05b2005189e31386d28cf3189c34e464d8c4e1a5a00bc627002d006631380188b47189c2d145098c4e1422286c6270a19022632680888c8f191c04446498c9202220a4c1490111131e26380888a03140404446778cfa022233ac681011119ae34280888c7f18fc0444143828602220a3c1470111190632080888c7b18f404444fb89f60222331c6830111193e36480888c971b0404446358d7e0222319c6bd011118b633d80888c5719e404446258cee022230fc6750111141628280888c3b1b1c04444f789ee0222283c507011113fe27f80888c33469404445998b3202222c9c5930111185639488410036130c7f444cd804613321e0c2e3078118461ba867e8c07183c6da46018f56212a2fac4211df912fe39684be8bb3041c66a42db86f20b6a2e3c6211ac9171632b8b848b871604378429781ce0a5a0bbc37915d103e60bb80f886db16741b645a18c262e72033c3f900cd146628c8bf6869b1604315434b86960d322cfc8450e65030601180c08533210c14c457b81a62cba2a8c375139d08668dc82188a5f188426b42bf8a5e0afa03bc72700ed152e39592668a93009430f43f5911e0fd22a1c05f130d009e01385d88a4b42d406e4313a5560c4a08ac9a70229055e39281568a3f0094331413d85fa04f2281c37312f513863f485a089ab20d493e44d390863dda253c6131a81125e02f905089271644300414b8296046a134c26901a10996132812486371edc18d42fb8e4a0bea242cf6f02cd120642d815e88bf3e9c0294435a3520372215d2d702890f3682b8166878f2b2c05643bd95a6024a02bc05702d10eae5fc8164874f3a2453343a58c9602221d0c64f01110e7e42c8a2a873315644f287fb056a0d6207dc7230e4a03ea1c1c11b007a05a43b38226811f2af404780dc87034adc581436da56e00da1afc20909b1002e0058f1c86bb002c3124357801636a20d7c00b035d0d260059084808b002c0224039801600e2181c00b12150b160059182857b002c81442278016089a15dc00b24d50ab60059152850b002c96f421f80164822100c00b23a1067600591fc832b002c5614193801644120c5c00b2159062600590828303002c73c41718016226a0b4c00b1441059e0058aa882cb002c4c7415f801629d20a8c00b114105160058ab6824b002c527411b80162aea086c00b113103c6005889c81bb002c55f40d180162a4a066c00b158102e60058d7c815b002c5424093801628e203ec00b108d00f60058ab0805b10ac01e4029801610e45548abf150a199c8c1800b00fa2a145548abf08721ff4014808900161a942c0898f0ede0cb2014c00b15522afc5428667050a166417b8f35005236540a480cb0d4d00a679a82f700521a1c92e8c3d012500a62cc80ad01722c4c0168029187a1fdc5b78305075d02e6397871d1b92098c181848502860ecc2c78d8a80532c4c0168c3d0fee2dbc1828028815b166417b86871e6a30f4016864f09fe498c1f38028805b050c016814880532e0c6fa8b6f00520052049cf83028e2cac014407d80162aa455f8a850cce1ff45608a93210a0144753800b0cce263c1e88c371fa6147c370853f0ec50156317863503123712028c1a50dc5013e0058dda8097002c427822680930c140a240418f1a01243c5403781920782016c72d25023b72014d1a5033a0664327927b03c1004e1fc887e8017004c361800a8027134c005c0131042002c62b4013824a0154771811b167602c40258cb70225003e1088d06801700b467b801300fa059c02082e1001e00a4005804f006e2bd4028807d02ce23fc056407d806e014467b8013005a0b8400780290016015426a8181090222240af80890ca237a403e83490b0e20ac4cb8e110bea427a01bccf7006e003c0058a7114de0d7c0b384d5241a29ca028c00f023600b4025890502360104007802d19ee004c17080290016013e0288d33168d00b601b804f005a046c0208a67167628a2027c02d0236010402a84a7057628aa016c02d09aa059c0208055009e024c8cc8a2a812701545a5404f806e28a401684d502ce010401b8b3b14cd00b601b800f001633dc3878055005a013c0b38093015b010400580510401024e1c080dc80eb07547f8404f82ce010447f8a2a806f10e401b816709aa024c014800f001600dc67b816709aa01f40af834910920e2467b8013001600dc0b381810112003c014811b1bd2161c21c8075009e004203ac57b09aa003c67b8112806f00dc03a80ab8f2a216203ac04119ee004c014800f00a225cc53f8d33037a2084515404f8ca2152a01bc04119ee004c0078029001621ac436816307a200dc0288b0114f625cc5408a79213e1ddc33084ef1c3a00ac190403790d6194401487d6805f139c317402980aa385c01487d500aa01447eb866b02ce437c02087d9145500a6014801b0e46126c59d8e668053164402a8f5b0b2200a40558600805300a41828591019a0782014c591005202b430040298b2201547ad400f8162003c0208028801f003c014c66b02cd003e509800f1fb228aa007c6c314ce33dc79980128017002c0c9800f02ce002c028876f006e002c0148743005e33dc3a2805101e100de020922114fa25cc0448d330fde) (ReplayFast.packedGroup 6 0x5a401e8125040a051419c835b035e0f7417b83830ea6042457d832b094a011c06541d182d2051401e8713015602b4017816702ca1e5472f841f024a106c102848d099a03743338b4910de33f419c83c9046607140e884d8899b1b1c4468cfd0ece046a246c12502be0d8c19c441f828a00bc05580ad03de0e761ba803d0e260bd4142882b108a15f458f863a8733027c04943938e46126c39c4381807a046c0a28169070642940fd8125084a2d0417e884501f60d621aac00301250c36058803c85570edc1e7888101b9086e04981d99866057a04ac3b71f36220202cc66b0e1d00be01780ab015900be3ca80950b4a03340d1803d05be00bc4168845024a0114170809302d2069410283830e7635fc62a81f500c204fc1b6402f8f2a02542d280cd034600f416f8145005e167402c81a5256e0e0425284b90ea6076436b812483b33efc1ac81ef0576014a0d2c7231a750166066859d03f61d4c25283810e4612542ca8488805f1e5439292670f2a02542d280cd00b2051439281bf10520b7c0b38165164a1ce439d849f03ea018404981ef029e0b841738053024a03dc1ac921f0d9a18743508653005d068e38f8841015e12f420f4059812a1694066805905be05143ca826b0f36046c0d181a51d42210434141a582be1e54398835b06c6211407b83551f12021c58f41a3819a17cc0af8409081a0804029884501ee0c043438359123a021c3a086f115be3e04809839909923d9c10d409580b2057c41382df02ce05140b287950346076406e80950ca2148c32986690b32220443d833502a2002c3fe804d034a1024206820100a6211407b8b411f020d64391821b055607b60a483b4834b09cc1db859902be1df439884e306b60224094839300a60fa41ce8f4106ad02560ec80dd034601640af81450f2a07b40d2826b012a0c32233c59906690c3641487950b5a122c71288290b5a122c2d787950e620d6c1868093199e2c641f485510089025641482df0812080442280f706020d6448e80950b5907b641485210b59069606e815f104e059c3ca8467012606943fe815102461b0402941a582ca1ea4026894b034a24ac0f6446781ba20a40b381650f2a0b8c17282e7091a1ff4233448d80a6059c0a8818910fa4084246866288cf482c02641d9834601640af8167028a1e543cf879d0cce30cc0b38667028a024c266803d03b205a409282eb08cd133675081f5015d123690585af099a16b20d1c5530346024c02c814501ba0d24068882902ce1e5429f846f091a194463c453f81a20f2c06e88270f2a014c02283130dea14fc3fe879b02a21b0229fcc55023512362e9853f08de048c32881510b5a1ff46dc8518834703741a480d100b2057c4148167028a05943ca8f49034624cc13b83cb091a174c29f8566891b0b8c029834901a2059c37086af0ca2220424690208bab1c7c62a448d85ce0b94170882902ca174c2ea80e911b610fc254803d093e38921e5c5230a4231f213bc79b0f320a2a0d1c2e1069201640af80d102ce3d2417382e502ca0fbc24683cb04ee1afc20b81a308891afe46180e90dd51236171805301ba05943ca85ef009a148c246404d809a25343d445ef8ffa0d2406881670312194431c45538692034402c815f02ce05140b2879f0f3a014419f88d31dce199c02880930aa6049417680c518ed154e33381d986ea1d8a02cc0ab015a0764029804505c6024c2a980dd0d2e01643bf816680b30de406683011f7e0da47bf80588aa7011402982e301260c4c1bc80ad02ce0fcc784808b0dea02fc0fa81010932154c06880cd1152186427d86630d7d076616f87950bde0494170809317160f741bf810915f6040402e81d911021b9c37186f283b317bc09282e101262e2c1bf83dd05be0cac0ec8afb01ba315434b45ef815602b40b38795001a0d2406685ef0eb61dfe06e866706f21d8e4148827213616bc437830f01251d6e00680d107c621f4440888d0ca2198c08d86f50eab18e404945ef815602b40b386530bde2464094872a8bdf02ac056800d019a05140b280dd0f2e18a2233c205105216bc2d6875310de119c2f7474d9f9e034231dcc2b108a18ec2cf474586e6375c22584a30b9233245e0473389c6191a372c6e502911cae4148e048e3b052431e872310711c3e33180608de7490c6fa80748de317cc67780cc8dcf01fc03a82188dc7006433146d7840a05a2369c88d24a91b3e327861d00291b2644686c790fa21ec3318b6a83a3093410481d08d8716940b3816501a2033461b8e09095219ca360c2e3012620a40b3816510fa37dc43d86510cc61a9434e40bd911a02f235fc6472256022235ecdb30c911a9e049869f830205a234ec69d09de18ba34ec82b11c60bbc2b7469b8ca221dc58c4697828a1e5c08d4687897a31cc4fb4685995e282a341c71f097a3f14925437783c60dda340cb231692015617684e700a919fe32e85811a9d19f64dc873e8aeb1c6c38c8c7718fa0d34471809b004d0e7e51880930bf60e7a1b1cacd024a0d8c0b4410f80e6043a248cb490079011e2488575008d0d1617a884306aa0d4438f83448cdb210c39582150de51846402851d10110ac67df82b10601171e0db862d0e0d154e00d861080ab20a402a40518cda0142261c7671de112fe26184be85b7109416d434b8aa6171a168cedb05a1))))) (q (q (q (ReplayFast.packedGroup 6 0x37434b82f702be051405580ad024a059413d81f705263a841208195807a002c3898b4910de0bac17683d3038a16cc3be840107de13ac28940f98c5611ba070c01f015602b409280210daa05140b287950b0203e406e81fd02be0e5c08d820101c2024c23786510d521a340fb90e7017e16cc245852b0e7d03862c08b230f321e6c170819519d203b44158e7512ea030413b82dd06320fbc476851f044603848614397803e03e406e8f5f004109ee13f82d3244507f600f80f901ba00843ca83e3111e21f207cc0ab015a160400f8389024a00840a281650f2a1a5c3cf865d03fa09ec0e288e101f206cc4c4839681f3051409280ab003e0e2405685810d2e1e7c32e827b02ca071447081fd00421e541cc898902f603e406886b30c6218bc09987710dd103e64c4886718b210a403f88972422182c2bb870901f219e21ccc145024a0e242c0865d02ca0e5e340803c84f707f434b80210f2a053c13d839700c206ec2bb88971046206416a8885002a156c2ac852d0a5d0e5e44b82d71a7109ee0a78697004207f444b801f0f2a26240d9827b1016018213dc5d50d2d07f605580ad028a007c1c4815f06c607f2121cbe3038907f6100815f0cba1e7c2c0812502ca1e540fe886f007a0f4c71281c51646122c47085b30dee139c4c041fd8f3e04940b2815f10de0f4c077c1c511c21a0200fc145003e03743ce879f008a014c05580ad024a059420d8383003e03740228053015604940a280ef03fa20ac38c871b0ee61c7c20d80ad02ca1e541cb838f02aa21a439c81c509160fbc04d85b283fb03bc0a28045092103be01080ab015a15fc06886330afa014c092841b003e037420581fd008a05140b2827b0732210401e80ef0c8e192409483f50486053c0e284d9049a0e5a121cc0d04850fd62bb92108487090c30585e881df106c312862d00c20b5c0b48b1106b603ba1ccc57f01a218cc2be83990742192431282430c16179a1ccc57f01a218cc2be8897073206e43168f9c873330345d4427b815a15fc068857d00a6106c1db8e4b0c66014c06e86490c4a3abc1cc424388fe090a00fc1fd0042102c44b804500a602ac0568125028a05943ca86c70b02106c0dd827b0706143c29185210e960fd41ad801f0ee620aa00fc41b0b0205941cb8131025e3b0c59185b30b5a0cec21f834d0b9e007a13dc27b1ec1102e0fe80210d2e269406e43838b023b0c415871b0ee615bc1cb41fd808a014c05580ad024a05140b2815f081607f4049835707720e0c08d879b0f320ce47618ebd084307242f1438383fa024c0298383083f027c06e438380421e544458383077718ac43d4383815602b42c0805303fa024c6ff805302be07f404983b9024a102c02281450ee60e3a0fec0530f2a07f4750841f02d107f6092805302be102c02280210daa05140b2816906c607f408d879905922e1c4e2815b088e0eec47692b483fb05a40fa81f702be011402980ab015a00840a2841f10a603740fe92ab077e0e0c0348618883f0ab40af438382be0d8c0fa81f7024a014c02280ab015a00840a2871f10a603741df81fd18aa018494b8c6301be0784437865d098d07f606e87951c4a057c1b18169024a102c0b284650932185403080d1029e071463180e507de07f419c42739a0a0e92055c0210f2a0ddc34b80dd234620cc5e0404d98aa35fc831402f86ea3dfc2a840218f2a008438f804d012600bc8598420805f00bc05580ad00420134049838300a609cc3ca829909d2107a210c02f015602b4010804d01260e0c02982730f2a0a64925841f8f2a107c2458e24883f31f4068427382ce05943ca86510cce037444083f302be10341394383809a024c01080ab015a059c3ca82f71d4207d420f83830ca2199c23780dc883f15fc92580d08707008438f87950e72122c05582990b5a02b214cc1a30199013601080ab015a1e540018053009a1a5c08d80dd03120a642f7871f0b322d0419ac3350c2a0c1214cc3090e3e075e39d873913721a8c29988770c9a016c0b581f903ae0eca026c0210e3e051401780ab02d2000c0298383108202b4026857d0b020a644be41ed860a005436588e903d90a6630a89ad0c9e0a62026c71f02d20e0c4208167009a1a8435289ad0b3225f2026c169070602b40b3882b0ee2107c29186690099107e31783cb8b3239021c1c0ad02ce0344066857f0796482c1c1804d8ffa05943ca86510cce037402686d313da057a1c1c16702ca03441a48e8284e7219c3ca86510a4619a443d888102a20edc3fe838f04e60132192c0dd0cce0b1211bc14503a30d7401e4021807a02ac0568145005e07440298021008e0b3c72f8599108a0bf45a08f5b0e4603ec2cf8149046e192430e86cf0576414a11bc8450b323d6c5a0872302920bf407d81e104ce0c9411b8d92859f05a40928201040a1232133c59905fa21145a08f5b0e3a37d413386cf097240aa123d01110fa08de3319020804307440298145007a02ac056802f0042003402342338e46360a023d0bb01a100860b48145007a04941028c3f03a2014c01e81690ece046c1238125005e011c2108205087202ac056814502ce05943ca823301260e0c06e86671ada1e743cf85e5066222dc4868021059e2d2426282368707397c364423386fe08cc029424786b606bc119c3dd05ee2bec123832a808f) (q (ReplayFast.packedGroup 6 0x14c3739073051a09ac13941c9906607220e7c8330576014c0e4c09f012615e46bf930a8223044415382b50529044641b882f0af2044440e82a506b20d4431080f702163e52088c837105e0acc1ac83510c4203dc0858110838f04740108795180e071a0c6c59d01ee455209ec069015904763ca8021003e00ac0fe88b30e3e0a4c08e8d7f01ba09fc03f8075010205a4049818103ce04f459c8052823b00841bb87950042007c015871f11660a4c1558e2505a6210c0708319106e07243ab818d099604740e78706865f1b142ee8706839302b43ca8021003e00ac0fe871f11660a4c04080dd10861d7c63980870392186218cc795003e1c7c4598e2510860c643af8c2b12390c66421847701a620e2169c57900410aae38f829300fe0b6414ac57910390a4e83f84d3002a15c4956881c83930724068427f8f2a09fc750411d908613243ab83590996047213fc01f0486008400f802b03fa20f4068828d06ee02b406e808100fe01d41398c2b03ea18640e4c65d039109ce04083ff080e0bf415d8e7a84d70c8c1a942438e3e088e421839083fb03843ca80211116220c0fe828d13e107f601085790f2a0084015888b19550386010879501c207f444584e1004207f43158689015a1aa40a280e10ca2007c01e82230d66066c06842238e2609ac0b282191ebe014a10cc581069a1a720fec02b01c2007c01081fd0dfe0374015802101c215c4328801f0f2a0ddc05682c5043218940ca8223033a0af2111c65103ee0f94133870321ce034424580bf0afe16ca10cc651058a020c0ed821905b220742ac84d7093e086e1ba8afa8433086c06e41fd81ba15c4328879506ee0b1417e84db1b1215640fe81db195507f6328819504fe0a2429783b3092a052443787251afe06720cdc0f705350386070819a835b4ae4750419b8042066c37686ef0d4219443ca80ad035a18cc683858103fa1aa4169882283fb1e54823802b01ba0b141a782af20cd0726056802b02be007c0e480dc83b7017c02d8678833703840cd81ad835a037406880ad0ca200ac0af801f066600840e48195186621bc04983b71f1e07dc1ba8328839315fc3598b8500a60aec619809310de0edc3188129197506b605680d10056057c010814502ca222c31586a9168609ac02986b3081a30a404982e3069a0e0a0cdc01f00421e540cd81ad107a222c0e3c7fb09b506b600f80210c0e1aa44458795159203dc41b859d038e17a47dd84c9208d066e00f80e1015a1944015815f004205143ca80dd033606540d68015052a0b1415d81c9055e0a8c0ed8701103507260b281c883b70a5405681650f2a07241578c26839316041a786b50d6e0dc412141c7908a0d6410882b3054a16742f586ff0dfa207a0d6c0210f2a007c01580e10336065406e865102be01fc07e81c7035a19e429980dd108a0b1417e82bb06b221bc1db8d4b0b721cfa0d6c6510359071e00f80fd01c2008401580dd0ca2057c0e381ad835a05ac0cf82bb170a014a0e3c71f033606541fb86788337194402f805b185a066c30389dc8337037400a82c505fa0aec12991f6832b189431680608223137c2ac8f9481c30ddc010402b8056495c010402b803e1e540108897022200ac070801502330b5469c41118ae2114a070c897110a136a015c8970e3e262442181cf0366066c5b9895d04721cea00fc02b0042007c07089a501ba1a5c3ca81110c4a18b4812806105ae225c6c48823070a4792088c02b0042269406e91290d2d030e0a3864b075e20dc32440ab8afa20942c285830c8e138c3be8c03038e1e92015c1250056024c170835701c208040af8145003e02ac056802102ca1e5406180dd0c563d7c155811b0f361e6419c8ec312ea1082061c09305c2057c0b2879f0f3a067467488131d86072406185e280570384100815f028a007c05580ad024a00840b2879505ee03e406e802b0ca2189431683e700c207dc750832f065200f405f835b10de07f41e98829038a0d7c19c402b8f2a008400f80e101f203740af8145015602b40b2802b0afa15fc06886330c92191c5f181c509b206fc2ca814880571e54010801f01c203e406e869705ee044401580bf065e0be40fb82230de504460a287950042007c07080f901ba1e7c34b82f7071202ac056812502ca0edc1f385770232127c7128ccf0a72044401e861909f62d24437814905d619c41da8649038a2e640abc8d9052a093a08cc3e70aee09041d181110a4e02241d288330c32192c31a81f503b642c2088c1451c4a14e401e800b09c61c4c3be402b8f2a008400f80e101f2037434b8145015602b40928165032a19c42f28157048204647128ccf007a002c30c8713169200ac23281110efa138c0444119828a055c17b8219022237d465d8941173209ca088c2f70752050c0a481470e4a07d417c8d4d04ae42c41948119022201842b586350e0d0866092816508ca11ec23c8477005602245a485f9028e37e401e415785ee04940b283ad04320ecc4a08157029211940158b49007a389423b875c832b1e54010801f01c203e406e869705ee07f40ca83ad04320ecc4a081570447050c0a4806109f615dc24c8538832b07f43ca8021003e038407c82f7048206547508e2503aa1bcc0a192b30291065607080dd02be051405580ad024a05940ca41fd8f2a008400f80e101f2) (ReplayFast.packedGroup 6 0x1a4403142a581123a8c3244013854a004a153cfff148d028e28080a280cf133c03340639bee0fa42dd87c70946018c1fe85c8854b16ec8d14013854a054400942a58f7a0fe42dd925f00ce1f0c440805d00be0c9c6e8429586c62b3c0af42938ede00040b287770f9a1de210cc219049238ca048c091007a1aa43e2868d11161c7c4ac40918d521f1444582931ebe014c171809101250a4e389862b0d122cc4056429190f621fc14886470c922c84969428f8a0a191a13fc01b060a1094421821506f20d42128c71f097a3fa20e9c8410e3e12f43af81d30b3a3dd41598f2f04a217c48ef86cf0f7a1604329860c84ef215c0b341e98c4a065475782d70f6207a4231427389fe1e42135c2f90656053474f92aa849f050c1278dc90291093e283872d0f15092e27f919a845b20ac63685b2844f20d439681490765084612d9117070a18fc8f7420d8a0a0e12101c54d045e10da002c005026507fe8a189d5002a1864325864683fb141433d89d5016d0726812804881c31c9c3f680e0837f198c0c4418d828648040bc86190192141c044411d979e06d41f0845881fb15fc1708ccd0ce23b0c5918c81116a039433940e9813e014a070c5050f15035e03081430c9102de0ca8619014f1414051c6350c8d02765ce80d7014d025e1ef83e11739007e27f8646801f050c04440098c3e164c7c64007870a0eba000c7950042000434b80dd000e02b408d80b1007a1a2444089a502be01ec0b487670592468c0a685bb0b26006c049880916ae157c0299021094630d430b85cb06961432003c7950042007c000869701ba051408d879b000e03440078097007a1c4c3cc833302ca027415d80530012194431586b3043100264d2815f0012220204ec7950042007c000869701ba051408d8007001e025c4d2815f0d3200f43e787130f320ccc04e862b11020024029902107d6127c2b9853909c613ec05182410ef9028e17e83b5028e052400a8211239d002601e87cf0e2603442bf86d502ca0a146ff82f105de024c6fb849f0ae60c0c29c8c3f047e1f84271800908ae1df449d88fd0496010c729820c813b1e5401080010d2e03740a2811b0f36001c068857f001e025c01e87cf0e2605943598b4905be027444080a300a6086417882ef0cbe09dc1f78303047d028e810846f093e15cc29c850d00361c8c722409d82ca1944346821911c6014c0949021075d025e3ca8021003e000434b80dd001e1c7c712873b093e125404b86f50315025e06991190576408444083af0dce18ac34780170175003e000869701ba007c01087950106003c421871f1a4e389410a873b093e125403a80d3012e014c88c902101760eca04bc3890f2a062c94a8df70d522202007c00100f60514003811b0d2e0374010803d0d32003c2b680d10afe1e5402990b7013a194431586ef0d6618bc271855d094a025a04ec0530e2615fc3cd81650f2a220423790210126127c23584e309ee1acc5a482e505ce18bc31b877d0cbe09dc47088d9026601ac127400f828a00f4389800100f6001c010856d01a215fc08d879b0d2e03740b28795001e0a146ff82ef0126497c24f83030a7208fc27184f70d6612ba007c145007a1c4c000800701a215fc08d87990f361a5c06e802102ca194431586b30d39001e010801f0336000400784a5028a12f401e8b65000e046a007c01f00022114007871f1891003e00086970042037434c89a5003e0004010860702d2028c08d815f01c2003c07e80fb002a02dc04e400f908a17b41ac85e9001e1672070c2f505fa024c5ab8052816f06345a040a38002007c15d8d67013b000408d801f1eea00f4003822703f63efc0c5409796ca001e3b381688003007c01580e1016e1e540108001159226c406e86a11a0e18cc1bb80ad0b021974162842f069e0a8c157828e800300840e487950042007c01580e1023a26c406e80070d420514005816901a200f42bc815f066605940fe8097094a000204bc05302be2f8c2bf8b490f3a1e7c19981650a5e127c00084a90436024c0ce818105ca03041738549063900065f181c5118615fc5a485db0002028c20b80e8800f04740a287950042007c01580e1016e26c40af833300160ddc05680dd02d207f402980d1007a1c4c0b287950af2001c25284a90a5e122c24a828517c61794468809d086e0b9c04b80930e4a42ca04ec57f037e001417281cf0cba3382003c165007a0374068857f0e261d4c10181ff050a000420b8007082e10542bf80dd0e26059404e81c505e60dc41f783cf1db213ac43785a908e902765f180dc800f15fc3ce80070146027411683711236071424786710b6508b635c85da80031e743cf8b650ea62f8c115822d03fe071475d844105e621a404e80010b6507f6068803d0e2605941df840d06ee02b41428be305e20bbc0e283ef047e12a43a9822b045a11020e7c1490c9104462bc836a816f04443ca8021003e00ac070811d016d07261bb80ac816f15c404189b101ba20cc39d873900ea11ec0e480b7164a0b6440e855b18aa018431092ce839320cc39d80830b7220cc39c847b0ae220dc4178359244e0ddc62a829b015a07242d18b250c6a018431085c6839320dc30c80bb19a201a20e3c9850159044608e8021003e00ac3ca81c71116037408880150ff6073c06e8837105e20cc39d80750392))) (q (q (ReplayFast.packedGroup 6 0x481c50940198022222c136801900cb004444581450122205a027c713009d0066008806500320a4461487ad11163d7c3908b5310f6080c68f81130d51080e44581270786255200cc2ab052a0064524884f02571da450640198022019415582910032004c0958a6714e2294c537858121e504ae00882950f7a01941558291003244dc36a8013008632e4427812b0b020ce441587110e8e1cec72a8a5c825725cc52a8a7f14560ee46498339088604ac09781310412080c3684291911618ac2cc863305210aae008828d91161ef4141c71f0d463892032c01111160194136c7ad035b30a47af872116a621ec68f86a90c560a0c089c28d246a1e448b3850880cb0a5403280111ebe44dc3de888b002615e426d8823110a0ae415480150ab621442f9848104da337a032c011052a21443de888b0be615e426d81ad20fe1aa4032406f828e192c32440439852004200ccf5f0023004400c815f0236010c41e82ab0f661c84089818b07d62d048a0859d0d56487c03742ab907a05ba021c01902be0494021803d05820aac04942c18032010c0af82c10f661c841b3820f00a50b0600c8043007a049408d8275828a097e852816880870044021827504bd044e41e82e880330044089883d00320cac8b98ded05810cae008811305ea02ac17442c18a220b02174c6f50aa21f1c24f8cce858329bc5c68a1a855f29cc138ca1f155e0dbc2884113803200441388275055e45cc0d7811315ba3a5a157c019073609c213ac7210f66181c7ba84bd108209e43f683430ec20e5c24f850925a909c600c801104be0a5496d851104dd097e3038f75097a1c7c420875f23f2312404387c917021aa40db81048033004400c87b30e420f1c1b383eb228201bc79b90af16821aac3fc406f86a21ecc303806f1eca34fc354868f0b3a2ccc41880fe80df1c8481083ed093e391400b91aa803301bc00c801100de0bf405581cf04ab2b7413741cf8a222aba055c4bd18e6492a037c295008601bc0e78f1a80df010c891806f071200440098a7313162ad454191b5149a2abc51b871305c20ce441582750b0218ac31980aa8087004430382790ec2127c1829021008501be00883e905ee010c7bd806f039f2b745248a1b0ed63ffa037ca4d143e44d45574043897a1c7c420837d05d10046008806f008602ee0e780bb0315073e6f680bb862602ea0c0d00f074e0dbc8be417f8e3e02ec6f6406f808601bc3d9872106ce01c602b8ded0302024a037c011002601bc038416f807a000412f406f8086004400ccded05fa0d6c1f4832b0652035437981f50dce040400c81ce8087004400983a302be02b4068857f0086014c206827102de00f40bf839b01260ee4171806f161a37fc649827502620952138c15f0236000403d827100ea00f2138c71f031602ee94a8fe307f61fc2021c013074602b4068857f0236057c0b280110daa219c05d876f0f661c841a883c706ce1acc01e81690606024c1f587d30592130c404851d047e09c4021853b0a7a1fe431b8129046902ee1d180bb0021097e26181688177004c038c15f023601ec038803d000201d64b6816880e30bf438f80710566168c12f8e67093e125481080bb076637d403a8d710e75097e38f83e9252a1fc47f1416f84be05ba138c935126e240417289ed0f4d097e39087b3108638941a1849f092a4b54304850882df18ac3d980f9069e1c84712834315a2125496a816f01a63e7c30c864104be31ca0e0c5e1109d01c615783a880230a5436a80130746057c08d80ad01a20804092801100a60114038814502fe311c70e8c6301ca0e6c04983b900de09d4586838f04aa0702107c2ad02d105fe3d9862b069e03e46fb818a81f315cc24f838280e315fc0b28ec31646318c07380e507de23ac88481688023004c056857f024a08040af8165071201c43d9872106a20f1c1b386b3007a024c87d801119321c5c38a82e101ca197c32d82750ce501c61c481250402004c056811b02be059436a88670002051403d820f012603e4359834d02d20b240ad8441088e0f6c13887790ef6209c2768c4702fe01c2107c57f16460b8420880ed19d21624415897501ca0fbc22b871311d623f416081a9178e083a1f5c7210f663c4c3c686a90cfa438c7b243c78e421ecc1b38e250686127c24a9021060a26e42aa43bd98122a321ccca41078e3ffa07cc62b05ee0fa40e780f9075e37d41cc8be487530d3c8718e248747004c1a343998f8e2e644a0801b0a160e921c3c38715050e5e2cc86330bcd0e461b78a1e85830b04207815b25690d663088358870713fc29c437186de284a1b5c59915d50d9e17b83e908de15142aa435f828601821acc47d10110d4e0a1920086a31c843d981fd0c560d3c0ff84ff20410d3e31588808633186467842af8566186417e862b16862e0443a8143075e487c31a8c750749073e15780f881c707dc7e040638c32073a009c0e30026018c18c82de86970bf483983588667128430d87ba8633018c7ae82f302a1038e07182f38f7a2162172c2e506cd038e058801300c637b40a88c231eba0bcc071917315ba2972179cded146e0ef45198113146a21545b28d1104750b7e0f7805285a7139c3bb42b589fe0224127c24f028e4972159c71f22310abe0a18b8085573f2c0b44063a34612840f18b8110661ce2009c0131bee) (ReplayFast.packedGroup 6 0x408490083af07661864218825b002a0184282866b001d01ae0a8864900cb19ac030403f948217ec523402181761ff400880130f7a038c0b2815f02ce02b40108145007e0a64066803d00161c4c03286a50ca61604138821916921cac17480a50c5e0d343ed8779012613bc0e682e5004e10fc47285b30bae01ac0a9406581c60044009803f01761ef414c80cd00ca03ec17482de80cb038c05d87bd0022004c01f8299007a0494032809305c20b3a032c0e30022004c01f80bb0f7a0a6401e8113008a0b3a01fc0e3028a02ec0088013004202b40b3815f02ca1ef401f86a50ca6160404a80df0126026c01e800b00ca2d2418382668137038c0088167002602b401f86530b02026c05d40df815a16040b386530d4a051417a80df007a002c389806516921cac029812907d2491a06fc0ad0b02059c329809b8f7a335c71240958b02194c352814502be0594092899909162c8c71285af11c60d343178307007a002c04d862309da13bc3898779087e09141ca403f81c602ec00880130042057c04a80df00a607bc0298145015a03b401e800b0e261de41268249007e20a41ce403f83aa03b401e80ad02ce20ac178803f0d860aa415886ce807f199401f41d58d420aa41a440ed908627c438f829281bf02540718145017600440098021015a059c0b280df0126075401e800b01f61c4c0688349008e15fc76c85d30eee12a42b282e51a3624b433284f081bf025405d87bd08de198c10d409581c6004404a805303de038c0a28013015a02540228ec300a602ec092820102be05943de830902d20a5415681ab18c63894148848b01a23c1c2bf80e50405025605d80e3024a080400980ad02be044c04981af19d20b8407680df02d2081401e8095105615f42bf8ed501a1044e08980ba81c702ec3de80110026090c07180cd03460ba46f6817f0bf606b20bfca13179a29fa071c24301c602ec3fe801304da0a344268851048e05fc7b4424786de091c50e428d802229b4428836f143109b6533837110a1099e2c0862f041213bc17288e48413160410442478ca61a94136424381761ef40088013048e03340d182a70485091e07180bb0022004c3fe828d10a210ac2c082ab0d4a194c12340e381761ef4008801301c603340d18267005e03ec0f7845e86572a8c43c8a1886332a042fd8aa484cf02ec3de80110026038c06681a304ce0a9e2fd8a6d148e2a8c7ff87691431099e05d87bd0022004c0718243819a068c5338a7f14823ffc3b48a1282271ef4237866b0cc601840fb868b12d1038e0718a7110a20dbc50e40e381c60ae41218713022602ec3fe801104ce29bc52e916902b2205451942678e2202ec42182a713e107560ea89f081c702ec3de8113048620940718dee812b20943de89f11c4a079c245809517b1038e23786510cd6198c2d780e300c1090e15c8243063237ba07dc599108a3e0417e8b410e4603ec0a4826700c61b3c217905284cf010c43b8266863321142cc831319e10aa62cc884519e203ec7c087bd0be217ac265863b0e820c8c0fb80591101090e6f782b90552090c5378f4f1099090e15c81130176004c428836f1d360d6c0e987bd10561a6c44081df1fdd075638f88432232186410a81d518e614541218d2306950bbe41a8d3b06090b061b18e9885730a5442842ab94da2b5c523429189d2119a089c2910026299c08982a98176210c4f8871f054f37bc149c1f506310a46009828d94ce2b5c52042718022059c00980ad0ca61604352815f02ca02ec3fe81251896326402980930dd22c8c1f4834d11c618bc09484ef09da490c21f82410bae1f7c3bc426d8b02091e2d6862f0dc211a42768518841316bc0a988e284070fbc79885b083bb19b430c41d3889a395c02c41518cc6007a05dc01102a22c7405d416f875625da05dc0bb02be046c0b781dd0d0e004405d807b0002046c0b3815f0402074c0b482950592111c36f880683a702ec100801102ce01ec0ee871f0002004c056811b02be05a414a82c9088e201c36e81d31c821cf42be8cd683bb1c7c3a180110176051403d8001002602b408d816702be054406680d1069215fc3758f451c12174c06f84a503ba080c0928843189208240c59227129e2ee2104d011024619443aa42038afe05940728b2308da1ddc4138719087e10dc01383ef128e0c842d888cd0eda27b406241dd98fe05a205dc011002602ec0d681dd14ce29cc64e8a6e83bb02ec13884e50026004405d81ad109a213c65480cd1bda0ba41cc41ad94da2a8c9038a188337299c2fd8a6c8177004400980bb14ce29b45398ca902971dac50840bb8022004c0a580bb033606b474c835b1bda3dfc05741ad8d0e0f34153419b8d0e284c14a8cae8177066c00880130476214405d8596829700440098aa7150606b40098a8303362a4460480bb029506b62fd88510d0e052a0cdc01102a2048c6f68013067a37bc2fd83cd2121010e80882470cd62e0200cc1af10a100460088043003101962c081450e2600040b282191056197c17782f10525006603280110032010e3d6888b0359006600c80111ebe222c3de83bb0026299c2c0828d14de29c46148a53257e28a200cc01111161ef41dd8019051a3d7c10180430b0237bc2fb81dd0af2136c41188850552066c00a41dda5220772101c011051a004c089ca7f0123)) (q (ReplayFast.packedGroup 6 0x9dc05640438022107a01fc01102ce3a9c06e4003801a000a01cc00110d5009e04f8a54803b0b8c1708053001a049200cc1431aee093a008c0a10032019c008801907e600747b2816b003200741cd8027015a0064008801d028216041f98f650ca21c843d982f7068607d40fb860d019a0dfc90a81010b3a14a429980ba803b009c00c816900b204940088145003a044c08d90a5007a1c7c94a894f1fc6017490a401d804e02b42c081670ca60074029814502d2016409281650d4a00fc08d8043189604c409787190e3618bc11284ed054200e201fc01111f6006200ec027015a059c00c8123003a00fc09481850087194c1b0403f85ee00441f98b910de6113c5f040278032004447d80de803300440218019004e05a402c8125028a0bcc08d90a50619009e00880430032009c066809300b2049417081af0116062c05285991c8200fa052c145015a03342f981250b022d2401e871f0532210413c8e411eea094425e8737106e47fc624875f23be3574366408b804e00640498059024a0b843de8113053208da013c011004e010e0a080a4804f006416f8019028a02b40498059024a0b840d7801d004e011c021803c804f016400c812502ce024c0568145004e166401f8059003204940b38093015a05140138599066900fe00e83810021009e17086530b021a947618b23194e16b41a68026803b004444687bd0115006600880df16fe004406f888d0f7a022c00e80590032033401f839f0632068c059832a8033006402cc01100b202ac17a8373017e004444681d315f202f40ba85370c9902fe00883f3212502ae008805916fe02fc02c81130126004444687bd0116014c171801d028a02ac0e840bf8022016444687bd0116378c05f805900222dfc07541278e26391c16940eb802222343de808b015602ca00ec011111a2d4c093801d16d502ce8eb8a0f08be02cc52e40bf80b20044446812d002201645528b7f002222343de808b251e044c53e8581196a02ae3de8011111a0a0a045cd510021016600880ab01160dcc0fa80590b3a18ea02cc0df015601640088f09017e019c068858702ce02b40668c6e80b302ac008808b03ee0dcc17a83f300b222043e384868157037c052807b000205140c480d103160bf405580eb21aa00f20c4c0df014a0514000807b02ce00440c5891905fa073409480eb17aa09043298e33061a02b2021c2e101be0344056857f02ca046c0b38349019a1bac74180e701ca3b0c5918e510ca6199433480bf0782014c02185ee82a306cc21684608227004444686c70f8a2e9402c8c14814b1c843d980df02a2062c05281d70311010e021801107c62e0443981b5028605e206fc0110226037c1898f0901161bd40fa87c712a2032a06fc0df02250616008837f15f61f1c0df4113822607540c280a1039a07bc5138a0f08be38a2089c1d5014206bc08980e3154d02963d98011014a01643318152830b02840c28aa703aa2a0c2fd8c5c830b075405081ef0226070422f8184838300441bc81df07c60bf416d80eb036a26e45c081890e7e127c326411383aa06bc08988510bf60702089c1af0225080e00685c083ab0ccc42c41cd8022246417e80eb0286051c5c0818900b218fc31e825304ae00540a484b3046506167138a0e82d701640fb834282a71c8410885050cf5019e1fc801107e6019c440415185020042089c0a1195e286207dc2b10b723efa076c9a7066d03ae00884252409038e74c8a8281bf00c400840d38b321b3c1478649028e005205dc4bf0911029600883e3014a43f41a98618814b00441f1888121fa003c28385050f0a0c141c2920481432694008409b9c4e282a04ac63306d501962c08d788043149c28440139cd216dc41540118026004405d80210f5a019404a80a103de026c02940a1812a019405d80210f5a004400980a103de117c04dc72103ae026a050c0951bdd026e7b2872118aa408204ac095017600843d6872107361ce42378533043502560328011002602540d7809b02ca057c0b380ad024a024c35286530b020b8487d8c991d06311c0e5862f11c611cc050818508aa237c075409b812a06bc0088013014a02540d7802101761eb400880130032033401f839f0346026c2fd8aa32206286204dc2e114fe47d4623409580421c8403280bb0f5a00440098309052a034c0af8167015a080409281690d4a194c2c086310c5e04a427187911d9a17e43f1925d0fca0e6c6fe82ad02f60fa417b8b91012a35ec6cc809a81a7034c01083890735034e010872101761eb400880130572033422f8fef05de11bc2aa831b0e723f8c131849502d60db204dc5f3019a17a42ce84b50fa102562c085c30b5e082437b8e3880cb008405d801100ca02541cd81ef00a602ec0108065012a0e6c0088ded013617042cc884517d5026e04a87210f5a034c28392d506850196010801100ca0e6c04d82de8007000c029409b80260084032839b002237b404d80a58336214204dc0bb00421eb4032839b0022026c89b8ded0ffa05641cf8850813700440098a3d14a629548728a5a80d7166462f4065817600843d6809b004202ec3d6824f2042480430c806b00ca2e641308227215d019681083b104b60194440406b8f5a093c810806b0742096c2838930812b1eb412780950137198c27f82b513aa186204ac23505fa) (ReplayFast.packedGroup 6 0x2e4019800703b604f4056802b1f5e037209ec13d025e03a40da812d02b2058435982e1225219442ba8ec0827b21440dd80650be6099485e8f5324ae194435081510bee04f4516415180ca28ac09ec2e11c0e20aa070c0dd0126071c0af4027804e0384019800710861c7c2bc86210c0226a411180f30862257437c402781c202e4048800f004e323c06e81b51bdd009e0138a2a81c3001c01980c9912e06ec1bc906f0192020421680f302a2117409a82d702e6045407040c990861c7c83f80150a2a3b7c2b882150982206491f8bcf019204d2048c0330ac2001a035c4311a2900ce007800701220374019819d06ee04f2019c09100d6003c0038033017206262bc8897007a024c894925703760624214819703920514000800b110a1c4c40c858f03d9072621487ab235608e43a0849f092a07220c4d2570c4215e40688587007a019c31381450002155c26b848b031107b66ce83b083130374056865d06ba16cc18788708067001c019806a81572f34508409183da02440558a328123001c1bb81ed001e07c40f68189000e003c0f683770122213c3b48985142107c60898a7f130a29ba0f6c00700d60ddc0198ec900660ddc12782328067225c019803503da4094228930683db225c92b81bb23aa341a035c0bf00d6074e089884f0ed2037a035c06b1466213c08cc769141501ae04f821e8067181c2bc88971ea61c140dc8d07179e0462007c00700d6003c01980be821f210c80e403380d6001c007803281671eac050400f8486003c0d881470c9602042bc86211352171c3838305179e18940ca8c05086202cc0f8850b07422c9430c40b3851209ea007d07f0e3e15e431089a9016620bc62a85b503b6065403085c7001e18d428540b38e3e2ffc38f810f03d900ce0358007006602540588246806701ac00387fd03a602cc0fc806b016200ca0fcc007012a01aa0e9c579112e495c894864b0c5a065483f86b080d7001c05c81f900d603740b28093007a02b4124815f041203442bf81bd024a074c17e87210f5600640fe8f010576005460291ab032a1864037420980d60374124815f012607e4003824d03a5081e24f8495204a48bc0ea8143235a05220ecc86b0eee1944399406b817201ac515824500d628cc0ec80ab840e28a2035c0b9049201ac1298ec880d70924003820914de044c319806b01562922104c2490412050490380de8413001c124884f0ed228441e786070af218cc035820908262832104c20910dd094e048824f909e302480b424d8f56006439086330b3219241d08651032a141c12d83050aaa0edc43781888493001c0fc8243912e495c0dd91290c6a192c0ca84970029054e0a9819483f302fc0fc80b904920896112812c8367225c2bc87ab00ce34e40d9864b05ae090a124c033048f28ac122cc09145900ce04f80328487065438541f98ffa07640fc80b3025d07e600386070af20764319915903f228a45138227881a2e14104c4430ca2190a103d207141507e60ec809f03f10766003817f912e18cc929817f0c5a2f3a0bfc8970c66494c69c82d7032902e61bb800680cf1eac03340078172059c04980dd02fe02b4333800703b100fe01f80ac800f02e406e816702fe02b400381db044d02e605c8209146203ac536820702fe261453e4225981203a205cc007041207bc52d817f01721c7c42885f31eea12f462a903d034641fc81288371c1a2f3a104c22502fe0822112c00702fe081c42880cd044309640d14207800e05fc42880cd0b320b420edc20713723ab20bfc0b1000f076c0f7817f01ba024c0b380ad0cce0764056816701ba014c003822702ce0374333805302ca2d8c42b886f076e0f541124007815a059c0b280dd019a007400682270ede199c3fe886f076e001c2c086a50659001e2cc8221000e0b5436740918122299a0bfc17f15462f3450c417f83b63a640bf4233979a284a01cc15f005200e2113c02b10ad08863d587210b3208841db9025062a0ad40f3908a8443166400c8007240218743678221070a1f9c15b42258ffa1dbc32a851d0a421b842d686a10afa16040034027804e04b2003c0190742141c2828305000d082674c812c83b7089406e809303b6057c73581d283b708940f7805302ce03741048e6b005635240ed41f994a629749038a0e83b707e403e81db105a07e2112c2090b8107e625085931eb6399c41a87230bb205244dc81f907be0eca104c4a10411087e52e8bcd141d086633a867700c108262c886051d2236844ce41db978231545e78143245d075e3ca80a1000107562128c5283a7000457640118022076a0e8c0110649023e008808e8053004401441038022040a0e6c0110589070600882bc837f004471f41b5802210d20c4c011043d0616008852482eb004420141718022344a0b5c0111859058e008817082c3004455c410d80220432078c01101e105660088a5081bb004406e4141802229da097c011147504b60088a868247004455e411380222aca075c011155503a60088a9481c3004420240df8022288a05fc011012603a406e40bd80320ebc6fa83850d9e14141d04067912e497440c881b0ae2019a05dc0e1127102ce0088a7714ca44940ac40ab882608c2052c78d184a206c15182d881431c9c3f1878d0af2136c40e885f1b95022e0b081630639019e16a801480b3)))) (q (q (ReplayFast.packedGroup 6 0x1e00180110236024c0b280dd007a0074056801701a215fc0218053000e260c359865d028a3ebc0e087210f2a1e843d183d70c5e019c14584e3024a10048cd82e10a7639a427940978c4a1c843da84ff03fa07fa003c011012600740568017000e051404e80970249027601e8bbf01a1001e00880930006046c00e80ad002e010c02980d10afe00f43e9804102ca05a41818091000e049417082050bea20ac38b8bcb052e1d42003d025000e096c0ea40918c4a024204bc0030022046c01e830302d2024c00e80ad002e010c02980d10fa601040b280dd1c8e08fc45a8b631e5a030419082e5062e0edc0dd82da81231ed407c40338c661c8400f805f0cf61edc2838505070a024200bc0030022046c01e8115003a02b4020809301ba181c0198097024a005c34b8fae812f160406e82e116c620ac38a871701ba19742c0816503823ebc1ea87a101820c8448f822c802f000c3908425168216746ef8d3f235645041f0801680cf037432e81c1076e3dc482440338006004408d87d301ba166431980330d2e051438981d88067007c019820d0cf500ce2cc801f07be00ca025c0670729007e2cc8633032a007c06b401d8022010400e80bf0073000c008811b007a0c0c0b480d10fa6024c0b280dd0072161c35988b51a6a012c34b814516920b9c093404b8e42078c2508e630cfa1e4491a873f09c60e1431b81292356480a00ec0030022046c01e830302d201042c885ff022a025c049801d001a0274092820506721024019804a822b004405f40418022059c08a80ad0082026e1a480d101ba000c08d809b0125010600180110316059c06e8115015a010408c8ea7076e047434b8856823b21047ba8251236210a469f411980060044006818a822b02c4020c01102ce000c08d809302ca037401e87d302d20c0c0c5804101a20d2404d80ad1c8e08fc6b788b50ac6128414583210b160b9441587110a6a049402b80c7802203740e0886b076e1e5433e81d480af194432b85931e79010600180110316046c01e830302d21f4c08681670126059406e801d001a049410285f5067210242118041015a2d8c3e98e47193622d479687150182015a020c0030022046c01e83030c0a164400880930006046c0b280dd0926128479e8e910ca221bc1db83d707aa371c238811710060ec43ca869700821cfc1438f0a8137199c31c40578cce1f4c2b180358fa60a2c190891f045a350c26c4011822a026c00180c7146e28b402b876b006a02c400840c7818e0452046c6170376210c1bc82db011a025c10a814c822b004404d80b100060d1a051c379108606ec5c7811505b6023481282150c4a48fc30c80a2820b1a1c0d740c98c161c7c42080c88137000c008871f1082026c0dd860b01932fc47ba84bd1c8209e40d191b10e92127c0df816b0209026e06481af0136000c070c123195e037a064c09b025e031c008809b0d0e02c4112402d9a9200b204dc00301c228dc064823b0135038606385c1019307bc06481af018e4992064c0110006213c1e68e4104421662016cfaf14f900460018011024604bc06382548023004401280c71465004601281af005a004400180c9045228d439080e105fa109407f8a2d023217cc2fb8a2b037612840f1800905b6398c81280970cfa129c32283b5032e189a08ccad5005903fe00681ae81c300440648003005a08a451a87211dd6258c3b28a2701c228b450580ff00121acc2c3823f1c8e33ec25081e31cc61cfc08186610ade3fe431b41038a8218c409883ee81ff28b43b2803481c3004401281af06b6211464a80f70536269c0bb8f431a3220dc45d86588193031c01240a78b3218cc564402584aa00b2011c023004a2dd2048c3df042234fc0314071908a0bf42c88bea80cf22d47968b6305b900b60018aaf005a28da023c06f014e005201cc6170376164c30f809715de0b6c03e8f5a8067016c12d87b7226603fa016c0c70a21007e2cc801e802300440d7802d04de06bc0018510805b06bc00181ce8023000c0f78011018e28cc51b8a27001a08f2008c203000645cc56e92fa800f0d7c9174003800e000c35380071bda000e00381af000603240038071005a001c00181af10860d6c019801100a500ce1aa802d800e000c0d780c710860d6c0f78a2700230bf40468e5b042a48fc394841c800700cc04980070d3e001c0d7835b005a077c019809301ba44a4328800300a60f14008800110e10046310912906ee06ec03381b301e600440908c55242d000e01683770066000c0c48242806700cc0018a2d146600b400380570ed20ddc01ace89145500b601a8093000e1a7c001803502ce00f404980dd000e06bc1ad81ef00a6109408e8859015a0334333802d028a011c185886e805b1ff40164035800600cc519823b02322132016c02d02de18a2016c207020d000e0038003005a024c34f800706b600d2016c003000e0d6c01a8dec800702440498007035e000c34f816701ba003479d80528007059c06e802d015a199c0018038805b1f74367869f01ee2114006802d00a502e63d5925d103902460038ded035e00346f18033818e001a013c65714f9003e25a8d82800f001c05c800f01c2001c01380b9012200cc00782250e8600ac32e88510bee040a015c0651456299c52082e119d2326420981cb053d001e013800f0122) (q (ReplayFast.packedGroup 6 0x19444288481170a029a03fc003036e032c383807f05b2207483f8df302720484191817880ff020c03f86268153065430c84c70549029e6278a54814706c407981211352032a04ac00300620254033409f8b82019c043c0030e3e31546bf8061108212f43af82d101aa021c3ba87951a89026e0588066812b000c17a871f0839024e00184a101b2186c25885cb029a10ec2c782f8811b1604306406783a6019c04d851100cf0234033809514ba29bc04983bf06ee01a453f4095811a019c04a80ab043e481c6c68a1280e70a6c0394095811a025410f85c5240e0ddc50c409580ce02aa046c08d012a026e12a8aae812b02340338add055d0236046809b14fe0ef4033809b14de29741df809f226e0254319927f0886214432881a10be623d204fc095011a026c53f80a70779026e427876901360234887409d800615e439087ab0122041c18d81110e76125403081f5252e186405b857b002a217c05c409b812a019c42787690c66181c2bc8a11141e0efc113409580ce024c046884f0ed2283c5098a111d8a2862046c0090119024e52e8a6f22d21b6c551408d80221702045c12d195203aa03cc5990e42009202ec00305ea0dcc6eb805d0895019e001803100f201c403383470103033c001405d8006128c02f87b508761682021c62500ba1c8402184ff0102398c8cd4081810218d42de83a480f3019c2e0407180060134018406f80062f3c8f88393106a1c9466480790b921cd42df404d80060dcc17a8313009900ae001837305ea164c0154067800600bc01840638ed2292202bcc010005012e001837305ea016c1f8816d24e5010e02f87211cc613fc7f240418a0e3f9201cc0031d5e2d84030402f805e000a015cdd7179e112c33b8744804b479c0014023a0c2000a009c0030c66225c0dd837f0c1607a4384400d80061664422860713ba496c1cb40078612000e003801301261a7c001801302360374003819d02be024c006802502d2062c16480b1015a00fc57689851d7611243ca86970812068405d864b05fa1c7c01191b1028e067c8d583b5007618643c484950d290096009800702be024c06e800d0e860494100823080473ac426e8ddf032a1864023401d8cce059a009c0071bda004c0018685146d004e00980030246007400bc76b01bd004e0208013004a00e400b80071bda00343a18c3315da22d43d08043004619740154043800e37ba011c023079e0994209881306ca05742d584828083010400688410072005c0038ded0e3e12f43af81fb003a1dac6338a0c808300e400b83cf000e37b40068743000646d40c88a4c8073000c01c8013000e37b41a340398d0e0032012c0071bda009200bc007000629cc0a5801c802702c4006c003000e003400b80dd02ca024c0af819d023600f40098357024a0b840de881319d246bc04f886f1dde169c0fd814500a619440f380ad03d60102009c017000e024c34f80170126003400980ad0086014c01c80d10096005c006803d0126001c056804300a6000c08d87d301ba057c0ce806902ca21b445a8f2d0f2a1a5c40087ff03fa1c848cd84e31d76163425586b90a8d012e00b80dd000e057c01e800302360b1c06887d3033a024c0b28be31e5a0c8411f82e5050a1c5c2f1403985fa02b406e8007033a057c049800310da30cc4c286970ca218cc2cc80390a0e191a009c0170006046c01e800d0096034405f83030b4a001c0af809301ba1b540018aed18661e5434b86510e42004c69a808b0b2607f402381e700de4344372823480270374001811b000e057c0498aed0f4230cc16387d3033a059424182dd06421acc2c3893d047e0b9418b80130bfa3c92025c017000e057c04980dd0006027c576805300e21a5a01cc7210c66007c06980631d6207cc6e6402580060e1a00bc0071bda0092006c00d01ba001c0ce803f02ce0374003819d00ae21ba006c00d0022000c00b80f5003b001c84840178006286c50f8a19193a284a008c60504f9003624e8007802200740688003001a005c00381af03160234051804b015900760068105000d003600b81bb002200f4001811b000e06bc06e81690606062c00682db00720edc81280ad00d2005c008803d0006046c3e9800701ba024434b923d0289005e0088167002e02b404d801102ce037400b80ad0cce064c07f8006802f00440b3801101ba024c04f80530942001c0d7801101ba186c02b8e91018d001e00180110236024c0b280dd000e1c7c00b81150712007406886b3013a02b44c18145009604941708b630009012e00886b300cd01060a68aee803b004400b8007003a0102002c76f0cba16043a18faf0f421e8c198833f105619fc47388e30c5e46c4239817b000a22fa00ec8410e3e03740588607097a02b48fc875f0cba1674659854a802f004404e80ad02d200740688041000e000c08a811b0126005c35d86b90146049417085f50095005e008801d01a20274056857f000e000c00b81150712051408d809302ca037466686710cde22d46a3828b06420edc47080c1024a0b8404a8b231d8616ac21b80e501520cec0c3813681831c7c421820703aa26e4474827f1ae21d0204ec0b1000d012e0b2804b01b90256666866f01f900760208095000d005e0038041022a025c812801703fa02ec1c281530185005e04b90250f6e398c0ca81b90319) (ReplayFast.packedGroup 6 0x1c34001410d8e9e000a085c29d0005041e37d8002820b2bec00141018202000a081c369000503fe18d800281fb332400140f9929e000a07bc503000503d6955800281e7135400140f1a3b2000a077d243000503ae7e6800281d337f400140e59a6e000a003c00707b10386873800281bf3a3c00140db9d5e000a06cd2150005035e1f3800281ab3dfc00140cf9b5e000a065ccbb000503161b980028183036c00140bd81aa000a052c2f50005028e194800281430bdc001409b800e0312047c3e50005022e1ee8002811307dc001408783ea000a041c375000501961bf800280ab00c40178055017e020c04380650ac20892043c05501be00c40a092070225020e02a80df006202fc0418087022603ac049812d044a17ec08f8998810f1da4049808a810700bc0188082810b000c2cc80f105ee1c8400c8f01014a1554367878907410196001871f1afe03644bc83e70599018e00180650c321fd2012c0030626009202ac02f0062021c3108579010a01c4049808900aa018a042c0030e3e02844d48c5507ce018406a82f9027e02143f1912c810b000c38f8c5507ce0284051912c80c700c456780951812093c54640558112023c04385790daa00c40178071159e024c1c485611ed202542c0865d0136018c3498faf17c61cc43ca80a7017a1da40d58aad010a071419f88e111e20304223822b00aa311a060c1a9030605f447140bd805e0e2450d80ef1439029e001807105ee1c8418d821d0146315469d8dfd24ba018409d836c8147000c3d587211e020c6c985406380c6283204dcf69082604ac8d9409594261da453f408f805e01c40188acf10a20224017808700e6023c0188071159e024c8d08769049e284a039c71f014201cc023c195008d023e00185790c4218cc2cc85c70c0620b48894087805e00c40388acf0b820224049808f14261da40438a7e811f0224017803100e22b3c74c8a190ed2021c5514089805e00c403892288107000c07882f701061eac3908065003234ec052861901961b6492e4083800603c403882f700e620cc39187250a5605242a181e1225a37cc95b83e70bbe0afc35e4073800631546bf83e700c2050c06a82f9225901c6001831318aa086a035c00306ea0bdc7df88451e8203dc0358072808f000c17b801900ca011a033c0951429011e30c8089008e13fc1bd40658006006413192010e5e0f9c3d782728063000c0178031000601c40324031907e00c2032c02f021a00c4001837f07ba109422d811703a9012e001859907ba0bdc05e40439b36033c557402f8006020c017806700862b3c189809300ca028c02580bf0d0e030c807857f109a1dac50883bf17f619746a380ab1439020e021806714a60dbc507402f80ce010c04980a30096033c0c08067008600bc567406586e2299a025c39114e5010e00180310126028c02180df02461dac02586870309012e05180430246037c3b580930096015c0c2404b825a03ac2fd808e8087000c05c82f500ce0d6c02180ed0096017e2b484bb093e14ba025c00305ea019c1ad804301da020c4218cf30126028c343804b0d5a0f343b5807714263ea450e404b800602e41898aa715220c4461784bb20f1010e05180c1019e213400180a30626030406780b90096024c02b8573093e017c033835b014e468411490bd00861ed439f8ccf01ae019403483b705fe040408b8f0b0135019603287d30a1e25cc5098a790d6608fc7238cfb0ade040c31b86512539035e27c92d48183012c049805701462abc5418a911b363a2205cc00305ea112c02d92148097000c04980a300ce0d6c086804b089602e411d80c1109a033e6cd902c81832abc5418aa71b3632a205cc00306260bd407d8329093e0edc5e2873e8147028c05c8acf00cd02e60018031014702e4033835b0182000c7bf871f0af218840518222818302e4033804d01e2000c17a835b1efa028405f871f108631541a28bff0446121c10b833701e6063c1db832705b204845e28ad88173019c0388acf00e2019c1ad80b90182020406180bf0006019c063835b03be21343b48f7f1afe31545088a0f00c203540db8135247e34ec3ca8d00818f286c1b78a6e8187403c2fb83710901030600182f501f62114158830101ee182c86283291a0e10cc0c792c70bd617a406a817509a205ac19740b980e2019c05c80bf82820dbc06f40b980ce01c4017900f01261ab404a836f0ed229ba04aca11143210f4509406f8006164c06c8e5903ee0864001826b07e201ba03fc003242a016c01c406780fe038400180670e3e01fc058812d012a30240748841097a1d7c0fd8af302e102de38f80b6811b1e5404640b78006210c678409b89fa1e3a013c65d004d01fe03380b100fe0d1c001809b00ce1c7c03f8841097a3dd4624854f0ab6166c955924b1efe183c366810b09bd026e03380b100fe0d1c03380b10e3e026c42084bd1eea1d7c8d880b704a2152c3ca8bf110a2066c680845e816f1a1c03340ab80061c7c42180ab0c3208540fa8bdf1ad60bea055c8870005026e001807f00ce026c0188687068d02a6001837303ba30aa04fc0031c4a2e4c39d407f813e025404d806700fe15843ca885109023404053407f80ce01fc050c0030e3e35fa03fc003013e18840338561012a028404d85790e3e31547128ea1135201840fa80a900fe))) (q (q (ReplayFast.packedGroup 6 0x17c03187a10f46049410287d300a60114437882b07921c5416e8751124a12b200ec7210942184c39c8c391cc63f9c718400d80be00040018009001a1a5c00bc09300250036001805f00160024008803d0fa610e402e80ad02d20c0c32e805701a21acc7d7886f0f461e8472380068013000c005803d002e0514004825f02490026001805f0016004401e8017028a1c4c00480ad001a03442bf87d302260e2c02940178016000c01e8011001a034400480ad02d20c0c00b80910171005e092807d040a005c0218114802f000c005805f00c604943e98053008a106c1a087510832039c2e8820a801b017c005800d0c661f4c43583030ca2200c2af8e12801b000402f8003001a0494319860701ca1a5c00f809101b605a4102801d06b6028c04480d88023002c02f8003007a1f4c21c816700221a9432b8d490f461e840b4830310de391c00380930159001e031858111c60554003856f071a08ba008c00300be018c00581670872024c0568667002e00440688349019a21bc4358f050f46069a00bc00100be000c34b80388023017c0018167012602b4333886b00be002c0018093015a00440928167007a1e8c3d081690606081400b401d800602140924017800600042cc803d00ca007400b81050d9e00c200ec00300be002c0318667024a014c022886f079200d419088d11c06026404d40158e4203fc39c849f01e60362008c00300be059c04980ad0cce004406880cd03820edc645810a8023000c000805f02ce02b433380790d2e21aa005c0010006046a000c05f000600440568023002a000400e80b30015008e02f80030016000400e815f00e6014c0eb8d008003017c0018011003a057c014800100b10076081800a8033000c02f867f0159004e7d780ac802302c4005c00300be002c00880ad0026006406880150006017c03187210ede1acc0af865d0b021ff462a80ff00c2053c0348faf07a2195428b862e8033000c02f800b002202b400a80190f5600740098579014d0076001805f0026057c00880ad001600a400ac0011f5d004e00c80a100261efc3e080d88027017c001800b002600046a48167112e136c69c888505aa00542ad92568033000c02f800b002202b432e81cd000600440058013046e013402240138f561c8462a81a501fe03d406c401180be000c0058e6b000235241bb81668017000c01e801101a2004c00c80ad0afe00740af8027028a000400580230006017c031871302be02b40508389024a21ac5a4866f0ce20bac4368779076e0f44120828b02ae488a011c0710025007600180190026007400080030072090c0b3401d8026022c017401980261284023802c8027017c00180530026057c1df801900ce00fc0b4809d0559006600180530026057c73580668027000c00880d1003202b42bf803d00260514026804e8033000c0b48053007a00ac09280450836081419c835b00dd004e0098721002206cc02f800301a202b42bf8167019a0c7a009c7ab0e420044015859300fa033c05a849b0a0e30e47f2401180be000c01e85990026008c00c814500021c4c00880ad10d6020400e40238006004c0af805300ce000c009815f00a601e410740138006008c009804b0081004e001802300260106000803902fe059a01cc00300be215c05640138006017c0318053004602b40b4803d0ffa1dbc39087ab00f20494022820508360ce41ad8dd91ec6004c0b388570caa143c01c807f00b602f407a80df008101fe032807e810b014c02291948107017c031866f0ce20b72013c003004e00a2040c00300be18cc2cc8027028a000400581d880d7057c6c6805280cf000c02f80011a01018e001816480bf000c06e40558cba0234435402d8b2600b2023c0c101fa36b201bc199006d00ce05b8619042a03a200fc721014200cc00f808f04b644ec75840438c32087407440318e4213fc3da824b13aa0e8427a81488043035c05080cb075a050c92c40198f561c847808019004e021406986cf074214a406b401b8e4201e45a0859d0d56006c898802113a900be00c804b00c6412403e402d812a1722013c047011e028400c81c3008d009639388410b22044408c4017884e0984086400380aa000c0918017000600c405f884e800700c402a80250126165c0168003005e0284041871f1086010c08b8105004e14c439b852f021e017c6918336808700b4017871f1a620472016c043005a010c0018031010248a2021c055008500b601680250062019c0618ad5018d019e0128055068d00b60128055247500960018055006200bc050860b004a210438f8e4117e23dd413c84bd015e032434191b11b9a477c24f8163189206dc0b59106804b0154021802f0062000c03592288007024c0128067012600b400187950345019e049802f00060284233802580ce009204ac6770cea0384044806080cf000c018805501261a1c0338095079a1dac1348a73087a2a0a04ac0030d0e1ab2013c43101d5009601880550b2d000e001823b00aa010c42640038006024c0188acf00aa095407181ac8007024c0128027005e028404180031912028a012c0310b320094567884f0b32009402a80310126121404a82c11ed1000e07d8002823f10ec001411d8436000a05ac0b5000504661658002822f3df400141158fea000a089c83f0005042608480028223) (ReplayFast.packedGroup 5 0x17c031800f001a004c0af807b0022351c1e983d110d6024c056866f051623640928d0100a6028423380d10afe2c8c333903110062cb428d853d0ef5004e02f800f0016001400080071a8e0edc38f80f900ca027c05180d5037e1cdc30c81011faa1a52008c05f001a000c00b8005000e000438f8011108602941598619010e08540f2825d234d0046006805f000600440098107000d0046006805f0006014c0088007014a02a2008cd0102bd003e002800302890036002805f0002000c34b40058006017c0038063001600341c481690e4e003c0af82c90022034400a86b300360494100829502b60b0c04980ad0032197479691b111c60cfc002817b11ce0bb4099401b8006017c00a8093015a34240038093002a003415980110b46001c0068cff1086389403b849f092a10c406b8048802b001c007800d014200cc00a87b51cc6035c01081431bea48040778b990c321e141d04015800e003405d814701421c9c71280ff0e76127c24a8061010e008430c80368023001c001805f001e00340508467249600940748263015a0854109903724450036005805f0006014c0b4800d024a003c6ad815e801f003c049800300be02b47d787950029003e0078007012203fc07c80d8801f017c0018167001e35243ca8003000e017c39380b1015a0a6402a400f8006059c003800300be1c9c05883cb0e9a02b2006c00300a6000c02f8007014a1c9c05880ab015a19745c2815f018a035400687ed01d9003600388430eb2043c25d84b7007603da004c743000f000c005803d001204940b48205000e0a54181815f0fa632fc62340098006002c003815f007a1f4c03a80010006017c031800b001a02b400486d5007a1f4c003815f0f2a1a5c3d1816906060b2400780d10afe004400d865d0d6601a440483d30c5e14f41ac401b8006025c0fe82bb00410046001805f00c6002c0af82c900a607341df840d0ce2020c4768359088a01b40d4400f8002017c00186970f2a01e400d806a801b002c0018009007a1f4c003815f02d225b4001800100be128430987950d2e047c61c80f10b4100260058003007a024c181805f0006059c00380ad03a2215c000800b0006018c02f803d000e057c16380ad02ce1f4c3ca86970f42006c0688349019a0144190891f218e3f4a003c003001600f4006812504ea000c02f800b001a04940048011007a1f4c21c801d015a19740b48303001e03443598faf193621bc3d187a10e2e001a007c00300be0024008801d015a3ebc02f800b000600442e6803d060605a4004801d015a19742c0800d003e022c390806502120414080859d09fa003a00fc0030016)) (q (ReplayFast.packedGroup 1 0x34009815f00f600441008d4707a221ac04980ad0106251c33381670ca2058c14a80070eda0b2440384470c42157c46b4007800e000400280030016) (ReplayFast.packedGroup 0 0x1800d00be005c007800100be002400180050016)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z527 76)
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
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2872,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z4008,Z903,Z903⟩,Z1530,(R u100 Z2251 100)⟩,⟨⟨(R u71 Z312 71),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1681 65),Z2362⟩,⟨⟨(R u76 Z554 76),Z3519,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u121 Z1258 121),Z1889,Z2475⟩,⟨⟨(R u7 Z694 7),Z3924,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,(R u57 Z2070 57),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2910 u116 116),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,(R Z4045 u84 84),Z950,Z950⟩,(R u63 Z1552 63),(R u100 (R u76 Z2267 76) 100)⟩,⟨⟨(R u1 Z379 1),(R Z3315 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1132 u151 151),Z4138,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u114 (R u100 Z1733 100) 114),Z2382⟩,⟨⟨(R u76 Z576 76),Z3641,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1301,(R u6 Z1924 6),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,Z1460,(R u121 Z2109 121),Z2767⟩⟩,⟨⟨⟨Z141,(R u121 Z3039 121),Z141,Z141⟩,⟨Z1004,Z4066,Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),Z2313⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,Z1172,Z1784,Z2412⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1967 7),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3968,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2161,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3101 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4086,Z1045,Z1045⟩,Z1638,Z2337⟩,⟨⟨Z486,Z3441,Z486,Z486⟩,(R u57 Z1220 57),(R (R u100 Z1851 100) u116 116),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z651 6),(R Z3906 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,Z2019,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z835 65),Z3988,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1510,Z2202,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2884 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4012,Z913,Z913⟩,Z1534,Z2255⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3303,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1687,Z2367⟩,⟨⟨(R u76 Z558 76),Z3545,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1269,(R Z1900 u69 69),Z2484⟩,⟨⟨(R u7 Z701 7),Z3930,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R u57 Z2078 57),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z956,Z4050,Z956,Z956⟩,Z1563,Z2280⟩,⟨⟨(R Z391 u137 137),Z3320,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2387⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,(R Z1317 u122 122),(R u70 Z1940 70),(R u121 Z2528 121)⟩,⟨⟨(R Z761 u12 12),Z3952,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1468,Z2128,(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3052,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4071,Z1013,Z1013⟩,(R (R Z1613 u64 64) u160 160),(R Z2325 u125 125)⟩,⟨⟨(R u76 Z448 76),Z3385,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1181,(R u100 Z1826 100),Z2421⟩,⟨⟨Z625,Z3811,Z625,Z625⟩,Z1356,(R u71 Z1988 71),Z2610⟩,⟨⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R Z2168 u122 122),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3178,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1054 u69 69),Z4092,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨(R Z495 u12 12),Z3447,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u57 Z1229 57),Z1863,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3910,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1386,Z2039,Z2656⟩,⟨⟨Z847,Z3994,Z847,Z847⟩,Z1514,Z2218,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2889,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z4035 u84 84),Z935,Z935⟩,Z1540,(R u76 Z2259 76)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3307,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1720 100),Z2372⟩,⟨⟨(R u76 Z565 76),Z3553,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1281,(R u6 Z1909 6),Z2488⟩,⟨⟨(R u71 Z721 71),Z3934,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2093 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4055,Z964,Z964⟩,Z1572,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z403 65),Z3327,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1153 71),Z4155,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1770 u36 36),Z2393⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R u114 Z2573 114)⟩,⟨⟨(R u76 Z772 76),Z3958,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1478 u125 125),(R (R Z2141 u58 58) u170 170),Z2783⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4075,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,Z2329⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,Z1191,(R u100 Z1832 100),(R Z2433 u127 127)⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1370,(R u71 Z1997 71),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z814 u145 145),Z3976,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1496,Z2179,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨(R u76 Z504 76),Z3472,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u57 Z1235 57),(R Z1874 u5 5),Z2466⟩,⟨⟨(R u70 Z674 70),Z3914,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1400 u12 12),Z2045,Z2706⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,Z1519,Z2222,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2906 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u84 84),(R Z4040 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1545,(R u100 Z2263 100)⟩,⟨⟨(R u1 Z370 1),(R Z3311 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1725 114),Z2378⟩,⟨⟨(R u76 Z569 76),Z3613,(R u76 Z569 76),(R u76 Z569 76)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,(R u121 Z2102 121),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z974 u148 148),Z4060,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1587,Z2304⟩,⟨⟨(R u65 Z411 65),Z3372,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,(R u100 Z1777 100),(R u63 Z2399 63)⟩,⟨⟨Z607,Z3694,Z607,Z607⟩,(R (R Z1344 u59 59) u155 155),Z1952,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z781,Z3962,Z781,Z781⟩,Z1482,Z2148,Z2787⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3088,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,Z1634,Z2333⟩,⟨⟨(R u76 Z463 76),Z3422,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1210 u84 84),(R u100 Z1847 100),Z2446⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1374,(R u71 Z2003 71),(R Z2641 u116 116)⟩,⟨⟨(R u65 Z828 65),Z3984,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,(R (R Z2195 u59 59) u171 171),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3204,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4113,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨Z512,Z3495,Z512,Z512⟩,(R u121 Z1251 121),Z1881,Z2470⟩,⟨⟨Z682,Z3920,Z682,Z682⟩,(R u76 Z1407 76),(R u100 Z2054 100),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z892 u84 84),Z4004,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1525,Z2229,(R Z2857 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2880 u64 64) u184 184),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,Z4009,Z905,Z905⟩,Z1531,Z2252⟩,⟨⟨(R u71 Z313 71),(R Z3210 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1682 65),Z2363⟩,⟨⟨(R u76 Z555 76),Z3521,(R u76 Z555 76),(R u76 Z555 76)⟩,(R u121 Z1260 121),Z1890,Z2476⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u76 Z1417 76),(R u57 Z2072 57),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2911 u116 116),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,(R Z4046 u84 84),Z952,Z952⟩,(R u63 Z1553 63),(R u76 Z2268 76)⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z4141,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u114 Z1736 114),Z2383⟩,⟨⟨(R u76 Z577 76),Z3642,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1306,(R u6 Z1925 6),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z749,Z3949,Z749,Z749⟩,Z1462,Z2112,Z2768⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R u121 Z3040 121),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1006,Z4067,Z1006,Z1006⟩,(R (R Z1610 u64 64) u160 160),Z2315⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,Z1174,Z1786,Z2413⟩,⟨⟨Z616,Z3765,Z616,Z616⟩,Z1351,(R u7 Z1971 7),Z2594⟩,⟨⟨(R u1 Z798 1),Z3969,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R Z2164 u122 122),Z2793⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3102 u116 116) u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4087,Z1048,Z1048⟩,Z1639,Z2339⟩,⟨⟨Z487,Z3443,Z487,Z487⟩,(R u57 Z1223 57),Z1852,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z653 6),Z3907,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,Z2025,Z2646⟩,⟨⟨(R u65 Z837 65),Z3989,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1511,Z2213,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2885 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,(R Z4032 u84 84),Z916,Z916⟩,Z1535,(R u76 Z2256 76)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3304,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4124,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2368⟩,⟨⟨(R u76 Z561 76),Z3546,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1270,(R Z1901 u69 69),Z2485⟩,⟨⟨(R u71 Z714 71),Z3931,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,(R u57 Z2080 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z4052,Z958,Z958⟩,Z1565,Z2281⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,(R u63 Z2388 63)⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,(R Z1318 u122 122),(R u70 Z1941 70),(R u121 Z2529 121)⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1471,Z2130,(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3072,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1616,(R Z2326 u125 125)⟩,⟨⟨(R u76 Z450 76),Z3386,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1184,(R u100 Z1827 100),(R Z2429 u127 127)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1360,(R u71 Z1991 71),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u1 Z808 1),Z3973,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R Z2169 u122 122),Z2803⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨(R Z496 u12 12),Z3469,(R Z496 u12 12),(R Z496 u12 12)⟩,(R u57 Z1231 57),Z1864,Z2462⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,Z2040,Z2665⟩,⟨⟨Z856,Z3995,Z856,Z856⟩,Z1516,Z2219,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R Z4037 u84 84),Z937,Z937⟩,(R u63 Z1541 63),(R u100 Z2260 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3308,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,(R u100 Z1721 100),Z2374⟩,⟨⟨(R u76 Z566 76),Z3583,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1283,(R u6 Z1912 6),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3935,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2096 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4057,Z966,Z966⟩,(R Z1584 u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4156,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1773 100),(R u63 Z2394 63)⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u70 Z1949 70),(R u114 Z2574 114)⟩,⟨⟨Z775,Z3959,Z775,Z775⟩,(R Z1479 u125 125),(R (R Z2142 u58 58) u170 170),(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4077,Z1032,Z1032⟩,Z1626,Z2330⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,Z1193,(R u100 Z1834 100),(R Z2434 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1371,(R u71 Z1999 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u65 Z821 65),(R Z3981 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R (R Z2191 u59 59) u171 171),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3198,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4098,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2351⟩,⟨⟨(R u76 Z506 76),Z3473,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1237,(R Z1875 u5 5),Z2467⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u100 Z2048 100),Z2707⟩,⟨⟨(R u114 Z878 114),Z3999,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1520,Z2223,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2907 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u84 84),(R Z4042 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,(R u63 Z1547 63),(R u100 (R u76 Z2264 76) 100)⟩,⟨⟨(R u1 Z373 1),(R Z3312 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4135,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u114 Z1727 114),Z2379⟩,⟨⟨(R u76 Z570 76),Z3632,(R u76 Z570 76),(R u76 Z570 76)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z730 71),(R Z3945 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R u121 Z2104 121),Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u148 148),Z4061,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1598,Z2307⟩,⟨⟨(R u65 Z412 65),Z3373,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1164,Z4162,Z1164,Z1164⟩,(R u100 Z1778 100),(R u63 Z2401 63)⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,(R (R Z1345 u59 59) u155 155),Z1958,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R u76 Z784 76),Z3963,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1483,Z2150,Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3097,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4082,Z1039,Z1039⟩,Z1635,Z2334⟩,⟨⟨Z466,Z3424,Z466,Z466⟩,(R Z1212 u84 84),(R (R u100 Z1848 100) u116 116),Z2448⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u71 Z2004 71),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z830 65),Z3985,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R (R Z2196 u59 59) u171 171),Z2818⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3205 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1675 65),Z2359⟩,⟨⟨Z516,Z3498,Z516,Z516⟩,(R u121 Z1252 121),Z1883,Z2471⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,Z1408,Z2061,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z898,Z4005,Z898,Z898⟩,Z1526,Z2235,(R Z2858 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2881 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z4010,Z907,Z907⟩,Z1532,(R u76 Z2253 76)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3301,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4120,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1684 65),Z2365⟩,⟨⟨(R u76 Z556 76),Z3522,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u121 Z1261 121),Z1892,Z2482⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u76 Z1420 76),(R u57 Z2074 57),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z4048,Z953,Z953⟩,Z1561,(R u100 (R u76 Z2269 76) 100)⟩,⟨⟨(R u1 Z385 1),Z3318,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4142,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,(R u63 Z2385 63)⟩,⟨⟨(R u76 Z578 76),Z3644,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1307,(R u70 Z1935 70),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z755,Z3950,Z755,Z755⟩,Z1465,Z2117,(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3041 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1008,Z4068,Z1008,Z1008⟩,(R (R Z1611 u64 64) u160 160),Z2320⟩,⟨⟨(R Z442 u12 12),Z3382,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1176,Z1789,Z2415⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,Z1354,(R u7 Z1976 7),Z2597⟩,⟨⟨(R u1 Z802 1),Z3970,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R Z2166 u122 122),Z2794⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3104 u116 116) u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2340⟩,⟨⟨Z490,Z3445,Z490,Z490⟩,(R u57 Z1225 57),Z1855,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R Z2033 u36 36),Z2652⟩,⟨⟨Z840,Z3990,Z840,Z840⟩,Z1512,Z2214,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2887,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z4033 u84 84),Z919,Z919⟩,(R u63 Z1538 63),(R u100 Z2257 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3305,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2369⟩,⟨⟨(R u76 Z563 76),Z3550,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1272,(R Z1904 u69 69),Z2486⟩,⟨⟨(R u71 Z717 71),Z3932,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,(R u57 Z2081 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,Z4053,Z960,Z960⟩,Z1566,Z2283⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4153,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u36 36),(R u63 Z2390 63)⟩,⟨⟨Z592,Z3665,Z592,Z592⟩,(R Z1319 u122 122),(R u70 Z1944 70),(R u121 Z2531 121)⟩,⟨⟨Z769,Z3954,Z769,Z769⟩,(R Z1476 u125 125),(R (R Z2138 u58 58) u170 170),Z2781⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1617,(R Z2327 u125 125)⟩,⟨⟨(R u76 Z451 76),Z3412,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1186,(R u100 Z1829 100),(R Z2431 u127 127)⟩,⟨⟨(R Z628 u69 69),Z3817,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u71 Z1993 71),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z809 1),Z3974,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1493,Z2170,Z2806⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨(R u76 Z501 76),Z3470,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u57 Z1232 57),Z1866,Z2463⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u100 Z2042 100),(R (R Z2671 u36 36) u50 50)⟩,⟨⟨(R Z868 u50 50),Z3996,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1517,Z2220,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2900,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,(R Z4038 u84 84),Z939,Z939⟩,(R u63 Z1543 63),Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3309,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,(R u114 (R u100 Z1722 100) 114),Z2376⟩,⟨⟨(R u76 Z567 76),Z3585,(R u76 Z567 76),(R u76 Z567 76)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1914 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3936,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2098 121),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4058,Z969,Z969⟩,(R Z1585 u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u65 Z408 65),Z3352,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1774 100),(R u63 Z2396 63)⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1325,(R u70 Z1950 70),(R u114 Z2577 114)⟩,⟨⟨(R u76 Z777 76),Z3960,(R u76 Z777 76),(R u76 Z777 76)⟩,(R Z1480 u125 125),(R (R Z2143 u58 58) u170 170),(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4079,Z1034,Z1034⟩,Z1628,Z2331⟩,⟨⟨(R u76 Z459 76),Z3418,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1198,(R u100 Z1836 100),Z2435⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1372,(R u71 Z2000 71),Z2632⟩,⟨⟨(R u65 Z824 65),(R Z3982 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R (R Z2193 u59 59) u171 171),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3199,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),Z2356⟩,⟨⟨(R u76 Z507 76),Z3488,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u121 Z1246 121),Z1879,Z2468⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1404 76),(R u100 Z2049 100),Z2719⟩,⟨⟨(R u114 Z880 114),Z4000,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1522,Z2224,Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2908 u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z948 u84 84),(R Z4043 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,(R u63 Z1549 63),(R u76 Z2265 76)⟩,⟨⟨(R u1 Z376 1),(R Z3313 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1730 100),Z2380⟩,⟨⟨(R u76 Z574 76),Z3633,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1921 6),(R Z2511 u50 50)⟩,⟨⟨(R u71 Z732 71),(R Z3946 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R u121 Z2106 121),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3028 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u148 148),Z4063,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1599,Z2309⟩,⟨⟨Z417,Z3375,Z417,Z417⟩,⟨Z1168,Z4163,Z1168,Z1168⟩,(R u100 Z1780 100),Z2409⟩,⟨⟨Z610,Z3726,Z610,Z610⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z789,Z3964,Z789,Z789⟩,Z1484,Z2154,(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3099 u116 116) u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,Z1636,Z2335⟩,⟨⟨Z472,Z3425,Z472,Z472⟩,(R Z1215 u84 84),(R (R u100 Z1849 100) u116 116),Z2450⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1376,Z2005,(R Z2643 u116 116)⟩,⟨⟨(R u65 Z832 65),Z3986,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1508,Z2198,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3206 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1079 u150 150),Z4115,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1676 65),Z2360⟩,⟨⟨Z519,Z3505,Z519,Z519⟩,(R u121 Z1255 121),Z1884,Z2472⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1411 76),Z2064,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z900,Z4006,Z900,Z900⟩,Z1528,(R (R Z2249 u12 12) u36 36),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2883 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z4011,Z909,Z909⟩,Z1533,(R u100 Z2254 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3302,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1685 65),Z2366⟩,⟨⟨(R u76 Z557 76),Z3524,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1263,Z1895,Z2483⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u84 84),(R u57 Z2076 57),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z955,Z4049,Z955,Z955⟩,Z1562,Z2276⟩,⟨⟨(R u1 Z386 1),Z3319,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1757,Z2386⟩,⟨⟨(R u76 Z579 76),Z3651,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1312,(R u70 Z1938 70),(R u121 Z2525 121)⟩,⟨⟨(R Z760 u12 12),Z3951,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1466,Z2124,(R Z2778 u50 50)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3050 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1009,Z4069,Z1009,Z1009⟩,(R (R Z1612 u64 64) u160 160),(R Z2323 u125 125)⟩,⟨⟨(R Z443 u12 12),Z3384,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1178,Z1798,Z2419⟩,⟨⟨Z622,Z3794,Z622,Z622⟩,Z1355,(R Z1979 u167 167),Z2598⟩,⟨⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R Z2167 u122 122),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,(R u57 Z1226 57),Z1860,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3909,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R Z2034 u36 36),Z2654⟩,⟨⟨Z845,Z3993,Z845,Z845⟩,Z1513,Z2217,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R Z4034 u84 84),Z921,Z921⟩,Z1539,(R u100 (R u76 Z2258 76) 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3306,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4127,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1716 u36 36) u50 50),Z2371⟩,⟨⟨(R u76 Z564 76),Z3551,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1275,Z1905,Z2487⟩,⟨⟨(R u71 Z720 71),Z3933,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2083 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2937 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z4054,Z962,Z962⟩,Z1571,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z402 65),Z3325,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1152 71),Z4154,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1769 u36 36),(R u63 Z2392 63)⟩,⟨⟨Z596,Z3666,Z596,Z596⟩,(R Z1320 u122 122),(R u70 Z1946 70),(R u121 Z2532 121)⟩,⟨⟨(R u76 Z771 76),Z3957,(R u76 Z771 76),(R u76 Z771 76)⟩,(R Z1477 u125 125),(R (R Z2140 u58 58) u170 170),Z2782⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4074,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,(R Z2328 u125 125)⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,Z1187,(R u100 Z1830 100),(R Z2432 u127 127)⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,Z1369,(R u71 Z1994 71),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2177,Z2807⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4096,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨(R u76 Z503 76),Z3471,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u57 Z1234 57),Z1869,Z2464⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R u100 Z2043 100),Z2700⟩,⟨⟨(R Z870 u50 50),Z3997,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1518,Z2221,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2901,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R Z4039 u84 84),Z942,Z942⟩,(R u63 Z1544 63),(R u76 Z2262 76)⟩,⟨⟨Z368,Z3310,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4132,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,Z2377⟩,⟨⟨(R u76 Z568 76),Z3602,(R u76 Z568 76),(R u76 Z568 76)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1915 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2100 121),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z972 u148 148),Z4059,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1586 u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z409 65),Z3353,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R u100 Z1775 100),(R u63 Z2398 63)⟩,⟨⟨(R Z604 u5 5),Z3691,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1336,(R u70 Z1951 70),(R u114 Z2586 114)⟩,⟨⟨(R u76 Z778 76),Z3961,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1481,Z2147,(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3084,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4080,Z1035,Z1035⟩,Z1629,Z2332⟩,⟨⟨(R u76 Z460 76),Z3420,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1204,(R (R u100 Z1846 100) u116 116),Z2436⟩,⟨⟨(R u6 Z642 6),Z3897,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1373,(R u71 Z2002 71),Z2639⟩,⟨⟨(R u65 Z826 65),Z3983,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R (R Z2194 u59 59) u171 171),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3200,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4100,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨(R u76 Z510 76),Z3491,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u121 Z1249 121),Z1880,Z2469⟩,⟨⟨(R u70 Z679 70),Z3919,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1405,Z2051,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u114 Z889 114),Z4003,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1523,Z2226,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2909,Z35,Z35⟩,⟨(R Z949 u84 84),(R Z4044 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,(R u63 Z1550 63),(R u100 Z2266 100)⟩,⟨⟨(R u1 Z377 1),(R Z3314 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u114 (R u100 Z1731 100) 114),Z2381⟩,⟨⟨(R u76 Z575 76),Z3635,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1297,(R u6 Z1923 6),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,Z1459,(R u121 Z2107 121),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3029 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u148 148),Z4064,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1601,Z2311⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,⟨Z1170,Z4165,Z1170,Z1170⟩,Z1783,Z2410⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z792,Z3967,Z792,Z792⟩,Z1485,Z2158,(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3100 u116 116) u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,Z1637,Z2336⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,Z1216,(R (R u100 Z1850 100) u116 116),Z2453⟩,⟨⟨(R u6 Z650 6),(R Z3905 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,Z2011,(R Z2644 u116 116)⟩,⟨⟨(R u65 Z834 65),Z3987,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1509,Z2201,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3207 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨Z526,Z3517,Z526,Z526⟩,(R u121 Z1257 121),Z1886,Z2473⟩,⟨⟨(R u7 Z691 7),Z3923,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u76 Z1413 76),(R u57 Z2067 57),Z2727⟩,⟨⟨Z902,Z4007,Z902,Z902⟩,Z1529,Z2250,Z2871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473924 ok2473924)
