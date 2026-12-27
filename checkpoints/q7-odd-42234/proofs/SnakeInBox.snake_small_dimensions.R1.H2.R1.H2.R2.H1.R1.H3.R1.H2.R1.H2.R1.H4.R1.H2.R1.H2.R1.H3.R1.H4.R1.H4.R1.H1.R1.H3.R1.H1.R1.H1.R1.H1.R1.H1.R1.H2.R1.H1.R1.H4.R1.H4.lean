import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (lf 129204227498147) (lf 15906480325) (lf 9076843046387410583718)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 99517749035156) (lf 121510330671253) (lf 15906726117)) (node (node (lf 50031738707987) (lf 2031751) (lf 50031738707987) (lf 50031738707987)) (lf 139650796044446) (lf 105180088500219139439820828) (lf 1153051262549885104)) (node (node (lf 2885984291) (lf 15436513382) (lf 2885984291) (lf 2885984291)) (lf 44535120453701) (lf 123709890961569) (lf 17249050873))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 16040730831) (lf 16712016101)) (node (node (lf 3422740499) (lf 12482723845) (lf 3422740499) (lf 3422740499)) (lf 105016045559979) (lf 123709622493337) (lf 9298226494919463764140)) (node (node (lf 1946378261) (lf 14228267092) (lf 1946378261) (lf 1946378261)) (lf 13624729795) (lf 139103053717661) (lf 141303956300009)) (node (node (lf 1315075282931302404) (lf 119860189937736) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 119310502109321) (lf 6913024035) (lf 3514795))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 15101206735) (lf 59930565173291)) (node (node (lf 99516339626131) (lf 2031621) (lf 99516339626131) (lf 99516339626131)) (lf 8389107771) (lf 12765570287955625001034) (lf 16040911023)) (node (node (lf 14832345237) (lf 17046839422) (lf 14832345237) (lf 14832345237)) (lf 117111478853827) (lf 6376087631) (lf 141304224653533)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 12175328513094859710530) (lf 13134550210374361710628) (lf 3326223))) (node (node (node (lf 1417373) (lf 3473779) (lf 1417373) (lf 1417373)) (lf 797232803100295312) (lf 14295916739) (lf 1071986469458690250)) (node (node (lf 86871620378758) (lf 12483354682) (lf 86871620378758) (lf 86871620378758)) (lf 1135011022027194524) (lf 999919527894007962) (lf 16040927441)) (node (node (lf 14966579351) (lf 13423149128) (lf 14966579351) (lf 14966579351)) (lf 4899528771) (lf 1144037465621381278) (lf 141304358953151)) (node (node (lf 128104447385737) (lf 138553766936676) (lf 128104447385737) (lf 128104447385737)) (lf 6241755211) (lf 61029942616135) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 5436465227) (lf 57731273498697)) (node (node (lf 139273) (lf 3539327) (lf 139273) (lf 139273)) (lf 319511) (lf 972894631594852500) (lf 139104127639781)) (node (node (lf 120407194837147) (lf 17046757502) (lf 120407194837147) (lf 120407194837147)) (lf 499745) (lf 123709890977949) (lf 203416228479026)) (node (node (lf 6644129827) (lf 17047126142) (lf 6644129827) (lf 6644129827)) (lf 12101532526851584983048) (lf 8302034753247350751392) (lf 1157564759124410592))) (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (lf 11879686309) (lf 14966972615) (lf 136904835899561)) (node (node (lf 12013707411) (lf 14227767301) (lf 12013707411) (lf 12013707411)) (lf 103916399583387) (lf 136904298930377) (lf 61030076833839)) (node (node (lf 4093911069) (lf 15033573472) (lf 4093911069) (lf 4093911069)) (lf 15235375299) (lf 9298167940976811278492) (lf 1153058410315186392)) (node (node (lf 99517413499043) (lf 128656283091016) (lf 99517413499043) (lf 99517413499043)) (lf 8560262142083443769540) (lf 15369789635) (lf 3227913))) (node (node (node (lf 7379382255801213173892) (lf 3506535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 8265082710607389065360) (lf 13355938164705535475754)) (node (node (lf 117108525703317) (lf 17046683653) (lf 117108525703317) (lf 117108525703317)) (lf 8389107741) (lf 12765570287405265141786) (lf 131407411994831)) (node (node (lf 2214846491) (lf 13423018056) (lf 2214846491) (lf 2214846491)) (lf 125908377182403) (lf 8523604047) (lf 140754468831452)) (node (node (lf 127004935774371) (lf 16644784218) (lf 127004935774371) (lf 127004935774371)) (lf 129206375243971) (lf 130307497681093) (lf 3162395))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 417811) (lf 981901281160872082) (lf 1071985919098699946)) (node (node (lf 119307817394325) (lf 14228185172) (lf 119307817394325) (lf 119307817394325)) (lf 8523341883) (lf 68725987057755) (lf 15906709713)) (node (node (lf 6509830175) (lf 15302197348) (lf 6509830175) (lf 6509830175)) (lf 6912794691) (lf 1585320401457348640) (lf 140204310257855)) (node (node (lf 1044928033423917192) (lf 138553901154406) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7315529805) (lf 13208364209916567371814) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 5302214727) (lf 128108608659657)) (node (node (lf 1319057) (lf 1089553) (lf 1319057) (lf 1319057)) (lf 1531963) (lf 188022797254726) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 1376401) (lf 102815008776339) (lf 102815008776339)) (lf 5033730115) (lf 139103053766861) (lf 1859795)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (lf 128106595147973) (lf 9445746396616225063072) (lf 3219847))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 1712209) (lf 15638012073)) (node (node (lf 14161207443) (lf 15033171973) (lf 14161207443) (lf 14161207443)) (lf 102816351084699) (lf 1117015867454554312) (lf 69826438291503)) (node (node (lf 10805813403) (lf 15436226662) (lf 10805813403) (lf 10805813403)) (lf 55531042021443) (lf 6510338139) (lf 140754200363224)) (node (node (lf 125905692598437) (lf 119860995244116) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769480) (lf 15504007331) (lf 3260685))) (node (node (node (lf 630801) (lf 3457387) (lf 630801) (lf 630801)) (lf 16040452263) (lf 5704933443) (lf 131407546245323)) (node (node (lf 7822122132367603810436) (lf 1187975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100906021037) (lf 121510733439179) (lf 140203773452495)) (node (node (lf 10805829787) (lf 15302066276) (lf 10805829787) (lf 10805829787)) (lf 125908377247941) (lf 123710025195679) (lf 2089087)) (node (node (lf 1035920284480454790) (lf 126458870415456) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 129207314800843) (lf 128108474179749) (lf 3195173))) (node (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (lf 12148170915) (lf 1531270608053633044) (lf 59930565189677)) (node (node (lf 972865490711134356) (lf 15033491552) (lf 972865490711134356) (lf 972865490711134356)) (lf 8523341883) (lf 68725718605901) (lf 17248886961)) (node (node (lf 123705863954585) (lf 16912810108) (lf 123705863954585) (lf 123705863954585)) (lf 127007083520195) (lf 141302345490653) (lf 1153061708849987774)) (node (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 14027432139) (lf 128108608643239) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 7449862223) (lf 15638257833)) (node (node (lf 1543675923) (lf 1376261) (lf 1543675923) (lf 1543675923)) (lf 11584834534455804051482) (lf 188022797156374) (lf 16980484301)) (node (node (lf 837756402579759250) (lf 12483436602) (lf 837756402579759250) (lf 837756402579759250)) (lf 13356277955) (lf 123709890928797) (lf 17114800375)) (node (node (lf 12013887651) (lf 16644522042) (lf 12013887651) (lf 12013887651)) (lf 119311039013061) (lf 6778806339) (lf 3326211))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 3154468903) (lf 12396644407632502292496) (lf 61030211084387)) (node (node (lf 1220629) (lf 15435874309) (lf 1220629) (lf 1220629)) (lf 846779546229620890) (lf 1117015867454455960) (lf 16040943823)) (node (node (lf 10805813397) (lf 2031761) (lf 10805813397) (lf 10805813397)) (lf 55531042086981) (lf 8523620447) (lf 208915598639164)) (node (node (lf 8412490009117514285188) (lf 128657088397396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 58829174300739) (lf 1876069) (lf 3211535))) (node (node (node (lf 1679505) (lf 3482023) (lf 1679505) (lf 1679505)) (lf 97318524526761) (lf 679955) (lf 131407411962059)) (node (node (lf 188435) (lf 1376391) (lf 188435) (lf 188435)) (lf 851282596235411612) (lf 999920078253867210) (lf 17248936173)) (node (node (lf 10671579287) (lf 16912679036) (lf 10671579287) (lf 10671579287)) (lf 8412670172895966150788) (lf 140202699612319) (lf 210015244501054)) (node (node (lf 128104447402149) (lf 139653010145376) (lf 128104447402149) (lf 128104447402149)) (lf 1053962173398212802) (lf 1044961022799544484) (lf 3309867))) (node (node (node (lf 1695889) (lf 3506557) (lf 1695889) (lf 1695889)) (lf 837768498751226002) (lf 121510330785941) (lf 68726792429613)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 68725987057741) (lf 1153052362330144944)) (node (node (lf 1008894837821472912) (lf 14228553812) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1035937878814244998) (lf 123710025113761) (lf 17249067261)) (node (lf 10994736874783114616866) (lf 14027432133) (lf 131407143297191) (lf 3490121))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 15906611405) (lf 9076870068535266164902)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 846776247694688404) (lf 990910679573217476) (lf 16980484331)) (node (node (lf 10404224882845128286226) (lf 16912449543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139650795946142) (lf 123709890978005) (lf 811091)) (node (node (lf 2886000675) (lf 15704948842) (lf 2886000675) (lf 2886000675)) (lf 57729796874311) (lf 141302345474257) (lf 141304224751841))) (node (node (node (lf 73733) (lf 3391835) (lf 73733) (lf 73733)) (lf 11611234469) (lf 13893198023) (lf 15638241481)) (node (node (lf 3422773267) (lf 12483338298) (lf 3422773267) (lf 3422773267)) (lf 105016045559963) (lf 136903762026697) (lf 1957999)) (node (node (lf 4093878299) (lf 14630469649) (lf 4093878299) (lf 4093878299)) (lf 14161600707) (lf 9298167940976811344076) (lf 141303956299993)) (node (node (lf 95119098552483) (lf 123158724870216) (lf 95119098552483) (lf 95119098552483)) (lf 128106595131529) (lf 7181459523) (lf 3547567))) (node (node (node (lf 1188959098322862084) (lf 3408231) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702695) (lf 14027432137) (lf 59930564976683)) (node (node (lf 117108525670547) (lf 2031749) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860077) (lf 12765570287955625000986) (lf 17114718415)) (node (node (lf 14832607389) (lf 1376408) (lf 14832607389) (lf 14832607389)) (lf 125907571876035) (lf 8523604059) (lf 141304224653501)) (node (node (lf 6912532515) (lf 125358956118106) (lf 6912532515) (lf 6912532515)) (lf 120410416455883) (lf 13134568224772871192612) (lf 3178773))) (node (node (node (lf 1679517) (lf 3506547) (lf 1679517) (lf 1679517)) (lf 1466419) (lf 14295916691) (lf 1071986469458690218)) (node (node (lf 86871553228934) (lf 13422362631) (lf 86871553228934) (lf 86871553228934)) (lf 1564735) (lf 1810525) (lf 16040927409)) (node (node (lf 14966841503) (lf 14228455508) (lf 14966841503) (lf 14966841503)) (lf 56630151028807) (lf 1144036915530023070) (lf 141304358756543)) (node (node (lf 792726454291169416) (lf 139653278580836) (lf 792726454291169416) (lf 792726454291169416)) (lf 7315497035) (lf 61029808365639) (lf 3522875)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 5436465223) (lf 197919140249672)) (node (node (lf 270353) (lf 57349) (lf 270353) (lf 270353)) (lf 4228276247) (lf 990909030104334484) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 1245201) (lf 102814874558611) (lf 102814874558611)) (lf 1441185969645944864) (lf 121510733455565) (lf 2023651)) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (lf 12101532530700077023240) (lf 9445746397716005191840) (lf 3162371))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 16040714439) (lf 128108474212521)) (node (node (lf 14161191059) (lf 14228168788) (lf 14161191059) (lf 14161191059)) (lf 105015911276715) (lf 123709622395033) (lf 69826438324303)) (node (node (lf 4093878293) (lf 15301640209) (lf 4093878293) (lf 4093878293)) (lf 8338874188302428700867) (lf 9298154428528259072156) (lf 140754200477928)) (node (node (lf 125905692565667) (lf 16644636744) (lf 125905692565667) (lf 125905692565667)) (lf 7969930299079227113608) (lf 15369789603) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3211625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 1728595) (lf 13355929156955920744490)) (node (node (lf 117110136316053) (lf 17046741118) (lf 117110136316053) (lf 117110136316053)) (lf 103916399665325) (lf 122610379350227) (lf 131407411994799)) (node (node (lf 2080595991) (lf 14228324436) (lf 2080595991) (lf 2080595991)) (lf 117111747322053) (lf 8523603999) (lf 140754468831420)) (node (node (lf 127005338443943) (lf 138553095848026) (lf 127005338443943) (lf 127005338443943)) (lf 129207314784459) (lf 130307497681061) (lf 3244315))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 3959840803) (lf 1744981) (lf 1941613)) (node (node (lf 119307280490633) (lf 14630469639) (lf 119307280490633) (lf 119307280490633)) (lf 1040447) (lf 53332555816989) (lf 17248919761)) (node (node (lf 6509830173) (lf 15436415078) (lf 6509830173) (lf 6509830173)) (lf 6912860231) (lf 1585320401457250336) (lf 140203773386943)) (node (node (lf 1044931881915957384) (lf 139653412798566) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6241755205) (lf 13208337187768711561254) (lf 3424579)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (lf 1053944578930204834) (lf 6375989323) (lf 128108608659625)) (node (node (lf 1450129) (lf 1187973) (lf 1450129) (lf 1450129)) (lf 33539064422427) (lf 1540282755110715414) (lf 16980484325)) (node (node (lf 120407194820755) (lf 1474577) (lf 120407194820755) (lf 120407194820755)) (lf 5033746499) (lf 139103053766813) (lf 1859763)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 110514274869385) (lf 1859683) (lf 3227907))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (lf 15906349229) (lf 53331750412361) (lf 136904835670185)) (node (node (lf 12013756563) (lf 15033475168) (lf 12013756563) (lf 12013756563)) (lf 855787295844221098) (lf 1008925627771322520) (lf 13503516619794991923246)) (node (node (lf 10537361557) (lf 15704342545) (lf 10537361557) (lf 10537361557)) (lf 46734412161093) (lf 69825498701915) (lf 2072701)) (node (node (lf 125906229469349) (lf 123159530176596) (lf 125906229469349) (lf 125906229469349)) (lf 8560262142083443753096) (lf 15772442819) (lf 3293453))) (node (node (node (lf 9887797121271134814212) (lf 3342701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040583343) (lf 5704933395) (lf 131407546245291)) (node (node (lf 7822230220957683957892) (lf 1245191) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100906021021) (lf 121510733373595) (lf 140203773452463)) (node (node (lf 10805829783) (lf 15436284006) (lf 10805829783) (lf 10805829783)) (lf 7822338331541218279556) (lf 140202833862863) (lf 69826438225983)) (node (node (lf 1035923583082487942) (lf 128657893703776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 129207314768067) (lf 130307497435301) (lf 3227941))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170899) (lf 12544200348022960848916) (lf 68726792478797)) (node (node (lf 972861642219094152) (lf 15301640199) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705583) (lf 53332555767885) (lf 15638077617)) (node (node (lf 123705863938201) (lf 17047027838) (lf 123705863938201) (lf 123705863938201)) (lf 127007486189767) (lf 123710025179345) (lf 1153061708313116862)) (node (node (lf 58827831894059) (lf 16913465468) (lf 58827831894059) (lf 58827831894059)) (lf 13758980293) (lf 135805726957799) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 14027448523) (lf 136904835915977)) (node (node (lf 1812111379) (lf 1376389) (lf 1812111379) (lf 1812111379)) (lf 11584834534455803985946) (lf 1540282755110715414) (lf 16980484269)) (node (node (lf 981871590655615122) (lf 13422362641) (lf 981871590655615122) (lf 981871590655615122)) (lf 13624713411) (lf 139103322218701) (lf 16712130791)) (node (node (lf 15235113123) (lf 138550948364346) (lf 15235113123) (lf 15235113123)) (lf 128107132035269) (lf 6778806307) (lf 3350935))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 14027448525) (lf 61030211084363)) (node (node (lf 1243008891726479364) (lf 15436128358) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 855786745484361882) (lf 1794139) (lf 16040943791)) (node (node (lf 12684894365) (lf 16912449553) (lf 12684894365) (lf 12684894365)) (lf 97926090784102505085681668) (lf 6510338079) (lf 1711436585126035516)) (node (node (lf 8412526037914533249156) (lf 16644735060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 58829979639883) (lf 59930162520133) (lf 3244303))) (node (node (node (lf 1286277) (lf 3359091) (lf 1286277) (lf 1286277)) (lf 11879702701) (lf 6107586627) (lf 131407411962027)) (node (node (lf 253975) (lf 1474567) (lf 253975) (lf 253975)) (lf 1135011022429913260) (lf 999920078253867162) (lf 16040960209)) (node (node (lf 12819095707) (lf 17046896766) (lf 12819095707) (lf 12819095707)) (lf 8412670172896167501956) (lf 1144037465621479630) (lf 1720444884026638398)) (node (node (lf 97318121824393) (lf 126459138850916) (lf 97318121824393) (lf 97318121824393)) (lf 1679437) (lf 1062975421309026468) (lf 3424567))) (node (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (lf 103915996881045) (lf 121510599237829) (lf 13429720636300764741676)) (node (node (lf 32437673631771) (lf 15704342535) (lf 32437673631771) (lf 32437673631771)) (lf 140200551866527) (lf 68725987057693) (lf 1071986469257216176)) (node (node (lf 1008894837687255184) (lf 14631207002) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1035941177416278150) (lf 141302345490593) (lf 17249067257)) (node (lf 102816082665643) (lf 14832771277) (lf 9076870068535266394310) (lf 3162443))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (lf 102816082649251) (lf 8707854109071898132676) (lf 9076870067985174806694)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 8117540287063797563540) (lf 15906726093)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1144019321196232862) (lf 123709890977997) (lf 811059)) (node (node (lf 3422871587) (lf 2031796) (lf 3422871587) (lf 3422871587)) (lf 12101532530700077023300) (lf 123709622460577) (lf 17249050849))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (lf 12684992683) (lf 14966972619) (lf 15638241449)) (node (node (lf 10134659219) (lf 13422362629) (lf 10134659219) (lf 10134659219)) (lf 103916399648939) (lf 119311307448473) (lf 69826438324327)) (node (node (lf 6241361947) (lf 14630920282) (lf 6241361947) (lf 6241361947)) (lf 15235342531) (lf 8265136760400524181660) (lf 136905775456473)) (node (node (lf 99517145063587) (lf 125357748158536) (lf 99517145063587) (lf 99517145063587)) (lf 128107668971721) (lf 15504023779) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 15101206733) (lf 61030076801067)) (node (node (lf 117110136283283) (lf 16912449541) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860061) (lf 12765570287955624935450) (lf 17114718383)) (node (node (lf 8117414157133615939732) (lf 1474712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 117111747289283) (lf 69825364451407) (lf 141304224522429)) (node (node (lf 6912598055) (lf 126458467762266) (lf 6912598055) (lf 6912598055)) (lf 129206509478091) (lf 13134568226422339960868) (lf 3227925))) (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (lf 483379) (lf 14698569923) (lf 1071986469458493610)) (node (node (lf 119307817394327) (lf 13422878792) (lf 119307817394327) (lf 119307817394327)) (lf 516155) (lf 53332555817045) (lf 17248936145)) (node (node (lf 8191210140627843104918) (lf 14631108698) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6912811079) (lf 1843297) (lf 140204310388959)) (node (node (lf 1044931881915957412) (lf 128658296356966) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436448837) (lf 56631493189671) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 6376005711) (lf 15638257893)) (node (node (lf 663569) (lf 1105925) (lf 663569) (lf 663569)) (lf 4228177943) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 1245329) (lf 120407060603027) (lf 120407060603027)) (lf 1597507) (lf 139103053766869) (lf 2023635)) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 114912455614661) (lf 9445746397716005126304) (lf 3187075))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 16040845519) (lf 16712016073)) (node (node (lf 10403111059) (lf 14630469637) (lf 10403111059) (lf 10403111059)) (lf 105015911276699) (lf 136904298930329) (lf 69826438324271)) (node (node (lf 6241361941) (lf 15302008932) (lf 6241361941) (lf 6241361941)) (lf 1613893) (lf 9298167940976408625308) (lf 140754200477912)) (node (node (lf 125906229436579) (lf 138551887888456) (lf 125906229436579) (lf 125906229436579)) (lf 8560226109437932765320) (lf 15772475619) (lf 3195149))) (node (node (node (lf 237585) (lf 3359083) (lf 237585) (lf 237585)) (lf 16040452267) (lf 696403) (lf 13355938164155175485482)) (node (node (lf 117110136348821) (lf 139271) (lf 117110136348821) (lf 117110136348821)) (lf 103916399665309) (lf 122610379350219) (lf 140203773485263)) (node (node (lf 6375596059) (lf 14630977626) (lf 6375596059) (lf 6375596059)) (lf 125907840344261) (lf 123710025195727) (lf 140754468700348)) (node (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 120410416439491) (lf 125909316706469) (lf 3277083))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 3959840787) (lf 1531274456545771588) (lf 68726792478821)) (node (node (lf 720660063086346376) (lf 14630838362) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341871) (lf 51133398294605) (lf 17248919729)) (node (node (lf 88521357631641) (lf 15704850538) (lf 88521357631641) (lf 88521357631641)) (lf 98531217785703672605851654) (lf 123710025212121) (lf 1153061708850118878)) (node (node (lf 1044931881915941000) (lf 16644915306) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7315497029) (lf 13208364209916567142438) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 7449731147) (lf 16712016103)) (node (node (lf 1712273) (lf 1245189) (lf 1712273) (lf 1712273)) (lf 32439015923739) (lf 188022797254678) (lf 15906676941)) (node (node (lf 120409073901723) (lf 1474705) (lf 120409073901723) (lf 120409073901723)) (lf 6644392003) (lf 123709890928845) (lf 1728691)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (lf 119311039013063) (lf 6913040483) (lf 3260675))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 53331750395977) (lf 9150634525732254580904)) (node (node (lf 14161240211) (lf 15301640197) (lf 14161240211) (lf 14161240211)) (lf 855787295844221082) (lf 1117015867454554264) (lf 16040943847)) (node (node (lf 12684861595) (lf 15704662122) (lf 12684861595) (lf 12684861595)) (lf 55530505183301) (lf 53332690034719) (lf 208915598770268)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 1663051) (lf 15772442787) (lf 3326221))) (node (node (node (lf 1286289) (lf 3285391) (lf 1286289) (lf 1286289)) (lf 8781505959783715651750) (lf 745555) (lf 130307900334251)) (node (node (lf 7822230220957885309060) (lf 1245319) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100905971885) (lf 122610245066907) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 15704719466) (lf 12819112095) (lf 12819112095)) (lf 8412634141899923931268) (lf 140202833862815) (lf 210015244632158)) (node (node (lf 1035923583015338118) (lf 16644833376) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 981897982156300482) (lf 1062977070778040516) (lf 3309861))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 1531274456545656852) (lf 68726792478765)) (node (node (lf 972865490711134344) (lf 15301927012) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705567) (lf 68725987057749) (lf 17248690353)) (node (node (lf 725166411895472272) (lf 12483723322) (lf 725166411895472272) (lf 725166411895472272)) (lf 127007486173379) (lf 141302345490649) (lf 1148553160883421374)) (node (node (lf 58827831861283) (lf 17047683198) (lf 58827831861283) (lf 58827831861283)) (lf 14832738507) (lf 128108608413863) (lf 3408201)))) (node (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 14027448519) (lf 136904835915945)) (node (node (lf 3422724115) (lf 1474565) (lf 3422724115) (lf 3422724115)) (lf 11584834533905444192282) (lf 123709622493385) (lf 139104127590605)) (node (node (lf 981886983952629915) (lf 13422960712) (lf 981886983952629915) (lf 981886983952629915)) (lf 14161584323) (lf 139103322218653) (lf 17114783975)) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912455598217) (lf 7181492323) (lf 3449251))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 123709085573321) (lf 61030211084331)) (node (node (lf 99516071190675) (lf 15704342533) (lf 99516071190675) (lf 99516071190675)) (lf 1548349) (lf 51133398212635) (lf 17114718439)) (node (node (lf 14832378013) (lf 16912621692) (lf 14832378013) (lf 14832378013)) (lf 97926681079912863791333380) (lf 69825498701903) (lf 1711436585126035516)) (node (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 58829979607107) (lf 13134568226422340206660) (lf 3260687))) (node (node (node (lf 1417349) (lf 3391859) (lf 1417349) (lf 1417349)) (lf 11879702697) (lf 6107586579) (lf 131407411765419)) (node (node (lf 87421443301523) (lf 1474695) (lf 87421443301523) (lf 87421443301523)) (lf 1135011022429913244) (lf 999920078253801626) (lf 16040960177)) (node (node (lf 14966579355) (lf 1474728) (lf 14966579355) (lf 14966579355)) (lf 1630279) (lf 1008928926708908190) (lf 1720444884026638398)) (node (node (lf 97318121808009) (lf 128658162139236) (lf 97318121808009) (lf 97318121808009)) (lf 5436448843) (lf 1062977070777794724) (lf 3359035))) (node (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (lf 103366241173668) (lf 121510599237781) (lf 13429788191944845393964)) (node (node (lf 50031738724379) (lf 15704580202) (lf 50031738724379) (lf 50031738724379)) (lf 105015844126878) (lf 68725718556749) (lf 1153052362329948336)) (node (node (lf 1335331) (lf 15033860192) (lf 1335331) (lf 1335331)) (lf 1035941177349128326) (lf 123709890961617) (lf 141304358969569)) (node (lf 129204361732267) (lf 15906513101) (lf 9076870068535266394278) (lf 3244363))))) (node (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 1695823) (lf 1908841)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 417815) (lf 990910679573217428) (lf 15906726061)) (node (node (lf 102815008792731) (lf 17046683655) (lf 102815008792731) (lf 102815008792731)) (lf 4228358177) (lf 139103322218715) (lf 679987)) (node (node (lf 3422904355) (lf 16912908412) (lf 3422904355) (lf 3422904355)) (lf 99135754491495030974873608) (lf 9445746397716005191888) (lf 17249018081))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (lf 15906218155) (lf 16040714443) (lf 136904835899593)) (node (node (lf 10403094675) (lf 13422862408) (lf 10403094675) (lf 10403094675)) (lf 103916399648923) (lf 136903762026649) (lf 61030076833871)) (node (node (lf 2214830101) (lf 15033171985) (lf 2214830101) (lf 2214830101)) (lf 14161633475) (lf 9298167940976811344028) (lf 141303956185305)) (node (node (lf 125905424130211) (lf 126457259802696) (lf 125905424130211) (lf 125905424130211)) (lf 119311039013001) (lf 15772459235) (lf 3211529))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 15101206729) (lf 13355938164705535475786)) (node (node (lf 99516339658901) (lf 16912523388) (lf 99516339658901) (lf 99516339658901)) (lf 8389107757) (lf 12765561280206010400794) (lf 140203773485287)) (node (node (lf 1302559) (lf 12483493946) (lf 1302559) (lf 1302559)) (lf 125907840311491) (lf 69825364451359) (lf 139104127525053)) (node (node (lf 96218610196643) (lf 128657491050586) (lf 96218610196643) (lf 96218610196643)) (lf 120410282221763) (lf 128108474425541) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 417827) (lf 14698569875) (lf 1062978719843958954)) (node (node (lf 119307280507017) (lf 14227767303) (lf 119307280507017) (lf 119307280507017)) (lf 4228341807) (lf 53332555817037) (lf 17248919785)) (node (node (lf 1318945) (lf 15033761888) (lf 1318945) (lf 1318945)) (lf 5302181955) (lf 1585320401457348688) (lf 140204310388927)) (node (node (lf 8560081976655523119240) (lf 16644882534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241787981) (lf 13208364209916567371846) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 7449747535) (lf 136904835916005)) (node (node (lf 1187977) (lf 1187845) (lf 1187977) (lf 1187977)) (lf 1396149972701069334) (lf 5570617367) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 1376273) (lf 120409073885339) (lf 120409073885339)) (lf 4765294659) (lf 121510733455517) (lf 2023603)) (node (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (lf 119310502125765) (lf 9445746397715736690848) (lf 3195139))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 8781650092566125297862) (lf 16712016041)) (node (node (lf 12013723795) (lf 14630821978) (lf 12013723795) (lf 12013723795)) (lf 105015911211163) (lf 136903761928345) (lf 69826438291535)) (node (node (lf 6241624093) (lf 15435874321) (lf 6241624093) (lf 6241624093)) (lf 55530236715075) (lf 1826911) (lf 136905708339416)) (node (node (lf 99517413531813) (lf 139651399532616) (lf 99517413531813) (lf 99517413531813)) (lf 8560262138234951729288) (lf 15504007363) (lf 3244301))) (node (node (node (lf 368657) (lf 3391851) (lf 368657) (lf 368657)) (lf 12819226791) (lf 6107603027) (lf 131407546245347)) (node (node (lf 6641530511650192507012) (lf 1105937) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100906021045) (lf 122610379350171) (lf 140203773485231)) (node (node (lf 6375596055) (lf 15033630816) (lf 6375596055) (lf 6375596055)) (lf 125908377215173) (lf 140202833862875) (lf 139104060407996)) (node (node (lf 783718705347707014) (lf 125359358771296) (lf 783718705347707014) (lf 783718705347707014)) (lf 129206509461699) (lf 130307766132933) (lf 3178789))) (node (node (node (lf 647175) (lf 3375485) (lf 647175) (lf 647175)) (lf 12550840499) (lf 1531274456545771540) (lf 59930565189709)) (node (node (lf 7969714099905612644488) (lf 15033171975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341855) (lf 68725718605909) (lf 17248886993)) (node (node (lf 123705863954589) (lf 2031784) (lf 123705863954589) (lf 123705863954589)) (lf 113812943986883) (lf 123710025212113) (lf 1153061708850118846)) (node (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 7315628109) (lf 13208364209366475784230) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 7449731143) (lf 15638257865)) (node (node (lf 1204243) (lf 1245317) (lf 1204243) (lf 1204243)) (lf 11584834534455804051498) (lf 188021991850006) (lf 15906676909)) (node (node (lf 120409073868947) (lf 12482723857) (lf 120409073868947) (lf 120409073868947)) (lf 97322144410151951708749891) (lf 139103322218709) (lf 135255098540210)) (node (node (lf 15235080355) (lf 128655343566906) (lf 15235080355) (lf 15235080355)) (lf 114912455614601) (lf 7181475939) (lf 3293443))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 1433647) (lf 12396576851988690042896) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 15301910628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855787295844155546) (lf 1117012018828214424) (lf 17114718443)) (node (node (lf 14832345243) (lf 2031633) (lf 14832345243) (lf 14832345243)) (lf 55531042054213) (lf 6510338127) (lf 208915598770236)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 58829979623499) (lf 8634112179769926238370) (lf 3162383))) (node (node (node (lf 1417361) (lf 3309935) (lf 1417361) (lf 1417361)) (lf 1450033) (lf 680003) (lf 130307900137643)) (node (node (lf 1237015) (lf 1376263) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 122610245001371) (lf 16040960233)) (node (node (lf 14966595743) (lf 2031768) (lf 14966595743) (lf 14966595743)) (lf 8412670170696942895236) (lf 140202699612367) (lf 210015244632126)) (node (node (lf 97318121824421) (lf 138553498501216) (lf 97318121824421) (lf 97318121824421)) (lf 1053955576194228418) (lf 1062977070778040484) (lf 3162411))) (node (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 119311307530389) (lf 68726792429645)) (node (node (lf 972865490711117960) (lf 15435874311) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341855) (lf 53332555767837) (lf 1153052362330144976)) (node (node (lf 1008894837821505680) (lf 13423247432) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 927851487757353094) (lf 141302345490641) (lf 141304359002361)) (node (node (lf 10994520702001000833058) (lf 139654889193596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15906480331) (lf 131407143526567) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 14966989007) (lf 128108608430249)) (node (node (lf 1812127763) (lf 1474693) (lf 1812127763) (lf 1812127763)) (lf 105016045559987) (lf 136904298930389) (lf 139104127590573)) (node (node (lf 1286173) (lf 14227767313) (lf 1286173) (lf 1286173)) (lf 15235326147) (lf 139103053717709) (lf 139654621749478)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (lf 128107668906181) (lf 6913024067) (lf 3482023))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 14027448521) (lf 59930565173323)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 4094124061) (lf 50033349713947) (lf 16040911055)) (node (node (lf 12684861589) (lf 17046683665) (lf 12684861589) (lf 12684861589)) (lf 112713432342723) (lf 69825498701855) (lf 1711436585126035516)) (node (node (lf 8412526040113757855876) (lf 139652204838996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12175256455500821782594) (lf 13134568226422340206628) (lf 3293455))) (node (node (node (lf 1679493) (lf 3424627) (lf 1679493) (lf 1679493)) (lf 11879686313) (lf 14698586323) (lf 129207851638955)) (node (node (lf 83573018345606) (lf 12482723847) (lf 83573018345606) (lf 83573018345606)) (lf 1135011022429847708) (lf 990912328639266970) (lf 17248936169)) (node (node (lf 12819095703) (lf 12483625018) (lf 12819095703) (lf 12819095703)) (lf 43435608825923) (lf 1144037465621479582) (lf 141304358953183)) (node (node (lf 128104984289445) (lf 16644866148) (lf 128104984289445) (lf 128104984289445)) (lf 5167996997) (lf 1892455) (lf 3391803))) (node (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (lf 103366241173652) (lf 119311307415701) (lf 13429788191944442740780)) (node (node (lf 50031738740763) (lf 2031623) (lf 50031738740763) (lf 50031738740763)) (lf 139650796044462) (lf 68725718556701) (lf 1153052362061512880)) (node (node (lf 2617548835) (lf 15302295652) (lf 2617548835) (lf 2617548835)) (lf 1646665) (lf 141302345474265) (lf 17249067233)) (node (lf 102815948431523) (lf 14832738501) (lf 8781695141208057757862) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd439386150daa1bf25bac3650ef61c6449a8597102e210424885e70a5e1a8c3b64b738eba0a2c24a4b71967224825b7c4910f3b206c3ce8b6d91062bfa59ac66d166a24f23d0cb57126a165c05c890d0f4224f45448921127212bc48e844d066e11c4409879f107a170c5328607166b1e0459a47a18b2e19b43d089211513129c49c47a192722a242578929123a13d419b87a116c52d7e303861516be24c25b4c05900aa2da25b5c5070e992da623e852496cf0f5c2704a9385d22a4a5b2c7790e952d8e226846e8fcf1de43a447a38f461f9a5b0c3d709bd2d7e1b28b5d8d4a179a5adc5390ea92d6622684f516b211ba544c4a9093e2474490844d066e2a242e14b57833e24e45ab891096b32b4439e4b418f4a216c5a04b578126023c31781ec9407280c41d4b558d4a17a219ac3350b792d4e22b878a96a31e143a44b4f89ea1cd25a6c66d0e6d2d2e27a89289693165c33783390b792d1e30a8b458f021caa59ac09501262cd25a1c7810e912d061328708967f098c384478f90da1e3a59ec16b0f5b1eb40394a6f812a024c02c80570d7a29bc59dc6a10df52ce6253890c94df0254049877914dd1eae30f85fa8f1b1eac029478b8f1a1e2a59bc36509212cd6335870096670cdc2de8b31950e11b20f8c1f103ea130c26080fd02020ef41db8a148ff721ac3fd42dd86360fcc1ac42db85ba018416d4b2f88be136a596c74d0e96148455b4b2b8b2a165c4f386b513d92ca643787a510fa2832569c44515a52c9e1fe83f90ba92c9636081cd0bf92c8e52383d49643100c033851d0d412c7e1ff8352963b0ffc1ac4b1b8d821bfa58cc5a50bb12c5e4b58b158c122582510c51314412c4e255858e96230dcc2fd4b0f8e221222586c6170bf92c2e3808b09848e1bda3fbc8590fed2c1e33585d495b314c42b44a7f85e22b2245ec8bd0cda22d244cc22f00cd205617587568f4320542e187a1107d223e460889914fe227438c888f119129fe44a8ad914fe1cb256ccad911292b3639a8acb950621ba44cc8c1113a22645654a7f94fe129c5664b058d6e2932581c8750e692c063d2887d15912bfe29c8afd85d61d6257dc53915922be653c849095ef21a440d4ae794621242534c87f102d223e44a8ad905d629a445884ad0e5a223c4548a9d14ff204c3cf883d14fd29a65648a6910fa1cb43d2888f15cd2b6639587310e3223241758a6895972b6444a82eb14d21cbc44788a9153a20343d2887d159529a625384ad115222c454e8a251591223e387888f0042032c534827f15eb08bc1404af394d620da53fc6070c2a188445c8a7f11692bc63858aef836618942eb4aed8d360b543a54aeb86ca179a574c5a70e2d1f060628117016d103e0d986250b4e1a042eb440d881a103a3cdc0730f361f02573c80d15992b96389866295c71abc3aa4ae1859e1d3a56fc11705752b7634a806695b72a0c41b4ad98ef6232256bca8914c929fe014802714fd2b561a785d495a71a543804ab78d322ada568ca0310212b3e2ca85ea959b2a744544acb8eb21e1c29c88b0959314e43ac4ac78da21db2562c75515872a0c4164ac1849e021a55fc8150e721e8443c4a25944a21f255ec4e90ad12aee30a8728957311cc454440f881e1d5241cc87310712ade34d806694ef29dc3ab4ab58c5a1ca2559c6a50bdd2ac61a584828f9321ac3e44aaf8c661cba556c16306052aae3ac84190ead2aa613782b4913318bc44c4aa78922105c3aa4aa5859e0ad2551c27b0bb52a76014802515392a8622086fc953f0d440334a9d889a11c254dc2c10e712a6634f8066952f1af43b74a9590e621c2538c029004a29c2549c5330eb12a4635185fc951b117c5464a8f87a61382546c50309b51ee63dc86b100e52a2e3d08814951311c4543c83d10b2204a407c873101d2a16349874a950721fc43e4a8189d21ce253fc5950b811f763d287dc8ff31e843fc4a7d8d121d2a53dc36b092210642f34a79903629de434888294eb1674384454188aa1504539c36b092129c6227847094df1af437f4a6d8f0e1ca2535c87f108129a6387870d090e122413f814314cf0ffc0334a65866e1702531c1430a520fd4201866694c31c643be8a5f895a1cb2523c3f5148d29762ec85d708021a5c0334a5b8bb2175c2008352949f10ac5274a59841619a252bc1c90c3a180252ac6b50cd1294e38d871694a3165c3368646909b21bc43f884c949f094c0434a4d8e321dec3b64a4b87ee089c0334a49840a0aea523c3f70e91291638a82a709b5290e0fd82b694831b0c3bc876c947f036c06c8a3e908f21644234a3f83860714503ca07001528f605c846e815f02bc38b4a3b856a058c26d4a39822e136a51bc79f107928d619b846c946712542378a31944a205a517c4030cc128b615a870f0edd28ae38e85ad0e2d28a63858660944f11b4512c7a51019288e2ed85d50c5206da510c51100cd287e1698a10943b09d413b801e9437198c334823307ee019a3d6c7b90f23014c3c887ac8f171e2c0054a198b660f4c3334a178b6616d400f4a158016014c3c5886b0f55284e3db886b10052846348868f00cd283e1e8855709b12836178875694170cdc4d14a09879a0caa503c0730f1e21b43dc4a058f7201ca501c79d10e9280618f831b0cc127fe0e4860093fb069414049fb819612224fcc1b30bb1) (ReplayFast.packedGroup 6 0x18b448e8337144e2dd202ac05516722a2402a8503125215fc2b184e30f4a188440d8941142f1c643bd87289037138c2b18a890afe015428189290f4a18844988bbd123a0d9449e809501260244047807700f21d4429c8a170df61a8c36a8b5b0b4e220c2ea88690902206c24c80d71789285e3358681126a1a94438cacd16b51e9649e892d142e24c42ca8bbd123a0d943d288710bcd2ef63168bc090e3210c422887310d221c44418b5b1282293435b8935172719b439a4a179262181c3048b928f4b1a8c52689411262025404987a5177a1bea3d2c6a3149a250435289350a72117c04a809300ee015c44988d10f4a285c5dec66b0e6a2ede437887d90fe21f457f4a178dfa1c845de47a58c5a293422f889311a2016450b85b306aa122405387a4975707042f54b93978224721d5c095011e0d741b283aa80ab158c04a809100aa01642968787176e163a50ec2bd0e7915fe2bf8a1d0c2a2e4a50ecbc3125215fc2d68a890e36158c02a889311a20164271893d0a5a117c38b8be7143a2f645d589410a721e925f4c6b50bf52f9e2d683d309c22f641588a54975715fc38d85630d8e2eac3b64bc38ac602540488be7123a12a45e14be78ac615fc544861500ee015c468807906fe1ad45f3481190d220425f3c5ad0e3617ec1bb801d08ca0f4c33484e1041a0ac438b4be18d8e1db22bfc6150afe1c6c02a805916be1ca43c3852d122a2ea65d4890c96bf1e0439445f78bee07ac488457f96be2f9c02a805917c215fc59c852c97c32f9c5f0483b90d220ea5f0c93d012a024c2718be10dfe1a8c35e89410e6a21bc43f887d10292f9e38d8b5f16892f9640f8835110e1d525afc60f16be24b25eecbdd11092f8e32f84e097c30254049866b0dfa1c0435a860d126a19b44964bdf825215a25dec7170cc2198c1e9819917792f7642385e697b7197c15d4bd980ea01545ebc0b302312f56351866295132a2449c4bd38ef22ed635e8bb497a30d945e7c4910bce2f36423881c9783025404788d100f20ec41d9834106f92e3e13c871695132a245e68b8f12821c643964b8f97821d445e68a8915762464519c095012601dc03c8b8f14661c0255dc71b15752f363c08bc097972e243aa4bc19512158c04a809100aa01642948bc10b1d2f2639a8875178f21a440d8490978b03bc4864bc38f0e163a5e0c78712712efe1ae8490977b28741064ad58c462b525ddc693012a024c3c086210e012ee62d281b30c261762544ca8912722ede256890c950b0b3c54244698032007423447bb8f7601ca5b4c60d0ba92a26048808f00aa01642928b69151203b44864bb58e3a1db25d9c69316c92ec6317872a951301d44688a8901c120ce41a8832975f006c08b8b6687570eac48e4bad909a19225d4c091011e129c5d3456d975215a22b1c5630ada2eae3bd89388adb15b42b189390e3224443178b390e512ea6534882c923318bc48845638ada01e403a85610a06158a3d2c94100ee01d41818afd10fa1e944378739057a0b0448a8aa912312e9e06580f6974b2b2c39c4ba38d462e8639a8b9f95961d525cec5690e722a544174b9b8b3a179a5bfc35d16fd2e660628282860f0c1c2b44b9797061c5a5cac65b05752e4e341809501261c043c0893897230bac3ad4b8f812a024c37f87410df52e3604a80930f02185437f4b8b8cd616f23edc8690fb52e264418b8790d221125c2c887151611b2519c6830da9205e2d686608adb01e403a88170ada158240bc05900aa205c296854f0a55205e40b87191271205e03a80790ada15742668a330a5e205c49c8921170a09c448a4b858eee1cac2718621125a2d7c5c286c712622ddc5be891c970b1c4c03b80570ede19a4155820c96e72ddc4984817902e28cc29784e316e5216e3d2885b0e112e0e00c801b0b6d2dee40c887310b92dce38b89390eee2dcc51585a5125a1cac5afc60716bd2dce5b9872b0c5224425b9c931124224b45bb891d0c5a2dca5bbc44d06ca28c619b8491146211b25b9c095011e2dc4192831f07592dc604a808f00f2234402c889306fa0d641d64b3f8eee181c395456d8ada28ce0478a3301222cfa5abc2bd0e712b9e5738b629467248429784e30122023c03a88d1146603dc0704a3381ae02e42268a32967f03d448648178996016402a85250ada14bc271890d12420244047807511a22cfc2268091011e02e45b1880d01ea1e9406b8816967f03bc05880e2902f205c24a4841812a024c35b86830df920f649a859716ae2d7c59a85bf106e1e9442d88410f3e1c642dc80950126023c02c88930ef629bc37f89310d46179c1ae8365123a128c1d6892106b20c74226831f167e1c5a3cfcb5f16ae24d42cb894116e224a4254849f123a2484226833714ca20dc41e87a50f3e205c42d887d10261c2423684e3012a024c04887870dfe1634351852f16e52dc64a0893516be2d5c2cb85b90a722cd42df88370f4a21f45b880950126016402b87810eaa1a8435186fa96e324d42cb8b5716be250429c8b350b7e20dc3d2887d012a024c5bd4b5f96ae24d42cb8b71128218b45bb891d0b7e2bcc5af4b7196ae24d42cb8b830c5a24745328b70970720dc3d2862d0c2a24744988b75089a2dc25c0c44d08d92dfe35185e696fb12bc4864b7b8dfe1a8c3aa4b798a1a13625bbc935012a024c03c80770cd6)) (q (ReplayFast.packedGroup 6 0x31ce1a885da98e30934128819c98df07343024c6d841630ec3314c6b98761982634c085084a319e33488910419319630b85fa98c710a4212832a98c305840704c5f88520df25aac59d16a9316662c8c5d93e219b44f14c5b82ba046262cc9f11842278a62bc7a1125931565798c538cda16f2628c2c1169930862cb85bc97f70bc43ac4bef810215825f6c02f005a0a022afc5b504e21c5a2adc55f0106156a484c07f00f61582482c6df0dce1982480c4610b661c5a47ec16101c523e62d785fa91eb09c438b819104f923c613f828504e206e2025c08f009523b64748529090523a624481410905239613984630e2d233e2b1850b119d2386110866291bb032c07848c7803209cc46348d980c6046246ac02f005a0a12468c041007e1812446c18d1119233e266850f1122019a463c0c511870a0413f822f037122fe22f83d3079613341aa84829177128c457c61b0e5d228e1e9832a9137128c449c6270e5d224633082270cd1223611181b6803f22ac00f487f918e2232439c8b310fd21b6461887290d7232c4364869917e21aa433c8a710d1219644f886690c7225c43248619176218a42fc8b710c1215644d885e906b228c42a482b915e20d2021c71b0085209e449882a8fcb2244413403b805600ea010c0210fc9021e0178bee809700ac02540478056011a024c02b0091008e04480330045005e00b8086802b005404340138026021a00fc8e9003d2236482801e90ff23c400f48739202007a436c909003d21ae47e801e90d3239400f486791ba007a432c8d5003d218e47c801e90c323d400f485f91b2007a42ac8e1003d20d6476801e9057234400f4827919e007a03ec07d003d01ee03d801e8083010400f403f807e007a01dc03b003d1f96446801e80ff01fc00f403d807a007a029c7e500a5002e3f2800a80e720ac039479790561e5a3d8c8550f611e6642a87988f2b21543ca480990aa20223ffc8550ffd1e4e43387928fa7219c3e947c590ce1f123d4c8670f511f4643687d08faf21ac3eb47bd90d21ef218bc869062d208e4398bec904321cc41147df90e61f7a3f4c87f10411f8e3f487e2903f20d441347eb906a207a384c8650e111efe43187088f7b217c38447b590c21c2218bc7eb062d01ce3df80728f631ef403940538f6a014a3d7c7af00a51e663d8805280171e6400547978f2e002a3cac79500151e4e3c9800a94b316d452c4a278b2a289a599c609166528fe01a8a3e977b01045fd40b5816602d25d7c467175d2c962518bbc956716745594a978e3a2a5a552c26f1549295e2d88b2494ab16b452a41a1804e06821b6c03906d90cf6014833c867700a419d40438b62295a011c023008510e60468438886f023421b40bb804a02ea5f7c22318412c7e04a8bee806300c458f4b1d80622c721bec04106f90dde020837686f301041bc437b80820dea1abc03106ad012e01d804a8893025422440cf805a033a068c02d01a1034e01680d284c3024c1304175812205d20bcc09102f1011e01d804682f702440bd404980760122527c041149d038601e80e081bf00f406f41d3807e074a0e7c03f039d038e01e80e286a700c41a940d5805a03520dfc02f037d05de048817683a300fc0e841d5807e07521acc03106b10d56018835486b700c41ad41bd805e06f20dcc02f037106ee01781ba836f00bc0db4a3387e628ca16ec03105b9313e314872e989b050c2968c4b80ca0b8253ac3d109b12176439885d14e9312637c84210e0121661e8842e90a321644284c47808a03da622c45515f1310e2a189b0909f21cc4274c418e321dba61fc1fb04a930f60ae82b498771a1434380669873080c15947b78f6e01ca61bc227041d2e6e1b28b9a85ef0bdc29f87588f67014c41587b2986b150c619c455092130c638185bc985f1c5415a4c2d89d226c2615c6f907fa1bfa614c739184f2a5440c478f8f1e002a572cae505651fbe43387ee8fdb201443687ec984b18cc2578730984718cc3954c21831a06f260fc04501d930760ca81930565306e02284af01e930662748734982f138c2b44c15808a0eca609c4af0e5d304611182b2981f1a943aa4a13886e284c0394c0d84160aca605c26f05653026314872a980f11544d84c0591061d52601c34d0ba92e5e15d82b3026a286a56ec69715b902d605a8b9698030994178829897ff117c286874d165e2ff626c8233026a291c03343018a6225ea17fc30101020bfa5efc875106213ec5ef873894ef0bdc2a58758908b29dc4224bfb86ee107421586fa97f3148428f806697ef146c28e806697eb018c03282d897e70a0413e813f01a12fc6160899694b7296c01885d897df0ff42244b338b2a2cca5f6c85d0e112fae1c0856697cf069c2eb4ac1807e2b025ecc6c5178b0be43b74bc384ba1b1437f4bc1805a00c42444bbb889e28d25bdc6210bb92dd611582d896bf24040434b3f803600745c74b3989b6137419383d695e716542cb89e4951304d426f47b790d61eda519c31b07ad289e2f38af30b792106016813f156d206e3848b7b09211e960168031091515fe3bb87190ed9015602a8bbb0f0224b42bf871910821e9459f883c8aff2a2402a850d12422eec49687810a0e24a42bf893109c6250451985390c5a2ddc48e47a5951201542868921177624b4226857f1262138c38c8b5f0c0e) (ReplayFast.packedGroup 6 0x35ce18883be9ae32d5c15a4d6f8e1a1db260bc0db09290f9e2ac84d880570f941f38b808023059c60b400f8a9e1dc2006c011001e0034015886c9adb08243314d6b952a1cd440788230b7611b25e0c44d10b52ad622a84c091ab12c407948cb8d7e17f2459c16302ba0ada44bc0f302a6038a3e7ccad0f9e06822bfc6010d82073a02ec5990b361e2a02dc58d0e4e1622015c02b00ba016c2bf889e90cb1e1c39647a589522ad2015c02b001a004400787830e1e1cb4256886280bf03dc079815302ed00be3418660805700340078011112e21fc01587150f4a1e0402f805b0a4a0044007800d10c60174008800f001a00bc43247a58f4a2f02455c08505f9225e015805b00be1ccc38a852d17820044006800f0f4b129c431402b801a003c008802b10ca017402d857f84de0b7c46a402d90b621ba015c57f119622cc38a87a5115614e444b805b005a00ac008800f001a2bf4441888715ee20cc66080d701da059c6b5856909ca20aa6b5c71502ee054445384da9ad3059c2b448b7884a137a2bfc011001e00342bf826f10c915fe387805b0022003c00688630eee00b4015800d14c215fc47e80ed114f055c0bb402f9ad20b5c16784e30a1a144402a85070e8e019c017800d002200ac0168bed116622ac389870f1a321cb445b84af114e0cdc226846d101a2a0c57f88cb0afe23f42ac817701d915fe2bf877104a60bf40af815501d935a646a874d00aa288239fc679058e1cfa346c68d0d16019a6b3c0cb04fd359603180610d41358e31683b29ac30c8c20e837c940f0da41b58a069abf0b5416b806694cf1d2c3a482d505ae299a44cc74b0e92175c0a1889895132a24286874d0e920b44169840100cd357624b88231031356e08784de9ab321d439b4d57888e0ec26aac31906f9354e22385909aa30b944ce4d4f8e1e0ad415d822505c1353615a8225057508e611c818303ed30de55482b9049630da6a5c1b30bad22fe22f8d310a0633ec26d88bf09bd35260ab817486770f7c19d4d2d9a5a16f26a3c929002a004c4394be98b5a2fa26a2c5af0b6221a254fc4870912050c54f4c678e26319a571c015002e00f22a2c54515c5350e35a85fc9a830d445b44d3f889e130a69ec7e111060a5c31e87569a7721bc3f484c09a731f8c43d4d3795161efa69ac44d12c534ce1c8831906a934c622f8503090d34be190842306ed34b651b87b495331a7454c45639a5a024404a85630b2134b604880950b1d34ae01c8035092d34a6029880a9a4f1c6c30a872e9a4b13ec16287389a4720c45ef84350f19348618d8d1f87e60d52661c70b1985347667d848a961f128c313834f161e176268dc3611a2504b60b5812d0ad107e622f850d090d06260c481f8912712bc4494d198bae176c31383529a2f117c63f4bdd8d5e0d8c5ee8ae29a2b0d3c2444d1388ae1242688c44d092122be25788ae91771c6c45d4cff99fe1362687c6810ba9343644686669a17027c14c4d0589d63412684c9ed0b2e277a683c5b50e2d341607e84c29a0720842644d0182ba02da67fc15d09bd33f61da866099f704cc05380ce99f304cc2454cf78d121d3a664c1ef0cc50bd6161873704360a5a179c75905e60bd439c87350ace332416183e90f5933d61f8844899e724540098017002a2192616c4f518592f1e4418365178d233609e80f680170f044008053119a002a0a5c3dd0acd027e0a5809f020933c62808799105133be00a885499db00544364ceb8fbe0a6221ac4f90869190635289e683f319040fc4ce987961122673c34f0bb933961a7848299c7116404f849499c30d242414cdf8f9a041266ec7c90f192c06580886e99b7211c3da4aa78a922a9a66cc54915f22b8a664c53d1991335e38d860499ab1d343a5869f1441334e29c8cc099a316942d389d10d4a274a667c5a70bad33360c9820c998f12bc6634ccb81f2136a664c40d0acd331e3138728992b12bc64a45a388a2168c3de4cc58b6a330e10086629983113424a4cbf889a1ef265ec017002600fa65bc5a50d0232da65dc5a70d1a176a65cc5a5196f18342eb4bfd8e9a1d245fe84da97ff28443a54a898a1a1d343a4823308be1e945ff8a890d121a740338135027e137c2458cb5884a28ca659ccaf05312a26286874d0e9208cc22f87a517fe2a2409f8067148e137c0538c5a951308cc22f850d0f4a121c24584a308020d54033831b151132c64018436995f1f8c4444cad88a2114c3c544f389e610d251ac44f09ca28d222ec45d0f2519f633e805310a532ae49788f70f5910d621a8566995317642ea8231036d2c9e5938448994f1fec3c641f18fc220940f88296994b050c2924ca38c42175a650c59d0d4a208c4408754993f10ac1bb4c9d8b4a183c38d85fa99370bd417987ac8f2b1e543e34c998c2a1caa64ac71b1929325e44182650f79215e0808a148d67215c3594c958c361ca22b5c08d011615aa649c6830e9120263e68809086d32464e78531138524964928017002600544154c8f867a002c3f84c8d84ca208a645c7190ee132262ca859b06d9321e41188808fe7291c195840107fe1d221b6c03908220db400587f2990b13cc19c846c990716544114c8188aa125263fcc7f0a72150c4e04c7f93b214c44e64c7d83fa199263dc9d509d2272263cc41f08520ec263bc20b172d31d61cc839f0df5))) (q (q (ReplayFast.packedGroup 6 0x1cda490c71d0d7a2c3248ecb871755245600d80ce921b2e943ab4827894e349a2e5c539089a13d45e445638b2a17a21d5c2bd033e09f204ac18b0371015602a891080b3220c57b8cc080af1c9424140558b72158c49485cb012a024c047807700ea015c03c805900aa1a8c49c862f0dfe1bec3c0866b0d4224f448a81eb075607546ea87a1124a294c2338465104d1e862748acd01210eae049808f03da062c0f540918a662bf202ac93905d61d5c3178093011e01dc4418055075624540f681eb034a07545d4809112410eae2b185391251024657b862f0122023c2268491092a24341ae80d70e5e2fa43d080ec80ab2bdc408862f00aa1d442dc8563125201d403c871b0ac224c429c85951c3a182448e8b2516fa0eaa70ec71b12622e1c049808f0bd207040f54e0788aa150c59b4d29859213fc39c433389fa0ccc23645639272243425687870ac5315e6b5833c97a3119438b4aa794d22a0c5534a3988ce28e25d1c1ad05052c1e441888110222a54583846c971b0b0439b4b7387a61362192c32506f92d463418b508b97172c49c4b7189c62a6a5a5c11705712cee33685be966b19dc39a4a6f98be0eb248cc127107b34a421b4805900a10da2fbc4ef0e69172e2fb892d0b4a169c310883d0b96024c04781ed122121c6385872a907b0254049807700f21bec380877b0da917de438805500ee01d403c80590b7217dc59a8c570b6a16cc41380c519e51e7e423888516b517de3cf85b9012a023c02c89211c4217dc48e862d16e117de48c85f68c9f11345e845f78f3e24c42fb88710b260254049883d089a0d9453786a30d6e193c5e789410e0214e43c3892894df025404986fb0dfe19ac341878716662d2c49e479f8bee16e443885ad0c2a29bc3cf45f790e22cec251891d0c1217dc4984b3b8c0e16e404a808f00b238842fb89310c122dc448e45f78c0e16e4049808f0b5a17dc04a809300ae01645c68b3a96e32dc419283ac966b1c442518e15091524d625784a301a921c6388805510e224842418e1d012a024c03b80790ef62cd449685a50b4e171c2e48934966b1c4402a88711242120c18f870b00b216e41aa862d0e5d24d636a86fa90e3387402a8095011e01642358871125a38843c0877b0f0e358c49e89411252247427a8e0716e624f449680950126015c02c85ad0c2a24d43508b3517461bea710c31f06b121c62d389350b4a24c470e8095012601dc03c87810ef618843c3893d12821b5437d89290d4a19ac27a88709c3f045c26f4e1d8e1624643944e1b86ca289a70cc4f51c2f0cdc2de8a3710ee1cd270ac31f06a9384e41c88189c230c7c6e34e0f84ca336a706c455190e3672057c0b1015d382e2308ce09c130cb42ea4b07865a2c1c39a46038e16180a703c095012214bc29c85891251381607a80f7014a038a1d5c07700ea01e402c8921089a12441d5832d06b20b74236831d09ca13644924e038196121a700c3b11aaa0eca6ffc2cf181536ae38e8daa9a3f280468f4dfd828200c400d80d09bf7082c3334df3850209f409f8df29bf309bc13e8df785960b340334df584e216ac140827d0bae176409f84011be708cc0334df18eea1c2c3314def8e1e0ad415d8143044a019a6f6c4b3008e0eb26f5c81f110d37a62d585da9bcf100c0a1806688bb116c22e4de584de359a28ecde10a3a2fdc55b8de385a21d2a6f0c74d0e920b4c55b4ddf94220b5c3a64ddd8916174c1414ddb888e12742c34dd98c32375e0e585fc866b19dc19a4129886a159c2b4843302521eb26eac2730b5a1c3c13888d104de319c19085fb0c0a374e30c81ce8b8b00a401385c49ba32fb413387929b9f014c429867a916f117c45b8b2e8fff0f043ff87cc9b9b118c23088629b97243400a80170026218a6b0c16b09ee15a2689c3b31ac20eba533c39f00610c3e1878d12801b00345334a89801a2a226afc00d1abd2b8e0068ae29533003454c468d801a1a325ffc00d17fd22660068898953f003454f4bfd801a2ff266ac00d19a932f60068cbc98db00346364c77801a31da03ec00d00f92426006890898d7003463548cf801a233a03dc00d00f500f6006803c80ff003403f403f801a00fa020c00d0081234600688d097f300345fc4add801a2b725fbc00d17ed2e5e0068b969877003461d4bf3801a2fca596c00d16592c860068b20956f003455b4a21801a2882525c00d149529760068a5c944700345114067801a019a50dc00d143528460068a10943f003450f4dc9828604dc15b4dc788020d526e2c5430ea9370e25280ee9b830fcc1ea4dbf826a04626dec59d0f7936ee28b8b509b73088c1064db7826e046a6dac5ad0e3a18126d9c5390acd36c60ba858c9b5f16b435a85fe9b5b16b43658d6c9b571b1c3b74da98ef21dba36dc6db0b19369e1b28da588aa14c42484d9f88aa367a6d1c6a50ead368621883ac9b3f150c24a42ef85de1eb26cec5430eb1366e22a85310929366622684969b2f13646cac42d0cc1364e3ba86df0ee12fb613484531045227e2718586801b227c0068bec9b2313bc39c4d8f889e13bc2374d8d8f0e2aea6c5c6bd0ee9362630c85fc9b0f094c1814d8584120be415d4d838c3a1cba6c0c3310f2535fe38587289afb13d45c04d7b839e18126bcc6ab0f6d35de22f848a9aeb14cc3ac84c305c603e415a4415882a) (ReplayFast.packedGroup 6 0x2352746c5511d193c2635d8f0784ba1bea782c44d10353bfe3328661033608326bcc6ad1af11d1e3a38efe9e07031c13f4f01859e2b8477fc27f018e2ada183c3071591131e27784c69dfb1bc437382349df33be426d4efb88be2cbc77cc4d9021e0f2c0334ef78e2219a44488ccc98730b4461c4d498b2235242c34ef3965a3bb47794ef5894618b450b4ef38e961d2428f8d5e858b089410842c3853a0a6c135826d058a0b0c50a4bcb8d4a2f2c5aa4ef1834a09f2777c74d0e923bb634c8d5e993f17f464f86009dd706b42ed4207840e0052773c6050bfa18441bb4c738da61dba23cc47905aa0b5c63944798e2a0a0c773847915321d3a774c6ef0b153b9e38a80cd05053b963088b109dc71d3c770c2d31dbf0b440334edd8e9a1d241698a989db70edc3d64c738e22019c54c8c729db31de46f0451d8f0a14725d6c597169a19b45d64ed786ca206a76ac8811da71f7c6004ed183fe0aca767c6b90d76004a766cecd0b6616d442a4ecd8cc2199c1268ecb8d7233ba6f3c0bf1755015602a8de69bdf01546f74df380aa37ca6fcc0551bf137b602a8dec8a3b015428e4de180aa37826fac0551be9003602a800c951301545444d5f80aa357a54cc05515311a3602a868c97ff01545ff489980aa226254fc055153d2ff602a8bfc99ab015466a4c6d80aa31b263bc05518ed31ae02a8c6a802b015400a401380aa004a00bc055002d2fe602a8bf895bb015456e4bf780aa2fda5cbc055172d30ee02a8c3a908301544204b2d80aa2cb2590c05516412ade02a8ab6944301545104a4b80aa292a52ec05514b9011e02a8046809301540244a4f80aa293a033c05500cd286e02a8a1a942301545084a1f80aa287a6dbc2b90566056c6db4ec980aa32f40098017002a01042934ec78d7a1c7449085fb06e62b02762c6830cc93b0e02a850f0a16019a760c71508c2118c14081a500793afe065813b027a359c38a84869d5f032c75740fb8f5e03ec3dd4b3b8b2e2cea75ec5b10b5e21b275dc5a90b5621b275cc0551abe1d2c75bc231050533b602a801719d92d7e02a85570ab22d7a655c66d19553ad638884010806122a759c0550366352c2ec84011be53ac6385870d19c937de02a8df69d5f359c1408ead845e3aae0a182de9d5308cc1188284825b159c096883c9d4f13d45c94ea580aa284433146db8db21b6a677c055002e33ba61ec1371c6910ce0b18c3c86c70d8c219838a9d47121c245849d06a9145602a85150a32019a750cd410f5d3a7e28584de9d3b199c330824d041920d602a80150026005c41a4e978cc23a5c3324e9b8e161d9c3304e9980aa1adc63586650ede3a5e2da8e95849608326efc0551bbe1d22749c14104fd339602a834f19ca17542ec88e9080608c40334d838e36360a5e6cbcd09313406389871102c23402748c42306420f52747c01d079e083a746c0550796019c284810909b53a2e38d861d0bf93a2636987749c6b056471a4829827205d2280c597169a19b45c986ad0b7e0cd4097821d0f321e444148a050a7e151c2804e878c2217f2742c10f05713a0e35289829d0318c46ea47958f2a02ea73fc045075939f60e181a09cf7154c73cc6c30ed939de12d86fc9ceb20445c04e7382be02da738c66b08621bda737c4f50a722ddc22688831102221c4088af7152a20cc5c08b6309221cd439c8db3067204ac1b58679107939b620d8cf49cd70bc4132828e9cd3037403d4e678e6a39965658afc9cc708841304e61941a2b2c5c64e5f839207a2726c3371c99397641188810eb92e7e5cf8b929cb70d943528a269cb32e3472bcacb17f5314e2cb8c529cab0f4c1bb4e5386ca19b45134e51866e393e1b28e4d8c12289a725c44d1665392631684a90751391e1328e3c9c8b09944ba4e4387ea0f5a720c5310acd38fe2268e3d805a1cd271dc15f05f938e627084d9026e046271bc0610a5938d6056811895c701540098ae2985b30b44d984ef13810e5e1c98397080938ce10282b29c630b7427084d9026e0ffc2964e2f827e0b82716c055002a005c009887e9c2f0ebc1d883f906b1384619683ae9bab01140f54dd184a232f602a8cbc995718246554c558c123752301c63718a917fe02a813300cd149e30185fe8a47148c03185269a831c146e84cab8b2a385a503c039140d322645c8caa86db1a546a0431386260db218ac315191131a62168c6896bb16745ae4dd98d823762457c71b115d31be2d88c6e9bf716d46fd4db58d8e36d219dc3110675062610d8188999b092466645c98b9238426dcc18d1b7135162d68d449c57015400a8013002e2182588cb111c5301540098017002a2342560c055158132f600a8cbc9c4f26f466989f69c4714dc2484b3d84ea1c5a561c169167924e65618db2925b14cc2748566922328cc26c45e38ce61eb2049c88d0565023e24c8a79159101e600c80ce80ef204458140758bc62d6a02ac939122201e403b807519e6015449686290126023c7114e2581960a024ffc37713fd388e0d981ec9c3b1c7438b4e198c1a17f2618c60f12831c6c397405580aa250449c877b186137562ca8e189863244402a894112721c645d84195832a07525e4c18d03712eae2528486975302e41424b7d8416198a592c0cb050524c6407883912612c3625280cb188d24f631983b2926330c42364929858e)) (q (ReplayFast.packedGroup 6 0x21dc5c64fb193de1a944f44f9b9f1a1bf439387889e970e4422f8f3902b63e2c7a585570ed61d8c2a78f8d1e3a005c0098f9b02313e361cd83f908913d2e1c88f3902b63e2c22f84d907e60c6c7c6457b8de218c40dd82db04690e461c882dd1f623d2c3a487630af63e3c1814d7b8c3a1c6c6bd4fb1837e0e442bd8fb105ba3e3c7ad862d0c5e0d5c1ad8465002e0c7c03284df09b210b4156872104c21bf27d8cfb105ba3e3c1718fb51f723ef60098cec9f6b0b7451c84d908ca21b27d8c2dd1f1e3eec00b801306ae3dae3168cec8af70e4416e8f8f037e0b8c12982f9049609147d484df09b2045c151810f055a01f43a7831f1eb60cb42bd833f00ce08d40cf862d0c2e18c47b5457b8c0e1bf439087890aea15ec7d886191eed3ec60258b319c0a250a390c7210e2d0e4616e8f8f037e3ec41c8830505ba3e3c7dd88d91f6a13721c8c2dd1f1e0e44303830505ba3eec19688d916613eee2ab84d91edb1194233807e96633db426f84dd002e004c5608e2d0e22112c386876b0a9e007c6a3886910be181427a8b310c05236600b801311b20d627dcc52f0a9a27d43ac8881152a26ec4ef89ed13e63a9c4ea4fb79b7e1d3a7dac7630e913ec616e81bf1f523ec426c4f8b814e3e2a7d9c7e30e113ec612282531eb61bf43b182fe9f531194233807c9f3f31644fb4f9d86ae0d6c00d88d89eb70e6c1fc835a91eb0fe437e45f580c6019416f439187220c641ab41bf8bea06fc7d180151f3a3d6c7cf88f49eb716ac2e88f9891eb3e742fa81bf1f46005417c8f3905461d3c22f8a3309b214bc13a824504a60b8c1968fa91eb623d4303862f1f5f25c44c4875912d2220c41d8f7891eb007447a8faa9f5b06a411a4fab8c5a1bf41fc835491eb1c8447a4fa99f3a06fc79c82a30e9e17d47d1801505f20b8c19686071eee3e742fa81bf1f4600542d88f9905f23ce4151874f08be28cc26c819f0a5e0b8c3038fa793e63e964ef89f513da1d6456d8b3a9f3b17d40df8fa3002a092c129845f1f3a16ac1a783510cc628cc26c801505fe091412987630a9e112437e4fa382c6056c5974fa1907617027cecf9d1f3f16d47cb4f9d810206fc22f801d00323ce408c8f8b1f37018c7c6cf8706a906fe2fa801d1f1a06fc2d585d11f32005408a816309ba28cc1e58f849f3309d41278f95840a06727c9c2f905f600520dfcf8d0bea0074196835905ba0d5c03283911f26185c3168163002a0be41028ac104ea3e545708f99033a18c40df4f998e221d3c15184de9f2b181c1718dfb1eed3e4e6fd82e31e96137426c81150e1a005412982f918de18b47ca4f8d8bea3e343118f929f2f094c12586629f2717d47c6839b003a0d6416e8f8f00c63e4c17f4f958c0e3dda7b5cf570a5e181c7b585c1106e2a0c3ac89729ed73dac4f14f938032046426e80151f23091412987630df93e3600e835706a616ac2e8806307e63e347c7c16302b613727c6c019002a2b0408c824b09be1c540ce4f8b826604622fac5f51f13021404182fc9f0f0e7c2434f858c460d4a2f4c59d0bd13e0e4dc859d136d3dbe226898c9e9b3d344da4f6d8aae13722fac08504ea17d445b82af1eda16ac2e886250c1a3d627b6c01d1ede18b41aa83f31ed93e064b98f811eae20ec5c385c11ef93e0644187589eff20ec5c38f791efb27744ed89a51ef70d945ae4f798c06260a7b7c5f5116e0a8c3a782e3065a181c7b78f7b084a37ec4fa8f790c323dd27bcc5f5116e0a8c7bd84251bf63dbc2a6841f085a1d3c042801d065a181c7b3806506aa185c7bc4f7b8bea22dc1518f6f08be007430384d907860f441aa8617065a3de63a782e31eef27d47bac9ed13be279c4f98da315b6180a7b5cf571ed6190632089ec9ee7277435289da9edf22dc087845f010600742ab8f490786106c1aa839f07463dbc7b8c77f0b0d3dbe0338177090e381467d81a91bf117d604280831ede0c0c31185570d8617d27b7c01d05ba3db67a48f629ed71d5c441883b1ed317044ef4f498aae1b0c7a44f6784c23d963c486fc9ec702147b0c08306053d7e4fb853913ad3d7629c89d09eb716c45294f5983a606727abcaf313ba16744ed4f5593b235f44df4f538a7227527a8c539139d3d3e38f87169e9b13d44e74f4b89ba0a8c3a745f58ba216ac13a801d06a60fcc1fc84dd085e0abc1bc85f503392b1e38e8ac69e93136422f835906ae0fe41c8842e9e8f0b4c0334f4587320fe41a94f43821e04fc15c4f4180ce0f2c6354f3f84de198c3428c3b1d0b37dc7424159849e0c0a056c159015a038a1c2c365089a0e143fc87be9e7b09dc15d4b7388ca2dca79dc84f10853c6600a8f189e73117c45b8a3309bd3cde37e86f70482088431282609e6b1c2c6358c3b1a3d397e0d28e5e9627111c5894f338c4a3aca798c6c70ee93cbe38b827104e60102796c71305013cae0d38a5a9e5306bc14247a78f4e008a42bc0fd10ad3c9e3bc8ef29dcb16947724f259a720a62791c78d0f92040a6d4c6c51b51033e24488e9019d362635e8d889e430f4c3304f1b9e2e3c6a78fcdd10c013c7612286fc9e37058c21682531e33004c00b886a9e2f10b40b1825300293c5637f86f7045a09823e9c7d30f5d3c4e1e98e9c99972a6c14c84e319953c46033835109053c3e54a8c189e1b128428a84869e1706b414048d58096) (q (ReplayFast.packedGroup 6 0x1c4c2da8b8e8dc7080c38b86630dc60a7a7fecec304de37dc78d822303520ae47fdc11710d9299e7fd8625060a06fc5338e3b05f63fec1a7804b0a06143c0bb84811ff13fee0df8e3b0a060c1428782fb02ee120453383ff06aa0e8c7fd48598aae1b3442c4ffb8c623fe607b89429e3709bc78d4ae382be2b8a71dc1bf19af335c58e429f85560a7c11a4a6788f6299a182c30505fd15ee38f8ff6860b0c142bd85c7037e3fe43108e3a9ff313343b586609c7726140df8305072238ec761848108be15ec2e383051f2e174435b8663044a0a0c3878ff705f90e4623283909fef1c5c2af827300f50e4600d83d307210c1618282fe915714240334305860a22ac0b1854f0ec6155c00b8ff59f1a3c72182cff5037e38ec281830511553fd60df8e3b0a0622ac2ab8f8d0ec6058c78e82fc9fe711344de4fd580fa3ef2455c1bf1156006c2328fd49fe326e47f889be94eb204453a4ff19b4626da7f4c14102860a0a455c8ab05fd3f96129876c915706fc2bd85c71c76117c7dc85030ba23f944558f8c9fcb3b0c286850f08be3ee417e808504a6092c1228a330dfa08d4270876105b6239408c4e3b8af606fc66bc6230061236621680168af723640df857b099a335c0b182fc8af715ec17f4b8f816e01ea2bdc1bf11b22e3c1cd83a3073e0ffc35b8a0106b212042868ec30c6215ec17e8e3b02aa3f8e07789428af718c435b824b048a3e5c37e85b500fa231c2bd4fd79536264a5c7c3ff171e0d6a182c16306093c761298f1c971f117c690835500360e4246cc2ff037e236428183ff171e058c3b1876b0aae3e347eb8f1d002e3f7e31683549faf1dac3b18f1d16bd2e3e46c845f037e2e3c00d8fd586360e425c7c8d908be3ee40df83ff06aa2e3c17e4391872213827dcc08302b63e8e51984e0971f06fc46c839b0a1e117c042808104a6091451984e102322e3c30b80b4971f1d8437e48d9837e0ffc16e8b1d1c42006c232839111b2141c2708163171e0c162b0808506093dae0428560971f119400e801b0ec61da43a58d5f171d347e41f8a8b14eb2e044dd48d9837e0ffc1ad8b1d1eb60b7417188d914ea058c68f80170c5a3ee268fc24504a602140b185610ae21bf253ac1bf05ba2c7400d839108ca138246cc01b0722119427081630ec61dac2ab8f1d002d0e4609b815b023106fe0df839111b2347c2e385d11f2e29d41a48fa31faa3f7403f8f6a9fab3bec59782030546198c371823494eb0e4468f85c71f2e23640df8a7502c63f747ea8627068621b27eaca7502c623641c88d1f0b8e3e5c0df8fd91fc610b400b8f6b8c423f5253ac3911a3e23647eb8a749e3737dc1414d1f9fd23f947d188d91ed6347c7ee8391037e181c78d83411fbd3c6e7d18fdd0a5e117c1718d211fc6137c351842d1e360abc00b866710ce164c2d68e2b1fdf1d747f6c8831fd72e1c5754fe99fca3e8c46c8f6b1a3e3f741c881bf0ed628047f18fdf1a41347e46c8391037e094c1258f971a3e3f8c38981170796348415c8df70c5a26127b5cfe51f46117c46c8391037e2dcc51c84d900fa01fc7b58d209fcf1adc3314fe591b20e440df82dd1f1e387c53a8d1f1fc610b400b8fdf06ad3f8e33086650e220abc26f4d1f84a6280403e4a7589b2137438882af0ccd236646c8d1f1f460e442e38f9714ea0c127eac01310d929d668f8fa3072223642e38f97037e29d463487630ed6153c3318f8d041a088437e4a759f2e2cbc53a811900c23a5433186b70609347e1c888d90b8e3e5c0df8fd502c631a400b8d1e9fab0e4446c85c7037e2dcc68fc6231a3d29d62338a7500253e460ad807b08ce136a68fcfd91faa0d4a46ccf91037e0e4446c8fa3060a06fc1c888d91f463e4422f8a0f002e004c7f0876b1a3e3f7e316886c9a3f347c7ef83549fc3117c26c84db1a423e2c7c34f91837e0e4446c8fa308be094c66b8d1f073e0e6c2438f8b165e3e4417f48d985ba3e3c66b88d91eda1364634842d1c423f7e0328e9691b30b7446c801709be0d643888fd580ca3a7266bc25318fa3a5a1c8c3910c42335a7c0cb891b45335e0df83910ba2335c7ea8f809fb728e47e084d89f033f6c7c083029fab021412582451f5228cc70f84df00fa0a8c08783471fa93f7600984251c3f119c70f4fdb85f22d7c17c8f8114723f047dd8cec973309cc5cc4fd987e60c6c1a94fd787e60c6c7c24d379a6e2e0266bccd705fd3f5611a80669fa727d44f689ab13ce3f466d183651f8f2e245ae4cd799ae1dac7c085570a9e3e343b18f1d05f93e9e232846710d93e060418a331f1d3d2e2ce8c871b45335e0df8cd708ca119c7d4807b05f9335e26d84d902b622ac51943918722117c7a581bf1e72045c7e084d90a5e0a8c3a782ad021e0abc7d182e3065a3f1c1818d8702b2091403e831906820d1418f8067046a3e9c66b819f0c0e18bc7c04fcb8d4a1d727d0cfa111053e9e2978607033e3e9a7e3c45f09b20be47dd8769002e1c5c2db861516bd3f06519831b00fd3a0e74189809e970e447d18f4b060a094c7e08fcb048a3f1a7e7c9df13da27cc4d589e71cb719b472d4fcd93c627dc4d78c5d1c3627aa7e5cf4b07223e8c18280850ac23f027e4cd2109b13f0e7e184869f8f3f1479c8f8b1a613f162b985750df93f0e7c58f389f830e4422f808512213efe18c83769f6b) (ReplayFast.packedGroup 6 0x1f4e3e981a0814b38a463788d0807b029401e501789ea2742809c661049a199a808cbfb1329400e3678c7c9f37068c0ce4f6b8d9e07f43314f31822601ea77fc71d1e612fd636981cb0c092fc63ba830509b121560d7827c8af71134696439b97e23ce45fa8486860b109c51940b3844a0a0a054c0b301520c143f388550af638ec318806300ca0fcc1ab8ff509be406c67f8c5b03f2324c7678575073532be1788afd195e0a6a42ac71108be324c16e89048af702cc80c80a9060a1f9c649874f0dbe1e142bd834b1abe25722bdc30506b20b7403284d919fe0e6e7b58efe815302cc05487110e2a117c1ac835705ba019431886671d3a06344ae85f504f9081e2da82070cc502a605480b30af60ffc58e84811d863e8c1aa8e3b0736185c42a80811f36400c32c865d12ba3fdc7ac870f11853d6613881a91eb1400e7e2807b022613840b0895d04e602da7e2c5b50402199a7cdc7890dfa0884114822b0cc61c4c141895c90ab1e247cd86bb1d9e1ae400a88549f371bf4110825b0cca0f447a7457b815202cc2bd8e3b0c62018c03283f306ae3fd426f901b19fe316c00c8ecf0cca0834243808504ba3f147cd4ecb8212044c80b80668af702a405990190c2e3b2c8018cff0cb215ec4ae50039d9602cc80c839b073e02a4801834b203a121a801c08106b20b7403284d90aa23d9a765c0b320061aec7678ecaa00702cc80c861701520e7c0df90110696121c80d83d1203e16d432f90031e9e0744033825b04a940464f9835905ba018c26c84df0cc214bc07c8bd70b2616d480989f51c8a2bf444188810f7a40447b7501da03a257280fc663040e407c0fe8f4ea03f019c10680c300f9407606680c500ce331442a501b89b22fd426f50199a4218d442cc6b5102d02a605980a907fe34cc1aa839b10b21adc58e8ec31c7640642ac84cd18fa3d3a80cc0b307fe34cc1aa839b10b206fc35b8b1d1d86331471d84811b261dcc385870f120a198c26981fd1e9e01ec05b80dd12853d3e0098cee81533d3c318839b073e02cc35b80a90e16198433183cb05ba121c80c875f0dfa0904731501989b63f842ff80a7202f331403d40a99e9e0e7c31881bf01661adc3b790170e26241433182dd0332121c0548854a02f06fc0598d930ab23d3c318839f0e2e16d44c29013202b121c70180c510c5404e1ac82dd00ca17d426f81b9200f3e2c141500380c60d6424380c912853d3e05986b71a420d5433084df07ce1c4c7c585f504fe26125c1c9e9166e26b2059c0b308be231e7fe83568427274c7bb8ac88167400c1829013118e0e7c803835905ba137c0318c5b0c2e2e0c05982131e9d401e79c81f917eb05747c548c7a0060c1480982131a420d541ab84df00c61d3c62d8bf5118e186438f80b495b70cb456d4fef935a27a47e18fee95b714bc30389f51332277c4f689f30cda2fec56d8c20a007401c109832d0c0e400c19686071a420d541ab89f500c63a7c62d80a70166405430c8b30a02b006403281b912ba17d41414c5385e2314a44bc0f7118e225a7cfc9e313e227dc7cf8a031725314e4c98c53132d404e26c8bf105b940463ef82c11801403e1748992a00f084c19686071fea400e30b8b3113e93fd6690835507fe13627e1c2e913353dde1748996966326641788f76842706fc109870d08be364c1ac83570ab2153c031839f074618c40bb8b308427084c3f383058a1a2c72109c305073e0e6c7e18631074606fc1094fd7802604627e1c54f0efe161c7d1c5031639084e10986071fae15642ab8a3313e60cb47fa8fa31f853fd658e835909be018c7c588a71ff13f5e4f9832d0c0e38c45f88fa389c60a7c43a883b0dc71b8c4ef4bf189b23f840418a328dc7180c4f641978b6e066c00a81970d8a1dbc37882548be319b43018a371f6a2662182c1bf042634841aa83570c6a018c1fc83ff1d3e3d241f384d90232004c362825d0dfa1d7c05a42138c2e1c7435e8d2106aa0d5c3b7877500c6019474f86f10ab2155c08c8bd70032004c10982550be21c5a14fcfd70e722e4c5f841bf8dc6188418286e32006119418f81bf201e3b0c28188d914ce0c6418d8fa3060618bc1228ff50e423ffc14f4fa385f23e8c8038a4d0842005a807c6e3037e0ffc806c62d06b540262a6842ea0071b8c0df83ff1fbd3ffe1378ffe9fbf18847ef46e38dc60c1423288d914ce400c2e881bf20122884168900b16ca0c0a805c24b048a08d2804d0030c1a06fc1ff83050dc60c6c18c846511b2299c1a4900906860b8c3038fd2a013119417c8fa3002e107c22084e1026e14b246cc31f063611943338f9714020abc270816311b1401e17c8557002d400e371831f06360c140df90031d8640140df90030a1a0c14371831b0632140c761834108ca299c80387891fea0c0a803c46505f23e8c00b86f30dde107c56384e10c6a0abc1518235035e2612802c2030ccd400e0df83ff20030d6c7fec63112dd3ee621780169f470be417d80170aae1b0c21746e3837e0ffc3718e3b8c4a18c41aa4a6782c63ee2371c1bf1c7614341828ffd0ba218342e3850314ce3b0c22f87891fea0c0c38f8083022a058c3718fa29feb02147fa4ffd837e0ffc1aa86170736299c71d8ec30a1a1204281845f060a1e2478e8ffd0e3e0c0c0af811502c63ee45c787170dc63ffe13a81ba971f))))) (q (q (q (ReplayFast.packedGroup 6 0xcb430386210c5a18bc30a897112d625fc4c4897713063a0c7294fd58aea065c7ea900989b20fcc7ef4fd5837e02a47ea85750c4202a43168d211c3e02d403f807d032e33fc6794fd59bf6135c0c84bdb8e26135c5ed4c0d84ea30327e9c13f016d3eae13b886c9f4b137c7b3c2a90ccd064613a81909e93156413b81171b0a3f726f8c6b71be13b367e789f49d7b278c4f8905713ed352615e8cec99df11346504ced93da27cc82b89de99af14bc82389f49823136426d83f3021e019a524c1150575231e168874e8aeb02d44c244d58b622cf20f1c1ff0339065e22f819720a618840cbc45f032e231a0ecc1d904a9065e306846710da02a40cb839f08be3f640df8dfb0c0e117c52484b0832f18342e884670c46065c0f1886d0152117c7ec835307f201940318379016a06fc17090510e2a1c4415a8c1d09aa3e542c386df20110d5e427864883c7119c436845f0c463f6405486071bf6415422f86231fb21c54676419788ce21b422f80a90c463f643038dfb0fce3f4a0c8c20b057502d605481bf04de02d40c883ff09023b0c6fb8c111e35064605a845f015209bc0f18357032e0e7c23f872506aa0a0438b8065032218bc0dc419783c6185405a845f090e03142ba80a903c60d5c0df862d1a423fd40cb890903c60cb405480b515c2117c1ab85751c0606fc3168ff51a42065c6fd862f06aa019467f826f0c0e1584042842d19ae066c15982bd12d2255482b897099af18bc137872104c23eaa0cbc45f19fe121c0628e0304de1c642ab871710c61c646fd81968aeb02d40f1849f1a62033422f904901520d5c316835507f21e1c6a441e3815202d422f81e3073e11fc66b8d2106aa3fd470f806507f215d4677886d08be33fc570826f0b621c5c70e85f30ac202144fe8f6699df09bc6774575816a117c0f1839f015211fc66b8ff506aa0fe46908cff15c209bc3038ebd0a9e186480c89f51186153c29785b10aea067c4f982eb1f493af605a80a903c60e7c23f8cd704de348470f8cef8c6a27f44364cd78ba20f9e1a88f1a83c702a457080b508be06fc24380cd018a0f9c0f1860d19de34841aa8ff519fe01941fc8ebd0c3209bc38b8e1d0be63b342b041e3816a117c24380c510da02a405a845f037e380c24380cd018a0d5c66b83f30696012431a8cff03c637ec7a48fd49f47181c7d14cd784de335a1f3c0b508be121c06280cd1c0602a40df835720c2185c69083551fea33fc1fc886d0a9a0f9c3788d48a0c3117c2438357018a380c8308d210c6a01247fa8cff0a9a21b40f1c1a5002a071c12e81e2a0c3117c24380c5019a33be137834b19af37dc03382b303fe21b21abc5d106a237e205accd7016a0e7c6778356949341847e945758a9a15d452450618a9e364c38684d8816b33bc1ab862d016931c627a89b8816b33bc1ab861701690f9e13785b1002a07341028255057617cc26a8716816b33bc05481bf016a181c1f38c70a0af180c5018b4c98e3387c638886c9d9b02147b34c7195c237ec1968f74949300547ca8c7104861bf21f3ccef037e02a405a8607065a2b8470f8ecd10da37ec7ab8f5b04de3d241f38a4909b217040cf90570e16065a2e0c9df0b82347c4dd89f309ea275282bc0150d8a09bc7ca82430dfa1d7c38b4ecd99de02a45708f5b06ae06fc05a8e1f065a181c82886311ee23b347bac9f505d63dd2828c1150aa21372677c6210ba232e46774f959f2a0052677c0a9037e02d413786070c4633b4677905120ab27d481d9046a0a3387c6fd886c99df02a413781bf016a188c1a9806319da0fe403286250b8e33bc7eac6071fa73e8c4fa4fa784de0a027d1c2eb1fa533be70f8f41120a404c35c902f19dd33b61f3862306a60fe42e885c70152387c0df8a490e2e13643b285570ebe3f5437e8f37002a090c0ce4a498e1a3e9c6c9855709aa29246764f718a9e3dc262dc6b71e8102d613783f305ba37dc2e882b315523c6c08b85ff040607fc7e040a9815218547d180a920aa117c82890570c5a3f7c690806300ca0ffc82f872509b2137c67f8c5b0ac2006405a80850d7241825f7c08517dd417682e903304262bf43528f5ca0c30834332505f88be406c243505b8e1e416c117827ea0bb25c4441883b12da180c4b44fa38152415424f8d3120a23e8c22f862d1a42406a82dc70f0501416622f901b1e7228cc0418f8aa0af06fc054905520a2117c38c862d1fbe1dec6c98d2100c63a7c3b785590aae1b147eb505581524144829c62d06ad414631080a8a02f26dc80b89e8a09f1c5426f8cff17ad003e38c877d001d2f1e4ea89ab13ea40ec5e38ac89caf395c54d4b2996522a6a826c73920970b044ba50498942380a822c4dd208a0462823c9e713da26ac4dd86a50b3a193a821c75920863dda822c46709b1410e352903ca07340e44fa50418e1a33fa81fc99b132213d44c6503d85d2265281dcf5313e940e64cc82f11fa540de22689bea06b3cdc3315033941a2d6c4c850318aa22cbc76581510dbe1b842c6502f8aa213740a8858c9b2f0f446cb4d9587a23652816c3d10a9a1362815c4db09be155c51950298212019a1f3c559010606fc6c9870d07ce136c1f98a330d6e3b2a813c013021a3dae7b58066a04b04c4076502384ca206a810c9b7166e267a80fc56b124d3f562ab8fd4815302a480ec62512dd) (ReplayFast.packedGroup 6 0x132e76184810c5e3f7c50c822504460a144ae427985a2290a069c56f016a132c2838513144209e453a8f85099e0ffc0df80d28adf02d4265850714423e142ab85590ef23e3400b86c51ced034e800801b0c0e0d0c312860d0962229c81c804b05a22aa40698ff8899702d41ff8279099614b40a1814114ea133c27181bf065a181c2b7835b0c2e27cc4ef8d1f0be22aa47bc456f8ba20a144c244cb816a0ffc28480670ade15c47c28ebd14ea138c196860704b61bf435184cb0aea153c29789f31f3e1d544408a95053d15d613c80b507fe132c1ad86311f0a3af42b8856f0a12019c12d86fd0d82093453a84cf037e0cb43038d4d056e0b2c5e044cb816a0ffc28480671f0a3af412d85710ade1bf41a186c10d4629d42a7852f0c0e15d44fa427994ea02d42868d951f0a0d242818ec30902143c23d8341063e0c6400e801b0996138c196860715b6155c5af8f8d0d8a096c37e88a70ebe1c5c13c88fd1d9a0af40788ced0c32250a766c25b0c0e3b343028249046a067c4f989ed13be0a7c5018b3a9d9b3ca431a4adb86922b6a6cac1bf016a133c761850d1f0a0d2428184810a1e11ec1a08a7500360cb430388fd1b2a2d7c0fd88a7056e0af4766861919d93b360258fe29b2b3e140df80b5099e0ffc6f7850d06820d2453a831f0632007429784e3065a181c4fa8d9501023b3430c8635039e181435189f313da2e7c4ef4d95816a140c2868ec30ac2365411587891da13656216841f016a14340df84cf1d860adc1108f6494eb3e1418f80b5099a0cb45008d9520261a8c00b900914e940be482874a94eb156429784e313ea1d5453a8882a0133e1405a84cd063e404c6ca80170ab2143450c8ec304460894101848114021a8c29784e3050a3f364f9904d10de2a0c3aa89f49f0b02d40df80a907fe3f347c283589f9b133c76185031ffe353413b8fcc9fff09d40ff82ba9f9b01f45af890884b338cc13a886c816b02d4232831b04b21362782c99b135a27a44eb89bd06ca14e41328f049f5f1e1c8174f9d894e380a7bec49f1dd13dd606888c285173d5c1454ebd8a9a154400b4c7184de1c5a5a1cc7113a50a2e41d8b870b7a3df212cc25916860a2a47ac7191d790a2e05a831b11ea0964316862f0c420074145835b00c601942fa904f03720e6e13e895c851706fc05a831b04b20c7c0cb828b11ea18543178621065a181c1cd87270e4a301475ec5570ab21dbc3628016980b41747ff439b84b202d4232831b063e065c47a8621073523d612c8b4304b2188431688f506b6019405a8465063633fc60284df021e0c7c0cb828b037e0cb430a862f0c4200743038561010a083c7ba8faf04de1c8247ac0b50636119426f810f068a019c18f825919fe30140cb828b0c5e06fc19688f512e530162ab8a27002d23d63a886150c5e18b4310852f0c0e15842c8826f1bee1c8415982211da116464b88f7f0af3220c57e428b84b21e1c3a480b504b20a2c18d84650aa218b431085791f3a137a2bcc49f20bd0a2e05a85510a9a005c12c87870636119426f810f11ea06fc007831f202618543108f570c5e18b4297801d065a181c2c88579180a0d6c0328faf04de0acc46182bd01723af44b1844d08e220345418a6910b61d641458cc09f5f0b841598bc19eae098c4b889691ef2258c5e08836980b1e1c196834500ce096c37e86a302ea41244b88fcd1efe301261fc70f0565164618d846509be043c00786150aa2153400b87870c5e1884297831f065a181c61f8f5b0b221c9438b826f12e60bac7d74c3f8f0e1854317801d093e0d142c8806703a21bcc3708c3e84b302d418d846504b21362803c59713dd3ede6df90069dd33ba42c44259816a0c6c232801b04b2402426f8cff1f6d3b7e5418a691dbe26bc4f59037166d31ce38e8c72a01302d418d831f032e096480e90088be317c44f65009865a181c4cc89f313da277c3368fb5146e30827ffc99d13ee0b0475e4feb89ea395a76fd0430ea9335e3a783451dbd096612c8ae113092fd682389a8854f1c745fa4259816a119418d84df021e0c7c0cb8cd70a9e33fc2ab80171f1a415418c801b037e1b1445382590c2e186438e8605049202b41538e1d0962012c13780d31fc50a9e30c8a970636119426f810f063e0d1403385c1054e38722e0cfff1df9096682a831f065a181c7ab82590b82067c7f5833f13e6277c4f689e7135626ec80489d49fd71b1403381fb04b61bf4830823484b34154362831f06820d1431a806704b21bf47f590618ebe0a9c38b5055868e019c0fd85d10d8a096c37e82350ebe0a9c71950539bee0aca7ffcfff0565411e4dc89e52033113459b50098cda31527f5c1fb03b208d27b2c54d1ec9335e66b8fd58c3225ba7bac01704c23b4247ac24111e9335e05a831b063e065c303832d19ae3dd2768c41f085a1bf2729cd49056523d60fd824d11ea019a66bc60706860d243068cd68aeb1d544f689ab13ce220c2ce8fea832f119467f8d972026005a05ac575032e40242ba8b43016938ce2e38716944f1c643bd8bd8816b3f5405480b5032e15d45138cb509be043c6258fde944f3f542ba8197015202d40df874f144e3f6c60882751da1289e1968cb51c3e33fc7298557144e09d47198014944f21a443f86070c4218b430a877b10be219c4308c410cda0d943518a269ca7)) (q (ReplayFast.packedGroup 6 0x1e34598875699bf080c5a581a310d91e6e7ff806719be1e6c4364f918a5e3e4481d4fdf9fbe1382836c45f0905171616581af0995140654a883908be11ac297866d1a66171435286ab125e23dc28089a6a0d722ac8364cdf8c6241aa3d8c70708a61f3c0bf81810ac61d4c358829d052e1ec40918cdea0d316d45e6906900292ea60cf8ba89e2700742d98f128f37119c3cd506ba0d61b7c370906d8b0e16340b984b6a0d716d45e68271034a18c4103816f1dd212dc0638280a0d31aec1034b7f8b660f4c1958b7f18d540c622f80650a062a345b990311f163a8a0d1c1a3040208d2833c1af08ce136c81680a70226004c76781fd1e5a198a832c5b307a62242831ca9b13293d9608788ab1eca04ec2c65061879637ea739c01f09ea21ca68fc2771a3e39cc009505f8b660f4c5e68bcf01a541767498066a0ab043c2704e8584de3a1403344d18e2213448024f91816a3e447ffc4451ffd3e467c881df1bf1414e165825f20a53e46137902f1bee414c03388ab021e2dcc15c820b04963e441815053840606bc11a4f2198ee21b42d98f2098ef16d413a8c76a09f09dc68f42ef85da0bba7fdc4370acd3f7e6fd8ffa969f19dc7ef8a03169d3bee7618efa9f5b08047d64f879d86117c5ea80cd1f0d411e5ea8066a0871a141e584430696142c202491989c6288423785690ace085c48c500d888610127a3d00d18723d1a81ccd5f0e9d326e6928c9aa05f37dc137900d856a0acc0879000a0131a1405a8ffe925319e449448a38b66228a800c20300cd3ffe34283cb0a0a10127fcca211df12d462838b509fc70f2c2024b3589f22cd25c5c607065a2e2c0544bc984462f22177cd2905dd3f7e19c86770b793f762098d72994f1d54440884f152a220c41d8b9f1676180c5a68a5107d608740978411194e35ca7e7c1511f9b04c40ba4fb98a06376a699c84f152a2e4c6998a509f5703146bb4cf79f5606d45108cf69f5708bc34485a7035a357c1e58e9c9f3f020c2a88b389f1b21444424f8589c204dc3464f7b894a27ee22f89fa9adb04dc27044398cd610e268ecebd1d8634725eac45f019a35b23cdc10d09b50e263cd880b071110e63f08883052e1d5c0f78bd487130e241c583e508713da62e780a89ecb3be426e87150cae0ae27adc22705653b3617589f49d7b3b0c5974e77935a394e4cf84f5134538ee7ee8a389c6f043c16e45f18be23eea719c5571cf138861b289ac969709dc5a54d9595c206d45104acd959a1d5a6b6cec309150d66137811706b228e26a4c46509b6136408783c700cd34ce27183b509b1347e08b8a391a9a0ad42708ec31156050c1fa852c837f22340df81b6980b1c5415d4bcf8d7635b2455c50511552f361e886b90cc12f06241848b019612e2598c6b10f6d2b6e137845f0032045c51c80c506b2142c0da8f1a9487353476148f5845e3b0a371c6a5179d17c61e6807e8b830f3400b439f80ca38da1acc4e107ea37dc18fcaa90572092c10742dd845e0b8210ac1b51bf106fe11782b6816b02a430a80b481a7119400b811509c102d67ea80a981a602a447a80b481a702a42f882dd016a0ffc1ac846501a60e7c270801b0a2606fc08c808114423884271821514320894817421586b2007419686071eae085468f8985001a357c77e819f1ed106fe05485f105ba02d41ff835908ca034c1cf84e1022a2884168835b1eb634cc0df86310e961b7c18f85c0873f02a405a83ff0aea02a42f880b507fe0d64232801b06b60e7c7ad82dd01a638c4270850914861b8c08c81510efe163a53ac6c50ee5290e05a83ff015217c41ac846501a638c428482dd09c2006c1ad839f1eb63884271832d0dc604640a8858f120a181c5988f9e8dc702d41ff80a90be2388416e835908ca034c718850900ce4014271832d0c0e27cc68f86e291eb0ffc2ba45f1816a0ffc0548575203917461788d508b23012c07644cb84de09f2054c0d3037e02a426587191b25132e05480b507fe1884316862f0a061434761848109c606fc1968607099630142e3859112e5171e78d826f0446414a2c8c96912e23dfc2c888750a722e4c4e944cb815202d41ff84ca84b3165457540a984b202d42e8850d1d86120406981bf065a181c6c9870f01520d0431a85c7130a06bc6a482828b8f1adc50040a984b206fc0698d93016a11ec1ff85d10a06120428780a906aa38ec6f783a30b8d174605a8349069e140c0df825908f602a4240850f01a60ffc6c986251bde012c2e3c0ad022a05dc7f1431f83f63ee212cc0b50a1a09642818ec30902138c19686070b8e0d0418f8fcf1f3d0c7e18f831b1402286480286a3044a088c142903b1f99171e05a850d04b23b0c22f80d3037e0cb430380a90b8e174408b886d04ea07fc72945d189c23ffc6a682771f81171e76182030be21c4c2da8ffb1a99096605a850d08be138c0df86070b8e0d3c1a480a90ba217c44f982590e1e0acc15e873910ea2e1c4f389f513563dec4f645f19d86199c2698fff1f5635322e8c3491d86117c1ff81ff04b23fec6f7425984b209dc71945758c4240322b8c2250ccd15be5cd83651799034e06980b507fe06fc7ef856f0ef623d22b7c0b501a618841ff862d06b6140c2868ec30c5e185426781bf065a181c2b78c050a5e138c6a6826f0b223e7a2b7c0b501a618841ff862d06b6) (ReplayFast.packedGroup 6 0xd945678289093107660938b5f049609142ab86b708be27cc4f389df0b2a20e454a8b8b171a2a6c33584e31e3a0e9464d41bb8d6e26644f982c10ee61db47f082e30e1630ec33186611f2e316c0f783d30ed2099414b84e30fc621ec39c4179824e27b435b845f13ce277c2ca86070dce02d484388430dde15643b18b5f20d2076431a904302f22f547c38b7f200601f42668faa82f31b9c2ac9069016a0b6c0dd906f032e05e20ecc6f10dce181c31889ab06ca2b3c0e0825503fa3b0c78981d88ddf049c4ef89ed210e210c37389d5133227cc16089e70b2a24dc47f88c10c0e1bbc6f881ef05ca09944b782970c621f843f189ab10761ef443d8365066a115c22c8b8d1a4a2b3c33c8ca70f191bbe4f686e7024e02d437786b71d3625bc4f683911d8633144368985035e09cc06282809d37065c7f18e9aa11306bc46150878dce02d437786b7133227cc54a8a9b09c6065c7f190870ab21d8c5af906912de076637786e7016a3f8c22f863117820b6c0ec5087832e02d435b8e9b9d362cba842cd330d461dca750c3691d41022649780891235192e00a801710bd180e76c8a210d360b445b244159726180c5a6866d167600a41f582bd025e0874159878d03de1fec32484150c95420e83d89a49487133c52144198d4e1062840c01b07ad41fe51c839f06b141f65a189eea0f7276c80c89b496a31f9c7768b50a0f326544c58f6f166d41de04180850d860bf43b94b679fae005c5b35075a0ea1c345fe50758eda1b5c3f34b41889a2d02628c29f207e3d346288b429fc3143c7f050739b0a1c3c5ec507185f231dc03e4fe188be136c0848fe11df90e961d284829dfb117c26d8f8b0915076603e81d900ce030c6bb41d98de23bf40fe81d882f3410c22f807d1dfa019c08680c3090a051425281789dfb07f477e506f8ab2155c76184cd20063d3a74dcecb1f1635da674cce90aae112262dc06300ca316a674c6b70eda1dcc3858e9b179a33a2833d06720dd065e2d983d3032d2f8e388811717c62d2a837ca210fcd41ae33187130575419e03086b70e163a941128b64a0631c2c5ed8d9297ab01845ea4f879f0e019a74cc70f04fd316e62d8e9900cd228e23288a28ed31c343b4903109b5418617d8f93002e004c00f4e998e160f2c74c505395362642818cecb055e0bf25d5c0c91755402680d8d769fff28442898a1f0e993f1e1018b4a9f471444770874a9f4309240c981d49f23045c03f4f53894a120a5d5c45f17553cee1e58ee09dc728443a74c478956031c0b98c469d5306bc0334e1b91223bea6a3cea91d8533d609c813b04fd337e4a38a9b12b12d3e34d8b4e994f070c3c54c9b8dfa33d43324c7d894a380a5cdc68520c12d463a686e70e9d2cc60ff81a91df9049e09389f483c709d40f14b2d987641a2498c2750571229612582b48f9f26ac281845f13be279c2ca84d9076a191c79d8b9a8f6302e45b1467d83f60aca279c50d165a324c3a48ab7108204d479c8d7688eb005c6a3423998761aec63e4127824e25bc3188fa282ff1f5c11c412782fe25bc318901d0c0e22944ef89ab08ea13cc4cc8127130a1a0c05a90391bbe1bbc7f141278a1a049c4dd44f38d0602d464d8b510d06326c771447592de18c44d589e7114a05fc3d889bb0f9e0b0c5fd8998824f0cdc49b88c10c6e1ccc2718a210a0e085c4ea8bfb110622044438811126220cc23a84f30ad2049c33e47cf8d06417c3e78a211ff228e43888b3110d9326e51084cd099e2d3a5b8ce1f003d2d461e584050dde1d225a7c2d10406401438982b896631d2410586df0cc522960bf8b511ea51f3e12f868320be0b4466f47b18d0602d422f850d165e13643a78b730e9235dc1e586df0bfe3b2c1688f8a8f3714e44d14753914a246c4d486a50eaa329c7e3456398ee117c790886d0d0e30ec1e98ec31ab505fe4b786311356279c80e83650c0e05fc4ef859517ba24dc4608501110614f657b8b87159e346c51f84988a033b343ac4419947e17aa1c5cbfb12e90226046808906ca0e2a161c88315ee40620c0c445201105fe80e896f0c62181c4ef89ab02fe27b40c089bb13ce1a944f989ab0a02210c5cd418193ce27b435289df13e619b419b8e1a82ff26140bf845f0a5e25bc318901d03023b0c5b984d91fea0f2c823418192de14bc0bf8181203a1a1c818903a830314fc77d417f930a2cc44cc89bb13e625bc31889ab203a277c4f3893711fe23042978607097605fc4ea8c9b0976181c4b7901d118223fc49b89e713be18c44d589f313762cc44cc817f13aa14bc0c08f13058505fe19b8595169e13d462a8679083214f443a886f107620445c387dd02fd106619b85951106220441d8811170e1f7c0bfca6502fe11b2161c0b511561e6a0c0cb3113e640ec10b899912de18c44d5901d13be26ec19b89e70b2a24dc47f88c10a5e181c25d8b7110ea21bc41d8811170e1f7419a8a6502fe11b43de84ff04d61f4a0bfc7cf08a205fc0c085630ea61064161814d0f612dc610b89990c6226ac4dd8337126e23043038b7116e6419c5c68d2910da19dc3d9817d198a1f5435181a11f422832598cb311309326e37386e90d0e41ac61d4b31937627cc4b78631135640744ef89e70a5e14fc598866b0dce1ba461d8c551eca2752598cf9112dd14fe34390528a7b14f429f8d251936))) (q (q (ReplayFast.packedGroup 6 0x25744a188458196129c44b42f381521884317896901520bcc422862f0c5a258431789630b2a1e1c3038337089a39144a287bd070a12b443a8431113e4132422c0a90c5e257c054862f0af60bcc316860712c20bc42ca8787108a1a8c4a184ad1efa1cb43858b510a1205cc2c54f7d9a6a16544b18ba9866e2b5c131885b106e20345328ba908e12b5e19b827f04fa02e40cf8ad69ef3062c01f4e539ea2395a3cdce530f36395a57dc2e9109b0d9457d42f3815218b4179884d1cb726344c58991207e3de2426c62f12ce213453fc88114fd21362ca862f1a6a3232179c0a90c4218b445a88f3134a24ac4c989cf1e9a3d4483d881915ee2a54418888317be0bca3a9c2130d4a40ca2bdc0a90c5e25ac2bd884d015218847ab862d0c0e1d4c4fb8fb11ebe3fba3a9c84d015218bc4b980a90c5e25b425d8607015218b42bd86210c5e25a47ab87530d4a3fb481947538f361d4a62ccf5718b2278c7b98f510c9d316619b8c591cb6274c83e8f798a722dda62ccf55150e3162629c9bd131a26e44da89bf1e9219b47304797866e3de22bdc84d015218bc310862d0c0e1e5c629857a8f2f117c2818a8d093e3df43cb848698a73d5c7eb89731f0e25847e18aeb1086211c41c8c531fbe113419b8fab0f693f7e178898c9faf3d5c4b98f8712c221164228aea9f5709944c94f878d4a25b2442cf5715d6210c4238839110a1d5c7f8833718b13e1674189889ee73dcc4f14f4993721a944df484d815218bc310862d0c0e1dec38c8c8b1c661db435186c50dae02d47a4845f03b2138c285850f16ce056c27083b51f0a26544ed89e513d219b4528884d17193e167ab89711e4221d414f4f21970e3c827a4c0a90ef61c643b686210d463d5c317862d0c0e15ec7a4826512bd15ee7ab899513ca15ec4f44f499a6a3c963da88471e432bac4b04e4d86ca19b47264f1388be14345fe4e9b8d3a14443a44ce999d21dca2bdc9db136e269c336833704ca15ea61ec4d9187a138271fc4f51c7d386e13282c1171a0b947924e0f8d3e06ac2ed4aa395461d3a6f8c98d1ede11ba1e6c08300360f3408c84e09b2708bc09a80669adb25fc2ca898099d3140c0ec4cc991563a3426c4ca796e60e7c1e98b731f0a3c4a103c207204e01f262dc50f1d861a3465d82230cc52dfe1e8889096a3286c11282de969305540af80f4945f0f2c5174b419f121dd2054d01d01512cc63bc84f2947f0bec03d891988ce413a43dc5a717991f562d386b70d02316c67490348f4f05440988fd68f2f05447c546ef8786019a2b1c3f509c105e635b868102f107665978d7702b63e2a0bcc5a71f2e198c6dc85da8153049c0bc860301510686510869b1bc502a6093817903b22d7c2b182f90a9e14bc4f989e713be261413781a108be1bbc05484010d4237dc33e41a193aa26ec27a8b770341158e2b186e71876043c839456384121b1417c8bcf206219921b1cb5f0d8a0be42b18f4904ee290a0ecc12702f227cc4f389df03b2364c386904f06c61b9c3bf86df016a275479089ed0dde26ec27a87d4882b20e454a884f08291bbe4f689f302f2277c377898517823dec4ab46ef8c0e1bba0ecc12702f227cc4ef82f905f63ef436181d91c6635bc385870f0f4e26ec3e789ed130a1f542718a390f2e136a3eac66d13ce392c0d047cf87a206ec6b68a0e8f4f049c17c82fb1f7a1da43d3479789b217c408782a307861e5c03347a793da049c17c82fb1f7a27cc4ef86070dde28e459784d90be2043c15183c300ce26143cbc1a904f91da61e88e1a83b3049c0bc82f905f63ef44f989e713be1b9c3bf89d50ed226ec0ec89ed0cda31540d041d9979a1c440ec4769824e05e44f989df05f20bec7de86e708be07644f686070dde28e459784d90be2043c15183c300ce2cc44c246ef89c6142c5c988751076261459d819f1bf107661e8905f1fbd05e609381790ef213cc4dd844d1332279c4ef8595126e230430386ef03b214bc2a78b5f13aa36a413287690d06419a0ecc77909e626ec2268e0f03b11bbe09381790ef213cc4dd844d1332279c4ef8595126e230430382650dde14bc2a78b5f0ed62754378876993da1ef442d881b106220dc406836506d62d244c2891916a11bc61258ec5099a324a377c1270ef241d45108aed130918d63bc86b70d06419c3b643639b261c342ca877303b21adc31a8842837730ec5e6417993e626644f389df0b2a049c0bc854f0efe06ec4dd844d06c61dcc0ec8d930d6e210c3868635a10a27b21b1c2c105c609943de87e110ea0a645a68a9b01f227b427186b71ade136a0ddc12702f21dfc2a789f313be181c22f8503151a3ee40dd84d913da348433687cf0d461dcc0ad8efc82f327544cc89f30582279c4ef859502f20d8c4dd43a593320b044ea836389ea1ce410ccb4110dd076630387730d462bac0d0cffd135505e60bc860713e6277c4cc82c1169a21d441d8b3b10de1f744f38595133227cc16088ff11820b9413287bd052e115c22c821903ea1e5c3ea81a083872f044c2417993aa27cc4cc89df13ce24dc47f88c1024e181c4f686b702f206ec29781d90ede1c2c1728265074a1fd440c884312de18c44d58365166e346c567849908b2070c51f878f0f4e0d8a1d2c2c1152a1f7c5c682970cd633220ecc52f13be279c30381d91032210c4b786311356) (ReplayFast.packedGroup 6 0x6cc6fa81e983da07a412e81d49dbf16347e684dc97532ea421c4d0d8b4e1a042ea85d71fb234325d4c2f3175132ce3c38b43895a1cc242ec70d0e16136c27088ab1fb21e6e34b85d48ea71e1c395443984320bcc3a989e9137a275c226879b087227dc7e1884d135a25644b881b3184a011444981ed0ddb1bb4578479b930e1d4e3a9843916011d4e5a184390f3608641798f0510ba26444ce85390ea629e483c485d85e608643cd8b430872217257dc9b3137e267c16082e90a721d4c4268edf11021c1c437882d0fbe41d4692843505ea2bea42ecf05196636f4226826510b93c162d386810baa175c7ec81b5035a3a726decdbd0b4e3c126dec4f5153621d46de88110d0238246be4b438f3610e410c82f3168521764ec875313a621744404b43968626447b7899d131640d6175884c968725746598b432007169c34085d50bae3f640d881a71d3932ce4d989bf133e0b94426844b19653ece38c8f8b8ef61caa69ec1ad14b5329e8098db90ccd1e6e10c82f306fe10e46538d3d0f36264481f899d1be314e47b7891711422bf44418881110e204457b8a95106637c45c084910e7236cc1f2836b058e04b23cdc2f3043210e46538d3d1f1612bc397870b0e1a1c3c759879b01f2259c27a82c1153621d44378dbd10221f7434085d5065a30047aa479b8f36136a7c5c43905e608646538eab1a793c1627a8a9b1b7b09946de4d3d929612bc397870b0e1e3acc4b14ca78872329c4c8903f133a2edc8264ca788720864179895d1e0a12bc0228c250e5e1c2c3868cb316861a04653887b0bae0df40d883b10dca1bd43318ccd1d012d0e72282c11b7a1cdc82684f5168611344ec82e50b3a1ef469e4dbd90ea21bc5418753206e36f44f84cb3936641bc2718cb29e0b25e4755c94f12b62ca627a9002831f1c5c0c785d684332ca44de899b04320bcc4f089e90f0e39c44d68265070b11342ca83849ce31e1c72dc4a90e61364e19b905683131f6c1328c010f7a0a5c04f8189038a39aa66dc35d08620ea262cc7010dfe1a1c36a4b2984320bcc59487870e6212b44a3438599b60e12594c21905e61e1c39884ad12a2086417987870e6212b44a589530f0e1cc42568ba90e561c3438787191b26136c2719027112a234c4858b2897531e1c39884ad12891e6e270839f07ea3aac749852c8433086421cc77b0e320bcc39542df936a29444dc42198f3625f410c879b132227644eb89d1139e165416089b3089a10e4179894f05be1cba21cc70d09b603e41328fb318010b7e3cd89d7116223bc49389cf136626444e889d9165211342ca821905e612bc4d1860918b22ea45b985f50872136c26c813507a20b7c61d84491cb608ac2af87230e01396e7398273017a4224140443993a216544eb89b3089a12bc4d18609066e264417482c10e22099421c4b29889a165454d8b291cae21d435786b10a9620443de87bb08da09ac1368d809603405c833479b8f3627a44f59017207a2c048314d9381a209fc14085f51b25394e11780668f371e6c4cd89bd13c227dc7af85951a731134685cc9717f51e6e10c82f309761e6c81f8f4d09ea13ec27c89bf0a720b0472c867915f61cbc3868cb389b603e43da4afb9152247c3c687c9137e14e45fd88810fbe220c57b82e915f612bc4a54afb9cee40841b287071a1612623cdc21905e632cc397879b15f5201e4038436996741d438684db01f232cc69c88a1122e40d269cc2c1153634e4600479b895e1e6c659d02713391e6e72d8e530e0e1e6a3dac4f5137e0b941328aff058232ca1c2c44d0b2a1ed451b83370c1209641c285bd0d4639c2068c0a70266034210cc4e31e0a08648274f0589c6419a6b1c2630e0e28f651e827e8433138c10c8afba0ea411483d902684332bec2719075208a08641cf84e305e61cbc3868e311f16257478280451ac60ebc21f86f506fa07b400e81bc9f171c3c386870b073e3aac1798e9904fa0504296840307ea0fec61e84e11f16020c04081511b7203d433386d50df607741304afb89c641d457d9044a063400c4c34afb89c640c23cdcafb0f3541d6837898c9ca741bc83a906f210e394c4f05087a0de394c7af908596ee26b210cc4e3043140c683390271e0a12bc83d4219a0ce40c410c88a1122e26344ce899b132640cc4c84219a0ce42144eb89cf043226ca842d067204e3c14612907aa04f409c4fb507ba0062562782d06f20ce0994782907593c640dc839c9af1fdf16547f74f05a0ce41bc1328e5313c216547824e538f36394c2ca8337089a34da837c9bd200626fa818d03120cd411645089172089419e4ca89e913d63d7472b5031a062413e4eb89cf1366264410cd0530b2a0862818d0311142245c4c69045933a266c81ac993206739bc57f503192e2400c813c9e3206e2a6c2ca82650059400e29c8e569cb7396c4c94ffd88060fec3804fef866e34da7f6c98112f225fc72589769fc3335474d8d5e85e702a4317895d01520bcc7efc78115da28847774eed9dda1d32769c0f91da53f5e009885e9f57117c281849f09053e1e07080b69efb0cdc4d74d2d845208ac141489f80c601941e5850519924112325c2651c7d15ee009864a85e702a431782f312d510e669687bd08710bce054857b160a0bcc44bc62f12e50bce17980a90c5e25c2179c0a905e618bc310862d0096)) (q (ReplayFast.packedGroup 6 0x20408a84db09c20fd4626839f0a5a0ae40a08d1f024e0f5c00e820e824f0f4c105807a813f165404f405d80ba25d409387870c4202645a180491a19049e10c854f131a14bc7ef8995132616544ce89171142237c4cd8099131640645bb860910322bdc27e8bdd152a220c49482ef0eb102663168e7080bb026402e87870c423f0a02ec099024e01747ef89e880bb26dc4ed82190a9e27ac22685510a9a38ac49788b911ee14bc72b8e5909c613f427f866b0cda19e43c689e520d2065c03e809700ba060a093c0991fbe08642a781270a5e10e438285950b3a27844f1892b116a395c72c82e917f613f427f8881152a1f7c17a8dce8873049c10c854f0a5e34e41d2c78712b6225c5a141279fbe08642a8854d1e8a153c4df852f137a314c72c87870d7619ac5fb8962813308642a7854d0aa214bc4c0897919e602642ca859d1ada10e44c140998432153c4c4852f1a7225e2015c099133200ac4c289f5024e40ec4f389bb089a0ba45e38bfb110226ec22689e704ca25bc4ab80451e0a320c4ef402b813226144f383a50b2616542ce89df13da00ac3448cf720c63da42ed402b93ce16544ef859313aa26644dd89f309ea00ac54d852f10ea0bcc4088d7d065a27e44b743a5813226141d289f30c971de45768a210b433bb43f343a581320e944dd438b8b4e343a0c1c995192e404204fc2651dad026604c89811fbe2c0438c877b176225aa04cc38b013e060a015c5a10b3e165438182c109ea1ce443a887910222bdc4198d7d153a2d8c80c8d2b1982159c04c802b191d027e10c852f0dda192c7ef809f0b2a1f0c310859d0b261f646a589670c4236f44b847d98cd61a044f78e5913e11f0e4f089e31fd6273a325c9790c9635fc6b646ed8ef61c645d886ed0f6b1dec38c87b38c421caa376c59512d1060e0c18981132a26dc4e882190a5e3f7c13689e88307060c1c5c975131a26447b782191fbe266c81f894707162674175884d1be10e2e29787190aae15643bd883518f21b14122908f198e262c5bb899283070e2c0c145d1901e2a544118b571ac509b627a844d153621d443c881115ee1ef44198a9d1afa2d8c695830f04da09ac6b0879488b31f0c05d438b843214bc22c85d11fbe26241c5844d20ce220a2e8c52f0dda1ecc3168c1b095e1cbc38589710ba21ed4132844d0f7a216c43a8883101a2e343ac8f550cd638244f147b5889a16e468589d909ea409a3d9c26521291bb675589588c9726244be898709ea40c222cc71908b23f7c848895c88b31dec10c85590aae1c645d884590ef61c645d88fb30c4225a222cc77b0e3206244b8896709ea116435b876f05fa09141258c9b0cd6192a22cc96d195625820c4c77b0e3218b4395418392f22c2c7ef809f843212ec04f89b50c42060c2d386811a96258a0c1c621137a2fbc4a58ba912c6075460d81b303ca2bec62786ed0e61027e4de82c1137e08642978bfb11021f7c54a8883115226cc48f84bb12521cdc8378d2507de1ecc3c687d90f920b043ed89bf05d2239c45489b30f6a09940c4809f052e11640c18e6a96171c643bd8bb112c51bc63788da888732c2c84d900f0c4210e47bb909d1351403e80789a5213b0b0c3ac509b93c627c4310843896171a0458550998c5e1cc284bc28b1105425622687bf10461fac44090192129354e2548d5296171e1c3168447161542565fd89ae97ef09745fb4cc78c42331c58fc6ff163e1be27a2c013002e3d1263cc77b0d8a1dba60dc4af008a18cc63c856102c2055c60d50938026005c00a88669e8b005400f4df58b4e1a047cb4d7f8f0218847a28d7f1be942463c08bb0a11f18b42578a1697ef18bc37c445788ae0da440d4b8f8f9a027a0c4c2f1031104b6012812c84b3182412c47858b662e3a263c44f098d15ae3c28aed17ee3bba096c56b025904a62b581289a3f045c68f4f598e163d627b2c0611ec933661b58cd8863f09bc18f4f0184de3c0275cc0651d7130de1378c3698b7169c62d47cf8aae1f3a838c77920ed171e03285c6a0b3120482c4b8f8e222e3a7cac2751f2939062728e409d8f185c7634bab8a1e2eaa11cc061047141b6367907087230e445b94ef184e23bc26c4c71d1b11379e2318de69d0f16947434e9f88be3a7a744c71d1d1139262238e4898db16d463645d185221742707c5ab1c1d3f76286906c87bf0f7c7ee508d88520dda785c2711e153a3e0428e8e9ae70f7c6b94dfd890237f21b6c5a506d9370618d8dc080ab08cc02a4ccf8d12333a845c53b211305a42b4508785da1ac43ad45e98d5207142f4507b8a72303a43dc68110f541d6016904ca0cf39143de50638b4e1a2467b85d6a09f3d5c41150458e22119452d4fcd910620446b143a788460ec210cc21905e63f343c08c930d061d2c5108fdf0a0e4114115822f12ba1c0439883a703d93d163c08cd50d2637d43a485a9144208bc1158b7b1e8a1c02822c5110a26288455b874b045640f63808c4908913f3610c8fcd05e63f7c3c09045207a2572822c78117fa1c34395503d8a26288455b825f0e961be4624822f0daa09440f25003997e220a7e6c21905e61c643bb872a9beb3a6c3498898820b1f240824d0d9e0a257a5a9c3f70ba9116622c8b52975306b46fa45e58bca0a3a21cd0031a19086610c843917520bcc3c38fc39ce22d0c02489431e0b) (q (ReplayFast.packedGroup 6 0x27dc7af890313de2bfc7d88cd91942220c440881115ee213c64284910c8e0da41df8d410ff914fe20b844d1eae14fc62e84f51a1d14fe22688c513ee3d7c49d890313de2bfc65086710cde220c440888715ee20cc2488d611d4110ee2e585e116b5105e2268f57139e278c4f08f7309ea34345ad43a1939e2d644f0422f84d21e4a06ec0eb00561c0c1378fdf01ce037438c892f110a1dec58286b70fb238cc620852f0ab22c040098e2d1c5639cc5bb8867211e314a073c26f0b6a082c66a8f3f0d72005408a82b9173637da06ec7031fbe03ac015826f045e1c2c41a83a117de00ac381826f01d63f7c117870b01ce20d406e8ecf074214bc08b8303002638ec6a682b5083e138c02a8261057a1bec69c862d1006230c05c8abf16c503761d0852f022e1c44137814701ba10cc0b18d01057a37dc5ed80b907b6387c2718d39082e2b9c1b289528743045c3888be3178e1382073c22f0e221c2c3818fdf01d600ac137853f106a045c0738bef041213841e58e8481cf00ac381826f01d63f7c117870b106a045c317872f0b661c441d08ecf0606004c71d902f12320ad42718b1d00aa0f6c21d852f18be0af437d8d3916f607a479680e7009202e41bf8b63082e203453480db19812dee388859304f6077405b83ad01ae113466088190ba2200e4f4908513c10e86015870304de03ac7ef822f0e1620d408b862f0e5e14fc3888083028e03745bd8c03096609f40f48df901720dfc22183a1057a0f6c34283cb1fc61384271852f1296105e5c88ae716c600e420b880f102220bc43a895b203e254c35887b7100610dc6d9873913ad08be3818fdf01d600ac6b18bcf045e09bc66a8bcd0106119c08b80dd1806030405c8df904fa01941e582bd1e82387c35184e31722258a573c44d15cd358e015870319aa09bc7ef853f179e119c08b8bcd010603745bd8c0304fa37e405c813f057a1a141e58f411f4a1a8c2718b911a7326cc4df89bd174a2bfa5c8cb63101a2044541887517212f3608b8303002638ec15a805517992dee08b846704de020c06e8c0304f62d2c2198b7a9807045c23380b718c2347a06ec0bd01ba02da5e7c02b0e0633541378fdf01d620d4010870d07a62f3c601808319fe113481b80d309c626cc4de843315fe0af45d24cd58d76082479f4c0387a61c0c7ef802b04de2f3c0418cff01a6138c2978433057a37dc51783ff0d46228c1ae849110322bdc54a888317231ce45c84bcf802e0c0c0dd8063205d0086435807d00fe008241ac7d9106a21ac03e802180f60082117cbc9037208bc5a54bc7879637da5bdc11708ce09bc77c891909c20a841e5905c81cf02f407380b681d71ed40754b718d2a300a46cc061036a297218fcdf700ce043c18f40eb81d61c0c46c862100562f1c5d48d3900ca2dc438587110b521cbc2598b7b069a110c0d98ded18be0d640204b718d2a175466a8bcf16e134e61378df71bf209fc0da80d1063d2f3e34a8bce81d71c0c310802b198e2ea434a80eb16e217740d9896296e30fcc1a383ff16e103ae0158703198e1a543108ba901d633542ee81b312e533561f9834707fe387c43540eb80561c0c66386950c422ea45e3826f179e164c385872f112603ac4b3844d19aa27a480b8d0f95fe34362e8888099ab11341758aff109a220473b85d1135903ae31081b31e0a03ac1404bcf889a17541f9834707fe387c43f88731ce62c1c57f4b7b9bf21a541a68b7a91b300ac3818bc704de169c310887b18361a045e785d7035a06d466a902f1bee019c46c8303086601ec23380c11a3d33561a683cb068e0ffc70f801f10e621ac4338861089a40d2668c6291d65331e1378df71bf209fc0da80c700cd2f1e1378fe1059e2f1c6418cc70e82365413e4cc7859e2b8454c869d0d3e043c7428aa5186e0814181816301062ce2641c5a70d1236543f2c5db016a175a382c4d3056d1c0e4c087e500561c143518d7f0e06320c4ec8719144e1dec5268e330ab211d2641c6a30c421a9466889d30d0221ec2eb8bcf0cc2198c23a8223022a049c7a0846704ee060c21981611fa51c0e015870312f21f943828c83131213d422685391d06169c3108c97960e2bf2641c7e51afe261a382c7051106325c015881513b21c646414cab9a9a083a64bc02b0e061c144418b5b13112e464fb8f5f1721323e4198db29907289c3bd8e33182611d2629c719144e1dec7198c131b951c16382895c983718841c5470595ee20444bc844d0fca1c144be89891afe14e44c38b371afa25dc19689450c52224c2578c25008a1c2c1d986eb0ba9304e2ac8bd185f61dc25e3c77719aa3a6c77048858e32289c3bd8e33110a3d142ac8c8a96af384c5324b0b9f461d2251fc2fb147d24be4978277022e361251fc115032228fa580c2f91f260bec00b8fd6947f02042ac89f9147d2bee2578aae93f30f4c069492f8d9e082483685b3112f0f4c334488585f241823f2c02b0fca06863c081a11bc11f9638287e4906b0f4435c87d914b201fa3f3c2770866353471780b68fcb244c44e898112f225f44bf8987206626223ecc5b317a11f0e3168c128e0b00ac381c719144e1dec71987030ab233ca381c77b144e322c17d8cf28ddb0f4482a81ba887326dc4da8f49133e0bac3048884804338b40098e2b1e8a005c00a847510be00843f290328307) (ReplayFast.packedGroup 6 0x8428e81eb032a25c44c4816f060604541718607088a1ba409384e3115616144b0843912d20cdc7bf8981110620d22c2c9710406198c38982b9057a25e44bb897f066e1ce473a8874824f045451c90511f3e136c09387110cc505be010851d0062024c0f581950c0e1e1c0b786e1038e132c271897113123d3c35c8961087225a419b8797107e2a2c5c0416f80421474018809303d606543c3897102de19f4130822d0de608ac1108ae5099616145ac896882df024c08a816f04c208ac11082b68cfb008433e844119e519f601081eb0f0e1bf433585850997132c25685868b0b138c7f645819eca30ea0b7c093004214740f58919032a1e1c08a8bcd0cfa037c0b2816f1a9e1cb42c285811f5e1bf41fb8f9e8cfb008408a8787095a05c477485051bde1cb20f5c54d0aa23d3a0cac093004214743c3867d0e621cac386870f032a0c0c041811509b61384455857d1e2a316436a865d04560ae20cac70f04a206540e38f4f088231240f584ca90bb26f44f489e11ca226b233eccb300410946130822104560aca0f5c8ab00aa3d6a0e3c083179a1b520cacf151856110419d81151e9d024e01087870c5e2d0c02480930a5e15342a8819504ba1cc40f5857304a21bfa0cad0931e8a38ac78c82eb2139024e01087870c5e2d0c024851d0126020412e819503d607b40ac81c7035e246403e88ab1a910656049825d010200843c3862f1686012442e809300421e1c3178b43009214740ca872a86a7317c60284da832b0974317870f032a2fdc615833b021e019c381867c86771c346f784da832b0204042824d1ba20aec1598e3703cd024e01087870c5e2d0c28e8031012609bc5d8870d0e620654181891917e606bc0d288ab1a92217c00f886710c2300c2ca844d06750656041811509b622ac2be825f18b1024e01087870c5e2d0c024851d01260c0c6e5844109961424455825f1892089c118870303ce065415940938c5e00843c38083022a024c0aa83530daa2c245b5858d0dee1bfc11688aa96d711142be8f9e96130454317851d0f0e2dac394850911561c3c12f86f9044e1c0c15c43538042045404187870c5e0d4c38684db1992097c62c8ad38afa1cc21a9c02105bb1e1c5d84093822a020c3c3862f1686147448c8bcd01be1b540b2816f1a9e1ca42c085851f5e3e7c1fb86f6806300843c38621006215342a8835305ba372c0498b091b0e09141258ad30df21a5c7424b09978e043c0688add0b8e019c2228b0915a52f1e1378aa9057637dc1208ad28127154431087870e621cac2b980931b0e091437f42dd97ea0082049c70f0e1614745e3810f14ba0b740494bc78e1e1c343858d4f0576142410284df1fb232a21a9c021006215442a687870c422d0c0248dcb04ba0d4c42ec15903d50d4e01080310f0e18845a180490aa215346e5825d15a60d4c08787530e1e0aec12481ea806318840108787178e00c4042844106062fd4265850911562b746248221045630fc39544cb8b1a3f3c0ba84db027630ba018c021178e00c45fa885d1b96132c607c505042a22aa265c7871472300c26581ad036a303a62fca39040a07ec607cd4900f9300e6fb82cd088a36c242ecbf50c4214743c38dcb0e621cac385870d0e1e21740878add14ba175416e888d1fb20acc26c857d1e392fd63108cb28063008401886210f0e2d0c0248dcb04ba2b4c1a98509021e2ce21a9c25d0c422b740338bf7036237440f340318f0e306c3408fd920be00c41a984450b0e12b476f4bc78c42008428e87870106020408a885d0e522fd45e386d50a1215f456e86f697eb306c4fc8bcd1fb200c47c74be395ee2fd25edc79b0baa0fdc0334bcf91563be25b5c11516d641425e6c9f9022a24640c8807a93f3020404189f8978f045482884db1f3e3f643888b5296d716241f88f9e96171e0c2838b6b16160b4c77083fd148e16342c39051095a05d25cdcf49136d2e4627a8cde944b13d45124b3d8b562cf2452c8a505712dee38086f7048e09825aac75717122d525aec513156d2d66336898296031ce439b907d0cda3d3255fc2751a0d29ce0de81e8944b1cd4462c9830cda25fa41acda31305200e3148f048fdf138472184da8e0b3e045ae470384660b822f0cfff161510ee382900487bf2f24159433b8c122b5a075c4f50a721d645128b6280b3016460740dd90221ef4236826904ce3602010c02112c6008401580dd0e32289c3bd8e3318263d3a06ec02101d61c0c7ef80dd005609bc25d89710676276c4f5843b13c90cee1ef8966804303ac3818fdf01ba3d5c015826f0a7e00844db88a9123e26cc4da89bf1e9226e44de853916b619b45cf8883110213e427d883b170e2a5442782590e6e24a416f82bd0f5e09f43f7819f0676170a29fc7190ef62ec2010c0eb0e063f7c06e802113b627ac4f289e90877405c7ae84178cda399a010c7031fbe037422680eb1eae00ac13784bb07be22c44778927139e27644e989d705d61a9433687571e9622041348267152a213c39a87371a5224a432384e309fa0af43d783b51c3e3bc43c9830d00410f7e2268f57082e14fc2f084f51c7e174439a8819105e220443a88771a5620ec4088851153a32146be8b63066202e404e8281033e16fc21d893f13e2422c13387930ffa0f7c52886a70d521eea1efc3bf07be29ca2f0c44d118a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c0e3844304c2079c2fc86fa83cf0af438d85fd0d46079c457895a872709d415c818d04f906565b88195035a14b40a08f1a86af00640d28584808709d430a871b0bf6010c30086a30316064c15c82bd059a29744b981e78eae220454a8b0112e1060e37680a5034209d4007871b0c2a1eb40c1844b022a218400e82e310d20ae40f7818d032618042fe835d06ee1a8c0f383571312259c3ab8881152a26243478a2508710d5e00e861516e2346436c883483cf185438d85fd0d4618041ae81e713120d6c3ab89830d1e2204336859706ad079e30a871b0bfa18045b88b191a320e4c36e81e690d3313459c886780c6312a430c6ed04ea068400780a505c6039c35a820b18da198c087866b05720af44c4898703d614e44be435b86b6273a376c00f0c2a1c6c3fc86ed0d7e08642fd84e106ea3e42376c1a1014a003c38d86150f5a045437682e30aea060c53384e109b6098c13b84e300f60c842fd86a312f21e5c4c4875712fe220c440844d0f7a35ac80347978c2a1c6c2ea86d90e551bb60d0800f0c2a1e5c7b686ec8f2f003c38d87970f592176296820f02862d2a41fc1ff0571158e2b18bae906b1c6c3954183801e15d40c147f988ca119c33e4797822a27e403d84670f2d1eb61518ac1149e17f23cbc00f0aea1c6c26d84e1189a0fd41e9852d0cfa050413b88a51a3d0e863238f8d0ead02960d08919001e185438d803f014a020c04286bf11962c442fd837500fe3de413a8c770392064c60e82bb021e0af41ae861504a22ef43358add0e06294c22589730d1e2c0443a886f10222a0c37983a101720a02379caff13650e861d0846f08e20cdc73b468f9ebe2dbc4eb403f8b5e16c42d28d4510d621cc00f803f008221fc42f84f50a72149c3518b9e814b068448c800f0c2a1c6c052801d04ea295c26580150d6a04546a682b5057606340c9860106ee1a3c031814316711a3e17085858f862fca052c1a11232003c30a871b014a19f423285850af60c8406984e10d82043c2fe852d0486100c1fd86fa8cfb00fc02086008b0b136426d8115054616061908040814b24645e680a50d6a30ec71488d1021e3ea4547457b83420e7c00786150e3618042fd803f0d823744232820f022a15d462682b68af30dd4504457584de294a052c919179a36b400b801500823c7c05244cb8bfa07340c98a491d9110ee2888ee11442144c508820308750d6e1ad89e2887326cc4df835b8a720d6a210c4210e2a3d1c34783cb0e9e3d9c26e44218e2e3fe452286910e9d0d6e57c8b5a854718046e885fa8433109c21185fa832b137459c83f316a5003e01880210e321df43d280210062153c10c8b0b0e321df43b686a3001e0bec17c8195110a38cc58290931f26005c2bd80131c5638b47268868832b0084018854f04321c64007877d054638cc0ca42a3806200842a78219001e0bec17c87190efa1db45308dcb084e10846078ede832b0bec17c8cf2830318cc6ea416f8f0e18bc5a14031804202640184127844e2d2a06ac59d0c91024e4528b4b04ea01f202ec5a90b5601f202dc27715bd00c6010805d004214743c380310126016c040819504de035435d824d04a6091c7ab82b3057a37dc2228505099614bc09386070ae9049e3c38b430e0225cc335835b0301035601087870062024c0ca805b046e147406a82e3048a092c093860702de0a8c22286e91bee3a1410b900b033e25c44b98f5712d2258421c8a65106e20fc51b8a8314d22a2c3fc88770eb22aac226854b1a5234ac54e808906661eb2151c0210a3a016c0ca803101261e1c06a824b048a049c0b786071e3a19ac0c082a30a5e25cc4b4896108720cdc268c28b0af10a8e13781c7114a09f411888ab0b0e16342568fce838f37dc151805507ee13720c0c9f71f6221720b7ccd501ce06042d98df7169601f2093cc2b0df2134474240d5810a0dec010816f057a37dc22281270a5e071c30380d51eae15d62ba8581137e26bc4f18d9313e116064b4896108720cdc57e905717c6220a2bac9bd13d227dc4d68fb10c9d071e010816f1bee111413787871686071a0b7c26f02de0aca0e3c973010a0dec01087870dfe1bdc12081c705660af44b8835b92c210e41ad83df962e25a21adc969066e415c4aa41eb8eb22b2c39b41d18e1e1c2c1048b9681ab08240c081c70aea41ac08b80d4838f1a1461d835b021e3cf406a419581262572093c0810f0e132c45581fb04b61bf412a8055183a074206acc77114601f202dc0930062008428e878703d6065406a826f024e1b8402d8303099614146fb83df1bf1016e36b80b50dc2020c0e3837b0daa055407381811146016c6fb807b1f8e22aa093c0210062024c06a81eb032a181c0938445088216041818013002e00548498e2b1e3240bc1758fd110d116066fb826f022a0ae40b7cbc904f9049e1378787024e05bc181825109961bf428288ab09a308c46fc416f84de1e1c041816f02aa016c2c785050a1222ac2568baf1bf206a47ba416f822a09bc1288aa91a9a0aec37e82cd1156292c828412781ce06042c08df7205e1bf482f830304c23f1c03d40d58042147404981eb032a1e1c0b781270dc21b5c181808302aa1b5402d858f13f2142445584ad0e4a03542688abf1a3e01ea093c16f0042024c0f5878706060554093858f095a250a093c0930062) (ReplayFast.packedGroup 6 0x153c2ab86c505f207ea0c7c24d1662153c2ac855701a6076422f80a91f7a27cc4cc82c1082a106479c834906a203e4224818f0cd6386a20ac9e71356277c4c2860917820cb4676418f8d8a1bdc37d875f04b6019c086805d031e01f2126cb310a9e15642ab852f01a6076422f84bb1f7a0be420a855903b2155c7de80d30152153c22f824d167a106465a83491c3e01f220cc45f1aee120c25c80c9017e2b7475d85d4882b27cc4f689df06b626144d589e70c120d942ce8937118209bc5e08415065a20644218e4f1a36106424c424d8eca1d7c387870b0a9e155c22f8b270dee1a5456e810f0f2e155c087813f09be22944f883d6840b09d400a82051f260aca08cc1130fdd034e22f848501a6140c2a78a8d141e2dcc77f815b06ee2b046da40d3890a1b1c2d680d30e3a117c08c8eff0eda0e443e783771b6a17ec560824f0c321b9c0ad86631d7a08040e74119890a1b1c2d680d30e3a07642ab8559049a233c6ec85f1023216122f8c6c70b5a17c41e983771b6a2b041248dab0dce198a2f8c5ad0aea24141258daa890b1af42f8848501a6117c524871d0eea292c52785af0f59293e38e877505fa292c12783770a4d292638e8083149d27fe51289ff00f528962d785b100f5173e2e780b48af7117c26c8085010228cc77e44858d7a07642ac85570be23b242bc896e8233012c22f801b0b5e15ec47c901b09be0c642428119015a409425c45f183b23f522bcc71d0da6072c2fe84d59492149a126c71d0aae156471440d383b23f5406941278b5e15e400b40d38e3a117c09384d51a42034c2ab8559049a3efc35e82a31d9223e470a807d022e3a7a26ac5a506922cf4544871681a706847fa8d210306034a093c71d08be28940d086bd0eea0bec7648183024e136451c85f0824f3b2422f8ec309aa01fc08b84e10836108c29381cf04be1bec119812683071c742d781828be31c742f84a8984ee19f22f8c2190b6217c2512c71d03b2155c2ac854f0d7a2a24764876303f62892545c4490df5289622f81c286b727b44ef866d13e507ee761850b099e07ec12d844906b60ada0eccef503b11d4e61e83d70fde018c71a45858aae15642c241d983b21c64545877b0c2a1af43a9876d0ede156417e824f144a1eb2545c1d90e321dec71986150d7a304c544cbc51d9129961378f1b0596088c15c4a4f8eea056c3f784e1064223e2525c6d1168129262d78376948b1c643bd8c98944b149c2d7908c94131af452648d191a238124fdc45f1a3927c62ab8559002d24662538c4e8ed3117c2ab86cd07a21da427085b31f2124460098017007523460bb8139027a121a0ecc77b03b1221605f848890e7129c22f8e030196351c25389fb016a1cba430c4a3155d172669085c90cc9076638c8bb10e32076458285591c6621845138f4e90c30764582854f1dea1f5438c86b70ede38cc22f88730496091464d86871d861724241885d894e250a2e4cd210b9219a20ecc7191c661c644348c530e322ec438c87b310ba21cc35184f31dea117c7ab83df12e2372c2ac8c8b14ce07642718861053d21ce38c8a4d0ede156417e485d8e322174434c4a70e59217642e8ef50e321b1463c8245163e18bc4a1486190ea3c844a9485d88be140c7d5854f12211f9e5448fdc8f2f117c8158d768ea7155c56345638c2a158a376c35704321382365c27314a517e63658dd68b0b0ddc151457b84320c8415145758d9619a21e6c4e109b204dc1e64573801e1c6c02185730ef6304a2b9c043001e1c6c30a877b144e38cc2b1c6bd1d91132e00e801506ee1b4c63744178da601f41b888f886eb33d40bb41a185f23a220c1c6d106ea17ea021c00f0086060c2d785b10b5a068408a816305bd0d6e02a86fa8343132c0d0800f030616b42d88713008614bc20b811706b5105e2d285b10b5e3514439886b003e217c43f84f5082d132e00784398e3618543a9435b97de0d6a1c9cf8d0c990d6e181824285bf020403d82770485093652b801483cf2e943aa419597920ae20c1c0430a5e003c38d861503420d5c0c1801d04ea295c00a8551022a058c21982bb0322132c15e81ef031a064c351860106ba0ddc0ca844b049a37dc5b881e706b627c45d689f6849b26240f3c75511022a543478b010e6e19ac65c4195801e15d4626886716c1060e007871b008618541ab81a10a5e1fe42ba81830d6a2fa40528f41021e0654126867d07a633fc33084e30cd6262457e8881152a1cd44c341958f5a079c7644183801e1c6c30a87f90aea068402181830102154408a824d0cfa06541908cff073e313410788b2832b003c0218183022a058c0d0871b0c2a1fe42ba824d0aa20d5c29785fb0af61a8c26f83b5196a1e5c4c4875511022a54427898705be28944be41838e3618541ab87ad032a19f4009818300b5065638d861506ae005c2b086c1038e1e1c0ca86fe86af10a421685fa849b05840b187e6848732ac15d41e78d960824334805b07a601020e3c247048617f20cac5730aee1ca20c1c249049a17f2021c00f0e3618543a98042814b080c34386628087003c30a81a100861c442d885ad007e045c51c80a509c20e7c04283c310b9029608b85631471010e0078615014a1c6c3768a571ec22184007871b0c2a1bb452b8275003a068405282e30f5a04540c1804306ee0d5c0ca83931bee)) (q (ReplayFast.packedGroup 6 0xac0c7837f010e02a406982370a5e05dc47f893713da27544f389bb13e613d4226898500ba277c753887510f2204457b8833190a34442b3908b06d6284a02ec1bd0ab2155c02e8b7111b2081418f41cd8b3a09b20c7c9850c96021c11b852f031e230447f89d513ce26ac4f984f52032206457b8a9510621ce484582c70251063e06989ba82ef0be40ec8ed8810f1b142ac85570e3a021c0bb81cd1309021e38e80d30a5e021c325818f114e295c20b81bd13be26ec4f689d513e626642cb826c837b1b1417c811700b62aa41208df708861bec02a83f71c3d063e2ab821712dd021e0bb88a712ba1c7452b825d0396063c3628087037a095411887630df105de38e85590aae132c7d482171286012c06984b10ab2155c7028177026204e4031813d11aa137c84088fc842f18642bc41cd8b4a3a1c30881cd05463ea41b88f2e83b328842678278822727444d990191345034e06981130a9e1dfc7dc4113879a3b0c08986b70a1e30ec662906504720e7406990431662117c2c281d90ea601ec7658273018a02dc0af87750e162d443318db9173107662c280d302261adc0ec88a7079a3b0c2878c3b042e3314832823920862cc451f8485123a2444020848108fa0eba3a9c11303b2034c4538239079a1adc761850f18763ef410bc43f07a2085a2e0c71d0b5a2c421e6c45f02260e7435b85c10472283c06983cd18fa372a1e6c45f0226283c11c839d0d6e1704679423983b2034c08990430d6e2cc422f8081125e0f342878ec318761d4c832823920d21c4c269807d130a031405b8eaf01c10f361ce811316e602041e680d28f4f0204042871d1dfe16b43d6439d83b22d7c089839d1d86133411c475398763daa1cec39d0ab2044c0698341079b1f546f38bab165a01f21cec1d902260e7476184cd04722d7a1cec1d912ae034c22f8f52858b006c44f411383b2255c1e68585118e142c43d8481123a11ec22f8113060a1b1436184e1187a1e9c46e4113879a16144638ec30a16034c43d8481123a07644538113087e3e243ba870f0f9e34b437d4113879a16144638ec30a16034c43d8341090224740ec88a708be1fbc1ce808114ce2924089815100f61dd4586827103523d641628282873b117c1a087530fde12042858ec30a1e05dc5eb8b671b861f3c12d839d0df524761378df704fd231e2c2845f01a631f43ea489f82322d9a211c42309c10f360ec8957113e16141398b3101a6155c2ac801308be31f41e68eae914f185c054489f83b22d7c069887b06960d042c285590aae0764362807d04e2081482c889f0a1e3b0c12d87cf016a1bec45388fd073a370c4ab489f8aae1564069834b068201f4102905904e23ce46df827e879b0be41e6487b8b0a034c7bd87d583b2255a3e8d0291d791f3e02a8eb6890b121451f80128f2f020c1e88e388ed30df41d446918c2216943cd442388460c843f7459f835a37a220ac70b0ee10fae2d28e1c840b37dc10243cd84de290a103c19b0e2d07ee1f583e50acd070e4f7859713c1063e30f81e481a7034c0c786b7082a070c0ec845f0a062a3444f877f141e2dcc2e0876d19d23ef43858ff50d02081a069c18f0d6e034c0e1841505e607ec2d3868110f62c9c33185d70df609046dc41fb83b2063c0e186b7082a034c17981fb0d2226120fdc1d9031e070c35b841501a60bcc2cf850f1d86142c61d81fb079a26120fdc1fb1f79167e0c781c30b3e10560e1818f03b23bec4978485082a1d9651f8fbc8ebf029477d469188be020c2e0850f1d86142c61d8cc508921bec110822b045228645cc807a879b331422f808507a20f3403f866518ce0314059cdb9016517065b984d909b60f2c0848c3b1d95167e22f8b731fea3bf22c5c1b5197515ee2d3879a890b1b341e88a590ed1115e12c89ce882b143434888c686c7167c22b42fd8e0e0a620e1c1d9031e155c2a786b701a602a45af89e7090a0d8c4cc8b3113e60bf42ac845f130a2f041968415032e41a443681c30b4e1f543af88e4838734841aa866507f2070a242c9ab0c1225bc4ef825d0b4e1a0459386fa882b19ac3408fb513be28dc2ca85bc85fb143c761850b099a30ec22482178cca088437d41c384821bea0c7c45f031e070c28184d9151a07643bf821705fa11045198ce90d8a1e9c2c584a112ad0bf6546811508be140c26c877f042e111422083d70b82093617c8a74842f1dfc54685031ee216342508fce8387034c0ec84850152070c2c282fd0a1e3b0c10b824d15ba23640da85dd0e264164140424d89c627cc4d589e713da275449b88ff049a277a17ec18f03b2117c26c84db178215ec1f98d2114660c14041841b082a0bf45f8458583b226120e1c1d901a6121405489f313ce27544f689ab126e23fc0c781c309c63b0c10b8985049a277c46c8adb1d7509361b28609172621d443c883b170e20cc59d8259159e422c35486a71cfa1f4450241c383b2034c054818f08be136426d810f049a070a242c18f0ef23c4a20cc25f035e07b220ac70b0e1e2364759806704c2043437d85d31f6d093622f8d211fb6304456e81ab8b5606ac2eb41fb84b62a2a0c7c54f0aae063c28584491d86143c2718b3103b2034c2ac80a91f7a26ac4f689f313ce1b1412d81fb06ca167458f86fb13320b043b1866b15ba089c39d89df04aa21d4304891c83f7) (ReplayFast.packedGroup 6 0x9d441f4563894e118c4424561985a272c4eb84e51379157638d861d0e5515661ae8e108aaf058429b454f8e261c54195453b937a272c2728ad88a6f15740158560899f11342378c2d09ca272a242c01b01c50e66066839909460d3c58788e9035a133a1ccc399090a256a267c46108c621aa1ccc70b0e1e33441cc84cb8c4e128c75843998732256a242c9190733012c07bc0cd094e3afc07b435987221754042824706b21bda1c8c5d518921c041acc399164d0d4e22789cc8677360c00743138e362d1a179cafd15964132136c5a70d1a176c0da81ad1d3a0fd403341bda06e06f210bc267062508364df8f7d13c5034e1a989ba8057034c106800f0056153c504420d8056153c10b826d010a1b3419d820d0efe1db2136c02b0a9e085c1ac83eb01a6132c1c88485130a266413289f305e61c3c386870b137611344f382e512de3acc4ef85950e121ef43f1887504d9132e1ac802b0a9e085c35b876c890b085c4978764887b1a1c47086f8887706d42eb43eb8e3a2f821cfc43d18290cee1e886cd0056153c52c8f6d179e13848328f90849b184c6a542178056153c10b83590d861dcc7c4896f06b2085c71986c30056110438683eb0e1e097c37e8231046609f44c24217842e3ef41ac833b1332099412680d3137611344f6839f13ce16743de88750fc227cc4c2802b0a9e0bcc172896f12ae05c458989ab070a277c0d9904504d90e7e1ac839e87d700ac2a783ea884319cc33a87ae87d722ac26c853709b50cee015854f05f60454609833b0e1a141426d439f8056153c5da424d8056153c1c887710a0e056c7c78a471f3d085e015854f06b20e7c0698217049a26ec4f689e7133211342ce826510b61ef443787e10d8a35bc3b982e304d9085e10b89f2873f1c74369876c842f00ac2a78216849b0d64015854f04990e46386802b0a9e141c5fe43598efe00aa02ec597005900ae069802b001e017450442a386420dda143c1150fdd081634b86fa83b32a546288986810f169430685fa80b707246c4402b80ba034c102805b00561c74363876d0546081402d805d01a600ac77f83910d8e1c743b685ad133226ec4ea80871f7a057c0aa863513e613d41438a9b0bf621d41bb895710222d8c05c81d885470f442d68a5516fe241466685fc841b0f44385870d16fe19a43cb801904190a1e2d686c70c2e186437383770cc636d413cc193039d016e102808700ba034c02d87650d9a0f4452c8f6d1f7613841cf810f022e019c151886c80b70a1c13c8fbd13f20bec02d8484854716cc5174279850e1b3413c876c80b704540c882a300f6196c02d42a388761082143c70d0e1e17847fc8761187109e61e88a591eda3eec7fc8741040619920eac18b03a90816069828713760174043820513aa0d6440c89e7079a27b40158843105e27cc27a893711fe230425d898504f216e41f5887510222e0419680a9099623642ea85d90d2a0a8a265c0d30e2214ec75d43eb8b3a13d439c87351a52133c16386730bd2071435487910bde212c1b2860a84f327b42ce89f3089a13d447f88c113be09e475386a910ea21dc40880dd10a22e043fe8d7314a10a1e02e80d3040a27544f989ed137613d41f582e3050e26641608a9b10ea21bc40887dd16c623fc460826505320a5c2d18121013607d43ca4287930a017410283eb01a627544dd89f309ea021c1ac881913da113417d8fbd0996277c753859710ea21bc42d895712de204414386191702125c196835306ba10fc73f44cb8d7a1c7426543eb8e3a362a1acc9f301a626ec27a880f152a2d8c5c087390e6a2a6c05c832d130a0af4335835b133209bc1418557035a06d47de8f6d06b20fac75d80a90ba9155e08a82fb056914ee2d5907e8a6f043c37744cf8e721cd484582c70bc5132e3068ee50306169438e80d318e2296c0d687f88963088c1074205840a034c301802a879b0dac1e64485822a0bec3ba870d0676144426d4417807200d46cc43cd8a6e34421cec5b10392232a1a9c9ab066e277a18fc9b31416273a043c0d3010e003c369805d1499095612a8990854f2a543ef826d8582332a12ac9d713a6273c3368e1a8473169470c421797a6085a043c23700ba034c11c808713aa279c01589bb125e0be436280a90eea1c2c386827904da175c12a85d5073e26141ff82a3835a0c7a13cc9f313da167422684f5126e23fc46089df06b63a9c71f887504d2099c57b80dd037a1eec5038e2284db2b7434a810f06750956042835309b2043c5198bda837b14ec60b408781a608e4040808500ba1c7474481a10da6093c0de808704aa27544dd899913da277c4f9835b089a165c27a8e4684ab3a241278081010a16b43d389210be108e602e8205042f1b140548779042e35bc12286f916ba2ff210bc6c50ef21dca102c05d17a5076660f896e837b006c2d78605031f11941908e38810f1694773405d81a6155c2ac805d010e158c00741778c1e1694151408796be017602e80870e3231e4069800f0b5a1c6436785590aae093c12587ad1b6a19a430d8e54810f034c043805d125e00aa043c0d300ba24bc297871d02ee27544dd899913e6113427a8a9b010e21ba0bbc6cf0ef21bc2043ca690b5a12441ae82a712dd01762ab80d30d8a0174007871918f21dec30a824f048a2aec2938b1f072a2c6a02ec08701a6))) (q (q (ReplayFast.packedGroup 6 0x27a2008c44b13ee2bfc443883312b2129c29c82eb03da26b41b2808f01ae182c243801101e1182e065898683db2564253860b130d07562538045155e309438688d10106020470086f51d0207540f6460b8196182c244870d0f85182e30580cb068221fc1388281034a25c2305c0cb04e6379c2b18d6705020ffc0a18e528c0726fc27a89f686272c7c1898f148ba31c3c38680cd1bb916f61ff82831fd2120429245bb8172032c23789be8ae30eec3538646898f01540a185b307fe0c6c2b88066825711841a4848b00aa176a004ca95101e113c6c8873508da087c09583ed0f32014c3e387f110a6131c05d8009013a315a263c80f089e11b41f68821066e19ec05d809d0136208c31f84c68827002404d84c71a7e104c1e045818b9e3eaa1c1c79f15d50db61ff8528863f127c69843138892019413042ef873200ac1c742a780c214a202ec5331cad00fe52282ef062610e401f8f5f01620174153831f06da22bc29c860286db02c421c805d148a0c4c153803f05de0db418fc9d71366414c43a881117020c7c457894e85df00fc1538a4508720a7e2b98c7e831f27dc29989ca807f02c418982a70c2a1c6c522805d087216ec457803f13ae26f44fb89e11fe626b40c78b81101a204c4078a8314d21fa451b882f17f634442b3899b06ba0e0c2b98be91396070c4f78755098218ec2de403f8b7622bc0588313054e291402e8439007e26fc10685f10c062e042b9880d102227343f4887509821cd41da866b10b20e6201fc0b10872017452282a70b7622bc1778bb70c2a1c6c058805d054e16ec457803f053e2fa41ae8e571326262c4c68f6f146100fe30a871b00ba02c418982a70e720af421c8a450b7622bc177826f04fe02e406380bd007e16042e8861a8b032fa435a8c6d0b0231aa2e8cb6310fa2032177c8b111de249c4e789d91366183c18f8e571702264440688110ae62a0c3f48aa710ea27043ac84c10e6a1cfc1f182ee8b7702c418982a7148a017421c895112b2253c4ad8b6d1cce2bfc408894b110235f422685bb0ba10a9e21c8827129e209c52282a706db14e44ad42a7904e0c4c522895912b6185438d805d104e22ec02482a71cbe02c457e8881152a1ce415e8a9b128e25441378b9304fe2554062890110c50a9e413894280bb1c6c1b683130c2a1cbc29f843901620a9c45784a70ac215cc81f863500ba27dc7f9868f1ebe0d7430546358e221194233867d0392327a02ec71b0c2a0db439782a7094e02c421c8f4d062615842b9903f04ca14fc36589d90c1e1b4c31a907d00ba3142369d03f0582158427186d31cb21cdc297887516e61ef42cb907c8da719ac336819713a51b2e1b6853f06261c6c30a872f054e129c21c85610ae640fc2f080b109c613d44df86f3058214e444081eb152a19ac3698c50854f185421c836d0626253c36582a70dde15cc2b046ef8e3621842e280491cbe138c4ac84e9129a352451c8862854f1b2c30a871b08720db429f8313129e17843778861054e012472f46ef929613d44ac42a7862614fc4ad8959128e373457f84e904ca2204153894c8d97318421c836d0a7e253c4ad852f15fa10e429f855b0a5e1c6c30a831309c602c44408a9512a2256427a894b10c2117c0248e5f0d96251c1608e59169a19ac4aa86d3832e18d2365c55b08be09bc52985af0f8224221b6cd2710ba0db2325c4e90c962732354c9d913ae192e17581ea86db10e41b685a189c600ac3bd85a10ac118d630a871b17d216b42af86cb0081182e5f481c31a150db621c80b10c1615cc63f81950ac20db44ec894f136622bc57e831f1cea220a1b6c0b10c1615cc21c8c7f032a25cc57f8943110e20cc4408a9511062bdc40884390ac202c42bf86150e3622bc0258495092215a406b835d02ce2fa407680b912ca0db44de861b936a2e4c4dc419584de1e046f082cf0e962adc7f481370329182e1898d350c1622bc4a5861b12b6251c59489588c3710e44b3460f889a26ca305c4390162185438d83130c1627644fb89bf09ea180a305c9670bc214e4564888311022bdc54a849106ba2fa462881c31a16266a302c539159229e46884603841a26747aa8ad1153517c681b802b0afd17a633587368bc70b8c15985e185d635421cccc5d13ed0e3e4e189cb0cda271a1b6cd8f08e2063e4d6833713c102c60588615175102c6058836d0632063c693436d8b4a185438d80870bc60e3a0c7c5e90f0e1c6c30a80b107320db4259877b0f02006c2d28bb90baa0e3c025866b15ba1a5436c80c7198e08e40e7808117de038c0768167031e158463f85e10ad220bc4168a9515062bf44fb8b8d133915fe2268c0687330d0c1b88bb9071d0db62f487870ef602c42d2861511b20db41a4846100ce17544748bd507321b642538c7f193a0d742bf8afc8bd3185441a457f91062bdc2488455129902c638d861501621caa1c7c5a5071d02c630a85a50e3619f41398cd101620e3e2bf808681631e1c3c086150b4a1c6c33e88e504e61c5c233877b016202ac2258cd106ba0e3c2f488af06ea16422f4c56118fe16944a5895b192e1a3a1c7c6150b4a1c6c33e827319a2020c0408377039e1c6c2d286150bfa1b642ea838f128105de38d80870d7e05da2f1cbb10db2352a2f0c3191772259a2ecc62f0e5d168e6a68e2f0569161645283028af3) (ReplayFast.packedGroup 6 0x2adc0a0813700aa19ac3c080ed1d2607762bf871918fe1c6c38781dd056a0ae417181ef13121c6c7ab8719048e220442789831f0a1922123c71918fe1c6c3ae82470d4a274404889c4848f274c04889c683bb3d5c72287bd110620d2076c29f184a21ac13f8e450f7a220c4a3895305e23f2c4aa4021968a1c6c38c870f058a1e043a4874b0286138c1c8802100ca291c7fe851b0a22147c1fd857f0dee091c1ca818116f61cc408e80ed06ea05ec04180e90daa329c140411d933a21ac4f189bf13d6099483940ed8e3206042f086a30f021d2428f85110afe146c63f871b0e1e1c3427183910eba220c440881115ee208407688b9136e276c4ca89c51a22125406c8bbb09820c5468540ed83021e043a485110a3631fc2f086a30eba220c57b881103021d2428f85110afe146c63f8a470e96050c2718495166e124406b835d0fe603b405c8b6310ba267a076c2470502329c0d281dd0daa01ec076811c872b1e040a18b7b053e0b62010cb450f021d243a5814300ce08ac3808ad30f0240f4010852509461cc2010c71b0f0213cc01042c58f021d243a581430e161c4439486d300ce357c770822b0e021be4624857d207a128c49a8395118e00845f486bf0d82289468082c48da71e0403283fb17622dea1c8c7810c4221c434986210f021b4a1acc39106b2175a484c62316e123f64b6866d12d123861a485da8d1f1a3c4a54301860214e4015898891bb1e0c5a148cd818e233246ac01d0b5634f2468cdeb0981232e1a38066918f1d24652874a86b30d641148260917716945b4485384c21bea33fc27104e601ea2dec5bd0e9d09b6429867e801b2a143448ddf14fa00340a1826c8183030403d443b8d3e10ea0ccc553033110b621685368aab169c3408ca28333155401d4093812622940cc827784ee01ea453c42902c200ea44fc01d0b62327a36dc5cd0915194e35c86bb007519467468cfe8c9734ec39a40118d0230ec34186bb0ca61ae435a86510d6e00ec0ad80110c96261c17f86a984de0ae2325c64b0d061a0435d86530d6a1adc35c803b02b630ec328801105fe0ae413789888c971adc35a868318761a0432886bb0d7200ec008815502c6056c36c86d70ca61a8c33582e305fe0ae438a870f09c21cac56684e30db631ea008c15502c61a8c33580551f1e1b6c15e82e30c961aa445382e30022158444f48a7859a0bfa354c9f71396275c4f089e90a661d742ca888108aa208c132899b059a261a325c2bd05c627cc39b886f15061d5c4fa401185c631fc35480110c96227e48689889137198c33483f707a922663b6876f17b2058c01d488587fe122243fc0c90286121a43dc4a7019603ca436c4e5139921ae3c08c2512b5218e4d9899113a209947f7429f8ae6148c3c0829e90b30ae4159815b06051ffe8458567020610243ff429f8ae6148c0c0897d053e15cc291818112890a7e43185730a46060414f8c252122157438c898912f602444418af710b22602431c5730a4606044bc485f85f60be401d485d984a252a14fc52f0ae6148c14f87190eda1dc412982fb148200ea42cd01912ed212e287800e907f127c3f8848719c2030e061807a906b2bf44b944cf95ee20442bf8113099e4082415c20b1261204e2748d3b18311fe63bf870d1cf51fc628a8f108fdf175c2ea81b506a2019a3f1c0cd0a32121a3eac95b03d625623e0c23103711e9e2d683f71d221e9a232c533136501fe387827c80fb119c232807b80f601fc03e803a8f4f19442fd420d841a3d523cfc6b50b5a1a1437d879787e21982084c10909bd1afe36086bf00751e561b98c648ecb16b46a147618b5a31aa3a9c0cd00cd007e2558045003d145e06584a10a2d1c266ce8a791b3d1bd67618c7c8cfb1fa4437462b808a18ac0d98eb317523c1458c870f04e60d0c33e46f38a863112378cec3201108fe3aa823f0eb11b8e2a186e28ddf1c3482480cb20b61452369c7490baa0ffc44c46cb9216243c49b8c2512351a9e7c4876f085a1dc208ec083023a3e1a0c0c78103011a3e19b89488c7f033450844758906121c20085fe83030b3c3a68475030200ac286804288eb0b3c3a5874d080609bc00c8e9317fe019c61b80a71d710606167874b0e9a100c1378db7044e41720bbc045127901061678bb28077004c7de401f888e18c41d840178c3236ba00acd9f0a862f92009c017002a004c00f863f212618b401d804109460ebc1a781811b9621144ae401f8c7e424c00f84af1b95007e00a80170026007c020803b0c7e424c30584750c5a385c1d881770862003c50b89251e32139449c8090830318fc849862d002a005c0098041007632f46e584af184a060437a83b08cf718b457d871b03a918fe6e5863f002e0054009803b094e19ec3c38f4f0c5e1cbc38688d08cf718fc25390991e9d18fe31f862f1e9d18fe00a80170026007c31f885f066e19ec3c087870ef638b423a8f191ce61a3c415800f007e33ca347c44f170a024233dcf4f0cf614fc78c467b802e0054009863f10be007c7a7867b124a157471585950c1200ec0f4819f16ae381a33dc55d001d18fe00a80170026010401d81770c4233cc7828f4e8c1712a4305461b8996226a305c62d1aad145e28b848683db01841018ea48023275c305888315ee07b47af80111705182e4eb8aff13ed00464ac8011104e)) (q (ReplayFast.packedGroup 6 0x14c44c884a9142e150c4ce447988f206b4062461d901e00246c7460f870211b2232c0c50e2d0f7604683dc804b0094232408f8a72023a301c16f0cf5178e22f86f08a33031428c4195803a06522b8c59d0ae1170636385c085bf044416f45af80fa3f6a279c27109e5054e22f81528b4309c44fe457d8d6a1d82231c45f0de9046e3638816818b118408d407b818a01ea085c10b00f50446088807a817f02fc03d40bd817a01ea08bc11700f502ae055807a8237118c03d40a7814e01ea04bc09700f5006e00d811a8033006408d456389ca422209dc27515d104c609d81311055037e17589f6815f02bc06f452d8192129c077452592a62cdc4a445198a3220fa28dc0b9099e2c0a279c1ad033913563be871919161dbc367819889672394480807a892b180c4ec42c38bf20b0a13bc8ab0ca10436086807a84eb09d413b42c380761b2458842738a860b0c6ce41538192143c24340e38196129c02580f7174e21ec0a9849501c6211413983511ace394c140449590f6129c5d381530ac6038a233c08110b1119626184c102420c4450a42d188ca0b4450f8bf90e9111963a6852117fd0f7640688110fd221d426084c31b220f7408182c719b9108e0b187ac8787117c7618483090e3ce41a585fe80bf032c02f43b18bbe003c1d8825507861a944aa43c38bbe003c12a802b12b50ec601585df1f0900c63178031074f127c3c38730873b049c35280311302254c12ac45f10e6129c0658e030e1e09fc47a82808427348c53b87b683b33484519841b008a0e9a093c03f024d070e35f8526824f00c408cc8271289033e1758988816f117c08c84e11f82033a021c43f076100c60078467115e003c25980310c3a02140e584d51d1500c60e18467001e187438d802b0086008401d8495007e3914018852f06ae164c4c48afd110622043de8a9518a23fca018c02b0086003c30e8467038600ec24a803f1c8a1c6c1ce8f6d0bc212cc0108e31024e01ec109871303b203e427084db08460f0c27185270a5a07040a08031016e220c06b87db051d084e01586ed01f207620e1c467001e1254015800f0e3618740218021007e2624232852f15fa220454a8c510386266c7f98d0a8063262472285e1042600c457e85971ebe41d4180860e83b326242f0825503b2220456444658c6a020c08c8465167e27fa259c467001e00ac02180210d4605bc01f8989102a07644404495895a360a233c49512890466233801b0106046224ac03f001d11962d785b100f50e4615c88a5041d0e1676e8bf90d3e378a127c24f03a50c563108a16832b18a40ca42478d9a1b3c01d41958b563caa08ec3bb1db503b66d583eb013f058c35385368043091c3c08ef3013e00843178962813f11ac1c280210c2a18bc1c88781013e1c64076811d032a1a9c123856b0b420b144b48315066e1a8c236880d14d609644a94195823a027c38c846b004218b43c0851d09661cb208ec0210c5e0e4408e8195048d047612380ed013e1c642358385023a008430a862f0c0e0e443c08a610b421a9c16283150d461adc7ab8969066e11b4406846514d609644e2446588d60cdc4318d370a62193c132899481db008431680ec813f0084316809f01db18bc4b0409f870a04740108615048e060404f89c5139a03b42b5884d1381027e123846503020e1408e80210c5a185430387810ad631fc24a89eb013e267224ac49513a216541b28b770dc6138c6ef89d2892b11ac2728bbb101a2a0c5348a9320f11196010862f072225a21cac46513610e16010862f023a11544b2437592c22cdc4b5435388aa25ea123c0210c5e257208ec0210c2a1e04279800e80431e04010872a81db0ba44c740319592273a010c11d00422adc3c080ed0e9a04ec4208eef1bc21a0c33583910e1a1c6438d85e1006213cc24384a3093e122c25383df12b60cb484b82468063391438d8f570e321784018857f0f7a220c4b58973048e354c4b08969070a25e208ec021156e1e04076874d027621047778de10d361a0c1c88e45168a1c6438d85e11eae0dd4018857f0f7a220c08e886b1aa6091a08ec0210d061e040768de1168a1c647778e4507221a6c3a6884106ea1c6c7ab80310afe1efc3f587bd110617841a988dd18fe091c810811310da04721a9c78101da0d4a1bac71b0e1a121c251848b094e01246e3801d14e50d4e7778944853f02dc03d40ed80421a6c34183910f022c845fc80ed0dba0d4c38c876f0eda0c54122853704c20a7c353435380422adc0a0869b17f228841c88683164201541a99091053e17842bf84e307221c3c38d827f1eae39143de8883048e04721a9c39100421a6c55b814100aa23c44ae43158ede058c3b640ed81da2d12162c03b0a6e1b14526421182c61dba0eec353137d03b60108ab700aa1c3c749878104221bfc35180210d362fe451083910d062c8438c871b0e1e2adc0a0813700aa19ac0ee857f18fe0e447ab84e30f020a7c0768e450f7a1efc08e88830fd61d7417890788423008434d8bf9144215fc1c8868316421c6438d8f570e1e2adc09b805509c61a6433582c50892021418a8375053e047472282110f7a178c441824686eb15fc38d8f570e323d8c6f78e4512e617846438246862b3c0c4a5895112a62ccc4a442c580421a6c5fc8a210afe0e443418b210e3231fc38d8f570e1e) (q (ReplayFast.packedGroup 6 0x742da84268db7069c0d88067021a3af2369c07d022e137c79d83888d9f2b2c2fb469f9b7202146e045bb97020cb42b38cdb1a210d0e2d38ccf0d12329c2ea8dc1069a0d0c0428db9084d0f7613a8716837b26fc4648819105e06f46608e411ac215a406b80d907ba059c2dd80f088c7003c23180cb15ea359a34ec3490275179e2308487090603245088cd68ba300844fb89bf127e23244f5800f139a369c04e881886ff032c1bf45bd817e121a29ec15b0031148613784b30416286c41544278cc6199c21383d489ab1f9c0074497810a3efa0d0c085010214dc0d0447981f20a7a07bc4a701ee017a1ccc6b50cc50e261c488a509b6137c212803a8713045451d43858e2a120a1bfc12b036a2a7c244827f069219fa095c281050a1c4c095867e825b04b45fc82d506fd04b623c83851532033416b848b0ba60d24096438587120e14551838f8b5614f21c4c47909160e161a8903886ff14845fc8a99036a0dfc141871311c219fa1bfcbf9036a148454c848106fd0bbe1c2826f05de2fe42868741036a16f4141837f8bb6383c29e42ef84de11e45708a990d3a03342e88f1b0db61c5a129c19917a200ea11ec13f056d053e11382b68113094c57140238efa1c643968a45095a1df438c80231812250a011c4ad12a2159424f84ad09520bbc0388953004616543a885f104ca0dfc1c7904e80471d442f887f51032210c4a48d2b0a4a16541b28609092e08f40448a7b029e1eec1c487a900450e3e582852f0a490dfe40c82ef00e21d4424f85f119190bbe17782fb05f200ec3be8719033239e2177c2ef06fd0e0e19b866d17022a1c610437f89aa12b44aa838306fe12b44a94383893e12a4256877d0b3a1d442f8838304ca01c21c1c5df0e321efc3f585250a5e1dcc351872b0c0e18bc79242ef8efa289c177437f8efa31cc177c199191504a67ab89db1ee626944f18383139d0096399835b004a1a7c17786cf0c0623f2012c73306fe0e6409486c506b61a7c012866d12660bbc36784af0c5a22f4369800f071e0bac39887871b3a39bc36e437f8e660d6c17786cf211e1a7a11ec5eb047a179a177c73305de0d6a05ac0b51f550bbe1bf81290d8a1ccc177838f00560e6417586f111062e1c1d8869f04b20092378c73300560e64362800f08be2bfc3ac86dd0a5e3eac2818fc885df23f417786dd02de1a7a376c2eb1b390bbe399812906ca0bbc6d28af711062bf447e853f07310bbe29c853105dd1b8e28a8dda82531b1409446d5822e0a7a362c73306b600fc46241c58efe2f640cc876c83131afc5608526830b2c742c3412993b619b44f24025925622d4399802511fa05bc84c86dd02521dec369800f1e9a0e641c7818901210276277861c804b276c7ab89dd0ce619d449588f30e6612b425384af0dba3d34369800f0d9e1b8c2268365071e1b1436a8ae71032207404e880f1042211c6be84c1004a18ec0c285ee825304a40b7896882531bc441387191ee61ccc1cc89db13ba19d445a88f30dba3d445ad8883110e2bdc5c3883311fa180c17586cf06ca381c0478ab3071e036c0e286ed0252079a378c4130c5e25a2376c69f09c63d3422f84a71c062312371c539192200ac1cc46dd939e19b44e946d58afe34dc3df83370fd61b12369c9b90cda26d2367c9a90cda2692362cc9121051b062b08b768d3f255433689508cf706643b943e98ace15a41f48ac28ca30ffc1aa46138c2602a2327c35d1b4901c6038803f12e918d62eb87ef036a06b428c456d8abe01ea2a3c49f1b1906de25389148317062c0db4409857a0c2a0c4c61d110101c64ba8071133a1c640c486211f1501c62a3899108122634007898f0a660244441881100e1151e4a3816f12bd15163108a6c8813257c0c489950c36262c2a2877b0f0e26742f08991109a251c22a8409131d15160c486290e62129c4a3453d8b5201ea0c4c95f0a7e062221bc5310ada369a0c4c189086e264424f87872132257a21bc189086e262c4af862d0aca07544a34437933a14e44ca89930b2a228448b860906ca2f7429e8b6d1339084e29c8883042506264ca800f131e06244ce8993131a113c2ca88a1122e237c010899b09de18d439a8d29125219dc3d7879101ba220c2a28afd102a151c3dc41898312264c007898f131a00844cd84ef13160cdc2278995166611b4336880d132e29a4582852f20f1104e253872e881325d4199c255001d0c4622381498c622f0a096c67f050501c6235844f09ca11bc45089170042266c01f807113160ccc83c84e5089e206457b8a95104220c45ef87390e6a130c2b4821f0136052479140718aca113c010899b06fe264427488a1122e00fc4ca8071101a203c40887e9105e21d45ef84c10ace1ce439a83e30812087c41e40718042266c227899109d211b4316837f00e204b443788790fd220cc260856703f60c44204833d867a1fb421b412d9326266c227899109d211b419687350cd617543858893172101c6010899b089e2644274846d1b1e11ac1bf88a1122e32141988635172634a439f878d0f921fec0388821105e22045c8812d211e15144ce4071889e130c2608413020601c41e04635931a13bc227887510de21e44088af70fd220cc6c7846d065a0cdc19c898b0c6a130c260809b0242193c4c885630ace040c20488088c9f2efc72446358c5a) (ReplayFast.packedGroup 6 0x6a40ce877303a5087638787230e4a1c0412f822904560e6a0ecc129037a194c351871b001e1c640bb870f1d8641041e58d210cba105c03387d117aa03247a1852f00e22fec4bb8981092a220a0dec1290e36003c386870b037a0764761821d0ac6136433085e3075631a210ec70b025207647a0871b001e3b0c38c8177037a01c417880210e1a39b4690841711d22f5406487230e4a27ec37b852f0cd6256416081ea83b31c3c386870b0d0e22443318e6d04421bf439086fa837b1c6c007870f0e1a1c2c3af80a5119e3d0408784df071204fc20b41298e361c640bb812913a2268c4e789d306ca182417587048253008438c81770e3614e409489e913c226b47d889ef1c4218242b78bcb051a1c12094c04d0e3205dc29c871b1eae003c387870d004a04a430383df15fa220c440883b152a124c0de8333171a1cd439b807109c613ec27c82bd12fe120c19681d90b86158c0cf8027043a021442c8fa103ca097c107817d0fa512565c3825912a1124e25381bd9292254c30489508253009438c81770a721c6c7ab800f0e1e1c340948afd11062204541828b152a06f419687350e6e138c15e8d770906129c825842799f60e2220bc70d1aee121c2518d20875700746e3436d8e1e1c3436d81b1034e155c26b806701860a7a13bc71b0e1a1c2c2138663066e194c1b681ab04ed03d607a8652874b188456e87ee870f1c64387870b10b23e6460540f5809603d219bc503001d03d60b88787095a2d0c07a86e102c2163a161cf1700dd09866fd83f50db901be37e8f1d04c100e628a87531d4500de62082bb02ba10b201ac265133100ce4fa899913ce277c2ca8d0a801719a4212889a800b187c2d682c2800719fc38a84a501960eaa000c8ff0006238c00088f7115e234a001c00111ee000c52289068007000c00088f70a8e23bc01a80390a721e7424c400391a6000c477816f11ad000e473800311e60cdc2268035007200844818d7d101a29a42498cd30d960012001c00311b500163be89068007000405888f68003000448388ff0ef623fc00089070e32105c395400191fe00e401b849511d6115401a8543093620744238ab31032208454a806f000a000c000888b006623bc010890309d21304261838718321ce433c86770246002a1c3c49511d6115401a80390a86126c40e8847006623bc0108903006e2acc40c8821152a222c3784033807212544758455006a150c24d8af711060e9401c8037092a23ac22a80350a86126c40e8847156623ec01984170d461e1c1c388f30c12396c47143878f0e169c3408c1b0dee11046e08660806712544758455082e00dc0198035111600e447f855912061b2c24d8819103a2a5441087f7108e2b3c2f585ed11e6164c2ce86a311f61a042ea832d0de223bc3c386f70862111c1c388e28de301342748c190e721304261821f07c6048c6e746cb8a8614c40bb802311dd156601088fe892b23fc20b85df0ab2125226ac00f093e1e0c26a4559874e003a24ac02b120e23bc3ce802b120e23bc29c80350072126220bc5df006e00d401c860711fe12544798595159e210c42488390fd6105c473855911d600ac5c589071f5623bc29c84988ab323fc31688e3007200dc303849511e62b3c42487eb006a11546d3849b11de150c0118176892b188447f448581962c342df804502e219fc24280f2886f16ac2d486f0845f099c11742458c2e2c6c1228a96860301f4086829e811b0bec15982b5020e303408885b300d62844045c6b70cc101b6180897c80d7082c1018111020e0f24033406980422722028c8010781013e1758708809b24dc487890b009a05bc493404d926e1ee448587e7001e248c365893f0a86247c24a893b09de01a4035804f00da01340288c89121e022c0468e41086e20c448d881115ee18cc25780451afa156468846cb92161f9c48f8495127624dc3dc800f124613bc034806b009e01b402680511912022c0118927086e1dec36547e7926e129c48784950fce18bc3c384130e1a1c3c12a89128fcf24dc2539099121d1ee649b803f1225094e38e81c58efe07145ec86c304a51a2608580668b7f16fc2e8ce25034a03122dfc0cb1c4a06bc78645198682120a24ac021126d10ee34083988687333c24a843b0d121754653834307e63f645fc9038892b320c67b42418cc61be421e824104c10eae1a08488874b3714475436d9e62154426d433b84060ae20bbc3a502ed08362ea85d706a2069c0d8851900cd07763c39098837b20dc43785bf07561cda0bbc95b06da1ee44b9833b03ba27340108495137e27dc4ec88c9127e262463f8177013a2a6c0de417790f220cc43a88110f7225cc1b6833b139a26fc01089f713b23d54720832d086205dc4d7820d186217421b6c9730f7200844ad85d90e1a1c3c4c482558196359c701825505b7122443f836c8347008412a8153017e0b6c61d806704be068a3dcc7b9094e256a3dcc7b9095e256a3dcc989135e276401f85d08f5b0f4c13a47a98b4e1f923c0c5a71fcd108e18c842e86af0d5c21143998b5a0e623bec02b11d51dce3178255009210623b0c31911f11d2613a82b88e8301f42d78cb509bd1b6e2d386db0fc9158e67f853709b114d629a856286ab121c24484c706a9042603e8143027e04241e9829e8deb140c08a8551165d1bc605f84888dbb))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac4c34075821a01d413980eb12f909ce38c8031021a31fc010817700ea2bf44408821152a220c57b89c108aa1c6c004870f0e1a1c2c2b085230226399c829873909861304257866b12fa0af407c83b51e060ad445282b91d3209f41818223031a02f45a48067067e0e5c1954259906616ea03ac0090e3205dc38d8aff11062bdc03a80eb04b226046d389770c06257212cc0eb006225ea075c009094e008408680310e1e1c3412c40758e3205dc57f8881152a220c408810d004200c463f85611cae399c39c82bd058e0b2403a897b13621ec474c4075821a1c64010803111022a542b08739057a01c42bf88211106204463f870f0986130407c83e3056a2294181814700ea040c3e587cd0f8a04a405d8029157101d60868031004215842bf888315ee220438c81770e3609a406c882319a601d44db4009821a1c64010803102ee25641398561129a252c4a7889505d62bfc0758009110109ce0868719004225640188c7f02ee1c6c385894d12a6253c44a845505d62bfc274884d1102252454a88210996130c2608951076a16544948b930f42383472b873912aa19ac33b82690592198402b86530f92051c08142599ace032c16d8f9c80eb115438c8031021a31fc0bb82591032220403a849a84b3115438c8031021a31fc0bb870f152a208439c84c3057a03e46ba82b511060b8c3ed8af704b1089e113881880a3014c02842598bca126a127c19d00ad043604c871b049e254c127810d12961c640bb82eb006225341398948849f05bc08680310e3205dc38d8021049e096445c89c5136e0a2e1758d9d013a220212cc71902ee0bac38c81770062096213bc13300ad09664b2896104e6258a127c9e901be272c4d68273137908be31083a6821b043411786ef128508be4a2816f12b90006000822e809b01346e7409d809a0272118c001009a0fa208ec04d00020472109c04d0002084a113c04d0c3900260268008843b01343e9420d809a108206ec00101b907fe000804d10ad07e6000804d1af103ee026800101f507c60268e6e83c7000422e41d5800232b20dec04d19e106ee000878e8363013400081f0834f00043c9419d80021e2a0acc001009a28120a9c001009a1eea099c04d00021eda039c001009a01ca094c04d0f31014e026805281eb01343d740b5809a1e4202bc04d0f1900c638d800f0e321c3c386870b00ae0cdc18f8fab093e03d479c9059022a02d43358475046608c411382b30062382c0538159033900c67d5832d02ee00c412781e3022e16bc1a0852f07be134205ac71b001e015c7d5833701ea3ce4196849f063e135438c81770e1a02d40948031013234841ef84d90a5e2bf44b88883004a0a2a094c1330e1a382c3f881ab014d03d602b871b001e127c7d583370e1603d434085811c160d442aa820d0c6a223413b40f58e36003c07a810d8c5e0e9a07ac71b001e127c7d5810d02a6026407a8f34821b1c6c0078fab066e1c348168d55093e1c2c023860b117e34843f190410ca631aa02bc71b00ae069c387846312861c6c00780570946043409481a703621c3c38586330e6206f44258ec3037630ec2e28855035e2d4411282810dca28642408768837b1c6c00780570946069c38c810d025205dc387846309961c343858483090e0d04066807b00ce30ec10080e71de233147cd80710bc20af435181c104ca283444188810fb62e1c3ef828f053203e4597852f12a2254c2ca85ef091e342a0d8c50d207218fc0fc41a78e36003c02b895d0c6607544a241298e1a142c558410d80ae1c3c38d8129001e132c086802509460f0c38c8177037a138c0d88855057a069c39d41bd8e36003c25183c300ca1c3424184871e720d0482c80a71bee07fc0d4838682531c6c00780570c5a04a40ea895c8363009439a886f15062bf429c896682531c6c00780570996043401284a30e3205dc09481a790de2a0c57e8f5d05d60ec43ab41298e1e1c3439a873709c60af48258427090d043602b80210e361c3c4c3846312b1015e09480570d2e04a402b870b03461f9202bc1b102521c6c007870d0e163b0c0de87e500ae173c79c83510692019c2ff810d090e069c3918358837b04a40d881bd0e36003c761870d043a3ce40ec8474843b04a40d881bd0e36003c761870d090607662538944837b1c6c0078ec30e1a06f40ec84df1e720fdc82341d98e36003c761870d0e1611d43928ba903b22f546bb8bdb014e158c63184d883b31c3c1a885d31be506f638d800f0e161f940d680570b9e3ce41a4810d0fdd015e386870b00ae17520d8c1290e36003c387870d0e161a043d481b11d86065c6cb85630796019c0de80cd035a0c0408685571d7906f638d800f02521c34340870b03623b0c6cb85630796065c3d4836d12b906c609486810f52068e0d881b512b904a638d800f0e1e1c343858129037a1ae41bd81d90d0e068c2b190050cce3f146538fa1044a088410e804b12ba21141418dfd114601ea10ec62f03c9068e09481bd0ca61a8c010871902ee1c6c387870d0cba068c08a82bb05720b8c0b182bd09b6138c48689e91ebe27844d6875503a72e2412c41a3825206f432e8d2107a61ae40ec806508921a1c35d86a300421c6c007871902ee1c340388a0d11022a5410e84830912138c0e9895d034641344ac41d38e36003c387870b00f6) (ReplayFast.packedGroup 6 0xcdc4eb836d135a27dc16d8ff3016221344f4436d8012224c4ac4279849209e219bc53f12e10c4e01186bd14120cdc18942718ef62a5a0cac5a906361752073c271174501b60368c7f0ef60db2036c38700da0dcc317800f032a117c0738071001214bc430877300923b0c401837f0abe2dcc75e8ff51e623bf21bfc02b02ee0dfc012839d1cc1039e015817701ce3d741c3c03f00d9039e015817705d600242b980e706fe117c018852f0d4a368c4408d331ea22cf403682db04de31c407085a9071e1b52073c0310a5e3bec329806520ca039c036428f80120a3a1b6c00906da1caa1b9c37312cd0dfe4e983738a7214c40bb802b00d10db61b981770a720db21b9c36d005614c4034428f8ee21db417d86c3051d0db63178966851335744218289159d0d664d1845713a103ae22f850d1dc6043c6ad87ad01d50d2e1118bf886930d3c56a8711086d09663888486842718c422183b280bf0114466805e80870dcc02141d183a219ea0f4c49f10c901a6034896482df204457b825880d301a400481e902de0b742b041e9929a06ae31781958012104a0b7c00902de26c43178413129905be0048bb102de271401f897a82df1dec0b78195138606ac4d08c7f16ed06ae4a680090f8505be0b7894c832b0d240ca877b02ed06564b28629069606ac0ca897b0366084c024803f03d1084e004897b189e06cc0d589b10696268403489cb0ea222b405884ad0afe27144e08c7f06ca2cdc4268cd90aaa172c57b82ed138e19d410941ab8696002448c8049035625ea1a5c00915f625321a4c0091812259219fc54f04e90cde04280810a6d0b5e234855e82e3050416b827e81df05c473480ee8657208440c4325869e0ebc1d9841d064a344c67243138ef62934189841f1e290b9e004826f0416119216dc4a705b50476173811c8653032c5fc87451e510c7e062848a86030214361885285bf04cc65842a780ca0a9a16dc0cb06fe3c2c062428f801214dc01d8fe5191503ce06584a5008a31f476080f2850f147c34c834b201908a638a85d0842b2754297853316f22722095c0cb036604aa03fc35100fd06ae0d58802840b072444f41bf80c208141148a5c835706cc6c18bb908fe04aa0a7c7111dd6031209dc62319cd049e06481448213045c3a040b78b5216ac05e407f8d2a177203ccdf7114900c622f8081022a01e400e8109006209bc12181631d7a138416583290d521c5c111807e8063042403c801d022a117c018850d19fe2cbc3a083c7037e3b8434d874e8063042403c801d016e045422f8985027614bc018814f11022a5409387410905049e27180a9130d00c603c801d02120454040813b02c6090c389802b130a14bc0bb8031016e020c22f84a3094e25640d58cff09c611ec054832b10de0dec54181270eaa073c30a8a908357042403c808308be1334519848b037e018448a413b822a04244c286f5016e2cbc2718987005602a44378a83027605da0a7c02b15fa05da084c07908be27e41e985b319fe3b0c1019005046622ca054c0250e6901e603c811502123af41018b2f005609d423380550152053c01583990e3d02a608a8109165e143437a82751d7a00ac0a7878900f2080c233822b00aa117c27087170b5a196405486f8829f04540848b2f0a1a3af401582751a9a01e4101846705960af437a815f09c6117c0188177157e0a7c05f89590e7221bc541813b95fe25f2084c07904ea117c0b181611486042467f407984ea0454041845f050e058c15d82df033601e4018871680f3117c13a8083050e058c5218cff07ae018c08a82bb05be066c0c981ef1e7210cc297802b0916120c38b813b0d46053c03c84a506ee1c7c7ea8526829f00ac15e80b7022a2a94065871f12b21b1439b886f150614044fa413b8056117c67f83b50a5e02dc4fa89ed1a120e4c3aa40b7822a020c22f81ab016e053c13a813b1a9a0aec3858ec31d7a33fc0b0810907ae0b7c1fb818d0fc9042608a82b51a9a0f2c0c8810900cd053e0a786811432065c1018ec2829f0d242d4801d035602dc08a8081048609bc0a781bf1d79053e3cd8613029d06fe00e808108be3b0c1078cff091622cc1e38ee11c5d06ae08a808108be00c459e81ab1d863af467f8163037e122c09d83c707a6019c107813f116504ee59e813b05bd06fe22f834902763ce20d5c031022a117c0d5834904ea04ec5338d4c8357117c0188b3d022a06ac6a6871304de1e6c314814f837e176c119814e8357117c0b18621051d02de08a81631d7a117c05b81ab051e02a422f8163022a3af405b81ab051e184c2448b2f02be055437a86910b2208520d5c11502c63af40af845f0b9e299c1a4868104ea06ac14f421588f61a4425c40b7822a058c5978ebd042a117c23e8481051e02a430880b70c26012c5a440b788be045475e8b2f09020a3c23e850f00f2245405b813b0be6316a147c0830f3615ec2d48286842b142c10a428d80fa045c26f40e781ce37dc10181170d5109ce01a885a82d319d43398056821b275481d853100562722082c4c9098a078c27580f481e300ec560824b09e503ae22f838880eb05ac0b4810500ad002638d871902ee00c40868021001201d44f489d71396037c57f8455109a220c44389ad10222bdc41984af01d615844de8e270a762d8c06b8167017203c2075c02100ea)) (q (ReplayFast.packedGroup 6 0x1cb2061c0c500120ebc070829f0186019c202847f0e590a860af82a705f6060413a80c501d60a84332870300aa030c1d782e181c20a7a153c77705a1057e0c08009018a0f7413a8f63017e2d3c5fc82a70076057c3c280c314223b8c1508664854f092c4528a1f0cc902fe0758093066e251413a80c5017e0ebc14f82a702be0b842c24181801203141ee827501d6024c17186a30cb60ec415c82fb057a05dc01080df066e01a44be84e91219055606280e1094e22141d740eb812601a40c080df001209bc48082e301d61c4422580c505ce20ac15e8df7059a14843518f170762020c0aa82fb02ee1d5c4418881170e2a5441083b704c237ec13d83b507e60fc41df806d098213a401f837d06b2128c31683a8877f127c2c443b78bd2037a075c00904de240455f8c710ada0a7c0af80eb07620edc150827e876f1aa43328eb51bed0ec61238d8681d7197c3548df707ea0fcc2454093806200ac1718f630606361c0498b2f01d60cde24f807681d700c429b4093805605dc004845f157e03ac06f84e30a063b0c8328093057a1ce44378a83066d0b860a182e082431c0c09043af818a129c2de43ab90ea2bdc6cf43a7983225f21cec6f31b390e6e2d9865502160ae21ccc57f20410e5e014816e836f120c0db848a872301c44cc438982ee27d21c1c3bd076e093a1bac25f04690dce05a880486db16d45be4351871e17341f343498ef2073202dc5b100b5044e08983be85a71dbc5238a28841f1adc3bc868316ca083c3b78ee105a61c2c5238c6a82bb30340c8815d026a006218fc025171901a603489c884f737dc1a885db035a09ec18f4325818a146415143138df215dc37d406b8412080c035803b078a3a3c34442f387fa1e5a079c6770169017e252805f01e50b160d980b70c550b0e35a86fa8547031480a41978062065c13a8117057622dc104803a81d70b4428680eb04ea1b4a147cc73033108e638e8238808f011c31384a3064903ae28680eb0e86065a121c4a5069106c63de81b0823b1efc3de881f0362341408e84c084333b4483842119de62612107c2fb05f200ec361868304222904212820f0cc90846341870b0cc6083e150874a840f307c06b8d9a839b3bbc167826f0e8e2d92026c7350e7234a410f83ed009902de05b8f2c833700a44db800910d1063e06380b714b905ae0b58b9c8243082c60688670db9044e0d387fc81830864151406f960e1bb2014c0290f0e01bc310818e80df00a401184390f0e0024235800f00d2297c0bb806f11061bb2037c06909de113c037846b102211b434789508163198c73186fc81571e1c84c895c80ef0024432406f813200a201bc3b51bf500a60908113005200243bd853f00de423c3168047015609bc1478bd900ee10cc0b18df705961dbc01b844316f61adc1078401003a29ba055c02900de01b4847853f022602c403880ab160a1adc3bd80090d4e084416240ab92da07344a9407780121dec5ec828f0c5a0b14216843f1e2901be014877b00121ecc089806d005214fc015806900ee03047ab80ab00de01c2055c44f04ca206c1b2896080df0304014877b024200ac235800904de0a3c5ec806f006e1dbc216815d048611a4103406f80521dec147812104de14fc01580c1004a044c235806d00d2113c05884f500121ccc3b58899083e01bc2348717033602ac1618d650a7a0ae415e873d10ea2bdc1ba40ab80c20b2c29e857880df00a43bd828f00121dac44c841f024209bc060806d0a7e044c01580b100de019405580b91e3634b43e086fc815711ac27a8733099e21d4054406f80521dec14780090ed6226420f8163024209bc060802500da14fc089802b016213d4235873300de359417980b90156133c38b88750b6e1cf400d82bd07210bce0dc8fa7024102ae015846b0e6602e405584cf003621d450e8390818301b401481210ef6044c01580b109ea11ac0048733160a1adc3b78163058a0bcc3358c3b0d0a030416b8c690a362472060c5b50b66030448e8f8885e72c1420f842500121dec35b876f0a7e1994768822100dd01de0898029024214fc1ef806d0ef600ac034844f016213d400489db134e2eec1c1880d13ca1fa458286b709821dbc1da8163058a01dc33586610cca3b442c987130b6a088474a82a115ad01de4ed84f5134e01dc5dd4121928a044c014802b00d202c44c0889d0242423c4bb41219b4e027440c4113807e2514014877b0aba3254089802988d602c401480690ae6003c0bb84f5007e01b417940298242220c4088881089e02c427a846d00520272090c3130161026e04d812102050cde0368758862702440bb415381ba054a113cafd110622044088a710139063e004872a816302c400487c3129d02c6058897c8227185418940b1831e02c4235800f185a01a445882270225063e235803f001e274461689a3139e01b45bb411380da044a0bdc13902f505be01080df87120db400480df0f0e1e9206fc373001e0cdc4eb818f0ac20db431689f702de037c564416f86da0dcc4de816f095e25620b7c88302de221a1c3c11105690ce619c84ed17010db64ac8387135a0dcc4de836d13c20cdc2568f5f071227a400786c0871300fc4c34387801217644b8437f83f2015a16fc40d05bd0dce4ac81ab12e10db61b680090a8a12b44ac436d92b20cdc4fb82eb130e) (q (ReplayFast.packedGroup 6 0x162400a8df707fa0fc46fd40158322303409a8120802700440048abf002600540888652802b004c0058009120216cc158804f0cce0c6c00a8dc919f10056009800912020ac42d9804f0cce0c6c1e483b5157e024c13780f9002a06dc03480110d46138c29482a702ee31fc2628deb0ea90056009800912020ac42d9804f0cce0c6c137849f0912005448a404f9876004400981070ca5004e004801100261b6436b872a802700240058011014e240455f801300ee013c244848b00c2127c057406180c20b42027c345009e019a057c4a30012024c03480df00da240400886a308f614a41e4833f06ba10ac1bd86c702ee1bcc3aa40ab890e12241a2852880ef002455f800b0022029c04980690026240413782630b660c3448a84a7002a01dc06f806d0156080c32e806707b60d1419f84831446138c35b835d0d4605dc22a80df0eaa220c4408ba103ce2bdc3de8821043e25fc24d84c30b36223c06c8123049d02ae2d982b70cce298c18d84828127024c50c407785a2179c030c74517f2080c15b401580122404253826f0155004e004800b0022029c2d98abf002604fc0a080c902720adc0cb80af0412197400a847f00ee042a00ac009001600440538901067e23a4215849f09460dec01d86c701d5004e004800b0022029c009831b0cba3724245401380221adc004800b0022029c2d98015094e02bc24f8abf0cce024c0348901054a404c35181770ab631fc009874f028a037c0b38755019e221a009c47b027a0cfc0b2842b002500560048abf0016004405385b30cce024c03084870a2a04f400a810b8d6e156c0b28652802b01a400880d70d6e1a8c00a40bf8dbe1cba00ac01502ed029e13a8b9507b9013e389827506364012008c011009e0ac415282750e2600240058c770126082410180c5014e198450083c9079e019c00988e9093e129c057810b0ab6059409e81390915029e010804f04ea049c18c8011041202fc00982b10e2600240058c7701260314053848b0906127c25184a706f602bc0bd8154814f013c13a81270632004410480bf00260ac43898009001631dc0498203018a145420180a700ce128c253813d06f602bc0aac16504e2156a093c011041202fc00986570cd6013c15882a504ea09bc3898009001631dc0498203018a153c1a0834500ce008406f812709c6145423d813d00da0554057872d02ca1dec2ad4155801206ac025852d02c21dd47338176824f05540b6812682ab01a400480af02aa1cb403b84870ef604e40754155893e11fc036814502ce0e9c43c80cf90662af44a740bf817e19ac02782750022080c0058c77018a002406783190852122c3ba84e317f214540bb80df00da399a067c0110cae013c15882a504de00240058c77012605bc19b80cf02171dec51640cf82ee01a433580090ab610bc1d384310dd61ba443c87291066129c496894e817f00840088657009e09d41378009001631dc04980df0cd61c4c0348c6b028204e405f80090a9e11fc39680770ef61bac2ad842e817f00241ae8429083a1dd41df8177186a309c1d340a7890623b420183f50cc1013e0108009001631dc48080a7018a013c067829e809f00240058c770022024c0348901017e0ebc06b80e102c21dd40278176817f002c05382b5057a002463b80c51202004404980690406138c5fc851501be02fc085829f01ae155c3ba817707561ce2085c0110012002c63b820317f2029c0628901019d03ae2ad8164817f00240058c770022080c5fc80a7056a050c03380c51202020c05f80cf8ada168a05fc0c502aa0a7a053c0110012002c63b84650b5a197c062890101260824101810b014e0444033803b019e14541ff83fb0912128c05f40cf8012002c63b84650b5a031448080a70022080c08580670412044401d865f01260964245849f09460fe405fc379085e156c3bd8c408127082410180311df63b0c01d8425116e0a3415887d88023002c63b80090022024c389889704e9024e4808117057500460058c77001200440498901014e0aea049c0930022002c63b80c50e2609bc13a86690636120c253891519f608f2049c0110016138c6e480bf00ce024c1198a11056614a4389826f004619a40bb80cf02bd024e63b8ae50cc637dc77087130b66029c2d140118126004405fc40307ea1992008c00b012637240084093801631dc0628009090e122c251869d0b91004603380a50016019c63b80c50e26169c61c8011066e14a2008c2590916128c2e4400b80220abc00482ad1202002c0628117014e042c0ad83b11876199404983d51b820fd424540939ec61094526400b80220abc0048abf08be0ab448085b502b60ec444d800b160a3d8a008c09301d602fc105882b00221b740108866802302fc4158a1f0cd60af410585b5003a024c171801103b23e4c366800b1609076606f806d03d605da008c0bf0126082c2da801d00463d8c008889a8303082c02a8260817f002405f8901055616cc0c086690022199a0c0c009017e2404075809305c60c6c1e780c302ee07641c284e302bf0ed403483530a8623446ce40c385f60be400940bf818a03ac049800904ea0f74061865f0572008405f886707aa109458240c382be1dec0af82fb05f200ec0c08009018a0f7413a876d083e0a8415c82030caa030c173829f10d20382173c00908fa) (ReplayFast.packedGroup 6 0x2e1b28455103500260ff80368007002400581ab00062512005c00312b9002601080df005225e4001c0270046002c0388009007e000c01087c301be011c014800f0ac226dc4cf8a9b00ee01a2023c0030046002407b8413094e032c439804b03c216840458061050a031433f887f0155000e0b7800b00e200fc4a980031286011c0248803004a008c4a4806d1eae0d94399826505ca0b0440d87d5012b1154049c02b00d1011e1cb8009128621844a540038006011c01080df0052252a023c047000600244308942808f008404980091762011a049c00b00e2037c3bd8177007e008c03680030092011c4018afd110e20cc44087df152a220c01382e91292099421a8d2505ea225405a895315ee0d9424a84990d5e1ac406d8158808f250c001c02300160024023809301ee104c25380cb05b621a43bb8003009607842d08285018a17d41aa40038196129c0048413004603dc00580030746359c1408ead0919024e00487c3008e00840058071005601a401f80270046037c2b08029136e267c54d8077814e21d2023c177007e009c023833300d214cc57e888315ee008403b408b8012032c43485a1065203147ce4077804e05dc01f833300d214cc0048afb01be176401484a70731011e005807102ee008c01f80090042037c0368afd11022a543e180e3001e158454d4037820a139c26240318cee19e44418881037a2bdc3ef812505fa2cda013c021004e008c4a780df005206ac4d9402792ce008e0b78029004605dc0058071066e0ba40188979007e05bc014802302ee003c4db806903ba12a4013899e80630cdc023402786ca0e72008c18d0961002e1cb8021001600c406f8027006e26e403b85730a7e05dc5cd8c43173e158400881dc80ef009c023c39712c5009e0058031008e009c0d580770c120d9429f817705d61c144aa4077804e06ac00488611291009e01080df011601b400580310b72009401b8af300ee024c0bb896705d62bfc4b08e670f4207ac44184a309c613e427d8069058e20ec22f8483065a0d0408485c302fa009c10e40939dea258203bc02101be022c0058031008e01dc0158069012620646d38966812716e40128f0f12cd01de023836500621824005817705d601da045c0470062002c011849f03ba02640bb8b1512c20bac1b280778e0a25b2030c5d104a9011e00481e9001600dc4f280310042037c336800913a2011c0bb87a100d2254c4398980808f008406f80370ef6066c4a94031806e00c41c4804700c2276c18a84a712a5018602380310712008c01580690016008477a80df00c200944e789a51e1e20646d3406180621ed41c4404780620e2400480210ef6037c01489b51812258a018c16f05d6022c4418af700c20254018800b01260092018c2eb0116220c57b8061012a002c012803700120b6c0188861008d00c60058061004a00dc175808b11062bdc04a82db0092200c137800900ee252401882eb0116220c01b8af700c20254005802505b601a44a9822f12ce029e57b8da6812b002c0128029006e15cc2bf8c4320420024449894a80c30bac030808a812700244a2891912b900c622f80310e2e2cf407085a90da9022e0148751006e002c3ab8ff115fa3dcc117806c80c3220454a802905d61d4401b800b0e6a1cdc09782c700c215cc5cd89b1115226e47c183a109e20ef4706800101e901864408a950e6e0b1c39a812f057a213c4418b8705d601841378d6704fe254403bc0cd071e0e92030c751006e002c1488f851302260c4bf889d0b3a035430d83a112ee0f841b2805702fe2aca027c2c910420e0c2604037807e04641cb803f12f100460b78029006d002e008800905ba002a01bc4ad1295002e0b780290016258a00ac66b076a192a008c02101be00a400589790016008406f80290ae615fc2b0806d129600dc034800904de0b5c00882bd059a1ce443a886f15ee1fa426083b5002a02f402788c315f62914810404f80121a34449811b2041005600585730afe01a4010856101be01b400882bd0e7221bc3f484c1076a0b3401b85b31876022a008c00b0042037c01485730afe1584036894b00120b5c137803700d23c0c13f827d017202f42d98c7106460c9c027887510de1fa426180f905720ad445282030186005403382f30cc20044345842f0f82133c3b18c22809f00dc01080df0052002c4d9857300d23064335808a806f008406f8029001626cc454857300d2158431b8291001205dc1ca87a115fa220c4408af7152a208439c82bd058e0b244bc826f0afe0b5c26184c101f20f8c4a582b5114a015c18187c90ff609fc0a380bd02060c3406c83c10822126a00ac6cd0185004e389839a802300246bd85fa8017002c00886a30026112c22f8069018a30340c8813501f2013c00a82a7142205dc68b8dfb102a0ed46818880802b002c00980c508be005402780df00da004c22f8069001603140c88c0d01f20af40ae844b00221a8c00480610ee205dc3aa8881152a20841db8037099101860058013018a30340c881351876002c00980c5181a0b2c02780df00da117c0348191026a006404180f90302118438a844b0e2200246fd827b076a13244128af700c2128c25384770e4e0ddc2d08281012a180429240618022002405f404f8016004c062819108be303409a801902a206040ae849f0042)))) (q (q (ReplayFast.packedGroup 6 0x2ae27d80aa820b041402f40198976006200dc4bb0035054625d8468829712ec1ea414589760f62034c4df00d1050e26d806882833cc40344117822e01a209fc4cd00d104f628580688273143c03441378a2601a2099c4d300d1043e0878068822b045403441318a1a01a2097c3c700d1049e2888068824b154403441238a9a01a2090c50900d1047e28380688237141403441198a0601a2088c3d100d104361e9806882170f2c034407d80fa01a2084c45f00d1029e27c80a680bb13a402e410787ca0cf2082c4ab09090406255839e80cb019453240438c2e010a078c5ab01e103de2d3834281db16b42fc40eb8d7a08e2074c5ab09e503962d2824c81c7136403440e189ba01a206fc4e100d1036e18485688007000c32040d980060842069c0030219033e00182148193000c1394035800600d2019c0030065030e0018d088183000c06940bf80060d6a057c0031d9902760018b2a8117000c4ea4071800627b2031c0030f11014600189f2809b000c4d54047800626ea015c0030e3d008e00189de803b000c4ea89f3137613d40098389118218dc086844d0156395c1c8801d00d2009c163802300c60f6c1e580570afa279c66c8029110622040f88811152a01346be402985ee08fc099402789ea399439c4023800613d44608985058e40bc17187590c0a220c4438811106635f40fd85670702102c1b9401d8026089c1c44013800618dc3a8802b00d2011c01180710052004c2b085f1007e23044ea89f313be279c08689bb004e2ddc05580a7065a00745c0402780061d442f8802b0ac201a446089d513e6277c4f3810d1376029c0558b77135618c400e8b810662009c418882f15ee2a5441085410e7e01440254027800623042b3843112ae027402288190c9e0eb200ec80d101e2044534882f10ea15042b3873f06e5004e014801300e2008c02386b7015e000c2d98661079e0ed400e802b00d227cc4ef89e70096022c63d859508aa209440f802710be1ef443c82631ae102be030802b00d2008c0388029010a00fc001867f13e631ec4ab800313aa017c6b389ab057a30a46d340ab859205aa053c6771e1e204c417814a8133320422a80a119c61efc40f84c280d7031403d82a30ca2122201fc00312dd00a600986b700d60db42d68dad02361c7401480951a5e18640e78db48053000c009806b1b5a1adc1b6811b0b5a1c74038802300561e54490861718ca17041b8885f1b823a4413a80290eea1e7c43383f1007e229c0ab81db0966084c25a80bd183d025606085fa80d7004c08d86b70b5a198c38e802b00d63334124819300ca3a446e98be88117000c01589f3133231ec025867d153501ae009811b0b5a24846978db48027008c01586870026022c38e806b0dce1e9c3b28ccd14a9022e009866b00e2008c023802b00d2000c4f989df13ce31ec01a8595002b115471e401380060a4461d811f0cd601c40118047005601a431b89d513e6277c60c8c7b10ea21bc43c8af70fd220cc04a80130b2616542cc89e7021a012c26180150c2e26ac67184350ffd005600186b70046043438e8bbf0bf5004e001807113e6011c3358023005631ec71e806913aa306443787e9021a130c07c86b7002a098c43c883310ea2bdc40889df18761a144ab8985018e37dc15a801305f6022c4f3871d1d8e12cc4d58bbb1375022e00189d512ae043459b89ab12de35a410340718d062d943bc8c9300e21a0c10786b70056050c16c822b044a086475285b316463b12038c6830ef2083c35b8aed0e96377c6af82d307ea3a5a035c71d01d9005652c801506d9008e00186b7008e1dfc0358023152e021433d8071062225ba042c00313cd01ae001806b010a094c4f34085800601ac35b877f1f12279c01585ad07d6058c0cc8ac1049636d42ba8321113501ae00180470bbe01ac42f8071088e25bc4ab80778c6201142558e0080e3000c0158069006a26ac4ef845506ca18242ca8823051101b6001895680d7000c35b877f008e020c2a987f9088241dc3b6870f00d6161c2c6806d00e205d425b882900c6122c7518d21084501c635b877f0aa61db4387870b20ee1fe40b980e501d231b461d8c6b004e0f3c14f406d810612ac07081751f9e20a4098829f079e0dbc217406b8d6e1dfc2a990770eda1c2c052870f0a3a11043fc8083008e14540358141027a04dc0a1882b00da1984217866b00e22c4c1b782e080e3138c024406d800611042a9877f20ee147435b876d0e16029428a806b026e1c3c0a182b90282021432b86fd0dee02c40ef8281130901ae35b802b0a560fd46354049800626ac02489ba80c3000c4c240499c96277a023c0490efe169c35b86810cc2011c0158f37088237040308df500760bec0bc40618006012435b8681008e169c330802b0046407434085a70bae1a7c1c540498b4e1adc3408661005601241f8841b1cda0f5431181948093000c46085a70d6e1a0433083b50b7200ac31b806113e6012c0248c7b104a207c56a881110f226ec0268b808093000c4d583b5005601a408684550092279c59b832b0095018602386810d6e1de479b404b800600ac0348455021a27cc63d84c080931c74043860d0181011e3408780807f094437d402984ea0e1a013c66300d61982011c77f03a20712010c003118226644f6810101fa0e0a007c2cf05dd) (ReplayFast.packedGroup 6 0x232c08b4075804a024c02880af00e20e240058047111e01d2027c66b000e0104012805300a2024c05f826f015e01c41c4800b008e223c02781b5046a32e40f78075810a000c2ce8f4b1b4624341338269110622041648811109e05a4239864d0ff606741dc8d7280a7047c570402580820094028851d000d013e110825b10b1009601f80250c4a01d41c4800b008e13bc0388675089e223c3358543016a0224042859d00c22bbc02985a9015e025c72e8757121a099c0278880811319ac04440b580ea0e24012866b00060226072806080eb010400380250cd607140308af1007d01060308007008215ac05f404187220b9401a800b008e001c038888f0cd6010465c80850b3a00fc3128aef0ad62bc402985dd0e221c4c2d48051065a0b0405a80930efe1a9c277844f036203243de852f101a1f8420a876d08e60a640448074816b01c4042859d05ca0e248018da2808306cc01f400b80c2002c01f812b00d9006e51980e08017001c3358dbb017d0026069800b0099001e0388041010a167400d8389012600240038023011619ac05a80d100a213a4069845510b61efc43787eb103e2a6c39c8da7098601841c882bd009a03e413780fb027503463bc80d8816b01c402080850b3a006c1c480930012001c045804709ca113c04280d3197e34dc1b18831103639041b2836b020d010600380230b4a006c1c4871d0cd602d43068cb901d61af42ea808701a2107402040d1837e1bec0eb818a816b001c011801b071219ac07285a50e3a183465c80eb0d7a17540d681cf010e055c0e386fb00830e34593401b800e00240388041008e02d407e8391003619ac01185a50c1a175419680d3089a2e04068880c8037022c44784f500a20ba400d87df14fd03f60308041008e022c335844d01fa138c27a8ae100a103f60038023016a1694335860d0baa0cb40208047001201c4236880d01a60346541885b0c721d5205ac009008201c40428081008d006e399866b09c60fbc27b874f057a006c14b408181a633ba029c5ab17cd006e10d801a8083001c011801980da0184095803e801f18940074009801201b2007c1b315de0d442ee40098032011c003802300e219ac01a826704d2018400780510cea19cc121804d00120e24045888f01a62bfc055888301ea2bdc68d81a680130134028808b111e024c06980ab01ea0e0c0d38009009500de162803e8033001c011801900a2018401b8389008200d201bc01900c2001c0458b6d00a2034c383808b0cd600d4570803709c636cc43e882c806f2bdc248840b10222b84271846d0c1e0c3c083402995062a9c014401b80a609b200cc0d3011601c444786750ce602ac029812901ea202c3e384f50156223c134800101762d8c573880f06c20d9c4178ffa80130cac68d400780c2001c1c885b9017e19ac57084e3059e04740048037015e11ac131827d04fe05c404080fb01a202d403381270036006405e40fb8d52229400840b584d2099c131827f04fa0e24045888f044606a442c80bd046e0c340dd8fcd05ee2aac0ac4081810200442334037801201c408e83890ce219bc2cb808b111e034c22687bd1062220c53b8d6106fe1d52003c0d300e216e405f811d001200dc0034075817211e2003c3890ce219bc2cb866b016a07d4685800705e2022c447844f17f6220444387df10660a5c14e82bd0e9e138c03a8568816b0bc405a86ab0d5a18f4685888f08a611440ea81a700ae03ec15f8cae816b022c4478e5d0eba075444380571066358201bc291006900262dc80bf008e04743358009006e16e405a806d019f032c03040b5871204c43a782bd0212122c24380cf07220ba405a40cf996a0fcc6908305028640e463a813516e902d6098810900d2033c07c8ed50eb100de0988036804301c4042800303a641ea004c5b9017e011c08e866b0012008405a82370076011c1c8806d00c22b84167826f164a2fe41118466816b0e4403680471ec6018457082cf04de2c941a58dfe804300842dc80bf008e00241c8808b023a0e2433580fd016a01c41dd85330eaa22044108ab481fb008402385b9017e00241c8808b023a0e2429980710ce2223c33580b5158a08c205ac4e3006f2b84030402180e204741c486ad0d5616e405f804700120e4433880af01160e24299888f0cd61d64443883300c22b8427182308013022c08e838902b604741c482e90522022c29985b9017e01c4338866f0b2e223c33587df104203f4004864302c2008427184bd0e9e0af414d4009823a0e24174808b0a66223c038866f0ce203f43ad8883109e20843ef85b9017e165c335864d02be07cc0fa84e309d6002401b874f016a0c3407f829505260564030815d080e357c0268145050d03f641087df0a661aac356863d0c7603f427580b502b203fc26487070539008626180211cb9058638384bf0539057e32684c103ea116c00440fd8d561ab431d84c501fe03f413b415d8cde19c407a80b50b2e0a5c14c864303e607d407f81ff03c60564197835f062d056e4408a92823b16e403880bf023a0182010c39104d6008208ec09308aa1de4338866f0b2e034c045888f0cd63c9c777874b008e138c15e82cf0722056c4178535006a04720adc82102b60ef4260415b9042208c69f826b03fd055e3688087083a039430688d90601055638e828f0ee1)) (q (ReplayFast.packedGroup 6 0x24660c85f71365013e07e804f007502363bf86bd0e3a05541ab876c81131b3c3aa4077888e01da040c6b50481018e09c813d00cd0076271801480231ad42d68dad0cc2004473680b0800b001400e404b800a012a028c00500c501060028050807b001435040378cf203ca017c1090232038a008c0110ded009e12e8312802339b4330400d808e00141c4808b00a2034c0134009821e30ec06840078efe1af400986170956111c12286ff0dee06641168b210b0d001603080070026001c049856b000a003401a806d00e20044042859d006e0022008c0070ad6003404f4005800a00fa006c02f00d900162b5800701a600140098023010a16542b5808b000e024c056804709ca113c036888f00e200bc1c8803501920b940d8882d01b500162b58007012601b4011803d009a011438e861f1cbe004436385ad000a03b42fe87ab01060dc408d8ff7001a36e477b866307ee052a008c56b0116001c04980ad008e139422780d300da008c01e804d008a187c72f80c300220e4401a9023104634dc1ae882f065a36847204011859e09bc0d0827f04fa02f4008818310be37fa01ec08b000e024c056804709ca034c0368b77010a1de40e6809e805f0d24003400d859e001c137808d012602b438e85ad1456001406b81510371001e0308007001a103c01f400d801a001c3418105015a0184017808b0712011c011853309ca2a4c2278d0b110220842c9809d19fa1302017c00d020a02b40458389008e0e44272844f01220b3c1378883102228f2006c007005e02b401e80610b4e1a0c00680f70c4624140858fd92072162c040402f805e018201ec0070d060224003868301a23b84415807d007a01045568209016a3e5a020cee1056e080c040874e807b1a0c0688ee10082037c101810d0e9100be05780230712001c3418105005e00f404283910b2a00fc0368095024e042c3a782bd01a61d6468588810896029204ac1150d06357c81c813700ce097c07481af1f5a09f41ba80bd0e263e84086890503c90226093810b01d637ec03e40418082050c040c13700cd00f634180d1059e2b843548137024e4002017c0070d06041435a85ad00ea00bc05f8663021619fc6af9039026e04fc0998089012a080411181fd05fe0a0c01d80bd007a05ec0b2400780c202040038693007e06cc577871300da063c1404081818e030c05681050116011c01184e5089e0e24299888f015e1d6468588831102221c40880dd104220cc23787cb1a7e14d404d40598116223c069808100b241ec66c80a1110622044088af7109e321468880d50c8e0da40c38112818f02b4023844d018d046e33f80bd0501031e061811b00c20e2457e88830f7a00d403680c7007d046e08280d2818f09bc167827f1e0209f406381271d5101060938040822b377c09b81271abe2ffa088c0af0ead04162b580608163186405840ff80c23acc01f40fd822a04940a140fb80da311c01f40f1824a00ea044ca110111009603e8024813f1c743bc8a97013e2f4a039c0730d6503ae085806901a3034408a865281cb18640e4852681c3122c6908068815b02b403040d784de023412381ec815b01b409680cb007e041411480e101d22fe42458d210722035c1728f270712039438480ad00d1035e06b80e51e4e0e22074c2d51e51039603680e1007e08a428b8105019604b4011808b01a6013457e88810fbe0e440728d671d323ca4389867f17f21d34245874f0dce1b6418c86830bf60082072c2bd1abe300428f80f909160d1433f8281034a0a7a070c2cf1bc90366085866681a3043c05f8c6d022d02fe08685b30cc102e659a8a03066902d638985b3022e0ae2052ced300d101d62d686c900e902260448660812b198405280898216019a03ac1110cc1014e04a8205112201f400580e2809f044409180e28083042c071401b89de006a012c1170285006e2a181e68017046c0908066800f189401f400180c2009402080070cd609bc02980bf0002046c0908df700ce06d413e40018016011c226866b000e01040128053017e09bc00d800101720a0c07381b5011203ea00dc0710cd6001c020802500a6014433a80bf012609bc05783890522002c023888f057a37dc222804f00ea22ec2cf840500360214001807d025e3d2c486811704ce13fc15d814302d22ab404bc7d7046e07da03ac093015e0e24038834d07e60d1c03a8117035a03a446a8cb90382181c042800316a901d61378093057601a4070871100fa2ab40d68f98809f37dc2228093071207bc154801b07e601a4070871100fa049409181ad03263e5200dc071117610140428003076a16741c98da2800319ac0038041004a014c02880bf012602bc03883890016011c447804f09fe083403a81ef003622ec2cf8085000601f42ce8f4b1b460004440830d109e02d432683b500d1006e038809300ea09bc0578097016a22945548f63155a006a05ac26f022e06b413e409781260e24447830d0b520c7418d831900022bbc0348f4b04f20454042860d038501d61378093015e0e2444782b308ce0ae47b180f1022e0c340008f4b010a183445d83190311013e33580070082009402980bf04de024c02780750566119c15c8f6301e20226087811700ce04bc2228347080901d6027866b000e01040128053017e09bc0f78075197222ec0c680fb021e) (q (ReplayFast.packedGroup 6 0x442008c0c3072200d4016831e801f01040498007008e022c00284f5015200364378879150620cc0208047011613d41c480d3060e0032003c019000d002603f803a800f01b40048093002600040618007015a013c01f80410116306443c883310ea2bdc41d84e90046017c06a804d033e034c2e18beb1865001e007803f0942000c00480070d7a1c74067861900b6036c03587610911003e02080090126022c27480130186000401a8014801300fc02080db001201e404780df0196000406182630039002602083890006017c0288009018a02bc15e80d303d619ac00880008013010402f808b00060e44160800911022a5418f8a8100f500261c4839105d22b24045400380da00fc020800f008e00240428003002601c42ce800100721894050826301ca02c465f82bd1ab1002602080030126002404280130002003c02384ef009200fc04d806c801f01b40208003012611540048085002601c42ce8001009e032401f839110de036c160873d09c6032a004c0410006004c00080710126021404584e9001216e406984551e1e20644178da7009a01b402a80470122204c72083cd10ea0ef4408810717010026020888f0006024c04584e9010a004c038859d0002008c39a887510ee21e44088851106615c40048047089e315419c8e4101ba201a004c0410006004c0008093010a022c274873510ea2bdc6d3806d009a017c01f400380820e240048021001e011c2a1801b0002000c044400f803e0024007803e80430e24042801f004a011c226802100e200040018041111e167402380ad05220e240578111159a3d2c44084fd09fe099c54a884f0e6e192415e82c703de015c04b8858804b0024032801f80120e4402e801b81d200fa004c03f0082223c0128023071200242a1804709de0294002808516ee0134223802b05221654318801f0036371404482bd058e0b2444188810cd619dc0948cbf10423c243e68d3f01f2028c05b8103028e0c0a00fc6a300da01041c480090a8602140118025008e13bc5bb804d0c620294002802b015a01dc00f804501a212ac057808302020c6461d8c6d15fa381403a80bd1112059c12b80cd0f461022012c00900560214011803f015a0e2401280df00d90096020888f0a86115404580a709d23364055802505da1ac4843890d109a221c1638373191d0096020845519b213a42a180a7004a3c3c40c882f1102369c84582df1b650096020888f0cf208c402b80291059002601f806d010a00ac00480210002008c023838900063944026863100e200bc22380ad00ee007c02284ab020200f405781110106048c2158319163a1bec4448e05004a095c3d1816700fa02cc185402f808e11342ca80588043002c0024009871200ac036802300f2033c034808b00c60134004802080570104447802b008e0e241c882e9058202140118595089a00d40648033197e21bc2a585490fc2220c5c68d29052e205401b823b02b100ae1c4802b08aa150c019402b872201740298389010a042408c802f012a00ac05f402f88d61594011804d006214bc01786a303a62832018c041111e0ba41608bfb1cb200c472b408f819e036c06f84a101963c3406b8489098e038a029c39100ba02140028053007d017602083890002000c730405380da010444783910712022c02e82e90582008c2ca805f009a182405c80d315920d944268e590156220404787070cf2014c67540a580820e240388003173d020653b81f880ff169430680e90d02002c0288080801f0284312800f00fe2b7405a80c680cb042401580eb01ce0364032848a8017002c05280ad00120cec00540b3857a02ca032c13d0272031c0d1806680c70194031810901c103ae05681090e2d018607d8060801f003c030406b80d60182074c40f00c1039e1a8806081cb063c03040e39e52018202fc05f00c1037e2df806081b708a403040d9871e018205ec0bd00c1035e33f806081ab3894030406580ca0182068cc4700c1033613f80608197412403040c79e360182062cde500c102fe2af8060816f2aa403040b5819a0182059c27d00c102c61428060815b09bc03040a585960182050c1b300c101f60d28060809f01840e2870d0efe09bc06590491e1a1f3c2e38d2d10be1d9c550403980c206cc05b80388017002c027407980c204640849048809f018413780090142013a034c061019604242528c7d091204e409e834100ce3c6c0d4811700c9013e03e8069009e042c03c40a180c20024105882b0b6a37dc34280d88087018430c8c47008630ec01e409f824603c203ac43f0d721bea029c129171d00ee306809d0d6a10ec65b838b199a36e424b8526802f1ad430c85ad00a61c3403a86610cc602fc69780e5002e072c666803b04be10f40a082c30b06050a03dc0610d6a042403d8c3b0d0e033409c848b1b8e172418c8ccd002d01ee03086b50b5a198433180bf1a5e19fc072801700f6072c0598ccc813b01842d288d8807b018422384ab058a011420c83b3080200f2021c061088e185c2558045003e397c0218371013a02f4077409d8d7e3c1c01d405580c20d3c06584a51a2a1234062814f00aa039a04dc0610efe111c31884ab003e01140a483b3063210640cc86e3030900e67998060805f01840848119005e043408580391d461a1c2b68cc300f50256030849d0649) (ReplayFast.packedGroup 4 0xc00585a50c1a001404680410016000c30685a5000e011c1c4844d000213bc03740018016000c30685a5000202b407f4001808200240008071015e001c023844d07120e4401a82c1171a398443a886f0f7a1f7432282968013003400180090015003600580030c1a027400285a51212018403340058082002c00380470006022c00284f500021cd443a8af7001a1c7435e808706ba034c688400d8082001c0028001008e022c27a800d0e69002e0208007008e000c005844f001e0054009825300210056020888f0016001c023828b0711003e020888f000e011c00584ef0046000c2ef808b000a00040618735001e1e8443a886f07122bdc3f480d3002a012c04c82171a21003e0208047011602445688a34801701b40078093000e007406080af002e002c01f4017808202bc023844d0712008c03880010186006c27e84ff002e24a443a886f10221ef4541847104d2006422c4017911e011c22680f500ae1f1400c8883110220445f680bb08e1002e02080930712000c2ef863700160e4401a82c1002e19ac70d8b8d1cb239840a6886f0a9201cc3ee823b052d005e00580030d6a186400b8027013d00760078003008600fa00dc041111e030c0388047089a008c0548acd1cce21d435686ab0a96054a00cc3890102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h56 h58 h59 h61 h64 h91 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,(R u70 Z1950 70),Z2644⟩,⟨⟨(R u71 Z311 71),Z3882,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1319 u92 92) u122 122),Z2161,(R u120 Z2780 120)⟩,⟨⟨Z599,(R Z3974 u60 60),Z599,Z599⟩,(R (R Z1583 u91 91) u96 96),Z2351,(R u120 Z2911 120)⟩,⟨⟨(R u1 Z798 1),(R Z4057 u26 26),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1800,Z2474,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,(R u70 Z1086 70),(R u71 Z1994 71),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z382 1),Z3911,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1456,Z2262,Z2804⟩,⟨⟨(R u6 Z638 6),Z3994,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1679 65),Z2374,Z3083⟩,⟨⟨(R (R Z866 u20 20) u26 26),Z4104,(R (R Z866 u20 20) u26 26),(R (R Z866 u20 20) u26 26)⟩,Z1840,(R u57 Z2503 57),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),(R u120 Z2045 120),Z2707⟩,⟨⟨Z453,(R Z3933 u60 60),Z453,Z453⟩,(R u32 Z1485 32),(R Z2297 u61 61),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z677 70),Z4014,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1721,(R u43 Z2393 43),Z3198⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,(R Z1875 u5 5),(R Z2565 u58 58),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3839,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1210 u96 96),(R u121 Z2098 121),(R Z2747 u125 125)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3952,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R Z1533 u96 96),(R Z2328 u125 125),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z730 71),(R Z4036 u20 20),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u43 Z1748 43),(R Z2433 u107 107),Z3244⟩,⟨⟨Z993,Z4151,Z993,Z993⟩,(R u6 Z1914 6),Z2600,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,(R u7 Z1962 7),Z2650⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3886,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 (R u27 Z1330 27) 28),(R Z2167 u122 122),Z2784⟩,⟨⟨Z610,Z3978,Z610,Z610⟩,(R u32 (R u28 Z1599 28) 32),Z2359,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),(R Z4062 u26 26),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1823 u44 44),Z2483,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3746,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),(R u71 Z2002 71),Z2688⟩,⟨⟨(R u65 Z402 65),Z3917,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1462,Z2266,Z2819⟩,⟨⟨(R u6 Z647 6),Z4000,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u65 Z1685 65),Z2379,(R Z3099 u122 122)⟩,⟨⟨Z876,Z4108,Z876,Z876⟩,Z1846,(R u121 Z2522 121),Z3353⟩⟩,⟨⟨⟨Z189,Z3791,Z189,Z189⟩,(R u71 Z1148 71),Z2059,(R Z2722 u61 61)⟩,⟨⟨Z460,Z3937,Z460,Z460⟩,(R u32 Z1497 32),(R Z2302 u61 61),Z2844⟩,⟨⟨(R u7 Z688 7),(R Z4020 u12 12),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1727,(R u43 Z2399 43),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z928,(R Z4137 u60 60),Z928,Z928⟩,Z1884,Z2573,Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3861,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2112 u107 107),(R Z2752 u125 125)⟩,⟨⟨Z566,Z3958,Z566,Z566⟩,(R u32 Z1538 32),Z2332,(R u120 Z2897 120)⟩,⟨⟨(R u32 Z749 32),(R Z4041 u20 20),(R u32 Z749 32),(R u32 Z749 32)⟩,(R u43 Z1760 43),(R (R Z2458 u44 44) u64 64),Z3256⟩,⟨⟨(R Z1001 u92 92),Z4156,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u6 Z1921 6),(R Z2616 u59 59),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1054 u69 69),(R u7 Z1971 7),Z2676⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3901,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1428,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2788⟩,⟨⟨Z618,(R Z3982 u20 20),Z618,Z618⟩,(R u1 Z1647 1),Z2363,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z828 65),Z4082,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1828,Z2487,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3760,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),Z2011,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z409 65),Z3923,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1471,(R Z2270 u107 107),Z2824⟩,⟨⟨(R u70 Z661 70),Z4004,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1701,(R u43 Z2383 43),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z884,Z4114,Z884,Z884⟩,Z1850,(R u121 Z2529 121),Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3806,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1155 71),(R u57 Z2072 57),Z2729⟩,⟨⟨Z469,Z3942,Z469,Z469⟩,Z1516,Z2307,Z2849⟩,⟨⟨(R u71 Z714 71),(R Z4025 u12 12),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1736,Z2412,Z3211⟩,⟨⟨(R Z948 u91 91),Z4141,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1892,Z2583,Z3489⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3874,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1251 121),(R (R Z2141 u44 44) u58 58),Z2760⟩,⟨⟨(R Z576 u92 92),Z3964,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u27 Z1547 27),Z2337,(R u120 Z2903 120)⟩,⟨⟨Z772,(R Z4046 u20 20),Z772,Z772⟩,Z1775,Z2464,(R Z3260 u125 125)⟩,⟨⟨Z1013,Z4161,Z1013,Z1013⟩,(R u70 Z1935 70),Z2624,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u7 Z1978 7),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z370 1),(R Z3905 u20 20),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1451 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u120 Z2793 120)⟩,⟨⟨(R Z627 u69 69),Z3988,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1670 65),Z2368,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z835 65),(R Z4087 u60 60),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1836,(R u57 Z2496 57),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1122 7),(R Z2035 u56 56),Z2701⟩,⟨⟨Z421,Z3927,Z421,Z421⟩,(R Z1479 u125 125),(R Z2274 u107 107),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z670 70),(R Z4010 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1710,(R u43 Z2388 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z894,Z4118,Z894,Z894⟩,Z1864,Z2541,Z3384⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3830,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1190,(R u57 (R u43 Z2080 43) 57),Z2738⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R Z3946 u20 20),(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R Z1528 u96 96),(R Z2323 u125 125),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z723 71),(R Z4030 u12 12),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1744,Z2424,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z981,Z4146,Z981,Z981⟩,(R Z1904 u69 69),(R Z2591 u122 122),Z3524⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3878,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1263 u91 91),Z2150,Z2771⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,Z1575,Z2343,(R u120 Z2907 120)⟩,⟨⟨(R Z790 u96 96),(R Z4052 u26 26),(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1796 u107 107),Z2470,(R u120 Z3292 120)⟩,⟨(R Z1027 u5 5),(R u70 Z1944 70),Z2639,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,(R u70 Z1951 70),Z2645⟩,⟨⟨(R u71 Z312 71),Z3883,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1320 u122 122),(R Z2164 u122 122),(R u120 Z2781 120)⟩,⟨⟨(R Z601 u5 5),Z3975,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1585 u91 91) u96 96),Z2356,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),(R Z4058 u26 26),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1805,Z2475,Z3302⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3735,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u71 Z1997 71),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z385 1),Z3912,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1457,Z2263,Z2806⟩,⟨⟨(R u6 Z641 6),Z3997,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u65 Z1681 65),Z2376,Z3084⟩,⟨⟨Z872,Z4105,Z872,Z872⟩,Z1841,(R u57 Z2505 57),Z3339⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3786,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u71 Z1142 71),(R u120 Z2049 120),Z2710⟩,⟨⟨Z454,(R Z3934 u60 60),Z454,Z454⟩,Z1490,(R Z2299 u61 61),(R u120 Z2840 120)⟩,⟨⟨(R u70 Z679 70),(R (R Z4015 u12 12) u20 20),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1722,(R u43 Z2394 43),Z3199⟩,⟨⟨(R u27 Z913 27),Z4133,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1880,(R Z2566 u58 58),Z3412⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3840,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1216,(R u121 Z2100 121),(R Z2748 u125 125)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3955,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1534,Z2329,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z732 71),(R Z4037 u20 20),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1752,(R Z2434 u107 107),Z3247⟩,⟨⟨(R Z998 u92 92),Z4152,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u6 Z1915 6),Z2606,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,(R u7 Z1965 7),(R (R (R Z2673 u20 20) u56 56) u60 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3895,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u27 Z1334 27),(R Z2168 u122 122),Z2785⟩,⟨⟨Z612,(R Z3979 u12 12),Z612,Z612⟩,(R (R u32 Z1611 32) u64 64),Z2360,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z821 65),Z4078,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1824 u44 44),Z2484,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),(R u71 Z2003 71),Z2689⟩,⟨⟨(R u65 Z403 65),Z3918,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1465,Z2267,Z2820⟩,⟨⟨(R u6 Z650 6),Z4001,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1687,Z2380,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z878,(R Z4110 u60 60),Z878,Z878⟩,Z1847,(R u121 Z2523 121),Z3372⟩⟩,⟨⟨⟨Z190,Z3794,Z190,Z190⟩,(R u71 Z1150 71),Z2064,(R Z2725 u61 61)⟩,⟨⟨Z463,Z3938,Z463,Z463⟩,Z1512,Z2303,Z2845⟩,⟨⟨(R u7 Z697 7),(R Z4021 u12 12),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1730,(R u43 Z2401 43),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z931,Z4138,Z931,Z931⟩,Z1886,Z2574,Z3445⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),Z2117,Z2753⟩,⟨⟨Z568,Z3961,Z568,Z568⟩,(R u32 (R u27 Z1541 27) 32),Z2333,(R u120 Z2899 120)⟩,⟨⟨(R u32 Z755 32),(R Z4042 u20 20),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u43 Z1763 43),(R (R Z2460 u44 44) u64 64),Z3257⟩,⟨⟨(R Z1002 u92 92),Z4157,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u6 Z1923 6),(R Z2618 u59 59),Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1055 u69 69),(R u7 Z1973 7),Z2677⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3902,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1436,(R (R u43 Z2192 43) u44 44),(R u120 Z2790 120)⟩,⟨⟨Z619,(R Z3983 u26 26),Z619,Z619⟩,(R u1 Z1653 1),Z2365,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1829,Z2488,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),Z2016,Z2693⟩,⟨⟨(R u65 Z411 65),Z3924,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1476 u125 125),(R Z2271 u107 107),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z664 70),Z4005,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1704,Z2385,Z3158⟩,⟨⟨Z886,Z4115,Z886,Z886⟩,Z1851,(R u121 Z2531 121),Z3378⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3817,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1156 71),(R u57 Z2074 57),Z2730⟩,⟨⟨Z472,(R Z3943 u12 12),Z472,Z472⟩,Z1517,Z2311,Z2850⟩,⟨⟨(R u71 Z717 71),(R Z4026 u12 12),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1741,Z2416,Z3231⟩,⟨⟨(R Z949 u91 91),Z4142,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1895,Z2586,Z3491⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3875,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1252 121),(R Z2142 u58 58),Z2761⟩,⟨⟨(R Z577 u92 92),Z3965,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1549,Z2340,(R u120 Z2904 120)⟩,⟨⟨Z778,(R Z4047 u20 20),Z778,Z778⟩,Z1778,Z2466,(R Z3261 u125 125)⟩,⟨⟨Z1019,(R Z4165 u60 60),Z1019,Z1019⟩,(R u70 Z1938 70),Z2625,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),(R u71 Z1988 71),Z2681⟩,⟨⟨(R u1 Z373 1),(R Z3906 u20 20),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1452 u61 61),(R (R u43 Z2196 43) u59 59),(R u120 Z2794 120)⟩,⟨⟨(R Z628 u69 69),Z3991,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1673 65),Z2369,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z837 65),Z4088,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1837,(R u57 Z2497 57),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),(R u120 Z2040 120),Z2703⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3928,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,(R Z1480 u125 125),Z2276,(R u120 Z2836 120)⟩,⟨⟨(R u70 Z673 70),Z4011,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1715,(R u43 Z2389 43),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z895,(R Z4120 u60 60),Z895,Z895⟩,Z1866,Z2547,Z3385⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3833,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u120 Z1193 120),(R u57 Z2081 57),Z2739⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R Z3947 u26 26),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R Z1529 u96 96),(R Z2325 u125 125),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z726 71),(R Z4031 u12 12),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1745,(R Z2429 u107 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z983,Z4147,Z983,Z983⟩,Z1905,(R Z2592 u122 122),Z3575⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3879,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1312,Z2154,(R Z2776 u56 56)⟩,⟨⟨Z583,Z3969,Z583,Z583⟩,Z1576,Z2345,(R u120 Z2908 120)⟩,⟨⟨(R Z791 u96 96),(R Z4054 u26 26),(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1797 u107 107),Z2471,(R u120 Z3295 120)⟩,⟨Z1032,(R u70 Z1946 70),Z2641,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1041,Z1952,Z2646⟩,⟨⟨(R u71 Z313 71),Z3884,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1321 u92 92) u122 122),Z2165,(R u120 Z2782 120)⟩,⟨⟨(R Z602 u5 5),Z3976,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1586 u91 91),Z2357,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z806 1),(R (R Z4060 u26 26) u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1820 u44 44),Z2479,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3737,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u71 Z1999 71),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z396 65),Z3915,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1459,Z2264,Z2817⟩,⟨⟨(R u6 Z642 6),Z3998,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u65 Z1682 65),Z2377,Z3086⟩,⟨⟨Z873,Z4106,Z873,Z873⟩,Z1842,(R u121 Z2516 121),Z3341⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,(R u71 Z1144 71),(R u120 Z2051 120),Z2713⟩,⟨⟨Z457,Z3935,Z457,Z457⟩,Z1491,(R Z2300 u61 61),(R u120 Z2841 120)⟩,⟨⟨Z682,(R (R Z4016 u12 12) u26 26),Z682,Z682⟩,Z1724,Z2396,Z3200⟩,⟨⟨(R u27 Z916 27),Z4134,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1881,(R Z2567 u58 58),Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1229 27) 57),(R u121 Z2107 121),(R Z2750 u125 125)⟩,⟨⟨Z560,Z3956,Z560,Z560⟩,(R u32 (R u27 Z1535 27) 32),Z2330,(R u120 Z2893 120)⟩,⟨⟨Z735,(R Z4039 u20 20),Z735,Z735⟩,(R u43 Z1754 43),Z2435,Z3254⟩,⟨⟨(R Z999 u92 92),Z4153,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u6 Z1918 6),Z2610,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),(R u7 Z1967 7),(R u120 Z2674 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3896,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 Z1339 27),(R Z2169 u122 122),Z2786⟩,⟨⟨Z613,(R Z3980 u12 12),Z613,Z613⟩,Z1640,Z2361,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z824 65),Z4079,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1826,Z2485,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3758,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),(R u71 Z2004 71),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z405 65),Z3921,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1466,Z2268,Z2821⟩,⟨⟨(R u6 Z651 6),Z4002,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1693,Z2381,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z880,Z4111,Z880,Z880⟩,Z1848,(R u121 Z2525 121),Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3801,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1152 71),(R u57 (R u43 Z2067 43) 57),(R Z2726 u61 61)⟩,⟨⟨Z466,Z3939,Z466,Z466⟩,Z1513,Z2304,Z2846⟩,⟨⟨(R u7 Z701 7),(R Z4023 u12 12),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1731,Z2410,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z937,Z4139,Z937,Z937⟩,Z1889,Z2577,Z3446⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),(R (R Z2138 u44 44) u58 58),Z2758⟩,⟨⟨(R Z574 u92 92),Z3962,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 Z1543 32),Z2334,(R u120 Z2900 120)⟩,⟨⟨Z766,(R Z4043 u20 20),Z766,Z766⟩,Z1769,Z2462,(R Z3258 u125 125)⟩,⟨⟨(R Z1003 u92 92),(R Z4159 u60 60),(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u6 Z1924 6),(R Z2619 u59 59),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1056 u69 69),(R u7 Z1974 7),(R u120 Z2678 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3903 u12 12),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1445,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2791 120)⟩,⟨⟨Z622,(R Z3984 u26 26),Z622,Z622⟩,(R u1 Z1659 1),Z2366,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z832 65),Z4084,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1830,(R u57 Z2490 57),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,Z2022,Z2697⟩,⟨⟨(R u65 Z412 65),Z3925,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1477 u125 125),(R Z2272 u107 107),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z667 70),Z4006,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1705,Z2386,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,Z1852,(R u121 Z2532 121),Z3380⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3823,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1158,(R u57 (R u43 Z2076 43) 57),Z2733⟩,⟨⟨Z473,(R Z3944 u12 12),Z473,Z473⟩,Z1525,Z2315,Z2858⟩,⟨⟨(R u71 Z720 71),(R Z4027 u12 12),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1742,Z2418,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z950 u91 91),(R Z4144 u60 60),(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1900 u69 69),(R Z2588 u122 122),Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3876,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1260 121),(R (R Z2143 u44 44) u58 58),Z2762⟩,⟨⟨(R Z578 u92 92),Z3966,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1550,Z2341,(R u120 Z2905 120)⟩,⟨⟨(R Z786 u96 96),(R Z4049 u26 26),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1784,Z2467,(R Z3263 u125 125)⟩,⟨⟨Z1022,(R Z4166 u60 60),Z1022,Z1022⟩,(R u70 Z1940 70),Z2630,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u71 Z1991 71),Z2682⟩,⟨⟨(R u1 Z376 1),(R Z3907 u26 26),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1454 u61 61),Z2260,Z2796⟩,⟨⟨(R Z630 u69 69),Z3992,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u65 Z1675 65),Z2371,(R u121 Z3036 121)⟩,⟨⟨Z840,Z4089,Z840,Z840⟩,Z1838,(R u57 Z2499 57),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),Z2042,Z2704⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,Z1481,Z2285,(R u120 Z2837 120)⟩,⟨⟨(R u70 Z674 70),Z4012,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1716,Z2390,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z896,Z4121,Z896,Z896⟩,Z1869,(R Z2562 u58 58),Z3386⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3835,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u120 Z1196 120),(R u57 Z2083 57),Z2742⟩,⟨⟨Z501,(R Z3948 u26 26),Z501,Z501⟩,(R Z1530 u96 96),(R Z2326 u125 125),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z727 71),(R (R Z4032 u20 20) u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1746,(R Z2430 u107 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z989,Z4148,Z989,Z989⟩,(R u6 Z1909 6),(R Z2593 u122 122),Z3589⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3880,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1317 u92 92) u122 122),Z2156,(R Z2777 u56 56)⟩,⟨⟨Z590,Z3970,Z590,Z590⟩,(R (R Z1581 u91 91) u96 96),Z2346,(R u120 Z2909 120)⟩,⟨⟨Z792,(R Z4055 u26 26),Z792,Z792⟩,(R Z1798 u107 107),Z2472,Z3296⟩,⟨Z1034,(R u70 Z1947 70),Z2642,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,Z1958,Z2647⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3885,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 (R u27 Z1325 27) 28),(R Z2166 u122 122),(R u120 Z2783 120)⟩,⟨⟨Z609,Z3977,Z609,Z609⟩,(R u32 Z1590 32),Z2358,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z809 1),(R Z4061 u26 26),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1822,Z2482,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3739,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),(R u71 Z2000 71),Z2687⟩,⟨⟨(R u65 Z399 65),Z3916,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1460,Z2265,Z2818⟩,⟨⟨(R u6 Z644 6),Z3999,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u65 Z1684 65),Z2378,Z3095⟩,⟨⟨Z875,Z4107,Z875,Z875⟩,Z1843,(R u121 Z2519 121),Z3352⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,(R u71 Z1146 71),(R u120 Z2054 120),(R Z2721 u61 61)⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,(R u32 Z1496 32),(R Z2301 u61 61),Z2843⟩,⟨⟨Z686,(R Z4018 u12 12),Z686,Z686⟩,Z1725,Z2398,Z3204⟩,⟨⟨Z925,Z4135,Z925,Z925⟩,Z1883,Z2570,Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2109 121),(R Z2751 u125 125)⟩,⟨⟨Z562,Z3957,Z562,Z562⟩,(R u32 Z1536 32),Z2331,(R u120 Z2896 120)⟩,⟨⟨Z739,(R Z4040 u20 20),Z739,Z739⟩,(R u43 Z1757 43),(R (R Z2456 u44 44) u64 64),Z3255⟩,⟨⟨Z1000,(R Z4155 u60 60),Z1000,Z1000⟩,(R u6 Z1920 6),(R Z2615 u59 59),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),(R u7 Z1968 7),Z2675⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3900,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u27 Z1348 27) u59 59),(R u43 Z2185 43),Z2787⟩,⟨⟨Z616,(R Z3981 u20 20),Z616,Z616⟩,(R u1 Z1644 1),Z2362,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z826 65),Z4081,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1827,Z2486,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3759,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),Z2005,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z408 65),Z3922,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1468,Z2269,Z2823⟩,⟨⟨(R u6 Z653 6),Z4003,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1696,Z2382,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z882,Z4112,Z882,Z882⟩,Z1849,(R u121 Z2528 121),Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3803,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1153 71),(R u57 Z2070 57),Z2727⟩,⟨⟨Z468,Z3941,Z468,Z468⟩,Z1514,Z2306,Z2847⟩,⟨⟨(R u7 Z704 7),(R Z4024 u12 12),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1733,Z2411,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z945 u91 91),Z4140,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1890,Z2579,Z3488⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3873,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u121 Z1249 121),(R (R Z2140 u44 44) u58 58),Z2759⟩,⟨⟨Z575,Z3963,Z575,Z575⟩,(R u32 Z1544 32),Z2335,(R u120 Z2902 120)⟩,⟨⟨Z769,(R (R Z4045 u20 20) u60 60),Z769,Z769⟩,Z1773,Z2463,(R Z3259 u125 125)⟩,⟨⟨Z1004,Z4160,Z1004,Z1004⟩,(R u6 Z1925 6),(R Z2620 u59 59),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u7 Z1977 7),(R u120 Z2679 120)⟩,⟨⟨Z368,(R Z3904 u12 12),Z368,Z368⟩,(R Z1450 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2792 120)⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,Z1661,Z2367,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4085,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1832,(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,(R Z2034 u56 56),Z2700⟩,⟨⟨Z417,Z3926,Z417,Z417⟩,(R Z1478 u125 125),(R Z2273 u107 107),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z668 70),(R Z4009 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1707,(R u43 Z2387 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z892,Z4117,Z892,Z892⟩,Z1860,Z2537,Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3824,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1163,(R u57 (R u43 Z2078 43) 57),Z2736⟩,⟨⟨Z474,(R Z3945 u20 20),Z474,Z474⟩,Z1526,Z2317,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z721 71),(R (R Z4029 u12 12) u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1743,Z2422,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z978,Z4145,Z978,Z978⟩,(R Z1901 u69 69),(R Z2589 u122 122),Z3517⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3877,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1261 121),Z2147,Z2770⟩,⟨⟨(R Z579 u92 92),Z3967,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u27 Z1553 27),Z2342,(R u120 Z2906 120)⟩,⟨⟨(R Z789 u96 96),(R Z4051 u26 26),(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1794 u107 107),Z2469,Z3291⟩,⟨⟨(R Z1025 u5 5),Z4167,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u70 Z1941 70),Z2633,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1077 6),(R u71 Z1993 71),Z2683⟩,⟨⟨(R u1 Z379 1),(R Z3908 u26 26),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1455,Z2261,Z2797⟩,⟨⟨Z633,Z3993,Z633,Z633⟩,(R u65 Z1676 65),Z2372,(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z845,Z4102,Z845,Z845⟩,Z1839,(R u57 Z2502 57),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),(R u120 Z2043 120),Z2706⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R u32 Z1484 32),Z2294,(R u120 Z2838 120)⟩,⟨⟨(R u70 Z676 70),Z4013,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1720,Z2392,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z897,Z4122,Z897,Z897⟩,(R Z1874 u5 5),(R Z2563 u58 58),Z3388⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3837,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u120 Z1202 120),(R u121 Z2096 121),Z2745⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3951,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1531 u96 96),(R Z2327 u125 125),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z729 71),(R Z4034 u20 20),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1747,(R Z2431 u107 107),Z3243⟩,⟨⟨Z990,(R Z4150 u60 60),Z990,Z990⟩,(R u6 Z1912 6),Z2594,Z3591⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3881,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1318 u92 92) u122 122),Z2158,(R Z2779 u56 56)⟩,⟨⟨Z596,(R Z3973 u60 60),Z596,Z596⟩,(R (R Z1582 u91 91) u96 96),Z2348,(R u120 Z2910 120)⟩,⟨⟨(R u1 Z795 1),(R Z4056 u26 26),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1799,Z2473,(R u120 Z3298 120)⟩,⟨Z1035,(R u70 Z1949 70),Z2643,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
