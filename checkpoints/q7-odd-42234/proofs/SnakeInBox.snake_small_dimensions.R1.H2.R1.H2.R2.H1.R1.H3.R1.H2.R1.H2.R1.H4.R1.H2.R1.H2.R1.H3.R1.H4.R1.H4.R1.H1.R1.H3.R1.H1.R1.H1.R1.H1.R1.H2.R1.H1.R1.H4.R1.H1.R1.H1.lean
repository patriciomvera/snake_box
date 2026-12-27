import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754468831420) (lf 286739) (lf 286739)) (node (lf 128105521160357) (lf 128656283091016) (lf 128105521160357) (lf 128105521160357)) (lf 117111478853827) (lf 1135028616763637916)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 14027448521) (lf 61030211084363)) (node (node (lf 12013887651) (lf 3506557) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 999917878962176198) (lf 16040911023))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 10268893331) (lf 3457321) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3260771) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 14295916739) (lf 1071986469458690250)) (node (node (lf 125905692565667) (lf 1245208) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 977398781112287384) (lf 17248936145))) (node (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 2064508) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 101715094462613) (lf 3440955) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 15906480331) (lf 57731273498697)) (node (node (lf 12819112095) (lf 3178861) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 12544200348022960848916) (lf 16980484331)) (node (node (lf 96218610196643) (lf 128654135607336) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969377509408) (lf 122610379350171) (lf 203416228479026))) (node (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 55531981545509)) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 7449731143) (lf 15638257833)) (node (node (lf 1335331) (lf 3539315) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 990910679573102740) (lf 1957999)) (node (node (lf 57727649128485) (lf 109963645616186) (lf 57727649128485) (lf 57727649128485)) (lf 15235342531) (lf 68725718605901) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 2214830101) (lf 3490135) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 5839167571) (lf 13355938164705535475786)) (node (node (lf 29139809902627) (lf 3408255) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 999917328870719638) (lf 131407411994831))) (node (node (node (lf 385055) (lf 141304359002361) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 1144036915530088606)) (node (node (lf 10671546515) (lf 3244337) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 1053962173398212802) (lf 128108608413863)) (node (node (lf 1302559) (lf 3424613) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 14430134419) (lf 1071985919098699946)) (node (node (lf 125906229469349) (lf 136349643374616) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 1794139) (lf 17248919729))) (node (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 1035945575865450695) (lf 15369789635)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782372) (lf 14832738501) (lf 57731273269289)) (node (node (lf 14966579355) (lf 3162479) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 121510330785989) (lf 130307900350669)) (node (node (lf 127005338443943) (lf 102266661453876) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 122610245066907) (lf 15168323762))) (node (node (node (lf 29139004497941) (lf 3490067) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 128106595147913) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3457353) (lf 102814874558611) (lf 102814874558611)) (lf 12819308711) (lf 14966989007) (lf 16712016101)) (node (node (lf 2886000675) (lf 3424633) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 1540282755446358038) (lf 69826438324303)) (node (node (lf 89464347826477860678565896) (lf 125356808634426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 12839352759550854397980) (lf 68726792364093)))) (node (node (node (node (lf 40134926082057) (lf 210015244501054) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 954862087519248530) (lf 3227941) (lf 954862087519248530) (lf 954862087519248530)) (lf 1450033) (lf 120410416455883) (lf 57731273482311)) (node (node (lf 6241624093) (lf 3490139) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 6107619411) (lf 131407546245323)) (node (node (lf 55528357437477) (lf 3539327) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429847708) (lf 136903762043081) (lf 140203773452495))) (node (node (node (lf 1695903) (lf 141304291885304) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 963857191877664914) (lf 3375413) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550840499) (lf 5436448837) (lf 131407143297191)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 1744981) (lf 59930565189677)) (node (node (lf 1026919682362613922) (lf 102265856147496) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17114325167) (lf 52232909905947) (lf 1153052362330144944))) (node (node (node (lf 12013707411) (lf 3178765) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 12101532526851584983048) (lf 15504007331)) (node (node (lf 7969822186296669536392) (lf 3391811) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608667668) (lf 1695823) (lf 66527500509225)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 121510599237781) (lf 16980484325)) (node (node (lf 15503515811) (lf 119858847760436) (lf 15503515811) (lf 15503515811)) (lf 6644359235) (lf 999920078253867162) (lf 25233924152))) (node (node (node (lf 10182836931263069331474) (lf 3211543) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228243499) (lf 128107668906181) (lf 13134568226422339960868)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (lf 12819259543) (lf 16040714443) (lf 136904835899561)) (node (node (lf 87650737709102135901454371) (lf 3539321) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094074909) (lf 119311441748119) (lf 13503516619794991923246)) (node (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 46734412161093) (lf 121510733455517) (lf 1711436585126035516)))) (node (node (node (node (lf 13423149193) (lf 141304358887615) (lf 13423149193) (lf 13423149193)) (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026937276964839618) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3227943) (lf 47830836387863) (lf 47830836387863)) (lf 11879702701) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 6107586579) (lf 131407411962059)) (node (node (lf 95119098552483) (lf 109961363914776) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 119311307448473) (lf 16040960209))) (node (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 1867876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 10330428900450345598996) (lf 3506485) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1466531) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3178857) (lf 6375596055) (lf 6375596055)) (lf 11584834534455803985946) (lf 51132995510293) (lf 68726792429613)) (node (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 12765561280206010400794) (lf 1153051262549885104))) (node (node (node (lf 14161207443) (lf 3293453) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 1876069)) (node (node (lf 50031738724379) (lf 3195205) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 5302214727) (lf 128108608659657)) (node (node (lf 88521357631641) (lf 3391859) (lf 88521357631641) (lf 88521357631641)) (lf 855786745484361882) (lf 8117540287063797563540) (lf 16980484269)) (node (node (lf 26940786663461) (lf 128654940913716) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 1810525) (lf 141303956185273))) (node (node (node (lf 99516071190675) (lf 3408153) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 7969930299079227113608) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3391829) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954128022) (lf 8781650092566125297862) (lf 15638012073)) (node (node (lf 15235063971) (lf 3391869) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 122609976631495) (lf 16040943823)) (node (node (lf 128105521160359) (lf 119860189937736) (lf 128105521160359) (lf 128105521160359)) (lf 11953868503918762827842) (lf 139103053717661) (lf 141304224653501))))) (node (node (node (node (node (lf 548883) (lf 140754468700348) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 136352864600136) (lf 128105521225897) (lf 128105521225897)) (lf 125907571876035) (lf 1135028616360984732)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 1663051) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3408215) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 14027432137) (lf 61030211084331)) (node (node (lf 15235113123) (lf 3539325) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 999917878962176150) (lf 17114718415))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 118207768879251) (lf 3162411) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 14832345237) (lf 3309923) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 14295916691) (lf 1071986469458690218)) (node (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 1117012018962530456) (lf 17248936113))) (node (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 2080894) (lf 3288703013) (lf 3288703013)) (lf 963883583378350274) (lf 106993846205060452603936802)) (node (node (lf 119307280507029) (lf 3522875) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 14027432133) (lf 57731273498665)) (node (node (lf 14966595743) (lf 3195245) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 121510599237843) (lf 15906726093)) (node (node (lf 11342766243) (lf 136350717116456) (lf 11342766243) (lf 11342766243)) (lf 1441184869865881632) (lf 121510733439179) (lf 1859795))) (node (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 114912455614601) (lf 59930430971973)) (node (node (lf 87421711769747) (lf 3342663) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 7449862223) (lf 136904835915977)) (node (node (lf 2617548835) (lf 3252619) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 1761367) (lf 69826438324327)) (node (node (lf 89464347826477860678582308) (lf 116560715481146) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161633475) (lf 68725718605853) (lf 140754200232120)))) (node (node (node (node (lf 1597587) (lf 69826438225983) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 119860995244116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 810733705035423890) (lf 3277089) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452263) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3359067) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 6107603027) (lf 13355938164705535475754)) (node (node (lf 55528088969251) (lf 3441023) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 119311441764553) (lf 131407411994799))) (node (node (node (lf 647199) (lf 17249067261) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 1785946) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 1144036915530023070)) (node (node (lf 118208171532435) (lf 3309873) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 1679437) (lf 131407143526599)) (node (node (lf 2214846491) (lf 3457381) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 14698569923) (lf 1941613)) (node (node (lf 125906229502117) (lf 138548666662936) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 52233044189259) (lf 17248886993))) (node (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 1035945575865442498) (lf 15369789603)) (node (node (lf 6789122479188201341064) (lf 3440961) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 15906480325) (lf 66527500738633)) (node (node (lf 12819095703) (lf 3211631) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 121510330785941) (lf 130307900350637)) (node (node (lf 15503532199) (lf 109963242962996) (lf 15503532199) (lf 15503532199)) (lf 6644342851) (lf 122610245001371) (lf 2039929))) (node (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 119311039013061) (lf 13134568226422340206628)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (lf 12819308695) (lf 16040730831) (lf 15638241481)) (node (node (lf 3422871587) (lf 3449251) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 1540278906820018198) (lf 69826438324271)) (node (node (lf 97318121824421) (lf 126456320278586) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 12839492372788972978204) (lf 208915598770268)))) (node (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 128657088397396) (lf 58827831877675) (lf 58827831877675)) (lf 954875284611965122) (lf 69825364418591)) (node (node (lf 954862087519273109) (lf 3309861) (lf 954862087519273109) (lf 954862087519273109)) (lf 3288719401) (lf 129206509478091) (lf 61029942616135)) (node (node (lf 10805813403) (lf 3178845) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 5839151171) (lf 130307900334283)) (node (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022027194524) (lf 119311441666201) (lf 140203773452463))) (node (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 1026919682631049378) (lf 109962437656616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 17114325151) (lf 12765570287955625001034) (lf 1071986469257216176))) (node (node (node (lf 14161191059) (lf 3195149) (lf 14161191059) (lf 14161191059)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077023240) (lf 15772442819)) (node (node (lf 7969822190145161576584) (lf 3457347) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 5436465223) (lf 13282196222757233557544)) (node (node (lf 2214846489) (lf 3342703) (lf 2214846489) (lf 2214846489)) (lf 855787295844221082) (lf 119311307415701) (lf 15906676941)) (node (node (lf 15503581351) (lf 1474612) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 999920078253801626) (lf 206716307046456))) (node (node (node (lf 10182981046451145187346) (lf 3227927) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449468971) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (lf 12013854871) (lf 14966972615) (lf 128108474212521)) (node (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 122610110881991) (lf 13503584176538449985582)) (node (node (lf 101716705222823) (lf 139650460008506) (lf 101716705222823) (lf 101716705222823)) (lf 55530505183301) (lf 139103053766861) (lf 1711436585126035516)))) (node (node (node (node (lf 368669) (lf 141304358756543) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 119861129461846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276964864197) (lf 122610245099679)) (node (node (lf 1252017190694215698) (lf 3309863) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11879702697) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 102157552558725185994768402) (lf 131407411962027)) (node (node (lf 99517145063587) (lf 116558433779736) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 136903762026649) (lf 16040960177))) (node (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 1884262) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 10330428896601853558792) (lf 3522869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1466515) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 3359083) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 1531274456545771588) (lf 13429720636300764741676)) (node (node (lf 56628003282983) (lf 1376296) (lf 56628003282983) (lf 56628003282983)) (lf 4094042145) (lf 12765570287405265141786) (lf 811091))) (node (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 139653681234026) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 57731139264549)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 6375989323) (lf 128108608659625)) (node (node (lf 10805821596) (lf 3424627) (lf 10805821596) (lf 10805821596)) (lf 1548349) (lf 990910679573217428) (lf 139104127590605)) (node (node (lf 22542605918217) (lf 136351522422836) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 51133398294605) (lf 141303956054201))) (node (node (node (lf 117108257235091) (lf 3424537) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 8560226109437932765320) (lf 125909316706469)) (node (node (lf 981886983952629915) (lf 3424597) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167016493206) (lf 184723389923404) (lf 136904835670185)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 122609976631447) (lf 16040943791)) (node (node (lf 101716705222821) (lf 1638472) (lf 101716705222821) (lf 101716705222821)) (lf 11953940561512800755778) (lf 1135028616763703500) (lf 141304224522429))))) (node (node (node (node (node (lf 548899) (lf 139104060407996) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 1826911)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 1946378261) (lf 3424599) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 114912791199944) (lf 59930565173323)) (node (node (lf 8338730055520019054755) (lf 3359103) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 972895731106496662) (lf 17114718383))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 1144036915530088654)) (node (node (lf 10671562903) (lf 3195179) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 1053955576194228418) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3375461) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14698602707) (lf 1071986469458493610)) (node (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832476190) (lf 1117012018962432152) (lf 17248919785))) (node (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 126459138850916) (lf 4094042157) (lf 4094042157)) (lf 1035941177416278210) (lf 15504023779)) (node (node (lf 119309428007063) (lf 3309887) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834773) (lf 14832771277) (lf 66527500755017)) (node (node (lf 10671579287) (lf 3309933) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 119311307530437) (lf 15906726061)) (node (node (lf 127004935774371) (lf 138549740404776) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 121510733439131) (lf 1859763))) (node (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 128107668906183) (lf 59930430971941)) (node (node (lf 102815008792731) (lf 3408201) (lf 102815008792731) (lf 102815008792731)) (lf 12416606375) (lf 14027448523) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3375481) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 52232641470535) (lf 61030076833871)) (node (node (lf 89464347826474012186542088) (lf 117660227125306) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235375299) (lf 68725718556749) (lf 136904768684216)))) (node (node (node (node (lf 1597603) (lf 210015244632158) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 1736788) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 954848893111279762) (lf 3457315) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3391835) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 5704933443) (lf 13355929156955920744490)) (node (node (lf 55528894275619) (lf 3473791) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913260) (lf 136903762043093) (lf 140203773485263))) (node (node (node (lf 148439304618014) (lf 17249067257) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 12027664488512367419458) (lf 1144036915261587614)) (node (node (lf 14429642899) (lf 3195187) (lf 14429642899) (lf 14429642899)) (lf 11289668610479358230546) (lf 5167996997) (lf 131407143526567)) (node (node (lf 4228128799) (lf 3506533) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 14698569875) (lf 68726792478821)) (node (node (lf 810742502202319010) (lf 139648178307096) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 52233044189211) (lf 17248886961))) (node (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3522881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 15906611405) (lf 66527500738601)) (node (node (lf 14966579351) (lf 3244399) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 117112149942421) (lf 139104127639757)) (node (node (lf 11745419427) (lf 116560312827956) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 120410684874907) (lf 25233924200))) (node (node (node (lf 46732801155093) (lf 3227925) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 128107132035269) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 13893198023) (lf 15638241449)) (node (node (lf 3422904355) (lf 3473785) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 1540282755446259734) (lf 69826438291535)) (node (node (lf 101716168335525) (lf 128655343566906) (lf 101716168335525) (lf 101716168335525)) (lf 55530236715075) (lf 121510733455565) (lf 208915598770236)))) (node (node (node (node (lf 11275534473) (lf 1720444884026638398) (lf 11275534473) (lf 11275534473)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 1026932878649893058) (lf 12913148743045081579550)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3195229) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 5839151123) (lf 130307900334251)) (node (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 13825851550) (lf 3187075) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 18143619768329) (lf 3424565) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 6241755205) (lf 1071984270166999206)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 1026919682631073957) (lf 116559507521576) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196232862) (lf 12765570287955625000986) (lf 1153052362329948336))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077006856) (lf 15772442787)) (node (node (lf 7969822190145161560200) (lf 3490115) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 6376005711) (lf 15638257893)) (node (node (lf 2214830105) (lf 3482023) (lf 2214830105) (lf 2214830105)) (lf 855787295844155546) (lf 121510330671253) (lf 15906676909)) (node (node (lf 1035923583082487970) (lf 125356405981236) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13356277955) (lf 990912328639266970) (lf 206716307046456))) (node (node (node (lf 10182981059645553156114) (lf 3277079) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228243495) (lf 128107668971721) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3227987) (lf 120409073868947) (lf 120409073868947)) (lf 12819161239) (lf 16040714439) (lf 16712016073)) (node (node (lf 11476967587) (lf 3219847) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 122610110881943) (lf 16040943847)) (node (node (lf 97318121824393) (lf 116561655005256) (lf 97318121824393) (lf 97318121824393)) (lf 55531042054213) (lf 139103053766813) (lf 1711436585126035516)))) (node (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 1753174) (lf 96218878664867) (lf 96218878664867)) (lf 1630279) (lf 140202699612367)) (node (node (lf 1252047977422446610) (lf 3326247) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11879686313) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 14430150867) (lf 131407411765419)) (node (node (lf 125905424130211) (lf 117657945423896) (lf 125905424130211) (lf 125905424130211)) (lf 8523341871) (lf 136903761928345) (lf 17248936169))) (node (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 1917034) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 10330428900450345598984) (lf 3359035) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824099) (lf 13758980293) (lf 1908841)) (node (node (lf 10805829787) (lf 3391851) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 1531274456545771540) (lf 13429788191944845393964)) (node (node (lf 1324083581899038754) (lf 125355600674856) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1441185969646010416) (lf 122610379350227) (lf 811059))) (node (node (node (lf 14161240211) (lf 3162383) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 7449731147) (lf 16712016103)) (node (node (lf 10805821592) (lf 3473779) (lf 10805821592) (lf 10805821592)) (lf 4094124085) (lf 972894631594852500) (lf 139104127590573)) (node (node (lf 57727112241189) (lf 138550545711156) (lf 57727112241189) (lf 57727112241189)) (lf 13624729795) (lf 68725718605909) (lf 136904835801273))) (node (node (node (lf 99516339626131) (lf 3490073) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 981886983818403986) (lf 3473749) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465954029718) (lf 114912858317001) (lf 9150634525732254580904)) (node (node (lf 12013854883) (lf 3441021) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 118211661586583) (lf 17114718439)) (node (node (lf 97318121808009) (lf 125357748158536) (lf 97318121808009) (lf 97318121808009)) (lf 11953940565911115702338) (lf 995415378645057692) (lf 139104127525053))))) (node (node (node (node (node (lf 141841429446674) (lf 1153060608667254972) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123428) (lf 139651399532616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 58829979639883) (lf 1062977070778040484)) (node (node (lf 6241361947) (lf 3473751) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 1728595) (lf 59930565173291)) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 999917878962077846) (lf 140203773485287))) (node (node (node (lf 13691617436) (lf 140203706269886) (lf 13691617436) (lf 13691617436)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 1004422578034032798)) (node (node (lf 14429659287) (lf 3309867) (lf 14429659287) (lf 14429659287)) (lf 3557187603) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 8117414157133615939732) (lf 3391845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 14430134467) (lf 1062978719843958954)) (node (node (lf 125905692598437) (lf 128653061865496) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 1117012018828214424) (lf 17248919761))) (node (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 1035945575462789314) (lf 15772459235)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 15906513101) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 119311307530389) (lf 139104127639781)) (node (node (lf 11745435815) (lf 139649252048936) (lf 11745435815) (lf 11745435815)) (lf 4765294659) (lf 121510733373595) (lf 1728691))) (node (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 119310502125705) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3424585) (lf 120407194837147) (lf 120407194837147)) (lf 12416606359) (lf 14027448519) (lf 128108608430249)) (node (node (lf 3422855203) (lf 3408249) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 1540282755446358086) (lf 61030076833839)) (node (node (lf 89464347826477860678582280) (lf 1523770) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8338874188302428700867) (lf 68725718556701) (lf 2072701)))) (node (node (node (node (lf 13020446866) (lf 210015244632126) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 954862087250813074) (lf 3178789) (lf 954862087250813074) (lf 954862087250813074)) (lf 8781505959783715651750) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 6241361941) (lf 3440987) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 5704933395) (lf 13355938164155175485482)) (node (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913244) (lf 119311441764505) (lf 140203773485231))) (node (node (node (lf 1433759) (lf 17249050873) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (lf 12027736546106405347394) (lf 1859683)) (node (node (lf 14429708439) (lf 3227955) (lf 14429708439) (lf 14429708439)) (lf 1482931) (lf 7315497035) (lf 127008828350631)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 8043744303020015894674) (lf 59930565189709)) (node (node (lf 1026915284316102818) (lf 98967321215016) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 51133398278171) (lf 1153052362330144976))) (node (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 128658296356966) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 15504007363)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 121510599237829) (lf 139104127639725)) (node (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 999920078253867210) (lf 206716307046456))) (node (node (node (lf 46732801187861) (lf 3277077) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 114912455598217) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (lf 12819259559) (lf 14966972619) (lf 136904835899593)) (node (node (lf 6644129827) (lf 3506553) (lf 6644129827) (lf 6644129827)) (lf 4094074925) (lf 119311441748167) (lf 69826438291503)) (node (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 139103053766869) (lf 208915598639164)))) (node (node (node (node (lf 13423018121) (lf 141304358887647) (lf 13423018121) (lf 13423018121)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276696404162) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3211559) (lf 47830433718291) (lf 47830433718291)) (lf 1369121227842879528) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3277149) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 6107586627) (lf 130307900137643)) (node (node (lf 10773132750418941878306) (lf 102264782405656) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4228341807) (lf 136903762026697) (lf 17248936173))) (node (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 18143619751945) (lf 3473717) (lf 18143619751945) (lf 18143619751945)) (lf 1532083) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 3506535) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051482) (lf 46734814781461) (lf 68726792429645)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 4228358177) (lf 12765570287955624935450) (lf 1153052362061512880))) (node (node (node (lf 12013723795) (lf 3260685) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 8634112179769926238370)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 7449747535) (lf 136904835916005)) (node (node (lf 1297054836638056472) (lf 3359091) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 846779546229620890) (lf 990910679573217476) (lf 16980484301)) (node (node (lf 1384489) (lf 126455917625396) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 999919527894007962) (lf 141303956185305))) (node (node (node (lf 86321931657363) (lf 3375385) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 8560262142083443769540) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3375445) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128038) (lf 16040845519) (lf 16712016041)) (node (node (lf 12013838499) (lf 3375485) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 119311441649815) (lf 17114718443)) (node (node (lf 128104984289447) (lf 117661166649416) (lf 128104984289447) (lf 128104984289447)) (lf 55531042086981) (lf 139103053717709) (lf 141304224653533)))) (node (node (node (node (lf 147339658756124) (lf 140754603065566) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082665643) (lf 125358687682646) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 87421443301523) (lf 3408169) (lf 87421443301523) (lf 87421443301523)) (lf 97318457409704) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 14698586323) (lf 129207851638955)) (node (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 8523341855) (lf 1117012018962530504) (lf 16040927409))) (node (node (node (lf 5570207763) (lf 3260675) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 2031736) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 10330428900450345582600) (lf 3391803) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550824083) (lf 14832738507) (lf 66527500755045)) (node (node (lf 10805829783) (lf 3457387) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 1531270608053633044) (lf 15906726117)) (node (node (lf 1324114368627269666) (lf 126455112319016) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1441185969646010400) (lf 122610379350219) (lf 679987))) (node (node (node (lf 7748434236364146507923) (lf 3211535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 6375989319) (lf 15638257865)) (node (node (lf 10805805208) (lf 3506547) (lf 10805805208) (lf 10805805208)) (lf 4094124077) (lf 990909030104334484) (lf 9298226494919463764140)) (node (node (lf 26940786647049) (lf 139650057355316) (lf 26940786647049) (lf 26940786647049)) (lf 14161600707) (lf 51133398294557) (lf 140754200363224))) (node (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 981886983952621714) (lf 3490133) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465551376534) (lf 14027448525) (lf 1925227)) (node (node (lf 15235080355) (lf 3473789) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 122609976533143) (lf 16040911055)) (node (node (lf 128104984289445) (lf 126457259802696) (lf 128104984289445) (lf 128104984289445)) (lf 112713432342723) (lf 1135028616763703452) (lf 140754468831452))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c4194c718e5617644024c6f855e0b82636c72b100931ae39687ec98d301845f94c67855e0b6a632c6330e5e0fdc3344c638dba20bc3f04c6186360b7a62fc82f0ffd31763b086b298b7055403480b89133001c44b883792ea20da429c853005920f60168861107a22640de4c598e1e1c2c257848a98af1cb453d4c5580d20b2a5b1c06d16c5213e42789650f99314e04a858898a30c1c151835d05912146428801e989f0c343e84c4d86e60c1c61e87ee94e329c44b44c4b8a123126036853c988f1b2c1fa8668988b0a9c4194c43966e19a241ac3e908f520ce41a88329883109c2b34c3f92de212c29e4c3d92fa211e42389690fa130ee1b987ee987301b41654c3787ea19a461aca71125130ce1fa8669125614ea5aec52516b91dc6016877110ca246c4a84c318426085c2da85b301b20374617c489090a2a12616cb2d0cd523ae4b988ea871f0f5c25e8418871b0e3c010838c985705cc17682de9853147c2e84c27900620042fc8b84984b18c43198a510eea295a611c1cb0419308626384c30d09307e3c081cf0d69307656784a297e311045f84c1b8992104a60cc527087e1acc2c487810efe305e0578034982b164450e4c1389921062608c7810f6d303e3228688981b004405f4c0b981627fc36789be98171b0436189b29813160c22f8588953317d454c4c078f0614043db4c05886e1aca601c7c30ab92d162c78b4495772aec3e94c018dbe1ad25ffc3070fa12ff655e87cc97f70e5417c4bf983860bea5fbc98b16f61f325fac95511d12fce15782de97e31dfc3594bef83a20bea5f6cb3112cd2fae12e802697d30c843f14be7864e1f8a5f2c64d0d652f8e0db82fa97c3213c480856697bf2ca44bb4bdd8b2a1f925edc77715a92f66586856697af25ac4824bd59536159a5e9c98712012f4657b8924979f06a43768686979b1d645e5c38710012f262138698978f147c3e44bc58c8e1f225e1c1a90dda2e36323873f0d0d135626a8b8c90cf2474421c02d1086219a5e0c369066d2efe3e28722977b03d42eb4bbb87aa11125dcc76d10192ede18d87e4976b0e044024bb381ea0d625d8c753004d2ebe5948924975b2e8c3f74bab8f4e1a325d4cb3715e52e9e2078684974b1b1c3ea4b858eae2e125d1ca6f11692e8653788fa973f18c434c4b9d8c621a725cdc1cb0d692e6615b83ab06a52e5e3108b958f22207a5c9c4390d652e461448034971f0c6c3f14b8d89ae2032459c97b11652e2e36287d297131bdc3f04b8792f6249a5c2c759004d2e0e4b7887d923e21f25c0c6f50fbd2dfe3b186a096fb102c2ab4b7b908e25a243fc97310fd2de64b4896b11952dde40884e3101d2dd6158835290bf00b4070885f110325d44404b73965620425b8c56709c220325b7c84f130a20425b6c38106a52dae15b82f896d30b643454b6792da24d434d4b658822009a5b1c5090a7d2d86157831b05f122861b187ee909321244504b5f8f8222c44c3895696bb185c24f85d696b70adc1a94b598eba009a5abc77d10412d5621f858896a71fbc5a8c967169f25ec4bc4b4d965222c25a5c58d0fc92d262c687e2968f1b743ef4b458a3a1612581cb0303c92d0e25085d69177213445d4b418efa207a59fc78500692cf645988451677259c3e84b39855e0c5c17d484b909623fa59bc53f125724ac4aa88fc966b23fc599c91f11712cc64bd88f8965f0c943f24b2d955622da595c9651653261c4c24b278d322c9657b8964964718642c44b21884a1a6258fc6310cd92c764c2884f12ca1f4258dc96311312c6619a88bd909e22f258bc6df0efa1ae258ac43916092c0e58188a096271d1c4004b118856159c2718698961f159c40a8b0d920a25ac4c54b0b88721ada470c96311c12c2631c87c0960f1444303842b0acd2c1628e858b0b092c0e424896d0fa52c0642789650fa52bfe3e98afd957622ca57dc2af06360bea57cc2a306d20b2257bc987125d2bd6264802695e70fd43364af18c6219aa577c50b0f812b3e25f8ace95db14742c6858295d723ac4b988d695d31a2434384cb0eaa009a573c6890d0e132c2094ae589ea2b5a571c79309ea00d2570c22f0e512b7e3ba872895bb18cc396870895b718cc3968a7b0e122b664bb893b930e24ea56bc28d00692b56416881e95a718cc3874ad184520d62567c4c10ffd2b363e383450ba12b2e10f835495930ebc563c3ad00692b1641588229587192c3e44ac190562afe3c1881e957b249c55dc97b12cd2ae64d0806d13a524d64aa893494eb29d40034ab780c214f255ac1870d152ace4158820956304941a94aaf86a6053c2e84aad81ea1742555c84912552aa61fa853a954f26842ce89fa95372a6c4804aa58e821c82551c61f1543187401a4a9f8c9a1f2254ec84511f214f254dc84f11ed2a0e003819515052a662f98026952f0e145404a958e461ca41308a938982009a548c82b10012a3e3a08804951b1ddc3914a8b90561ffa429c85f1073007c41c8852906720cc0034a898ca612843934a8780de2a160038a83803e20cc4b9885095031d3c3a6802694ff127c30e85ce94fb1f145334a7b86e61fb253cc4390b0129de1fa89fa94eb00b441b897510bd29ce42f802c94e31fac537c84712f929b64ab898712c929ae1ed83d70e4129a6053858494cf072c35b4a658d5e0bfa531c0870ab9) (q (ReplayFast.packedGroup 6 0x243245fc97b117d22b64c388ac919f261c48548c3919e230a431c91f10c5012e48f804a91ab247c48848d3923e24221e9c95507a505c64aa81708f8325843e048d192be1f02457c95b0f8122b64ab87c0911b25743e046439242190a434c9230c85146e47a851a87a7234c1e9486591a20f4a431c8d507a50ab645682ac90b722bc1564171911a05c2025c869009500b6432802c90af218c016401f90b6007a42ac855003d210642b801e800f2104003483f907e001a41dc83b000d2b8632a8ae095df18cc5774cbb8d9e32ea672c64f19c934d63188d3498671b0461946a78c9e1a9a6f2c7d1147d332e02d8cca991714b46454d6f8c6235ba6e2c6471b89316e1828c5a98570ae46154b7f8c722dfa6c1c6d91b05362615c8d889b4b0ca46d24b6d85622db2664c6c31991307e3288c1e95bf193456f4de38dde330a6d5c2511b5534de25e8d369bc31bc43f24ddf833606941194ddd856e362a6edc1250c06376601283929613127c2e7495992f625645844dd7893e1c826eac4f709d21eda275c7b109d61ee24b4c98b12d625a463f4dd3893e13e249fc955127d37464bc87d09b9f30f46354dcd802603526e5c7170ba922d64b588b49b9314445ec493d92f624f26e3c40d0d1937163a48721097a1a124bcc97912cd370e0a483529b8314445044dbf8e861d140134dbd844e0d4242ec85d005936ee12a82329b7313243454cd5884e33526dbc10f0595216600f891b10b136d63048db38a22159a6d8cb4f120536be3188a0e906f20dc0034bbf977e0d4246dc96311b523664ba88d89b5b013c08a80909b5705d40d94da98026032a0bec17d02f60d426d3c7c50c8e192c11983509b4b004c2ce80d292f325ec4bc87ec9b4709441a84da18ec620326cfc22f06a1367615883509b371bec3f24d9986b6061c1644d978c32209a6cac5250f91364e2888a0a9b23262c4064d8f881a1a126c6c35906a2045c54a4bb18eaa2ec2665c05d1995237e4b988de9b17072c17b493392d624cc34d4d8983a20bfa6c3c51f0bde200c6148d858b9e098408b8acf004d360e32284370d6d360636284270f9a32ac2b64d7f8c262042647c651191d35f63de8d1f101d35ee05d89bb002227ea6bcc44309ce13d43d94d7787522b926bac5f90bee009a6b9c023004a0e2a6b8c14f076935be35f8d6d8f9e2c9434e4d6b85be0b6c090808c9ad30d8c4f644c7898e1412619c6311865326e37b8c9a9acf25643e04d65833a1a1a6b1c7851aad35865c886b89abf1e141d688209a771bdc69d4d5d905a356e6aa8d53104635665608d57876600d26aac785076220826a9c6231aa3188401a4d4f8a162aa25c0c59117013536374868c9a97045c0134d4984b20e2a6a3c3b10069351628e858d0ab52bbe1fa8aef0cd22aac4ae4d43806a2b2431188229a73064c69c8cc89a83052c2c443e38ba2174c1f184a49a7f18c43198a4e9a7b045c2ea485d92e6217269dc31f0fc134e659682c89a6f0f5c2524d358d322f443344cb382422e124a4c7c11966159a493c973129124064bd8926909f213c4804d3385460b22698c53b125619b2697c82d0fbd34b639687ea9a5706dc34e4d29855e0b72693c5c30f9123ee4b588fa9a4b1e1c40f4d23856e1f22494c96b1251263e484891f131e203243dc96b10f5347e68f898c9a431c7c2eb4cc78c621b0c66348e792d6239a675c58b19d5347e49a869898a710746294d1d904e0bbc35a4d1b8e3e0d6268cc2bb01ed345e3b08722968320ac5a04d15884e344e2b386991a2324d44834b018d3224be580892e9a1f2cac4064d0d930a2042685ccbf101924164b589050acd34265a887ce9a0f0d6c5a948e992da00444aa88e908a134161588bc49a071f34680cbed0a7533fe15a87c899fb1bac5d34b338a3a160247fc8ff16660b2a55dc39b101d23e655d88f88a5f0024006852e99f71ba43f04cf98c6619aa430c861005933de213856a964f2c9c3e64cf596a21f32679c6d50d0933c60168863129e21d643a809a930b2c044c24cef8ea22a42676c2af0f9133ae28e8a789917002c07a8c8a99d31ddc4134ce795b21c2a1a7c7c709422a241a785d699cb1024353c6850d4e0f9a671c5070f9133863958686908b259c42289791875337e1ad87ee99bb0eac4104cdb97be1fba66ccbdf1019335e19080d2924f249c5784cd58c721a62669c2b706a1328e20e8ca2999b01846664cd181020b825a2c0a71689333e20e8a68999b0fa42ae4ccb996a1f22664c19315e1331e0c9866c97cf16545f34cc58e5619a2661c5910fc9330603682cc997f262c65ec96b126532ee0c982c9165a2bca65cc64d0e4132de05380d2996b002400586569967240c4bd89589537142421383f50ace2a6c29d4cb187560d62657c2af195b19143e44bd597aa3262655cbd312c932a636887d2819b033417580d4994f142429d4ca582f21f22651c7610d3132861ca8810993f0c7c17d4c9d8d962ff45794c9b864a1f8264cc5090a79325e4b387d2992b2ff43354c93957a19aa536c7c114da1f4a648c1d10d75323e0e886b6991b0c4c3e84c8b894a175a644cb3d05a1321e32b87c8990b2644466c3bf109b21344664c83884e32063b1869894df29bc4944c678636319a63fc6bf0f9931f6213869c98f71af43e64c798ec61a6a63bc6cd0f9931d61f9866898e7) (ReplayFast.packedGroup 6 0x16545f441d987a2076452089bb145628e44e98ccd1ca628fa666c2a31376290c2c687e31cee333451e839b12aa0d745a688b1117a2ca419b8335101e16c410887610e8222b43178722999b1af4180858d054626ec0c9851d0c6633344c48a430736203c3b18e448a33146441d4d0d87360c446864e899d121f3a74ec66d1d3729cc25b88389d331cf400f89469d230e8c4084e778b1a1f7a71cc6d113f933365c388b30cda333416641d987a239dc0ec8605148629044dd8a2b147e274c71c830b0c1a183c51e8e9919d63a4451d4e99947e0c2c4fd86d10f9e259c4b688b302e23a1c51d4e978a3a3a562c78e93814e160a748c6c70f9e259c0b8896c9d1f18fc28b890882e324d415186391212146428b8e8d0d361d9c430883b042e06240b84e8d837606e453a41d983b2290a743c6d51a1d39fe2c785569a1f19143a88687030e314262ecd0f0f9d076673b83d103b227744e28a5d0616317452986c71c5738ac3e74c5d8c8a1b54714898b16f61f3c3688e871409076662e8e7f1c52262c4c888b5197a2dec4268e8b13860e6c1ae81d906060ef40f08d329d1738c43e84e81860e1f3a0ecc35d0736270c71c830314ae0ef469981d918f139fe740839b1022262c4c888b516f6213473f864517fe0d744e183030ea234cc0c386869cff0d7452889bf1cfe0c1c6288e8983c20ef2743cceb162a2e4c27b814d0c553a16344868504be06b2741cc210a093a0635e839b1022262c5bd86d51cff29444df830b0f9d39f605382f886cb0d9473cc18f059139de1e8858d1ccd38e63a38e391ccb35d43ff4e398eba191c400825d04a61a2c3918727081213c460e4a3191d621421e8ce3907a229045218e791c4e28c451289b71cbe273a518ce791c4e28c462ec9af13b638a44c58b7b06221f42518ce271cf239f473b82a3146214444dd8a3f147a0c2c7328de518ba28ea518c2a3141626e45198a310a120c2c73287d1145e31764b2864517a62ca42b3880d083a31725f0cbe112c939f64e986bd054639f42888a3f0f9a259c4b2890917a62ca42b3880d0d2a1b5451d4e7d8d7a282c51985090f9a259c4b2890917a62ca42b3880d0d2a1b545174e7b90022b3c73a4e799486287437489d3054639dc7138e790a22283451e87e1060238a44c588fb116a2f5c45785690c7e190419089a100da025c64c82cb1066177c2ed836510a139e61518a0b146214247328a2f0fc20c04190899f00da38a44c588fb116a14fc16683e9030e303a73bc6470e8e1ffc4008685099239d609285fc9ce71f84737c3210b410f4671c83d11cde2902738c84d132139be52189d31c4e0a8c4dd8a2b143a14441cd835d060620444c588b5115e34cc31781871cdb1d44735c6e90d0d399e37487de9ccb18e43b189091312203251bc4f5088521a632286d70d650f4671c8e2707a2277452e89c51cbe29821e8c9d30cb2389c1518e6514be271c5148a37061614443e8896712ca22cc4848bd30c5e159c2b483d106ba31441658187031200e40038e691cce296c4348747084e1a2c2078a069cd31d443434e678c721b5452a4e659c4e39944e18e2913162dec5ff4e659c4e38a44c58b7b1caa28fa731c52108120f9a730c6450d09397e7158e549cbb19ac539872f1071396e1d18e598742214a72bc7c505f1395618587d09ca7255457e8bfe9ca32d344dd4e4f947a18cc4844e4d8b362fa2438c0dd1509026e41b88710135392e36e87e09c93165c37187de9c8f1d043ff4e458dba28ea721c2a3121139064088a429863233c49d8c310e1538d671a80de9c7f0c843f04e3993a628e471c89ba9c7b26247144e3b9212262271cce27169a290a71bc3f70a752d361cd8955169a204271ac88114e538ce28885689c630c44717c307135d38b63e88e2b92ca2ca4714c39b102125561ae89549c4f290c51586091439389611087249c47188c01a4e2189d213cc23f4e1f801e0f842c24e1d845e363270dc46b08e21eca70ccbb1004e385e208868a9c2b0a1c14581849c27073c35d4e11845e36fc3914e0f9b7e1c82706c03309de382e394891f0461382636f86b29c0f13cc27783e69c0b13cc2254c798c7231e26ffcdff1c07296c3968a4c9c03052407b4dff94b637e45264dfd9a7e37ee39686689bf318cc3344df7805e18b26fac6550c530acc3e446258c5200c43124df38f3a1e943904df18a4237be32987c89bdb05340584deb880211e26f4c64f0d65379e16e82e3056606ba4bdc97b13cd359e69c86010aad34e62ae81230aad306615a85230f9125862f68960930f02b417c497b8fda0da44e94975849e1c8a4afc009056a257a4b9c02301ed25ae345891b82ea246a4b1c19315f125862df85f1123e009a4afc08112bb0b7c16e825d035d256e2cb89578dc61f924aac2a30606064c164494f85720aec007494389420f9a491c59712431bbc3f2491f8e420954394491b84a206b248ac19115e124463618d38918f193c60c401f918e007a44ec8c7113900b648d802c800f246c0034643929e190a42bc94f10ad21064a78840907f253c41f451b92c6146a42dc96310b520ee4b1883a9123258c448487392c621ca436c96310d90ab64ba82ac921b25d44a1490b92ea2452476c97511d922964ba88a4914725cc451489592e62252457c96b115d24264bd8d6690cb25ec43248f592f6))) (q (ReplayFast.packedGroup 6 0x2ca43e7880f10221af436386d10ec23b0c7828e269e130da41518c3b0fa23c1e4b38965117e2ca419b85ad10213c164fd8b931475241621389049e0719145d34f019d861a1a77fc51d0ab93bf608f80d49df730ec77ccbdf1021217e42f8a429c8b18c4361866c90bf39142d481d913760e6c181804985460da40248a3f163225f44bb88b5117a2ca41658337101e20445bb81050076338409a885e96330a8c1b48c3b0fda12e458c8b3d020e043c19b8847859622d4460404985460da4024884712ee22f45948337026a2042423c2a306d230ec3f684b91632211c59e88c1020e0cda59ec5e91082245a024cc3d06d22bfc1518c3b0fda211c4608049021e190e59e82ca809312e415183690bd2244c48c891710fe007c1b282410e6a22c445d833b12e203843e7800100060124363864311592c661518b189def00e428a85689deb16342cd899c9de71c1c10d4ef1881e1a32777c40f0aad3bb6699836503122a12775c515008215a2772c2a306ca0b2c420803b110a0382771cb3d1d3d391652181d9073626ec7728ee306060a8c1b48eeb1022262c4c488b517ae2d3c45f82cb12c630ec19b806d0a6a28e409889a10ad2391450e4eeb85460da409a8613066e287446088b50596258c0368a391dd339144d04ee39dca26ec2d48ee906060a8c1b48ce11dc6203a670c2a306d21dac3b78273147a28ec19a864d0dba230446188b5130634cc4b187ed030e338451c4ee9937616a418182a306d23b9c5bb8ee39316262445a8b4f117e3ad41b28c3b066e1794771887f10a13b9e151836910ae21744428ee718761fb42f285e710a22c661b28241163222c2773c2a312fa25dc45a88bd1dc60cda772c9bb05460da451f830b15fe28e46f2896712ca2d3c45f8b290fda0cd4407872b0e0608443b08ec30e4628f2771c2a31d6a0b2c03380e08a1f143c033853c96e318445b84ee189c2159a5ecc61117b22ee20ecc1d913a53b7e31989d89cdb01ac05f4e5f900620043ae8a98919b1b7c5c942158c6e18d441b41d983b20cb45218a4113762334506851f0bde085469e8a3f0c0a397a466ca4313760a8c2d4839b06ba0c0c466810312aa0b2c6998a3900da061c4d08e45143a142476f880f131622bc3178e6c9dbf1ba47348ec38c8a191c744ca3b123b1d8c51e410386060d741cd82a3116222e445988bd1652212c4648337066a203c40883bf077a04d413984e302060a5442e8a731086221c4288881123a055c070861500da145464c84b50a7d23364dd8a4306060d741cd8a3f1dbe3144466898b13222dec4268e88919b26ec5218a3f07360c0c1ae8aff1472203c408875109c60d743e88ec312e204bc4664edf917625c46f2450d8a1a143c41b4edd87d21a2276dc6470d0d3b660bd82309daf14942ca8e929dab14245144ecf814e3b3a769c5251d9a1624768c61700693b3e2c984390b093b3622080349d97035c2e84ec987ea1b3c29d87bb15e53b1e136827703c53b0e2d48ec29d8b09cc19e4ec38fa2259c4598eb5117e0a8c40087ff06b6176419b83351b0a3b062878067187d3afe5bd88c08ce30fd43384ebd8c66288a75dc591090133ee1908cfa9d73195411287229d6f14242b44eb585460d9c759c06f05953ac600881e69d5f1c2c257870e9d47191439f8ea29d5b191c3a5868a9d57004422a4ea98c8a3a8e36a86869d3b18cc397870a9cbb064c3188cc90ede3a7272cc6330ed6397257fc1930d9a2bfc6994d87832619c26c2c27310bd34f640187ff1b0a1742567ca81100108562f788030ffe098428f8d87042a1d1c3ad8027022e04842ea855f079713bc69b42158bde200c3ff82610a3e361c10a8121004e2b3c2ea804f1c010856130851f0bde156c2af85970996105401383d71a7907664e981d9148226ec10a8a3f06162cf450689bb14560c2c2858a431d4639641e58c3f987e1f421e5ca2b0c1e183450689bb1ca228e4185850b00ce0f2a6ccc60f0c1a3a3c75443cb85461f444b3896516622424594853b0c5e0fa41e58ea9147a1d1c5898d990d153aa632088371d5229ca72cca0d145626ec7518e9f0616290c1518eab05960d9c72c4eab941a28ac4dd8ea31d3e0c2c521806f1cb3142c3e8896712ca2cc447a8b290a7616d42d98811101a036c25684dd1cb13a8e4dd8e9f148617642ed85df107239544b28ea3165218343078e4714e628f4754c3a11d4f1dac4074ea3948625945948811101a391c1d183a1147a1da45394e518616142c15181930d9a1f3c4b38b311166242474f82cd0c6a18dc037806710662144624c5db1c6d0f463ba86b2842b07645068a2b0a1626ec5208a4305460f447518e51189228e472289a100da085445888b9115a212c317853f0a7a0fa42ec8e47147a18e451d86d70ea21a1210ac50b05460b34165818706b62c4c51e82150a7a23dc456862f0c7228ec36b8e68842b0a8c16583670c1e18342ed85ad05460b34165818f06b620e45898a73147a0e8410a876b067a203c752c8c3132131264dd82a312aa22c445c88ad109618c43198a3b147a391c2ec8c49134216545a34ea386020c243f185951341394652082a31ca228e45f489a100da38a44c588fb116a14f42ec82cb06b61d444034ea187aa162274fc30b06cb0a8c1b24e67859a14de3dd85370cd939162ca8e66999b1434287883297d3) (q (ReplayFast.packedGroup 6 0x1eec29f413f81aa034409f815a9f371f1417287dd0d6d0bbe17786ba9f331a7404c8e8c9f2f051c2eb4f958c0a208a7c9c3f707de2a127c8c4ef0ba933e60a1815a8feb1ce41ba87f48e97065467c47498e961d240134f8f810e0b727c6c02300421d7a7c5c56b1a23344434e4f898dea12027c3c3df09ce112a7c2c429085629d27c1c3870712009a57ac8010ffe0e1c1c48af497d720043ff8687024a2faa7c0c383070a35d401384cb0ffd3dfe1ea844a9efb0d4c129835884df09bc0b482189ef72dd41ab82851b753de60d486869eef0dcc18181931eeb24a445a866b1ee71ef41644f71875202c27b7c3ab06a13db625683f8911b22343344a83831a2a0a1e8c64d07a13dae1bc87390fd93da631b82a512113d9e18d82f69ecb20e47b04b3586d217741658b350a793d8e3108791104d3d8626f813b14e53d7e289841f0ad53d760e5831f04153d6e03182a705953d66009847c9c171f147054f578d9a1f3a7aac40b02553d4e3068bb89ea31dd435a4f4f8b0a13cc5dd4f4d965a39127a5c41119e53d263a887fe9e8f18344064f458a1616d27a1c04d01153d060368c4f1e7f2bf4165423f82ca08fc10d4f3d9182262c19a8703101d260e4bb88cf0b65230e46189829e77212c4684c39860a30e2433c45b07aa105230ac8670c293c0665e8bd71e013c3659a853e9e07109c4fa488d955622325acc75b16b136663228d9883bf077c4e94f01884e3bce34c87bb0acd3b9e36e87e49dcb0ae478641e784da09dc0f34db984961fb2670c7350fd9300e31e81b90d352c662ab899187ae25ee25e841491cf3c242af488b8db23c0a423c5970dde103c601868886cb109c22741df8092290a0ecc6471b72191c34586870f3a1bac53584128313142c29d4171883e3ca2095c51d0b16155a081c51f0bde156a024c2a303b205c44dd882f14820da41cd830300922834095881116ee203c6708ee7020625f44bb8983116a22f44268eb5066e0efc09a888b02ad040e1cd812b101e0c0c1b48c3b0fda1774395810312aa2be451c81870dd23c02095c30306d20a8c4c58989132222d45a788bf109a3ad461d8337077e17742f2812b1dc90126181839b06d20a8c29881890c0a3cb402485a91c4e16345998847083a30ec4be8983116a239c426895505962be41de8a3900c207840ef855d07d2103c22889fa831314c4181839b06d20a8c4088b4d1316262451c88b5169e0b2c57c8365163201840c381890b5225ea773c36905460c2479888b1117622f44c18337187604d42ee8ee682df05bc7794847854617642d68d45066e01844234f39916a0b2a79bc59d12413cd65d18c3a9e671bd43f24f31861230e2797cba305953cb628e851f1c4d347e3b684251a3e2ee2795c40f0ab93ca628985669e4f1b5c3f24f1f8a222422762c5090acd255e2ce895699af029c2ca8cd694f3164453c4e699e3e173a0b8c1d902e21f9c4184d0f8e7e1a120b8c171131622d45bd8a41137628fc18587cf0d7a1b343638a391a1e28ea72ec91b0e4d39562968e5185761f2257fc6d50c8a39a2197ca570c6629220b8c32f148226ec51f8e290c0a05c44d08aff1d2e389a57fc9bb0a3e181452085ef0ba2035c1518e5512ce22fc76241718c0a2bfc713860515fe28ac307860d147e0c2c7288a3b0d8e1f3c4b3896d02e2397451e4ee385723a1e32a87c89cbb0c2c36387cf12ce22cc62a8e9f117e2e1c151839b101e1d8472e8a390ea23b0c391835d04220cd2728c51d147e0c2c6278ee312ce2e1c4598c551e4e28f41cd880f1ca23a1c51c4f278c9a1f2415d82b9001e10fc2c480af05e61aec3c4878b00692bfe0598a3f0a3e17bc2e785d11e12156c2af83e907ae313c4b3896d170e2fd457f8a39081e27ec2d286d10022114420e8589015a3c960078c6d85722b0a57fc30b15fe1b346c3835b18d93c8e00884509e43052402f4e518ed2394278fc1490ba9222e42b888a9e3b074c35d4f1b812a02ea78cc4830e413c360e682f697cb288c5f28a209e130454027808a9d8b0e6c7894db7854636da728c1930d9a3962197ca41147e38a450689bb05463c64515860d0c1e394451c8f0d1dc6395419789670bb616b445f88391e1229cc762880e9b331b645c9432f8a1626ec18582a31caa3b044b38b31116623d4484853b0c5e36641f48a3d0e8e1a2c0c3891b1a661c9c39184830ec216e4197880e9e3326ec1858a0d0b523c3472a8967116622fc1cd880f16ee0d746c2c2a305960cdc19a8067026a361278bc747100936de1b38db69e2b12e441c4f1386ba0cda788c18905993c3e1868c4f00da259c459835d05953156151836718a93c3618587d115fa3ad2771c30b1dc507660ec89d29e170dac3f6824106693c261d183a114e53c1639c89149dd301fc0934e778976141242fc967169e22820ecca4313760c0c4dd885f054607641b48a2b073639dc45888bb117a2ca44c18337102216b461d4e7787363c147748a0d05460da469983650596258c0c3818900c228e44bd8977165220443748e771c4d25ee51582a306d20cb44bd8c3b0e5612e42ec85e310aa35147138a1d102214444c58989115e22fc31783370d0e037436b883b0c7628ea774ca2b05460da42ee8c3b12fa25dc45a8b290596258c408806d14723ba47134f0594560da451f8aff14723c244be897716f6) (ReplayFast.packedGroup 6 0x407a899c9c303962942898c07b00bd44be5a987d49e6f0c8479b512d8012068c6b5512b86360b72894c90d14e5449e15e87c8a24b14743e451239662329a890cd370b9d447e008830f03d1447615b83ab05ed446e15780a706320bea88cc0090115445e1578d6b214e002483a4f2f86d23cba88ac08722270c8c16f5111862e0b6a887c3690fd944362cd910b86521f92884c2bf0f91441e15b8bc4a20b1ba43f251038b361ba48624b8986522e22880c175035d43fe2cc855aa1fb018417150fb845e1c8a591c525164525e64bc87cc87870dcc7bb897d0fd90a5e0e182f684d70efc1e1826b052d43e60308fbc913322640de4c018efa300287bc76f101e09d487350f58a3e33b2683cd070f9943ce39b88529a5732f469548978016022a0dfc897037d43c62cd8ee6a1df22cc16850ed87ee340a875c247049a0f0a122c245052d43a63198c94a1cf18c434d50e5855e3d9a871c72d0c6631ac33590e186b6061c16d50df82e606ba86ec2b71b29436e107820d02e606ca86cc3dd0889435e08583bea1ab14443048c40a1a703d461450d19022433e09b8568a19b142468150cb86ee43262f387eea18f17941f8853aa18b0c843f24b6b87562daa861c3f51a05430632e83faa17f05ec1ac50bd8a561f2285dc06d05a142e604c86130ad13b862718ee096e32f4c5948b70955b14b455650b783460b8285ac39d0ede203a859cba11fc542c61b187eca15f0dd41de50ad8942173a533c6db14cd42ae1ec87c8a1532cac40750a785be01346b550a587c21112851c3e10895428612383bc83f30bfc0fc82f8a13f1f3455e866ca13b054c1df485f90be1f3284dc0f506ad4266396866aa12f17843f550958b661c04406509380f61692684cd090fd542462ee87ea9a2b142468a508f86b60b42846c59d0b2e024a845c3db0831422607a85d4a10f32fc407508597a63102841c3db082942065c38902a0ff0f6c821507d8a2238ec8004f11854a3c4283dc2b10f9141e639587b2a0ef021c2ad4f7f88fe3dfc2404c2d8d9e064c61689549b3b0e046ce497b94d625ea83ac2fb1fe20be2839c00b011941c611787269f330b7c16d81211f3141be15882db20db0df41bf8026a0d70acc32582df05b61a1c344812109963e661308026971b1af45c6451395ee2f4c77985670ada1db43dd85130a2a3e62779caf717a63bca833c51d20cd41a6325868aa0cf16342ab4519899a049401345178a2e1462832c8f50b663d1440884dd026600ec082827910ae218453988851076085406f82a91211418e1c188009c6b16ec2d98133020e38d2830c8030ffe0e145c2505f95020e24401505d925222d47b9866c98eb1cdc63a505b901e2ddc096826d14e5415e35a90570d65416636f877507a21ad482bc43320ab07440075053803e251c39d50518cbe3dca7c8c51f1f2230a2827c0591bd941363e382f705f6052c0584f8789023e1c23e408f80a6023a825c121011541262388c1aa08f0b7c0298d6a9e530f1c7945045824a04641aa504389961052820c609101940fe2cc808aa07b12f42514fad84a63eb281dc11701ed40e631c88aea06f0944118503585ba0b8419281aea067193435d48138c260e7c4094a8387ee0fbc541502d962210a4247886283c718c4817902d1d8e078a816caf1122a40b20f1ce8d14e6078c12388389d8f06ec763869aa06302642b4812f017140be0c8902d83162a12815c18d054a0b325f6cbed0a7d2cde0368b36a05302bc17c4f359e6a2be2813c64d0f163e9a812c78710413aae0088eab09a61142811c73920430dd43f6501f828a02c2786c6e117352cde36783f5166e3c321b7c36f032a0b4280ec56b036e406e04a82fea03302643058eb692230d741518910a02f178c3f750158c1e2042809c0af05fd01a61bd806905a140463088bb89fb307541458fd8a01f177468150078a22401a786c1931e1a1ef4579500d8ec6203a805c291077940263c283a7104d2f8e04a8be2a00f18242b444d589aa13ea802c7371679400e1cf8852a00318244084fff900a1e944014ffd8bb230ea7fdc82d0fc13d763728f5c9ff3173c7fbc4f70e413fd63c6861d104d04b6096812f10213fce413879d10453fc614481d49fdf0a9c4844fed829a075417f4feb85ee0bfc053832a84d309d41344fe982d6058c164426984d20ef2269c4d309f53e761fa8f9d188d3f9e1c082e09fcb17743f74fe38a16177429e4e7986de39e27f0c24307793bfe2c78efe9fbf1b8435a4fdd845a0d627edc4df0d313f6614187229faf08b41d683589df717743048efa9fab0dcc1de4fd384660d5a759c3711d652de63e88b79077d108e30884230acd3f4637287e49f9f20445bb86149f9b3cd416548ff80da23fc6254f0d83261b3c7864f2f9e5e1fb27e5c50d14e53f263b4885c9f8f1cdc6c38fc5896a1faa7e1c03b01bd3f0614182329f7f32ac2b54fbd8a3e157a7ddcd8516793ee626e8fb78792122a59ac50b16693ed62c4858b08892cd60368b349f6722b44b24fb19f5e0efc085810919313ebe088810d19313eb61a182309f570da46e84fa9832a0dbc1644fa7845a1c8a32ecb4f0cba1faa7d2c7751199197659889090cba14ea649c6cd0326324c3e74fa3829e05241aa488f999a223c0cb4fa18c6a18dc4194f0d87ea2bcc16687bb1e193e7e19487e29f3b)))) (q (q (ReplayFast.packedGroup 6 0xecc957c0a505f93f7e3be8fdea55b10fc0075279815e49e26a8cd5125354aae809919f24f24774954d29f001d404e1d99012a54f1104952c3a725470ea401a4a678c8a299a950c65125321aea94fc43f0d753c6e78d82fea53b09fc3da4ad789ee053c56b4e6d82aa39b294dc0ad0a52162294cc77f252f1e0401a425b8f6e1ebc12d829e9123224442a52958c4602bc1d9802f1b121ac493b85890a52003a949c4a1236d45b68b68350a5230abc18b8d8aa51f0abc18b9264a51b074c945cecd0b11134e3c2926688ab11442698454a5130abc18b9146a50f27f45028c6b14012e0e6b5808d004206ba05dc31500221f545c180ba96070c540088b02a50b1ad4941c1d318094a0637386b8a4ff0a7c6bc527d83460b7a93dc1d307620bda93cc7910f2600d293bcd530a4e162293ac3ab104d49ce3bd927185361eca937c2b50566003a936c7250e42060c1184fc98ed63f227dfc5091f7e1f32935cd5f1042499e3c180348ffb1ff4933526981060b72933c2dd01062e12932c1cb05f5498e2ee85b8a4c31eb43d28262a4bb49742e8525f8a3e30a492ec5cf01da496e24c80269e2b0dcc465897d13163f541df8a7b1876091c82d810b1e2949663e1872924af247c76c52558a56494e296800ea4a30c8418f8014a49f16345994dbd870636f2926c6fb0b2e492e18f87e49f330c5c1578f98a4930c4c4d35247a09a49160e1800ea487309c91b923ca483165c37a8d2ea47f0d6c1ae8b9913d548f640087ff0bee3e0a91dc19d0d11342e3b18d0b18f148e640187ff246f1d5c7c14b5f92aa18c45af52358d6a28dc35b5233a14220e482d4f0792ce2d3c1b482a31e0e30ea918c14d029e3622115c22b006948be3e3819f070e0b82913c7931041385e91383870712385a913c7c705c2489c2a58b59100948b61ab814701f148ae1d38034a4531814279880d0d761d8c51052278f8e022417052258db23012911c80524430e1490fc383004d487640187ff070a2d6290dc48510a5385e3e1802716b2385a90cc82b242e309c1c18d74a42f20ac83052158756447441382ff063a37b2909c51d1439339e3198c6b0e5a339a908c7c30f22209c27986baa41f109c4a4520d901e2ddc3b850a1849a42827f0c2491fc1482e07c8027028e0e0c1118350a4130d348d852078ef248163bd8034a403480432992038caa003a900c7210e4e0a1c3bc8034a3ff01ec87f51fda3f626f43638a44a3f71afc36689bea3f314247d987d0a3ef1afc0ca8af1049a0b228fac6df0efe47ce21b86b8a3e328d48008a60a3df1df460086b3086e2e428f6c6310d7e19a265bc31d196d47ae3a08724a3d317c42f68026a3cf1f1c290852305be47960cd800ea3c7021c08e811f1f1e1f1c2ad51cd8632021c8e650998c6642628f0c359022e03e28efc3051eb54776328864f001d476e324864b001d476612f82e0a3af187c01a4e79906e20e41528e78986f1cb461b51d58f86132c266855ea3a706a47bc868923a3132c7cc51cf963a40028e6cf8f05be472e12e91c9824a0e428e3c26104be0b8a8e2c6e308f611dc2ce8014a3872a04391513b85f61adc89d86b4a38313c48dfc5250bae2c8c2e791bd823245328ddc3ad06a20a1c4134dc3829e370a8dcc5ed0ba946de3938721050e08c28d9c72123661c928dac7771c1e1c9441091b38caa46c61428230a35f17cc2fa91ad9f062b3a82fd05f0ffd46ae09182dca353103c77786850d1234e426691a784be009a790c7c50f86053479051a589da0f7425151a3801a127411951a18dca1ad2585c6e71615467e05682fea33b067470a519b805e00cc8ccc443232f002c05851958f26209a8a6c1452299464e0c38262a32318c46235189829e46228c7c6d50d69463636583f5089d462e36c86b4a313051c2e8518781da0d5a8c2c4350b01460e3b189d8a2731be489c51818766351a7e1c5b90b6604d47e1517f80fe017a8becb2521cd45ee1088262a2f30a643da5177836e439a055c0ab001d45d60a5805e9b9b0ca46e6517389ca39da04fc09f001d45c60ef89c8a2df093c14f4047808e037a8b6c2110e1545ae55d8bdf216145a60e2820aa2cf074c35a51659212262440a4cd999b234b28b1c25d06a105b60b6821aa2c3109c3b18d34a2bf2f7c714515d9652233c408880d0b6609e426e8770a2b718cc6fd51598942110a8abc3f5084e1b0469a5155897e12928a9c9e9032626c28a8c5d70b9e046407b514f8042180a8a6c05501ed452e50685dd145545261c785d70b9e04642648602a28f071c17b514582b6057408d801301a1450e0908392a2830c7c1ac817b03a944fe1d8878f104144f623e847f0986106289dc14b15c944e6009820ca26f0a2c01a50d9815e160a61bc6c1186d3d061868f4080930b040244dfd8dfe37f23a5c7310e95261e15d89868bff045401345fb8bf6008c2ff4c378c6230da0ecc73f03b101264048048966b0a8c59a4c938616324a488c303122139e61818e789e971d4c7a549158d862452706c4f71c19320631c8c809c3f1f0c70f4ce58a423392782c6c31e09416632690589c27194470950718caa41c2819c78720653db61e48f6c9edf0adc7b7416f848205ba731c6491cc53b661418ed8a0ff13b486c46798cf241fa7d6c1811f5940de0ba9036a26b11f42738480980b301401a501f80aa) (q (ReplayFast.packedGroup 6 0x27744aa89c492e7105c20d800b12e54d2623684c3083548ae011802507212dce22d83d5082d2b0e9a48ac316e64d54915535386e637429a4cac316e64d5401a828517224d4c325868126914d5e2b98442a6ab053c0a38c28a6a74d4c32a934aa6a700bc5b9851f001a002496b80f72686008c9a6d32d08292dce561800d16e64d34325868126a600d4079814f0ba634dc24c931ca6a70af41449351845206129a7c3af00694d365b98ac3071e4d340a7922aa68b20141a085d4a5e3298452692f126894d362e980f324554d1663b89c696e72b0c5b986eb26894d2e14682850e454d2615c8184a68b2b0c5b9846d001a10641c7933d0046002407b85d3268a1754292862c975f2ebc52f5347924a2aac594896d10221f3c52f5345801203dc2e9803504fe0a3440d87b496e7003420b84130c961a0401184bd16e64cf60a781470ba52dce0048035172203dc14285d50f8e0612561cac316e64cf423880310a3e00247c8855b2687045407b533d96e64cf428f8c6ca683077c4f8533f9652403299ec03115862dcc0068009082a008c07b8f9098fb28a452a8c7d140d4cb6238855a97830a8c5e04b73801a2dcc996849126392fb65f687cca6770344069811b01214ce631c869aa66f284c31c8a10a66b14942c053339426342c508533193ca14244f1532d80622b0c019932d07694cbe3e68a56a65b2dcc5618031001a002464180f700464c76375841296e72b0c0068b72990718742e94b73871e00cc018931707692b0e15e8b730a3e2b0c5b9851f057a00341f4931d0dea105401284bd09864c5c652851f0b9e185c27b860520e23e441a08805057a449c0bf8c82a10324a465e932b2651320e36e93010dee1bd401983950d7a0a7c3da87d905f60b6c04a90811022262c4948cbd26524cac5028a2714b2320c529532ba6024c82994ca47143e29144fe9327884e3202990c66d1bfa27640c989c0a103281c5308a2914aa109c6ff90810ad94c765b98f91068220141ca83e90d7a0eac990860509de41c497f931d0dc24bf45d7531d96e63e441a0932109de41c41d584e909ee4c72992ca571492456c52e531d900a00cc00683e90d7a4c2c01284150dbe4c72990cb731f220d041d580ed0a3e003435e85cf0922127c27884e5082a1b7c37c9320a6474bbc4075321804e0fa498ec805072a20c43da825725fe2ebc98e931f975e38c4981896712ca2dec5c38b29263e29648068a52a63f203c9778dfd1e2a276298ed06f06024c643ea4baf94ae29245288a5d201a2ebc6fe531992ca4c4e5948a3d261b403451d52ff94be29843e692f1957a37fa977ca470ec629125b9c00d16e61bd4374841696e70af400683950d7a4bbc32586eb0d021bb436a8413004a12f42619071261a4bc430284f725fe2ed4402833f030a06dc5218b7326224c0c6858a56a60738c43ea52ff80664c2a978d2ef261a00343758413097a41c436a86810c960af41ca86bd25fe174c978834d0ec24c0c0c253118f9a2942987ca5f14c2277c718837316f14c0e0db8a43263224d49818a3aa61b1bac30e878325fe4bc2977c033001a0fa435e8419071e105c01284c320e21b7c37c930f0f864c5c97784f7261a06d45da930aa61b13dc019930d0c0a4c0415e8395067e06140db930b176a4bcc5b987cd14ae342c52852f3a622277a977c00d071e4c5c35e83e90832008c01284c3082e1b7c37c930f0f8641c4980839525e6174c977834d06821d8498e81872626203c4c5892916f619b43e68a48a63b4c0415e8009072a4c1c0c281b71c064c6498dc9350d3628ea98cc98d101d380e7018a60a62f18743c192eea61f17542e783410c3a13dc9875315a13e292a989ca5f213e2932988ca5f138e29340c9909ea61f00cc986c80526170a7c984c8310f69380e52f89c7149a380c64989dea60f0b6c170831901194c1619282daa60731e434f8a01084e288a980cd3f148e18e452252ff8c96437297ecbf710214bee32887c8a5f3070c0c252f78c66427a97ac651224d4bce979849124454bce2e9834110094bc6340864b057a003420984bd0986174c27c834d088e1aa40c252ef8b9e147c20c84170986116c27c52ed870a009a975c46b25d3130c2094eefa4263bba973c0270932383a972c2b10e461d0c6df9187a0da461a971c14b028a0d62970ca530bba28ba8fdc19306060792497c6bf125e439a8bec1b703a2070c52a89c723f645f463b50ad8a5642b25c5c30d17154b7e3e186450b0a160c96ec4f321494b6e0dd92d98ece1a6a7f3c2b11fcd4b5e28f8f911a6e1752321c55f00c2190a96ac7b50f5e09ec12786ed053d45a60cd9168a5a71bb48e952d18f0e209a967c7c505bd4b36909858f20ed23162c78eff010e156c2648d751f06069417143a5918a0e9277fc0871dfd21c632286db0d69036606c8870a50310e494052cb822e03ea964c82b248548963229224a58f028419552c58c8a1b648d452ab82920adc1ac8dc304a608ca954c6230c424b0c0e992ab0f8a0ae495452ab83a60bfc955857f1c254b0e15d803503a6467a960c0f300694afe1ac828305fd2ace3c28ab2a30b162c8c252bd915609aa95dc1c705fd022e2ae8d3901154ae62af80c30aad4ade373843314f9354694d86231aa14ad615c81c3202549de01a843b24ed4ace1d980a905fd47ce3c891f2a563) (ReplayFast.packedGroup 6 0x11b4706855508024ee42f7851f0dea4c8c77193cb8296051c00782bb00bd230e4618334a793017c00753b986964d6c6fd846d0992219c3bb8dd323014e0e45089e89bf713246fd841aa6b74ee49ad814f27064f1e31693af80660ed29c1c34b0992219c9d7851f0a9e4e0c2c286f521060bc45e35383a6b618149dc834b275e17bc1ca83e927054c8e99183b4a53b0a3494e535ba6b61bd49e34ac383be27b44f489f10e5a2b0a9add3af278e11b49dc834b0d7a0fa42f791e90aaa1b7c37c92ff072a20c49ad82af18494f1e1a584c9275e37ee28f8991278e1052612cc250f6a095c12c829d05c243a2612c761101e262c4948b7b0f9a292452b8a5d184a37ea874c1df13da27a44f889ef22a61cb487453c780164eda9e2c587229a175a9dcd3b9103b18749a6881ca7871bd420a481d8c3a207440d814f253a00d29dcd3af0a3e0d2c9dc800b277f0f5c9db53b9a75e147c1a591e90bde13241f4841507624ee437a93bea783332c07b53bf8bb24ecc35e86df0f06195c40f818302f21eb4131835b277a29244f78a5714ba1cb44bf8aab1bf94ef63e68967169e4eee3f78a40a7734ed401a53b792e6175a9dac031028e34dc2eb53b3929e1f229d7c34b09920e3c5b98c132116106c005852b08e225cc2eb897b029e14ac1da814f00664ebc31653b185e21f229d7cd9505e216129d4c5091a614e8e8668a48a72b24b4555884b12da4d563e68a15194e2892991c27f051a4c22706c38f1826002c4b9852b0bad2b0e98087eb12fa25dc4948b291bfe19a4991497b8c3a46024b9c119028e03da1a5cac312e625ec9d1867526963834204935506964e5c007434b8a3e30a41a58bc49c1b25cc9d18675269625ec5618e0d029e4e5c9ca8403001d4e56706814f12f625cc9d1867526964e2c9d44e0d92e64e8c4bd93951c194eb683682e0a7474e8c9aa897b275a4ebc9cb897315864ec4200800ea763264456b93a4a75f0e9c4bd53ad92f625cc56193aba15a2ab400753a392f625cc561838f267a422470693a327534e9427b8034a74b1c8439287c3069a17529d1c28d14d6003a706c5cf0ba61f0c1a6872692f725ec9d1935512e619d49a583b527464d544b9897b0cea4d2c56193a51c1a206c40e8723269a08c412787b4a74f04c442953a5a69630a458480f7004246c4391877707694e8e4b9897b0cea4d2c56193a3029e383401a53a392e625ec33a8ac3215a1bac9b54b098a5a2c2401a53a1828e003c29685d0a6d74e2c9b58412a72b1bac9c5497b92f62b0c4b9939526aa0ed45618973272a4d544bd851f273f29fc01a539d8a3e173c2e8899126c24cb24bdcac312e64e549aa851f00660a349b28a6b12f6003c238845b0ab64d840268c29160a0ec43165395871e4cf49b2803524aa173c70684f7211600948d9536b804a46da9b2c28d1c4a46ca4b9c97326ca19d49ca851f26d64b5a9cdccbf20194e565618973272a4d929cccaad270a173a9cac6eb27294e5e01a84ef21114e5633a82b7217a4e2c9b85393856e42f2844c52d21114dbe556938526dd2e2e15a8cd091d3297c50389c713be295451489ad084e23a45c54f23940227045278a231e46269a9c8d00d13d60a8c1b48f3d221d4e2e25e83d708254d1e2c1934726694d969c589730cea2b0c9b283b50066495469b9391100a175408b8e5101ed4e464b986e926ca4e2c1da827f051a00cc9a693089e47109c791538f855e429c17d537794be295c5018a2514a240342138cbf19014d969b2938b26ed4e3633a8ceca71700c469b933c9e270a8c7894e3b8c7238ec8065389943227cc52d8a2914aa277c52f82a3060e18e48fc538783be27ca9b2c9730cea2b0c92a87c90ba2173c02d9384a24318149b2497392e6448456192d701ea0d2c28f87c907b6003a9b2c3e926c94e161eb800ea24325cc9aa851f072a1af4890880525ae1ffc9b08117020603dc8a684710fae016c4c885cf0c0a206c1da828905f60c04521881113162dec3ea8a3ea2a7454c4e453838d7a4d928c1d18313ad4e065248a5714ba280c8b0ca2514a21cb48b04d35884e34d240ac763102a3c06780898aa68f02b421d800ea24325cc9aa9347076a0a3413f912100664d3431687b5106235149b092d6a24325cc28f803322414dfe1ea8442a6fb0154058497f92fe42c29bdca590ec6294a9bcd34d0f6a1f5c418534792e64b5c0a3934726ef18746a3537386460b729a6c46d098614129a3c97325ae051c9b0851f0b9e12f41eb934ca68b1eb437c81b1071a098a4b9c973071e4d1c56193730a564d129bac1b104c54bce5268a5b0c664bca9b9c38f26e3494c2ea936781ea003a9a3cac312e64d1c9b3838f0dea105c29583db0baa4dae1a587c8a6cf4dac1ca83e90d7a4d9c1c78aad26df173c9b6c52b001d4dae1c7933d26d54d1e1d38972a64b4d1c6ff881113162dec3e7932492e72b0c4b9838f267a0ed41c7936b806a4da630e92550b9d4d9e3029365a5fe20444c58b7b26c71f3451f535fa07620124b9c02f071e2b0c92a85d526be173c9b1897308e200cc5b9862d0b0a453408b8804a6c7206c3ff535f871e2b0c92a85d526be173a9b0c04f26854d7e017897304fe0a349a487b50dea206c418535d8b0a18b26ffcdff14c14d6e5d793011c62380c3e7896712ca2e1c4598b29101e4bbc995935993e2))) (q (ReplayFast.packedGroup 6 0xbfc17b92c7001d45f661288e928461b7c238834b0d7a506c205855b129e509ca1587610e3a1c64a188605286a02048be800ea86b077c4f789f3286738c462e517d811245f40135431929e102c35e85d10bfe013c007917d285f077c4f3517d833e06140db917d13de29245288a5f21ce32fc55d517d836e1f344b68965126a2ca48be89e921ce27aa8becabb22fa2932a15c3e90d7a50aca16c1df13de27a44d8915313d638c43e78abd1c8950ae044808128534ccc01352038b0a1f240569202a84f173ca1285d4a847264437e87751971506e20c838f004600942e785d5029234648a692070e4a3b6417f4c2591d230942648867082a11b46e9834b182647a4a0cc7771fe6187c2df8e2500694d162e885ff009e4cce75c800e98574d841704c25929e0d2c4748ff30c3e1ddc4108c2b08e21be453f87c90caa4ccc612840b0ab6009c9b085d5281e1c7c9a2540f8102003a612c38f006a1c942ea828318494cce01184190ab60214044807f0656310a615c34b11d21ddc4c884150e421c942ea8023004a1f1476c8c25a29a0bfa474c34b07d21af44748c250a0e1f1c28f85250a5a304c20c841726920e3c01186df0df230ac4028d73281e174c5219333036e504e3e382ff05ee0c64827540fa29a0bfc0db8a43266728fc3e6896d126a28f463c8a3a98570094011941918564bfa621c2f7001e073401a4c2b8c0a4c0400790e9281e0be417b81b718564ccc03094131492295c52e872d188550662e980f7281300c401787952615309661293fb2812506436f88e90df21af49fd941b284628faa12c14926c1508e30287cd12ca2ca4a10c811101a507e98a941d8ec628eaa0dc9f303be20147c18389097a17546658e00a83330949fd94090696264420a85d500462014700914d1ae6013c02d9417a82e1bf418b93d503e20bf2a0bc7c90d4a0bfa978d2f114bd50360e982fe984b3094474834b0d7a5034238845b08da1b7c37c860507d2505ca0c940f2836253c87491cd20ed503ea078baea837506c4a790e912be003c6f682fd02e60b7c2aa80891c024b5aa0dc6170c36261c01a8ee5001d503e1809325a64a1f3c4b38965170e2ca4a07541987d24bfaa0bcc1308320e3c2ea8023004a45340a48585282b18b401984f72615503630283e90d7a264420a841725fe008c8dc8e01229a052402d94150dc2503430b92bb0069505637e86bd05fe1a9460c90e8a8271f345f689670a122e1c50f8a271bfa288aa08cbaf0f9a259c4b28b8716522044a07c80d262a500c3b18dfd14a550369c087cd12ce25945c38b29101a4bbc9bd940b9bfa28f26ffca4d14b629846ff8a6f1a5950262e7939d071d501e4f78a4914ae280c4e18a5d13b618cc3968c2ca80b27a44f691530c6619b2a01c39b13d13096a0086df229211b4474883107d21af497f894f175e4e742ec8c24a803264420a84c90b9d30962aa91e90f9a30944b38b4f103a4ffe1cd89f0a7eb1d8c55d4baf93de0e6c5d75315873627b2474c34b07d21af4474851f0a4a3fcc609841715161b7c37c8aa324aa4c043e38ee5039a0bfc9fa904f149629744e2831926294ff60c989dca7f717bc609539d8b9e4e740188d36a7f324a45bd8dfd265d23a61a588e91fe6187c30e93b327ef195c0c1803502fe1e1441087ad051d4c564ee819326294fd651e8a3927e71cb46fe897f955625b44bf87cd13dd23a636f877d1322105420b8821104e008c01291b90f5a187c30e80f71a32002401a8237051e1a943e4481da7061fbc6968d68869720749c988e9069613249e153f19da2493a9f5c2b127e14f0e37493c2a7cf0a1413f82629fa70e9c15b8fd2a747283c9d18a1e95430eb455053cd844e1c9a474c81d11d24e4e1ed9392a78f13e401a48e98696132447493b58dda1be420a531f829e4ed294ec7c920930afc15e800e9d7b3af450f4f238cea1f22474c34b27ce17bc264881d0aaa4a7434093ad0daa103c33a93c723d217c482483e90d7a20c498f90dd00320e541d4815b019a23a479182270e4e4c3624f80349e474ddc3e6896d12ca2fd4594930d1e454c7e01993cca53b0d2c26484150dbe11b49e393e723d217bc2aa881d07d21af4418929d27d64c7a9f8c2bd03614fbe3e2865527914c7e1ca83a9263e089c9f6c035240e127c392531fa63e4bfa9f5d1e9056241b49d68251033e4fa69b383569ba718743c68dd2a75b0ac49d653e786964f969dc8c12a7c7052c01a53e195320e0c72f53c787562072824c54f2091230e1b188c318754efe61d89daa76f147c9d94b5396a61f324bdc52b12f54c8e3e48df5056a003a4bdc00b09424eda40ec97b0dd220749df814f278e25ec9df814f06961a0430b8035269a0a1413f93231532098c3fd929ca647207499153cda69a4a72991d3bf0c2e4d340a79322903b20749dfc34b279a002c29593bea7b3284c9ec8a18a7bf285c51390cd14b94d5647d8b7b26a94f7650a89ef14ae289452889db0a12329c31c82a31e753d061518f40a7b725f44bb8b7b16521f344078a5ea7b3403450853d78246049417053d5862e2fca9e9c2e106b64ef29e6d3cd12f64f4628f93cf8cea4eca1b2c9fb06ca28ea9e6c97b06964ee63758c1aa6b7077c998c9e32662340a706c8f9194d37ee18c8bf292f74d6c1a58dfb0b7e4d940a7897b076937ee9ad834b1bf6) (q (ReplayFast.packedGroup 6 0x38649fb84bd0b9e102c00b86fd1cd2130c158819b27ca4c5c30b84f7290207dc16d8203261107de37e82d5261207dc17e53f7856241b49fb80269c330ac433a86810822386483693f786a2088c00753e58562066c01a822903820a6c1a882d504092b469f28ad0a5e325b449a8c80964b29745308a53144e296450287cd0c722c92568d491082e1bd4a4884170dbe52440818bb52692105c1a5947b21120ac41f486bd0df2003c8388ad127ee14942e78e690c0a185c01a822906a20d6c9789409147a5054a21cdfd14de31aaa0aca5d138a294c3b19494a81329244de92ef29294fde8448419001e0094011949b20e22ed4a0493f70f8650542e753f7976a41c4a04883107d228e484482b128864fdc9835443806a4d4470a93f984fa1ed29fbc35b20e200cc985876109ee174c1a38185036e4fdc52e89c514a60c4449753f7a7f228f2568d4910696040ca3d9089001e41c4158931728862b449fb907aa93b28e484f8a3ea7f34fe44be8c6aa9370ac40d790df02ea0d4416982f6a9231ba4a4853b796c20c6c9db8c42a9231a047549490a6a34d4401a54918d0219d4081834b28f642245da82b10d7a1bac3768413004a12ac26194932936527429285cf0c2e52443ca8e15001d524641892d526161ed4a48800ea93b0ac4160832d0b52290c9888605147e28ec2e787cd0a0e49544b3896d12ca058449e8935165228f463c8c81201a1d8c31c81b709be04ec1ce88ad030a29cc10888ed055a1c3c001848aa9374224a4cd071001d525e01a8229039a0612a4ac31118b9524ea21867502060d2c56887c8a92309f40c24ad1a4aa3fcc30e85c915a200d2a47c77725cd51ee15884bd071e41b4340835116ea4eb407a85ff04464e12081c1030dba51eaa40d3b7016151ee081947b0a3e4ee4a4086f5278626440118025099252342c685cf0baa39a4700862d0012332c0198779291d37de0198df6a91f08c4392548d8a3e509c2ad548b83a60bdaa44cc2520e9521e28f942725ae34dca42c03126c15206081834b2901520e52289bf12aa275a7a6c1931e9a2552a40c82d1fe651fe410861f0c3a2cfaa3ec2af06362fcc3e4817912b951ee08193b928ef1bd420b53b98dd2040a9b5c2e105b60c9c0464d198f8e17547348d188207040c9b594770bde4ee2a3bd36b02061a0435e86eb18361554a3b8a3ea2bf457c45054778bb251daa3cc581083a3202a3bc7cd12ce2d3c520947319be31baa3ac8a117be2aea580c9fb143a28ec51e89bb1602274aa39c7ef06c630ec4e4547186c60dcc4e453cf814a00d29c6ce8d0d394dae9e781030dda50bc081936b0a4a4e32a37d3f513cd51ae1578e7d222d4dae9e781030daa1bac9b586bd28d651b6a2b8a5ea8d7290c3e68965165251a651e941da83a5142580c6390616109c58040c185ee030417f4b258ec62c945e4546787362782988d46326221f3452b94659406285451287630c723452a31c96528c32ca4744ce891019517e2798444a8bb0c04171545b93da31e44f5545980aa003aa2bc9ef07364ddaa2aca5f14b629543e6863912da24d463e5453873627aa9dbc14d028a174a76aced514314dae0818675276e4daaa28cabb13cd4dae08186eb0cea0d2c9c5936b0e421c9c0bd877904560604a0dd41b28a20bfa7fcc49f1ff151460a685d29fef127c7fb544f8736279aa26c30713bd44461579110a79f2a2c9e7544b8ba2175430e8d36a89304cc070544794762f244fd5445941a28744e98b6313414f3ea2193ce84370cec19b82710435510e30f943f86963fca9e8c03501d64df401353cf82064f44081834b279e149429687c70a0e3fcc34086bd0dd61bb420980230c3a1814007922b006a4c1c0e682ff012a50faa20ca53144e3604502543f947e4c0c4b28bd30ad22872a1ec0eb001d4f3e9e78102912322440cb543b97da043c6814fb39f661f32a1cc0351c26003a79fcf3f0f9d50de3e481f90caa3092a1ac721050e1c9aa0bc78f1c494fee0e3828ea7df06949ea539d833206129bec78f04421c8a9bcc0f1001d4d7601a81c705ee0bfc18e937ca68b209c47485cea64b069416d4bafa64a2eba991c2dd04020b828bec2b325f53fb69ce92d7284a156a474c4f11a6d1c6612982e082070d2c474871927f6116c08193b50df2008c25e94010baa509c73488051c02015468c94171ae5116e3e1851f1c8e0e3c6f9410391d2508c36f845b08e20d2c38c93fb1516391c402879d2646102c0818f83284e4d14090838b093e3ae412991c30f8a45f4316802f1fd94c8e9fd8419071e008c01285cf0baa39a49368e0100aa00cc9ae471991d20fa435e87190f861f1c28f852d0832105c1c780250dbe1be43908727236e1ddc0ba942d004648ac983530d86d20cea8bec585184b01340074c138caa08ac3914719984a23a41f486bd22fa1324609855523d210549da846d0dbe4c349bc876127de1c64991942ca863003c054805ea7df4fbc00780f10bae18140a69435056a017a9f7c655044a1c9a9bcd30d106250a475c87b5001e093c39180a927dd4c3641892070f6a093c14c930d0e4945f661288e922fa4ed437c8023004a12f420b94010baa509c7348e010012481c39282310ab600cc14d9378a85739a424c802f285230a40a6805f26664c2aa14c0e701e250a2a0dc14501e20bfc0bd800ea58f) (ReplayFast.packedGroup 6 0x28e29f9d03b18554d7ea01915b27fd4bfe19582f8822701141eb852b00162b3408985d51cd24d7a890ca5728ca29424bfc3e925fe4484a0193ff262a18cc396897f0cd14e4ea10898b16f64c0c3e78b73860251aa179c2f312ca1f34a3642f396522f4ca108a071452295476a8c4082272dcc30e80450a560f5c73480350c3200341ed846d159a002c2ea8e01004208dc08983d506960fa435e82f327261b7c51c8a4127d74fcc51e53938f0a4e4c9f2c29b27f54e4e78e86fc85e71e141ed83e90d7a100c20486ed0b3e006479188210f5a0a3c1798ced05ca034c51f87cd12ce2cc4a224b73808a2b3429583d71cd20f6c23685d5001638049c9802107aa4f94370883116e600cc3c0934d27f21aea9f2c60507d21af4a08939993e629841b19494a7271a0400583d70a561754734903b284e181435e86d50dda4dc65218a3f2842262c5bd8c6f26054bce4e681931369487e4028405243d3e067c08a00a25309f41314ff9a0da0d42427ca01109e3e065098a4f144636462848c4096e700d414f879e959b4e4c022479f89d213dc3da446d8a5639a47fc94350069116e0e6828e808b116c08181f706961e7c0228aad0b9e4e6456685c928020e3c238855b1a46520482540458f3e11b4022845b02060d2c1e590890baa0d146c887ff0fb21f245b9800e9c2b20b46af4d9188da040c0fb845b008a1e7c1e585d501da37649e14b7382fe0bda3cfc46d008a116c081834b0f3e0af41a881831a451e7e36e86e90cae348a236c04508b611b42e784bd278511b61a581032252011437481030dea26449b840458696040c022879f22524bcc7c0834b020601143cf91291c2a2dcc22d86fd08da3642894d0710b962b426c8cd9126e2346e3e285cb1a3536466c884bd071e48848948d910b960adc1ac8227045a1c740138121001e50ac9cb4f81808a040c1a58d9f1f014bce9da84bd26e148063e282fe9b3f0af46cf4f818f3e011422d810306963e02894cc7d001d3e067c085cb06a6441e15f800e9f03422473492009c2b011422d91070205380e090805e9b2317541a3872695a30af45684c7d8c3e0afc07a8fd7272d1e7e22d85cf097a4ed463e80450206116c92e82270ba203cc2e7849f069636441a88bbf27d61e7a6c8caad159a097400786551c3a385401a4c7d8206011422d925d044e19d4391868118fa1e7e3cf826298fb0114081845b159a2f125b7c29f0f6901165b9947727ca05849fe930108b6040c0fb834b07d21af49fb8605079617547348e030fce36440eb86f9276a105c25588051f020d6c1a3879d0f5a31f401a84d10c2e01145b78a5714a24ddc1ce839f107a342a5b7d3010f9a259c4b68965170e24d45948b6f2652427c334824b101a09e451d87630e7a0e7c894404594be51340224c7d83820a3a022c7cf12e221344b28bd312da24d45038a550c0a28a463e8d8102e2310413480451131364670193f716e651dc9fe81f70d7a201430283e906b64bcc8b089db14ae270c5248d9114a145869818967170e4c04a199409230619b40c989bf0ec62702701c45b02064fdc1e58e6916e651dc9f282bd27fa0d2c1f486bd1c061be4a4f8351045200d430b92ff164a502c52b8a0322c22922a05c7cd12ce25b45c3893528164ca2a4fce03276a00940fb810308b64fdc1e585d5293b03b41c9549ba65252663968a3ca92b293452d944314c1380ea3b93fd03ee4fdc3028b7326021af47019493a8c64d8a9fbd47702064f9415e93fd08b60d2ca0085cf27ee11b4474822306a20e0c12c9308a9234c5c336548182fe0302a3dc1c3273951de081845b27ca07dc1a594771516512c07682bd15461e14114835107260a64147817f0f9151de22d834b2689506e52b8a5d288629229fec45b020619d489393e4a6234c4452153f78b9e174425e80ed004d4f9622d810327320f2c9b853b781e60d629a4c6df0dc2508a914c64d1a452dce22d8b7302061b7c4c8908925ea003a70cc4f309ee1aea6d1c2bd0ca24d440e7803496e7040c22d85c98cea348a22dc51f08b651dc374845b8a5a147c3e3810303ee0d2c35e8e190832105c9a4838f16e6009491487ff1516116c37c879d036a003c2e480f306b205eca0d45c98b9228fa6c8c19306061d8c82e8d908b9314943e689650f8e141c3e193b709f217241ac817b2036368a9dbc7c70f86525a0f8c1f1051d48a628f8e19071e14b408194991c3248a428f81f7082e1be428383e90d7a4c0451c949d262e4cac49288ad147a274c1619442a62f4ff44e252298a3e386436f84169c331b54296800f0a4a147c0fb86eb2716040c35e90710dda38645218a3b147e479651e8763160138663e394929b4718145948bd30ad2288c9148a2895a308bc1ac41f782060d2c1588ad103ee13242aa91e920da368c9d641f795a2147c08182b103ee38648f284710aa61f7420a82df0f9200940bc86f7035d4796568851f0ab6020408181f71c320ac41a586f5132250048f28617276d47960fb810315a2147c70c90770696156c37a8991010252045b04e1985623c8a0fbc10315a207dc23885531c32264484491e5001e147c15892faa227066c88951e58dfa47949ea86fc9c331a04101c411275907de0818ad10a3e156c04081f723ba348a0fbcad10a3e156c040800f02062b4428f834b176a41dc2ad80890102))))) (q (q (q (ReplayFast.packedGroup 6 0x28848068a228ceb0ac417f4419a0fe0e3e5de800e869709741aa42f394a2320452b404582061b7402241d98a5600d407985d6808b040c022834b0bde13240ec82f28697040c0ec934907d21af48ad42f38dbe106a0ecc6d502070764081867500890766179834b1fe6040c0ec838f008a132420c852b05e625fc2eb800b0bea217c07b802f10ce106c23893c51532422c2ec8b731512094c9aa4b7388361be420c800d07d21af49808239272a2dcc57a8f8324c2061c33693a296e74d6c9ee497f8206076402284c9083214ac179914890bf0114264810303b21064295908b1a451a061b989da8ceb13245b941f792fe07520ecc0450992040c5b982f306963fcc081804510be07dc9dc84031d421a0454c852b0cea0764544908184a6200233ac6ed0cea17641f486bd19da4d6ca2b93889d4301140fb93b907ae217c2fa852b05e6175c8a68ea095871f343b190a890bf0bcca1f81f727720f5c29582f30bae0114081840307aa17641f486bd210229ac3b08ac327be217c52f947513dd42062eb85d907d22b0c9ef946d10bf217c9984ac3823245342c441f78d02040c179804509921bac9c584130a560f542eb811901e6009c56183831cbe1eac3ce81f724c13c0661d89d89587040c375938b008a13242098103008a1324179852b0bae0464301410385e60d2c7f9810305e6011426486e90dea1bdc84189910bde17c428f85d906960fa435e85d72102348c8a6939916c22b0ca0f8f009ff34eb415882511ff1420608186e90dea264402284c90dee420c9e185ef23d2153c2ec8a6b279a37cc3b08b8f1e013fde3188bc89e034d049c3947317be51426ffc77714d5040e1a5810305e63fca2e4c427022718e434e4103808a153c17984c90226040c433933483ef087c9e34103822619d420490dd0205044e02285ef0b9247a42aa85d907d21af408984010dfa07dc6ff8b2527021f344b3896d169e24d4a4d87ea83ef0f6c1eb8a6b15124f343b0825127aa28fc3e6896712ca2d3c594947328a22982089c0450bde17248f4851f05e613241a583e90d7a040c0fb93b51e024c0408980f5001e0af4111835106b6506c9818a3912ce2e1c99594908227175c0898f7d057e4e12780d1e9044e3c043e2865526ce3df22e4c51f081217240814f01a3d21c9c2e3908096e71ba437a841a902b094c39342f385e601142df85bd0c0a13242ec834b07d21af437486f50dee1b744339083083615542f78b73102a186c9f894351a4651f49fb8dfe96e720b4a3f4815808a0bcc37484c90dea106c2f785550dee420c36e85bd0c0a0fa435e8b731a4651f440a4b73808a0bcc37484c90dea106c8f485550dee4f0c36e85bd0c0a1af45358a890ec2089ca3e8b729c0329045d7d15f13cd2dce9c381df28a227844f28f0113d525fe141912885e73fdc8bc834b008a17045d78a991c020bcc68c8acb12fe0f6c30284c907d21af4988841b0dbe1be45b98a5f27ee0abc6ca4b738c0a290c98083e922c25024a10898b12522dec33687cf030e2dca988ca3f0daa2ebc37686811fee0d2c02285c115320bcc68c8acb12fe181435e939322f2290a565c38315950bce8bc8045175e17d454c897f1fee38042e084c90bb20d2c1795179808a2ebc54c861d0c3e20ac9a680350f0a45e2179c00b0c0a0fa435e82f308361b7c98090812622285451293dd14924ea47c18187055e4c1a988c7cd12ca2ca4a108a29219a2862179c6050d7a100c36a908105e52ebe02284c912fe180c092812300423fdc700800d0b8218142ec834b07d21af49888619265e106c6ff86df0df206bc5ad942d28ba2eba997d3111fee18647008045099225fc301812502460f6c30286bd0d021bb436a90dd26e14c4602284c912fe180c0928ff71c0217042de85d906960fa435e931108361b7c37c93df14724e549f58b7526554c46302931107b60fa435e86d527be2e6467693dd19ea51ca988c3e90d7a290c9ef9311083628e49ca86df1bfa518c99753118d7a100c36a931092ff3fdc02285ef26d6380420483db07aa16f42ec83e90d7a25fc55187850f920abc9fd53fd92ce2d3c40e8a40a7f73c749fd89db14ba27bc1b4941aa7f71f349fcc967169e51cc520497f88121af44bf536b8696011498ec5c123d2420615b8f7c9fef38041ed80450b7e0fa435e8a6b1fee50d43b08d19006a420498e53559be6200298ec61f0c0a1764521880d26aa262a840ce01008a16fc1ed94351fee00d430f85ef151247a41288227080210242aa8a6b0ec218142ec86bd28464f548408a5d13ba29841838c5ca10351cc4be897716f62ca43e6880d14bd3806022834b02061324700931d083138062e091e90226441c7be4113857a088c1ac4045808a14ac1eb81130b9d346630b861b0069317ea238a1c959b2b346fc89d8959b37e46c389c08227044c62f804507ae0f6c2368acd02261bd437b86dd0dd21814295800d00160fa435e90810836008c012922b1a3238040d7944b14864dac9fbd42103be262c4949404a1030d2c022800b07ae044c1ed846d159a1b7437b86f50dd218141f486bd2102166c2c687d71bda51fc5b08814a103044c022852b07ae0f6c2368acd0dd23fb240ad399102a42044c59420902b29645028a53144e4ffc40a4113808a0f5c29581130b9d456e51f87cd1482259c5c38a3d22b6) (q (ReplayFast.packedGroup 6 0xfc05d89969ffb3ff4527537794a629744f88a59138a27741cd830b130b26148064ffd87364e4238bc3570e2e42242ea87c70a560d5c7c0c22f001d219e92e85d30f8e1c5c1ab484f84aa0d4233fc93d0e1119ce0fb867f0cfa19cc39f86ed0dd61d543a98bb101da1af4427860510ce41b45ba839521ba4ddc7fe8a4290cf181407682b721ba3e041a98dc31fa60e54a4b8867272747a47c84f818e560d6c28c81211f7a3e0452f8a61289a3742427c0ed0d7a213c158906d27ae2dd42e883950a4a4ddc3e6938992ca4c4c521484f81da4c1c35e884f072a43744335307a3d230a2427c0ed0d7a0adc86e83530a3230a44274db19fe61bac30c8605271219dc32586490f8a1f0c35e8db126564c1c9b3835904660a0c17f8095147e1f344b28bd3143a27ec6c08eb714214c1e0108f7d06fa03d49834db19fe6186430286bd0bb24c642e085bf06b641b41be8359237208cc14182ff012a4e4c52e8a15144a1fbc6d88eb6a7271f344b38b4f0fde51029c4c3ab1fe6187432487c523b603d47be83530726008c09292df894a42228a7d397155916f6022868b25be16f2768cd5f006916f6022868b0b7a1bb40fb891b1da206b48a781ad12360eac15e835901da19d28a7c2bd008a453c1ab87ab01da1f2401385cd099d3a867509368a693187455f531986a617047f945bd83ee011434585bd25bf068c15893488b7b1bb448d85bd035a47a415e8ddb25be0d5a2dec6ed123616f296fc5c50f91453e15e835706a203b41d68ac9004e0a7c3c184ff0f693b46376891b03ee16f612e8f6e83ef01140fb85bd0c8e1a2c9b58e070c8e1bb43ce891b0e45381e9f087fe8b7b290c2de86770c9619243e287c303ee1bac37686bd1c0e476c07a8ed1176a3f9c5b685ef184a01e41ca85a725be4dda768ca5714a2453c3028d0b036e4b1c1ca83a9074e3b449bb514f81ea2ab48a78a9926ee3f061ca8f7c9c0f16f433b87c503ee1af4703838105b60c043ea89650c96192400780f516da0e549894e078b7a19dc32586490f8a07dc37680450d7a4c6470393890ffe20143d583850706009c26785cb254a0d647e092c6a7132a642e083831efa370c9b8d3e70069381e0188033001e4e5c07a8e06a633192c32487c5001e03d45568e079532381c7be45bd948628fc376804503ee1a2c9b5891b0d7a16f40d0817315321ffc40287ab0f3a1eb41c28027099e12446698e07872a4c649814cd3857a0d6414792c08b7b1bb40fb80450d164dac48d81ad04ba201484d8cd3001e3e8c2de85c11c0e00d41d3834aa1370afc84d536b976a06ac54c4cd3808a07dc34586ed0d7a06b412e88051cbe1eac3ce800f260625b449a81ad04ba246c9b58cd326e2171c9c0c2b706ad4dc61d381d899a706b412e891b19a54dae24d84f9083a28ec6408a3ca6b72dec63d5355a3d2157a5b9c2b101ea2dcc556534d8a5617442e780ed092a009a9a4d2550f914cc62ec84830b9d4cbe07a8aad1efa0d4c2eb91e9024a4c4625f8602a2db0d6c8b6434b92360d2c0d641f783ee191c37680452622191c8f28fa7006a1a2c079891b15124cbc0d683a915a14cbe12e81a1220e0d5a988c68b03460ac492a8bc49f4f1dec7d35163a2c606b2987d07f0b11479624f87790e4107de0fb8a42a2f31cd481051218f9a25b44b2893516522f4c406881117721d8c5008a23138205c42138d81261e31027c0d1210f9a259c4b28b31169e2ca45e99179101a20447c08a5313fe28444eb8a2104f21da42848eb7218e04dc8f285e710a633861bc8ce0a3cb32643f7806f06f2214a8bccb2917a620343b18f8083ef1af40fb8605292545863e6896516522474406515b8e6a2a127fed4630f9907de37580450d7a07dc28f916114be29843e68967169e456ca2a81b71ffa45e44ef4ffd856e147c7fe85570abe169406492b905f545860fb851f0dd61bb4022916123ca45e68bc93112657155c2af80870b494c468f481ab23b61a2a8f2ca3f0d7a479451d530f826e1eec28a938ca2f30ac428f800901ea2ab40408b730bda06ac9d651618dd607dc8adc51f229f437420cc6490c961064894d29b23b542a67be91e89fd71d8c6894ea18936003a5dec49b00692116012914e83ef28fc35e86ed0dd62114427804503ee2ab48ed8ced0d1614ac580c1a3001d07de35e86ed0dd621143e68967169e213c1588b25008a17643f7835b03ee2c0433b81ab034633b42e2897e96034f5c98341f78bb20ac4004852d01ea175c4bf84bf03ed213e5218867147e28ec580880b0ec6213a422c6eb0a4a21142e7907f0b12160405385a6908b149437686bd108a0ac43e486490c9619dc9eb8603004a4d9c5b948458bb22ef452f8a6113be21143e64bbd8bb220c45de839510be294452e8a5713b61d8c9ed8c3a90bf38c4981896516f62ca442f4bbd856e376c1a983510232180c01284c525aa0a1c119817d1fd52dce2eb84bf20da25fe5ba8357050a08ca433d37719ea38c4981896712da25944b88b7b166224d45948bd3109a217c9ec8a5514b6271ca2a8a0714c228a44ef8ed5261e432c31c8b11037629ec8638c41025e2174850885090bf203c8c1885f201a3c54529485f9e2a296233ac25d072507de83682b1035641bc170868b06020184324864b184a07dc33a839526ee1f3c4b3896516622ca49ec8c991452) (ReplayFast.packedGroup 6 0x2294156489b826e28e242fc13726021af442f87e71136291c52789d91382324c0c9830b0e561f3c0228967116634f42868a128e7b0c2c39e8941128a21640378f11188a0b32286c19306161f3c4b38b870cda0fbc64984b712da24d44248ec712e221344b28b29116614343b68fef073e3f1a7f7c30b10ba250439e801b23ee0a9c0f14fc7a1421cf44a0894510ba21640968371077d14360c9830b0f9e259c5c3866d07de25b449a88491d8e0c2c3e7896d126a300c34c869b12ca2ca44b38c5d101e137c09d8f611d1a14347f7489b913628ea69ec5ef1f7a2014030908e91371d8c42f81370dfa1af4a1986051136147c2f78d3d0ba21e9402285571f7a1664784489ba60625b449a8c7912ca2ca480682750ec650cc64084df12ce24f44598b871c624c042d48fc7113626bc4e68f6118060e6c63288a511da143448482ad855a000c24587090e1e1cc4137489b84ea04ec26f874b21d226d442e802d18ca214444d806f205606f2874c74b04ea137c1cd8c93032643a27e3d30312ca2ca4806839512da24d4640841d18f206dc3b194330c0a4c047e39403266a0adc17b8593065523663e78965165225b449a8c5d0d32203c7b083c711b20fe28c1c4df027618527e3c763137a27545078a1f06161f348fc850918ba25b44b282a716e2184c49a8c79190210a4746485f826e4c0435e85a910be4c0c4b3896d170e24f449a8fc714a6292c52c93ff138a50549bd89dd18f2320498b832d073a1d2c64984df21d33d84336872f114a23b41e3826f09162b4a7e3c6bd026e4c0c4b28b2912da24d44b388b3169e2e1c42f8e3126021bf4874851f2306291c52789d913823c0499090f7073e3dac7e38373032617641f482d100c2043c2ac88390b1629cc8088a22a30743a435e81372606259c5a78c570ec650cc302851f147245b649e8b4f1a5a4cc456e50e98d7a04dc98189651652259c4598b4f170e38c48c18c570ec62aec09b86bd2606259c5a78e31170e22cc8c18c5710be43a45a78b8705420adc4ac881d26be14cc4f150e98d7a04dc718930312ce2e1c5a788b32306315c3b1893d10be0e5498090e9147231ac396916ca3074c0452389d91382284c780932106e6064c29c82d098af275c62b8a44a24302b4218800e9f333e6491591109ffb0c44189899295fb2bf4628498d81023ef209bc137148524fe49f81ab15323c5a49fc25d0e8e191c0d18f83093246da27dcabb13c507de49f898c826f04dc33e875103ee13ec7fe86470d1606ac0d18a99236e3c5c24c8f829ffb28fc09b875103ee13ec37586bd22421f3451d8a3d0ec63ff2890d1830f9913ee09b875103ee13ea531c59914c53eee050800e9ebf18ec34c4a638a3e298a74fc58908ca160a67bc1190bad2ad64598b4f221e2be43958ab4930b259c5a78b7b06d2443c473c72b118119ce98391e911cd04de33e8985026e1cfc323868b035619cc0d191b7094233da68bc64719d933de92a8cff001d303628f808926a90ff642188f307f92306460898b066a203c1088d16930b19cc27dc6ed285d12c60bd8fd888a70da41518334889f0dcc79f43fd88a2114c25884fa826f3a7c33986eb0dda1af42278a5514be27cc5308a5b138e281c1fe9455145206ec3e6896712da25944b78b4f117e24d45e9887d19aa1d9409b83630fde1fb425c87350e060cd419c87bf020e4e9c67b4137969e28a40dd81b713e60e541b187ef0fda12e439a8985012a04dc17e8a7306020c6441c89ad021e042c6064985884e15ac7af8d810a2a04ec74643fd855e295431c86eb140e1bb44e389f30cb21af429284d519da0c0418c86490c961f3c4d6800f12ce25b44b88363002200dc0568b4f17ea24d44268dd10fde4b6c25c8735130a1d941fe83bf02a62c960aa885287fb0e541cc919f14e6210c0db88d9107223cc34e90cb08aa10841fe49858c724ce434c81b7084a108417f8e8d072a4272227ce9f0ce61bac37686bd089e294c52e8a59130a1354592498586024ffc4c2444f9d3e19cc51f86bd0f9a1bac37686bd12da259449a8b29089e26fc4e089b30ec632044068cd5083a18147dd89b6889f1af437586ed089e28ea26ac2af0a4a33b4324864b0cee5224967444fa3062594594896d126a2fd44b388bf169e19642d49377140248cc51184272022448430983630fde1fb425c8ffd0ede202c42188f31232251c26a873b089e006c78585e90f7a0aac1f5938ca46725c442689651652259c5a782af0a4a33b4324864b001e02b483a8301063235a498a89a71ba21fbc1de83bf02aa12e491953778b521d8c31c8c8118f2403496d880d09be0e8c9bb8565085225641558e8ca6ef0e8c30a518392ca2ca44b6893513c227ac4f6876319023354406841d13ca18147ddc525225233b233ec67d02053a7e35e86730dda1bac2d48fbb14aa297c4f98a6114b6271c4ef82a306d20c2c79f87cf12ce2d3c45989591876443c74f85351b6e12e459e4fbba6ee3eec0ef89ee9f773eec4e491830f9a3ff64b28b2915753eee3e685a912ce25945bd8b4f116622fc59493911876443c25c8ffd1f764fd44e04fbb86d20e6c74f830b101e20445bb8db71f754e464b28b2912da24d44b38b4f16f627844f589b113da516c18587632722320462e8cd5083a137c2108605027627947468525054e16244ac8095014e))) (q (ReplayFast.packedGroup 6 0x4cbc2eb849f106214143da83a9240d0e3e35e801d0c0a1f344b6893522ee25945949355071e2ab492e8f810f8e1f0c39187270ec21734407839506b10e3e3029355268608bc116925326ee180c24c838ea6ef048c07685d7093e003c8bac2bf265e45d401a53438c0a4ddc9a18602a6ef03b40929380a6bf461c24c8726a6ab194c25091e51f4e0762984c50526114d0e24c87250e4e1de43bd92c10f86175a8c3c2b1230e009a8bbc845215a2ab451d8227001e195415e8eb9273a1d848bb52f98caa066415e92f8997f1f0c2e193cc92830df414e8227034a098a38bc2b120da1c5a179ca5114ae1d8c4a0880d197e0bca99accc914de29ea999c03501e64cb67be9306a62f149407a82bf265e2d741ac861b24bf08b401a4e1d8caa0af470e5189857e4cba622c39d1889367e3b6842b0d31007600e8a3e9a1b06dc17b44619e0a29bc811416d970e22fc78288591072229c5398135067205b419b401d826e007451c43cfa3d2497a00ec1370dfa00742308bfd0a3e0f3c2f78741008a2014985855702563ef42cc8f090656412c2e88f91001201343168df72312075417e43cf826e1bf400e846117fa1af41e78d9f0e561d146df90f91a1a26fc52983c313ad43e68f4851f181a02249964d9f879e04dc37e801d08c22ff435e8045262e26fc529933303be275c4f5819306161f3c62e896712ca1d845a788b3165220441ca8d9f06e643e41685333808a1af453189a5062a1f3c4b28b2910220e5498a9452a62f007423083cf026e1bf45fe8d0d8d7a26ec68693031c6250cc4b389650eda1dbc5948811073e29cc52088b3169e2e1c7e28f0510720ddc4e987ef0326043c1684d0d8f9a25945948811072a4c5468689e69b3f17648f487ef044e0d6c5df43cf826e1bf400e846117fa0f3c51d4bfd8e861264281840b0bda133a1e7c01d08c2181435e83cf0e8a47a498385ff17fa18c46628fbc879f26ec35e8bf70d7a1f34022801d08c20f3c6cf880b28a1367e1888b7b101e1d846cf81df26823c544e44d9f8c0a434c2ec8d9ea1a730a4856898d1f7a50a49a14d9f92ce290446ccb4f0a1b22844f343cf86221af44b6893521d218c44b38b87169e259409b86fd003a1184298844d0a1a0e54405813b0d32137c43088e1079e22b4150923320da29047e288d91c8a064c4e9450d803a1184302880f0ec2367c2ec91e9044e1c8c3e2850d06b64eea6cfd0ad21a64ccc92f450da3d2089c99a872488c328ec2308137003a1bf435e8d9f0e820114518850d0f9a2594594931710214cc60ef89e8a62f0e5498b94028a1b26ec3a080450d7a28c42869330a66b171c1ab533198ee34344b289e3165220441ca93168a1b31dc4b28b290a1928c63a084990a0617cc267450d902218c43a087e70dfe143451853218932140c2675317856e4bb69198dbd25d94c2e7c188049b3f04dc51c8d9f13751cf64ee9317199247dc72283ef0e79435e02782e09b3f118409b801d0dfa1af4506883118ee0c4462e8d9f0ec200943a184990a064c2c3da827b0e49367e3188967170e259459486ff1022435c7828d9ea62b41b4158923386a60d44076908ea1af25b449a90e90c62259c4b28b290dfe2ee440884751b3f367c28689dc88eb2d3c7e28c4488c304dc00e86fd1136118451d89bb0d7a0c443e78475141936561ca839b13c60adc6de8fc688eb1af43a0847512ce2e1c48a863112e221343f386ff0a1a4284518cd9513a511d63a086bd12da24d4874863112ce2e1c4b28b290fce1bfc28689d31b2a203c5bb8a310ec20fdc33484750972433450e4a319b2a25945948b77146136561ca839b13ce0ac45da8dbd153128c635e896d126a43a44b38971109a25945948b31101e1d8423a90d7143911d615786050b52158c2928d950c2a37d43298129001e11d4232929a88c328ec4dd86bd0f9a226c09b801d0dfa0c4423049438ca6250a23ac525266a160c21a8431015a304c0074461906229044b38b871e0a3f1435e896d126a43a44b28b29169e2cc430285a9141a3fbc9198b7708c211d45189335143948ce4b38b871e0a3f144b6893521d225c4426896516522d3c59886050b52432c41c8fef101e2ddc3b08a73146204bc50e83c1077e149414883630f6a279c39587450fd6176492e50e983761dbc8734d9f872a4ffc158906d06a2367c1a98227035e17fc17050d78c263ec442950c9942e0fdc9ef90af897219a2847c227004d400e4b8884d12ce2d3c1bb90d70fdd3f165a78b870e6e3f148f64fef8c62259c5c3885f12ca2ca44b6893521ee2d3c598880b02761a6426f8a310c293f1e54c925c9f5f0e744074f118932133a74ec295215d34f625b87ea99b30dec8644cc58d7a0fa46628102992709448804c45a196400a00ec01d147928c63098a731072179c7d787ee90bf0fdc39b8668803b28ec42f81370dfa1af444d801d137525064068989127a2d3c4c5892919b242646fe8c6b15ba12d4124811109b228c47db456583721f1c8b642ad92ce25b44b28b87169e24d459490991bfa34b46358c8121ee403412484b502223d9200ed301089a0c4400e41b9970e2d3c871401d8ec60b042d487cf125e31744b3896d12ca24d45948c81201a04ec26f893d037206ec3b18f6110c222944708abb079e2424156801d04323a721e7c4df0aca0f3c21642ad91da) (q (ReplayFast.packedGroup 6 0x3322662c5ef184e391c3ff8b851966045c58dd2d71f790d0e7848fbc85e743bc4b341979b7e1dec7124137970e22cc7338908820732d4884401d947e28ec35e810322c204dc00e810326021be40eb86bd0b5227ec0cb87cc84df09bc62c4197947a1d8c58d4103947e0bcc0818343032d32fe54c85bf0b8232fa1a1c3430d7a33121a1c6bd1f8e1f344b28b290e82011440688110ec20e541a192ed0932133c3d587fe86871f1439183431009201e91088069f8f1d0454c85bf0b821f344b28b290e3a32fe1c18227279a1f141ab419785e6040c00e86bd032e32fa6cac2c717d932fe3e68965165220343b08811072a32fc662c7cd12ca2ca438e4cbfa15a2ab4651ce1d001d065e3e689651652065c38ece2913cd0bce51f8137020600741798a3888eb0d7418383bc85e718141798741008a147c2f78c290b9e201485687ff1f7a12643ce85ff28520e0c9b042f38d7a1be43a080450e3a28ec31886bd0f9a259c3a086f905e611d43e185070ffe2014484879d1be61c8c24c82532616009c1c28bf793ce0a8c4e944758f9a25b449a847513f63fdc50e42f38e821be435e8a9905e61f0c2e18df321021c9a179c5d905e627ec50683f52199065e54c8741197e065a38ec6050e82149438e85ef1852173c2ab8fbd0932163c9858f088e3b28ec29286310f9a25b449a89651652158c2d482f308ea203c34c871d21cd11d630285cf09321d0498585d101ae1f340cb8967117e202c4f38f1313a50bce3e689fb0c0a18c40cb896d126a259459485d905e6203c34c90e7027609d426f8d9507ea327468181631f950bce54c829d0bb218c43a085a91016138c3b787cd12ce22fc4f38a0d0c2a0fd464e81351a06061c3df8337067a0d6c8bd419981ae3c4a0cbc74126aa3f1c1c1829d044e066484d800e820704dc35e85a9032e040c23a8a4905e62972085c10b04d511d6081819714761af48b04103820628fa14bc2b9052d040e09b8a390d7a2fdc081819708ea007435e87cd12ce2e1c40883950a62075c2d4945327fe18c46628fef1946147c1578fbd1be250da7f7c5d91c01328e4b38fc5177225c44268b4f101a204413c8fef1c522722081c6bd17ee040c23a81970d7a496c52986310f9a259c4b68b87126a3314651851f101a20443b083951c3a003c07a82bf23124c5c7be83531bee47a48a7814d22fe0e4a651c51f0942328c07685f10ba9496e0818475032e00740eb86bd0f9a259c4b8884d147620344088b4f04f214c42d48bb91f8a3fbc4e9410388ea007415882ad020647a43a1849920e242248c8cdf1001d040e15681028e2f0c1c4e54103a3d24c548c38027069a303438b810288eb11d451f518d838e00d226bc4e109ae46328c1cc750f76431a7f7cf6b06e60c1c61d839f167a00b408592bc92830b1c29f4475948204dc51c8a3b032e250450686bd0c62347c3e6896712da25945c389351652311c87b88110e7211d24a0c01d0df227ea0cbc197147d0ab63a28940832f04dc00e86f903ae1af42d4819726020ab452292ef13fa3fbc52342ad832e04dc980801d0df2075c35e85a9055a294c52c8a0526f63fbe3e68b1b92ce25b44b2893d126a2ca463c8c81201a09d426f8f61084204ec43088ed163631640b4c16903790ab60cb82ad18f5226e1be81a505620b6a1b5c73906d61fb2156c6bd0559224e0d29110855b28ec1568a3c8e3b09d48c14197826e28e40cb8dbf0e8a1cac3028137003a1be435e871d0a3e47a498385cf022a26447de471d8f9a259c5c389fb147646445064197832e226a1c7c88f001d065e38e80450c0a0e3c0cb8a40871f147c8f493070b9e12642ff8fbc832f1af43e6838f0e3a4a4c302801d0df2075c35e8967169e224c9c685d913ce496c0078655032d26167b58850832f259c5a785a9147628340cb82a31ed63fbc4c248938e3a0e3c302801d2646224c92dc52d0ba2173c075925a91271af437c82c112ce4a4c0eb8196911f19548f293090069065e5c38a3b13f6283400786311f8a0fd40b08c4715e61ce40cb888f112650ec42c5323803a0e3c38e8967169e4a4c30285d926861fbc15a835b264612640138201824608049eb5323856a14b42eb804f2645080610082dca1fb061c87e5293801a194c9495343871e259c5a785d90fde1af400e86f90fd6279c1b68737049a27ec506800f07ea21440b08ccd1a054c263bd8c128e3b04dc51c871d1481434e04093d49947194c25083e71946383a38ec605071e4c24022801d0df21af49bb8c290e3a434c0278fbca1a742b414e800f071a066238ec51f0b9e0a7401290d3034a4cac3b0871d1f7a3bfc3e6826305aa005c4b68965040a24d45949342a6ef007435e85d926ee1f349c8c967169e4e3661d89d2a6ef1af43e68967169e06942ec8cdf22214c26302801d0df22114856829d004a4ddc984800ea6ef1954112894f28f54c2629685d10b9e03c424f9207261106660cc822504c54d0e0db880f21ce514a997c5d928e54be632984a1123d494e45089eaa1af22844f14867856a435a1c7c605026e007437c86bd071e1cac3a28dbf079e03b43e68967170e2d3c43392531495219e39587eb0fda17641ad8866a4a7294c5029191142d0e3e09b838f147145de24c9070871f007437c838f0c0a0f3c11392f90c0a0f3c14e80250a3e4d5400780f5057e) (ReplayFast.packedGroup 6 0x80400e9101047e2a64545423f803a1ddc88986bd003a080437e8807146244040229321004e4a4c3bb87ad047e003c447861f09c30ecc7f9423f8202202401b852d01d629fc2ea85d10c3e186440d8035047e1c7c728423f9c624c0c4b38a1d04ca25b449a88b3170e1bfc2d48723051e18bc0db89e729061a6c34e84e10ee610a44a58881114a20dc154823f1496285c4e290c90e7908fe4f388bf11662d3c51c83630fda24248fc8739047e2732518c201100e440400e87771a4e28c492f8119024648cc4104d278caa1c8c39081811a4d497e00e8201100e440494987771462046409192331fea3fcc30f85bf006a37cc39282830f8a4b1a919d293001e14b43bb91b10e461f148bbc05f02960ec49f64a31840244044039293003a1ddca4780270f8a12648d987251db24b1a403c20122021bf4022801d22ee20ac5188a99100d45de1009101003a1ddc8bb939701da337400e92b30c3e18743bb881b24be482639187c506b145de00e87771bb6337400e87772466008c24c9177291e1c943e187c524124c62919c01d2566206c2df92330f8a37ca959c01d236b0eac7f95101803a1ddc87c910110564d2440f88210c3e46d42df8a8aa36b4d9401a5101803a43e43bb8eb903620e348809349103e208430f9370a203007442290f9071a1ddc75c81b124c208845518b09a15a3fcc00793a1161143e600e90d38eee089c39187250756372e68d8ff2840300743bb82010a3e434c3d28dbf0e8a1d0c2f88c0d21f2372c33c8991082a1ca40069100a1a7080402291b521a630360108c0ca1a7011428f801d21a6009424c85ed272e4dea869c027034a1ddc75c889304a62a24869800ea36b080437e8bfd236a43e401351b5803a080437e804517fa1ddc75c9315236a4acc40f9349274546d628f855f131a46d2959c7ab003a1ddc75c804525663fd4a0c53a38c3e4e662df941700694ace37e851f003a206c7f8897b001e02042ae82b525660ec42328dd300694c561d59314a36b509c8d7c4a1001d080600e820112871e944a15113904244269a49180a20346c44104f038c32207a4a1c777227e20849a48d5690cf442401344798a56250a100c201003a1af49cc886700424a4c23c86f90f9a25945e991011e060024159819b062e35aa781c00f00fa3c0a880c0212526020c78182b322253c0ea1e800f24aa0ad42e8805f0c0a186404a8a1d1d6e15b47818a1088f300743bb91b50e4647949cc886700424a4c022910108f2223c30f93a288f3005437e8021236211e2880c867004200743bb91b50e4644048d751b5a732219c01092930402011400e87770f86195453f91b50df2003c07585d10baa187c38f8035053639dc40d9288a36b007437e91b5002a4e928dac021035e46be0418dfa90cf4e641008045003a219c01384991e221eac8da4867803a219c10087771d724e9c3e18653275229fc8d78ff30c3e4a2401a53a78eee3ae49d353a98dfa005400e87771d72080402287c30ca629fc9d2c479235f46bc6a34479803a3fcc4108d971c0a1eac23c51af8c3e4e82433d399040200748d793a510ce523c01383910f861f1424c942726e5219e3bb8eb9034a4ea48f287230e424df41298866a7530c8c329939d259d4e9600e8777008a080437e9321004e3ae49d293a7a3ca1c8c390937d04a60944433c4a1001e14b443380350c3e17429d2c7c50ca6003c03c831912b914ce2848a39147614cc4f35399803a4e641bf80ed17314e66100801d272e089c1be8f6ea72f01143bb802709323c449d287ab1041080600e8201235f20ac8d74b6f9abe2084118d349269d0806422801d16de1bf49cb9293046204949cc82b304014e66092800f056a0802118c8450eee523c3018655093246cc392928904614e5e1589397024a08029cbc8450eee523c30187c30caa1264392822d272e0ebc9048de7a69200d2051c0a3001d2dbe422801d0eee1be46f38b6f27324e9c8f287210b7e4e8e8c08ff2a733211400e86032732442624c91b496df1be4422801d22122dbc9cc8119024a2e629ccc7ab0df200544228045003a1ddca4786030f86195432984990e4a48247f98d971c0a11e62d184789bcf1be400e9399108a4e8c09181250632379a9d3c7c50caa06bc9eb53a3908a4a4ca4783910f8a19540d782e1273b01e40075399803a1be4422910927322dbe15893d7108a1ddc30185031abe2dba9ccc6f9108a4424158801d0eee4f5ca4786030f86195424c8725045a48249cbcff523ae3fca904c81b2412175a9cac08521fd2a0e0338a82a6f7509c7de4c85990a40329bbca810bea2a5c401535f8be6488440053438b32155a87fc51f21fd491e18389d691830e6c1ae82a31181461e29292469b9703b46e59186a64714941578e93223639f430b861b172146be8d7905ea62f247c1e753098c0a3a4a923c52b0a5a491a95ec22f0309496e32a8184a2ff046c08e82dc847f0a8c1b48af90596063411f803f043651242294e778f6a39dc392502d8b3241da299c63112120aa41558b8710be179c42888eb0a6620cc6fe902ca2f710745ce51618e8645da884c1af02f205d49af453387de14cc48482ab055220ca877c223033e4982873c1b7125d007600e8a42a10336fc4474fef8bae048c9884fcb857a0d5a7e3c27b0f69399e14283529c4b0a8c456492b9256)))) (q (q (ReplayFast.packedGroup 6 0x33120dec3b11fe5007651f81bd003a1194765861d0c3e19f42de88668cfb372c01a45bd803a30ac33e87a5103636c42de4c2b8ea230aa765d2b308c9381e1d7800f19a314b48c44c2b9056381a2e4c64723c911960de86eb003a119430e861f0b921d444158a8b15222a642f982590a0a2cfe59f87b48b93007423281bd0dd6186430286ed0cfa1af47658a410c321f344b38b4f1856147c30e84490b924cac6068ab50bb216fc5d8868b0fde398c3e2864b06b6334400745c9a3021722615c51f0c32191c3bb873f0e4625846154ecb8f9a33d64b28bd318f727ec50e8a3b1b2228322e4c7cd12da24d44b38b4f0a3e38c4a3982310bb21fa47de85570b4a4ae406482fd05f206dc150864313b2275c4e585c9139d30ae995896a88cb06f4375867d003a11943a8882b100e2a2c5488ac1153217cc12c825d0a0a1a2c3da87c30c921e147f98035094a3e5a232c01d08ca3fca55ac1ab23d24caa232c01d08ca442233bc1170721135625f85d688cb290400e83b109aa0e5467a86bd003a06f433e86ed0f4a1e743759113156a1f344b38b4f12da24d445f8465147a279c1ca867d0d7a0abc33b835b0fda31ec31787c30ba2035c19c870318bd19de1d982af18f61f0c33b8c2b0ba113561ca801d156a0ec40de86eb003a33d43ce87ab0f4a1bb4232867d07660abc26a8c7b8f921a2c580c52b0a5a2c0226ac6490cee111c01a93d7262213e2232c01d0a4a119401a8ced09aa192c18c85a7268d2ad60de86bd0f9a259c376867d1c6231ec2ec89e713a622fc55a8bc10f863b2a67accf5148145de15791cc99eb06f433e91b123d217643d286bd19ea31ec0d58d0727cd31ee63d8b5128e533d60de867d23621e943ce91130d7a33d48bb51b198523ef40a39360a2ef1e942ec91e928e61fbc0d5835b0d1649843258238a227191c9a58723220340dc34550f995321d648314dcb9b961e946af4dcb845a1e141d68fa71b961c92877c2bf1ced3c465c38b4f127a3c4267bc49f1f7233dc53f50d3893e4c5a864c37d21dd42a614291eb0b7e391a403c82b100d3ee66df91e4837b06f451f4ed18f0a2082693c5a50ab932fe0d2895c92c70c2c4b14867875649aa0dec01d197e187c30e81bd1da2219a65fc01d236a219a0dec867037a4c0400e86bd0b5220ac693881b197e0ac43e68967170e2d3c49e8a3d1f72290248ac73112293ee651c8f119a5a37f4635872d213212d41ad811104920d44428821111d61c2c7dc870c96df2dbc4fe4e778b8242a265fc01d105606f435e8a3d14821f344b38b4f197e28e2728c4291075349e00e879d24ea219a690cfbd12ba0b7c0cf91e8997f1cb444eca7b13a5219e00e8867113a187430f803519470ec45594b6f948a283c6c88a1e96131424712489d803a227456349538a4a254a563d349103e358c7f94a3192ce2d3c2ac49538c323c0c9a48ff30f0a00d4232c6190296051c23285d69297526451c4943809a02c244ec01d1056219e0de8c7b12ce2d3c520855993ce28e4a4c90b08a3727c44ee84e186ba0c1c151864288cb3a7c987438f958e208211fc3ad194506f60de8943003908c64b38b4f2162259c5a78a7b1391080689f803483e3147c2e893610abd06f611881bd198a0e3c00e8201046206f40f88b090c3e187411f8777008a119437c8035111e06c41c6846d0a3e003c270855910cd13861c6877727ce2082232c6fd0a0a1ed414d803483e3007440381bd84620114100801d0eee20ac3d5894b071a119437e81bd0c3a187c40d888f161211b47888035001e07c4013807f1f7907c63d68b6f044207c20dec94b0f5608c428f8045003a1ddc0de90ad0ba23c4451841bd8d7a119400e86fd03ae1eac118877723d23ae465f84e10f9a25b449a89650a621bfc40485a9006a13446e991e5083a0f84007862f088e00dc2b18a3b0d321a7413b877312a6253444e81bd000a05ac28d88ac997f007463ec3b119d1119600e882b0402252c1c68231008a1be4232861d0c3e223c0d88b0908da00d45fe851f001e2dbc013855981d601fc2ac81270b3205725b7c22124c12c2630f861d273247a2232c23117fa252c28f8045003a1ddc23290ad0ba228c6a1493611f79119600e8ff3046247a400e882b0402252c1c686f90eee3ae40d8926104421eac4bd800f1aae147c0228dd3093e11942eb804f0ab9252e00e82310eee14cc30f881b111e252c63e846d001d252e8f485c1044e4822299c3ab19d10e3e118851f003a43e48f4925d18fa11b430f838e847f008c0128866846300743bb8533046208fc37c88070c3a187c01a829b0f6a39dc28282210046219a403c777103d14ce118823f0df2080400e86bd0b5220ac3e6896712da25944b78b4f126a2f4c4fd88071fe6181430c8a1d129651cc4f38a3906c61fb439c85331419252e5298d91142d11b632984a108d9201e00e88070766223a403c01d103608c4415880707622c22412ca4b15e6285a403c777108a349c4bd800f236646c429684990b8e1c8c01387c5024645da118c01d0eee201c4158231104a32fc5454231905608c2403c201003a1ddc4038b6e84630eb411848078eee434c4038a31272e03b44a5920894631ddc6ed8bbf129708b45518ff2900f0eb41d7881b111e4d54403914f001d201e6ed800f0a5a0afc3e4873d8f8603d4690909a847f) (q (ReplayFast.packedGroup 6 0x468e159927c9f6f00cc8d144ad895a3eda7a5c6451e95413e2bd904ea07b0f5c81e451984c2146276dc7471db5497656091811589172639f85c8a2e300ec10d516b904e0be43c28783279d448632387470d0a4c3c3434ea587362aec7528f12a21314b42959109033a003a884c7c30a562b9a76ec7f91b8e3e0a72fc5910b0644842c0409b9dba026c417912d1a7650ba5f5c82f1cbe1d445f587ff0c922a6412e82591a9a4bac3dc506b84b23fee3dc84eb0a093b7604d88292212208a615ce2511612fae92e875117d5026e615831b013620b476e409b8962026c3ef85950cee3d9e5208cbf997e283233bc81f10464d243c286769dbb2904615809b1dae0c7c739ca4322e2012465f89e2985712c404d87e50b2a39cc29282af185539ce04d84b10fca16545068e73148232fe65f89e69ce712c47fd4cdf99be2ada72ec1a9222131ce28a8c729c03068c8354dcd89921a125b1c59d1b9923069cb8874911b01b447d88b516c63b7416848758c8e1cfc3428687271639720b6c39b1119026e5208a3b13ce12c40b68e0101362304739831b0fca16840598a0d143a290c4fd8a3d0a123d9c21387632732262c8b5947505562f5c39987350bce36442b588410c2621d2460c6470e7e1a14343938b0356068c8db409b9c0239cc4f3816d09620d8c87980b3141a28745fb89d3148627ec28493990e7e191c34388c1030e026a9ccca431ece28f44ac8988a72f191c39f86850d0e4e2c0d3819d236d39ce70084b11ce5026e2138509116a2f5c45782cf1b2215ac31d863d00ce04e404d4e739a5e20b4739536583462b9a987d38b235750d481b87269c0312c470091ab1c020c6c15793551857352c61585d0a357167419387e49c03279c70084b103be43cc2ce910aa07325f44bb8b291ece3b5481c8a5aa1e7283465fc9a117ee0d8c4e98cbf14853b760c38edc9e73049c0a0815c82ef1f240bb86869c0320b44118ad50f06358a6bec31b0fc122361b182a3111934d651089d7137e26944ff8509166f0c2459b4cbf87362232615c5d7108a12fc8e491ab0c0505b60b68937905a4d246158ad48cef14942c88035028e052c98785d682db05b45208a0d13ce290c1cd83630636274c5fb81df111a0ca44d0416d9c02290450689e714860d8c1cd816d0cee274c5fb888d1dae2682446c30500da3ce478a467d8d82510a0b6ca3b148628e43188a4113ce283450e850902da274c5fb8e43115e26244be9451202238a453d90cb20461dbc30990f282db380425893650fca290451c8a0d1476290c50e85090c6238042ce89fb0d8234d449b90ad02da174408b83911bea003c15a8079197e0b7a0b6ca3b0c6229045068a1d0a1216744fd86c1126e0fd421389e707360d8c3e187c70a5a22340078d7d02da1d840cd867d02420b7a9b8ce291c8626226a5d34705ba0b7c9158d4a8cef12c43f285950a4a19da9b2d3550cef0abc2e887c9268e4b3c16e947d034a19da9aac2af0a5a14ac82689011ad54d1e02781150119380642291c90bb216a451d8a41147228344f38a431c0214343188363073651d4271897d12ee1dbc47d88bd26422fdc18d8ab6a6430cdc45781350a12185298cc59522154c5e3619098956f0a843df8ab705b93cee31883f51e754c5626684c50f714c4636489bca3cb287447f89a0896312c400e91e51052208c5609180a56702b483a51e5803a1bdc8f24f3b9e7614ea8f2d1e5285d48de4d989111395479600e84b1225b20bc5e68a99247143f691b88029f1742b429285cf0f9241fc32a929b001d18a6325862898eb0acc8964c69984a25725d4c25704b20b82563cb61012a3e2a473c18718d1223644688af11cd12c651d801d158e2f6c5218a41158e00745ed84b10a3e1bdc37489e72526077a49bc3f5126e0a84456892511ee2bcc87e853e926f0fd416e82db00c2061c5d4490182e6003a258c01d158e2f6c37a89010fb21f5c3d2879d24c21ba437b89e703be4a4c3e1852d0a564794391800f182612c457d80a52099240600e8ac717b61bdc4f381df003a1bd4959931113ce1ba456386f70d7a27ec5c792930b42141c296852b02db0abc18d86ff13762874506800f084e05b45ce81b715f6025406180a50ad60b7c4478903030e1cac480416d884e2f641cd83630c6224c449b8b87169e24244698c75219635f4620876f02d94c4600e86e9158e2f6c37b942f0a4a4a4a930c52524c2160a949c31b25254ace00e86e914714a4e6fa82af28fa1f2483a865318493d9ea378a3c958f28ec5208ac7148628f400e86e914721cb43b1916b13cd15963b182af0aca24c44c48c79201a06dc1ca8f669a6b28e41fa8a43147a1cb43b18d35143932ee151835d19753e2e7c5856b036e240c17b82a1121149862c0907f2379497e5008763140d2b76509876314312b664f58a45149e294c3968add15b242c2563c01d105a2b1a47cc8f9193149763ad85f30ffd46f62e791bd0bad2a0e0378a82a4671d740d0868a961326fc4e08639136a26dc58489aea41313c42524b6996d220128e6c1a927a947061d88826a36b0ecc41351898062002c24d80f70bad42be18989949a9709746a54f97896a42ba765c4f509e20f9c0074dd78f1a375a6e5c4f5238136c660993d1001d247e24f891e9857358c411467d952a094c1c845bd8282052c06944659056) (ReplayFast.packedGroup 6 0x1af465e88b511f60dcc52189bb06061b244fd8f37134201b46258f5b111a30e416885e50bce191c152818f03ba28f442a8e5116fd1b4e43a8a0d15521f2c1008b3f0d7a32f45eb8509063e3784369859d13f644242138d230ad618bc66a46d3863e37841b981d717ae22d447d86590f962684a2285a120ba0c146258f5b18721134324864b0bb20a94369800f12722ab441986051e51335676486a090eb274c9449187197a28345548a4313761ba45f5830314820dcc8f28f3710ea27ec66a8a3ca3cb32f45eb88b511f614244d08bd900da312c85c888d05a217942f3862f031e20e434d81bb14e5461e4e98aa90de232f43e58201230e3cdc88494470c5e348a8c3ca0d276a2aa43788cbd17ae22d447d85090f9608045f58a41148626841b990b9060a312c7ad8c39111a17643de82a50c92192c34c869b1f0a003c0db8265229e02a464f510b8c3e0ebc411505d9a460c7c8c34ec9836e025464f4c7187ea064c49488fb20ba3b24338835b18e1327e15b8c9ea1f332d472a4dada6be1ffa11fc23f057e03d47eb46fb8b3a1bec8854b638942076211fc78f045a08fc3298ae189421ca2554c7cb04022aa456dc82f21f24182554c9d3148228749448a43240a283451c803300621f2c1008a3b06e60adc55485d9229e2b848f28a3d0ec61cb46358adb22ae25f424189fb125233244dd8605063e17648ba85d31b5a03b40ad8b63230d2b8624f8779217a2b840075205a5121f2c10092050c5a37dc0a4814d029e45029e2c2bf1b863df48a1805ea2830adc17c914105fd4d7617c82ff063e0752902c9d3148228745069289148628e43e5820114760dcc15b935d147a42f455485d9155a003c11792a506b238740799204a777204440683950ec23872554c509187625f447d8c4b13420c849b88aa913f54d7615b87630e5a31ac673897d12ee08444948b291992203c4dd839506b203cc9ae50bd8ca642f29d0c32126e3167479952898f96080483cce15105a4d248eb9078a3cb0dcc51e8da117be31aa8bac5d9147a173c3b1848315b543f601780f30ba2175c25f8ddb108a180c1ab812322ea3e04252800d04653e062508f80a0f320b470a8ee5a69e208a100c201147d37be94482af05f23b9463492551bdd343e4158bcd153243f45454ac78c8e343a100ca3b158e0804318862f013647946fb8d7113a628e4374831b055e439470091d303a92b1e51d89e704022b1c5064cdf9a2e4a4a5c4cb31169e337c4844ac781364794563912d17112b1e6fb8d710c0a274c5b0814d006a13a427b8a4116c24394157831b143a142483c89fb084e2b1c35e86c10fca28e42d08e01018607540d48dfaa0f3142404a86f50fca16742b490a7120605cc5a781d5216207ac83c51e5a3ca026a91bc1d50352429a879c1b721c942a694492928403080451f4c2ba1522aca460cc39134508069d082011476279c8f286390c620b044608beb105e34ec99848c18582077c37b90f3185628e44608a3ca1e70b048798a40898f1edc26387b084034e841008a21142214244f5860523ca4dc452a51e58c3e187401a8f3187623692768cc4b135936964168ed09857167400986fb1c4218b40a681431b49080610089e69613191c39f934a84034e841008b09058229045c4c1df16df20bc69d4b09a74208045848b3f97d62902584d3a104022834151860516de40e46158b890c0a08041518a0d0c3a187c6158a39105a2c242f985f5153214145c28a9104b22cfa584cc0b05821ffc7238b090e56249491b83f5159930ae5138a050a12483a5b7c605148220b4151835d143a30ac2d08d2f0fc61bdc18091e516de268c48188b3187130ae151882d0dea1f84180835d0a124ed48f289bd134630ac79851e586ba0a8c9dc88b1161217648f24b0985821ffc723872b12222c229dcc35d054630e44aa8992a76b20b469d53a984b21ed25f5c82f0dd22fac3ef53a79a76077a5c4c82f171140e637a859d1a5d08064f38605054608045068a1d0a1222bc4c58aa79c52290a100caa70c3a187c4168200954f0a8c30282c1274e40e450e855903be43cc1948a0d154e37829d3c605274e1ba46978a0d143a2a9e1b182a30a1222b44a488b1084e30e455353a7854615644be88af274b28342848a1ca74701bc29e53a1813628fa832c50b20c93fb628f8fec81fb002407e53558a4a4d52959c00925654aa61d892a896071b4458152ab829e4aaa7fbc6c11fed231619188c4a4c7142c931519f8576467a781c7871e0619348128b97103e188c01a82850e524d2c2608b91234a1aea0f1c6c303c536162718d849cb31da472c4fed9fda155a55ac51f156945d607a9174a4171b341e148c38546230a07ed20b01f92e360d48b8c97b310ac5ec52b385764aca4bfc2b112fd4aa63c992a881771b4405d52ab805e4aaa9ccc6bf21ed3dee1588f7a99ef187467b50e98d8643a27fcc0251ff14e5e2aa9486a72b053c9d05351857a4d4296dc63925b5231628e88c4a37f18648df51ef8dbe47ba797c2a31e5d3b4e0e98ed2a6af17c49ca532386324c8a0cbc021032d08fe3c7823ea61b0a8c986497b92f642b2550c14f154147fe29191fe99231944648530f8a3a46128c5c64523154b362b192cca33b192c8ce51318a4644c28dcc51f23714bae0e98ecc9c23195470852338c9648ca93ec4f326ad))) (q (q (ReplayFast.packedGroup 6 0x2f7e15e8cd306a20d6412c949c97a3381c1a84bb3892a133a5c0c2bf17652d7660589fd2622291259cc81117be1fb2597c29f049e09641a84ae19a2a2b7669a8a449527254c549868494df04b41df49538d12097c342487b8cee03cc6688ad1001d19de017803116c507760ee808d0c3220b44a986770fbd20961d5882290271924676473d95ba2842369c5911b35106605383210da639f204dc29b038e0832046c419225a0774046809b0c36185c302831b0e7a204c43d930114de445c0c391470aea1f9435e86f5104a50845214825931626244948b4f0ab220944fd4a6f8b2a4c8a43dc2af06361ba470087e50aea41d2409c1dd011a026c30b861b0e7a0abc292881325251cf637b8b2f0aea2ce220cc08d013618140ee887b14de2b8439e93410ab21064521473d8dee1cf2570ca6f10f6023404d860503ba20bc5b78b8117d24e1c51c8c0b2842077c4c589e31392265c4f089b1061e31c2537c1dd011a026c537808d285d29be30d86170dee0c7c57087e490f7077404686e917d61cf49a0887b1e6e39ca43dc08d2682077400c8cbf0b2a455239ed3191ecd1066a3089768207192c89340939cce0d5a046c1dd011a164437a87e515b6149415b90dd0636494420c809320ba040c21a8431001e4a940c183511c3e376c2bf85cf2292129425d8eba81270adc29286490c96024a20cc2b703ba14942b290bd0127024c72f408d811a077439e84188f971ee43d78281053d1cf629282b10f92377c18d92b3222e05e4007864928fa324c9a38e508833290c537873d15b6077486e8a0d011a274c15b81dd147626844dd89fb147a0c3c03686c90022106430286170c3636846858035131606dc1d3887b1e35106651d8525083230da39ec7cb03ba0adc85e85250aca1cf4049c6170c3600d4049800e8e7b077415b90bd21ba14942b28f8b1bb61cf40074a6f9bbe07723e5c82f16b902360ee808d0b224422046c08d148515de4a587ec8acb0af4743408d9fde2dbc0ee8dad002e0c7c7c082b70dee14942b18d3b21ba1f2c3f2862f196a15dc8b08589015e00d42689175214e061c0d2819b16e6003c011849109fe4d3404684f90bb20b743b087a306b608340db8565142229144ff8a53149e0fd43968d2d14de19ba2b2c5a90aca2f443f78b4f13122034407813b073a18522b2ca0f142627d450b86c10ac92f465258a0514b21b045798bd118f145d651d81dd0f963fbc292916116de30de5068a39148227ec4e98a3d22ea30da8b0c31f1f0234626d6c31f056e36b27f7c1dd17d6149415b831f21ba3e04324864b001e03d4056898700be0ea4952914f0c2e3fba8abc32717b930e64f38a0d1342274c1ae8c38a28f451c57d5155a646029c19092b326752ce659c914797222d82884c31f1b352b862ba918d05f60bf43e282b905760ed4142828d15c2003a87ec23306a942a62eb91550ba115de2bb83e1248a327a70fce1f20f305fc17f505d88fa0f6c89e4f81856e0e9c8a34f71a7363202049c0f50a4a377c05683a700be0d4c09080929c0f09841c94bf9814e2fe220dc4cb083536b66d68ed69bbf0adc76b83211b5b39f430b92a496bb4ddc6d647cb856e437418f90bd0caa003c4c380f5015a0ea45ae86d397220bea1ffcddf1925077650e87cb040241e40ee912d1c0e0ffc36987cb04020ac451d831b1472290c51e8a4113761b0c2b281b90c0a26246d043ff87fe28327afc82d19350ffe51d81dd0da6381c89683251a7620b437b8a390f9608041588f29148628f43b1915713f64dc482e8cb51ad6066c0d2800f16e60ffc1f0850308f607bc8728f7115f53ca651c8a3d0e5a2902728c2d906ad381e3e5820103ba381c1588655045e39449728779006a03cc1ab916120d9381e0ee86d31c0e1f0c9498e0703ba1b4c32987c30f9608040078f29074e42a2794cec9240e0c9432982b1006a453c24f8f29260a4b3c28c8c250e4a0cfc5b04f299d9200d407a87c3093e175c27492070dee0c9432982b11e52426c16e8715184a1ecc0f58afa9e533b2401a80f5093e175c274914f240e1bdc28c93ed0f660cfc0f590e49d930ea40548b6097ab14245ea4e518ef608b49724e078f9608040ee82b11caa42f40074e038dd220b46be4de18c3e381a625c7531b1d1b4e0ee8c4b0da5335601081ab15d12dce836802701da25fa369c6e90f960804158831b1c021f9466a87c30c921b4c2d08de1035206ac33d801520ea407c8ed897f16e641b4702850308f537868378753081a3532369c6e90636380466a8649056237840d486d320e93786374831b1c024e746fd4cd59a4639549b64c4b8f9608040ee82b110251bc6378832523a52aa6158906d20de0b740d58083004d204e323831b1caa42f43748e01001d1736323874726d61a2c022868683bb287451d8aa90f9608040ee876117d617345218e15105a2b549a491d68b9b1d8437487631d8628f439f85c90d0e3e9c3908723006a09440798f8125ce14b415f90fd1b86053470141dd83ba262c4be8a0d1552274c3e582010b9a41e452145cd8f960804409880d101e40443028395073a29cc15b8beb1482334461d8a7b2196176425c872b107208ec39a934d147a003c5e290710b9a2b4259fcf7d046524e618f8de0911b0adc17b487588523d7a369c0a123b507764e9928910ea283455486d3167e) (ReplayFast.packedGroup 6 0x306060877d1b2e0ecc06081bd0efa365c28f8d4712e71864019844125362ef23c5c0f121510e3e93c8588837b030430c838e818306f432680c10a3e1e2c968897b19ee110c81987ad87662e423c5c1bd0f0e193430e861f15461aa48aa910a8d531e1c32686a90942110c8198b91050640943d287228d5319343c58df3050a40920dec51f0d5206f43d686450f921df468e47ad837a1aa428f87ad246250043be8de88f5b1df43d685ef0bb2461c0de86a90182147c41390ef12e6441c86e83b1177a00d2883d4071fda38c459d49738a3e1aa40de90ef1a4e25ca877c0312609349e41383b1039600d427686b892e71aa441380c1230e147c8de85d712e6051c9b0805b24ca0c7469347ad8d52030428f85cf132246c411cc77d104d06f636a86a90182461c28f877d08ca3fcc370881f0f5a1e9402291b123d206f41d98035177a4374004838d047143768bb80811a4d2ad68d888268d531aa436a8ab48d53187c30e877d0d5200d48aa844321b91aa6232918701821af435485d927fa4d8a7f6c8b3169e20745b1d35914951aa655186a916c6410c0224b638c3a187c70986a9001e461c0608b631fd91aa630e861f1c26030496f864f0efa187c28f87ad10361aa478e5093a16227a44d8920b13911aa600583dd0d52175414780f7004208da3c9c79303921ad497d86b8956b187430f8e130c8a2ad4204910a96c7424c7de421f969e22fc53d81d99e2627c2060cb63071e030428f861d0c3e384c0ec91e90b7e087c5518aa1875a43bc007421f8efa193c5508aa316ae087c14c87a5051e011435483e683b3187c30e8e13018207645519217230e147c6af800f0f4a0afc07a9089008a024c252932b1bb13a1e849855683b3147c3278d228183147c0608e871322076430e861f1fde4dfc3be8cd31bd2420c00780f523713a1e32284090206441c3e441d99d0e50044c88adb03b10306060838e95b7193c56d438f9d0e49d41d582b70f224cca060d1870a3e187430f877d071e00d440d83551f7a155c2d282b703a603029a0c5050f65442652b8a490e5a2972571c6cb0d9a26ca1aad1e90bda170410f82990a0a44241aa4ab58c3e18748c3864512a61a246698ab5035a2a8c57181c910e14c8e0c989daa1a725544db4b638a3e2a7c2b2823f057e434c0078aa316c5442e30e861f22154c460e486b886fb0ac49d6837d04a20d5a982c827028e42a42eb83dd1bd14bee32784429c9720b472552e78efa2b52972c3b128194b7e1d89226a5870ae497d423984724dd25decbbd22a14a263198c2c977b2ef4739800ea30f20b48c3525f8606264a339c51f0ce5491630e861f103600d40e382fd05ee0aec6f6523187aa5002869c51f21a548162ec8d2ca1a718743c6849f21a6175c3299366a3cb175c6659150a3af01ec2ae518d9322463439251af88f22634007518d932219e4394489b864a226a8c3d3491e62355c8eb8822a2eb520c4f551618cf20112885c44319a543f60e5831f2276362a733ccbf07ba334a5c1cb8312b91e2e3c587289bcf175c2e78119231120a60ee84d51bce00c430f83af01e6442c96888291bc20af41a983591cce0f8a6f0c0f3075e187c01780311bc22cfc29582b10ba20f8c42290fc9bcf13544168e151bcd45560e9864f0d69384e006803508861e4c7095147864e255a896c793001e10cc6f45127a2fe056a743c3ad23292b6e3c8843d0d6513560ee84d51d0e193c328864d15b603cc0a7905495b72b6c0ee86dd1d0e1934328864f0f8a1354893861723ba00d41d392c2a24f18b46fb800f09e613a427b80f5229e1ae459f884503960a7c7e991098a321eca86ec1d30d71426e6ec8ddb25bd4156017800f057e2cfa7f7cc1f0069336e66d880c9ecf324c1ab4e8789aa077436e8f8b1d0e307c91880349da3240c2b34e8783ba135436e8f8b15b6495483d8f670eea2ab497380ed1da236b474380349ecf077426a92ab0dba3e2c6d68f67001e00d470f8b809ecf1b747c5800b1ecd3e2e27984f70d653d9e31692ad19a53b460a78ed1001e12847348ddb16b53b460a6814f27892cfe59f83589d0f1e2c1168729170246ba70fc283050e1ad2668ca191da228a2556c2270e8a1c8a26ac1dd15b633443e186510c9a477407a8aad09aa175c422803309223a1a26ac0f509aa2ab2668c1dd0dba3d9c70f8cd087c7376c1f18dd9804637627b3c1dd0dba4954668877f197e1acc2eb843d26cd334666881dd0dba0ea46d64e878c0608cc092909a9917088c1ab44d589aa322a233c467041136b66698b9115ca1ad20fbc70903ee203a668cadb19a2077436e91dd1b5a1dfc65a86b3087a41526efc651001d36b656d81dd0dba377c15e8c1f1b5a00d43ba80f31efa0d4c1ac817b1d0e008c09283e29d0f43941c94ddf95b633440ee86dd1bbe003c2958f671d0e0f740ec85d70f0203b435a860304fa133426287b29ecf173c2e880f319a63c6e1ee800e9bbf33446ef8dbf001e03b492a8b429d0f2b6c42281dd0dba1adc359800f0f0244dc295823301e641ec6ed83549ce713c42768c909ccf05ec8724e51806600c42958bbd0b9d387e0e88cb49bbf21ec81380349b5b1ad40e7817b276e00d2685c31f1bb9334e35b91370d6532fe27884ed0d6532d635a84f50d6d31c66058034986f497c4ff4c0b863e3e025f5c4ed08ed)) (q (ReplayFast.packedGroup 6 0x36fc69587199d72147c019849f1bce003c3928e0b010240dc38c4b678a6603048c3801d02c61ddc1188c4316ce365c4bd8db7088a345c0a58b229b6f1ddc28f8a7f093e17c48f491bf1b7e139c44c4d1782c608c43bb8d971a2e00d25b3c1630eee08c45b388269b0342b42e785d10932039c6df942896cf058c3bb80c1230e00742998c4307662d9a621c6470e7e172474186870e461ecc81b829b12352d9e62181630a66147c5b383550f9a259c5a78d2b265e29fa695c5330182461c00e803502c61ddc1188d17104d07c628f90ad280207c268bc51f12f609fca0091b10be217b46df934096cf310c8c38163046214cc060851f13fe275c4f58a450d961f344b38b4f1876443c2ec872b215a50045b34c4382c608c44038a408a67058c118853297ff06ac75643438a3e0d0c2e84b8d943a3fdc51c44b38f7e0cda118d187046228fa1b2c991082a1c942618bfe846303040b191870c3a0074118861f171a11243e68365006911261aa86c50d8e191c39f8f7913650d968c386190c0a259c5a78b870a3e058c30e861f0182119422483e904622e346c083650eee00746218d2b096642c48f68d1713d136065028a27006a1b142138d810f9a02544b68d17055e0ec449a8a4b05fe06dc5ce4b8d8462058c06089ff1b6e1f3436886cb137e2e345224db788ca03045298163230e186430e8777003a310c69589eb0c3e00d41b282310a3e259c5a790b109671cac447800f056a02042ad85a50762028438b436582c608c41578df0846311241f481630182119430c85311a5628ec52089fb0b521b143e682310f9a25b45fa896711662d3c50e89e713a64e341b28c51060e12cc6db824b167934ae30f861d103911260b1861d0eee03048c3801d1886119430c861f0a3e4cac40e8448988717c48f485ed0b7e36fc28288998e4a093c3d94449803a310c44c83550f9a112423c851f0a3608c43958b67911e2d9c0074bff84f61eca5b3c51f1d0e3ef244cc51f13ae13844f5481d847e00d238bc31905f1058e8c38163147d134e0e091e8889f1e0c93a41c18756113a0b1c7170182058c26984b1038217bc8f485f1113220744be8b7b0f9a1f441809177055e005c56c91fd176206ac346939705bd2b6614e81a5041d20768f485d9103a1fbc66a81ab0c9619241ad8a039716003a44cc1c10bde290238bc1c10bde134c06085d9148251cc4be8b7b0f9a1f4492386c50e2d134e0e091e90756058c227c2b724ea3df43c28783258107060b180c10a3e173c2e8907f0382113c2c48055028a00d42698ea124ea07c463689908e070064065444f8e06461c28f81630b9e113c9cb89910ab6169444c8ced0cf637ea44cd1870e06113c28f81630b9e264469b84e5097a0f5c4748465018200742e880d7268a0e544a78c6d0f923a8433c80eb0f66009c148829d1c621f444b38971169e22fc42681d928e6087c4e483630779087e10f87e9077907660ec89dc889f1c0c0b191b1089d213e0ec8ebf17fd113e8c384650a3e4cac060801d0e06310c0b185cf090617440f88fbd0aae018478480c90a36113c98092b1104e06dc3b08ad918fe1afc5b341a18c96068434347038a3e058c2e880f309a649d21aac6bf0d8a27f20e0c51f02c6173c0198d37005e40240f8417785324d020b1c61d02c617b428291e90be2176423291870182186430f801d038200d45018a2514ae29745288785053205dc2138639098e1ecc4f7836310361cac5d882550fe22924147897d0d8234aa0e0c0c1230e007430e81630bda14148f485f10bb211945518785053205dc26387b310362ec412a828f27fa1f340e391fc82ef18743c283ad06a9058e42784650c3e187430c86050182461c28f801d038200d452e89ef04ca0d8c0b1889925ae1024208850502ee2ec40758f2482c729445128a031492058c360932b07d2506a0e0c0c1230e007442784650c32147c3818c43272e4b5c20484110c3e187401a861d0a0a05dc3958bb10d0603ac00781c1022e0acc17041c1948208c43e883011c62070414d820682ef1e143d98299004e03ac8ed8177001d310e28f8fbd0aae509c2d2808500f62dae8ed8a928e07213c23291870c321814060851f18860fa49cb92d701ae2dac2ad85a51f563ddc5228a1f13fa291c4f484270d8a0d8c3e6896712ca2d3c45f8bd31de642c462087030f7e0cea7bbd30121ba3ddc52750dd8e5a437455ecc7f157a47b286ec9ff13d60d8c36594429f574c045298a4b1eef1afc84f81871bf52dae5208a3d16d6291450f89fd13aa27a421386c5060e2ffc7d5896712ca22fc77987032619310e9958a41147a2dac51c444f948a27f44ea89e90d8a0a8c183844e96d71cb41188c7f0f9a1b2c4ff48998a3e3ef42ab85a5010a01ec5d891db0d09058e5288a490d8244242138a570c7229744ed868114f6506c4be83ed12522f5c65e8f772132310434e81630a2a2262427c51f16d60f2c96b9089109e1024081800e909f030430c861f0c3a147c42782b10f922a8c1ed865702fe0eb462182ff063237b2427c0ed0182461c00e84650c3e187415b8867006a205c86e8505109e009a86ec4051bb234740074c5798ae293a427c299098e1ecc40d8e07109d2dae30c91870a3e3ef42ab85a5257203245b54d47853a083c12f87b29a3b0af401a822915920d420dec32323a5) (ReplayFast.packedGroup 6 0x195a066c05112a62ad202dc0c102c61004207805108ca461c28f84d3019a1df447487850f06173c8de85d9006a016c3c5931f001e253c0e182fe819b134c0608163081e461c2328051043a147c10f85d9019a4704413931f1a2d03360b1821f0a9e17c42ec84d3272e0304200840f00a2461c10e84650a3e209c98f815b0762033401a845d08de004c4a784f900b6171c8f98bbd05ea44c210fc16309a64e5c23280c10802103c1f4918700a2087428f85cf0ba234dc06b8031006614048c28961203e253c9a28395109e28fc4d48b8b12ce25c49fe8b87169e213462b8b6700423e3407587b3001e0a4414f81c305f60c0410f89d913aa1afc6fe4b67881e4f024d4c40f189e156c7188e8b12ce25c49fe8b4f109a424c39587e92016386a427c84f14b92586060816309a64e5c87f44d382c6014428f895311d2134c2e7495380a249d20b1c9a900a2461c060821d0a3e058c2f891e912c22ec40d089530d1a192412b800f0f161e0c28087b28f171e2c01a496192c2058c2ec8b6700a211948c38de5104e1df47504ebf8b164362750ca3f1c0b4ff45c5cb8b0fa137965b381630bb225844d4918708ca030410e83b31a2f00d49fe8a3f0fa23a2c6278b8ba48e2e2c63f89d4989f072c8f9496182c647a42f891870182087428f8961176206844a98ea10c92003a4b0c0c10b32058c2ec8b67135201448c3821d08ca3a5c62780350766209c411877d0f42258402d4c4f8a02120423b8013086e016a5f5c14717bf36c42eb4b8b98fe313c4d14b6780a2134c0b14aa18a022faa4d4c05109c31e148e041778b323d6202dc9a900b5058e0288e0480b744240bb4051a30e030410e81630c3a187c01a80510f0a0f2c02d84e108164b5c844948d01d6009c14c8b8b1c35016e8c380c1043a058c30e861f006a014402d84e1a3d20a64060840f0f0a0ec487c81d30d720a3c22b82550f65087636f801c82ef276c4f78a4914a224444e1405b8c3a187c0b180350182014496b805500b6461c8ff81ce80a3058c06080510dd605dc15a898d010247a4756845a82ef461c060816300a21bac30e861f006a002c004846502ee17642f891e915422ec434681a7147e4fe4745417781821bac3c2800b0012147c0bb8fbd00fe509c5d884a50d1a009428192710359014630e861f02c600d43c280c10a3e014415a898d010247a42ae8ead053243e436f81d3043a2c5a233c1d31801014630e861f02c600d402891e90532002400587850182461c28f8ea121f20aec1d881cf0dbe49ec0e98b17184a0cac147855d1b56119a0e7c3b1039d087622f87b280a3058c30e861f006a3ef4026805125ca43e20bbc00b08ca03d484482bf075a0d4c6ec84a482c72a8c06081770802058c3c2800f043a0304200800f0c32147c81684e082ef05dc551445b83561a320bbc163181a03040bb91db176233f20bbc1630182298c30c8ded230e11940bb85d908b60abc1d882f906024ff46f2445b875a2d9a0bbc1631f7a030453186191bda147c0bb942719da07341f2800e82ef0eb415882f905fe0b54141835082c72a8c060816308021e140078177043b47a414c821d0762116a0bbc16301821004007861902ee13866f681cd8762073415c82fe82ef058c0608401001e0f2c2cc948d0f0a187423283ad045207345ef41638c3e187401a861d0182147c0b186eb23b646a43448c4b12a616648f48fbd1e12412c2ea84a5001a06b430e91e90a3e3ef478485d5094a00340bb82370f0a0ec49f241779e122e620b1c51f0182058c2df8177230e007430c91e908ca138451f8177053217643c289a90762146c0e393e51bda36ac10e82551b8a082400787b30f8a118c1f349a9a3fa4c0c7f689668a370c74009809a82ef47740bb44e19a2e058a0e7cdc525fd05de2e48c01039e003a0b1c7850c3a119406091870a3e155c0b181771f7a16640108061209604542ea84a5001a0f941ee8b99046e3c7427089db13de297488489a9060a3cba270c7850a3613841d887c905424f948fe8e312606259c5a78fed21261fa43968f3f13a92e2e130825f171525860098f7e88e3187430f80350f1e030428f864d153e2584028855b08b211c43594eb99dc6003a756c51923b13a862cc91d69d0f00c424f91509c0b0d0c0604de78de648ea6e2c3b12575213e42789dc9b6f1b6432289529b6313b41ee90a88687147c9a183429a57068c8344d1d91d249d268bc3ab263913864ec84e113d92bae7b68aeb0959310e8368d1c96cf0ac473b4a8987ba3812501c9f11c4a2772461ca590c66292a2e4c43307cd14ce31787c88463005423d41778046102c0b1c51f0aae40fc7de40c182c61ddc06082310a6612c40bb86470e7e172474187230e331a1c3d9827b206d05de8c38a8902c608c44038a5d0eee14cc4f780c10962147c52481770062360450185d90be247a42f689db277e36fc282897d0f6622d414e81f192aa270a0bbd1871512058c118880714ba1ddc29989ef018212c40f885d90be247a42f68dbf02ee127c38c872513b608447fa8395118505de0bb803483e3058c118853303e12a2611881630182461c3bb801d16ce280c62186470e7e17245638cd51b8a37fc6d893069407147c0188d810be247a42f68dbf1d7214143d9824f04b2095c5448a0298872d9c29981630eee08c40f885f123d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7341d8823f0dfe09944048a410a1a42c42ec872b08da003c15d82f91b8a0bfc18081b71fb218bc34d91f90ee60aa441d894c88df0144506420984120332233c5090f9a25945e980371dee003c5f683e908f1117630c80cd0f1e187c30e864d08ce074c35486b484131e3c4158c2a81eb42c44f140cd8c3a01443c280cd03ba369441686dd051209fc5a386b9098e117c60840cd8c322874066861900a203d41008209003a18146518a0d08ba1f443e6846f0d8e11c664689bb0a362682237cc8d0622269428d89be88bb259c4b2823717a628ec75b8a3d08522d3c28486391212010c20bc9e71482143485882a9219617948ad41b192ca28ec51e8639032f274c71289e681eb28fc30c8a1d032e082430c80cd003a1e142d4841701ea11bc22e87cd036247f222ec3ad05624c044b38a41147628f422e8a3888df03d430f861d23b6312c66a8c4316e5117635f8f10882f082430c80cd003a187c20b8e8b0fa20c04433851b2489105e0288605019a065c506896712ca2f4c7628b4f0a1228ec51e89d3148210a453d895919b21cd439982a705330a9454242098c32287402886050c3203341048201141a142414c87cd057f28ec36289fa853325945e9826393f6310451d4209947e082415883ad00a21864066801d0c3a18141318cf50fa20c04700829917020d441ac91db001e41b42e08e830ea6101c5d9429985064472131ccf50f9a09561aa821d93fe1b2c52242098c32033402886050412283450e89fb147a28ec28484270c722fdc4a44209947e187415f86190f0a08240d88e8a841301443028619019a33d20d8c2b7038e48520cbc3ad032e485a066c785019a1b5413140cd80a2186430281b11a1e033410e8c1f225a0ad407a8209147e074c93d8b17060210743e8823792ca2f4c7628a1c8413278c50b8363051e0c0493d40f58f0a0eb407a8b8116ea09ec83685030f6614642609088819b06c468780510c3a18643028299019a082452489bd13fa292c3688a310f9908261048a3f15c61f344b28bd304aa2872104ca151426278c50789b5142e0c441b18dce819b28e40288619075a2acc0e9911d060206c411b8319203e2dd41ad828f0f0a466c78e80cd0c3a0a6430f8e13147e082450e428f942a284c5078dcf142d082657185090562495430287cd12ce25945a78bd31d6e3b1404a841d041203d402f8b7500c20d6c5f683f5250d082692a91dd001e1aec1f382830b960d620d8c61d082e087460f912d00160afc0d881d307620aec96341b1983e1e1414d81c9039e0a3c104846307624f940d887b2851f1e146d581b3051e097c40d87b0857f002c02883ad01ea0afc559909b0125105e02886190c3e187470992550532105c22e83b11566501c7458a1d12ce25942848b4f0ab2230c501446593c2454c3198c9c88bb28544f18a0f139a394c4da4417875a0adc0e98d230c9e4b1a14cc6e10f25098e322916684ab3adc04a8237855e4b92110c6331c49073e37393108363095411b41979532170456540cd87b6105a060ca0d19322872028c0510eee03348da8051230e030410e819703621ddc8f485f11b7e00d4280849f113107063268c048363147c02880cd0eee36049cf8197819a31f402840cd8c3e187401a8051032e014489f861f0a3e0334060902d02ba461c028823f043a2ff43bb84650a6216a440d8df503620fa42078401001e020460c84710ab618bc23581c102021174075835b0baa1c4c9398def060228fc8fe87d112ce2e1c5a789e71476073c52087ef1472427c1259004839f47b48588a4a838336fc01382991c3506c628f8df5047e1864060855f131a46bca13912d151103360288aa3019a065e8f485bf032d033602880cd227d058e3d4827b0e45033630f80c100a2058c20081c102ba1194066838d0362147c0e7845d1d71073e8c380c100a2187c0b1840103822ff43bb851f1b7e009c4478e1b26fa003c2ad87c5009a073a0e0d1ff26ae420400741b197fa1ea414c888f004e003c9ab815d08b9058e028816323d216fc0cb8aa282c72a8c0b1913f00a1058e551881b08ca03341c6861f018201445fe877702c607046df8027111e08849be82630c8e4f940d8445d81d63ba20e0c051019a147c2af942700fe128475c41638a3e1ea414c888f08da009c007807f0abd033630f861d103a014202dc00b0f15014602d8051230e030410e851f019a47a40b1840f080215540e082af19da3ab45d4845d0efa23a43c18657237a460483c445d8182147c8e088270f664c7c2808034843f47f43e74163819a47a42f8805b230e030410e81631762116a0b1c1630182016c53180cd23d201448c3821d0a3e33b410f877d0f0a1e0c01a83b310461e8422e8ebf2145117623b847b0aa24fbc00a421f855e03048e08827076600d410f90f9010247cc62782e91a41087e2f8851f2312140453191e922a203dc0078db11542067c23d855127aa00520b1c0cd23d201440e040cd80b601448c380c1043a147c2e785d1019a103c69b803102c64e5c10f8ccb270a40ec1578ced02f20b8210fd3970a3e1744060902d0b9e34dc8c2901f09da23a42078c91251e47cc9a282af05d225720b1c51f00a2173c68e80cd8a3e016c060902d00a217442e79187043a2634606812b203e03343be87850f064b048d88b6b055e33b417f83e502fe) (q (ReplayFast.packedGroup 6 0x517c2c2481d8d961f3240dc0a72675201e0d580268f27157424087c30a3a148c3d090571f0d10960c382d0884310842128a748f1f1f1c293890105b51e368a58a4088d311a400c463f9f4218fc39d46419ed20a9439d864112111e2e28c923c8eab1b9487e472d91ce14fa38bccbf09491c4e1de83bf05262c92380c14d0c4d1aa642188e30a123adc2b38cf1000610ba066c0cd14b513f60138b591b1d132e28184fd0efe132c3d9462d8c623252313c627003a18b2350c50b0a12286a27ec43709fa11ea34dc19b0386082a348c30d054e018c16642c3970e42640c6874b169e18cc6968c6b1f2e0b0c1bd890910aa145c59e461f8c8a1b64342461d8a42148c00740d581120c9c2cd91e301a9171e30c868500660a042e387ae8c331a1427587b90b8f11ac74145c185620b748378089234d16fe61387971009134e18283730bba23fa248c6470e921a2c0d581a3236e12fc013446f92d23682227c2190e19112e3a289750f6110ee0d58686850b1b6c7bc42018e661cd442a41eb8762208a028c45f0d71007600e893700a107664a792b7086647120d8c3dd088501460288a3e81ef4a5480940f181e642a2028c1b10a4a0074078844b089e372c6cb80f700a22c8c89493b081d71d543d94051803a372c292846f096200c41428051086a13b421d84e722a2173c2eb91bd129e211460d80eb17621ecc346829f03f607ac17d40f7889e00740d880f11b96365c22585250b8211bc258839500a200c4142914909a62c8c8df8d51014e0bac24884e5040211ec00a80f70ba2176442291c90c061d7c09187b303fa0b8c70240f7802a035c9b0903b01ee3e343d981fd05c62e2c4b38b4f117e15640ec44d39b96365c29285c108de00c427691e488df00c42928972889f03c400e844e88db191436a86b2889703c400e8ac081e30a1400e803501e20ecc674420180a2169c93040f1803a0a140d88525006a08042258d97104611b42588797015e2c8c2c184d308de10c422c90a9129e1a34078890105fd134e0d8801d050a149401a80af164610742258d9708da1d8498084d3086242a4078800f256a47f45938a3a89a74c0451d8355164d11be8528bbb0d0911b600e81b1050a00d411c844b8a4a052c0a38bdf164508060d88525050a0074028934f040200d40798de1001a42a2100c01d158906c600e80510362112c23682010f0e207c2df84d288db112c0d88285003a11b4269878d093e3fd440f897b129e16fc2e087c30a5a49646eb846f0e561ea43d38dd3088e171c3e88967169e29042e5d0b113cd171e1808e31227241322e0c49f0f1a01447438a7f0bae21140758dbf236511be24f878d00621ca467b8fb9206e14b49eb846e8b7f127c3268adf123e37cc76c86b489a7007414281b11aae33a2237d3f3190511b60d8801d100d116e57e87d0889706c4142801d08960eac7fa887b0069112e0d88285003a0eac15b8ff51b7a4bb401a8a99093203cc2e9442b844e1c921f1c0e1067506c60d88a3e847f1df493a41b1943a112c1f1801d085612c4237805108da0a1428481b10fa21f34180845b09a628ec63f8c8d0d8e0abc018801d096228e4700925519da476c11f90750142264a11fc051047e06a442291c9222101e603c91cc88b71f44180845b09a60abc7008d57006a112417b923705f1134e3e88471860e274a22dc7d106024c042ac897d115e0a8422d803517160ecc8b5445b88b631fc646803513460ecc224445b806a32341d984491349105e51d8c7f147106c6237850908960f8c00e842b096211b44b3896d12ca06c45a7893517a60abc51d855908e200c446c85d9147a279c11f89590c7242c415589bb082e116c363842907d221d4380886488e32d3c2848285003a28f44f389590c7200d415583b3082e209c2148761203a1a8222dc4710f86476c2e885cf01d612445d8845b004d11c66768b010d1108fe157831723a647343e1823e8857287423783e3050a007422584710efa209c1ca83b3006a2b6c26985d9147a279c21589bb06c60c443e88dd112e21cac396884d14720ef43229225052235e435944d38efa134c22e826503a24954657947316a23a2a269c2850efa007441383b3006a2b6c4a7855912fa23ec5bd8c990fa21f34030830109a63a2c27091ef15c60c444de44e18ca22572269cadb129e209c1d98b9b24ca1f0c69391bc88e31af43e68967169e1b542ac444b88da2902215c827076610ac693936887c701442368285003a49d41d582b70ec2208c3ce877d0f0600d46f080f308e200341ac83e306fe112c0ba817b03061124574911d0b464c0418083170fa247f400a896d227a24d462f447983521a32238c0f3075e0d4a121c2430e623252236c01d24b9119e128823288930abc224445d839621c2224c0a50e2d10ae32881c519690d7e5068a7714710a1600e84e084cb19148c7423fa6c2174211bcae9034e009a104c35f107103363198948803b187c30e8035019a00746d2805103ba19343c7861f0c3a186414482851b5a40cc39486e322b1007630c8a1d00a2186422e80cd047e080400e8a3b04121f343e886c50d8e0c1c23884491395082602886050c32033411f845d040208242378a3b13ce14244b3896d12ca08dc5a7893517a6107421584291d6e025413286c70d2226ec48482a11b89099604a81cd08ce) (ReplayFast.packedGroup 6 0x1faa4a9c01107f9253601281ac928f063428b8908926f244c25c88510bd2092c85d491f8a22182471a8567079a123247fc3071e2923ce1c08e5c91cf181468948b9901e39c47ea404b8546144406e809700c63d6c02588b891c70a8c5af48dda00e18244c748998ea22a2a447c021044e470a43dc6f70fc9131e15791d282b305640c48a3487ff131c1ff825a90ef15fc0a68cd2902b01ac29e47f5a0ca2032382c39521e5050619382af19ae39f40a091268e070c9402a46a1802a1202320ca67087e072c36d8645196a11748cf800f057236248ce8c168c7f132417093d70aaa17f2287d2130ab5043628c81250ca61a2c26483d7102a009a01ecb4f1662142c7f287eb0a76093408684b710a2210400f886f11ba251c320803d00e20b14287863f121100f6001803d21811906598850b0a7612dc47a83f507d61cec2878071007a00ec484870524c5143e598853b096e143c32088328ba7000c01d92631e8a15be26d848c895f0c6c02a43ff8a0a009414f42738042180202ac05500b21b747738e4b18c60ffc257856f04e508261b0820884e718145218a41141a14344f3897d12ee0d8c47d8b29117a1c0c2d48273143a0304653806115760d7c3b09147055e2fcc9aa8d4b05ba09748e486a10ba62574270800910f509ce47d839b141a164430f87bb0f7e2aec5bb833504e64c82381ca0d1c4e28ac2c8850b0c3d15be25783ff18c6392c77388291c4e1644520856f141912be1ff8a0d095e318c7738e4b00aa29045218a1d182a2ebc2b7c05914720ffc7738055105215bc5158a3d0a1634b45d0861e8adf1b741e8864d0ade41ea257cc631482016402a8e4b07fe1c0c8a384ae8fe3448c48144af8ac628e45218a0d274a0d7c8af8ca713ce23dc47d88291652233c5b8897d145620442d987eb0fea12bc62247038ac6016463183ff0dba3b9c72580550b4229045218a0d055e457c4f387030fe225f447d8bd701823adc0308095251e25723f8c05914721b7402a87eb1a5a1cac51e90270c9a1dd482c8ec918091c0e32881d1227622321ffc70321e2256c00b8ee70b1a1b743f08c631c960164157929121fa072c932809b1eba0e543e1864d0c9e083404a901f02960ffc3d183b506ae1ae41ad841d24fa2f7c71387f08e073b9c2c686dd18c6392c02a80590e06389c5218a41143a28ac288915f13ce21dc4818bd7169e23d44c587ef0b6a40041ad80d7072a2dd243bc511055e257c8038567012a10745b08c8f0752003c4ae864f0a42399c2a983e68e070164381864f21e91c0e28f895f22fa003a02ac05906360abc381805512be47745e3887690f71ad435981d11e3521de18d80590e0601544af91dd0dba2edc2c6895b21e2392c1578e27143a290c43b913b03a2003c29087c890ef0abc18d90e516c20744007809512ba0184434887716522f4c406856d0ec210746f44869937626841878d7a80ab0c6c38190f112b6005c36e8bb70b1a318c72582af0bb2016494890fd0396499404d8ad922d20e540a5864d23ba025402a83b504664a648a783570d72389c1ad841d0fe31fc451e8e4113122d3c6358a388fe3289c8f88b0d0ad91c0e18d8c631c960abc36e8bb70bb201643c687030b2a451c43487f121fa4994350805523b921a63e1852b24aa074491a47f18f1a20a4157831b176e51f406182fb16c21fc40e9814707691fc63c68829055e0c6c2ec82fb16c2074c6b885d08e070c6c631878d1052392c15786dd176e176402c8d4b26aa1a843f887030aea186c76982fa8fe3176418d82af18c61e344148d4b26aa1742381c2af063637dc6b890e516c20744634800b1bd91a8693285d10baa15d4277870088ab23cc22a461f941a0d7c29d4545856220bc830838110022e149eb81191ecd14b676a801d056b15143508a0882b328141fa8a4a80b3016436e831b1c01016632286dd00b2002c2968bb706360abc87e82b510d2099482b843f07aa10f40e985a100321a1401a815917610ad615a80590f2e21ea2a2c6a11b2514b615a80590c8a1b7466a8f4b0812148401386851a7202243ed855f0a3234a215ac6dd1af9016636e8d7d111e191436e800f056a1bc466a882f0f92306402980590a5a2ec40138685081a0ad45db831b0b420b743818ec9072114b64478545105e1b74322800f18320ad43e4852d111e017402c80530de2187c44c86b10e061fc46304703864e451c89387028fe317ec322815d024e0b4c79392830b41187e20e882f0dba19140078c19056a1f24296878d111e20b4713805900a6141c0188443176e0c6c5b0845905ba0e5430f835b0e56290c408898b13122f5c5a785670fe2289a463c033053d226635a8cb5252d223e322800f0a5233fa43dc7750c8a1b7434288e90f021dfc7bc8cd50806101c01a8019004e2edc18d82af22fe21ec44788c7015e053c5b0487b814a22622a2c46d0efe191436e86b7226e21ec3be876107a233545218bb7063635f40e88c630f2e1a1447485450806101c4478019004e056605281591133020c065454587d2290450e800f01523b245b09451131623ec2a28a0d194e176499e914a8a8b15142a993ca911f339420185a090f7326c3cb8f78827b3df48a18352823b047409e815a90e317648334865857a322a427d325004d21162c6851d1e9e2bb2045c51d0aba022c026800b15da))) (q (ReplayFast.packedGroup 6 0x16c404942e80b72dbc417805124721f8402d87df03b216742c881b5060241843ac87410e5607ec1928d55053e017c98085c713ce274c4dd891114750c964ef8a4d14b627cc3198324830b0614319804913d907660da882f0fbe2dbc02d8051247241843a0872b03f638fc0ec42e593620a8c4d741d988d616820dac82f0fbe1f845b7805b00a2200c1ad923920c21d0439581fb198a16342cb81d9289e06d20eccb6f105e01443f0805b10061f7c2cb830119661d0439581fb147207644dd923913a641844f3819310060d6c6998b2d05c9076631793010c66296c6aa877d03b22d02172c911032619bc61683e9140e27fc2af8d550efa2d043e181d99f160ffa0dac8091c4e2044180898b131222fc4e98a39036a27ec36789ba836b22d44948f7522a606340ca8acd05460cdc4fd898d07e60fb406c40cd938226cc99389b680a3016c3ac882f00a21e6c066882104fe34ec14f40cd905e34ec066805b0eb201445c284af053e09fc13d9045285d061676f89d480a320bc3f0831f00a1047e410814f103d0146172882f0fc207ec02d8051023e35740c281b52072076411ac0350c4e1e1456a41d98eb235d4404852d0e824c041808b8502322a6428c85d90e562e641d98ac5104218143b0879903b208d42e3c9d5064a27a211ac9e7002a14b411a832513b226bc4e886c31862344c492841d106a37e2192c2a3131d08d64e78911136d07669808a2f149e27ac8ba8c31116106d6417811f1aba1f7c3f0805b0eb235d473741859baa2b0208fc051019b016c3a081fb26020b9441787df0eb235d454c85d90e5638fc066859113a6047c51c82b5147626ec7138cc9124a2bdc5e988cf115a43a415282a7143a159c2b48f85217204c42da899e823f277c4e38a4d14aa24ac66840cd96ba03343df8a39147a28ac4fd8aef141903360668a3913a626ec4fd8c171341033699881df13d6278461989e280a30b9441787e100b62e1408c87590e8214642e38bf700b61d043ac8519170a046441787e10b8e38fc17287df0246047c6ba8a9903f61d5c30c85a100a2017e6aa877d1682301c01a814f104101462d082b5036a389c312933100a2017c219845f08b21edc60892990d561ac411a815103b20614054c0a9001d017e7cd80cd1c121ae46f487c31bbe0bb402f40cd8f324a648e2815121160bb435b4051872a0ba402887610f32033420e91c521161ada066c325019a28a2192c32522c9014602887b68c3307ec3a0872b08d5171e15b835307520d5c7e982e92532060c35a446b8b2228f44e989bb13f628e494489e6864b2c3c75e42e5905e35f2046c32505b9016e02d882f0ffe200409287e10fbe11ac01382590f723fec2cb845f1946007404686b705ca1f24647925480b720bc3ff8801024a1f0c3ef846b004e3e0c12c87b90f6213ac7fd8597211a117c651801d011a0f4494c878123ba3c8402d446b905e049401285f7098a1f2c5a18c9b071507ee41786e90ea211ac3f087ff1002049412c8027099213146a681fb0f9511ae3a886e9105e1ee43ef87ff10024c540928ffb004e11ac12e8d4c8b0318642e3868689ef1644371843914f213dc2c04ce5801e00d491284031d95312e3758c4a99af10243454cd3935233c2665c63d121205ac34e4cb78c1238a265ac0831df925ce006864b26c9028605091db12e6003a651c7ff1cea20022e3c5c704ae0a7a64ec64519e5322e14f87b292c3020c18c82dc8c7f18fc402449192c21d1c82f8b1315ea0494248407d80fa003a21dc75d0875308661087ca9907115c97448dd812a2372631c4f70c4d318640382da98bf191c39f8e6a98af1b9498c4c4f89e6053401a40bf863a4aba05ec00d0ca248d203ac67b0abd00e605e80bf007201d2621cc151959260e4c187ea98570ac41ab4c1f8f861c8c278872689831f0c29385250e461ca426084a2982f20a45068a2b0a162cda60ac5290a4e003a5fec37321752fce1d38fdc978f488441785f720c12ef601893ae94fb29f49324b0d961a43525a1c82916de17ea344cb971046489c71140c38be2077203fc07f001d013670082af17e62d0c83a80c3009a309485391db08121a225a1c645181e4744343452b8a562d0a5d9c22f1f952ebe3b783a1101d148e2918521001e1f0c2078de6975310cc5d0c40108ed16062c288770b012d96343868503562d9212fc25f035d2d9e36d8b6697171f1c82347118c9a13048d2871097034ab435d8b6b17212dce2c485830872169a5b5c14f1a812d9e32291d28e231c443594b5f8ac2157c28e85a4964b1dd432687430f6612ec39040e781ce1752591c5dd14312c060e586e115b52bf62778e1924ae2b7a576c4371c112b6e3268f50959726744db89f714122cdc50f4ab58c9a383a559c6210c4610e40e7803495470c6473e4aa192ca2ca44b388f521292a268008b0d200d29fe57a867919d929de1d883b3189e00d2531c0131d26029c65b81432289190622e86410396299c572814b05f610fc4a74a358c123722501d1e926f526a640682791021264e3048fea931f14b445688b111830b041ae82c911824ee4979498d9372255451648c19182283a4bfcd750a9648ba4bdc0ff02ba049a4b9d0ab0d0925a61588381245a36724b0c2b1070220044018b1316b21d7408c93d7034625fa4afd23507be1ada4adc5e50e66) (q (ReplayFast.packedGroup 6 0x1e6e72a8eb88f0338c4a388dd08ebb147c250840914051d562848be10fa11c0e8248bc48da714245b846b18a1234043e84425900a1a341ad84248103048c6ba85ef010209444b446ab8f8a0bec0bf90748283029c19080192566050499d45bd810e37ea234c59b0fc9034628e80a706420adc53480d108d22f722bfc0d307062a5c73240d3900617e456740d185f2034c06885bd010a056a20ccbad05910aee19080a705761f1c5f78c1485770c842ca8e9314d211042bf814f05761f1420c457f930e15fa15dc59514d21104749814f08322b9415c82bb170115fe956857f1b1117fe28f91e90aae156c96b840b0bfd1a26043813e8c33165c79945c7863e21ea2bcca3b0a8b247452144d58b1a492a194ca1d288e274c1618930817f36846408605083a493a052c703014a02fc0e4c5450b2e005c2c686e50d1106ce94c86b8817f166c1948fd0814b07740d9832912ae06cc19481dd0dca007426a80bf039202945cd83b50b8d072637280330392468435c864f18ae110a05fc1b303ba007426a87812532029619486e5003a072c11580a5017e29f46b88bea89ef13dc5c941b383ba15e430c85250dca0c7c36992c3002e3d740d98c228d130c7c0e58f5d184602f40d9c257036518660258579003a135451c8a410ab225f451e8633141a28742848bf7115d171e3e28d8a8af31c0c0ee4545863e3f42260c1cb0d7111ae21f8de888a3048412e82d907150fb63248d22864b48746ba875d20c50c263748d2e85cb0b9460a87c706420c245fc80188613165428e85290642206a173d14b216630ea172c51d0a4a012c3c689d3134228345158a41187601b4859422b8f8e1f0c3aa41fb9cda177c54e887883b7076c92f899483b70c1418789ae83b3188455f41bf982a08ac260411f982a1f1c08f86891ec606fc8ca803503a2404a0dfc5290a4e15e431188172871047e60a811f103206d68c084411921047e5cb918080bf0714585405b890e486a028c64d204a1e1c692814f15fa189a025c05b105e012c0288b8f0b1a2832028c11f105e012c5f4805b00be014437a86dd0dee07ec192858d0a3a1f8c173808a8263077c4d8411f80b6047a025c05b0096047e0da8a0c8097279c02d8a0d00be076402886dd0dee07ec098804b145a26e451788e313a1012e0ed8131105e393402f80510dba1bdc35e81fb08d6047c52289bf134a520c4eb801103260c2445b88bb06ba0a8c42487c1009647ec88f8637042a0a4c0df411f83f6014437b86dd00be076c098846b105e1af4172811f046a2b043028c4111a628e431889d30546234208fc427023e0ecc3b08777158a4c0447342e580a21bdc09881de856b109c6888c4083b7016c02f80510dea1b7437b81fb105e27d492183ec826320bc921405b826201444178d550d5604c4417845103b60b946ae853100be014437a86dd0dee1af40fd86050b422e3c15a805a88a3076c17281311aba14c402f80510dea1b7437b86bd03f620bc2a2861900b620941d5860510421d8457041db826220bc22882e502623574298805f00a21b7437b81fb105e171c30c81db08d518660ec80510dba07ec417862f2602391c3a087771cf61c820edcd550d7a186421386b10ec2207c302894903b6275415189e88d631af468a86050d5735647f9461993ae29144df89eb060632ea2e3c1310a6220bc5e69239064e35740ec80510dee0abc6aa87fd053e328c26287b50f0608d46b1844888a3209419082b707560be40a6926a85cb014437a89fa8263014437a89fb03b228ac298813100a21b7437b81fb105e0b94228831b171e0abc88b92b3170605e40b98afb0ae21f22228c2e5026214c402886f5105e16845c742e580a21b74417813117ce0b9402f81d90d7a389c5218a3b143a18c42138a9b1326176482f8a3c85cb07ec51c413183f628e4417813117d2017c0ec80510dba1bdc22882e51372274459b899e88a3275c4df8b3713490b9602886f71376017c417813117d2274c1fa8b370326238c7228997125a418442585d91a9d04c602f81d900a21b7437b81fb05ca04c452142e5945a286c4dc8a2f13a20fd40c98e45124a389c842413180a21b7402f81d90dea1bdc0fd882f05ca418471385d914720fd429d88f711fa2f4c555861908a22a6c09880b31a6911465108cc7139d04c61fa853b11ee233c7a28bd31652108c8038eeb0262334a172c0510dba017c37b86bd03f611ac304933103b6275c4df8b4d13d50ad656e85311882240c45981db13aa27a44d182a3060a23020edcc41120e24d45fa8903170e109c1fa86310b8e2e742288af303b60b9202fc0510dba076435581fb0dee0ad4283882f17d21ac402f831b055e445c9598ca517051ac60ec86ab105e0ad45f486b100a21bd43dc81fb0f6e1bdc3cd87bf0f761af418481930ffe2bcc5968cc08fff1aac50647b993f2142c4fa47b7945a142c507479b9372142c4da46b19336142c4cf46ab8d561634283882f03f6014436e86f51c9a2e3c04581b50fc60b9e42282e7184e1f246b990828d57076450e8511145518664d989b7188226fa2e3c631241d11ae50f89e5139e26dc4718a2087db27f44e589e11366238c4ff4325941e278c4da8a1111c627320ecc0510dba20bc66281dc836b20bc5e38c2680bf274428589cc80b72b2c4e74051905e0144830923916de) (ReplayFast.packedGroup 6 0x30d442f4793a06e00cc81e440d8c8e3b6c3a391ab0d0a40f42068403006640dc577413d856e1e4c2408f090a0204f40ad92a2961716447994afd8a42156c2ab80851502487a579c06114c52b9e69182b71be218741178aef183e2b9a577c7230e4e13c42514ae79bb22b969528350899b009426687ca95c329dc18f80e91b152b3e567918a95bb29dc94847f18fe23b12567c597258a103c30e8173181d2b3619084689597503c16e49cf8a3a16346a289cf0ab92ace5598cea957f193c328940e8e5b10746da4327970e2cc4396866c81ab0c9c06a4ab5856e42f428f8d231dc64eac9b3815b0baa3e4401a93951a352abe36b8e6095571dd43914aa3917e2d3c1b188a10b5e0cea54eca9d012617442ea84ef00692a760798aae86f30de46dc8f7295331b1c4ac8c9691730c0c149839d0ed622e254bc92b10ba3f247a34a7d9e1204f2000c073000245c253cce1f22de1eca537d0491959298e157912a945f28bc31fcd75070e18fa517c835145e2d6404483890abe1a0c20485d2945f298c5178b690ad7192c2b54a63906a157c517c411261518fe2fc8d7516b206ac31f82e10f8a335c937463f9aea06ac2fc8b590aaa28ba03ac325056201d46ba85ef0fee06ac31f82e1145f1a2c919856a80eb0ac441a8bb516b21d6c04493ad00ea1f22516c1df1052279a50dd26f0f91280e326929c93f3017464349f3851a4f8a372c6e5173522ee32682b71a46409c30e9071045e39cc952803525c63622438c64f01591c1615781b91262262463c870520190b963c18ee481a300440684131970e2d3c33487eb07d221c2068c931117503362cd83211c9a43c43f29371105a1bdc00c80d513a6166c19087e50d7a252c53d897d197a03345238a45149a4ca464082e5199d033653d897d197a166c19087e50d7a0f0c4df8131138e034406649df8a22182c04c856893a3177401e468986461a22218c4311741273e26490828d3b1a7413b8698939b0e7c53749cb86323e3a4dcc58d06420c6c04549af829245024cac50b1711264e39a8da1201a3d9464043f58a160fd4807498fa552354a35dcc91015a0bd432786ba89831b8426042ef8f8a0bba4c3c1d324023c724bdc7d1165641024b4d2991ac1118e414851f2151073e0e591f501d21b7c6c59265029600d494c827f0136073c23187b289d71ec4275879492c320b40ef47e3905a1f8a4adc61321a10356043859b01aa04fa4abc957028a00224abd459028a002a3b6cbb90eda3f6a4a4d13b05ed24b63e68b5119b124ae307839f102124861b98fe4923b01b417340519e0601423cdc64d0f35244618d82af05ee2bec0a59196920f0abc96187c90c9e503a480c14b011d239e6fa940e91cb166c44b48d182e606b2460c6e30a4a13da45dd2db07f905062ca8140908b02b442248b79b42262c5eb8cbd0ada2f8c5bf478b898e4734700856b8c92503a069c0d30f16417a1fec4270a222394481856b160e02641fe4137831a04dc7b4487b9f2e43b2425c4e304da21722e9d26f05c100ae28585b50b66174c06f802b091920d670b81a30c3920be03093c890371f444b38b4f0bca34f43584817a196256c4288c451f92203a3ffcfc52732214a3fec39f1afd00f6598803d1fc51eb618586cd1b0e19b497b8e99049a41422c9c31d0b26298a3c7c2a700ce0b3209bc7bb0f7e04da3c3c64f0ca230923a4c58b2351038e05480e327911c4e0e8867d8c3a1f22314c30f0e250aee75a8d8482830aec0a041fb80d607ea1b2c77b06c9176e4a792028b0f1a3c33e457197ee30e2294d26f18d10a061828bfc83831e1c0e041638502058a1c6c2b917f10d3e077905485bf0abc4b042078eea2ad2102cc151cbd065e1a7904882b70adc5f940ff855e2a8a07cc787197103a695b894e801f03a400740e381c6003a077c0ef001d02b6056800e80ef01dc007407b80f6003a02ec05d001d015e02b800e80a7014c007404f809e003a01bc037001d002e00580f88013002407c40b1801203fa047c009016101e604780790c4618845c8815a80f3023c03c87ad02b7261c0ad40cf938a2c0c502407980f231d4157808f006200cc067843522524a6c6728d6b03520752067c08f019e02b40add1db19d9033e03c803118ea0abc0478583251a41d47af85a680f30abc0478aa3014e446c1d983b124ee354c946862903aa01e4007408f8f861f1c28e8529182a149c10382fb05f2073448083ab2302354c0478b8b0f1e02441c68ac12455024621a85930b0d023e60a87c7040e0bec0bd82f92302023c16f83b30a5200741d580ff0386074428e85070ae202440ad81970196033c2c98018832f28f451f81db040a1f4431c819712c90b7e3a48c1e811f1f1c10382f9076614a400e83ab05f630540e68d532302149c480851d0f86008c16f82db071a10d42c38593011e25ec56085fa871b2b9c209868b0f4a076216fc7c7040e0bec60a81cd1aa60be48c083ab0a52149c480812105be2b041c645719bc60b92103cc150a521f1c00e80af040e0eac88e817b23c205f2103c207182a14740538c7513ce029c28e89a1141a274c1518f0e840f15c460a851d014e31d451f892105c908164eb8a511422269491f8f4113d506760ce8205040e1bcc00b43f18a16176c1f88d028f8300cc017862718f91ee660c91908f6f4b84508475d8eba)))) (q (q (ReplayFast.packedGroup 6 0x1fc448187f587de1fd2349c6310c1217743498429161e12344c185b30e7223544c08c4491171b245e4483395c638e44de47b793862924528931714ad02c60a380b08ebb0bec48082f6811f2bec87283b3011d1d1e8c082f688ef1be423b4707a4d2009a37dd29925091a9e410881f2696354a1c6c31d0719197e3a98dc68c83162c795463b83522bd434645d39de2069c6ba45cd8c96192459b427f8dbe304413f8b568b5f0abc0e59291062e4a3c89d878705b914d652987b724a51356117822701de039424b802688a700c4572444b8bca38da21dc6f7169510362c5840f0a4634e21f1c7c3182a05cc34343a18f86257a1b4c63f0abe10442048f830ba50cee2b5855e866b000459d430d801e009a185c3170de61e2a181c1cb25224a3c3708a7722363f7c05e864f1f750b3e88a819b0c39013618d804d176d09ee200855684371b647248acf0f2e222a10bc73f123105be76d816f08761d1c34291ab081a12f49c58d75261505be2e6893e82671c8c3d8844b04f60a7a070c0010616325a039c64d1f49018e03185e30bc22162031c7ef0fd60ddc39b8858807f4ecc1ee879707aa1a9a000c23514862d3c88783690fde12e4000824b117e0a8c1cd8453178205940838859108221444a28917007e242466686fa807f092c32f87070e75001ea2c8588800322cc1518369059e34cc45f8b4f221e1fbc25c810f00021964003803f1082414c442886f00c60c344848707066a0cec099803b04360382031c2350132297c5a783690fde443c25c88b305460b3c0008659021e00fc8298851000e1cac6998301117e0e6c1818453178238ec4e182170076294489986ed1066073c3208645078a48d201fc8b318a20a8c45f8b4f1e1608d404c839b14bd001e00088b305460da41678b4f0fde043c8878d33013222fc19685070a6a00fc003823b0e6a0904785833b026616bc070888310da01cc1868a57142a28cc323875c800f00fc29a810f097221044378062800322cc1518369059e2d3c3f7810f1a66000429a803f000e018e1828072800f2d3c1b487ef221e12e411a88bf054621ac437887f10823dac1208f0b149a0cec1d185af01c1000645982a306d20b3c5a787ef021e443c25c8d3301322424000830d00c629247d0898480030a8c4848b4f221e252c37f88b306d20b3c3f7810f097234cc11a8099117e0b040008a49149a414c18582411e1638bc580833b148a00ec31e863b107e001c442886f114e05bc10dcfe500e500065a783690fde043c88784b9117e0a8c7b58f6910822164442886f114e000410d85dd169e33641b487ef221e22fc151853500ce2424070813309a905be1d083a302de0f8a26ac453178213540b748b78c8e2a323f9c40f0a46157a11acb4f06d21fbc11a8a39221e12e439588b3054616042f187f315f2061c125885520a63aa451d89591546085c28b47f381320c1c51f4581803a28aa11ac01d145602645a78369221e1fbc7b584b9147e178c42a88b306d20a8c1838c5120a2251a04cc0990b022d3c887894b117e11a439583690fde1764416924117b61ddc4108395029e114c1088725231a13bc833823488d31fcc5a787e708d1026604c8a428b0316043f9c099171d160604c8a43116e22cc5a7836905460b0419686e9105a4ed43f08e3f06022be40c38c5f0ae228ac4dd8a3d134216348ef8c55143a14442c0872b0fe617847478eec8b0316043178908916f1ba404c8d2f148515b621388b689ab00a407044698f1a30ea04cc8bf169e0a8c53d839b18761cac2298bc1042211a432c894b1272246404c8a1103ba18c45dc8a0a81330a8c5a78c3b14f61cac45f839b08a608442348659129624e45e0810709723c2c04c85a9167902665a78c3b14f61cac45f839b08a608442348659129624645e080990cb222cc15182c1065a26345e391748133026437b84d481331bdc1518b4f187629ec39588bf0736114c10884690cb2252c48c8bc1020e12e478588091c4e2874714898b17ae32f4566924d147627ec21386c121aa18c434e856d1a3e267c04c885292732d3c1b485311fca28ac0ee89198c9a2aaa234cb4f187622fc1cd8bc1020e29ec25c872b05463c2c45983690fce11a457c82cb10b2061c4a2873b0dfe252c75489190a6214d40ee8e3b0f6d24665a78a7b054622fc1cd8f0b187612e45e0810710b2251439d84530e0e007c48c86fb969e30ec45f839b1782041c53d84b9054624242d785e888d32d3c53d872b18760b04180830314ce11a44da81db137a166c8824469969e30ec53d872b14ce0c1418088bf07362f0408384b908a60a8c78583690fce1bdc49c8bdd0df611a4507878d146e077249cc8591336268c49c894510a23bd439d82171e7a1c1c63988ae94cf0c1418087e70a622f8c4d0878d1472077479b8641146f299c22e8aaf07aa28da5f1c30313752f862cd85c6978f18c45dcc5af12112eb62f1912e974330547674b978802225c2ae4b93863e01643c581dc971f00745214b8386c644ba5c0c31313592dbe92a936f079617525b4c7c7216e305226cc08916b110b621684d909be16ca5a8c637055222b25a6c84110aa221441d83c91f85039e92a81250242039c25093c89687522c9e782f8966f01ec2ae4b2d801a195457749938e66264a595c25d0242009a3b7d0e90ede0e748434b0f8e6e) (q (ReplayFast.packedGroup 6 0x26618f80d10fce007437b8a43008a279c1cd83630c0a147c886924d002e026c0f08ee305261f143238653280202644e98ad9181a503c1c8903481331bdc886801713ce007452182c1013219cc4c48745053a203c1078761206e351c8b9872485273b8c4f3801d148618143e493b3055e14ac25089d301ae382c3b08ea483c31bdc886924d002e147c00e8a43147a08341498a3b201a26245a7800118d60782149c31f0dee308c3d186e4841b28f41068a3b0c8a0292106c6f7003a290c3028763201a2624000916d03c3274c5c98a38808b007452180d10c0a20a4073851f03c228f415b8d23008a1e7494c8acd041a0a4c64f831f18e205fc17c84f1072a175c2e7931326ce17644bb86491a5a28e2149c60501a220a40f080450f3a2b3410680e72532147c69189bb002a1aac3ed831b13a60f3c149420d9052147c073901f232e175c2788462808b20a428f8d2301a207840738329041a1f5c3ec87a5008a1b74374855d0d5603344a1420d81a220a40f083291376147c3028acd002a0e5c3ed831b13a60a4c2ff8021172e0f3c97a820d26ce42a21e7ca3b08fa28e44a593348527274c4dd829314790e5e4148acd003a290c0f083290a3e348c3f2839702fe1d721cbc2b70a3e18141cb8bdf1852175c98385d9097e15441f28f7d27920df41ca82f513a61ae461d931312ed0e5e15b901f26ce193c83a43299052147c69182b7147a039c00e8a430c0a1bdc18f910d249a31c400b8329203e327c93282f902fe0e541a0834d26ce4c4c4a28e5112ee481451c43298a3e175c98384e51a8d078628f80e70c0a0f3c90385650e8a089c97c81978e4a4d9c24f815b0069034630280d103c228f45ed8e270652279c41487df0b2e065a194c1e1147a03443028bdb1afa4e9a0f0cd3b13761bfc0688d7d06521f7c2cb89d303c20a4e4fd839705250ff6324936726590e5e00e8a4313f6147c4dd8605143a077c4f382b70f92040c322864914761b249b38427260e3f047b842939472252c36783c283c303446be86051c4e2094a3889e714560ca469d8e4d03b602641518a1d0c16181c0f08d33083222c445a85ad0bc622f44be833721620e5c42e873283c31f7c2cb89fb137639344d08011143a23245158e271afa076c3f0819314723e541ca918105d20ef43c1829303c209941fe8a3a865303446be8d3b0c0a0ca4713914b104a51cc4be88b51c7e15c2194c01d1459034635e860501a21b7437a86e9065207ae411881f075e1e0c0f54329947628e431886051c4e290c4148531032e28f42bc832906361c120cbc0e70a3e0f3c2b292070e8a089c97c81970e4a4fa48b993a881a318140688e270dba12c2068c9e70dba28ec00e8a2b06c6287435e860517b61bd437b86e9147a27ec4dd8a3918d6161c5a7835f01a203344d0486593f62e3451d454b95c601843e1854b0d1620140c3835b05e70bcc3e740fd8bee35d42f7922101fa21922e6c40f19fa1f0c2e64b2d8bee35d42f7822516592ff63e1855a89031be4281848090b30c747dd82fa8d130e6c83e443780260c8c65a868884af2164455420d886e140423f420b8416095c1064bf986ea43ac6e84bf38bb21ac213fc6df0efa09fc12d42e5905a0cb40a682e4935f045c0ad42058b2e0adc6f8851d00e6176c7718435040a02b4315802f075226ba5f7c51d0b1a419c69c860097d710241d093b297d3246c8b148679cf229ca172c9e71c2a0b9440f414d87563cc4433814d135d2f8e39f86ed0e4213943d74bdd806600bc31348cd80ca40ba091c12307120b7243bc8cd19d62c5436f877f10ed1d7615c875c97b3253c056907488fb103c23e848109ce428c7c391a887ff20b456a83ff09d2096a5eac2b1045e19f2555caab09192f265e4840913712f2628e89b918da21125e3c5f71aea1fec83545d38de617e45ac85d2978318742af497f92fe18725dcc51d19d92e3e0198783191509ce012827293970abc4e54b6fa81e156a394c64d0e512bd60438caf0632468c30e47298f121ca20f5c62703d600d2571c5610aba35d4919861c959f021c19191e72059172632785c8955f1f1c1674aab91da29ca1d0c61d0a3a07441d04aa3887e398a463c7cb1ff6231c28240bd817a187233bc4110ced11763b0845c8d9327ec3648a3a817b071405e42ed929e0bb49e44a9d883a11b2546c6ed0f170c5c3c54a6788a21a2a52fcbf12532459c01a4a378dd63bc2519c5990ac1282e32a8726937b4d9c5b7499f8c92192c9ce4985856e261401a465f83520c5c32f906e8cef1d4c34642618a3e34645ef924e81cf267c073851f0cee12843298e6923d2089c9e682611f45267e073800d01e6263601782b7130b0ea459f4983987a053a497d1fd1a11053e4a587ea81cf03cc073930720920ea47be40f194be29344978a5481cf03c4824851f029e053473b80e71cd103c628f9049006203c40a78e771cd2129401180f306b20d3c0bd8dc30a3e03cc96b855f029a053c4c182d505f9260e28f80f325ae155c2af814d029e446406482fc92bf29746358a4881cf03cc1a98f7d09322b440738026928f040c381834e928b192432593e8927f08bc92d40ab81564f22399c7350e66214249cc51f1539246681190cb10a1240601e89028fe336bc508469397b218242ee9041102236844d4892b108623bc3498bd51d8a) (ReplayFast.packedGroup 6 0x1e067f4883c8e0b0c645b693471fcd1bc657e807a8db30adc57280a5814a0d6235dc15716f1145628a890889ab423c577430d845a089c26a803509263edc18646a18e6e20e2349c6310eda1ffa21bc599086e2b3a27bc6f3035213dc26344d38352134c8e6461f814a0d422c8c3ab0b21151e3e8896516e2206c42942b9857a4af210dc6450572086c07487c88a333c2459583568687181471391e906850ae636c8645081e146415782b91d09146632287c90437151c291840f1b6e1b64607861f11a2360c48d87c70c8a2e9c39586930ea2086c60086a10ac214640ef8ae513de1e044f846a18b320caa2a3c523081e36dc36c8c0f0c3e23448c58645174e151c2078bb10f32021435046938db219144a4840f1b6e1b6460781cb03a2234431ec61d195d18b617a913a8c3f103c30e81a3181d173630e85570ab6102c03f802689bb18745b743a5805a0e92109c9090556084a02bd125104e1c8c1a4851d0e461c84889818120fe102402b8588883318c45ce869d10790ffe61d8ba306e6106479a82d10f7e0a942da85b319b6041426e83fe8b430abc54f45958b3217322c9c79f15810eb61d783ad006a1e0c3a08ac109de1c9419f88008b231e0c631870102920adc95590bf05fd15065a0877d16ae130427991808a4f191410b877514f1144e18a8eb089ef267c96744e1934a12144ff41ad8c961f1448d81ad128a09ca212c55f00c21092269c083133e2ba2242c593071a3052234c6bf21423f8431644558b163bba0eec1dd220603321ffcc3b12ee233c408839f13520dcc30388611102145c2da803b07fd0b9e53e855b05ce15721ffcfcd054e037a182c1a71de10b9e264860102322ac211ec2c10b8e077a05fc931131202fa0fdc23d10a1054e0a9839f190907ae1b9897d131630ec3f681b50bc61cca0dac92b1ea621720d8c6090c622bdc5e988cf0a2643a46cf90b90b6610a4555416d997e06c20afc6510c9e4e74270414d8e4645bc3da4141919e3d12060cd5f03b2350a033c1b50882305435d8588807700ec08280de80b330545e2404d809a14c437a80590b22330c928806709ee0774460843920b9019e02680590b221bd42e389bb19860c6c4e983211572268492887df0a6228ac8a5850b124225f447d88b50a820a041f4818703263e245d58a3880b3019c521882d0a6201640ee8a2b143a013437a90390fc2268418d81eb13a62fdc2694067809a1bd4293880900b228ec0338545143a14c40ee914b14564e9404c89a122be24744f389d305620c6c060869320024eec51c83950c8e1cfc3788fd921c903064c5898917ae2e2434a8ec480cf016429881dd009a4e844d08531229628ac04c8a1d123a336c82089d306b6262c47d8af30181016602686f500b2290c4168b4700ce117c570827e80cf20b43be8e4b162e0ba4410405980b228ac29893a50132287425789d3123a019a02cc531013200744148a43095e279c0af89d2809b14c402689d30282268455c814d148605b4414805882db14c41738a2a829b0c1400e882d14562cd44f3882507562d5c0a6414182da20b467d853102da050400e914b105a27ec51c848514761b7471f41e58dba0ffa0a0c82d0b2a3e7c0a0416d816614c4521816d0b2a171c0a0416d809a274c2988a1d01324e94033882913ce057e2348e3c80cf0dcc2988a2b22960b9c77d89d119b6019c1cf839d12063b84678900680b305b44f3404d83f601640fd8e0303f614c40ee8a2b0dd2142c8a58a3b13f6290c0af89a1063601345988b4f11ea2e248638fe30a761fac86587ef114218f4032824d1699013618d82af0a6207745158455134228ec4b989fb10f2227c4c48f53125607944dd9075012a21a40088065061e01320f2c31b055e1bc40d48ec3214e2fec407404d863628ec0eb86c9009a2f640c383c51d1a079222ac5a1176d057e29881dd229628ac05991571202057a0fdc2c10a6212bc0ee8a3b1456452c0fd8a43147227ec3608631161e142c298835f0c3e30cc6988f3b11ee23ec39c8167165225f47a9892b21962464448876f10b907ee4fd8a39090a142c360853106be20b47af89bb17ce268430f8011061e30cc47e81fb0e6e1ce45fa801f08a9121650e80991535057e04c8c7a8237046c0af4213927622b4384870b05521224242821315091b960258a408d9f240c5eb8b311316329c3fa853c8ce703bc1a94607925626a4539459d838624fa0cbca170f1a353a061c2b7156a039c28f90bd018647a49038ee31b7e089c0cb4587922214a22b9c5971b3515c633c87c889ef1bbc29281dd0c8a13da295d1cd20e9149e2ce90c483d705340f544b182e60752239c3ab1c390ffe3be92e717ba0ffa231c82d0dba1df45a383fd15aa0764311857312d10ff64168b5687af00bc1d78b3e879f1924293907a872f19241eb868485670acc85b43298ea63732149c7c507f908ae4528a72841b11cc2b040a5822e255a04cc03f1c4e20b4068404580ce2a1a01fc01d148601144f3803f014a28f404c801d03be07860ee851f19bd029601f89bb003a290c02289e707360d8c05281dd147618e43b1900d1316262465e8b4f000231ac4e98a390636248c4fd888b1439029601f801d148601144f38099895e01244e9403f803a290c02289e70736034437b809903ba08ac58081cb014a08348d0803f0d6d))) (q (ReplayFast.packedGroup 6 0x19249b3803f0096157c2f685f123d20df45d88d4d0cea06b2066c0690096290404c82b7128a147c3e4801d1486039c06686510c9e4d9c0ed8395074e00d47c881f78bb2077677c814e83b70adca458b3e819b00fc034804b14820adc4a2851f0f92039c35581db072a22340bf8657019a465a0edc0690096290400e803f16ba28e404c894b056e251428f87c90c5e290c9898b39124a25dc1ad866b0cd2053c0c383e90bb2319c2af92b91e1224e201fc0690096290400e8a43128a039c15b924d063e31c40ed83950dee2b345a58017007e0774932931312ee07dc2ec91e9143a226c14e8f01041e34b40d3820b13f907de0ed8395128a493418f80690dee2d2c00e8a43056e039c6388acd002e07749329313124a147c3e48c9f02fe012c520803f09a218bc2d485311f2203b49b383410c921bc44a59111030e07dc1028a1f041729142b68a46840b19ac3608a3a83ef30dc4fe8a0103ee2bac33741dd85ea407c105939283b7302c18f80690096290415b89450a3e1f240738d0b052e0be459f936707c24fc40ee901e82a704941c9406985ca01a209ec17b014a05f2034c0690dc902fe51e8a3b143a18e4a23408d8caa0ae2045c51d056e37c42b280ac80d3054c5218069128a022c046858d0b8e02a6980894b147228f451d89bb0d8602fa046c94b011a262c4c48cbd169e15e4432889d06361862046c099148615e4406408b82a601a43f38945056e37c404681db15ce19541028dd90116102c4c884c3108a189422380a906a20d4c116945926b902a61d483a704e5022e1028945011a1f9c0ed8ae70caa1f0c15b8df100d204f40548b370aae0b9c04584c5097e0ea41d38625088e09ca054c7e7011a04f41028dd9128a076c57386550f860adc6f8815300d216342cd8625088e005c054855f1e1229f40ad8357075200d438f871b07f902a64a2859b0b1a009415b8df1098a12fc2a880a927920f0c18f87dd0fb61f2a1e1c2b720ea0be469d86f721b60d343d187248153407c054815b04e7481c9e34205928a02343f381db15ce19543e182b71be2290c0348a2b040a0f0c09e8d6704e6166c00b83ff0abe180408c812527920d4c215c095072a2a2450e43ff928a0adc6f8807f184a009c83a8227053a1bdc28c820e84e725146b382b71be20c7c3ee87db1ff6231c12c8273044e0d5c027855e827b251430c85970dea0c84928813d0fbd0f0e4a2808d0fce076c57387c3056e37c40a98415278618649268597159a494417383a9074e481c01a850108fe1ecc8d2842b053d08164a282b71be201a43f38205108a2fba0edc153011a251415b8df10fce1cac3a18dbf113a25dc59481db040a410c5f741db928a0adc6f88a4301324eec408867d001e0e5438a8358811b054c4a2831b0c3202340ed874320da1702046c945056e37c403487c30caa239c94989cf011a1894223906d078602a4638920709260ff627f84f887870adc5b082e986824f220edc945056e1f245ea8c1f254a1b645b041538fce251415b81530e7e191c573867d0346317a0a9c7e7148601a451589450dd22b341748579147a27ec51d81530b1a026450e8b0d1b41054e51d8639148626844fd8bb70b8e076c4e989bb06e622e4364815303d622d465e91df18061fd2174c6e9081e248c2cb925108fa3aec2818bee80d301a44a2821b0dae0e840e4c6451a4501a64a282b70dba01a456d864d0e2501a65158a4307fa12bc3f3889d12ee233c594897d116a24a44a286dd159a07240ed832d05d2026440689d3147226ec4d08a1d147a0dcc0c98f5b0a2240043b486330ed60ffc33780690c0e38d42f083c91cf10ba64a286dd159a0adc28e858d05ce1b744a28b4b07520e9c174889f006904c64e98a39078626ea05fc131017d0ff64a2872b1176252a172c3ab07fa0b92516ca352001267e3298bd8928b012c5208943809a2832472cf530c0d1bc600685210cfa0f6c2ab88e50abd143e378850e927f1e7458944f18e4e1c8c2788ae492770c1c7d4468399263dba1b4c55f06d21044341930a926338741588d8d0e7e1b6c390830d16e924866a99274923b195487d45159f0a0a9c28a43c78d7e18c418391f708d20654153880b213e20dc1e38b9e86e3075c363832b1a1a31e204ec37118b6477c04e4919856e348c54f86510c9e0d3c056928d05fd0bb605382ed182a36249538c9085db029c15b8e930b1210fc9538e7d05fe362406482ed01de4baa427c2af1f060b7c427467b86320abc7c182df18c1080e2b5867b04050cee3e1863f08220cea295c64b0c8a267c7dd83190a55244607f9181014e188404843cf879e5162330c7bb0cc22fb2480c2b106320eac16f8b9912ae0be247ed40f0ca633b247bc08726e5190e402835b0c8523463248cd6918315fc3fb88c091932014460cbbf044e35d21d6c77710560eb441048bd854e20ea13dc59904f5001e32a86530e3e13bc2768007185522c62ec85570f19227e22081b2911730541178c1e91033dbc93a822d1aa503f62fc80fc90f33fcc3434009822e0022414c3631ba10f5e0a483d6904720ac5ab47f588421a623f2c861055620ea3ecd179102d12d664c836f0a7e12d41f7885110760a9c75947d7815e162236dd06d08221a2c0d182d9178117363228d230db60e8213dc61d04f61732182c6f306091e6603d940f0655) (q (ReplayFast.packedGroup 6 0x1bac3d58f23088a050483684cf0bb22d4c51f4141807e0074515832b168a452c3f78b5312ee050450a42618f661a3426182610a0a115c2c2427385a62fa2130c4c31c361412115c2b707560bfc11581f7051608f65ee927484570adc1d5835905fe007432581730012052443c41f783aa1df4236927509e64aac01a41ed807e045c5d8835b056e0eac17c82ff003a37140e5831703f20c740e181ed0d1a0e4c1f481f70456187418285a505cd08ae00e8809229614b43f7897d11f614ec50641f79aa630542c192750b1211643c18bba814b0eac15b801d03ee02941a841f783ee0eac15b801d041a0a1c93a8bdd015a15ec1f6420d967e08cc010895683ef0eac15b801d041608a40fb420ba5c600220fbc21103ed08165cc9347056507de0fb9275040a02bc9334205948207dc93a82b7003a0eac09e911d060203543e8896712ca2d3c49e8bd3143a1d8404a801d145638cc51e82050b561c3c31c877d147508163f7835b17321e0c0a2803483ef00fc15b801d075604f488e8301012a18146a98a3f003a28ac3e8896517a638cc50e400986a200241ac41e5a09219ca0f0c03f0ec2297417c82ff0602439a0eec723061a1c8203bc0772791076e11683a727c906b63be84c082bf14ec29e806b1f2504c677f84c911ee4454462906d239503a60e580e90c8a2522083d3f901aa1f4418390ae81ab00fc51f40d18d8a0be417f8301036e35b2054c51d1a460adc04c93c926ce03bc01a83a705fe074c3158fb50b05026615b817f254a0bfa03ac38100e9023e4ec8955138101566658418809b1f140af404b8c8a19f201fc055020e00fc4f3804b14820134506808f0262490423180a8811f015418d804b148201345068099011e262c06a9241020e079406840d5807e2a9c4f3408f809629040268a0d007e279c1b1805501aa041c4dd830f116a0c6c5fb89d312aa0b2c57c8a3900c2061c3748847011e19145f58c0e811f29040268a0d01aa041c4dd830f116a00fc4f380550636274c57c818712aa28e45fb8363059601844238001131202640688aa680ab041c01f89e700aa023c52181ad143a012c52081df009a02642578a0d147638a430c898b120a27ea0d6c107035a2c2c05441ad80961b745208b4b1285023e4a2808f105a2d22047ce4b128a023c4918e0301a1023e50e8a3b128a00fc4f3805501aa041c4dd80b314721b0c31888e313a6012c5208099011e06dc3f18597056a27ea047cafb011e161a02ac04b148201345068055003a28ac41685111692287202ac04b1482013450680551476041c4dd803f13ce290c0ef8619073627ec36480a9143a14442138a2b1ee2078451e4055820e00fc4f380551c96077a083c04b063e041c520804d08762832083c03f13ce012c37b8a41009a0264506831f0fc2041c4168a8d1486274c71480011311041e51c804b148201345068099007e279c1b186f7143a06b451d87e10ae620b44fd8a43084e0e6c59c8e2922be28b439b87391316262459e8bd7117e041c2598c40835b4ed401f89e71486012c52080991c52262400084af13a5035602580d5134229040268be1141903564d08a41009a28342cd803f13ce06b406a89d3105a08f206acacd0b3600fc06a80870b7a006453191cb041906b60268e4d1419034650e8a3b13f6274c213801d1456144401f89e7009620b452080d100023b42054c04b1482250c05486e9007e279c2c68309169604c618d81de8153012c520804d141a012c09881ad169220b4521851d14824a4c05441ad863604c64e9803f13ce04c44b08b48826300fc4f389b907d228ec4dd8f4d1471039e0ba8466819b08ac10c40c38e4229ac24b8d39004d01a6251903d097e157a01fc2b7128a01a428f803f1be21e6c061403f80d2251415b804b019a0c6c19080e714fa00fc7be91e9163500fe034804b14820adc4a2851f0f92076c0d680cd06420c6c0738a7d139e252c01f901f05fe05fc9b3864f16ba04c2073c0cd063601a40258a41035a076c190803f056e251428f87c9003a290c0738395074e00d40ee80ed1e12273c04c81f70ab61bc47de87db0fba105433c802509861f2a0eec04b1482007452182611f22176404c81dc835b076c0668069056e251428f87c90c8a2f240d686490c964d9c59f8bdd052506b6034801d009629044a282b70a3e1f24322803f019a0c6c324864b26ce290c0738395074e0bac9898035279225dc7c8855500fe17645d887ef1a9a0d6c0d641db819a4944190831b00d2012c15b89450a3e1f242cb85ff00422e5c0ed864b0c8a3cac377936714fa11f41d3826083b7076c37a820483b701a40258a41003a03344a2832103b60adc28f87c9030605fc97a803f14860d6417f80a9203d0816034804b14820074066894506360c842cb85ff0042076c88c82b70a3e1f245fe85d9029e25dc594925114860e5495282eb1c42160c04c881083b7033418d8321128a165c034851f0bfe00845cb9251056e1f24073865726ce1b8c7be83a705d600d49e48f910aaa44d2066c9450c3200fc15b8069128a147c3e480cd0b1a2d2c5a4916120ce157469c91e903b60f8435190a509e62f6476b90c92231076e4a2806901ce4fc492783a7263903364a28069056e147c3e4803f019a192c32286490d56441461281db0a9e26f20edc069056e251428f87c90c96) (ReplayFast.packedGroup 6 0x38cc4fd89d30e7216ec02081711ed22a120acc16d0d65030e02880f90eee193439180b1007a00740618ed902f600948d283d10d7a1b8406a87cd12ce2d3c0a282af0f721e342868a40828b22cc5b1813d93ce08d44e940c3807e014407c864d016200f460090331fbe2b6c1ee84ed0d7a110c51f80c30f9a259c5a788b3027a28e44f389bb12c6274a09ec01d24de44943c688a12706278c4f08ce30149030e00e8a2b13e2292c50289c5103a259c59888b3032e25544ee926f2249014600e8745018604f402887a50e222b6c76c8ade827b00fc01e80b10e56030c51f8a410b9625f45bd8416826328ec062c6bf1471030e6df8777018636fc06287c50caa194c38a800f1961031606a872b016200f43bb801d14561bfc15b9275075611cc66e87c10c0a1e94062813d022a25f45eb8b7b0fa20c0417c80951c6604c209ec0b1148104c650f8c7f17c904563f5889d0f721e32062c3ab056e313c27982f9006a0c046e18a4106b63742061d275110226bc6a940b18e822a444158e4701621d041d68777003a04941c5825904a6164c8e18653183a47aa058c74110560eb43bb8bcd1002417c7c18821097e46ca052c6cb2185015e09892cc80a71a743b9403d807a0eac01f803d00a602943bb873f123a191c390830d00ae02c4563868b0dd61bb400c834b16ea0b4c836837f05b212fc09f89310b3d02c601e87770e7e191c390801d207a13bc93a4053807e1ddc39f803d123a191c556805700a633f430e85a501861c0a029c7770c8e1cfc390803d075a029448e830d045a00742fd80b1104e0ebc19f8349006a05745e2849d0926014c09384d4816300f41d6801d0f1a202402b852d01aa191c3bb873f0e42120c515860509de16cc81e890f26b62b1a01ec6470eee1cfc390801d014a04f481b868b207a00c406286eb271612f46ff86d50d7a00f408a80d500ae08445158ac102ba1f344b38b4f117e253c4138f23072a18742a68549148208940588027028a049c286835b0b5a0ce44f3413d80ae1f02062c73f0c8e031201ec6470eee1cfc39080a5003a00f437580c58d0e1e4c563403d8c8e1ddc39f8721014a45cc38c86bd0eee191c39f872100ae03148b980b301aa029496a882b007a04f40a2c7cd12ca2f4c0a0c01d145628742888262827b084400e8a2b14821f344b38b4f117e14342d689e7261a1f044e990370b7900f600e8a2b0f1a1f345208a0d007a259a08ac0570c8e1ddc39f8721014a00742778bdd207a440202bc777022a209c1d58777022a209c584873f0c8e1c8405290370d0e1a2c75186eb00ae4e2a08ac73f0eee191c353882b01aa1c84052801d0c46354c310822d02c606fc81e81150dd62b1a08ad1730f661af437687cd12ce2d3c08a82c112d5045608a8ced13b90456286878d1772274a062c46d0daa05b2052c73f116d00864a5889c801302941d582b7003a0024017802105fe073414181d306a20d644fc8117001500860048033014a0eac00e86d905060a1c114911d24ea0c0401080ad182a348c2ba83db01aa22c44c18a408043002400e803307561b64143823c801300fc15b83ab018a0d4c1ad8009003a008410581830f920504108813d014a045452e8a492212270c0ac87ed0ec225f493a89291aa61c0470c87b728264c8a08ac2b7003a0eac0048021027a4474062835306b60c04052817c818b0adc00e83ab0012008409e911d0602082c0c187c9028205d41118095014a28ac0a2895702324d440118f8d022a48449d6878324ea18146a9904f09d214bc0628561171e0fa435e817f043e484c4b28bd31c6505fe01f8a5d14ae29243409442828305fc0a08b9882ff0eac14b831d209e49d43b08301056e00741058211014a0d6c0ac817d9482252c6e84159807e297452b8ce7149105061d58297063a413c93a82b7003a04f4105818302ea05143c1935080432cfc106861e8013002415b83ab014a0be418b82ff038605640f981f900424aac6a985910282189a0accf8d1b762f42010c2b707560be418b82ff03960c0405292750042252c44e897d16f601763e880d48043292c0f08a5280130adc1d582ff003a0174010817b00120d640a492750f2e2092010c03f014a01747c6872b056e0eac17c830105fe00745158809167e07546dd80d700421df45ab83510f9249d43d287a91c0e0d6c30292ab1aa6189c18c82d520da00548ea84cb0a5a1e3414785b5121e235447d89810fda056202ec2b707560bfc02e87c902fe0754352864f0d5a0d3c93a803509d2030659787b280bb00fc15b83ab05f20c0417f81b7014a007401081d5260205ec0be800906b20d6c0a492750ec2017452b8a4914a2270c4af86c3126625f202ed301043e47f498d896c80430adc1d5801d1b122cfc02e802104660d4408b80c080430eac6c482b7003a0084060c00b07ae08fa052c0a5056e0eac17f80c102fa3dbc1418dbb04660094010824f056e0eac17f81f703f208dc3e18649128e00d43c19275028313a43d940c1856e0eac05282ff018205ec1418347167d030615b83ab06b2045c05282ff148200745d881ed045603040fb8d53001a36240b980091fe61a3401883e30b12160c22c8444818300fc0608a41014a07b408b8bb101ae0d6c15b83ab05f20bfc00e8033005e0734145827d03a6002c60a92750952181413982610d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x167205ec51d0179082e3738adc82df191c0b741f98c9e4a7a0fbc51d0e9107d615b8ae483e7162c21841f1862e1a6a0f6c77f15d907963738a7683c70c5c26341e18df2146a0c0c31d0301077628e864083b70c8c27b41d58bee3d5207ec2bd01f9017e328805e839b191414241c1857e0352083d249020d06fe1ea8c828303029c1c68c15030106be2e78a2a8303072c93282fd0f8a253c21f929f15ae16220bfc5d7145505f62ca840f0b32148c69c8bb082f713d489b8795051a0bfa0bbc58909ce302422240a38f8a19440e9864f014505c6324864b0159028e05682fe80ef028c03b403f807e0dc20b6c03f0f3103c601f80f082c700fc5af415d807e2dca0acc03f065d050601f932a827b00fc2cf4115807e0caa083c03f14ad03e601f883081c300fc52e40df807e1692061c03f144902c601f85a6812300fc4ed4055807e2942028c03f1491013e01f86fc80831934852403d807e1bfc01e80b10082013c0288a3f101214b400e878d145629045068a39143a28ec35f8c7f0c622d4c8668fb312ce25b44b2836306ee0dd41f783f711ea24d45e98851162221fc475848d008f16cc2dc8135008d0146020804f016200f400e8a2b10121bfc048800d078a194c29080d501be28742888a410bc6178451c8a3b0d7e18c463f8fb312ce25b44b282a1170e2d3c424893517a62c1c02889bb06223c14031885512a2030c15387b913a501463bb803d01620144020804f012203541e286530a4237fc390848301be00741ee8a41147228ac51d8c7f12e221344b28bd312da24d44b388f5117e2d3c35f8a1d0a2218c47d982a10bc2178c00681d700aa03844d0831301f216ec77587b9022a274c39c829881f32f4c00e8a1d145626844ef81d7160e03e202ac01d145628ec50e8bd3160e14440a089fb0c16109c02a40e18df205da06fca41189a038406f8ced13ad03866268ced13a9037e63f8ced2721024601f8a3f01220074515803d016201040278a3b00a21ddc070896712da259449a8bd301be287458389d3148200745158511169e202437f85e30bc228e409e8f6b0d7e18c47b4891d10aa214401b883b124e014a070c7d118fe0c1c4ea40df812202c45208c4d13a5024601e80b10082013c51d80510eee49bc04880d501be021c167843711ee44541aa835b030e1f344b38b87277a17642af8a3907d22c7a06fc01d14561ddc058803d00a2013c0208a3b012203540eb880901be28742888a411472268435f863118fe0c4c7d9896712da25944b888bf126a2f4c4268b1113be038407cc6050b5a0074515851124ea209c4f3839506c62d441558339077a10641338f8481c349bc00e8a2b1c66025418b82fb05f2070c1d583b30c3a503c9e492cb05b9037e52086ff147228744d086bf0c6231fc288831316a6259c4b68965170634241bb837511ea24d45e989e70e6e214458889df123a21fc4758927006e037c029848d0b71024601f8a3f003a28ac51d88090dfe47f43e6896712da25945c38b4f109224d45e98091143a14445838a410bc6178451c89bb0c620c447828fb300c621544a8805301860aac01b891d13cd014e214805310e9030e41d81e3180600a43b94091948247f49378b5306b6024448e940f0d060b82048d1fd00d31f3446c8966809f024406a804f008202c401e8068818304f459d4069803a28ac0608069148228e418b80c312ce1f343e88c7f0d960c4c27040c38f1a2d3c29a88a10c6226544f140c1948204f44b38a391476274c35f8e808123013c3bb927503b6354a034c51d1bea007418b82af1be202b447393c905f20b740a392ca809f00fc0208051016200f43bb801d14560244019802f037e304c06088270c0a030c1168bbf0e461c941ad87c50ca6120c2518fd7004a376406b804f035e01a4967878d060216dc48788d516f6260410f87ef14b9030e01f80c1008202c401e80c301c203fc4d08a3f1482279c18991fd1705038601f80e113b627744e491fd1c622e0a070c03f01c251cc4be88b516f603e452481f113dd03e68fe930281c300fc52e89f11496394c4e240c3807a02c402080c3007e28fc52089e71376274c8fe80e0818700fc058801d0f1a1764048803300a21ddc0178c13037e010401e82af1be21374473858b0abe1bf41b240c1876202463bb8d53104e02448c0803f0082014401e8777086a13b427386fd0e4a1ecc1278b8e81231ddc6a992750122354c3bb8827008202c401e801d2302030c2c482eb05e203043c691250caa267a061c0510eee1f0c60a8c1f0e4208942728b8e8183029c06a89e723fa030a048c03f0eee354c413881f00820144058803d003a1eac37e80c10caa24743919037030205ec8c0930f0f1a024405382eb222e041a061cffd17062902048c01d104e4604987878d0d7a024417d8ce3020e0c0450680d5187e01849e940c1807e1bf46a98827182a3a7c5b5803509f21274056404180a21ddc06190271242035406080b100822902060c03f00a2030c8138777123a03e432680b1003a2bb460086df1c1207042198ac9207a469482481e5104e2c946ec84bb0182313c0a181f503e61ee424085a3273a36a2020c0510eee030c48e864d03ba03e424180b1007a007451581590d7a1f344b38965169e23d45e982b724ea2e6408a860506b62d4c3c68a1d0bc6178451c87b90a22) (q (ReplayFast.packedGroup 6 0x17dc15783010b7a021c4e585410a4e066c2af84051f764f2408e80cb03de08f22a0c0d50a6b0c444dd452f850a484c79682fb05ee02541ca8e331512234c5268a0712de2072295c40b146514a606a82af06023e0c4e582dd05b6022401381a51ff907fe3d787b503fe013a293c51d0c3a2abc0e1875c8a4b2014291c0891709148609d90ce8a3f07443ae42f38d0a1a2c35e818705e5146e0138d750ab6048440245198f7e0ccc2da451388021722286c299035d11e6376847889171c343858769091513fe3e286550ca62b2a27bc28d0e4d13d607684ef1c220c32277c28f0ca61c82273c64d0f12139a276c721051a009a273c2990e41139614681ae89c303b418f44dd801227c226acd2307b2306c2098bb5129913460d48317271d0a6e376829b0f61133e186831a887b1b5432292991e1a11b48b38c0526fe10f493f44cd86322aa2265c2871a45127e4be898b093d13262da80d716e90f9e006864f087e30541f344c78c8a1b5452f4451a7162a4a072c0e506a50da61f48c9c82db253c0b6948882332014228855e80ef3bfc204926f0a3a163c77f907709920da49eb8119034601da239cb4528be3a5a070c06701c10ca61588381176a11cc194811906b112fe0bf831b097e1c5a25dcc43195a323c2be8d888967115418d44af8dda09c425280ed061a19241cb8685046e13240d744a58dda0c6c0bf82e705720e5c2529209004e139414e80ea85cb0a1c15b8d2302060b94049898508aa44a40bf843520fd12a690e880105724882138c64b1ac9033613880cc894f192420486848947147473f44998956126475742038dda080a1d0c21b074112861458cae893f3114806420383522f3c101868c88ef0b9c23b449d861a4f2203ac07507020b7416d934708e50e8632286d50742348a24dc28719591266108922106a11256415925d0b223372249c8d1281d11fe657881317b111f624181ae85cb0c3417286490f9111de15c802688e730ac04980e6805f00bc073845288cf0e046ce8b6d268e0b7417083171925118e53988ed0c662b4c62c8005079a32045bf86c3107907e6948928f0dc2072c5de80af13e63fbc0fc80ac88ab0ad4149803488771b7c1e2415d8c9e049c056815c8863052407d43ff835e509418f43fd879634dca42831a87db0f2c25e899111d20c6c9858e1b022e35221f1cd230ca2193c03d43df8b322df21eec65125390f6e59f8bdd06350f5e69189190ca2028c3278293061a26121d8c51d1a46161405683db1bd611dc00a434b856e147453480a714ca348a06cc8f501b212242d9405b943a016c51c42d7a302112202dc94b00b6099c52092c9141a1cac5458a9124ba049467c882b0bb218146aa85810a220b5c3e640d991ea24247a282a901b10b5e18c82af12ce25945988bd3193215a403080951bf60bec06581ef0961099e35f8a3a80b7252c395805b0d7e198c52989a525922a2c1898bf31421016e4a5805b04730c4c4d0405b93421f344b8884d12ca2f4c4b6893512ce23d42c085110e56277c51d8a41147a4b2492e8a8b15221cc450686050bb20d6c47c85b304d201ac02d41cd8bba2e0a07bc5d90ff62ada067c72b13a6033c07b91810762050a033d1810f22263c033414386e220ac1338bcb053d03de41180cf807a033c5ab91810f222e54279846d1e51033e01e89d3019e206407b91810e563ca423684e7039a1b5466a8b8e824f194432782af06323eec932804c819f00f44e982af01c2033c07bc6451e5103864c78f63104e465407b8034819f274c01e872b0b0208e40db81d303a21df441380cf1d523ca2067c60525220abc0c383d7019e1acc7c5841d189e00d417c814902860c0416b82d30f9218741ef834b01c2110c093894b1896201a067c6d50dbe252c06743d7855e0c645a18f8b0daa3ca2067c0cf135508e615787c9282608e2070ca2701c21d5450b43c58872323c5d043c39056356a134c63904d24b621d7c6390eca2c82109c967042625921d6c37510710e361c687cc87271a1434586f312350e362ee8a70813f027c01a404d8c8a0132074c6df055e0e3417d82f723ea08fc0a586450c9e1e1c01a852905ba0e9c0e780e90eae48aa1c6c65103a22522074c317160203a40e791c7004e1d7c1c485ae86fb1b840e5889e8513446c14480fe84fb182413e41858cb20612023c7bf008d09ce36a827284c71de41314261906a09821b8c82b0a8108fe175823e844b192411243698b5218021b2c5a90c550d662d485fc801716a4005434b8b5217ea1a4c5a90a5d0cbe2d484a6865716a425140fb8b5203ea190c5a90c490c7e2ea8a2a86371744515430fa6f228aa186d36714550c26a1e8a2a860f126c51542f58bda28aa178c5f114550b9e2fa8a2a81db03b451540f381e628aa172c5c514550b3e2e18a2a857f17bc51542bd892a28aa15cc5f314550ad630d8a2a8533127c51542938c2e28aa147c4a114550a3624c8a2a8517495451542878a4a28aa142c51f145500ae2ee802a84fb144436740bf838202fa139c73f0a4d099e4158592832f16a40cb42638c8e2f8a067c0cf01c101de60a8076846f1bb411b42618c7e0da200ec01d1201093e3688512847f0bc4316423d929e216211ac6eb0cbd038e4a780e284671314266422b804a0df2114c319109d0896937852a8447158c22a420d857a) (ReplayFast.packedGroup 6 0xa8c32140339486035401982bf1aea0e0c2ec801508e22c742b9839504be202c3e8896711ea287428885b501ae2d6a019c01500661d044029221070a03540f78321148611c43e88965165207bc2b9825f072a1d8470e81512092046c2ad855f01be2644261918d040e08b41a38447279213e404f411b9c3a01ec08d41518ca6125c390411b81be046c78488971e86155c0a8899109864634103822d088e4f1a0f7c28d063e074e27a80f3240d00ce06a8a43002a11c43e88965165225b449a81ef0642097c2b98761072a00cc2ad855f01be26441158805244210142618565056e348c328834f1f760bfc0e986af278d08ae33c8d228067005411e801508e21f444b28b2903de15cc1ca825f0ec225b449a80df1e12155c15b8353070a44647a18b3f00664dfc4c3856483df07bc5c282eb244208ac2ad855f01be2644130921f098606bc1a0834501e60c3493e8bdd18c6324414b8b2f009e1eca14bc31d052d08ae00a822b047b11c43e8896d126a0f8c2b2422b81be3c24130855683df03b4130855f0aae021406f41599486024406189e702b20a8c34441178242045c2af8991063d04764c890830e4d034e1428b19035d032e7848260806309842af4015a59200547c185f701aa00c49668387070208f43e889651652032c11582bc819708f406a80151f0617dc01892cd0fa20e041998031063216f400a8f830bee4b34295808706760e241c0828501a6157c3ab83ed04c206bc08e914d17ba35c406582fd03de006215ec74d0bee0a1414681af063e2f740a4920724d900c696480308487059c4484031848600547c180310702035411e87d112ca2ca40ea822a848700547c18031081617dc1c080d5047a0a142af83ff051a0af4a07917d0fa2120c9c44031802a0d842008031047a03547c185f706761f44255838106b6120c0aa40318a3a0abc1c483811dc637c447387c9015a00c49e4415592ca25c4594884d077a0efc51e8a431256204440789a1147227ec42581550d9618cc1218850880300541c08361047a03543e8856306b61004241d44f148510064b28971165221341de83bf148620444078b77025a09b430a4361802a3e0c1c080d5047a037c06987d106672594594822b86c2290a069c5f7050a00bc2a7855a805f0a14115855a802b4b2411e80d5066618fc00a82af12fe2a7c6ba8893043e2594594896711ea034c3fb8b2d0bf20afc2ec802f0ac2287452185110c12097c2d9876109061c94128854c86672a3c00a40819ce61ca200ad2c9139600bc0408015057e35d44bf83330b161574200926f05c2067c0568b050b064f2421a814906c90cce00a82bf0bb228bc06a823d14861f444b28b290ae60ff451e94030c66259c4b288f5165215cc12f8a1d101614442da88ad0666279a1e5cb1d04bf410450e41798d7e293200ac02f01020f2c51780d5047a200c40285bf1ffe1cac3d38759055e0b8416e831704be437c0bc801507d21ad42b44015802a157c23d92131e5a107435a8db31956087a1e5c02f010228bc06a823d050a200c40282eb0ab6157c39587a50f2e0fa4200845924de0b840c3826101da0c240cd81730d724c048fe821f0ada32544b28a4728064cfc5224261863e0f2c18d4081847a03540178a2f011209840ea802711261494264821f12ca2ca4157851d01021f22264cabf10ed098606a823d0a4a0afc52182610fa22594594836084c303540178a2f0a4a176415f8d751126290c2fb897f0aa208f407e940f07fa1f5435e826123f90ff64b3896511ea2ca450e83d98a2215cc304839509910d86a27857285d72e1440242619752144c280832e84772e145da422b850a0ffc1fe855681f74a946c4402f939600bc1308d750e9e2cb44bf85f9057e08ac11d82af05c21ee46f88251015a4f240038031886203ec2c480310081001e157845303ea001c294423b9aea1d3c31f897f0bee037c2ae908313224f348d58c6e845700bc1308d750e9e2cb44bf88fc805f4b244e582611aea18fc06a82af112620cc01783e90aaa0b840c384d8805f08f413080d50c7e35d444988330faa259459482af047625fc2fc82bf05d6157417080df030e067c1b08d23045600bc1ec852286c325c442689651652259c5c38833147a290c4d08a391376279c26c8633125632541cd8abb096e2ddc31483611cb10f6615782e1033e348c1158ff9005e193ca2c8395074e3b342c486051c810bae06a823d04c218fc6ba889310661f544b28b2912fe01842b883d9157e02060408a430af25142040c551055e25fc2fc82bf01fa0204a0782db07c22ccc2c292ab05d6002c5ba43d9847a098406a863f1aea224c41987d512fe0afc69183d9148515c611e80d510661f544b68935120e15962bc88648a47002c32b44d9947a4bdc51c43d992ca2ca438e8965165224ac4b7887d12da2fd430289fb0c1a28f44d089e715761d842bc876b1e1a26ec4348c5312a50986157880504c214742b8856484c3201413089cb0a460f62130c4d904c115ce8008a1c87b3037c1ec456d949a2af452a456994722af451d45658a3a148c2af452b810e14aa2b0c2af0b1637c447385db015a10d405493c90862160a19dcf83070220d43ad84110676299c2af43d982c6156c1ec90428a9f0a341ff454d9be2239c170454186262662294d20723d508f606a82390a52))) (q (ReplayFast.packedGroup 6 0x320428e805e80cf01440058751005e005423882bf050a20141ad92210822157c0308c8905e6061c324864b0cee1bb40b6405f883a18148948d22805f0054238800b15fe061c028802f08b6279a028c01513a500be1d0800b81aa28e4028801508e200bc005803d260216045fb8a3b0d7e1f3c4b38f1f07862872028c00b007a002c028851d00ab03844c78067129e209c21f838e80a300bc00a84710fa2259c51c8051001a19449d9850717ee393a028c61d002a11c43e88967116600bc00589d30b0220ac92e837116ae1df48c084f305de14cc02890d313c9014623887d112ce1444019cbf7121100be90c800b948600bc005844d002a017c142851d0c3a00cc048805113ce0564061839b0546077c83e863100aa1b9c0e28ada80670a14796861d0f8e11c490980330fa2077c4b28b2917a6204471983950386406a02fc0d5002a002c017809900be027c2388e2d13cd027e238860519d62fdc51c89e713a6120c51d86bf0c621f3c4b388bf121216c47894099802a11c401787d112ca2ca404f805f802a11c43e88967005e259459488bf057e005402f84831021017e30289d313ce0c6c1cd8198805f290c00a800b089a0cb40178f2d01aa00ce142861d02c2141c23892130fa2259c4b288f516522f4c5b889a9102220344ad8db51c6629cc4308085106e2384021842f0d2a2422017ca4301aa00cc017801508e2002c51c80990146262c5bd87cf18ee1afc4dd8a3b00be21dc4388b14814718140ea92210b1620441ca82b71a460d446e1818306ca10d42748b450761026651c800b00660754910858b005e00542388ceb14761afc3e7896d126a02642bf87410a36089c05192070f3a1e8422981f32091028e11381d5111e47ac329930f0655026651c8a3b0d7e51e451e4033805e0054238800b089a1f444b38965165200cc2b9408580060f3471a40339652097c13c880b17a623d451c8a1d13a624ac2888db51ed22dc443088e1006648a451d86310a2900ce20e82790ec20cb451e85790a8a348c648842f0c9e00dc2448e34805f002c00a82bf00660214017858b0256032c2ad402f80160054238802f0fa2259459482b719420262042c59907be156c910808505d5026601982bf002a0264910838508160f7c2af8f0922320f6a04cc2bf05d603b41a94033857e1d0440281ef244100be15f80150c0a0c6c07682eb07064884205834280170054005802f14860354142851d0c3a11c490987d112ca2ca45e9825f0ae636d43b09467083a109c6489452805f290c06a800b0a3a18747968285002a11c43e8896d126a259459493bb0ae60e549098bd3200e02546c485648017290c06a8015001600bc238809908e22fdc51c89e713a6120c04e835d0f9e259c4b28971117e2ca4426833708ea0efc06e85b120b60854721402f81aa0054238802f00160afc01986050133279c04e8e2a8017002c521407b84ea03c2020cd230ca202a2005c0d500161d040178563002a11c4020858f00f6026435e8355043a1dd42358a02813b28e436589fa813315fc3e78c5d12ca1d84594891d1022143c1ca87fb118101ee2c7930880830054238800b0e8201ec01787d112ca2ca40208811101a4eec1ca8761119248842558151209200dc23887d112ca2ca44088395135225bc43e89671166158c51c89fb13a6268449586cb1a4648a4045862f14760bfc68f88e5036e21846b7887308420274152893b1071010600a84710fa22594594896d17ea259c459800b00f600bc30289fb0c1a183c51c89d313421b2c15b8d232452022c31786530caa28ec2c490b5083a010483f89531ade1de48f5883d01a20d34417902a8017035400a8471163a00bc04c858f001620441ca8d231d2e29a41a592dc8133002c00a8471005e1f444b28b29102220341ca857901460adc69189190ca22cfc327814928b200d417c837d0229002e00a847100f600bc30289fb14721b2c3e78965165202646ba85f901fa0adc69180a90af2195c40783e1072a16247be80af001502a669189190c9e0e9c1d480ad25150266302802f1d2a01ec51c89fb0d9600544e98a3d08e21f3c4b38b870e9624f445986330c1e1834302832d005e268404c855f07d237e484f872b0e5e0634402835b23be0554405839d019a29cc5698489106d026623887cf12ca2ca44b6893512ce22cc51e89d31472018481582b7013215e451d880f18f242d41ca803f1079026669189190f0e4a9c2c4407b948600bc00a82bf00660ad422a809900f6035204cc2bf045a14a43a0828d244501ee00a802f057e00cc149807b0ab6157c2ba899109c22e1490f80a880f700bc15f8099094602141759221080a01ec1ee84728133005415f80330c0a11c43e88965165220441ca845505263c24130831f0aae15d415b8d2307ae4aec04c83e502d9028e2bc80a31a4500ce069831b035e163c784899102c500be52180d5005e00cc00a84710fa22594594809f890615ca017c09f005e290a04fc2bf006600547238741100a35cc08b838b1a92094c12e811d0abe155c1ff80df051e031c064807b0caa2a543ce820f285d00be06a8033057e00bc06f801508e21f444b38965170e2ca404f855f07d2264413081af029218143138c632842204427984c12806077c0c29153106619b204fc01508e20afc0178553010a2e1415f89d313ce) (q (ReplayFast.packedGroup 6 0x2cc4319813700d901be143814905121152036cccd12120a9c7c9853f058e4bda02ec6330e6201ba01fca39007e28f201dc8f50a7a00ec7a2403f8c660264005803f00ba0244646850b18ee105c4dd89a100da262c45782a10396054418e82fb08560bda036c633101a26a43b0876902a201b2048cc77012226d4646881d133627d418e81cb0fa203a423840999472017401f8a3d12ca2ca46d08a3b012a2594594880d0ed226a454b863310220e543b0896716622e1c005806d0906034c04c80f113a502560058a0c80bb017420b8965165200fc02e8e888123284c507846f142101be0c8866a80bb00fc51c806f101a262c5bd805c80df00fc51c8a3d0c661d843b4876b00da0a1c06992fd072a0f5c241406d9472002c9d28a1d00da017663b805d0f9a26ec180847101860272036c00b141a259c4b2890916522f4c1508e290ffa204475b8ec513ce0e5404a8043083a0be467884c10166119c08a403f801601b430686090c1e28f45068a39143a142c0378a3b0af21afc20b896712da25944ac893516520a8499c900d28d242d40db816b072a20f417f8099007d01be0368609143a28e40058a3d0c0a01bc0a8896516522aec40789e7072a038460a81d10122362405792a082a3323463b8151134101be3048a1d0c1e18143b0880b1f9228e450680d30f9a01bc188823902a306044dd40d394721b3404e89bb03964a02037c967166202b44b8884d170e142c31980d300de279c42882ed0bbe20544d04149a236029c0db917b0b11038602089e6819b319407040c3839603a2037c7311fc219aa036c00b147a28e4036856300de28ec35f80cd072a120c1cf839d0132185423884df25e21f3a037c06d00162834037847113a61f444b38965116622fc59480c313ce120c0658aba81870a1c302804080df0a1c302917d055e05743e4406d947a28e4319800b274a2874308861300da28ec2bc86bf18fe2c9c7d9896712da25945c3893d126a2ca499c900d157642d40b58f6108c620f44528915043101b650e8a390c66002c506806d00de11c45fb91f880df01b424189e714720544037880f13162dec63b87cd0fa205244dd809d06021fe40e7406f943a184c308800b141a1d843b58fc910c2029402e806f12ce25c4598884d1f6102961898311134226ec0938f0c80df244c50e8633001628343f3805d23f225c415582a9109a20ec06183ef1f061ac425585ea80db2874309861100164e9451c8633141a1f9c052815108e2274c02e91f912ce25944b882a1054a2cc4459893d1652213403782a50c2618443b58fc910162184443806c82a348e45e68476814b2874309861100164e9451c8633141a1f9c052815108e2274c02e91f912ce259415082a5166222cc49e8b2900df203c1ca839d0932215c430885d122e019c25a83ef00de17ac358415180164e9451c8a0d05620e040a4896712ca2cc44848b29101e0e545ba80ed08ce08ec18c80f6814b2874309861100164e943198a0d0ed63f244058861110e029423889d300ba47e44b38971054a2cc4459884d00db12d47d8806d058a1aea052c381014a232c5bd814998ee1f344dd86bd0b5d02961c08a1d00164e943198a0d0fce030c080823b0bb202944fd86df02921f347d9896716623ec418080f681874e9450680c30d7a052636685af1375030e48986330f9a3ecc4b38b871662319442885eb0e622adc061866a82570ae4272411da0be0b9c15c91ac8237487425482e716b101ee29083a504f201ea08cc6bf134502164308a7311ea22cc5c38f690d7e24ec1e38419010a019a028c3af0c72142c21380511b22044c3058e8c82130a9c7c989410cd900fe053803e81fb0c445d240fb943e1afc51040f181be02b4070c74b10a1037e28585df274503768068a2081af11944f640d38a161f4c4b28b291256259c59880ad0fa625945a88b2916ee203c4b8884d12ce2e1c319876b1f923ecc4308a73055620ec10483ef077a50ec6fc824710a1034678681cb0ec2237417f40cd8d7e2b0a065c35d0575032637991cd035239740908edd16b218ea054c3c1048a0efa012ca810152009498540c787de29d204cc2b10131030e1808fe0815b142c62440a9950213b2051c91d1829027e1458cec813303fc2334091888215f407d405187d6122420f886280930a2c267402f904607948c0850104fd002e00580d4802b0a8c1b381090595002e024800b002a226467787511aea097451b4015809200bc005801501221474415889919de07646ba85f704ba096428288d10f6a11143c28d53006a2dac5624015802a0124028802f13a61604238800b10562264677875124ba35d42fc8bc704ba096446884310f3e189c35e86ed0132150c2a4854a8133253c636816d286102463a8800a80bf0adc97182fe80a34864024c00b002a1d4402f8049081e33f451b87c30232174ca17404980be01440178a43002a002c2388bf713ce07041ae80490f9e1bb44b3896511662ca41649469030e3b6a02fc05100161d44017801508e20c9402f840f19fa1bac2ca8a370f861f14324864b0fa2259c45984251aea174c3fd8251022a2fa41ab8ff128b20bea033c2a51179017e033802f002a11c40058a43147627ec0e087cf12da259449a8b2917a6017c32380910a3a348a048d0d51439017e0e08a3b148628f42bc80bf1b42) (ReplayFast.packedGroup 6 0x1f9c0058741004a001c01d864708e21f444b28b2912ce22cc5988a0d13a624ac28580df007e3b0429d83e90d0a327435e86eb0dda28ec4fd89bb1ea642d41f883eb10cd00fe01b864712ca2f4c5948967117e001c3a0800b0bb23c5c020880d10221d842418aa50e46488401f84bd0726327463d40418bb2001c4e98025006e002c30485ad143a00fc4f384831e2500fe78b8f490c8e1d046918385244230546258e1120e21e74228403b88e21f444b28b2912ce22cc5988a0d13a628e4495850b1ed2037c0208ec10a7a14ec7c98a8307de24ec628883b17ee220c01f803a8083274c23887d112ca2ca44b388bf00820e6c78985ad1c51010650684710fa2259c59880ad13a6037c2858965165224ac4b8884d12da24d44598b8713ce00fc4d48811008228ec7a988e5107202140ca836f0a721eb2020c965165220344d4896d17ea1bfc34787710da6135c50e807313f500fe50684710fa2259c59880ad13a6037c2858f6912ca2ca44958971109a25b449a88b3170e18143068609143a00fc51d90b5036a29cc1e38850807f1dd40518040800f03545218007062200dc4dd8bc3004a002c01b8007062228342858313060226ec51c89a1160208a451d86bf0c6231fc4b38965064e2f4c1f4835f0df2004c2428503143a1cb423d4007801600dc3a080250fa228344b28b29055e001c3238491007e05bc24186eb1be615cc9c58d2b00b100fe01b8647004a142c3e8874107022ed42ec8c3f00c20ff45b48d22800f002c01287d112ce2cc401b8741141a142c4b28b29125625c442688bf147202b400389e70906204455d8b510ae62ddc01f853b06be0fbc0398a3b0d7e18c485a87e51f6500fe2ec85df0b5a20141ad83bd0672212c0fd4007804a142c3e882af006e1d041c08bb50bb230fc03082dd1fce0c5c64983fd012213c460f8006804b00dc005802500be00fc02481df01310126033806f00be191c3a086ed04e2448476d86850516312c8d581a7080608dc14c82e7061220140248b2b01c6189a04cc03700be279a037c2871789019e02f86470e82253c277828f0ef61c9c8d58fad127e3b6a01fc6470e8212440b786eb1be60a349c5930b17fe00fa012c0d5148600dc02f8483012a28e4005803700be279c0338a3b0d7e1d0463f92fd12ce259445988bf16522aec01284710196274a012cc7f12ca2ca455d876109de253c35f92fd0c0a047401282e705721fec013806f06020c4416d81a5137501be15c82e7004e1fec63f8965165242d44b8884d12de21f44b6893512ce22fc5988b870d7e4bf4318846901323ecc8fc93a51f9e01bc09a812f0272268419e83c10172084414891930a6d026615582a901310096985802302561f0c01240998f7e176407b815f06322682033c7410eea1934580872103be0a342d082cf2615017e3a081d300be0ae414681ef20e20a2a02fc15b056e48845d9835306ae0a2c1d48227006a009c14c82e709c10126095831b007f0b9c013403781aa290c01f80370f9a1f4464686bd08e20c444d084d3137500de02f848313ce28f4024800b007e2834285875112ce259459888b3165251a455d892b0ae62bfc36a8645193a1d847e4818707d22e6c35a8d9908d621ac628853b0a7e26ec0db81d113f600dc2ef8b0300e1017e02f8a428077142c598803a80bf017c04a8049007e28f42bc8a3b00ce262c5bd87d101fa11c447989ba80cf18e428582b7201a24ac12f8f53216a0e544308a73013211c44e987d112ce2cc449e895901be1264033883909121c24120870e8133142c1968751058223cc5da80ff137617644d08ffd01fa2a643638c3f00ca25b442d89351805017e02480950a160adc01f875100162bfc36a8645193a072419483e908e21f444b3896516622ca429d853f0bb22ae44028383070a13f402f8395097628741a480d109a9017e408880f0ae618143b082ec809328f40248639012a00fc51d87bb0c5e1d4457f8c9d0132061c1f484710fa2259c59888b30a761764402835b1ee6274a024ca43007e017c04f80af08e21f444b28b2900925084302942f050e00fc3a886ed01621f144a78685080e0e5c11b82e7035d02c6143803f0ea21294376809f009231b43e4864902e244a40bb8309061e05ec3d9829d1a92009c15c880480930a1c63682b71a4619240b8830d0162012422a83a7257d02c608d87fb05c902be01f809f050e1d4400582af19da08940b880af0162181422a942113162dec3e883011ffa071c17d40b1850e33b40b8822518da1d442c4858301621bac064845908fe1a3416981ab08ee2012057c38105ca2ed204fc2870936131c4a782b5015e2d5202fc095007e017c06184710fa22594594941d0fa225945948e890fa2259c4b28b2912da24d430289d31476027c80690b5027628748fc89bb054a1b1c28a8c80818700fc02f80c3283a262c5bd87cd0fa20c4451d86c513f603244dd40c3855e025401f8751001623cc5da85d905ce0ae4266802700ea3ff40d587d11fce1c144b3896500c20e545988b291932037202fc75115fe191404c818708e21f444b388b300be030a066c7611539030e4e98c5113cd017e64e86450daa348c14581d1034205d464786b5087a35dc02f409f8ea212bc3768271051502660d1809e807f00fc06a4091870207d201fc03f148501b65c380cd0e96)))) (q (q (ReplayFast.packedGroup 6 0x15e474481c1147a27ec407933902760ebc1b982690f010476376840f0b16088c2068bb1060a3bc4013848103fa4c5203bc6ed0e7e2f14138861c802b005406a4007800e01da004c0070011046e0038152822b001c0cb4113800e29f2087c0071e51042e00391ca8213001c8e44105800e3e6207cc007245503de0038dda81e3001c07c40e7800e26aa071c00714a503860038a6081bf001c50240dd800e289a06dc0070c050366003839081af001c52540d3800e2712048c7390d41006e5a78c3b14f612e400088f5116625944b88b7b16522f4c42688ff20221ff485a8a7310ba23b4485890d110e1cec00d90eb049617a40ab8691123d00de3e78c5d1a12259c2d5867e802b28e400a8a3b000e024401e86bf13a600dc29887cf12ce29041618a3c8123005451d8a4313a6001c52080d30d7e1f3c4b388b306f644bc05481930121034e35f87cf12ce2d3c3188b8701862594594896d126a2dec349839f11fd034617a874303dd032e22a80c9853205fa054c6bf0f9e2594594896d126a43dc4b38fc50c622e1c5a780c312e22134064812d073e400c12b80a881931afc318876d21ee1a4c01683771156042c89740c38e721fb4124866a817f1afc3e78965165225b449a896701720db45d640b9969e0dac35f86310eda3f143ff8e5b202902be3e78965165206d4428805986ee2eb2019c7bf0556256c7c2884314e636d44778837091e0f4a010c851185e228c22740159472005402c8c3d007a008200ac00700b2274c2c080370efa00f446180af002a1b2c5028ab3144e14443e889651c4a137200ac007006600f452c87cf12ce25944b88b8711662134334866b0e96063426e800703ae1df42c08e250a22145c51388a9156628141f9835d10aa00541354033800e00f4019866508b61372019c007007a137400387cf12ca160471285110066289a057c059000e00f40048007138a3d5c0a2896680b302bc4e9809916020162056c0ad0f5d02c61ce8ea6815f001c4e980f901324d4c395894b0c9a1dd4391872102661b7c8b98fc7029902b68b9872081472f4c59485110c1241045b8895b13521dc2050c9650a221824550915c813f24ac7e48faf152d0246087811105a101e6088866b1f2e092459e406d97a62ca428890012082256c21182790ee100de06a8a0d08e228e403689d3013202743e88967166222cc5a78f6b00f21ef401b406d88e2283451c80070fa2259c5a7806d0b0200f42858021118624240048bf680db1f444b388b3169e2cc44e9806d01323dac048803704ce01e2036c7d112ce22cc5a78b3113a6026453d8f6b129601cc036803723f22872036c7d112ce2cc45a78cd91ed61efc15282a71f2601b429f4099800e290203cc0790fa102463e889670f7a1efc1338090806f1eec31b8635089600da036cab90876290c0368a1c812b320463c900d04ea3e12048cb8716622d3c09b89091ed63364084408f81da36fc0e940858a123ecc15382a50f9a259c28a8cf11f7d01e64b381370f9a259c5a78f6b170e24b442f8851199a3ecc1538f931b2a427a02fc05f0f9901be84f91ed0496090a036c06d00de177413e40758fa225945e98b2912b6151a038c5dd189901be3ba864d00da1cb4704406789ce13bc221894f1922019a036c7750c9a1b7c7048adb086607444a7806785162a7a02fc9d112cd01664a5935280ab0a3c1f34051a3fa4c045364049851212c488d4045850e1154020c50d063603cc01a402f93d2278c62389e0803b142c6e0400b897a0caa003c02f000e33bc44c8125007a00742c0800b07860d6424a8d72807f1b144fa402f805e0352019c11f00a900be51c803f003a11c401787d112ce001c00e85810a1600f41e18d3f092a00ca01fc00b000e202401f83c30a5900fe017800b0fe2007423887d112ca001c4e9803d0786125471289e2805f28e401f8007003a11c44e98581105600f43be837119ba00bc41987d312ce2cc406f88330fa6259c45980d700da023a01fc00b000e010401f8a0e8083202428380550a5900fe005801d08e21f444b2800713a620ac01e877d19ba284c11089e2806f0114166865b0cc1007606a8007007a001c1e1801c804b0c5c0d4807922364e3a00ec037003a0abc00380250fa21f3418086bd1c0200fc7fe90750cf61d6c050403f8d7a0abc8e68e5d0192474c09087c3170a20ac53f8478803b02544b3896517a625b449a896f0016001c404852d004a007401b8581147a287451d89e7160e2564155803f13761b1c02889fb105633bc44c87510dd62f343e584c51f0500fe00e800713ce259c00588090a5a160451e8a3b12b20aa450e896517a625b449a81d70192070405f89fb18f61d9c213860b107a044a00ec2af000e002c1c083ab003a3dbc5cc820500ea1c1407391bb05062f741e782fe806f00943a8803680770abc18b8b66804b001c01e8025147100de003882b1aaa208c0a19180804b28f40128095000e20ac91c85d9001620241e1852d24ba181415782c10b02279c01b8c8d0fa21f3463f83010d7a048c5c28359098a08cc3d783710f06318c16b89a4806f18cc4b3896512e22cc447a890916a22134056853b0a7a16d42d98519055603641f7810501b60cc42438837107e1cc41098a7310de09b4038831307790096157800700160e041d5801d08cd001e06a8a43006e) (q (ReplayFast.packedGroup 6 0x1f440b089651652057a0bac5a1000105be21c83c5046105a6000828b03362e2a0accb4f129642c40ac41638002191466a41618fa2259c5988b4f0a76435a07ac5dd01e9057e2ee8a1913c632dc504415d8002072c18b80e882b300044f689b113d21b340dc4153825a006c0a980cf02ab30f42e54153800203c400d86df0fa2259c4b28b4f1652172c39581530ab2191401d8c9d19aa1f2c521845728a21d8423641538dbe19343ba8b0122ce1ec44ba829e8277000436f864d0eea2c0456d83d122ce0744219825b0c3a503c22f84570ab904562d780008037006c04c4109822a037a012c9110001006e00080250d7a04ec00d801503521e2c0f18e5d020a192407c841308f1006e08480250d7a04ec00d80eb028b28ec08dc6c7137503ae00082af03520c2c0f191cd1cba0c5c85380f90242395c0139181053a1e0c28080ea8213009409d801b0b021f444b38b4f00021af41578225021206f400a4025803600f40a98025023504ce2138b070289046e00d85810f9e259c4b6896512e22d3c49a8bd3109a28ec4d089e70b962e0c1b185e3026628f450e873304d22c1c42e402582a604ec00d803d0b021f3c4b3896d12e22d3c49a884d1476046c01289e713422e0c2f085e3147a26ec4fd85cb06c61cd496d83af0266214a012c001151a009208dc5810dd6046c4f381cd1419054e09d801b000202cc2c082af044a0c640a4814d02a3017c506414d80020c6415785bd1396021c0d1810b20ea18742af84091f75052696980008213000437582af044a0c646258cd51c021c1c1ad81091fca09ec506414593be01fa0a1c05f133504ee00d803d129604e409d86bf105227aa09dc82913d104e651887ce823f259c5a7811e8037006c04c4137852a092c0f441338732427200dca4301e2006c51d80010fa2259c4b28b4f1652172ca28872b0ec21d8c51e864717861c8c390813325aa1bac8b940db800206a472e91cd03b6041434680f902424d1c06d8260826b0a1c3238094823700040fb856b03b9005600a89ff0da226fa063c001050e089404acced0001006e04c8a43003629143e8940313d2259c4b28971012a2d3c594884d270642c480690a1017f12e4829401b803627aca2983630fa22de46e8896512e202540488b29109a416c1de401b8d7e1f3c4b28b290c6225b449a939912ce2e1c5a780c312e221344f380bf0036046c34980958736400a00dc3630736006a019cb510d7e18c449a8d9f0556256c43d8baf012a031c019412f82f22952096c2c1000104ae3028040824b0e8c80a41238ade00aa08fc7eb023b1774506411b8c263a42089ca1d038228ec4fd8a3d0af2109c31c8b2681bb0db480b400181aa11c400040c183860672000c0d50132000401e80090181033606e9041019a36d207ec3a9205102f631c896712ca2d3c49e8b290fd61c242d58da0810b12dc1ba905280ff254c00881bb03ce1a7a03bcbb10dda08dc32384ea80e30a140e44041969e24f43f587090bb211f200dc9cd1f9d005636386c51365000606a89d30132000400a807114190056000809913a60dcc521801b002a086c4fd8077137601043688ca9147a44bc4b389651172178c5a78b29152e1ccc44e4077802a006c0008a4301e201fc03b845d079501fe0008a430132274c4f384831e0e1f42000c09913a60dcc521801b002a021450687d1189a37444b3896512e22dec2f388b300022ca44268f1513ce27341ce807f143a4e94369854710ba2fe4443893702ad021600d8015050a02140ef81c913cd021600a821b0132173407e407784361b5405e8f4b0c8a2fc403b832f154629ba03fc2870daa191403f84c7056a021207ec7d112ce274c00089e681ef1ccc84b8850810b03cc4c6800d097d010610b891b1d45006e06a8a430082077c00d80150cb2283451d89d30132279c4dd837301fa1b1c897896712da25944b885e50bce17745a788b3126a2ca44268a7b216a27344c98a3d20a601fc0c78379143a0a043b6808480ff023c143815b019603da020c0d51486075c00d80f100fe28ec4e98a0d01320dcc3e88c4d1ba2259c4b6896512e22dec2f285e7169e24f449a8b29109a23fc85a89cd072a01042bc8a3d1d1218e46708733102e3d9444a84db16fe05a43874041813228344e98c4d0bba1f444b28bd312ce22cc5a785e70bca17641b98dd1002a196437f808f04c6414c568815b01ee0de4125828b008228749d291f90f1e18142b382a51f0903de15b815b008a00d407b83a906a501fe4e98099066a279a00dc01b01a901de376873f158e129c208807e8037290c03b8531002a196408987d112ce25b44b28935165228ec4e98099143a26ec85a87fd00361b1c31c87631902300c28a411380ee077c4f380150a3a28ec4e98099137603f44b28b7b165242d415b80ad03d62f1451e40ad856e147469181030c9205c40b6849c81570bc4013407793a6290c04c80ab0fa225c4426896512da24d44b388b3002a00044f38b2903ae01da055c0ab0fa225945948967002a02645a7800114f6279c39582b702fa103c0788cfd060a0d0c40688110ec20e5414d81131b4e046c3f940ab93a6047404c407fa092147437686470e7e02b411b8271240e003c03f80aa823b290c00a80f1023a1f444b8884d12ca2ca44b6893512ce22cc19a81d713ce01de15b80771476) (ReplayFast.packedGroup 6 0x4c052804c814f0ddc34940a58002006c05280c10dbe049c05340c1816647f40a840a580020c6400d82b1010e16f44e5895d06b641b40b9852b01d217648fe8b52809b004c000801b0632029435e91fd009a029e37d83a908910296000831900360ac43e68967170e2d3c02fc05f147a438c51c405f803600bc02d828a8027004c04c4057813e03da009c05f01e2004c05980c102a20004060801b014a0ac455785bd1396015c1ad906d12f204243e6872b12da07fc49a876110c9017e0008013086e1134059801b014a1214506805f13a203ec4818989025e00742b9825f0c12256c7708279018a1aa2009c0130131029600083230dc237749478127047d016e000808f00b5004e00080130646030452180a5014d0306000832300360ac435e82551bba072c093913a814f000400d82b10f9a259c51c81b91479029600d8b0104aa00bc14580678002066c106402f8036023c0ad802f0065016e1178bb30caa41b43a184f68027000421b86f9002612140ae81e103e20a2c506813114861f344b38b8712da24d45a78b7b005e00cc0a79301147a28e42f28a3b143a030c6cf849e8067000400d808f16ea0e541d492fd006a1814064402f80021f344b38b4f00360d6c8368b530aee1d0c012c5d903dd006e000801b060200cc0128ffd005e06a48e68e5d020a048406c82590182016c00091cd1cba048483980f903520414376847901d6104a02dc493000100be017802500360c4c073402f800200cc01e894b0036009403b81070c660abc180802f0a821b2c08b402f8002006c0128033007a041c31982af1ffa0c0410580690d7e045a012c001003600bc019802500b600543be80a480b700cc00d802f00b6160403380f50166017a012c0010036009411280330602029c06b8001055e07b48c08b4281af006c017811b01fd029e000802f00360c0401286eb044a312c1578cd50e0e0d6c02d80330b02019c07a85dd16a5016e000802f004a2bd40a6402f804a006c18080dc804b0004019803d003600941578067060205644b3802f10661f32017c0010036009401780f5006600f408782af00ce1604180838d0d7a47f402686fb03da0ecc5a1402f8002006c0128033007a043c15780670602021c2de89cb12ba067c86f835b0e8e1e0c4bc80a523f9009601280330b0200f402d80d704aa1f344b38b31005e029a06bc3030001016e0008033007a00941578aaf0b7a272c02b818706b603e40858141082a0f540d682552602016c4bc8c9501ad009604c800100660094105803d00b610dc2c081310231047e68382da8233047c3e64117800225e48708c948213000426284c30281029e08480d68067029c00d8301006614d400082af0dc205740e59291251e2ef489d814b12d2049c8cc40a780020abc019801b0602045c7fe8e7d0512446c5de8d7103a230540538b5502f5045e0fc800081ff0c444df40f5862226d206ec001055e036e112814880ef0c4c4d1406986262692033c31101a500ce00d85350132000407882af00360c040348067006601dc09840678002036c00d8a8d00ce095421b831302322692033c7cd12ce25b44b289351652019a034c00101b603c4157801b060203740348077829239748e6822509a203e409081c701b20a7403b4069803601a412a8485047101a608e806881bb0004157801b00ae08e206dc001055e006c18080dd01ea00cc35e8131029239740d487c30c9203e4082868d01b6104a019c0010f9a25945948a3b14865144019876314722f0c51e40338f9a259c4b28bd3165225b45c3863113ce287450693a500663eca07ac01b01ea08e206dc00117861be406d40f580020a1c242828901fe029c22a83b50b12051c83f817e81bb000400d8a8d0472000400d83010a4e10dc4e585bd01f2042c0d28117004d015e02b8000819f1f344b28bd300be284450490d513e902e64e383151359019e5a78a3913ce037451d80b9148500a60148277049e055a02ac439050e0ad43eb401b8132006c02a80cf02a9015609c80670fa2259c5a7805501ea1faa02ac01b00aa1cac64e83e90002006c0a9805500ce04e436a89730c8a0abc04a8c430a0e057a033c00100aa054c09c8067003505d6322809482c303c461088c6807700ec00041398002015400d86d502c63d2c0138089027230f400087ed06b60acc31e41398002006c02a872b1d52068c31e40cf825a033a092c9c70da2281a050c0a11411019e36a89730941015602a894b02a6019c02a8138805f252c5c38b4f0fda35a41b189e90c6600ba033c82900cd04561ad811480cf278436589e880ab00f40a9805500ce05e441987cf0dfe006c347806d12c9019e01e805502a6019c0bc883302c204940e68a18824b01540a9817910661f3c4b38b4f00ce05848588971109a259459486ff00361a3c45081250bba1fa427d839b1c520ef4271826d0ee105864f089e307ea27a2036ca1d13f601b452140678036000428e85a080ab054c0bc88330f9e259c5c38b31169e05d402a872b1b7e1fb4000835b020220cc1b189e113c627a401789b105be460c7ce86710c6a23344cb405580361dd402a815300cd0156000801b02a605d43ba864d050e058420d8055143505860008161003505ee00080ff223607445c8939d279505d600d828502e905e6580801a82c319342778a1a82bf))) (q (q (ReplayFast.packedGroup 6 0x144001804301760fe201ac045013e293a00ec00f2602252c00a8007006a3ff43e9892f12f20dd44b6896512de044449a8bd310fa00740268a19138e29544d6856d14b614b451485e525b614e45888839206229ca026c035002a001c7fe87d312ce2e1c0078a3d147201346328a0c803b0054007894b006a001c7fe87d312ca2ca44b38b87125e4c04143801d1f2e290c026c015000e3ff43e98965165225b449a8b7b129625e41ba9301147a28340268a3a806b003c980894b002a001c29882851ffa1f4c497897912ce25945c38b2900f20076980894b148a293452392ef02563682007c6ff002a001c0078035005e007402f87cd003e259c4b2899b141e28444da8a091f8a014c0d8405f800e005450c89c7149a29544d680b91452177470688f91eae18c41fb83ef00d601944b3896d12ca40bc5c38849126a2f4c3358ec720322c1c0488a72805f006c02d828b005d00d600786ff002a001c7fe821f12ce25b44b28935165200d4029892f225e093400f8a19014e283a029c0a5164500d6143802e801f006c007801500561bfc0038ffd043e259401a8062809f091c125911e808f001c4e389ad145204cc503404592561a4a01ac015000e3ff410f896712ca2ca44b6893511ea006c01a912f143a0d6c09f8a42806b2e1c2f18a1d147226ec52187fd1e0a1a4a015c0c1050a034404780e92702324c09c400f802a03c400d802b0a3a0304771808b1be205b49e4800f01de36fc09e9207009e1ebc0bb84e906c900ae28e80c101a2023c07480932702011411380aa802b006c00a802b0011007e28585dd00360cb43e68b531a06259c1bb837516622d3c47a8fe30fd612dc00f884111de22147e183c9024500ae01e801580564c044a5805303ae001c00a87cd12f2259c4b6896516f62e1c5a7893d126a2ca40a78067022217742f28375003e23bc01a8087008e19a41f78c95020e122c0b280fa806b14b401a8a4c808f00ac4a58053002a25e40eb87cd12ce019c1ba8b4f029e17944b28b2912da24d45bd9301010e017c05487fd018900d664a814b1f650056015894b00a6075c003801b0182004c07e8f81006a1f344bc896706b62d3c0a780670bb217741438455035e0c6c1839347061a0054064402b80a601bc37f81d700ce01dc00387cd12ce25b449a88f5169e2cc44b2801b065a00742ee8fe31fca018c0a190cb06ea14ec3f58065096e2d34829801f10820014665865d11de221401584df008d01de0098053000e05a4017c02f1485019e0038067133501be037805303ae001c00d80c100261f344b38b31169e050c0338fe31fca01841ad80c280cf286450780671421011e246804680df006c04782870182004c07e815b019600d2029c0530026006c060806f12f2061c1ad80d880df1f344b38b8714722bc451d4037a602001c5268a4725de01dc01b4053929600f40294067862602a2029c007047205344a586ff0f9e2594033805300c728840518a5480a705343e7896d126a25945e9806712ce2e1c5a7894b00361bfc29881d7000e0cb408d8a29149a26b428887390e6e18c40318b0713be22b44a8807b00a6400c048885500de29cc46d83f9084e1a7208dc1d7015228e2033c94b00361474060801300ce348c0458653025e0be408d82e8829b252c076c2850036001c06080ed01a2023c074802706a602241788f388297059c07d40078036001c096c03d001101be096806e800334ac0004147840600020a0c479000104fe1ec8000827b158400041398a9a0002097c4ff0001049e72e8000824311fc000411f8f72000208ecbc30001046e473800082332d9c0004117957e0002089c2b30001043e11a8000821b2a34000410b8ad6000203ec07d000104260f18000807304b401c410596ca000207fc973000103ee096889081f3473400040f597120002076c2ad000103ae9d6800081d341b400040dda14e000206dc12d10b50226044800081b30b6c00040d785aa0002067c2e100010326171800081870b7400040c185620002059c37f0001020e16980008093068c00040198352000200ac19b0001004e18b8000800f026452180010026006c15880c30182001c00a86450d7a058c00c40078002004c00386450daa3354060801b0562030c00cc1610ea61332003c0190182004c000801b0562030c0598225099a1d4c00380cf13960d6c36d85d916a5001e000831900360ac40038049023a047a00cc0010182006c15880130186006432286d519aa0584000873f17620dfc076808305663dea011c0230001031e51080c50a12256a062cb2914422844527850916e21f62011c05b0516341200cc001018a030400d82b10026030c00c8319044a13340118753018e04f409f811300b6023c0ad84f701920a2c19f803281930004158805b011e0a34145939d06a60c7c16c810c818f0004266822513960bd436d40c5818e004a061c0010646036a060c013003600041128c4b0999004e0098098814f284449580a6814b47f42ee85e1136a283c07a8a1108c21dbc0574087a602291452383750099017e5118a21009b1db424f4013802602cc026883300be0544009804d0002021c419801b05620c642de89cb12ba324c1ad817316a625e429785d90e56252c2af89911415017e0008013009a20cc3e68967170e2d3c521801b05620c6402f404d9486) (ReplayFast.packedGroup 6 0x30462586fb01d2009c1d480e4802f006c060800d002a00047a580e90d7a0064089804a802b004c00089bb0d9a28e2009c01300760032009c013013a0002009c15d001b006c09680150002006c00680e30d8e1b14069810f01bd0036006814500010036006801f0042008c2ee850b00021af400a80ff000e005c08e801b0182042407c8013013618bc030934701ea2cfc61f8989072a2e04034900d020d008e000803f1421008600a810f0035003600a801f00021af4003801b021203e43e18649268e003200fc0150002006c0078144803302240858bb10209005609880018002006c004803d0001002e4b28b2917a6038400d801d019a000e36a80c1098e0ea425d40018132000c003801b01820004180800b02323ff2005c00b0002001c5c0806900060c0400d80c1000e3ff400c80dd0292047472b8107072a2b0a006c12701662ec408e800c8017000400180070036003c7fe40018042005400587cf000600044b28b2912ce2d3c598865900b2001450c85dd1a1206243958368800b007c0028a128043005400587cf000600044b38b4f12ca086c32280070036030436a800f1e96058c07480270112033c0c38021135a271c5038b03036e099435b92991aee0392010c6d502c63d2c0138101165228f400fc09f01ee1ccc81040158002000c00a80030036007636a8645018205d4145804903a203fc6478ae9003a1ad40598d7706a50056038801a8017000c000800b002300ec32286d50eea09cc56381bf0d65002e00a8000800b17747f29091010a0622000c0110016000452187cf12ce14c44b28bd316522d3c00f80c70f9e259459480b112ce2d3c865896d126a18e4806876d073e001200fc7cf12ce2d3c86580070a6225c4426896517a62ca44b68849000619644d38a4f144642d480885091036256c03a885d06ea2fe446b897921420e5400f89c1009e04dc05b80b517da3efc21483fa803f001c00d80c10032004c06e82f88023290c37f800b00021f3c4b38b3112ca2ca45a790cb002217747f2909100c63d4c4958189049a42d474d401180061cfc00d86471f4e016c145803306b603a40128b52800b217453987331a1237442f283ac8003002c3e78967169e000c000801f000e26b48658a5b14aa18e4298856312da24d447a8b3100360cb400885dd0a163f8c68480f512b2019439982010026036c46f89c7000a059c665816b160610b200fc5310006006c00887cf12ca2ca44b38b4f1662000c32c85dd1fca424412690cb031212dc01490528023030414384cb020619240b8830d279201f45d8800d0242035c172809309650036087814118360982005ca0d001a002c3e789651652290c008857904bd0046142800d001628ec3e789651652006c4b6893512ce24f419690b5143a3a2451e85790ffa4044302863918f221d4020802d10861cd445388ef04dd003e00c86ed028e19dc5d8808901d5003600587cf12da24d4001801b001e284450c873d266e284c62e86990c0a107489484cb00b20032007c003003604340568a430f9e016451e8579147600364b28b2912da24d485a89930179002e506800b0006191c39f811d0dfe1f3c4b7887d12ca2f4c594896d126a2fd4424896711ea2d3c32c801b19fa008c02c8063008e3d4c49590b510ae21bc006800f136e27dc008807f0072007c40783b712f21fbc02780be803f1f3c00f8965165242d44b8884d12da21244b38b4f0d2e202c1278e9d077602bc2f087ee803f2594594896d1092203440886970772093a007c01b065a25ec8e790070a2218243b080971e3238d2006c007133a43544cc400b8006000639f801b0c8e04d46918c1511160034000800b20e1000e04c800f0005005600d80c1002a1934003811f045e074428f8081011a020c0fa4003803e252c01087cd12f2259c4b28b4f1652053c08880030bc217741ba8a19142600a604f8850800700ac00f894b000600844bc87cd12ce2d3c0a78111170e2594594893d147a290c51c8029213218cc6fc805d03163e5c42888eb005e28743fe8c731f922dc42568708805f0fa400d835f050e1b7c02a843902de4a6435c83d70a022e42015c01f129625e43e68967169e053c5c3893d03ae00a6088894b147a290c51c90990c6609247cb885101f623ac00281650915008600f894b000e00847fe8d0900521f3c4b38b4f0fda04445c38965165228e44dd8a3d1486017402b4029803e252c00380211ffa34242ec800300360a1404a92c3022e193c18680308043000c370801f129604544bc401f80061a3c00386ff00421f344b3896d12ca25bc5a7884917ea2ca443e802b1ffa00bc00f81431432283c4da80a3204624ac504807313ea004402c80350fd61fb42f0883910aa22244368039076e0eec4078029241900d639b801101222154478886d1d5600e4333911f0772416a010c003000e00ac7fe87cf12ca008400d80c1002a1bfc34780f1027601b2015cb010005008600d80ed0055007607986df23ea06cc6d1843306190056326851d2586047a001c003001f04b400d4003801e252c00a8007003a000c7fe8053125d000e00e800f2602252c00a80070036030419685311ffa00dc3e9892f1ba232544b3896d12ca17842f1835b06ea061c5c3893d126a2ca44288855019e19a446d8061006a271c52a89ad14b6062c96d85170042)) (q (ReplayFast.packedGroup 2 0x6001800d0002006c10d800f01be1b44069400380021af400a800d02c6005c00380130d1e006c008801d1ffa00243e8896716622d3c00c8125000600143f5872b193a10f41f4812903120282002c00700263ff400a87d112ca2ca44b38b4f1662005c32c85e30009006600a800d0036000435e81630c8a) (ReplayFast.packedGroup 0 0x35400d812d000e000c0738313001a0054000800b0fa1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h32 h44 h48 h56 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3206 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,Z4108,Z992,Z992⟩,Z1721,(R Z2379 u112 112)⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,(R u71 Z1146 71),Z1851,Z2583⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,Z1375,(R u120 Z2043 120),Z2703⟩,⟨⟨(R u65 Z835 65),Z3878,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,(R Z2217 u123 123),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,Z1749,Z2425⟩,⟨⟨(R u91 Z503 91),Z3512,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1216,Z1895,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3771,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1411 91),(R u121 Z2098 121),(R Z2747 u125 125)⟩,⟨⟨Z878,(R (R Z4024 u48 48) u112 112),Z878,Z878⟩,Z1549,(R Z2271 u112 112),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),(R (R Z4145 u48 48) u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z556,Z3593,Z556,Z556⟩,Z1269,(R u70 Z1941 70),Z2650⟩,⟨⟨(R u71 Z720 71),Z3810,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R Z2142 u58 58),(R u120 Z2781 120)⟩,⟨⟨Z925,Z4043,Z925,Z925⟩,(R (R u32 Z1612 32) u64 64),Z2306,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2551⟩,⟨⟨(R Z602 u5 5),Z3645,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u7 Z1977 7),(R u120 Z2680 120)⟩,⟨⟨Z792,Z3841,Z792,Z792⟩,(R u32 Z1484 32),(R Z2169 u122 122),Z2806⟩,⟨⟨Z964,Z4078,Z964,Z964⟩,(R u65 Z1682 65),Z2337,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4113,Z1000,Z1000⟩,Z1727,Z2394⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,(R u71 Z1153 71),Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3722,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u57 Z2067 57),(R Z2721 u61 61)⟩,⟨⟨Z847,Z3882,Z847,Z847⟩,Z1526,(R Z2222 u123 123),Z2844⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3291,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,Z1760,(R Z2431 u112 112)⟩,⟨⟨(R u91 Z512 91),Z3547,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1234 57),(R Z1904 u69 69),Z2630⟩,⟨⟨Z686,Z3778,Z686,Z686⟩,Z1421,(R u121 Z2106 121),(R Z2752 u125 125)⟩,⟨⟨Z886,Z4029,Z886,Z886⟩,(R u91 Z1572 91),Z2276,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3335,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1797 u67 67),(R u121 Z2522 121)⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,(R Z1291 u58 58),(R u70 Z1949 70),Z2657⟩,⟨⟨(R u71 Z727 71),Z3818,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2148,Z2785⟩,⟨⟨Z931,Z4049,Z931,Z931⟩,(R u1 Z1647 1),Z2315,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z433,Z3408,Z433,Z433⟩,(R u7 Z1116 7),Z1835,(R Z2562 u58 58)⟩,⟨⟨Z612,Z3656,Z612,Z612⟩,(R u91 Z1353 91),(R u71 Z1993 71),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z804 1),Z3860,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2193 u44 44) u59 59),Z2820⟩,⟨⟨Z977,Z4083,Z977,Z977⟩,Z1693,(R Z2351 u48 48),Z3178⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z1004,Z4117,Z1004,Z1004⟩,Z1736,Z2399⟩,⟨⟨(R Z472 u66 66),Z3491,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1163,Z1880,Z2597⟩,⟨⟨(R u6 Z653 6),Z3739,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1393 32),(R u57 Z2076 57),Z2729⟩,⟨⟨Z858,Z3886,Z858,Z858⟩,(R Z1531 u96 96),Z2257,Z2849⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3313 u96 96) u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨(R Z522 u67 67),Z3563,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1249 121),(R u6 Z1918 6),Z2639⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,Z2117,Z2760⟩,⟨⟨(R Z895 u66 66),Z4034,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u91 Z1578 91),Z2289,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3372,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1823 u44 44),(R u121 Z2529 121)⟩,⟨⟨Z577,Z3623,Z577,Z577⟩,(R Z1295 u58 58),Z1958,Z2667⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,(R Z1476 u125 125),Z2156,(R u120 Z2790 120)⟩,⟨⟨(R u91 Z939 91),Z4054,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1656 1),(R Z2325 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3424,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1124 7),Z1839,(R Z2567 u58 58)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,(R u91 Z1360 91),(R u71 Z2000 71),Z2688⟩,⟨⟨Z814,Z3864,Z814,Z814⟩,(R u32 Z1493 32),Z2200,(R Z2829 u56 56)⟩,⟨⟨Z981,Z4088,Z981,Z981⟩,Z1704,Z2362,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3246,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1744 u66 66),Z2420⟩,⟨⟨Z481,Z3501,Z481,Z481⟩,(R u120 Z1193 120),Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1404 91),(R u57 Z2083 57),Z2738⟩,⟨⟨Z872,Z4020,Z872,Z872⟩,(R u32 Z1537 32),Z2264,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),(R (R Z4140 u48 48) u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1780,(R u57 Z2499 57)⟩,⟨⟨(R Z550 u44 44),Z3569,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3793,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u61 61),Z2135,Z2771⟩,⟨⟨Z902,Z4039,Z902,Z902⟩,(R u32 Z1595 32),(R Z2301 u61 61),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3378,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2541⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,Z1312,(R u7 Z1971 7),Z2676⟩,⟨⟨Z766,Z3835,Z766,Z766⟩,(R Z1480 u125 125),Z2165,(R u120 Z2794 120)⟩,⟨⟨Z952,Z4058,Z952,Z952⟩,(R u65 Z1675 65),Z2329,Z3096⟩⟩,⟨⟨⟨Z450,Z3433,Z450,Z450⟩,(R u7 Z1130 7),Z1847,Z2573⟩,⟨⟨(R Z628 u69 69),Z3708,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1371 91) u123 123),Z2005,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z828 65),Z3874,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2207,(R u120 Z2835 120)⟩,⟨⟨Z986,Z4104,Z986,Z986⟩,(R Z1715 u2 2),Z2374,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3207 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,Z4110,Z995,Z995⟩,Z1722,(R Z2381 u112 112)⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,(R u71 Z1148 71),Z1852,Z2586⟩,⟨⟨(R u6 Z635 6),Z3718,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1386 32),(R u120 Z2049 120),Z2704⟩,⟨⟨(R u65 Z837 65),Z3879,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,(R Z2219 u123 123),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,Z1751,Z2427⟩,⟨⟨Z504,Z3517,Z504,Z504⟩,(R u57 Z1223 57),(R Z1900 u69 69),Z2623⟩,⟨⟨(R u70 Z677 70),Z3773,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u121 Z2100 121),(R Z2748 u125 125)⟩,⟨⟨Z880,Z4025,Z880,Z880⟩,Z1550,(R Z2272 u112 112),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),(R (R Z4146 u48 48) u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1794 u67 67),Z2511⟩,⟨⟨Z557,Z3596,Z557,Z557⟩,Z1274,(R u70 Z1944 70),Z2651⟩,⟨⟨(R u71 Z721 71),Z3811,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2144,(R u120 Z2782 120)⟩,⟨⟨(R u91 Z926 91),Z4045,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1613 32) u64 64),Z2307,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z424,Z3386,Z424,Z424⟩,Z1105,Z1832,Z2553⟩,⟨⟨Z607,Z3651,Z607,Z607⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2681⟩,⟨⟨(R u1 Z795 1),Z3854,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2170,Z2817⟩,⟨⟨Z973,Z4079,Z973,Z973⟩,(R u65 Z1684 65),Z2339,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4114,Z1001,Z1001⟩,Z1730,Z2395⟩,⟨⟨(R Z468 u66 66),Z3472,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1155 71),(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3733,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u57 Z2070 57),(R Z2722 u61 61)⟩,⟨⟨Z849,Z3883,Z849,Z849⟩,(R Z1528 u96 96),Z2251,Z2845⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z3292 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,(R (R Z4132 u48 48) u112 112),Z1043,Z1043⟩,Z1763,(R Z2432 u112 112)⟩,⟨⟨Z513,Z3550,Z513,Z513⟩,(R u57 Z1235 57),Z1905,Z2632⟩,⟨⟨(R u7 Z688 7),Z3780,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1427 u96 96),(R u121 Z2107 121),Z2753⟩,⟨⟨Z889,Z4030,Z889,Z889⟩,(R u91 Z1573 91),Z2278,(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z391,Z3337,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1798 u67 67),(R u121 Z2523 121)⟩,⟨⟨Z574,Z3616,Z574,Z574⟩,(R Z1292 u58 58),(R u70 Z1950 70),Z2661⟩,⟨⟨(R u71 Z729 71),Z3820,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2150,Z2786⟩,⟨⟨(R u91 Z933 91),Z4051,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1650 1),Z2317,Z3052⟩⟩,⟨⟨⟨Z434,Z3412,Z434,Z434⟩,(R u7 Z1118 7),Z1836,(R Z2563 u58 58)⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,(R u91 Z1354 91),(R u71 Z1994 71),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z806 1),Z3861,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2194 u44 44) u59 59),Z2821⟩,⟨⟨Z978,Z4084,Z978,Z978⟩,Z1695,(R Z2353 u48 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3236 u59 59) u64 64),Z187,Z187⟩,⟨Z1013,Z4118,Z1013,Z1013⟩,(R Z1741 u66 66),Z2401⟩,⟨⟨(R Z473 u66 66),Z3495,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u32 Z1168 32),Z1881,Z2600⟩,⟨⟨(R u70 Z661 70),Z3742,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1394 32),(R u57 Z2078 57),Z2732⟩,⟨⟨Z860,Z4015,Z860,Z860⟩,(R Z1533 u96 96),Z2258,Z2850⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,(R u121 Z1251 121),(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2122,Z2761⟩,⟨⟨(R Z896 u66 66),Z4036,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u91 Z1579 91),(R Z2297 u61 61),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3373,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1824 u44 44),(R u121 Z2531 121)⟩,⟨⟨Z578,Z3627,Z578,Z578⟩,Z1306,(R u7 Z1965 7),(R Z2673 u56 56)⟩,⟨⟨(R u32 Z745 32),Z3825,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1477 u125 125),Z2158,(R u120 Z2791 120)⟩,⟨⟨(R u91 Z942 91),(R (R Z4055 u48 48) u112 112),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1661,(R Z2326 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3425,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1126 7),Z1841,Z2568⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,(R u91 Z1362 91),(R u71 Z2002 71),Z2689⟩,⟨⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2201,(R Z2830 u56 56)⟩,⟨⟨Z982,Z4089,Z982,Z982⟩,Z1705,Z2363,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3247,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4123,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1745 u66 66),Z2421⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3505,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u120 Z1196 120),Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1405 91),Z2086,Z2739⟩,⟨⟨Z873,Z4021,Z873,Z873⟩,(R u32 Z1538 32),Z2265,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,(R (R Z4141 u48 48) u112 112),Z1057,Z1057⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨(R Z551 u44 44),Z3570,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3801,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),(R (R Z2138 u44 44) u58 58),(R Z2776 u56 56)⟩,⟨⟨Z905,(R (R Z4040 u48 48) u112 112),Z905,Z905⟩,(R u32 Z1601 32),(R Z2302 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3380,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4161,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2545⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2677⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3837,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1481,(R Z2166 u122 122),Z2796⟩,⟨⟨Z954,Z4060,Z954,Z954⟩,(R u65 Z1676 65),Z2334,Z3097⟩⟩,⟨⟨⟨Z451,Z3434,Z451,Z451⟩,(R u71 Z1139 71),Z1848,Z2577⟩,⟨⟨(R Z630 u69 69),Z3710,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2035 u8 8) u48 48) u56 56),Z2693⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2209,(R u120 Z2836 120)⟩,⟨⟨Z988,(R (R Z4105 u48 48) u112 112),Z988,Z988⟩,(R Z1716 u2 2),(R Z2376 u112 112),Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3209 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4111,Z998,Z998⟩,Z1724,Z2382⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,(R u71 Z1150 71),Z1860,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3719,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),(R (R Z2059 u72 72) u112 112),Z2706⟩,⟨⟨Z840,Z3880,Z840,Z840⟩,Z1517,(R Z2220 u123 123),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1752,(R Z2429 u112 112)⟩,⟨⟨(R u91 Z506 91),Z3519,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1225 57),(R Z1901 u69 69),Z2624⟩,⟨⟨(R u70 Z679 70),Z3775,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u121 Z2102 121),(R Z2750 u125 125)⟩,⟨⟨Z882,Z4026,Z882,Z882⟩,(R Z1560 u27 27),(R Z2274 u112 112),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3331,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4147,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1795 u67 67),(R u121 Z2516 121)⟩,⟨⟨Z563,Z3611,Z563,Z563⟩,Z1275,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u71 Z723 71),Z3816,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2145,(R u120 Z2783 120)⟩,⟨⟨Z928,Z4046,Z928,Z928⟩,Z1640,Z2309,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z425,Z3388,Z425,Z425⟩,Z1110,Z1833,Z2554⟩,⟨⟨Z609,Z3653,Z609,Z609⟩,(R u91 Z1350 91),(R u71 Z1988 71),Z2682⟩,⟨⟨(R u1 Z798 1),Z3858,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2181,Z2818⟩,⟨⟨Z975,Z4080,Z975,Z975⟩,(R u65 Z1685 65),Z2346,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,(R (R Z4115 u48 48) u112 112),Z1002,Z1002⟩,Z1731,Z2396⟩,⟨⟨(R Z469 u66 66),Z3483,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1156 71),(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3735,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u57 Z2072 57),(R Z2725 u61 61)⟩,⟨⟨Z854,Z3884,Z854,Z854⟩,(R Z1529 u96 96),Z2252,Z2846⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u120 Z3295 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,(R Z1768 u3 3),(R Z2433 u112 112)⟩,⟨⟨(R u91 Z516 91),Z3555,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1237 u27 27),(R u6 Z1912 6),Z2633⟩,⟨⟨(R u7 Z694 7),Z3782,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u121 Z2109 121),Z2758⟩,⟨⟨(R Z892 u66 66),Z4031,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,Z2280,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z575,Z3619,Z575,Z575⟩,(R Z1293 u58 58),(R u70 Z1951 70),Z2662⟩,⟨⟨(R u71 Z730 71),Z3821,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2152,Z2787⟩,⟨⟨(R u91 Z935 91),Z4052,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),Z2320,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z437,Z3415,Z437,Z437⟩,(R u7 Z1120 7),Z1837,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,(R u91 Z1356 91),(R u71 Z1997 71),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z809 1),Z3862,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,(R (R Z2195 u44 44) u59 59),Z2823⟩,⟨⟨Z979,Z4085,Z979,Z979⟩,Z1696,Z2360,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3237 u59 59) u61 61),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,(R Z1742 u66 66),(R Z2404 u48 48)⟩,⟨⟨Z474,Z3498,Z474,Z474⟩,(R u32 Z1174 32),Z1883,Z2606⟩,⟨⟨(R u70 Z664 70),Z3743,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u57 Z2080 57),Z2733⟩,⟨⟨Z863,Z4016,Z863,Z863⟩,Z1534,Z2259,Z2858⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3318,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨Z532,Z3566,Z532,Z532⟩,(R u121 Z1252 121),(R u6 Z1923 6),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),Z2124,Z2762⟩,⟨⟨(R Z897 u66 66),Z4037,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1584 u96 96),(R Z2299 u61 61),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1825 u44 44),(R u121 Z2532 121)⟩,⟨⟨Z579,Z3629,Z579,Z579⟩,Z1307,(R u7 Z1967 7),(R u120 Z2674 120)⟩,⟨⟨(R u32 Z751 32),Z3830,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1478 u125 125),Z2161,(R u120 Z2792 120)⟩,⟨⟨(R Z947 u67 67),Z4056,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u65 Z1670 65),(R Z2327 u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3427,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1127 7),Z1842,Z2570⟩,⟨⟨Z625,Z3701,Z625,Z625⟩,(R u91 Z1365 91),(R u71 Z2003 71),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z824 65),Z3868,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2203,(R u120 Z2833 120)⟩,⟨⟨Z983,Z4102,Z983,Z983⟩,Z1707,Z2365,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,(R (R Z4124 u48 48) u112 112),Z1031,Z1031⟩,Z1746,Z2422⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3506,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u120 Z1202 120),Z1890,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1409 91),(R u121 Z2093 121),Z2742⟩,⟨⟨Z875,Z4022,Z875,Z875⟩,(R u32 Z1543 32),Z2269,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3322,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),(R (R Z4142 u48 48) u112 112),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨(R Z552 u44 44),Z3589,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1260 121),(R u70 Z1938 70),Z2647⟩,⟨⟨(R u71 Z714 71),Z3803,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R (R Z2140 u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4041,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R u32 Z1609 32) u64 64),Z2303,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3382,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,Z2547⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,(R Z1318 u122 122),(R u7 Z1974 7),(R u120 Z2678 120)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3839,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u32 Z1482 32),(R Z2167 u122 122),Z2797⟩,⟨⟨Z955,Z4061,Z955,Z955⟩,(R u65 Z1679 65),Z2335,Z3098⟩⟩,⟨⟨⟨Z453,Z3437,Z453,Z453⟩,(R u71 Z1142 71),Z1849,Z2579⟩,⟨⟨(R Z631 u69 69),Z3712,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 Z1373 91) u123 123),Z2038,Z2697⟩,⟨⟨(R u65 Z832 65),Z3876,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2211,(R u120 Z2837 120)⟩,⟨⟨Z989,Z4106,Z989,Z989⟩,(R Z1718 u2 2),(R Z2377 u112 112),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3210 u122 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z999,Z4112,Z999,Z999⟩,Z1725,Z2393⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,(R u71 Z1152 71),Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3721,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1388 32),Z2064,Z2707⟩,⟨⟨Z845,Z3881,Z845,Z845⟩,Z1525,(R Z2221 u123 123),Z2843⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3263 u123 123) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1754,(R Z2430 u112 112)⟩,⟨⟨(R u91 Z510 91),Z3524,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1226 57),(R Z1902 u69 69),Z2626⟩,⟨⟨Z682,Z3776,Z682,Z682⟩,Z1417,(R u121 Z2104 121),(R Z2751 u125 125)⟩,⟨⟨Z884,Z4027,Z884,Z884⟩,(R u91 Z1571 91),(R Z2275 u112 112),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1796 u67 67),(R u121 Z2519 121)⟩,⟨⟨Z568,Z3613,Z568,Z568⟩,Z1277,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2147,Z2784⟩,⟨⟨(R u91 Z929 91),Z4047,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1644 1),Z2311,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z431,Z3390,Z431,Z431⟩,(R u7 Z1113 7),Z1834,Z2560⟩,⟨⟨Z610,Z3654,Z610,Z610⟩,(R u91 Z1351 91),(R u71 Z1991 71),Z2683⟩,⟨⟨(R u1 Z800 1),Z3859,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,(R (R Z2191 u44 44) u59 59),Z2819⟩,⟨⟨Z976,(R (R Z4082 u48 48) u112 112),Z976,Z976⟩,Z1687,Z2348,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,Z1733,Z2398⟩,⟨⟨(R Z471 u66 66),Z3488,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1158,(R Z1876 u5 5),Z2594⟩,⟨⟨(R u6 Z651 6),Z3737,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1392 32),(R u57 Z2074 57),(R Z2726 u61 61)⟩,⟨⟨Z856,Z3885,Z856,Z856⟩,(R Z1530 u96 96),Z2253,Z2847⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u120 Z3301 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4134,Z1048,Z1048⟩,(R Z1769 u3 3),Z2488⟩,⟨⟨(R u91 Z519 91),Z3557,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1915 6),Z2636⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,Z2112,Z2759⟩,⟨⟨(R Z894 u66 66),Z4032,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,Z2283,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4153,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),(R u121 Z2528 121)⟩,⟨⟨Z576,Z3620,Z576,Z576⟩,(R Z1294 u58 58),Z1952,Z2663⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2154,Z2788⟩,⟨⟨Z937,Z4053,Z937,Z937⟩,(R u1 Z1655 1),(R Z2323 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z440,Z3417,Z440,Z440⟩,(R u7 Z1122 7),Z1838,(R Z2566 u58 58)⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,(R u91 Z1359 91),(R u71 Z1999 71),Z2687⟩,⟨⟨(R u1 Z811 1),Z3863,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1492 32),Z2198,Z2824⟩,⟨⟨Z980,Z4087,Z980,Z980⟩,Z1701,Z2361,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3245,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,(R Z1743 u66 66),Z2419⟩,⟨⟨Z478,Z3500,Z478,Z478⟩,(R (R Z1186 u8 8) u56 56),Z1884,Z2613⟩,⟨⟨(R u70 Z667 70),Z3746,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1403 91),(R u57 Z2081 57),Z2736⟩,⟨⟨(R Z866 u2 2),Z4018,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u32 Z1536 32),Z2263,(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z368,Z3319,Z368,Z368⟩,⟨(R Z1055 u69 69),Z4139,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z538,Z3568,Z538,Z538⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3791,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u61 61),Z2126,Z2770⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,(R u32 Z1590 32),(R Z2300 u61 61),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3376,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2537⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,Z1309,(R u7 Z1968 7),Z2675⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3833,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1479 u125 125),(R Z2164 u122 122),(R u120 Z2793 120)⟩,⟨⟨Z951,Z4057,Z951,Z951⟩,(R u65 Z1673 65),(R Z2328 u125 125),Z3095⟩⟩,⟨⟨⟨Z448,Z3432,Z448,Z448⟩,(R u7 Z1129 7),Z1846,Z2571⟩,⟨⟨(R Z627 u69 69),Z3707,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z2004 71),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z826 65),Z3873,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),Z2205,(R u120 Z2834 120)⟩,⟨⟨Z984,Z4103,Z984,Z984⟩,Z1710,Z2372,Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3258 u123 123) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1032,Z4125,Z1032,Z1032⟩,Z1748,Z2424⟩,⟨⟨Z501,Z3509,Z501,Z501⟩,(R (R Z1210 u72 72) u96 96),Z1892,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1410 91),(R u121 Z2096 121),Z2745⟩,⟨⟨Z876,Z4023,Z876,Z876⟩,(R u32 Z1544 32),(R Z2270 u112 112),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3323,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),(R (R Z4144 u48 48) u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨(R Z553 u44 44),Z3591,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1261 121),(R u70 Z1940 70),Z2649⟩,⟨⟨(R u71 Z717 71),Z3806,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R (R Z2141 u44 44) u58 58),(R u120 Z2780 120)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4042,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R u32 Z1610 32) u64 64),Z2304,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z417,Z3384,Z417,Z417⟩,⟨(R u70 Z1102 70),Z4166,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2548⟩,⟨⟨(R Z601 u5 5),Z3642,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u7 Z1976 7),(R u120 Z2679 120)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3840,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R u32 Z1483 32),(R Z2168 u122 122),Z2804⟩,⟨⟨Z963,Z4062,Z963,Z963⟩,(R u65 Z1681 65),Z2336,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z454,Z3441,Z454,Z454⟩,(R u71 Z1144 71),Z1850,Z2580⟩,⟨⟨(R Z632 u69 69),Z3713,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u120 Z2040 120),Z2700⟩,⟨⟨(R u65 Z834 65),Z3877,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,Z2214,(R u120 Z2838 120)⟩,⟨⟨Z990,Z4107,Z990,Z990⟩,Z1720,(R Z2378 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
