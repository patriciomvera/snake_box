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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203706269886) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 1441184869865881632) (lf 14832853197)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125765) (lf 6778806339)) (node (node (lf 10256524826167014998022) (lf 3490139) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 14966972619) (lf 61030211084363)) (node (node (lf 10537361557) (lf 3506559) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 122610110881943) (lf 131407411994831))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 1826911)) (node (node (lf 1319057) (lf 3260721) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 15772442787)) (node (node (lf 10330428896601853558792) (lf 3457381) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363446580124630417428) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 136903762043081) (lf 140753462198480))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 17046839422) (lf 15503515811) (lf 15503515811)) (lf 125908377215173) (lf 17114587343)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 119861129461846) (lf 3154468903) (lf 3154468903)) (lf 6241755211) (lf 129757741858980)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416508055) (lf 14698569875) (lf 15906726061)) (node (node (lf 8191210140627843104918) (lf 16643981317) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 52233044189211) (lf 17181909208))) (node (node (node (lf 9887797121271134814212) (lf 3375385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173604) (lf 109962437656616) (lf 828759099802173604) (lf 828759099802173604)) (lf 127007083520195) (lf 14967054497)) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 120409073901723) (lf 3506553) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 3422871587) (lf 12483354682) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 999920078253867210) (lf 140754468700348)))) (node (node (node (node (lf 548883) (lf 17249067257) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 139650057355316) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3277149) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 16040845519) (lf 59930564976683)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 999917878962176198) (lf 140203773452495))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3277107) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 88520954929289) (lf 3457383) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447573) (lf 6107619411) (lf 68726792478821)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 16711885013) (lf 140753461969072))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 109961363914776) (lf 3288670247) (lf 3288670247)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 7748434236364146507923) (lf 3473729) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 1892455)) (node (node (lf 50031738707987) (lf 3359091) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128022) (lf 51132995624981) (lf 139104127639757)) (node (node (lf 10625473221738958618640) (lf 17046683653) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 851282596235411612) (lf 52232909840411) (lf 140754200232120))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 828759099802157192) (lf 125355600674856) (lf 828759099802157192) (lf 828759099802157192)) (lf 118211393151171) (lf 17248788689)) (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 138553901154406) (lf 11879702701) (lf 11879702701)) (lf 5302214727) (lf 6913040425)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 972894631594852500) (lf 69826438291503)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 999919527894007962) (lf 69826438225983)))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 14161584323) (lf 14832804045)) (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 119859250413626) (lf 4094009387) (lf 4094009387)) (lf 972888033719779464) (lf 15504023779)) (node (node (lf 10671546515) (lf 3277151) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 114912858317001) (lf 13355938164705535475754)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 999917328870719638) (lf 16040960209))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 15436226662) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 12913288357382577569822)) (node (node (lf 3422740499) (lf 3473717) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 117661971955796) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 7315693605)) (node (node (lf 101715094446217) (lf 3391851) (lf 101715094446217) (lf 101715094446217)) (lf 828761849185206420) (lf 14430150867) (lf 68726792478765)) (node (node (lf 12819112095) (lf 14630469637) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 136903762026649) (lf 203416228479026))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 125354526933016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 140202699579551)) (node (node (lf 46732801122323) (lf 3457347) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 87421711769747) (lf 3506547) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 1531270608053633044) (lf 15906676909)) (node (node (lf 10805813401) (lf 1187975) (lf 10805813401) (lf 10805813401)) (lf 1135011022027194524) (lf 12765570287955624935450) (lf 208915598770268))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 138549740404776) (lf 58827831861283) (lf 58827831861283)) (lf 7896134315035445444742) (lf 999920078052524192)) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 139653681234026) (lf 1466419) (lf 1466419)) (lf 7449731143) (lf 8121000009)) (node (node (lf 6241361947) (lf 3473789) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 52232641470487) (lf 16040943823)) (node (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (lf 1144019321196232862) (lf 51133398294557) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 15235342531) (lf 16980353181)) (node (node (lf 139273) (lf 3309867) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 15772475619)) (node (node (lf 7895918115861830975622) (lf 3342691) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661834773) (lf 14027432137) (lf 131407546245291)) (node (node (lf 2214846487) (lf 11274616837) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 119311441764505) (lf 17248919761))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 16644186232) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 14967070879)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 128657088397396) (lf 3288719403) (lf 3288719403)) (lf 1053962173398221003) (lf 130307497681093)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416606375) (lf 14698602707) (lf 13429788191944442740780)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 136903761928345) (lf 15168323762))) (node (node (node (lf 630789) (lf 3277077) (lf 630789) (lf 630789)) (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 17248805085)) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3408249) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 119311307530389) (lf 139104127590573)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 121510733439179) (lf 1711436585126035516))) (node (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 1153042465383121056)) (node (node (lf 7822230220957885309060) (lf 3539287) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 14027448519) (lf 1621361843396739112)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 1540282755446259734) (lf 16040911023)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 1441185969646010416) (lf 68725718556701) (lf 140754603065566))))) (node (node (node (node (node (lf 286725) (lf 141304359002361) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 16980353243)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (lf 110514274869385) (lf 6778806307)) (node (node (lf 10256777031044682629126) (lf 3539291) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12148170915) (lf 16040714443) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3539327) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 122609976631447) (lf 131407411994799))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 8634112179769926238370)) (node (node (lf 10330428900450345598984) (lf 3359079) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464594523139899412) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 119311441666201) (lf 140753462198448))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 92369177608216) (lf 15503581351) (lf 15503581351)) (lf 125908377247941) (lf 17114587295)) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 125358687682646) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 125909249589412)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 12819259543) (lf 8043744303020015894674) (lf 139104127639781)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 51133398278171) (lf 17181909176))) (node (node (node (lf 1286289) (lf 3408153) (lf 1286289) (lf 1286289)) (node (lf 792726454291169416) (lf 116559507521576) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211393167559) (lf 17248805073)) (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719401) (lf 139653278580836) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 1071983720075411622)) (node (node (lf 120409073868947) (lf 3539321) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 990910679573217476) (lf 69826438324303)) (node (node (lf 3422904355) (lf 13422362631) (lf 3422904355) (lf 3422904355)) (lf 12819325103) (lf 999920078253867162) (lf 139104060407996)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 972891882211819716) (lf 7181459523)) (node (node (lf 10671562903) (lf 3342685) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 8781650092566125297862) (lf 61030076801099)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 999917878962176150) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 69825364418639)) (node (node (lf 3422724115) (lf 3375413) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 136352864600136) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 101715094462601) (lf 3178857) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 5839151171) (lf 59930565189709)) (node (node (lf 86441664369572614550798358) (lf 14228168788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 14564368537) (lf 140753327751344))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541159) (lf 116558433779736) (lf 3825541159) (lf 3825541159)) (lf 8412670172896167501956) (lf 140202699612367)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 7449927779)) (node (node (lf 10404224882845128286226) (lf 3391859) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167016493206) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 88521357631641) (lf 17046741118) (lf 88521357631641) (lf 88521357631641)) (lf 1135011022429913260) (lf 50033349713947) (lf 140754200232120))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 17248788641)) (node (node (lf 99516339658901) (lf 3490133) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702697) (lf 139653412798566) (lf 11879702697) (lf 11879702697)) (lf 6375989323) (lf 8121016393)) (node (node (lf 2214830107) (lf 3391869) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 990909030104334484) (lf 13503516619794991923246)) (node (node (lf 12013838499) (lf 14362001415) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 1810525) (lf 210015244632158)))) (node (node (node (node (lf 1204359) (lf 2105597) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 15235326147) (lf 16980353237)) (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 972891882211819656) (lf 15772459235)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286643) (lf 14027448521) (lf 13355938164705535279146)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 14564384981) (lf 17248936145))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 15704342545) (lf 11342766243) (lf 11342766243)) (lf 117111478853827) (lf 14967070935)) (node (node (lf 3422773267) (lf 3506485) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 119860995244116) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 6778560549)) (node (node (lf 119309428007061) (lf 3441003) (lf 119309428007061) (lf 119309428007061)) (lf 846776247694688404) (lf 14698586323) (lf 68726792429645)) (node (node (lf 14966595743) (lf 14630821978) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 16711885001) (lf 1859795))) (node (node (node (lf 237585) (lf 3490067) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 131407143526599)) (node (node (lf 102815008792731) (lf 3539315) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 12544200348022960848916) (lf 16980484301)) (node (node (lf 725166411895472272) (lf 10200743943) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564735) (lf 12765561280206010400794) (lf 208915598770236))) (node (node (node (lf 918828892453732484) (lf 3490077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 139649252048936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486430125394151096454) (lf 1153043565163249824)) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 8120999977)) (node (node (lf 2214830101) (lf 3506557) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 1540282755446358086) (lf 16040943791)) (node (node (lf 15235080355) (lf 15301640199) (lf 15235080355) (lf 15235080355)) (lf 4228358201) (lf 68725718605901) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 14161633475) (lf 139103053717709)) (node (node (lf 270353) (lf 3457325) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 15504007363)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 1712333) (lf 129207851638955)) (node (node (lf 4228128799) (lf 11275378728) (lf 4228128799) (lf 4228128799)) (lf 4094124085) (lf 14564384969) (lf 17248919729))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 16912449553) (lf 15503532199) (lf 15503532199)) (lf 125908377182403) (lf 14967038159)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 1053962173263995074) (lf 125909316706469)) (node (node (lf 7969822190145161576596) (lf 3309933) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606359) (lf 14430134467) (lf 15906726117)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 9150562459341049888920) (lf 2039929))) (node (node (node (lf 368669) (lf 3162391) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 139648178307096) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 14967087265)) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 130857387704518)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 121510330785989) (lf 9298226494919463764140)) (node (node (lf 3422855203) (lf 12080021511) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 121510733439131) (lf 139104127525053))) (node (node (node (lf 385055) (lf 3277089) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 4899528773) (lf 1859683)) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 14966989007) (lf 1621361843262521384)) (node (node (lf 6241624093) (lf 3408255) (lf 6241624093) (lf 6241624093)) (lf 1116994424494424216) (lf 12617996332616565440534) (lf 17114718415)) (node (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969646010400) (lf 12839352759550854397980) (lf 140754603065534))))) (node (node (node (node (node (lf 286727) (lf 17249067261) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 14832853149)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455614601) (lf 7181492323)) (node (node (lf 87421443301523) (lf 3178845) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 14966972615) (lf 59930565173323)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 118211661586583) (lf 140203773485263))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 1712273) (lf 3162419) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 125357748158536) (lf 12684992683) (lf 12684992683)) (lf 129206509478091) (lf 1876069)) (node (node (lf 10330428900450345582600) (lf 3408231) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608667668) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 136903762043033) (lf 130857723101360))) (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 98966247473176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7822338331541218279556) (lf 122610245099727)) (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 3342703) (lf 50031738724379) (lf 50031738724379)) (lf 12819161239) (lf 1744981) (lf 130307900350669)) (node (node (lf 2214846489) (lf 16912449541) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 52232909905995) (lf 140754200232120))) (node (node (node (lf 1417361) (lf 3424537) (lf 1417361) (lf 1417361)) (node (lf 828755251310133384) (lf 117659019165736) (lf 828755251310133384) (lf 828755251310133384)) (lf 127007486189767) (lf 14832836817)) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703017) (lf 128658296356966) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 8121016421)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 8117540287063797563540) (lf 69826438324271)) (node (node (lf 6644129827) (lf 13422878792) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 999920078253801626) (lf 1153060608667254972)))) (node (node (node (node (lf 1204357) (lf 2105599) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 10201735192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 116560715481146) (lf 3288703019) (lf 3288703019)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 118208171548823) (lf 3162463) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 1712209) (lf 58830516477995)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 972895731106496662) (lf 9372022478413690945710))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 5570207763) (lf 3391797) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 120410416439491) (lf 55531981545509)) (node (node (lf 119307280507017) (lf 3228009) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571364) (lf 6107586627) (lf 59930565189677)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 136903762026697) (lf 811059))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670245) (lf 117657945423896) (lf 3288670245) (lf 3288670245)) (lf 1630279) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 7449927751)) (node (node (lf 10404368998033204142098) (lf 3424627) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954029718) (lf 1531274456545771588) (lf 16980484325)) (node (node (lf 10805829789) (lf 1187847) (lf 10805829789) (lf 10805829789)) (lf 1135011022429913244) (lf 12765570287955625001034) (lf 2072701))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 17248755921)) (node (node (lf 117108525703317) (lf 3539285) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 136355146301546) (lf 11879686313) (lf 11879686313)) (lf 7449731147) (lf 8121016361)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 990910679573102740) (lf 16040943847)) (node (node (lf 15235063971) (lf 14362402902) (lf 15235063971) (lf 15235063971)) (lf 17114325167) (lf 51133398294605) (lf 210015244632126)))) (node (node (node (node (lf 1335431) (lf 2105593) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 14832803997)) (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 972891882211803272) (lf 15369789635)) (node (node (lf 14429642899) (lf 3342687) (lf 14429642899) (lf 14429642899)) (lf 31339638579237) (lf 14027448521) (lf 13355929156955920744490)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 119311441764553) (lf 17248936113))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 15704662122) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 14967070927)) (node (node (lf 5570256915) (lf 3522869) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 125358553464916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 101715631349897) (lf 3457387) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163456660) (lf 14295916739) (lf 68726792429613)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 14564270233) (lf 1859763))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 128653061865496) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 14967087321)) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 131407143526567)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 1531274456545656852) (lf 16980484269)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 12765570287405265141786) (lf 208915598639164))) (node (node (node (lf 253969) (lf 3522847) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489772093574) (lf 1153043565163184288)) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 6778593321)) (node (node (lf 6241394717) (lf 3539325) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 1540282755446358038) (lf 17114718439)) (node (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 4228358177) (lf 68725718605853) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 15235375299) (lf 139103053717661)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 15504007331)) (node (node (lf 18143619768341) (lf 3391845) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782372) (lf 1712329) (lf 1071986469458690250)) (node (node (lf 6375612447) (lf 12080021509) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 16711885015) (lf 15906513073))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 16912621692) (lf 11745419427) (lf 11745419427)) (lf 117111747322053) (lf 17114587351)) (node (node (lf 12013707411) (lf 3506491) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3342701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308711) (lf 14430134419) (lf 16980484331)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 1794139) (lf 25233924152))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 98967321215016) (lf 101716705222793) (lf 101716705222793)) (lf 113812943986883) (lf 14967054545)) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 130857387704486)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 121510599237781) (lf 1957999)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 122610245066907) (lf 140754468831452))) (node (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3391835) (lf 47830433718291) (lf 47830433718291)) (lf 11289668610479358230546) (lf 16040730831) (lf 1925227)) (node (node (lf 85837127663781805736280084) (lf 3441023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 119311441748167) (lf 17114718383)) (node (node (lf 55528088969251) (lf 15704580202) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 12839492372788972978204) (lf 140754602934462))))) (node (node (node (node (node (lf 286739) (lf 17249067261) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 121510733455565)) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125705) (lf 6913024067)) (node (node (lf 10268893331) (lf 3195229) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 16040714439) (lf 59930565173291)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 122609976533143) (lf 140203773485231))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 1204243) (lf 3195187) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 6778806309)) (node (node (lf 88520954929301) (lf 3424615) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 5704933395) (lf 1941613)) (node (node (lf 6375596055) (lf 13422862408) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 14564368585) (lf 1153052362329948336))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (lf 8412634141899923931268) (lf 140202699612375)) (node (node (lf 14161240211) (lf 3440961) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 128657222615126) (lf 4228243495) (lf 4228243495)) (lf 6241755205) (lf 129757741613220)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128038) (lf 51132995625029) (lf 130307900350637)) (node (node (lf 2214830105) (lf 16912523388) (lf 2214830105) (lf 2214830105)) (lf 139100905971869) (lf 52232909905947) (lf 16711876792))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 828759099802173576) (lf 119858042454056) (lf 828759099802173576) (lf 828759099802173576)) (lf 127008023060679) (lf 17248788697)) (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 136354877866086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449747535) (lf 6913040457)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622761) (lf 990910679573217428) (lf 69826438291535)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 17114325179) (lf 990912328639266970) (lf 2089087)))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 11274616849) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 117660227125306) (lf 3020251173) (lf 3020251173)) (lf 936859236700815496) (lf 106993846205060452603936802)) (node (node (lf 14429659287) (lf 3211615) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 1513254010252525584) (lf 13355938164705535475786)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 999917878962077846) (lf 17248936173))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 15435874321) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97926090784102505085681668) (lf 12913148743045081579550)) (node (node (lf 1812127763) (lf 3424565) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 129206509461699) (lf 7315693637)) (node (node (lf 119309428007063) (lf 3359083) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571348) (lf 6107586579) (lf 68726792478797)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 119311307448473) (lf 679987))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670217) (lf 119856968712216) (lf 3288670217) (lf 3288670217)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 46730922074131) (lf 3391811) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 61029808365639)) (node (node (lf 10404369013426366930962) (lf 3473779) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 104465551376534) (lf 1531274456545771540) (lf 15906676941)) (node (node (lf 10805829785) (lf 1105937) (lf 10805829785) (lf 10805829785)) (lf 1135011022429847708) (lf 12765570287955625000986) (lf 68726792364093))) (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 136350717116456) (lf 58827831894059) (lf 58827831894059)) (lf 127008023109831) (lf 1153043565163249872)) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 138554169589866) (lf 797232803100295312) (lf 797232803100295312)) (lf 6375989319) (lf 6912811049)) (node (node (lf 4093878299) (lf 3441021) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 1761367) (lf 17114718443)) (node (node (lf 11476983971) (lf 14630469639) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 68725718605909) (lf 210015244501054)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 14161600707) (lf 16980353229)) (node (node (lf 1187857) (lf 3260715) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 128655343566906) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 15369789603)) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (lf 31339638579221) (lf 1712335) (lf 13355938164155175485482)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 136903762043093) (lf 16040730801))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 16643981329) (lf 11745435815) (lf 11745435815)) (lf 117111747289283) (lf 17114587355)) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308723) (lf 14295916691) (lf 13429720636300764741676)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 16711884953) (lf 1728691))) (node (node (node (lf 630801) (lf 3227925) (lf 630801) (lf 630801)) (node (lf 97318121824393) (lf 136349643374616) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 14967087313)) (node (node (lf 46732801155093) (lf 3457353) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 127008828350631)) (node (node (lf 102814874558611) (lf 3375481) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 119311307530437) (lf 139104127590605)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 122610379350227) (lf 1711436585126035516))) (node (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489704943750) (lf 1153043564894748832)) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 8120770601)) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 1540278906820018198) (lf 16040911055)) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094042145) (lf 68725718556749) (lf 140203773386943)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 8338874188302428700867) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 116561655005256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 15772442819)) (node (node (lf 10330428900450345598996) (lf 3424613) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 1728595) (lf 1071986469458690218)) (node (node (lf 2080595991) (lf 12080685108) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 14564384921) (lf 17248690353))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 17046683665) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 14967038111)) (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 5167996997) (lf 129757741859012)) (node (node (lf 7969822190145161576584) (lf 3162479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308695) (lf 14698569923) (lf 15906726093)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 52233044189259) (lf 141303956054201))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 17248805081)) (node (node (lf 86321931657363) (lf 3408207) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 136354743648356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 127008761233574)) (node (node (lf 120407194820755) (lf 3473785) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 119311307415701) (lf 69826438324327)) (node (node (lf 2886000675) (lf 12482723847) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 122610245001371) (lf 140754468831420))) (node (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 125356405981236) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 7181475939)) (node (node (lf 47830836387863) (lf 3440987) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 13893198023) (lf 61030211084387)) (node (node (lf 10805813403) (lf 3473791) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969377509408) (lf 14832853205) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x268404a8641101a1fe427e86750bd6184c5de89c48007307c4e08027004a1ef44ac882b115a24740018321064a2db417887ad07320ec44d089c510262ce2001cc1f138201643de8959105623945e489a912ae20d44bb811b01f6261c010899d05fe000c4dc84e707a61fbc3108623136214cc2ff87b90bc21a4420e89b501d21bc42b385a71349139e17f898f130e00841a483671332013437b86f3134a26d42d3851d16d1000e02c8c1f13821ef44ac882b11ca2f244d4899d05fe255c41a8977129203fc07d8b9310922074453800309ce0f4c3f785710c461ec44d8867b0a1b14cc3dc44e785fe2e72001c99d05fe000c00082fd0dca0f644da87ef0fda188c3af89b1137a14cc1fac6930f71016607d8c1f138226b402c835d004e009401187bd12b225844158831115a219c1928321024a0fd43d78b9889cb087c23ec69302071cec3604059983e27041b189ad01f600940118059020627245fe81250386308c3de410380b2307c4e08363133a0bfc4d680fb005200940118001130a1ef44ab895912be258441a882b105e20c44bb88e511ae219c09281c30332040c42e882110962e4c4dc8aff135215545f8855116be17ac2cd851f13622694319850c80b3016440689c880b3307c4e08363133a0bfc4d680fb00b226340148025004600044c287bd12ae25644af8961106a20ac417883112ee239446b8867024a0664081885b10ba206441088e110962e4c4dc8aff13522fc42a8859b0cbe147c4d28591089a11f428784e509cd2bfe2988ba10b260f4c2c5834f0c762bfa5c9c2ff17260f4c5cec34906ce2e72611cb9f135218f40148025004625644af882b105e239446b8c25184524364b2890c984b166c2a88555134a147c2f5850d8b2219d4226850d08f9214648a8829810220a44284c23973e2fc44d44c1f97f2307a610c3a70709307e60f88150f82009c01285a913522f1c4ce8bc911d223ac4178831124222cc192832107320ec41cd82f10f5a27144d08b39931e00a4013802116721f7c3f081850e4e137c03986b70eb226d25f7c53917dd307e5ab89ac983b1ebc2a84c1b881a11ca60cc7670fd52fc6014802517e1305e1df87e2982b058c1cb4c138e9e01ca608c73b0f492bfe4c789870042090c1208afe911b25744464aff95fe0252607cc0b0fa9303622086be97d71d4c5f54c0b960622ba604cb0311cd2fe640a8bf8980f08ec36e4c05860e0f9c1c84c038a0e1ea2600c4670db52ffe0928bfd90ce20c44b087bc97f70b6404a4bf986a21f0a5fbc36b0f892fd65f988c489cf139c3f54bf392da22b25f8c55116be147c4d88bef8c66162a5f6c96d12392fae3aa807297d3245c4334be788821b0a5f2c75f0da12f8e21e856297c320b44ad486b92ca21aa5efc95b12ba231a5eec7ef09e61fb25edc63d0ff92f66180839097af02040a6884917ab259c4364bd38f7a2f465be87ee979f15cc27887ea979b0efc1c84bcb8b521f025e4c029004a2f0259cc98f00422ce25e3c36b0f852f163208b309787110c0394bc18a4215425dfc2ff06d60d225dec3a10fa9223e417888e97771ec4455897912912ee61838390886f10dc2b14bb78eb201ca5dac7750ff52ece2368590976325645d7c96d12d52eb61b58ba896bf00a40128b5e97570dbc2ce8ba9902a1f1257fcaff0c7e162a5d3c59d174b202c3e04ba38b421f025d0c5310fde164c310858a973f14c42c9863d0b152e763768998973719242c84b93931a26143de8957106a25dc3f787ed09e62e4a5ccc029004a255c4ac8835105625dc4728551135214c42c9858b0c4218f43f789c8972b14cc5ca4b97906a25dc3f64b958bfe178a5c9c769010122d641988b497231dd43fc4b8f8e9a1eaa5c6c8ad10562e2e4ac87bc97130bfc1b3834a970f20c44754b858aa224844a388e8970723ac5c0c91711652dfe4b688e496fb255c5bdc97912ed248e49189568c8f191c2c84b398fc20e543ef861909be2ce25bcc7ed16ef25dc41a8b7592ae1ef25b9c30b0612007a444c95511112dc62d08b54916f20d445b4b6f8eea1b825b6c2f316d7009c012832096bb119c5ae4b69888212525b3c7430fbd2d96479895d12f92d8e23386de96c31a143d84b5f8a4615425aec5310b2a16325adc7750f512cb659688ac96b30bfc1b5834a96af16745aac8150f81225e4a0889696a70bcc1d3831c924725e44914b51901616dc3e24b3789a22cda5a7c6c30d8213743a88072969b1b0c36084dd08892cfe2838b3e96970a0c3924b498eda1c925a3c67f0e521c3a5a2c67f0e522c2c3878b4392d22d064bc892e967f0b7404a4b3d90121fe220ec41d16771a7400f4b39854e01ca59bc4d30fb92cd640287fc96671a5c3dc4b31900a2cbe3bd87f8965b25b44ac4929928e24a2583cb0700152cae065854e965320143fd4b2782c6178a592c82f12412c8e2ba854f163b2c744774b218d321ee258fc82b11ca153a58ec83511c51d2e00582070e952c6e306807296331c7c39282b309a601ca58bc8050fb92c56424883d80c2207441e4b13902e002a588c69f0d42007a587c00b0e97018440b896510751d263a5874900e52c363da8af896170ec43e94b0988ce1622583c0811036259c4244b0590920202581c82d12dd2c061b6813e95ff14ec29e801e95fb08d436f4afb821e163257cc23b0dbd) (ReplayFast.packedGroup 6 0x27c65d8cc186d2050265dc5210142027c0658cba997f029405187f70f4d32ee629832911c604fc41a80fb197532f60318993017e03da65dc8ef0ae932e600e80190bae18f42a14cb7814a028c3b7873d0f4d32b63f9857507a603ec5df4ca38eba1e9264ac6370ce9324e290854c925f16cc4974c8d8eba1faa497ca1d105f28d463e882f191924861b7834a905f19fc290842b0aa223a4417892119461ada2aecc7d146a19fc065855d141a324c51e85ab144224bc2d285b9144a2874290842b0aa223a441789210d6e203c631492f8aba24bc5064c938cfe1ca4649892f947216d448ec6f1143915760658c7d192a157448e892f147132161ba87c298a714842a7492f946a19fc63e8c92923b28f403380650d4a1d6c51a8c85148219fc4c780a50146025c37986e5142228c43d2875d190e1ef44ab8959106a20ac4978977123a25ac5a387110fd61adc64b87d1080e12fc14885bf09d605ec030849f18a620ea643c0a3013e0d446254c858d4a1b94642455d995a2014352811b190e32b403189930fc2157407c80f50032006c05f83050f721a8c3ba86550ff132b651a8c7d192a204c33f811b190e32b265ac2410dc532ce12086de9963029404f86f518b132b66568a29195f180c3f04cad814a028404380830b7a32b42ae85930ca619d2656c5bd1482032c6498a390d4a0294050809f010e020c03380631326288407a852300361bc42248a1d0b36289432986230cea17ac2a788e3106a23bc2b9844d091d324e2ce8c931449329e1b187bc992b28d43948a3d1026325264ec4b70bd132566438727146a1ca43ef8a3c990f321c51c8399019631f464a8a1506ba2e365c68324992b0cac19480a3013e1bcc1348a10990f046c0658c7d146a19fc043806700c6264c64a8a250b2e321c51080f5003602fc05d84b7194e1adc490882f11d215442aa85230bd63272653ca351947029405187270e52329451e4c95814a028c64a8ca30e4e329640787aa9947032c63e8a350cfe324a465c98307f620ce41988ca992b032c63e8a350cfe28f43948c938b6616a450e8a210a4210ac5c2cb850d6d31f635280a50146019c03281f918fa20ac431897b194628e46538ca51422081450a8c9506020cc419680cb077e1d6c2db8a0d06be324c07d834907a60f9c52087ed0eba20543d34cab98121f5a64ac1f9194a28441028a15195628342dc8c949957284465580cb03f20214041806500c60d7c64982ff01f60cb41e7834907e2200c3e14cab83f22e62653cca31472329c654c36b1429324e09080471925329e102836f14213296051809f04d12c0e581891e994731f4415895903f2028c04f86f3142209a4650c3510f79327e3798a10993b179c5144c9b90261f7264cc6f10b36287264bc7290fa5322e2928527161d31f663e8a1119161bcc51c4c8f80c6264c1968335060a03d2645cc7d1422081450a894b11ca07e4647836b191628942d08c94991728d46458a210b5a325637a8a1c991719fc2908c8b0aa2032c1984c63814a028c6314c85990a28c2647cc8f192716cc50e4c9186d60cc2647c42b191b16a45104c8b85e21ec2644c3e71431321e2d08597143a10ac510411f838e034c08f4c8187a60d3a40dc96710352c5658a808098fb07e463e8a310146027c6404c85814a028c03380650eea2d6c641c75b0f49320611d826298fb239463e4c7f81a60c7a63ec1f90146027c37286e70d6609a451c8a1d06ea16b42d085b9142a28845128a0d1783035c5e04c7b86ae0bcc1cd831c98f30bcc50c4b5b814a028c4028b5a98ef20ec0304c75814a028c3d54c738d661542638c35d0f7931be1d8835718db20b43ea4c6b8a4231a606b854e98cf20345204b1387a60e3a40cc8191625319622b857298c331844b04c638e4e1eaa630cb870a9d20b64b7882d12b61ef262fc3b10fa931761798c5b81ae0c7a62cc48f1439315e040876b109e244c4a145d98f72106c62285d90fb9315613682710b9e17340a28149093a12645874c5392ca23621e6c40f099e11221e5c3cd00da0f2a628c5330bc5313e3f087df189b18745f54c4b8476099a624c5390a62187a623c779047e1b72622cb3709692d7e2378b5e9887137c03986190eb5310626d8444987f14ec23686db0b221de43bb8117012930f626d844898771de43d44c3981420294512859d0ced30de3ba8a30986b019403380a50eb61eaa619c02f0062269c37786f5137626dc618c6910d8530be1ac8c2d808e049258dcb1b154e1bd45354b1b8dce1ba4530460f8c1e2c6a615c7d712d220d449789490e1e17143d84c298ef614543d44c278b6a19da612c4650db5308e1ab87bc983f14742494bf185d61ea25d0c7ab05a21e825cec23306952e6617f8330972718ec231858e96bf1ddc36d4b398e4e1afa57fc4410ad926964de8729136926365bf8958930b0abc03948e186e21f1246bc3770f8922b641a88ef0ae5229e3e8886796f625a2418c76f167920865b28572903b25744794571963a15ca20ec97911dd000e60f89c106c6000a02cc21f0d81000e02c8c1f138203ec001841d1391143e3aa84e7878a1f7a20ec11b004e009401187bd12b225844158831115a239448e896b10ce2f2409289a903861074273899d06420c945b682f10f5a0e641d889a1138a201c59c441d931e261c1f783e707da)) (q (ReplayFast.packedGroup 6 0x28844248c888a87006400e8542909317ac4248c5311d6245c4598bc7142a0d541cd82f3063d212606b84e9978e28520b7ca290cce018c033816f0c4629042748cc70c3d20ee2da8a1c8e17212c04044e9945205bc3118a410cce0e062d3837f943a02940518c3682df28a42948667139a025c2f5816f14820dfc3de895912b6255c4b6895d12f2239447e894b12fa23bc2e685cf0fd61fbc2b98575059213c40d28409015e0204424896710da236c1c08a210c26337c51e438198a615340b684bf029612841c0870b0f610dfe0b78a41145217ac1bf861314420d8c50685b5143a14a4274895d11fe25f42e787ef02860f4c1ab8bcd142913a647388f30a9a11ec2b9437f80c6019c274416f80c6019c0b7837f09d3187c2d58ce686ff0d8c50685b516b628720b7ca290a52199c24685eb0f7a25644b688e502de184c510854d08420dfc2da8cd114390dfe4ab897911de15cc22687bb0ade029404f848f0b7505be514852912ae25e447785750ae625644b6894b11fa25ac4e68097131e17ac51e87d10faa17342e784c3073205bc14e84e90812050c0578061107630144b28a19102e23641bf800b09421a343d84c378f521bac61b485f810221344a0885f020133463fc80a501461dd451886e719a1331e05280a3198d33ce17f87b899e30d946438a1096b71bac5ad8a3099df1bac5184ceb8a622c2266cccd9146133961cc8394993b006c0b18c9c96872d0c3884cd98d2228b265cc0fb0ae930d61b18cc9141a041c0778cb8891b1964246482b905625ac62f483587321f52246ccd9106a12342f58c35179628e261aca3d014a028c67287750ede28c43d58c350e4e1f444b5882b12b233ac676c6eb143933ae052809f088212542d78ce98f7a339e1b18a0c99cb029405187a899c70f9c3fd4835906a123404380830bfe194a66fc0a50146337a66dc0ef028120d62468cdb14721f6c41a4ce190ce1f5241ac83519b61ef451c4cdf8f561ea4393875d0fa2337643387ea906b18f466c8a3d148218842f580a50146255c4ac8835105625dc4b587eb0fa21d7439386590f4d336e246859716a93366309848c8fb7028404f835106c628340878599027d1236246863d0fb5335e5dc8a1899ab0294051880f0f51334e6258a10996f035c19047db8caa19643ed87c11471249e4ae89268fb7290465b87db142933465c78a2c9953028404f835106ba33423edc48d0c6628a451085230cb232a431085eb014a028c1ab8b75106a23ec4bb85cf0fd61fbc0a1875d07a60f6450c830707221f6c3d34cb7891a18cc5148a210caa32a42f58a410c42148c050809f196e20d44ab8ca1194e3346506810f027d32de47d89770b9e1fbc0a183d3179b0bfc3f783d9179a2862654c48d00ce018c319861e8d47006400d86a2967723c44b6894a963b035c654492f8a42115c2158573163a1532401c0a5013e021c4e88067132611dc224848e8bb3200c37487c3142232dc1bc8375125e283406b8a148baf27444c9869b167512362eb8a21144a148431085eb014a028404f86550bb22c8c51c8cc90f7a255c4ac8835105623bc472857318a6153422680cb084204e42468a0d143a035c22b842b142a28c45168ccf85fe333634887b89993028404f835106c604fc5064cc78f521eac3ba874d197f28c465ec6e514592c8e32c87c08ae315c4629477f840a0c922ecc0fb1442289429086210bd6028404f86590efe28545918a390aea176447780cb01ae20d4506895719420502591ca210bd6188432c877f142a03ec5128521197a283406b8b22997b028404f80631326041c1b880f702811dfe3bf8cbd17ee28e265ec0fb144a14842ba88ef106a238c2a6842119720c1465e8cbf143a10ac5168331043e330637b8a10997f029404f8494997b029404f836714221bdc24a8a1c9973028404f808313a2330408c477f81f6289406585d98a422c8a2ebca21144a148431085eb014a028404f80870106274403380631326175c30f86531972201c32a8ccb0bb21dfc07d80c5198e007c20b8411091a287465e83690282032c5914cbd8142027c65e814106da0dc450886f7147132ee20e89568eff1edc65d80a50142027c4e889930efe283409c80bf197a007c46b8373082e104451c8a11091a1bdc50e477f94421edc65d87df0efe314c06580d7142a0ccc032899306ce1d34112477f94421edc65d8621197e238c41a88ef0ff60e4450c8ccf142a0e6c3bf4cbf91c620d447786210fee1ecc5108521014a027c2b9844d067a1b8c6644cbb814a028c1a487f70f5117662eb8ccb00ce018c32a861f0106021c3298807197228a43db87b31442289431085eb0fb632fc65d8a0d198e0d243fd875d010e176466688ef106a238c6688c6b14293346478882b11fa14844e6898f012e021403283bf064e28641428723146a3154478882b126223bc41a88e30a9a10843628a2d0cfe1abc3884ccd8ff60e6404289d10efe333450a4ccf810a2744666c34f06ce1dd4122477f8a42035c6298b830efd332e0418063018e059a3bfc0a5013e02140328351063e0bcc2b98a19089a0e5c143877f199328c422b84931439331e04189d1018a046265dc7b314420294050809f13a201944c98cbb197a04e40a080c5003e0db41b884170822088c51c848d0d8a331650e8cc38de228b265dca250142) (q (ReplayFast.packedGroup 6 0x40601b8100845f00e41174431805210c2217c029085d0126011804881b7009406d4c1b8086306a620c031188130f60188c3c88ef010c23b4471808611c223ac04308e911ce021847280a300f402840f3805a03ca07ac02d01e903de01680f685df028c17741d38142074a026c03d0099013e01e804e967f010c59f4119807e0462222c031088903e601680f8845300bc114424580820912224c0310891111e0188446889700c42254227805e089a112c02f0449088e01782229a9700b46a54d03899e340a1e6c031079921f6109821b050d205e33e86870d12002c105881712ca21f26bcc3071a712d8603883d0929725b44a58b609aef142427d87a89aeb1e8c27e87aa9ae72df46384d718096124a49ac947126925ae4b587bc9adf20b464b4d6d8096050238cc7190d8135ae18e88af92ba22ba6b4c5291041359e3118ab2926325b44984d65887e1b1a4b5c96b12b1358e0dc83909ac314a45584d5f8e7e1d040394d5d82f21f52423c8470101356e1dc87d49ab3034c1dc831e9aaf05e418f484380c2244c4214d558c4614a42b94d53831e19c26a8cbaf11e1353e22685889037206c0054d4d87320e3a469c96711a5352e05d818101ed07c60f881ef071d35263da86930d2e0a1c1c74d47809612524b5c96d12d61f4a6a2c75f0fd5350e141838e9a8310d435f48ef861e23ba69fc5390f7134f62948ab29a7710fc35f4b19872e0e3c0c18b1898271d446094d3984760d1a69bc241069d34d631687ee99671a746594d3388e213e428387a49a630f9459f4d2f8c3a186c0394d2d8c2e18640394d2b80de01c41e44d29837e0fc2693c331065a063407a4d2587422a5a5a6cb4d1a4700c43614d2192961ec268fc2150d812fee0208bfa9a3b1df41f487fa9a370bac3be87a89a331df468bc3ed0ff5345601680310ad1344e2ce87c09a2314c42cb85669a1f23ac51886e7145934360dd85909a170fbc3fe4d098bc6179420d84b69a0f19f433f8ae4908f25944234d0586de1f0a681c40f096d3406016818d17d52cee3d88b3b0ae5321e01680310ad5256e5188cdf147a2c7451c8a2d0bd61bcc5088ca50fa225bc4ae895b190e1ef249fc965127d33fe179831c99fb0f9c1a74cfb8e521f4267cc307069d304605280a30eda3042675cc090a99239e4ae88e6963b2c745aa4cd1943230e618387b8963b199c66f8b1c923f257448f4b1d8f8628f41f9816f0bd6318c2ff85b71442283429087d112de25744738b1d0a9d2eb647b891713021faa432c95d10c90fce1f98a39091a205461c43f3944a337c1f98bac998b16546754bad891a02940508bad0cee167c6744bad82de14e424686670b16043c67443f3998a33445208a3d014a028c2f5895912b625b44ae896b12fa1f443ea8727175a1e9c3ae83f30fd933163de8a3d175a33e20fac08500ca264c4e881f4975b17ac4ac896d12d605bc29c848d0cce162c2c4811518be28545d68467199e33125d6c53914621bac3728a1d145a117c5d64cf9947a17ac3de8cf792b225b44b58c630fa133d6074832e99bf180c0b74cd7900a331a668c48d014a028440686770ff2166c3ba8cef14392eb64c989d1003e2dcc5994b118dca1bac5168a1d0b2a2eb238dc71b072d07d60fa8b11050d3306041806319812dce4c989d116e5332e0418063060e3306185816492ef1d7438f48ef81820e420b7c48d014a0284031806702de25dc477861e995b043c5064ca996fa1faa4bbc613091a02940b780a10cee205451c848d014a05bc0508677145228f44bb8a2d013e17ac37886e5143a28c4249880d089a119c5208a250c4614a465287d112de23ce4ae88f30ae5329605280a30e4e1ca43d2876d14692e3e11a86dc92ef05bc4bb806300ce187c5c7848d0bd6329451c8ca914622eb63758bac995328e42988a3d0b12119c50e8ca9195a2852654cc5f12de25744ad8ca90f7932b651c8cc10146027c10f836704d1329605280a1102a19da646c75d0fd9322618083f4971f1234052816f014219dc633848d014a05bc0508677186e05bc5148a250a52188c5c7897d12ba23cc4ad85750f7a03ec6644b8f80c6019c4bb816f0c3e28a451285290c462da450e87eb0eba2e3c4ae88f319112e3e4bb8a3d0bd625bc3ea8399171d32262b986eb089a28c461ac6910db52eb65b48a1c971f2894514862302de018c03389770c3e28f42f58b8f12fa25ec4ae896d12b625ac62f8a15175a28e461a87bc986f205451c4bcd87a60f6466b4b8f810a020c03280630fde0f4c1ec8a19060e0e3c1c88167199600641fa828696d3029404f8b68970311342b94b5b828228324c6c98d0a9925de0b7848d014a0284477c8130ced23ae3a680a501463292472ca1106e6285246cc5310b1105be246806300ce199c0b78a251872164c2cd8a390c3e28743788849145921b64758b81063d212605280a3171d17661ec87ec82df199c514848d00c6019c2f5852902de28e42d485b70b66288430f8a0d143a2124516842b0a9a238c4bc88ef12ee17645208623125e28c466a882f8eba32b450a80d70eda20ba2ecc7f90eea1764518484b90421faa424c16f147216a42d98a1d0b6e28345108a290a52199c2f588491482188c27480d718a6238c4bc88ef12ee15cc226845714621a4464686da9093199c0b78a390b5212343fe85b7141a) (ReplayFast.packedGroup 6 0x1f1a725c4ff096d38ee71d85e09c931cec35f4e4792aa1c8a722c0d918a5390e2a0830b0f71367e3488d9e9c832bb433f8ade9c7f0c2471ec6a10f712cce1848b329c7706e42f34e39908221ea71bc4970e3938d611e83469c67060405d80f2874b0bcc1d24bd785e60c7c1c2838301a2068c5eb4d578e861f8a1d2c3a51aad38c6265883c9c5f0e6c1c24c7f85e60e9463f4e2d87521f4c14983829c570f841ef8b049c530e0c1c382fb0299389e50a8013002e005449c48f392fa115c4794e258d223032711c4411861067e62f88670fdd02be0cf80af029938864168c5e9c3f07ac3dc4e1d97aa053270dc8af117538662fd88271211385e00a89129c2b00544a64e138f7a27fa581cb030fa538463af8ae69c1f1c1c13a4023804a008c00181209c1b11043634e0b821e04f2704c4410ac50e8e67f83a31c0f07ec5874e058876158a701c52701a2153a5e7c62b179d13c62788572904318ac4108c18884b211c2128b049c0319fc5414dff81aa04926fec7e10fbe1d643074dfb8b4636ea212cc77084a206a6fcc6830d02206a6fbc4210d8537d634986c09be707bc1424df18a7216946dd4def8a422b326f6c309061625226f5c10f1bd3168c233858c9bcf09042378dd69bcb10ac2a844258a4a10942a64de38cfe2b1a6f0c5250d1621ca6efc5210ae92286054814d10e222841734ddd8a4221ca6edc2f3074a376606c831e9baf005c00980409b671b0c35f81e71b65040e34881029bab1a443604dd38c4230fa5ebc2c517ad1d263a487de9ba314046814c6198c21ef26e7c7650fd937362f68d7e9b971db436d4dc9884215426e3c35b07470bcc1d14dc58a4a149c40c4dc381ae290a297c52f103d37061f087ee9b7f28bc4fb8b149b7b1bdc55245998a6216646ddc10f0b1536e6345852d119d36de6bd87bc9b6b1b0c35f8db38562088a6d8c74d0f4136be087834887470e8c6d6c201063936ae297852d028e2c1a6d4c3610f7922b645689569b4f20cc4c14da58d0a1d7c467897b0fd5368e0f38cb30dba368628384709b3f1d343604d9d8d221afa6cdc3e107be2c526ccc7b50691365e1ad87bc91c325945968c22853f080c1ce82e504da0a7a2d8c5b111c1365607d83489b2705245874d9190ae20fa4a1c9430ed5363e2d687c09b1b1cf43ee4a299452005c00980151201362e218800b11a9362617988ce968322fc5a08c550e2135f66be814a853f1cb414f4d8786e21f0a6c2c3090489360e467897a9b030bcc3d888b512c935fe216854c9afb2f545824d7b86c2348e1ab8a5c9a431ef44ab8b7b187f0f643f7496587362592504c4fb0a0a124a502c2831631280657186f314e527f6609807308861b124fcc2d705b607da4fac23f0dc527c61418d5f0e3d0a9e39282a7050927b6021803f0b1927a6282847693cb2bc43948ae293c300bc69149dd805e00b419849d98d420c0c3dc49d58a6a1a7c3dc49d1837a04624e7c69b0db5014604f8050938f15a40c7856293670c1429b87b8932704541a4498b85421c7a4c3c04300821b8a4aac1e912a925e61028b5292db0dc4528496786620cbc157822492cb0bcc1a9820506392576259841e854f1c74153872492ab0a8c11149538d3630fa00fc9af003d25464d58950929f271c4a7494d938625324a4c9cb1291251e4df89469283269c4a04939933e24e2496c997125924664dd8918922f26dc48b49139336244a483c9a3120d24064d98900812b264c04a48fd932623f247dc99111f500f6015803c8067262401948c180422302028c02b00a10136015804c809f00ac0274049813200d402440959316025200bc0170129005600a80948027004c04a401f93da007a4a8c9e9003d253e502801e929b280400f49499412007a4a3c9fd003d25064f2801e9273277400f492d93aa007a48cc9f9003d245e4fa801e9227276400f490793c2007a480c9f1003d23f64e8801e91f7273c00f408b8116007a044c089003d010e021801e8083010400f403d807a007a019c033003d23064c3801e811b023400f403f807e007a030c8c100c1002e460800a8103244c040482592262092420c9411081209e4a088269047250441148a19282228240fc955103d23de4aa892c91032554440485d92aa217242bc95510ad237e4b3893891b7259c48348d192ce236a449c967112521fe4b3887e908b2594422489192ca2242442c9651109216e4b2885a90e7257443948cf92da3482426c96d109923364b688fc917325b445c485392f2214a45fc97911f506ae46681aa9153233445f4869919a21a20bec91702f902de48b80b6914b245c480489b922e23da205c94708150a7e4a3829e8f63254c3d8487592a21ec2439c94d0f61214e4a487b0909f253c3d8468f92321a3a27ac8df09e9102e468840a909b233c20542fd91520bf2422c8a505f90a7e44d829e835721d40d5417d90e605f205bc853016d02064278080908321340404061908a018241fc83f00c1209e42080608017209c0054825904a002a411c8230015207e40f800a96971a845a5482f8a4220ba61fc017187d34ce0218d32993b150464e4817804e205a08fc355023d2f963428be49a63010c6984d37861234da623c69d188d2d2634c8b4885cf027417341c98136072206ec02501b90836013820c8413009c104420f804e083a105c0270415)))) (q (q (ReplayFast.packedGroup 6 0x3c19d802d005e3cac1cc833312720ec44a7874d1e193cae79587271e190aee16382ba83af07840eb831c85770aec1fc4f2b8022003c0068f0d0e9a25ac4a74f2988462c3a793c6410ff13c9632080949e47109c2a646618c821982790c5ef0fa936466c880da9e3f148c2f7854e9b5b0eb46d64f1d875a0c7414ac29507f13c6e1408396833f17bc311819e9e330ec41fc4e078402381a6ecc3af1bb13c5e40687f897bf1ef45ef83fa88a718ac22985729e2b22741734565806200b42c985310ac93b863f78bdd10a139ee1d88b2c89fb151403580690c2639ec40387e10ff20f2477087fd0cea0fa41f584fd01293c4e72b831e9e2325bc62f486d81ae21b46354e539ca61f4a787c763108d3c06018802f0dda3c02589c26b162532ee3de8cbb0aed3c36018802f0d8d1ace43a87b1170e22d42a886b306413c2e018802d0c123c26299856a9e0f00c401589a3186534560068011001e25442d58e7a8b2f165c2988d149e0b0044007800d0b3a16dc2d989af125a269c781c42b1da9127e008800f001a25442d48e7a880f101c24f4eb98a463ae2643c533190d3c0661889ba9dff01240904eb981ae3ae277dc85312ad3bce291854e98a73bbc1fd817502e6314a777c17b02ee314a212c7b708493b8e3ae87f0975718dc3fe49e1874e25aa212c59f0b150cee006800f00223bbc006800f002227844d5833b13960bfc49c839b084927865d58ef28b830a0438f433b901a1704008800f001a0cec4a687b513c226dc37286f31376301c4cd45c18b820d447718011001e003477d89cb0eba255c5bd85d91ddd3bee008800d001e1dd448c833b129a1ed44f086e5136d1aa65d786a90fa13bc62a583209dd71db460046a996fe233c354854c9dc70044007800d0676382e3de894c8b830044007800d05fe24e42e0895117570044007800d1dde0044007800d06762534018802d0f6e15ac2f5835707361ef44ac8baf0faa3b8c4a749a38a3a12522e0c011001e003417f89391c161702330c64301291706007800d00220bfc49c833b129a0d5c17885c1165a24b22e0c00f001a004417f8939084a272c19d894d06ae1704330859f003d19862e08011001e003419d894d005a00ac3de895712c610744198661026e03ec6ef862106861ff2330c1c307f60f4c33087fc8b830044007800d06762534016802b027a03ec5d589af0f7a0d0c4ab87fd083a18846ef4425860e268c1ec8011001e003419d894d06ae0bc44c8898900421ef44ac895712c62dfc5f988b916f620cc18f831d1bb60e0c1c287ed0fde2f741fc80d103b20a5416281a317ae17042124ee38f6e00c401686130ad51a0e3be877b01291a0634086831031382e1cd8eee975700b40158e0a86773b8c018802b1756168424a87c10f8e3b8c3db833b0cc6162a5d5cee318662eac4cd4ee385e20044007800d135e3b8c4a78ef11df626ac17f89391dfa24b477589b7102a1f042d989a708560ec476a4efd8b6e2d5277dc7b70b523452778cef306a20d544cb8ba98b6e2ea2771c06b00d220447788ee29df3188c4e54ef190220044007800d1de2250477bc5b30f813bc630989ab135e20440068011001e180c4808ef51dd626dc29085eb08561534471841d0f821954778862313960cdc3fe4ef590221f0a778cc650ae626ec2268ef09de70bfc4cf4ef18f6a0ce436f4eef860e241a776c2c916293bae3da89e09dd310b42138b0e9dcf214c4b44ee58a02179a771c7e105fe0c1c1e44ee183a619840d887fc9cef164c73b4edf8e8e1d140394edd81de0cba76dc06f00da1d6a76cc39906653b5e22c845b160d0f161e283c700e526163ef87dd0d8206444c24ecd855e3b3276ac52101ae3b4e43685509da3103423b4ecf8a3a19e2766c18307a13b2e1c882a5072d3b2616081df04e53b1e1da81c708013b163d6831c9d8706cc0e94ec18d060bd4439474b83fe1d2a6e5c6991b953afe1db87350fa53af634182f5119d3aee1b583469d6700ec41e8eb29d730e9c2f78eb7863e2e0c2a74eb58d361a744a34eb389de06a4582444f8a56113c2bb4eb184760dbc1324eaf819a0bdc18f4bc38ace15a40c88bc2854f1ed41534ead802a005c01f4eab8c4e3062754c76d0db93a9e01680310ad93a9622186be9d471d343ee4ea18c4e1faa74fc62315853a763a68c9a9d3710342224e998a46173a74bc8130fc13a567498382965b035c6388b2d063d3a4e0ec828f04e9212e229884a9d2307741054e8f8a4215d4746ccbb0f793a2e0b88e189d13035c09048f9917625f47444869824621a447c4e8987061c0c3f64e8792d222fc2e64e85915225d2741c5511d032e1c43a4c5b86aa316a73fc5330bfe159a6f2c0d71bc92146428862e9cfb105427f84709cf318fc31d8dd6976f1d5c5db4e759cf239d273dc02d006226ac309856c9cf30284052848d0cf139de29885669ceb028405286769ce700ec01b85769ce317542e68149028a17b45874e6f8d223002736c5a70bfe14cc7044e6b8b362c221d5c3ab0fa938d61848e349cd30a6c3e94e678e621f4a732c2fb0709398e2b18e61881e133c2234e5f8a46153272ec44f1ca1396e29986090acd38e671c81c89c1f07947074e59915e0c7a5c0c5211701395e6058c5e9cab0d6462d4e5398160c7a728c52b0ae5393e29085729c9b04441a445b98b72) (q (ReplayFast.packedGroup 6 0x27b2021c00d0085261e0068986983300346974c13801a304a5fcc00d1a592c660068b1897d700346af4b4f801a349a4e1c00d189d26ee0068c42936f00345f5460f801a183a4d3c00d169d01ce0068072934702940508c94933f06440c28392932300343da80410086266c48b89910dbe24644cf85ad1de9267e006899b0082010c3da86df1232245c37389409323003448988fd17d6003448987b71322158c26e899b088e159c021803d031a1f8424987991225266e3a68912932f188c3f54991801a244c47e8c4c9313133c25a494d8d0a21ca489c613193520de1518284905706140b347f18c5a0f743f847d987621f623a5c42d084e1d2a04ac57709de15d2035c1c30ce901a60068041007e0bc41798cfd120d00860ff82f50641004608b8348801f395c5a9400d80d226dc008800f001a0254010899706e20db4035894c893f1a643c185c0867714743d240218022003c00680950042267c1b5894d00d226dc1b3806b8de6244a018c73500570ecc3e94021801a0044007802112a2046c4e1806b129e00ac5f0849f1c1500b60da8118805700ac1cc800d001e004408d802112a201ac4a7896f005900be0da8166805b2fe474b402b801a0044007802112a2046c035894f093e25bc463800d0022003c0108951023601ac4a783111d4e26ec04a89c3067600c4016802b005e0dec11d826305c210041fc81c307a60d3c5fc88130ad639dc3d989d10dba1f742cbc7910ce901ae1888ea713760254035859712de2c2a2cbcea71376270c008800f001a2f847058011001e00347808913186616b4783406b80d226dc008800f001a1c9c39489470eda1a6460386990eda01ac008837b0b2e372c36e824305de1e9428e8d328043035c03489b70622046c04a89c3006200ac008800f001a00841d68bf312b220dc489837b0dea25042d989a28043035c03489b70622046c04a89c3132200440078021001a20ac123820506f6266c47488ed164a22d419083250f5a0e641d783b1129e262403489b70d6e1c9c40787de93373a9c4dd80d710560254188811b048e0dec4cd8c190aa1266e03489b70022003c0068521003e266c37a89a6983301a44db882b012a0c4408d824706f60044007800d085625042d98069136e0044006800f08562504018802b1345266e018802b08ce16842484989885a3062415cea7137602544e18011001e00344cd836f129a20dc4ac896117d220aa41bc011001e003404a836f129a270c3de482b9336035c03489b7006200ac008800f001a2dfc5f9882b064237640ff8837085a10ac21389411312007c233859b092120de5bf823b00d226dc018802b0022003c006802f0aa21484378801f1282119c131848f0f2e1b82415c0d700d226dc4c880210f5e1544216842b084e20ac41b8c770092071c0924989932226240108c77107a206441c80fd1dfd0eb61d6820706493c1623985909d4f01a44db8011001e003404a8ea706de3bd6372894c97f30044007800d0bd6184c5fc4ea780d226dc008800f001a1ba448943d7828e0f5c0d54e218cce178a643c3d30ff93066213882b18ed277631487ee9397045c1a749af8772034c19249ab8c563062358c5290d6124e63af87ec92030b843d2482b9312008417b82f510311f2617083f88f8b14742474095801e00340088069136e02544a6802b005e1bcc4cd826504761b9448c46b18c4615d2330c5170f410256008800f001a025477a894e812b2054008800f001a02544a085b30f9102564e180951356003c006801113ba24e41d88069136e10ac3e28f050b6e1ebc496856581ae154447688e7116a25bc19286b1161513f64738f10812b025440a85a90f890256007800d0022277449c89c3129a02542b285eb0c2638844a7409580220034007894d105624b403489b713ba24e42a289c3132200844d787bd12b2255c5d78b7b09fa253c1d88c97128e24041e98bdf038e02544e58c5f161635dc75f87331c3102561f783ed012a19843c28f1692030044007800d129a270c4d787bd12b22ebc4ab841d16f60cec48089cb0692274440687fc9203003c006801113ba24e403489b718be2c2c75f85eb0e663a9c2d389a71e16321c4804f0b9322262401085291aee17d422983db1df30f7458a44fd8022003c006894d13ba270c4d787bd12ae10745bd882b06763c2c48085291e4a0d2407d89d10aea13f477c4f25801a00440078f0b12020f4c6bb89cb07de13f41f68f249aef188c3f74d158bd6317a415c5ab001e003400889dd127215144e18ea70bd61ef468a89591056253a5fccc5f129d270e6bb8bf91385277619d89dc9e5720543e14f01805600bc7584d7786a20cec016802f06ae0cc44cf4c918a4215da5f7c5e10a121c72589c19b033a1fba4dfc10f0b3e2fba034c031005e01a43a686c68d070b6412240698d06272c006800f0022253c78089c3192224e419d806b00d200c401786c707a21c9c39d86c318622c2c4df867b123225c44b4875f126a2dec2ec87110fda2c4c48346839e02270c0358031005e20243e18c3106de3cac1f683ef05de02543418d771679324619d802d005e3242796c7d31e1b2ebc4624f018022003c0068f0d1e02244a795c33b001e1fec3fe86830efa06f4122834e9e1b003c00680111e5624e41ab8f0c9e570cec016802f06ce0cc2786c011001a) (ReplayFast.packedGroup 6 0x58c1ca41f583ea0284052867103ea1ecc0428083010e019c2bf86930d2a1a5c25b88fd0bc228a463c8a25190a28346588a2101c633642b5492392461ef2658ca0d0a521a5434b88fd014e1a4c51a86d514721a445188097131e17bc6588ced0f7a31844ac8b7f175e252c6498f210fa2132477783190e623642676c0a1013e0d440838136996317bc36a8a390cf6021404180870196038478f8c611c4e238c785831310a532162bf86d51472028c04f8cb10106021404387b303ea019c2bf86930d2a12dc2f08a2918f2289429486d514721a44518869711fa01941438a350f9a1ed403187bd190a2564510894b19b215ac05d80e91c4e0bcc50c83d10729336636a8a390d2228c42208cec98f3020c04280870f6607d4033857f0d261a5425b85e114521a4434b88fd18f2283466c8c850b26288266cc6d51472028c04f8cb186a20d741b28a151422087c1344c858a4617bc36a8a390d2228c43da87bd18c2256406580d7175e285479083990666087c3768a108aff1f342bf4c798f66168c0848f04826704cc07c4c758be61f424c0c5a71e6d1fd65f98baf07723574192457f945a1b5451c80a50146027c03386f10dca28745188cb10f4a1b4c24785a71e7907d63e681f50afe32c432f8c748aff1b5451c87f50afe32fa2ebc6e5146115fe36a8a39014a028c04280870d221a4c518878d0dd628742bf87a483eb1b5451c81f5143a1bac3788cd883eb321436a8a390fea29045ad8a250c421f343d980850106019404380670c6628a40fa8e09145a1d6c36a8a39014a028c04f86e50f4a124c3698a3083eb1b5451c8a351442335429185ef0f6a329c5068c790bae07d4518875f0fd625ec5d787d5177a0e644c08a1898f328d436a8a3916b628943e687b50f66028404f808501060194031808700320a1c084813901c237a46a58e2707a228c41ca8c791b49335629185ef12b2255c5d788cd16f61f4465ec5cd0e021faa642c6d514721a643498cbe8feb1fd43e68cb11462321450e857f0d731b5465e8a388aff029404f86950d72123c24a857f13d132c603280670d321a443ad4c858daa1bac51c49a3977a2862401c0850106021c2f7863714511fd605280a30f4a1fd43d546d5814a027c0438f3b0daa28b434886930d2a268c50e85a108ee123c35c880293471b5451686930d2228c479d8b1d014a028c05080850106021c4758a3d10061c9c2d488150b3a19d451087a9144a1884290878d18ca268c4788a29175e320e2f787d0900702940518085010e1e943d588090f191efe2ce8f3a8dab1a9479d80670f7e16b450e8f370dce1b5451847bf8d4a3cec052809f00ce3cf436a8a310dce28742d088028dab1a9479d80a3013e1a6434e8c830daa1b4c6588a11190a1efc1334c83814a028c032806719aa320a401c8030832123a786cf0d07f53cf620984489e77205473a4f3982c6179a79bc413088d34b63ba8cd4990b019464282271a593cd62948d831aed33c65ad8cf114813cce0658c6099e3203473a4ca98146027c11d836d04cd327e29a8e0496e7108435f4b5b96b628747978a310146027c5b98f33193e28842908f2f14620214041808712b232a45bf8baf0c4633c2799cb5b143a3cbc7998a3099e333c451485eb12b6180c2a68691147a2ce62108b390fa1327e7928c9e9e633cc43e84c9f96b628747978a3119e2327c6548f338eba1bc437b8a2d1422334e3488c06993f2d6c50e8f2f1462028c04f8b738f7a1bdc1a88cd296d30c043dc4b5b9e5e2d6c4ad8cf1145a28c4052809f00ce124c24a844d081a11245b487bd12ae2dec20e857901f61fbc1e98b73069e08ec64f4f318e4e1e92678c0a5014218843384b698146028404f80850106021c1a88cf1141a04fc0a080b901de23f41208e2704ce0d6c5084b5b9e5e28c405280a1013e2da424984951442113421085211e6223c444d8b7f12c215443de80cb06a233c45ad4f318a423cbc51880a50142027c2b985770c4203ec33885eb0a9a2dfc4ac87bd06a204fc6788a0c9e5f15bc36480a5013e021c3758ed114393c962ff816e9e2303bc2b34ed189263b4424a4f0b8faa25bc4738be110e6153c18b87bc9e0f20cc1fc4f0186961a0c1a44eff85061c8a1bbc331065a06341bb4ef586020cb4587c3bb077a01ca2a5c3030d2e0cc419686c10d86063426e8377856601ca1bac37506ee01320edc4230a960c9418f829b03b60bdc5874981871e0e541e981430fe63a6445289809dcb1a5c3624edf89be0644039452f8a5a14ba756c17f02cd37e646685cd1d321fbc27681a1015205b416488410e162c14438881f1bf2052c17c88ce9afb3a9c30c8bf9136e0f043ef45d58baa17340d081711af93a9e3f087dd078626da73cc51d0b4e19ba72bc2390db939463f68bdd16260afc5824e0b8dba1b6c2308241008537f6030893d0e6d379e3558ec49baf14cc7728c5093a303144e8492d941a005400b80131259357e3db8347069606ec08c4d2f866202fc5a74d2d8146027c13143c5880a3942006c00d0789349e0068e78992b00347564bb7801a2eda627c00d1dbd1d260068748930b00344c24bc3801a2f0a626c00d1bf9310e0068de6986700346eb49fd801a27f24f8c00d13e128160068a04811700340454089801a022201fc00d007d0236006808c8083003402049ed801a))) (q (ReplayFast.packedGroup 6 0xdfe1a48d850699076e0a78e750b6e28e42da837e829f28344d1814f194e28e20a7c5dd1482053c73a81db0a4228340248a3d014a028458e85b30cea28743108803123a23c42ba80fb164e25bc4738c6b09d12c9e62f8bbd142a28641f38bbe923b14840b78b7f175e15343e8842108561c9c48e49a3809228f40a785dd148225645d78b270c42029405089a28d531aa42184b2792b22ebc2ee8a41029e012451e80a501422c9c4d1c6750bd61ff41f389a2964f23345d785dd1482012451e80850106021c31b880314523a647908143073230144d145dd829e029405180a1164e19d431085dd0fd61d743d445dd83b615bc3f3808701060294050814f164e19d43298049147a15144bd8baf18c617743e94b27829e2c740248a3d164e33a451c4b278bd633da2eec16f00c60e641d883a1142a286418087b90a8214fc2ee80f511fa0e540f48332829f053c61b48eb8a7e1ee20a7ca0d06c6076c3de89570a4231e440681db009228f450687bd12c620cc4ab841d16f61eec0418085010e053c2f78a290bd614842b7854502de273404b8a4116b631f432f85bb11d61efc48d8b050fda28c415f875d07f2382c1d08541164e2862475ca0d009228f43de895917e6053c2fb85f902de025c0428083131e021c41e83b312d623ac39a8731053628b451a8c1114621bb450880591c4e321606b832498fb03fc316857498f32f3c63344f189e613c25e7c41d16f62f3a59cc541164d1efe4e6809707b60f7458241ab84320cca0a7c7bf03b614845068049147a05bc04b898f102a203451c8a4106c6329c630895912ae258c06780d516fe2ebc5bd854d0faa1f445de842109920a743938827107a21c40a781ab123628c4652891d8d7e28b248dc9cd012e26ac582883987b61da43f641ab81fe18b458983dd03551efe63381db0c46148450687bf145a30dc4e68097131e329c1b188388f7f012451e8a0d03b6188c290816f102a28e4653895919aa2dfc51a854d0e762dca0edca2503b61efc51c484992fa25ec4738baf167215321b2cc091e3d076e50681db145a0d8c5128049147a273404b80850106263c04383650c4218f43198a41145217bc29187bd107331844ac895716fe2dec2a687eb084e37e21b2c3f3144a02940508c990ce1076e506854510920d941f98a25009228f44e680a50142025c0428083131e021c0ed859b0ce2188431e8633148228a42f785230f7a31844ac895701aa2dfc5d788cd16f6153479087d11d3217343f587ef097e246a0edc1db14391236259848c83b728342a2884906ca020c04280871072289448e8c79145214e41f98049147a076c50a816f0bc61ee41808cc083b71ef44ac8bf3175e2dfc4e68097131e0ec44c08c5f161610a42fc81da98f3012451e85230bde05bc3de895916fe2dcc2a6491d809228f44e68097010a020c4c780870c4218f43198a41145217bc29187bd18c225644ab80d516fe2ebc4668b7b0a9a3c843e88e990b9a1fac3f7842912370a740d084ed1dd921261cc8a0d07e628940248a3d02de0294050808501060194031808719ce21243de895916fe2ebc5f98f210faa28a42fc85f70c6614e4338859b143a246c50a8b69079d246e4e68097131e076c4c048498732212241cc8390732339c475c727109301244b58a3c907315141b28727144a012451e816f010a020c043896b0f7a0e841d88959143228545d783010fa217bc69f8a28905f0e843e94365941a0d441ae8365142a284410f8c8e8e270ecc1fc4049902601221dfc4b30bc1012673a8713105e28e40248363141a16d450e874d198501264178a391cea2124516804919322892024c0a50142337c33a88eb0fc220bc51c8a410c42012450a83bf1a422862024c82f147228b473a8b75009228842d3891c809320bc51c87bd105e28e429080a50142337c33a86211cea10742ba87e107321bc44b08be912b22fcc5bf8521139a025c4c78a1d0b6a283407e80d718d615441928021084e1d2c102881b02ea20e4024812491d720bc6638a38905f39d42d98a1d105e34b4687482f9cea16a4510859d144a16dc50685b3143a1c4c05280a119be19d431088eb0e7a28b42158a410e4e02940518a3518fa19fc35b86e712361ea45188b7b083a20ba389ccdf0fb904be51a8085010601944ac895712622dec3f685d907a62f3450c8ccb02c60e3c13582870e221c4c0f88685092e28c409785e098b323f42388cb4825f34dc29c8347025e046236ac87703911ae605280a10ce218cc5ad8a24891b0a0c47e41f599920d8c656416f8d7228c40fa8a2d00ce123479e86d5147205bc51e80a50146027c3788a1d091e1b4c40987a88d7307d435c4c1d866202e45a7498186ba2cb406b8c1c92b7106423945d7852e0fe2246c981144a07d451686d51472019c2468f3712b6029404f849308ce175a4c0c95b0daa28e40b78a3d16b6335c520495b80ce07d44c0848c8abb0dec1a5448d83ea28b40b78a3d19be1ecc2b585630aba1cf464d41f58d221a4c0b78a3d014a028c04280870e9a1e943d588050f1905be36a8a39014a027c04381f50bd60fcc2b7895b146231e45108c850d2a11dc0b7896f11ce324c21086eb18b105be64286970d2a23f40fa848d02de019c0438693193a28642f58bbc990b1b5451c81f5197e256e364869112b531e679281f48aff) (q (ReplayFast.packedGroup 6 0x185403942858e461c7416b82849be7012400a8013002e241a6dfc0490e9a34ec4c244df8092110470486bf0d86271c26f82b100e536b627f84150969364600e84af050d361608a834e9abb08544fc4d3f811e024c696c4711a1f006c08c4c8f836a323a3ccc6730f3219c2093c127030f061c0e94cf78dca2a02678c2cf0f4933be231858899db1d7c5414ce987de0fb47134ce78c822cba66fc2e90f4d044e089808899bb25bc4738c9299b73b4466cc04904ba0132082c1050111335e15082ee99ab1764433882e99a316742c44ccb84861b72664c8cf12f61fca663ccdd19f5330e31687ef034a15ea660c82f197f219c61f4cb196f622fc3f787eb0b9a0b242768c56995b12c425984709953134425b4ca59dce1f4264cca93040a297a64ac5e90bc206140b24c8f8182059263cc04900263252633c237068d318e0c683d098b30dbc1cb81ef048930de1f68c368f0b1e143fc4c378f0e1fea619c049002a005c009894e985b06ec59f4c118096099a5fdc2db14192f3608b858a941b01245064bbf8e521dbc5634b2d86ba2cb24c9c30b13252d6e2918e708e97009c3a54b2780763b5a58ec2f31d712c461b18e7a948326e46df4a3d86a636b251cc74f1d4928d63bc8e5693eb1a744fa4a318d423bfa516c2931c1d28961698df280c713fc031483783d220da510c6991d69287624884f90929286602480150026005c48c4987984a261a016c0c10059261e0248013002e00544c34a1594de08ec5734a1180922fea506c015186527361b885b893471084363498f87a61fb248ec4110a62111248dc30d0f7123f65bf8c9291cb0bfc0878369069520ee17f8b4f183a006478047d992b22ebc3ec4803874e394a3f8c0ef06e60cc23edc36706591efe5d78b0a8d730e9c3e9464786f21f1a153c415054d12360f4822487e70a0c38f43818a72191a0fac233068d03de00c80f682df0fec20082bd05cd02963ba86dc8143006c079409f99c21fb204bc297053a1002043c8e71e3d020e17f8eba80cf0c1c69f4063882a11ca024c381186e018c5108049143a169c0fa80a1014a19c424680870106290435c865300ce119c5888a30810b0f4c67c406780c628840248a1d0b4e029404f8492809301242468a4080930fcc51c8085009228f40338a190742018c5108097131e0f643df816f14491efe0318a2100ce28641f98a39010a07d405280a10b2619c43108d208bbb05d41fd448d901a0e021f9c815070105be5ad85ab17be25ac3de8a0d038e25644ab8963175e2dec4198bbd1aee0fe426582971c31019e1c0806718cd02160318a210142027c1a8836306ae283450a85ab19b5019e1c08c3700ce07d40318a21014a02840428a250b261f6c3388621025f2ddc3f540858702012451e806703ea018c51089cd012e0214041808716b616ac32f8a0d06c61ef44ac895712c2258c5d78b7b17d220cc3f587ed0fe20c1c315862307a60f6c3df88471452236c44e85330bc20fcc097816f0faa132c2fd805b1d8e05e40ba8c2d05cd05be04b898f07320ed41d9838f107a1cbc2468a34825f018c51081f50702197c1f985330bc2012451e895716f61fb41e985ab141a0d8c4b58399025e12341c74067870230dc0338cf1144a018c51085310bb9019e1c08c6700c628842c98067146a1d7423c816f010e1d7c1838a310f7214dc29a8c5880cf018c510875d00ce17760b78c38885314a43118c6487e7058c6284067810e019c29985370a6a12d45a588fc8703029405081f50cea0e0431b8a4100c628842998e750b5228e42d58a0d0c4205bc1b187bd12ae2dec3f783d919a10e060318a211cea164c0418087014a02840fa86750ca616a41c08a3883eb018c7928a20829f1fbc051c1a50ae9018e0248a3d029e018c2cf85b5144a287429083f312b22ebc0ed8b7f00ca028a0edc3b5028317e43ea40a387e6258c419814f00c6167c512852103b629040248a3d134628e44ab8bcf16f6028c08d89cd012e263c0a081f5104e20f4423887b0f7e246c0e487ed14620afc2ee83fe87e7053c03185b5143a268c51c880319dd07d61d989cd012e25644ab8baf16f62f3c3e988470e6a1cc41ed8a2d146a1fb46088769146105060a780630b6a28744d18a390146012451e811b012e263c43b8c77039205041b08a110dd632a4518414187661ef44b58963052e20cc20040658bee10a42a6406383b629044d18a39009228f40a78545014a028404f808501060194031808716b628941f986b90ce228a431085ef0a4605040fa87ef021e0da409c83d11a962f320fac049147a053c0ed8a41134628e45ad83f30106021404386b9145217bc291814112fa25ec5f08baf1006317c51886ed11c905065ad8a2503ea028404f8f33028113a621085528147076c52083dd009228f40a780a5014602140418087123a268c51c84e90fde25f44bd881d17c22ebc4018a31107628941f9859f0d7228a42f78f309347268c0a7491d829e247451c89a38b6e3cea48ec75d03b629041ee8049147a053c0b780850106021c3f6897d12f620745f08baf09d2200c518883b144a0fcc2cf8e750d721e3c51486ed0dca17bc5088a2d18be016450a483b829e14847978c651075200e0a787bd0bbb0d846548a1089d3076c520814f010a020c043862d0c5228941f98a290b3e1ae20edc80d03b5) (ReplayFast.packedGroup 6 0x159a7a6c21906613d2e12183ed068d3d263c4878b18f13d1e028813e9e831dcc17587a49e7f148459d4f0f8eca3c3a776cd1d0ff61dec63c4ec381d60cba756c23b069538c62f785d29b43178c2f0815b095601ca5fac3b1118e25bc4be8f1907f62c2c62f82971ca205d47184be787f22eee5fa831c93fb0d9c17f837693f30d8c52a461d8cf23b0c337461b938618743ef87dd0c360032353c7e10fba18763a9800c8aaf259433e8bba85231b746d086de805f3bb47a089631066255c5bd8959175e14c42ab8acd05222b2c0178a8f0a662b0451189eb135a0e841ec8bbd105e0fec1fc85f30bea175c41e8e508aaf20342ab455d837a06fc69b45578a6214dc29a801f0aae1ff43fc82dd0ef60fbc00a45578c82190c68c801484ff09fc00a42918a62244c3a989b70c3a0a4453d800d1d2d0a4629882911586244c39e8ac70cfe1d540178a8f0a6e14d400f851f05e62f9c379855d14ca2eec2ab455d951e0e6c17987b70a3e1ecc0fb826b051227e416a8b29159a0f642ae88bb0705157645782f318f61a9c439455783f2084c63d8a7a852314c429b8535003e0a4410b8c191d390a46148874d0f661f8c2ad86c485230a440c88e9c871b1e2c3fd42918f662edc362855b193500be3dd85310a662b0451189eb135a1ecc7a0895912ae2ebc5bd8291158600bc5668557073215741e9838d0fda2f743f78d7d0eba18a456587d30faa1c9c26585f50e3e2b1c3988765162915763dd8f4112b2255c5bd853105222b0c017855707322ebc29b8535003e1edc3d98f470a620a4456185330a6e14d400f87b70aba0e5c0b381b513fa079c1a749fd8f66269a2aec7b313f9155e2988acd0a6e14d400f85330f6e1ecc2ab855d071e27f60f4827913f915761e987ed0eba3cfc1ca81b702cd155e2988acd0a6e14d400f87b70f6601b475683d30fda1fbc3ae86211c163cfc1ca81b702fe155c0f38215043215747a1c3e30029157629885370f6e145c33885ab023215722abc7b70f6607dc16c855700293cfe14181ef158e24e47a14ead8a6214dc29a801f0f6e1ecc1c7839103e209f414181e9030a054c0bf8ac7002a155c2848eac8aaf145c2ab4ead8c4214143f586e30ebe2b122abc7b30ce2155c361402f8a620a4456185370a6a007c29987b7005e3cfc756807307ce0e3c1c8827d02a600543bd864110013cfe1f383990a620a44561802f1e8225645d785370a6a007c3db87b31e7e3d1e1e1818315960e5c3e981e90e4e1b0279fc01f182601cc793c2170d8100be29885370a6a007c29987b70f6601bc03889fd03ce07a41f3834f005e0e5a756c06d04f20e3c1ca83eb02cd2efe1e183c100e520ae24c8b14852314c45df8acd0a662b0479f8f4112ae2dec4ac8931175e288c4f589ad0a6e1edc3d98d7d15963c9c1cc882b072a0e3c0db83d302ce3ab43f68bdd0fde05a43ae86210c523d1c563867f0e5233ec3b285f30b7e211c38a829118ed3d1e29887b30e3e1e642d386f115413c9e64b87d3158e1c9c38f876d1a9b1b945624bbf8a622efc56588051e8a270c1e08c18977f3cfc7a08959175e14c429b8535003e14cc3db8f270ef61df45df80150fa60fac6a64f278f6e1ecc7938ac70e3e1cfc5a584b50a023c5a793cc9707320e541c781b707d2203479380149e7f3d044ac89310a6214dc29a801f04d609f41418ac70cfe3cfc5668f4715961ca4388875d101a1fec3fc83eb0c8200527a3c5311e7e2b3429b8535003e09e460c8f45900a3a9a79fcf4112b224c479f87b30eba14c429b8535003e07bc1418ac70ebe3d0e36e8ac49e7f14c429b8535003e0a0c563867f04d61c443948acb1afb204c6be4b438cfe325c3948b4297cf14c479f8ac50a6e14d400f87b303ce08d453286f30dee2b0c5f38aa09e833bb43de4f3f8a6214dc29a801f0f661bac37686e5154229945618f3b842a2f9a776c5311dda0d5c53d4eed86a214c429b8535003e1edc79f834b1abe03bc7768f3a9e7f08cc79dc36114c93cce40986130ada159c33c85350a3a111a62bc7ed17ba315a2ebc29d0bad0a5614c82949e631ecc7354f2f9e5e29a43768ada9e5f1b943798a6a9dbf2b843798a708093012476f437580920dd21bbc04906ed3bd60248ef49afb01246be4ea780923a9a2a5c0490a950036024800c9a4f01246934bb780922eda627c049189d1d260248748930b01244c24bc380922f0a626c0491899310e0248c4293fb01244fe49f1809227c2502c0491409005602480148027012400940178092005a60cc0491831304e0248c129a6301246984bf980922fe258cc04916312fae0248bea9a03012468049538092254a4e1c049138526ee02489ba936f01244db460f8092183a4d3c049134d0136024804c809f01240274b3f80922cfa039c04900e520ae1ca838f036e20aa77dc5211df61ef2792c7771e1711943704f05809228340098017002a010c3704eff8092182c30380729ddb1edc29a85370662084c01f4ed786da36ba763c3551d5d3aee4068bda9d730ac41994e158092005c70a4eb5903620f417a8a3c9d4b1fec5fd834e9cf7012410f80590d8613741bb4e7596ee35da587c049161d39c61578191079d395e15982b10669165e3c785969c2f012400b8e16985b01241a586df185a1b726b1c1bf1ac5383e2b3856b0b4e111a705c0490c22))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c4ae45dd92c620cc4ac8baf076a17743ea471387b61fb2172c2e50e25429e26487d082830ee40a0448d8546123277cc1db1df13bbe2fc8eef0fa942962758406835b06b4851c17f03a5428628e859b0cdd41f6764871699f724c45d78cfb20fa2d1a4fec9fd1f8e1f6a84fc36106c6290a6abd09f0442183c6ab509f855e1d0c3498219001a12ac142509d97121a5480a509b8bb22a3284cc5d914e9425e04886391a11425649a897ea1271d343018c9aa123041c01f508f917625f41c187ed12ef09ac4bb508b834e422a846c3a705e60e0a845c19d024542260e38b14a10f107c045464b8c962cba842c4970e2d3d0e1f28f428aff0c3c2bf5083982e08843075081860e0e52453c8a70fd941fe29f85e30bc2056c2538072a0fb17ac24b85e0a0f7058c59c8ecb1fd938560098e148b831dcc2e04fed8c023fb283cc4b10ee21c7283bc7310055399e1db8e66a0e73db48395075895a005a839d06b0b2141c65ec839505aa0a1a837ca3313f626f45fa8aeea0db0abc1e8506b8d2a1a5c01f50698a7e005c0b085e8a0cf1df43ff506587622a1266eccdd1779418e57a90351531414e7ef83010546414a830c2a50e45337e3be8cdea0bf2ebc7f9505d860e3b2a82dcaa90dea29b282cc4cb0fa5403e175900ea05340a43f5505794f208145315055911208ba829cb0f071d0b7e12182dea0a314846324e3b89f614243d34bef8a7e38ec5f79013002d413e11e82de8e37202468e45df8f6a177c38d4d43861a350a824c30d20914136535875f14d940fe186903ea0971a6461c4fc1861a1a747e0823f847e00527fbcff714e141261418396a08f110c7ef504595da410e3798a6ca083058431c85e49f833f0400a503f802a09f411e81f69f6b18dc7da503da042046281dc243068d40e680a8f00a06f14cc8008fa51a0602447dd4b9985fe0dac5cc87b903da259a5d5c80b175532fe65f8bbca06b2ef443385d8a0671f541d08c5f14e940c61d083b114e940be0858c78a05b0f645454f118b563c42814c7ef20523fe2815ca0d18f20d32814c75f204940662a09018a04f030401f4b9b8a722e6a812c3d9152940860de9020a0470a940fb5021836a17926f7cdef157d407e0768f4e97df12c45f7501d86ae2a2280dcdf3187e3dc23edc2ff0fb540663db834f141a405c020427587120e141618274a02f1edc11e834ea02b02e401f50138e3a0b5c3915011846207da807c23705bd40365658abd150e2f0452c500b842207da0afc15f01113e461858f90a0130c0c7d95007874e0e22802c351069927b62c680b913d9400e350827f84fe1c7a800c5e10bce06e47dd4fff87b22a4a7fec3d915353fee3af85d89ff30f6454b4ff7840a2a1a7fac5ff18793fce7f187d519f634927f8c5331871378e6f18ac29fbf0c047ef4fef837631e2742c3a11d0a317a7f6c60500e53fae55e852115953fa61b38b989fcf0da45cc4fe5837606dc044830b01913a1674283829fc72ef45494fe181260fc27bac2dd1ee93f7e58783329fbb06dc04485410bc53f4e59c8fd30bc13ce62a08f389fb7133c20784449fb30bfc60e834a9faf008c4ca4e2f85e638ba7eacabb15322bb45648ae7150a0bcc2908d838d0a360c49c4b6d96da2682588cabf153a2a2452d8af505e62c427e9cd03081e023264ccc9914e93f462c9846899db33b454044698b16236463c811508d2010a7e7c40d08e13f36577875f15d13f2e0c18c8e9f7702ec7dd4fc995362a1c4b28a709f8f01bc03883ce9f8b0ec453f4fc3876225aa7e0c27d03ed3efe16e82d50e3d3ef61f783ed00293eee0c0816498430bcc6104fb9951e14845464e119c222bb27dbcadd0ebe2b6a7dac80d0cdd341e6838add0d0a2b6a7d9c69d0f71122624484d589aa11127d8c951165a24b27d7c1bb036a0e5a7d6cae90bde2b427d5c30f072d0efe29f83be9f5316342c5850512b53dc600a8f709f4f135426d86789f4b14cc6eb8d030bcd3e8e649854d0a462b02613c51d184d3e8617d88529f3f1ed41984f9d8d223e6e10a8b4c9f33086c19a4f978d221b726c9c1451b253e5623386e09eff0fbc32188009ac71a4426f49f583720c1c1cb8d63054a0a1a4e5c6510c9e3e5412189cb0f6a0c247bf86e29397090c1a789cb0b0e27d27cac30b0026090c6c24f9380820d3a7c8c30901113e3e0658e769f1b043c2cf858f17b61fe41f78b3e96531df45944cef8b2a33ba7c5c237069d271e1f683ef002d03ce2b489c701e53e2611b834c9f0b197c7c24f8788c22c327c1c36d1f053e1632c85629e171e247854f8387de3e06085834c9eff11b40214f49822e3d224e5c9cb069e36147a48f551ef200fa4e5c3ef13953df61d883fa9ef70db402881389ee711bc69883e307ca3c127b7cf6f1ee52be63488af89ef311b43714f7796ba04547aa4f75859e1e9a7b9c1bf0a120b747b8c013002e25227b7c509037e0b7400a4dff838e37fa7b6c1150a7a16427b5c7770ef231e27b4c7a90f420ab41774f67910220fa5d8cbb11e413d9625982849e0f3c1c4ba4f6385fe0d9c69c4f6188da11bc00980429ebf06240e9401f802e004c00a801e9ebb0bfc1b38eac9eb7090c62185909eb301342494f5780e6110c2b14f558d3a1a6c01f4225969e03d403682249ea71b74121898689f313e42384f5185de34ca7a7c5ab1c16) (ReplayFast.packedGroup 6 0x214c4b487d3177a132c39381db10e625f4573831120e62b7c0578af507b23f54349908e815f0e6c29082f310a625a43e98bbd099617ac0ed88ab18b6295c46788f1109e24a43d888a913fe28dc4e085bd0fce41e4555845720a215dc0d380fb0dde0f5403f84f30da208ac057829b1c5a33fc1e99004815f20f44138061110e21c449e80af0e6e3e34138822e87ab18c44878915107a20a41ea8e2ca0f314742da8fb4a0e727fc51b89c10e521cd4576883d20e62bd42ec8c3f0ed218b44108b04a0e71dbc40690f10ffd41c606c854e9bf3148c6fc4b4f8a722d3a3c5c3ed0f1527d60df89f49c63148c7184d8586163612287c8130a1e2fe43534df9804a37e25ebc4f317ad394604e8e509d0b0bcc742482188b620827e8c30120e111a62988468939714c47e8478b8f16272a4fac08f13e9414e0389052a06f158481b4fdd837e3f7280cc53f20313e7600e8f9c9ef73dec09d480385e6200a837c5ab21b5401e3d990729f1b0bcc8034cb58d3a32d2677c53119dd3dbe31e8f8c9abb1a5c6ae4c438486310a4f8c6a113e13d3634b91048c13182485f44bf897e42926c8c3031e9928e60498d90880f12fc20349d18d2228e23fbc7f71edd160e2c189d09313103c4c44049856601227fac09b013a10026fac7431be937de39d9078989b02a413a460f81ae3182306c6bf1bee1b0209ac135101e43a409a84f7a226203c3018caf0fba34ac27b89b68913203c626874d0c1a1f7434a860f055e0aac36384890f553c2618f8b2ba19222aa306c60d0e9a261209acb57026920d641a8b2a9c43087c3ed454b8432152a6afc4db0d7d04d609a8831902a2f1a09ac83115362a1c1cd82f3157a2b2c2908ae9026a20546828efd0f8229c452c85b31caa391c4558aef0d0a214a142c2851c8d344e2db8d12906320c41b582ff178e3bf45a787c71abe3882613c0d711ce22bc5e08c270649253633a90a30bc920c609a8815106233a46c38d050f860d447238f09129a2a544dc89f7145e2adc5408aeb132a294a784cab1151e26b451189eb14f62b344ca8a4c929b253454586ef14bd25364a68f089c8f1a4c39d86bf0d823f6c723494d8a420e844a68ff514ee1bbc52e4ff585e6316c45588af10a61a145788ff920dd25365228a5b05e60f644a64f09953e1bbc5314d1386f21f2a4cac3d91a2525365228a5b132a274c5058a55129a2fd2674c8151ded271e15487aa906320545d58831167a2e94325877d0b6e0fbc7de8ce9138e3c244968df3003e004c4a88069128e316c29088ab21ea2862142c6930e761afc3608fdb043a08541424f2b84322d326fbcfdb19b7404c41b8722984f07e46fb413596ae309c7958ae115d204d43738aac826b20542d987cb026a336a795cc2710161fe432590ea9a270e84179910c984f20546898f2b102a0dbc6138a9314be1bd477b8a8a984f3cac1b583a106de446461389b513e628ac4b68ac314fe29a429082f31caa22ac4298d0710622b8c7ff910c984f20543e08f2b06de16cc58d4135902a1474613866f026a1254249840d1fe9336e40a851d0cee19bc0c58fed03a602440478cdb0f561ea43a0878ca2332ad455b836f0dd2298a745ce2d1d160e12886c35501ae396672c8bf4a203148461f8d8912f5357e05d832f06623f1c8804b4f85fe150429f8d5f221a2d3a07ac2d10f1902ee05d818101e9191e2d2864696570bc43d78b2b065d445e3778a68a22b2a0453f86e714ed13de0c181891a12179427b86749d033a042a65113901e143c30786a69edb16447b6803ea1e743cc52c51118a6617fc2d48562a21f40544b350ef85520aac1994bf7802643ba5cccbf706d62e642db85410a7e20ec6af910d83ce01025ccc36b13b20bfc5cc87b91e021a7c80a510b99da2a22884caa90ebe2aba883cfb715c51d5e55c875f157d18363ab860d0fb942a617c90a89bbb377456451058eb2085c3624fe9843e3fa2400c3ed1001440e1b18a44a2030abc87fc18300e543f67138c7b1be543ee08b8c78a1f329fc33e8a80a1ef074433850f58d0a4322875d0eb0ff943ce55e8acb18d62a1a83cc69320f13eee26885e89e13389c1d38df298a3314478481b71f753efe3498fbf0e3e20dc36250f187de0fb43258e149d4b0c1c7524eed86b625e2752c3e71dda3a92877c015002e245a876c2e1218943ae3be83ef186543a63018d8ca1cf1dbc3fc50e595d2414455e4bef8d3e12cc5f7495d8a7e2572871c36912cd4386084803ea1bf20343b786370ff106660cc81c8a003400478448cb919624e286ec60d177e1f7a86dc0ed1cfd43661ab8a80a1af0f641cd82f3211d17f6030890b0bf9435614181f6a1a71a840fb50d19a021f727d0cdc51f422062867c3e5072d43361868394a1970b541c850c985e6214a7d2c609138636343ee89b71a02060c7d28f08a18f224476450c587360d5c1fc50c3951e0bcc53d41f5861207d2860cc3f14e90c6e18d8550875717e41d54c8b8aaa153406c8c8aa15f1d0485750bf8a66158a85ec3bb04360c0419650bb83ae08ba85ccebf18ed42de85b80149ecb007434f8f64a16f1dcc80150b5977a2a32859cbbd120d42c60c78072a15f0eec176827b04360ad2502c6a1061a281283dc30f20f542b64b78bf51df30f6c77c50ab87ca0f8c70a50a985f62c9a70bc0131c2d1f8e00687e292bb)) (q (ReplayFast.packedGroup 6 0x1d6c76784d309ba0e3c2bf87b50f6e0c34843483b8e7e2fac225815b1f5620ea4a6c3071b0e0d3c0168396844b0894041483b940a25740454225811e35f440a83071b0e0f8c83d8119069e0b4c166838f072e1e8c0ad8ece83e30c046c38b9906d62d3c41d8c3903da0892041c1331c8e020c31a86391c2e2fdc3748a18810720545e38d7d0266391c77e90cb102a020c0f883d3109a145c7b4875d0a0625342f590d7013e3e4a86bc3b12229432e5708aad212f1bd4538484d9c2e2fdc37a894083e3020c183881520f604641a7884d048a28340ad81f10a2e3b3c1e8907f85561eaa80cc2ef05420aac1c74e47902a3412657c2b1044d23be7f6907e91d700746da441385da35d2099cd7d102a361c6828bc70f821f0c72384130c6a18e432a828507c6160c65788eb11de04ca2c1c583203123ae1838c39195e1a540b188eb1e71104e40a8d051b0e35f404190970126145c7b48503129a18043028fed18261eac15486c7134e104c22250979afa020c40a8d051b0e425c1f18284a12f41ec657811920310a164a08a190dde385a057c0af0509313e349827b189e1c8a835c30706de2454508834891d712dc76588eaa07b149c35f84d300e536867f68da09f272bac55786e715c532be48d830718721a548358f92962b2c4c1fd45278d860ac435f41ef84420cca041c161011e0c1c1f2884d072e3b2c83d839102163fb483f903d0112149c0f79097010623ae03783d089b320443018caf11d60f0c5df84d9166e19d433790410b6e074a351c3e70ff908964b387b90d460892519c69519e51d5e3ab8ab682670c3c0b180130192423c0c68132937b26f44fd8a33162942fe4da89f314562c52854c043007e1642852c5a10f8d40ae1f8902aa1470bac11b8266a1272ba43738ae092371a5c48d508fa1960e52841c7ab0f420b4417750738e522a0a71ec30d1c793e261cd8c5a995317a465485e298cf0c1c1f18c669e7f0f8c1f28a0d06953b3e15983d0973b043c5ce4df1807e01041a545a58b4a14e46f8810f00ce19144ad858c8ae314842b84e8b8e4e268a69dc74f1a7539260368221134d35c61808b0f1dea0cbc11080eb00e533f6349874321061b0262cca0d18f20c1c67e4a2f9d960a1a490c36f0f8d2456183892091d743743ee484d860e0d2462c834e906b1a7c475452789660a0c0444285850a20c453a4285906204d431b86350c7218845408a791c4e149c33e868521f20a145414527826a18dc54486390c6a389c15b8a7b1502188453c852114262674860897d103a414453b89cd148a2074439857318fa42a2292c6931c91128e5bf8baf106a233a244c36d1f1102be05786210c7218d431b84a309122a546f9867d0d0a2a4c54b8a8d06220a1629282848913149c30188110912363468345278f5a18dc31a86390c4216f47458527137228bc50c8aeb15d20adc8128cbf19821fbc2fb85f912f62ebc45c8e2d211a210c44c8a2c8a4f16f431086371d160c4433e86850a4e0a164268d71050a3fe45638915155135c67ff8ac3154a24563f788dd96ca4142426cae3050a2bc2293c5bd0c4218dc74586350c7216cc342867d0cf60c4440a87cb0a4e213446e87270e76330457748dd8b6620543e5851d20f21eac360801505520964111484d8cfa2b8451589f3136a26544b645279ee22b8c57885258e7641e2251c0af0c6e18842518ab7158a2a548808aea894702bc31b86350c7218842928a8f1f7237cc54e8a8d062216f4251860310221f743f082b3079206242938a8b09121b9c549452790222452251c2b7142e26844ef8a9b0a4e2a2c22b90511e7e2084478881d05ea0bdc5bf897d00ca1fbc6a283dd10522c1446e881b0946108c42645278b662a6c40a90790e4e1f2c585896916f640a41b7873b14be1ba45494525815e18dc31085251022180c3f083110fba0acc1e4818905e6122439e8527122a35c455086e7158535c62908875119e226c4bd9051155e44241ec87f2922b16cc7674527956a1ba448a4525815e18dc31a86390c420bcc2de8e8b1ae2288c56689ad13d62b2c65f83d9073617dc2fc8c3f12fa25ec4578873175e22e429385250a9238b41c18323107e076440f501b98b6296a6b8c52105e635c443a8853119e226c4b4897b20a220bc80d872720e641e640a8ba18a3a2e82839cc3f155d401662d8a509fab0bac3d14e8b85e6287c4d48abf157a0e6c65f83d9198230fc265897b175e22e47454fbf98121f426fbc013002e37da4a0c013002e00544a04df7802a25426b8cacb22022bda51ec80f1a0925de1cd82f318b6259452149159a0a298a244c80f09121f0223bc2af0d8d02be09a8ae7015e11dc33e891488ef02bc09a8477122b424c56f476f92f6176223bc0af026a2a645648abb15ce180c1cd82f30a42204c3738853155622ac28e8c5b0cde16d452b40af826a2b9c057868515da19f456f86890d0e19ec5798a9907360bcc55d89ff146e270439d876f08ee2bd486b88af122a17dc2fc8886922b0f6481a89771d0911de39d813515321dbc57a90d7115e2aec51b89c113fe265452b8df705e60c441458a3d1eca29bc23b8285121f16d428e8d70910f31dc41f88191102034418f832306a6082a3b7c73b101a1dbc3ff87a10e3a3efc28e8fda87ab43c43fe40af826a2bcc09a8a9907362aec564852105e6) (q (ReplayFast.packedGroup 6 0x24f471886a901b60c6486f9105119d1aa600480ab0d5138c65bf85230a9a1324466842b08461cdc86f80db015602a446787051c61437e5bf854d0992380c86f8818a27b16a473f439d873e0e7289dc2410db936b66d6871c91fb23f447851399e4a31e276dc7b30a7e3b6c12082909bdf37bc0b28d3d9a7a342c558513795262a6c64b8a9693cb279457b5135959e2b5c3948ad2a2673c7c2a89131955a10ac570512f8a36420a69ecd0b1a7944b648a8c3aa21330d43bb9108a25318fc2ce858a8397042c0e580eb026d448e1d88e5298c73b2c631839084f30c3413c511384762d8a228c45108aa2c1a1e0c7df0fba0f045fc51058d021a2c39b50df9d7a0bd439b868d119d39661d88e58a1131a644a6455f89021114238855f1ced38e64ae84b69bef0fe41fd82e3211137ce2308435091d342e291852115812f6e109823304c92e461ae82f7019a0c824a4c5350a6e25224c5c2ef05960b3c1c7474b8e96154248cc355076217bc43648039532200c5424637902639e21f4d113157505961f486372246437c0b2464d8e82262c3d1464b84421b021eac5131a8d0e0663c8a0d2209059631b8165101a0f520b5c19702d638e20b2c80d0c962034685863702ca14e45ed838117f505964068d0b02ca19344a34165a25220341f48d0b0c6e2e443268df31bee005c5068c79002a007c50c816512321edc1a583511df60bcc713836722571bb470b4b91901a18dc5c85129901a18dc35151278e5e1cc441f4947802e004c00a8946a24b08643604d0b8c6e20341f687fc8c9b19346855123967a04d264ac41508e105960098ca9192a004c0b284b6a243226c2bb511f8ea21e921c0c539037606dc83d838097f7004c5fd511d829a0e2288dc51f119d446634e8966a22f087c36342a385460a1a628c2ff02163142648c03b006e32444f551158d3a08d42d25113955610ac56f510d934e0874039439d873a20f259dc67f167544263488b4ea20b389c5c48e1690bf00dc42f5101905e2a3287ccfc9154e43d63788ada9adf2aec55c8ab51ade2af2878c8e114c543ae3488ccaa1d30b84200479b8f360b2c38f50dd84660d3a785c23b1e15436e0db907ba0f617a286bc6e518e22942854c04b04c542561b6804b2145421e0258ed09d73012475c45278d22149a83dc4ff082a32a20b2c06f094e02240b24ee584323b9283acaef0cfe2b82835c04d091d0fa686f83e8a0cf1ebc1c2505b9f921bac37686930e7601645304fb585961e92628c36906910fa629986370bfe17841f4880d1f6a145c6818c510ff90fa631b8b9502c214cc2ff85e1101a3ed428d8517096e41d41f490669f6b20345ca85ff1f6a19d42d581ac9e4f1a5c7934fc98dca1bac552426985da09a415887a49f770fbc5084f9397e62ebc7f98fc915c102be34d80ae9e732bb456f872915e53c1637886f314c13936230848a9b4308e43704cfb86023f7c1dd82a307292cf63ba8b3c871b0fb41c64ce186123eca64ece4d0111246633d86851c8624625d5c35314852c8e5a68db5044601c4222494d84760dbc6168d389023257420a8b4e8f8f01043e383eb17551f1e020813510121c6c32583758eea3c12057c78908d61b6a020c135008202bc34d869d0d320dd40b081bf145d0dd609a80af0d221a6c02086330c6a25341ba813308e21de426cc2430dc10dd609a8041015e197426c86350d221a6434e869b0f6a16cc3e087c710222c8c36980431e0a058c79c908f1ba212dc24a837516c12c8e249848b007a0f3479c4a2f811e0224187891693eb311c00a455d99c21faa225c4db089502be0208135144202bc623855d00291e0e3938dd4815f04d40208a21015e1db46e586391d9e1e0c78240af826a01044fa8a211d9e28bc668801311de02ba517ca21002e1de448a88150cba1ea2510c5050a121b6a48bca2f072d1e0e3c182810e4a02bc2598042922b0b4416686dc8cbb197433187c091df0b4c16b86dc89b319545914041826a23bc40a87c10b6616743e184d90d321a4434e869b0f6a1ecc48a8c9d08e23d545108041129e252448b86e10eba33ec4bd8c8199021fb248ac815012602343bb851720f63da419e833f122923be09a88ef102a1ddc28b895d0f521e841568fed0cea19bc2f285b7035923be09a881511de368400e8c47002a058465485390f8216cc2388cb29b4304d476d8c3891df20543b68dcb1f56368447785391f253eae13d87410e3d3e4e3e085b308e132760b18c9d16712d860378b6084f309e41ca4c9d9f76327276dc53f0a823342767cb4f14222cfc36e4d138e1e42543f64cd18082010c36f4c158a0613fc65a4bfb802e00548544b99955e29cc37a8ae296e30dbc6bc4b4f8dbe2fec36d495d8a0613fc36d45a58dba141c36f41358b4a18dc09a83e7175525364a6895c96374424553495d98f241aa4adc8151a2525361b78c668b4b020c31981350c6614e46688b7100c617a440a859d00ce16944ad81ad0a2e19da41dcbeb0e41020e67480828aff1a1438840af861e3052041c7bb010602ba112cb1b044a2a920f8d05b15b904ce31a86391099020e40a81331c8e07c40414225a22e2b6a041c083102a089416b82dd05b62532112c08307c6089223ac7ef10ce1f4a112c225102a11d432e87c088eb020c04984751afa04cc40a87a90f420b2c174883b1db6) (ReplayFast.packedGroup 6 0x2abc72386f115e93cce1b68f809e53007434e829091d7169436f82911f9e23aa3b9c7710ee6004a1d7c3ad0642008419282f7075e3ba278dc53d19993c2e0d881af069d3bfe18083949d531ecc752c71f0a061c8a29ec53d0a760222642c3b11909389e1f18f1a9c2f02447f04b39961a3ab2328c6510025039e0738088877f0efc59c80889a97352c6314e158d2230c436084dd06ed37c62918f1f0a9a019406a80cf1e51369e14190cc9ad31da41ef87ec9a5f20346734bad8a6e14d404487b31e7508461088bad201534362308433091533e68318af2997b1a6c2368cab8b1218ec2c68df90b1131e67058f5698b306bc3384c458d821afc110844300e530ce07886150acd2fde3488a21169d2ede3db8d2e8a833c7c2f78caa8a7f150429f8088811b06fc686408b8d2239ea044c089011a022c0094ba78e7e146c3d04b6f8476079259fcabf0bde2b6258bcabb0bde2b5250cc7790eee004a506c6750ce614742dd49919a4e16424a2c62315ad1a3e2c98588898f20a44a286e50ed5079634c8ea88017131c1c2838302e207946c5800b103e319441f826d0d1d2596579855d15e904b6096804e92a3193c32884671b42004a4a7c3691b5d251e2d38e089283255c5bd8959119a32f2496c80d0c7a1ffa483c523194924166bb8b650d6123ee0e78670902f0fb41f78f0b00251f266698cd104762be459f81bb069611b47c84785932e1d263118d688c373bfc80046198fd60b243f743c3802619043c2438187822edc30c83c30fc1021626d898480870fbc00940338fc218643a4401786220e6c18e801712ee415a00fca6712ca2b3a00bd0051569005614884170dbd004e00f8f71002a005c0098043006628645068b6e807b17dc39787d0803f004c5068015002e31e40198a19007a385400f8e1706c20e044ab8b7b008602143ae86e0870300f43de8e14810b17643f68085120d01a62d38c1e806700f470a912b003f005400b8013008628341c08bf71182286462289050c361f247b88017002a004c034803d1c2a1ef44b1883312b22fcc78e88b90622059451482470066007c2948c59120e43f41cd8e2f119e0c7c0548816803f005400b8013125a25443e4801f1ee1230634886de8c37091c01e91411c290e0648287c91ee205945148247007a385400b80150026186c61991430702258c419895917e62ebc47d88c100660d5c0348f1d18de0ec458585dd0be60c746f3883f03fe14bc467461b802a005c009892d12a2184c3e48f71002e0054009892d12a2201430d89c31e8a2c5c69589b71a02062401e8e150d4a3ccc2d386f1128124b63e48f7102ca28a4291803d1c2a24141238017002a004c0198c79141a3164483838117120d5c034839b0f7a25644b18bf3119e20cc87e831f1e3a2e9c0688946920b1f247b88165145200f470a8017002a004c4968c33228625645d7890512a217bc62c90b2920b1f247b88905003f007c63c8b9e925b1f247b88c59007a0f4c3e48f71048e385463c8017002a28340098907069a0e041a7836d00d20e6c4964905848e0e043e48f71002a005c009890518b2241a482c7c91ee2005c00a801300d200f470a8905129e0f4c63c8a0d07360d341a7836d125b26447d849058f923dc40b28a290a520f4c123803d1c2a005c00a8013006631e4506914312b22ebc5f98905120e0e84417834d17120e041a8836d21fa01a4496829b119e3abc5d38947902e2862482c7c918b23dc23e4c017002a004c63c8a0d128e1f22250c905099631dc2fd829b1909102629486230baa15cc20484a08f93005c00a80130066230447d803d1c2a369c5f087c918662fec622c24707012fee1ab8bf4928f0f4c1ec8cf9120d1f266d3895716f6005c00a8013128e1f243ae8ea4928f0f6489f47c99026005c6d389631066255c5bd803d1c2a37c450c8939128e1cf42878e2706ae1f245148d770fde007c3108bfb0f6631123e4c8130c061f943d183990f913a9600b80150026176489f4df19b4e255c5bd8015002e004c0218a0d191b32343704da7807a450c70a4bad8542098a5d3c67b002a005c0098043141a1b7a5a8c7ed1b4e3c6205bc2f30a52052407e80cd1d5e02dc459455785e6155a426c6b10c462eb201ec03d050b20545e5403d802a005c009895116a237c41b78043007a0a148848b5910990a1600a80170026010c01e828516b316cc60f4b5198f228345ac8e2716a224b41aa8017002a004c0b2837510123a940348a291432241c2918b1d0736253c62d8ba71156007c43688530bd61a146c6894696a30dc45a88df0a057184c6c64df1802e00540098df1060e40aa8a2c6130acd450e3de836122830d5c1c04c45988a1c7289fcd7d120d14ae295868b119d44162cd84670b1d38162d58e04a1bf0bfc73d4109821a04244fa803e9bf3161c0de8b4e9b0b37e43f54d5d809a125219bc33d066e22e45f983d318f60e6c17981f907060c7c13580cb1fca1a740fb4cd195f211b411d86910b4a334c6c28cd1061234dc6ae90faa06f3b440488a091cb719bc33b818b03a538c628384928c132b6472d90370c111d8624d87610e1d012602481910d3e38c2830c04903221a7c3628e3189b6103c83080728d5314d421d856b00921b1218cca2702ca28fa0bbcbaf16fe148c79087d10a9a0a740bb84c918ee209c030885911aa)))) (q (q (ReplayFast.packedGroup 6 0x14d418540e98612059a044c0e90111055e0ab808882a30544044415d82ba022208ac1150111037e06f808881c7038c04440e181c202220b1c163011102f605e8088818f031c04440c38186022205fc0bf01110c2e29b808882cf0c2c04440c5818a0222053c0a70111006e00d8166803300640b34119803204627aaca4b149e3c8452c4f45838619c279dc51308c6122a57fc0ed0c2a2bfa580c04b16013c0e59184111b6930de0a99048878730dc1f783c283ef08640fb4ecf90161e1e3fe87fb0f0e121a4d9c9b313aa0222758cfad156d186e30d8e439c8638fc0444993932607d4044415982b20222753cd7b1c9b40c44b54ded842a404230dc533096610ec30d48ad8a4222b43de4de58a422f3a67ac5f70762258c419895917e62f848568847012e21dc25081c8931b14844c687bc85130c341444c4b886a3932607c0130f02261a5c9c59b172507ce3da834b03e63c0246ec62311ba35da601c0ef1fcd2f2e4a4897a8ed7147c61c407d80f601f43b54bc5981e0c725d5cbf5076235aa594c1bf1d9d191e0fc8eb08b731ed467a8b2886f32864370422786de089a020cbc506f216e45e28379026a05940208c030c8e2f2c60383f11755191e04982390dba1b8434d864708e1300e5e2813502ca01043bc8a1917970de40b2823b129a042c7998b391a52436a5e2c13510622f1429c836f214a338402782279d62089c6254bc5906204d4674804f06de08ec7588c4b1e52089e154822697571ed469c4b2b84761b82594c69b0d3a022258fc46d139d28f61f5801286cb317c06b836493872a2c52f86f5152525363db87b31299218e6ff85f1163e218a4bbc977175629124bbc35506be29724b6c5ef001d20ae37a8ae0901f054c1cb47c19f7a11bc65a46a78d2e3e6a32ec0cb1fd1160e11a8b6289ef126c41542599bca290a0f8cd19090d04ce4e1861321a24512005c80f1dee002a05bc091011e1e32005ca3d001609644078b99002f2f145948d190085002e40787c10b3a203c3e183711e76203c3e183511bda1f841cc86a7147a300c39e825917963a9c0f881331a7a13dc4da89f3145629fc5678ab515262b0c6d5896d154a0bcc05b80171daa21b44558423116e107400590c889ef34f41a8867f1e0629dc54f8a8b165625da099cbcb101e28f46f68c031d4e1cf412c84f7026a160c099865d059e30ea79dcbcb101e1f0c1a887c1147a37b43f083990d4e3a9c12c902d1ffe361c2ce8f039e061bd4795ca5f05e62972781c6f51486298c5328f0314b9160e4078d87179628f460189b71bda1f840c18ea70ea61cf412c84f70c7204d4099865d0c6a160c89685e70d3612da408c69b10212f2e4078bca9e0f0f6454840c9819202225f8ca1917e2004a594cb29090e2cd2700ce0114fd3a7e3fd81bf0ff137b6601873d04b21d544dd4111953a0bcc544403f822200fa6d5ce9f159d300e40787dd0fbe06443e0861700e60aac26bc6650f550966407874d18061f0c3ee87df03220aac03984db09ae1b1c12c9082810b02143ee4c038e9a203c3d587c10cca1f72584c2db059a1e8a502ca931ffe3f8c1d08f0692932ebc46687d50b9e0e640a18392917b29b43948a68914b10ec36248758c4630fa187c38b061e174a3fbca050a791d6600e86971e55190e15482ee8c830bbc3d2430586060c14044460981d60da419745cb927a1ce22cac7df0fc21d645fc40e581ca0222296c7590c95135623f84d4890f190424344f98a86246a27ac0fb1099121e3218012861f229445e4289861e0222079c47109f2300a060c505037a004a05ccae316de08ec578867f1e7637b47ab8a89020e0d441b780f3069e03ec27a87b31eaa045408880c1159a3dac370844d01722a74179839b051213146f7852915b2182483d865f1f4902e611d8f3b1bda03cc1a78b6f1eae041c1a8836f06da13d47aa81111ed61b842268af5022a2b3406080b90d3a1ecc07d89171d960bac69f822704c6121c24185691bde32ea27acded069e03ec57a86df0dba113450c8117036a06f45668cbb0a3e14a427a44c5a24221d2144cf4515e903ce79d8ded1eae041c1b78af506da0d445718a8916de2bc433f823b07a60cfc2ca86df0dba169451a8ecf0eba34c43fb81b7153a0bcc1cd833712922c242628c7b063e406c0fc80cb157e3f9406481f7051208440278487090603ca262c44d15e219fc51f8a07139222c44558935116e0e141c1827104da09bc26284f5a0f62b62262cdab0a5a171c2e584f51b2613143874b0987360bcc1e9887310a622ec455838318f60c7c13581f9019607dc7f2494987360bcc28f887310a622ec455838318f6406c13581f9157e07dc4a4433785e60d4488d83368b2b3cec6f68f57020e0dbc57a835115c62a245b78af10cfe08ec3d9869d1f023c942ca8a1900260bac1f18a9d0a3a30ec3d288130e4e278457b45959fca0f940db81bf01962a7465482f307362b6418f88ab219214a42918acd157e16545844f819e7637b47ab810706de2bd47b8cae3195f1bc45574107847634e475681bb185a3dac7aa869d0dc204540838caf09f2013c134822704c932be11d86e11e4a004c17590a304c2121465787a49eaf3cec6f6823b16de0d9c7ae8f63106230b457a8f55020e02e452d832f07320d8c2878f4595ee27944b54f3b95c608ec34d86df08c2) (q (ReplayFast.packedGroup 6 0x6cc28e89cd1e720f341b490730dae34dc1a780a704861b6400987a10f4a203417082ef13ca0a8415588b702ba0e4a45bc6f307622b744f989b514562a4c7ff8a050e5e2fd41798f19115e2f9c46283a50a56381a36bc7cd139a3ce42da851d011a1c9c42683e50dad213650c8cf100251b5e1e9907307621f3445e81cf037e0fbc33889e50bd640cc04f89690de622dc56e8a930e0642321e6c7cd01d2273479c85b50a3a0cdc04688d7117a1c9c1a4834b0db21b5c5088fbb0f4a2ca40e783e513ca0b8433885eb0de628120d9caa5011a013407487270f9a14741e6884d1e7241e42d98815050a004c24a81b31f4e1122426c6210a3a113419b811f22361f3404688d70e4e21343d0880d0f7a27944ab8b7b083a1fbc2b983d30a520d3c89a82430c72004a1e6c51d011a0134884844d01d20cdc08f911b0f9a235c39383cd1e7221343d087a5101a0b843de89e512c620cc5bc910f0b4e34e41e98d3706920d3c1bd8243011243bc1774d399cea0ffc89a81c30bfe19c25bcc7bd12c620cc2908cbb115a3f4c07f862b1f6244ac1ed83ff07f204743e78c60909b0cdc3e6808d11ae1d743ba86d913ca0d3c247c3d316f10f3628e85b3102a0a144264337823e446c3e6808d11ae1c9c19b844d08ca1184247804d079a3ce483c85b30a3a205414280c1109b125461e866e879b03ec3de8cbb12ae10742bc86210799123e08589f521210f3628e87cd0a4214a488791350b4e17fc33881af13ea405473f4337823e1f3404688d719660cdc085803f009a273c3ae87750f9a279407d911b16b201a43e28f39221e0f34210898d109a17ac8109134866f32cc046872714321b6c37089cf04864244009804d0a2a123c3d282ef00e201a479e411f88ce32cc08f8117227d047e2338cb30a7a166c2c6408d8e4e08ec1858d39023e446c08b911308ce0d3c3d9808c823f0cdc3ba87cd13ca1d743938d39032a12141b78f3906ce41cc1b6910906a21ef4637895712c2132c5bd8be90fda1fac1e983db0c56400489580fb023d0cde3e687271a7212141b3907307620dbc79c8351061608ec603867b0d3a1a6c01f87bd069e25641f28baf066e44da69cc23b1e4a004c50c82eb0675121611d8f25061634e475681bb0026286416790a31b4212143d24d098f9a11e468487bd11ae450c0858f5d06ae41ca8a1c363221134263dd895716f61fb43f583d30c4236ac7ff830702c23b2c48b8b951fda34dc8208d09021606bc26685bb0ce143d67e490f4967b1e8c6ba878c8e532b6c3948ae4871b1a4445e856f102a20c41428efd1dee41cc8879109154a1bd4436437590120e343ba8b3d176a1e841f784fb06e945063ae884c91f31c042e6486d917a1f3446b911b0a422b743978731145626d44f98b1d074e0bcc89a8e5510da059445588af0bf2279441e8bcf1c5623e289fca19163e0452713c46d08de389a896c36d22592bf63d98afd0a790426236846f021144b60878b391d5a11b4074512ba2422b7439a89bca2431cc439490be829f18b40a7511b958e1ca4561510f95721ca455a4aa595521ca455248d7a21e446c538836106a63ce446b8a86a23722f4887836106a63ce446b90728b6320542d848d7902a235a887d10f117a0d7c8845073a0e629fa887ca7106be2962884ca550e522942882c4870ffd43f628a87a0836b43f40da8018a1fb409c0da801aa1b7164c2378588a1a30bb43d550cd89b6111a815c813205542ce616834695f7167c57d50a78c520f743f74ef187623c82356c6ad1de132661e98cd08c8f2d542d985b700162a6c1428a8d1932429c523804f1062167453a8a8f18d623b445a90b30c8e270a859d0a7106229d464c8a47050a2a342ce8a8f18d6239c4b788ed116a002c54d9031190a1f5c0fc878289bf2eb426f4e438d32390a805cce10f721a6c0444119837604624ecc9d90111326664c828515193d960f38222993320c464c48d78b6e235a64ccc9916ae2a3a713c115022e27d264ccb550b6e33a48058a4714ea0d540278a8b0a42429c4d08a1713be17bc2fc85f71522059454e8e27193225bc4be8bf5161634d47b28ef9108631dc3158bcf12761fac4718f0f178210ac39b4f6596161c9c14580311cce2a4c54b86911eca390a64cca75214e22bc64c86478c8e321264cca7511ce22bc5e08c85084207e46188c98a14f0a1409a8a91151a002c54d85ef102a2d5c77e8bc7151e291c53a84fd18d5429607d857aa0c7437c7f4854b20231a54044408781ae021a805c00b1535201e66d86c0802f201c00b500184760c2c1a744f389e60afc4234fe78a7a23947ab82371a4d3f8631f810d22093f4e2fc8fbd81aa31827d8c7bd12b22ebc2fb90a713193eb60ed803d18ee3be478787ec9a6b0f7469a417796fe05dc78f478785ee034419043c387861e1a7d2c4870ff93e6e34d869d20293e464578c5a9f0f31e479380e29f0300fc0a880c89ed716ac2b38c9f01c53d5e2cf8dba9bef059c3dc4ddb86be37da5ebcddb17ad218e06a88629e07059c78149918a7a264276dc305221d1a9e00e86a6990b0d5464247618d0a1d82713c5391db51e6e168879a973b0c245ce4a2f82ba28ba4f6c53d13d932f629f8fd283ef0c0c0fb460985fe182229dc53b197918de309863681070594041494f860e389a29bc2ff129d0c2e7c380e882cf) (ReplayFast.packedGroup 6 0x147483c87cb0f561e8466c8e310f190dd63e682571e7220543e682571e72023408d8225154a1c9c28e85b30f561f2c1b2ccd9206d09763e682571e7202342a28135226a17bc1b287cd04ae3ce4404847084af023412b8f2e82ef17bc0bb4257844a2a943e6837513ca059489a808d1a0e1c9c28e880d1a3643443d084870ef61ca4009910f0bde148c637907304ae166c2da911b22120d8c6538c611df6256406582f1175e1f547f9839907d60e3c43e833284af1f341ba89e5044a2a94406851d1a36121c39387a10ef6004c86886610cee07340e781b1035e01cc426849504ae09741a64375811a3cbc2478c1112ae2dec41c895f12522564498808d1a0e26941ba86e515ba28ac7db8731127235142ec83dd16b231dc8958eb3112213ac83e8be496b30894552848f0dca2b74608895716f625645d78d450a3a18843e683b503b61f5488785eb0bea169c3389135172a2d640d64c11994e44241128aa5011a1ef4797835106ae41cc5e9c04b17b614742da890f092a1034070909102792f362f5867097370bd41054b7d8c7633ba5bcc63f17992d661128aa50a3a012c24a8433087a0db45ac80ed01c601cc11982ed18212d661128aa5121e012c28e87e7011a35b40e8807304d24254283878c962b0f7458a422588f202343e6822521ea3ce245ec3691db921b678687d4909b01bc28d84db0c3908967238479011a0892328c0e30279193e32786508e53382c73c46618a3a1eaa26cc5f51ab5123e046872888e32f1c83943cd901a338a1c6cf3118010dc60ba8c2e811b1f3404681b3117a0dc426c43758e661cbc56e43718f9a06cc46b88bd06ea27941e6911b091e023423c8727106241cc1d88661071a1a6c665801308e2191c1ec82f3102a0a143d1910f05c2148478c8be706e2231c10288730dfe2b72238c661091e023423c83cd223606cc1c6869b139e105c61c438d88e232d436d86e1071a090c3238b7d002519862478727102a19820d9c375079a446c247808d08f21c9c6038b2b0f6a1a6c6998471036620c41b7810686eb123c04687270f9a21341f783ed00260dd479c886d1656141478b486d8dee22f2426c80d17690f361e6886d08da03a44268c431c4e0d3a426c3cd022e34dc29e91290f9a3ce4436846d01d20f3408b834f047622f437b808c879b21b4237884d002602341e6823b048222f429e81170f9a44a426c43cd90da1f34237884d002606dc0df811708da03a4247834b0dba0d443d9869d20f6162c7f2913501962d5c2c983cd1e712136436848f0e4e023c12182cf16b211bc36e8e27109a1e8c3d9866d0b152d6643687cd07da279412183d308da03a4310858706960d445ab8bd31e711b8e65a8115068a1a6c3714a05859e004a4e1c63b0c7e004a436c48f165622f404687cd16ae136637b8f38866f32d458f8115066d123e43684d9223611b4074848e90db286426c911b0c7e1f344368f39022e2e6c2c8858f226a14c429e859f221e34dc8a187bd0bde0f9482f8958891f1f343ba89e510da3ce450c84d92236045c3ae86d906960d3c1a8848e90db13645ab911a89b321b441890730f9a1dd44f2856f14321d740468815050a0ec4682837188f2014426c810b0b6e0dc40e7813e90db1f343ba89e50ade28643bc87770eba023479c86f11a11136688788bd08f21f3488486f510da270c3e391351b5617bc2ae43cda21e148c2f78c60866f1b84121899083671f3479c81b30eee024c4f287bd12ae2dec69a8337180e169436d88bd048211ac50280e907990cde3e68f3903661ef44b1883312ae10745bd82e101261ed434e869b066e22f41e68a04866f1a6c34e87b50f661ddc3e6823b0dc2141419b80fb204e1ac483d9134866f08ec7ae834f20e60f4c78c41b38eee1f3446b836306ae4454603910920e61a6c8488f5c811b1c9c3e68aa5011a235c08f911b0366024c3bb90fd184a119428a8cb5139e1e9419b8f39101a2ddc3e689e50f6a235c45e8d35079a28143de43cd85de0aac1509019072a0f4c0b18d7722690cde0d98aa508ca02341e641b3954a02340d98461066e0f365ac89cd00990cde3e684610d362d3c08f911b011a235c79c8337221214742da83cd091634342108d03221e26342f585ef208244d21e6c7cd011a235c5bc87bc866f1f3423089cf0eea279479c811f22361de43ae869b169e023446b811b0dae1ef4026913512ae2dec3f586210f8a340c8348b7883672a940d98337143213640094337811a0f3402691090f9a0cdc8398c8d16b23ce45bc8c70991b32cc5bec3e5145d1b5e3de8b7d132d0cde65987cd011a235c4188f39066e1ef44ab8b7b0dae28bc5bcc195023e446c3e6808d11ae22f450289e50eea3dfa502c959175e3fcc26587cf12c620cc4ab8b7b0f9a44dc61f83d90c5617741fc82e322551b5e1e983ef067a32344f243378f9a20c479c8cb301d20cdc08f911b011a235c1a483d3037e0fbc0db89e51cea44d429f8ca8879b32cc074808d079a038487143cd866e0f3465980e90f9a023446b86d706920d3c1b882431e72004c28e85b5039e124c0988b8b20621f345d78f930bd619c431c81b9226a03247908167221d22de50c8a110dc10f3607483cd1e7e0d221e6ccb301d20f341a78243145e004a1e6c33d07ca0de20d9c0e9154a0cdc08f911b0f9a023446b88bd0e4e))) (q (ReplayFast.packedGroup 6 0xc7c1d2829b0a92386441f89e71a29049e5d783a70faa17ac40685451c4618f42c98b9f0ce606bc0938e769c4705945d48e23175e0e9c3ea86b90996095c45c8bf305e60d5c63d8b6b074a0a6c70c883f0a5227ac68a4e2395aa14a45644de9956a17bc5674c7f98fe2b52583c9ff13822c1a6e1c80d0b4131fe5648c7f15cd344645c8db90e0e344268ac5c30a5e07647c64d119b260e2263fc52912952ea61b58ba897df0a6c7b38c7e9443288400f8baf074e0dac56c8f21157d2ea600f83389443007c6f4497994422ca2485c07b02990ff61d382f3063e2d4c18889791b86415a00fc8b9175e0bcc58583d918be1c9c8468c2104d60ff4352808d003e225c1428ab7026a19f45d48ab2803f2fcc5d783a705e6151462d8f21003e04d444bc6991479007e5f98baf074e1f3400f895b1ea90ff65d78c5f11720f6461081711616132c39382f31c5a095c5f983a70f9a0ff45b58b53063e210c0fc893b0e6e1bf40468dd5112e15142a481351b063ac244bcbaf16160bcc45c83d91c5a317c2658257184205c45f983fd16d6210c49d8737211a1c1c030890b0b632ebc62f88b907b230840b88b0b09960bcc46785c30bf50ff672383111dfa25da12bc257146e0ff41b58a3e87fb225c50f8257146e027404d8bf3175e0e9c17983d918be0ff42f588c316f62fbc065831f06aa16c45054bef9a22288c6bb913d144d095e5f983a705e6095c0658357063d2ea62e188ce84af2ebc7118357175e095c5138bf300ae014c03b807900aa01d45d490bf112e287c1798b5317de233c2948d1514452fbe35586b884af015c029807700f2015403a8ba9217e225c50f8baf074e1ae43ea82570bd62fbc299807900ee01d402b805300aa390c6f8c6e514812ea65d783a71be21f542f586b90e4e225c50f8a270a662ea41ae8a0b0b5638148378f871cfd2ea644b8a1f1be2289c7368a1b175e1ae4393807900ee01d402b805300aa2ea434886eb148137c66f885291446225c50f8bf3175e0e9c179835718be0c7c2f58f8e9a2b345473b4e238e4e1ae26f8cbaf0d720bcc467867b0e4e0d5c5d4cbf316a607e43604897975e317c5f98897146e2ea406b8efd14152ea61d382f3063e0d446f88ba9141537c61d382f318b5225e2f78a27074e0bcc5968a0b112e14844df8a22912f225c17983a70bde2ebc35c872717e62dfc4678df101a20c8c0fc86ab145637243634df185e6233c5d786b900ee01d402988b91be221bc44a814d145a3e326f8c2f3119e01545f9888118f631fe3558e90912f2ebc2f783190d7201dc03a805311722fcc1d382f306b60f6418f908d184203442a4814d119e21c444b8a2c87470d641d382f316a607e472a8eaf12f231fc1d189e713e61bdc37689e31c4627da6f4c1650673391c19c4dd786da00b23edc21f07321f6a6d5c3690175359e2f58c6e9ab71bb45394d39867229cc1ad8af49a670d8c52d4cbd8a7e32f46e885e69a131a540704cf185f2214a66cc10f069e34dc1218cd9002533be81d902f069133662cf853d16f1335e0718568996b03a43dc486790ce320a654c519087e1252617cd67156120de3498df50e86336c35f8989087e10d40498837185d323629f87b8989b21f438f4b99842e01ca198c0ef06610ce65aa8ce9155e29cc19c86ef15d50ce6674859d102a20c45cc86910f8623ac12083391e061ee2621c75d139d1436183850c985f1c7c3918503096930462f78bf78c4615725e1c38f07ca2e961f18012972b024c047865296cb03fc07e8b0691a7234c21845ad8b5a3e5a40bc8171ec523f647e8e4e8b5b16b46b1844102ce079c618423f8f6614f436d86dd08de08fa4a8c95119892d6620e86b096a334d45b28c7c965f1a6c34e8088954b0f740e28f7c90d311346aa483590d21ac22efc0fb07a624121ebc0ff07ad0efe1838835077d11fe23f856c877f14cc61c8e3f077e058c4a785e71bae004c7ee85de947b1db438f49e58d4a28043728b6f15d527361db8e691d8926961a982e307b61d945a846a9a14e211c7878ea0866b38cc6314331866208845e18569065e10ec182433186621aa419a400781ba001c626450d8a1a1f1a43ec8ef19ae1e92354c7b50d520c12426c6972021202e6f485a3021a2fdc2c44225890e089238dcb9d1fcd19862fa883e86d70dac5d245b78efa121a2d4c2dd1fdd16863fc8d17090d123e7e78c3086d70dac1f683ef0026121c4058b2e86d711c41b543eb999644121bac5ef1be10dae3238ecf0b6e16a4405816500160dac5778ad3157229543e18351163a2f1c541436b86d60dd440585a90b6e0fac323816515a2123c5e38a80891f002c1798ae9156e2464529436b8016191c1f587e70b3a16a46f785b30b6e0594342848f0b420d441b5866105e643241cd88ab063e2024377871b1559202652780d715651c6e54f8919149119863778a768b43202c3e1448f80160fac2db85a9101605943e1836b06de29745388f2b14ce298c48c8a4287d716742d485b7101605945608ab1149a0fac3e1835108e2191c58e8bc714f511c6405871b1f490fae2ce800b15950dd64058bb484bb1a6c08a4225947a1ff2046c7cd044a2a9412b8f39011a2734884408d8f9a095c79c808d221e20543e682571e7208946c78aa4811b046c1128aa50f9a095c79c808d0e4e09741ba85a1102a) (q (ReplayFast.packedGroup 6 0x59c513821903ce284c7cb835b0eba1b5a296ca1f08ce288c2908691024a34ec230844d03f2027404c852d1426088410c807301ca0d843de895f12ae223c5bd841d04a215dc11580fb08ce288c23086911f2e02943ae8a19147e05444cb80c90a7e289a296c467144614842268691024a07e404e809906b6365c4af8957111e2dec20e82510aee08ac07d8f97014a1d746408a3e824b14b451b86f3145614b451b812514260d6c2d88a3b1baa1c9c7e145b18a5a28dc2a4c05500f2015c03b805300ea367c152452d8a5a002c51d452d824a284c149805500f2015c03b805300ea26f419183a587620d4c1d1cf2d1fe90c8e03c807700ea015c02987271baa4482092c125056320c451b412580aa015c03a807700f2014c09282a58de642fa092c2a50196026404d86911c2a0d443de896117d2269c09280eb14150a961b087bd12c620cc76c8ff485270a941588a3b0d320c8c51b8361052628ac39d85251baa108410c86f7143602d421a8c0d1446287c4c685ef144e14fc721429385260c8e41882b185620c8c0818a2a8647284c1528a3b03ca08ac19183b1111e23241a98ff48647081404e809906a60942158c699048e25541918229056228f21c4c73b112d0c8e12389550a4a1af444b42a5854a28ac34c8743064614b41c48bf9182d0e266fa83890a5a1d0c35f8cdb106e133c7ed8c190fc50e2667e8d568647091c1528a2b0d321d0c6fa895514790a9600582938de628da148c2a517f1095e4f7899713d5068631586271581049e349864a816b1a6477540ad815a17d42f98842815b1f543e883b50e66210a03dc0731c162f8a003cc130ea2407a002cba9024e01ec57a800517e60e9c1798d39063e001c53981fb1b8e3bb4503802704ae2ebc35c87d5099605e44138dfd12122dac05a85fb0d16221a002c127175201ec57a8311048e02b480e8004826f10842b640ad824e01ec5d48af517e62ebc1d383110faa40741d2407b80f606845d783a70faa2fcc1888d7b015a04da03dc1a1175e0e9c3ea8bf3048e01ec1ab83a480f72ebc35c83a70faa132c003802704ae0bcc5f788cf07b22ebc1d387d5000e22e48468c2103b2170c03d41a1975e2ea435c83a70faa132c003829b004e095c45c82f313fe0f648468c2103b205c4421882718ee24ec48481a1119e37142d841a185361aac3838736816b001c0138baf0d720e9c3ea84cb0536095c63b82f316d6233c6e28e1880f7001c5d786b905360e9c3ea84cb04ae009c4218899107e2204413887111720bcc1058c9704ea02d40a6807b0342344209bc3a5000b0bcc12b8007004e2ebc1d387d50d72132c5f788cf0a3e0a6c421889911722fcc18f85491c3204dc2e1800513ce0e8c13a40ad800e2ebc35c829b074e1f54265802704ae22e45f982f31dda0f641ad8c21063e0e946fe82930a9202b209bc007175e1ae414d83a70faa132c013825718fe198206ec137027616d402840ad8b863862003cbf305e60e9c191802519fe095c45c8baf0d721f542658179000e1a9405680dd104e37f4438885905220d74467870707060e240d080a912160532148c12717522bd44ff8257175e0e9c3ea86b909962fcc1798323004a001c352817901ba37f463b80ad0e4e33fc1a888b907b20d4c8468c211b0629bc13880a915ce285440c84850f921a44201829085272ebc35c88b905e6233c1ec8707211903765f98c7b05e622e45d78e2d024e2ea41ec8af4815b001c5f982f3074e0c8c5d787d502f21ae467f8ba904ae22e41be851f0a9202b4340828b0e620a4c71683890342170c0a6886f10ae03741ae8aed15762b54349861a8d0302b42a481790996009441388591045001e5f982f3074e0c8c5d787d502f2009467f80070a9202b4340882386aa0372340cbaf074e1f5435c84cb024e095c45c82f310aa216443588271d7e0a4c7168ae307120f842e1814c800f2fcc17983a706462ebc3ea81790d72132c0128cff1752095c467800706ba03344ff8adf0d0242e2003c2f3119e2ebc35c808d0dfa2fcc1d383230faa05e4265802519fe049c5d4825711720c440038adf13e62b8c6fe835b052638b46918b6f07122b6c05486890d0e208c412887110b22264516890b9e420372003cbaf074e1f540bc86b90996009412b88b905e63afc75e8827108621c442c8899000e09d42f78baf02820e9c3ea86b911720bcc2a480d1119e05340d0890a945b0f7c1f08a2d2239242e8468c21121628b263fcbaf074e1f542fa86b90996095c45c82f31a2a31fa688ce93211931fe5f788ce96d7095c5d783a70d721f542fa8c7f224d2d4e79089e687472ebc35c85450e620e9c64b87d50bd6132c12b8bf305e62dac5a9831f074a386406591271b72159c44085ab18fe00144e983a3041531fe265825711720e9c1798d111a2a233a093c80d02ca2ea4179812707d62bb463f83551b86295c3ba8de698ff2ebc1d387d502ca2ea40938b170d720fac0468aed0bd61c9c5f982f316a60c7c0fc80cb1baa39dc63f4de79ede31fa1f5c80d0785049e0938baf074e1f5435c84cb101a095c45c8bf305e60d5c63d88cf16d60c7c1d289cd1bce077433d883f1bfa252c345870707060e241e980a9103e27dc3ba83ea9a231a343988d10824f2ebc1d387d50d72132c0b28ba904ae22e45f982f3024e2c5c1ab8c7b16d6) (ReplayFast.packedGroup 6 0x27fc3de803913ee019c4ff835713b608ec7ae90951e4a40ba092c06713fe16c45ba866100ce27fc37989f30dee278c4f3803913ee1074648846719660492330c06713fe1bdc4f1824713ce00e44fb89d3009a329c4ab851d083a3244233859b0925197650c8f528c9700d401b8e888b63019c1b089fe86cb119c57e8e6a80cf0a140338efd13a5019e033883106aa276a033cb5713d6279c0338521006a00dc06b812110c2107473940679062276a01cc36513d600e40338ba313c61bbc68289d6807316c44e989ff06ca27ac01c8a0700ce3dba2d8c36513d627fc01c8a071d7627fc0338039140e0d8c08d816513de0d944f583ef07ce0fb44ef864f00262cc450183a10a2e396c2c987bd1762279a2d1c63b1ead00e6325836513d600e408785a317261bb44eb8b01039e16c400945b386da2e722d8c6ed212a275a01cc5b113a616cc4ed835d007200d401b803b0dca31c44f9895f12c224a45f48be5024227ec06b86930e76279c606864b8dd6278a2d9cca712c22fa41b18035006e1b94090865d13e5152636186c70f6a1a5c34a8c1301ca0cca27dc74f1ac9019e40a89ff0dca27cc27d806713b60bfc1b289eb102a27fc37586ed13c6275c2cd821f06ce1c6c2a58fd9176e307411b8d270b1513ee40a806713b60d944f58549102a27fc37289f309f625845f4806713b616b42d8c6ed13ad16b617f8035006e087c7f487f1019604844e9454993fe0d441b1836113a61c6c4eb406780ce20345034067902a27fc01c803b06ae204c03389fb12462f92033c81513fe0d5c37289f30d260d944f58a03076213ec4ac8baf000a277c0338c3913de14c45a944fb902a384a1bbc43b01d10d961bb83650a910dde2d689ef0a5239cc4ff86e513e616b44f78365140e1bb44eb880d09f61cec4fd86850e9e14a4478889b1296258417883770b66276a1bbc9ff043e32841bb44fb89f6280c37289f30dda275c37589e30b5a27bc2d889e7181a383433d821f13b616cc2948e728b6713ec5018365140e00e401d88f111ea001449489df0da21d7467145b18ade32442f788f116fe2ebc64984210d8e087c62f89da89f71b944f986ed13ae1bac4f18365140e15bc01c803b100a1d343ee8dbf0cf616c44f38c9111ea24a4368875d0ff236c43fd87a31d3e13ec50245b19c1a087460c43658b5a27bc2948039006e00ec311857b11ea226c494896117ca27ec1b289ff0dda1b944eb89f30d261cec2d84365807616b44f78529006e188c2bd881d12fa15bc12b803b007216b44f78529006e188c2bd88f512522f944fd856f0d921d7440a861b13e61b9c37489e313ae16cc28e895b0f960d943d4461b902a1a4c39d85250f42145c4c4871c8b63016461189da8b5b16b44ff8165140e15bc01c803700761bac4f1861b13ce14846488cbb0dda1b9447a89d713e624a45f289fb0e761a4c02c85b08c3716b44ff8e6d0dca27ca2d8c35713b516b63648285026915261b583388a5b0bfc0f544a98d2e1a5466b449198760b3c5da43cd85fe08ec7b183671eba30b47cd832e874b0a0c13d815d02a612a403943a381222f0a158c00b15a909464a28aca844b1b0c2068b4c813b17dc6bf405380a628dc04e8e47141d049629e84671015026e3d9853d03ce1b0200ac7b30029026640683cd1a3a1dec1124079975a382203bc005171501d60ab807280a7014c50982b10f7a258c4198ff50736285c0928d7d1475015e1a38dd7069d014e04e8a0f06ce0944029405588c630742c482130a79014e505809d141e0ac404c809b00a628ac7f480cb17fd014e50582b10132026c02980fb17fa048a029c09d141e01e403b807500ae014c02a8f5d1be10c8e1b3906283d70d6c0f542b185620d8c50542a7854e03a2158c35104a20d5c5094251813a283c19187b3056209442da804b17b6038420884170921094604e8a0f04a2437c515435b8fe2084c0b34323813a283c17f81eb05620c8c1288a2b0eb2342486f4323813a2f4c50742b1813a283c03c807700ea015c02980551fd242fc5e982508527113460f42518de2286a0f5c0ef0fe2086c7a740a58b26162a04ec0a5146e01d403b805500f2014c02b809d0dda2902092c3b11fe9029603a807700aa01e40298057013a290467486ef1435027603c807700ea015c0298055052626f404e82f1014a09445098125146e002c51d83b1074a3fd419188c703f235aa092c2511426029409281eb0a92375451d872707620e8a0f5c2511426029404e82f103f207ac51d83b117763fd20f5c251048e02740f581250f6a36d435e881301090a96219856284a30bfc04e40a5813a0d4c50982b106b60bfc509409d813a029451b812580aa015c03a807700f2014c15240a58526015402b807500ee01e4029809d137a002c51d9121001628ec41883a51425027604e8a370d22002c4188a3b1426029477e828516ae282c50f8a230762309c4638ff4814b20c41a98a12813b027437b8a1a813b02940928ce90d221b7c36d875d14321de40f38775147e14b4511822b146e07e404e8623191a289a04ec09d01321fac4be888d06c20942296c117132102960528ce9146d0c666c785ad0f1e3892052c52d1c4a304c348844108ce288c230844d024a091c2d88a3f0632029429481e71b6a03940b3856b06c2061465d80fb019116c62d38d630a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c65d412999d22b545598ac11a7a03ec28e85b506c21ef47478cbb12b218842268b7f0916124c2108129179a153200dc77509223da200cc301065e0cb42468eff074602ec0c0801900360382032ce4714ce019456786f519d22a8a0f9c6970d2207ca0d0ca131969019640a87bb05620dac19c8d0514ce26c43e18d87178e0d445278a7d076233a41428b5715462acc69e8ac1008e2d444288647034225bc4738865115e2f040328dff1d5e3214211888e83430dac19c8ac11a7a2acc53e8a6713622c2c62f81db099613e44d289451096068435544f98d4a26c4569817708fa0a2c27c8222909726944a2882510961aaa158c2b115ad28f682a86b8820b073c082813894771a446d186c0946f30046628b5d0eee37e2516c7530fc913de137826d09ed28ae03088d4815f0c240574a2781d204547804a2387c638d20ecc1d9041907ce34a909103e5201e39d8806917b0bfc45e4a1f86e63e6250dc0890acd285e34c8a16866303bc1988d9102cd285e3c0872486b71edc1ad4a1382ce14c4507c2410029279e50781668887110c4f34a0f846a3ca21a0c0e906820322505c06d223e0aa44d34a07a1c204e2502c44d1869010e1f6804294072d7c50c89ff9996004a4fdc0e9069527de8608a8893e716bc2b649ef82c632f24f5c6950d2e03824edc30713b6004a27dc21f06ce13ec77a49e78e9e1b1a4f1cb0f211d05ee0bd87ca93bf023c18389db87ca245a4ebc82d13a702343e8499587ca3b2a4c4c28321a52516398872f04b924ee870858a925b00c40ed825c92471c2c12e490b924a24a45d7897f03b6429c056c6ab04b9014e02980ac9213014c583417780a637f201ac03500a605da47ec03500a62d9247ac03500a63b82354c03500a61aa2464c053006a33d227bc053006a13da279c053006a13ca44dc053006a2eaa44bc03500a63eb21cec0530739223e02980351c0d114601a805308a10ebe0298035075d131e01a8053098d0dd601a805306e9223601a80531b09221e029803517f510260298035081121be01a80531dd11d2e02980350e9521ae01a80531cb1128602984a090c300d40298dda82d700d4029816a90bf014c893485980a6217a42ac0351b15214601a80531329211e01a8fa08bfb014c2fe4843806a014c856484180a600d4428483f806a014c77c483d80a600d4645483780a600d462b4829806a014c6c9482780a600d45fa4825806a014c7874823806a014c658481f80a600d475a45d5806a014c2ea481b806a014c5a0452f806a14ba40cc0351ca1202e01a805316b520160298b269003014c75947fb806a37123fbc053006a2f5a3f8c03500a638aa3f1c053006a366a3e5c0531c311f2601a881a8e8700d440f470b806a206235ec03500a62c1235cc03500a61c2a355c053006a211a340c03500a620a2330c03500a62102040c03500a60202325c053104d16c6029884280c3014c03045ad80a620fa23fc053107909760298c7684af00d40298c548327014c01a86230bde265c36685711c9e23f447884271b09054622b8570824b29745d4876e810717fc04141239e0a36f453441218efa24b208cc5b520d502be1a58119068d02967058e7680cf1fdc5b440399d8601ca01bc0e702a2064a01ac12500ce27fc01a87b7006e0d841ab836313ae276c1ad89d2806f00d403389ff0a3e0494052802e806b00d4503803913ee049403389ff0242274c01b835106c20d5c4eb89db04760bfc6018b891f063d2c1098013015e424201bc03713d600d4503816513de14a403380a513fd048601a8a0702ca27bc01b89eb0a52019c4ff8363014b3a347394037806a281c01c89f7024a18f45cf90db1e92045c4008012806b049403389ff006a275c01b89eb005e095c0928593007227dc03389ff1ac6029201bc06713fe00d44eb80a5024a00e44fb80370d22048c4f185a7088239b436189ef2282048212bc6f713c5048e03386f713fd0486092803913ee358c7cb81e702cd029637989f2806b00e44fb803519a61d7405289d3225a04941b6906313b6019c4ff83570d221ef40908956814b00d403389ff06c60294092806713fe255c4308c710b5a276a052c035014a15bc01c89f719a61d74348812502432dec2ec82571fe2277a052c06713fe00e44fb86910476169409289eb005e1f24668833f1652029201ac06713fe27cc01a86f113c500ee5858b6f036500d601c89f704760c2c12e85b108ca1184091803513a60db467790910d3a30b201ac9eb00ce27fc0928035006e00ec1b187bd0b4e255c4b0841d17d2355409089ef019639fa091c25d13d600e44fb830b00ce27fc0928035006e00ec7ae90011d5a276c1e9835106da274c6388e7512ae25844f785a7083a2fa42ff85790242048c31080cb038611fc33845b1807227dc11d806713fe1b7c65986e10d361d742d88f5d20022ce44ed83d306da1fb46b989d28b6300e44fb803f1431097601c89f7047604945ae846704ba2d8a092c06713fe00e44fb8035006e279c09289d70b62274c1b187bd12ae258420e8be91922048432580cb13b608ec7f48f5d13e6045c33089e314323e5212eccb304b916c62d8812513ae279c01c89f712ae10748968c908cc3019c37889fe8b6304944eb806713fe00e44fb85b113c61ef41a886f113e61a441ab90df13b516c609289d700ce) (ReplayFast.packedGroup 6 0x1a4418c87b88ab328647cb452791de0a1a18cc559175a11042938a2b0f6e290418c8a6d1c1615b2536c5af06f515665d684410a4e30c45158f651f2e1a4460685590882304c3c880ed1ab9290634890b30882149c618823b04823d9451fc167199d0d161a28c2c945711040b38219186128963b687a4943706f462c455d82ce158c2b3843d01ce01ca297c167143513b662f8c0b07622f1400783250f5e0bd42e785cd0aba05b4276852e89530bfc59044318b5e12a2122cb871e3d00261b382448003002400084308f831f042f985ef135211fa3e0c9b1156617dc23f440187f2066c20042bd8f821aac15b89631066255c5bd8959175e15bc26587310bde26c42fc864b10f6049458b890d0f9e17ac44b8b3f0c6220342438e8f03320fec15e84008333070c0cc811b14191f063e085ef0bf226c44a247c193521f045594a218d220e243b6887c943b27ac7cf49ef8882169c28e8989092a087402649898882169c28e8e0b00f235724bbc267212a004a4aec0eb13d6269a4adc4990bda1732490c5b30a7921665358d4514d914be62f8969117e1fbc1ee86190762020c35c8bd50a5e173c4908f1305ee052a403c1c507ba232a3e1c3b112de25f462f87d30c9a1f062fa89448edf0a140928ab71c8e04945318ce90dde2a7a326d0a71d561aaa2cecce9153d13f64ae8c9487fb1a7434d80e1223109663d98fa8824b20c4092415180e244ba09fc0130c76396a09ac1cf021604fa092cce90f9a049477e813500ca148c2f7815104b2294406b84fd226509660a8813500ca148c40a8d051dfa33a41fe896f11ce22bc12c82050dea321452443fd9de201920a8c8151a0a0494674864c826b20546828efd024a33a42a281350f8e2d543e186470b3a0d440a89031011a20bc4b788af07fa193653f8a5d0dea29da1fec54505e60ff480241518d321db40f28dcb0c9a28946568b48824b2d5c77e8e47024a01942f7852319d20dac19c89770ede29dc52e8a7b148a011c3118b5110c632fc0a880cf0ae2238c4b48c930fa210843938d9d0dde2a022b8c62316f622fc5e780830b9e2f540a541518c46148c0a885710a9e2a042268a1c8edf0194674836b067217bc2918ef112de25a4473881d16f6429c63485ef0a462934524819f08a61ac470183db10b10496674854506d60ce409a87c7100e1a443238e4720623bf45ab88eb048236cc591840d186a1d7409287c114421dba3e0c99d14ee2a0c53d8a4507b2176481a8cd50a422d444be89830bee1cc440e883308a621823c5c2f310a20d540148ed5135910c651584308c9f1e2c32746e38f8211bc29e86e30b21253602187fc900f04d434887c7100d2486054816d029505360a68bd50d79237606b8034911b23c472748078e76201c7ed8d9c84b30964530482b893a126413689228c37002c020cce900810dbe478881d16fe25f4649854f084e2232096c15d0721020e85386190d79010677e804101062ab40278831219604b4849422784662622096d0890612089a020c083155a2b8484b804115360c1c041836f1062186c490894d1d5a3ecc09682268c37020c8498aac808320c41428abd16ae010430d8a71010641d4032852322622a1c86488e312b6403230dcaad010620aa020caad050a020c5709097026a2dbc02043bf877e0722286c82504b90efe330887a84a306fc5084083850a33a45ab8acb01061a441b58af710623bf412883d31ffa2dc428688eb00ca09046d98b230842103450e900c84a3020c77e8831102a33a45ab836b0d222bdc68288eb048236cc5918421081a403461a88e30eba2e5a041c28506d62bdc0418ffd19d22d5c5748acb155a2af409a88dd00c9020e5ab836b01062bdc128861a810704d488880830a6610ec1df8b3313dd186e51f897d15d20dac57b8d4515de0a1409a87eb0eba186a51fcb57159633a4556881d050a439250ecc3511c61d745bd8996925b3fa478048c983ce0912181c695081e1afa0d5c303035521963a78d5e8f77224c35e41b5830606d2068c0d101b2248a3b5c94f00251a0e870813c8ca317ac06581368953110460687b3095114461b69091069513e61ec8f3487ff119428a849284cf012c1b683ff00e62874219826504664244328426584ca0aa413343ff887a144424a424f86da35b2033c0670033019456a83610f7a258c4198ad907ba26c44ab8b7b1a6a2c4c1fd83a115220e641ff87ef0c422f844138a7d158225845f48545048e00641278a4e80330c042cf810f0a6e0da4472858f1ee60cb434182190031093e127908a871b1534349876a80cf019456a83610f7a2b644ab8b7b1582019c310884110720f6c56887ed0eba0e34263c6f71545019e0328ad506c21ef44ac8baf15b2255c5bd89b1187e1fbc3f5861915220f4c3ae86ab09f229f403384bd007a2c3c56984c71a862b3c29e8c8880cf0f4c56c806515aa1ef44ac8baf136220fc49683b3159e25ac3988ad30d26019a27cc7bd12b22ebc0ed8c6f11922c2a158c3b3012e25aa0c0c7bd12ae2dec69a8959175e076c2908bcf17c231bc4438b0b07b62322094c81315ae04a45598ce915aa14742da836d0096243c84a8b0117a612540e881cf14fa108400983570a0e118c232826915822b44039898d19521b946f4412999d22b5407d810f158234f40948a6706da243c5e9844d14fa)) (q (ReplayFast.packedGroup 6 0x1e44d887bd12b2255c5d78b7b054a0d0456c80311bca34d444b806715a50d060328ad5053209343de8959175e1a94060880d0132439c54882c5811a20ba152c06515aa2b041528ad1023e0b12152c0650dca2b5214cc5b715ad06d628e859b1cb505361fd87d307f21f542eb87c1103101e60608ab3053201e456c81b514fa0534548880d0d4506d6559829900ca2b543de8ab3053201e456c880d018206d43518a90836b25645d78ab3053201e456c850f15ae203406089b107422ef464381b48533019456a8357053101e655982a5159e019456a834114ce0c8c53e814d152235f456b8079154626c41c68a4f06da07645f0882707a635e4266438d95660a94567834114ce0c8c53e806515aa05345488d7d15ae0ec403c8aa313621ef4637896b12b2258c2658baf17e620cc1c687cb1cce2b4c5b784cc871b0ec402d81c7135e35640b782f5113e21fc105434180ca2b5403c84c6866316ac1b48330854b01e455180650de22b520dac95912c606d45d788330bae1f4a0dac9590bba2ebc82c87ca82db059c152855c80f32acc2d3851d02da2b3c2208495071a299c03c804b1c1627bc0d9c7511c1905b60328ad502da1b94568416d956603040328ad506122b3c31b8ad7049a05b45b78ad3226a20b464b8b0b07320f3453e416d95660e34533401b8a3a203400d40c180ca2b5412687bd0c420fd40da858115b212940d9816d15a2198c567851d00ca2e5456083ed12b2255c5d78b7b006230fc69a861915220c1c38d8ab30b4e343429685050182004c69b834f069240040dc88a102ce0d02450c0e301120dea38dc24d00ca2b5456089b11a16076c5154663849a019456a8ac106122acc50288ac82db019456a86ed02d918be0b382a50a5d161e0328ad503b21c6a0b6c16d14fa06cc533824d00ca2b542c08ad90c421ef44ab8b7b187e2a4427d871a82db299c0d984a5049a019456a858115b206d456086211362060455985a70dca2b3c0ec816d12ae2b4c5bd8d448367019456a8aa3036613320ebc1d7147906ce252806515aa093455187bd12b22ebc2c38a7d16160fd43178a6716de334c0d9458780ca2b5455183ed0b0e3d8c37b8a668c5f019437b8ad48b0f2a8c0328ad5099b1bac56844a580ca2b5456b84a506ae1332252cad70b022b643108a4112ae2dec61f84a48b03203424383f51a2d137e140869316310a6614c8a7c866f1e8c33187a4836b09340328ad50c7a2b6431081b51a422a420dac9c307da0c1c0da806515aa3e2c1a78a670486083a0dac63b13860fb41fa806515aa161c2c081b509be0cdc13e8acf15a204543758aa30a3a10d424541b5860e2f0c0da83968b6f143c53e814d094b35f454843ed894a0fb425282d9012606fc310806515aa2b6432985b71522053461f8a7d12fa23945f08ca7149d16de1f184a5837e0f4c1fa8621090e28a456c8505094a14b656784df80ca2b5437986e514ce2cac56844a597a207621fac4a507e913362878a7c894b019456a875d0c420934097443780e201bc2d58e0b0ce2133463c8a3102cd0fd62db8ad8874b14743d04075850209ec1d28013094a28e403a438d80ca2b5437b86ed0de62a8c5688309159d0b1e399847e8573059c21b852e8533019456a836106c6299c2968a4e849b09341a8806515aa0ae414c8acf043e0d8c5278a1d21bd0a660328ad50532093415c835100ca2b545e982c58de22a8a15cc06515aa0d84533429986c6293a126c06515aa0d5c53e420d8b5e25da0eec2c7147907660328ad503b236a453341d980ca2b543de806515aa0d5c1b18a7d149e087c4ae8fe883473924841416d8d26137a0a6c39b06fa019456a835703b22b6478381970bb230fc5ee80a907f60fe458982bf0cc2244410681dd0c5d02a61cd82f3118e231445788b9063e0e0c71782c5034602a40b6814c832f0e6c179835712fa25ec4c188af117220cc63d831f070638bc1fd8f1d07f209340b982b9032e2282107c6ed15a108360328c2315a907661be806515aa0d5c10686210f7a256400281d915ad07765488959000a2b5c0ee862103b2019456a835715220bcc1cd895917e60c7c4b1883312ae2dec45c8ad91e0e18b41fc83fb1c5e05cc40c80a91c3908360328ad506ae1ef40eeca9112b2255c0028b7b15ae30fc00b8ad883b32cd4598804280cf019456a86f30dca299c5b78ad08033019456a8a4f194e25645d78b7f03f200641d88b0b1d16260200cc6a5071a15bc0328ad5149e329c4ac8baf03b6255c5bd893106c615140fc89b114fa29b41cc8299074209742d88a9111060c04107820d03b20ccc0ea81dd017614f460283f515b2019c00c8ad3104a1fac275871694db1a940fc806515aa26c44b58727053637542d88ad111061bb41074a4180ca1ef456a471b8dca2b3a1c6c06515aa0e344b78be1194e1ef4527835106c20d5c533871b14f90e360328ad50bee29040328ad50bee2ef454884bd071a0d441b18a4f1ae229b4567438d80ca2b542fb8bbd15221ef44ac8b7f14da1f4401e8acf09920e3456947d98bee0d5c4c687bd09921f62536c06515aa1ccc21685f70fa225bc4738be10dca329c3798ad1149e299c7d1823b00ca2b544728a4198de29f2515c7bd12ae2f3c7d880ac86330c3486a43098d220c2418c830b0f710c26348844114560bfc1848db49457) (q (ReplayFast.packedGroup 6 0x23863bb90fc91a716cc7f348a58b5e2bfa450c6971bd9227e2cd8f3a90ff1ddc612474786ce437a29ac5351c09049e3a3812690f3279414c41f78d2e07da2c1c69d0b05212e86c84f6906b407414c481f93f2161a392cedf0b0117a6500829889ab103426a41b183623d7a1fac5b30a7a2bea09ac04b0b6a04d41fa45e59432041a1fac23b00960fd2128ced704a2207a2f0c5e1003112262f2801887eb0c2c75690a322710d362f4801885ab08cc1a64293821e16cc29e8f5715f6270c11b8489103e0b5416e87b501d21054392417f90620d8c52290d91af60d44541817f00320a4c08785b30a7a3d5c310863d1386407488582370912319c3f5881f07a629d4818897b05e240d445c83f51b050a4e0bf90d906c629146bd8293106a442a149ca7b21b235ec00c8363148a0a4c54488358dd629dc0b2d095101a0592149c99712fa1bac40e8a77009616d41498d5482ff0d8c52290d91af60d444df817f08331bac53b417f8096243c28e85b51da2125431a84ff0a0e09a47f685e50ce205fc039843f0dca29fa083c23b16563e5c60384190f6a041a418ca8706ae160240fc10f06da0d2a404c7b50d3a090c34d8808902b1a5434b8114901304541a740dfa1c2037a401c2cf069d002e0058e108f8f002c45047c1801624223ddc00b1c811dbe0058cf88ea3002c50647498016259238dc00b10050fa600583e88d77002c6b746a380163ce2331c00b2155191e0058ddc8c37002c83245c3801641122ddc00b162116de0058a1486f7002c1bd45a1801629ba2cec00b1381161e0058aec8b03002c579457580162aaa2aec00b159114be00585ba8a5b002c55d450580162a1227ec00b14ad13de0058ae6899b002c56f44c7846e098a252c7bd0dca0d5c53f449982ce022429790cd0ad111c60058af315362b844708a7088df13f436d444f8a5232921fec04b0b6a3b421fbc14504b90fd62e1838487e7002c5798aed16862b7a096c289025901d638f80750e39037e06f80c8841b0a041f1900e8317339c021416580960db40b2851d0b6a121c09a86770cde12540c584db041a187a146c7750b41052600589c115322bb40a4814505190f9e11d830b0d2242ca1e1c35722050dae53a8a9b18de0af219cc8f118c90a160b2801883f71c4427b870e82e31ed41fe41258d2237da08ec7330e6a25f44bd87cb103a22e40b8906718c9007e0a383868017391c30d8125050a002c77e8a4a8017186c09282850016191c531883114f20dac19c801f118a33a454f83d907420d4c1fc82e307f625ec47882f313522a945ab8ab117ba226c43586b903f6033408e844f0e850a8e11e89c283d307a415143598f7609ca18cd0c717c9066e0ff828c81ff06441e840fd8d420c62020c531060e275471e811480170a1400580fd0ede010207ec00b00821f1c07e8b57078604947238a630d3220c43b68fab044611f455a86f50b3903f607e83e708e103f65ab800b0082049407e883114f103f63e380191c8e002c0208d3d0672049461783f315622ae43e38019001601042fa8e47024a298c4d488151dee361c54f8a4b008e0d6407e8835120a1ac40cd88f1175e212c58540fd8f8e006402085f50be6391c0928a63135203f407f884b161625bc4b488af103a2dec5e78e5d103e020a1f9c12515620ce455c8a631352205477b8d87153e292c1af883114f2269462f896f12d220745bd88bf179e39742ba84ed03f623f21f6c1fb0f910f0e2a18e3e87531d246bb438d818a0d3a1a0c025004e0c9215ec64715310a6619c8af4851b127424c8922849b1a841f9420f860e30e4590869d0d3628bc08a8f5b069d07661ec881907ee2f5423f828d1c51069612089670a7a2ecc070419d909a1aec82341998d2e1a444f5909106d224b20a6c8d30d7904a634a88a481830bdc3a140958e620ea44b5407988de0de2035c53d05063aa2033c3a112d501960d281a91bbd00660328ad500f215140608299049a019c567801915b2203404c83c315222b4c1d081d912b2258c4b58baf10661cc40ed8bbd0f82227c035816f07f60f4c3ff8775041d01ae14c806500f2019c567806b03b225645d781db0a8a006456c809915222b545de880d07862b4c12683a1158225ac39887c110f217ac4ab841d1a1603040cc80951bbe067415e406b8532006456c809915220e84406824d00ca2b540608f6f149e329c4ac8963175e20cc5de85eb02520f4c02183fb0a2e01aa094c01915b2203406087fc803304a40338acf049a019456a801915a2047c55187bd0dee25645338baf19a22be47b9814c825304a45698067159e0a6403c89b1158207644ac8957175e2dec6f28d35030341dc44b401980ce2b3c14c824d00ca01e456a89b10dd61bb45518a670682006456081d90302053427d8a7c8033019c567829900ca01e40608ad5054a293c6538959029a00645f984fb190a29f2152c9211ead04a60338acf054a2b44094834192de2f842c3412980ce2b3c1528ad10e761a4c37e8299049a019403c854501822b544d881db0682016453e83b10302317c5858ac10bd617dc0bb829b0dd62a8c28e859b0cde04a44048b8c8683019456a8067159e0a9456886ed14cd05364b1883312ae2dec14c807903b609342a28a911e0e0e840a642a58e761a4c3b68b6f186a288428d8dac80cf0a64126806515aa) (ReplayFast.packedGroup 6 0xf64145852d0a461f34352859d1cb614742ba800d0fe6189c3148681127a1ce426184c91d02153417d82f911d2114420587c0801b14b44be897b11ce21cc6c4854f05e21414065800d03dd021e050852d0bd6161c39385810d1e28540c2801302520adc09084f70532002c3b783070cc60fbc087881509fa193c1a385c9010e0b5c165817d0b1211340e386690f4505f633386650f41021e2ce817d089a16242cd8575010e14141b388658dde1682043c0870f851b160fb88a106f51726009853d04fa40fc4cf891103ee41b20e3c2b70a5a1674393817d05ae3ed20bed0350d0a148c39787310d8a2f940be8bcb0fd505f639886270c5202043558899128a3b241da81db01aa071c4b8897302fa24d42e487168d8b148c492890b0c4e2522327c2db059a2c2426dc6690f490fbe1a7823d05b60b3429e858b0cce19943d341858e4e02843478a150b0217ac2c3808f022e193c0c285e709b6253427b85810b0e0a64005876f060e198c1a7834904560fbc3ea896f124e2f94226809b0b210fbe1cc861b1a920d9c46486c4830b06542f5859d02d207340c289450382198c1f782bd0532209481a464f822e065405087270b0217ac2c3859d10ca05a40e68185128a07041e986630c9e0af414c83a1104a027a432c6910d1e285443285e68d1f17ac038806d1892179c7ab84fd0d1e045c5bc85910cce19942cd89a308da1eac62082a90d8d268e14287ff816e1e82347c285053201c42c0852d002604a4005876f060e198c13b838f07320abc58787d50a0a25bc06b835511ce22bc18f87af1346154a094c691140502862f587270bfe184c30a86111c161a8c0d987ff0b3231242c9858b0d1e2de440a8a0308e6306c094856904420282090c04302411ffe0d987ff0aba15d42c0894d0532188c3f5897d12f620745d7842918be13dc28282211ba92536406894c8fff1d74510800b0532010c3ff4a219b3a3f3c61a47ff901a1ffa347c6110c2a184c624868e943b143c2824a158c0218140394a0d8926141c76849f98a2e14243d049db9fb640f2384c5170c6a19d2382c1610c720e443db85e28ba70dd42ba415382a60e420aac1550911105620a8e4a8b9718842f141458a46172c2f88145061e22ec47f838b0e12174a187c5231bc221cc34687070e0a20a41874147917625f40a349898c061f720a3c3850706051c0a2870304de09743f986270d551f1e07487c7207123be01f834e89a30d342f184d11c711de6144801313ea23bc4c4464992a6192450145859e36333465985851a6d191632285e284731a443bc823905d61b843d284d50d7d176e29c83071872246c2ed908f13b61914803834d08c6018a4f7c22b069e20543dc49eb8d2e347a1acc2c306b1279e34a843b0d7d27962998c38939714fc66749c1907e24e20cec21f00b2067436349bf82c603224d8c163003126be29e8dba9313058c1cb497781320af22e5c0610b9525966678a33144d257638b895b892e178247cc8bf11f1176e0b185db0d2a1ee2490ceff211e07a2484c08f03d20e8a452c307146a0f8c121837b068d1e2641287ec8b533d8c7ae823b1c2e045c2d489f512420452322c6490c8a004a0d2c2ff06d214dc16c88e5021e34a40d245d18a0a0d441a981070b4102b63b187650e0217440a381450159007e381801f10491b8e46686e3093a1732371c8cd119e3a6417c88288c9f010c3c4864f0dc51d6e05780c5069505c634e869b05fe0da48488ead02e11d4e5658581115a2af20b2c165051b203414644318f7a14120b2c16514fe33dc28241659502141404c801702ca29e420c81b3836622946098430836727bc0d9898882cb2a1c8188505050a3c844b786ed0dd62f8452e8a77194e059452245598a463b9c7904485942215621e3c2f31e1105c63488170865f0bfc1f3834b068e3c9419f81bb0d221a6c7cd80131db60cbc1f18485078e1d4c7e343e78d3a090485943c786ce2dbc1f384851cae01cc3ad83c7079901e611d807880ab166c4e1805500250b6647282d90a6d23ae0e886050ce11eb62d5853302651ab64e182a486df188c1b743d78f5a1ab21a1c523226507160e283d680eb093403a433f867e0d0a0e5c3690395066634a81988ca718ec484461f80da313a2dec5bd0ca5179e2de861e8a8716f42a144bb8b7a12ea25cc5bd097112d62de84b48033179c00c45e38bc600620afc15f0031058e0b1801882b3056400c44ad895a0062303c6070031182e305801882ab055400c415b82b600620b0c1610031176e2ed8018894f129c00c46498c92006231cc639003118d631a80188c6718cc00c46058c0a0062301c6030031180630080188bff17fc00c44b189620062322c645003112ce2598018895712ac00c453f8a7e006229cc539003114ce299801886df14a41b744a186821282431c69111d51e2e39d8a208c4b0e6c3c545af803a28ea1d7c52310c500a601483ae84cf16bc13343d78c4a0f5a099c8130265157e206855e81bf14f406f407b8b4e01ea1a2c52312b50d0e1a1834481a30094068451181d2144247ec0e91f01046608c848a8007000c47e492d86d22f4a447c699181d009e013888e90df00a443743d58b6a0f5242ac07119f50c360148854860b270c4e54199860a0662113c30d044d248e29889e692431a6c7bc4911860e2f0a484c53121b5)))) (q (q (ReplayFast.packedGroup 6 0x3f1c5b084390cc61d64517424f864e0d220e2c6911432301c61a8ccb130e3f3c2358f5083431a440d989e7034102b63938c9b001b1c9c0068517049e204c5fc80ad0eee0dd447087a7099a15d417681b58dea1682056c24f17f2204c00685170e4e41fc006824f09ee161c05681c50532180c2f58bf90c2614b400582770c46157440981b50542165426642a18dce15d213bc685051616740a38d7d0579051e29183d90fe625ec46683450dc502b62c384f70d0a071414c800b049e180c309852d0a462fe41458813001a17ac39386211c7618ec0a382a1055602b417884cd0e5609dc4bd87f307a60f641c782bc84ef148c2ce88cd0dc63a6415e81430729093e0e28299001a145c39386a306ea13dc005830f0cb6195431a863b049e09da1bac0930eee1a4466987a514160bba187c1c50d460a6400680930122161c27b800b061e199c335824f06ea17fc30a861104ee3124599830486eb161c00681c50d4613dc14c800b061e199c335824f0aea1a142c0872f0e62138c04985eb0b3a14b41c088e7103a249c205852310e60e1c209855d082e0dd427e86ad06d2043c7a3441783aa078429e8d4f17c9104e3119050881716742c3800d09c6071414c85810e621cbc27b852d0702239c2f5800b0ede1a8c3008a150826160414c859d0a0a186c3a4809f07b60f7442086ab1c8a2512127c58709ee1a140e282990016160439787310d46003428b84e30bd6167439381b30a5a1dbc1c0830711ce102c3008a150826141430d8749013e0f4c1ee8d4b082e0f6c420824f18d613f220bc4e30126167439385a1134a406442086ab0f4a14844a2850701b213a424544138bd608841dd85db0a923f7c2ae8421019614842a9440b8bd61dbc29684e30126007c2918873070e13ec17787a50a0e124c245804d087e0fde1b48d70870f160414c90350a0a186c62f82f705ea1d2404f89710c520f6c49a83590f82127438b430f8b021cbc39882990a2e138c04980910bd61674393830f0a5a1dbc1838381103a0e1c2ae83f70aea0e946ba85070816007c5fb908309f6186a205c5eb142a434415082ab203204641ca83d3086a058c04f86971c92186a1fbc6ef085216842098a14870f17ac048851705320c3c3b781b50aea0e1c29c83ef0d2a1a5c803816309fe0d321f7c76f073b14e461c41b581222e4c08781b4870f167427185810e621cbc29683810bd60e1c4bd833900690e1e2ce85810e621cbc29683810bd6429c49c83d307b61aac4a288e70b3a0ce478f84fd01b214dc282438192de25f44e043398a461a14473892710e60dd42a681e108f62f92187c5ff036609dc2cc85931cb509de2ba855d03df14a44cb862311e5071600685170e4e20343bd87a0801b1c9c00686590cae07142ff86131c161a8c13b830f03de337c243430f938e375213bc30f1385071600686570cb218842f587270a5a0714319863d138618fc291827717f20c3e17487aa84ef1c9c7ba82990b0e1a8c2c0812909ee002c6a2876f12f6252416b87a0838b003413b81c5002e121c3ba90eb0d4507162c3800d0c420714296855d0a42195c32c85eb0b3a1c9c14c814517f202b414584cd0f761cac6be82bd07b21b8c4bd87f30eba1e8216fce5d0ae905162c3852d028a16020e2c5eb038909de00686570cb218842f58277038b0a143018a15038a0a6213bc4f70aba1c9c0e381ef8ffe16f20e3c5870d0a14b429086210b3a1c9c00b8099090e160415e877d0e621cbc1d286e3067215d2006c00d129a0a62050ccf1108d007e038806d0bcd0036050800d003e02b42c0855d0a5a17ac2c381450c0228540e38c5f0faa2ef4282839905fe0af411086631fbe0cb46d58eca838f161c2c08145038a18ac31687e70a4225bc4b488e7038e0af43b786ff001643243488e490a09071e2ce83070cc63b2c0b08013056e09dc3558911128a2c3c7228504838b16043f38cbf057a0c1c3318ecb02c2004c13b82e912220e643a4875d05be002a0a2c5210b3a188c65f82bd0cc6051428280db07320ed44a2818512f623342e7814317b1061630c86a881b7188c5fb80db0fa9051631183b118be2fdc06dc8f912d102b6352852d0aba14842f585870b3a1f3400b88130c062fe41c0829905160af431183d90a1e14141cd82f3028a051c1a28707120622a41c1401f814214b4006855d0a4217ac2c3859d0d4613343dd80170c062fe4395872d0532188c0a38d7d057a0f6437182f305f60be44bd87f30e061d943b180ad11fe240c47388a901b60e1c00f83f681b714841cf839d0b5a21bc35e88570aa6071406d414790e623fc2e785cd02861c0466483d307b2417415e400d814214b42f585870b3a1c9c00686a3099a005c40986030e561cb414c8d7d0a1e1f7c15e850507320f64179830f028d04865fc8813099a047c225808701d20614090801314320ba43d141858f6614f43ef8241055e408a090c11f0aea2de433286f521a21682043c01d0d3611b429e841e801b02843938087001a048408f8d9d12a63102090c013022e2fe440980170f1a0e9409087a70cca2de40bec58f082e11ca090c2ab0b29003600b829910262fe42c38727011e0ba409484f700161a1426b8017011e04a427b82b70532185c5fc8603102617ac393800d1eae043c3db853d07de163c7a684d51ee900364098381057a) (q (ReplayFast.packedGroup 6 0x1cc449c897d12f6260c4738927175e20cc5f281db0492092c11689451e320fe442287cf015600042a941b18aba13dc342859d07420f642ec897d12f6260c4938baf10661bbc2ba81b30a5a191c0ed82fb05f22514385845917ca092412583f882a30a642ae85810b3a1c9c0a881b30a5a14840d882bd0ede0f6403885f91b0611644a282fb05f21c2a0d8c55d09f6186c60885e113d60c0c0d041518aba16042ba845700e20af42ae858113d6054430d81a313ce0c0c2968c110bc1068e2ba855d03de06820a8c9eb00b20c8c71086950a5a0e6460881a080e317644be897b124e00145f28505045601647f489eb2139002601b8727001a036c0568c9b0b02002403882bd02a2062c14c415189ee1f9c00585d912f600142828e210b421bbc2ba851d074a051433a9083016e066403681d280e300242ae8c9b0b0213dc04c8299001601c42ba845702a206c4311899712fa207482881a30a5906c62f081b10b56158c33785171a0506c62f1815b0bc215d47ed86ef0d8e168410e821500e6129c0d041518aba15d422b830703461d4429781ad0cde145c331839080e30a6400581b30a3a0e9429686750cde1eac05b85b505a206b40e9801300da140c841848909f6186c60840098aba326c27b8009057a026414c800b00e2115c2ba851d074a19d433780b70b6a3d7a038c2bd073215742c081a30a5a30442f085e3030606c40d0869700e201cc1e8805902a101c603882ab1aea12da0d8c4a7081e11dc03941a38aba06cc4f385750dde16844f587850343058c2f14009993613dc1be83cb001214b40d98323033f21942ba418b83161ff2004cc9b06fa0f2c2a28cf305fe1a5c0cc87511ebe06c404781af1e1600246cc414580b214740d1412b9eae2de47af8672815b02b435140db801a1c9c64d86a301b61c9c0068587193616043978731006e145c27180930086326c2c082990016161c3d984f70b3a1b0435f81f903d2104409580c51e4e27ac10c82ef0b4214143d286ef0a1215d40d98d3b0a5a01cc1c088af190a13f42da90f682571ecc360809300860a643db84f70256026c46481e70aba095402c81670a7e0d24282852d07a6067a095c7b30d7e1044360851700860a643db834f06960f4c70b87ed12f62ebc09585a10dde15d40d98d3b172614b40a285431e4e086431a807306f616d447541458f6e14fc0638ce51e4104ae3d98059042a14140b3853f1de214b206dc03700860a6400584f70e4e036c40985810256004c3c681a10b02010c14c87b70f661b040f48145057a24247d782af049e0c3a0a2c7b3028a17620d0c04305321ecc1e986630fda0af40a2c97b028a00142ba85050a3a016472486408257204c2c08043053213dc09583e3059e0b7415e8145067615d2095c8130b02010c14c84f7025615d40a282bd10261edc3d986c104a60b5c16d81a11221094e3d986bf0822204c129851b0f3e11140b3827d209d094e3d986c10f6e1e9450582eb05960b344c581a1872e0d1c1938ecc82571edc3d9851d0d7e10440d087a505960b341a78347018a1b142da810f02563b420d0c7b705ae0b6c1a78347018a1b142da810f0256283206dc03709ee003439380db0342094c5d0857484a71edc3d986ef0b421b0435f8b09042a10441c642178f6e14f413e9017047a38d408786c4828b1ecc0a285d883430b3c16e87a281b7010c3ee85810532002c3d984f700261e341d2857501b60f4c33187ed057a05164bd80050a0a016443240db80861edc3d98b3d0d821afc15482ef0822094c10a88ee808720346978d1900863e9201bc5870e4e02b435185810d220e5401b80711c92087410b861b028a147c0b3853f0a7a3674296855d082217bc06d844500360a620a2c0ad0d461c9c0a28691081a36720a2c0ad0d460e5434887270816023c0488581186a1dd414c81450a5a06844e183870c710686393800d015a1a8c1ca8691081600dc724821d0b02068404781e90122367468181450a5a1684282835303f224442f0896d0579051634889e7196900de1ca8727015a1a8c348840b034200346ce8145036627445098073081a07346598036828b1c9c05686a30d220e54205841f0eea36740a282990122003423d87b709161b6478584d71f9e34ec240837512f219c226bc63f0afa19c2245c52d0e4e02b43518691072a102c04885810dbe32cc04d83870a7d11ee39380ad0d461a441ca8d9d081a2be436f8ccf1ec910362068cb4828b02b439386a3072a1a4420581a1001a146c03981cd028a08ec4608215006e114626a8d9c828b1c9c05686a30d220e54205851b00e6073420f87930a3a1dd414c8091034216040068d9d089615742d782230c1200dc2968751028a18e201bc9e7006d112e04881170c7e24742c8855f0ce5107e348840b011e024460382ef0f461e9428e851b0cda3674510891d16f1102e50c8c071996004c28b86430f490e5605687830d450e1e0a2855c834302b43518727034237521bac40d09aa1b64222834f0902286a13bc691143230d466589871d35068605686a30e4e0abc13b81a1038a36720d0c727015a1a8c13b855d055e068429685810122023c0f4830f199e0864146853f053205162f78144861f02441e583d1060e0c3a13bc1a10d22047c5af81290c7e09dc6ce430f8cc6203a13bc11704ee111448e8bb284ef) (ReplayFast.packedGroup 6 0x12e428088d8871b134c25d41e9895a07a212bc0ef04ad0ae615c8072870f27544ec833283eb0bfc10981f4870b0d8c52442cf86c229ca12bc43d13e502be298816706b608cc05741f5846607d41a5825f03760b3c1f841a98dce13da051c1a9014507ee12080ae82931bf4004859d0e1e20ac38841478a5a148c37e80090b3a213c4398cc9126a23fc1f0871103f617c412b412187b21fcc0a3897b04da24c42bf40f58dfa0e1c3dd8385057a052427b86030c2614b42918bf90eaa185c2f588130012167407a851d0a2e0e341f484b90b420484176855d0f46188c3ae881b11c6153207ac6fd070e1eec1c282bd029213dc5fc87550516184c29686170c0617ac40987a10eba1ddc25c81210b3a03d42ae438d8a3a09ba1c3c14909ee2fe43aa861710261a444c2438597f21d5440983c084e3168c3318cd882931d7c34286030c2614b42918bf9051617ac37e80090b3a0e1443988bb12661c3c2bf849d1afa0af41ec814704e218a40a4438597f21d5440983c117f20af417984e70a090dd68618385151d0ace3ee87e1056617842f18b3721fd0d0e25885e084df15d437a84cc82930af42c380090e2209bc387859d03f6126c0a4839f1cca1f0219dc5ef1f7e0d0a19cc4ab0e450c3e2f789068607056c16e89f102c50b76259869f0e390b5e34e8b8e85a7085411a80fc8597167c4e182ca85a31884311855d0b3e0b2e29e81d512750b068098a31002614fc31c85e0855712c430f8a3103e1092e34c878104950aa631085e085471c747d584ab00e509f629989e713d60682139c44f0ab9094e02585130b6a35b45048d52849f1a9c29f424b89621c72124c69116bd07c650a853f03df12c40f4c6350bc107562cf853a8363056c00c418b8bfe14cc4a3418781322a6a0a8c4590e1503d6311814681b71a4457c8fcf0d7d03566ca86b0816317ac7798602806f40ec01b40598b1a0d3c2c782a30a7900de87d8348801b27ac29e858d102a350408a40098e4e003401b80db015a002405880710a5a0164406818a80e33d5c0d985931cee2de464f8589030e11cc28b867080b300dc14c800b0e4e003406d80ad193600242c385810e6202c47ab84fd0e5e1a9427b859d01aa03d4457892702a201c45f2844d200e16241f7859b0f9e17e42ba885f0dde22042d080590a0a32145cd8c5a80e316740ea893503620e841ec85d910a2260c282883300e2113480380590b420d7c403886083ab25c44bf883f0fd906c62f084970d0a16740d887171132225416081df0b622224040822f076a0d7c40341518b0e003401b84f701b602b43938c9b0b02002439880b11eae13f414c800b01aa03d449386850b3a05444bd8983175e24c441981db128a22440ea8be500e206c20eac44d08aa16242cd857483633b244ae407187420f6403881b10b41071e03f868509de13ac5f287171d92077c1d083d9045e06c61af824907f105462c385d90fda1fac15e83d309de0c1c4f78be481eb1cbc39886850b3a24cc4b7897d0702076c2ec87ed0fd6138c03f84eb128a0af44008717112209ac76482730bc624445f281d503c60e64492816317e61a5462d8b690a09035614c8f5709fa160439787310b3a035407a897d1d560e0207ac5231eae13f4342859d11ce249c43980f516f2162420b801308c6174a07ac5ef0b3a166c19c857481ab160414c872f0e62167415b80f50c52189c1c086ab11ce251406a8f1e81eb16042f7876f07c60c1c29182991a8a25ec4a482d3069e205442440b19936160427b85870c4218f44e186330532002c6a2897b004e14b429185ef0ede0f8c4a482cb05ae0cda013c63b0366164c73b8563193e306c59989ec80131c9c006803701b602b400480270a5a02c414c880d03e102c62ae84f7036615d422b8621193616042c3800b1a8a25f440e86ef0b420c8c4f5807113ce0af407484290af218d40b180fb0cc6318c06440278162009c14c40b18a8a002401b855d0e4e003464d858109ee0a1440685ef038d009e2ae8727001a00dc0568c9b0b02002431085870d4a13dc2ce87e7001635144be897b103a2ebc82881db0aea217c28e80b1004e197c1d287ab13f203d2058c8f70df5009e2ae84f71a8a25f440e90510aea14740d88b81057a091c6a2897d103a41442ba897b175e076c45785211b4a1cbc39886a50b3a0464249843f009a046c058845907ee141430d835305ea034417b8027064902c66a2897b175e076c4a2885b12fa207482885211b4a15ec0f480b107ba0402004c0370b0e1c9c00680db015a326c27b8009101a0a6400581510b4208b40f7852c845b06cc11541ef8b4213dc0f7822b8dde15d20f7c581053216840d882bd0aba1cbc39886a509ee1a142ce872708f21474115844d08b2116c08c8381084210d4473864703de24e44bd8baf03b6217c116874305ee029c2828697224908b629081d5034217bc2a641ef857a0a642c0872f0e6216741ed83dd107e1aac4b4894516f607bc4cb81d5034108ae2ce84f70b021cc4397855d0532092c290868517ca08b412783810456191a127c2990b3a1604398872f04962f9411685210c563694115c22b03d1092e494892712fe26ac1c0422b85320f741ed85210b021cc4342859d03de251441086aa83df0a641ee85810bf20ed40ed8bf70e9225c431589350bc20d6484241e98e5e))) (q (ReplayFast.packedGroup 6 0x20c15e82990b0e03d4409863d0106204c14c858701ea3a8c26687bb0a1e1414099852d0aba03cc2908d810b4109c633f8d8082570c1c138408597da2dfc467831b0d6d020e0418085006621e457140b78c0614e4319812b0fc902c63728a50810b020c05b8d7d010a00cc28786fd056625644ab896317e622e45bd88330c3a429c12888391d561af444980b107b218dc179839b1d2a31ea058c52316fe143c4098a9314ea363475e8503016109468128a95150220dc3f682bf2189062606b8ec70e962e3205bc291010502160198133156a19540998033156a143c53c861716de43c454640338e7a204c01940838266020c55f8813016e1d344c485231afa2a74578850f106a0444544839b010a2bac34286ed10a60f1c53988ab019627ac63d901b0dd607e41b68aaf0d8e14741d284350b6a012c3418a0c810b021405bc08315c602dc3728aea816f020c05c85e88107204c041874d131202146be850f031202dc3de8db706ae212c1288418816f255c4b18b7b106640a431080b707b217643ae910b21da1e8a05bca950dd61bb45458a5f0a3a0e942cd82a5016e396a0c4c64312fa2f843de8db707860d5c3098476810735f40c480830266143c32c865b0c6d199e5628a530ccb4254356465b8a46341c15989591b122a4c3728a948cb32ad432ac6e5156d190e8148623158e2a3c7fd8ac48c13353456144a59586441c4cb447b8a4617c483840b18bd62fe4058854d0516109c06841899afa143c041818905671ef4252884a8313204c301850f0c76255c5bd90290c420acc29f8c9b1d2e00744db81830312122438484b6810704cc6be847b0106143c08f85b3024644b41e187bd12b22fcc3048a9314fe29441cd8c5c8c13148c2e183d90f7a255c5bd89590fda1d74603867b1b1211ca2e1c6f1151516ce55a816b8de22a7a041c50f08f635f42d985c31af605ac7ff83d9010629d22e1c23b0b8605ac1e98ff91ffe0f6433f8a8f0c463a3c77d80fb05e20d3a2e1c35107860d5c09a848a82d7148c73a8a7b1bc6430c547839b1b122cb443988c512f622ec86283fb0bb22f7471782bf02d516ce0998a8d14f20f641ab86428b472ad43798a6288f7204c301863d1afa03cc23d850f1af6180c74b83990b46170c7ff45a38b66170c2d18a928b87170c33f90428b871bcc5328f2b1df516ce53f86f314b903ce11d860310261f74304851d0f221e7460386e10d3603ca23dc50f102604cc55a8a8d14f20f640cb8c3f0de6426c3108a630eba16ca041c5c30de619fc1ed852314ca266477d86230f7a0bdc4ac895716f6379423d80828c9f0d441e18d7b1d5a042c2f244f5980e08ec3ae84f5069d190e73a8ab080671f7401986028c57188c20987f30aea1d741d240338a1e1cf44098d7d0d262d9c3ee80331a5618ac5fc42918e7a1db434c871f0067204c6c68291006518f629c8633056518ee6958a2c8c6f33dc53f462b855e3a9439190610969187640986031b19185e34c876d0e7a204c7d58bf90fca2e9c5df46138a3a0e9402585b5141902163a688130d2202146ce46099026180c3f087dd136e062438486750c722fc22fec1610c72178a2d9c60305660b5c29f43f58c660a92128c59b06a20f0c08785b300960fd4152813d1726117c05e82508ba72adc5408b2d14a5172e0258a068b930c1c76b83e30d59171e29c8633187220542c545ad88ce32cc78d45a38f7a14660cb89590fde17645f988b90fed138628c843f09c116661aa835309fa0a4c2d0459587860a4c6bd458d8a7218cc2c4457d8392025a269c52d0aba1484269457b9bb22e0c62944e1895613820f0c1e1045d15e629c8e6a8abf119c6d089c306c9154e5bb85d88a5f09742fe86230309019621382f7018221bc35c806518a5144e27e80d706aa3b4a284c639002504b61f2812c8a07148c6e644f98be23ef2274c6330c06139e29c85e08847108c06044d787223d0c31a8c150911134e63e84fc897713fc24441a18a7e068225cc75d089a2caa258c3d907360bcc18e8be711560b845bd8ee30f49030617a80c0895b14c461c447b919a3af423d85d4894f02044a142a79c7e0a9c3dc420f98721a7461c820f0d360f8c1f281151ec2164223dc49d0f91105e255801906070c0c0b0877286eb0e542b14133802e0dd42c9853102650dd620b847b13360dd223dc7ad0b56204c30986370a3a19e40e881cf136e16f428483a486eb143c8158d7d082e1eb423d8f710a1e122c1ab841706ea1eb2245ca7f08e71bc453b4417882e266c239447794ee1bac54044179026184c2d3841688e7143c6be902b08e614cc23b847b853214142ae82bd0f760bcc27c447788e614cc28783c3091511ce2878d7d2056184c23b82990a0a157415e87bb05e60e6c1ec84731e6a15ac730847a88ef143c1e184771cc211ec245cf7106eb143c3de895716f6256445c8d7d205612041ba87ef205a1bc47ff43758c462a3c6f1839b07b243242e38374890329ec31189f688f735f4309850f00323a5c48981830eaa0f2223bc6130ad6184c74b8d01122511ce28280cb09fa38cc1aa831f11562dec6bb85cb0fdd116e1f281c088ab18cc227c5331cc6178220bc51d0c3a19e40c48e96881f14cc0c68183081b0e542b543ef8a66178c1ca8f848783305450b439f8dca2b8a1cac0191ba2178a043c08708da) (q (ReplayFast.packedGroup 6 0x20cc87440b7802e008404240458052008405b859b026a3cbc3728a5301ae31c44ac896116fe00145f48f1f152a14e42c6844b16f230e422f846301f6045400982b303da0bac02284c6816f04d43728a53158a0d743de852112b22dfc5d780b717823afc1a54135802e02163728ae8805318dc010c017004200a42c085050a5a021414283eb013205ac2f7852300120af41f483a719d61f5a042c029099a008404281890aea44b40da408580521334042813516de1684114c6f50ae904d600b80850052157414c852d099a16041a284730bde0dba042c0290a5a157429082990a0a133401080090f7608a40428351026a0d4c2d0422980521eec2c380090a5a157429082990a0a13340108229010b0fa4042897b04de16841b6823b0bca041c799875d131d08a620f855d0b420a6411488f112f6005c10285210b02053c4d28b0b12de25a448f88af1d822f3c35b8787084e1f02114c0170f7e1602014c28d005105ae406877507d616d428e84910f521e8424382ad137619ba014c01700522af455f8a7906ae2ad41e487bd12b20014546816b04522ac20b5ca7906ae1ef44ab841d08e605aa107c7bd12ae10745bd814f145500a610783d70051083e245820f00520d1424dc5ef18dd122e014801716de1c92239c76d0d320d1443486da841f29fc0148021041e11cc4ac447b8c6614e47ab4473802e2a1c4ce811b006a11cc1a2c76d0d321b6c0f28461048203a429f8b20805300a41ab8344889718cc29c858a868b0d14014842b811a3f0a1a2c021002e2b8411f8345083f0db409a423f802e1c92014c029151106267f08deb143208fa014c021041e25645d7818914f6051c014420f94fe1ef437986f106a2297409a8a768053005c5438a8314fe26744ac8957175e2dec20e8de5029e00c444b4021851a00a4010820f016a15d42668b6f0369083e0108009041d0cee4fa8162841f008427e852d0a0a00a41aa811f0a0a035c00b858106761c6c3198539041d0f2600b83c88313005c543808d0312320c53b82458c6615e2010c029023e09142d9811f00420f5e5b7812284531db434c8b6f20963eac29e8229048203f2010c017023e00845708a51011a0d741d2cfc512d500861c5802104db1bc45244021811a0d74638896b12b225841db83b9175e2fa4136803d13a63f5c010825c8717005c1a2c6f115590916014811f091506263788a7e80431ef44ac8bf316fe035c01087fb0aa20f5c1a24029802e00a42ce8581099a141429684fd053215741d8885106aa035c15e81890e4e00245b7876d20961684126877f0a7e0914459418981ae0d541d88b0b1ca625bc17a82f711ce22bc6358bc1075a04b62fc886e80530e2c5b785a3071604b45b783c30f7a25645f98baf16fe00a40a083a515c637bc52d83b103110e961e187bd12b22dfc5f98b6f00520dec4b08be91fae2f84091876d0d321b6c0f28ccb08c2090444780e9007e0d241e988868053005c0148ae0825b005c3b6869916de0f0c3de896117d23f5c4b1883312b22ebc4ab8a8714fe2a2453c8a4514f6051c52e81230062076c5a88de51f6228ac36d883f056e07942308861111e09041cc812d20610e2e00b83c307160e9403283c9957a0ec435d43a581722802032c3c30f7a25645d783a5002e0f0c3de8959175e0f1c4b08be91fae258c4198957083a2dec5f98b7f15962bbc83a8a591fd643cc8068de5119e035c75e83ad085a019429783db18a50f1e00b8ae1074b02345854029802e29647fb900d01ae00a21c5c01707861ef44b08be91fae255c5bd8959175e2a1c53f8a83151229e45228a7b028e00c45a883839bca225a1a2c34506973f4c17a82f710dd0d1606b86b28687169c24a400180020c3218dc5391bf50ace1ae8e88852710540d842918a62402a138c3430bc60584009426d95ba1bc455441ff8b862a4a0a4c2f30c462dfc5f988b9119a3624295847b1b8e0d14346880b08fe20a424d870d0fe20e2a0a3ca790a4229ea099c5231ac1048626784b481eb1bac54f403383fe0c7200bc0170065022e17f8367011503ce11b834a81a31d7450240b797e62dfc65b80d718e5020e5e489ac806704cc4098083053214b4068873d0066143c2668505052213dc33e8d7d057a0bcc1cd80f3016e148c2ab87b10b4222d41498c5b09f902de30180b709d218cc29c87e50b36018c2f18fcb0b2103ce2878505057a0bcc1ec84f70cfa1cf4409855d0c8e14844be8d8911e218ac30e40d181060a642c380f5026614b44098d7d057a034427b800b01e6048431086230aba42842ba86e71d3a1332090c5230b0e1a141ec80090b3a048466487f30be20be417d897b12620522079c58709ee1a1400580f50012143c28282f3073603cc27486330a72125c7ab870f09fa3e4449940f385e613dc34283d90aba191c29088bb12663324717870f0c42050c24b848881a3020c6be82bd0532161c07a81330a5a204c079852305660c4431d80d1023e051c266874d1b3e367413b87e5055e112c0e683c8828f047c2ba839b05e609c421585a1225a144a068c08307360bcc099852d0a460a641ec80f510261574311831b099a1d346cf8d9d0fca0abc210841f0eba051c3f9868d0d1625f44bd88e7117223342a88383068a09b4068431b85e60a641ec867f04e22cec66484b90b410ace0418a1c81e7) (ReplayFast.packedGroup 6 0x1f4570803b02ca023400b8ae101322784549407d807601f41f58099062501f600b803b02ca0a14000877507d641d403e86f1155a254456585290f7a255c864818680fb00ec0b28017013211c201dc17b15c632bc00b803b02f62bdc03e8b6f05ce0c4e0468e4c82f701f40bd831316de10aa173c2e700010c5669f8916862705ec01d807d048e017c159c0010a6617fc2fe8a1905ce0acc10042e796de169c28e8d0d0a6617fc2fe8a1905ae058c1ba405f802e271454d8ffd05e60e6c0cb85d9187e2f7405490c5162a0fec15f84f3113a0b9c02d805f1e3a386c0ec4201980e2cac16b869b1cfa26c2098c5330a3a343482582890bfe14cc100813080fb00ec03e430398e2290a159c6330b2617fc227407d82f608fc03e8fc284030e540b0816314321a7489d41318b4e147468682c90ada013409883e701c503667bb8a3680fb00042998727011a1a643b682dd196900ee0bd807d00761ef44ac8baf16de0f1a01dc07d01721ef406c807d02f625645d7803a83db10745bd85290c46265c5e7814f0c32129a06cc07d00021ef400b895703da2b2c37880d9155907b600b841d16f614a431189971aee1d741e98ffd060e08ec595834f089a429206cc5a70a3a34342c182b30abd02d64ab85290c462504411407d802e05ec0f68ae115c601f41d240a3883a2dec29480d9014635da03ec01715c226d43648727011a1bf409180b5158614a4311851d1f8a080403e84cb09863a1c62f4201944a29a4145820105de12c424f8a9280fb188c29481770e6e13642fa893712d22fdc49f807d104507b62f4817b03da3f0c11f41378516081c1d68e0b1d8a032c09b86b685d7429c17541ed82f608fc04686f30246372c23080e90f7a26643b686990e4e25645f08005104e297c1e981ed16310bae41287130d510b2628e834285672d740898a1882f72a2453f86f30de2297453b82b3002e2a1c5b7808d1c022a0c11d8f25133a00042a287bd12d625641cc83b320622ebc49889d3122205ec13584c10e290ace08f8a7b0a52188c3de8e7512ae0f4c20e8cb9200103665bd80d9104a265a0f6c51d10f9064e3b68699027b147462640d9883a2dec2948d77132e053c22982c9094d011600b858116061ada010c31f18161f5a000c001099a008427b82a1002e0004266802109ee19f429685050b02011414283eb101a17bc004805d01320af41d385410fae035c4b784fd1ede191a02ec2f312ed0116010800109ee14b428284cd008a017406c851f0a42148c2ae859b0c6636ec096c35509f903661a8852d0a0a005c33e885312d2160437485a101b23a0c3578b0a81b3032c06b84fd0b6a012c4878665027a11342ae80fb0989017600b851d09ee19f429685810f5e0bcc17a82f7062a0c5c18982bd0dd2168402e8735170a10841aa84fd0b6a19941ea908680bb005c27b86e90b420a6428e867d0b02167402e872700121ccc35785990aa2157447188e710420d545bd896f107e13f40c98c5f0fde16d44879087060617ac31084ba80bb01744b787d70bf221bc5c2405d923e239c35b812d0a9d011600b80210002133427b867d0a5a14142c0804500ba1cd41db8207063a22c445588af164a214c4b786b70a8e1f5a02ec04500020084266801709ee1ba42d0852d0a0a160402e861b01b206b478940d981ae199427e405d802e160414c84f70cfa16742ae86470a42208442988e3013a210a022c0170002008427b84cd0a5a1ba42d0851d0cfa14142c080450e6a0edc1038ebf12de247c45786b7064a108406b84fd0b6a351a022c0170002141417b82f50f5e008427b84cd0a5a1ba42d085810b3a0114437861b00ba19942b284fc80bb005c2ce8581099a14b402287af053213dc2ae88210565011617a87af00ba05042fc80d9008a07b2159c01705ee0bd43d785a10532133429685810b3a21bc159855111ce25bc42185f718bd0ace00b855d0f5e0a6428e852d0b02167406580d709fa16d4025890f210e0db409e8495089a117407d84490aee12f440e8842855b0ee42fc80d91e2501161dc85f9008a153a0f6cc09107906b62f585ef0c660c6c05b416b877217e406c8eb6808b23b447388b512de0c9435a87d68003000455a80210ca9000600b802100020a140b283eb0a46341c0228ae10bde02340d6887312de1f5c1d3816a835b0594179816b81322a4a032c01710610006010800121f100a60ad8beb0605000600b80010b36008401480451e5e14745708adb136a019408d83570096243c3de849508be256461e8449175e001401a84dd152614e420b83c680cb005c5708a5121ae035c4ac8b7f1e3e359c05b4001802e0084014804515c63cbc28e847915c22b6c4da8001023616d41ab804b121e421c3de849509fe282422e8959187a11245d78005006a0f1c24484dd06062a4a000c017158614845708a5121ae0d747e9895912ae3ec45bf8baf17e610745e080650d0e1a240004065802e2b840028a9314a22b0c5bf8bc106ba148406b8c610bde17ac5f98fb1119e0bd417b830d08060f1431081a100ca089c09ac1f9190902de29c86330b36147433881ad0bc500064e68000808b008487c8021008a02dc37286f30ade046c3338a6a816f00a402283570b6a147401080b71e5e012c4879087092a2834504845d089230f43de84dd0ce2258c3d283b10386))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c02082f307362cb47ab831e83af166c28e86332062075c5408a7507b208146768a83206a232c2f58f44840b0814103c6ed14b9075e81885390c6615bc0eb8251056609f400282a7118a25ec5728a6b204a269410342b392b2001413e425183ae166c29c86330cca02dc2c6858b0c02181420a8c8f0699075e81885390c66034c37e81d7040a09f400288c512f60a9c58a8250854f1bb47ab830284fb2a543768a5e840b007c29c8204840f2c5447a42058a3a1cec7a086930b3600345bc8773054d075e4ac8baf006606b4819419b8a7218cc0f785e100c612cc2c88117216e04520bcc73b0d261832069c01f0366034c1a18505053213dc2ba861b02f2081c204855d0b0e002422b87d312de25a44ba88af124e2dec4198be50dde2c544d582bb03ad05e61a1801f0a0a167415e82f307b2001444d897b03f2176423e800a81a7007c0d980d30257040c57540d3803e06cc069815d08ee10240d9812b0f7a25845f48959175e17fc299854503363f5c0bc81d98dda1bac5304179954e2b945298a6b1cce317c58584cb0f9605e41b8405b80b625620cdc91b1ed504ae2ff85330bfa1ef44ab8b7b081204ac609815b081e178c31a8013060e423a095c5ff0a6617f413e89eb13ce188431a81630fd6004c1f7875d1fa9034e00f81b302561ef44ac895712c62ebc45c8b7b1066034c4ce832514ea29ec81890330fa634d41ec8bdf099617740b6c1d907f1034e069815d862e04de37582e68263001c4f58f6a825717fc00f85330c6601c2081c6eb155d034e4ac8005019b2a543758a8a80fb267401a8a7880bb251463a825c80af05844ef801d09a100de1c48955020500ce18d8005151900be5bf85ef18d600d2010c3070a6230e448d8695102a1f1c4df401f803e0a3401783430c36007c1f580ad0b0e141402e880d050a13342ce800109ee1ba42d086e70aea14742d38d1b090e19bc33b87290bd60a2c17687a918521d740098021039e13f200fc033005e0a6428284cd06861674000861b00ae0af401b801f0aba168410286f50aea169c098862300fa00243dd8b0b12de25a448f88af16f622fc35b877f0ca213b203ec5a70d321db40f28fab0482382c0b6401f805e16741a184cd0a0a186c02b82bd00022dbc01b82b30012161c2ae8b0b0c4625a423a8b7b07a61fac0c2875d1256007a010c7d7004225bc4b880cd01a622bc49a831d03362d1a019c001005e133427b86e70aea169c37482990a0a0d0c095861b00fa00242c3800b07ae2c2c5a2896f12d225d448f88af16f620cc09b8b150fd624e4275835905ea00ca03ec3430c36141414c85a10b4e04ac15e84f70cfa167403e84090aba14a43118335082e13f40ae8b0b08ea25bc1ed83dd115e20747608ec7100a3552095c3430b3a0e9c02b4037860e14c42c9865302562de433180370026202451a837a866b0af414c83430bd6382c3ea83cb0e8209ec4b789690eba1d9c3b4872110e62dec45f849705ee17543f7415d8a3a10241838727089202441f28a1b066a15b4219843d096a28c40b3815d0191112628e87270ee609343d282ed02d910ae3c98670882f1474025908704ce282487b44098a6617fc18ac5fd005207bc3b5407d8b2614c45bc877300fa270c234801311b213fc5a542078b2614c42ff86330b1a3d5c2f080b700c5015e179800507b223144bd87ef1e321fb444d8b1509e60afc10282071e29007e18386c9048e301c11d8b2b05ae1be434d8057069e144423c8314802f005c00f4403802e179a1f9c0170ea505fe00b817e87af005c1f9436b802e0daa07fc01701fd0cd600b833487ab005c46b43d1802e39c21e7c0170edd0f2e00b87488793005c63143c7802e3faa1e2c01721e50ee600b89fc876f005c7e643ad802e40321d2c0171ff90dd600b8fc686bb005c4e2434b802e2bba1a1c0170b010c9600b8a86863f005c52c431b802e2af218bc01715d10c4e00b8af685cf005c55642c7802e2b2a154c01707950a0600b83d0841b005c1e74187802e2b820bdc01714e1010600b8a9a80771cd4163402f802e00bc570803b07d602341d2403b802e00ec0178adb14fe2b840008ae3008205ec8838d0715ba02341e3897112d224d45bd870f094a351424b85330bfe0aa20bdc17b1715060e29985ff0bc105ee00b86fd005e01045618ae115c600ec56d8a7f136a00042a287bd00b72ebc62f8b0b099600144668bf312ae258c5f08b7b083a20cc44389ab1a6a20e435e86ab11a2236c46f88770e6e016c04b829b0bf607245c884088083005c0178ae11f8a2b8c01d8adb14fe26d42b78041220e341c56e808d078e25c44b48975126a2dec419870f1072351458a84eb0d72210424e85c50182214a020cb8b002e0004298802f00762b6c53f8ae1000a2a4c0208fc8810b181c39f8416805f00bc01d81650dca005c57483eb085500be372802e80fb1dcc106402f80fa00ec5758b8b00762a041d889b9000215145d78005192e3afc5858c5f152a2b9439387330bd600bc29987cb0bfa00a420b81690ee6178c15180730c6a1ed45d28eca805f00ec54083b1175e325c5728005152a00040428ac5005e010487c4085975e0ec464b87bd03da255a03ec01700760212020c0170b260c1c5bc8b7d0ee6004c4a783e305020e3c02089d516c2060c22584b5107500ee01d83eb002e) (q (ReplayFast.packedGroup 6 0x37cc69d8037141601cc0ad81b10282178a0f4c309143207a400982391b421cec609874f052507a6792863503d208d40d040d3826a1a440ba80d30c72058410581970bfa0d34125c60513b5082e0e781610c7214742da8c4b0ce20a244ca8a1481a705d450c80d30392075a0f0c2e909b61e8a0efc9f50a7d075e50c869113fd072609a86910a2e18d40cb8147038f282c50a4197941e14fa0a3c6910bc617840ad89da81a714742da8c4b01a5050631a84b681a71a4443f80d2826b1a44319853916be192406981610bfa1344302876d0e760a8a069c691090a1de202fc05f01530aec189405f8102007c352805f133a0c9453a80a920620f6404a85450f7a25ac4ac89630bba2ebc41990330bae132c3e5409587b229ec192899d14f23ec43de896b12b2255c4b185dd16fe2ebc41980950bae05da04ac41d16f60c9404a8a7b133a29e40a38fb11bca3bbc0a78a2b0fc6373a054c32514ea007c2b787bd12ae258c5bd883302520654818909907b20fe415f88f480bf0204364801f01a604d41ae82c700820e9402f839b032e30fc2ec8d3505e62f7405490c507f60b8c2798819106e21dc0a0831f0f7a25645f9852b19fe3abc1f64141858e046c0ba81c90af60c6a09ac0d30102007c8188141026a1ef44b5895912ae2f843938baf17e600145bd841d20662db45478a8b148e221c6ea8d3507b607e43fa831d09421ebc22986aa826b40c400f83090f7a25640028345026905060a081750f7a25640028179026905d64e885330bfe16ac00385671baa3dac0768b988283147418485b502821cec1258193144a08e41768013142a18e447d414180ee04d64d08a8d151e050454b40d381020914069805f0dee0b9a069c081003e1a4408485390c6609140948b79022e164c2c887bd01a611b44ac8bf3000a291c09a8b4c821314e42cf8cab0212112a069c0331715020600f80d303ae0df404083430a0a0a6427b852d02ea157418381ad0b0e00240058685161625bc4b889690c8e24d45bd82f50afe34d44d587ed06b209ac1e9828b071e0e5c0ad8280835b0c1c349873b00520aac2e0866300263b2c8248a150a7e17f20bac0810686186c27b82990a0a075c00f856f0c6614e419a85870012002c3428b0b020225c4462897b126a2c543f687eb0e1e0f6c14b4101975e24c43e8870f0bd6256a040c1d701a6007c352808115d62afc18989c915120ec40ba8acd1bde1f643de8c6f12d625644b185eb0bf22fcc41981ad15e21cc442f894b10ba220417a82f7018211644568cbb034e040464286ed041506b639386a50dfa1a4c15582c10b8205dc25584b300260a2c2eb863900e60f4c61b81a082eb2e2c1898a89175e317c0b7c1ad020502060eb80d30102267453c8325150205bc53d81470f7a25644ab896316fe2ebc5bd841d10663bbc0a7883914560a2c1d98a1512d61cc42eb8a8307a600a41c4831482df020454080d314f2075c00f833519da2a0c3de86850ade0c944ce895912be255c5d7893112522dec0ed88390fda1fac1ee88410dda13ac277870f0e2e2f9442f81df20a90206069801f04e20c6404089b9062e2b9455b8ac5076205067d887bd12d625644ab8be10e622ebc6f2883f110d02060a0835d06360b1c1e3834b0f7a2084342895f12ae3bec4948b7b05ea0bdc41c8d35100a02043768be5111607820a0c6a502ea1ef41d8895912be255c4b18be116fe2ebc5f9893112522dec419808302822c2c62f8839162a132c14d875f1cce351442f8945070216c432586ed11122244451887b038e07240b7429b958e05dc14d8de50562046c1df417593522ac455c87bd076225644ab8963175e2dec4198b0b18be399c4d588391a6a132c04087cb114605d4376816e863309c406986330a720c644dc831715ca2adc1d883ad154e1ef44ac8c6f12d62dfc2fc885f1eae294c2e9842313010eb63de831712b22ebc0d68c5e8633075c18c8137075a007a18cc27103ae0df4069801f0d4a0fbc3de85390c6625644af895712c22f845d78bf3126224a45bd8be91eae05047eb8c6f161620e444385eb0bee178424b829b0d0a1d7c7338d45128a1c5c4008318853729540bb829b19090fbe07a83ad8b36171a138c1d7003e1a4c39d802905561704009827113720c5c3de8c6f17c217ac44385fd07a60e26824853e84e3007c0eb833501a609c43de895916fe007c39d82ab0d2600a41c48b73075909c635286fd0e760fbc34985c104e21ef21f7c9a91562016c3de42718e760aac009863904e10e264a780130c72073c085845a84e300a44ac8be116fe2ebc041888718be0f4c2f590490a7e09c21b8c51d07f90cd639d80290d2618cc29c85e3069a181450a84b3054609ec14490cf0ee5075e0eb830386260a6415dca89056701dc54e41d781a6075c28284f70a5a083c15e429789d62102107c343000a25ec46283a705e61674156885107b2176458a83fb17ba1da41df41d783ae034c1028325063601041d287bd07361462102d031040a267453c8a8114ea29ec0a383d90f7a17744b5895712c62dec4198d690bae083a102c07720623ee454a89a1151e2a347d887bd06d620844b5895912ae258c5f085f910860a6c14b8bf316f620cc1588c85080220e41df41d781a608140eb847701a608140eb82a780ee0332128c5eb0335081629c8633064a) (ReplayFast.packedGroup 6 0xe8c24189550a4a1b0c34b82868287166c081c30716f2045c1f290dd0a79037e65490b1027100360068aeb02060c4c5448057003e06cc013c49b157d00360068477001a009c06f813f954e1bdc53540df804e00340ec40598d261dcc7d54027801a015c00f8059004e027a02cc00d001e015c09b85c900b21ef44ac896117d23f5c03880f480b3007c013c593004e184430a910d102a0962006c00d1502081c02b801f0366003453c852315020c944ce80df150619945228fd3194e25644ab8baf16f6320c41c864d128900362cd801f03661474007805700b2027c006837b009a124c231845f0026288c513409f862e025e24d8ab6801b037c12381b308f21a94006831b063e0d2c653852301ae1a144ac895f12ae183c4298b7f12522dec2f682f505ee154441c8eab214e0c3451e840517c9003606f82470b36025c2f785230c1e29541d88ef10ebe25bc4b4809f115e249c5bd83d307b60f740068217027d025e28e81b30b36025c3de413f9d56351435c86211112162422690bb17c900362cd851d0026270c09f8463113e003421a878f071a142a06fc59b0a3a1a4c39d847d0ee63d0438e87a5002613fc12d8492812f26a44ac895712c62ebc5bd883309b2317c58588390c9a17ac2f98727128a097455c80971e82070c4e1867080b3166c00f81b3001e015c0a68317156e17bc2918ef112d222fc183810f1726004c1f1821700b20d3c6dd845f05b608f41668621066e173c609814301bd0536332814d02d71bb40bd414d803e015c332859b0366003c0a686ed1de225a45bd8307021e2e4c00983e3042e0d3c6dd82db0c42137c42c414d8dda298a088c9ad00e22ac2054c9b9156e00bc562407196fe237478f400f80ae007c00780710686141414c84f7057a00144bd820f07b214b46bb81b30aba164c0a340718152053418b8137029a0c94038839b05e60c5c0078057003e06cc18d8b2d02220c7c31f86ed054a05ea0a6c07100ae40c40a68a8108320f6400f851d036629e42f78f21206a25d43ae8ced10661cec48083f8829b01dc0384147812218fc5bc811702f901c602b8071019904d6298859316f1044616383d91ce9003e02b801f001e0d0c2ce8505053213dc15e82f3000a0e9c462897b0552083c1ec8c3f214e17642968d7710d6226c7be83f9052a002c2ae80cb03f205cc17084f304ba1cec05282b50be609ac742405f8a5a0d0c58e84fc801f003c0ae805f0bd620b481940958c2a269a007c057001e025409a8312812b015c00f81b3001e04cc23c805f0bd61a9404a8a89150229d453d8a790c463ec473a898d115a0f7c1f08109904211640a6409581a6003c00f81b30409003e00f81b300be17ac02b809515d60c4c5448a9d02222afc1d3800f0ab207e4342847d15e102562cd801f0366017c02b8095064a0c5c020831b05e6148c1d2839b02120fec1fc8b2d03860b8418f86ed02f6243c025846308be32a40098403031e172c11882152151025602f85eb00ae0254540903312de1bb45f08a5d194e1994522409580ee01c600f81b30101017e02f847700be057402f82a6804f14c4013807080bf007c35281b300be051c544832514ea40c404a414780be007c0d9805701a6081409ac2c7074a39d2069c2b30625017e00f81b30a3a015c2cd805f15120c9453a8a79206217bc1ec8cbf01a621b202fc01f0b3606cc02b805f026a05062dd8312826b007c0d9808100ee04d2040c041151a17bc1b5405f80be2bac376866514e5017e00f859b0366015c02f82f3026a40c4002808112f619ec34985590eae426a09ac2f30366147418b83a506360e6c2918109218a0fec17081c30ce218846d2834b0e761dcc19b4109918e230c4398b7b0d961762040c01f00be00144bd8dd30b36147433881d1182626bc7938d3b00e5017e54a86ed0cca297a02bc01f01021a4402f8109026a0504048863902c20c1c0d6866300ae3b2c0cb8a15028d0426040805f0686141415e80050532042427e81c702d6007c0d8809112f60bcc2ce869107b2176444d875d03f2123c36d416b8686141415e859d02d6164c428852c82d714e45bc410980be007c0408505038e06541a182bd000a25ec46282f305321a4408d810902ea1574296852102d60f6478c8c3f03ae17620d8c343057a001446282990a3a06c42f58a15079e0f6478c875d05c2447a0d8c3090a5a091414c83430362189427e41c780be0d0c28282bd000a25ec46283a705e60a642ce801f0102071c0e485eb0bfe14b41e782ad07b22c5478c8c3f10a2075e7be84f30da907260408a19003e1a446658013003e1a4428b8b5f0c6a1b74669846f0db60904244846b02b2282c11189a6838f28643488f52836314741a1800512f6231414c85b507b230fc7be80d38c423d1202fc01f01021a4402f813501a6050431c81610362065c2fe834d0bfe092a0d8c1610c72024400f81350a3a0c243de895916fe2ebc0a385eb0c02181450a83c50faa304c1cc82790a7e0d340d8804d032637cc25b41b185da08745128d030d8d051e0b086390d2217f4244853f083634ec71c873b05a6064a0a0c0d3026a28640a08197028e17fc3028a15182607240f08012828f050450c81d70d22145c31a81470bc627440ad8a0b00e5050650c86910a3a06c40e38140836321fc0ef41418a3a286434881e9009a))) (q (ReplayFast.packedGroup 6 0x12c20c403f804e18da019c5ab06e2099c30a8416804f0d5c003401f800e007c1a1850505320d4c30d85990b420d5402d83f509f9007e003859506ae05fa00bc73b0ee61e92008c691001f20343ba8bb512f21fe2003c043000d00366098d6500e5001e0038011001a015c00f800f06fa0c1c00b803f00b20dec026805f004e04cc0198063068614142ba85a10a5a2d440238ef10bde24641d7896905ee15c2031cdb71cea255c1e9841d01a9017e18383e70d22147432e8df307ca327202cc30702661a44603823b15f234c41a7844d01f613d465d8298807f04cc2ae82c714f6293455885ef0c1d005e007800d000e004400f80570236005c019802786260a640138a888067007c01983430a0a186c296855d1de230444b7875d103a21a461a40338d92007c6db895912ae2dec20e8033006f0b1c4cb80d11aa900ce03e8b7b17e62ebc1d88111161613641a0862303da06144a240178d22301c57c836d1a6235e2007c0070022015c019800f12fa2f843de805e801f0c0c240803f001e005a019c011000e0c0c0068057003e01640318033006e120201fc3a51aee0b1a01bc01f0d2200dc43182411b6a108401f82bd05a230fa01fc133007e1ef41ae8041058e0c6c1a5817b02922562031c691180e08ec3ae87771432073c79983d3037e1fb406d897d0b2e2f842f587bd079d016602b8011000e003420f8033003e16d428e8c4b01d21a4469d87b90a8602fc06280c71b6a09dc0e781050276120c36f86db067a1d740e0862113ee1fac0698298806725f44bd8be1175e00cc02c8db7068501662f79032806700cc53c4017802e0af201fc00f14f229ec2f7898c802f141427e8b1d0a59001e00f8011001a1a440038017060e01641f2806306f60f9c1a48db5087600fa031c09106122744348910d180e08ec06d8615039a0d3c0de859680b3007c00686910022001c00b88a50612284c825830713a2015c50c80130dba334c61a8517048211ac5058db50a4e01cc0e2815701ce1c9c06480fb067e0e4c1cc8059062625ac14c405980b20d0c2ae87d31aa21ac202ccdb712d6255c5ac82c6802f007c00683090022284c4e88691002e44346038af90c2a1d743bb8a1901b63f3c0e687b90e4e165c2b58c3105e2188406581f900b225f44fb87eb22460c4a02cc8af17c20c8421840078612284c34885ab000e279c6ea85af2122102c07181cf1ef5005e184869114262ccc3dc83771b69004600f800d002e016431f806300da01bc4a9837b05120f94008406f80da007c006801700b20f94668406d803e003402b801700b2018c31f807100be02043de807512b2254c1bd8bf300de01b43938ea7064a0c6c18f82f31f1101be08b89fa80db01d41bd809b022e090407483491fca03e4037806d088a088c363405f8a0a017c15e407582821a443de895716f6301c3ae8c990fd901c628e859b08ce0d947ac40638c7e023c34881890b3e073c08682cb0b1e3e74112805103ce04e47cb80f7031e10ac3394059803e09243488a1900262d3c4fa8e6f163e28d448a801f0d2201643a784451b69016600f84510f49005e34885310b2614ec00b863f0b1606bc0898e1f0d22375404a8798802f09244fa8f1b049227d450c85930a7614c434880bd0186029473b858b0cae282a007c0770f7a268400b8a8c801b015c00f800f001a0d0c282829909ee186c02d86930e76018c2ae86230a52016429685ef18223bc43ae89690e3a22fc24b85cc80b30d0c28282990aba14a4311873b0d26186c1be81b30aea115c02c807109fa10a441083a911e220741ed8bf3119a25f476389970baa1d7471b407187ca024418386930686186c2d581cf02163dec07683c9037201d421b875d00e60f2c30f85eb0a6a12d202cc55d036615d422b85290c461a4c39d85c106fa01643b980131c16093438e84e302ce125c2578501014e068c21483a90ed223c446685d480c71a4c39d85c10686270c256852d1de225bc473807100c6051c2cf8f1f01ae13f2031c5c10ee6004c126871d00d6018c2578f6c80e31a4c39d85251a7630e421a853d00d612d4518405b89ee16741a185870012002c3428b0b12e225a449a8b7b0afe1d8438790a71a8a24e4161849d0b7e1ae40608c2a8047219c3f5400d80ae007c352800d00e2057423b805b0f7a31bc4ac85ef0152008c55f405b82560ec402d89b9158a2a9c3de8c6f12d6255c2fa81ed0146251202dc5450d4a008e3de895712c22f8404b8b7b17d2008c41c87c300b61bac5504097876225644ab8963175e2fcc5bd883309b2317c5858341214e20e432685f310ee15f412e4071801a015c00f86a508f206cc099807115120c945408a7914f617bc3118fb11cea263445683db07ba0422038c1b300e2009c1894071836604cc038835d062e0b1c18d86231cea20841f9812f07b60f7422c86cf0d72030477d40718366025c24d81b30d4a2ac44d487bd0dae1d7c02d404b8a3a16d41b8890f00960db42838ca904d201cc0e88252802f01c44ac400d802e11dc07f8057013e005c006800f026e07640478091003e1ef44ac8baf060e045c1f28b0b06920d3c393823304aa264460d86c681ff04d400640df89920ecc0bb4017803e003400780570286005c1bd808f022e0f941bf40178b3606cc28e863f011e073c08684250ce2163c00b80ff01be) (q (ReplayFast.packedGroup 6 0x1fe37b817a80830004002807500220c4c1d280411cea0b1c17f85ac8083004403a80050626010404d86911a7601cc051865d0f7a255c5bd80910bb2105403f40758022061c1c58011000a020c11f406784ba1f8c3c44011800a019c00880bd010e1ef44ac8baf00ea025c3e84075800a019c3938d9d08420004002807500ce021c05e87590d220bfc0378f1b0a3e024a043c00100ce01d405e808700090306348806e817f022c00040bd8002019c002809b13a201cc07880bd105a00043e98399035628fa05ec001000a019c3938dd5043228fa05aca730dee2aba054c0b51561025600080878eb2272a033c095011a01d403381fe80cb000429890090b26158c24c8611010d00be2fa85f304ba019401740a7800214c43b686990b26194c6198b7917d62d3c236827f0931025603a809502450296000853711ca090450880e11fc9028629980a0812b2dbc00240938f7a024c4ab8b7b0129028e0008691014214fc12082191f2e1c640fb40a18952000204fc0010a7e084c5db40758002001403a88170035026e00086911c91024e3de895916fe2ebc2a690b4811f024c04785bc812f17bc880407d8002382c12b807280eb000428e8005023e020c034807d009a1ef44ac895716fe2ebc5bd80750d221e2c7248d3b1be6197443f8073096e023c1778091026602543e887271b3a1e94210875d0a9a426c55f40958bde2afc54688751561024650a863902a901d600280690f7a25645d7811f012202344b58d2500ea20bc54e40758f7a25645bf807512ae2ebc4178b7b151a2a3c5498d3500620e0a048c06901061a643b6834501221f44393813c812317bc2d1407d8002001404182ff0a3a05c42da83690cba0f9c04781cf18a2042c1e98d29027619c407085eb08c2312c6e589cf011a1d7445385e880d3000404182ff0a3a169c03e804d059201a41ff80891c16156c2b090ef1d721ee436987a4811300042d382ff0a3a016c34e824113ea3c2c50d867112f234da041c00104760d9c1974081800214742d38d0d05fe1a640f2865d0482016c0b3808911fa382c5f590ef144901f6000830905fe107c03e407f8eba30d203ec0ef06d20f9c4b34063879a000202fc0010b5603bc45e8f110ada0dd42088446800b010c002403b9cf6000200fc0010d260bfc28e8525024e1b043d2843504320bbc166811510050016002804100760c4c18b816b000213941db8552800b001401d801f15d62a741d0806300be2afa031c0010646356a00fc0050076007c54a83a1004e2adc02fc5ef18d9009e0008323036601c200fc005004e017c00f87bc80bf000401d800500be2a3413e85ef0101017e000803b064606cc0ec401f87b225644ab896300be2ebc5bd8833105e2ef47558939003e35a42eb84cb1379009e000800500761a9437e84e5004e09f43de83d9074225644b1805f175e20cc790882f177a26a40314027800200ec39d8693181a416a002c03b00fa001454e83a1157e2724575802715e21a140418def159a1ef477d895912be255c4b582f9175e24a420e83ab128a221448680a108b222b465d81a70c6201fc27886d10dda08ba041c47b14b6329c4ac8baf02de2ef2013c00115d6139400b81d8800b01f401d802713722a548128ab70742020c56287bd1f622f7c4ac895712c6017c45c8b7b106600140b64083874226e423d807714a62b94653896b12ae258c02f8b7b106625143f68b151049009e00086eb004e033482d8082804f1bb403e803b002e009c52f904d0aa5009e0008017043e0d9c4968e211fd22edc1dc86c7073202ec63685eb0729005e000851d0d261cec0138525024e0514360843500e60864072853f03e223f4009879b002d020e58d855281031f6c636407d800200ec0c5832300e101de29c869300dd01d604189a880e3076409f406f99e6000201dc03b00ad01b600085330bfe060c25984ab13b2383a01dc03b008d019617d870a807700ec56d87bd1ffe26d4549895912ae258c02f8baf16f620cc7f1882f1272018e2eb84cb02ed00ee37289b9152a40941d087bd17be25ac4ab896300be00ec5bd883310320fe202fc3d90bb9016e00085a70c5d016623d8059016e18145f540598a72166c5bc858d08961dcc231845f2006045202bc3170dca061a025c0010436084c70582b8808f0e7c575403f86220002017c5f30bea0974414802e806711ac848402f912209d2013c6010e8a138200fc3e113b9001e2fe81ef002500163168dc08003001c00086c900ca001428285d106a60d543ae876d0eea28642d085b709fa002414c8f3307ca335415e4005800e0194000835106ae193c6bd83c302ca1ed4185830704762dbc083912d106a29d458685a50eba33547e787271b3a0232000c00700020a141f581650132203403283571096161c00482bd06aa1a1427e8f6f0aba14a486489691615000600380270a0a04b400f80270aba13dc14c85050686001c1a9861b0b420004025857508ae00cc2968521104200142c380090d0a2c2c4b78969103a249c3238b7b19862f9417a81dd127100162968575000a23c420981ad02f100162ce8343000a00bc0d682bc806700cc02d85330bfe04c2019c73b0d26279c4f586c102ce038c10e8f4e8003009c282800706a6168400f84f70002133401982a0804f001c1e18027003e2a040038d7b007e) (ReplayFast.packedGroup 6 0x24c49c881e81eb03d455b40f1808e05b400240eb808e009c075400d800a03fc07c800c81d7021c0028147027e1ecc02ec69501760172070cd5b15d5036e0b7810702c603ac09840b78d2a3502013c027008d01d6299819880af03c40ae8c130285011e02b80e10cb201d4023828507d617bc4eb404780ea015c070865921f2021c02387bd12b2255c4b08baf16f610745f48fd7006a02344e98c8312d617ac05b86090a4237940a780db0dca2b741d9889681b7015c03a87bd12ae2dec02380e10cb225645d7803513a617ac87c8087011a320c05b86090a4210740a7896117d23f5c06d4035810e1ef44b08be91fae25645d78b7f000a1bf401485ef006a397c7908c8303161324357829d02ed0106020801280eb021c03a40e1a1f23cbc00280d30266067201bc95716f610741898005018200dc06fc10502520f942c2405d831203e4609817901c100ae01580df157100ae175805d128a00aa085c1411e3503063488105018214fc0738241028232cc4d381a30dba03e4698839081cb02fc348876d0f16149426a86da81bf17bc7908c8301be397a064c1050a720e7448d8695102a058c06480e5182603840c2810b0bb6423c32240e182da06346208394803b1cec00e406b81c2063c2218c1301e204aa00ec69300ee30e429e806b003a06440908a30833306642b5418b8a4613e20bec10509ad0536082908f00aa178a07ec53301a605fc61c814d0c0e044a076c005020a062c34c808702fa0a0c12081fb078203f40768910834f101c38741a58a7218cc05285fd1022286416b81a08003000473b417f8a6601bc67081750d36058c20640859246164c29d814502fe012c11a869d05ae311c10882631386382c3ca87970cdd001e00280070109068e0b08f2506f23f04230816283171a642988ce102f9031605b8454805300a40628a1501fe09ec8404085820a14cc042802902264204246818a833b382c03d4007800e00120ccc6070c1604ac075807280030a440004197924200020c8cee50001063e0ce8000831b445c000418b870e00020c4ce21000106164b28000830707d40004181834a00020b8c171000105fe24c800082fb26cc000417989ca00020bacb2f000105ce50f800082df06ac000416d89f600020b5c1eb0001059e2a48000824f049c000416586b600020aec84d00010556469800081cb0394000414d8b7200020a4c5370001051e3a38000828b30cc0004143988a00020a0c759000104fe7f48000827b43bc000413b9d72000209cc855000104de2518000826b42bc0004133a17a0002098cfd1000104be8298000825b3c44000412b9fbe000208dcf5d000104567b1800082272c3c00041119dea000201fc03f1089043e01f82fc81e303c400040ef81de0002086c2ff0001042e1948000821300fc104410786660002082c301000103fe1dd800081f30ef400040f786560002076c327000103ae110800081cf086400040e384360002070c21f00010376109800081a70d9c00040bd86d20002043c00101a600141808087015e01c4000869106020da41fb8e150e9e02f420540398072000206dcb7b158a2adc5728521179e060201cc0390a7e3222057c00106e602ba06bc0010e761a4c2e081270c81035653186ed156d034e043800501a300040cc8d3b07ed033600085ff0a663c42043c087019a048a03ec001180622f415783bd00f90336002808701863cba063c72703260232061c0c30001031601c853f0629030e0b8865d017b0f9462840b1925a000200cc51b0ce1001e0008301215e00a401c8a150a7e006400384ab13c5029631984e6810f00044968086814700041b98d791eba05c419f408f8bfa28641004039800200a401c408780020dcc002830121f235e411d8171185901460008213044d00e61418da70d422c3c39f8338800b010c002403381460002002c001007200141a882ff011e025c84f8171010e026c2a580a500a200cc6778485067e073c0e580dd182601cc07084391b3900ce000854b05fe1ddc70b8c3500660d22052c0010a9605c428e85b50cba312c0e780a38216038409d4087800a0d4401c808f012e427c04382cf024600040b882ff06a214742da887f0cba0f9c67781cf021606fc1e9813b0ce203842f584610db6372c3ae83d5114d025e00082ff010608ec7b18f5d1c2e30b40dd88b702e234b2047c00105fe00e400283510076427c6d782d911ca385c69482410a7a043c5d980a4807716a40004039800a00ec167808700020014047909f05fe0d4479781f300e21bb42a58e490a3a16d469d8a5f00e600e407581d10322037433890910c4235043938cc0811f0d84535405f80020bfc07788bd180616ac198896706ea0abc1e881e71e9e01cc02f853303a214741a38671011e34a201dc00105fe00141a880a30162024c37286eb070a147404b803b1c42139410f8fe906ea30747ec818d00e6366411b82ed223e385c3c640b1800200141a8892d21f2000417f80af833200ea051c00105fe00140f5832300e9025e1b18a5081270d8c529407b800202bc2d3862f186608cc109807b05da0982045c001015e0bfc2c98b791866012c196820d05da098411982370609021e1b0817a80eb0d8c0588a5280ab18d42844041800201545c940118a2a1dc43d24005800a0a3403a80410002004417380050116)))) (q (q (ReplayFast.packedGroup 6 0xbc1e983e30fda344c453805512f6125c2f5810109121ecc29f815b01ce269a017c1131772056c05d812f00e500b628e874f0c0210fc05b8191023227a40d04025800a005c00884f700d61684115844100ae01d200bc005002213dc15e802702f2168400b822a8043001415e801109ee009c00286930e7605e4606819e8033004400c80290192004400c806b0041006600282bd004e01dc008c00509ee13340178007001a001400884cd0032157414c80250c4614b42f784f7125e15d4016837d0cfa00d4608899700460ecc1da897d12f61ccc325881d0c8e23344388e990166052c05884d2806b001400384cd0032157414c8025002214b42f784f706de1b346aa4011800a001c00680190aba0a6401286230a5200b427b84cd0cfa151401a85870012002c0088d451b4a17d42f9897d12f6247c5d78931035200c402987110e1e018444181e3093a235421786e902121ada01ac005099a00bc00281351c161b9c2ba805100b5009600284f7099a00bc002800709ee0a642668019004a00b401485870012002c2ae852d0a42041433e803509fa2d4441080390d7a0adc1ed803700aa24e44538d130a7e25ec2f5849701ba2ebc24487d301760e640834039800a001c2968521104200242c384cd0cfa234401c804113a625bc4b888e7126a069c6494041800e00342fb85f908fd00e600380050012161c266867d00620ecc4b8896907ae24d45bd828f0e1e351425f8044806f001c15b83db00aa00da012c00509ee1334017800509ee13342ff800501a601ec1504019800a133427b802f000a00e401684f7004a164c29881450096034c081813318ce04440e98e0b13860062012c0250b360414069810318ce0102012c005004a133201cc00509ee13340aa802e806f24e4080897a805b001427b84cd005a00be37485a0805b001400384f7099a00bc01a80370a5a0af401380d3013e00e42ae80470c4201641f4804f005a17ac66e402d81a607bc2f085e3096600b402490a300250166002851d00b217ac50a83cf0e820bb4651405981a6027c08681ef0bc2178c259802d009203cc009404981a606dc16a815e808f001c002800d0aba13dc33e8299187e330465f897d0e6a1ccc2fc881d0c8e097472782fb05f2054201cc00501a600d401784f7099a00dc04f82bd004e0a642b78059009e060c01c80470bd628541e7874101c60bb43ae87670ed2097c16e8841046e264c0ca83f0808f016431980a50336178c259815917d500e6002800709ee13340178037057a009c02c8299198232fc3938250806f001c002852d05320af41d0867d0ab217bc2918f2105f60be41e78cbf12de1d9c3b4862911ce3c8c3e04035800a13dc00284cd01620a82017c00d000e001415e80270dfa0a641ec83a109ee133433e8035006e15743118f351aee330465f82f912fa25ec39a85eb01a6207445c807b05be00ba01bc0d3011500d600282bd004e00ac14c84f70bfe00d4069807a806b001401a855d0a8a13342ba80370c4201b201bc007001a0f641d08c3f1982047465f40358bfe164c062402b81de05940b585ab025a3d3c0748569009205ca013c005000e0a64004800b19a9009600282a08023001400382990b0e002c663400d800a1672003c343000b001404c8087000e0c7c1b1800d0022009401b87bc804b001c0068005061201ac03f82e680230034003823f030e1bc404182e6800f0044006809b004a021c00386c9000a0394060909f01321ef44ac8b7f175e009c05a80df00561f443938d9d038a10840ca8e5f015100ae0438007213e00443de896117d23f5c4ab8b7b12b22ebc5bf80250d4a17d4015402780220034002809b0d22041469d865d022601cc1f28152804b0014082800d00222744089805702de0492008c0070246021c008808d004a168c84f896b13ae0e642f585ef001a0014013869d02fa058432e4027801a001429f85fd029a197434d8162804b001c043909f0022048c026800d0b4e0ffc04485eb13ad00460038087004a168c84f8034800f001c05f800c800f001404c800d000e004402380830b66009c2f780388023011c008802706c6275c2f58005001a069404381050236034c08a823b011e06ec687875a808f2dbc006403986c6275a013c08704da2942003c00700220014082800d010e013c0428025011a02e408d811500c603ec1e98399120a25ac1b18a4c804b03b4006401181060032003c00d000a001c07e400d800a02640238005001a0c5c37686eb02f605b4173400d804e011c35280870126427c03880d5001a148c2f7801101c21ef46308c6d12b2255c01283b516fe2ebc5bd802a8023001434981270e7634ec6a085c10d820bbc089807301ce00440ab801307ca2ee2006c093004e021c84f8047001a00e400280d500e2011c08287bd12b22dfc5d787d50fa20e6439380b701b6021c0028105019602ec2aa81970842059a01cc0390009003600280d500e2021c84f8047020a17ac01487bd12b22dfc075800d020e05bc0cb815b02c6304c05b400d8a3a021c0268005022603fc006874f1952039c05b90830cbe0682075c087000a00a408280cb017603ac0a681970a3e37240b340eb81ee0032049c0eb004e03c407a85ef0a46011c0a08087009e05e40028105028e04fc06990a30cf6032c05d8137122e31844bd83d31a66) (q (ReplayFast.packedGroup 5 0x4c4b7897112d220744398935179e15cc2bb87e90006078c3884021800a001c0068001050a0a6400c801d0aba13f4296852116a200542d0835f002e007c3dd80090b0e13340108023004a25bc4ba88e71066314c04e82e504b90096003800d0062076c01e825c8047001429688250fda25f448f88e710e61adc2a880ab03fa00fa010c005002e1eec0048019003a00542d084fd050a0a64000852d0aba14845a884cd07b6004c4b78969123e239c5e786b719261af4101804080270014003800d07a6000414282990016006400e855d09fa14b42908b51002a16841af8017003e0af40048587099a00c43e989d3007a20fc1cc85eb09c624445dc8705091a068c1218012803f0014003800d0012161c2968521099a0b141ec8cd512de25c44b489750ec6239c14f8b7b1066314c04e8066802f001400c801d002a168400584cd068a08a200ac2850016020c11d801701a600540278265142a023a00ec005001609142ba8285099a06d4002800b0236045401d811700f2198a00cc005003215d414284cd036a002c05180168033001c00282850532002c20f80c700230014003800b021a16d405e817101860f9c32e82bd039e00cc66a84611885000600580010d220c24509806e8003010c002800b099a00442ba8299003a00042ae81b50236177c08a40018022002c00e8019020a029c0004011800a001c00e8019020a0a6400884cd0016020c06c851d0b4e0204026855d07fe12542c38623011217ac7058561198e04f409d8ca2800314c403280010f72184479b401d8016006429980a113ca33840bf81750d36181c3058163027201ca00cc005099a005c2d0800b00d208a200bc00b01a600ec04b40118086001426680110b42005c002807d0451005e008800b017a060402f4011800a001c0058165019a00ac0b5812d00121eec17880e90bd60754139400b8086001400384f70532004400b8019003e14b4005855d0c46008400281790b4208ac003800d02f21a4c37e86230bde148c352851d1a76049c06b80730eba05a4608899700460ecc4bd8177119a130c2e6400b800a001c00b801f0a5a17bc00c837d053213dc00e85870012002c34280231906229c18786290c4e25bc4b883d307b6239c49a81490cc21c4427e81e3021e033c78f401d8032007400840218012002c011401f800a006400884f700d608b42d04019800a001c00b8011053213dc15e80210a5a17bc1e78027197e1d7439d81790c4616842ae801f0455005e002801109ee005c01280190aea219408280af027e093c02e81468033001400380110032005c01280290b0e002414c800b09ee1a140b680d1005a) (ReplayFast.packedGroup 3 0x15740058083000214b42f787d112de239c40e8c930842147400d811910d20a62009c11f001500360038005001602b45b785a1018e09ba001c005003a006400a85a104de0014003800d002e161c00c84fd003a00542d0835f050a0a64000852d0aba14845a884cd004210b4001801312de25a44ba88e716f620cc62987ed05ca1432009c005000e000414282990016006400e855d09fa14b42908b51002a16841af8017003e0af428e802108420464232866308c200243e989d3073217ac5dc87050675000e0028019003a005428e80210842046422684cd000214b421380170f7600242c3855d0a420a1427e829907b6))) (q (ReplayFast.packedGroup 2 0x44006801300120052008c0010022000c04a800a8027000c005873b02f2064a008c0050006002c04d86911a7601cc14c8001017e039432e887f0012024400884151a0601343e2400d8002002c0018013021a042a001c007000a000429680030bde003400b83e91f7e397a00bc00d0006004c00ac007000a) (q (ReplayFast.packedGroup 1 0x1400380030016026c34880010a5a0a64006855d0a4200442f78623197e0af4004814110921fbc4cb83d30eba03942938c35129211344464009800a) (ReplayFast.packedGroup 0 0x2c0018691001e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3263 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3974,Z856,Z856⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2357 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4057,Z1045,Z1045⟩,Z1827,(R u57 Z2496 57)⟩,⟨⟨(R Z495 u27 27),Z3739,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2703⟩,⟨⟨(R u70 Z664 70),Z3885,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,Z2203,Z2844⟩⟩,⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z889,Z3994,Z889,Z889⟩,Z1693,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3548,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R Z551 u44 44),Z3780,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1293 u58 58),(R u57 Z2067 57),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2257,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z939 91),Z4014,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1733,(R u112 Z2416 112)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4123,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1914 6),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,(R u91 Z1356 91),(R u121 Z2109 121),(R u120 Z2783 120)⟩,⟨⟨Z735,Z3933,Z735,Z735⟩,Z1516,Z2280,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3432,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u116 116),Z4036,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1775,(R u112 Z2468 112)⟩,⟨⟨Z450,Z3689,Z450,Z450⟩,⟨Z1163,Z4151,Z1163,Z1163⟩,Z1952,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,(R u32 Z1393 32),Z2161,Z2818⟩,⟨⟨(R u1 Z806 1),Z3952,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R Z2323 u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3295 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3978,Z866,Z866⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4062,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2004 71),Z2710⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),(R Z2217 u123 123),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3998,Z897,Z897⟩,Z1704,Z2398⟩,⟨⟨(R u1 Z373 1),Z3559,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,Z2547⟩,⟨⟨Z558,Z3789,Z558,Z558⟩,Z1307,(R u57 Z2076 57),Z2758⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R u112 Z2261 112),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨(R u52 Z958 52),Z4020,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1744,Z2421⟩,⟨⟨Z417,Z3617,Z417,Z417⟩,⟨(R u7 Z1130 7),Z4129,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨Z599,Z3833,Z599,Z599⟩,(R (R u91 Z1371 91) u123 123),Z2124,Z2787⟩,⟨⟨(R Z761 u48 48),Z3937,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1528 u96 96),Z2291,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1003 u116 116),Z4041,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1783,(R u112 Z2475 112)⟩,⟨⟨Z457,Z3712,Z457,Z457⟩,⟨(R u120 Z1193 120),Z4156,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1971 7),(R u52 Z2651 52)⟩,⟨⟨Z633,Z3873,Z633,Z633⟩,(R u91 Z1404 91),(R Z2167 u122 122),Z2824⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,(R Z2328 u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3302 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3982,Z872,Z872⟩,(R u65 Z1675 65),(R u112 Z2366 112)⟩,⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z4081,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1849 u116 116),(R u121 Z2516 121)⟩,⟨⟨(R u91 Z512 91),Z3754,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1269,Z2038,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2222 u123 123),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4004,Z925,Z925⟩,Z1716,(R Z2406 u48 48)⟩,⟨⟨(R u1 Z382 1),Z3568,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4113,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,(R u52 Z2554 52)⟩,⟨⟨Z567,Z3803,Z567,Z567⟩,(R Z1319 u122 122),(R u121 Z2093 121),Z2762⟩,⟨⟨(R u71 Z720 71),Z3921,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z972,Z4025,Z972,Z972⟩,Z1749,Z2427⟩,⟨⟨Z431,Z3627,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4134,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨Z607,Z3840,Z607,Z607⟩,Z1375,(R (R Z2141 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u112 Z778 112),Z3942,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1533 u96 96),(R Z2300 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4046,Z1022,Z1022⟩,Z1794,(R u112 Z2483 112)⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,⟨Z1216,Z4161,Z1216,Z1216⟩,(R u7 Z1977 7),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z642 6),Z3877,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1411 91),Z2183,(R u120 Z2835 120)⟩,⟨⟨(R u65 Z832 65),Z3962,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1584 u96 96),Z2336,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3988,Z880,Z880⟩,(R u65 Z1682 65),(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3524,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,(R u121 Z2525 121)⟩,⟨⟨Z522,Z3774,Z522,Z522⟩,Z1275,(R u112 Z2048 112),Z2730⟩,⟨⟨(R u7 Z691 7),Z3905,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2253,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4010,Z931,Z931⟩,Z1725,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4118,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1902 u69 69),Z2573⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,(R u91 Z1350 91),(R u121 Z2102 121),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2269,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3417,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z988,Z4030,Z988,Z988⟩,Z1760,(R u112 Z2464 112)⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4139,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨Z613,Z3859,Z613,Z613⟩,Z1389,Z2147,Z2797⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),Z2307,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4052,Z1035,Z1035⟩,Z1799,(R u112 Z2487 112)⟩,⟨⟨Z473,Z3724,Z473,Z473⟩,(R u57 Z1234 57),(R u71 Z1991 71),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R (R Z2195 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,(R (R u32 Z1609 32) u64 64),Z2348,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3291,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3975,Z858,Z858⟩,Z1640,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4058,Z1048,Z1048⟩,Z1829,(R u57 Z2497 57)⟩,⟨⟨(R Z500 u27 27),Z3741,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2704⟩,⟨⟨(R u70 Z667 70),Z3886,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2209,Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3995,Z892,Z892⟩,Z1695,Z2394⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),Z2537⟩,⟨⟨(R Z552 u44 44),Z3784,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1294 u58 58),(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2258,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z942 91),Z4015,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1736,(R u112 Z2418 112)⟩,⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z4125,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,(R u91 Z1360 91),Z2112,Z2784⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,Z1517,Z2283,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3433,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1000 u116 116),Z4037,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1777,(R u112 Z2469 112)⟩,⟨⟨Z451,Z3707,Z451,Z451⟩,⟨(R u32 Z1168 32),Z4152,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1958,(R Z2646 u123 123)⟩,⟨⟨Z625,Z3864,Z625,Z625⟩,(R u32 Z1394 32),(R Z2164 u122 122),Z2820⟩,⟨⟨(R u1 Z809 1),Z3955,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1571 91),(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3296 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3979,Z868,Z868⟩,Z1661,Z2362⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,(R Z1846 u116 116),(R u57 Z2505 57)⟩,⟨⟨(R u91 Z506 91),Z3749,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1258 91) 121),Z2005,Z2712⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R Z2219 u123 123),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4001,Z898,Z898⟩,Z1707,Z2399⟩,⟨⟨(R u1 Z376 1),Z3563,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4110,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,Z2548⟩,⟨⟨Z561,Z3793,Z561,Z561⟩,Z1312,(R u57 Z2078 57),Z2759⟩,⟨⟨Z709,Z3918,Z709,Z709⟩,Z1491,(R u112 Z2262 112),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨(R u52 Z960 52),Z4021,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1745,Z2422⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),(R u52 Z2595 52)⟩,⟨⟨(R Z601 u5 5),Z3835,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1372 91) u123 123),Z2135,Z2788⟩,⟨⟨Z766,Z3938,Z766,Z766⟩,(R Z1529 u96 96),Z2294,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1784,(R u112 Z2477 112)⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨(R u120 Z1196 120),Z4157,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1973 7),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z635 6),Z3874,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),(R Z2168 u122 122),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z826 65),Z3959,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 (R u112 Z3304 112) 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3983,Z873,Z873⟩,(R u65 Z1676 65),(R u112 Z2367 112)⟩,⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1850 u116 116),(R u121 Z2519 121)⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,Z1270,(R u112 Z2042 112),(R Z2724 u61 61)⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,(R Z1478 u125 125),(R u112 Z2250 112),(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨(R u91 Z926 91),Z4005,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1721,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z385 1),Z3569,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4114,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,(R u52 Z2557 52)⟩,⟨⟨Z569,Z3805,Z569,Z569⟩,(R Z1320 u122 122),(R u121 Z2096 121),Z2770⟩,⟨⟨(R u71 Z721 71),Z3922,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1496 32),(R u112 Z2266 112),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3408,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4026,Z978,Z978⟩,Z1751,Z2434⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2632⟩,⟨⟨Z609,Z3841,Z609,Z609⟩,(R u32 Z1386 32),(R Z2142 u58 58),(R u120 Z2793 120)⟩,⟨⟨(R Z786 u96 96),Z3943,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1534,(R Z2301 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3456,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4047,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1795,(R u112 Z2484 112)⟩,⟨⟨Z468,Z3719,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z644 6),Z3878,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R Z2191 u44 44) u59 59),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z834 65),Z3965,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1588 32),Z2337,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3991,Z882,Z882⟩,(R u65 Z1684 65),Z2372⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3531,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,(R u121 Z2528 121)⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,Z1277,(R u120 (R u112 Z2051 112) 120),Z2745⟩,⟨⟨(R u7 Z694 7),Z3906,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1482 32),(R u112 Z2254 112),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z933 91),Z4011,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1727,(R u112 Z2413 112)⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1903 u69 69),Z2577⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,(R u91 Z1351 91),(R u121 Z2104 121),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2273,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3422,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z4031,Z989,Z989⟩,Z1763,(R u112 Z2465 112)⟩,⟨⟨Z442,Z3663,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4147,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,Z1390,Z2148,Z2804⟩,⟨⟨(R u1 Z800 1),Z3947,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1543 32),Z2309,Z3204⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3472,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,(R u52 Z1802 52),Z2488⟩,⟨⟨Z474,Z3733,Z474,Z474⟩,(R u57 Z1235 57),(R u71 Z1993 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u6 Z653 6),Z3882,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1427 u96 96),(R Z2196 u59 59),(R u120 Z2840 120)⟩,⟨⟨Z847,Z3969,Z847,Z847⟩,(R (R u32 Z1610 32) u64 64),(R Z2351 u48 48),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3292 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3976,Z860,Z860⟩,(R u1 Z1644 1),(R u112 Z2359 112)⟩,⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1832,(R u57 Z2499 57)⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2706⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2211,Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3996,Z894,Z894⟩,Z1698,Z2395⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3553,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4106,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1881,Z2541⟩,⟨⟨(R Z553 u44 44),Z3786,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1295 u58 58),(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2259,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨Z947,Z4016,Z947,Z947⟩,Z1741,Z2419⟩,⟨⟨(R u65 Z409 65),Z3615,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z4126,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),(R Z2592 u122 122)⟩,⟨⟨Z590,Z3825,Z590,Z590⟩,(R u91 Z1365 91),Z2117,Z2785⟩,⟨⟨(R u32 Z745 32),Z3935,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1525,Z2287,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3434,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u116 116),Z4038,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1778,(R u112 Z2472 112)⟩,⟨⟨Z453,Z3708,Z453,Z453⟩,⟨(R u32 Z1174 32),Z4153,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),(R u52 Z2649 52)⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2165,Z2821⟩,⟨⟨(R u1 Z811 1),Z3956,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1572 91),(R Z2326 u125 125),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u112 Z3298 112) 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3980,Z870,Z870⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z4079,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨Z507,Z3750,Z507,Z507⟩,(R u121 Z1260 121),Z2011,Z2719⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R Z2220 u123 123),Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z4002,Z902,Z902⟩,Z1710,Z2401⟩,⟨⟨(R u1 Z377 1),Z3564,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1889,Z2551⟩,⟨⟨Z562,Z3795,Z562,Z562⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z2760⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2263,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨(R u52 Z964 52),Z4022,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1746,Z2424⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4131,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),(R u52 Z2600 52)⟩,⟨⟨(R Z602 u5 5),Z3837,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2138 u44 44) u58 58),(R u120 Z2790 120)⟩,⟨⟨(R u112 Z769 112),Z3940,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1530 u96 96),(R Z2297 u61 61),Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1786,(R u112 Z2478 112)⟩,⟨⟨Z460,Z3715,Z460,Z460⟩,⟨(R u120 Z1202 120),Z4159,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1974 7),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z638 6),Z3875,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),(R Z2169 u122 122),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z828 65),Z3960,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1578 91),Z2334,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 (R u112 Z3307 112) 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3984,Z875,Z875⟩,(R u65 Z1679 65),(R u112 Z2368 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1851 u116 116),(R u121 Z2522 121)⟩,⟨⟨(R u91 Z516 91),Z3757,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1271,(R u120 Z2043 120),(R Z2725 u61 61)⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,(R Z1479 u125 125),Z2251,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4006,Z928,Z928⟩,Z1722,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z386 1),Z3570,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4116,Z1105,Z1105⟩,(R Z1900 u69 69),Z2560⟩,⟨⟨Z570,Z3806,Z570,Z570⟩,(R Z1321 u122 122),(R u121 Z2098 121),Z2771⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1497 32),(R u112 Z2267 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4027,Z979,Z979⟩,Z1752,(R u112 Z2462 112)⟩,⟨⟨Z434,Z3641,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4137,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2633⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,(R u32 Z1387 32),(R (R Z2143 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,(R u32 Z1536 32),(R Z2302 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3467,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1797,(R u112 Z2485 112)⟩,⟨⟨Z469,Z3721,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,(R u52 Z2663 52)⟩,⟨⟨(R u6 Z648 6),Z3879,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,(R (R Z2193 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1590 32),Z2339,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3992,Z884,Z884⟩,(R u65 Z1685 65),Z2374⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,(R u121 Z2529 121)⟩,⟨⟨Z528,Z3776,Z528,Z528⟩,(R Z1291 u58 58),(R u120 (R u112 Z2054 112) 120),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3907,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1483 32),(R u112 Z2255 112),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z4012,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1730,(R u112 Z2414 112)⟩,⟨⟨(R u65 Z402 65),Z3595,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1905,Z2586⟩,⟨⟨Z577,Z3817,Z577,Z577⟩,(R u91 Z1353 91),(R u121 Z2106 121),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2276,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4032,Z994,Z994⟩,Z1773,(R u112 Z2466 112)⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4148,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1391,Z2156,Z2806⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),Z2315,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R Z1821 u44 44),(R u57 Z2490 57)⟩,⟨⟨Z478,Z3735,Z478,Z478⟩,(R Z1237 u27 27),(R u71 Z1994 71),Z2700⟩,⟨⟨Z656,Z3883,Z656,Z656⟩,Z1428,Z2198,(R u120 Z2841 120)⟩,⟨⟨Z849,Z3970,Z849,Z849⟩,(R (R u32 Z1611 32) u64 64),(R Z2353 u48 48),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u112 Z3293 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3977,Z863,Z863⟩,(R u1 Z1647 1),Z2360⟩,⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1834,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z503 91),Z3743,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2003 71),Z2707⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),Z2214,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3997,Z896,Z896⟩,Z1701,Z2396⟩,⟨⟨Z368,Z3555,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,(R u52 Z2545 52)⟩,⟨⟨Z554,Z3787,Z554,Z554⟩,Z1306,(R u57 Z2074 57),Z2753⟩,⟨⟨(R u7 Z704 7),Z3916,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,(R u112 Z2260 112),(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨Z951,Z4018,Z951,Z951⟩,Z1742,Z2420⟩,⟨⟨(R u65 Z412 65),Z3616,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4127,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1923 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z596,Z3830,Z596,Z596⟩,(R (R u91 Z1370 91) u123 123),Z2122,Z2786⟩,⟨⟨(R u32 Z751 32),Z3936,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1526,Z2289,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1002 u116 116),Z4039,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1780,(R u112 Z2473 112)⟩,⟨⟨Z454,Z3710,Z454,Z454⟩,⟨(R Z1186 u56 56),Z4155,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1968 7),(R u52 Z2650 52)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1403 91),(R Z2166 u122 122),Z2823⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1573 91),(R Z2327 u125 125),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3301 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,Z3981,Z871,Z871⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z4080,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1848 u116 116),Z2511⟩,⟨⟨(R u91 Z510 91),Z3752,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R (R Z2035 u48 48) u56 56),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),(R Z2221 u123 123),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u27 27),Z4003,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1715,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z379 1),Z3566,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1890,(R u52 Z2553 52)⟩,⟨⟨Z563,Z3801,Z563,Z563⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z2761⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2264,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨(R u52 Z970 52),Z4023,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1748,Z2425⟩,⟨⟨Z425,Z3623,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4133,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2606⟩,⟨⟨(R Z605 u5 5),Z3839,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2140 u44 44) u58 58),(R u120 Z2791 120)⟩,⟨⟨(R u112 Z772 112),Z3941,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1531 u96 96),(R Z2299 u61 61),Z3178⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4045,Z1019,Z1019⟩,Z1789,(R u112 Z2482 112)⟩,⟨⟨Z463,Z3716,Z463,Z463⟩,⟨(R Z1210 u96 96),Z4160,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1976 7),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z641 6),Z3876,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1410 91),Z2170,(R u120 Z2834 120)⟩,⟨⟨(R u65 Z830 65),Z3961,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1579 91),Z2335,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3987,Z878,Z878⟩,(R u65 Z1681 65),(R u112 Z2369 112)⟩,⟨⟨Z315,Z3522,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4085,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,(R u121 Z2523 121)⟩,⟨⟨(R u91 Z519 91),Z3763,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1272,(R u120 (R u112 Z2045 112) 120),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),Z2252,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z929 91),Z4009,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1724,(R u112 Z2411 112)⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨Z1110,Z4117,Z1110,Z1110⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R u91 Z1349 91),(R u121 Z2100 121),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R u112 Z2268 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3415,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z983,Z4029,Z983,Z983⟩,Z1754,(R u112 Z2463 112)⟩,⟨⟨Z437,Z3656,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),Z2636⟩,⟨⟨Z612,Z3858,Z612,Z612⟩,(R u32 Z1388 32),Z2145,Z2796⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),Z2303,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,Z1798,(R u112 Z2486 112)⟩,⟨⟨Z472,Z3722,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),(R u52 Z2667 52)⟩,⟨⟨(R u6 Z650 6),Z3880,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R (R Z2194 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨Z840,Z3967,Z840,Z840⟩,(R u32 Z1601 32),Z2346,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3993,Z886,Z886⟩,Z1687,Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4102,Z1079,Z1079⟩,(R Z1874 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R Z550 u44 44),Z3778,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),Z2064,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3908,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1484 32),(R u112 Z2256 112),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4013,Z937,Z937⟩,Z1731,(R u112 Z2415 112)⟩,⟨⟨(R u65 Z403 65),Z3596,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1912 6),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z578,Z3818,Z578,Z578⟩,(R u91 Z1354 91),(R u121 Z2107 121),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2278,Z3097⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4034,Z998,Z998⟩,Z1774,(R u112 Z2467 112)⟩,⟨⟨Z448,Z3682,Z448,Z448⟩,⟨Z1158,Z4150,Z1158,Z1158⟩,(R u70 Z1951 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,(R u32 Z1392 32),Z2158,Z2817⟩,⟨⟨(R u1 Z804 1),Z3951,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2317,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4056,Z1043,Z1043⟩,Z1826,(R u57 Z2493 57)⟩,⟨⟨Z481,Z3737,Z481,Z481⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1997 71),Z2701⟩,⟨⟨(R u70 Z661 70),Z3884,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,Z2201,Z2843⟩,⟨⟨Z854,Z3973,Z854,Z854⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2356 112),(R Z3261 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
