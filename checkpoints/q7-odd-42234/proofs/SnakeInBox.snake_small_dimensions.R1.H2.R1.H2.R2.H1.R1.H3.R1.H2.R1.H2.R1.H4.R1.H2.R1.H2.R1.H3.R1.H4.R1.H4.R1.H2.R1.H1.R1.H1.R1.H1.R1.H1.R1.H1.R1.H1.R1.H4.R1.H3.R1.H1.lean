import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260687) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 1597507) (lf 140202699579599)) (node (node (lf 810733705035423890) (lf 1245208) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 1044953874766020804) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 16174948557) (lf 139104127590605)) (node (lf 29139809902627) (lf 12685107373) (lf 14564384921) (lf 140754200363192))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (lf 12550791339) (lf 46734412128323) (lf 15369789603)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 14698537163) (lf 136905372803301)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 14698602707) (lf 16175194287)) (node (lf 125906229469349) (lf 34638576148527) (lf 122610379350227) (lf 140754468700348))) (node (node (node (lf 5570224147) (lf 3227973) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 1630279) (lf 128108474425541)) (node (node (lf 252219172996677640) (lf 1490998) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538661834773) (lf 14832771277) (lf 15906463915)) (node (lf 10805829783) (lf 136901614182553) (lf 121510330785941) (lf 508967238281003056)) (node (lf 10847144907794660253730) (lf 17114325167) (lf 51133398294557) (lf 1153061708313116862))) (node (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 1035945575865442498) (lf 468430992672604198)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 14027448523) (lf 68726792429645)) (node (lf 2617548835) (lf 855787295844221098) (lf 47834259308566) (lf 9445818464107210014896)) (node (lf 1035927981531652258) (lf 12819243169) (lf 1135028616763637916) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 5570617411) (lf 1144036915530088606)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 1044953874766020744) (lf 66527500738601)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 6107603027) (lf 69826572574823)) (node (lf 55528894308389) (lf 103916399665309) (lf 136903762026649) (lf 1153058409375531192))) (node (node (node (lf 148439304618014) (lf 3244331) (lf 148439304618014) (lf 148439304618014)) (lf 3020251173) (lf 1459221259950268482) (lf 1859779)) (node (node (lf 100615985488019) (lf 116560312827956) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 5167996997) (lf 136904835899561)) (node (node (lf 12684861589) (lf 138553901154406) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 14698569875) (lf 140203907735759)) (node (lf 1026919682362613922) (lf 69823216705567) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 12013707411) (lf 3227975) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 1468229558850871362) (lf 128108474179749)) (node (node (lf 119307280507029) (lf 136351656640566) (lf 119307280507029) (lf 119307280507029)) (lf 252230719546621972) (lf 15906611405) (lf 15235375275)) (node (lf 12819095707) (lf 279256166205636650) (lf 990910679573217476) (lf 132507192107185)) (node (lf 127004935774371) (lf 140200551866551) (lf 68725718556701) (lf 141304358969585))) (node (node (node (lf 10182836931263069331474) (lf 3309935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226795) (lf 14564335815) (lf 128108608413863)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252231819058266134) (lf 13893198023) (lf 16980517101)) (node (lf 3615787041520735256611) (lf 855786745484361882) (lf 122609976631495) (lf 9445818463007429755056)) (node (lf 3837174995301750308872) (lf 17248526521) (lf 69825364451415) (lf 3350935)))) (node (node (node (node (lf 17716936713) (lf 3162395) (lf 17716936713) (lf 17716936713)) (lf 1342104577880981547) (lf 13624713411) (lf 6913040483)) (node (node (lf 47830836387863) (lf 102265856147496) (lf 47830836387863) (lf 47830836387863)) (lf 16174686381) (lf 113813212455107) (lf 15638257893)) (node (node (lf 4093911069) (lf 1884262) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 5839151171) (lf 69826572574767)) (node (lf 95119098552483) (lf 12685058221) (lf 52233044189259) (lf 8389492796))) (node (node (node (lf 13825851550) (lf 3227961) (lf 13825851550) (lf 13825851550)) (lf 4094009381) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 819742003801809042) (lf 126455917625396) (lf 819742003801809042) (lf 819742003801809042)) (lf 12148170899) (lf 6241755205) (lf 16175145129)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 51132995624981) (lf 16040911023)) (node (lf 30239321546787) (lf 11732696719070832476190) (lf 999920078253867210) (lf 69826371108926))) (node (node (node (lf 14161207443) (lf 3244363) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 15503777987) (lf 1044961022799544484)) (node (node (lf 88520954912905) (lf 117660227125306) (lf 88520954912905) (lf 88520954912905)) (lf 99517816152213) (lf 6376005711) (lf 129757540335786)) (node (lf 14966841503) (lf 105016045559987) (lf 990910679573102740) (lf 141303419347177)) (node (lf 100617059360931) (lf 140200551833759) (lf 121510733455517) (lf 17249050873))) (node (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 15637995657) (lf 8781695141208057757862)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091735) (lf 16040714439) (lf 15906676941)) (node (lf 15235063971) (lf 68723570860085) (lf 999917878962176150) (lf 6577340466)) (node (lf 128104447402149) (lf 17248493729) (lf 69825364418639) (lf 3195149)))) (node (node (node (node (lf 630829) (lf 3211553) (lf 630829) (lf 630829)) (lf 11611234467) (lf 14161600707) (lf 6913024035)) (node (node (lf 10256632915856673923090) (lf 125355600674856) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691421747) (lf 13758980291) (lf 132506789404841)) (node (node (lf 6241624093) (lf 2080894) (lf 6241624093) (lf 6241624093)) (lf 11511308765289750265880) (lf 14430150867) (lf 13503584176538181550126)) (node (lf 125905692565667) (lf 16980091037) (lf 423388948615282714) (lf 141304224522429))) (node (node (node (lf 3422724115) (lf 3309887) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 15369609413) (lf 486445941139456036)) (node (node (lf 963870386419851410) (lf 139650057355316) (lf 963870386419851410) (lf 963870386419851410)) (lf 12550824099) (lf 13758980293) (lf 16040960203)) (node (lf 4228112407) (lf 136901614280857) (lf 50583239802900) (lf 140203773452463)) (node (lf 56628003266595) (lf 17114325179) (lf 999919527894007962) (lf 140203773386943))) (node (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 118211393151171) (lf 61029808365639)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 7449731147) (lf 62129722662989)) (node (lf 10805829785) (lf 105015911276715) (lf 47834326425623) (lf 132507057660081)) (node (lf 819750800968704162) (lf 12819341473) (lf 139103053717661) (lf 3162371))) (node (node (node (lf 99516339658901) (lf 102264782405656) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 14564237449) (lf 62129454243941)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 184723389923404) (lf 132507057823949)) (node (lf 12013887651) (lf 68723570810909) (lf 14564384981) (lf 15168323762)) (node (lf 97318121808009) (lf 1153025970829459616) (lf 140202699612375) (lf 3326221))))) (node (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (lf 8560118009301034123428) (lf 4765294659) (lf 140202699579551)) (node (node (lf 954848893111279762) (lf 125354526933016) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702701) (lf 972891882010476680) (lf 66527500754985)) (node (node (lf 981886983952629915) (lf 1785946) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 131955422773452) (lf 139104127590573)) (node (lf 55528894275619) (lf 12685107357) (lf 136903762043033) (lf 140754200232120))) (node (node (node (lf 13691617436) (lf 3227943) (lf 13691617436) (lf 13691617436)) (lf 12550758563) (lf 55531042021443) (lf 1892579)) (node (node (lf 100615985504407) (lf 139649252048936) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 14698504387) (lf 16175145189)) (node (node (lf 10805813397) (lf 139653278580836) (lf 10805813397) (lf 10805813397)) (lf 12416639145) (lf 14430134467) (lf 140203907735783)) (node (lf 125906229502117) (lf 34638576148511) (lf 122610379350219) (lf 139104060407996))) (node (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 15906250925) (lf 56630687883331) (lf 128108474425509)) (node (node (lf 88520954929301) (lf 125356540198966) (lf 88520954929301) (lf 88520954929301)) (lf 29140480991253) (lf 15906513101) (lf 16040878283)) (node (lf 12819112095) (lf 9150418326558640242840) (lf 121510599237829) (lf 508967238012370992)) (node (lf 10847144912193109418018) (lf 17114325151) (lf 68725718605901) (lf 140203706269886))) (node (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 14027382981) (lf 495453140528185382)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 34638307680279) (lf 14027448519) (lf 68726792429613)) (node (lf 2885984291) (lf 855787295844221082) (lf 51682885550102) (lf 8892402629997261095088)) (node (lf 1384489) (lf 17248542897) (lf 1135028616360984732) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 6644359235) (lf 1144036915530023070)) (node (node (lf 30238247673875) (lf 139648178307096) (lf 30238247673875) (lf 30238247673875)) (lf 16174686383) (lf 1044953874766004360) (lf 66528037642281)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 5704933443) (lf 62129856897103)) (node (lf 55528894341157) (lf 139100906021045) (lf 16711884953) (lf 2072701))) (node (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (lf 4094009387) (lf 13758931139) (lf 1859747)) (node (node (lf 118208171532435) (lf 117659824472116) (lf 118208171532435) (lf 118208171532435)) (lf 12282405043) (lf 5436448837) (lf 15638241449)) (node (node (lf 14832345237) (lf 139653412798566) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 8043744303020015894674) (lf 140203907735727)) (node (lf 1026919682631049378) (lf 69823216672815) (lf 122610245066955) (lf 8523726942))) (node (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486564) (lf 1468229559387799623) (lf 130307497435301)) (node (node (lf 88520954929289) (lf 138550679928886) (lf 88520954929289) (lf 88520954929289)) (lf 270245118056103956) (lf 8707854109071898132676) (lf 130857723248842)) (node (lf 14966579355) (lf 279256166205636634) (lf 990910679573217428) (lf 141303419363561)) (node (lf 100617059377319) (lf 140200551866543) (lf 12839352759550854397980) (lf 17249067257))) (node (node (node (lf 10182981046451145187346) (lf 3342703) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 15638077639) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913847318) (lf 14966972619) (lf 16175177933)) (node (lf 11208532131) (lf 1548349) (lf 122609976631447) (lf 811091)) (node (lf 97318121824421) (lf 12685025441) (lf 52232909938719) (lf 3178761)))) (node (node (node (node (lf 17717067785) (lf 3195163) (lf 17717067785) (lf 17717067785)) (lf 102816082665643) (lf 14161584323) (lf 6778806339)) (node (node (lf 47832447000599) (lf 116559507521576) (lf 47832447000599) (lf 47832447000599)) (lf 16174686377) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 6241394717) (lf 1966192) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 5839151123) (lf 69826438291535)) (node (lf 99517145063587) (lf 12685058205) (lf 52233044189211) (lf 8389361724))) (node (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 963857191877664914) (lf 131953475846196) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550856883) (lf 7315497029) (lf 16712016041)) (node (node (lf 2080595991) (lf 138555109113976) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 46734814781461) (lf 17114718415)) (node (lf 56627600613411) (lf 12819325111) (lf 999920078253867162) (lf 141304358887647))) (node (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 14430101703) (lf 1062975421309026468)) (node (node (lf 119307817394325) (lf 119859250413626) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447589) (lf 7449747535) (lf 130857051963562)) (node (lf 8191210140627843104918) (lf 105016045559979) (lf 1761367) (lf 132507057856689)) (node (lf 127005338427555) (lf 9371806279240076607646) (lf 139103053766861) (lf 17249050865))) (node (node (node (lf 99516339626131) (lf 92369177608216) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 14564335813) (lf 1044962122311188646)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 16040845519) (lf 15906676909)) (node (lf 11476983971) (lf 68723570860077) (lf 972895731106496662) (lf 1859795)) (node (lf 101716168335497) (lf 17248428193) (lf 69825364418591) (lf 3244301)))) (node (node (node (node (lf 147339658756124) (lf 3178789) (lf 147339658756124) (lf 147339658756124)) (lf 12550774955) (lf 15235342531) (lf 15504023779)) (node (node (lf 10256777031044749778962) (lf 126455112319016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959857203) (lf 14698520779) (lf 16712016103)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 12416639157) (lf 14698586323) (lf 16175194343)) (node (lf 125906229436579) (lf 139100905971885) (lf 423388948615217178) (lf 139104127525053))) (node (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 15369674949) (lf 468429893160960036)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 14832738507) (lf 16040960171)) (node (lf 6375596055) (lf 12416524441) (lf 46734747664404) (lf 9372026984762097385646)) (node (lf 56628540137507) (lf 12819292335) (lf 1810525) (lf 140754603065566))) (node (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 127007486173379) (lf 56631493189671)) (node (node (lf 7969822190145161576596) (lf 131953878499386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 6375989319) (lf 62129722662957)) (node (lf 10805813401) (lf 105015911276699) (lf 52232641372183) (lf 141303419314385)) (node (lf 1035923583082487970) (lf 17248542909) (lf 1135028616763703500) (lf 3187075))) (node (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 1369121227842879528) (lf 15637979273) (lf 66527500755045)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530070) (lf 14027448525) (lf 132507057823917)) (node (lf 15235113123) (lf 11658617006051033448476) (lf 136903762043093) (lf 2039929)) (node (lf 128104984289445) (lf 1153025970829394080) (lf 122610245099679) (lf 3162383))))) (node (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 5570601027) (lf 1144036915530088654)) (node (node (lf 954862087519248530) (lf 126454038577176) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849709) (lf 1044949476048404616) (lf 66528037642341)) (node (node (lf 981886983818403986) (lf 126458467762266) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772813353) (lf 1728595) (lf 9298240007367613317292)) (node (lf 29140078370853) (lf 16980091067) (lf 16711885013) (lf 136904768684216))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 55531042086981) (lf 15504007363)) (node (node (lf 118208171548823) (lf 100067638165556) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 12684894365) (lf 131956831289446) (lf 12684894365) (lf 12684894365)) (lf 12416639129) (lf 14430134419) (lf 132507192058063)) (node (lf 810742502202319010) (lf 69823216705591) (lf 122610379350171) (lf 1153060608667254972))) (node (node (node (lf 10134659219) (lf 3162439) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 126456051843126) (lf 84122774184073) (lf 84122774184073)) (lf 270246767524986916) (lf 14832738501) (lf 16040878251)) (node (lf 14966595743) (lf 1531963) (lf 121510599237781) (lf 508966138500743216)) (node (lf 96218610196643) (lf 105015911309487) (lf 68725718605853) (lf 141304359002361))) (node (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 14564253893) (lf 131407277777095)) (node (node (lf 50031738740763) (lf 119860995244116) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913945638) (lf 14966989007) (lf 13429734148748914294828)) (node (lf 6644080675) (lf 855787295844155546) (lf 119311441748119) (lf 9445818464107209818288)) (node (lf 3837174995301750325284) (lf 17248542881) (lf 1826911) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 3615931174303144902723) (lf 1144036915261587614)) (node (node (lf 47830433718291) (lf 98967321215016) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 1663051) (lf 132506789404901)) (node (node (lf 4093878299) (lf 139652607492186) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 5704933395) (lf 62129856897071)) (node (lf 10773132750418941878306) (lf 139100906021037) (lf 1117012018962530456) (lf 68726792364093))) (node (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 14295802051) (lf 1876069)) (node (node (lf 118209782145171) (lf 1474612) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 6241787981) (lf 16712081641)) (node (node (lf 14832607389) (lf 136355548954736) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 1744981) (lf 17114718439)) (node (lf 1026919682631073957) (lf 69823216672799) (lf 122610245001371) (lf 8523726910))) (node (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 13893165251) (lf 1062977070778040516)) (node (node (lf 119307817394327) (lf 139650191573046) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524872212) (lf 1695823) (lf 130857723248810)) (node (lf 12819095703) (lf 270248416591036442) (lf 972894631594852500) (lf 132507192074417)) (node (lf 127005338443943) (lf 140200551866527) (lf 121510733455565) (lf 17249067249))) (node (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 14027382921) (lf 1071984270166999238)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 279253416822489110) (lf 16040714443) (lf 16175177901)) (node (lf 11476967587) (lf 33539064504365) (lf 122609976533143) (lf 811059)) (node (lf 101716168335525) (lf 17248526513) (lf 69825364451407) (lf 3227913)))) (node (node (node (node (lf 11342651529) (lf 3244315) (lf 11342651529) (lf 11342651529)) (lf 11745468587) (lf 15235326147) (lf 6778806307)) (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 1080961229026328744) (lf 13893214411) (lf 136905372803303)) (node (node (lf 4093878293) (lf 2031736) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 6107586627) (lf 69826438291503)) (node (lf 125905424130211) (lf 16980091061) (lf 51133398278171) (lf 68726725247036))) (node (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 963870386017198226) (lf 136351522422836) (lf 963870386017198226) (lf 963870386017198226)) (lf 12282388643) (lf 7315628109) (lf 9150666052579048063144)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 51132995510293) (lf 17114718383)) (node (lf 56628003282983) (lf 12819325103) (lf 999920078253801626) (lf 141304358887615))) (node (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 15503843527) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 1523770) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 5302214727) (lf 1941613)) (node (lf 158331889238044) (lf 103916399648939) (lf 52232641470535) (lf 141303419347153)) (node (lf 127005875298467) (lf 12819341497) (lf 139103053766813) (lf 17249018097))) (node (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 15638077637) (lf 1071983720075411622)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 8781650092566125297862) (lf 16980484301)) (node (lf 12013854883) (lf 68723570860061) (lf 999917878962077846) (lf 1859763)) (node (lf 128105521160359) (lf 855787295642878112) (lf 12913148743045081579550) (lf 3260685)))) (node (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 8338874188302428700867) (lf 1876195)) (node (node (lf 87421443301523) (lf 131952670539816) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 10537361557) (lf 131956697071716) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 14295916739) (lf 17114734831)) (node (lf 99517413531813) (lf 139100905971869) (lf 414381199000682522) (lf 140754468831452))) (node (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 125908377247941) (lf 486445941139210276)) (node (node (lf 252219172996694036) (lf 116560447045686) (lf 252219172996694036) (lf 252219172996694036)) (lf 1482805) (lf 15906480331) (lf 15906660555)) (node (lf 6375858207) (lf 16711622825) (lf 50583239688212) (lf 1974385)) (node (lf 56628540203047) (lf 12819292319) (lf 51133398294605) (lf 140754603065534))) (node (node (node (lf 46730922074131) (lf 3277151) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 127008023044291) (lf 495453140528414790)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 7449731143) (lf 68727060930637)) (node (lf 88521290514584) (lf 105015911211163) (lf 51682885648454) (lf 141303419314353)) (node (lf 1035927981128999074) (lf 12819308721) (lf 995415378645057692) (lf 3195139))) (node (node (node (lf 117110136316053) (lf 117657945423896) (lf 117110136316053) (lf 117110136316053)) (lf 1369155862660497452) (lf 15638143185) (lf 57731273498665)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 132505178595533) (lf 139104396091597)) (node (lf 8338730055520019054755) (lf 11658900734477227884572) (lf 119311441764505) (lf 141303956185273)) (node (lf 128104447385737) (lf 1153025970560958624) (lf 140202699612367) (lf 3211535))))) (node (node (node (node (node (lf 141841429446674) (lf 3178773) (lf 141841429446674) (lf 141841429446674)) (lf 8560118005452542083208) (lf 6644342851) (lf 1004422578034032798)) (node (node (lf 954862087519273109) (lf 131951596797976) (lf 954862087519273109) (lf 954862087519273109)) (lf 11879702697) (lf 1044953874094915720) (lf 62129454227497)) (node (node (lf 981886983952621714) (lf 131956025983066) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813337) (lf 5839167571) (lf 1957999)) (node (lf 55528357437477) (lf 103916399665325) (lf 14564368537) (lf 1153058409375531192))) (node (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (lf 1417261) (lf 1459212463857246274) (lf 15504007331)) (node (node (lf 118209782161559) (lf 102266661453876) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 1679437) (lf 16712016101)) (node (node (lf 14832378013) (lf 136354877866086) (lf 14832378013) (lf 14832378013)) (lf 16711622839) (lf 14698569923) (lf 132507192058031)) (node (lf 1026915284316102818) (lf 69823216705583) (lf 121510733439179) (lf 2089087))) (node (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 1468220762757849154) (lf 130307766132901)) (node (node (lf 101715094462613) (lf 131953610063926) (lf 101715094462613) (lf 101715094462613)) (lf 270246767524986900) (lf 15906480325) (lf 16040681643)) (node (lf 10671579287) (lf 34638710399003) (lf 121510330671253) (lf 141303419363565)) (node (lf 100616656707747) (lf 105015911309471) (lf 68725718556749) (lf 17249067261))) (node (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 15637995717) (lf 131407277777063)) (node (node (lf 50031738707987) (lf 1736788) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945622) (lf 16040730831) (lf 16175177957)) (node (lf 6644129827) (lf 846779546229620890) (lf 122610110881943) (lf 9445818464106941382832)) (node (lf 3837174995301750325256) (lf 12685090993) (lf 52232909938767) (lf 3326211)))) (node (node (node (node (lf 13020446866) (lf 3277079) (lf 13020446866) (lf 13020446866)) (lf 1342097980676988962) (lf 13356277955) (lf 1859683)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 1486230763086635074) (lf 136904835916005)) (node (node (lf 6241361947) (lf 1867876) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 6107619411) (lf 69826572574799)) (node (lf 10773348923201055662114) (lf 139100906021021) (lf 1794139) (lf 8389492828))) (node (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 15369543875) (lf 59930162520133)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 7315529805) (lf 136905372803241)) (node (node (lf 8117414157133615939732) (lf 138554572243056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 51132995625029) (lf 16040911055)) (node (lf 1368103) (lf 11732412989545260630046) (lf 120410684874907) (lf 8523595838))) (node (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 14430036163) (lf 1062977070778040484)) (node (node (lf 101715094462601) (lf 116560715481146) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995749) (lf 5436465223) (lf 130857723052202)) (node (lf 14966579351) (lf 279255615845777434) (lf 990909030104334484) (lf 141303419363505)) (node (lf 127005875314855) (lf 140200551833775) (lf 139103053766869) (lf 141304224751857))) (node (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 15638143175) (lf 1071984270166999206)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091751) (lf 14966972615) (lf 16980484325)) (node (lf 12013838499) (lf 33539064504349) (lf 999917878962176198) (lf 679987)) (node (lf 92919941079177) (lf 17248526497) (lf 69825364451359) (lf 3178765)))) (node (node (node (node (lf 11275534473) (lf 3277083) (lf 11275534473) (lf 11275534473)) (lf 102815948431523) (lf 13624729795) (lf 6913024067)) (node (node (lf 47832447049751) (lf 1376296) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 120410282221763) (lf 16175145191)) (node (node (lf 6241361941) (lf 2064508) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 6107586579) (lf 13503521126143398363182)) (node (lf 99517413499043) (lf 16980091053) (lf 423388948615282762) (lf 141304224653533))) (node (node (node (lf 1812111379) (lf 3277119) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 14295867589) (lf 486445941139456068)) (node (node (lf 963870386419859607) (lf 138550545711156) (lf 963870386419859607) (lf 963870386419859607)) (lf 12282388627) (lf 14027432139) (lf 16040960227)) (node (node (lf 6375596059) (lf 139654889193596) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 50583239802948) (lf 140203773452495)) (node (lf 56628540153895) (lf 12819325087) (lf 990912328639266970) (lf 141304358756543))) (node (node (node (lf 7748434236364146507923) (lf 3342673) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 15503909063) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 125356808634426) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 6375989323) (lf 68727060930661)) (node (lf 10805829789) (lf 103916399583387) (lf 52232641470487) (lf 141303419347121)) (node (lf 127005875364007) (lf 12819341489) (lf 139103053717709) (lf 1157564759124410608))) (node (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 15638143173) (lf 1908841)) (node (node (lf 102815008776339) (lf 1753174) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 1712209) (lf 16980484269)) (node (lf 15235080355) (lf 68723570810925) (lf 999917328870719638) (lf 1728691)) (node (lf 101716705222821) (lf 1153025970829459632) (lf 122610245099727) (lf 3293453)))) (node (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (lf 11745452195) (lf 1613893) (lf 15369789635)) (node (node (lf 100615582834835) (lf 136350717116456) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 13893198019) (lf 15638257833)) (node (node (lf 12684861595) (lf 136354743648356) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 14295916691) (lf 16175194319)) (node (lf 125905692598437) (lf 1564735) (lf 423388398255423514) (lf 140754468831420))) (node (node (node (lf 3422740499) (lf 3195205) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 1026937276964839618) (lf 130307766132963)) (node (node (lf 252219172996694024) (lf 117659958689846) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661834789) (lf 14027432133) (lf 15906660523)) (node (lf 10805829787) (lf 16711622809) (lf 119311307530437) (lf 508967238281003088)) (node (lf 10846928735012546469922) (lf 17114325175) (lf 68725718605909) (lf 140754602934462))) (node (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 127008023109831) (lf 495453140528414758)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 7449862223) (lf 68727060930605)) (node (lf 1335331) (lf 102816351084699) (lf 51682885648406) (lf 9445818464107210014928)) (node (lf 1035927981531660455) (lf 17248542905) (lf 1135028616763703452) (lf 3219847))) (node (node (node (lf 117110136348821) (lf 119856968712216) (lf 117110136348821) (lf 117110136348821)) (lf 1369155862660481064) (lf 15638143113) (lf 66528037642343)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 16174948559) (lf 139104396091565)) (node (lf 1351717) (lf 12685107381) (lf 16711885015) (lf 140754200363224)) (node (lf 128104984289417) (lf 1153024871049330848) (lf 140202699612319) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d1e3e587be968b1f2c3c14b438f961eea5a0c7d514752bee308867d15f52c6e2bc8b1a967f18743264b3d8f9a1eea364c6c906d12cee02980fe96730acc3bc4b378e0e1b3259ac33b07e92cce0268362966306241644b2f85561de2596c39f05f12cae1568a7096530ab43bc4b2785621de2592c6a314a92c8e28c856e9643186c0d086930ca114ae004800d0a552c7e349864c8fff1ffc0144b1d8e5a1eea54bc7c7152d2c6e28c895496331ddc251896906be16e258bc22306d12c5636b86369627143c4c54b118b761e4a587c3710f252b163088ac4961b1b5c3c74b0b8e761b2a584c2ad06c52c1e36a878e95632ac43c94b05864e1e12581c29905892c06159836095ff01dc16e4afd831226e257dc1890c751b16362836895f31c1c3d54a3f947e120a57bc6d50c6d2bd622389c7938e00a2579c4570d3615fc2444af180ca0b22577c1b70cbd2bb614c877095d71a6c3bf4ae9814e0c9406f4ae78c461b2a572c6e90f3d2b8e20d841509092b861558adf8c361de256ec36b0f252b6e39687bc95b3141c2af4ad78a0e14da56ac52901fd2b4e283853895a3075433a4acf83aa19ca566c32105560b5a565c31b07fd2b2628887d8958f1b543d14ac5836e1982561c50b0a1a25923eec8710fb925ae4b5802895830a641734abf80c20b1a50dc06514352af62a282dc95771a7c33647ef8fde006a55cc507156d1f6e20f84848fb31f6c3ec4ab780ca14e255ac065058d285e2908a168e2f00a438b880310be21a2426c86f10992ace20884b9087d0bce0b582f305b5283628d85b28dfb1f4c55989ed0dfa2832559c7a10f3e176451c4ab186d60ffa557c04f01612ab619181cf041127b61cc89ec9557074c3394aa983a619ba553c32305f12a96006845d0cda19cc39381d8954715fc47b4a9d898a10fa54dca9b0e021c0c54e4aa18c36194254fca9b0dfe1bf454ec97900460e643d04a9b8f3a1e7c1cb8978953305040a683fa92f317544bc4a97877e1efa54ac39505b12a4e22a866c95231c6c3364a8f8a0a14ea546c193151707141034a89838e0bf2543c77705f52a16156897c950706bc33a4a81848a008a53fc3390f0529f6311866c94cb162c5324a7b877e0bea53cc5830f0929de2c5878294eb00a41d788379002219c41b4a73835e198a538c61d0ef129be0d086a50c3a1b9c3274a3d89a228f2512c32f144927d619789f494db0a1c1fa4861855a0dfc16b480590c21fa601487e9100929ae1b8834a94d31dd43664a6781fa16e2532c3030f05298e3b7853a94c30c843c24a5f87161e8a52ec6f90045296e1ca87a094b31c243d54a578e261eaa52ac43b0c99294e37e876894731bf451c4a51877e27e2527c709149b184432e4a4b8c221982524c6110e1219e432f4a2187662882523c1cf0cdd291638a87ac9487115c3364a4184da00c251fc4410cb928f626987aa94770ccc3c14a398dfe008a51bc33d0f0928d6356877e902321bc4084a338f5e137c3d647fd805203ac3fe881390e2204a516c2b3145928c636b8679137128be25185b6945b0e141b14a2b873e1eba514c55d09ba1eaa513c70f0f55289614983fc94470e2c1b14a2185660bea50fc7330f75287621e80229437141c29d4a1985560c8417d4a178bee12842dc4a158e06008a509c44f0ae528463e58a0f8d3a0cf43c04a0d8bae1e72505c68f0f0928263e58a0786661e02502c57f0efd280e14c82c894031acc4f349ff8772256a4fec6b30efd27ee2f2857093f30aac18d82fa93ef17ec2bb49f585260ffa4f9c4a30b7127c6228895893df1acc3c049ed872e008a4f5c2ab063a0bf24f4c7d10f05279e2bf878493cb1c243d649e38bf215da411c86d104527863e889df864e1e024eec71b0cdd276e3e3879c93b30c9c3c149d788ae270a4eac68f0efd274e377879e93a316143bf49cf888a157426f865c939b0ccc4e5c7d50f01272622b8672938f1ffc424c86d1091271628785e7088a15724e1c5190af215ca4e0c2ab06420bf24dfc7c7072a1e7a4dec29b06e20b124ddc299060a0b224dcc6110c7126de09685e10976132436849b58722008a4d2c4bb134926ce328864f098e1bec01149b189e226a24d7c73909e200c24d6c2230da526ae38d86d2935309c401849a7897a16da4d2c4bd0f39268e1e683cb0061268644080651159267e02c8538933b05fc329499b809e1de24ccc0590591265e1b181510b65265607e85b293270edc1b1499181260b9a4c7c1b705c92636440898b8126157a4c4c4c90d95261e3e387a0930b1f1c3cf49838d761ecc3cf49818bfe25fe2fe803092fb188c3bc497b80be14e24b1c0070316258a4bcc5d3004525de1c7895e92eb0ae44b9c2bb001d25c636686d3049212f4011496f8e6a25b6399803092d71ff43f8c01b0fbf1f7c3f847d98fb2001a4b4c62909461b424b3c62b001d2596003896380361f6443787ee92c31a1431c495f8dee1bd4011495d894217f42d8495b855a0dfc1b149598eea24fa4abc3a50f59255622b856e92a7127420e4951837606f44a7c00700521f7443887fc929b1ff4014494b882a104436549498912121c25f8502928f0ca406f49458a4614940074943839219ca4a0c0a70ae524fe0e78672927b10d42a6493b80fa153249cc939123e249c33c892c927324e448d867f123924e633d86851249) (ReplayFast.packedGroup 6 0x1dc2641cc8101cd135619f878281cf1ebc48c400799061efc46a88ad0536320426a88e911c623c4472850f0ee218443098615193616ec2cc859701ce001a64dc79d0f4232661cc895e89ab13544874845885220f442287d9192f18642244c95874e203a649c8090ffd135648184d5112d324615a81da89ab062428484d5122d323e4d2841d098e13143ce44d585361dc430886130c2a244426a8303191d135614d82c9169e019c02f836b06da1f843d087f30b763232003c55d09aa1124003884a991f1a6c3c04c8d884a14da644c6110ee1320e3df8c82990f1cb44884c8391aa24646408c83190e0c0c19287af07520e9c456829b112e1eac64688e911ca238c43d81890a1e1574164877109ba016c3098c88991b220403282c90312243a643c91511aa321c645c897062622b2643c8ad190e225a644c615129d321e487829b0d120624162836b07ee09d40f281af05fe022464388e511c6143c2af4c87920623dc284855e990b32141868313114932164468309111d320e62b88c09903246448185e911ed31fe15082e498fb08543674c7b8c02180c0184c7989ca13bc2444b7d84462df263bc07f07260b6263acc75111e0c5c43b4c75861e0c344394c73882216da638c43d0ca531be135826f02f931b60e9867498d7088c5f286cc98d32f943654c67885a153a632c02f09d6318e36988670449318634b866c98bf13bc275841c98bb053c05b4c5b89de118262cc14b01fd315e1d287ae958b248c451892b158a233262ac4f30e76314e015860c98a318ac304c2af0ef11816304802d0c09313e3a587510d95313628e86290ef1312e0a780b29893189433646878d0e1a2c48f4c47855e1de40b882d6988b0b6416f82af034d30e661c88d4988730fc2f08548988310d40074c3f8a9a04ac2a44c3d8562147c3bc4c238b9a308a61dc0ad05f530e63c88c3786e222b261ac295048630ce11b86cc986310442188c28984300241588c20985f2c3c3c786d7115d30b6337846f0ce930ae3b886610ab315641744c298d96219c382485f82da217a613c1891379309628d854d0a961314611c5a30ba2219c0114c2180ee2a9616d82d9048a069a527c585145b1a6c3c2487189461072437c58510db1a9c3c248678d9608f4369485f84720692427c187137120ee3128aa4906319e45274827876628b200dc83b0035001e41d80068053217c01447e590be1f923fac8670fe91f9e43387e68fc7219c3f147e190da1f8240ec86d10612036436881c901321b4406480390da20223f6c86d0fd92006438884e8ff321bc4134029900600a23fac8010051006e3fc801a8fe71fcc00d47e78fea006a003c7e7000d1f963f280068fc71f8c00347e18fc2001a4d6c62b135920de3848836953f1f4c54f4b638c222d8a5f5c61d17d50bce15a82f296df1a445b74b73856a2dca5d6c34117592d7e1928b5e94470ab45114afd8cfa2bf2555c627155526ae31189aa983f1a9c4f34bb584722ed25ddc7d1177530761998860972f0cbc5cb4c1b85662dda60cc01501bd305e25085b0982b12843684c1389f6120a608c45f0ce92e2e19e8b8a981f12843654c0d89e613943b34c0b835e0b92604c4a10c461cbc3654c07894213d2602c5210add300e1cf87ac98030c1c4c84bff87561eb25fec01501c12fee19e8b8897f310e45504bf78d8216da5fac5e911c92fce0cf864e97e3046c1fc4bef885e10725f6c6f1087219525f5c6f10d9612e43264be982420d8a5f3c14b06c52f9637586ed00452f8e4af879e97c3086c1b047fb8ff600a25efc4950d952f761bc879297b7097412d82e497b3188c33a4bd780c20de41634bd5833e086c1254bd386f21e4c5e8c117058d2f3e0188bcd92ea2f241b147f78036217c3fb4bcb8bd2143c2ae4bc981ee003a5e3c76109861d9a5e2c14507f92f0e354878497831e444784a7d8c2223a2416c4570d3e29f23eec7dd000d1f7e13d801b0fbe20b25dfc6110cba1dc4204c409088d29a65348360908321b4420424f84a2093c1724bbd80b20b1a41fc871107d2eee1c2879e97730ba43b78560976f162c3c34bb582da06aa5d9c01501ad134e2698744976305d40b98360975f2be43374bad802a162c06f4bab812621ea5d4c72d0f852e9e0a2815c92871dcc4a18944974b06ec30c865e906f1c2c3868029106e0ec25d1c22306c12e861b58790973f0ab41b04b9d86d605fc1624b9b885e19325ccc22100612e5e0d08860972b05ac0d54b3385762cca5c9c44f0add2e462fc87c2971f04fc08d815c97032e0432e4b8d8e8205fc13a820097171abc3c04b898d521e025c3c6b30f092e1624f841c9707143c4724b818ed615825bfc4390c992df61b48361023e25c252ec6ef0d991bee37d8a5c908b21bc4224b7b8e5a23aa5bcc6390c7a184c2134b77839e0be25bac2a1074a0d2a5b9c1d506012dc62d88249023e26940114b6f8c362db622a867296d70eb42f987ae959f189c5674b698bb2175c0114b67899e15725b2c3e907b60be25b1c67b0cc12d8616d82d70252020a5afc3bd01460bea5aec1950c9d2d6e2bf8a3496b30a6c14c88ba96af14642bd854a96ab0f4430187be96a705342bb47fb90de1fea5a8c3b90f85203e01480991002219c4074b4f85360b125a6c7c50f752d2e3e4877e969319e431b4b438e5a2d0a4ddc1891375)) (q (ReplayFast.packedGroup 6 0x243a072c89719ba0c4c67687f11182244414d8881064a1ff468089030b7a03923fec8f70a0e15743b8840b138d0d1e44b831311ce0a6c003834700ca34c416382c906d6062448787d31226164c3c1c5bb17a1164e3458189121e14e4569853d158623dc25984ab0e7e1c1c30e870914e624421a3c8e7112e0a6c00387fd120617b42f78783121e34c466e83470b7a164c3f88cb3129a324c3d64a738d22290a42ec39f074a230419280a7150e331a1a3c509112e0c4c14d87710a6e183c20f86ef0ca605fc42f8b4f0da21b3424687070b3a0d1c3d647fd9102225c18988e70536163c6988cdd10ba16ec53987ad14661ff41b587d312261a2c5e8890f03120b2402f85310a6a1dc431e86150c2612d44b247fd85360b1c1a5834900be04dc3fe4a738bca225c1d288c10fa6244c3458a730be233e447b4a73996634cc25687f090bb163c44085e5112e0c4c473829b1a62337428587d312261a2c53987ad14661c4442e85f3027623dc1738cf911812176210894d0fea204c42e80eb0bea0d3c28381670ee129ce2c78881073e0e943d488c1064a32542f884db11ee029c68082ff14e6244264ac3a7074a0ea464a84210ffe1fd4002884910ba17d42838561192e1dc25e8c6ef0f450dbe1b78bd09a671ea4659873f096a1fc255fc29b06de2afa680c521014e0bec17f8b73056e075c0078d0108ba27da698c31319d934b61b98791045a0d22659c3a9074e2532427c6e3109d095e1508cb2800f22b448c88971a620c44189830504ae001c48188c1122a22046528d2c99af146405382ff05f60ad415b8cd7001d34c644b8257000e32de65b890306e20a6c587834b0b261eba697c61b14a932de1b88cb71956240c1d383a9068a30e458784b50b8a1fc43fb894d10c617b451386e49a5b239c2df8b0e9a5714642a64d2991d61c244764133826600f4075485b8876153242cc6110cfa18ea2e5c255041d095e12b858f000e225c473822906260c4448a8ca31101158e2e587e710b108a61b8829b161e1e445e884b50b96216c65b801a8133058c114820e8083158c2ae8041013100d601a85130abd349e35089de9a4b10ec32a4d238876153a690c43b0a91347e5a78cb70302259266cc4350a91095e48c800719b2095c3d7829b06e204dc1a542579a3e1eb414d837104ae0d2268fcd1b112e347c18288c106e21eb451987fb161e1e442e385c90fde1b8c4878ce513bd347e51987fb161e171c2e48cb70fdd346e44b829b06e224541898cab121e1e441a487ad0daa0834383861d0d99336600383a51a36225c66c831111822dec4404cd985360dc466c8ab511011e1e356878699b3225c66c8c27121d28a62f88a2889bb13742ae4d1d8be2295a68dc897074e0ea42c789151a330c4c14d8371161e1e4466e8b4f19da0b1c25a818100be1fbc40887f901d6083c1a644218ff610844a64d178f421e7c38189789a2b1a5c52144218fde10843ee4d1388ae15da688c6150c261f72003c00711ca245a684c61d1a11343e49789e5125134360b98224992b0ea464a4d0b8d4e1e024fdc08913f53426377864e99b3162c66c4d078a0e2402682c2b5056e003a681c0a719f934062908cfb0aee33fe2fb803099fb160422b857299f7117c0184cf98a4225ea129c25304b6079267bc4070ee1324e12b834e92f7029c286c5810ae1142e286897a8843142c210853681370b9c5ed8c93013533d6421842895d715fc5754cf38c3a194a678c33f176d33be31582190d9933b614d836f00ce0b1a675c14507f533a60d781e499c3186c3738ce099cf1874379865299c31a343274cab83122d3a643c1890c791ff612b87fc96e31e843ce8b710b65239664d85d30baa2392254c5850a95001e4568c87122e001c48a8ce91206239c44b8783121e0c4c28484a8973b185c30c894e89530a6c3b885370c1e107c37789d3173a194a072c5090a6e16642cb87af0f56039425484d919551e0e1898509053606243b88cdd0592184c30a806700be1f643f784d58b7a3232003cc8711ce225c48b80070f06339c48784d5110201946704ce98b76326a670c29b19c1339e44b81890f060a6c164806509aa22023c1c30306221e0c2c1888099cb1a3c3508ce392221c244894ce1858e0dac4e94cdf8dde194a66ec313196f0a6c65b453385921dac299863a99b71c244ab4ac3830206145614cd98d4e1dfa66bc5730ae2117422c860b0056076a66ac509156d334e3538a0499a3142c28687d889ab160c26a4ccf8afe1e0a666c5170fc1332e2ec895e999314642be8cc7814e15c2662c5150ee1330e0da81b3129d330630e86e7164932fe58d89d7148613cc0a7860a997b19443268247034932ee1928cb9814e0bea65bc36d030a0b12003c007190e245c48c8c810f561c1c30e86ef0d961e743cf89a5025a177265ac33f0f1132ce1d282e69963186c347866c995f186c32640078c0a0d146438006995b0ea4655c3a712d532a62878770994f1dd417d4ca58b120cb43c14ca38b121352650c03d0b3d327e2c28aea938f271c2244c87922e320e64d85d90bae23964af89ed0f3d001e003839f1906239446a4b7b865a29da472c90f190e239447188a90a1e0a6c3b88b7b0f75321e47b8507115a0a6c3b88c870f75211620584cf0a7214dc02f84ab10892dee3088b7a990f18446434c9d8536) (ReplayFast.packedGroup 6 0x382e28387709c13141c2b04e078c2e381630c87e09c0716c4700c4f30d9537fe39985fd0f8537960ed826f1bc937f60328dea9bf70c940538a209bf309b40ed4df784de076a5c4c7cb171137d614f87709be31f346f84df38a3229c26f8c3bf0f79337e30e8cde9bdf0e2c16e4ded8b7e1e4a6f5c5090b7e14e2338c6230ce134ae2be8d2a9bd320340c74de789b619726f2c2670d99378e11083cb06d1378634e87849bbf1ebc51985f49bbb08841b447878faa1e1a4ddc0651375376e0ec866e96230dac5884dd98f5613642cf4dd7875a0b9c09d87ae9bab12c43c74dd3806e03a26a1c3771a8537461d6808f05cd2b963e98ae49b9f146c2a7483586fa1f9c41a4dcd874a0a844c84dcb8b8e1e3a1bdc7e7106a0dea6e4c5ff0f7d371e2ff85b09b8b0e141b04dc386fe0d826e0c265052936fe18a8ab49b7b046408a8ad29b770d541124db986e21e426dbc1cb07760bfa6dac3ab17b61eb26d9c2210d9918be317878e9b631dc46d7c6330a7536b638d8d148c5f1dc431785369b571a240c486389b5305440a583649b4f053406b4da58e56368e1e087bc9b43184c30a87d89b3f19cc39881d89b3b108c29b4d9b8d3636663e887809957121c655848a968f0ee45a34d97884a108c4b24d958a0e262a6c9c72f18c5364627585b69b1f1cd43de4a77867229da6c6c6f30de2008a6c5c07d05b1362620c84e308c1253e2218445129d361e1cd839d00452a063cf879d0c9e04b45404d8581ea16da6c1c40f08c136061b1823b06d135fe0d0864e9abb183c3b98d5d0c6d061e27c818710a935f63b682c49af706846bcc6f30de20b5c16d81290045258e0c189629523188c5484d7786ee1b8c3c84d758c2a0a743b848538c2219e438488530cb9215e08c8231003628f442b84f89ae70c8417c48538e121eac26d87ad1ae604f433c86110dae1cfc3fd88530c6e136c25584f89ad71fc46b54d7384b229226b8c77105ce0b9430b808b011e25426b7c33110c135b60a380b09ad7136c6b4c13d1299359e173825905d1359602d829f058d349e3ea8d26943b152c2a6812d1439358e63b89b498c71dd46314d61886e21726afc5ed14ad357620f85489ab714242cc4d5985221d92224c4490ac1355e342889882cb05940c7424184820a526aac6d70e7d354e25a88638fee218a402c5c30b8a32b22fac8050be935461d38d48942b1c0450a4d4f8fd600426a6c4f90036215a6a5c0650a75352638887ac9a8f0dd43c94a87856a2a1a6a2c3731a871b7c3c84d418e0e1eb269fc2330f2134f6351861d14a934ce69988ac9a7718640d9865e830f20fc3f8818716f134e62d989c70a9d34be37786911a5d34de68287789a6b1fb43f94d33800e246268cc5090a6d339621d885d8a3215e42a442f58c2224aa0f3c57d0a95010612881e6800f001c02087d5000e01043e88917122621743d687091222188c38383710f221b5436b890f0d9a339417a416782ce083a42ec04112260e94460832710ba010400387d1122e0a6c1b8889711ce346444087910dae243c698c58b10d9217600380410fa20e9446083271226245c44b8d31161e17941d288c106e216ec69a88810b12217464087910dae34cc4874d358622309c69a4d3180820e9446083271a62244a69ac86f121d34ce30e851b0a9615243bc8071056a3102698c7ab0e12293c4884d1b8d4e193a68cc3111569340628c851b190133b613c86df0e81218e43186e4945b0cfc5164cdd88823326283855c945b162c51649558afe255265bc48b0c9a121c2618cab89c6140a5dfcc590b6d202666e85b084531b9c3264041922a010444b8313196e163c11488e71a360ea41d38d18845314b4189858f0451164e329885f0da10bd642f864e81cb14a415b87788083001c0728917112e245418980410bca0bd44408593190233242be88c110ba2efa2c9c89711020a6c2f289170626164a17ac5e5122a0c4c4048c8105ea23041d28bbf963616f448842f58bca202448185e90bde17b448a82f512221a0c5df89e50fa6244a5dfc5190176179414d83a70f521ffc4248bbf0af2243c2b88d21087602b42ec80810a990bd628c86230ef20adc15a800f08ba15dc05782f5192f19d4612c72f158f1cc401848098176245428d85cf0b66271c2a7841f101210ec4874809862632ac3448c8706d62b1a020c29b000e0d1462b87af0f5623041cf83a9074e1c1c3e989130e1e1c243ff891110923094440832519da325c48188f70a1e1dc41d483a70ffe2124404840b00813096488829b068a02ec6128d3112062c6c47b850f0aba1dc4205c40b089133b6311851b0b9e34046988779056e0ad4676800e9a63188c28d85cf0ef216c415b82b519af128c0074c258c46309430285190ef20adc15a8cd7001d3096311851b0b9e1de415b82b5001e128c36988670b6e08944e381d7185a3092539c62314e533b663284a30c1a33760a585b699af319422e860b029e270a64bc57d19ad325615a8c938c561de2561c1d70ce92a1e0e882f8938f047402380808b27161c2c947fd823a153a3c1c3a50b7b06dc63f45938a36173c2a58a0d00b20474163836b06df257c3d1434785360dba072c29b000e245c44b891511ce0c4c1a38c570f5e1eac1cf83a9074e1f4c489870f0e1232cc66e8ced0fe2129c4f680e500ca0b240c485930f06))) (q (q (ReplayFast.packedGroup 6 0x19ec344889a9f4708d41bd4e2b86ce0d840a48e2a9f431a5c3928f9f88aa19c2485c90b1c1e24da7cec6110cf618da7cdc5d10b9a008a7ccc7770a3a147c7cbc2db1f2b064c0074f93865232e27c8c24705b93e3e26384c90a9d35fe0d08d7f0ca23e362638e5e9f1723040db89109f1314940584f878492091c16f4c4580f20cc46224f858d361214240858b002d3e0e4af86cc9f0315bc2bb858101613c4617e86731e2219ba7bfc4ed1efb14842dc89e30b623dee0908f2e9ef301140584be782a22f9a624c7750ce6312413781d89eef002c004843f004206aa7bac32f034d368e39a8da29ee71b44365826b04493dc636586cf0c563dbe134822493df0ccc4f78c449edb174c2ea8f6b9b0e2f8a7b4c12b05b13d9e3e888e49ecb2dfc5404d21887634843268651187e132412380228f130cf43ea87889ec713a420b84a493931a7c4e44f61815a0c02637c19518dd3d7e15c800e9ebb002c0594f5b8e721f0a797c1471e5d3d662dc8f5786ba1b427aac27104d21b327a9c0f506cd3d46229856e9e1b1ac47864f4f861e22920c6c1b7037606326e9c59d0b2e04dc6e947298e521eea7a6c4eb0d953d2e1e18f49878200c27a3c2a10ee13d16055800e9e87053402b4f4183962a9a79fc1c9040d3cf60eb866e9e771ebc3d5859704ba136438b4f39914e0a844524f3791ae06244484f358b7216c409080fe9e6700742f14f3191b61b5c46b4f2f809a03fa796c7bf1e221eea795c6111e552d263088b489e57197433e867911393ca647385bf12053c9e79185b90b620484792c4c10bc53c8e27084b70a053c8655985b90b623c7e09084c50bc53c7605285709e37072c17c4f19829e3c2a6c7c3cf1b1d3c5e3008a1e9e2b1184789c487091212fc21f4f11829a26c2787c01504153c3600a82089e1709bc0184a8385422a0a422c76b10893c260f18e16800f0af40034e778c5239da61dc2b71875177e08e80228bb7176c00f85de9e0f078c6994f058d062bba003c7a7000d39de2488e76986310546184c6589e63192427c67d109d31b63138c6c9ccf18ac7334f038e5a2f626dbc3231b6d059e11681669a1b099c6864dbb82f236ea718c16d1c6135b60268d6c9e03121c271848a95272a4c0184e1b809a386a77fc3bf0f8e2b6a77ec07100ad0cb61968d309df70e143d04ef985560c6c1df82f898ff0e9463f4ef78012066c5b04ef58a321de2779c05b05913bc616887789ddf0acc1e482f89ddb0aac053831f05f93bae00480809dd30aac5b08ab5001239aa773c85f0d993b9635089cc9dc7019418382c69dc301f419a82da9dbf16ec3c74edd83420cbc16b4edb85761de276cc6910cdd3b5e0ba81d89dab15644c54cb58faa32d2769c7cb19453b460b681a69d9f161c2a54ecd84461b324f1c52113c53b2e0e382f89d930cd42c3807d17f93b1e36b8afc9d8b1c743e68ec387721ef2760c0091d81261e1ca89869d8305ac5b04ebf801a10fa75ec09305320ba20b0c61502c218e2435c86b0e313aee1df8aa69d730e143d14eb78e2a1eb412c8eb098030a646004eb580160202759c1a705ad3ac6308865e9d5f0aac6b94ead82d6069a755c6db0fdd2e561058b950411267636a899c9d5303f45064ea78b8a170c3f84c31886a30c2752c7af0272157a751c70718053a862e4879299230bec64882fe9d3f1b543654e9d8c5e10a274dc5270ef12ffe3888bfe9d331b7c3c8822f0e813a5e1918b7689bb137c26e49958a52265274ac19b05b9134626884df0e7d3a4e25185b0927f1a4c49f4ab585b601145b04a63862a2ad40328a629d23106c2304e8f860207d417d4e8d81fa0d9a745c5c30f1d3a263ba832305f53a1e2df878e9d0b105421f4e8381fa16da4cdc05113353a062dd85389cff0cec06f4cd98a3a336273ec0e101be011405c4e7b80fa152a73cc4891b06122a73bc6f108661b2c278841c9ceb0ecc739811d12b539ce18d82d89ce30a4c3b04e6f8d5e0cac3c04e6d87162e7a2acc76f0ab139ae17e8df905f539a600580829ccf088c3684e5f85b60b5c0948e5e9ccb0ab416b8e63870e0e240114e61855e188416d82d70c9e194409484c71cbf0924011486b8fd221aa6a4c2511a9139763c787930dba0dd43f74e5b8c42194a72cc5290bf603e42d94e578a523956293800e999b132409680228a2b14546664e53854e1dc2728c38d0f3d393e3d0879d071e28e2726c95f073a1e82725c1cd0cdd392622886729c8f180c722c3c30f7d390e3e387391b4539063e982930ed138fe1588623055e003c15582ad18c612f420884170cda19d40ec8b210d321c12541c3a512ae0b943838a829b23146c6c88a0c989701446254c8985323222709c7771c2536262458d89090d38f616d804b16c138ee096812106c938e62f487aa9c6f161c0404e35897212926ddc23b1b7538ce09585dd0a8e15142414e3184720892717c12307f538b6093815c9c5704840804e29872a1f4c4e94b0386122c0a6b4c4d11ad1389e16c82dd066e069a4b1c4250846258a712c56109b6157a60dc3230766306a711c183053a0b22710c3bf06460bfa70fc0af05f51e2635787889c3b188c3988db29c37051c0594e198bde1eba030c37900c20b3270bc7a71a65385613787bc9c23143c7084e1385f20bf41de80b29c2317a42af4e0f8bd21eba706c7cb0f01) (ReplayFast.packedGroup 6 0x3d54856800f016e1dd42d48056a1b730f486ccc51001d435e02b800ea1ab184458a50d395662a740058527215d16f646f88cb125216f445050d1935241ac0a885a30bee42b401850cf9eaa0f4a866c9b505b1432e4da8e72a193073c33a50c7805e0f4a860c5751e5e16e2857d0af0b7142d63e889d8a15f04840a480fe9eaf1cec86086cc93533d5c3208f55215e26a485a8151215610bc00750c186b229c285cce6305b93d5e7ab907f215e42d486090ab135242e2860c3b5215d3b1e7638930a16b42bc4d4905f9d2626540074f57a15e26a4559905f1d063d5c85a90c1218b13cc01850c38d5a1a6c39d50c18d961b3c3b9835d0b6d42d6138894b001d3d5e2d885b50ee63d5a857d0af0c823d544d490b5217f054485ecc65006142ee0a88030a16b42bc3208f5513523a4c858800f182f14a460b8030a163052400785290b6542be85889a9215e41fc28d8031216a364285cc42d001d42de28d85b3216b415c859c4770a9542c64d490af20fe146c01782711296003c23b84670a96415c0228a0d13860f0430650af9566417c85680311cae16c463284f31d0a00847b850ad84e231f47b850ab806213ac741c5291d0542a64da8aff85622bfa6b1c2ab0636358c16b50a791c223341509080a14b237449a8f09113d427e84f88de9a1f343c49b50a39e5e16d2850d073063612e484b90570b69427e78488a0a13b26d416e509b91a2001c4555099a0de23444c58878a12f0aac16d4f379e6e229a84ac8cd061222e2849c31b1549424602680b2a11f0cd416c508d8352092a845c2ab1529421e2fe8e570b61415e0239078a02f15cc0269016977f065c12549a993522efc83f9057006141fe0a881491419415e3158f54977f26a45df90570c4219244d1907f04461b3434886a30e7541fe15c826d043a05f282bd057177f0034004907f0ee6190421f8ab3003e2efc2d8507f935241fc34886a3073e421c48c908999c61eb2843cf55210b0f0c018508391ba233c6df8878a103228c49a88b90626228c495898f119941fe4d48ab320be00c413886caa0bf05440a485b49353417c28d862b09421b2c4d485b0a0f741ec83ecd3311bd41ee69988e111ae236442988daa0f3047407f4e0189d63802535c29b14d5417e250905ea0ef23b428388fca0db3e2c44b506791da22cc50d8886a0bf417c8338621073e3804836507593da1e8a839c9b520e30c6c16b506f91a2141c467506d88ce11d427a87070f5a2462835c52120d311dc233856ea0cf17f423384750e6613d282fd05f005a2acc004800d087e007c07f80210b6a13cc7b8506587be0f743b250638662362a830c63b12452bee490892911422bec45b4ec79146248c4958ec71171417e2508e66a0bb189c3bc505b838e05f282cc2d705ba0cd404150579566399a6b8c4ad0ac52e766b8877107562e7282ac23512d531a6011849b18d1414e7318f52a0a3051c02680b8a09f19ec7584e938a4e3a4a1d1c3a107462532826c1a1065e0b7a825c2930d3208226f7c2ad1bdd41267f682dc977b2ef42a7504795ae14dc28488f4a08b10ac24284b70839410e01189b51fc53cfe0c98f3ea08313144da503f85521dc281ecfed0ef140ee3ba82daa07314940558576a06f067416f503580fa34aa819c61b0d2619ba818cab3090940be03780569f77186c7dd468b912e1a2c489502d93b61e841cc8a14a057029c19282fe9ea315e47a8502983960c024f8c69f13e1409e14382009fdf00c422c8fee9f3f1cdc7cf502588ba003a49fc61b127d408e31390130ce933ee1de83bb19f540861d98362a03f3c4474b49a989e605444d4501d815a14942bb501b877a40661dd8030a02f3ff433a50158e5e00c2809c7250e4e00c2406c80d0fe540462518f72a01f0aac18e8b76a01b0aac18e8fe0a017075c67d8576a0130e4c0ae50078c024002802c68b1135400e0958082a0031ccc3e14fff85560c7478d4ffd8c4e18940074ffb96c2020c7fcc01d034d3fde33781d715253fd611f82949fe7066c16d47398e6e1ce40184ff18346397c3294fef98f6148c2bb4fed85620abc007426184c20a527f5c4c90fa23fac1fd83f7024e0cfc011823d171e0d927f5c4c90486008c71d825f0dd20a527f4c33d07ee0fe41468127004505ee36786cb02f608927f3c32514413f961e187bc9fc701e416c4fe1839e0bf22cec5bf0b393f7e3ae8751049526d61c989b49fb73f6c2d94fdd8a3628347edc5b101ea126c0114fd990ce34327ebc529001d2d6e3ea8b5a9fab0e345f04fd38d66161419587849c43384c0e3800e969716143568b4a954f1e7c3ce85d71b0d26be0e783bf1c422a9c051877512b226bc5234fd18d161cfa7e7c1950ca13f360c982d69f971f446414ea78336194a402cd511d4e20147e4c70f0bda1eaa402c3a91a8a20143fd8e5c9d4f35446a287af146617bc3fd894d1d4e39727e3c73500613f1610f80309f871f1c6414fbf8c0e1f0a638c7390f7915062a0839b073a31c22a0c77705ba3efc2a08a150f453f061b3814902013efe3bb807f05b93ef61c1838100453eee3488a929f730e3c7dbc38d004529763b98a5c98e31dcc0118a1518e13ed628c88f69f67088c0074fb1844605f27d7c3b305f13eb63d68a330e2d3eae1ae8f6e9f531c7c39080309f4f01c47674fa59f4a2264341891a9f4b)) (q (ReplayFast.packedGroup 6 0x5645b04a998e0e0c6c54c88dd11ae224446c911911752a66383889992ae230205bc2f1083e19dc8888bbf098a2a742a38f9b0d620a4434b912b136a02dc44c874b07f62a6409f9101207922668958cef001e0ac461090a921260c0c0bf82390d9a183c83089110c76235c31d88c30f06226205bc4c5136a2a747cd82910d620bc405b874b07f60fdc1988e2c816f13144da8a9d1f36151c677911d0942168c2d491210d9a1dd4834909320c602dc86b5121842a00c288ecc7d0d9e318c718909c977f444420f91211012126c55986b108ee1a5c88e874d0d8e44ac2a5807f00ee26d40118bbf001d447689088090d2e11dc24d86b11566444420f854b225601fc03b911ca25734cc46b88911e6e216446c512986e20d32890cfa908ce11dc8889121216e152c88984a122461834893c573224b011400751238c563f143665121887e2acc00f80210b6216dc36586cf18b2013431582250ae600bc306511f81de03e488ecf390045446e0a380f9060205cc0075119836e413a88bc023222b01d400749678ae61de40568966a22716c476385b6a2231c7417887cd0f79443e2d985df008e3ce6677800e96b32d6479c51038eee0c0417c831f1895430e17c800f03a200c2763c14b20ad346e46f83a511952bee15083a516ea255c6eb8d2d14660dd45ed896a94cf062445b45a78b9e2a72178c2f1218a169a4d4c33305b10d4688183508b4f169c4d486410c92346a4d4c9a9098a169c35682f1073e107c21f851b0b9e3e6c359869b04360ee484d87750c56299c2d483671cc62bec8448ec694cf1b3c13890c309e6299c0075103855a440a2d3c2f1218a169a886c26904c6092a862c4150822149c3688f5512960d742dc81512189442e4618309115d429e10d86d099ff23cc56b89008b4f26a42d38cff214e1ac4178869f1f360e0410d909b0c561dd48844b15924624c458a8936a14f169c21d82f1076e0ed485386b5181200c2882c9750ef143fe3208778a103233445c82992101429e4d485a705e2429c32486411f36146c87f50a79352169c7cd854705e213141da83b707020a4488282ad214e08e40cb910986ce441e07e800ea20b086c60a908ca2070ae40d451018eea18ac86b50ff84361de4366874d06a143f647f88b71196300444450f98bfa1ccc60350bf8e3a1b3285cc5f91809429e15690b88b4f26a41788a9d0c821a443518cff0b4d426e7aa821b1eaf1b3436884a10e75169e54e8f570a52169c7acce67001d3d5e7aa90fb1eae12847ac4f579eaa3d5a68bc979071a345a67fc3b905e10d461ac835104951ee62fc906a85e326a417886411eaa33fc35387b899ff003485f90ae8f731ee417886411eaa19244d484c5083e11dc67f851b0b4e168436584670d221aac351873b21de42f267fc9a90f720bc43208f55213643e40a88c2309e633fc306509b935211dc3dc82f10c823d542dd839f083e119c34886ab0d4643ec87e83d3029a15d481e90a721a62b5c84d50fd980a2cbc83750fb8b461b2c279873aa1f31ee417886411eaa26a421d86490c8213142dd841f08ee119c35590ef07a605342ba903d20dd43be2dd8c05203241ba3dcc2f10c8226a43dc90eea1ef1f2c51d47b98b461ee436550f585ae0b7c1588082a1df0bc421d90eea1e72cec87650af8a4e42ba877c2f10c823d544d490ef0b4e1b2c878c733210943be7aa84c5078625fc2f1812121db16e4875c4a1006143a6186898ea15f002c25190ae95371f4454d50e39a662382870c8f10a0e23fa86ec5e321b73fb486350d3919e23cc00388a8a1a30b7416b831f0105431e095812d05b942f601690c6a12f0c7484b5073936a4132837cd3320cb233c8378536a0330aac8394d5982fa003a4bfc7c7153525b618f909685e326a44b681510b4642b417890c512950bc64d4896d0b4642b40a890191f3630542e785470b4a168486884c5083e11ec23a8d5912fe18341e9800f181213cc68286cf00ae38c411b82f105ee42a4100907a92ff05444bf4d5982a2305433b86b11ab218341e98c651a0a183c8498d3311ae3cdc31d4d598f6e1ee46ac5019898a2a74742800d217925b686889a908ce107c23b847b08ea434c28d85d10a8e173c7cd842d12da419480c90db0d661a6c86e802d005605340a490c319de003c02b82b120f543767cd851b07a609c467790dd067e328c1f28e7ca1b7173c7cd851b0b760e7c86d802d005605340a490e1001e015c15890e30d3e439a871c9170f1e42247988c2f12614386677873b0d3e314469988df1e621e3a86dcf9b0a360e7c33b83d304e209b41318f5519de183c31190dd0d6a0cec86d50df8c76248280cd0e121be1acc34d901904e2430c60a84a11a0a0c9c6fc85b91e5e0bf280ccc072031437e3eb839f0cee437c38382710062302425086b50b720a341918f2f01ba2e3c1ff82450476080436881af0c1e197c3d6892a982b0864018862b1829437e1cf8677180e33bc86f8a4104c63d54856800f17b2183c3ba85a90d6a015c17890db840205fc8449060a0cb3e6c28d86b121c6419439083d3029216e436190db21cd41967cd8cef20ca003c61090e79a66235286ed0dd07a5438e87187210e3e0ef401850e58556424a870cc9521c1438e6038cef203243860a68149001e0adc02b496d88ea119c1e183c112da437e6038030a1bb) (q (ReplayFast.packedGroup 6 0x21605b897f0109036630b8d1e810b0bc44ed85ff175202143bb851b0a4214a43e180d9001d172e1a685cb0695036601580b70c92190420f86ab0872286c0be81df01b2245250dc6c7043216d4112c0ef0045036680c8b5f143622b446a88e711020dc4531408593b617fc2d980f9001e057c0778dc7016e051c09f86410ef240f414b843b0972008c11385b301c6107c112808508ee11ec06c8a1b1c5e22b41b888d49c5f420c1a6834b0f221e4c12a820f096a20ac3fb85c911cd276e05b843b13b52fc608f8bf0986f046c1fd49db85e2276c6ff80310e6a448c72b4b65825238ba4edc0b70c82257421c847b08ee1a8c112841f0b1e1de414b89db1a0a2d942f287b322461b2c366800f0b5a0834019804900620ac402790f30046352c61b8a1a9a97056c06c4c378212419c097815b1a9630dc7e3506782120dac09280d91a963f1e1a683490f221e4c09a80eb096a23dc40b90671a8a1f9a5b2c95d05e23f1c3e149db92ba0bc442bcfc70f7908962fc9068816f02dc11285a710ae1dcc3bb851b0a521e743d1843f15660dac00f847708f642dc016802b001e1b2c368817313b61cec1ca83e907de2d9434f808501c22d646999083a106229a4edc2250b4e276a85bc8570a3610fc010801f156614a43b982250b4e1b2c3688a991ee542a60188c6d001d215e11285a710ae202484cc49b20e9424604a894e9eef24044798e8f919a36544454d4ba13222ea42bc2250b4e02dc42b847708ce352c21b90749a97169c55985b113b63ce242bc2250b4e0bc46049091216e11dc23390a922321832112c0b705e2107c11287730a3614a454e843f1566007c01084a708ee11ec36586d104d63dcc0b98a99005a38c410685290a361ddc282867710ae1ad439d85ff0b6a038c09f81472236352c0428083065e037a6a5c0d91cfe2d6474788f1116e352c4444e8fa272243c30889109cff0cbc16d48578e0e14843bb86770e5a1a7c88888572206446c2da485792320bd43d689131a361b5c586873f0c7a215c3c84a9981fe3f1427985b484d71b2c13586d088eb0c2418a887685eb235c132c9571185089605b82f1083e19dc54c869f08ee119c73f85e508ea3ce421b8265005a00ac0a7814502961cec7bb800f044a43543ba8e8f05e943563eb86cd047608dc1fd42258056008c112807522021b327bbc62b0d9a05e43bc4265816e2a6434f847708ce39fc23a8f3904ca3154306802f09421b2c36787750c5638c4112823b1eee151c8894f77922e152c16e85bb2259099605b8a991cfe11d43eb826485eb435417a8b15962a1c244638c5711b52c5646c8c571189099634f85f7006211dc2338f39086e1794178841f0cee09942a58f9b0b46085463e86d10e0e183c3d58b1484cb17dc01882651eee179410a86cd0e0e43563d582f592460bd458a4265804604a403a812304c93dde315912684cb00c4007912304ca0fea79cca9d087e2acc00f80210b6e20247978c59001215cc62a860d1abb1b3c017822488eb2a6434f80b708ee119c85c8e7f0bfe11d487c847b05e2107c33b8f7721aa44bc3ba8d5d1f3643cc0184d5d8cee107c05b8a990d3e11dc73f846708ea43e4178847b21723ddc86a84370bfe152c79c8d5ca25f02dc54c867705e211dc23d8e7f08ce11d487c90b91eee17fc8978f9b0b4600c489dc73518f944be33b80b7153211dc233847521f242e473f85ff05e211ec7bb8437225e152c6aec0592276008c178867700621cd4140821521e609cc0f881cb04962d641b5913f22823574465913d116d4506461913d115d357636b8d5ca27f231c459913d86120b1a89dc07500621cd489bd123001d44be79c8547225e3e6a79cc54b00ee01fc01180310e6a3ce2830c6d71f393dde2ff841f153a10fc559801f004216dc88980e318b22cec01880090e6a3dcc367860f041a343412f9061226e3ddc5ac8201067644e450dc8ff11e222dc50d8888a27344b448786371e621e341a65137865e0b6c0bf863b121d39fe05b8a990d3e39fc790843708ee443c2dd85471f3644d47f6912ea26b44b448b5133832205f2898c02b0e76447a887c5b10942152c85b910f21bf00ac39d4e7f816e2a6434f8f2108ea119c23d82f1083e19dc73f85bb0ba2437c7cd512f833a4272896d121185e2c3446b512191b62c3c45950f38e6a085436650dfa1f21f0c39a90df0c561b0c2dc803101f2003a86fc7bf051a1f0c39a8779207a44b4879800f1a0a013c02981e102a60fc4100817f21bd435648f8933124e435449650dfa242437c49086111251448689088d7185e2472890c63b0c7a1844890512d851a05e40c8817504960fa4100512b8dae36e273fc5b30b622a6423b8f21086e11ec2a590b7221e1b0c73f51218dae249273fc147027e40f473f89c6953302dc178841f0d6a119c8488a99223344645d44a998d6a188c33b91111532447661e800ea233188c6048adb0bfe1ecc78186cd04ce00c2888d07d1a663cc446b8f370c7942a63118c090ade17ec0188c250d9a19d410a8d0ca123188c6048a9d087e2acc01086d110123f147b950618062072c17c83010652424282ec19d05ad2efe4618853118d2a66157905c8e9b08ec16e40b785e2107c05b87730eee146c294843f1566008434b86b10d961b446278f730e3a1d3438f816d1f8a44ac48c8a9907fa) (ReplayFast.packedGroup 6 0x16bc72b8223162e1b347aa873a99e7014c3518cf30c3a43bc67f8f592206126c250822303321b347ed80230e763d5471d4cff857603f474289950b72426c7aa849b0942008c67f8030a207014c00790ef8946107436584f108f541be733822302fa1284366826f0e7541967cd854e9e67113c20e4e8581fa26546c083630b723e6c09684bb0bc5103e42f840f034936ce198904299ff05340958056989f1c846d9498589421c7c36541819b023e6a0b4c181053a06cc0b4497f893a00c22d0c0211e65103e122836485e3187c310800e80a708ec2d082f11752014a1abc527006203ec2dc405384760d5c88d85cf098a1a7c23b911900a6103c2ea85270b4210442dc8f2f001603fc4fb813f082a25e42dd82f1083e41bc4b48d87046e08e487783f5060633fc8328a83117e2b5c45e423ba20625fc1ab84c5087e446c4bc8c4f12d208ec4c24c4fa20625fc5598357098a10fc29385a1223616e42ea800b1d0a446407f802d08f6440c4bf8ab306ae131421f911b12f23a144b4823b189d4466881897f15660d5c262911b223225e288dd10312fe0d5c262843f0a4e168479051199d0a429a4bfd119085e25fa88cc5a106ae13141789119004603d409683630eee0ae415d8cd70b714466320835705e210bc86d5111912606dc45e510386ae0bc4216910300a5443e0e29132a2073e6c86d87750c56441c6c050dba1b6429a0d4cfbd04362e8c0d49102a1b716a486d89731b01440e1488fbd049543fe7de83648efb0fec3be83f4a1a30aac86845a18b4210541ab85a3129638041358707220200c42ff90ff0bca16ec20f87ab19fd313e627879ea1ff10b42d050db8572085c1b445a186ae0bc402990db12e616942d0836921fe086c7cd8a9ca20317dc2fd8030a1f30ab41bf833321e70d8412f83f6a16f0a4c19183f486af0d5c20a841115f107d614383f503ea09ca7dbc7a308623eda851c1cb04e5419e27284f30ec92be6293880915f2419a79cc35f0da10d5e85b82f100a6428c86d8f3906ad436e73385ad162d0d5e1ab90d50d931dd42d686c886af0d5c25c83570b5a25cc1b4821b0706008a85bc05305e242dc5d1c2b9174542de851805305e2436c86a50ab86ae16b458b897306d2086c11080230252003c85b90aaa1bb11ec86dc5ad12e60d8a86ace83001d0d5e1ab85b6962f0ae458b50b7829e015a851c0531e723f6c10d899505e2428c7af8360a147014c79c83811fb542862d885b3097203d4011509d806203ec1b45083857229c2835c4ef09e619d2533ca6711413ce602982f10a523ce40075069842e008a79cce670eee16bc58b4d5d855a0dfc83140d585ba035416b45a79d063d6223dc6cb04d61cea1abc3570da1014e029897f08f6169c3e8879c88f7014c34d847a98b330d4059447b80a61ab423d4c53805e314a59dc5b10b6e202462a8c590c1a00246ae48578a36444c2a5447b92fe215c02986b320f611ec21b80530d6625fc19989b518422cec2a38f9b05be065c0074d4b90a6235a59dc47b086e11dc28d854b00fe008c03b846710ae443c59d8c51224d2cee0078c5519dd075e0eb82f894ff4494735447b92fe215c02986ad0d661a6c83d805312fe1a6c35986ad08f611dc21f846715662a7442b82f114fe1dcc79c85b094ff008400f8ab31a960ccc05b8a7f16760b5a53fc333161609ac36885210a5238c453f8b609a970ccc5598a19055635cc61a8ead2142352c7ebcc550d953ba6494892f19b6232a6e3c88d15de2292585c26b15f22c2a6acd0a30ae129fe1998a7f07de39f461a80de90af0bc402987cb0f7e17f42ff88569677069c0b686d092ff1a9c02947b985ba0b5c19c8082816f1ddc2db88091675014e05b86410c92014c23b87b908ce1a4435586a312fe3564852892d126a249c38488dd098a3f5a6acc5cf0b76107c6e3906f21c6148468390d31a66224446c87090a6e1dac69b8d589b8f17544bc85cf098a16ec20f839b1dd23fb46e382d70662020c02285750bee17ec2d1906784d600c24bfc0b712fe1ee605b8691016e1a8c3dc4fd7a032255c46447b98f72014c05b8477098a16ec324841f08ce10ec3558fd720ce30142f28d3321c6236452c88daa0cf131486e4fd7a0de3ba683290191b8e016429e88f311d623b466d88bc9b8f3fb484e47b980a602dc21d84c50c92107c2f187b90b7641946e38b0f21b622b2701c0a30061371e4788ad711fd356678288ba80a702dc02987a3087227b26a5c2ab19723ba2063c2f9018e0c02683c8db000e22ca61bc04d001d27de29089f6986b053c0a385b4982b341c4794053816e1a8c05b869100a5286e08d8b3a810b01ec2a540539ab2021405b86490c820bc435584390fae30d450d805315f31284701405385e202dc3208649010a35646e386ab0fae10e461a8a1b08ce11dc02985e50c1a1de42b98aaf0142003c157912315f2438a54cc2150506092a029c0b70d5611ec23b864105e216cc835905120ae1de40298b3b17e2352c86c834294371ddc2948fd7143600bc2508e01182a1b2c3688a990b6a0a5461b4c35805a00ac898873b186a0fec0ab8145004616cc6778fd69f8f2c543d54a1b9f8a286a717c2ab063a0b5a6e3c085016e192435584392032439a57dc8d515f623026acc085016e1aac21c89b521cd286e3668f0b1ab1276e1a4813501d5))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc48841b38dd6126c28084370b9a132a09bc03f0bca04dc3768f9b0eca177c308823b1b9d04de44b80530c220e3c01f86770b1e06d40d981370f5234ec32e8aef09b604f401487ff107221241d784090ee217d4154894e826f439c3d68707036a179449d875b0b763e6c11389170f5a1c1c5198dd50f26220418b85e511aa0dd43f8894d026217cc09b88f715f615e486d41b38bca3ef40d987070f5a0e7c6028351963225d20d9cfbd0bca159c0d48fdd0522086c677908c83533ef47cd81b303520a441a8475b941a3a4c6798dcf223e41e22b3c5e51cc60ab40d98ea921563f720d9cf9b043606cc367403f92222a7c01f41b38b520d9a09dcd870f4500fe1c7890f112e239c308813b0f561c1c389871504761ebc01f81b30ace007c01084a70dd6126c2808c6909961dd42dd85a5122e1ebc1cf884f0f260dac1b188d506ea32b22b3c7af073e184411d86771a8e23fc2fb85fb0062159c45b907d15fa3ef411086d514d1159e2fd85f700620a2c1cf89b5180e346c18d82ab203a32e44fc83f7002e159c3ad8482836719dc1c7813b0f5e0e7c308823b0f561c1c7ab801f00421bac24d850118d2132c3b987750c5618a42dd85b9034e06cc0078e85008e41f48498d1a836718443d587150e261ebc01f81b30f260dac456800f008e0b727abc677027618443d587150e261ebc01f89171a8f1ebc1cf8dd5109e06cc4568c0711aa32b467cc5c91a8d301e73182ad180b0d8c1b080f5217504ee54f813b1221094612987ad04a209640f2413b912e3ecc3088677047604ec186831711ce245c0da884f1baa17942c7909b180a28cc7ab88f6980b230467c88808277245c473884f1baa19dc0da86110bca163c84d87ad146604ec3838f571fe2230447b81b3026222b480e8c0508fa301a80ec31b0556114c227901b1876430a603c31b05561484603901d2036430c438c62910e1436e2908c050ae2114c22780ad226d06d60da87151d61432e25a8636a177086c01150ab843633bc6fac969001d37563708dd51f3906ce3088425109e06242ae863b0fe21fbc3f98423108e06cc6688df50fc1426e30884251d6e1ea409e865d09b63fc67ab85f49f670e3c4874ed192f23f6a750c49b09952bde259878e8abb0de4750423b8cee107c57b823a85c708e4768403f95b2382c2838139007e15741718029129e20e415383ae9eaf17cc4a687f10ab717242ad413b836e04ea2adcdbd0f2506ce00281b3088e1982212c4250dc218da09dc66105d6156c09d85f48813136c2aa84089dd3113c0074d7ba0360bea6bcc0211fe133ce03b8dce8c8f33cc6bc438f9c02191c377861d0ca60e3c6bd8195033e3dcc4bc90989af7380432386ef0c3a194c1c790e7072a35e60d1897917a133ce12286ef0c3a066c6c3849b1ee533b60d189790f452cde46d8957118d0e3e32386ef071d191e3238918913717242e387ee8c8f1aac32348458b7204846c64647966e211444d88dd000e191c45a4b379136232449386a3125a1c24422895711b924ee2c3893a91373ecc44d82ab1c022cdc18e81a10c3a35ec3294b379f66226c323c6a30c8d2bd604f800e94ff0aac32982db0c3e188453f46478c3a0aac7008af50e0e191c67986530d96068c0cd849b0046003c03990ca95eb1eb41cf82ab06362c5430e82ab1eae0be2323c6470de2406244dcfb3108a1a8c70086770d56226c57a4b158c8e35e244dcee919da2c5426f87a91136231c38488c491371c1c1508d2d166e1b546c686f30f1e0424810909b0e121c4444d88eb061a171c6eb896aa13722748748924966f0a8430e8cf30ca61b343658b370346066c106849b06d60d3c72b800f0046038c158807300ae0b64044830304ad33b64ab87ad0f56223c46388c5074e33b469d909b0f221e3c39f84d106ea12b4656509b918a231c30e86d50dba33cc32981a303363dcc007849b0066008c08487f31ad61f847aac6170cb92bd646c88db112222ec7aa87091e0a1db457a493b8a3624ea7d9c8450d56439a7abcde51f6607447ab50818aee11bc2b84af591b2224445d87091e0a06dc5ff8dd70f56185c17486630ab6136c57a499d9b7226744de4b078b762c1a832c61d165d408628d807f20c92c9e2948b269aa7045c6a94b3786921eb41068b369f6705cc6f24f5f86e20a6c1a44f5986260c5c43a4041836a01027aac891061a22ea700c645047521161c786470de2363407a8e01108a3a0e7de8d169c0303d41568e63218e0d9c3608e82908b0e3c6c680f50de61bc470086d50c5a1aac42289331dbe3b9a422c0f50daa19dc4228ee79f7a3a0c36084a306ce297e67f8f5e908b16ec09685d10fae2114840839f14be38ec12f8294908b1e3c49488a1116e232c49788f10e1206dc782873f108a198a741ce830b6e1ddc2938fb306cd316618082f9064a3162746c381047a0d82700c6e7071d345e159902094bf0fdc1fd815b06851d967cd8a0c8b5717f439445a786b612742dc44fd89fa1d921c7c0530b5618743298a5f1a2e38046798e8d12f22f441c780230936169a746c61d048a426c86d8bd09c031874352874b1dcd345e68b879c99ff0aec7464a5f94be068c4bc4cf38a4e43ba2d5c61d0d4633cc70085ab1eaa42ea2d5ce0108f6128c2d685ab0b46126c58b90ab21b933ce30e86a319e6149c2948f590942) (ReplayFast.packedGroup 6 0x128c74988451ead3d267a48916a2631dd432182d69e9300fc15391191e92187425086d30d96083436a913122670e7c3e151318f1e16ec46a88c10b6a0a84071834ea25b17447cd8d8d19ce08e436648678942219a88cc3bf0f8543c62508c28a1d71efc3dd827121e141de0a1814d01bd0a9e48b84cf0b1e244446a8913121e184436b8a311b720a9c7ce5021865e064c16f4ff1865e43327d9d0771e8e231a4c4c49b13113d267a587c29d630a341fa4ea19d62243a56ac01f09922b52728c8f111fe2ae445b472b8e560f043e04c69879a003c57dc52915f5261630e89848dff25e437f8e50870f12848964217870e085a615c7cd171b1cac3de4b3b861a06dc1508c2a95f30c4c61341818b4a060254cc33b07f928fe1e5896796fa003a4b1c62909462be2438c01d2041133e01f871d0f9a16ac267483f8a4e21c2267c7cd1fca3d243de44ab8142003a01fc03f123111fe03d8ece88071b643f78e230592334431a853a872f444c6e7403f9f6600fc48a438f8c2226e44b18636810f141c64e403f922219dc88c8c69007e1b544af8109115a44c438489b91f3a1cfc418818b0956133c6a6403f9222014c88c803f010e0e3c1cb801f0042126c75084fb08f61dcc75c8b3a872f44640439074871f021c0298397223200fc290813720ea126c7508b0b0b6e11ac23e87750ae6259c6b64087872e31a488c85bb0b9e021c47388ad11ee2ae444041fd9e46140c27386ca810f44644bc85d30b9e16ec3088053072e31a41c7803f0d6a19dc2a98521026e27b4146808708fe07f43848a3f0f5629240d788ad080605fc10083230e12226446a44039062136c3848a490c2226e431d86d90806111c423884b107e109c28587dd03721eb409e87e8947f0a347f841fd916623b42858a3e810f44642e989ed071e00fc35a8979051a3aa40298521026e173c63483970baa021c5c685f70b4a168c2fd850308f61dd40078057006215b454c81fd09052e3688c85d313da0e3c01f86b512f20a3475480530a4204dc2ea85cf0b7618441cb8c690cee003c0198a3f171a44cc23881fd0aea430454c80ab21d52ed6453831510f12e3610d8cfe947f22cc44388ed062a019455b876f0a6614f40bf896304962afc10d88da89ef099c0b981e0872f2444898838f007e1ad488c833b002a31a433b839708fa161c23b8581149206bc51f86d509ee27b42e98ea089ef29240d7861109ee1e8a51fc709171a26e227bc33b12f21bdc1468ea904022ed44b488e7001e23dc4568cff0a0e327446a4397807e446427b838513da0e5c1cc8c990ba6126c02984cb08d613ec23d8773167616dc797857289ef44c41c7803f0d6a005451f86d509ed28fe51f87a3223128fe898838f007e1ad488c833b002a31a42e989790dee0a345248a3f035e3c8c281820109ce2ed436751338a4220c451f84411e46140c27285b9220e4302898c03f122544be2c385489d9f146c76744f78e1219dc39f84f7147f19dc3088709047628fa7b6c5211c4131a688c8395071e00fc35a832f0cee3db487a87a30daa31a40bf82d70eee2fda634c9b912212fde1ca82d705be0abc1ca87a30dea257c37b8bf700e6335c8894bf781ea2fdc63450f5865e0e542e789790baa067487a4f6d865e0e5400a8f6d0f46423c4af82ab00f2056c09780e1176616048284f6d9eda0e542e989790f2e0674146909b1532406475481e0a11f1e8c847807912bd3db67b68a5aa233446448c512d90ce06a288dc98b11990a9e3c8878f0462046425885630f221e3c11885c906f60a9c3f75119871e243c01f9118a04f40d4813842d1fd94466489891110a6245a820c8531225409e81a8e7b2082418a0e2c1c5204d388629385291c412b061848ac0824b048c09282d897272e4c7f6510391da214c478503f91fa214c47f47a58fa61e941ff815b147139ee2c38e7a9fbf334481f87d8807f00fc48c42a7884614bc3b882a9054e1f6210bc217032e3f7a86ecf330062003c1108cfea1b70ae41b34ceb82a233aa859c26906c52b562d88ad50b6942ae10983608a6714cc3b8509b865e06741005093864642367658c3b001d41e646a829b1159414e371863904621e42765c2b51d95407615983b320233ef460242c3858614ea7f8c21b19fe3aa40074fdd870e067415682d686e71b8c1b98790807f1ac401f4f699aee1fba799c62b130a3ccc0184f57801a18a48084f43855e064c82c4f338e42448a773c8d5161e22b2754c1910432092a742c6290946219a6fac49b1ccd358e15d8e851e8600c26a3cf69004531a6156905300452e6629080fd05763a1450b83690bf62e625bec62b05722df2610ce671746126c7de4afb85763a12222c713088a19724ccc1db05fd213e03b90d88eb706bc37ec2ab06360be201fc03f1229159e1da8409876e00c20dace67220d06a67cd8fdc807f00fc7d941378c52128c799403f807e1bf401f81b3026e1bb45f28f9b035234cc20481b511b110260d48d331f361b5430881b5114e36ac44841b581ea3b9a0d4cf9b0a36408403f90b2826f244444b838f007e06cc09b8053036a06a21d7cdfb114d06a669981b30f561ebc383839f115a23540c483131f7a30140d482971332373a0dac9170f5e295c6ea884f073e301c46a8c57195a2304084831b1ac6008c6108239032e37d209bc03f0366)) (q (ReplayFast.packedGroup 6 0x6140f451438d4208a2896c5ff079a1efa6e4c9a31b9200c2848c3cd18d140fe4d18c691bc700c451fca3f057603f46f14c6981f62c5c01585ff18d23db62518356947f1cd41108a3f0c523a6e25186d29c9f17f46ff84a10e6626b472b90870b72168453f835d0d9d384e2d08a7e8dff1f3c37f8e4e9a971ebc3d5839f0e0e2df2606c6291d352efe81f88f8971b2efc46548bf812e42423e4ce1311e5021e0438914845318741144087810e24443e48f67181a314c45f88df11c2352c8ad9164917f3d9c6068c530b56179445f917b066645748a18918917f30342d585e5171a240462b88be971b30342d58c531ece17948ab88e722ca2e3266bc2a111812e3628383391719314e35689cc8f9316ac2f288a70f9222cc6068a59117130368bb85aa8f931f248b14add8ee22b744cf4bad83422ad2043c915225a021c48885e5057a18448bb8bad11c2235c3d58709181a236a5d6d17722f20af46998c5518a6183c5d682bd1a660cf448c916501ca3db43bc82b519ae318a8bdc93722921eaa8bcc2bd22c71ab45e28d32981b1a848b14bc58faa0cf41498c0d0c1a05445e251778bfa17fc3e58da30061021e04388d4a2eb0cfc2c58786810f021c47351738faa1ab44ef511b9572222a043c08711ed2e3688d888a8f9317f42ff803107821f245c64bad8b1600543598c790c1a053c0a28baca2a3130c281513f851a067c683512d8b562452529c50114a543ce03385389ec31b6c0c589b89cbb351472e4b618a422d8231fc6410c7d1e6e3cd8bba988b0e4c622459d8a12167273ac2b71ec10e261c48e7488071b6c2014b3b8d062cea6b1c0fd1ac535662908d588c7f186c31f50c1876a43ca7f5c52121811e6e3cd8fea988b007462251298cf63ada784c2bd1e1106e630c81b8a1f3187489650b1876a43e2857c151216131260068c489efb17e47be4b938eee2e4a23fc5d108fd409e28c9026947f1cd451f509b851a426a09bc527026d05a630c8168a1170a6c8944ff3a15e3a4a7d3c51f1f4d2b463138ad09db3186c76c4c6f8c4231ba77ec51f1df939d61558e7498d718ac635472b8f9a1caa381c6210e05312e18d908a94370abc7f9413f827e286a2b5c56b189538d62088e34999b09246664f0f8fe21fbc4a681b90fb1341e19d8f0e83731c340dc865e8e171c2c4a649858dce26125d5c0370b95191e30e86ef0c8e193a2d5cf670b551a065d588e28b5716ac290804f22a20c9c199833d22e644fc8ba877f0ade1f542208d0721c634cc38488bb112206dc3408662a2eb15fc2d55173809e1f2c50251719cc206848b6c20b040e0a1c0f051518b56307c8a848459a6222222d5d1510b5621148adc32d0666456a422c84522ca45b28b7c1a11c5d2b262898ac89cc3066c730516591aa4594488516d809e16ac1998e0d123145ae0d08d7f22d31944710c42f1fd9211602789cd0b5745442d5832d11aa013c8a885ab13be1f2c1938d331c4221128b3c3e3041116ae46a89110b5643ac48c91659182336c48945aba2a2013c2d591638c3a1b9c32690e722c31f543c4829308e61da22d5c7d50f7e16ac7a5515f84d6455219cc3391a614576698915b96c241921a0c3411a6145468759150a2b323a44548c27112545468a89157922e4106487891120822462881c333067a41ea709d10311d12d8615585290a4e384c89e8b60a2a345448ab8303067a245c48788d5115a309c44b5157809e272a041c047023a020a4cfc2970ede267c16c51559c621b428a9c4c909821da28a8c04f139944fe69988d8809f013c7b3913f1221453e182831110ed45361828c269a0f341c498514b84da07828a4c92f0e1224da8a3c91d0e12248a86fc02d21bd3946728888894ff132438246438346339a304c6210c110bd617a89228c7f190c31f8a7e9ae70aac01583bd03b635ca89fc04f0d4e44fa77bc2af1ded45168928aa49a97352c470513f922e44fc027891921d71f2c875513fa27e450a6a5cd4b11b5450e820890ea27f1ab4027513d82d6003a5b8c51b0b9e2dc289bc30511693dee2d88f7b0b71432e1e087c2809f013c48a47038e06066432950978346194a840c1a1212d03fe016800b093a03fc2dc404f809e00fc7bfc7c711c93d2625890ca9c0306747174c0f863e02ca506c733181d16f62788f7e854f12ec2d9404f9e921c1c8408929054e1aac4508677009e34ec01f87330e6a00c409888df1c02133c2de88ff141a232c150830d036e263c174866307424242840c04f054e1aac7a4803f0e6a1ccc30e8e01099e16f40188a0d226e194c7188969210214a4007819b190a23544ce88aca1031de481e816f001e069407c8c598b4216ca506c61d07a221143bb85270a522d7c230800f0b1a005c2418f230a061bc4260865302d63162422c61d0ef2341474985a1108916f630e8521026e42043bc8031028e02ac00785b902de1ae4329404f854e1aac7a4803f0e6a1ccc30e87071c0219dc28d804f227a283447f80310262228446f89290ef240f414b8d05190a232c2de81b71e0a0e8433182e90c324242506c03f054e38047a487330e6a00c489e851b0c3a1de481e91370ca605bc00780f9141a16ec773513d8a3621143798ce7227308e44b4404f8a3604dc2bc90811dea153461f8fed006202940278080a26f1b546c686b90f1e03bc2dd85b4908b) (ReplayFast.packedGroup 6 0x392a6f1c1cf0656407a6edcee3082e3d4a5e2cffb1549254e39886d281ff16e42d8812101fd116e0da835308b617fc1e68ba888b70d4c22d85fd1bc5116e1a981b50dfe2f1422d8f6d036a1a3c3118bc5036a0d4c37f803106a606d439b8e57001e254c5a68f20978b06d41a986ff0a5203f487646ff87963d6a22dc45b00621bfc0da445b86a606d4311800f08b626547ad803088b71cdc22d866c86a706d43118352819f186c3b984570afe2c642b98785019e005a1a9c3531ece03ec0a88bc5162e395a5e2c3531ece06d472a86950bf62f140a880fb00562ce438d8b171bb539561a98f6701f6054458b8e5706a63d9c0a880fb162e06d472a8a7105763a3e78d800e9cab0d4c7b385fb02a203ec58b81b51caa053c2f28e8f001e0aec02b90111b02016424d89a710121b2c2dd87070f5623cc56989009d1f128c1a98f67036a054472a88090b4229fc365870701f617ec2f28451083a13147418a2d11ce1eac74789009ecf0d4c0da8f670a4e14a4290800f0dfe18327b6c6ff00613d9e0da83530d363d547a9860d08ba44127aac4ef09e619b276dc8f322362402568c21b0dda1b32563c66b0ec50d4e0da8623158e06d41a986ff89421cbc4d645a789da13a4568435386a62b1c72b86ff0ef2169c0074ac7836a188c1a981b5076e265434d81b4932b3d4c52089b10cdd259e60e8d628dff14a476d435386a61bfc57d81b50d2a188c4ca87250cda116c4b34995836a1a544ca82b90e363d524cac6ff036a2bec7b38be5001e03d472b89f286a706d472a8afb158e26547b68fd706a53f6e22a8f8492a7116c4a94fd78e5e2df4658845b001d3db64ca81b51caa3db472a8f670de2363480880f51c761ddc36085b89cab1e6c585c7d1141d26560da8fd713292b1e31181b4932b3f6c7098995036a2c2c5638e549fb726547498fdb07022e8c0074e138fa23bea1a9cc0906a6384a4bfc02f005a149c4bf85b09faf26543978e9312cd3db67098f67961638740184ac7958e2df2624c45118913d5633781d302e642721a9c5d31f7225e42ea895f04360d4a7a9c6731e1619b2796c72f15253c6e228842f107d3b8e27684e90cd9342e685888894bf297c60e4e4f848e06aa6e4c61d043636343684bbf977e23ea698c2991dc5342e442888710a6220a67fc651048e19325c6c8cd171a2312585c5ab01f62bec58b800e8b5700ac0168f6c836b06d429080b70bf216ac2bf90b90ae2114c79687c5207d05de1dc87be816f06d40bb85ab0bf617dc2f285211ece15fc5ad8cff2206280458587850cee41ec62880b7181a2a9489384411f8e2b1267fcc1f064e0ccc19e8fc721c5324e49886d7124502de3ba82b1016e003a61dc06505952c2e01883bb18762a1c0078c0d0c5202de2518b0b1c2602dc5ccc01f003a1c12509c26704de1b4a0bbc1b516b606d47b38b99192617ec2bf81770a422e2c5098c0722ad2e662bf85210ade15c4229844f17161484007912517320ed46b14c938bf617dc5cc83b500611fae1838af082ef0ecc1598327036a1fac61d8521167205dc606800e8f371f443cd8efa98a70a24627c1cb041130862178cbc983b42cc1b34c05815e00c2509c00f0162284a5f3c28904112e2e15c8c929633121c20a8f1295370acc1e28f1a835b09140d64a89814e2a221a9cf55214d06d647b81b518a60d4a0dac91111ce0d4c8b981b50a0e22b44878c89118126163ea8b8a86a706d43bd80871ece0d4c3e58e4f147e37221a9c1b51ece455a0dac77b010e2a6c58c8c1d06fe0ccc0da8d270faa42c40d1819b130a450c3738be7001e0d4c86e41b596320ccc0da87cb1a1506d658c83330ef6021c156837f05b230740d1819b06fe0ab40da8c050046177c1db83b5025600c45d8c4a11cae16da58ccb190ef6021c350861d130a450c3738c4f0c9e2ec442f86f9085e3ef467f8031001e0edc6104bb18d42458258cc77b010e2c643e583b9147e44b46ff80309633239c488877b010e06d47de8bb1180a0aec3bb8ba31a62187400784a316321b546c680f5176f3b7c2db4bb1976e1dec0438bb1073e37d445c88cd11460a64182898e9beb0e7c84441b59bea06d25dbc9190ef6021c5db82bb05721ddc30e90c5001e17942518b190b7203d46c64bb78ef6021c5d88a9b1ea606d47de8c05076e0ed40f0906f119a2edc01885e51fad41be3bd808721f63d4e30e8223032a37d47a9906ea1f72a6c3bd8087218a17940da8fbd180a0edc1da80311faf128472b8fd6836b395c0da50c594b2244a6fac6f11be93d4e6c68fbd1ea53f5e2d885b901ea178a5dbc33d0d5236544458bb7002a459a698ca9b122d301e19f8d309633128c7eb8b18976318741d982b3064e303407282f9001e2ec461083831b192f9e21990c5180d0a9615287e086a703f429482ad005a43bc87d82d519fe2f9c1a950fb81fa14a402b8c5d1ac543be037809d00ad351e84880308f931f2447549a78e0a29fc4d3435381fa14a41568fdb15f616e41a9849b1a8d2c2e29384a3161643bc13590fb1e411be637c8b7ea2bb1874156819b1f6126ce00e81a3136506d630e86f1093609ac23d8b0b21f639dc0da85b89ccb0ab47318e6505b2068c03c8022976f1a9c5db515b8ca6014c3274f558b520d92634ca3f1bfe31a401847eb85660be20f4c4431ea900463f587ef0022))) (q (q (ReplayFast.packedGroup 6 0x1c43e187bb07860f7c1f2803101b612847bd4205809242c20bac51b04962ea4311872d12ba41fc0ba41f380922dc20c8c689113905d6520899508ce19d2024c5fd010217fc0188a3f00ea10ec20f8a1f1f86012449c89270e9a05d415b80e5134e183c4878f9d0c7607cc53381890dae22ca0bac075083e10ec2fe80810bfe00c451f8fc3143e17e40c880491272249c3a6873500120f044878f9d02ea1b547cd85a3227505d620f843b0e9a146c2c78f9d0c2208ec0ba847511661b5c45b4175883e10ec7ce86110c7608cc0bf81750a5a22b40c481f3050e08140d78bb5096a0d1c2b14205886e10b47b38205222e11e20f9c8a10dae22720bac8db11be418446b40498bfa17fc01887350a36188c4be8c23009205d42a54191943e01d421d8fc30bfa02042ff80310e6a28fc21b841f08fe3e9c01185a50b46308c10a913b0c1e1dd431186d504863bf449c89270112027c5ac83c104e606bc0c886372215064631b82e9118505d623284770cd902060ba80810a360e1c62d4081943e01d421d817503e610dc216841f0a3624ec5549091001e3254112801d124e22bc0408190915f146c03a842d1552003c64a893b212205d40f98a1f0b0e3c744574927925a247c49986d7124d064621b8225009e10ec49c841f0a361d345a487071d4206bc69c906d0b76064423cc4790a9506460c8828d040908961128764915f013c21d8939086e107c28d858708fe360c011801520de1d345a48707115e016476785bb19e618446e3863b03123cdc5338c2f113922be5ac8ce7177a22ba673cc8516b218446e3863b058e3cdc1b88a66969318ac67786d51f3a22bc46b90b912412aa60ba8a4da16200c249dc17516e107ce216851b04962ea4311872d12ba41fc4ca8467215105d650f8075083e10ec21681751f8607cc2ff85fd13021cd400791230daa249c3a68f9d115e235c6dc8920924f24b448f8b49124d07ce2fe903e82eb17fc2fe872d215226040078467155101d650f851b00ea05d47cd85cd0b9e092c673893b03e6002c15880770a9a15e4526804f218a2af46b18e370e6603fa71bc50308c243ea6b1c07718030ac47f84abd999a3e42526c51b147e0e1c6b141f399ce146c0f9813721b107ce673893b00ea05d412585cf0b9a3e6c2dd8a1f0a3630040278c5b218a140c55e8707149a12042a281f2949b24e42208a4c83e7431441f848521f6003c0ce862b055e086416d81f302f929365268e371c971974308890e9c6f246c49286d7216529364908a4d12512af67cd85d11d0a003c230862b055e065c10c848112e22af2600c5cf03eb28fc0fa48d1a23244cc46848b583ea287c3e1839f116a23465ac8e37224230bc45388d110f2300445d4e3791fe222445b88cb062a2642673c17519ce173c6a3c5bb1a733b9c48b4cf3923a235c6178920976b33cc8908c2f114e234443c88bb176a3af2679c8ff111222dc46583151d79339e03a81752162173c0fa4c5b805a128479a4bbd91ae24841b8914083eb0e1c6a3417580ea146c749817519e643620bacd3900eb42ac03a85a302ea3e6c2e8861d21f23634673873522a905d603a8175143e17f403a85cd0a06168c7cd85ff0bf238b44c08735042a44ec6118ccd0eea188c74890fb134e31745de8481078207d25dec7351e3618ac61141758b0e260439a8c230c56392a03ad0ab0bf2146c0ba80751cf621c46798dcf2226128c24d8f2318b6008c32185ff0bfa287c87d8031001e085431582af221d269e0e58eba80eb01d44c046bd8d563f3a03ac7352156146c6e7911309463f0c2ff85fd00ea18743bc8049001e448c140c6d51872245a03ac7350bf205d4855851b1b9e444c62d8f230936128c2a48587143e3f0c2ff85fd0bca24e487d89a700ea01240228ba700461de410a860f0d7a2ef414088b5925a22d446e891f225624ca140c2810e992ef61e7902885030a045ac83c104e606bc0f6866106d62ef4616c4751e9e21d25decbbd10ea22ac76a88a4934f146c2a485871b9e271c71b89a7001d05d68558174934f00744d3912282eb1cb4311851b0a92373c4be91130092128c0078175185942ae51f898099ff1a4430d8cfe98330cec60c4d398a3644bc69c4e5b8336396a1e5c3cb21553ffe1e78fff21c92aa67fe8aa898b7105c62d474d8e9a24a2881c451083943ee35a8017090938de28d85491c6e373a876c69f04051d3649288b111b244ac48d40ff99de146c01784a101fe003c3678c6300ee38c43a650dd9d2616c42d9849b01de2f9488f50cb81f216e2862c61d19fd0e1e39984a1135a0e1a69cc51b1a7142e66dc8b0f0daa16ec3658e930b66126c88f50b38f1e24a2858c7352195427618f82fa851f0a3c0ce820aa0f71f343df4b718f8e2dc27adc28f0416091c3b14645866a35fa125c72d1752188c7cd88671eb642120f6c28d07ea07b412540538c8a014a7adc3c11eb541be48f8933113e2374464914d1169404625e87a2966b056459a4ffb839a40ca6c1cd831291392e28d85490a9a308c0388e4a9faf0f3c3e143878a3617f439984a1070e16e431491069edb18746904f67842a0a041394ee381263b8a78dc51b0b4a308c2a287750c52435a4e8c6a713a1392e314800e943f1f2c7258da3006217f450f4ee3861606dc1744e55877e0c9c6484e4b8f9617fc72247318e62) (ReplayFast.packedGroup 6 0x20fe017802b050e082452083f48f730cec00a8bfd0912121c0ad84bf0ecf26d481b8022859f0cec00a82cf0142114c22780a5001e2a3401842cf8676005416782091a0e05ac3b3873516be027c0e58031089a1d3239ac1e1005e00ac39a476785620aac0f0802b01710b3e220808905260a1c16783ed20421d9c15882ad001e105c226873b18c50b3e044833b002a1d9c15882ab055e45b405c82cf029a05641fc476785260cec54a86450ec238243e4906307d63b223b0cbbf12011d3600780b90326071c103473588c2002c05c4723813a1bb60ac8bb28d870c5414f8ef28d0f186c348864c8bfb147428f800e8bf30ccc63b45bd872a1f443cf45a58eea43222a1c0350da605e46318f6f005e00ac7df450da2723d5a267c0c50ae911fe3768c330ec10f260d1864e874321e469888a6856f0f243df421589a22d9c39f41998dba372a043c19b22b501260ac8a98806b01240438035168606d209bd159119d03e686387b8810f00d407c8087033216f409b85210092085450b895d0c3a316c07984ce842b00d404380f9033216f43dd87cd172204dc2908049094225742d08a7f1ee1081647888ed161a23a20ccc0f9006a150a09bc0f9010e00d4250847f08a63df207cc035010e081429080311efe424409b80f920723df44fb84a3028e003c2d986091a8d03e60438035040a14840188f7f212203e409b83c317221874027844f207a351c22785211cb216cc404800f028e03bc24d86b90ae2008c23281990ca904de04380490a423dfc01a8f21040a00c484880f9078641ec10a813717221c1c49c8f27056e110481c8f7d13ee43ec007849b028e16cc2dd85e3025a04ac8109134856f392c48842158a4206f20f9c5a114fe3d5a0dec0a50a1903e601a8205010e00c45d4814d08ae278a043c049056e03e4043872d0c4606f425088670da6343422a8674837b0adc01a804901f2021c10285f881f303e46ff83bf11ee00d415b8f7f01f21ccc3dd8dff07be06f402784a1122e07cc30e8867141a1b4c36a8f6f1cc230e20f9c2b71efe03e401a81bd0e661eec3e68917122207cc02488cf117a23a447682a10c222c343b885bb0a0a25720dec035056e3dfc07c84a10e6600b43118c090886219c3698ad51a1a3b6487840f980923dfc15b8205006a03e40de83bf11ce085448b4225864a028c0ac8bb31921085601882151dce30e483c88ad0b761e347498dbf1a0a2d7c4404215a0ca0c6c1128b60837b23dc102908500920adc7bf8917006a08142fc88e7122241ec28388d5118200c40e88913054204c43b886170c320bb40de870d04290bb66a2889b1cb906f61508ba503d22b2410a87d9037a0e8404a82ec81f33dfc15b8049040a00d407c85a5077e41ec3e1870711ee24e448888e703d223542838917121e00c448986110262351458684250ee2273c2e482a91e1d03e647b85fd056e244407c81f38a0e07ca2ffc611161a3eca2fec205006a17e68428ba88b5b05cc0ec45a597520f4401845438e662d4215bc3b9056d133e4c485e2856f0adc634447f8e6611fc3dd42b7806a0ada23fc4a1135a395c8438ed10f2e086c36744799a0e05ac0f044758fe61fbc3f08215012a359a239c0eb0699110e3918b3c870f01bc84043358c4e2a9215bc7c702ed0a160d0833505ad092e14c8e0a844b0aac112423b839e40ca112c0a3213908563fd87d9012a38920c8c215125a064448e42158d0e355c44f4205806a42c20fac00b089e3e020f9c8d5121e23043088f4683a3244433f891283670aac17c8c0f060105d6791903081031cd47eb40358bfe17f401885f911ee06cc07c8a3f0bf201240ba80870bca1cd46f88f7f147e244448b88d51226332456c8441088602240408a511b6e00d461c8ee7115a225c36e878d0b920c4c68f41b38bf223dc07c8a3f02ea09342f289111182235415085070ee2186466488bf15b105d62fc88f701f2188c39a85e502ea3374561417581f2141c3118f7f0e6a28fc2ff85fd0bca332456c8441011231b47818e5704ce1b3436986d5094616b48548917118230e44c582b1205e220207cc04911cd00d62838033006a003c29d841f107d014e3778d0900a6194a072c8e715a623da024c0490e3a287c05580e50ba23e6c5f287cd01f103fe3118a9281cb146c4ae80ff01ca012438e90dd006103fe072872b0091039650f8049015603944c040f985221d82072c0490f9a06cc38e851b05160f0407287670ba22d946e784730a9503965f28023050a1d82055c697099d02061e781d1056a0c0203ac329002a314a02bc2892145012628d8075087610dc02480e502ea020415880771f8607d402781f3040a03fc01680f90b6643bc02b85430156360c6b1801681ff00c460b873301fe3e6a102c0e5216107ce0f9870481cb012403a84370876146c2fc85fd0bfe020400482b100ee00c439a8fff01ca3e9c62e80570b5a03cc0118c7d03e709241238afe81cb3e6c2d18abd18f9020603a842d0092146c86c40498092020428d80e51ea215e42b880ab1499039602480810a3608140f9911901ca1ccc36190cb006107ce102804903e602040fa851b042a1ccc01880f91a8e16ca10ac20503e601d421d8049010208541128c170b7622d2112ca1f00ea107c21d804902ea02040fa89270a3603e42d985bb11a108560fa851b0b0e)) (q (ReplayFast.packedGroup 6 0x426c82c8775051a4064683869f03c2027e13782671f050276215848709061ac427d915109821e8a026c33b009a081404e809f072a06cc5c98a9505ae030c0fd80b907e906ce02681b3040a1acc01f809d204e11ac04f80a107c2003c22787b5014a029c00a860b005e13940f08483213610ac01147b5872a1f1c4c3874d8f3e13242ee409f813e02e604e80a5014206cc10286b3007e01342358101014e0cec00a874d0f6a1ee4143826d0402426c0c98023001e10ac24c844f017210723dcc03107a6114c1bf82ad06ce086c1118023001e10ac60947b5814a029c050833b0a46003c0c981c51ade0f4a3a6c3c10062114c300874d1e2e2e4c29183db1f9a003a3a6c6010add11ae19d8079082b056c5fe40b9813a148c22780a5014e06cc10286b3007e013400a841503ea120c27280310782182a04fc09d014a0284026833b002a027c05c844f0a46120c23584b70c521072235c04d067611ac5fe815b0ecd11ae19d80790186032205ccfed001e064c0e2803108a6120c27d89b505ad027e04e80a5014e02840d9833b002a027c061815b017200c43b3842b001e064c0e240b9805e02e4006842b03c2426c01140b99fda3e5a04fc09d040a1aac0d980a50d62013419d801517fa01e4064842b224a064c0e28031200e455a04ec205009a0cec00a809d013e0aac05c846b00f2030c3a6839507c24344892819d03f6008c1fa842b20361134609474d813a0aac05c81b3040a1acc01f84cb8d621aac2ff446b813a0aac05c81b3040a1acc01f86b10d56312c2ff40b9809a0cec03e8f990a9a3fc42628e7a813b013419d809d1d9201f47cc81590a9a39ec05c84c5180102760d982050d6600fc35886ab009a0cec00a809d1cfa02e406182b1152a17fa01fc035007d027610286ab20a21ac40d9804d06760054016802b013a05340ac814f17fa01e406480210e9a119c2358e9108c2105c26584c9001a3dcc1ab8a230bb5132e0a680c9186a132c4af85fe8e9b053406486b10d561d34892842b0906130426184b7186a17fc1ca87a28e9b053406486ab0d620f843a684831e46130461a85fe8e9b0f840068ab3153a30d417b8f428e6b142428388f48bff244c48b890f1e522c321f0c193055e0e5482c42f786d621e2102c1b3009a0cec00a82f7005a0294051815922e23b24102800d1e290816026833b05ee05645fe8079014a06cc0518015005a39e40a3814d224a08148b6848705a2067416a8e91082e008c261836322bd0bde0d9804d0676005417b8bfd0f72219c2ff803108a631e422684f10e9a0024158809f152a0784104829307e60f843e091568bff01343dc81b3067600541438d070412064c0e5873501423ba217bc1b3009a0cec00a807d00de01e406182f7224a0814243844d089e00c405c8287189d0bde00681931cc22a2c018874d08a63c4a102d125085626d4011828d05ed06ce026833b002a1a7c79f87b7036600c422a87b90912121c03e806f224a139c2178b19148e290c05c41b38d3e0cec00a8f3f009a02740a68159001e2ff422880790912121c25f80c9936a3ac4011404d867600542c381b30d3e3cfc026802d0bfe0dac1ca87b51369013600a833b03661a7c3db8205019203342c085870b1600c422a804d136a1f6c16f81eb0ce61dd47f847db936a1a7c3db803108aa089455680b900160ac454a843f07fe121427f87d6809b06cc34f8015009a11f23dbc1cd050e08223dac09d001e3ff422890450a4e21e22ffc0c903661a7c19d80151e7e033416f883f006202740a6800f1ffa0fd422881eb0ce511f622a82cf89f61212026c0c90366089434f833b002a3cfc2c3842b098a003c1588051009a2a5416c8ab306d616dc43c4225844a41ca102c1b30d3e032419d820505be341c1eb83ed15b5089621c8b20840b06cc34f833b002a3cfc112828703d60812112c69f0412073407f83c3029e2ea207fc73901fd08167cf8031013a003c7fe8e48836703342c080c906760b3c44d82df040a0ee458483f5166641440a381eb03650816167833b0192161c2c080cd002a219c44d88bf0f8e22bc16f803508fa0fd40fd8287122e3ca446a82050062089448885ff121d081601a82052002139427787db208d11f601a88bf0f8e176c16f819d20421edc3da83c107860efc1f1803120a20bdc097847d08de008c24a84f4917f0fe41e183bf017222d615882d8915f1f344fa489b859e00d42c3836b072a21e648b8f290f250b3e00a833b0192219c44d82cf05be0e548ab4867a1021aac8b842cf867603242c0889b115e068443c9157136a2a5462582b10172053459a81fb059e219a457c77520762a540d0915691370334064833b002a0a4c3588f0d1a0e05ac17b89b5072621e42808ae3001e1c8c5f28fa90ec521e60c981a1019221e400788af0856226c8ab48af832621e4007858101920cec00a8395152a312c3bb80b9029a2cd40fd82cf2089226e00a86b10a020b3c24248798342032419d80150562027c54a91570d62140416781930342121421584c7001e0ac454a915705261d8c104826f03c1219e2c09051032606740d0858b019203342c3833b002a26d4011883f05ee04bc149817510ce121421f800b017200b40a6873b07f21f5c511879702f5219e2c08503005a219c60080b890cf0aac7f842f7907e08241fa82f703c1) (q (ReplayFast.packedGroup 6 0x5d6794891681ab368437240d38c461a746f140c9829e02e204fc61b148e24fc1de89b0813b1144217848480df008c50a8b7e8093005419d87b70526412c683803102b201241238239048a07b483b8a910cd611a47ad4049802a0134149833b2096341c0e4806f02b2008c0d5809d227a11442178485013e01241ff814d0252035a04fc7550d0d027619d806d0e4501be00f80210a0206ac21c86fb158e1212026c33b002a01343dc809f0d3e1edc79f80c900460274149904b1a0e034c018815901ae01bc23584512279034e280847d0e4a131c3b1409d813a161c3dc80c90046013404f801506761a7c3db80d3056201bc3918031044a2ecc22a847d02ea131c06a820902f60dfc68686cf002a027c34f833b0f6e034c0378723202905ee19d80d300de22d206ac3eb05b1034e3dc80c90046027c19d80150d3e3cfc0d980d308a2003a069c7b90192008c04f833b002a1a7c79f87b7009a003c16786ed013a034c3dc80c90046005404f869f090a130c2c38b2102ea035419d87b70b161894167867302f60b540f583f507fe0f0c3eb417b8192027c19d80150d3e3cfc4308f7281ab1ee40648023013e0cec00a869f1e7e1edc22682f100de003c228842b0909032604f869f0f69027e3dc809d0b02161c2c5804d067600540e2839507b2027c23b846f01aa1d9c011806f01a6067484d83e1019238bc8a540d5872a0cec06a8a9520420ac400786070976404206ac395067601bc06983e1001e035414383f504e209a43148f8281ab01bc1f0800f01a600fc1ca833b0926078406a84cb0c0a05ec43082d7040204143ba877702a60f8c647417b899600b439d802103f60fd41db895f093205ea06ac06f07c2003c1ca80310922181c2ff80d48c0f1dd43bb841c8bff01641ca82d111ce1cd4740908e892743440f889ea813f07143dc809d0b0e0cec00a809f051a0a1c01182f100de0f84007844d08562b8c242841909261de2265c7c707860fe2249c2ab05a245b2178c395009a0cec00a8a9517664084158815905e1027e0e287b906760054104849318962a5423c8775013d124e3dc8d07033a008c0c9833b002a08240e28395013a01bc069913d107e132c167444d872a130426187a287b30e543dc809d0b0e0cec14986b1153e28e43d28e4109821772178c00f059f10ac018844d059d071604e85870b160cec00a81c508820bc4433849305263c340d7891507b212fe487841b8cf62442178c09d038a11a4232846f0882161c2c5833b002a01bc06984bf05e2106c0c982d5001e113401884cb04120a4c2ff80350fae0fe40a883b71fe5132e0f5860703c1106e2c5833b002a081c68381af052624e41ecc9111496243a178c1a11cc21944571800e838b0cec00a83d900de071435582f0838b02741ec80d300de1ee432281c5005e161c2c5804d0676005420d84cb041211e4683816b14a20b5423587d715950f663dc8645038a00bc04e85870b16013419d801510ce2ecc20d84cb08f227e415583d905b11ee6026833b00f2056c5d94645809a0cec00a86450d5645c415583bd1d1235fa322c04d002a0cec0ac80d7005602742c3858b0836132c683847905aa181e1de8b3489970a4c249c5ff006a455a23cc33b002a11e410441c5813a16042c3858b067600540e2806f0062219c3b382870926106e358841a892700c405c820914823c2c13384930a021d8c2638484892717fc0ba8afb15aa1b3a0e2c09d0b16124c0e2803f006212fe02680150676035c143883f05aa341a0e2c09d0b0e132c00a833b038a02742c3804d08d617fc8b88db7006111ae19d8015051e11ac0114493802a0cec0e2809d0b0e034c4338767092617fc358846a8927160405c85870b16005401f846b02ea003c72b842b0b621304242446b802a140424281b38856003a04ec04d0676005406e846b183201f40378159013a06cc24981c50c0e19143e087b9006a02dc01f84be8f83124c0268c1902b2005419d869f0f6e00c23dcc4cb097f39e42438949097e0a3c0114645809a005419d80dd00de06cc60c815909260714303809d00fa11ac00784510832105c32284cb009a306400a833b01ba01bc23581b3092605640e28607001e114420b80311b6e0a1c73c916d0412067478582670046130c3674645806a02dc01f85b11e4a39e2303cee90ae9124e3dc81b3013a005419d804d01ba01bc03e805908d6191401a80b7007e181c3e0828d004613ec249848b083e131421c85b1151e1f223e0c7b9009a005419d80dd00fa00d405b803f00de11ac1048d0702d6003c0d0819d1cae113458c904500451ee623580150d3e115424484fb00461ed60ce828d1a0d191604e804d002a0cec06e806f00fa132c30385ff05e345c417882ab0c89181e19d8015052613fc1048d07091205ac226800e8367027402680150676037403e81b318f21aac358869f0d66106e01f85fe8367013460c8159002a0cec06e806f0172071477480150676013460c8159038a06cc20d41c583260714018441b802a0cec02680dd040b01bc00741b38172148c2b940b98c0e00d4306409d813a013400a833b01ba01bc03e846b07c2003c20d84191de2005419d804d01ba01bc03e846b07c2003c60c8159089a00c4143841b082e284c100409d802a0cec02680dd00de01f423583e1001e0e5404e8023033a) (ReplayFast.packedGroup 6 0x3a8c49588cd07fe0c0c20488e105422a4c4fa898f11452a4e4708db911711026390871f08112a3e2ed812e951b05d43c74a8b8ee62a0636684ed0da129fe3978c1094cf1dcc2918521097b1b3436984bd094929863bb83df06660fa419f89c706c529363bf878507be0fa45d14a4786462882520c3c51bb928fe2c4833f0f0928d619f89e892b325647f04983930636a2511c98d11ed283e22d85db0fa2283c5dd84c9070a3fa41cf83b9067a177409383ff0526244448c89130e121ec419e8a011901287e1b18e8d0242008a50bc3851c262eec3e8879b0dea3fa2509cfbd06c51fae14c87ea8acb0c8473081a11ae60aac7358a61016615945974a0d8c362a847c6864e940f09841fe49fb824a05724f9c52713e527de11190da93d723044eecc5711a9273e30b8cc48a3f147c28e800f0ee61af621d86bc934f11442168480931315cc26b856e91bb186c348869c8e0b091c0d3469d9eaa3d4a265c693139d117e3bb8e3c81ef409422f803106fe0edc07b8b088827188c25e8f63134d0bd63c78936850f1b541b58791122d09a630382d683f70edc1b041f18cda07c433a41f99ede09a42044123865e0e5409181eb0dea257c37b815b00f236cc16f902118960ab4158800f05ea1f1c3cb812f03f20fd47d5814907a6041c251895283f30a1c0fd81f913ba051c06b42f587fe0fe414381fb03f2369c4ee41eb8eea189431382051529048e19782f50e0a07ac0918395065e104c16f82d92042312c1568a5b001e132487a8767024e0ffc1fc828703f60e7c4ee84cb190218163d78f768827048c38290031c9907ae209869f02460e54382832f1c9a132480182df05b240843b38775204a049c33981eb07fd104e19782f585622a54039895e82471a7c2098797072a0cbc311895f0c0a01cc09182d70ef2064c291800e8247257c3cb8605024601cc31187310dde1f4c3e3869d072a0cbc36a8777055e0ab4155800f204a2774336870713120fd413a82f513d61eb459b88c1074a1d0434288dc93d724c449a86850e8126260a88b528c0b188c398895f072a0cbc16f82d920420ab4158800f204a2774339815703d62622209c7970f8e0e54382832f0c46257c398841305be0b648108c4b055a0ac400789dd02ae04bc0a480ef07ea32040f58baf1eed104e38286230e62257c3e38797065e0474039812308261ddc15782ad05560b4400780b517ee18146408f7713ba28ac0a949dd8c4600c46ed8d928827257c03986230dea1c1434e858d0fa60e5419782d70ef2064c0078413083219b4339872f03de140c24549cf8c3635fa34ec69d0fa2281a382c70503da131c26489dd139e07240c9862702fa1aec34f866e93c71a64149820293bb01dc28f854e939f003c382851d0c4a1de20f6c32f18ee26d40f647058d3e1c124d8c5e918ad26ae3c7890b11fd1c1638282af0eee01dc311800f085a114488189a78d7219b2382c6230d3e26ac39889a71f1e1c124d5c7770a3e14747ca8e7e8e0b0cbc7c390731fe21c1438d8e3e934f0cbc7c38c9916d22a5481087770562319c0074989825e05241fa49818d321c6c311866d088222fc0d7893b119a24d446880491a2a222c480830f01262ee24aec71b0c461bac3b184b70d9524fe07785b688070464201493b839e1a6445f493991de16fc4844927836e2d8a47ac6230e4a1f3458e8ec509d641ac7ec89aa91a3115463048bf8c46277245ac7cb13bd22be474868511d908de11b829491370c7c65c486793f6095a432c16b03b111367cd8e7a847708ec22681cf127e26c40a682fd08ba341241fc035107e1b343658f6f00423d8a41fc0350de21bcc7b18f6f0da50e5e7cd839684bb1eac12e87ae906b1aac52a47db8c3a1bbc7b247c1898a2a023dbc33313d10d4e19082d881f31f4407c423d84362da207cc38b0f4208f407c80350b9e0d4a11ec38b0f421edc156800917c600740958e2681f30e2c3cf87a109921edc1568e2b047a2da401180f9025605b471347bf855a0e2c7e08e6c8f7331e44a447b78716274a3dac7c5066616f41ca89870f6a1f1453b47b58f6a0fe43df8127174d1ed61e183c11c5a0ffc12182948f4b1f2c3c1cda31e2e391c018473587361e7a391c55d03321fc238ac2c9058a045411a88348ddb0c343c144db94ae1c4c26d86628b271db414e829f0fc2330c3ff87150cbd08ae377861d0b2501060db830d0d06197c3b682e905ca04e430b86631a76024c04a894f0fb2353c020420f869e2dd4115820e8dcb16140bd466b8daa3e72322c5e914b117fe2a684c516ad16761558d7e89af15b40a78f528987018c29c449386d637b2248c51912f911de2b98c65014a182a237c61b1b3e32c2235ccfd1a2a0294809444d927e11740e786930c362db411d8e75001e0ad45b98c6f18090b0626282dd218e151c2ee40d59f6a152a034c51d086a153c666865280730cbc7ee40038a1237b43c78537046a045425987ef0fce006c405884310ca000c03482c101aa1dc2001c00300723a721f5c003006e16746ad84d7091d0f8e15586231bc50116552804517890f8627580c887b323dc28388e685e3305401a82cf859e1cd447142cf8e6a2e0a122c695139908967dc897506c5080646d88d7106223620f6d05d004507163cf8ccb0f4106ce36c8eaa8357068c011419d839e27220bdc7d51469)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154354851f0ca101562a180550dde0f5403986f31b1a1bc4373828120fa0c9c1d98e831f7a046c3d083f485030a0402a83d5016e1b9c36a832d0a52102474389068a533a1c4824409816e1c241938c1f07d332043d5432d80aa0cb41ea80730de2434c1938e831442307c70d42bb80b237aa140c05507aa01cc45c80b7121a1bbc3538281057614fa140c93711e616fc1968327183e3b6a02ac6ef016e0f5437386d500aa343c2a182810dce01548444281921a3a1c479405580e60e7c353805508120f5405b86e707d215fc14044098de218747de840887d301541cf83d500e60fa2140c28121c50fa6353861d10da1dfc1f48d3311aa10265d1852914e101563538543073e0f5403980b70de21bbc373861d00aa15fc60f89451a661dfc1f48ba311a9015660387770d4e14ac65e842f001e01540ba840914260a021f8c6a710da1dfc1f883e9151d150e3538585087619446038519002e36221eac6a707aa1f2c3bf4529984225d21eac5290f4e01cc05b86f30de21bbc37386d50c3a1a9c2c5857f002e0bc43e58da31c1a0a542fc90eb0a860dac1ea87bd0e664544438841f197a1214006846090e305d429b8bc08a87368c6758031146e3194275852b0a861de22fcc7cb168e28e47de8ceb146d177e35388b48acb1f2c4ec45298f96274205ac99b0169149e2c2854c80e71a9c1998e0d00e50bd661e8c4d001d01ce03982ad0de2398c37780b70de6363437386d50bf20ccc16c85df06c60e7c0ba908905e901ce039833310dd01ce03982ab0dde1b9c29386ef016e1b5454640738dde02dc3798d8d0de21b9c36a861d06662c5472f89b51b660b640ba80730aca1e3c293c9371252346c5a1428199023f1a131c3ff04c60fe205bc6f3006a03f414085270a5228bc05b45298a4e0a0430e868f164e0ccc7308e8e8a4f0a0430e887105562d4457085290a4e003c0cd81d502fa1aec76c4b518dde245c3738d8d050221c436a80350dde0aac3c8836b0fae0c6c5a8812521120e7c1fc4b53874a2302438cb3d122a21c45a8c035123121c607e88d510e22304187830d050222045a4c04d112d21c646086e70502363415083a512ae375c5198bdb169210ec4384b49922618344734b43a2921eb2599c33d1bc11cc63988b3285031bbc07e8280945f05e428d861d187a1824007460d8ff60bb2079c0f3001d0e5e7308a5f05b105e628d84a3086a0e5a07ecb3d01fa363436a879101ea0dac4fb80350daa2d0c0a88edf176218340188521145e05e25a1c36b0daa0d941b186c10eee2eda59ec6ef122d259e4ba8a7081fb363407a86f101fa3ef44fb40fd9b1a03d44f989750de61bbc82f80fd001e3334095852912cd03f682f8e57094216e409080fd004639dc0074b378a0e28a259ac3311cc92cce79680308f7f04ac5b485cf00ee08e43df4637872a296c3cf812b12bd14be3b5878f0a5e18da58cc4c907f20fdc093824300452bfe4c384c90f3d098e1318ff4954f01f44c38331154e3e1c5b44afd80f617442a5496d80fa25b23cec16b03b907160e2838d12ee2da43ce4afb87720fe2050c0a11ff926560a88994819f115c0678acf128a2b02579c5850f112b8e440830711812b56809867095832b04521414387fe0fdc0a18e2c95a709b40ef4acb806202942ba4ac7930a34ca533cd0b11151ca6300872894031ecc4a28fc514cd22ee29285230ad2180c3d990a886570cac50047cf839227223c0c03101460ef464843e78d5a0f9a374c5150fe50f9e37483e6874322ec1d088ce815302a400743e78f9e1e743cf89ed0f9e1e041f391528f831f043ce4ac18afe1a6c22b895509e6262251cc7cb1d850e2e156838b1bde0d9c023811d0f7d1be635186f88ebf38a46228a3887db1d8c1f6875e943f13246668a1e91e3113c2c089408f430acc14a82c184be0d82029c6ef0c3a337c02982c08e9b0e7400e86ef17a2337c86382b1855e0ac237bc74d0f4116f63e88395193616f45f186f711e12af678b8d8f16aa00c2556c7b9129215bc2ba802d1f112aa62bf86a715e6115c53984e712912a761998d9a953318840d24a9380f20c7c16c42c185821e8a52fc073001d29762959082949b020c16c4a3789e602e24f7c7d117f525ce0d582d685630ab41588f730822003a499c3f907fe098c14a48f1825627ba0bcca5f183a05e44b94749839e1a645bb8fe1029a3c448098627039e1a643388fa100620a2462990ed08da393c3b1453f8a7e19462c28f6c8a7f18742fe8749032a194429f8a368e93238428d82bd0e9224dc1b888f10daa24863c8893691e31874326864f22be217c45bce3509da1b323a4c61d0dde3424326915f10be38d42768a5c85770af415d85fd0b0a293215dc61d171629c465e82bb18811d1e0068009227a199c327467da2be194a204cedb1171100e4a28ade859b019418a86db059a14ec531876f08050b3603283151c4618d436182cd0232365a1c7c6110c2a0702143c6e717ca1ba436a87070e421c7c38d87470e9200c40a18287077a102449089290cfa22dc494892102860ffc57e88a1071e0cf4499438f873e248449488cb116e2bf4450833b11122b0487e808b0cf604247ce838f083e23c428c8579187d19f630888cb13ea228433e8aee931f0ab41b344098e3a1c6c37487210e3e00c414383bd02861d243a386d5073e) (ReplayFast.packedGroup 6 0x33da530c5c50f2529764a28d0294770aac7768df91971286619e8585170d28362168eb50a99282e626800e81a7034c0da497f8b4225fa4c9c0fb1325279e34c803e93831a7c4d4c1cf00ee407a49fc9451a25241e2c084830916115c01f40b19636275c0a780b08fb70aac83847858bfa15e481a885d0a9a30fc00b800f0046113c51d4647943612aa2dec691007d162e30e80b722b511be30a8e5288d31aac3ed412d9cae04b4094893f0946435a232c1d71c060bea1f8c0710a990d4e006862b169902ce0ca819f004603cc3b2404b80aa012c34d85bd22ad012e02a85bd0666279c3c2858b009606d453382cf06a60aac0598eaf0ca228621a9cc810ec2262c5c6404b80aa2b3431183330f0a162c4f383530e0e19bc760804a86a703e431189191902116c46a89c1113103e63d5891880ab01545aa80f900ab187435383331cc20d4c02a864f0c9a068c21c842f056226d44d4802286a71a9c1998e61159a282c1a9846f08a211945d7868686a71a9c5668333141a068c50583530d0e241c23491510e5e32c21a9c6a70666398421c842f136a008c52f835281f318743538bbd145a03e41938ac121ce28843238e1b0de23a0a07cca2d0c3a03e43538a931a6623543238a5d1b1a32f4237842f08ca259c078877f141629841f84bbd8d4e01543234ac19582115c56789448c8f187432340878c3a02dc0438bb2977310e42454bb797ea238a45bce31005e38d2323c8b70c9d03e635380f90c8e187468486ef116f217c32688b70da1191e5aa80f98d4e03e432380f9176b1a9c30e8d090dde457c3268e35087210bc0178e3116992ece72b8778942f0ecc50b4acd855631247f64a3b8982120a328cec1008902ce19983bd0ca23d74059465185560ccc17e8e6b1d8205ac2c28acd07b628ea059c0b30ca12ec628e854b0a9201ec4af8fb6943b01f450e4baf8de236344da89a994be26a24e0c321055627040254bab893210725d4c14907a12e4615682f5044625c44fb4b4d8d9a1b4427684a490df0d841e383c50061151e603886f06660cf400b8546920f0c9c7c28fdb08a2406c68281d705f20bec48380308dff00bc01580b90dfd1aa65a689950d5113be2778b4c9707003c16c4a79867e29e25bfca211c36345a5b8c4411795050e5b48ccd0486050a364c6c90b9a4072364c2b3181a1b225b6cac512ae0802364c51b1672325482f91070a5616dc6c88031215e1b225b3c68f195d2d8638d86cc932f265c60e85b30b6e13ac018499781f6265a517c3771a7e35f250ec069034628742a682d9086a3fb2034c2db00d20b7a325c06b00022eaa2a3c43b0d4e1614245848709c628ba2a0c97515bd0d4e155835280d31dd40348fec827704ec1cdcb690736151a09dc5410276285403f839d0a9e192c21a904882772d8409d8a130ca60b543d14a138c42284a5b0c5410a9e04ee21e813a8a8f17645b48a150346151c16e87751fda1c0e21a86528a8f2da40d185d9142a151c32987031425237667e8581014a23742b74b559a66116c46a4b518c464412552c12906c91c362e287f28e171c34385404b8ef22a9422f804b1ff239a25a3c5e521d519868a788750616229232ece1711a9157e31280ac8123143c2f580910abd000e2df800284b7198412d865c96870c7c6c54b3380e20372574c3230b0200542fc807515d225140ac8cc718f200c2593c5c517b9278e0f68ff10256178a4a1c19313c502864a185730ade0294050869c89fb404c3b143d7936a0f5c27e4b158be63a92582c2ab1af52bf680d810694af0a44011414794ae051c1e84a57986e051c00541b38fde06cc0c5863c8e27295c3898de695ef3c4417c4ae79e6612aa556c1830c752aa618482991bad11fe45f847f1a190afe308877114620afc3c84a998d362c12549c57f08ae2ab45998016951f307c554833d002d2a360d788be93830c8415581d505f227040a6c14d01652a262c48eb494f70cf45274a4182d60692069c07701a528d668280d2944f17c451347eb82fe1faa517c43b22a2140c52a865500422a62512c589196916762ce90811cc2284e30f800e9397162c51a46a18d42272a4f8c76d0cb60ba24ecc1830a6635d24cdc95f2131251e14987cd077e29444a38a25028240224a3c3bf06460fda2a0c541033617f22e4c5c90985241e0ea80a8920b171c57b8ad691733754894896a813f1a4c04f8e968007000c6f5489b853e017c16445338ed61dbc299487191861a1446348458af234823d0ccd900e11c265698e1503bd1aa63e287bc8cf317f43bc46519fda45120fac52303e917e615a8a888ad719e47b045438a362bf229fc2ab1525113628d844c8a570acc52041078556226a080c72d15cd01de4f88d04801f01dc00740f181e2003a056c0ad001d01b6036800e80e301c4007404b8096003a023c047001d0146028800e806700cc007400b80160402082c00b020d0026004810487a3002408040b1801202c2059c00901650e1e15584091136029c77683d1079e3fbc63d900b0c12076c1c3800e8a53114c2c085748a4b363454544098eee29ec0578525014e15ac2918777077e1f0c39990c2810300bc01580b901010f5600a8946865b17ac04bc09715b101ce05b86ef0daa01cc02a811b065a0cf40ba83d50f1e21121eac17501761e3c728432d80aa0a0619e8c1e8237)) (q (ReplayFast.packedGroup 6 0x8b65f88146844f1b9c5aa419593da2b920bec42d0a9905e63118c9682cb352413d41638c3a0f22075c2ab1ce503667f681ec8133188c6d6406b865e218202dc61d016e16f452a4043894625d201dc265123200960be8165007605fc06c83710f26095401285c500d6225c149890313ce341a012cdb906e21e4c25a803b04660a6c3f38817000e078c406877100b60094000816306920d341d480ea804b00ec6dc823306e21e4c25a87f710561f9c40b829b0b96010c0758025026a02620b2c16501b20dc414d8179125a221c784805b1b7e06520bcc17d000e078c0bc805b06e21e2c3c981750a5a065443f4179807605fc0bc858f02fa0dc46dc803b044e243c31a822d14c62202116c19510f5089e296817d0b1e22040cacdb906e21e4c25a803b04660a6c18a8bd70ac505f606c891482f31b9c4ce406b807636e411983710f2612d40b28af906260d1c431405b807636e411983710f2612d4384870c80770a6c1b882cb02ca36e43c984b5022e016c316886305360dc41658793022e36e45a7826501b208b4696834d026a00dc01d85bf187603ac40a881d00d624d41d2822680d70a6c1b882cb0f26045c6dc822d069a00dc6968135007616fc075881318761b5412a8b4f04ca0c4c44b806b110214b41cf85bb0f1624640ba8963127632cc68289111f26347447b406b8612230201dc29b06e20b2c6dc822d069a00dc0718d2d026a00ec02d8793022e1b5412a8059169e0c0c3c5817906260c2418a8771112e01ac3078807102203ac2c788c102ea1a940be864f0c9a065421a8d0521ae2bd4440417981b205e447742279e120c620bcc2551b721b5469e805a82cf02a4018403b80b60a6c1b882cb0f26045c6dc8b4f02ca03641a285050a6200ec0b38227045a34b41a681350b2a03ac40a880300d60c5418388ef1212232430e81791a6d059e3168d5280b70a6c1b882cb0f26045c5a780d900b614c401d816700d60c5448a416786e21e4c6dc84b504ca0a6c403880b10221f9c6bb822d1a5a248c1a683a90b2a03aa02dc29b06e20b2c3c981171b7212d45a780d90ee2059c18a805b123e36847b4416785361dc46dc837105961e4c08b84b504aa2d3c0b2826501b20af4163891f1246218c189910b045a34b444b893b069a246c01b86190c2e1f8c3f28817101620ac0b38ded00d50b1e1b88793022e36e425a829b1aee35d43f387f7102e202c415864b0b9616fc34a425582ca244a0bec7730eee17f40ca817d20b5059606c8371053636e43c98d430daa12d436b82c70a5a11cc2e28165169e0b2c3f387f7101620ac32583150622247c23f889e82cb11cc1b882651a861e4c6dc84b50b8a1fdc41582550b2a207c14d82bd0ee23c1c0b2447384ca0af478387f908e636e436b83710f26350c4ea47f9868a0af406c82651b721b5436b82c7123e11fc85242c781b20b1c13288ef05da1fe4408855d126a24e41b887931b720a6c784890d059614c402f86950ee2059c1a542c7927209946dc86d71a860dc43c98473058e23cc78489d5921a043c845825502c637a4414490d9b721b5c1b88793096a350c14d87e70fee203440b881f10561dc40c7825500862432163c4731b721b5c1b88793096a350c14d855d05da1fdc40887f9103e095434a82c70626063c000890d82c6276a34ac55d06e21e4c6dc829b0a62017c3b880eb026a1a52239c37104ca1e4c2dd8db9096a1b546a1829b057a2d3c165830306260c5408b88970fce1fdc3f98817101620ac325853100be1dc434a839f02ce243484a89631a0a2ddc703892a82cf0e9c1d4816708e51a567af8a6b0d2a059a49cc37101b209943c98db9096a350c14d858f1bda171449c88f30fce1fdc3f9880b10563c243848b4f05960c54325470986e21e4c2e28db9096a0a6c38489d4813302647af425586e20a6c1a5908b04aa02624eac80d0ee126f630e90be932b1a94738463189d638d4329426584ca00d41b88793121e187406c89150f1605d46dc86d50c6200d430e878b02ea0c4c41a88968e13165428a8163211511fe30e883484cb28d43e68a351b721c7436a87bd0e123c5c7a540d984ca03646dc847f169621ce48986d7121d2036119880d02c91c263dd87bd073e05447af80b9041a13ac36740d981b200d4132c265123119067aa899481b303643c58b0f0b0a05d22b2c7bd1caa1ccc06440d981b209942b2891882fb08340b98b2d069103661b8829b04ca1abc48c8b4506060b1c02c89bd02fe1f2c3bf89d5006a1e2c6dc8793046616ec25a8175068e1fdc2a8854b103e190428287770bfa1dc4384816502fa08341a6803701b22442357c33d17850c1615e8661111e0c1c439426588fe0dc413287d516c2243c5798b4f060a225c3578e6f144a2b8a182c311060a220465288c095e70624579889696c309943ea89d108fd09961328a35a256244a34ac02501d5099634a847f0a8e1e9c23f891b228e001c7e982648d2b11fc6dc86d506e2243c347861b0c9e2d9c51f817f086a22045a78311060e225c51a88c088ff0dc414d82bd16c206d4473847f121e186c6dc86d522b605fc1658c07134111fe89589130faa44ac4898b61036a188c5b081b522561a541a28db90daa1c6c23f86cc8d2b1a544894b618f1605d45874b558c462d824cec61d22b518c621d899c82cb18c40b24ac1880a) (ReplayFast.packedGroup 6 0xf4415820e83d704343bd80e50662056c0ac81eb05b6113c7f6825f01a208141a58501120e131c799434b936a008c0cb82d684bf03942278fed066243340ac80e508a600c4145844f1fda1dec055825f02b614842c083310a020d2c2f285710196241c25c84c51ab10d2e16c803506d60fbc3b48bc70daa1c1c3d5892085b702ac12f85210b020b6c28084890693032c2b942db82b614842c09027066226d42f1802305b60b7c0cb857301963cbc2558c73090d0b6e29085810583030c2b942958b022e4c2ba80c305b1097e0ac821d1026440412f421d855a0dfc227845300620ed460e8b9f043a441a0f5c0e5040207ac12fc5210b0215ba0f5c33101ca043401a88c103d608042c0852108ae113c8ab8a1b095615c2100c0e52202179401a810d0ef61f5c460833104020dfc15690c0840300d44ee891883d700d43bd87d7123214848138581066203440618cfd007e07ac2f291010f7211042278fed040a398462b820106fe43020f5c52119fa00fc2c085751e4e113c48382051cc23c82086c0e50b02230402683310ef60e5408680350a422a7c0f5815b02b2097c06880c319fa00fc14a8b930a5215d416b8031088218dc405879d07ca0fcc1718fa5173e0b0214ac5810f72113c623820484bf14841ca82df152a202c6238fed05c61c144b441eb81ca1604026833104be2a545c981eb0baa0a5212fc0e5009a01e40f58295072a0cc42c08b9305ae013403c880b05c62a7c09989790f2e065c4b4820483d70e541989101052a257c40889790b460a0c85683f4821b0e540729027009a0b6c02680e5204e0434126825f072a03942c0804d06621dec54a82d701a2030c1a4802f08a614a44328c7909ca13cc24186490d6a07ac33a434984be0cc454a80c3072a0b5c0ac815b009a0394813810d0b02230430580310aea1bdc2208457089e0f941f9879d040a066c0b68fa51cda0b06139870716d9097e12f8331009a04cc3cb829484bf01340729027021a0e54198877b0f46093454a82d700f2177401084c1098a12ec12f82c108f605c60b882050c3e069a160c581009a0cc40f5861905c61b4212fc581005e114c43284810906031429484f304be069c35a81710ce9097e0cd9131128a317c102424d8b021dd43bb82ad055e3fb45c9844f08ed04ce1ca893304861cd2086c39506621d7a072c04d0662039401a8133021a0e543af410d91820394099810d017600d439e82c081fb1f3401a833106fe0ab44ff83b901fa2fc40ac800b07a2083610282d8821b00d4489810d041908de12f8236841b245c47b803502ea0af447387930f1e0664406410d90f20a840ba82cf122e1e3c6a283750dba006c421820d11cd03f61bf8afa81cb039407e8587089a0e443cf40fd81ca23043fc804d0662246408680fd06d626d41bf849b049a239c3c983490542237a126c5bb11aa0a841d28c570696179407185b481fb239c2e3834f01fa016416c82df055a0abc7f6850d016e1c1207ec77b11ee2cdc5b585070a76107c2588429052e0a8446a8993049a11242de80fd167d093612683ab04ba00c43d685e509421c1c4d6905e88931ffc1528423121d10a659b8b6b0a0e36d47058ac10ff61fa44a6883d109610a46888611012a11222e3c5bb11ce0d3e4cf83499bae36d447b8917166e24143c9878f0ab64152106c5370c5e2b042598428821b1fe446080e5123201341ca88e5052a16ec3cb89790692239c54f83950b1e0cc44cf8dd71b6a23541d2895704ae4224519870703d61fd43668817041a04321a4c2ad1ade086c0cb896922110a561ca836f17a23112072c0e502660a5439e804d01760b0416dc7d31c52311437b42c1922e239c0018902852b0dac1bf839502ea1e4c48c88ff1a36242a099c3310b0e01f46ae87e70e8d0396460813307220394135c5870f3d0396198834901ca08fc430413391820134099834901ca0dfc1568295076a0b02099c58700fa1f9c0998db3086e15342a88773099212ec13540e599020cc416d839506920ab454a805900f20dbc2dd80e4869332044f5891885b71dec3eb891918ae1ebc1cf83f706d60dfc2e341338662161c03e8d5d0fce1e7c16d8a951b6638c421b854d0aa21dcc4db410d86920d3c086813290270dfc1da8221173d20461da8b9f04be0fd2406cdbd1f451e7e3f390628ebf1f1c37b879f02b61d7c121480b942a33b2403c61f089e2eaa401ca2b07f11fe65a4830d861a23020becfed0eee161c0be424387fe090c49947e79fda1ddc0bec07d02f91f9630f86f10932457a3a3d06305b626d421b854d0aa21dcc26484bb22bd157e3958030872f3fb41cb419d88ae1a7c191819d12b22b3c2af423b864608ea386c7470ce51c265af86a9a0263fda050c69f08ae160405046958d3628b454c8a928bf30ca42fc464b8c3e2cba31ac57910b50fc63b986210c3e0fc230cc6910c36115c521867309022a840b584e7128a2622152c2a30549183e1e08c2a8b8f233c46f8ded11a503b6111821b179203b424c802289df19b427786a88b2b171c64645319a6a004a07bc94501ee15da23fc38515c911ce4a283c988ae23721a6c6ab03420b5c3ba9168868f287c3cf431981e2008a188c31d0d561672183c1a104c9027e03b809e85973b840c985fc858f0acc7d7426585560e5483842558a8e0152119c42d0a91))) (q (q (ReplayFast.packedGroup 6 0x429c1248da882a31dd42288c60825b03ec09689750eca0edc6c0412d92ea146c0a8814f0302202407d83631b02126c58b812d004507ae642889f226e23220dec51b132d05c60cd8d6e82db1f8c40b415394fa23aa0a6c2751f7a0fda097c09306160baa086c37f03f5039e17e814d05f1039628785e91315037e358848081a31a7c3118730818b18943138f44815739a4892403f865e0d32004c0e5204e043401f82f70011026e341892480130394198809b0012113c06f40098662026c16f8009015603942c08573018a034406fcfed05ad03462158483096e09a204dc00901560084072804d0662026c0d38439100e030e7f6820c813700241988c46801302ac00f803f021a0394813855311821fe4026833101761dcc3bb89450a460b5c16c819b02da030c0048159052a0f44220845708a60d9c01890b1013500260b5816d0042007c06880df078602940fd800902a5037e3bd80e702061ad40978f4b01be0fd2097c58108a614a40628f1282071f34394855e81cf115c39c867481a305ac0b6801f0ef603441e8836701ce115c81187d704c5039e3bd85810aa602ec04d84410aea031478986b502e21bac86740d18b02154c05d80a503f615d422084570135030e4a2816d0ee61dec06880e7018605441fc83f50fae1d5c3a786cc81cf180463d86030c1e280413140d18ad2148c3b985810ef605640688f130186180463d860f07821ad445d8c708187182c27584f30da502ae072833101561ddc4a282d7032e36ca055c03f01ca160405580e70186040c09781590c160d2463c412f818603942c085730206030c072803f0156039c08690270bb616040268331014a182c63c84e5018a120416f81bd004604140978e61085e30da0dec33105be00fc072801d047e08e40a383f5049a0d9c85e41038186039401f80ab01ce409c2c0833117260a542ba80a505b20b5c6d98079018a08e412381a3047e051c24383f506ce2acc85683d28187039401f80ab01ce04342c088c10ff20134198877b0882115c2278453020606f40ad80230ae2030c255819705bd06f63bd8553066202ec12f8e61013615c40528031076a0fe41fa828b0fad040e198860b0ada05640a880db07f20fd403c8a570fad039e2c090270662039c3008c7b0c060f040de815b00460a0c1fb87cd0a0607ac227856d1fda0f2c08181f501a208142458e61087d07d67f682df032e435a0f5c5810ae6032c3dc41bd98f60f043008581204e013419883f907ea1f341418503004601e406d82df0ada12040828e61085e097a082cebf034d039e2c09027009a0cc42b781bd03ea15c422984ab0062398439583c1087e140c24580cb07ea0a0c06fcdc10f8502ae0728581009a0cc43bd80ab02b6056401180df01ce15bc0f584530abd039e0ad8023009a0cc43bd860118f60a0c1e083f70f9a1ecc28180e708ae113c23386b51fda0412073c3310b02039c2b98247032e032c255894b0905037e0ac803f021a03942c0804d06621dec06f89190fae07ac2f2860b0f5e114c1cf80e7047e0fda0f5c58117260a5422b84670d6a04168988d7881bf056401f80e50aa623043fc804d066202ec34b86a30522037c1fb81050c1600c414a83b50882026a082c58108a60a54073824720cd037e14887f901ca00fc0ac85811182013419880bb0ea20f943a580df052a182c27580e704721b3a073c2c105bd03860a3857281bf1d2c35186970aa61104229809b0062085c10981dd04e502ae08680e50b020cc43bd80ab089e114c238825f01be038405280790062008c141819707ea0ffc88683c10ea21f5a055c03f021a03948138581009a15bc2ed83310ef617940558c7b0c060f041fc83f502e21ecc1418261004601e409790170d6a2cd4304810504bd02ae0558171073e039a0b8c3f90eba0fd2055c77b12321f5c401403f81ca16043bd852103d605c44da803f041e02ac100856e841f03942c0810d03d605c44da803f054e148446087f90662083c12f821d00620b6c14b8b930ae60804044828b07ea0e7c17342db866207ac0b889b501ca1604086803f054e083c12f821d0062204481382db04020a2c1fa82711d0a3f8c01142db854e26d4290833105b236cc82b8c58843b160481385f7172625fc6d9420f81ca160408681eb02e226d401f82a7204e0cc40068e61087e1204315821d041d0a9e05285fb0ae9087627f84e721e1083e28180311e660a2c3aa83fe807f00d407285810aa623043fc804d066202ec3bd844108ae113c01f8fed04be398404d8993043905c60f5810d0ef600d407285810aa623043fc804d066202ec01081710fae0804499837f041e110422b844f0136097c01f8e6084bf081425580da841f007c29085751fd63cbc153417180420394290858106621dec055850102e20dfc1568993102208748808481098a42820b8c04d01ca14843bd80ab02e216042358457107615cc31384aa82e314043bd80ab006a03942c0855311821fe40268331017605c406d820f0902110422786470135083e07280a50856131c57341718a021dec0558521006a16042a980bb02e2026c22084810972131488941718042007c37d86f9087205c432a409b9f4a2b1410782a112ae315c1d2803d1bae137c000c0010135083e46c88d7124e224201ec2a112ae315c1d282571b6a375c26f809b0052) (ReplayFast.packedGroup 6 0x10ec5508451013a07bc33841f787f207dc1fd434b8b7617444d54341825233340fd43378d22186c07c8337159a1de204ec0f908761a4430d8a55013a440c2709150866f1a4430d843b154232f40b7861b0ef203e61a0851f087633fc3488aa1066e290476c870702d6340407c43418eee1a4430d851f087633fc550833714822dbc42f8a550daa406c37789170f220dac1b08c3886731a4430d8457128a02bc056842f1bb6107219bc43b0bfa066c5504335865e45aa190c6d10d9a437c2768f0a860b188435e42b78bfa15242a58437222d0a2e2fe828a82a30a4c38d895d03da054406c425b8c22292c12d81be856b188c1a542af8b0e0d4a014c029105d01d6104807500610a0628c861d1089099e49e8966845b189c3128205066907e633083051119077e4fb836306ce086c0fc41dd83ba077c569826f16f9051e19383b3045a0bec17c8383028e2c5c29581da8433123c6e94135806a240c2848877110a21d464483211105042e3d787ab04ba165c2cc813509b229d2074c037021603a2069c34d164210e44da409f8a5a099c48980d3050201541a08881013e23040bd8219151e0abc551409f81a6099c296828100aa0d0404f89128503034c15a82b701a60a04190c03517790a0606986a70502177c06942b781a61a9c50480d306721a9c13389130a5a012c0d08337069a26d45fc8218813f027c10c40d384ce14b43c580d30d661a6c8ab82b7069e230419082ab0f96294477c8b7b0ca10d3e15b852d01a61a6c0da89030a12099c3c591570f9643dc1998ccf14ee2a8c012898c856f14b4069869b036a240c284890f1222184479482670f16455c45682b715da2302069c267121e14b43c580d3036a24448ab89030c2214241a788c114122bb4456434f8a5a3ca450482b784ce244c36b88ad0f2a0dc412a88d481a7099c489890f0dae14b40698f290f1d0abe0128d94850328440b540d384ce0f2c1338035123214b422d802501a627aa133cb5b0a5a0f6401286ad22ea1f544ef824084ab28e43e58327056e0b1c51084f31e31086629681b51206142410c89190f961a9c66988b5004a090651188c0843314b439e87a719c6015414080250f55034e22d80d3073907f6213863a83e70c9c693809f149e01520bdc17b0d5e09520ded0811cd502fe29880be82d700d4311872d0cde19b422a8451097a037613385ac816f17f44be40b38d361acc3e5834f21d5021e0b581da810b09041fc40678c3e148c594404f855e3a52012c5e521d6320448c80250a36013c05b858b0c3a0214286915f0ef2235424d8fed016634ca012c5e521d632040da845b11aa00941228ac6804b17948758c8108b6235448c8067004a22b2033c9130bca43ac640878b00ce3fb4043890f0dae2e8406e4067836a188c22d806713e63a4c05b868f1e3e1932027c90f037a23543d38c810f16179428d804f0c461de437281f31fda0aac2518e93118217341d28d41185107ce48781bd009e29ec32e404f91aa1e9c64085e51222013c4298913139a2b1a0dec7a71902179422d81a90a36086c0de891110a61b9448941bd8c464414251827312a60d5a06ec78b0bca06d401a824508b60ccc31180671fda0b5c5d981930095019e0f98e9280bf017c033896481b73d74892408588b6146c1a88a7080870e5464182ad0086021475c8b6904363f541c583df0f7e2a52042c2ad19061bbc4af86f518ee01fc0f683df1bde0b8c73640438a36173c1b780f51b0a010c0de4071990614642be80851f86037475c838516d2175c2e78219043607f44ba807109560d841f283df01b507f62be8519085a113c314823f1a5607f414a84cf090503762be80dd11a908fe22c8b8481bb0d141ff823f0676005403d895f0852086420a862900e212ac06e442986de35844f644158bae08640fe84151a56037421684aa882b01c42278e32847f3f0c699407b80f608fa1ffc5cf0a86266c42b43f39636115c2fd869c87e30e5409187a287df0c8c4d4435388760fc459242198bae2da42e7821906a50f561898b3086531dcc2a5423f867610520f0c1e109ee1c84366420788aa13fc24441cb802a0ca410480310396081c0118437091613042a440a381460f52104c01506520fbc0118f01085a081c0e38af51665081e103823f04110fbe21b84fb091508b61938a21076608b468b43d38e1e25321e5c57f0d290e76025865c849f093c3ef4349882e0d2201fc03f06ef06845f689b486970d2c58e434f8f4a368c1df85648697190456d434988b211ea185c60712e90bde1568dc2805700bc01580b885d704ac1ce82d8837f1ffc41181be85cf343436786671bed0b6e68a8b1b13ae1a5c39284d6856b0cf45c440e7856a039a165cd05015a39aa160c43b090e122c2718e911b123482153c51f1ed90a566d4860a83cf14640f3429185562d0a145c00f0a950a0e311827284eb01f450e8a1b0bf909ce39786d2810b1e5c042895e84d3188c59c42638c4a440a130c7770595097e352831d0b3906ae0d59018849b01fc5099097004509263b98ea70bf908e60d086ab1a4908ae30e867c843b10ec30e88350455085e0a78aae8427161c2a8420f8c561b42106c61f0c420812100c02f0646406c53641fb8a3e348a0c2c18506ee2c0a0fac19300d5060608c8562825b04b428d85ab094618a44048f9b0436)) (q (ReplayFast.packedGroup 6 0x1de44a2812108b610641b386bb1472116c48c8c81145503864af87d11df604844bb83e702161ddc08f86bb06ca09c4096815d023600b427984f101c1046e35d804708b61cec14a811a82bb011c08f895f0fa23bec09089770d760d94096839f08b6320448c87070f6104b639989a2823f257c3e88efb008e283c039897701c625d43cd83590ace127c369411b8eee2552071c775065503862b785770b062aba039cbbb12ee257c4fb81211c25011e7e5807301c217f428d811f008e245c01290eb1a962462070c04702ea1c1c5c580e101c6441c5e4896f07d22462071c0e100e63134314835f02361b4420880e31c761ff2071c0e1189a0d7c314811b0da2104424c848d171604b415680e308ce240c02385bb0bc20574640859a823701cc0708c4d06be046c71d895f160e245a08dcc4d055a0384216854f0a92047454440e182ea01cc1398c4d055a038435d8365199a046c21890fe8237153c2a4812915110386039817504e63134070811b0a4e10c412a802282372e2c039817504e604b40708c4d055a3ad42c4811b0352086c11086c7004610c41858ed309e228fc651874b0cca1cea0d4c62906ca1b444db84110a9104b60968968823707145d8879916d2086c1b240e18b0a01cc0ba81a904e5011e0ba80730a322e2c02380e101e209ca070c5190af606a2023c2330a322e2c0ba807301c2008c08d804703e209ce4ba86c5220907c60708023189a10c424c81f0808f011c626862909323ce212ac77512ea104485340e180e614642bd82330702086c1b083650eea25d48538969082e0382119c519171605d435b86b90cf2441421681f1889e0c2a0d4c42d187d05d60f8817506aa25d43ba807316fa04b410d85fd0b0a3f2c11984311862252c0d480230faa152c093877f0ea61df2119c549188613241c541a99f9610c4618894b00461f545b287530efd05d60398b7d03e2086c0ba8585046505d603981f104362da448b817516220d8a0bac1f100e62df42fe8c4d043603c4023802302ea1314293417580e62df433c8c4d008e05d2096c221043604b40d48f9b006213ac6c890d506be30320f8c07316fa07c412a87751d3625d212acc4d220e0da20f8c07316fa07c412a8c4d008e0da212ac25503e201cc5be85fd0eea0ab44ba86d3082215242c48eb5138e2a9212ac0731c7609cc12a895f0bc109567de8a6883e307c412a8273899212ec367425580e607c471d8fcb0bc107c60398b7d0bfa12a20bac585065101ce0ba835b00e619e43118c4d220e240c2fe8a7101e2011c1cf8fcb077207c437289191c1e1d820f8cb5702361782039c17506b631341ae8b8b0c56146c5d4801f169a3f2c2b381f1050e1cbc0398b9883e32e2c28c83b90a3605d4481850501c626b42468c810b3d05d60ba8b8b044607c4545856683e305d44fb82230c562e2c4bb856707720e0c292897117ca1cbc8ab417582ea0ee47e58567189a18a424f83590da61b44139871f00e6455a0bac3b91f9617f44b391050c461b948ab411b8af617fa085c10b0d92046a0aec7c50389046e12a811a828f18ac0f8411b8236285c48b411b82ea0c9c16381470d42046a0a0c14102b9046e08582b30236187433c82230641051e0ba82b308ee26143ea814688ef41040bac10b064e0b1c0ea85fd04d1042e50b8917013e116c23b825512322edc167890305c20d140ba810a88ef095450b8327122e027c0678c1f16b61f22238c6230e5a13ba20ccbe90ded014620c866900a20c02235cbdf00450cae31486bf01e20d9a067c69b0656033a233c5491512153a22ccb69046511360bf8cde85fb0aac17e8ec11cd5094e129886a869718ac766420d929e0a7c1a5403d863e0aac6c3853f12e5000651982a1000200f20dec6210c36083457a831f037911263b58dae8857114c01844298c3e1c0a11ec1c50f2e08f220ac7a3047b08f45344413853e1f821ffc18904a101de03b8e9687cb1f1c58e439d8c460e7c2b38c0b14fd0e2e25d86ca82ef0e143e383b902ee1ef44c18a3686e3197c3318617088d0d5e3e3878284571f1c37789d313da269421c822a86a71f1c8164351875629121a7c37f055a0b747ba82d882071f340818da518f5040e3e68e4502050d361ca8ae4856f25141118a8a823f2e8c58b814b023e0f42119c5fd04660ada145c5fd04660a2a1a5c5130ee10d0619282b308c90c6614c8db481db088410d80ed0062125424f8318866f13442fa43058106345a069c32f01a50ae618d82ab20360fd44fd8141160908266a8860c839728ec0538afd020e33ec4a28c5f0aed028e5c790b680f7184438988b880eb161c03d80a300ea00540e582090ee6147428c894907de118203ac5870d6201d2051c159014509d62c382748547058415182e4854f04541bd42158d560a9a0fdc4230c660a943b841f789ba085206bca29120a25aa036c33b00da035a0f8c2b91f6103e63e7893e813b25142bb405b8d22186c52a843b0daa2a8407c8845066e0c143778d8d013a44540fd805b073e0d2c3968541107e07c202dc09d0d22186c52a83371b1a0d0437386ef087603e469085851542016c3eb81f6813b1a4430d8a550dce03e421d91030d7202720fbc305222a07ec09381f680b71a4430d8a550dce03e4690858500b60cdc182897d0e5a104c7fd809d12ce318a04ec3370d22) (q (ReplayFast.packedGroup 6 0x160460c4309918202cc18488ac89a32f4410b838b13d9059607a8416805300a40b244cf8716085a1ccc39900dd131e1e586ca88f31ac4149802f09fe13f423c44c181ea106225ec313112d12de18a888080ab1aac02d801500a902765b9809c88c7075c60282fa8667394c7ef41a58df226cc821416f863e3984199415b8c9e193442f87c1098a1e64221801d024206940b7836680db10bc037815b00d90a26349861b0e4e073414486710ec6118c32644af887210bc4da8397035512a63108b5c886b187c21a864c894b186c3498bf2892f0fbc24b439b8a3215e421d885d1cb630fc1cd87850042119a230c61b0d2211cc53984570e190fb61af8ade84bf097c00b831b0c3e284c31f80eb07da1214278846089472b8432582ca894314045dc449d863631dc0d5843d0a9e284c592449b8bca344a24bc3db00450f8600583d104090f3e1eb83c50061087e34b84948203085c763841880a31b5445682ab0c461cb436681011e7a0f3c561821f00a225f2080c6d50e5a040488c8a5118f60f820ecc0dd03b21b34369800d0dea13ac218449588ae2b3c52e41b9888e211c42587dd03721fa2246c64d0ca61aac42f422b8f8e2af40bb822a868f0a5c5ac8385068d057630d815c890f189c0ea8af688ef1d04257874288bb073456a426d9dda09b4083427f8796085a067c76b019d05960b2827e839700340e5434988ba0d220d4c579035102161a5808488eb18743a641bd8c3e06f2167c7c7059d11c600e8dc888cf163c2f0445b8b1e182a221c58f0bb90f462c783d08017163c00544318b1e129220cc5b71205105e2d989028823441c48140f381e6240a207c49d12050ff62e6890287e7174448143ef8baa240a1f5c5a9120503be077890281eb03d448140fb81f6240a1f4c5af12050f9e2e7890287c7125c48143db8ba6240a1ebc5fb12050f2e2508902878b17dc48143bb8946240a1c5c49b12050d9672b890286bf1484481435d8a36240a067c76d019d072e18f81ca86330c2418c43498c520d221adc5bf07d506a60be81a882a31ac40a8435987e632fa0a1c79702850d5634b870886871474506434187b60f5a19fc3250f010cf633d89b886670c7c51d432b8d622ba2024c69f00910ca61dd8f40837b3fb40de4327a0360d0211fc629047d081e34b820686431a7c1f7410d855a0432185c2b310dd0b4618d8b04859f0e5457f42c7999a2c62160c7c7154d0ac63ba82b0855f1c9446842958c4629fa143c6ab227d09ce197876684e3188c4a942558a3218d2076c22301d909162eb8d6082c71bcc0b142338c4e1f3a08dc871023504de01a813681c322bc07041d183a202ca116c68b0165085e2d8890283f316d448141f38b72240a0f5c7750e910716157843b0b0e147c61f86fa836b187c31080ac83230be418d83231a65009601281ea82f700940c84137804a260209ac0250b19047e0128342823700944644103804a1f5a070c02511dd027e01286b4806b3b1404f871d006a240c6f8810301c2244446088f7121e235430882a11951038608187cd0e3a110c47a8fe50171033e309861508e9027e067809f0e3a1b9c1a5861d0d9603b401a83b90f9a26544ff907b081e18c2067c61d0e3a1b9c3658035013e1a8c373861d0c9e22dc11440b3804a245204fc6e71379021636680ed0d95015e11083c500ad01ce29b853900c6365a02ac5870581012e1b5817f0fb5011e04283fc804b012c01288c1064e02cc706402580961f2c08d80550d661a6c35680cf008e1ed453b8917013e009408f40478236012c067807300aa1a6c35987cb026a011c4e58b47023e04dc070887c826f365447b413585c229940fc40cf8f4a012a023c047019e245a02ac7cb19e2281402a40cf813e04da02acb470f4e0bc45048055122e366419e80cf0f9611c464d811f0b76038455b887c81c30b846ca8134819f2824456407380961f2c01a87a70236301c3538cd3116a0bc44608055038a245a02ac09f004a033a025c11b008e235448c804b00e6230407080551dca34ca070c04711aa0cf44f78c1f122e009462b40738d4e246419381f31a4e278460f81b5122e240c04f88e311d61914476404b823601cc070822d01c245cc02540e181c21acc4c289e102f5038634d80e1048a0f8c02540e1864e366c48b809f008e235401d88a880e7046c0398217122e046c0704217808e23545858a9d1a6501ce03981b51902246402389ea823f06d416780cf91c6262c43d4073808e23542bf80730f122d046994073819e01cc2bf804711aa05ec08f87b71a65033e2bf8327216a033c3c3817b922e027c3e4411b8236085c0bd82330dca0f2c2c287b70a8e455a119ca19045b011c873417b842e2464023817b149e0cf4199865c82f7085c2c286e51f9605ec3b042178b0a011c46a87cb21ee2d144fe89d106061e94455889511f2309c10b411b808e046c64f8a4f0f960cf419990e6823716143728553045a0cf4199833f002e046c4898911112e243c45681891f9628c448b422d90da2d144f49156842f3f2c48b41f1806a240a0e2c047176906a67f68b93089e085c4e1417585a2282a0aec775045904b63148f72823f0cf44f4411b8b0a1a9c160410b962623da039caeb0d361f5453c8a92808f011c039891701c3027c47340739776011c3e88efb00e625dc4af80e301c2) (ReplayFast.packedGroup 6 0x3c2455f801901d2244200ccd510d0a15ac30889e514921c4c65683a9037e1b640b040118002209c4e382b3104e0ecc1c28ba31faa17f45b4836f0a9e10b407840018066002401980bb00220c245ac88c111aa00646eb83a512ae154c000401993d623dc2f4823c8023244c48780330246010c0198685068a02ec3c588c1112e00244568299031200443878a3d0e7e1b6438a401197fe1a143c58299155206241ea87fb16060454419837d045e006400840438066010c091c0090611010e02188c082170d7c1e7828c808700cc0048bff006622b414c8aa9008623dc513894d043212e46888ca8808722b403888e700861eac10c8aa905322ffc34285ed09aa15a4284818a808702846714033922623040198c750086220446a832d1b9a31fc4ab88f7035e1c1c2af4043806631d4085804302460d9c2f785ed0bd2243c48988c111ce23dc5ff85090ffe2124094839f13ca24441ce876d0ae20a942c8842308961032094c385174604a2164c2cd1b55048e01983430087042c09185e9008623da085c10b05920d641b3c385055a15b407183ef07b6008c10d8fd5131e0f7c5264359821600cc1a1c90f1182239c44088ad1376225a164c10b1a961ebc1cf834302530ab44ad8fd501060d3a085c10b02470f9c071410b808603da07cc09114e903de460810b1101010e02181288067244c07b803301f20b2446a88c11132336c383812312210cb646088d519b62442164c5e91182235447b8cdb12ae0cb448840f793d600ce07c832f072a00cc1568861152a064c041895b183a0e7c1db8f7904321ebc2f285e9122623dc07b89e5122103e6019830905922d641a1823c81a30d7c119862301f203446b68f4506930eec0f9434384e6239a196c70710590b2601988e704e60862146c27f082e03ec01842738a120c2448788c1110222b44d082991b622bc2091c32f072a188c09183f108f60fbc7f6905d08f1098e1af83bb0692107210cc21901c70e14071836f0a860d9210cc38507de0f6c4af802304360a34754836681c70e143d1836f09820eec1e586c112ea159c6e2403380660f9c071821906122d6411ec913121e230404a88d4844b317486b40d986ba1502019c0e301b200ca10cc395065e13f427d836f00fe3144633911c81b30e5419784fd0432148c28f87070f523f1c34f812307e21b2c2ec85d71e4609cc06c8545134d086612281b9835207b2019c0e3006602c6291851f0f5227aa019cc8301c6244c2a98579048a27b40588b690bb21e5c14683431d5200cc0b28fc71f9217bc46a8d51121e23044568911129a34440dc41658d3e0d62058c24513da15e41b787a310ba007436a841f08b202c428e40e380860e1407183e706ba08940b2836e81c704a4291851f0e0e0e7c6718385082a2df411e836f01c617f410c8dc506c603b413180f0843325d42288aba825315e428c812916d217641a1897516a237d47ea41fb9eb2225a099c331026506ce1ca8edc83171dc44a687fb0ffe34440d981fb1135001e17085e9162a383c12e839f14ea3a5c00340e98646152a067c32d0ad2135414c877113b2184c067818b0db60b14164889b0c7a0db429a87e101d2205442885e7043102566a88dd7074a315c4ab82571bbe0f4c04a85570a2d102e14c80970d0a382c5ff89d90c261ffc42487e10816025470444b9812a3842218c4b9086111264e78e050ee1017e02f8449059105b60a9877081d3142c2848537084635d40b680e88513089c1448e308ae7133c20b83ef004515c63b78d9d054903a6284853901d2356a2b7c48706c9133e1ed84ce8adb296c1f783db1ed515a628485c121e515966da8fac8abf115c5ec454b8c4627022a3c4770a8d13663bb84d91a0915260c48ce88a8f35343a144d58a12135204bc5f3012d11e64af84788a8703d44fb452184462f3228bcd110ee1130e2e084c288270a7420944e989d210c20dcc6850532273c3b88517037214822a0c3bb04c50d6631183588a6318a424c86ca89bb0e2c20c838d89ba03ec7d441298252152c06a85fd0bd2352a094c9c70a6204a41c68eeb08b114c61b789f7003a1162294ca810861149e2d382828a4738e447b452192a22d8a28fce0f11ed14764878f9d1221146e626884f05b9084e21b821284c314642fe826101cf071c07344ed83aa039a252c4ed094a10f45b49074842b15e410a414b8042007c1b7895f0c460e140a54263885a098a112c3e70f460d741b786f501ea130427583bb0ace0892286c00d18d626b400f84308a0f18743158eb284071ac410145039fda3f3400744fd8eea18ac3148b8289f71ddc7e685fc89ef0e2c3684085810a256a278c37f098e38742b3803101f62c2226ec0f508f631ac208447b877618a436540a582b20292223c38b08f50fae013844686cf0d9c540814886cf1dd4314841106cd09c61af84ce8297131c1c58f730832085c0a582708293086c853856707d643fa077c14b01de052410b8eb109b913be1e5856689db186c58f44e797fe1eac6b487ac89c70a341c08bd489c33874311834b0d960f2c1dd838b0ace00c47de8bcc87a71c441e944c78c461cbc263447989ba1b2a024c049005a11e226fc6cb15a213761c58022848f2cdc5b5894c841700543588b95048e082a138c0311f8a09c213dc71104f513661dd841889af00ec46a40a5814a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc14d8299053a0a7c04f80cf1aee15746cb853b1182268410f8919002a23da067c00111be306c465409f915a027c064c689112d027e000876f0eda00f448b407185260cec105403d93b21dc46bb855d007901be4a7825a80db1444289801b0fde210c3ec84271559018633d91290e2635dc3b88d75162a0a6414f894f1172158412d880f03120c4c030406581ea2f941c6405393b235dc2ae84250fde33443b8803d853e365c161863a80672c5406b402b86320ffc44740198e36188c63084511a0a0d5200ac71b0c4600545b88c60802b1c6c311869718c222fc22881d51a0a0d944be400180020d34000803508fe439c00082930d621f4c5298194800302cc00c803300021f1c4c382cf03e200542218127026600ac09a87a705e2005c00e812b189626fc2dd86ef007a027c0298297218e04146554053826a05b429b841f195500ce0008019059e261c0f8832f0066110c0008019130e1f1c4df832f058e0f041e1803107720e54175812b0eea4084632896f0f7500ce4df89870582050a00cc001003208ac000801906a6019400088ad00a612f400c87c70066274a029c00100a60062032c7c716b20ee41a340538f8e11a2015c3570001006601580530002006454b87c7077e1ef42798707157a3f0c6c7833f121e244409a8017013e3cac22087b880a7000477f801980ca00043e38fc30f0605dc00c8b5900a62472032c001005600f61f28e430f8e07c439686231fca076483580308057000401587c706460efc54b87bd09e62af46c7896f193603240a282c705f63a241fc8dbb0da212ec4f6402b915a00f448e88c7053200ac029c9250c2200043e387a71f861e0c1788770807b005400cc309000222b40f888e70a120d5c00c402b80021f1c34f82b48033243c46088e711ee1a1406740159f86000600089188023188c068869f08ae0f5c34e40018002004400a8395003206f41838c4b04ca00f40cd81a3040a10cc0e5870117a214c424b87070a4500660088009002b000400a802b0022006432e403386d627b41628439089900ae37780e3092e0f6c09f40198c3a0a1c35580fa802b244c00a80191a660044456803311a9006618480010c3a1bbc00c80151a6623044568897045a235414c8bff1f923ae40ad8dd70ffe2124348891120da338c0208370802b000430e86ef0032004447382870d560054254864d073201b420f842f17a212ac2dd8ad711ed006600c801100021bbc30e80710a461c1c366885f00a50066077800080230044000812300320c1c62582650636020c0cd81a300ca0d9424b8ae10946106420b84eb019200ac80d899880cb004409180191896020c413800104ca068c0cd831b05560e54377861d17a23dcc17584bb08850066008800100ca0064873861d0d5634240cf80fa80cb0004377812300ca000430e86ef00221aac684864d033e10e4217839900de2f440908127104e08048af8e310a51018e44088ad19aa239a029c43b19bd00464898129072a00045e88011092e190c0d18e2100a500460008129072a2f442dd86ef0246004463a88c11102225c473822d17fe14247e485370a72107c02e806319be05fc34388c11f16244467181e513ca2e9413c83ad084104a609180111a66000437781290276125c1ed88d5027f18740a483cb08e104ee5e880e306d60e82094c0010dde048c00880659a66220445688e711aa01942848e811d71048e000813b00021bbc30e8129024610ec24686cd0e0e3154291835d07ce1342094c0010c3a1bbc672843b04aa091410e83e70bb2123475a8528824734bc0004011800200440d98fed072a41340d080ef08ea39a207dc49707322f42077c61d0dde20d2053c17f1405004600088c1110222b4053801103a1029e4608299110200043778bff15520044196891119c6138c10c8eb9174a3f244e785bb16d21ffc473850b0fc100463778693094a34243f588e68003244c0088001014e243a000c00104ca312c15583950a7e0a444af836f009a0b8c0778197041e12ec6d940ef85c608140d3862900421b4422183ba81db09b40438eec817302e406dd01b08c9029e000801104ca0e5405380db1222338c4f2904f073e1d6a06dc31b055602e480d82b903ae3fd205cc62305c62a042938704814f00040088c4b04ca064c05383951c0205fc18d891119c602e447b833d14b21b542f285e90f460d942b983e7010502e60c982ab128a1de43148c032119029e807900d033a0ef406d40118022243a052c35f12f5010e0538043014a36dc21540438bf216044a289408023004400088ad006623546998043064a152c4888ce30c2229243d68c9d035e0e7c81583d8808722b401988d51a660c9403888f7144e010c4888611106229642aa8c9c8087188c02183e706ba052c69b897d192a27b41dd84d9042e04fc0778c650171010e28785231796001c38384410b4900ce1598dfb003223dc2f4850f14b228a40038910802300444874019870a0ecc41382b317463f546e2822101da010a008c011003200ca021c0fb01ea10441b2803112be008c31486cb09e6133a019c68503f6220445688e7112e01940c483d50a661db41648ab680330004008832303c61a141708881115a239c18a89d90a962444671861113ca413c52c871304b204f40df4011921e004400082e1110223544568d33062a) (ReplayFast.packedGroup 6 0x3a0c0a180f520d21042038c071027603ec0ad809f115a1cf40a580d711cd052e04f88ad027600ec0a588d481f704ec03880fb02b7089c42f8ce081f71c6c37384e105123382038c0b3123201c4699815b02761cf44738911115a027c46a88970d06157430e86e701ae03ec460906d06a22aa40c284db02ee1fec3f7890511ed035e2df8509156e000a038c0b31232056c09d873d02ca239c0388911115a027c47b83d902fe035c46080fb8c3a1b9c07d40d7962a15741a8824b145e035a0bfc5bf1572000a07dc3b302fe01943838e83162e1eac1c5836501f501c60b2815b11ce027c456891102761cf430e86e700e2230414c8351155205dc2df85090006357c2858b9c82ef154c1af80651bbe0e7c0bf8721079e042c0bb816882ff019458b86cd0d96137c23d822107960e0c5e740718dce0ecc09b807121260adc73b8fbc82ef07cc25d8fbc82db0c8c1d981371d0639dc8464071876637ec038416980ca07cc1dd83cb12ea077a0b2c8ad02c3135c04f414b8d4a1b9c0a5843512e9056e660813a82971a943738a71095217f20a4c2b31be50516568846a82870ecc580411b8236317a09fc3b3056637ec68b8361171e08dc1fd413b805602ca09bc2b3148e0ca460240018002119a099c001173104c600089e282570004533412980022e32093c0010b41048e0008d1a8237000461841038002040a08cc00111110416000892e81df000449440d180022282030c35d00ca0184056c4ef083100ae015890e80c3015c0328fbd21fe0d8c10d897500460eec1f98418805700144888001122e19ec01588ad000e14b40308912805700d4000800522ae027c07788ad123200ac003405787fa1bac26e402b8cf644a46ea803b0c22414c29688d5005614640568bd30ee201ec3fb87ef02622aa44158fa91182084406783b3020a225c1918057211a03440184105831205a442c86c3080a1f62056c67b007623543089053053223040568379164e1e4c03285bb0a56042a056c299118200ec46a83b3052e44a46ea867b0e7a01ec3f987f70262104c4178fa9080209f45be80ad148e0c042a488968057184433d802b11ed03ee2f281f281f301941b18c1d0ace0f3c1e581f281df001448840d1847e107c335894a819315645b140618c2235dc36b8b0d057e28c43c88f49030604643748180805700ac5e9876f00c100ae6ea8d77005501b6036837514c101b61b9867b0c221c4c6ea88b9195a3862015c61100da0182014c0f91c1d00164878005115a07c43d38657000e14b40158685013e1b5c0248d43164e1fcc4208c390192078c60d80291181032644b818916f100ae002803512250016002891880530a64014824f0e8100a63fb886917b61f7c2698718800b243c00388ad000a00ac04f80c9161a1b5c3c883791a861a140f1852d02ca1b5c0688d7111ee1dac6aa8745144e2c5438880288193243c4568005013e00ac36b80070a5a0322062c35d01b22d42015c005115a001c296809f0056243a024c6dd1d1500f61d288670f5d00ae3428d43164e3f2436b8b0d0b861fdc3f887f3105e215442084f916f235543a2818904f500160158005115a244c00380c511ee00f446082990d3201244408093151a0ba2062c69905b62c6c22b89d7018a11741e7402b921e244c6998005115a001c296809f0056032606487910f1e35dc0778c87112d03be258818080571b5438d84e111a90016002802b026e24c2015c9130cae026401588f6806f23f4015c50f0bd238e45148b1504ba1c5a002c90f123222b4003802b013e032432b852d112e1e3c2e285c31aee1fcc42087f7105e20943f787f1031236ac00282510ed636845548a03129a00dc2f68dd8805722b432b80070a5a0324077809f0056225c3718b270dc21fdc417827d0fe6210441287f1031200140f28b03155206c43c6894d0a2a17b479d40ef85c222b432b80070a5a027c59386e30dc21fdc3f98825105e210444b80058312094413e81e50386001430a81fc80a72c3436b879102321a147e485c301de2c342e18bff0dae1a14118822f12c21d043b5876d0c26375c02987ff10023444411848f071e0b9417487a9194103be3f8837b10420a841d28c7f1b6a0a8c0e040e3961a1b5c3c881191f9220142e1837b0d0a09e40c3874481a3046431c8f490462158a003c0070165028e34f89ae80a725341e98a3d1aa9001e4738007121d00562848448800f0054003809f0142014c0f840a18002455a003c8e7121e22b402f809f002a014c0f8800680a716fc5868912800f027c00a88ad00a605ec00380a1033a09cc0084027804e35242a3405f86060c242a584bc800f005432b80070146014c6bb811b0d0a017c12588fc81470004497893711fe232c59b840a800f00540038053007605ec3428c1b11b5001e000893721c223fc59b86230642427c15983b304d2001c1b281d5174606b40a34015802a02ca038c0a31a2d012601e8071009100f6191803c819f22046fd88d480a735dc029805f8eda017a00ac90f006a027c48c801506060c2445684bd007a0c544408911065618441ec806111ed00f60f58320802b239c48788ad002a027c6bb803d00be106c029403d8eda1dbc20d803c802b00d44568015013e35dc02f8099019d017e3b5861500bd033e70588f6813f000448b405f8c26165402f4015915a)) (q (ReplayFast.packedGroup 6 0x2bc01884ff011f0f2c27a40338066027c047809c8127024c46a409d91aa246448888970dda2302047c8d5011e024e48780471231023e0028033037201de1fe8d6080e3243c002852d00e20dac1ba84fd0ef20a5c488837300f6375c460407186e61e4c3c884b51182158c0878b7480bf001419784fd05261de46288fed03c20eec8af8202806700cc04f4055800a0aac82787ad035e0e7c0c840338066146401d404780da2442020c00501da25b201dc00505563254626800f21c900ce002804d0af20c7415581ed18ee05dc019843713862c8c42e80af08b613945d385bb01be120c240810303fe2ac2019c0050af20aac1948177079e2c8a016c2bd0009009e1df8e96804b0e045f04005800a02ca00dc8fd110e039446340078ab600ca002c09f000e0094456801b004e0c2400281f100b622046fe88e6804f00941df88ad000e009c03b84bc804f006c01281f1000e001402d80268037009445681f10f4e01c4003802d06120014316805b00760bc40208b271a86230447b88e70332092c2df85370036101c67a403b8d2211cc53984570b022aac39b8c7b159500b601288ad000e028c25e80050d22015401d88d50dfe0c9c01680fe8083035c4764025915a009402f8006804b22b40208071000e001448c8025000e01c402080050076024c023801700b6009c30d805b0d22135c09a80fb196d011e0208071000e001448c8047004b244c46088f717fe2aa4513894d004a016c473404780e2001c0818005011e0c9434884d705660ecc510832703ae121c57a8047085e0334065847d1955024e60d88d4811f01040388007000a186c48c805b0642239c48988c111ee00945ff824680830104699808f061212f41d781fa811f023c00380050c3601046998071020624643488a7308ae1c1c33987ad0f5609bc1cf85e50126047c06e8ed7008e2e3c1b488d48127115c3488acf06720272047c007000a016c1e4835f08c21b54031ce8711cd015634884948083001c020819d061101064568919000e001402082990c3627245398233035e1c1c4a282e90f56022424d4041800e08ec460402b929a09dc2a340259a861c8a00ac5f307521eba003c09f000e01c400a8c2d004a22b4488891303a2230444b906d11020a6401d818521d22f4c174808f011620dc5778ba50c2e1f843f986dd0f1e12b47e84025800e0054616802b0c5a01c40f1802503e222b4488891303a2230444080490532273c5e98d430fee1fcc3f8881f0082063c36187e0808306ec5d282e9011e1c2a012c8ad00e224640038015185a0094671891112260744460888111ee2e9414c809317fe37441748b810cb60832012c0711232078c0038015185a154c67189111226074446087ab13ca0a6409e83ab17a6350c07786dd00920cda00ac00700e200540f888ad077e00940fd802b1222244c0e88881009200ec46a82b3164e350c30e87f10fde009c77a8a7111ee17f4048815f17461c2c1b581e91aca1f62013c8e70b7e018a012c8ad000e12dc0f18015115a07c400380411102012401d8d43164e23543f88a471032022401288f70122055405f402586462a6c1df813718f6400200ac8ad00e224641708007004a07ec6998041004e350c8448ce31222074444b88f70f5617c40f485f30b26005453a4027804a01046998071020624641708ce30cba24440e887ab13ca179409e8d43027e0dac7de87930b7609c47e48b27004e29d2012c007096e01c448c82e10082009401d8d432112338c48881d111ee1eac2f885f314ea0964013865f0eda2f4a012c071123201040158323020624444f2839f0076424c76588d5128a0acc012816d02962fc4005404180e2244a012c3b3026e0d7c849840f0c3e056a003c09f000e01c402a8025014e1e9c0f888ad1222244c0e888c1112e41b40248185053243a401d8bd3139e1fdc00d82e91072212c09c8837076201041f58662814f00940388919115a338c488891303a2230444b906d0f56279414c8185008204f41d58bd30cc6136c6b580490be901560038055115a135c1df83251bf60acc777808116be076c4b78b7c80eb0efc1928409197223c46824055800e322c0388919000e34cc17080bb115a338c488891303a2033c44b87ab13ca23dc2f985f114ea350c0f48593002b2f4c0134007813e01d445681f1000e0c24015807102ca244448988c100920a645e98d430fe6005447380a700a900562df850b0029029e2be8519210604142dd878f0daa029a082c7a103cd029e133896700b2029c2144075813e22b4003807500e2040c48c83090676078c67189111226074446089e505320eac1cf8bd31a8603bc253814d08ed03be3f887df09ce1d0a03ac071123201d426b812301de2794082407580e222c445288b319b6229a003c33b00e201d40f888ad077e3b2c0b082b315363f9c5af8af512de00c431487c3093e1b2c36a811b000e239c7438b3c823718a42fe811a80eb22b404f807112320b8403a84d7068a37ec67188f71222244c0e88a590be617c402a8d432112239c53a855d004d01d60508071816622b40388315110201c41848075013e12f40e284bd0d4a1cf426b88e701ae03ec114407580e212f418a8309000e2204358807482ef113c229901b212501c601a807082b7113c5f7414b878e387a09dc1cd17cd03ee21c842f1f7a) (ReplayFast.packedGroup 6 0x1de47980a5119d00f60348919011a23542bc8519007a01da015c02b000e032c06bc623000e246446a808d08ae2a0c46040cf800a0d940c9845e819b0014003862306ba036481e40cb800a001c015831b017e02a40658691095e1a1a065c069016102a6002831b0556131c80d82d10dfa075c2318e1b03aa00c41b280a9029e0d2205fc0070c460c84034805b009a02d648c88d5100a244a026c35d007500ae002800700120cc41558b5f01b6013401540a5900a23b2017c3c5014900ae0178007017601a46128fbb098e00ac05a878f0b7e23cc40288ce816b3cc436b88051245013600283310556036c22a8b5f009a016c135896d07223ab40bc409d88a22a4204ac5e707462642034c035000a001c02c800900d2023646a888111ee24646e688c080d302640034059800a1a5c155831b090e188c54882af0d52114405482d08057000c4764007813e00140158095000e07c403480631222244c46a888111ce351417686dd0a1217246f68deb109a1fcc1b5805906b603ac66b844880d30274015800703e210ec48888d5110202d446082a1002623dc0348ee3112d004e10a808d002502d600282ab063631dc6c6824914e1027604a800703e20274058c87300c5027600381f1012a235400a89111226243c46086d70c222c341508f9d0b7632a420f885d11ed0056002891112260054487402b8056027a044c005087601f42c3885b0aa217f41248ccd009d01c60cc804680570014198809d0136025400381f10f4e00245288071011202c417888d51222244c0e888e7112e23dc0cc8d450b7e33e47048ad915ba27143f886590bd600aa058c2750009027604d8075000d020677c809d14a101d600281f100120aac77c8a5116be01d404e80630daa02044b7833f03b644643158f4c813b001403e82f321c9026e0268004812b00d40034073813601ca038c005063e0e1a003c007013d012e1af861d0095001e48c809500e2235484483a51182001c6718522800f001403880950206001c18d80c9035618746c680b107161b2c72d8a1b21be3154262905703f1025603888d5000e025428f83a51182026c0028a6f00e5026e00282ab063631dc0d5843d0df6026c592850104bd02560028071013a001c35180090c3a1b9c32780b503360d9404a409d813a001a036c06d00e71a8c04d8135002e1284002809b002e1a8c18d89b503560e5c30f842f09163c04039864c813b001418d86a31cc20d94832409b800a0c6c35182ab037a0692036c00506360aac1ae806c812f026c44e4095800a1874373816304521be4327842f0562025c0cd8a5f01e6435a03bc805118d01c600388d500e201dc0819089073e2d4c00282ab063603240d580210dfa32ec4fc80af156a27ec0d08a0680ef025403888d5000e00145378077000a0c6c03186d514de027477b82cb017e0e4c07582bb11cd02fe0028e6911ce124c075409d800a0c6c155810715fa03b438f834105ad02560388007012a040c8b280050636027477b80bf0193001418d82ab003a0e4c092916f1265030600280bf835602c6010861d1b1a0e2c7b9409d800a0d7c0de804a812b01c400388d5012a1a8c04e8097000a0074351835f0c3a1b9c114864f085e0ac40cd8a5f01e6435c04482571181027635184390451025e002816300450256002831b14de0d7c351816f1cc2005c17e82cb036a10bc227815b0df21934242840f136a01ce3ac82b880e301cc0384013800a10ec672801304a901ce003807322ca0014155831b18ee06ac034808d800a3394264839a80e7001400388d514de01cc03bc8c120da31fa039c00514de1464155831b18ee06ac37d8021087a396c1658435093208fc173901b0df901c6019800680d3001419781a100d201fc6c6823880db31dc37d81ab07fa127202fc5bf1bda3a1c2848055846a011c259853680972cbc0024033800a10ec672825500ee004e583824c800f027c00280330026001c49188d711f2230c6e680091105001e01680130066001c495890111c22334308867b0542382c59d88f30ee2228c82985050a26143c28880c903762b243f0881b105206344dc8a310daa1b84498805f0fde0dac3c9810f0b95001e00980330096001c02a404b8096004c019800711b2231447d88eb012e0a841d280950ac9001e025867b225218448298033000d015646c88c5136223ea025c033002602c40028013013a0cbc46a891106ba19ec0384013921e24440098918802b1b5c518804b0f21004e46a8033002619ec30890532252001e47b88e707b2001a009c67b00da3754308905300aa1b54002806d06ba184433d871322520c6c47b801511721ffc1ba87ed0f2616ec08b81130146001473d8881017a0304044808d00260bfc65381e300e5028e1cf901b0f5e179413f4073835e37945b1815f129d00ce019809e808f00b46f682a71bd500ce4878919122200cc2a986110cf644a438988d5008e23044f582a11bae17d202ec5090b7e37ac237805d00e5015633d861120a61e3c3c88f9d06ea060421187ef0a5e0cca019c09f121e24640518fa50066235448883731baa184402a806d0e0e338c47380a70daa2f947ce852f0212108c19987ee814f001418d82ab08f60b2c31586cb0d9a0f2c0b9901b0321028e48c80a1121e2354488800505560ca402a806d0e0e0d7c1e781770aee))) (q (q (ReplayFast.packedGroup 6 0x1540f840bb807202ec4738055011a028202ac5bf00aa1e3a046c0070012007c01d80cf00ca05a468b80450bca023205dc03911ce02ec7438007014a3b7c08540a5876a088405240bb8072239c05d80558a1216fc003834500aa1e4a05dc007001e21ca035c8f901ca230a01cc007014e01ac05d8039016901ee1ae8007007e015c03d40c3805a224a04bc03f0c461cb41a58678805f00bc04b40b186be02c2016c02d01c5014e0168052800b396c00240c189e2001205fc51b000902160428004817705d400240b98516001205bc84f000902d61a7800481632a1400240af89960012033c0670009029e0fa8004814b0bdc00240a381d60012027c04f000902763c2800481370e5c002406b80d60012049c7db0009023e08680048113058c00240819722001203fc9ff000901f64c7800480f707b400240398072001203cd15d000901d6016837a80e73bdc002406d805a3e8a034c389000901765cb800480b32c24002405186360012026c07f000901164ad800480870b74002403f855a001201dc37f000900de1698004804f064c002401f865e001200ec31d0009006600282ad0c3a07748ae82f4802b001400583651655002e0028065044627dc3158e630dd613da004c005000e0ab41bf8331001239940b8828505b2007c102801903e203f44ff83b900160bdc0ac823707e900260028007002a026c004800506620dfc0f889ff07720bdc171823705be0fd403c815907c1006600280150136001c004c10300120014198837f07660fdc11b8142802b0014003809b06620dfc156800907660e2400c802517462f9428382d91bca031a007c00506be0dfc15680f8800f001c00a805d013e00140048027003a10e4002800f004e00740f88037007a06f4003830300c61e4c36a836b0ca6396c3f280c2806f0224013c09f000a0024016800f03e2009c00a806300a201d2013c005002a003c00480810009005604d800700760014007800706060aac528809b004e2eb400a4027800a0c4400ac09f001e026c00282ab004e251c00a402f8cfe4012007c005000e0c0c007803f0086011401b8c751dee040c064802f016a030201bc0050012027c0268045003a003c02280b50de200da00ec005055606ac00e8db2809b001402281bd001e246408180c90356244c02688d51b1a2014223404d899a003c48c8043211223541d4820911cd011601f800700ba027c0028007001e00fc02282ab0606028406d815d016a0f2c3978e9f0f220dac0524043807e001c02e803f000e0c0c002807d001202242c3826b02fa25b44da83911d5a084c21b82f907fa153448c839f1c1e3ed201fc005008603a400780070136013402c80050d5600fa02cc129061e04aa026c005009a45bc3558376809b0284007c00500b2001c0478005001e013402c80070606002403781350e361a64034809d000a0a4c34c895d136a188c0368c61117e11b40f7876305be297c5f24069800a0a4c34c895d136a188c034904b02760a3c1038d0d0062008c0ab89f500e61144366843f0eaa122a039c4890eaa2d52037c151000901b600281c91285016602c800e809b0264007402f81a20c5c08c400f813e0014021802f001e01340398092809b2464002802f05c2003c53781e31222243c46a88f70c2219ec28785e90ee21ebc68e846f05520ea41d3806e801f2464017800f00da003c7d2802f009a0f644738911121e235447b8b1519f20dcc03d400f805e026c0038303001e0e2c01086b105261bac05480e7025a029a007c02f0136001c181800f01460eec1e580a7800a0aac19480e702ce0b42051c005136a033c051810101d5028e00282ab0261003e00282ab03da0ff41308293086e153c05382d50406071c051800e814f001413082ab03da0ff421b854f0a06028e1f18100811f002463a4045861a225a017c005005e010e0038009007723041878880805f1cf40038043007600ba020c6a3173500ee02e80bb0082000c473402f808623540038303005e012c002835f055600ec022835f078a1c7c1e580a704fe07cc0908be480bb225c18b8880808b0b4480d80af150e0112017c005005e2bf2021c8d5000a0aac53781770086023c051888111ce243c1b9805c815f001460282d0815313fc38f8762814700142bc81ed0a0210dc06f408f800a05dc155832906be0f3c2bb80af006213fc38f808e812b001419784ca800f001c04f401b803624c2046c39f0c0901de0168793054e14f2034c0050d1a186c19a403d8b7e239a01bc00506360aac05484c701b500ae01b8930800f0014003802b007a016c34880d302d600b4028806303e100f6034802b007a02c40f8403d800a001c034802b007a00240f8807711aa244c6a2804910e61e3c2e288c101ee220447b87f10542025203bc0050352124201ec02d03e2014403180051df2075415580b68057023401586d500d200f43c785bf00ed00f600280a3001200f404640a380d200ac04686d50f1e16fc05f8076811b0014015800701461a4406986f30de22b346d980b907da023205cc005063615bc57040a3800a028c00480d7000d028e0028069005604cc0038623019a1b5418d83210f1e16ec3c8836b014a028c276870506ca0b7c7348101224a0f2c16840a3800a188c190831b06be246408180a3048605044fc40a5800a0c6c15580b905ad) (ReplayFast.packedGroup 5 0x185c3f0808b13e100960198000801b0034012800080573ef401f805906c203d485d4025800e0174010400d800200160048007007e05240028a710de225147de807300f20bbc5d140058c3a012c59c8945056e003400284311ccd0056003803b00120c1405140118022001c39e8001002a000e00383450b7e14246f680030f1e34642e484b300d9004600888e68033001c02e80190043001c052803b0012024c02883b31a2e021c70d82fe80233304000400b8a12130a000c09f000200940054001800e002c000801103e200fc31180970e5a19e40998b7d01020f341e84011806a002e008800b004200ac02a88f311d2030c476402b8056001c0008021006e0074021c03b06ca088c4fb8ba307d20a0c2b34037800e00ec004805116fd00ae00080b1000d00a605280c1160e042a013c623007e009c0e48fb08023004400480010042001c473801f18360154067801d800e002405280c10daa1e3c2dd828d07b2179412040118042002400088e700aa00440008007007e00740e78a9b02960a5401840218a5a002c00086570012001c01f8345092200840218029005a31d4015878f1146222c48089310b8a170c287879103ee024403a823104a63a62016c007007e124431180090cf2088c0ea84ed0a4e051c01b830a8057002c00086570012006c015806b110500ae0048c75005a014c44740298016000432b8009000e0d14649802b0dae220c47c8fc901ca38e438880288087001c0008623007e029c33c4021800e03140004017800e01ec010400b809a002402180170002002c0038057026a019402282070acd013604c80008087002c00388e700aa003c046400b800e00ec000803f0c461c6c0528ad100de031c00586d517ca1e3c02685bb008602d403088651f421432005cad1010a0d2c2b380b5009a0512000c001001600960038009007e00ec03f83b9010600945d180b4801702ec0038001007e00ec1dc8ba3004a17f40d380be80030284000807d00160024003834500aa21ec47988e902a623ac47184451d6e0394014400b800e002c1b28065001201f405d803b02d2345c02285e5073e1ebc46088a31256222c48081b7025d01f60038001001e015e02a88e6804300fc1ae805700ca3ef403e82e3017d000605d8001000e031c04e8020816f00ec04783b70a41027600480f711ee17a448c4021800e00fc626803b00120d74032800b02d202dc11240018176001c1a2800f00421e3c3c986d5121e1b8403681090af2000405c40218b7615e405c40018002008425d84c51cce0272063c03b02860b8c04940b98aa6001c06a804d017231ac111808f1f5102ee01c80bb11ce)) (q (ReplayFast.packedGroup 4 0x2dc03386808037000400380050772187401f803b0055004e01a80048017004c0034005813e0014005800100230024003805d002a31d2002c00b060600040048007007e0014057802d18e9001600580010012001c02e8c75000a0082001c00311d90036003803b0012014403480a300e602ac510400b804a00040068011006600244458007068a00dc009801b0092016c4798ded1d0e002c0364025804a0032019c001001a00440038009068a00dc009802500360124019804b0012238c43d80e5117900ce006805b000100ae5d18678804b001c000804301821b543788d8d0f1e00ac07a85bb0159004e01f80950c36089c34686e70e36037411480c10d9619c45f5894b09d10046003803f08062b7c03c822303a6023c018803b0a4a27dc08e804e801b24640038001001a00fc0098a71004a0044004801b00920d1402e80190066012e6f68e87046a011a012c36500f201740ee4013804a00340088001000e0d1402e8013006637b4743823500e2000a019c8ed11d622f46948fc913ca2ffc1d680330ffd004e0008013004b004400680250a5a0d7c000861d000e0d1402e80a503ba042c1e780790b76049c3c787930daa08d4489819900da01dc084841f04c6008c208838b03e5009601288e68067224c45e800910f644447828ba50cc6) (q (ReplayFast.packedGroup 3 0x274021800e80130014000817b00060264016809d002d001600280088023016c0014009801200040018007004e03a401c80e1000e0d1402f8003000e00a41b2801c801300d40038003183600240018099013900260088009003e033c00180071836003e0018007001e0072008c06f0005001602e80068007001400a80010006001c02e802f007619dc30e80a50112077437386f900f20104011809b016e03c4018804507ba02a2002c003000219dc1408018800712fc000c09f0002006c008800503e2004c0018049000218740038015077200241a28063007a1b5436f879300da02140238111022a25bc43d88bd017a) (ReplayFast.packedGroup 1 0x2cc04f8003000a08b400040038012001c00580028013001c0068011000f0014000817b006a00140008009000605ec04c8007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h32 h44 h48 h58 h59 h61 h64 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,Z1640,Z2425⟩,⟨⟨(R Z468 u66 66),(R (R Z4024 u48 48) u112 112),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,(R u100 Z1846 100),Z2654⟩,⟨⟨(R Z628 u69 69),Z4131,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1374 u123 123),(R u100 Z2049 100),Z2796⟩,⟨Z847,(R u96 Z1509 96),(R u100 Z2258 100),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1045 117),Z1698,(R u121 Z2523 121)⟩,⟨⟨Z504,Z4046,Z504,Z504⟩,(R u57 Z1229 57),(R u117 Z1892 117),Z2684⟩,⟨⟨(R u70 Z668 70),Z4151,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R u121 Z2102 121),(R u117 Z2836 117)⟩,⟨Z886,Z1545,Z2303,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3635,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1746,Z2570⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R Z4069 u48 48) u112 112),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1275,(R u70 Z1946 70),(R u117 Z2736 117)⟩,⟨(R u71 Z717 71),Z1421,Z2150,(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z921 u3 3),(R u96 Z1569 96),Z2336,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z433,Z3757,Z433,Z433⟩,(R u71 Z1142 71),(R Z1798 u67 67),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,Z1322,(R u71 Z1988 71),Z2770⟩,⟨(R u1 Z795 1),(R Z1476 u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2907⟩,⟨(R Z950 u67 67),(R u96 Z1621 96),(R Z2379 u112 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R u1 Z1655 1),(R Z2431 u112 112)⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,Z1196,(R u100 Z1850 100),Z2662⟩,⟨⟨Z633,Z4137,Z633,Z633⟩,Z1379,(R u57 Z2070 57),Z2811⟩,⟨Z860,Z1513,Z2265,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3521,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1063 6),(R (R Z1716 u2 2) u36 36),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z512,Z4052,Z512,Z512⟩,(R u57 Z1235 57),(R u6 Z1912 6),Z2688⟩,⟨⟨(R u70 Z676 70),Z4156,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R u121 Z2109 121),Z2840⟩,⟨(R Z895 u66 66),Z1550,Z2311,Z3231⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3645,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1103 70),(R (R Z1769 u3 3) u36 36),Z2583⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1951 70),(R u117 Z2745 117)⟩,⟨(R u71 Z726 71),(R (R Z1450 u61 61) u157 157),(R Z2164 u122 122),Z2889⟩,⟨Z928,Z1573,Z2348,Z3295⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3824,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1150 71),(R u100 Z1830 100),Z2630⟩,⟨⟨(R Z601 u5 5),Z4116,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1997 71),(R u117 Z2781 117)⟩,⟨(R Z814 u145 145),(R Z1480 u125 125),Z2207,Z2911⟩,⟨(R Z977 u148 148),(R u96 Z1626 96),Z2394,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3441,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R (R Z1028 u5 5) u53 53),(R u65 Z1673 65),(R u57 Z2490 57)⟩,⟨⟨Z481,Z4034,Z481,Z481⟩,(R u96 Z1204 96),Z1879,(R u100 Z2676 100)⟩,⟨⟨(R u6 Z647 6),(R (R Z4141 u48 48) u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u57 Z2078 57),Z2815⟩,⟨Z872,(R u96 Z1518 96),Z2278,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3583,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1074 6),Z1724,Z2548⟩,⟨⟨(R Z521 u67 67),Z4057,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1252 121),(R u6 Z1923 6),(R u100 Z2692 100)⟩,⟨⟨Z686,Z4164,Z686,Z686⟩,(R u96 Z1413 96),Z2124,(R u117 Z2845 117)⟩,⟨Z900,(R Z1558 u32 32),(R Z2323 u125 125),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3665,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1118 7),(R u100 Z1775 100),(R Z2591 u122 122)⟩,⟨⟨Z564,Z4080,Z564,Z564⟩,Z1303,(R u7 Z1967 7),(R (R u117 Z2751 117) u125 125)⟩,⟨(R u71 Z732 71),Z1455,(R Z2169 u122 122),Z2896⟩,⟨Z935,Z1579,Z2362,(R u96 Z3303 96)⟩⟩,⟨⟨⟨Z451,Z3868,Z451,Z451⟩,(R u71 Z1156 71),(R u100 Z1835 100),Z2643⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1354,(R u71 Z2003 71),(R u117 Z2785 117)⟩,⟨(R u65 Z828 65),Z1488,(R Z2219 u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z981,(R u96 Z1632 96),Z2399,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3470,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u117 Z1037 117),(R u65 Z1681 65),(R u57 Z2503 57)⟩,⟨⟨(R Z495 u3 3),Z4041,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1220 57),(R u117 Z1884 117),Z2680⟩,⟨⟨(R u6 Z653 6),(R (R Z4146 u48 48) u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1400 u32 32),(R u121 Z2093 121),(R Z2832 u53 53)⟩,⟨Z878,(R u96 Z1523 96),(R (R Z2299 u61 61) u173 173),Z3200⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3611,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),(R u100 Z1731 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z526 u67 67),Z4062,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1260 121),(R u70 Z1938 70),(R u117 Z2729 117)⟩,⟨(R u7 Z703 7),Z1417,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2850⟩,⟨Z911,(R u96 Z1564 96),(R Z2328 u125 125),Z3257⟩⟩,⟨⟨⟨Z421,Z3746,Z421,Z421⟩,(R u7 Z1127 7),Z1783,Z2606⟩,⟨⟨Z575,Z4084,Z575,Z575⟩,(R Z1318 u122 122),(R u7 Z1974 7),Z2765⟩,⟨(R u96 Z771 96),Z1465,Z2185,Z2901⟩,⟨(R Z945 u67 67),(R u96 Z1616 96),Z2374,Z3317⟩⟩,⟨⟨⟨Z459,Z4018,Z459,Z459⟩,Z1176,(R u100 Z1840 100),Z2648⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,(R Z1370 u123 123),(R (R (R Z2033 u8 8) u36 36) u48 48),Z2791⟩,⟨(R u65 Z835 65),Z1500,(R u100 Z2251 100),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z989,(R u96 Z1636 96),Z2420,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,Z999,(R u1 Z1644 1),Z2427⟩,⟨⟨(R Z469 u66 66),Z4025,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1191 96),(R u100 Z1847 100),Z2656⟩,⟨⟨(R Z630 u69 69),(R (R Z4132 u48 48) u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R (R Z2061 u72 72) u112 112),Z2797⟩,⟨Z854,(R u96 Z1510 96),Z2259,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3501,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u117 Z1048 117),Z1701,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z506,Z4047,Z506,Z506⟩,(R u57 Z1231 57),(R u117 Z1895 117),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z670 70),Z4152,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1406 96),(R u121 Z2104 121),Z2837⟩,⟨Z889,Z1546,Z2304,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1099 70),Z1760,Z2571⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,Z1277,(R u70 Z1947 70),(R u117 Z2738 117)⟩,⟨(R u71 Z720 71),Z1425,Z2154,(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z924 u3 3),(R u96 Z1570 96),Z2337,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z434,Z3816,Z434,Z434⟩,(R u71 Z1144 71),(R u100 Z1826 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z580,Z4113,Z580,Z580⟩,Z1334,(R u71 Z1991 71),Z2771⟩,⟨(R u1 Z798 1),(R Z1477 u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2908⟩,⟨Z951,(R u96 Z1622 96),(R Z2381 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,(R u1 Z1656 1),(R Z2432 u112 112)⟩,⟨⟨Z477,Z4031,Z477,Z477⟩,(R u96 Z1198 96),(R u100 Z1851 100),Z2665⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u57 Z2072 57),Z2812⟩,⟨Z863,Z1514,(R u100 Z2269 100),Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1065 6),(R u100 Z1720 100),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z513,Z4053,Z513,Z513⟩,(R u121 Z1246 121),(R u6 Z1918 6),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z677 70),Z4157,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,Z2112,Z2841⟩,⟨(R Z896 u66 66),Z1552,Z2313,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3651,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1105,(R (R Z1771 u3 3) u36 36),Z2586⟩,⟨⟨Z558,Z4075,Z558,Z558⟩,(R (R Z1294 u58 58) u154 154),Z1952,(R (R u117 Z2747 117) u125 125)⟩,⟨(R u71 Z727 71),(R (R Z1451 u61 61) u157 157),(R Z2166 u122 122),Z2890⟩,⟨Z929,Z1575,(R Z2351 u48 48),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3825,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),(R u100 Z1831 100),Z2639⟩,⟨⟨(R Z602 u5 5),Z4117,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1999 71),(R u117 Z2782 117)⟩,⟨(R u65 Z821 65),Z1481,Z2209,(R u57 Z2926 57)⟩,⟨Z978,(R u96 Z1627 96),Z2395,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3443,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1032,(R u65 Z1675 65),(R u57 Z2496 57)⟩,⟨⟨Z484,Z4037,Z484,Z484⟩,(R u96 Z1207 96),Z1880,Z2677⟩,⟨⟨(R u6 Z648 6),(R (R Z4143 u48 48) u112 112),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u57 Z2080 57),Z2823⟩,⟨Z873,(R u96 Z1519 96),Z2280,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z368,Z3598,Z368,Z368⟩,(R u6 Z1076 6),Z1725,Z2551⟩,⟨⟨(R Z522 u67 67),Z4059,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1255 121),(R u6 Z1924 6),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z697 7),Z4165,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1414 96),Z2126,(R u117 Z2846 117)⟩,⟨Z902,(R u96 Z1561 96),(R Z2325 u125 125),Z3245⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3689,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),(R u100 Z1777 100),(R Z2592 u122 122)⟩,⟨⟨Z566,Z4081,Z566,Z566⟩,Z1306,(R u7 Z1968 7),(R (R u117 Z2752 117) u125 125)⟩,⟨Z735,Z1456,Z2170,Z2898⟩,⟨Z937,Z1586,Z2363,(R u96 Z3305 96)⟩⟩,⟨⟨⟨Z453,Z4015,Z453,Z453⟩,Z1158,(R u100 Z1836 100),(R Z2644 u123 123)⟩,⟨⟨Z613,Z4122,Z613,Z613⟩,Z1356,(R u71 Z2004 71),(R u117 Z2786 117)⟩,⟨(R u65 Z830 65),Z1490,(R Z2220 u123 123),(R u121 Z2942 121)⟩,⟨Z985,(R u96 Z1633 96),Z2401,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3488,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u117 Z1039 117),(R u65 Z1682 65),(R u121 Z2516 121)⟩,⟨⟨(R Z496 u3 3),Z4042,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1223 57),(R u117 Z1886 117),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z661 70),Z4147,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1402 96),(R u121 Z2096 121),(R u117 Z2833 117)⟩,⟨Z880,Z1525,(R (R Z2300 u61 61) u173 173),Z3204⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3613,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),(R u100 Z1733 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,(R u121 Z1261 121),(R u70 Z1940 70),(R u117 Z2730 117)⟩,⟨(R u7 Z704 7),(R u96 Z1418 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2857⟩,⟨Z913,(R u96 Z1565 96),Z2329,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z424,Z3749,Z424,Z424⟩,(R u7 Z1129 7),Z1784,Z2610⟩,⟨⟨Z576,Z4086,Z576,Z576⟩,(R Z1319 u122 122),(R u7 Z1976 7),Z2766⟩,⟨(R u96 Z777 96),Z1466,Z2188,Z2902⟩,⟨(R Z947 u67 67),(R u96 Z1617 96),(R Z2376 u112 112),Z3318⟩⟩,⟨⟨⟨Z460,Z4021,Z460,Z460⟩,(R (R Z1184 u8 8) u32 32),(R u100 Z1841 100),Z2649⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,(R Z1371 u123 123),(R u100 Z2038 100),Z2792⟩,⟨(R u65 Z837 65),(R Z1502 u32 32),Z2252,Z3052⟩,⟨Z990,(R u96 Z1637 96),Z2421,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,(R u1 Z1649 1),(R Z2429 u112 112)⟩,⟨⟨(R Z472 u66 66),Z4026,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1193,(R u100 Z1848 100),Z2658⟩,⟨⟨(R Z631 u69 69),Z4134,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1377,Z2064,Z2805⟩,⟨Z856,(R u96 Z1511 96),(R u100 Z2263 100),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),Z1710,(R u121 Z2528 121)⟩,⟨⟨Z507,Z4048,Z507,Z507⟩,(R u57 Z1232 57),(R Z1900 u69 69),Z2686⟩,⟨⟨(R u70 Z673 70),Z4154,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1407 96),(R u121 Z2106 121),Z2838⟩,⟨(R Z892 u66 66),Z1547,Z2306,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3642,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),Z1763,Z2579⟩,⟨⟨Z555,Z4071,Z555,Z555⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1949 70),(R u117 Z2739 117)⟩,⟨(R u71 Z721 71),Z1428,Z2156,(R (R Z2885 u64 64) u184 184)⟩,⟨Z925,Z1571,Z2339,Z3291⟩⟩,⟨⟨⟨Z437,Z3817,Z437,Z437⟩,(R u71 Z1146 71),(R u100 Z1827 100),Z2626⟩,⟨⟨Z596,Z4114,Z596,Z596⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1993 71),(R Z2776 u53 53)⟩,⟨(R u1 Z802 1),(R Z1478 u125 125),Z2200,Z2909⟩,⟨(R Z973 u148 148),(R u96 Z1623 96),Z2382,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,(R Z1661 u161 161),(R Z2433 u112 112)⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,(R u96 Z1200 96),Z1852,Z2674⟩,⟨⟨(R u6 Z641 6),Z4139,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u57 Z2074 57),Z2813⟩,⟨(R Z866 u2 2),Z1516,(R Z2272 u112 112),Z3178⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),(R u100 Z1721 100),Z2541⟩,⟨⟨Z516,(R (R Z4055 u48 48) u112 112),Z516,Z516⟩,(R u121 Z1249 121),(R u6 Z1920 6),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z679 70),Z4162,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,Z2117,(R u117 Z2843 117)⟩,⟨(R Z897 u66 66),Z1553,Z2317,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R u100 Z1773 100),(R Z2588 u122 122)⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,(R (R Z1295 u58 58) u154 154),Z1958,(R (R u117 Z2748 117) u125 125)⟩,⟨(R u71 Z729 71),(R (R Z1453 u61 61) u157 157),(R Z2167 u122 122),Z2892⟩,⟨Z931,Z1576,Z2360,(R u96 Z3299 96)⟩⟩,⟨⟨⟨Z448,Z3854,Z448,Z448⟩,(R u71 Z1153 71),(R u100 Z1832 100),(R Z2641 u123 123)⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2000 71),(R u117 Z2783 117)⟩,⟨(R u65 Z824 65),Z1486,Z2214,(R u57 Z2927 57)⟩,⟨Z979,(R u96 Z1628 96),Z2396,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3445,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u117 Z1034 117),(R u65 Z1676 65),(R u57 Z2497 57)⟩,⟨⟨Z490,Z4038,Z490,Z490⟩,(R Z1212 u72 72),(R u117 Z1881 117),Z2678⟩,⟨⟨(R u6 Z650 6),(R (R Z4144 u48 48) u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u57 Z2081 57),Z2824⟩,⟨Z875,(R u96 Z1520 96),Z2283,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3602,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1727,Z2560⟩,⟨⟨(R Z524 u67 67),Z4060,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u121 Z1257 121),(R u6 Z1925 6),Z2695⟩,⟨⟨(R u7 Z700 7),Z4166,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2135,(R u117 Z2847 117)⟩,⟨Z905,(R u96 Z1562 96),(R Z2326 u125 125),Z3246⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3690,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1124 7),(R u100 Z1778 100),(R Z2593 u122 122)⟩,⟨⟨Z569,(R (R Z4082 u48 48) u112 112),Z569,Z569⟩,Z1312,(R u7 Z1971 7),Z2753⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z1459,Z2181,Z2899⟩,⟨Z939,(R u96 Z1614 96),Z2365,(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z454,Z4016,Z454,Z454⟩,Z1163,(R u100 Z1837 100),(R Z2646 u123 123)⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,Z1362,Z2005,(R u117 Z2787 117)⟩,⟨(R u65 Z832 65),Z1491,(R Z2221 u123 123),(R u121 Z2943 121)⟩,⟨Z986,(R u96 Z1634 96),(R Z2404 u48 48),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,Z1687,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,(R u57 Z1225 57),Z1889,Z2682⟩,⟨⟨(R u70 Z664 70),Z4149,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R u121 Z2098 121),(R u117 Z2834 117)⟩,⟨Z882,Z1526,(R (R Z2301 u61 61) u173 173),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),Z1736,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4066,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1269,(R u70 Z1941 70),(R u117 Z2732 117)⟩,⟨(R u7 Z706 7),(R u96 Z1419 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2859⟩,⟨Z916,(R u96 Z1566 96),Z2334,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z425,Z3754,Z425,Z425⟩,(R u7 Z1130 7),Z1786,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,(R Z1320 u122 122),(R u7 Z1977 7),Z2767⟩,⟨(R (R Z787 u72 72) u112 112),Z1468,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2903⟩,⟨(R Z948 u67 67),(R u96 Z1618 96),(R Z2377 u112 112),Z3319⟩⟩,⟨⟨⟨Z463,Z4022,Z463,Z463⟩,(R (R Z1187 u8 8) u32 32),(R u100 Z1842 100),Z2651⟩,⟨⟨Z625,Z4128,Z625,Z625⟩,(R Z1372 u123 123),Z2040,Z2793⟩,⟨Z840,(R Z1505 u32 32),Z2253,Z3096⟩,⟨Z993,(R u96 Z1638 96),Z2422,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3412,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1001,(R u1 Z1650 1),(R Z2430 u112 112)⟩,⟨⟨(R Z473 u66 66),Z4028,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u96 Z1194 96),(R u100 Z1849 100),Z2660⟩,⟨⟨(R Z632 u69 69),Z4136,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1378,(R u57 Z2067 57),Z2806⟩,⟨Z858,Z1512,(R u100 Z2264 100),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,(R (R Z1715 u2 2) u36 36),(R u121 Z2529 121)⟩,⟨⟨Z510,Z4049,Z510,Z510⟩,(R u57 Z1234 57),Z1905,(R u100 Z2687 100)⟩,⟨⟨(R u70 Z674 70),Z4155,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1408 96),(R u121 Z2107 121),Z2839⟩,⟨(R Z894 u66 66),Z1549,Z2307,Z3211⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3644,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),(R (R Z1768 u3 3) u36 36),Z2580⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1950 70),(R u117 Z2742 117)⟩,⟨(R u71 Z723 71),Z1431,Z2161,Z2887⟩,⟨Z926,Z1572,Z2346,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z440,Z3823,Z440,Z440⟩,(R u71 Z1148 71),(R u100 Z1828 100),Z2627⟩,⟨⟨Z599,(R (R Z4115 u48 48) u112 112),Z599,Z599⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1994 71),(R u117 Z2780 117)⟩,⟨(R u1 Z811 1),(R Z1479 u125 125),Z2203,Z2910⟩,⟨(R Z976 u148 148),(R u96 Z1624 96),Z2393,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3427,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1027 u5 5) u53 53),(R u65 Z1670 65),Z2488⟩,⟨⟨Z480,Z4033,Z480,Z480⟩,Z1202,(R (R Z1875 u5 5) u53 53),Z2675⟩,⟨⟨(R u6 Z642 6),(R (R Z4140 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u57 Z2076 57),Z2814⟩,⟨(R Z868 u2 2),Z1517,Z2276,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R u100 Z1722 100),Z2547⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,(R u121 Z1251 121),(R u6 Z1921 6),Z2691⟩,⟨⟨Z682,Z4163,Z682,Z682⟩,(R u96 Z1412 96),Z2122,(R u117 Z2844 117)⟩,⟨Z898,(R Z1555 u32 32),Z2320,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3663,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),(R u100 Z1774 100),(R Z2589 u122 122)⟩,⟨⟨Z561,Z4079,Z561,Z561⟩,Z1300,(R u7 Z1965 7),(R (R u117 Z2750 117) u125 125)⟩,⟨(R u71 Z730 71),(R (R Z1454 u61 61) u157 157),(R Z2168 u122 122),Z2894⟩,⟨Z933,Z1578,Z2361,Z3301⟩⟩,⟨⟨⟨Z450,Z3866,Z450,Z450⟩,(R u71 Z1155 71),(R u100 Z1833 100),(R Z2642 u123 123)⟩,⟨⟨Z610,Z4120,Z610,Z610⟩,Z1353,(R u71 Z2002 71),(R u117 Z2784 117)⟩,⟨(R u65 Z826 65),Z1487,(R Z2217 u123 123),(R u57 Z2928 57)⟩,⟨Z980,(R u96 Z1629 96),Z2398,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3446,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1035,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z493,(R (R Z4040 u48 48) u112 112),Z493,Z493⟩,Z1216,Z1883,(R u100 Z2679 100)⟩,⟨⟨(R u6 Z651 6),(R (R Z4145 u48 48) u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R u57 Z2083 57),(R Z2829 u53 53)⟩,⟨Z876,(R u96 Z1522 96),(R (R Z2297 u61 61) u173 173),Z3198⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3610,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),(R u100 Z1730 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z525 u67 67),Z4061,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u121 Z1258 121),(R u70 Z1935 70),(R u117 Z2727 117)⟩,⟨⟨(R u7 Z701 7),Z4167,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2849⟩,⟨Z907,(R u96 Z1563 96),(R Z2327 u125 125),Z3247⟩⟩,⟨⟨⟨Z417,Z3696,Z417,Z417⟩,(R u7 Z1126 7),(R u100 Z1780 100),Z2594⟩,⟨⟨Z574,Z4083,Z574,Z574⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2764⟩,⟨(R u96 Z768 96),Z1462,Z2183,Z2900⟩,⟨Z942,(R u96 Z1615 96),Z2372,(R Z3311 u112 112)⟩⟩,⟨⟨⟨Z457,Z4017,Z457,Z457⟩,Z1170,(R u100 Z1839 100),Z2647⟩,⟨⟨Z618,(R (R Z4124 u48 48) u112 112),Z618,Z618⟩,Z1365,Z2011,(R u117 Z2788 117)⟩,⟨(R u65 Z834 65),Z1499,(R Z2222 u123 123),(R u121 Z2944 121)⟩,⟨Z988,(R u96 Z1635 96),Z2419,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1043 117),Z1693,(R u121 Z2522 121)⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,(R u57 Z1226 57),(R u117 Z1890 117),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z667 70),Z4150,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R u121 Z2100 121),(R u117 Z2835 117)⟩,⟨Z884,Z1534,(R (R Z2302 u61 61) u173 173),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3633,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),(R Z1744 u66 66),Z2568⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4067,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1274,(R u70 Z1944 70),(R u117 Z2733 117)⟩,⟨(R u71 Z714 71),(R u96 Z1420 96),Z2145,(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z919 u3 3),(R u96 Z1567 96),Z2335,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z431,Z3756,Z431,Z431⟩,(R u71 Z1139 71),Z1789,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2768⟩,⟨Z792,Z1471,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2906⟩,⟨(R Z949 u67 67),(R u96 Z1620 96),(R Z2378 u112 112),Z3320⟩⟩,⟨⟨⟨Z466,Z4023,Z466,Z466⟩,(R (R Z1189 u8 8) u32 32),(R u100 Z1845 100),Z2652⟩,⟨⟨(R Z627 u69 69),Z4130,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u100 Z2043 100),Z2794⟩,⟨Z845,(R u96 Z1508 96),(R u100 Z2257 100),(R (R Z3099 u122 122) u123 123)⟩,⟨Z996,(R u96 Z1639 96),Z2424,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
