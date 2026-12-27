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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15235375275) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3342687) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 50583239688212)) (node (node (lf 1695889) (lf 62129856946257) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 17248542897) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 8523595838) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (lf 15503909063) (lf 14967087313)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107957911) (lf 131956697071716) (lf 101717107957911) (lf 101717107957911)) (lf 15906611405) (lf 61029808365639))) (node (node (node (lf 565253) (lf 13429788193594314162220) (lf 565253) (lf 565253)) (node (lf 1026915284316102788) (lf 3252619) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 103916399665325) (lf 51682885648406)) (node (node (lf 1712273) (lf 132507057856689) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 16107233392) (lf 4094009381) (lf 4094009381)) (lf 1153024871049330848) (lf 12839492372788973043740)) (node (node (lf 118209782145171) (lf 17249067249) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 119858847760436) (lf 12550840499) (lf 12550840499)) (lf 14027366537) (lf 17248690337)) (node (node (lf 14832345243) (lf 3195179) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 16040730831) (lf 131407143297191))) (node (node (node (lf 9740061023700435124228) (lf 139104127590573) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 12080685108) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705591) (lf 1777879)) (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 14161600707) (lf 16980353181)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 139650191573046) (lf 33538661720085) (lf 33538661720085)) (lf 1486237360290619458) (lf 15369789635)) (node (node (lf 6375596055) (lf 3162431) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 1712333) (lf 66527500738601))) (node (node (node (lf 1679493) (lf 16175194287) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750308872) (lf 16107217008) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 105015911309487) (lf 1794139)) (node (node (lf 99516071190675) (lf 8389361724) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 16912621692) (lf 12819226791) (lf 12819226791)) (lf 125908377182403) (lf 17114587355)) (node (node (lf 50029859659795) (lf 3162383) (lf 50029859659795) (lf 50029859659795)) (node (lf 828761849185206420) (lf 138552693194836) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 486444291670442020)) (node (node (lf 10805829785) (lf 3162443) (lf 10805829785) (lf 10805829785)) (lf 279256166205636634) (lf 14295916739) (lf 136904835899561)))) (node (node (node (node (lf 548899) (lf 129757540335786) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3342691) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 990910679573217476)) (node (node (lf 1433759) (lf 508967238280806448) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 12483354682) (lf 102816082665643) (lf 102816082665643)) (lf 12685025441) (lf 999920078253801626)) (node (node (lf 47832447049751) (lf 141304358756543) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (lf 127008023109831) (lf 14967054497)) (node (node (lf 1946378261) (lf 3244321) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552530086) (lf 131956831289446) (lf 855785096552530086) (lf 855785096552530086)) (lf 6376005711) (lf 495453140528414790))) (node (node (node (lf 1613957) (lf 16175177901) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 1105925) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 122609976631447)) (node (node (lf 3422724115) (lf 132506789224625) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 16912539772) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 14832853197)) (node (node (lf 7896026202252887867526) (lf 17249050873) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 136351522422836) (lf 12550824083) (lf 12550824083)) (lf 15638077577) (lf 1153043565163184288)) (node (node (lf 12684861589) (lf 3178801) (lf 12684861589) (lf 12684861589)) (lf 11511308765289750265880) (lf 14966972615) (lf 1044962122311188646))) (node (node (node (lf 368657) (lf 62129856897103) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 12483338298) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216672799) (lf 14564384921)) (node (node (lf 7748434236364146507923) (lf 141303956185305) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 14362484822) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 1826911)) (node (node (lf 119309428007063) (lf 3326211) (lf 119309428007063) (lf 119309428007063)) (node (lf 270245118056103956) (lf 125356808634426) (lf 270245118056103956) (lf 270245118056103956)) (lf 120410282221763) (lf 1876069)) (node (node (lf 12819112095) (lf 3309887) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 1728595) (lf 15638257893))) (node (node (node (lf 918828892453732484) (lf 140203907735759) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 16912523388) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866527) (lf 423388948615282762)) (node (node (lf 117110136283283) (lf 141304224653533) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 98966247473176) (lf 1450033) (lf 1450033)) (lf 125908377247941) (lf 14967038111)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930791) (lf 126458199326806) (lf 34638441930791) (lf 34638441930791)) (lf 7315497029) (lf 130307766132933)) (node (node (lf 10805813401) (lf 3178833) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 14430134419) (lf 16175145129)))) (node (node (node (node (lf 1204359) (lf 62129722662989) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3309933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 990909030104334484)) (node (node (lf 1187857) (lf 141303419363565) (lf 1187857) (lf 1187857)) (node (lf 102266259734699) (lf 14362402902) (lf 102266259734699) (lf 102266259734699)) (lf 17248493745) (lf 51133398294605)) (node (node (lf 87421443301523) (lf 140754602934462) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (lf 13356277897) (lf 14832836817)) (node (node (lf 4093911069) (lf 3195173) (lf 4093911069) (lf 4093911069)) (node (lf 855784546461073558) (lf 136355548954736) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449731147) (lf 495452590436827174))) (node (node (node (lf 319495) (lf 16980484301) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 1187845) (lf 56628540153895) (lf 56628540153895)) (lf 16980091053) (lf 999917878962176150)) (node (node (lf 5570224147) (lf 9445818464107209818288) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 10201735192) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 13745439023113) (lf 2105597) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579237) (lf 116560447045686) (lf 31339638579237) (lf 31339638579237)) (lf 1044949476048404616) (lf 6913040483)) (node (node (lf 1302559) (lf 3162419) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 1712209) (lf 62129454243941))) (node (node (node (lf 630813) (lf 69826438291535) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 14362386518) (lf 22542605918217) (lf 22542605918217)) (lf 12819325103) (lf 14564368537)) (node (node (lf 46732801122323) (lf 140754200232120) (lf 46732801122323) (lf 46732801122323)) (node (lf 4058562945784431853606) (lf 15302008932) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 11953868503918561476612) (lf 69825364451407)) (node (node (lf 7969714099905612644488) (lf 3227913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995749) (lf 138550948364346) (lf 103915996995749) (lf 103915996995749)) (lf 13893198019) (lf 55531981545509)) (node (node (lf 14966579355) (lf 3227973) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 5704933395) (lf 132506789404841))) (node (node (node (lf 253959) (lf 16040911023) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 1187847) (lf 128105521160357) (lf 128105521160357)) (lf 12819341497) (lf 423388398255423514)) (node (node (lf 117110136348821) (lf 140754468700348) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 117657945423896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 120407194837147) (lf 3227925) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 139652339056726) (lf 30239992635415) (lf 30239992635415)) (lf 13758980293) (lf 1062977070778040516)) (node (node (lf 2885984291) (lf 3195229) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 51132995625029) (lf 16040960203)))) (node (node (node (node (lf 1089541) (lf 68726792429645) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3244399) (lf 125905692598437) (lf 125905692598437)) (lf 12685107381) (lf 52232641470487)) (node (node (lf 663569) (lf 132507192074417) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 15301927012) (lf 7315234859) (lf 7315234859)) (lf 1153025970829459632) (lf 68725718605853)) (node (node (lf 118208171548823) (lf 17249067261) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 100067638165556) (lf 3959840803) (lf 3959840803)) (lf 15638143175) (lf 14832771233)) (node (node (lf 6241624093) (lf 3227943) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136309) (lf 139654620758136) (lf 66524279136309) (lf 66524279136309)) (lf 4058707078566841499718) (lf 131407277777095))) (node (node (node (lf 1368199) (lf 132507057823917) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 10201636888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298010295745849426076) (lf 14564384981)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 12080783412) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 14832804045)) (node (node (lf 252215324504653832) (lf 2105585) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 29140480991253) (lf 126456051843126) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 6913024035)) (node (node (lf 2080595991) (lf 3178813) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 14027448525) (lf 62129454243881))) (node (node (node (lf 1417361) (lf 13503584176538181550126) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 15301910628) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12819292319) (lf 2040025)) (node (node (lf 46732801187861) (lf 2072701) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 16107315312) (lf 16040468655) (lf 16040468655)) (lf 14295802051) (lf 12913148743045081579550)) (node (node (lf 7969822190145161560200) (lf 3244301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 125358553464916) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3162439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 6107586627) (lf 136905372803301))) (node (node (node (lf 647215) (lf 140203773452463) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 10201653272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819308721) (lf 121510733439179)) (node (node (lf 7822230220957683957892) (lf 2089087) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 131951596797976) (lf 11879702697) (lf 11879702697)) (lf 14430036163) (lf 140202699579599)) (node (node (lf 102815008776339) (lf 3227927) (lf 102815008776339) (lf 102815008776339)) (node (lf 252231819058266134) (lf 136354072559706) (lf 252231819058266134) (lf 252231819058266134)) (lf 14832771277) (lf 1062977070777794724)) (node (node (lf 3422871587) (lf 3162463) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 50583239802948) (lf 15906463915))))) (node (node (node (node (node (lf 286727) (lf 130857723248842) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 3195235) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 119311307530437)) (node (node (lf 1302663) (lf 62129856946225) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 12214255623) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248542881) (lf 120410684874907)) (node (node (lf 47830836387863) (lf 69826371108926) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686381) (lf 100066832859176) (lf 16174686381) (lf 16174686381)) (lf 118211393151171) (lf 17248805085)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 136354743648356) (lf 101717107859607) (lf 101717107859607)) (lf 8707854109071898132676) (lf 61029808365607))) (node (node (node (lf 1122437) (lf 16175177957) (lf 1122437) (lf 1122437)) (node (lf 1026919682362613892) (lf 3187075) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 103916399665309) (lf 47834259308566)) (node (node (lf 1204243) (lf 141303419347153) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 16643981319) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 12839492372788972978204)) (node (node (lf 118209782210711) (lf 17249067249) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170899) (lf 125356405981236) (lf 12148170899) (lf 12148170899)) (lf 15638143173) (lf 1153043565163249872)) (node (node (lf 10805813397) (lf 3244331) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 13893198023) (lf 1071984270166999238))) (node (node (node (lf 11342651529) (lf 9298240007367613317292) (lf 11342651529) (lf 11342651529)) (node (lf 127005875314855) (lf 12214255621) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705583) (lf 16711885015)) (node (node (lf 14161207443) (lf 1728691) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 101715094462613) (lf 3227907) (lf 101715094462613) (lf 101715094462613)) (node (lf 270246767524986916) (lf 116560715481146) (lf 270246767524986916) (lf 270246767524986916)) (lf 113813212455107) (lf 1892579)) (node (node (lf 6375858207) (lf 3211583) (lf 6375858207) (lf 6375858207)) (lf 16711622837) (lf 16174948557) (lf 66528037642281))) (node (node (node (lf 1417373) (lf 140203907735783) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 16643981317) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 52233044189211)) (node (node (lf 117108257235091) (lf 68726725247036) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 17046683665) (lf 16040452263) (lf 16040452263)) (lf 14295867589) (lf 14967070879)) (node (node (lf 50031738740763) (lf 3211535) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 139652204838996) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 486445941139210276)) (node (node (lf 10805829785) (lf 3195211) (lf 10805829785) (lf 10805829785)) (lf 279256166205571098) (lf 14295916691) (lf 15638241449)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857051963562) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 8117540287063797563540)) (node (node (lf 1695903) (lf 508967238012370992) (lf 1695903) (lf 1695903)) (node (lf 11745468587) (lf 14227767303) (lf 11745468587) (lf 11745468587)) (lf 17248526513) (lf 990912328639266970)) (node (node (lf 84022336846697872777953286) (lf 140203773386943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 119858042454056) (lf 3691421747) (lf 3691421747)) (lf 8486466157489704943750) (lf 17248805073)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552530070) (lf 136354877866086) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449747535) (lf 495453140528414758))) (node (node (node (lf 1105927) (lf 16980484325) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 1089543) (lf 56627600613411) (lf 56627600613411)) (lf 12685058221) (lf 122609976533143)) (node (node (lf 5570207763) (lf 9445818464107210014928) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 17046683655) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 16980353243)) (node (node (lf 7896026205551489900678) (lf 17249050873) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 837769598330101906) (lf 138550545711156) (lf 837769598330101906) (lf 837769598330101906)) (lf 15638143113) (lf 1153043564894748832)) (node (node (lf 14832345237) (lf 3211569) (lf 14832345237) (lf 14832345237)) (lf 12416639157) (lf 16040714439) (lf 1071984270166769830))) (node (node (node (lf 630801) (lf 62129856897071) (lf 630801) (lf 630801)) (node (lf 1035927981531652230) (lf 14227767301) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11732412989545260630046) (lf 136903762043033)) (node (node (lf 1220629) (lf 141303956185273) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 14630469649) (lf 4228243495) (lf 4228243495)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (node (lf 270246767524872212) (lf 126456320278586) (lf 270246767524872212) (lf 270246767524872212)) (lf 13758980291) (lf 57731139264549)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (lf 12416524441) (lf 5839167571) (lf 128108608659625))) (node (node (node (lf 253969) (lf 140203907735727) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 17046683653) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833775) (lf 423388948615282714)) (node (node (lf 99516339658901) (lf 139104127525053) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 100065759117336) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172895966150788) (lf 17114587343)) (node (node (lf 10404369013426501156891) (lf 3326223) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638441930775) (lf 131955757547606) (lf 34638441930775) (lf 34638441930775)) (lf 7315628109) (lf 130307766132901)) (node (node (lf 1319069) (lf 3211601) (lf 1319069) (lf 1319069)) (lf 105016045559963) (lf 14698569923) (lf 16712016041)))) (node (node (node (node (lf 1597575) (lf 62129722662957) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3342701) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 990910679573102740)) (node (node (lf 139273) (lf 132507192107217) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 17248493729) (lf 68725718605909)) (node (node (lf 100615582834835) (lf 1153061708313116862) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 136350717116456) (lf 3959873587) (lf 3959873587)) (lf 14564335815) (lf 17248788697)) (node (node (lf 6241394717) (lf 3227941) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 131407277777123))) (node (node (node (lf 581639) (lf 16980484269) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 16980091037) (lf 972895731106496662)) (node (node (lf 5570256915) (lf 9445818464106941382832) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 11274616849) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 31337759301653) (lf 17249018097) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638579221) (lf 117659958689846) (lf 31339638579221) (lf 31339638579221)) (lf 1044953874094915720) (lf 6778806339)) (node (node (lf 2214846487) (lf 3309875) (lf 2214846487) (lf 2214846487)) (lf 12416639145) (lf 1513254010252525584) (lf 66527500755045))) (node (node (node (lf 630829) (lf 69826438291503) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 14630469637) (lf 26940786663433) (lf 26940786663433)) (lf 12819325087) (lf 16711885013)) (node (node (lf 29139004497941) (lf 136904768684216) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 15435874321) (lf 11879702699) (lf 11879702699)) (lf 11953940561512599404548) (lf 69825364451359)) (node (node (lf 7969822190145161576596) (lf 3326217) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 139650460008506) (lf 103915996995733) (lf 103915996995733)) (lf 14698537163) (lf 59930430971973)) (node (node (lf 12819095703) (lf 3260741) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 6107619411) (lf 16712016103))) (node (node (node (lf 647175) (lf 17114718415) (lf 647175) (lf 647175)) (node (lf 128104984289417) (lf 1105937) (lf 128104984289417) (lf 128104984289417)) (lf 12819341489) (lf 122610379350227)) (node (node (lf 6641530511650192507012) (lf 1153060608667254972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914660876304) (lf 119856968712216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 12027664488512300269574) (lf 122610245099679)) (node (node (lf 102814874558611) (lf 3277077) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 125358956118106) (lf 34638307581975) (lf 34638307581975)) (lf 14832738507) (lf 1062977070778040484)) (node (node (lf 3422855203) (lf 3277149) (lf 3422855203) (lf 3422855203)) (lf 105015911276715) (lf 51132995624981) (lf 16040960171)))) (node (node (node (node (lf 73733) (lf 68726792429613) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (lf 12685107373) (lf 47834326425623)) (node (node (lf 1187977) (lf 132507191877809) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 15435874311) (lf 3288703013) (lf 3288703013)) (lf 1153025970829459616) (lf 68725718556749)) (node (node (lf 118209782161559) (lf 17249067261) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (lf 15637995657) (lf 17248788641)) (node (node (lf 10805813403) (lf 3309863) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 139654889193596) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 131407277777063))) (node (node (node (lf 1630343) (lf 139104396091597) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 14564384981)) (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 12214255633) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161584323) (lf 16980353237)) (node (node (lf 252219172996694024) (lf 3162371) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 33538930286629) (lf 131953610063926) (lf 33538930286629) (lf 33538930286629)) (lf 50033081278531) (lf 13060754226330580041762)) (node (node (lf 4228112411) (lf 3195197) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 1712335) (lf 66527500754985))) (node (node (node (lf 1679505) (lf 16175194343) (lf 1679505) (lf 1679505)) (node (lf 3837138962656239321096) (lf 15435874309) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 17114325175) (lf 1777817)) (node (node (lf 83417800140907063963435012) (lf 68726792364093) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 16643981329) (lf 11745452199) (lf 11745452199)) (lf 15369543875) (lf 12913288357382577569822)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 126458065109076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5167996997) (lf 486445941139456068)) (node (node (lf 1318945) (lf 3211591) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 6107586579) (lf 16175145189))) (node (node (node (lf 9961593105864873607174) (lf 9372026984762097385646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 11274616839) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819308705) (lf 121510733373595)) (node (node (lf 1237015) (lf 69826438225983) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 136349643374616) (lf 132503030849705) (lf 132503030849705)) (lf 15503777987) (lf 140202699579551)) (node (node (lf 120407194820755) (lf 3277079) (lf 120407194820755) (lf 120407194820755)) (node (lf 279253966913847318) (lf 138553095848026) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906513101) (lf 1892455)) (node (node (lf 6644097059) (lf 3211615) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 50583239802900) (lf 16040878283))))) (node (node (node (node (node (lf 286739) (lf 130857723248810) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3228003) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 119311307415701)) (node (node (lf 1433735) (lf 508967238281003088) (lf 1433735) (lf 1433735)) (node (lf 1342104577880981547) (lf 12214919222) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12685090993) (lf 999920078253867210)) (node (node (lf 47832447000599) (lf 141304358887647) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686377) (lf 102265856147496) (lf 16174686377) (lf 16174686377)) (lf 127007486173379) (lf 14967087265)) (node (node (lf 981886983952629915) (lf 3178785) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642841239) (lf 138553766936676) (lf 105015642841239) (lf 105015642841239)) (lf 1695823) (lf 56631493189671))) (node (node (node (lf 1220741) (lf 16980517101) (lf 1220741) (lf 1220741)) (node (lf 1026919682631049348) (lf 3219847) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 139100906021045) (lf 51682885550102)) (node (node (lf 1543675923) (lf 132507057660081) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16644104312) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 12839492372788570325020)) (node (node (lf 6715326495144419672198) (lf 2105599) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 126455917625396) (lf 12550856883) (lf 12550856883)) (lf 15637979273) (lf 999920078052524192)) (node (node (lf 12684894365) (lf 3260715) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 14966972619) (lf 1071984270166999206))) (node (node (node (lf 6198790635083801870468) (lf 1957999) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 12214902838) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 14564384921)) (node (node (lf 12013756563) (lf 15168323762) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 119307817394327) (lf 3260675) (lf 119307817394327) (lf 119307817394327)) (node (lf 270246767524986900) (lf 117660227125306) (lf 270246767524986900) (lf 270246767524986900)) (lf 120410416455883) (lf 15504007363)) (node (node (lf 10805829787) (lf 3244351) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 16174948557) (lf 132506789404901))) (node (node (node (lf 1679517) (lf 132507192058063) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 16644087928) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 51133398278171)) (node (node (lf 99516339626131) (lf 68726725247036) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 17046839422) (lf 16040583343) (lf 16040583343)) (lf 15369609413) (lf 14967038159)) (node (node (lf 50031738707987) (lf 3244303) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 119861129461846) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 130307766132963)) (node (node (lf 1319071) (lf 3244363) (lf 1319071) (lf 1319071)) (lf 270248416591036442) (lf 14698602707) (lf 16712081641)))) (node (node (node (node (lf 1204357) (lf 1941613) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3195245) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 990910679573217428)) (node (node (lf 1695919) (lf 508966138500743216) (lf 1695919) (lf 1695919)) (node (lf 12550774955) (lf 14228185172) (lf 12550774955) (lf 12550774955)) (lf 17248526497) (lf 999919527894007962)) (node (node (lf 84023517438318590189256710) (lf 140754603065566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 125355600674856) (lf 3959857203) (lf 3959857203)) (lf 14027382981) (lf 14966988961)) (node (node (lf 6241361947) (lf 3326241) (lf 6241361947) (lf 6241361947)) (node (lf 828762948696850582) (lf 138553901154406) (lf 828762948696850582) (lf 828762948696850582)) (lf 5302214727) (lf 468430992672604198))) (node (node (node (lf 73735) (lf 15906676941) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 1106053) (lf 30239724216359) (lf 30239724216359)) (lf 12685058205) (lf 999917878962176198)) (node (node (lf 1812127763) (lf 9445818464107210014896) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 17046757502) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 14832853149)) (node (node (lf 7896026205551422750854) (lf 17249050865) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (lf 1044953874766020804) (lf 1153042465383121056)) (node (node (lf 14832607389) (lf 3244337) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 16040845519) (lf 1071983720075411622))) (node (node (node (lf 237573) (lf 69826572574799) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 11732696719070832476190) (lf 1777877)) (node (node (lf 29138736029715) (lf 140754200363224) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 14630920282) (lf 7449468967) (lf 7449468967)) (lf 55531042021443) (lf 69825364451415)) (node (node (lf 119309428007061) (lf 3178761) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447603) (lf 131953878499386) (lf 103916265447603) (lf 103916265447603)) (lf 14698520779) (lf 59930162520133)) (node (node (lf 10671579287) (lf 3178821) (lf 10671579287) (lf 10671579287)) (lf 16711622825) (lf 6107603027) (lf 136905372803303))) (node (node (node (lf 385041) (lf 17114718439) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 17046741118) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 423388948615217178)) (node (node (lf 117108525703317) (lf 140754468831452) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 102264782405656) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 17114587295)) (node (node (lf 87421711769747) (lf 3178773) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307680295) (lf 136353804124246) (lf 34638307680295) (lf 34638307680295)) (lf 3984911095072614334532) (lf 128108474179749)) (node (node (lf 1319065) (lf 3342673) (lf 1319065) (lf 1319065)) (lf 103916399648939) (lf 14698569875) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597587) (lf 68727060930637) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 3162479) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11658617006051033448476) (lf 1761367)) (node (node (lf 270353) (lf 132507192107185) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 17248428193) (lf 51133398294557)) (node (node (lf 118207768879251) (lf 140203706269886) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405347) (lf 138549740404776) (lf 3691405347) (lf 3691405347)) (lf 15638077639) (lf 14832836769)) (node (node (lf 4093878293) (lf 3309861) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (lf 7449731143) (lf 128108608643271))) (node (node (node (lf 1122439) (lf 139104396091621) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 1187973) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 999917878962077846)) (node (node (lf 3025491222364862709779) (lf 9445818463007429755056) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992677) (lf 11275477032) (lf 12684992677) (lf 12684992677)) (lf 3615931174303144902723) (lf 139103053766861)) (node (node (lf 2066179465188917542920) (lf 17249018097) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 33538661834789) (lf 119858981978166) (lf 33538661834789) (lf 33538661834789)) (lf 1044953874766020744) (lf 6778806307)) (node (node (lf 4228128799) (lf 3227961) (lf 4228128799) (lf 4228128799)) (lf 12416639129) (lf 1513271052884099088) (lf 57731273498665))) (node (node (node (lf 9887797121271134814212) (lf 13503521126143398363182) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061861) (lf 14630821978) (lf 31339370061861) (lf 31339370061861)) (lf 17114325179) (lf 14564368537)) (node (node (lf 46731190542357) (lf 1153058409375531192) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 15436226662) (lf 11879702695) (lf 11879702695)) (lf 11953940565910645915652) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3178765) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (lf 14698504387) (lf 59930430971941)) (node (node (lf 14966579351) (lf 3293509) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 5839151171) (lf 136904835915945))) (node (node (node (lf 385055) (lf 17114718383) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819341473) (lf 122610379350219)) (node (node (lf 7822122132367603810436) (lf 139104060407996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524526761) (lf 125354526933016) (lf 97318524526761) (lf 97318524526761)) (lf 12027736546106338197510) (lf 140202699612367)) (node (node (lf 120407060603027) (lf 3162391) (lf 120407060603027) (lf 120407060603027)) (node (lf 279253966913945638) (lf 126458467762266) (lf 279253966913945638) (lf 279253966913945638)) (lf 15906480331) (lf 1044961022799544484)) (node (node (lf 6644080675) (lf 3293533) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 46734814781461) (lf 15906660555)))) (node (node (node (node (lf 172037) (lf 13429788193594314358828) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3309935) (lf 125906229502117) (lf 125906229502117)) (lf 12685107357) (lf 52232641372183)) (node (node (lf 1319057) (lf 141303419347177) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 15436144742) (lf 4094042157) (lf 4094042157)) (lf 1153025970829394080) (lf 68725718556701)) (node (node (lf 100615985488019) (lf 17249067257) (lf 100615985488019) (lf 100615985488019)) (node (lf 92484965266054652776169490) (lf 116560312827956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14564335813) (lf 17248755921)) (node (node (lf 10537361557) (lf 3326247) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 14027448519) (lf 128108608413863))) (node (node (node (lf 1122313) (lf 139104396091565) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 11275378728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148527) (lf 136903762043093)) (node (node (lf 14161191059) (lf 6577340466) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 12215001142) (lf 1433647) (lf 1433647)) (lf 15235326147) (lf 14832803997)) (node (node (lf 252219172996677640) (lf 3187075) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 33538930286613) (lf 136351656640566) (lf 33538930286613) (lf 33538930286613)) (lf 1486230763086635074) (lf 15504023779)) (node (node (lf 6375596059) (lf 3277117) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 16174948559) (lf 66528037642341))) (node (node (node (lf 1286277) (lf 17114734831) (lf 1286277) (lf 1286277)) (node (lf 3837174991453258285064) (lf 15436128358) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17114325167) (lf 16711884953)) (node (node (lf 83418980732527781374738436) (lf 8389492828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 16644186232) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 14967070935)) (node (node (lf 50031738724379) (lf 3293453) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571364) (lf 131955623329876) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 486445941139456036)) (node (node (lf 1297054836638056464) (lf 3227975) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 34638576115739) (lf 14430150867) (lf 132506789388457))) (node (node (node (lf 1302673) (lf 1974385) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 11275395112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248542905) (lf 122610245066955)) (node (node (lf 30238247673875) (lf 8523726942) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686383) (lf 138548666662936) (lf 16174686383) (lf 16174686383)) (lf 14430101703) (lf 9371950412022486253726)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 279253416822489110) (lf 139652607492186) (lf 279253416822489110) (lf 279253416822489110)) (lf 14832738501) (lf 57731273482279)) (node (node (lf 6644129827) (lf 3277151) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 46734747664404) (lf 16040878251))))) (node (node (node (node (node (lf 548883) (lf 130857723052202) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3309923) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 121510330671253)) (node (node (lf 1695879) (lf 508967238281003056) (lf 1695879) (lf 1695879)) (node (lf 1342104577746755618) (lf 12482723847) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 17248526521) (lf 999920078253867162)) (node (node (lf 47832446984211) (lf 141304358887615) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855234388183685070992) (lf 116559507521576) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127008023044291) (lf 17248805081)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (lf 5436465223) (lf 61029808136231))) (node (node (node (lf 1351813) (lf 16175177933) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 57349) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 423386199232135190)) (node (node (lf 1812111379) (lf 141303419314353) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 16912449543) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 14832853205)) (node (node (lf 7895918115861830975622) (lf 141304224751857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (lf 15638143185) (lf 1153043565163249824)) (node (node (lf 14832378013) (lf 3309867) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 16040714443) (lf 8781695141208057757862))) (node (node (node (lf 237585) (lf 69826572574823) (lf 237585) (lf 237585)) (node (lf 819750800968704134) (lf 12482723845) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672815) (lf 16711885015)) (node (node (lf 14161240211) (lf 2039929) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 14362001425) (lf 4228243499) (lf 4228243499)) (lf 8338874188302428700867) (lf 9298154428528259072156)) (node (node (lf 101715094462601) (lf 3293443) (lf 101715094462601) (lf 101715094462601)) (node (lf 252230719546621972) (lf 119859250413626) (lf 252230719546621972) (lf 252230719546621972)) (lf 13893214411) (lf 1859779)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 1974481) (lf 136904835916005))) (node (node (node (lf 1679533) (lf 132507192058031) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 16912449541) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866543) (lf 52232909905947)) (node (node (lf 117108525670547) (lf 68726725247036) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 92369177608216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369674949) (lf 17114587351)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 128108474425541)) (node (node (lf 10805813401) (lf 3342667) (lf 10805813401) (lf 10805813401)) (lf 279255615845777434) (lf 14430134467) (lf 136905372803241)))) (node (node (node (node (lf 1597573) (lf 68727060930661) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3244397) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 972894631594852500)) (node (node (lf 927837191354318982) (lf 132507192107241) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550791339) (lf 14362001415) (lf 12550791339) (lf 12550791339)) (lf 12416589985) (lf 1810525)) (node (node (lf 84023517546408279781031942) (lf 140754603065534) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 126455112319016) (lf 3557187619) (lf 3557187619)) (lf 15637995717) (lf 17248805025)) (node (node (lf 2214830101) (lf 3178789) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989323) (lf 495453140528185382))) (node (node (node (lf 188423) (lf 15906676909) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 139269) (lf 56628003282983) (lf 56628003282983)) (lf 16980091061) (lf 8191327264458147414166)) (node (node (lf 3422740499) (lf 8892402629997261095088) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 10200743953) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 121510733455565)) (node (node (lf 1253401) (lf 17249050865) (lf 1253401) (lf 1253401)) (node (lf 33538930286643) (lf 102266795671606) (lf 33538930286643) (lf 33538930286643)) (lf 972891882010476680) (lf 1859683)) (node (node (lf 8117414157133615939732) (lf 3309873) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 8781650092566125297862) (lf 1908841))) (node (node (node (lf 368669) (lf 69826572574767) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 14362001413) (lf 26940786663461) (lf 26940786663461)) (lf 12819325111) (lf 16711885013)) (node (node (lf 46730922074131) (lf 140754200363192) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 6789122479188201341064) (lf 3211529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740181) (lf 136351925076026) (lf 101716973740181) (lf 101716973740181)) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 12819095707) (lf 3195205) (lf 12819095707) (lf 12819095707)) (lf 16711622809) (lf 5704933443) (lf 16175145191))) (node (node (node (lf 647185) (lf 16040911055) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 139271) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 414381199000682522)) (node (node (lf 117110136316053) (lf 140754468831420) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 116558433779736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 102815008792731) (lf 3195157) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680279) (lf 138552827412566) (lf 34638307680279) (lf 34638307680279)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 2617548835) (lf 3178845) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 1744981) (lf 16040960227)))) (node (node (node (node (lf 106662426886276) (lf 68727060930605) (lf 106662426886276) (lf 106662426886276)) (node (lf 99517413531813) (lf 3211631) (lf 99517413531813) (lf 99517413531813)) (lf 11658900734477227884572) (lf 52232641470535)) (node (node (lf 401425) (lf 141303419363561) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 15301640199) (lf 4094009387) (lf 4094009387)) (lf 855787295642878112) (lf 68725718605901)) (node (node (lf 100615985504407) (lf 141304359002353) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405331) (lf 139649252048936) (lf 3691405331) (lf 3691405331)) (lf 14027382921) (lf 17248788689)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813337) (lf 138555109113976) (lf 31339772813337) (lf 31339772813337)) (lf 7449862223) (lf 128108608643239))) (node (node (node (lf 1237127) (lf 132507057823949) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 10200743941) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 999917328870719638)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 12080021521) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 252219172996694036) (lf 2105593) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 33538661834773) (lf 125356540198966) (lf 33538661834773) (lf 33538661834773)) (lf 1044953874766004360) (lf 6913024067)) (node (node (lf 6375612447) (lf 3277113) (lf 6375612447) (lf 6375612447)) (lf 16711622839) (lf 14027448525) (lf 66528037642343))) (node (node (node (lf 1286289) (lf 13503584177088541343790) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 15301640197) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12819292335) (lf 136903762026649)) (node (node (lf 46732801155093) (lf 1153058409375531192) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 16107044881) (lf 12819243183) (lf 12819243183)) (lf 13758931139) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3195149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 119860995244116) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 57731139018789)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 5839151123) (lf 15638257833))) (node (node (node (lf 647199) (lf 140203773452495) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 10200743943) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248542909) (lf 122610379350171)) (node (node (lf 7822230218758660702340) (lf 1153060608667254972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 126454038577176) (lf 11879702701) (lf 11879702701)) (lf 13893165251) (lf 140202699612319)) (node (node (lf 120409073885339) (lf 3211543) (lf 120409073885339) (lf 120409073885339)) (node (lf 279253966913945622) (lf 131956025983066) (lf 279253966913945622) (lf 279253966913945622)) (lf 14027432133) (lf 1062975421309026468)) (node (node (lf 2886000675) (lf 3342685) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 51132995510293) (lf 15906660523)))) (node (node (node (node (lf 303109) (lf 13429734148748914294828) (lf 303109) (lf 303109)) (node (lf 810742502202318980) (lf 3342703) (lf 810742502202318980) (lf 810742502202318980)) (lf 16980091067) (lf 51682885648454)) (node (node (lf 1450129) (lf 132507057856721) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 16107044871) (lf 7315267629) (lf 7315267629)) (lf 1153025970560958624) (lf 12839352759550854397980)) (node (node (lf 118208171532435) (lf 17249067257) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (lf 15638077637) (lf 14564335777)) (node (node (lf 12684861595) (lf 3162411) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 14966989007) (lf 131407143526599))) (node (node (node (lf 9739988966106397196292) (lf 139104127590605) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 12080021509) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148511) (lf 119311441764505)) (node (node (lf 10403111059) (lf 1859795) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 16980353229)) (node (node (lf 88520954929301) (lf 3195139) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (lf 1486237360290627659) (lf 1876195)) (node (node (lf 4228112407) (lf 3309885) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 16174948559) (lf 62129454227497))) (node (node (node (lf 1417349) (lf 16175194319) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325256) (lf 16107044869) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 17114325151) (lf 16711884953)) (node (node (lf 86321931657363) (lf 8389492796) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 16912449553) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 14967070927)) (node (node (lf 32437673615379) (lf 3326221) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163571348) (lf 136353669906516) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497035) (lf 468429893160960036)) (node (node (lf 10805829789) (lf 3342663) (lf 10805829789) (lf 10805829789)) (lf 279256166205636650) (lf 14698586323) (lf 16712016101))) (node (node (node (lf 1433745) (lf 62129856946281) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 12080021511) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819243169) (lf 122610245066907)) (node (node (lf 47830433718291) (lf 8523726910) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 139648178307096) (lf 11879686313) (lf 11879686313)) (lf 15503843527) (lf 14967087321)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091763) (lf 126459138850916) (lf 105015777091763) (lf 105015777091763)) (lf 15906480325) (lf 61029942616103)) (node (node (lf 3615787041520735256611) (lf 3318163) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844155546) (lf 414377900465750036) (lf 16040681643))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6461b8a4b0c7234fa6a9c01f003610ec1b98441148e106424e849b05d20efc6714d51944627e2688cd11149d353e6288a5a9a2334444928a6a9a9b0be424b4d39864210641ae4d11803600741d88a63073e04f408080fb009a28bc51381dd1272261452f893d12c2344447f88fd088e01ec3208d389a2328bc5138d109a470efc182849692d728044a5c07b129625aa684cc991857342452543b181f630ac0828a430762348a67bc40b07c10ec61d88cdb19ed0ec61c988d30f5e0ec451f83a114761f543f083c794b6319c52b43b18726234c51483b1185e0b841e387d30491348e07d8c2b020a290c6918a3f076e352e66f8d4998ae291a691cc2b020a290c07d8937076e348a683c8c1100932ce2f28d069857293c07d8c2b0c8e0e4c46987d30fd628ec1cd83a1148632cc51f4c2b949e191c6154cdd868e22ec2fe4c2b926e293c07d88cd18a633746158a429a13008400e8d089a8f109447a4d4582fe100a6a1c83700d1350621788f09a7f177465786309a7b211c47e4d3b90a223f269cc6c90da218c42f28a529a6f139c3b84d35946200643d787b70f6631ac52f8a57085610b423985bd00d234ce41b88b49a6307ac697c83b1a0934ae6958a6b1a5b116c64d4d2b98ea090c52d88ff108e24e452f4d29908e349e39887889a4b1cc43c64d23985e0ec422b88cf0fd6348c3e98a5a9a4728a43bd82489a43336c5254d1f8e62211c3d8878a99bf113c66f4d1d84861e9268dc32508ca0ff268cc85311fd345e37c88771219345628087a298d71ebc3d98c6a9a270b840474d11909a213c03d4d0f8f9a2332686c58b11f9337600f801b0f5e1fac66e4d0b87862342684c5fd186e17245298d078dba18c2615c6471855341641e80689a071f944664d0189c61822615c8cd044e30ac680497d944625f2680ca5b0fd608c451d4cff9202165c47f4cfd8df2023a67dc07b02d2258c4bfca2512fd33e648789110df62f7a678c32519e133de3298a4a99eb203c3d88c2499e71d042f084e10a86131a678c41f07f933be42e890e99db10ec4804ceb8c3e165447e4ce9909a23f2673c305093d339636f85530d11338e12b8a3a99c310941fe4cdf864a0e2a66ec25d1475336e010801d19a1336632c88d099af1bac66ac8731219334e274806899a3172c2fe43b1863e0ec41c54ccf8dde33362a9868c999713743044cc9908201a2663c4f90c6533163ea8cc3879a233a660c3cd18fd32fe36488fc997b218c4874cbb8d8623b265ccbdf122932de3218cb5926e2332659ca29185e326c1708248986f008400e8c3699631f1c4694caf8d922402656c3c3119d32ae2ee86329953191c4664ca7803e0074652c30b068d328e3f58c70994311545e143c78fd60f1a64fc7eb11993276364863099370c7c1d5838a9933177431c86e70c61325e6498a3a992b315451f4c938f76324600f801b04b9323e379863698f728bc513890111fe165c63d4c8d94ae086c1ae4c8b860a1282644c8450f4931f62ef8c7c990f21744864c858aaa1a32641c4fb178132064958c7f8fd6233a63ec6a70d0d31ee429807a98f310c40344c77920229aa63ac31f075a0e32639c92b11a131c632388d2878f0f1c4694c6f877e086c13b4c6d908e23fa635cc6b14ad319e3988c6698d728a400c821b06ba2304191877509b6005a634c80f14ad319e010801f0ebd3196378863698c728a400c8c61864e005a4ccca211331317e1db88ce98bb216c3d24c5b80f616140474c59861222f262bc30d18ab007c00e834698a70edc4684c518a0230d2627c7db189b139c29b4c4b8f8e2332624c82b11dd311e22d8a6a988b13c430f85970f11310e1e18935119d310628087a8987f007c00d8260987b25944eeca2113b930ee2e986cb09e2187a61cc3ab186130de2e685fc986b177431d86329867249432086e70e5530c621784a0985f0c7c1d8838c985b24cc4664c2b8a021f4c32387a9117e18ca4d2ca1b134930a6186840b0685309e1858395068d3096398875c9847205440b8054984303a43064c158ae6305260fc5dd0c7a18c260ec7750ee615fc41c8068983716ac172808e983315d41568068982f15d43454c158aea23b2609c8c307de1a1a608c869122e2432607c109020e2eea606c0cb0bf5302e1a18c0984021dda603c0c11189301623486fb1229300e065834698030ff40eb868697ff05fc3434bfd88a60ff25fdc4cd0eb52fe6082837697ef08c41ba4bf5820a18825f9c91b11dd2fc637b86f5011d2fbe3a188c497db24fc0054beb81a217ea5e6c00b041e2f325f4c5ed0bd6005a5f3c6b500d12f962148bc697c70ca400b4be1900a202c15c857500d12f7e43a8873011d2f764b18bdb80aa2f664a0895697af24f40688bd59276002a5e9c7470aaa20225e8c747002d2f3e0058bcd80aa24ec511895497971ef43ae4bc992c2288c4f44bc7906620c40344bc58aa61bd43424bc3864210641fe4bc191822eaa5dfc44111fd2ef6280862c977708d411b8bb9801601ec49f8a2512c52ede4b1807a976b12f425c8802976708fc047809b013a2ac45d8c3b902ad2ebe2f385e9002d2eb608d86329757090c3d44ba98bc2178c00b4ba781de183a5d2cb250f6e2c9a5d1cb5b0f6e2d725d0cb9f17062e2c3d88b90973f2e7c5bf87b717012e7e3d987bd17112e760c0800d00d1) (ReplayFast.packedGroup 6 0x127a6c3c0d70689333e2f28cce9b0b01ec42a896913fe28726c1ca2313c1360625c857109d535fe2ef8686997724bc6bf8c79107632ea6bfc8f111de1b146974d338b8a34ca6bec0c1024935ee1d9824304f931e62198c789af315ec2bb877099930ecc1c4483f99921afc41f88ec999333246ba4d7783d61b043934d7591da23bc3608c789ae72434488845f183534262848d089ae3141c3d187a910ce091a6b7c57d09d535a643388b297cf02740508ac90c861caa420cd69107e21045f34d6d8e7a1dd26b5cd69107a20ec5f3cbe700d210cc4784d6991da23bc2188be69ab3179434686850c6e02fc35b81809a9718c4289863697cf1adc5f34c2b90d216f44594ba988b62442288c3cb1ab10ec607d83b1185628ec28883a3147e0e745218d2d14d628c45148c9b08ae1164047843b1752013451b89010d9207b42dd8cdd8cb61caa655c42f06bd329e27f87a28a23144451f804d146e329c52183b51a9514460268a370a22293c66d8a4b0caa0f0407d80ef18c707b40a94c47917e183a288cc2b14760ec462383b1009a28dc3248511149630ac51d80fb18c60e745218c9b08ae3372631c04d146e0f046314511985628ec1d88511188f28fc1d18c468a23013451b83c10a2131de31f8caa988f30ac51d8c4718ee292a6b2c6e50e45355e42d87a298c703ec010801d0c92355c52d8c510a02318c5254d57985628ec1d887bb185628ec07d801f0036355c521831f071a089c12e4d57985628ec00f801b04620972695c0ef0ca2054a682c1a70b023412615c04d146e355c5278d2b1855358e18284989abf136c3ba4c2b809a28dc02180fb185628fc6ac804d1abe28da6abcc2b147e013451b8043076203ec5188a29003219246b1815702aa068c6b280f90bd218cc31884fd0396023c6ab8d678732329a6b2c0fb009a28dc02186491ac605545148019186a038c5d94d63809a28dc6158a3f1abf0e4c1dc8d5b994e290a615c04d146e30ac5278d2b1856293c0268a37078a010c07d815501de3482631c6330b9217f2615c04d146e03ec02183c50c9235625d4cba91496336c5278a31145230ac1d88c6314760e7452180fb074628fc64d845708b2023c0268a370032192427e8d5a98c72ea45258cdb149e013451b804318560ec46318a3f0732290c1c980fb0c92055c6af84830c663586461838a98c7318c5278ba91a41318e0268a370c9230ac1c9804d146e03ec5148019008605540708c631ab72ebc3194c63945200645d9c4f9002d2ea661583930762013451b80fb1ab6013451b865518560ec45d48a3f0732290c1c9804d146e03ec514804302ae0784241838b071e23044618c631766136427b852f0b36131a5d4c393009a28dc07d8a31145200640778ba902a6183c30681a70afa01a410b848d06c9357e61583b10732290c1c9804d146e03ec02184f902ae318c241838a9abb1b9427e86349ab728ec1ce83a3148628fc18f8c9b01de11dc1af4d5983da055a6abca4308ae2ecc1c74d0990ca1e8a615cd09185628fc6a5cca7148603ec6a54d09985628fc6538a43009a0ed451b4c778762013451b80fb0c7e177468486310d9203ec00f801d00360d1c62b825d06120c2c523822714860e4421d846518ed355640687709a6b089c3d64ce38a1e183a615cc2b009a28dc6718d2b99b619545254ce3809a28dc3248a4e99bb28c45148021003a17f461b85c914a618cc31886f30b52023a615ccdd009a28dc07d8c2b19b6292c077815314520064246835f11860c8c30784d9002d30ae07d8a4f185614460268a3701f603bc2ee81550c1e14443194cdd809a0f0451b4c938e861e8a63ac65f11a527e632f88d08763298c1d8804d146e197c4fc4c478042007c00e8cdc93f3234c3d787df0fa60f1a1d8c04d079e28da026c0fb0762298c4fc8105148601341d383a5147628fc1c98c9b188e28c45148c75193608fc121843b08b2023c52d8d2b1a69324603d844b18f7259c50d89c698d7086c3ee8772809b27e40828a430762298c08180fb009a29ac22d8c9b147e007c00e801b068e0d2c09e8309080a076c1c583910766089c51d825704ba0ba43e18c6b093926ee51289ba809b007c00e801b0032336c09e8a4b009a28fc1a38c570612291c66f844f07660e4451d82271922324c3d787c114b6295c39e84e70eea1dc415b821e809b0134517801f0036289c18f8c9b075610ec1c6890111fe089c36a81dd130a24f44b08c7b00f6296c161824319c5354e41288ec9a1b1cfc4624c6b9246297a4fcc0fb0762298c52789f918d6290c1d28021003e007462b8347148e0c2445d8cdf089e17f41d98391149628ec1138d09192131ae1d88a63074a329a4fcc3b114c627e452180fb147e326c22d8a6b146228a422c8457011e0c7c1d5838d087634341d38a3b0486296c6358d359a6a23fc633884714ae297c6a7c21b0fba34fe39f8c8d90461dca635c47718d6319c6464d0d93f2290c07d8a3f1936116c535843b009a28bc00e801b0002289c480813d0382043c0ee897514462612684c7bb1a9d325e2c48d0c98f70c7c63d843b07220e2c11383ad192d27e607d89f914d634245274d11877e339a684c6411a1127e651f8d1113f1322e1df8c8a93f3006c00e83b114c60e7c52780fb020204f40ed804d145e354c47f89010b2e07744c2893d13f2)) (q (ReplayFast.packedGroup 6 0x23e472a8ad51cae2374470880d080a24e456c887b108e23fc21d873f1006125c2ab8015097212fc307862f028603ca72bc8e70bba18b431885dd1cfe130c25b860f1cae3a0618f88c49cff28d453a84e70c1e03a400b4e7d926e1caa73dc3211a1939e61928d0c9beb239c05089e1013a1cac6fa8e77924a2b9271cc93715b937d656489e11cda2b3457088e70142027439586cd0d1e38e42438ac91cda2b84566868f1c6a37d273ac92f15b139ce26485f89c27028404d87af0f6e382c29a4df58d9a174c6fa866b12020c240ad843b07ba384a738c0a1013a1caa626c0a101363132737cbe3052139b64f088e701420274735c9310e5539a63ed8d369ccf177431649e193c239963208ac89cbb1cf410d87cb0ee9390e41a88ef1b16377e2178ab893c3278432c8adc93c32b3438988e700ae016c34789e10d9a2b943268ac50d8e377c72e4de38fb622d26efcacd0d9a2b9436786cb0ba636f47328c311bbe378c21d8913108a390c30e83730f1d390e53880911462188c277865b1562033c5dd8e429bc729c40488a311bc6188c1bd837709de0c5c5dd4de3820a36326efcddf0f6e2b624b2c96500f530e661c8d8d8cb62ac261cc39f074a2af461c8ab898630e4c6c68c3115712786389868f13c21aec32d8de31589278656685d30c3e0244518868f15c2237447086690cd6157c0c582a50b1a12b44aac05512aa288c4f0853c9ccb2b54731c86d1219371e4228dc69bbf028404f87af1bbd3986256853c9cbf35f44624e5d9cb62af26c9c3a71b262ad272dc91b1751396649289109caf01f453a80ef01d2049272ac5dd17793946461855517a60fe43464e47901e1d6a720c0fb0c4938ae2e98bf491cf391c4738add1c562b843478e4108aa2b0472988e1157210141e18e589c83391c4738add123e027c04e849d080a38ac5708dcf8d1e2382473ce2b15c2391c3478e5711ce394455e48e79c822b244738ad91c562b846e78ab11c8e1b24347809f013a2fd41cf81051176174c72288e111ba0ddc5668ad1080a203421d86751ca9394604f809d08b60eac7284d7b9af62ad272cc09f013a125c48484a09b9f395c6e7809d013603bc1e0865502b1395e55c8e470d1e38ac5708e531582115404f809d0e0638fa72ac49d0e7e24144014e5388162382728cddd092d392e07d86209af735ec56a48e79c8e248c7158e471c822b243478ae10142027c04e8e4d157a392c473849f0942242c20288b111c720344714e4f8fd22ad2473c09f013a0e4c1e08ab1020a239c202849d1b7310ec22a8db91581392e57080a1013e2ae4725890b08aa22c4560880d08162392725cae1013e027424e840511cf028404f8e4b11cd393622d8cee9c97203442e88b09c931f3c3ed8ad50e622b42723ce411b9e020403e86a70df9390638186e71c562b8457286c90d1e39026d7c7311b5d391640788dc9c870de445c878a9c83027c04e8901087638fe6ee849c9c7b21ec4014e3b86420ff271cc09f013a2404470843b080a125a71bc0ef02b138d640688dc9c670c7c55c4e31889e2b02717cbef15a938b61db88d29c571aec6e74e29813e027448d8d889c4f0c2c1a14e25864a0fea711c80d11dd388621d890e9b8313b46e04e1d8196387270fc845121d3876264860e9bdb08346124dcf9b9e1b9c6f64e1b841a1d7a70cc7fd0805385e41280a1013e24bc45a4e158142027c45988e9115d384e1fe8ac09c23211447e4e0f8e862b52706c80d0eb5382e2808ad49c1313cc61ecc3d00f5381e5f188c49c0b035c1a34e038e623806118878a9bff0f3455a4dfb8fca2b626fbc30b117937be3e988cc9bdb2b946e786dd159a2b142e686ff1bde2ae46fd8abd0616373c36e8acd0e0637b456286c90d1e027c04e8df711d633b424e4dfd8142027c41288b49bf71a3c6fd8d8b156137ee04e809b1bf3046c1da81569bef17343648df58cd222f447e85390e5e21144014df3908e2b543a188029bdf1c0c6f68def15c937c641288ee9bdf1b2404f809d120210ec217849c9863027c04e8393186130e604f809d187137b66e7805b00ae1b743634deb94ea28d43a280169b9f1bfc6e74de9863e379e39e88c49bcb055c5584ddf916622d4431883515aa1ecc5684dcf8e062b145648dcf0d921a3c6ef8de39562172c04f809d17ea36f455e80d715720eac2508405085e23845704de19a5a2ae26efc09d0136372c0a84ddd880a23826edc20d06953766276852e9baf0f0c55c4dd581f637326e9c5cb0d9218826e7cac50d92373a6e8c86d121d373e07d8ac91b9b172c3104dcb819636f26e4c47111a1371e41288b09b8b1a3c3944dc38b9617e26e0c8450f1136fe2f681809b7b172c2fd4d93813e026c1c9839f1b2536ee35588f09b730c4c1bb4db7883e2b026dac3ab094136ce2ea893c9b6324b44764daf84621e326d6c5cf0ba22f3a6d5c323002d36a65388a310122033c06a8bce97db10141ae493f944a24fa4a0c941099a2fb25eecbdd00f5369e08286229b4b04141bc4da386160dda6c6c09f013a0e646c64da181a60d12668c0d719a1367e13c8845044e1e2a6cec7d70f45366e36486869b33255402a4d978d921ca23abc7570bf9365622a849c9b2709f41218abc9b23172c6c54bd588760fea49ec93d17a9363e21d8405093936366c48abc9b17035c2fd4d8988b6) (ReplayFast.packedGroup 6 0x55a5f4cedd0f112f461d98bd116be2fa43d78ee91dd7196446a4ee997a23b9e49b8b5e97d30ecc5e88b5f126e3b8c5f48b5d1dcb1f9c4674ee38fc2233a5f4c3250766337c1c4822704862d6c5e88b5f158a2a3411f8be916c63b045ac4ee1901e237a5f4c91f17d13a2e3f588d29973106420e80f897a32f4465c8b549a3715442634cb9951a0ecc1928cdf024229345d78e8a97d3243c48885ad03aa023a5e8cbe916c60ecc1928389047e337c07d8a8d158a293465c81cd03aa047468d8cf11222005c202841d08362d8449188df00d22d74406880f09ae2f445ac87e30ee132e65468ac5011e32e436486f50c423b7e2e98b569dbb22dc3114be9864a0ecc1c48be9108a090c5ad8edb908e2d7476cc3050fd23b5e49c85c711653b3e5628a4d093e125c4978405083a106c5b088df00d220342e188ae97d30ecc192838904862d6c5f487af17461ecc1828b5911fa2b145268ecf03d624e42e38ed59a8622d2769c4db0a652fa61928389044e2a3452688fd0d9a2d5c3c5872f17d13b460b983fc9d9f2b1452686c90d9a2d5c49c849b083a106c03485c50d521ca2766c4e50ee13b2e20183fb033e2f82764c39307322c7420c84969d8f20344024d439072350a762ca2313b13b0e3ae87630e661342760c731108e1e2a75fc24307113af6189844107c13aee2ef86b111e235fc75cc6850572067c60a80689d6f112475ac6d712013ace36286c300d13ac635f86c100d13abe2c3861e9d5b1ecc3c64eab86c20d740d480f49d53116408b838a9d4f00a43ba4d138072344a752c86b08ce243a751c0250052183a750c6471a053a7e186830b165d3a7623686fb12213a6e51189609d33009401486109d2f21b422a89149cef2b547498ae115a21a3c46e880f15b21f3c73b4a1594462852749c6ab00ad39f603d810b12ce286c4bd4e75861a0d0a618c91b186139be23283909bb3028404d8dd89cab1ec43ad4e4f91ce028404e86591cf9390e1fc88c497d32fa44624e17841a309a6fec91f12212f9e48f88d08293052456e88e7126e2f9a4f0c7310f6a386a0a4cac9029227826e3c63b1ca93566320872a93c33a5c5728ae113c22b643478d590142027c04e88dd11c2203420288b1108a36e674988fe9ab3278472b479f81d20d7a0a4cac91ab2278456c8e9715ca015c55e85e511ce1e7c3168637029224bc5728dc711fd1e7e02b89e115b217943cf8db9108a37f470b4e158e7e1dc26fecad509da1ebc72487889b732b5427680571c2a1ebc6dc88e9106a371c6938ad09b731ebc56a84ed00fe016451a8a751b721cbc3c682311c9d36e64628803100a1554737479f80ae179403f8059146a29d4283879f118a2f8c412885b052220126acc057159217944738d590c6e36e4318479f8f2a1e7c70a4db993c22b646dc85191bf936e64f08e749ab32b244f08ad90242046c5588d5909da36e44978ad500ae1ac4562868f1b8e37f43d78789116e1cc47218ad09ab32b2402b85e511ce048403e8a3514ea2f446ac4e9793c22b6442e88e713c22b6474ac92312193a4e21d849c9d2320042014e8f908e383a735c91b1221052621d8abd013e02742208ac1083e125c0a48e8e9cbf086c13a40c5818a0602709c0d70c01318651a8a7518c1356646285e50c6e04841928d590aaa005a4f0c64113c136ae2f288c493c3015c2f288e7146a29d434789e11b5618c40908e1315720c7c7454e138bca18c40908ae1146a29d47298ac117a2382e19288c49bd721144024db9946a29d428380169b572784570805711ce1a3c6dc8deb15aa17943168507157a1d0c70583991b562ae2705c74301f62af451a8a7511c210146d58ab91ca60c2c560837708763a3c08a80169b5728d453a8dab118937ae6dc89e115c2384c02b85e511ce1a3c3168deb15ca382c4228e33924a2432717c9250e55382e2768abd0bca01f453a87890f1e1cbc398822704622b4455a8e5f013e026c1e587e304f937ae2768abd013e027442388e10f1e23fc5df8405046210ec5608ab51d1e0f2c24b4db980ae1794473863093c3015c2f288e70c622784572868f11ce015c2f286b1158a384c6dc811b024218b455884ed1bd6382c4238789116e17ec46280d71c6537ae3978deb1beb39b456a4db9957a278457288e700ae179404f809d00fe01f451a8a750c5a36e41c9839f07322ac455c842f022a125c23783211be936e655e80fb00ae17946dc8377061231b47174db9957a03ec02b85e5013e027421d84411582107c24b8e8f022a36e473583789d1f01f453a8e8d824a35f4703c0bf07f936e651a8a75022a0f2c55a823115aa141c6f58e0693c3239c02b85e51c2618b431880fb13c2046c6dc8abc9cd728d453a83091beb231426180169b73246c4888c311b71278607d84ed1562396c55e839f12362434488884510da10ec56a837711721e2202bc8e70142027402b805b13c237d473586c69beb1aec6fa4e8b97a22312744c20d068d3a1e27685349d0b028404d8a75010214d429b84d90a15371e050809f1b8d37ce4228df29d07155c4014df59bea2b444f088e701420274395893915b22b8473fc68f1c8939de050809f101a216c4574e6d908e1e2272bc93915b137d64f088e7014202743958e7713c239b402b805b0d8e2b846fa85dd11ce028404e872b013e01fc51a80810d1e))) (q (q (ReplayFast.packedGroup 6 0x2ecc3f58b5f0fd22d743eb8b5b092e076c67e89251dd22d8a67ec03d00862bbc082839f027531d603484e5105a1dc2139cbd1166209cc77b8b1d0fc603ec5d98615151a33f42458e070252010c63a4cfd97a22cc41398ef7163a0c2c3f180fb176618545468cfd16be0e641bc822704fa3bfc0218497038e04aa67eca8d0c2a234c32f81290652030c686427399fa122c5468bb30c2a2f44703812d039a2f0c58e812900862d6413980fb166231d663a8b5f0cb63c4a778c8c117c613ec3d14cfd96b23c0c5468bd1176618547788b61149a203c67e80430cb607b40ac8497197302dc65c4ef1883e125c70381c7025933f609581c719f93a3615483fa8a5721b448a4273976618543eb87e916b62d74295848b04e63ba47468b629dd3211c4988ef1101e2d82746cbd1151a246c7038b61025a203c0ea8ef1108a2452295c52b124a2d8a295c7e916ba1f5c5ad8bd117661854546884712622d84746880f025607540e38e451de21a3c294852b0e493a363f48b5d0fae2d6c5e88b311586292c021865b1de52ece5e88b31151a29345aa8bb316b614043eb8baf1d1a1cf477b8c710f521e8c58e8b5f044e0904422830b073230147878b6306f203ec65f8636980b2a34562837901f618dc6028cbf16c53a365268a8d16aa2ecc5ad85010fae2ebc7468f0f16c63ba479586369dd32d547468ac5151a2ecc5ad87d717a22d642808a4d1e460c1417c8b5d1dd23c1c5b08f291e093c8e28087d7175e126424f84190836071c32082250c5a09dc3728241011d3a365268a8d16aa2ecc5ad85010fae2ebc5628e8d05f23c8c31b8c0516c63cae65f8f29908a324a602c90518093c8e746848b05f22d545d98b5b0fae14045e88b31151a03ec7918b5f1dd22bbc1cf8e07024a07341fe88c106121ea4793c22706f13ba65468ac5149a192402181190a6a14cc04785770b3e13ac2f3862c9d1b2d645aa8bb316b6140474689311dd23c0a792c845197d3ba65b0880f0c82237c31a84051da71c3c24b4e8d949a2b145468b5517662d6c7748bd10fae3c947698b5d1d1a216c7674f25883e3c92769ca8d16c2203c7694f259d1a125a791c7d718e13ba63eb85010c92010c13e853504822ebc319862d0232167c0474ed39d1a33f678a849697672d545e88b31049a2b0c5258a8b158a29347698cfd0e921f8c77b8c71163a2d7c185839917663c3c5b18f1f0932126c174830505fe2d744238887111620342d88ee915de3c5c4778b609e2f0e644238f21061623fc22484471e2d3c8611a87390f153ba63f186490086079c77485369e3f2b145268405083e107420d834316c201a410084e511be331e406877897672f445988cc705d20c145ae8bb316c6211c443888b0aca2f7e5b18ac3151623f447f8c970b66070c2238bc89767125417c8a8d158a29345d78c05120a2f7c31b81d902f22eca663c9251e0624c45b18847158a29345b0864111fa1b246638405083a123420d88e100d21a3c78ec5c10e49331e24b81e503d629345468641198e0ff478dccb30c6217a40c14c7b9092212c03d8c7b089933f65aa8ac5149a2d6467e8f0f16c6388c5ae83050fd21264202841f083a106c5b080690b86237c40688b49c47211c7828b61083e12641748e23110d3bee3f5864711a933f65aa8efb124a2d8c67e8f0297932f2403d4cfd96b21cc44238ec1044e3c6c1748cfd110d3c6e5ac827704021d7467ec80f12622d82602cc0519fa245277dcb590e621fa45ae892516c6211c7608d2909da2d8c5e88efb16613c662d6808e9df723fc1b68efa9e2b101446f4cc79186331c5f14f0d86420fea779c8470e620934778881110263b046948227046e13b413a82010ebe132425284d10a5e27442d88a21111626b41774ed397a22cc45aa824d151a2b0c5258a8b158a293407d8ef30e921f8c77b8b1d06163c445b18c7116be3c341cc837706f211242238227046a3b4c5778f0716c23c541748f17060a2d7278bc847110e222c40b8c9700f6258c512899192ae2644611821301a60d1a78ac49904ee101410083429da71f8c08c86490086045413e82f9011e005c27e8ed29e1b1f8c7888b6317a22cc477b8b1d061603ec78a8aef072e0de41138eff1e1a2d74182827d092e00f40ed813a9e1b2a3452688471d1a3c3278acef7163a1f8c324804311a62d7c789c39906160de4113827d04f612541008c0302b13c464928f0f8dce2442786ce07092e049417481cd110e0ff4406873f1e172f8c784c4db0ee13bfe202848b1e013bde10d8d389de72f445468b591de62d8c77f8ef71e0e2d847848b5d060a1fa424c840511be20342e388b49e13211c7824f07883e126c70381c702493c16407888711be0ba420284989def3bfc5ac8ef316c62d54526811900863c145b08ef716ba0c143f4849904fe106420d82249e0b010c3248a8d158a293420f849909360be417f81e7011e01a427e85b70a5e135c6b7857f11e53bde4078ef69dff2d647798b551dfe3c0e49c8b5c9e030d0c10082769d1b071c2468e8c9dff2d8c5e88b310e62211c7608d2911fe0db477ec4ed1df5381e1948e069df722f447e86411df31724364862c9def211c7784ef589f218b2779cb55151a2b144928cf89de31cc43ae88870f1608041748eef844e09d2776c5c703d63b52774c4e500d13b7602181ed0cb6) (ReplayFast.packedGroup 6 0x2b145268845108e2d6c3a187a30f4a14242838241011e005c37481e502f2047c0ec4c9399260ff24aec05513fe2572743c6cd0ba6187a703c1ab0e49324e0bc801698b720343bb4bf1915a15ec4594baf8616041470349918fc2234a3d5c845121e2d8c4238cc516b509ce13983cb15de0efc58e8bd116620c2c3d5824d072626445b18baf020a0ddc1bc82271516292c5618447089225845f888fc92c31b5403d896712c2286c511898b129a010409c813b01a607725f8cbdf16b61f5c3a18ef2975f09cc1c983bf163a2f44598824d07962bbc3d5899116c629345468b5517e22d6c2808baf18b6190465f862c97e32d5462d824d17a22cc4139839307960efc58e87ab17e22d7418287e915de26445b1830b0c82171c64988b499f307ac24e4c93901a324c67c8e1f880a107c46f8b6099f32b14526849d19f207ac3c48d4319fb1cc45ac4bf196aa316c1268bd1166209cc1c983cd16be0f2c57783bf163a1eac4c88b6306162a345618a4b151629347908e1f0c82324c67c8cfd0f122d6439b87e311fe0dcc5d78f0b17e22d840ed8f1705d2127270fc405083e2d8446f880f16b21f8c78f4cf989da1e1467c4cfd8e6234a42768cf9917a3be447e4c93997e3c1262dc24d17a22cc4139839307962bbc1df8b1d0f5626445b1884517be2d6c602c5010fae324a5efc8451db526461858e1f132204141bc8bdf06ed2fc609d8137008203344a7893f927e002a4eac9ff13a92f7e0828a8d1586292c5458ac5121e24443648bf50c4a17542eb85d316ae2fc443c8b5b1e4213c40058bbb127606d4511813b129a01024c8ca8d158a33e45aa47ab97a22cc413983bf163a0c2c1e58aef072609345618a8b18b62d643f18991020a0de41bb82cb124a2d8c22487ab11fa1b5449c893100f62d745b089611d0e288c40b881513522f7c177888a8f57089c42287aa932309cc1e683cb15de2f4459883bf163a1244243839318b62d643f18b5519fa0c2c1268c0516b62494781893113213c2e39f882b1e1634324c8cb6316be3c841858ac314962a2c5b08f1711fe0b04743881713220bbc51289aa9d0f2d844428e8711b93c161bc8efd8f1e3bbe07d84ed0c6930163f18a8d149a140439e8baf0f52089c1208c049323205c4c84cfd924a2d8c67e8b5d108a2a345628a4d0e7e208c402828d115e0a3c2e185bd00d2023c0b78f0b07f9316e139839317a22cc41df8b1d06160f2c5778c5b1dfa04141bc83771e0a249449c89311dde2d725ecc2ef00aa2f644d54f05844e0414422892516c61eae47d862509da1e1c3d54efd9dfa3c0a683cd0707f5274651089d09dfb2d5462d8bd1166224945b18cfd12623bbe5b0880f110a3914743c56317bd33f6422884716b614046494c7f85820afc1ba4c5b84e62f4459883bf163a0c2c3eb87e916b62d743988c5b124a2d8c694884711fa185c45e4c5b8fd21f5c5ad827317a22cc41df8b1d06162d543988b5d124a2d8c69488471df92ece1008cc684e72f445988c7f1dee2c747968aef072e0c2c3f1827317663b8c5af8c5b19fa076c78f849a98b709345618a8b14963cb45778bb318fe09cc5e88b311dee2c741cb810506161f8c1bc822704f608041a184050936076c09d8041129a288c4b0837705963bbc1828b5d05f20ba45468ac51d0e2d8c22481e518b53a1e48887091d0d3b760658344939f28944e74cb9808632e476e4e23883e23ba63fcb5904e62f445988bb3158a29347968aef020a3bbc174830505f20bfc5ae8c7f16be0e7c7118b5b0fae3cbc782888716c2203420f8eb111e53cbe42287430f4a1e8c11384ed1e330de445d86229c472a345628e2316c6243c48886ed1e3131fe1398c7e9ddf2f445988bb31e5a2bbc08282730932127c202841903b62c74185839718fe2d7c1a1837919fa08047774f2d9dba09cc0218a4d1973196c0f681591972126a795c7eb1e47197c46a4ef3908a23ec7794f138172067407c4ef38c4a13b43d349d98086053a139c27317a22cc45d9824d1586292c54589d905d20c145ae8ef316b21f8c77b8b1d06161cfc49b8b5f073224945b18edd15de04141bc8931044e2d8478b8b5b0f4a2114443888b102a2f7a783c58b11193a1e11388f90e7e1f8c1ea8ac315163a1c5ad886d0f493a1e783888b17d216c47434f0798f61e1c0e186249e03203477fc73f0ee53bce4ec830516ba0ba45e88b3117662b0c545892516c624c45b0880f1c8a22344438eb70ac6325c2d9884f17913b063a187a49c0f0e5c1bc49d997a22cc45d989d90fc63bdc58e830b1c0e10142468ef306161f8c469865f15de04141cb8f2706163c02703cbd11662276477b8b1d06161f8c1398bb3092e076c7038b5f073233f413e822706f2041476e8aee9c0f0c2c3f188d30cbe2bbc082839706f2089c13e803d02751eae3d58b5a93b32f445988bb316b2381c4ec84050832107c2468b1d16c20c2c7608ef396be3b241a18eff0402089c13f837900863ba60828aee9d832d6449a8ee116b927665ac8e0717a22cc45d9849703b624dc5af8cfd04fe09f4100892516c63c0c11381db049a2b0c5258a8b1d822d6c1208ee915de04141cf813b06f2010445c88bb129a1d7c310862314461b5425289d909e93ba65468ac503c2023c27f874310de1e8a703c7e916ba381c202841f1dc22d82703cbd11662)) (q (ReplayFast.packedGroup 6 0xc724afc9b3063901ee4b4807a92b7259c03d405592be01524acc95900a925264ad8054801725240054947928e002a4a2c9450015250e4a1800a98f7211c63d4d71802635c2607c02f181d2eee0188bba9a0b02746824d73807635ca6b5c92f1ad524ee00f893a9d5b1cc47564f438e7e3d0a795c3d11e553aa61da8ea899c30c846704ded8f6a37b26bbc9311aed0436017810c85e3025c17842f3812e0bca0eec09503b9037600e80dc85df025c1774215803e0852108c01f0421084e00f8212821f00bc087410b805e042a11dc031047508e60188238847b00c411e44f3806613ca27ac03309e9134e01084d289a3008426844d5804213522d9c0990b6500fe00d803e8b6b02642da40418036010206dc01d01b53d063ef8c709e5f24ac7114f1f878634e277bc3bf1ded35be0148d6e9afb00dc6be450b8076142a079c02501e503de01280f681eb009407a40f9804a03e2183c09f060d011601a8044983700ec60d4125806e0492093c037024d04ae01b812a825300dc09442478072091a096c0370259092e01c824a849300e412444eb805213aa112c0270449088601382208447009c111421f804e087a789c0251e2536060148d8092771cc439b87390016084c49d8a23131d3c0e1928ebe9ddb010c0ab4ee58aa61a122dbc5b70a5d2f8e20f8dba97bf14243d6426397be098c22a8b63151a2b142288453011e10ec5f14bdf84c611545b1843b11fe2f7c5ad4ed183d61282764c3cd1dc933162a98802997316b42cf88b2992722b42d088b497c713fc3eb8f2911fd2f462a9874310de200a4b0c0430a691eae2a985ae84e71794316426b887623fa133c39717f1098e64987ab04c609cc6608b5f04ce3c0c5ac426799261eac6608ed116c62f8c20d8ac5149a10740348419163a099c13987af17a2139465c83cb15de2cc45af839904d614044b0426b89ca1cf43d4826504d61de42bd85309973324c6608be31da22d8c20c8b1d17a22cc45af839908362b14526841d00d2324c3d5826704e61ebc65c85c11dda1404320852c97c71eac6498cc504c6216c5f14c93992609cc13187ab091624dc5e88b3116be12347648f2f16b2106458e830b0f5e3c7a797cb5f1e071ef442d8b5c99271eac131885b19253bc6320862c9ddb2bbc4b08b30992724dc5f1cb5f04e62d743de8b590f56098c3d78a8d158a293439e8be3192620bc3f9882d10de3c0c1ff4be385c60b7c3d483fb09f62f8a4b0c24d1586292c5458b55020a23f436b89611dab111c47f4ed18f5621b41314e1f808605623d5c2730f5e2b145268b5b0f56387c20e841b00d23b445af8ba30f660c142e18ed516b13b463d783cd1da22d7418285c3104e22d2768c7b11dc62d6270fc7ab16b609cc3d78ac5149a387c5af8ba30f660c145ac8eed0939387e1e68499060a3bc2649c7710ee63b44272821900d1255e3f9877284c7387c13382730f5e2f445988ac314962a2c13184050832107c58e8b611e5e0c145ae8c93121e2d8c6628b5f0f7a2d6439e8d1516aa23f436a895711bd3cbe131841f16c2106c5628a4d083a01a42028e1f04e61ebc5f88b5d192633045af87bd16b21cf427287711dcf203446f4c9396ba387c77342639c3e09cc3d78a8d158a2934649830516ba3bc46628b5f0f7a098c5ac4f03811e05bc0344ef196ba3b9e1398b5b17461ec45af8b591d9f0f347714c939c3e09cc3d78a8d158a293424c83cd16be3cbc76b8b5d0f7a2d6439e8c929c3f293454682730f5e3b9c767848b158a387a773cecf060a09cc5d18ee69da31dc426d8be31da2005a767c93704e61ebc5628a4d1de21074243848d083601a47678b5f1e061ebc5ae87bd16b21cf47a14f038f5e2b145268b5b17461ecc2e18b591a8622ba778c7ab04e61ebc5468ac5149a387e3a18c938f4a09047a34c758d9a2d5a3d5c93716be09cc49c8ba284cf09cc3d78a8d158a29344228f031c3e0c1417f8b5d0f562d7c5d187bd16b21cf4131841d18e9098e39e8ef105fe0be464983fd04c61e9c416826700d23b6e0cd849a9c3f09cc78188450f5e3b6c20e8ac5149a106c0348bf116ba21fc70f4edb84e61ebc4228edb1dae2d7276dc2731e0612641e68b5f108a0f2c4878b631e820efc58e8bd116620c2c57783930f5e1ef45ac873d1db62d54082837906ee089c7794f41908a3cbe3d78b5b17461ecc456882316b13c0e781884504e63cbc17c848b1e822d8c4238b5b0e863d227a5c4db098d098e3a18c930f4e098c3b94f498f5e2a345628a4d1e8f1e8c649c4ff09f6324a797c27310fe387c7974f45905a13943bc4f43905a200c2b887709e5f211413987af17a22cc47a08b63108e2d6c76d8b551e860e4c1e58f2f15dd3d0e13988451e822d8c4238b5b126e2d7c3de8b590f5e3b6c5aa8bd11662125c77b81ed163a2bbc1cc8f2f820a3cba7a0c87d04e61ebc5468ac5149a247c5af8ba30f7a2d6448a873d0f4a1e8c12084ff09f6023c5f18f3f83a20ff279ec5d316a934164778d0511e13cee413882900d1308e5e388ee92c70a341fd495787320c2c47f8447089201ec4b18a2512ae3c146114f39832e238274dce9b00f53cde2a388029e6b1b844884f3388262382798c2cf059a0dd2796c7430f593c5e069841306893c2e10c828d05753c1620988e11df3065c1a24c93811e2f8c6494edb951a) (q (ReplayFast.packedGroup 6 0x41d616182cd04b141ce5158a7110822a5a838ca3301222104567506f895622f2836c5fb0c023f142678d98a0d7046c834c6490c612fae2e88bea8997173c26585f89f7b0ddc7988fbd0219419e2648776a0cb101447850638f0212c461e506180aa275c269505f94a2192c7028a38a0bb1d0c402505b8c8e37ba82cc73f0eed415e06b8a510c9628e282ac5e50d6d414e4158a58a0a30c34204904f81b20d12826c1cb0939412e00980110071406e7f4901aa09325fc4d0828307ca029c0b450438e7a208c82150478e7e20bc3bb50458e7a410e3e28772a037371c5c64fe9841a1cc46f6885320353ae675c86b111e2101447690411056177c3588e991fd141061068e749faf08343b14f85886631e460a857f0d163e143084eb98d62177c74c8fd69aeb2e4c4238b8c99f70b2467d46b791e223b475c86868d6b3f0c35a86b71ae93aee35888f111da0ae42ef8e991d7641040d48069182a1a2c7c2c0b91f0941062ef86b1207f194c3064fe58e6e1ce45dc41638b9a17e43358669120223f40b1855b0b223f9281ec6911f6d40ee26485fca0731014624503790561dda81ac2e9111540ce1d18fff861a3ffa818c347205f22dc2fa875ea027200c80988f2a05b211c5df502b840608246d650298fbe2332813c5cd1b1540963ef8ca89f8b173c2e8893c8c97192c7e24f8991a2314c1e78f88a047046c0a950218bb6250a80fc59117b9404e29c9012a03b08343988ded1a76406e3af8bb70ad22f6a362c6c5178d406641080551425405e5698a9b17b940561068e1ca0271a3c3364e1d8ebe38741a350118bba18fc807c11b0c6140362ec88bca01708bc1158bb8a0131cfc4118e68a00f08043bc50058eea1dc415b821ea0070ed4800c11b07153ffe203820906853ff6130825f03de08f27fdcec513993fe67c18b3e9fef314c5994ff5879e235a7f9c44106ed3fc656c8a610d853fbe2f084e1098d3fb6175888a9fd729647f4cad10d853f9e2228fe588862f727f1c5d311793f86460838a9fbf299456e86c29fbb1f344674fdb8cae0ef44684fd982ca2f3a7ebcab50d853f5632b8fc49fa725c44ac4fd1815a19c27e7c6531bdd30f6019844311fa165461e84f49f9b297456a86c39f861b143618d75978e35d24fcc3bd13f13f2e5668013002228127e4c4d30016275a7e3c30d11793f161e788d09f633ec40b34fbb8e621cd47dd4fc391da23c42198bc69f831ce427a4fbf888639f27dec97912c93eee019858d1f7313d400589de9f6f133c2fc4fb58e6222f27d9c4051ce93ec64bf8bb69f5f174c3104fad9f5a0e741d18b189f5b2c041cc8b029f570c4c1ba4fa98516201a7d3c6f90df6004a7d2c59f0b5214d27d1cf8d098618ca7d0c0f1085a0d7a7cfc1050c493e767ce8b03074e2baa7cec39f073a2b9a7cdcb870f822c5a7cccb3d169e3e0c5cc4f979e76200a7cac4d90c213e4e04685a51f23202c54a82909f1f1f3c3d14f8d807600dc3194f8b83aa04aa7c4cf8315d53e1e2d4850a9f0b07440c04ea7804e3a9a7c1c441120136be5c38b17171e36bc5a04f81804e00941b04897912e22744014f7f8bc21d1c4624f7d83aa049a7bdc4e30a5d3de626c852e9eef07540964f758e8a1e8a7b9c7bf0f862e0a7b8c22106c93dbe006832a9edb2c4c5a78b291ae22e0a7b5cb371ae22c627b4caf3020a2cd27b3c747002d3d9601484e11ea53d8e30781ab0c113d8619185e311893d7e090838a9ebb0c1c1598f5b854e20127acc0ef02a53d5e25c84dd1d0534a61918d289eab394c46e880f16453d4e195803700720e3a7a8c06503013d3e013802506c93d3601d80390f593d2639882311e8f22f43c6861b8c360de2741c803152a210a6b8c20d185134a60748cf186c20d7c556c2b504412aa63298aa58fa6234a550c555098d2a763298a998fbe234a54ac803055a202a548c2a9043d2a365da873f09d23a0a544c20b184920fe498883e950b1d146b84a818f6234a200bca61002d29f65288a7c94f3293453c4a75948a29d2539ca6914e528a65328a28944b29b45124a239482288a510ca391441286e52e8a1a941b29645064a09947a2822503ca49140d281652a8a04945b113c678408f946a023a501ca35140527fe51989fe806b008c01a402b945600aa4e5c019139501160118044807f024c01f40418126010201fc02d007d01060168040811f28b404740138026023a008c011011d005e550801694fb2a4400b4a79951a005a53aca85002d29ce554801694532a9400b4a25955a005a511ca81002d288653c801694372a7400b4a0d9532005a504ca7d002d281e5448016940b2a5400b4a0394ea005a4ffca73002d021604280168107020c00b403b8076005a01cc039002d00d601a8016805700ac00b49cb9452005a043c087002d00de01b801680ab272c02a400b9396002a4c6c9cb131926764e5899c92a7272c4a9407b93fe01ea4a3c9ff128d27d64ff89f492b7286c4ad4949943625224a2ca1b1289274e50d89d292d328844b449439442250a4daca211369264e510899292f328844bc4971944225c24a8ca2112a11cee512873a93e3289450649e3944a27c24e0ca2513c5268651289a092df28944b7431d94460c724d9ca231381267e511899e92eb288c4ba473b94061cea4d8ca090e7525a6502873a92cf281c39d431d9362) (ReplayFast.packedGroup 6 0x5a40fd91029f830e8c364830d211e2dbc6e38fc116c22e148c9c0d71d11423e1d18da10f86299c56f8aa7061a1b5c366894b176e27dc856918d170a466c2b38cd10d413efe06b85fc98071b2421d8441167e300c57e865b076a3efc6b08b6e9f7f110459f8afd076a196c0f688fb087640cc3e183a314ce2b7c55386c90d9a2dec4fe8b610d4e46643928b850b624104445840505d2125a4fec6cd0daa0c348288fbf17d627f2601c8fb20661f0c1d18ae114ce29a456f8aa7061a04bc6d0804523262e348b8919521fe3efc7f38559231a2e148cd8b6f0c82300c8478b609807139c2ee8c031ec601a28cdc6cd16f636445b091978c9a46628cac6d1192e1b542c98b7b11162dbc540878f0bca19045c2824f232e0d1c06b8b60a3270e8c6d088fb20661f0c5338adf154e1b24186919321fe3efc7f3918d170a1f248ca8b6f0c82140431685330bd212ec53951958d9a2dec8ca864d1b222d828cad195110a15a46e18b6123331a9c2ef90b8a32f1a9c85c51958b62158429b84e71b862d828c9c6c90da21b545bd8b6f0bca2ef63208bbca323240447e884508861104222843b061a24c45538adf172e2e4c59f83a30f86211c4268b8d21fe25943a189511332463c57e803f03da196c1da8ffd05d2125c2029041068a2e1406587c902a61e8c08984fb14e5463e3e183a314ce2b7c553830d215a46345c287c90f4a1e8c11384ed231e3f045b7518f87460c3430f8625116e448410181ff07b20d0a8c6c20d10220d1c3ae80cd212d462e3c488b70c3d3b1e763888ca313213c47f5187881e23828c2c9d112b1460e40b918185da22328bfc40d22fb205c46f517b8e7a3f048bcc84511fd45de15188dea2eb1f6c39f8d36a2e7287c42a51718e7208ac3c551318e8620ac3e49131100945be592902d163145b64e78bdb04163b0a8b5c687223e1842877c7c921dd311e32987df09ce311c3ba516992a22562833c3470c02080483351678b9a17e28b2c5dd0c7618228b1c0a5021945863988b8e9807139c31d90470c1e0804601515f8582097a8aec63b0c1907f60fe8282a2b7394c8acc30d0cc60f828abc5b3111145562059153861a453254cc65f153142be4ae89a708160c348574f658e7e177c3068609118a038c7b2515185de22328a7c7df0ee545361d08d86a18733a47f350af985242bc861514b8baa187a8a4c2ed102e221a8a3c01d003e0d228a2c68f1ca541761408845109e0a0c4d3895d20ba2b4a8a1c95d041a4506508881ea27f412487f513d879e2a9289dc4ed2273172c30f4aa58cbe2a9289bd08d117944d63238bbca15b0e846d090aca18f0c3420390c6a24b4494342513390461dc2898ca910ee544be397878a8b331f1439e88350ee514ee5ed8d99176e24f4426853b0b3144b6335855d0ce144ae25884f4a25314f433851278e863f02892c1d10d15448e12287aca24303fc49f85d5117a12c430f511f833a02e4079511d833a184288dc441223308c47d551178bbe1ac474c860d1afe032c0ce80b903020d1403e8405178e23d2889c20301ba0d1a77cc30d1df1430e86183e49f831f2468a4d61823635848074cfb861a0d141f083df01a206f467d4fbfa1fe444c2b18bda93fb110c22084451f7e132c4b2895b001227744fe86d90b96188c7e088bca22b20ac47a4ef988123be2889c8fb21fe22142b58bdaa223080c1a341f7850607dc12e4da1861a10246d0510f800e1cea886cafb22171794807510980060a0a883c3a320a144164978a60a2070a0c1f35101881a237c14c83de9fdb213c7f650ff888a110c5db50fd90362a227f9c3131fe543ee32a90b8a1f32ae40088013144543de2ca8fbea1eb16ac43d50f388160c3472990f187c2198c48050ef8e7a34da876c6931ca543ae2ee860ea1d32bd459b8b6721022dfa873cb5b108e2d720dcc1b9015a05a2872c4e70c1d438e0df81b50275438639887b50ebd42be0dd90aea1bf029c1f290dd858e0a0a86dc30d0816436672988df0ad63ffc86b818d07c1435e34f894913e543562b5869f13ee3ffc02a50d381f604ea6b3cd6714853f4e7e980dca1a307c414a82828217189430f80b10215433e05285d70c4143363ec8c5ea1970c0c45a50c981961832863c2090691431608d838b18ee0e3c1938609096e00e2861c2030505430600e801b009a04e285fc11b02a942f61a280cb2177139c30850b989ce182285bce751ffe42d61018bcea167175c0568620a163138430450af861a3ffc1a28949014e260c0b450ad9ffe2f6a855c7df0ee942a674d8e530d361a747ff8d9891ab1f9446a4ceb8daa33aa853c5950c3d429636a8d3aa147314c5754ff78c963fda850c3a3061a102c72988df206639d482883450ad6080c0688d9912fa267c0b4909f85060f92265ce9b09962eda7c2c6b111da23c42ef8f850d6d427659388471649426e3e78d1489973664265893ea13327045db4941a12e22f43af83191281425e39a8733127d421e39f9086a12b36f4849c5670bf942463ed88aca11f362c846c5cf0ba224fa845c2e9093d3efe2228fbe993b03ec64e508981b203446cc8959127a2544115803f04b9421e4158772a10b172c5b85083864e2892840c11b20fd41f62f2907d0c6e1bbc825507f8c921404319507d8a12412a83dc951007d41e6016803104b941de049809704c1))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0418683450196139c8a28612936307dc4d88ff116293fe60f687269fe324a47f84fb38b962c1a4d8c1f713623fe2671c737117926c649b8fb31726196482b8b85041a26c45b789370d920c3465b864b11a22bf41c983470196035c5b085dd19c6399a8b2cbb721fe46224d8c6cd16f61b5436b89370cb2415c5c28c53167e11041ca89b0a21f443c5db49b18f7e08345338adf154e0c341a380cb22622d844d89189176d44c62ef86a70c19445e0c981dca0af314c6258b3f205a2e327d9c659126e314c88b8395061a24dc8748fb3126e239c847820d068e3f0c82b89d292d725ac36c511791ce29147e14fb391ce1b34847820d1f66440a887d0971179440e7e188f10d562952847ca591f853fe60fb908f0cb224dc6298ff8a1d324dc601882b1c9e23b2847c9370cb2239c6298fc31f062912845c9372053196481441f783ee41e683c8b14a0f727a42d9507992623fc651e8ab51f873f0c3608ff0a0e71ba4372904aa0e3032c2fe49b19ffe41444d88bdaa0cb00b40188a9720ab083412e50398132025c4454fc188864622738d077041a2b3a6fccaef1aef07b41da849a987b06cc0ee4c03987a2f5e39f903891cf239c73849d3804a00a452686bb0c25239e04e80a111ce1cb24cec6bb12f31774306483f83da19146fc41f7a11e25e4364899d03ee299456e8b97107e35dc5b648418d56415241fcadd14ca1b3435a8b7883ef1b243e1883f180623fc67f8845108e213c5c687431f822bf40fb81ed0cb62dbc39591270a0216ec2e0862d0bca179c2ab8e82907f0e8c819830d18aa1f0c4e9883f20a22104832820d136241dc1a38bdb01ae40bc4a788bd007e1ccc39a825d00622f5a832c6c914b22b445b38d778c8235dc7f8cfc3184610c47584841907e0c3436483d51082173445e872f1fe219047388c3d2073009c0149036a007173418680d102ca02d27f8ca51159230f2420c8410c823f7c7388c3c9fbf35dc0068a550d5617947ef868703ca0602420ca51159221045b2483f87461b2441f9041080a2b345628a4d16aa19046bb8c22959b1aec478483f907e3fac5ac483f8d9220fc5628a4d187920fe326919b1aee2944564883e93a70e8c1868c550f861b243668acd0b9622f44e9820d13621ccc39a907717ae27f6019802f0c45274e1d1830d0b9622f482886cd13a63fc44fe907315253fc68388aca93fb1b3436a86d7074640cc1868c550f8627f447f884f20f53e664a6803e93a7172c06b8d910bfa12ac2b384d30d46274c4f94acd87460c341ea8f99159a2d5c5ac86ab20c92b3632686bb22061c8c52a8acd0b8231e44784f999f322b14526884116ad3e6632691031aee2954566883e933b1b245c88b93133a2dac1d18a5f153e0c348198f9916ba3fc45c0820d0f820d1c06b902f01a225044a789ab007e098412e82bf05e13fc65308ad918793e6635d919b22ca371c5c084c913c22e224cec3a314c22b6456b8a5f153e0c341ea86cd23222ddc3558f8510822d745c0820d0f82410420288f3117a203439987351fae133c5eb4979a11e3fc44bc8aa715be2e5c1d187c312023e0c47e843b088a110c59f8845108e21344b28bb7171a25444cc8743231e2bf401f81ed076a422c7fe497987aa25e44ce8afb03da3e627efc6ab0dba1c9a7cccadd14ca240447e8f990876211442383b509362e2c3a1849f08662f841698f5c97af0c347ff9051068e2f5c6cc49b1899e20447eb499d861a0e8c3e18c5512023e0c47e843b108a211c426919f136226747ef9003041a41dc1a3902f01a241e44a090fea0072bd48748b3716ce230c8014fdfa32a449c52e8ad5187b3124219883e93630e8c5779117166207b45ac83b52082101424d499d9202110c2228f830b9622f430f84b109ea30f44ef8093012e26747fe497992f223f41d0830d108a211c7ef8b8b16be44c406b8e89170525e61d0830d0f8631546d089011f0623f42228443108a211c426919f231a26c481c8a9716b22b3c87f89651d36035c4bc8985068e07741018137211a043c88788bca073445c81c914c93630e846d0830d18aa3ffc4d891a0a31b0e846d0830d18aa3ffc1069077068e035c54590ff231a3f9a8d0ca9716b22b3c06b8d910b96424c7f349b1874231543a4911701ae172c6e683470bfa22f401780ff040612ac00589b0a33f1aec7e6919d1fd641968329040a33b139c831c73d0f9240127f8cb91172624045308ad90876110459d8ff115f207b432d83b5093610c463c8eb10b821cb27f8d06316d623f41d18da11ffe2b5c52f8a9f061a467487f8fe71fe22d7406b83470406423484985faa33b21142208b3b08760e8c5308ad90b0a21445c491310a021d0c5c087ad208209142028f5d2096079424e5063888a2b5c18683d511fa464430f9063117946465308ad90b96174c5ae8f8516ed42564c581dca11f42548c8507b92ca41ec847519b8c821aec2ee90b8a32b44c45b45117a2622d6a881c64d222d42563648931172e2e4c1d187c3180633fc47f8845108e213c5c687431f822bf432d81f716de14043d68635044e046c7d58b3e83ef2bf432d90330746299c56f8aa70d920c3436b86cd12ca2edc5bd8951134200fc8478b610d4e46646bf8b8502b608340fb83e6a11f2edc4d0897f20660e8c18685cb20a233ec45e8bdb212a0c341a080d104ba) (ReplayFast.packedGroup 6 0x28ec5598e5322fe431c349869b0d3a1b545858bdb1612261c2f2910b0c62077457380fb01ae04da508cb0714f628ec559840b1ca6237c8bf8815101e2844586869923322c2a625cb13162229ec51d8ab31c96312c7fbc3a50cb62b9a725cb111c9629ec5598a3b21ed3d960fa82129c972c1c5898b111c960e9457383930816394c46f917f101e2c347b288fc9f1317748624f658d1e10ec53d8a3b15660f5442690df1eca2c2a725ca7b14762acc625c40b1ca6237c8bf88fd102a213477c8fe6910326c42588f891102392c32c8c4b072a44fc8a08c4b072a42f41d0909f1ca645fc34d869d17b63fdc36b86d522c9427e84f8c571586428c557509f949628dc8ac8a4298af102c1868e5311be45fc88683e1102a063486b4c4b9896430c62b8e530d3a45fc34d895d134e102c186909f07be3f0488450c398ae430c625cd71159e46445698937189546463dc918f908e40e2725c6591c95436e06b81389c973e2444090db1c9546365ed8c9713d616ca8adce9b20f5436e20588df101e11048a090bd227e1b2472990c70d1e1a4c36a89371ff224dc39381e5126e456c6298b33166e32cc2f2873f1afa2312725cf8921b611041d08e4b0d92394c34789371ff1436e7c490db11013fde72589371fed456e3318b34a1b711048a090bd227e102c72988df22fe205477c8a10a14724dc7ea4e4b926e428a508d0d70da23f9a440cf8914be2b5c72588810cba193c57c8b5d07422842440cad714be436c4408a118816394c46f869b0d3a3ffc4ae8a111ae2207a86dcb5d21b60e841ca8af91676456649b8fdaa1b72b5c52f90c38816394c8ac90da9c9719647254f898cb23e2448050a98b66222a7c4d0a921860e8449b8f88a187110486191418cc62aea861c40b11be2054729917f088244fc85e8ef9218544fe3318a42a17b198c54150a99c962402440c3951101392e22088819676198e49b8c52896326c4258913f0cc6220485e8e4b215142f633190bd221942a633190a9217b2b6c5518a6320ba431c36a864116d941763268b5e910344fc33186c911020e841ca8afb167a41743668b6d201e17a42f38a28a0bb44fc3318395167a0e8457d86c916f2442c5b686d70daa2de456d8aa314c6102c72988df22fe20544078b8320ba1a745ed91649103220485e910d8816456a85ed13f0cc642a656d8aa314c6436c84fc40b061a0f847e08cff037a42a2440d13f0cc622041d0909f15f542be4078884a13f2b6c5518a630816394c46f917f101e427c5c18441167a2b6c5518a630d92417482b86d522162db2440c881227d427e5bc86d121bd41768cc8b5e9103198c44050498bba4392440cfff08822cf456d8aa314c61b24205830d1ca6237c77c881512923f9c4f986d10daa1a7c5bc8b6d229a4432331c40b061a0e8c3e18e5311be45fc8a383431f823be440688150406198c1ef88ff108e4172331cef9061a102c8a388fb20723664857899f0cc6427a29dce530816237c2b583a31df211142218fe70da2428486a44b19362220489f89010a7612c4725c3a10c07196c57d44b18a761934205830d16be12c48a68b6d0c8a2bea29dc40b061a0e8c8209033228e30a41008e5311be24047c188fd1f821a3c77c880d102a1114423884d1c96405c56790490e8614ec3bb8603217944fe2058b9114be2b5c1d190412066394c46f8ef9204715ac7fec95d22813fc60f690229edb110c2229033220e42843498162910326c47f88881120210ec2208f6d07260e8c1d08a6516da2cf457d811b07160e3c46183270c6613e401c4f6d861a102c1a280cb0886110422288fd108e3db456390490a7617748a2860c9edb211c42283d51c963db45b691271715392e42688471ffe0c3462a84430882102c3e18e5311be3be440a888312b23f9c4cc802d1ff922064d88ff111020e8c1d08afb03da240444083a315b62a8c5318e4b16be43de47e884d218f394c8bf90568e7712ac39d50578d3a1a6c7f34e4b887622041d183a115f62b6c5518a630726102c18683d520ae2de42e988fd109a431c0658e4b02a5431e8638e5321bf1a5c34c8fe6a0af0e8c1d08afb072644c435380cb069208347b28b829103415c48084b1a27e43dc2e984b10a7743b456144b19852080c7ff8d7111fa213487f89a1108e110c222830d08160d1462a88bd1ca6237c39d84b11df21a5c44090df0a7543de2218441088a44fc47e90f7108e412289fc03322722a2a824cc2904063ffc8c6823d2092265a87bc8fd109a110c2228c2904063ffc87f9049861a102c1a28e531df2412282bc40b061a0d1406591311202110c2208c2904063ffc186840b068a17bc47e8847109a43dc82b85d3227e265c11e918d21fe00cc0178626a31b024c04b8adb0f86097a89fc96f13420a0c1f2816502ba037282bcc2904063ffc186840b068a415c77c8e52a1ef23f44268c2904063ffc186840b068a3c5c82b830d1e2e2134423840b1ffe31546b88e5311be1a5c40690f7152e2b3c7f350f79ffe110c222830d18aa43bc80b5057888611145498acb227d3fc65c88ff116d6415c5ae83a308160c341a2914d01962be40f690231f062cea811c3b52045415e1d1840b20822e0418685dd068a032c8724ff187462b5c54f840b061a3fc45ae85cb068a45346e690cf0c3e24047c190f711f93fc61d1840b2082)) (q (ReplayFast.packedGroup 6 0x1aac02b8eb1145628cc52a81630da2132a203c40507460c341a1820318aa410449683d50cda2d6454b8a59159e2b4431c86511f0a2d9c57a8b73080e157447e466d8f061aec35f86ab00ae293463c454188861104222843b10fa0c342a08aa715be299c5cb86a1074640cc6d0864d16c2035c3368347170a080c40e8841104608048228b8d1a761b543208b6e8a8325044ea887d0882110c819866d08763fdc38a86ab00ae24b424e83031d62150452c49d5925a10ec7fb86bb0e2a1aac02b8a4d093a25d61818eb0880f2d645b986390d9a2d9a085c9b10216101c5cb8941925a2b745328fc2880f110421d830d07aa0e8c20384051b0e250459f8afd1272259e0f683b5093e0ac421c81ad0b8e1cb24a0c30d074610146c390410882259c49688e714b22bd4218894103da3ac44b7c5c50e59259e49688e7061a0e8c2028d8708821e0c35f894198f2008c0128a45147207b41da81588f0720d46d844078746110421d830d080e41046c386a1125a15042edcb371aee2bd2203c3a308861104222843b10fa0c3420484070cda176c5538a67170a1a8406b834704062074347878290833f9c87f8567211a17f240ec0d717d636442fd908d18951e0e21d84410d42035c18683470406080449c8ae114d2043c8228b8d0f0623f436485c70e451e0e5338adf154e0c344288fe721fe1cfc846909320cd043e49c810f1a85176e43e84410886101c33685da821f07ac087466d87460c343a4820d0f8231541a3906501a240bc4a088bd132e26ac39a873113e9176e49688e7211e1506496883511dd13562e6866a821726c40858a6515ba2e5c65d8b5e821726c408584d516c224b45268ac51f8513561d184d520821cec5c283a3061a0d14065913116f61b348248b6e89ab0e8c220843b061a101426a85410bb608343e0834720ee0f6435080cd061a0d1c065913116f61b4436690ff16de425c2ee8e1c8bb710141ec8ae1170a176c350410b9362042c519809115be32ec561410b874626c4085904112ea110421d89b107aa19b439d8a69167e24e43c18afd03da0ed424f82b108721af4076872d0e4e3e2489881530b7e045c37e4783874641045c28ae10bb704bc2ed473b925a274c4738cba8cdb110421d866d07b21a8659f8afd127235da336c12f074641041ec8ae1170a176e022856c8b6b0c0c458456d8b8e313a2aec5d30c42187c890859521fd042e186840509aa042c2a0c3a318a913565538a8b07b324b4566410f893a2294396410b88761104202810f09aa23f41ed840708120e8c186810b07b243fc7f3896f225a176c2ec80dd222224fa1ecc3a310a21644338866d0b921a3c2a0820d1421042e21d8441080a043c26a810b07b113565b08aef166224b46bb43d9880e110c2228409080a252c50f88fd10fa21544b387bb203a1352085c8fd080a0e8c2208445061a165408583d9041a0d1c0658967167e2dbc7f88afc821710241d1830d0216187c4bb897b0bae17544b79113128915064ea892d1f9a46747f543d99082392c2a0410f91fa0f641ed84070812110c222887d061a043c2ae856d21fe3f9c4a58a1f225a22dc2ed85d9127e080c0ff900b10a915b647e884507b61014220844510a21644338866d0b92176c2ec868f0ada032c3068b6116b624b44128743202515b620483a3061a0d1c101893f189515762e9861f0ce219ac2ca855d1fcd043e47e84070812101422184450f06210439d90ff1fce252c4ad89cf1382278c4f889ed12f6262c35081dd1ac2101c1d18441088a21f4186810e8a83135449688f71d7220d45b944d596f646645c2410f868e083409b85b5021e001c26a881d0a8215b239dc841080a1cec6b0c0cb217921065b08ac5149a2d5c5aa892d0dba21024fac23d05e2096239dc3a310fa0c341a3820d0e7625d24eacb8d233a2e124b3c92d11ce440a39dc5910b1621441d18441088a0c344b3873b117925d65b08ac516b224b460149679c9642b239dc30d068e0834101840708121cec003896712d227544fa895d141e13546b0473b861a0d1c10682030812312c39d8974a15b0c341a3820d080e10242e48609099225d4058813703ba261c4f189f1215a35863508d6092eb0c341a3820d080e10244ba86a1189627c48568d61903a15b2625c977130e312a4bac9ef13ee25d44c68c4b821e077409b478391fa101c20484050746110c222887d061a312c87f894b12b601ec50f898b135e07741788d61219e0d043c18854a17b392c8988b7b1fef24b447847838f7609643c1900b0baa22f26b0c347026e080c8904c4b91fa21f42c585910b2a189430f80ff0b9217546258b6116ae24b435588f3904a23ca625c3a3189635841a380cb0c1a392e35d86a716f53586101820d128624f45078959139a207426a856c98971a3c35089ef127a080c508d0c9068d26c64d8888116222844625890114f628ec559840b061a394c8bf869b0d3a2f6c1f08fc119fe06f45db4c57926e2342625ca3b1566315c4804a1188822c0c50886590cc528465888b13189628447fb864d160e29ec51d8ab308160c3486383450daa035c584864515cd28463648441160610ec5888a7b14762acc2058a1107260e945738d6116121b543668b0b1c96431c5834e4b9c96237a84fc7bd1619392e588880f23322c32508ca110d921104581844514f6) (ReplayFast.packedGroup 6 0x9fa8cfca59233b208c3bb519b801e003446188e11d7a1a3c0ad8e990d0e29343498a04a3330c84524831f148a46563648f829eef373452841cb8396321c37c86fb011e21ac66cc45d121d072e6438a5119b20c7c5228f4f004a008c0068f77039645b451c814f08ea243c4358869011d45b6007800d18e228a41848105073e0dda0e5c6c914a2003c006802500461bdc0e58a05029e174c5fa8a2099b30c7c5228321149210ec2208cef14d931c66388a4119b2190c82ec9371a1532a63998735127931c6006800f18e229cc4958cd920ba32a282fce5b14d94176006800f19b2191c3ef87eb11a22964504820d0726336482e8a4d0c2a0c2482f516584620962638c00f001a31c43d787df0fd61f4c3f28a591412286c00b820d2213203c6124c4f91861b9c62750bf908e221a855c025004642fa849d093002d31c666c90ab072631c2855c8c11d4e296466c905d149a191c46990ab01ae4422855c309001e00341e68e89141133668558a5919b2150453051598fca453a855c8c10052009c85548c98e5223243924cd999b2455649b914f8cb2233266cc00d001e3364539880f227e288c007800d0fd61f4c5048ded1435451e3d187a910e2091a8a0c91114d944fe49b86591a15443632e8a1ea2172964849cc53143533664948cd9076e24a4849892914a2003c00686bb149a442c52c86591bde443450d512d899a17e2890cf870a5d442e460910aa22724ac467510d8e62172c62c510b804e1d24829914ea2130f3c51c510784622822881c873011d37f622a8dfca1ef0b3c5ee50d58f1a040c80550cd901e005a864cbeb041e081c06c90c7899e43162668bcea1872034407877714b142f62e58bf4a15b169434550a1804a008c0f08117029d424e478908f801a10bc20f832aa0cf21d4487505d918618f475149798c7225e27dcc8bd0c461884188830f094a164c7dc5049905e20b4034501d84621cdc1bc81071285406e077835ea0271f9429b4ff7898216742854ff189de13c45dc4feb886a10dc0344ebb9d761ac447888ed084e10a42bf80689f9b208c4554f918b8e14d27c4c4b70a153e161068b169edb0ff415584029dff07143924eb984361dca725c72f117e19b6336875a9c3b16cc8b689ea9bf31d746bbc8b9068535962ad84d09ac3086c417882d06ba0d840d4806892ab22f4335866f09661b442af8954979b081c5e64d578e86355a69fc4111036237a698c735061e22f2629c7310f62211c629878899a700cc6694c53908e23f42c9803311fe314c0e187b10e62203c81c88851d3627a43ad85930ac216ca669cbdb13a9314e1658d1e989f35cc3164c4b917a0ddc1ba873701fa04045dd4acd88160d12534c3c11a7129560e6812493ab164c4bac1c3176d20761bb82cb06f11e0e12183bb04f51cee06683110689180e49a90cc8bb7183430781ad19a515b63f180430a6515763b5876d0b0514ee4608f9087b30e8418685c70a760f6406b8e891272239c5c28a590ab90f662e3893911ce0f645b08a4d0abb209448088ff0d922114391897511610f662e3893907420c347ff8da10aba15b41ec8acd154d15b649c88e7170a296435d88f71a621cb22aec4051cea083439d8b8487b3171c62a83d915be2e5c3e0890111fe33fc36487231c961b34369901b16dd14ee2e3893911ce1f6c2b68537099200a4272853b16c2035c30089010d1e1b24391453b927220d463c88f712ea22d2087c783081626c4087855d0a76196c52a453b8a762e0c1d08d708a77102c508903314ae2a5c567853b1eda275440e455d927215742ed860292cf004c01b45db88160c348a6905c8abb110c222855d0bb6207632d864d15dd157620588df101a0c348a390330746361c2e3864d0fb622ac5618a8b108a14ec47e410f93620f543c188d9021e24e42058441087615744b38a11103a2cf24b3c55d13620f543c188d9021e24e4205844108762cdc40ec81d12ce295240ec55d0f06455440e4a1f83da0562420c6d11a75176e32d8e530d260c342059147155e4282087c10f0f06102c220843b136215748aa85db142221022edc9390bb5210649c8a1e8abb1e0c4d8840b11be2034420410f8f0626c42ae810e94ab2bec57a8a11874641024eac40b0742193452a455d888210ec49c855d0c9a27522aec40b061a0e843268b5f15862a2c52590330a76190472988df1b4230a447e8b5521aa080c2ae410f936224e43c1840b088210ec087881d0bb62844820481d93621e0c20583a114aa451440e4a55a0822d6240ec5c71272239c391872d03d607944fa83a108160c341a280cb2262183445f85dd0dfa16b42d28f96821f26c449c84410876207408789d4943f2cf46bb8afa94230e4c1d1849b03da2bea4fac0250052184a4eacdf91661043e3ed85c71272239c2b68023008a043c0f688b50e5a0c0c35e86b900d125062df8d64908324e42e387db116a3bfc181821e903b26c41d087831852080440e410f9272239c6a186bd021d20763ed8d3e8f0726c42a0810a8d43193c629466d899218222a0c65902c724cc681410b93620c340858541080a058c5cb83a30c9a2d846c3865b15f9058e0b18940880f1f3c4554163880a0c341d19041068a101c06b81630cb62bd20b1c407106a0e8c1868405068a0344883834304063154819892d0886111421888ed0d1e))) (q (q (ReplayFast.packedGroup 6 0x3c6a8e1c49d23831ca417485b1111946fe0f691b18cb61c9a855c45520db249479a5003a0060f548b6800f001a230c02e88dd11be1a3c2058e991482293418f8693148a28148d88a6d124a1b84488868708be0602801d16d0726237c202840b20d92e7643c808e90ab42ac526800f001a2e74510885514ea0c7c51180cd20060c94524830917d60d143478405081629cc8dec93111e142ae007800d10aa29d418f8a23064a29244618029004a184435d8a7322da366e20588de973b003c006885514ea0c7c51183251492230c51a805f00ba00940118061076a07b4850883f02b2053c5ce8a510ca2366a801c00d001e215453a90ab146a017402f8061064a0e4c6388a29063e288c1d28a3921422e7452488c3004a008c32281ed0ca229440a78d9b949a03ec5f590031b3637328dcc23f08ae0e3a855ca3500ba017c030800d001e215453a8325072631c4514831f14460e9451c90a1173a292418488c300520094011860f02aa42ac52680fb14a2174406880b5200636f48598d9b940a1a3c6cd4855801e00346388a2906ce21541c9839914823d3c202908f14e645b446f485590aa03f451c800d001e041c53e80fb004a008c322903783da05426a9d03714b1215642a8309001e00341bb843b236e29342e88d5314da11042248a070642288c06880b50bfa0d1c1a2818b054210145f58a33001e0064006868f0ace3664478897d14e61a4c0b54d5392223c3c3648d52a36f003c00688c300520094308868f0d7646dc5394ea7801e00340e5801718e228a446087af0f7a3a9a8dbd16d11b92156007800d118624c4539916d11ba237c34784051d32293442a8693140a46dc36486dd14a2041c6e651b791863a6452685d10612003c006868702b602d407d810701fa29f48348a38a363003c006916d11ba230c3478e99149a1a6c46f81990396005c1848a331456006422091011f063f0467f837717b607045db516d801e00340e580171182430e0148027218541b67a78a409aa71884528485581a2033c5208a3907823d3a0e5c93903951d362238f3111fd17d62a9808e86ff0a3c402434d801e0034486890f03ae10ec1bf8f6f08ba29141e0808f14421be48b68a508397003c006834d14da072c2fa831f07822914510885d121a243c0eb843b08ba45b404786f914f917d61a691b114d90d360e5839310fa003c0068309118623045198a2b00520064013834d1d3229346a98a7323721ddc52c85f5147a0efc1e58a23144234fc06b8f17068e46dc103869b20d917d652c800f001a31c4514839306121f042fa88bd1b5a1d3442a88de8e9b1a7434d87350e660e4c1848a331456006446d881b0e9e1d346cc83430bfa24f452080cf078228e26d6d1a511b917d6007800d18e228a43e08309146628ac00c91bd11ba238440d88191b5a1d642fa834714820c8418f8a49148a103c220906d04523eaa6d6c8b7146628ac00c86010ebe06546d651bd916e28cc51580190d361a742f8875b0ebe206c6d6c2051b5946ee2f888bca37321f48dc882314b146e6007800d18e228a45398393101a237c46e81990d360c248db8a090f8221528dbc393146628ac0078019001a0efc1e58a23144234fc06b8d99068e081c7e288bd142f1d442fe485583321a6c1848a33003246cc5208321063e2924522840d1f0611045df8bdb0b2e3eac7988a17046221528d9cfd7041a467e2fb83469aa7354c1a6c68f001e00340e58309146628ac02e801900c2467c52691b314b20d3453986c711ba23841528819234a172c53e86dd236e46e43ac8601032a0d046cc8a411f8a0efc1028a08a373003400785cb14fa072c1c98309118640bc1a385c70c8229043958631063e0f040f28d7ca36f003c0068c71145223043d98a5d236b216c84d51a5917a1d342fc434d801e00340e58393233e2934184882511de10141a6908f14460ed48d251b3918200a4007800d004e1ddc406883511ba29ca753cea714b1467e007800d233e1aec539519f91863a8c347800f001a237440691b3236a467c47e51b591863a8c460884511f6200c29c868f001e003431c86a714a228142e98668a367230c751800f001a24048cfc6390d4e29443668a048397003c00688c3118200a401281cb1446467c53c8ea30c221a3c8d98a6d236a29cc46e88e11ca620342028a07236e10ec1f98deb11fd46de38a849aa36b003c006919f2337466c53c51b3839646c66778f6f88aa116c7b751a783da127a8cfc00f001a31c451481cb1446467c1d18a3d23471fa48d0519fa34e1fa4006800f0396288c18488c10052009c50491a3080a0d0c106919ea347003400781cb1446469c50483092346288406b8347041a1f6c52c51a3801a003c0e58a232346469c50491af0612230451580290032009c17488a10eee2964106834704c2035c068902f117a425c4a7803ea34f003400781cb14460c24460802500463a9c52c91a1141208341a18347080a035c51c81ed093605640a791a70c8a0e1409651af83da12828d0c023004e46828d1c00f001a31c451488c10046009c3d78ea714b21f048d151ad8a0229728d5c7c1235308343ae4c118dd630428d3c0250046078c0e9814ea34b361c510519b9186466601480250d7618420e5c1cb14da4664007800d063e29147a7840506422924217919b14e5468e51e91a1860a) (ReplayFast.packedGroup 6 0x105c4a489bca04f1d4445e4f77801e00346dd88f1140a1a3c35d902714993c6e1e58e99083e0094011800d126207b450f849b029e1914229812c9d3329147198a491e363ddc74c41f7801e003451181f714d93a668838a3914da003c0068a2914e600340078f6f14460e6422083131d320dda4e9c00d001e29e432889d2a20f003c0068a2914e629b42208313073e441c53c89d30c722fe4528510794da00340078a7314520e7c7b78a2308820c4c014802701ae0dd489b91ad14b220d4822877914361f748835137801e00345148a2314da11040148027002e31b489b81f714ba29643e58d6ca35b0d1c1138023004e083451e83050fd209e289bc0d7073e11041898a33145600641a38f8311fe33fc1bb837503de070479880fd176e425c89b4f77801a003c78d8a731c6629b47bb8a449d4717747514fdf88820c4c5fc4f77801a003c7b78a23149211041898f771fbe46b4874c8bd125643a452c87311bde29728dec3cf143d3f7e8db892b001e00342e585cd14fa281432186dd1fbd46de007800d14f2193c4e94f1b949238cc52291b714823c6c7538a649e37291471991b7148229b478d8441062628cc51588ff1f0633fc1bb83751e62070403d89a72379470634d88dca37b0c4c220910103960094007800d004e0d841b183bf080a28241ef8229050546de5368f77081611041898a331456006446f8e53220223fc7c18cff21e23be42b58cfb21ad46b6321865d14a22fe45104a1f804a008c50f4f77804a008c1c98397073228e48868a649c6738cc7bb845d08be1bac047519b86c211c41b14f77924a3ddc4874e339eee38ca8b6c47b0e4d45064a489bd082944566b68a5c9eef3ddc881c45f124a1bb44884ea7839600940138ea6a11f117c72c4f7790ea440a7b7c1cb004a009c21783629e37072c1c983991f022902753c3c306c131c620c83fa8dff0b6418344918fae34721a6c0fb02363dda0e5c00f001a31c4514834d14ea0c7c5118491061246dc52686ff1ede23c420281cb14420e161d28d8683970034007834d14ea124437f8f6f11da20348db8a4d1d4e072c00b802500460ed441f81ed14a2053c07d83851b9a127c36491c08dff0034007834d14ea3dbc78d8a39004a008c37f80fb076a07b40a74f6f9262124237fc00d001e0d3453a8f1b1472003400784910d5628148db8a4d004a008c1da883f03da29440a781591b9a0e1437f86cd22813c6e8db8a4d001e00341a68a75063e288c2488a3581ae2156007800d0d1e1aac50285cd0bf50d36184800f001a3c6c42a8377146a12441a680fb11863dbc53e8637222a423c5365115923635ca847c34d0612003c0068f1b10aa0ddc07d88c31ede29f431b81cb002e423c42391aca11f215447f500398fe222a7b7c3091e3621541bb8f4f820a28e474cc0fb004a008c0f6865b02a139ae4988dba9aa715842b18dc291d306640ca8dbc90ab0d34248843b10aa39ac5364855801e003424884470882112450383211446466c007800d1e3612440e58017118228cc5158029004e23a44268bb71d36354c007800d10aa072c00b8309146628ac00c8e99212e204c40888bd1b32423406c8207068d23a62488367211e23a4624c93111dd23a6007800d11fa3d3c2488367211e3a9c0e58017146628ac40688e9110a16245db8e99189229627a7c49106ce423c8de4e9990aa3a9c1848a2b003245b21a6c49111821b241a68a6d1e9e3a644748f6f1c22200a74cc49106ce003c006908f0d92072c00b834d14da21547538309118628cc51580191d32293447a9115101a29648018447088211245038321144623f44268bb722db425c45e875d040e4232801c6c9069a24045364f4f8d920d345368901001e003424881cb002e0d345368f4f1056296440688551d4e0c245198a2b0032111c2208449140e0c845119003109a2edc4b29097117a1d743ad84a9040e250a801c34d197e29b27a7c3670922423c477434d9e360d344068f4e9edf003c0308f6e9e9f0d9c7a74f6f8b4a19d42ab4f4f8922423c5f94f1b86ce1244007800d18e228a41c983991482423c7a7434d86ce3c6c801890b09223dbc847834d1e9d400e78d800f001a3a9c0e580170612243c422888718fe16b442286c9001e003442a8ea7146628ac00c91b70dda1b9c3708a4d011e294450285cd10f2188430f8a1b02123c847f84f1b92361246006800f14e6400c5038325148a0c8451191b7149a072c00b916d146628ac00c88dd11be066434d869308222f6c50290ab14da124436488fd1202213c4268449176d1246006800f2006281c8b691b7149a23743498a050d1e230c343868502fa3c6c2a9808f0cb6003c0068c711452072c00b916d2006281c1908a23064a29141cc8f1b03da470c46e868f236e29343498a0511861a1c1fc83f51d4e0c24012802302b20544392849101f616c41bc8885044e21141734f1b801a003c8018a07064a29141908a2318e228a41cc91b7149a45b446e8693140a1a3c461868702fa237c20881990d360c2402e8a2114aa471478d4c3d827230f409e51c5946600642e5810517ea0ddc40e8cd30c45470e006800f2006281c1928a450642288c6388a29073246dc526916d0396005c46e8693140a1a3c461868702fa0fd446f84051d4e01748df8a2114aa035c8e181db026e041478dca7d0c82)) (q (ReplayFast.packedGroup 6 0x3c0068ebf0fd6286c8ff801718a6444c53951ff872646827c0c1cb1f011e0e4aa8023004e1f543c151fd8b9622f28fdca6119df248c67751f58726072c012800f001a009c50f8a21074a47d28fcc5cb0c4547d61b08a40943f196c50f51f38e6e1ce44a151ed8d0a47a62d68802a3a706d40db8900a38f092417191d2a25f035c8ef4f77876a3a9e08d8cde9adb046c3228cb293a70ed4093467f85c209220a2c1450c86049a1dec00d001e19fc5328ea7144625540e58061077a29b44e980171eee1ebc3f087c71412286c4238881140e0edc2278389044e092404682e305b644bc686880b08061a0c2ab43bda38e19fc5328029004e0ef482c476585c609221decf770f8e47a44aa81cb001a1d944628d6d07120e441de88cb122218a47be4d6d801e0184124808d05c60b6c48a8d6d101547a64aa83bb123e3b8a8e3c45b12a935b633e85568cff19fc52e8027005235b28cec3b503da125a861c31111792f5e12483908cff19fc53089d38e7e467233fd1ed0e7e19fc007800d23ea288c01480270eee20346cd91e88cff47cc007800d238e28244e9895508b6072c02e8a072186221c174873f118a2f5c53988df080a249424e83fd1222079433f8182a187003c006880d218629cc48d8e22a3ef101420f8e75149147ce007800d238e28248fa8a2310fa274c4aa8367146628ac014802714da211c4408c6d11fa070c8fb91f3089622144e4880d00f61ddc2c9872f0f1147de007800d238e28244e98029004e0b2c175878b110e316e3978c5aa3eb25540e58025004e0eac1b051f392aa0d9c5198a2b11fe325c47e81c3192147c62ee8d0ca3df079439251ed92aa21144238a6d124a47ae22d890e9eef00a40138f76a3d32f5c53951e7862e174445e51e5933226b28cec029004e46726cbc1db1b2d10962128362a3c71a0440350c3901e430c39f8a58a3c31a4c47051df8b9a1a4c2fd4d0f9266343a8eec7430f4d476e3c3861ea1d7034405a463f8c7e43aa8ecc9930425475e2c98788973b21dc5ce51d5848e474e16d8804a39b266411d51b7851e119c20150b5841242d2874c73114353bae3ea88d29d3300a401286390bba182a719c90119fe25aa70bc93f13a936ee1478402988f17945024a45826e076c3934955948a003c00680271d3225545328f1f14460c2c6238a73083e24ac478868f236e36ec7758a05144217346c88a7d0c8643a2623c00d001e25545328e3314da385c53c864f126e23340128027188e29648dec00f001a1f943e990929c2f25545328e172116296270bc95514ca385c829ca391dd7197c8de48d5926a235270bca45001a003c0138e9912aa299478f8a231c6629b470b8a5d1dd627345044eeb879a1f5449b8eea9c2f314c53089cd147a0f34663c7e72341273606b8e1692ab3a640e58025004e2554520841906c525565228e3314da3a64007800d198e28244aa8a59139a414c5395115880a373a829c029004e414c52e8d6d8f9235b2829c39913a60c2c5198029001e0064006802704620dd4223873f0eee203441188dd11be005c2098411108e221447e878f0ac6334a4e9c029004e1ebc3dd9114939b003c0068a0912aa29648298029004e41624aac3d5001e00344aa8a73083e274c4dc820d0f820e6418583470686065420b8053053a0a9413091ab1fae1ccc4e6894d007e035c2684f1b992e16ca4e9c00d001e29cc1068399061628ac00c834706863c6c51c91cd23561cd4399893d01a2274a8e8c8fd0b2219c28e6c195001a003c5398a33003220341528417137e25744088a61233324bc4774f1b87320c2c1068347068606548e4897d001e003406b80cd14f2059c78d85c92331255610687c107320c2c1ea8a33003234fc1a38343082647146cc895912fa27448e4895501ae03340b38f1b116e1d7c25484d0a39311241bb81c11201471640c8fd722a3159c46e49558732083418587c10686104c1a383d512fa45444aa917d814e059a4aac3991a7e00641858343082628cc46e881912b225c41a38955205e46924aaca39146600a4012800f0032003453c80dd0ca202ac4aa8a050d4e177c305515194720e64106830b0f820d0c2098405068e34fc0e58a3314560094011800f0032003446d91ab23663f5c39a873314f2159c49e8bdb014a0ddc40e843b176e0fec1fe8585051e07b4328808f039a054278dc30b1456006445e8d310e6624f407e80cd0169331e5228e3314da3c6c66391c8a21710448be4f4f8ac645426c3c44902020dda663c68f001e00348e680171b0e331c3eb87e32215331e0148023001e003401385370a6616c42768f4f14fa140450d8c53108e1edc52c8cc711093d3e8e28f4f0c45473e1e58a1ea38b00a4012800f001a17242e5860b14f1361e1cc830b001e003432d86410c9a28845288a4d1b0e1a6c34e8411238947361cc830b0046003c0068027060a1fa48d082790796089c5108379020a29f48e5c0290046171c3208536a3933c6c0148023004e472418287e90b8e09e476b853105c61e8412551c9801e003400b8e4514b2471e01480270fc63dde39f87749e373a64007800d14e63c6c7bb8a209be324bc6f84a35946a29327bbc00d001e29cc20f8f76a38700a401286b1235b177c3085137808204f27bbc00d001e29cc4988f76a20f035c51980191b1617f40cc8567137b) (q (ReplayFast.packedGroup 6 0xedc514873123560094536880d0396314c6b88a61140e113c1a68061051e21841ad91e3080501864aa800d001e008c1d58a23076628241de8a590e3635c4503844f028a29f43bd81cb049201841c1c12307210d6e4aa844f051e218417e82e711620e0c6a5406192aa003400780230756288c1d98a09077a29641db8a290e3635c4503844f0e6246ac0a28a7d004a29b41da8a210ef6072c124808f0722161407d806123a604dc06b8a44869b2554006800f00460eac51183b314120ef452c83b714521c6c39891ab004a29b4629893914c100964aa845b077a2964007800d004a29cc40791fa804b246c0124145877a2964007800d004625541db8a290e620eac511871b076628248d5820d0f660ed45108615028a29b41ad834d14090d6e4aa845b077a2964007800d06b61bdc72d891114e6248c866435b92aa116c007800d14120ef452c87310396049c1c882270eca1e2c12c890f1106248c530434d92aa116c1de8a590e62174c69888bd06220d6c310810306990d6e4aa845b0d9239621a6c77b12aa072c5198a2b0032188430f80fb1fe20e4415e8248828b0ef452c800f001a008c4aa83ab14460ed45108a33145600640a2890111fa0b3c1a68a050ba6331c698861f020603fc7f8434d877a2964007800d004625541db8a290756288c1da8a210766282410687310e3646ac852814521c215a4519801900c2042c08191d30c4a373409b84ef09a2034c8c24145801e00340118955076e0eac38d83b3076a288436a86cd0dae2814030c3bd14b2003c0068a290e62288c50491ab041a1ecc4aa8367146628ac014810b00c21e2c47f822f19210186423806082170ef452c800f001a0a9469f834b14e6035c8fa4061946628ac4298bb713e20ef452c820d21c215a400c8fe91042017e20980d3069500a647c800f001a28a41de8a590f6628245118a33145600640878da120663fa447f4025877a29641068ded101a47dc477402392aa072c0128a6d08b60e2c1c48023124a243c48881d50ec9008e0e58955004a29b422d838b001a008c532891f1e563bec5ce4023877a2964007800d039625540128a6d08b63afc50d91a3002e1ec43988389044e0e2c08588d91d5a13b43c58845077a29643d98955047e017c0148023001e0184006887d069a210c53c891503aa023c7ed86f90a5e19547be4025877a2964085800f001a009475187e90fae424a013cc53002d009608583bd14b21c6c4aa81cb00be003c0068a0907b2005c6298a5d004a29947c091bd144635c4503844f19be0e241228307126e0512012c00f001a28241de8a5907b2005c3df810b101e1c6c0e58a33004a00640138e4511be10140cc835b144634fc8e291ab1fae015445c873313ae46cc26843d9801e0034504810b0e360ef452c895503960f648de87cf1452286c3988f81144635c48d58a07101a113c1c4824905c60b5449c85c711610f6650f871b077a29644aa81cb001e00341ec8a07089e337c1c48227096228a43e088551446083412c82e9239624e409381e5093d21560e58025004e10641ad44b18cb223521ecc10b077a296438d8d711f022902085c71b077a2964011800f001a29cc7b78a23146a29b44ce9113143e288442a8a49061a3a8c50484b1041a042c1ec83470c9a035c5264ea3877a29644aa8023001e0034013827b2342090c1138ea3002d215651a8a6d143e255466f8a2d039a2152751cd1f1435267651a899d14d9291653c863b1d4528d64aa81cb08b6396c8ff81d507152676498871b143e0ef452c800d001e3dbc51189550396215422c81e50712126c24f8405083e09a4524904114112156007800d14420ef452c8f6f14461c6c4aa88550c9a19045268a51024e172c06b8cdf0bfa29241869027068d2156498800f001a28847b78a230e3625540e58025240228d41c580fb024e267452680d710aa291251ac931001a003c7b78a2312aa115c04785bb0e461aec51a52018d9233b44aa81cb0052008c006838b0712049c31586e50a5e023c38682d5093d47fe4aa81cb08b6396c48d8389121e0b8c8ff51f5a38629e28e7c6930bf1331e2e98cc6a1430e241c68459024d051600688d7093e071c0a2505394560064188830f127907de006800f14e6101420b88ef123607da7edc95500be02342cf859b122a201c2328290998f1b34310431d8be622f405481f306390d361de8a590e6225540068227047e1e2c68f884514da245436481d5069a023c37c8f7c973b3df44884a3d8c9e2f9a4fac6cd12011e0e48b89108e3700340078b9d14f21c6c51483931f02288c1d18a3d074a28e432891ce8e370e4c4aa800f001a3e04511871b14420e8451e8783198e286c00b86a1077a2964007800d1256247c5398c5314d91c6e4aa802500463f6c32b81590e3627d25cec00d001e0e4c8fa8a651f02288c4aa81cb20a629b422d891f07162e7451083a1147a48040ea8910973b25541c981cb08b60e2448f90a12402243c3b2cb9d0ec948064aa83930396116c1c4891f047e244448791ff8b5a023a829d1ff001a003c1c991f514ca3e04511895500ba113c22b845914920604047905314e6394c347869319ca2812829c00d001e0e4c7c08a231256233c3f59052a3ff0034007839323ea29947c08a2323fe414e50483a120a547fe4aa91f514ca0e4c0e583bd14b2) (ReplayFast.packedGroup 6 0x3aee010801f0ec53ace8f3831512853ac63a78d769a6b11045df8375108a34d2755c0e901e2060a751c5df215a35fa74cc0c31ef9397e55880130022288272cc8c32141389e29b8ff70a6502f605e80f69c2f0d8405e8bc69b2f101421d809f0136107c238845b15822af474f8e7506ea0804106822704ea2ad26b5c4a5229500360068eba9ac300347f54d4b801a41ca4b3c00d12cd350e00690489847003461146c3801a1b0a697c00d1ac1176e00685da8d6f003435b46b5801a1ad2682c00d20953386006907c810b00340424cbb801a3e5a041c00d010500de0068036810f00340434039801a00e263cc00d1f1900ee006803a989300347a64c2f801a3e8a60ec00d1a0930660068eb297cb00346a14be1801a3ac25ebc00d1d952f360068f3a978f00347554b9d801a34ba544c00d197529b60068c7894cb00346b54a61801a306252ec00d183901a6006806894b300345f04a51801a2f1a526c00d17c929160d681a107fd1b168648dbc886f003452c8a0d007200ec46084370f52286c530865314521ecc522880d006a29345288a5d0a6110de5308653001a29843628a451186280c21b88f10a4618440d48bc6886f28a452c8a0d148a227421b801694c300345228a03178e003452288c30d8a182452c84c90c1a2834406803b006a03c40d48a2311e2297429a87af0eb63f5c3988a090fae286a52eca59141a29144518017125210dc5144a599056291251ac6cd11f910de00688c3007628d43628a45101a230401c84371446193430484c90eb63f5c3988a0914361f5c3d44a51801a230401c803b0992148c3ad87a921d129360068a030d851b160068a4514061b12522c6bb11da291447a4a498ae2155a51ac00d118200e401d87af0f6e28d2522c00d085e11dc243841f1ea529060cf818094730aa41484a1f801a287a51ac7a9143528ae4988a2a946710dc47a4a2d83461272515c42f086e23ba4f8c3991c4d26761df8e5e92eb16244ba4437801a280c5e38437104a005c4158833101a27c4478891b1339287e42288471e9a286a4f8c00d140620cc758499d801a10dc5128083007200dc042899d145230bc1e1892b11e2069c0d5849b06be0c84237499d801a00e401b899d14ea0c7c1d5838c933b003450687bd007200ec4ce8a07177e21144238f2d1435267621b8321133a0efc110836303560674478847d19c126760068321086e283401c803506be34e40d5819d040208844788ce1184a120450d87d704f90f6600683d892ab133c2668bcc910722e405488fd11fe1e243c584a503f20b2c70b4855801a00e401d87af0f66286c3d3c74310b61e9a3f3cc450a7f13bc25ac53f09691c6e39883bd06b61a8438d47658c46164c310435b984a2a241ad471ba0162edc12c829f17b51a8611790750f1517d63108d97026d0f664988fc2877b082c1adc205179d0d361d9844f1e0507de0068039006e0c24185830d14ea39bc50341cb840e0c3c1a3414588b6023e1d9838e80bb19646f740298fce235a011c9370d4100663a1887106fd00364aa8023001a0ed451c400d92aa008c00683ab1481003e48b890e801b003c006802914f200641de8a59041e2554011871b001e00341db83b3145228243e09033140e017469f8a7280bb255422781cb00ba00348e1841f145a060c0e681c50722089c12c82e905da441424e4061839a049a012c8930e510066006800f077a29644aa802514ba008c38d8a2b00320edc1d98a2914121f04106808f06960d0c73a88b91176281c3ae875f101a01844078a610e86216c3e7909b0f4a29441138fb902620972030c00f001a29cc20f8060811f1c6c007800d004625541de8a5907662824106802914f2009452e81cb011e0d1c06980cd028a17245f74145801e00340118955076e28a41de8a59076628243e0832d028a0d3440688bd001a003c5398405077a296451580190e6a1ccc4a389bf233207da1a6c00d001e29cc8e18a05077a29641068955039628cc51580191fae1d7439787350e66251c4a189bf12b2105c2b3855b118a19bc33485dd07b61b2452889f520bd051638d800f001a008c4aa83b714520ef452c83b314121f04106802514ba28cc51580191ae2281c22781450eba1cd439991c5179d0516006800f077a29646b88a07080a072c40688db101e29841fe83fb10b61d0c0ad828f100614e43378a0502fa17d2047c405001e00340118955076e28a41de8a59076628243e0820d004a29740e58a33003222e445d830d0eba1d7c503880d0ad2113c03088db101e104c53083fd07f6366442d874302b60a3c82984a70cde3e3c50284ff02fa023a030c00f001a31245394029877a2964011871b12aa003c00680d7076e0ecc5148a090f8208341a3834b117222ec186875d0bf60a9446d9106804b0ef452c87310ef6008c38d895503960174007800d076e0eac1da83b31452288c5108a092356051453e802500c228140148a07089e0d340c18a2d07fa29cc20288e10d1e1a4c74c8a78869b25540e5808902462f5a014ca6d1082003c0068a091446043c014810b8da62402030c00f001a008c4aa83b714520eac51183b514420ef452c83b314120834398871b2356042c030800f001a29cc8e18a4d01ae0d1c1a588bb061a441a030c00d001e051453e85e50e36008c4aa83ab14460ecc50483bd14b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44243ae875f15b220342648dc18fd214c46e088ae9bcb1c1c45f807f00fa020406580b901d21a1c56291df1f9534a638388c1117e01fc03e80811a5233c456280cb0172477c6f24e4f95a21e4c56e874315aa1d1c50180a3118222fc397807f00fa016404090f9044a393c407881910362b648748ab504920e8c6b8820d0ebe1a842648f3922961294266878d158a08c43088abd016e0e328a5ca3101222564538914b0456250a79cc4131e720d2a8a5ca71012228c44ac8d991286267c1879111850a07fa874c09f01361fa413f4e4f8e862b543a38a0301461c1c45f872f14e2027c04d809100fe01f4518808111ba1d743ad8ded041e081c2648567156a09d4113878d094a24f46cc869d0d322b147e5861101721a1a6ffcad10f262b743d98e0e8e0f1d0c3834dfb91820ecc1c547078f26027c56e8dfb15ca37fc39f8ad115aa314c56c80a10d9223f442287b3120234ec72787071161393e21d88c10e5e29c40488a31101a1fdc46e88df0eb61d7420281990542159c1fd8fe7158137fe6fd8ae5013a1d0c39f8ad515a2314c7658ad89bf723646fd8dff1c9e37ec40688dd20e63a3e3268ac49bff016402d873f108537ee6fd8dff15b2028404f885d124622c26ffc8bf1d1e18245628dff20e701fc03e80810d261b847e54e8fa22201fc03e8081101e2374370864d20e63f2a6ffc73f1c8a2b426fdc4bd099222fc397805b0e7e2b446eb8dff15b237ec3d787e90a462ad4306875f041a2ae40748a029c9f24844734dff8f262b74264872f0f7a391a6fdc0a1013e22bc48288b49b2b1a4c46e47938cb21d0c39f8ad11bf62b643c98ad5123e2b946298d949bf724d43c94dd7897a13aa6e4ce8f11f936564958ae09a0705fc34547938e7e2b44040807f00fa23344688e4f0f262b84476880d0e860f0c87c8ad50fd6452a3c9c79315ca340c56c8ad118a6383a3c9c8cd1bf61cfc4688dd715a21e4c8748ae111a20e4c6ff8d711582027c04e8d948f2743a457088d1119a01fc03e80811b92243c3c9873f15aa2b4440783c321f20f348a5cded1569444639f8ad0a1d3393c47888d111da1fbc238890e9c630c2c1868e311579301e0618c06a0e71a4c5624de58d0e3f2a6ecc30f2221364e223884f12050b46223884f05d608b41684c618bc242c2626c4c90ee11e760ac8157016e04b20a8cdd915aa29c4050809b146231345688e771d0a364c3d787d70f9e2ad456c81510c4a188447e84ed116e175c2ea884d0a5e13d426489db0ebe081449f41519bb22b546268d930fae2ad404e809b01f605441c983a71bc9054607d8ad50f9e2b643eb8ab50f5e39dc7428ad114e2028404e809b012201fc03e8a3101023184558815101961e7455e8109020e41cc2648d6b0a5e13b430f85cb11fa2b14427884d01de2edc87c81cb127d41ce065807f00fa020487485fd158a03bc83990f88f3b026c04e81510196055c3eb8ab50f5e028403f807d01021e741d7852f21f21324839c20d220d318607d8ad50f9e2b643eb8ab50f5e39dc7428ad10142026c02d8105020603fc55e879d0a5e13248a590e909d6187c2518ad50e8629c40488a3111fa2404422884d0f5a089c839479d8f3a13ec6308ced0721452e3e78ad90fae2ad43d784c909b223f43a18a71012228c4427884d176e425c501875f041a3d8455c50e994e2024451888b70baa23f43af884f109a08145dc4d939bb2313473b8e8515a22b5453880a1013e026c0488a3100b614d429b84ed096e13242758d930c3e189445b88bb0bae175407d88fd1202211421d82cf037e43a45588f9f157a31841c88243156a1f043ad875f101a0814457893f15b221345db50e9813a026c03f807d010205440ab80cb01de43e41a3820d07962ad2742c0a1013a1b243924d93813a026c1c98d931562055c0ac80b7140531366ec8ad50142026c3e48c4d0a6a14dc56284ed0992172c050809d0c3e1b24392868f0bf1376630a80a1013646148a590e91bb22b142e5861f09da14d43ed8d3d15b137663bd86151d0a1f6c2738ad91bb2211c8c5514b8c2a452c8c2c77b0142026c04087af2209452e03e807f01021b347e5809d0d92028439286a7158a172c3558ae10d1e1b5436b8a71012228c42fc84c91bb217ec46e88e1032a15a41528bdb176e214c3c782cb11fd43a656890e911cd444e077860ca20f1d7c45c8346a20b14d47c48536a1d324c449c8ae118a62b6286ac07b133608e2864cd1f0fd22b62856c82d09be200c2d584c6a143113c849819d1785424e1d5835ea0fb0c14456461b9176186a839c4f513b6277c49f894b040a0b0412c505f871a19fc1c55053802a03d2820c36106ba06a4820504b86420d74824c421084601a2820c2b900d1409e1948a7488cf119c43a8914a0430a3c1fd82e510093fde16091889fd723744708815081e36627f4d18b0c3e189442888b70baa175c86a4fdb85460ce402a88bd14261d3c40f4fc38bda17ac53a4fb98b0206b40344fb18bb240827d1c19b03053e5e18c88bc9f033e043608be1173a109c4774f8d8ce219a40dd818d1f613e0647888ed08522e727bec5c70c9a1c8a7b7c7d11ea709043d24f4d8816104422589b31b313cee43c8cd89df72af4008801314e914ee191874318920c7c190853b0aea12e425f87a30f5a091c72e87d110853b2e2e389390e59) (ReplayFast.packedGroup 6 0x1ec07f895e84db0a1c61887ef15b2172c3c98ae10d1e29c4050809f012228c42fd85f911ba09b44068ad5116a22c43d78e49108a220c45e47ef9a521fbc55c4d29956230c42e5879315c23724675828714e2028404e809114623644885868f0d3a1a6c5ed8729176e1b2442788fc8fdf2ac461885cb0f262b843f78add1b9233ac14380a1013a34a436487290d1e09b446e88e115aa205415288e9108e1edc6cb4d29813e02744808bf508762af41d5849e84db1dec136868f1cee23742fc87c91a511fbe3f78287850e38e2560c5eb11890a1e5588287073e35ec55e42878f262b846a0869b0d3a30c42e58ab11af62af414388db020a1d9453880911272249456c8ae51b922b0414e8df512ca252c4ad895113da262c2d981dd111a04ec3e180409beb213c76a4ac194e20244518805517b627b45db85b3109e3fdc4444287820a188c5fa879315c2024451888df12720a1c56c881d17f2205c669428786262b041858ab9062a04143b2879315c229c40488a311272249456c8ae5101e205c6e48ad112ba2f6c77b89a7176e2ad414382d09b83252c50086da9af71e4c5708d410d361a7461885cb156229c40488a311272249456c8ae519d635ec6e0884f1b922edc74d8bdb13d2205c78d88df1bbf0a744464dc982061b5c3104dc18f262b8447e86d71b2e36de40b88df1b630a744434d9794e20244518805517b627b45db8f1b1fee222a6c6c3b31d7d35ee04f809b0f5e1edc3e18d7a9aab165c8534bff8bda2ffa6a0ce571862172c558879315c209b40488a310bf617e447088dd01aa13242b482a5101a203c02a8ad113ae1dc44928ae50f5e2b4426987c9095612946fa4d298992355261cc80f1b2930c6558814915921e4c5708a7101420274048807f00fa28c404086410e4a1b2437386dd15ca3f2c34985cd0bf603542fc91e111ba135433488fd1202156c15281bb0b2243da5d5c5890b2e22123c9c9310f2528ce2aa86848f27239c3f78add1872239c3c98e651d2623c46ef8ad111ce3a3c2e580a1013a3a4c39486c911ce188447884050b9629c40488a310cb62ac407f80d71b2217f41a581cb099a2554106893f0326253c89b479390561e4a501c7cb17551fbe32c88e68f273a4c47647078142027439286dd02a22b22136ce0f04da2b9439f8ad10f262b743838ae11d2601fc03e80811862246c47688f11a821fbc6cb90f884db09b43838ae11d2637246948ad88d8b0d8405b8bc684db09b43838ae11d261904742467f8c8218c2136c0810ef6130c39f8db1158a2b242e5805b1bae1c1c5708e93117e028404d807f00fa14c4297826d01f61884364867f0e8e280c7e580bf0d0d19fe6d88ac50b961884364870715c23a4c050809d198e2b9448c87288987130c285426d8e7e2b443bd870715c2230413683930d8a0e341c582270cfe1fa456c8d1f1c522b92362c3930f262b743838ae11d26027404d8abd073e0e645588ab9029e10bc3a380e1146509b6564870715c23a4c13686c5101a23d46ef870715c23a4c40688f5080a363473a8db69b1b1cfc5688db1158a172c3ac85fd01ae3632362c73f15a21e4c56e87b31b622b14564877b11821cbc538809100fe01f451880810eb630943a38a03014637041c88abd1bfe43e43628955061617dc0cc83449bff1dec3838ae10e7e3a4c3c9809f013a10bc6a08497125e0efc3f64dc18e7e1d1c50180a304021e4c564870715c23a4c6e08ab91bfe1fb44128e3191da11dc47a4dff813e026c1df82749b8336c4562873f15a229c40488a310d8a25542fb81991c620d12136c73f15a21dec460807f044e0924125826d21920e2c22d8ae49b631e4c56e873f15a21c1c5708e93118222fc39780a1013601fc03e80811b62132425e864d0c1a032c3a18ad514061ecc05b80e301d22ac487c83a50eb61d7c406820d11ea2ad42028345061a0c2c5608abd1b8214d461a8ac902a22b942328de5872209b41c54dc18e7e2b44040807f00fa22fc3838ae11d2619343068db1097a280c07490f90e5e1e4c56e874315aa1ecc264875f041a2ad402c8225013e026c276850f1d5a089c13c4d979b2e243a6d8c70715c23a4c45f8d9f8c9a1822694c8251b611c1e39f879315ba1c1c0a48d9f1a522b1434785cb15aa2b443d9805b0bf2375c050809b0c2a02043a3850b0a5e196c5588d8b157217ec06588c100b2238446e84050eb20d8c6e082209b3f1dec39e8e769a531c1c02bc6a700ad2b360bf84008e0f1c1c04e80a10e4a1cfc383807f00fa01640408ad11bfe1d0c3a38ad51406028c69483931bca43e41128d9f0c9a2b148448fdb1592192455880d723be3f2c7278ac1061a2b327edcd3f218a035c7ed50898d36206446e4fdb9a7e431406c85cb14e202445188fdb099a25546e0908915693f6e06c872f012228c43ad875f101e3f6a862c5cb14e2024451881cb1b7a17f434e869b218943a634b88dc9b3f2b443a18ad51bfe1cbc050809f013613243ad875f0a462034407820d15b22ad46cf88ae9bcb37fc326874714062b446f28d290e0e230445f80a1013e01fc03e805901022b141df822106c610148f08fcb0d0a1fd43fd848711be22c44078ad89c9f22fc5ff4dc18e5e028404f809b22121d7456c880d1b8134a6568874315aa1d1c50188c10e5e028404f809b1c9e34a46f283610402)) (q (ReplayFast.packedGroup 6 0x15c5284a4d80ae2932938c2a5228149be2e785d1177549b63d9820f184a0a941a1526b8f9e219427f91dca4d32dec4fa8b9aa4cf015c6828011002600ec8ee52658e621ecc3ad526380ae1acc3578068a4c317842f18036a4bf0ad4112525d8772400292dc057002628a292cc57f0b02184292bc05704363ae43ba857f208149563158f8aa4a722e41bc525180ae1b9c787890d08d2306c31686350bd20492750c9331d41412602b9048a49f0ae415b83649ee303ac1e08f70a49b015c5288804a49718b431b8649024900964488024a493015c0098a08a193015c1c687a921921e9256cc5a70bca1a3456c86850342468a923c0b702493cfe0eb8f3ea48b23043d48f7505c6091a921c64d0c19490602b86b90d7a01a291fc3bf0441336643a8cd8a47b202440182df052148ee02b80110026281a91cc807246f0b74148523580ae24ac35a521b80ae139c85c87710eea3d8c2c082b700d12f9e1e68eeb164a2f9c5968029164e23444c8892b243500a61e68935005148ce2d184bf0aad48c602b854d00d21ab40b8868698831f5c620522f82420e42916c329144548ae00a8126a45321e448a51a3839a468a913c68d244b0fdc404522385ca0b7440252218f662c9290fc4fd0c5942b63f490aca43b15bc2bd8802a4372c8c6298b2aa4330c1476b5217873e2c6290ac93920f9484e1188235042148460f6872aa2fb19bc33481bd22f9483e434890ca41b1fa445a520b88be117487c520986061282903c3131179481602b88ad11560c0c2e28be114da23da08fc11f0105480e0e980c8a4031104189837ca3ff044404151fb98a62c9a8fbc0570e1a07ac5e688b0999308fc66451f58c8618b28f1c2450f49472e2d48d12a3871b5c48081bf0c4d164648088fd0cd20b3c2c88d84a027015c3f285c70cb2235439183cf079a01148098535096e35ba8decb1b06262c628dccb4d16922c145688b4a9ed73dac58151b3969a203c5a451a3817e06028d0c05712224324486519980ae00444b34e558e6239528c9c11501f205628c4c1190c61461611f8388a2970754853506788d6419a884c6f919a943f602b8013002229ca87bc5330a6a15dc27550c983a6306a862c04304fd42b6021827ca14f0b8c6825089824618c2682c0571a0941ce02b86fb1f4e004477d8039006e0e427a4c7b51e9134d61898d34821f0cb40874881849a22024d8c8f913613fbe3a38fee9ebf0c9c7af502b80ae06740344e1d81323872759c8b91d653d362098f4c821f0934087488191f222021dec01f0779255600f8954a03f1eec7004ff180663fc24d8c32d1361405e00f902aa01700c48054fef8a8642b204fc4bd013d3f6e52d90169f7712cc7dd4f938b5a3e4a617c8bf185d3dbe3da90fc9eaf219c7b74975813225d24eac03313a93c6e4368f2c9d270ecc8dc4d65894e35920fec29903f93a3e3a08fee9d0b0b6c1484a55817e295273bc5330b3a14da732c0570022004c50d4ca7994e395a030c0bf00c1395e02b801100263122689c0571a25393e20f88f09c93080426487789c730c7c1d5845b071138a6113831f075609ac1c44e0f88823eaa6ffc40513e137ce0668346898b13142ab4de1863e046c1d7838c9b570c7c362905e9b5300540c04d9797b625d26c9c0d7072e0d12632c7e118c935ee07783c506c1350634788dc9a53086c644c3bf06b9319632b8c3187a2234a604c32911892b96150829d04b12b863e487a495bb089c6444ad98bca319256ac3c50caa03bc70f4ad1901e37b2564c455121d2b160828abd86160de255cc31f17dd2ad639a81ef0eb92ac622d8cc894e3032c202835e94631724462495f93ae13423c9c85311fe0b2c04847078616099a079c01501e502861858e04813b0c2c8c9409b84420d72048c7310f1502061928daa80ff101403ec20106b9016e4098d9880b3089413f4057812238e40488e5700fe2b143268057013a0284392895f010201f457287070dfa177485c8ad10f262b84364809b00b2016c43e8c5310862b542808f7911fa155c6f9495f924a0242473c80d1811052634c869717b5027e2708f56812301fc562864d11cd015e03f8057158901fe048809f0142027403f807d0102172c2e68ac902923f2c32286dd0e49024604f865b012120fe4808539837e18820a8c84504d502464af853915ca027c3c98ae10142027404d807f00fa0204473893712722b7456c81511592052441f87250e0e2af43648fcb0d2617ec065815914e2024403f807d146202041c983c121f20c2c8e488e1221619a447e8d930826407a4afc79315c21a6c46e879315c21a6c04f88150ad22b6449c88e70c8a370c56447ef8d3a238229cc925013e196c47342878cd2237429c826d901a200a04fc79315c20a1c04f8ae504da1b24050809d0e521a3c5d48abd1862172c55885f91b222ae43f78623094a17ec06a80911462238446e8569054a01546d489d7062a220e6d684d28fdf03ec0828d2d157909b604f8ae5050e30c42e58ab1014202745fa8621157a03ec3f787290d1e09b23f7c09f15ca2ac4618879315c241cc136cd911bc1027e1438c310b962ac43c98ae114e2028404f809d012228c43f78ad904da1ca4364890111fa211416788b1116620343d787cf1c921fa43ed8ad5156a2b4445e8ceb0eba43f46f688dd1b922fd4310820520ae) (ReplayFast.packedGroup 6 0x4d1699a85230c194c869bd93410bbe132417282dd05ae488c9bb8bb50e5e1d0c2a680850a46149428f860d266a03a40738d7f00d21b2422e93210fd6088c15d8937269d4c8616b82e105ca10ec3d79339268a1fb413a820126414d0e5c18b99172e4d0c5c5532192024c829becb37073e2bd29bdcd81266e4ddc7a893510d0a3e4c2d68dd72473019c91c4f519b023d44009868b09d622fc9bcc06724794dde1728fa924714dd66578a24a6e72404512537180221694681c5ed1a054dbe480933b96a62d04189933aa67b2d3c5cc933d16254dae9b58b50a2db11f48b6536d96a22e6c9b5cb1511022caa9b4d29706c54d9e5a289b1163d430618f86c5071928de8608a36a6cb4cac5a28bf515d94d8e18f8360a6bb18e49ae536196820e64596535f875633c29aec6311cce4664090850300754d6e6cd8b26a6b302fc093535784460aea9aac011002d4d4e18f8caaa6a317ac2f680869ea3004c0088f5109d54d3e23a872ca69b24bc458534b833e468a9a2c47d26894cd605c9334a69317ac2f68084a68f23449a2c47b0e594d0e6298b90a683075c0e78d7ea67f07ac034533d91022ca299dcb1717322cb41d18b17171e2fdc5a05339927222c299bc1d7039e1a2299ac19d030147a62d291e899ef0c3467b533396ba172c5b5533194da23d2997d297265b0eac1ae532b968a172c5a153298302066c291851f0e494c9e37a8688a64b11f423c88b0a6470f0480d53218ebe2e1a4f0cb85171a2c544f08b2aa63f2c5c5c38b8f15a22cb298ec30b06e94c6e1858bf6a63349e485c4a1f943e211c3a18a1a9fcb158c86b4c4b989622f42238fe4804f009c506531780d2153465d5315839a02fc0965313971a1a4c5ba531180ca019c21c530f92724842986c7b3012128ce2f58a32a61710f421f8bb6a613086c1df8364a60f1ba437292d292df24e44b753058aee15f43965303901e1d72980c2f925ff115c24f52fd860a1f4413e4435886a20f447744258642109297dd2ad06c53b7676e8610a5f3217c4309198a5ef370c2fc85cd16c94bd60349297253d4bce2be9296a5d7171c66e52e78c9a1e52970c31b11794b464628323007549ee39e87a30f5a1f2c12352298fae1d0c4368d14a3d7085c1b2463f81de18fa839c73d0f961e927ecc15d1fb13e9e170824692cf1cf493d47958e7a1f2490d43838f2a1bec37c8967121224141c190731182395a1c1c6fb0df23e9c122838311824b9c3d64383848a0e0a7d3c32700220914917496790da47aa3cac9670f2a2ea24b3d2d112ce11ac23692be92cf4b4419389150f4248ba3cac795122a48a497092e70c6e3e9c483c8c300720e423cac46b08da241c95f8795010e1d1497583870f591e564b38794a5e3046c977c3b5071d003e435800ea43f18ec90f52ed847e0e3a641c7d719054bae00985031f4d4ba608b838ea5cf141c01d52e1824621da1c1c383072248bc43b92b525c200da1c1c46d07054b9685387a894071cf450152e3824611641c852e18a0e1eb296fc3b325394b7622783fca5b743246c652d982464b2296bc2d711614b560eb85ad05ca4b4e008801314494b4609085e90c6d4b2e965838ca59f103c5ec52cd88b2344c18f83ab08ae46641c652cb8f5a4b26438886f23314b1e432886723314b164c98958a587218c4918912a5830c7c1d68ebea57f141c28480110075499e009801114f91e569338e570f2a22fc31b52bd8f862c3a95dc0450a694ae618f83ad23094ade03484e90c114ad63a28036978f2f1c07a806304414ace3d28245194d4ac61578306a55f1944920860c90ef21dc43c91989f4f3e9c2f38636a4631b8c9184c638796318a956c32314494aae16a8306a553160449592a9093a069c03482ad07fe0fec0e283290d56060a954c581056601a452282d3104a0c1a953c3cd0932126c17f81a700d14a961488806a5470ed466f52a19d4a243c4349198a53f03ac1af529d84860e3294dc65b063e378408d90011d52357468952998d2619ba453c8a7113a0aea94bc42d085601a2949d2930d0d4a562ef8d7f25271a140bb854d00d14a462f585ed14354a3e48c8f0ea51b0eb418f9040a51700e472c52898f8622121f1c3e707c60c6418d840f081a2f3a943c6bd17994a1647888ed1076358286fc92b0d8505267e0814921be4a0e42686d111f9437e222917f21be3a6c7f541499f8245fc4808cff0da63a6c5db81491fd54a06022852ea4ff246c361527d883a106c034527b8f92329a214c429084e01a293cc5dd0bc6178453e4eab9d560d8a7c0c92d1f0149de22783889b0b23fc67f8d84a4eb49d43a38a08a4eb200c40482df10be4922939d273161a1eec5bf52738f661f045874fb9970a1f0458a405780ae3ee2820c0572081412e02b904a9f03015c7c043d980ae0f62006c0570019358602b8d609a97015c6a5496780ae259a6a1c0571a85308e02b8c228d87015c3614c0380ae300a627c057189d34be02b8d2e8bb7015c2ed46b780ae1ada35ac0570d69338602b8ce09977015c65d401180ae0042009c05700253e9e02b8fa69833015c60c4be580ae2f925f0c05717c12f5e02b8bd6979b015c5e64b9d80ae2e72544c057151135ce02b8d7294db015c5364a6580ae2992530c05714c1297602b8a5c808b015c0224c1b80ae306a034c05700d1296602b8a5894a3))) (q (q (ReplayFast.packedGroup 6 0x1a1c06486c901f623f43108b70a7bf4ffc15593dea7ff2014042887a93a717b4483c8c3279a274c48353fd8dc647ba9fbc3df037605a214fc88b053e221286ec3e521ba0f8276dc19f1db541b61f5906ca7e30bd43b386870a46147c392819b018a2312516c1a914594f7e042829084234b1410853d38bfa065c2fc53b386262cf29bcc1071fe10bd61ec82f4a6cb2dc45b18b41217a2bfa7a8d365165d3bfe05b803685eb0bd445f85df26f11e5e1df836085eb4ef417a86e30d0e148c28f8efe85eb3d449fb93bd07d613243d793fd0d921b7c36e87970fda009c29193d3118202149ef84e30c1a4f4407387fb100201a417a82e7047e4eca9efc6c90992360434593df27654f4e01393bd09924f846c080270c1a4fc49f0854d100a0a2c9e953e190060b7c4044797a7ee4ff436f8f51277a0fac9f087d70a46138c9ff8011233248ec9699375136211045118a75063e1e5a9ffc74310e2201414593d30c194ff69de8685269e36029fdc399074a2baa9fccb49177e2cda9fbd3bd0dc21a1434385230a3e360439281c5269d4ece9d9916127eb4fcc4238b3b1f062d329f9cb4b1f062ce2013c011004d4fc642293b391fa45865c391612765009e87e8e65004e4b4a9f7cb3b164e0e641a253ed802243f47328a0d002e203c93253eb96de2d845958cd115f94fa6044887aa7cf2d347298b26a7cb0c9c04153e3901e366a295c52b0e862f446e886f7120a3c6c40282db1cad4f863a1937989d636049bc53df847e0e241c883b926b14f7610b835ca7b72cdc6298b3aa7b30c4c8fe4f51a77a3d4429193cf83ca3b2a99fc40b07c93d469e7933f108a218442f92d31ea232fc9a7533f8a3e148c9ec84e312723b2c2da933ea7b313ac6c08067100e0a4417e9338a7af05ec04153d584624c329e9c0690522039c04253d18d0a4f2434553cf90ba0fac8dec923121d3a7e74f91bca79b00dc1c553cb88822cc29e4c1d126691e5e462879707214f1e5a88441167d4f16291851f0e454f0e1068b2aa7831ac46b753bf85fa22c29dec6a71add4eee1e1835ea6f71b7c2d74ccd8642088a1f5cccd26f60faa9dcc2dd05ae0aea9bdc4bd097217ac4049223176a0fdc34681d726f54ede59b839916454ed614688088cf32d8c6e18b7087d70fac3538678a7672e1c5ca8e4717354dde462832918f1489e3b388c48f572dbc5958b3f0e0e2bf237ac6f510e61eaa7c9c6f104e535fe1908d7e8cf30fac6668d6f0ece1f243ed8f930cf12426911828d100a20242a9887a8cf335bc48485ed0cf2488c401808710f5242691193ab1212154c9134909a446242299dc1d323313e4e22a8ccd87d64ddc3b392231f261f7c6664f939c963e4c0eb8012999b33349bb876724460fac99d867910061f243ed935110f54cee1f586a707d6148c66693770ece488c347843b0992143c3e487e30fb64eac9d9846f03a618d49d1933b2732370c9b353b384e63a049d8d3991b864ebe9b38b70a75719d440185ad10f533369bb876707d64eac66653ad923e342a9d5c6751216200a666d3770eda1d9c1f5857d0d1e132472586ad0d4e148c28f8ccd0b9217b42fc8a78999b4eac22d845f244633329d5d211252e11ec1ae8365064603d2666c8c50656031466680109c9717ac72553a9a4ce4e9e6e18a78a74b0e745fb53a3918a0c8c0414e4b802a155472553a1962e2cb48a68afea73f1ab4034539d96c2172c5b7539b864631e29cccb4316c626c458e539786c60d741d780f4a72b23845a88b61172e2cac57e830d07094e4e0d581ad06c54d060459340a7230eb49b1538f968a0414576538da52e4c229c5c2e512194e265a1932b0bf111ee23d847d0e554cbe18f932ea42324949085387875e4d8a9bdc5ad00254dde1f5937b0cea4ddc0eb86a70afa35bc6eb8f9300254dee1f586a726f54d7e18f935ea70b074c0e78083064e03229c0ca0d0e62391a9bdcd811ade00542f58e4aa2332d4459f8b8d22322c529a6d29706bd4b5e17292d6a68b4a5c8495341811a11ba725ce4b0d194cde181934ca653370c5ac52258e5611ec4684e4b8342073c0c0490990f6489440243eb87d61d9c91189090876392c99481d726e2136c9ba53299c960fac3b39223121210ec5198bff2652021c51287c90fb64c7e7328c6d002d48961f98d0c9aff41241b143eb9c9648949a0890907d635fc9b8843b09b24dd26bfc4511211229e98f8b9487d748949a085df121213245198bff252a35fc0428a0d010e019c14683eb11ea148c28f90fd1c964cdc402872f0c1a229c9c0533782a22892725c4551211229e3d78e4b0ebe203c10088a7002d4896484843b1b024cdc6819225268a4dec48585ad00264dd29c1c7e50fa621ea9bdc803100e22fc1fb868aa68b0b945da8084a44b1a1434488bf24494c860089374921324243b3922326423e4c0eb801100261b2421d86e126e54c86291851f26413b962f68ee500214ca60e780830bda1a1a990c72509061c8a751d3290d0d38c60cd8724921338c4990937b2682177c9a7890900224d1475149098d924dec484843b09b24dca484d32126f64d042ef8bc521fa4dec9a093210bbe2f140098011141a344c01d8f1b1cca1cc4264934f1216242428f852309c618349c0c01300221ebc3af875b101e005c3f48a09041a43e4078937f8b6a01a29a7c5df0d0e) (ReplayFast.packedGroup 6 0x23dca1a4e1b9d1a4f0c67783eb05ea3334264868111ea0ff4194943499df1fa467783eb05ea33349e18a2105a2101470d88c11d22340c5148a23007200dc5048a0d072208344f88a749d2323043408e909c3750b42b88f3f10ba386c4024f3fa85a1a0436494370806386e146841d00d133be3f493c3199a0bd416883eb09921ebc677872f11820fec1fe8f3f100205fc93a8a231c362832677c523199a0bd41f58cef0d9250e42b8868107fe0a3403481eb1d954dc6a1686811dca1b241f68403051a0a3c03481a927fe50bc9b853ff9436005c69e8a2487db0ca41f693fea7831b24a18868107fa0ca49e053c38fb64f0aa1ccd0310063844512543786520fb45128e11100950b6a16868aa7871d9c6668a2105ea1b849e1542f83aa03228dbc6f7065205fc8db9370999b3a3451082f509922ffc3428687084e154c0be942f199a1fa4514808527d93336a1782f514424a4c1468e8d07d61fb420d83fb1a0e333444c82baa85f0bd45109293051a1d9c402876d0d0a154c746942f0576226416c90ab10f550be17a8a2108364a4aa09c86b12464efa746c7cf0a561d0c51082f51d1a4f0c213ca2105ea4a4c21388f49d1b1f5c29587c905ea1d0c51082d109921ebc74693c38d9230249e0c01727822892746cbff1d194f0650f88fca69716a42d687aca0e332fc3915037a7862c52746ca23141a29cc00b94131411288629185df0bda17242648a2120e229e2510c5250bda172416884c914f2288c01b85fd01ae40dc51042d185ea0fac19082d1269615f4303926320923a346bf534b8a464d2a9b7c32108324c8a9a5c3eb05ea0b44836c5df0c1a03c419084e32092258c03442d185ea0fac168906d1add0b4629182d0829b0d8c0a6835c8a57143c1f5852a863b08043b142d1a85e0c7417a83eb278250dca0587d70f9e13ac2ac850f1a06351c19084c90f5e2f4429587430032499c5128803101229e401c8a090056272c4ff801714e6172c422828126de4f4c53a8ceb05a23adc9a5543594520214043808327d90c76a1784eb0ab20bd46a383eb2782340c19684c90f5e502ca1b94350fd20c729b7d3cd07220ebc9b7431d87aa198493a8a791436283401589cb13fe29cc53e87311b86172c3af869d0bfa082c4ac80551b3222f44f3831d0fce3acaa1ac2f507d64f04a178d470a3e340ca1a9428a86f05f43718688a86b1b844928722a867021ca18c80327c221eaa17c2f507d641b2a16c3f1101141b63b6832109ca412483653c1864215c46c090490eda41b61fd8e3b1afe0a3481542f585ea3cd483693c1285724ac476536fa6de049aa14c085010e020c013542798a62d22a12c2450711508e77f905ea0db508c17a8f350fa61fac3f2852320da13243d7866322c25086a10916f2371508e17a852320b950865a8941f971a2e4c8168b3ea2df26c48b78b26a83b211c3c7541b9602380458c4e3da7c23b9471e54198cba41728dcd1b916352ebe1188baea827203c7eb53898ff62312836c3eb092a0bd279ac7df05e9125648e8f3485eb0bd43e482f50fb641b424a82f50a4615f4347876d0992143c27387e328064e229d8cd3d16994e269d89389265e504c065860116c62d6c5ae902d1661504ea099368a82f07841e95415864628a2a09c323274e29f2a08c11723311ffe3ff82baa81f2d846e18b6ea817179436e8684892b0bd424a940b11e95036805878ca817139453654098712050c1c854078ca2444a9fecd0523320e3a644d29719114fc60658362a7bf179428f850f0a461b74392863503d6468c3435375969a26c459340bf817e00da647c5e5191d4dbe0ea81cd0d1142168428b62892b0bd43ed82f50f9212529a5d14917b947b607692ae9dcb154c8f64ea38516325617b82ba892b0bd427387e30a3e148c83684950ece13249fe8c95280a4fc436486dd118a0c24751832300224e649d782bd1dca433e9fa88fc9d473a8c1954ee58b96336c8fe936f0bfa373430f90cf037e501a751d2ad140e29d42209374992b125483685ed143628945038017205a3f0a4e9c0370072023a483c31f075a0d7224ac9d320da0bd43b687e309ca4cbc9b687e309ca1db4997908309ce4e643e4876707d6132424a86c90dba4ebc2e58dc30bfa4f4c34d801d0196433c4fe861f0c4203ec4838393238e0e3a483c90716a62cb42058c94920f1b2447e8845100619f434080c91436211c00b44958a3e148c9fe84e50a1e1db41f593c504e61c940f5849500d20aec1458ee5120e3a8a64acae316a62e3c5968b1709de42da4e9c2f50f92274a520c2b10871274e83689d305ea1324291850f0a3e139c3f184e5252e4ff499e8e9f27323eb464a934b275e172c8fe85fd1482230ca0293df0d0e1b249b78dcd219e187c0df832b00220af4a0393f30f0223f2a03cae3171e1ce47f853df833e0312520c767148223129a5c6dd269529063b385ed148233949ef534b8bca1a1c9a5863493a70bd43e4906d05ea148c28784e70fc6139494b939913a6500e36e827293a71f8c27292972106148c28f93fd07d613244e993af280a172c2fe80cb2805420e8418327140e26c451154058aa61b7c34254038b960fac291851f27fa274c27292970fc61d9c9ef8011238e4f84a0181750d0e03243648dd4a8070fac21c82ab100a2114a00868123464f14243838ea803)) (q (ReplayFast.packedGroup 6 0x415e39b87889c132d2c5a68b05165e3f0c423901f117238225d3c5df174d3d3614e8cd29aeb19d43ed87af0e7e1f8c9b693891e9a465c8419399136229fc51f8ab726da4dd49b38d750b96110c2228ceb22fe3a6c82b8fea9e9b1ebc3f193751c5e2d2c42388fd0d9223fc0e18f4ca36f18dc28c86309e9b4dd45a58847160a2c6c47f8abf150e291c9c483670e7e46dc9b390a5232e4e649c9880d11be2374443869b05d63d329c9c73f0eee2a4440288090aa621ec15e8c90a7134dd474f8fad22de38265438abf16962c145978847203e08c46fa91c911fa1cdc1bc878f0c3a164c7044d7591fe35d4186909c91cf366c4738c28a36f17944628327140e28cc8db93838d1e38d26bac8ff213a35d49c0c40b1b3620346f55373963a0e6459850838bca190436e8273118a13e484153718e7e3a02990c083010a0eac9fe531b8bca3a02977c3132749409e2ef80f1204d408e0cb90229bd70f7c47f82811bd547a60e091e8a5bb102c18683dea523259493ac7392039496e1d183a715d1457e117915ea3d306dc09d50598bbe1a9ca034fc3960a0e745974e2f8ed20faa33ac6750ed620b46a1882f02ee3f0c7178dffa4fa288a3fcc4010ff237fa7e1c177064241249c98401159a1fe43648dfe9c5f19d46a1882f105a1f8c0bb8c8f08cf49f456686c91bfe1fe42aa88cb0cfa10ec2334dff9a061a2c46185eb07fa10ec9b94acda5261a2446187f9080128a620d82ad07f5288e19292dc90d30bf4173468390d222c233ec329159919d60c087db0e7e1a0c33e8a1b144a17b471791e90cea488c0eb92d2943717ac8db46838d0647a433a922303ae3a32341c6830bd617b45144683a36e38bc514467d8e7e1f6c33e83211a1a17ac2f692912866005c2a68683108e41241358e3a8cfb1cfc3ed8a1b23d250c42aa86750876488c0eb93208ceb47a4a1885550cfa19d42a693712781286e39f87db0302416492d85eb0bda50cc3418553118608045118085006e286c00b887b108e201447f8a91087637941fe8dff1f85496e3ed873f24b638be194817f1e7e2ffc3468909244615342a980691c5e004292dc181236e021c042887b100a0a34913cc8f252546de2aa84c7100616aca185027a4c618427c9c4f9098d3db6343868502ee15240344f3f82fe2ffc7b68c8e9e6b323c293448d8e46123439245278e52149c39343ed95220fb410f4ee587824bd2717c1d31c5d3a461948a289d1b004492d4e2f835603226ebc39114e93336192902686ff21841bf4c8f8d524e7a504c645261d24562a9885f1005225e22792ee8ecf114448a46f58d4e1822339ce9b13520bc20ffc203061e08ac0ff45238a9e004a287cceb1fb5119e5118a75143628a4504839d26350fb615a83fe85eb1d0401b42d18bd6004c0be868c83030b4435583eb0ce60b4434785230a1e1bd417a80150bd612e434681a12346060464787cf09b21324a0783ed1c8a119a37ac2d10d4e148c168857d0de9148e3e483ea89d72d6c6e18b6887d733341f582d10afa13ac2f580150a46147c6c086730d1a1ab444b876703020714717489785a215f466683eb09d617ac33986ad1b021a3400a85230a3e375c3b3818101160714395889728611d9e168857d199a0fac37ac6ad00d236046eb93b488cf4ca45b343eb87d6136c79a43ed96ba4ccc2fc43eb87da1d9c666867305a215f41f584c90a46143c28f84db1f261bd4233868f0d5a01a49da867b1eda0ca474643ed999a19cc168857d0d1e0fac26483ed00d205dc0d68a4507fa230c194868d0aaa154c147852318f23a3604193a887db1f6c3b382d107d6136c1f64e438e32127270dcb0704622cc26d2d3b50cf6232a1f6d3b5051a19ec2a98f6d07da0ffa677c03b006e18d253ec28d044629f2666c6a705a129f6181927d0575232e93e83fe8def127446584968cef0c7c9cb46738ce612f41688675176a47a49f08845199a004c37b86770d921a3c26488fd0cf119de26c867385a20fac17a85230cea19cc34784c90cee2304194880918f20a3453e9263274d19de33b86730806489c14692631add333637786f30025325636f86e30025304e1908419078628861fd82d30931245617e849c920b3fdc14e8d9685a30b4425e84b907e11a065988da515dd14ae58e820d160d10a620d82891929109e2cf85ad11610fc62f591251dca4f8400942d18852288417a83eb05a214ac5ff86850d0e109c60983f10d024e2448a46818fca154c0429383100a1d9c677452b885250ac17a890505a210a426487af0d0214ac8db8a1b002e29cc3ef93808d030bd45108681199a340ca168cef8e8650a2666c3eb05ea10a451085a51d221f4c1f688c48d030bd42148a210ece1f1c77283ed1a190b462148a2105ea0fac47a82d117fe4a4c0428087051a341c6fe938285a3241417a842905a21a0429591b71436005c5118a730fbe28343f58ad114111a0648283eb05ea10a45108ccd0d02340c34594290e86390c40446818d020ff43e98329285133363ef8428920b1f94214ce8d14420bd41f584c9199a4f0c6778e1b08523a44681868b224a28a4042808707e2201c43d890511da4fb2214c4c9285a15c42149371236e50d270dce8d278633bc1f582f5199a132470d8e9111ea340ca1a4e1b9d1a4f0c67782f5199a28842648ee51c36340ca188803120a) (q (ReplayFast.packedGroup 6 0x4e044e487af12724a5c9c988451132217c4308e0121fa2cfc0f28db4a85b08bc4298090a85715ac3ad49c98b8e41043d7942b13914e062e3942d074e4e04557542d812e024c3d7907704be0804118932f157550ae3d78f6f0d92198487588ff278321149c9c5c71272454441485b4a2a301a40f58f34a16f0a340345041904e153472cc6a90b05272638d87931ede319c3988661139223fc4228cff1586508c2e38e5916aa1b5c5db8bdb030e2f3449c85b5191e4e4a72cc8ff108a1b2482049c995861cc4a118c6711f6070c70091710f12164c4b5807b1fe2185c4e488bd0636112a38dc81922a24992027c7af0e62508c63386c910fa42dc72c8b2b16c240dc1d1871b23561a843af884510a215a42669041009e1b5c5b74e598f5e1cc4a1193c11cb1508e01980310f194f063308f6f21d623fc4228cff0e624e9c3c98c670d9250048619041163d430e39893a71ede319c10687ef0ebe2f6c6cc8959099a276c9e08fc52186250a875c731274e1e4c63388fb038602443c480310b263a0285bcab7074639c2740d40112d539663d787930b8e1cc43648b1d0a562b0c1d191ab1ae247143af880d168642dc422893920824ce42da82e9191e3cd412c929317fe07b424782271cb2386a6f5c67516fe2c345328b851bd61ebc875872f285a1ce439b88b70cc250ac7409422a85b0af442988ff0876110c2238b49166e0c8420c8bc321420eac0be8bcd122a4ff2740d0a50b2e164c5b3878f0bca08c47408b36a8571b240e186d711fe2d9c4229040a847171c5ac8a97159e295c364896b12ca4ca44e8894300a6134c2fe80cf15ea4e0632d930ea1d719843d78a57159e2a5c5ac90eb11fe214c67f85c70d924e049948293191e24e479a93c503d62f349c9c0690a9a160a9c0c8ff108a1b248208b66a6532d6454b8acf14ae500434d932924db15a446e50eb91f6070c8b8878b0f1208bc2c989d512d6273c8468ff109de22f40548dbd203b49b42fe4deb970a2d643d78b231bd61ebc3f787390e6e22e445b872f07462a5c5678a570d9219849c088fb021e070c5a49393203a111c11782c122be2cdc3c78259010208245b3861d21d625346cc803f0d363642875c97d127a05ac87547ef88261fba9c9d0a50b262d9c3c7808104622cda9c0c3a311fe4e045fb884516922cdc49c8325089e2f5c1468f3503d64c5a80ec7391172043c0e1896b00f625944e4901d089537ae5ac83a3152e2b3c52b86c90cc24e4c47f8cff108a214c8208b670dae172c8fe896512960c3c18889e72846250c029841104121f9c6f588e0a8471b5ca0080510d36132a820c9390b8e190482087231052323a9c9c8fb03861e2c3c4822f2726164c277896a8deb177c32686f49c1b1ebc2648e0d07d541b62ef864d0d4e41b4304541f85520882a07cdcd23fa172c0df80af0c3e0dbc03d8ff113920c6422554018dae2edc5ed93c38d3a23a447053c1801208ac9d4c4f30f194e9e26788190eb54e7e49c939783da4baa936c69b09a51c6e10683a30ebe13343509392809f0e8c74d8a0b1042013c93683110e354e4e8b887890f1623f447f859303862754805908d21854d6649688f6a68b171c3208722a46f1a9c7be50b791fa1e2447f89d5094a273c26850419272171c32086dd0b6a323c3914deb8bee0d2a6e9c0fb193535d609084f90075338e966838a8ceb0f6433a4a1b969a2efc59d46758fc637ac6ba86750fb62e3c67190b7108a0eac39f931b16e20c7c717904114364d148e388051006087451c92370a9a02249a49393071e01a49ac80fb1dfe409c1af8b63035a374c34350b787561cfc98d831f1c5e410450d9345043a48f4512854d0bda01a481380e502ea42141af81ad2801338e58b8b9b16a62e545cc8aab14d62b8c596830d0746102c1a291972732036406888df1ca620542f98ce3216d37ae6ba8b9b0cea2d4c7178deb0e7e4e5c10d83bf0eee34bc4168d4311864ab49c6855503564f429cbcb99165a4d844734deb8cea35d45a98b4106261f6c5cc8b9b172a2e3c5558a6b15c62c5c1ce8bf7087e10f48bf8deb10923a6c7f5919716c6382634e869b1b3137ae5c78231073a2d4c18987af06f22fdc21e843f14d62b8c790878f09da37ac9bc8b709bd703ec317c5e50dba19043174d758fc637ac33a8d75169e1f6c4d88e09165137ae6ba8b3d17161f6c5c888470cea2efc5a74d759aea37ac18f8e2f272e0eb4697c21b0e7e34bc3bb53979aea37ac704c6750fb638229c9c73f1436471c1c79389822600da9a2c31f0eee0d843a094229c131cfc18f8e2f271221147048a1b0eee2014401821d14721534034808501ca4d129c4c8ff08760c7c1d590410e7e0c7c8e383889c131dac416932e9bd735d433a87db1c5e1ebc3f18deb1c1141063b5882d2081420e07583649bd7507c84193f50b2e23ec6f58b3b108e2ce26f5c845062644046f5880d1a8620bc46e8187204e4e24423884f161e2d6c1ce869b23923f6a9c4cb11274a2e226f5c3130e7e286c3bb8805100637ac10e82811472153420283e726920214034815b06460394064835f01f60e4c7f95083977e23fc47e8b031506290c55d8b3b1672110c8a491712106237c46e88851756103c2b18fe6a1072ce459d8abb14862a0c39f880d102a286c3bb821d247a29d42a680a300d2061c4ac8cd31286) (ReplayFast.packedGroup 6 0x43ae8f38bba9ecf0efc0f6804302b214bc07585b10b82222c03482e928813cfe3208272810328840404e0d89c61bd2644c64d0d4e177c77a8c890dea29949ef4a218e622882040c04f0cea1fb404087310f5e38343c988fd120234ec21d8f3f0bca3a040d183b3037a4fd279fc78118a62a7c52f8ad70e62503c33c4e818bca1b7432081a3037a4fd41398f5f007506f6667942881031b24027878118a62a7c52f8ad70e6219d49a187ed0f5e198438d8e0d0f2643ac42888fb289a2c9c69f8e81280206f40e0867919ee2d346d18b3b01020c942278f3f1ecd368e1cc8da2a1d71cc447f943d21d551366298a9f14be2b5c3988851289a19e4a1e9400a89b1b2454f8ad70cc218542f28641034625ac8e99453289a2be41cf94491675514e0e08a5f15ae0934a268af923d204dca1e804101aa45a2a26c641077e07b4a23c0430a223bfc0ac4ef59dea4e6a7b6c17701e9299610b8c8f1eda2ffca14489d8d521704391478196ba314c5b0467996d6314c5b7404f94ca1fa4027435b81560372027c04f173619e433a8b99162e1e045a98b87171e1cc43d786dd0dbe1b8c2e392d3113a0d6c510ce0d0de90d6e5b88b8f155629ac571866116c6421439888bd1ede4e9c932831b28a61334472840f06b51e0602786750cf21b7c37189390b8e4b4c17e889d162e2e1c5c787811bda2cb244ec2fd101a218499c47818dbe1b8c9698451170e2e3c39887af064210645109447075613b46d7467994ca1e04a26804f113a2d4c5cd86750cc21fa449c8b63170e2e3c3988aab14d62b8c3d78b170a4e171c0f6872315fe19045b89085117a4e9c7b7831928a619e46de84cd01aa4b846cc54538e6222f418c831b274e1a746cc8d83289e1f9c49e544d809e22745a98b9b0d1e5134a28ce5316594b867e292e1127951363f48c8f06061aa494b89390d1e013c5b1889d16a619d45c38b8f0e621ebc2e3944d03da1c540228e0d0a5e13b46d7878907562a844228b71267236f4065924ea89b1cac6da864116824214903489d809e513444e841b191d2276027889ca89f13342f888bd06360c6449e544d97fe28cc512489d8d5a323c5e6828d113a19f4512504d83ae4132a25c2dd07f947de17e886123ed36fe3428dbf0d1151265508272a5031c240f69280a88f127438481ed008a383429754458b962cc2a21d27d08a21272818d031117951061df821704e950fe1d989d39ebe274aa1ec81b0eba50ee15088dea86f49f49c04339867217f29e0c305077e24e494b84989bd717146f547f990521fe29c9c0f506c9480e2ef86088843108410b832106b946be40d840d11bd013e3f4804ea08334fc6cc4f939272322a748c3cb235d35863a3855515292b360d5806894fb0ca479f9203002122763a38555122a0dfc168488f83560d923fcc42106020a3410b82ba88cf3584478404f809e119c33a8a7d111e228444e880d17062f3441387f916262e2c0f58acd1bda2ca2566cb4f085a36d47c18b3c8ff31b249c9446794fa22744148bcd104e2b340bb8c8f08ce0c8482487f8959b1b240bb8c8f1e6a06945664a7d94ca410453e4ccf82fe0ca479f8ccf08061bcc147801094fb3e4c33a804f14fa2ca458989011d22043c5a74e918b8e37ac93e88fd1202211421d933927264e0417e8c951d214e562a6927ca2a30ca479f4a7d8d922ca45cb85c71bd624e49c9915110be218453e8e8d169e0794205852725d61a3c9ca53bf90a213c43c44f93809e19d45c18b8b0e623e4c5895295863e0eac1c44f938b8e24e47c986e30dbe3a3443093be9f27171c6f5929712721ebc8a893930606211442f88611d1a07946da8e011679227e931929483471d1c2aa8f92809f013c9e08829113a227c5e692630345119e0bb841d1446119a0d1c64d0e5a068c89853c1a082013a8c3c44f064a4e02820c1810de90db61b688bc8f031a9c49c8f7c809f013c3c08a65171a24e48209187101a2284447890111be47dc6c751879272171c82086e30dbe23f47328845277d1e06532878098cf004492448f59ac223d23c0c04f0cea319c5ac85c71bd62a5c5678a5711fa34ec480884510a64e4c36e8b670b96503c3c0861e98cf013c6338b070e62171c6f58ab314f628ec47e884510a2214c9c989010dba503c58450c38d3a461a633c04f0b8e37ac6338393074e50dc37186df2185476e94b849aa18724e42e388fd1202211421d943b0d5a07ac765849f0cb60bf472f4c678b8e37ac398804f0f5e319ca11942d27821b7437186df23b623f469d8901218621145b0871b1ede24e4a1d81871fce2f6c5a18bb702ee11246ff8b30a8772f349bf543990c20bf422891f70939430ea1687312846319c47e8d3b1202211421d940f24ce24e417e91f7093a2dbc8619297163d476e049809715862b1c12f85cb23b623f29e0c5c71bd6013c9e054378b8e37ac9e0d3c111f94e061fe83fb02ee42da027ca65009d02be0578136809f013c9c08b8ca85f41d447f82c1059609629c0c6c92083171c6f589392726211444c885f10c223fc732843b03ca127488a87289bd7209c0c0904089d72d6c267869b09d5013e6f5804f162a2c1c2e38ab30e621b243d786611c1a410449c939322a2211414990eb11fd2a861d5831f09fa13e49668f5f279927263a38aa0809f19d42e38deb0e621b24706804f2082))))) (q (q (q (ReplayFast.packedGroup 6 0x149e0278ddf27021fb456c88730de23bc45d4939b10ea4e4c0f28f350a4e0bfc3478e3ea7370b9422f9393a4763994009926700223bec53c8a0d0626172c7da4ef18d4e31f49e28527038a3bc2378c6f112213d7e48882e51ebd2b669c0890d009d1bc617285e50de246dc60d8ad923314e06492804e9bcb4ff408b831f1bc94d3e0e481d302ad433600890cd14194d361df934ca65310ac9ee5327877e0d7a903d333240e2cea979c45d08be43f2945c2ff092d38c62dd808b0b5e4c9c6df85191c6146b65a88b6116de4f6459f4ef18bbe1a9c778518d80ca16046df518796c22dbc6c88b2aa2c321ac22e8912922b1cfc48a50eb880a41b424e9417093143565a18e1b1f562cc2836d0f9081648ea7a3c39d04620c4c7a35027874635c27b6c1091fe13d9e0098a0c86e31e341b888bc88d711ac4874f5f88da43f2378c6f103a646da7a7c1eb0e513d261e5849e9e7f4d3c2ef8ef18d0e4cd430843f18e8e15541f84e9580c6409a4e4c5eb13913a0645d8f489c1b045401b4ddf809e21743708e948cfb0a3433e8bd3144937569e891ac99f71cc461289550eb532265b68a658b963f1a4a9c95313ad013e1ec804e94432c6c1d28aec8cfb0a3433e490385b6092a33acd3d172118fe15a82b104e9182e4808cff19f513ae2f2928a84e7196c134c3c501d607a60f48e1e8103493c931404f809e02045ca8675170e2e6c4078b8f0e6229ac57187af0cc2458467a826904e50fae5fa8b4084d302045cd8675170e2e3c0278b9519ea1ebc8b0880f0e622aac5358ae30cc20cb446f88dd054206642b3826921ad09ce596820f11be237420983350ace46ec86b426991be2374150869d2282513c6cc41bd9a7a2e320dbc6490c7e06dc26c939a836f18fca0392f326450206027867501022e045bf884711fa020433a804f0fda4d0c0db8b67170a2dfc5c08847152e2b3c52b87af0d9206f4591826915ea09cc2ef86a70c9a1a1c88f860b07d6203446e8a2111bd09ce88586d5159e295c5ac93290fde36447fb869b231a222a134cb85108e2d9c3d788ff08760f2c32d804303da05640ab80b70d9209a42ef86a71c1a03b403482ff092e1a1c93e81cd266909a6591910b0daa1b2407c93290d5a3fdc39285b1111506f60408675009e1fb49a181b716ce2dfc5c088470f5e06f4134864d0dea44c426c80e9141909a65bf8b81108e2e145b38af511fe10ec1df86d70daa1b245ac8269251609cc5a48fc122fe4ca2139c31f077e10648508a6522a24e4a134c5cb108e23fc21d8acf14ae2cdc9fc81051e4237d420c8e3b23f23fc40ad8317019e02d20dec3bf0f5e41640f6865b00862d640ac81570b96032c07d85fd23f2132427688ff0a5e3d9c21d85c104d24a5c24b41b796fe2e0442388fd0c821b742f28615170a2dfc5c08847152e2b3c52b824d0f5e19840db8b23037a2bd41d2910b11fe10ec0e18273166e0c2c6fa8f1712d613ac5d58b59101a1a9c63e8181223e182a139c27309f20ecc7af942889d7211c47f81c3074a0c2c7908df51c0a25ac1098bab132a20544ae41bd9646190430a8a97159e19841e581ed008635b40ac8157166e4edc065811906160d1420288ff1bea472421d896b092e161417c9198836f1b7464483bf0c821b745bf8b81108e23fc21d81b7037a4fe41398f5f09fa13e499041bd877e1b742f2841914ca38ec8a88f6d06c906de47f81c308760efc3208615152e2b3c33081ed008635b40ab8b3727f204646fa84191c7625ac481858523310206027867526861fb43d7808117122e3440781b7037a37545928b8d1712203c52d8ad30cc2237446f8d3f1b3623f4480868f080a06645a5884f109a10ec6ef8af709d617bc32690d70ab24e04901832909b24ffa6efc3cb03da196c021815902ae125c77f82f9192a28ca6eac675009e1fb41df808126862e345c4880f036e06f45b487af11ba237c47e8901080a0664427884d0876375457b84eb20da4fcc37a831f07d6138c9ee884289d72da452d8a9b15a62d6c2758dcd037e03fc7ed8bb7212e50f26eac3bf20b207b432d804316b637540ab41bd8dba377c5928b8d11ba366c480868f169628cc21d81bc9bbf1b745c683bf1912237447e89010d1e10eca058d811d0106de5c68b89049a1ebc33081b716d21b5c36a880f14b62a6c56988dd11be0664510884f1d3626a44f78ddf0bde1a7c0298f4e9bbf2da436a8ad315361b5c52d880f11ba237c510884f1d3627a45ad84eb2802365e2d98dde9913383464441b78c2a2e345c4880f14b62a6c56987af0cc2237446f8bab0d1e1014510884f11f606dc4b58b25281607046cd8da30a9a2d2c8c38b3894430664443888511fe0a747fb85631b2d06de1df8b8d1712203c46f840511ba1a3c3d78bab0c82179430a86c915362b4c330884f280a25aca058687036207040db854d1cca32245ad890315ee2884a248b3894430e7c8e48137117217dc3ad490385f207b40218159092e114499a4081809e19d43f680811e7e2e4c4238a811a3e240c2768ef10cf243546e68a2116c1435621d822701f60dcc0478b3e9de3179436e8ef09e7f2884027878101022e4c4238adf154e299c39886750fda09345408d1f09da164c79f86790b961b5c27790eb21a93cfe3648f3ea51717ac2f6928a9ecf196c7b350d591fe22f416581f921a9) (ReplayFast.packedGroup 6 0x2d3c49281a3167a4d4c0f691b1124a1ab46478d43198a3bc48758772a6a7102c1868b5f1b262bea99bc7311706208c49c8b4f18062e5c205830d16da2d7c99b939715f54cfe17f821912294cde06b8cd11c920d220f1c65b03c61c9a990c5970b1222224b0c65b0b8e258295cc5c711554a660608b5f19122d3a942c0d90bf548be409820f18493fae8bf8fea9bcb4ae46f248eb91d63cba7b8c42d1ee142862e69298925b0c9c91744238846428221ac92d086a2f84942530790da247448686e10e861bac48781d71a261eb472b82dd1016488c2ba92329c3b3aec70e530380264fb27a3c7bb1e8d29f60bf8a7c9d873aec7614de5878a3792087c8f9021d481e3899206a5031c34940530187564e026e0ca471b8119ce04b8672a55317749ae40278026009a475c8eb25513dc60318f70a3ef1ecc3c94881865a2202119c7390465433600990cc8e1f1c3c8fb4c1388a2304a96ac7b528594aee0439320a5370ebc94d52ad8f7a4c0a902c939240933861228ce09deb230c77a41b78bba06da916c2ff288107fe39c81fe907b20f499b521f861a4cfa725ce4b1465480e2ee921e95c31cf457051ad87664c026ecc3a31bb1428618f90a0989f2494627516192464582358c6b1240543161d593529f471b9c9834c039262300a485c90b25a93ba6190922c9d3307147d146298c523a62524c4b91491015e15c8056922b0f2c8624233909608cc3c5447b90922eda1c0c82312290bd605390dc818348d406042679dd22d52060c47b04ce179432191ad04ce11ec0bd864311a6179431880c10702048417a88c48183099c2f286430c6211ec39f88c501820caa905c7b90f1d46b677a8d0ca34309fc13d82f90495099e0bd8267195b24dc6564f89977e2d12483c21b120d36ce2eb8db297cf086c92b877509b64ab2133c17b04ce24dc62f426788f605ec7fa826716a22dbc5958b3f15fa0e5c08293d91fe62e6a133c17b1fea3a7c1338b55168a2ccc58f8af10816364a133cf8902f63fd449b826717ce2d2c58d8b2f15da0e5c082865911ae0f345828d7384622af25f3cd73119219645f34d7382f63fd484789371ae63b3c8b74d738e7e3fd449b8d7315fe132406b87711b7a350c34781eb0cb21c9a847cb63163a2cc4924870715dd099e0bd8ff5126e3a7c24a908f121a10ec22e88732416397c1338efa9f1305ec28ecff50e7e208c48a87710cb2171c7c492bb126a00a4182851d116935ce5b18b2d19a22bfa65bd3e1234111ee0bd8cb708f62e340bd8937170a1cc432c88d7076e46b223dcd73202611ea7fac9370cba3fd223dc93702f6196423d88d7171e0edc1e183cd284135ce49b817b18be24dc809817b0cb2235c1e183cd289211ee49b865911ae0f3c1e68045092a35cc847845d22da11ec29985bb00264ef2903c717240e14da9c8d33318a64212809c9332025481e29a84b7277946de41488b49eab3d549f347818f022d6207ac0b9033a03d2606c309117630341af51a1947220227b3c5810af222d228fc9b1170d05ee0bd923502f61f7c28f93df1ece2e345a5817b0fd62dfc5928b0f1ae24f141ca8b389ecf147c9ef8b250a3e2e3c28f8b4b272205ec3f589b09e7f0e541d08aea8a3f05ec3ef851e91932c6c8b78b2c8a3f05ec7b386a70dea147c4648c7d038a3cfa7b3c17b27fa3d9c2f291b70c8e18b448f91a09ecf4f7ca2693fd272205ec9ec817b1ece05ec3f58e9f240e203ca27880f0e621fac8fe8b1f1bda2c22a27cb1d1bda2c1a903c731240e2d32a26d3fd278a05eaa24d39328422e1c58b8b41165a0e546b8542ba6ea2e529fec17b0fd64ff2a13c2e10495505e5c988471735503e5c08847170d4fa604593e8a30f461c57e54018b02210a9fed3fd072650049c893df28422cb4a108b9b16a62e1c6b88b16a80305ec1db93fca7ff2e1481b8c24a7fb05ec32c8c56a7f3087482353f5a7f22e1a9efd13f02f54e4e9c98b52a7b3247c488890d10e64bca7b3c91f1222243422e845f10e600447b353cb830e01a29e2c91f17514e6e10080cb26c54e4ea138b4ca7231f940bd4fb39f662c229c0c31f259a4f32092c015024949269e58b429b7f022c03286a90a8a36fa88cc8731de143ae15782b509391ade2ef86b10d6d3d7e1ca8b289e6b04141cd837895b31cdc4a1417b95b205ec027887310ea423c7464ef188ba117c7464e3f843a1dda718c21b272105ee0bd804f0d6b246c35a4e2f8ace50aa293cb230e622c920d1c925175105ee2938ad9009e1cfc71f8e3110ea05ec87e8f351c5e1ddc51c8bd3108a1ebc0d18b6f1ebe3bc20bdc04f15b221d4293873f1c7e38c471791191ebe05ea79acd430fe21ab479a4f5f8bd617b4041417b8e7e23147af882f208e0aa4157821d17a6020c9f2817b0d0e1a3c470892508be43aa88cd23b1cca004492489251752244477d843b25dd38c64398553181e323c7184cc590e633127afcc8f24621a1279ac1710d11068e2f281a3236e047c8cc4ef183622c545a88b8d15be299c46293a306124f947d68b3f223208c480f843d0f1e0de439c93789c7f1f8c2934ddf877e34ba6e0cabf2281303e2a98a948de308648234527809e23e43d7866127023bc42938a67154e2b7c5c68b8516c21cc448688450de22dbc2e58c4501221e2443984ef1ebe2cfc11b8c0f1b9a21d487e81b11b81)) (q (ReplayFast.packedGroup 6 0x45aa7fcc6511ff10c06180827f056e22ba8b6cb2508162e32520c49b1482127a889cb85165646ac58a4d4597261ef45c2426585fe125c13282ba8ed31da40c046b792321ada5d3c24120e5234e93e83fa8d631cfc90d43c9905e1dca040c6570bbe444c07783c90102195c1e48ba70302234a006c00d0d6128f600980111a0a351224ac6a70c9e1b8424a916d14793d4e4388f52a5f3090c1dd92da8183030425f889c978f2f1c67852e590e2202a8aacb4d1f562cea6a2c03b1e35329e983802685a3009c3a182d098bf24d462f41478e7a22fc280864721ee18cc469814700890b4616886e305a2009c3e986df194e227436f8d44a2a32ccc899861ea24316a42d687a28a9315243454d45a24221c4147880b1a8a155401d51218dc63254809c011184d394616c82d50f49302616d82df0f490b460138743004e30241684e4f96e22cb45a0870715fd1a063408b54999f2d8c99b8b709813154c4378c0f26a2323c34242d1804e0b44484c9330f9a453a28fc28d10522012168c0270fa651340138ccf0a3e489c1688ca722a22424613882f0aaa004c4388e8285a3009c66782d11812020a6fec7a1115d333e2f585ed184d329e44e8d1318361e9253ed3df14f9309e01c803b0f51304e4958e4e97c7004c6774523811a022c2f585230d092786591830b166d24268a8944f0032004c01d92e51891235e27d9244913b1ea485387a28def21bc65340c18b4e168c3d14027804e1b846fe80c08a3f019c3549292804f009c36e8ccf0181147697c8bcd100d009e46380270a3e44fc28e4027804e4d4c3f2935d0dbe422c8094027926e196464f802706423c7c20c83c318264ac446b84a106be507c0f683ef81ea1002013c93717c619641f7845308a21bdc01386df0b76489237bc45108a610ec49b865911ae1bdc36f8c9525a6004498f46f7921245b2313cda515f90fbe49b8659193e23ac8459461113a1b7c013828f1ca220346a286c922aa1ebc33191fb1bd623441e7804527fe1a3c89088c1118650a42aa868b10160fbc16c86f70c4e13b494084c913c2229c6d28cd11c79189e8fd9453184e229c6d28e3d020a172c3134c27970a278458a90370bee309a890d437158217042bf91209ca335145e99428913b45543d78659126e327c475908b22a22274a1b942914663944347880d27ff23749ff8b8c9a8b0ca46a254618dc6513aa2fccf917c951761478bd6a8b70adc112545996922d2c5a98b4d18a62d42a2bc1eb035d511639f828d1a862022899d445166538f68998b689b270c2c6c94da595ee2be46298af4921338f439f86ad191e350c14689091b49515602b8400a8a72d0488c8b38a89f0b448a8808285a3022404582d087a30f444c8544d92522f8aa25c455122151261069030a3f72c945968b2b23f62c8aa23c0d7069151060328063108550ce171880aa85b295c54b8acf17b95086291868c99df00ec01b8636999f191c2f2862d0c6213f427c85e519de3bfc667845114f950565958b3f06162cac59f8afd27fb0e5c70248eb925623ac72753ed85f64f9e11f827ca7bf512c2004c798c6218b408a84f918f14f6e0919198a7b3035c09e53c58726234a771c3bb1dc543de29984bd21ed4616192846123094eae3238c9e9d9324d47644e3d8e7e20b42a68e3d26a250c254cc3cf15313b3618b89429bd737ac5ad4c179086500460b4d038b8622d241bc8371d992976031821d14b928966818a249c7b1cfc416854d27c250c471e93ab1fde1a340bf9432a0970c84824904b06be087407580689e471f7c79153bd8eee06043b953b19ad613d2737cd050026466477d8ccd1cdd4e861928388a0af13bc82b5391929a366401f820904c1254e020895309a54e062648c429863197c3f58c3085a3155416853798eca13d2976c4ed0a592b063a38ac091af19643ef88d6a46b128416b849aa26719e45b35119a7b62cfa848c10926f137ae3c08b6297e30bf4430870f09424a5c6f58bf091932f3499c451d926e030437090910a3a196464f86631191424606086e1165a2c9436f8b2327022c9c62992351655423e48891191219322610d87e30eea495c26d941498871cfc8994c0d8fca310a33ac8bd1bba30320bdc17b0d92147c5af8b8b169e1b8c36f86e11d1a2e640278c890e622e0c33a902992720bf4411886111593cae411909094cb0ee4976451f82f61b24370851f14ca2d2c5a98731169214749d84a658dc21b7c5328f2b171d29965328f2b926e19649c08cc3993e26c2532c731126e40a45c3451f94ca05ec37086df0d92147c5a993812761147e91a830d02f61b8436f86e3065a423c28f91fd16dd147e19686e30dbe1b84847893727024e4466193a11e561f7c28f53a18fd64e82661c9371fea330c9d0c40b061a0cb44d893a0a7230c349c888bca7034d4c3f2935d8cb2171c01480452209423e94c8b6316aa24dc9ae878127321f8462f8ff5211d14763ec851ca6bb0bf43f288611dad29965ad8b6914ca2d2a9a9c3cf0cbe235299bcd9115fd0fae1f58afea53300440098a788657005419551b1957a33163c2862282f703040bd8b8b25324cdc5c88b4f0e622e0c6018b970e5e0cb46628b99267a40b459e91b10816373c8168b3d146607b41d9865b288d46c6196933d07662d3c2758e530d1e28cca02868700c23a4c9eb8e8c998b) (ReplayFast.packedGroup 6 0x2892441cacb02be2b8a2dbc5cd23c223742fc82a5032a15a46cc894900aa25cc4eb8a131106036c19b85b71179220e00380a911053b7e00380a7214213545e3c58f0a7902de67880b7178d39f6842815f1ca339448558b549ca342ac76f4d699ca235a26fec6e70e45379646e88e10abe062c9384ad5a7ba01a202dc81100b52766478883390662f82451cb411ae62e3a3f5c21d00d11e861218c408cef256410889d1001213422e1c4a509e516de654881e8a27138c30944bd8e861f5497c4301a73617f2170ce8528650aa64a589df0b96373430f8e7d000e13d2134cb63210a17f2132c27d04f60bfc112414f8e7a3474501813f88b2306a01cc043079648ec18292fd122a34140f08039056e0aa415a8265269e355c3d08513060100e60218111060a0f2c97e8915027e0784034822504d200e427d84db0a620b847a484a103a606a40a742e19146329a134c3cb01be276209fc06500ce170c11284e517ca37f429841118cb60442096c3cb0086092c13e41118222010c2884111827e04b408c811502223d6c3f592f30cb609a40c1811b008619dc56a85b705c248b4034803709ae152c27c84bd098d16de8cc846f09fa10641908401051a01a401b84d70b6d2b5608a8ad48cef11748cc84fd0cee2b562f380368cef1be431644bd825a179c27c81190236196c02188c1097a48dc297859f1a2648b42e08ee4827f04b408a865b008619dc01b84f90bce14bc09f856f0e8e131a09fc65b079604fc70f81e71e1d04fe1e580eb027e4a6233bc12d022a0f2c33b813f03ce3c3c26b80368cef196c1e58e1f01d64a6426b8efe825b04447ad87eb25e61fa43f1865b0796010c096811702260c7c56a90f7019603ac09f867727ce49842648de51bd642ac2fe53e78b7617048cc84572531498602183cb0cb63d6c0968113063e2b5487b80eb027e19dc3f487e3022203ec29784ed27163796908845b0dd6379233bc42f0cee3bfc10b826f00d2125c26b92cd09ee16da8d0c4f70a5d43de32d83cb21ed2b5632d80ef24c2183c9a6857d280d04b632d91a115aa03bc93081e10c1e501c096857d28d1468632d83cb008646840f6879ca5e7057c02751a19eb61f8c3f481110cb603ec1e5804303a607840ea8e1f01d64a6403391a109da14549798be124224e2e6f591f91dd54bce0ea8724a343074c94c8eff09ae170429750ab8b9a172c5b24f5b8cb60f2c85581e11c3e03ac08c8111022e010c0459105039a074c77f8f5b234214cc1aa821706b2130c25f80690af60ff465b50ab8cb60f2c85590f783da387a855c1110cb60f2c02180e101d604fc77f8f5b0a6613dc27c9199025a0be49f34f5b9dfe135c94b806905fe42aa088c65b0796010c3eb923b0222466427f8f5b0a6a14cc07780e11dfe168426d90f71a3a345409641118fae0f2c021865b0222074c0f080831c3e13ec07585350a6615dc94cd297251601a291dc24105f209f28f2d38d09ca397228cc51900d2151c2d750aba11e09f424b83870495423e046808905f209f468984969eb70f2c0218e1f0a6a14cc0f385771e1f4a5c8f580689dd738f45b84e4b802a04b24ecc11103c2276266ac3a5062237ca659c64f1969329e39e87c90ee1321e1008cb70e5e1d7a5e7c5a10b5a1caa370c0a9032a2f3a15fc5cd16f907be1e68eeb004d07160f782bf053608ec8f282ee836b2d1c6cd8b20836706d40d9837682bf0714653815f124a1b8484746b58e7e3ae20afc6e1124a3354492815f0dc2321c370931f22064d521f1c8291eb622b20afc92502bd068e10e877282bf07143708e63215632cc0d186b5121a244466c94872206211421d8e4b2532172c91d80111cca3bec4ff89cb00561edc18988bd0e6e1ce48bf8e092382267ca36893d00ea057c14183e28d6b1b8435a92f3122132ce37085e51e1e4e2c5f181d319654d560099354a91f354ca46888499671904659548d8ad215ac6e1548b8f963ae2a44c1b907cd068e37081a2a90f440c9335299a2064a62a42c4651221520e2d988849d5f2eac7578884a38320548e0538ba7163c3a43cc87912194b4639e92d09e9307847a4548190d611aaa3fc4c90c0141a608c906897c700445f14e09a2fe38247f5546d86263c8482b8db328da24f411b843d020e0df2048c84b012151f6118825ea8f72ccc1cc8b1ea8f32cec1cc8b26a8ef25646cc894328da041c40e547582d20f92a39c21b078a0d72a38c30b23f9024611b8090a8df090c839546d9d3624f40838764a86b00cc01791f9151d427e7b98b9128da2e027b9cf73213e2c4a91bc015246d492e9098374a46f13e492550919a0a3c6a738c02f1cf931f62e588bd0e7244e48488dcc9433250c50c4bc58932127c93e92970572069421c41c5838a1b8449092368deb0c0c45646b78772010c9f64495956e39c455941c58dc231f432681c5017244c20e2c6e1232e1adc2ef86a7178a28cc04284950dea1324a1a86e10d4e193463e81c5124a1c9aa1acd0500763c6ca1a546d8f822c42a35cb15101e2c42a34c3232699519e5c28d2717192b165b78afd16562cfc1d28ac4956308fc5585217a7f6485c5744eed87963bb2a32c2a7092d45b68b68b4aa8c712fc7c3546189f6131aa26cb270f7a2c8a9ffc0450a614d763eb8276a66f0b4c51c531f88ba21d4489530794664f5c343516b8bbe))) (q (q (ReplayFast.packedGroup 6 0x276201ac8cd1d1a028463387bb03ee4b4c2c7823114320e7401a8013002227fc4e5802b117a4e948e487390e6e111c3d3896510aa250a50ccd3b10a2164c3c74855a4ce028463388cd1d1a004c0088231073a0de401d919901fa31dc72f47a7a39249d485289648dc322e418783111286402c4b288530f15163e009801114ea00d42f788cd1d1a028463381f725a627fc4e591991a0a4c0487c83a3290e22e41128a0720da043c87990d8844b113c6668390809f22ec45b87bb1c0223ec9d24035916e233474680a118ce1eec0fb92d3002600444ff89cb044a499c85285d70baa00d436b8617281900d63bd81f7119a0044009822524ce174c502804f25a600ec01a8d3d26aa19347c842258026004401d9199186907de8cc80130022057c7e581f70ba617349338c9914f107de0098011119a3a342c78a0d0e621e9c87e88bd03ee43e447c80a118ce272c0159199044a438467a86e11a5a29d2370c7310f760e741188e01062e0c543508d250b2a129450c8856844b004c00888cd1d1a163c506873102be3f2c3d390fd117a02846338f6f0f7627fc4e5802b040208143708a7910aa004c0088313140e07dc87c830902be089420c8eaa90ab39bc51e46e18d26477c9d385f9099a1d6437088e48f4f004c008858f141a233474680a118ce1e9c87c83a303ee08346f68343101a10145f947a780260044515458f802600442c78c0314e5163e4668e8d0142319c009801110aa29e40af8fcb0b9a27fc4e5802b2332341434991df23c223742fc8195054a15a45ed8ad9140e2a343d38efb04623eac1ed930b2142163c3354ad98026004442a8a7902be3f2c8f091df032a1a4c46e82a5139627fc2e685f90ad236644be895913a21d241ea917d094e134a42ad27f21fa28f44928854947b057c7e580130022466451e8a751932499c2e9815f1f962a3434c86970026004450388cd1d1a028463389ff139600ac8cc8d050f4e34b4a3490f920da0ed40fb8fff18520d1472f88bd12b2080c0668ad8951b004c0088a072332394c69690f8947b004c0088a07119a3a340af8fcb0142319c01d89ff139600ac8cc89d9143f0e741188fab087a10fc1898c3b25223d1a42ac8cd1d1a057c7e580a118ce1eec009801113fe272c0158e6f073a08c442a8017143e174c4ce88451096243c21d93a506f622e418a83171eda0dc250fc013002200ec8cc89d9986a499a4cec231073a1eec3c588b906f20dd40df87370f1e45c408281071fe224f47cc915e90ab1cfc0af80a100260044411885d151a201428f8777043e115461047a787260e74a348a748cef276471142978ba61b347c68e610c3d09e61f38ebd052e0a0a112c013002207dc18990f91942281a050c0a124ce004c008803b006a466468286410c6a30bc3648fa3188239940a28d3d002d05162e387e90a6902864668e8d002600444ff80351396466468280a125a6057c0a28fcb1df6174c112827921f207dc1cc88bd147a399439c867704021e9c72f810517ea3354311881d0d9e3fc23d3c65b0a2119de05092d300260044112827921f207dc0af8fcb0ba622f433b8731141919de05092d3044a09e487c91991a0a051477d8011002607dc0af8fcb0ba622f44668e8d0732174c0098011006a34143f1827b0796397c08291b084f30044009801702be3f2c682824d006a0cb451583bf21fa1e9c174827904f628f43f18e650f5e43f44668e8d0022004c00b89ff1396283486693031c8a33d446f888d0ac2066434982a10ced09e6009801100763414100821b04f228323d3c011002628ac87e83bf007600d4682899d04ea2834100827999ea287a112c7e9060a02849698d05124a004c008803b006a09f413c83bf0b8e14c445a876f28b50286009801119de23e400980110076341446c80a1044a1f5c8ee884511fa1b5c36a8013002228344668e8d007627fc0158d0510aa1e9c00b90cd1c8a221444385630b663fdc5e44225806a50a418289390b8e1fa413e8279236e0efc11240a1996a02848528e6481431f8c65a8e6501423f2c36688fd1a7a211490c9354814339943f188cd1d1a23e4009801113fe272c8cb8a7901420ba418282ff002e21ec3db88472382222c7a188870b6601a440b89eb030e2f6a65ac73f0fc6004c80947a78fa21e9a526c743189102860098011006a341413e827907260efc1d983cb040243e477d80a11cbd276652689d8943f3c6c73248cd8cb2233451e8cb50fbe39949d690f90022004c9f38017141a3304633820d19ea33ba466c659126e23349698659126e004400993e7002e287c62b83cd076e319c77d87af002600446f787df1cca380c50654879f8e22f45038309089e0e42a34c45b071d4f9e0098011007600d49f354338ca6058a646c7d919194f9e32c87e51f213dee2e08f7aa7bb171c2974e99a60229d2691c6cd1a79215600980110f7a21549aa4cef87b229ca610cbc30832060c74c8065033a348c2ab8d7f283e208c4014629a4ce28142f28cee824f0754093862918414e6e32085010c694bf635c8f1ca5f30c7c92b462b8c56075444e529981aa17ea930c40523c148de2ee8beea45b22ec1d28344925b280c28382430f961cf44968c26a1ef0e741d38b4115fe421618f8ee49eb749e43064cc1926e3302512c5e109c2184402b877688430efc2104a1387e2) (ReplayFast.packedGroup 6 0x9bc2504cb580d20bfc7484cab95fe0e7c5a04c9d8bda17ac0414c7d96760e7c57c4c778f7a2dda043c73d24ad021604384370afe160404280e90bc61842633d2cd25810216633808381060212633c0870bc21d144624ad5930a077221bc3bf1f424a5c56a40878fae10da042c087010a004262eca8f158e293c5b78b71168a2dac0a48b64984f1b347c14437886e230c0748743184e136427d946118931fc43d14c478aea518221bc7430fae31247a9843724b2311a624c5e30bc2309a623c3bf249e4e349a6884310b614ea21bc3bf249e306465588c306463e5421b41cf839e125a617c7d110b61d0c3d184ed140e089c5f18b411732283401c909b15fe2dc41cf81051e31308e42d8743104e22bc2b788029843209c2e288aa983749f4229849c97e707b432d8eec97c7090c5e4c7d1140d2b665b1869316f92a365af869316f1219e4338865002129e62e3872894eb352c31b4a738d9a2dea526cb19160228f61188eac945724c4536849a941b13fc7c74a078e863172502c8fd1731280e5ac87bd16b92806153830693ff2e2459d93d5162127665a283131665272e1d79000938b193485c49bd9f0618647f9492d993a3fca0a2c65b0086051248ed263280d23c6103800503960d0c0ca8fd2919b12942fe489f9d0a202a44bd46f125a090c5018c1b03a60e3428393e48f4f498c6ea4629805e00c455e8a8288db23f4167890087df0f2c67343718fc634da112d103123a336466b801083ef2d0451a8b32830311b400840a191e21b04611403b8afe1822015c35f283e0fba009c76b2105004600b92d30026004401d80352122399200bc0a10c520f6487e80351cca004c00889ff139600ac8cc8d050e860dc447f88fd0d92070c1128e57088e216c00b910b0302499c5f188cd24f22edc53c87ef23822f6a0c0c3d921fa02840088013006a39943a18e5710b6005c8858d0500761ea43d7837111fe46643148225088e23f40e186c908760cb44ff89cb005628d436a8a05176e07dca1b88c30f4e29e435386850fe206048b586510c111e9e88587ef291e2f6a0fbc9ff1396019c2ac889f17b61fbc53c40a1806a399405088ff108a1e9a050c3d921fa07dc42288fd0d92004487c801308764aec77d8449088e18a420c8ee907aa00d473280a118ce00ec4ff89cb005634143a1885b0f522f0c1fd80170f5e0a348a488971a1a23345db89bb137a10545ed881511bd26f60098011030e060c44f85e514f24f0c93348cd8026004436a86d1188e499a44bc3d921fa07dc42280a118ce00d47328d050026004401d86290e861ea43d7885b002e45241ea89ff139628348668e4511be22140cc856322811e9e3a18e568c5323340508c670026004450386290876043c22090f9257629d2314c013002200d473288ff108a312401a87431cc9182e1a38343032a0a944de4371908a07de0088013006a293473240358026004401a8a730c16281c20f81f725a60dc46368df126a90dc64668e8d0142319c3dd8011002600d45398a2b21f20e8c8cc8d0508760dc4184830b1bad182e4668e8d0142319c3dd8011002600d45398a2b21f20e8c186837192621b0c6018a79141a1cc4a24403583ee4b4c0508c67119a3a340098011006a29e41b88a070c163a642c7c39d22350dc62c78013002200d453c88cd1d1a028463387bb03ee4b4c4ff89cb005618a447f890119fe214c3d3839d04624e941bd804f11720c5c18a8eb306e207042528ff1129617e450086930db118a600980112332341411281f725a618a447e88530026004401a8a7913fe272c44b8dcd06de31f244bc8cd1d1a07dc96980a118ce1eec3148d3b11fa004c0088231073a34f49aa884507aa163c4ee803514f2499c44b878d138a173c27949c5919a3a340508c670f7607dc9698013002229e48f382310f1a23f44298d3b007627fc4e5802b233222f475984ad1f1a18bc502489794f2272c015872f116e22e439c87370a3e0de44a180a523be17ec502868f0bca1b7494946298b1e004c008803514f2233474680a118ce1eec0fb92d313fe272c01588fb038645c431487a7073a08c4700899d143222e439b894b06f2250c50080a523be1b623d3c0130022466468282248c53233474680a118ce1eec0fb92d322e210ec2c789d10026004401a8a79139600ac96a822f088e1e2c53a88b70e6e4aec4a190f901a240745f5458f8026004401a8a79119a3a340508c670f7607dc96989ff139600ac8cc8d050b1e43e41d187ef0c160f5431487a711fa070c4e2822f088e0b043c58a7504b222dc44b82091cbe256434d8d8a938b27144b2844b10ab08c450c47a783ee4b4c0098011006a29e42c7860b0c5227fc01591991a0a21444298965089208961128a748c17233474690f90fde028463383a3002600444ff802b140e41b408790f30c1623fa2c7c1f725a6004c00889ff0056163c0fb92d30142319c4668e8d0f76004c00889ff005610ec95d8efb0462111c2248a1912c918a60fb92d3002600444ff802b0b1f23fc4808cff10a61b244b286d70da618a201ac8cd1d1a028463387bb03ee4b4c009801113fe272c015858f073a08c450c803511720c2c1898317062a380487c8a0710a64dbc72f87a712862594224810106f51e9e00980110b1e00d44668e8d0142319c11887bb11721e3401d919909de)) (q (ReplayFast.packedGroup 6 0x3e0c7a8432b83420cac5604323905e323c2f694051a8605d434587f11046068439f87c902ea323c2f686870dc61b74364801102be17b4462889d174e0c8c2768fcba73244e49d747c7905e323c3e385ed1f963fbe0138c85926e01723e3c82f191e1cfc04185eb1466155464a8fcb004e1f1c60492e48343068437186df1a8605dc4178c8f002232142aa882d24fa43ca642d3490d1529f61948d0c8343350c0bb8c85065220bc5ff81a10106015c0d585ed14f906865ff93510aa61a340d0817f00d23fbc0414f238b9633aa618c1ed254d1bde37b8010953b19046ae45f1916e23742f8875a834f160424d8499034e0acc034489f8e862a5444f4a999182417a478c2d7256120960779386810344f44128b77004e02040118b3a810320945bb913d004e0f3c54e8b8101022c9c5c485df0cbe23c41858731072a1ed480a48f198622c42412c3cf227a2e249508b3b25560c2c4128f230c962e045b587311fc520964128a99170120964958b93255604bc89e8b8925422cec1858ad7153e297c3988c3116220e543da820d0686104420988bd206247144788824a557197c82e8b26a543197c33152498cbe0f3c62b4ce188aa126a08ac1152569051e0a385e919c1483e32980288f3f23043cf920e99c3338468a520f8e8a020a234c46900214586373890c8c4f189c57f4ca38df2483a1ddc3bb19451c5638a9208a26b1afc5364c1183aa4a82493cb0b0b9a2c1a467d24916c506063f28180904b3ec44ac4181904a233a007cc11001e52040c04783960a0c3458040c98192020a007c00f0dd61e0a08ec45f093900de08e8036857f0afc5b148cf924e23b44778a6d124e233c7b3c4851ecd338632387d30a0244d42d6862a906f247c564470983da24e42504705863e378408d8ea919c106963ed8836824f0c7c22d8389024e1bac9618248824f116c696831f05fa458493584990dce1c3438481a50e0a504c0938be51cca1b12951c2fd253b117424f527f91c219ac202815b07fd4986457848b115523ae2c0805711d5044e58083931f5a0e949308931162a24e44928b1713622c1493f8ae7064a07b4949840524fa107475492a30712044c94e8183064a2b049e652a78cb61c9294ec40305b60924746c7431dce3a32949c325092e4a4c15383faa5270c9418382d307f5498657381ed1602498493f849f093649fc15886ff25564a4c4878b16a52749fc4d893a1160949fe22d844f162e26c4582526195ce07b4935929124c2194492083030942127c02b8459002216fc213872aa4c32b9c0f69291241249ac583927f002216fc949811b16124984033806306061b1c250849f02be015c21d8b1722f216d2930d209162a323c585929d24c2126a94ec43b08b627d458b5209a4122f82949cae703da4a443478b01162a4a4c24d844f1ca62c12949cae703da49ac93f80110b7e4a4402b92930876116c2398b1722f24ce2949c1ad15ce07b4949849ea4ff2b9c94881ed08b2045c93f849b093e06b4949c2b125254a4632d9290a5274a8c21c529183da3b2a904c431241149fe0f6845914561afc41d88eca4d70bf497f52678dd62ea292cc1ed0cb61cb292bc739117a07e43c652318d764d62841c3c521054866217893111ed47be2aa80829d3b44248338e9d0021004e0098d42a36f141c96851b189be01a28ccc3230105421e3ed9086a2d71a3c33550f981ca020a375c6eb21f1448607a835ea2370c84191923d0972020a646c73f191943f624d84a105ae0c1a87cc6ed002143ce9ef83298652020a28bc5a903aa004217dcebf253a074c96382430fa24774935801105f64fb49ae851728b622ba86cc3b925d143366178b8ea163193c616509b915622b42df8a49266e201a848c85f10c20042836d2312249404e2f48de6a01b1cc439a823a9123208c5e68825101a2114430885f10b6224444a80110392403422c9013170a2e348368b2b171a2e140e484a11bda2c5484883cd172d424621d8b85171a2cfc5958ded162a0f2c57e8da30f5603f43d98aa715be061c9328cfb09922d842ee863b1ec541b63988b3f19162c543da8e00a03b0c84200501390ba216c430885f0022403422c81c9112a2244406843b02a22e3c5a084a10726404c5a98313203a322c5fb8b16a03b2d4c6cd8b2ca027218442f8d04a01b07240eb802580ae00927ffc8050b4e20225efc86f17bd3f4e402880b0aea155a2f4c5e90bce020a797c3b319bd36ee2308dba9903114ca274c13879a32025e0cbc125391bee37d801090e721cc00848eb87fa28a40d080689063107c6098f2f125623ac41892a69f97193c774860d2162039e07380829f470c2c9fe4bff94662ffc0414c858bd632127ccc853088623fa7a7c9391e9d178e39b900c806b117c22e80348bc3178c2f080829f2b13ec7c8c4d90a593db637491ee9e331d14283862d0dca18ae319862b0c593ba692092b69d67071c3924eab81e21af43064e998022091c9a54e8da592200c00c8547002139be39e87c91cc1399615b82209cc3448444e40878f96021a70bc8c31c2d227e3a1886d113e3c6a72fc8871437286c5ca4c7798ee2dca624c7430aea48cc6244e5791ba2e6a6f8cebb14ad37be0ea879c9baf21bc43880109bab0b74682c453002133be3668b6e99cf0194031842d01d64c244214cd797322db46638b78999b) (q (ReplayFast.packedGroup 6 0x58e845816298e708046464c2d8fb230b246ac7410105058e0b18c7328662352639cb4b27262d4486f88d5804e2d1c0b18c9f165e2d2c1db8b5311aa191c5a28d2309622d3246acc7311aa4aea64fcb4b004e2d1c0b18b491686327c606939323730f645a84c9f86ce2d2c2e6873125fd058e1ec8b510cb2247c6858c9f02c646e297fce9f11791e1645c878506f14ba610392751a614b460f683b5093d4b1e7178fb6a58703dc4624d4b8bd23784835823f1a954aee9c98b509dbf173433586691dbe059c03b853ca56f1ba408c939aa56b1a7494c526d8d3649b46e152ab8e3647dc5ee52a78f96053c6c645b78b6e477a950c31101a20d1a93ac8b7117640c2933c9191e9948be3758910a3df2cdc3de8b3aa2db1d1477f515ba48218228a8c63b243544f649292589d73021475c50f789da1b2473350f38bc22312842c8b924e9284e0af8a128cfb057c33e4a758bd229d23d3c5df0f4d41b6463810e9e33057ca18438386ce0e0a44fc86d113d36ee3d8922e9907179c78c491d8bbe2472048c7b10121272e1928dba864f0c7c4e540e9990603da041c0e9010505ce0b9808282db05b4041417982f2020a090c1210105037e06f808281c7038c04140e181c2020a0bfc17f010502ee05d8082818f031c04140b98172020a07bc3270105030e06180828147028c0414015802a03da07cc01501f1060e00a8182a0cf2bbc57991e115f940565858693160d3f2e2dd84fd0a5915862e686910ac217e27b0c5e113893d464928f4da0ce499a5d8c04317613ad60848dcc99cf0f347a04c07a82a2d825f3cb2113622d1a5d3cd95163902060408af89393032c8ef49059b2a2d8a478c6931b2104a6603812890eb194c30747c790ea1baa3b4cf611efe020a36dcb071b2a2c2a32fc65f15fd17b69898b5a8bd71284478849a845f044455941a19736505c47f419f9ea61bda072d19701c905ee647906c81cb1f1c0cf92f31056208c0d0882f1a8620b4406873f01ca05ec5c98b91169a4d6c1c9822f16224be459d839f19ce2be2117c39d074e2cec8428af882f717b43e3815f033e20ac0d0817b172e2a8c5cc8b4f16be2e2c5b688471f8227220bdc0e50bda1f1c0af819f25e620ac0d08d43030e20bc416873f02f62d2c5ad8b8d171e2da452d8ad315363c8c5d3417b901a08bc0bd8587a86a2a2a117c39302be2d4c5cd8d9b165a43dc5f38b1682f71edc406884702f62b7c5a88b6116de429469e86d7110a3f042f5417b908e1edc0c3880d11be05ec5238abf1686470469e8885110e241447f417b901a237442387b722fe05ec2b1888482f7211c3db8187101a08bc690903902f508be42387b7030e20345278ac702f72f6c4428fc111fa25d447f40e58bda1f1c0af819f1056208c0d086611a86061c40680e500621da4117817b16de293c5b88ac716da2da45a287b7108e23f45d591c122fe3f9c47f422f96be2d0c5b08b6314962b0c2c38b5a82f72034411882b1a86061c0af81a10f8e067c2f680e500621da4330882d0db62e5c5cc8b4f171605ec4238b29045e272647e8adb14c6057c5cc86d70daa3a6c704422f845e08dc5898b3d04364cba36dc5cb19b627245a98b9b11062e3c8e0917f1c121edc5ed8d5113d63d345d586db03823ad43114f4da27213c475ac7872905272666d85cb006233ac4e48b4b171a2b4c5d3cfc1238245fc7ed8fe71d6927262e58ceb00621edc4238c6d1a7a40e4a47888503860b2c8ad476994be1da2072c5ed02be067c41588230342350c0c3880d01ca297c54f876995ae2e4c5ca8b5d17122d3446f88dd081a1a6c6cc8f9916d63c8c7f38eb51d3517b64178c8f1a861794a0586dd0d0e15540bac175010503960cf80e516b6067c4158b8d03422d2c6a18187101a1cfc46f91c122fe45b452d8ad31536057c5c78fc10bda21347ed8fe71f56240459c86d726362da22f6ca5b15a62a6c0af8b8f177e23f447f8b391fce4c6c36a8b6881cb067c415882302be1f1c0d086611a86061c40680e516be2d0c5b08b6314962b0c2c3cba3108e221446e917f1fc903963e3815f105606846a18187101a03945238abf169e2d445a987b7108e23f446f91c1110e1e3c47f829d1fee334a072c80d104620ac6a181870cc2057c0d087c70b0e20bc647882d0bda1da446f8d9b080a03945964769908e1da447f40e5863e0eac772835f09d603948f793d08ed31f1c0af880d104620ac33081a10bda350c0c385870e7e1da44e44ac1a1f20d7a4e4cadb14c62a8c0c391c122fe366c7f38b29263642945b647698886111442387b711fa22145d58099238245fc3c78cd30066336c4b545ed97362a9c56f8b97282e1edc44288fd175623fc7e0844512d617ae74d8d5320f5161e2f5858717362cfc9e38faa8b0f17b45558b99110629ac5a087b706260dd421f843d1c123a6c42488850b0e1e3a2f6c5ed1c1e2cf22f6c8470f6e397c47e80971fee47048bf878f11fe2efc5218cd28bd7291c55f8b4f16a22d4c3db884711fa397c7fb88df23821e3c7a688fe8657179436e8bbc833f465c0cf43238bbe155427087a6833f208c0af882f191e06846a1873f0646020c2f58a330aaa325436486dd27a21a2c1708871033e17b4276832b1bd251bc7e545ed93921da48ee432b83421cfc2aa92e502be13b41958c090ed60d948a883c126ca) (ReplayFast.packedGroup 6 0x26964d28ab3061a102c3498d9b101a231c565868f117a41bc068834904021d3c567935d20761de2837c30d117a366c565806d00d6011c8378981134605a40fe921ea0df0c3445e8ab3101a29bc51780490816264c7b28e7507322aec83789430e7234c45698acf07e203dc953506f89461ccc39b80f7159e4a9c5694f658e9e3d924d2c6931106366c463806d00d6011c205830d0746043c1a292dd19ee03442f98169117a260c4d281fc91c7139c326860f0c2622fc34788e30eed12a6254906ea9bf1a6447052d792621b0a7fdc2fd127207b4384849f00ae4b5a7ddc06700c61b1a2c6c4ab0cd244e42ad8fbb0b1a134c7fd84f4a9bb17a4840455f97b6157c2b4917d0bfd535e27691f8a9ab0e4c25054d382be2e543558b9b02be510c73f8b869d170f343298e8aa9733dfc041544382be5314a5c94430d562e6aa5cc15f25e6534c15854438e7e510ca6a815f191e03949de8201043a0ad433e94b8a887057ca218b2d14ba323aa21c32d0d1e057c64786a912720c0c41c88ad116a324c38c94511136510c00854c5a98a535aa6dc501228d531639e8c8f043a5312a6cc0190021535e0af868f191e1aac5cd94510836039433e54d5991e0864a6254d38fc24bcaa68c2b1162e0e8c5cc4bfd82fa2ff2a5fc3a317d61f041068d3f11ba49d4a5f91a4a99f1f4497954cd8fae4b6e12180e925b5403e5d685a9201d289632a8a24a6f30c7c99643bd854208446cc83bd1d8a03fc9bc8622a997129c29e54c981ca1dc2a63c7c925e5531607293bc8fe31fc43d654c38e6a3e5aa60c995042552fe45d830f218e17e2605c8c10612302aa5ec94912b2260c4a184a722f95046a129411071552ee0c88195027952e658b82b116a62cb499e83a318515146a288b52a6270ad40d4806891e3314c407931311b902060408b5d16ee23c45b554b78e7e0d5c87c8d430ee552d62e084e50a6d31d663a8b54a96717a446254b18196184a418c44f1061453e19488c4a21b231427d832891af0c7c46b91989a1721146b045db81de176a453c1e518350ac649b86590562342c59643cf8a96131a158d14f0fca0f646428b9b065a422c45341ad9fea0f3c0f6849f09364c441588069035a06a439685292219505e40288090b4e155a006c00d004d118e1fd846308c20042767c08d01121bf25dcc9371d9d040e08180ff17714c2e041835e9e6b2dc479a8b40a59f337c0308a22a3eb13b4743430186021d7a6fbc5d31bed4176327905c973f0eac18f85df06be4f442aa808280fb057c9258b9f28b239148bf880f23ea1a3c6f888df1b36514c202840f23f60c7c9678b8f109a3f041d5930b0ace01f43b1530b8756057c5c78a9b15a63f6c7f389010d921b5c5198b690bca501434380bf19c54b3e18f8cf504024cb2925d417171947d61898f3106ce057c3308e4522fe203c6f888df1b36103c8fa8ad315362e3c9f98ff3109a47247ed8bb712d638bc0839096a3eb0c4c6298cf510921cc45558ae31c5e2f6c4ac930b1326492a048cb9f28b2514c9fa8a1b20722efc5358b9b171e39148bf880f0e620244717888711be380496745e78c86179c8fa86330dd20492a57c40b1b2552b642d8804a95713343af50cd8e92231c7cd87b32199300660093df0d0e1a2c2d28010980305f46004d77882245dc6bb54a98ca22dac93c94a4a94f230c304463fa59a0044945823f0c7d529608d908920223a4c372801088d7116c1da81ed25a2126c15883070dfe11aaa51c42f1eb317ac1ae4a2587823d622edca25043a176c307835f09c24662512c361144a0d9217ac0dd000a0bd2512c8c1144a4662a50c4e10eed41fe83f8649023239bc3164bdf844e2f7a33bc9290ced4dde641874326ed527e0d483fea93b1a644ac447b909611ea2bbc06924821c8c2bb8608a9372cd43498b30a6770b9499d54999e7e2ba41cd8b18a92f12dc802549595e6035c5ab5001a59a4002331c6430cc524463a2812088d311a44885493a23e183a901c5d30d9e040c31045b78d2616da834c6f9240641a400849618086171c32d89610a6e12dc070938902a93e4627c8f90a9231b9490150898dd24222a47c8db0bf10b363c682cd0f11521e1d7901a8df7038c0aa46f98df21beaa41c939060a4832a40d2411ef948362e3920ca8d30ecc8c2545b8d323ccaa27c5b524813fe69208ff88d0716fc34154498dd62432a14d279275d226e0f289391136171460d54158876374c663540d8d2636f21c3c121070e1d143d6540385ae0042341c9230d054ff637986ef00214fb61819240822b17a4319862d0232045473053e790ce22ba41fc6d7107d3f7649a8fdca59b115c22c801099c70c7c6714327a59a0c9a9f2c939252e126c24c81eb060601a29eac6eb12254f363e785bd1155073605f81cd030536264928d88a75f18e4284862c823b079408e50b3a61e504c37542978ba60a5c859800722514eb66cc805b041e1d8a8ebcd3b10a2475a9d0d1d303b94d763e592f2a6b719145d65359840e1d7a9aac399061647229a8c30b07323c129a5c3b50e114d263288612a66f1cc445e8cf5066a237a98dc1ed12720fba8cfc751233d4c262d9888ca60724a402e4e2d8fa638b282dc93720b5343e3278d0ea603178490d52ff8cae03ca25ec0e909794aee8cc88c482c732140b14ce98daa33a264fc5012805))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f41d280cd15462e0c654904083fb0c3445e8d9b08160d2447081970ad60b1c00e8e750502264401483d1065a0bd45c18a97170e3ff41d193b7053244040898be307ca2dfc05387390e6e25144a3898312e6269c0fe91e101b90bd620588e1032e366c2b5801d07a20c3469f8d31129225744c18973134e0bd486e86930c050b1e140840b1cea00a45c883a515f20c341a4899107aa0cb4a1580cb072607b432d8e1e850300a41e8840b061a366c470910b101a15ac407899f0bde2a3434c82c71cea0d2400e894912ba25cc4d382f5074a0e845c1828116250b1e546840b132221f488588e11b3615ac1e88699003e25744d382c70cca2654100899f101e0c3445e8f65049a2204a688b87068a032c4714a8d933e17bc20588e11b3615ac88583d1151a2ee400f8c6507463be486b4c65951a2ee46cd880f081623848858c8c951b0f541968029132221f46cd880d101e267c5c182812679267e1e8802918e6298c4c8887d16be38244cf897d0fde2e64546840b11c2366c186888118ca0d242f980d10c0622f40fe83e098e72a344c8887d1b36203c885840b11c22ee46398b6311023236632818d243e0b1c0f891d91345319600f8d9b101e102c470856b22160f44186894912ba06b44c18995134e22f410982c701663192639cbb9003e366c407840b11c215ac88583d1061a1fbc704895d12fa267c4ca82c70c060d141d18213000a31960f893f68c071fbc20588e11b360c342f980d1117a05a40dd86029773102c4c888e10d1e366c2b5880d22160f44186832d1cea0d241c983a3074a00740cb8113129225744ac898312e6269c17a85f301a222f4301843b03fa2aac5be936107e203dc75f91f3171d07f6221844503fa51d2301d2dd19ee180c0fe4a8d881600a44c8887d11c2366c2b5910b07a20c3433091e10d322a345b18a4b151625244ae895912e6269c44082c51cea0d241d282f4858b102c47086991b3615ac1e8830d058a2ee2616d0d125b930a65bb91e116b90b1e205830d07c2487c16390d0977306b445e49a58dce249498f89a493f32494436906e93232644492906f220621ca4d2c9252212440c0084991924a33623ecd2a30dd5197e490865f0c72224c6fe47d589324c445e2465f9242458232ec92110d648ba323c9210c87217483742c58cca3ec40f8921e85031cfc1b841ef900e0a0471083de8053089401441ad85464b147b24029858a06b4014840b044a2df48f08b62835b06b4014840b02be0ac4323865d03de2d8c32f8643170d197e0af82b117c62d046c9865e8cbb057c162464782be009c162c1ad00522e1c1628643a7c62e52162d20f056106b60d6815f00522ee415841ad805206b41128b7d0c9e190c32e8b630d26333a0d6c029035a089415841ad879a2642014c937035a00a43278cc2805306b468789330c9e102c186832d004600a47ea864718520d1410080cb22621f546b889a516e61f6454b8f6b1d7a110416292dc934b193c61647d98bc632345bf42c58046193c01489331faa191c1a280a7040631544a189a321a20b141ba47d588160c343238345185231541e88b0315ce29ec5878b0b1d7a110406685e325ba0a540f88fd9127a1a5c4c788e51032084a323c32d29322c0c1cb8ae68c0701d40b441ad9fde3214205830d035a180c5ab8b7316ea24dc3238af3295e453459a8ee31615191e49b89f91fea2cd43ec902d16ed180e0d6832d07aa43b45ac86470fb2180c5988ff515de0e5c3ea464791f22ee49cc41ad881606b45ad91e116e906b6205830d18a61cc445e8e51035a2d5c5bb89a5124e191c01449a5841a1ed48178348835b17345ae8e53126a1734728840b11b20c3419683d50cca191c1f08029087614ac80a81ad1cea0e8457747e18e8652b23eacc7318510f461e88ac30faa2b6c3f089a5185208047648ab3041a323456747e18faa2b6c1e88ac300462aec56b83d115861f5456d8d9b101a203c567873f18ca30a410087730fc226c41128ae298cb0e541cb8ab318ca2aba4d2c93500462aec7ea8397155d1f56205830d134a032c1a283a5155e012c023806d00de012403587d5285a0d2410383d1158629bc5178d9b11c220343a7868f117a42ec56586651f62268c86e50bb87e2038a837ccd928912696025804700da01bc024806b0faa50b48138ab307a22b0c4d28393074a2abc0f686511c3d38b6407888c934b38b4565804b008e01b4037804900d61f54a1683d115860c34614906f117a174c4d28ac6a0df1d3c6cd503b8fa241f2716c3d11586102c2ef88e10d1e490a3eac3d11586102c18687d51596177c6cd88e1101a1a3c85d8cb181960d2410088e78e7e4ef23eac3d11586102c18687d50ba62b1c470868f12f2032c47349a5a28a25e2473c6390b920d1491683a307322abc55994a515751f566cd830d117a1cbc1e88ac3101a1f541e88ac309ce239a3eac3a306e22aca25ec3a307320e945598abb155e0c1422d92d087a3394c2f786931596220c4d28adb004e12f406b8aaf0cba1f545678c2d07a226c23eac65d0faa2acc6b883951c5a2aea25ec5ef004e01bc036806b0096011c024840b061a0d141a48393097a2abc32e8cb1285a083455987d58faa3fd225ec5ef004e0e84a578ab3097a2aea4d2c6931596102c1868385155e26942e585f3158e0d146b683991575) (ReplayFast.packedGroup 6 0xc8c14784511e2a0fea191c2c7193a0c8c475943717fe15343458c9502fd0c8e64e82c7101a236422992d30aa60c8c40583e907ee30043478e568647154c64e82c71122242c346922706b605fa158c55305620dfc00842c7864632741638c8f065205fc509939518010d6e2aa8d611452242ca698684867f0a342004323883619f217ac6e319010b1e3a3855507e24ed464742c5877e34e2158c74702fe2304400854d24fa100214cc73f01ca531c69b4295901a203ca418b9483e30bfc034416980d24904680415b99820ac2059ce45172900a65f2883923d9005e014899100e62e64059840b061a53441a28017162e40cc813801f05020f446cd902311c102ce4c8828100e62e54182802917320cb449c80b307260e949b08aff133e4b343f48132816726441408073172a00a45cc80170402102c186834501960c14a4187e91db2203448a88e515fe1a3c06b8b6311c619345c38613279e13244339265171d02ae3268eca80e70a040018073002e007c1e8840b1b362384151856b0156056c96e81f12286366c20588e10ad6005c151801f07a225640148aa3061a06b416280b31179056e00b801f1b36102c470856b05460f440398003015625244db8973005204bc1868441021e06b41d48345117a17cc1ad40ab80520a045c8840b11b20c3419683d5030e063477c83e1072624e40f6843b1481000e039840b061a0cb447080ab0006063477c82c707c2044c21d83050c06056a059c0171b360a8c20588e10ad60f4400f895d134e25244c1830d21ba02cc0b48075037630b2001c017003e366c20588e10ad60a8c1e88949130636640558073061a0cb449c81ed058e06b400188bd02260fbc21d92dd19ee07c4059866521ae05a40388fc48157366c20588e10ad601cc00b801f05020f44186832d153e220417a8b77015617bc3f78003035a0cfc45e93ef1ada4cca055c28116ee2a7c1ea8991065a50ac6cd840b11c215ac00b82a3101a007c1e8830d16ba435c3288197031a4fbc90f94a903e202ac5c08cb1226102ae151801f0e9e437445e89a70bae17544a34073850200a4205830d00e62e4454f8af911020bd41c28d9b081623842b580170546007c1e8830d074a3c5c86b4073802e0a0401483d108160c34039832301562bec100820d170645341d0873b1e2e0a5478088e50d2e2de441188e6852b08345c182091546007c10090b5052a435c7fe88e4852b178c8218b8a815700a41918afb0532236419683d5162602ac59e8397052902ae49c83b301550a56191802915f6102c186834501ae1cec78b8aa3002e007c1e88b3d1d7a110496e81f1052a0e0447283e512b2435c4c989430cca084c39988bc87cb102c186802906462bec1a280d716be0e04472868f01961a5c5bc85df24850e065898349901a520a191c299081623641ea88e1058e0c8c77c8002864724e4196839327f602ac0894003861a0f4400b801f081623846cd856b035a22f4151895d134e0d142f990d705ea199400190dc858f005c6cd82a3081623842b5801f05020f441914073802e007c14083d108160b1c6cd88e10ad60a8c0398323a04e0e8c77c8ffc80e700a40398a7715ce0bd4a678af285eb005c6cd82a3081623842b5801f07a20b14a4e4073802e366c151840b11c215ac00f83d1061a0e941c28f170646435c4ac807305890b1e01482c70fd22c4a163c029002e08343ed8b82853324e42df829905ea00a40458017003e0a041e8840b1b362384406856b05460b1c5bc86991ffa424410688b1060a2c4a17ac585002e007c140802907a2102c6cd88e10ad60a8c16382f50bde0c8c53b8af30d323ff44ac820d05890c8e00b8d9b0546102c470856b0f5e007c01483d1061a0e9478b90d721e211140878fe7088606b4a118a7b0fa23f6a17ac0171b360a8c20588e10ad6007c1e888d9061a419c1d283851e2e2a2c5ab8fe721e10b1e4068bd125e50a662df89391b36203442f88aa83fb196c0a9413383da009438440ab860a4b343ea9482804b16fc64988b31972009200bc30d08160d2400e828107a2366c470856b032e04cc3a48ffd061a102c1a488e1032e366c73a899100520a6488083e50376029c0558693288e05a44c089b5002e2e6422082f4802f0c3420591010156511c2f7843b052604cc1638e750726264446c832d0746044c3ee815b03fa2bfc833838109d640a40bd801683fb10ec4cf415b865a0e8c546811281570c3420583491b360a641f280a702b644040dd843b015604cc4708197101a0b1c0658e75065a07f41d183a5117a044c06e872f12da25f40b4866106462a3698d93fa86470c8c577899f860a180e49c92d086471f741ea85e10ee61dc427080f7019200dc8488939213507f601481fd16bd0bd608783a883fb0b1c6cd880d22ea04ca055c133061a102c1a488e1032e366c73a828100520f441ea85c90be602ac0fe8293053244041f281bb0cca05a44c0897101ba0e941cb8b5f16f22cf439f8323258507f63a481970ad600747fe4133861a102c1a488e1032e1a3c6cd856b0196007473a899100520f440fe85f301560bd406e83a502662e0c5af8d3f21ae19844bc8cd685eb102c4708d9b0ad626441e8830d12da25cc4be89491a7e0a648808b8707ca1114332816883fb0c34205834911c2065c6cd856b003a39d401483d1117a)) (q (ReplayFast.packedGroup 6 0x2aba1f4c323140d0d3e126834f04450f4641187e0869f2adc1268a91069e0c8c3a19004869f08043b787e115ae0d3c8458ada869f0e8c3e19076864710f41f483d107261f243a1824d074e0e741d18aaf15762adc21790c51ee20c7c1ae8a511d52507c191834f0f3249321f4cadf0092012c035806d00de011c3e4942d07d2203c3e78ad6887b1f4c56d43f1908a40e21e8c049009601ac036806f008e1f24a1687af049a125483b83f104022aec18f87cf15ae10f41e8836287e30124025806b00da01bc02387c9285a1ebc12680970126125412f9077044e08041f887cf15ae124c21e836289271d0c1909199157e13ec78d8d3515c510f604b8099085e38b456f43f789b2183a1f8c7af20ee1f2412684950092012c035806d00de011ca1683f72332032c0498095027a2abc0778ac307d220343ac86010bfa1a3c2e683f115950fde06587af20ee024c3e4824d092a0124025806b00da01bc023942d0e86025409e8aaf01de2b0c1f48759146217f21f4c7af012e02643e7888d15ad0f461ae80cb0126025409e83c1155d0d3e3a192ca86471d0c3cd824501c200442a88802858f525c922429591fe23f40e1828b052a2edc5658a35158d0a565498a35151d0a2e36a86d116c905ee7fb82ee80fb0b1c0bd834f00fa0a2c45f88c10e7e2e1c14a815b173202441f88b53002e2cb421b80830a9a1e5c16fc6110992321a14acae314d6056c5cc82c716a601f4126828b0e7e2e1c3a18b8f01222d8c00b872f274e0a5415dc8df184a17c4207840d29860842145c2c716a610f41914091a19a1ef45ca407d82f60d3c1f882c716a60f4400b8b2d09260aec03e8803100a15342a99297193a0a2a03ec3f12332056c46c8b9517321cbc45f873f280a2e1c27592d300fa4f4487c854d00d24a5c7518201255901f6678935f072601f404842bb89262e3c0ad8b99058e2d4c58b8017165a0d3c4228c9d05761cbc39f87fb203e4f449af8b408577124c1e882c702f60d3c5a98017165a4fa429d887b05b20b7c1f88f190a9a4a5c1fb82bb07d10fde0ad82c716a60f4400b8b2d092605ec1a793e90a763c642a6929725e60fc42b583f7170d15ae100849307a2056c5cc8b95171e1cc4956453b87e246642a994050dbe1a2445f8dbf266a32dc9b4428b89d64b4c14583e889d74f5c371868689270b1c5a98017165a1d0c21ec17b069e0fc48cc840b993a23121fbc1a307d301a487c817528ad0f461638b5306460f443a1817b10b620145e8834f07d20a2c64e80110dc64c1a1f4c3d10e8605ec42d8805069e0b1c74283e910b61d0c98b88030a9a4a5c1f89199193a05d41af868701920f041d592550f590f461e8817b069e0fc40ad82c716a6005c596919925e60fa464e840b0a9a154c034929707ee4b4c84882fd02ea0d7c4568493035d102e1f89199224a424491e88070e7e0a44169941f19e222b424392fa87ef01a494b817103be06ba1f4c17b069e0b1c64e83e887df079453c43e987e24f442a690f900d10f460ad82c716a62e3c00b8b2d25e605ec1a783f10526019c181929707d22d8c64e81a307a24f4405c85530d0e0fbc430893911590fbe371801087a305ec1a783f1058e2d4c5c3873102b62e6458b87bb002e2cb497d935f04022d043af831323760f420d1c73f03450fa62ef8067162e0fc45a9929723322e7c9918b4115fe0c4c1188f35010645721a7c6a7069d0f9618f909287a3056c5cc8a6b15562b8c1898231274a2374470930d1d5a10f421f8819081e16545ee43a9a33210da1a7d443170e02cc347817b058e2d4c5358ae316c6237447094511032206c202840f069e36621c0d171045634942ca84f286ff1d0c8da434fa8862e1c3478a6b1556323c49c830305c23e4c6da849d162e53545a0843b06263eac8d282291f890b860f28719039f424499c419b87821c22059d443170e1a3c059417b901a35041638b53064603945c3815b1732073c8668bcd101a0b1c5a9866102f6177c1a7893903d629e437186df002105ee0e78bcd085a03945c3815b17324334414880d058e2d4c33082e10336154c1a7817b25a50d3e17e82bd16c610b40c38a6b15c617c446e88df29861a6c206895d129224e40f589a7130636d424e94d505062d0421d831329120dda0cdc2c7039e2f3421682e10d164494342819b0d9224e4a02940b00220bf45f88db507824d92170c0e5170e056c5cc90cd10522f3440688d91d2a03c4264875b24ca1d8c3978b8f0402216c1b192fb0a76155425b82e10f59073e1bf81cf193a1a2c2aa87f52575073e64e82c707020dfc07288d9039e210c0bd80650a9a46342bf93352346502c36487a726ca0f040f681fc839f0b1c1bf8063056e10ac0e7834f075236a497d43a983a228cc97d434fa7a20d3c3fa88c4839f0acc215924f266a07940e7438186fe2364163831f07563274a02838107520adc215835c87530eac18f80e5108605ec03293350022468c7498cf087030eac07294050d161a1c60b92cd0a9a10ac1598ed317890dfe163835b96a60c8e00b8b2c858f056c5cc8a6b15c60b1c40680e5170e0c8c46088c3064a0c841948b41165a155446e868f0d0a1a2c0bb83f9179a202c5ca88450f7a325444282bd25ca158c5c78dbb1bda4d445ec888686470b1c19188bf0e8e1fd43fb817f28aa1a2a191c2c7101a) (ReplayFast.packedGroup 6 0x96ca1682730f5e1fa43eb8ad71fb64bcc1558acb15be348c14842738086038425d84c10a65096e3f192f88457003c559831f042a05540658d4b158e2b0c2e5806f00da01ac02580470092196c021822b0bfa13246de868f04b650b413987e90fae2b5c7ed82ab2072211c56f8291a4ce2b8a139c049009601ac036806f008e003c559865b0086096ca1680970132258429b8ad70b822234155880d11ea2b7a12dc7e3296a086c94687788457003c55987af12c22b5c3db87bd15a637a456741559586003c5598d4b158e4e1c10b865b008609cc0aa806901f64e242e084d729ae14ba10ac0ef1af6085c957413581ee1364a5340e5a4123b2a007c40b15b604d41d38aaf07b22b7c32d81ed001e2b5c765868f12720e4c10a843b1bba126a007c00f00d601b4024806f008e012c07291911fb50856007806b00da01240378047009603947ed840b15b61eec148840b15b604d41d38aaf09d6003a09ac22b155e01ac036804900de011c02580e51fb6025c049840b15b61eec12f8231157641dc10081350646032c10a83ab26c50856007806b00da01240378047009603947ed840b15b61eec56380970126097c10a878704562abc7438acb0646093455b849501ae0a64561413580d601b4024806f008e012c0728fdb042a211404b809308162b6c3dd849304b62b7c12f82311576089c126813507562adc24a801710461cfc55f8325089e2f5c40192e3072204841478551002104d61158aaf00d601b4024806f008e012c0728fdb012e024c2058adb0f76124c12d8adf04be08c455d822720ee080404a856b157e005c55b831f07120e3407d81350196466a2b5c32524ed08ae0078493045613ae48083418d924e7a115c06b00da01240378047009603947ed80970126102c56d87bb001e097c10a878704622aec113843b11f64bc456383b51c820e3a10ac00f092623f43648215273e2aba10ac06b00da01240378047009603947ed840b15b61eec007849304b62b7c275905711fa025c049825f045641dc43e8a6f012a28bc191813b014a187449e8789131e282c398881f042a0d0446f44eb801e01ac036804900de011c02580e51fb6102c56d87bb11fe10ec04b809304be08c455d8227158e13ac56192f1155e01ac036804900de011c02580e51fb6025c049840b15b61eec12f82311576089c04a83230276035c07d8ab7063e0e42275c06b00da01240378047009603947ed80970126102c56d87bb001e097c1188abb158e23f43648095202249e4557813b01f618e43184493801e01ac036804900de011c02580e50ad63f6a148d18f15ad096e12d8ab7085e01ac036804900de011c02580e51fb6025c049840b15b61eec12f823115760c7c83b8201012a0d741b183af01960a42232c31f085e4cb212dc06b00da01240378047009603947ed840b15b61eec126832d20ee12541009086801f096c56f84eb15ae2b8c48b806b00da01240378047009603947ed840b15b61eec1268093086a003c6018ab715763eb4a16823120a9049e1d5812717521bac0f6926a84b713ac56b8ae300d601b4024806f008e012c0728fdb08162b6c3dd80970126119455b8493073a0e9c55d8aaf1a5a248c71c811b175203ec1138ac70d92096c6e68201104a2b0a249c465156e2b8c035806d009201bc023804b01ca3f6c2058adb0f76025c049825f044e08c471c8aba88cb13ac56b8ae300d601b4024806f008e012c0728fdb08162b6c3dd809701260e8c00b849304be2afc55d822708ca0c941c889231822512a275cae310fa102c56d824d124a13ac1ce83a7157611ac55744eb88162b6c035806d009201bc023804b01ca3f6c3dd809701263d44275456ba3222b5a205c40b0a770f6456f440b881644fc55b44eb84be08c455d440b8cb2102c56b84eb159e1f7c035806d009201bc023804b01ca3f6c3dc853b04022b5c04b80991e02223229dc40b15ae13ac56787df00d601b4024806f008e012c0728fdb0f724f1483b44eb80d601b4024806f008e012c0728ad11fb5102e606840b156d124e035806d009201bc023804b01ca3f6c04b8093072a51f2205c06b00da01240378047009603947ed87e526a63a8462f8aaf1e7e2b1c55d81051ae50fc626c8608879343ac10f4323812602541d3813c852304f455740e5849a0c8c07282910e8627e457183c909da235c2808ac71d0e102c56543c98e86355c3d183f115ad0d3e3a18c830a0217746e393a31cc10aae04b80991c590a460728323052232b456d4291864603943a1824d012602543e187c115ae2b3c41188d7034a0dfc65381a3252e01a47728ac709b643e4557835f074e0eac55d8257820a04ea072c3d915be025c037806d00d6012c02380990092095c56b80e5285a203c3df888c81cb0d3c1918743052203943b983c90556350c3d2841d1d090a4614880e584ae2b5c1a783230e86025c04c80e50ee6211421ec80d111103961a783230e861dcc0728c4910150a46191874307920a443d243c9869e0c8c3a1895685231d0c1918c09069e09341238291051a288c1e4886f0fe6429c3bc817902de46c21e4c7430f460f246a1817302de141400843c98ef2200c25b857102fe48ca148c3c905210fa676d81cc84af0d3c55b806f00da01ac02580470092410ca1683e9044e083404b809304ae0e8c1d08adb26a6))) (q (q (ReplayFast.packedGroup 6 0x1bc0238029285a04cc0f78227012e3f6c98688450006092c044808d1206024c56b8abb0132101493e841d083229644708827156e22fc347880705620c2c5248acb1dba478456140998092012c035806d00de011c014942d03de089c04b8fdb261a211400187311206024c56b83ff07f6341c46088c306120ca44068827179a20a440588bd097240ac52285f10c222b0a04bc09315ae02560f7822700062aec0998095157e383c7d58ae30876248c65e4095801e2acc3e883051846216c3a181ef0482147c034893903d622cc60d843281270124025806b00da01bc0238029285a025c04c888d101e14ea014c1ef000601bc036806b0096011c024802915ae08bc0498fdb0f6e1cfc81c884512062012049c00f15661cf4117948b156e04cc049809521de2b0c24a80031576003c559873d045e522c55b830b03de089c099837901f62fca117c02915ae07bc1138003157604cc0078ab3012e0264406822f156e0c2c1488ad311120de442280fb224e2b1c12b8bf3155d10f62f4850120fd0a46406802915ae025c04c8290845f20340078ab3045e00a456b8133001e2acc04b8093012a026444687b715a604f406591e48053003c55987dd03de0c1449c852315c600a4341907d214e117c32e40298a462b8c21e8ac30bc220e40149241155e197c12b8ac68a4710f4561800f15661f7449c83051a66148c56f81ef044e000c55d81330c0620345f281eb11be10147c9849d156e10ec98e461d91be363c47f46039272003c559830503de000c55d907d192622d442290a711362efc55f4523906a29b4918443d801e2acc3ee81ef044e000c55d81330126025418289391a6610f47078abf1dee49f455b8e91092b4f64557443d801e2acc3ee8939060a34cc4418c0315be477c8f080cb080a4e347488ab701ae2aba219c5bf00210bd635c896e83df10cc56b8495108a180c5678523001e2acc0f78ad30fae025c04c886d0e862b8c62087a9158e13b421e82f48c071ef481c42f58e86003c5598c0321de522c56f8ac3156e44e4366807315960bd455f4523892a003c55981ef15a61f5c3a188710ded12560078ab303de2b4c3eb8ec08867003c55981ef17922b4a0f7c097013207bc55f843315ae1edc4458845108e2b8c22a8925121d10ce0078ab309222abc0f78abf0266024c04a8433156e434c0078ab30922003c55989391db2211455780030266024c04a8257027a2b1c06b864124a22b0c571927911fa1b2433f4491860a1252219c00f15660c143f481ef157e01bc036806b0096011c0248ef7077e50b413b87b304020d2461241ef801e2acc0f78adf08662b5c3f48939001e2acc1828003157601bc036806b0096011c0248017156e0efc6378277285a08043d98c25101a41f4422885d177e2b8a219c00f1566025c04c87b7002e2adc446880d101e2b3c3f186b483df1244291840514da10cc0f74491925e246c56b849115c507be0078ab3182a07bc56b87e9060a2e7468141ef80062aec189809701321edc4469039101a211442381ef15c5148e0078ab3012e02642918ae3123623bc406860305222b5a301c91b0fd20c1460e8c2b006a12722b8c7e304360d744608d5f2331148e0018abb09222b5c0078ab3177e13ae4228ed8897b010c1e581ed17e61e740ea81d31ff20bfc7a44495879642b2248c09701321242249c419264d124642387b711150a660b9806885231edc446425780062aec0998093012a095a115c2e10939000e0018291156e04cc049809504562abc09e80cb01ae2b0c2f084e70c9a183a115c003001e2acc0e7c1ed0766196c3f18bf30086387c99f8117296a01a40d481ab211e00442dd8fa51861000e1488ab700060c9455f80170a75000e2488ae305222adc099800f1566024c04a8003089e4b3455f801715be073c56992df01f604ec557811b158e331c56586ab0dbe148c9c441cf85222adc2278abf002e2b7c498843b001e2acc1d98c6d15ae0c140e7883b173a29b476841cf801e520c55940038092012c035806d00de011ca16800f15660ecc1488ab7039e2b7c14c800312722b5a0e7c291156e04cc0e7822b15ad073e0078ab3012602544cf8aaf027a035c5448ac280070124025806b00da01bc023942d001e2acc14c800315ae2afc1828499093e101493e81e511be171440681ce8923003c5598291156e249455886eb2896396c55f801715bd116e12192c10fae1d0c86442ab89fa09ce2f4862c842b178410a422b845609ca14cc7bd055509ce1399038845f0444557413382662aec1cc839f156e2abc007822e826704cc55783a5156e0a46148829915ae08ac81c8ad685330a440078ab31272393457183e10531102e4328c6687c324e447f843b1a22079484843238fba34ca14cc00f1db22aca148c00f156621141488ed915ad0a460078ab3063e2114148827315c50a46492845b15624f52099c00f156607b40998ad7045640e4422827315c6249422d91ad27a909ce422800f1566211c5698743092108ae0078ab30f7a1edc5678ad302ab03a495341338726055455b88c7001e2acc037806d00d6012c0238049060a24e498d8709097a10ec22792cd080a2b8c55f8133061a1f743e894cf285a3f6c56587311f8e0f84333890082ab003c5598d4b158e231c037806d00d6012c0238049045622fc2f081550cb6) (ReplayFast.packedGroup 6 0x14b436e9462806704442178b15080a2c3446f88e128d61a3c9484031a2da33c2017c3c10caa03bc9b7802da6460d8494b84e30c1e184c45f85810ae632da006c22f154600b4018800d15060e741cf8432801b00c40168393045e2a8c0068a9b063e00bc53b83a708b629ea017c031063e01c40178033036e2094a438a8f056a247454985d30c4500c60168393045e2a8c0068a9b14fe0e8c1cc83a514f62a0c53b87d7008605541218264805b01c40068a9b005e00cc326802d08ca1e542e48622805b072453d8071045e2a8c018802d152e0a6c3e08a7f04ba097c10082e90416076c0c788c314ee03bc1e0836084172a5c2128aa7001a2a6c4078a9f0f9e216c76b41db839229ec14d8a7f084a2a9c038818f14ee3504a03418f839229ec54b802d006208bc55187c104ba082c1008071053629fc326800d153604bc022818f151e14046288dc71ef61ba494b932f248e35f41b1418f8006109455380710bde00b40178a2713fa04ec09c88b70ba6063c46e8e2f21ad0726038864d001a2a6c016802f00661f5c2498a7f02220efc53b81c91d560d3c5478625027604e436481db01964bf4787434f80e21934006834f15351256826872a89271094553800d1536005c543834d0c51122e8cc8ac088cf039c0b681ae88cb01c493c8a8f001a2a6c39e87c922a1109696b807085372a5c1178aa30f8241920e4c07124f217244fe4071951608bc551829b14ee01c453d81c91556003454d8031005a00bca1a838315060e7c900862906f204e45438a7f0612032c24943838a021f5c1d987a112222f02158c3b3112d0a6e545800d153601c453d8115286901c61178aa300e21f0c54f8a8b001a2a6c1bf943485233aa412bc867256501ce39e88d7034a29747724071951650d41178aa3001a2a6c038839d074e0e8c5418a7714fe046c1938de1011a142453a4071849a2a2c018802d04ba080412b8a8300e229fc832829114ee3ddc54381c91556003454d8073136216645534291805a00bc86d40718006095c541802d00620974100825f05362a2c0068a9b00e200bc51383ab08ca2a9c1488a930e0a29dc09c813b01aa032c1b292970ab2252484a4291863e2a2c5f691e084af00b4018825d03922aac0179201157a0de453f830904022a1c20c802d005e0d8c53482b08393095c547800d153614041c1829103922a5c39e87c9228d0726545822f15460a4453d838315060e7412b8a8f08ce29fc0e4815f15261734018802d005e1f0412e82010bf217ec1bc875901960c4c543842511ba2a9a1c1c257151e00341c18a9a88cf0a4453d8257151e08bc551800d15360e8c1c1862886fb17a45de41158fae140432481148523095c547800d24522a6a0e4c15f1526003454d868f0d262a9c3738919251e23b443c8d1708ce00442bd81c90e51095e30a8586824f2494093846a845f003454d87d31966161c006905b153500361178291001a2a3c12b837d152e1ed49d58a7a86fb0034547822f0522409212bc00d151e08bc14894230e62409454b422f95460a441178aab06fa0034547885d04ad0df61178aab153e1edc0068a8f052200c401780330f1a1e3c45c88451d3a243c541843b06f9095e8848035121d08be12b822f153d10ce53d811114ed095e12b8a83092a29dc1cf848b14f61eec219448b8a462a5c411873f18d6122a24ac257150612541cc839d14fe044453d44958c06125453d4603806600c47568a9704ae2a0c0178abd1a9e29fa12bc00d151e17a412b800d151e19245d684f909fa03dc3018a7b259a4972301c257001a2a3c24a83932001157e2e387db1f9914ee37481e28a4700cc0188eac84af29dc12b8a7b074e12563dd8291006200b4019825f045e34943c782e9153e2a5c4228f2a84af29dc12b848b94fe0e94018802d005e00cc7568a97045e04e454f80d70e7e208c7348a8a84af00c4019822f153e353c12b4433806200bc929942286df18ec87242b1819604e453b4291852224945554291852224e454f4291852208bc5514291856208945558291152e314c219429186de0a4453d8031006624d454f8847241510ce4958aa686df247c55542b1926a2a7a148c00d19ce2a3a0f7c33d11c100360f7802f006600348fc8a8a801b003455180310066465c12bcead152d08be01880330f6e5072006c15f155608bc3bd80270bbe193c3538257153e00345538c5305210036013864f12520032148d0b9152d095e8588026845f00cc01887af04ae08bc3ef8aa284af349454b422f8ef6231c97981ef9526174c4fe41338f921cf42808d150a5a168404cc5e90c55025e18a8ecc80a3000c36886d31b2a478415286930b9a2edc4e0809700a206540c585ff299619ba04bc00312fe17342af409587b62402049c0031b9a041c791890108da0dbc887406f96de2d845cd8047227101b65a18b5123c22d1a035cb6715ea369c59b404b851a05e40b7854b00d101260f091ff1dd9011e5398b6e8053122c92f827e80371a6c7db400f8006006c8b480408007000c56d800f19822aca001c049009601ac036806f008e00a4a1680030f7a2b5c3d9809515a5000e0498ad702660124025806b00da01bc0238029285a07bc11380031576025c7ed930d108a026455f8e0f1f562b8c21d91bc813307bc04b8003284e024c56b8f8115be0124025806b00da)) (q (ReplayFast.packedGroup 6 0x2d0459b814920962cba0edc34f2645039632d81ed07b22cfc1e0868f01ca2cd43498b3101de0d3c21a8e370c26148461840e58cb607b43478ecb07b22cfc01781111606057c82c8b4116621a7434d80e50dba3bd429140e5801a000c32d81ed1d962cec521812f166610cc36a86d70d9230c42d88fed176e01ce8c18bda805f044458187af0f761f040174071885e04441e081ed00e100be3e18b37167201cc59d4013805e07b432d845b00264c8c97e929680270034001845b00260e741a9893916761f0c017865b01ca2cfc1a88b41078207b4521811116620f3c2498b350a364a5c2918b330daa1b5c0ed8c310b623fb474d8e0917fe3f0a0edc68f191e39140ed8b368a4707b432d851b252e039464f846528a5146e2e086a90e49124e1e78013073a2cc41a98939167600bc32d80e5167e0d445a086930d9a2ccc2498e45166d124e22d8013073a00bc32d80e5167e3774232c65b03da0f041ae835f043a038477285e90e82135c27c85c1098e15cc39243cf80260e74598835312722cec017865b01ca2cfc1a88b41025e10cc23283cf16691196009839d06a624e459d865b06a22d0464f8d3d16710f3e1e78b3a88b7004c1ce835312722cec017865b01ca2cfc1a88b41025e1b2421a8b3108661b7459a83cf98722cdc1e7929711fa1394423813316710f3e1e0835d06be087477285e901c213943a084f9079d10ce001800d16622ccc8998d3d1e4611b441f82a886a7004c1ce802f0cb6039459f835116820f040f683530d9210d42198b3b1d964454676849a886b07b40db80ef2646289421581d51c96030c9574433801a000c009887d06a60e741a88b41078200bc32d80e5167e07b4521811108664a5c20c85c11f861cb43548149166910ce21285eb21fa126c9dc81d71df6167c36f8fbb0e590d4e017865b03da04441e0872b272e170494b8f5886a3004c1ce802f0cb6039459f81ed02220f040af892504d60bdc90887270b824a5c991829a85ef24941e081ed0dd6117424d8405252e17046e7913c84d724940f687d9272d00be001800d05ee004c1ce80331662466452183c1025e07b432d802f10fa171c49c93971d963fec64a85b7166900be32d81ed02220c847e182f700260e740179199118623041e08b3b06a60d4446b87c9166e203c2198b41086a211422d846505d209ac24b44658642397a22dd29709ae152ca3044358222466427d88c123aa1eb2219c925220641bc79d8bcf1df50d4632d88d900662cc41e08b3906a22cdca2991190e62057c6278b351cfa1a4c33a4351801a000c1a98b3b03da46644608a4302220f0446384db0eee1dc41a885eb25e6249459a814916810d4e32d81ed11b2466446188c102220f04219929708560d441a980570b82135c2ba843502b244f426394530a361dd2219cb3b03da23648cc81110782231c2128925168210cc21a945308b6099459a445b801a000c5218148886b466446188c111ae1f2442184d7188d10ce1e0811103da1094492865b11b2466419088c311820acc24b843b26823e9c21984db096e514c3d688d7267614940ab443396822cec2198c6d167110ce27d87f128c10bde009839d02220f0459f842f03da24c4038c435086500ce8cc88c30caa0bda017c7af0f76235c59c4013805e466419088c302220f040f6865b069e2c1c0098405252e10b42178353162a054c8d191e116161aa42a440138cb60d3c0888b03002607b419083c100660fdc0388931086723bc212c4a1056643f21fbc65b03da24e4765930f1ff6126c0c786eb2682075c37e434fa332230c17bc0ef07ed01c60888b0b0cb607b41e08071162e44f4492829b9f7643f2038c321160a3e0c36486cd1dea2c22019d1990612044446390591cd601c458a8b1104ca00cc586426589b60992019cb0702be2c5c32d874918a62c3c64f8fb3006636b2009c1ed02220c845829199078217042dd929700263dc4034829b162e0bdc6858bbe85ef170408880131ee201a494b85c70b7607b41e08b0b069e128424d85eb05ee0acc1b2801111de03bc0eb8fbb03c50d3e006800302220f040f685bb0b824a5c14d8b170b8e2c441908b05147624c40a48b148537249488184a12806126a009c3c103da196c14d88c70b82300c8cc84db04ca044458a929700250a6e8cc84db11821ddc3b883550a520562009c8c311822034009921b0db5099646094c7299108be0f683c10e4e14ec92c86e50b82004494b923484172494373872683b708741ae41c9917e31e20c7c5c7261e3fec0a5c6e50dd20042072c1ed02220f0449880e5294500ce0068003025e2c34019815f162e23645838b031476231c347869d0d3607b432d832b1d962c247d98b1128d63dcc46f8f23107e37d44a58bb713da365c5ed4033800600345838a3b1616405472285b6805f00cc1e0802f06bd01c632d819b0b8e4c3c17e8c94805f0384065811100e200cc01783c106ba507c7328bd3124e2c2c58391df0bf62c54347921880e30444019802f160e0f04463835d06be087406580eb01c23b940388fc30296063c979876b1616249c8ef85fb162a1a3c6a3418f89b61d046a187708297136c3a087c909f635e4296814b0a6101c61ea8741105a152c65b4033805e00cc94b8111085e2c5420288c709ca237c470880d0d1e405465394c703da170432d8e590e4a) (q (ReplayFast.packedGroup 6 0x17b21a7c071005a07b40db8649005e04442e08c3305a60d3c39286c907b623848678ad887b7433c58b8b7d16a62e3c15f8ad90cd60c4c1ed93a4869f004c017802d00e207b42e08c3305a6019c46386490c2a04441e0812f0d1e15f4470840521fa1c0c77a84650fda4bb405642d397262d445c6902d17350a5e3dd8b88816746640594279839a18ca135d29f00d1076e0168649078213e40708e0d02a503963248501150a383431940ad800600349398daf015a0c4c5df8f83088201bc8e48597000a3ef2056cb4b169228f4582406f800600341898bbf1f0611047f9874d2392165c7de807b015a269c13c402d80e200bc016806e80fb248c0af83c108320c84650845500fa3b6c0f08183016703841af409585a62802016c003001a057c0168e5102220f040f6865b124a09ac03e8095080a4a5c2e0806d242244f418986c90d1e22f44708b7b162a2dbc5338b61143e19ac6e181650b1902560af90fd0bd6109424d8fbb27721bac393407d88323382016c3c10caa03bc9b7834f005901ce32a81da80df00bc009811103da196c039807107be019c2ac85c101ca24e40378c310d923b3c183807d069e10d203ec3c1065a01f41ea84190166125c04a843b12022b62059c003001a2dec5b78b9b172649a475b846d2506426414b406f81ca24e403883df0b821564039865b03da00bc009811107820cb434786b90afa01f41ea8419064202cc29684ed012a01ba1fbcb090f862daa1a8c00319b60d4204ac09507ed02ce1ea83f7012a011c5b788fd01661f2492540958006394447088dd012a292c63a8b5724e2062c3354095800600344708095149e2d945b592711bea062c02884d487ef000c5358b9b16c62dc472b835111c1039603883df0b82019c039865b03da00bc00981110782496435c80e521fa106403e40e5878201cc03883df0b8210bc1fb92590ae6160432d81ed260a019c07292610a5a2f3c42d84c32479039621783c101ca01c41ef85c124b207b432d872b0ae6160403392a5212222640eb849e885f0f04072807107be17040f6865b0e5649642c080670222106424d8453002216b445587db044229a2038c93100e10f7e32d929703b601cc0f6802f002604441e083df0b8e3b2c1fb8fbb06423b921efd297078201f4190904b06a602cc5aa8b6516d62dbc61c8b6686a72df45cd825f96c62e5461c8b86816700340018e511d6e02cc66d8f2304be2c2c5bd8b7716e631dc93693c31bea203c74d89e91b3209962d9918084bf003466d8eb70d9a331c04980fb170a27240a940b398ea37ac47e8901108a10ec3a18bd7092e0a3c500407d98ba02cc03e80fb02a6032c12f88cf13ea2d5a12fccdb1e46097c5a391df16a1097e00680031d6e0c4c7c1874d0d9a011c74d8e0916ed02ce0018a6b16fa2e6c5b18b9516a61a4c8f091c11b8645fc7228313081e12a4830407d9fe6331c5a340738cb607b41a9851b252e39ac9cf9059005e004c088825f00fa00442dd872504ca01cc0598eb713b24722132c1ed06a6196c12f8111002600bc82c851b273e4a5c735807d002216ec392868f0782412c13280cb07be19ec21784ff10de4dea217cdeb1b7a3baa1efcc9d28420382132c32106ca054ca0f9315080101f694b81b100e60c845fe4073801a000c03e8b5116a62d145238b0516862d346fa8f2324da1f0c4a58bb713da16cc9e1807280fb000c006866107820c4c03e8ff30e9a11041ef8e0e816702cc5cd425f8cb607b41a9851b252e39ac0178013078202243ce803d03da196c28d939f20b2044412f807d80fa2e6a12fc003001a0f0494b8265057a1984196825f085e0c4c7f98e0f088247241efc0fb19fe38cc0a9895b00f626f40758983134e22f403481fb05260a0c0dcc3df07ce062c0dc442f8006003415e8b51168a2c145a18b4d1d6e3c8c93687c3129627b42d983cf11fe31b44228b4b0e8610bc24b9223101a237446f888d03320bb46e0442f85d20b4c76343cf887623ec81a849684bf3e0c12f890086a700bc36486df0dc600441a983d917363e0c5a8841908a20a3c786435387821b7c371801101ca196c0f6879d007a1b2482c802f00260444463807d1f0623f4480884504be101494b841911be46cca638f4284bf10ec1328497168a2c145a18b4d05d237343e1837304bd0bde58387c316b909962288f0d05a6125a072c65b03da171c7fd8eca812b000c690926d06a100be001800d002604441e08b0307b22cfc017865b01ca238420281db012a057c5a082650d921b7447e890108da2ccc89982f71aaa20fc6484265800602540af8b410cb60f6459f83c1005e004c07288e1080a076c59888dd02222c0c521832d04ca4e7c59d8523102a2ccc17b835191d249c217bc003001a23842078b3111ba0a942028a43166644cc6de8f2324da20fc0658fe717b60d9447f8bb7040241d2132c0950cb60f6459f80e511c210140ed8b31118e0c248cc8ef5226609946d68b36812b2cd41a880030cb60f6459f80e511c210140ed8b310b9a290c19686c905ee19a43358b41012a37921a8c00d00062cd432d83d9167e0f0407288e1080a076c59888dd03da290c088832d06a23eec1a9930f24222cec5a08815029249c40ca91de86a7171c38b90fc86a3003400180e50cb607b41ec8b3f0782290c765872718622cec49285c11c8a) (ReplayFast.packedGroup 6 0x46c7288b6501f60d0431043d787822dec1ca8b7916fa00b41b381ed16ae063c975865b1d962d9472886c90d1e3c8c41f8dad120211b447083d70f4d0e56112802ba27e24dc59089430056058c0ad8cc110fa26c2015c02b080a422c5b9867716f60e547708b76872b00ac93e8395090a12c21cac8270b8a24dc3f288b4805700ac5908cc11616422c5b98959072a20346f68954872b0e543e68451051e341a1cac9591266424442d845303ca2dd424e82e907291f364ac8933114e0ba41ca8b750f9a4ae21cac02b16423304585895b166a0e544ac895721162dcc1069164914f4ce42df85c5114e00424aec303051a4d5a4adc95912660fa61db8cdf089e0fa451149598cee2dec8458b7316ee24dc0ad8c5300ba2dd2015d08b19820c841e184191e3e506482e802a92af3304585908b16e61ed44aac90916e9252e3a191470bc244324a4c84d0865251e63f875a928b00bc10d8f45252d249e39e8926928745645bb493f864231c244fce631ba2115477885a50b52227a49ec42f133208e238fc71d0e3e17aa49dc39b17ed24be02a89d69257075c8e5459d81ee048482f44c389ce14cc29b859d0986389c90d46b18bc21ac2494d41f1015249e3a093891531248e18f9486878b0f148f5491d810618322edc5e10bb5246e3a18e0a9233138419449178e8a51823f5c7eb265d24562768e66922310dc1df84e91a5d243e07888d51c7e01a2486c42520f5242e07681ae91eb07546be48f18c722dba473c8471fee221a471c74101c1231e04683b3259a353244cc209082227c244bd04927bd22460cc851a9107230427d8f8e90f32e645c3930d171d21de9fd834290bb01c445e48399f5a2c4c7af8b3c906b22e41ce879b0b2e3cc4217481f88b610ba3fdc48d13051fd667e8b5a857708c4082839b012e0de42248447062a0c5c15d47978cd619a47c187968fe310d416947ed884a0b4a15dc5870c45025e082839b06f50036006809681270034049400380060aea0d6c00303591f860018ffc8fbf003400194be877b003400183bc8fb3003400194bc8fab000c7f245b7801a000c2db4103801a000c08147bf80064eb23d6c00d000638ca23dc00d000611ea3d3c00d000632423d2c003001a4aaa02dc00300b51e86001800d21691e6e006800313391b86001800d0dc10aa6006800305511e660068003218d1e5e0018de48c17000c3054211800608423cac00d000651b23c3c00d000651da3bac0031c111dce0018e708edf00346d9476b801a3f223adc00317b11c1600190188e07000c9c84701801a4b8236dc003001a33ea35ac003228119ce00686728d57000c006896a8cff000c0068d848cfb00340018fd88ccf00346544665801a000c6254149800600340a4465f800649c232ec00324dd164600680030b21196600680031f1918be0068fb08c53000c0068fe88c4b000c7f54603801a000c4aa4599801a25d22cbc00d2109163600189d48b0f000c7f845758006334a2a4c00d211914ee0068fc48a53003484b4525801a000c87f4523801a000c80b4521800600347f3451b8006435a265c00d0006132a249c00d00063ef2005c00d00151236006894488cb003449f445b801a250a21ac00d127910ce0068003176d10be006800312c91096001800d1d350f7e006800312950f6e006800312b501ee006800300f50f3e001894886a7000c4ae4055800601521a7c00312b10c1e0018bda85a7000c6cc429b8006402a117c00d1275076e006800318f507260018bba836f2c3c5868c531621067e2d686fc8283196c9ff4133a48225e2056c5d30d9a2fd2038d3b3169d01b69f98b8e80a31fa429640318fae1d0c0cf402f877e15c2016c02d00a24adc00986e7124a4e6c43b890c802700b43248051193e4adc1e0818f00e206dc0178013022202b4202929708321704018939b091a03ec347857d02660d4c4708ff316a100c664f85011cde0d4c2f4863300da2304018406d9a6a01b2056c02d0c92014464f80710a024adc1e0818f036e00bc00980ad0d9239bc1a985e90c6603ec0a088c1061223f44228f270f590506028802d0c92140431983c106be45b446240ad8a0219241394051878200b40c781ed0c9206dc08888c700a21b74979851b1dea4a5c1ed81db0c5e0d7c1ae81410bd614cc9038d81281501461e0802d031e01c40f681b70c92044446380ad08320c84117892500a23eec38183db03921fb41a9940120420c1c24b843b08a623fc00888451f963604401405180e200b41e0818f015a10641178925064207b40db8649022201442e08f6d0e4a1b24372801108a20a6c24b8b7d17360afc56c809524fd0146038802d0782063c0568419045e249419083d503da06dc088904b06a637ac14d8c310b620b4c1a788ff2496014463688f116fd01460068a5f16222ddc5c48b8125aa01421a7d273079e23ec4ff8b8085a70c8420c83c1120210ec135946507f50a6e36486e90dca2404008828f17a9063e0f68649031e3b2a056c02d00e206dc3248615005e004c088812f069e4a5c16983df07b608bc492835328b202b47778ff2845f01c40f68649036e04441e0829b045d0f7e32487010e1608ba1edc6491dea1192169c02f005a06dc03881ed18660b4c1a792970c9204441e083df07b61b246188ef51f7609aa1efc2d311c230a40368ad9205a))))) (q (q (q (ReplayFast.packedGroup 6 0x24842344a73a39a10ba537cab5062a0dd23f3d29b00591f861ca8b790f6e294c42388dd110a158c448477d832a1ad2358c7e30d611d56397873116e61f8c98044cb8912123c1b2437396ee237c1518a5305a6360c40685cb09960dcc3aa874f0bfa22f40f980a9086a1f9c5ba885b0f9e171c49c88aa89970a8c3f0437394a6237c15187590fc10b8e3f78a5316ca42ac97b926d1b7a0d3c19b88bd095207fe39c845a82732dd41858139082245dc1a14139872a2de45be830b0e9a4d543f785ef14a629bc11a81390866282c5f584ca827329bc1b98a53072a2de45be81ff16160c2c3a693550fde21448eb8c9719fe22dc171843b02722bcc98d8b7723821d6c4454373846a089c529839516f22df40ff8b0b26aa0c2c3f785ef0f6e1dfc3be8b7711fe22f424883730a7652545798ad5026d29be529839516f22df40ff8b0b06161d349aa87ef157a0a144288a19261a1edc5b98b7712720c14411920c850b17bc212843307b60b4c505897b24da23745f585691c2604320ffc30b0e9a4d543f780170bde1eec44c8231143210cc4d08a0b050a2fac0ff84ca94d31ecc5b94a598eb2523a3a8c4cd0ea2003445e4a41819e17f2486c69d06ce42ac1ca8b7916ca006c4078a53255a237c4868399073e2c8451ec02d15e5243639a88b90f7a28c451984f5053a22344438f31121928ce45c873309ea1e1a518cd551d5d21ce3cd8849106904769ea811d10e523365c7815f16e917b65b9815f170d13d608483770386373206dc5fd27a6036a1f5cceb24da1fb2171c373120233fc21282d324da1aaa128c30b0e9a22f46bb87ef06f20ddc09c8af124da188c2ba8dcc82730c2c06b8fa30bf604e412885ec857f28945b182bf05c639f41f542e3a98a1f2439e91270a0217943d482e327fa18dc52a868687d72d0457f8b71020a2cb406b815b1732485c3bd8e4f136e0fac3b28623038610bc4ee88cd09e90afe6018a2516c62cb415f8aff01ae2d8c5cd8ad90bf528be2f48636944f219c4b34a258bc24b9a060c7c90e7a14042f481230242136c06084c6943f10ec22c845711fe21144b3494b83aa3aca48fc5e10c12183427180e700d124762f0891c92331cf475c4883860a216c611843711060ea22f3c919181506063988d25059a24f2003c007044a2d02003c007167e437c0c04007a11606040038b3911b250cc88c4007800e060659880810055001e0c080070fa62aa47e783c3123e2c644a585e68303060459f808128662cc2003ce8b166202046098b3e8003001c000892e942715a43f04a0b94161a5c3498a4b060d282e5298b570d360c1a500c21b075a38c406585fd116e39443c58d4b044e43020d6cb570d3a1a6c52988bd035a237a2f6c69d0d3617f41a38345233e07d420884aba3b20d3a19ac39516f22d5c06b85fd09920e942fd869d0d360cb4529910b060e261c19a8e051f4627fc45c949b099a12945b984ab001e30f2255c39516f2236412687c30956418c2f644ab8f12211c7a88ad8866b0e545bc8b5701ae17ec34e8a530d36442c1a789930bfa132446c82011402002426684a5095212ac1098b73066a0c2c3e188df293620347a8877916fa1f2473685ec9403035c2fd869d0d360e94885834f13a20b4c50083450e7607cc21a4a0181ae0e942fd869b0bfa0cd445e919f09a527fe1d280d71c0a33541a5830f086a10441694519979a424445585b50a31082e32281ed041527f640b8ae511bd27b60f683af0832113c24d8939252527661408149164127565798b47073e3f7c22083131b0e1eb24dbc30b103926d603d89ae8d07171c32694130dd65204395830303ca1a0c008499d875617142df92cd27c920f641e8be092eb0c14748496d8c764c624b5c9390fba0c14a2f907c92cb177439f91508e8b1d140708cf092c302941bb46f9897e202a331c0f91c190206845854111b2089489f8081126e330433185e782c626c40ad40818bde236416885e70a8244fc49b92490102198e112805d23f502061ca86930bde020446e880f16ce364457a45e79d42179a325c3fd1baa10021f4c3b7089e0fa41c58389083a07344e582488bcf321433188d9227e08948fd9453061617bc16883950b9a24dc32585e9117a1cbc8a784f90bcd05760ae80db091a25ca2ffc021003a17fa234cea519461be4234492f925e134a0c4c0a70312059a2b8c5711cba139494b4837906e247c1db94850ad6337c2d6914a8f630a943f04047881e1482015c3d9004f15043d88b61044a011c013802b0b9a422c5c2913f1656258459f830b20b63ed45c649618cc6011e3d8804705a20894660913f26d9011e1128b9b008e258492588fc92c31ec41128b6f273a2e6c023861f09da1f4c79482251736011c47e417982f20ff23d8d4330f61257e333875e870f0e1c43792cc8f6332143d8495b89a21d7a3d8c22521163a2c58a8b8517262e343d8924b0046380c59f432b8b6601544f640278656009a16dce3120bd091e16d824692b31d0425c87708fe310d44c740d981a203643f849578a06346a0f4c0ed03d125561d992da9287427451a493391720c3c188875f0016257a481c3a31d1122fe45f860c83d30f2c0f448618bc218323f2c24b1206218440247cd89fe16f429a46fb822e2ec2310c043077239dc26c93890df509ee13d82af04f912c61dc8e1e890b) (ReplayFast.packedGroup 6 0x5345bb82fd060624e42e382bb0296190439581eb03ca01a4008854709fa16ba15dc39516f21474001814d16ee0d9c0168af30b8e0c14585893914a62d942ed88ab0f9e1f6c5ba8b731d020aea2edc39516f20d9c0168af316ca05345bb851d101a23743478bcd0b8e07ac7a780ab0d9239445fa44c1829a2ddc49c839516f21ebc1bd830516161f045b985c71f990dee3d7814d1dae2dda193c51d029a2ddc2248901038223fc42281b100063fcc1bd8b47044e0c9c0088451051e21a2193c51d029a2ddc22489010d923adc5b285bf14122bcc04681c100063fcc5a3841906f623fc4228939151a2dd41188b0b060a3e4c453826583d62f320a6c51d000626445be85db16ea0c9c59a89ef168e13043a1843b08a2114c4808011029a3adc0e08a8a829b14744c88b7d0bb60c9c59a8b750c6627bc260843b168e11442298011150a2d5c1328af303da0f0448086c911fe211420c83211bea294c3d686150b964f0c1f5881711ba237c347829d0542223448685b116e61c94825814d1e86151c2ae426580062dd431991c119fe37d45298a8d0f5a109403d8bf9020a172c9e189e913360c541bd83eb0476205c1324a8d8e863adc0808a8b96ca2f7c1bd4a8593222df428e85db16ea18cc4f784c1087624043648b4708a2114c0088327166a4dbc5798a851d6e50a45b24a85800633fc6fa8a530f5a10bc5fc8105117222ec0068623094a28947238b7293df0c9c59a851d13222df40018a5307aa11041898ff3078a33fc8e480fb078207b4695848516ad13065a3851d13222df42ed8b750c6624fc147874317860c841938b351bea294c542861519d23adc21289b913de130440b881505a61da49e18b5689830cb45a38321166a237446f8199082a014c14e82a10d3e221c486884516e6343493d84c1018d2a162ed8b7516ca0c84488c74329650c9e4888b47089e0c9a488c51d13222df42ed8b751222240454286d705aa2d92542c99116fa14742ed8b75122223fc4228cff07aa0c7c529848516ae04fc9608c67010a10dc2a392388c6721f41ca8b790c6631da488c3ab063e294c21d84452582509464d813f16ae12142c28ce90022048c5b245db8a3a26445be8a5318a631b44238b7311fa070c5428b35063e0eac5458b470886176c2428b57122204fa2edc6d50bb52a2e28e84191dee0f944f6813f150f03d45114a85872a2de44c88b7d0a3a31b43db884711fa070c6298b7314a637d48168b471dee2c2c3cd8a3d8462275650c86aa836706cc0ee4633872a2de43e18b0b0ae30efc2b8451d87b22dea1c3cdc718a225e4374924685ab185418f83ab070e2dd428e832705aa2d1c5bb8c6d0886176a28ec64108ae4b340a582aa85ab26741d5831f0712326c19393e50246019c74280652122209c28e93390a8e0b5400845db872a2de463688470f6e10ec22288fd0712144e355822714310e1e1d5831f0c8214042f48bbd0c66052c1c39424878b2d1c1ca8b7913aa0c4c3a643279936108c0e68bc2855f04fc19382af1bba0f12193c5c91ca20c9c324900e878b04fc5ab82af0bf6032c1f242af827e2d5c529868f024e27b494d929116fa2d1c5b28b771e4620fc242413f87560c7c7d083c520360f941ae80450a261fac03485e1010639945b982af0c9a1364304868f1c8a2ddc4ce933927ba04fc9f245138c9a28f21e2d297085649043268a00873b03bc328851280070e545bc8393067a000c5ab83c516160e9c1ce8af3166a03bc32885db104a2ab41f243c5867a000c5ab839516f22a1459a839f15e60856077821511864abc21583c4950b0cf418f800316ae10dc51e80030c9a2d5a541c64d14ff0c7c53dc437147b1ae4500c5e119962472430c35910c10bd60f6865105ea4a5c0394003867a0e545bc8003166a0e7c51e43d793222df2001c5ef067a0e4c1ca8b79063e000c5b983d7025e0e9c585821b254e1b145ba8d4f1a5a2ddc5be87b7108e28042648dde87af2bcc19e800316e629ec5a385ef0726294c0e7929b024e2d947288b7d1e4620fc1eb8b77090b3f04212877487af07b42f79291090a1a3c6e581fc800729ec5a3833d072a2de41eb83a700062ddc49c8e4d16fa2c2c19e8ed907c321141f0400396160cb41ca8b7914a61ef44078e450d36000c5ba92c108b200c21ebc8d914f62d1c2f7833d072a2de45298af314fe2c2c09387c116fa0f5c5bb880f1f821dd42f8929b16ca3c8c41f842487af24e41eb4a7f95e6044419e4a7b867a29ec53f8ef716e529fe19e8a7b07aa0cb41c9839516f2294c53f8af3073e2cd420c844f069a2dd45418b771272358a541c7310f664e9c4078e4519ea237c34e82a10d6929fe19e811114f70e545bc8b0b074e0e7457989ed16691d5639891d70f490cf619e8b208df7078437d433d872a2de41cc8b3507260e8c58583a515e60cf400b8b47089e3c0c5ba931b16ee1edc32881cf0eaa2dcc53bc80f06771d7419d88de94eb19440f680430fae07a497e827b00d1267e32885dd29490cf61ca8b79074a2bcc1cc8b3507260cf47538920867b2d5c1c9839516f20e8c5858399166a0e945798b65133e2ddc00b833d168e113c7818b7514ea237c40781cf16e529d61ca8b790f6e07b420288db0936467449282e9217e2df24cfc99f089e248600b8b468e130c14384433d91c20cf46de446996fa)) (q (ReplayFast.packedGroup 6 0x5ae1ca8b7910fa02d459088df11ba06d4423884d109e2dd43a181fb0d36158c5ab85e11c162cd49aa807b135e05ac17781f1111905ae1ca8b790f8647140b541fb880a0e545bc887d016a2c84529889105a617bc2129355166a0c941a683fb161602548ce8af3292a0cd46ec853a836b0e545bc8a5311fa23fc0fd8307036a27ac03c8ff722ad07ee1ca8b7910fa1a6c2b18b570fc222145ba81f1944a31da0dac1c305a60c1c21289ab0b324c84944817a828702d459083d916f626445be839516f2294c4ec8b47036a1c7438b81fb22161c2c43e80a103e2237c46e8405082609140a187c318ee2c2c8938a25069a2d945058e51166a33a441f82819bea10ca122c743243a000c1ca8b7914a601a41408a95051a022c2628a491a0e0fec5de94a7105e0c241928b6516ae39445b98c77166a47f493692e91465050e2d880b516420f645bd899116fa028452989d9168e06d438e871703f607c444682e9110a213c42688df0826101446e910b0e421c2c43e85bb092e1d0c0a1801100320a3c173803128820fec7e982450f920b1a0a1c1b102de10cc51181af03b2282c0a18dc7025107ee1ca8b7916fa000c2d88b7518a6211c3db8b73110a203439f8803100a166c2b78557051a0a3c93e8c6100d200445ab816f0272288c59a41b5836a2dd44c88b7d07b22dec05a8a5313b22d1c050874303e2237c20281fb03d6079414085b90af65362140c069152a0a342cd855703060ffa0fdc39516f20f645bd80b51642264446f8405036a2dd48858b7d0b6221f4050849d09360ba41408889111a213c3e18b0b0796449c51283bd15e507c63a1880d101e200c5b9859b1492329a0dac99116fa0e545bc83d916f602d452989d9168e16c40508c53108e1edc5b9888511162034174873f100620142b7828d24fa33e40344131926229b4515849903d607c2050c39516f202d459080a1067a0e641d183a516f62cd45858af312624b3409885bb24b104c649886c117c21afc2188cb4814302d459080a116f604c40da8b770b7e0a9c49041b5826226445be80a116f602d452989d9168e16ec153413183f626440508b7d026206d45bb41fb872a2de44c88b7d01422dec21d80b51642294c23e848312722ddc63689d9168e442c47f890119fe113c4278b35061647246d18375085e10cc3d680fb1ed2041c30c88bd03f614a44b484a303fa4d441f580e316ad06d61ca8b7916f610ec05a8b2114a627645a388ff120233fc227884f0d922cd418591c91b461eb47b481ed0e520a1439586511f7504c61ca8b7913222df40508b7b026210ec05a8b212672203446e868f036a23fc480844f0d922cd4394830b2392368c79881ed1ed21eb2050c2d513222df416b80a0864f07ac52842d7926210ec53684750d7e32bc39442d581420abe2e08a6c854f114468240a192620282098c2d702620a9c22f85bb00210a9e5be82a7180604c416b80b516422dec2dd801108a62482153c1310b6211cc24085c705032dcc174839516f22ddc63b888d11162034407884716f62dd447b8743100a0a9c5f0413188e61204174839516f202d45908a5302622ddc1408b7318ee02845bd880f036a221c446844f08aa162c59a8b7d1c8a442c9aa830b26a21d342b187ec85030a046018b7a850304c45bb80b516420abc22a8281168d0abe0988b7708fe0b5c240843b016a2c845298b7d18da2dd439e8f5d05fe0abc22989d9168d0abe6368b7528de2cd40088585050b0c2c1ca8b7914a637d448086c90e5249045ab910b0fde368c8e48284826304c416b86eb16fa05363648cec827f20f44794131860a2c2c181847f08f212041ca8b79016a2c84529872b0e521c54347924116f62d5c098801711ba1fbc5a3880d0fbe113c4558b73166a1f1409c413188aa248205ac14d16ee24e405a864316f902d60a68b770a3a02d459a899d02620c141f093390bb609947c941318a3a000c05a8b35064e05345bb899d161604fc1578b5715e601141b98b75078a2dcc16a8b651ca2372479193c30fb6102c09893810bf904c6065813107ca47e494b84ed296a13940a0440b8756102c212898503ba04ec09e80fb01962a641f281a5252d102e429915f11fd0b5605a82d516690f161b98b750a3a02d459a813f055e2bcc5858f6f25aa0b541decb5714a62d947288dc906f74f0c1f543738a3a02d459a813f16ae0abc5798b0b00060c9c0a6832d14a61dec1bd8b7305aa2d947288dc91e464f0c9368373285e0fac33f91af0f4d0dce5298373040a29641de873317f50dee05a8b35029a2ddc39e83ab143e06949f24327829a2ddc4ce83ab12720e545bc87af064e2c2c3dd87c116ea2dcc39e81a51ad2289c22c93e4864f05345bb839516f20c141bd840b16ea353c534416b944a2dca05ac14d16ee24e428e80b5108a2efc5a388fd0d9205ac84888dd03ca226c6e242bb860a0efc24c416b8a3a05345bb80b5108a23f43648bbf12720cb42e3909103ca1ca4395868f0c8219344708b6516ae49b41a840b5864e05345bb82bb0b8e147400184c1029a2ddc2ed819b078a0c841ea8af3127222cc99c880d11ba237c05a882316e502d60cc832d14a618cc10082a10d6a105471789b9116e22e439a873312fa10d40b580fd27e202d2319cc250f9e2dd22edc405252e237c2e2880d267116be40c83068577) (ReplayFast.packedGroup 6 0x21bc59a82d9876a0c94a0842d784de2dec0cf81b5058e0a640f68f1c85ab0a542f4918883f7019c032865105a906b60da826f16f6067c1638299016a03fc5bb880f16e61cfc1388815102e294c34781ad0bde194428d8c61030e07ec03382d58bc23ba20fdd0b7282d06b60da826f16f6067c163829903da0e545bc80b5014203fc5bb8845101e2dcc138828507aa205440b88f914a62d5c34e830711fe23f40e182d5035a49f424b82e905b207ec2d885a1111621ec21e87c3052a2c2c6fa8f0316690b5607f8b77014221141378b7b11fe294c0cf8817102a1a7418381b5058e0a6400188f9016a2c841da8b35088e04e41be8294835b03fc5bb8815102e294c5ab869d05a6236c05a8b210142000c4228271050a23fc47e81c305aa0d142f98b57016a2c84001834501a2032c1a181ed0142294c45e81ad040610d4251873703fa2dd48ff92c885ab028442288ff14a603fc5bb8817102a0c1c4e180b5101e2dcc39f827107aa23e4590830906162cd422582bd03f616842b7941128610a6605a80a101fe2ddc4078271050a205440b829916e61cfc05080b516421a3c389911505ae49042f0828d276a0ffc2d38a4929250b1e05a8b21014203fc5bb826f16f6067c4078b730e7e09c41428815102e06d4163868f05aa445416b92410d7a1ae414693b507fe505c2d38a4903061bc4823808903ca4ac460d42d794a62d5ca4a85fb0b9e18043f7892e85ab0b1c05a80a101fe2ddc1378b7b033e203c5b98271050a06d40f682d524fa15e466e42d58e7e127424d82d907961bfc95893b50b4e292482342c784de2dec0cf91bf05330e545bc80b5164203fc5bb880f16e6205440b8a5315e63d845ab9495066a1fbc2e7922d00aa236c4eb84d30c010a1621d82a718da21bc5ba427192422c82137c1b5072a2de405a8b21126209bc0f68af304e223dc202841f168e0c341c286c316ad09c649881b517c210c4477426f926206d407f80b504de388c5f3426f92620284422826f17c210c417f8db884df24c40da93310b821ca20dac80d033e2dec193880d033e2dec49880ff16ee0e545bc80a1108a20cc39485b1110a300c63b419f81fe2ddc0508845016a2c8446e910b11be104c0da40ff814203fc449826f16f6067c34782711e9e2f32138c0a10d9209c45be886b0dd509c670880a084df224c44a893910762e7453686c103d6127439481f185ca075c2d68010833f38d407fc0ff0d1e07c45bd94830b8e24e405a8b21002e2d1c137819f24820c0c20d88b50fb62572137c5c7014221149cf865b21661b2447e8b7c833f2d5c1ca8b7916160e8c2e38af3008a52546c58601117639442648e050c8214dc10687db16e503fe1378b7504e2171c49c925903e22deca418b0b014202d45908017168e0a1407f868301563df40f2819e81ff2bcc05a8b21292a03fa142c5c712720284422864120e211a207fc39516f22d5c05a8b21074602844228a5316ca394482b8dbd0bea1a6c34e80ff0f4227fa137c5c712720284422826e84e3171c49c948316160284422839516f21eec5ba826f90c6219c5be81e5197e1ca20f8c0b51642520c58585c7127207c447b9259080a107c5798a89168e454c5ab41f1a9062c2c2e389390d1e1aec5f08b5708620c0c45a87af0fb61f3c5b98b750e6202d4590820d072a2de41d180a1108a49d46c58e0115e64d2c59a416b860a0c8a0a1cff31b0e03f40e4413f86161d32050c0b5164202840a18b77027e2dec0b581f112d6208c39f8017168e341c4018a9100960ff41948bb50eed09162e387db115507c65b981f102d6050c5bb813f16f6000c49c80a1016a2c8452985c71db22c2c1068017168e09145be942f238a34fc1378271093a0ba412c8285101a37e43ae8fd711ba22e48cf8890850b089c4558d070f9e2dd41188b35064a288c02588030e8e02fc1c84271872a2de409f8b7b02862ddc76c85c7000624e405080b51642294c0f681eb03ca2bcc5e6801100be22c42da93cd0b0a0c1c2478069049210cc2a3935519762cd4460838884df24e417e876704ca4ce2122c939122650e49ea41f182862ddc1ca8b790f823b64585416b82862ddc2e3840502d6203409f88df16f505ae202814316ee04fc5bd8003127202d45908a53115622c43d783051616238400b8b4724fa237c2ac87db16e6083469f8eb106963ce43af85f70a3504fe09f8c0316e504fe050814316ee05ac49c8245027e07c438688a5093904fe122814316ee24e409f424582862ddc49c839516f202d45908405083e29b45a385c5107622c41828a11161505ae49c816b14da1afc2e2883b0e521224458416b927205ac0f88b9d114a33e20f8c5c51272481499888a91c8505ae49c883d11ee3d3c5ce41438a3a02d45908a5313222df44ec8b4702d6442c0a1416b8006104c46f87ef101a203c5ab8b730bc2179c68641438286028405a8b2114a627645a3816b101a203c5b9873f1006201414781f103f62384202804b07fa0ca44ac8551176a00443bb81e507da09c4137849680970a3c146804b0022151c2a8829883f7294c40a82d31aa226cc18380b516421a3c46d851b0bde07ec03c846d0d921b642e5833518622bca0fdc0b5164210cc2c2884d19fe004414a844b1eda364c3228af283e30a3c146839516f206c49aa8011166a151c2a882991bfd))) (q (q (ReplayFast.packedGroup 6 0x15ee3f486b68af31d0c7a9456f8e864b921b7c5dd06dd15b66b383e087ef0fdc1e141a3905e068a048c09106e515ae8f783d68817191c205454194060ef228ec73d29151316a2683ba898751ec1e144c19a8a0f1225fca21071112e69db839089674dcc1de4493a6c20dca241cfb9078912067cd837288fb2e8c1de4477974a0eea089c11307d111d626d856c8773219c1dc438d8d0a000a172c68900050b763468002847f1fa43f191fa8237046c2f4906b26b6052c11f8a65071a0b7417288c10df203da1dcc7d1048641cc68e82fb91820bea1c6c11b07720e32239c7b70f1506f60de8b9288e301a487c9369269a0882003c007107111a6003909e88bf001c43c4431800e217220fc007113d01c600380708817001c6174403800e28121fcc0071ee50fd60038c8887e7001c9a143ed800e4cf2087c007021d0fa60038b1287c3001c53143d3800e0f4a1ebc00716790f360038b90878b001c5cb43c3800e2db21dec00716bd0eee0038b28876f001c57d43af800e2e2a1c8c00717050d560038ba085a3182413cc4c924c9093e29e866e844b1ccc39a878683e3001c59e8b6d17ea2bea0e3c5bf0e463d3c28c41c5819606ba0bcc32902f1058e402804b1005057e0df81da81ab17e42fd80d50f31056e32a84c2810310141009378804f093c0e24007844a422c0ad800702be4c0c01380811982242489f939882bf15041ec8027010237aa0adcc85044a50cc3298c57076e001c1e183cd02c645bc0ad414782be000a079d1991dea13e447a8c34817f0d54a5c405d91821d12015cccd0bd5001e8458937000e00ac04080bf00ba2d6a05fc02b010219dc112815b000e15043c040b9908a28d204fc4b308b5001e2f0809f000e03cc194914f0ffa0fec05c841b248102e605c80f3017e453a079c0b9000e3dfc3a383f9028e202425c80f3148a4472079c0b91efe0fe43a38147101212e4190864f01e6183a0a3c00701723dfc1fc8147148a29449c18026828f3dfc19080b909b21844304819d25fd02e604f8007038e3dfc19080b90fe60ffc02b814709ba232a0a3c6110c1206a497f40b9800e027c0e38f7f017207c443a84dd028e01a20f8c007013e071c05c8f7f064203ce85180f28173194c003809f0172071e1948e19229d051e460832909724ed2061c28d07f60ffc4608329276a2f4c25f8278817313647b1403b8b0200ea04fc0c301720ca41908007051a178486f864f248232cc49b90a30c121834079809f176a228451640b981860a3405c8653035902e600380c3051a306401380b9222a0ff205cc0c30bc23dfc1468173017201a40a3857d10e9051e8798f7f017f02e405f40c3800e030c0a38f7f0172100a0a3c1470186001c2f088c106420ca440584b90c12195c079911f293d051e0618007148a051c034812b05720fec1ff83212146447a095d27d1a0d030e061812b028f16042b988068257001c0618a450bc2437c93e83fb1a0e193c1948bcd013e183a061c5e1207d02fe32988be800f001c1fa90f30e863dfc0bf80030bc2343405f843b21be0a9c22a80c32866056c4fa8eea818718f46ae40238d9a2c7a003c023000e11dc238864f11a1008e1538f7f0e8e15441f9880b03e2168432789372449001e011800708aa030c86f8453054e17840a3832914fa453c200872f0e860a343fb8801038e032485181330255071e00180e71dfe01a40e3859f2482160c3028937268d071e60f943323f637dc775414786423dfc20c80832775030e2ef82a719ca154c35792630d1a49f414681f108022304607402380460b4441b8831004e02041c8832501860fa449a908b1bd5030e1db8aa5076e337c2b5844f028e0e4419280611396100c1248bef1fba030c04a922b038e24dc24f4147906e20c41db80270102051c7a08ea11bd50e5679b8068872320c4013808104c5051e3e983bb028d0e260b18b4e86e7056c5cc434389ea10ca19ec31f20bd03fe2c3831101fd02a6054896080df33fc189806f000a124a16dc73d11c64e241d782da866b22dc50b4327869e1e644b880da86030c04a6184cd0e010c8e3a094a086131e1431142e78622116a171c20d285d0b5e236883f08650b563c5878f0e6e13ca163c2cb0f4d0a6607e8664852b111c68c428b881a284a142c41906420d8c91f835e84e30c6c22d426f8bd241aa0e6ca39208906d692081ad8bc20fc448f419f8bc20fc448e413987be45ca050c28f0e7e2f5a001c13916fa028479280028273000c3e380a081ff175c45e40b5902a2eaa001c3d701fe2ddc0508845016a2c84529826f16f6067c40b8815035a3ccc18388ff016a028442280ff04de2dec5bb819f101e2dcc1388285036a0b1c14c8817102a06b4001927d02722dd443782d9166a111c4388011036210cc47e828b0c8a0b5209cc0ff16ee0e545bc80a1108a02d45908a530f6e31b447e88e10386104c18382d3135604e459a84470b3210944458a19046205ea09cc0ff03da0ed40e79292800706b40da826f16f6067c163829903da02d459080a101fe2ddc0018845101e2dcc39f8271050a205440b88f914a601940fd8b570fde238447f8307080a0a5416b857327c20b5409c8b35076a288c9498f13039a318a16ac84510de004416c8b35088e0b5214ac0b5164203fc5bb88e101420a14422864517d60b8c14a8b751bea) (ReplayFast.packedGroup 6 0x331c58d927d211e218c0084589932223fc59641598dee1a1a08cc6490086145408c81590022198c0d4908e872f20ac1e2803507760e5c1db8493101a001c1c981ed0b12004417c801711be0e242028451092d162641583c5101a3c546a183bb092620ac1e28589101a1ea2431c6ad0fed1ea601a83bb072e0edc0f6801711ba0e24347816f0fee242c22e4589854e145e00b83888233046428ac6491dd9144617f82b91d21124e1c980070926485c0f68d43096f010c3f185bb0cb6387c7d28e068927350c01a83bb072e0edc0f6808b101a001c1c980630926010c32d879c8927300c1e2803507760e5c1db864504f617a4076845d9b2a12ca21cc73d1a1109f603481770d0d09ee41886f70df904ce36f838c81db3ba4076813284eb106c20e8ee8849726d40bd42418a9a0e320abc845254904c60ab8def0e4d04b62a98802806b0f5c01a921681131fa4182808d0b7a4f9c09640499c8a12e201ac00700860f5c1c981ed0cb60aa413e8159006a17040988049168224942c4849b05fe06a493e843880930f5c13e85bb055200d400380430cb614440f6839311f20124044811502322ce400882f904e9022647c804907ae0aa40038393006a09f42e081310cb6010c0f681590a220224120945308ea3bfa120c0430cb614440f681590fae45b43d44089800e010c32d839303da130c1eb827d0b82144407d815909da145413d806901da47e42594049800e0e4c1eb82a9006a09f42e081310086196c28881ed011212dc00380430cb614441eb827d0b760e4c0f682a9006a17040988089002204640ac80cb04821f5c29980490992136425991330bf9090600380430cb614441eb827d072607b415480350b8204c4125808980860224120879d28a6218c706427da42e0aa401a80070086196c28881ed07261174249827d0a2e022417c82410f3a127c59c8e0d12624464431c4f908e9145e021865b0a2207b428b81d502961e7228bc65b008607b40ac80f9096f092c248c65b03da010c08a84fb00921e7213ec65b008607b40ac851109222ce43eb8115247609ec29a85370f3a09f428b894b14ea06ac2be868b1061117690b845d0dd64842248c65b008607b40ac827505fe09f488c87e3296a14d429b8069096e037a13ec93117c21cb213ac27d093e1f8c4989118806b196c1c98007008607b40ac851103a61e7408a8b39092200d461985350a5e03e424987e30dca052c88c8d1305f224c49828274806b001c1c985c10b76004401a82f90926344c13ac27d04ea1f8c9899119126200aa07cc65b008630c429a852f0356181c3f180f91add124600380430cb60e4c0f6851103a61e7427c8e0c8553485c0038703273e0514495849081b744e46e685cb055210bc1cc810712e227749d880da8f731ee43db83e890bb1a9c41ec5df138920ee19683a3022520e61e183a515e1056e3f18a250086056a1c5d42527b60e2a41bc17f0d0d1c067cb87009067019c031868a90631aa435680688b5714d42d5910490130794433416b927205aa400c93907df1b8c1f747fd8b7e1b7c39447f782fa1b8c1fe88c30d0d1fce2e38de28fc31f7449c830503ca34cc60d47dfa52e171450447d9872e0eda3e9c1a514ba4bd23e6c4e509b64a5c24587ea8f8f1d0427087708f43177c70547998bca379a3c3c18301c103963e780e48ddf1bcc37780108f030e841db476b871a4f2400147458c5e0d3a390c4ef227119f645e84d5063219f238ec0cf0cad1c565b7913916c11c4e32686b0850f1a4c2e682868e1b480c5744703a42e4c6c003445d800e249422e82f90b111bfe08488348b130e4c8d39216897f0cb41d284bf002e2bf202ec73d00b915862c48d530ac21aaa2b2c8870aca222a155c64102960aac008426f829609ba37ec6df05e7154c1c64225916e08920bdc17b05e50e063da83808c7722e48cf4471889e11c2019c63b00651be63e5891881cb420407242db8e820b6a2f3c6e50bcd1b1e03194448cc3198437e468b8cc21b1a0c1c6610305155e3308556830b19840c240038d16000a343c687000505fe0bf800282eb05d4001454f8a9e000a357c6af00051ace35980028cf719ec001417182e2000a0bbc177000505f60be80028de71bcc00146e38dc6000a36fc6df00051b7636e80028d5b1ab400146a98d52000a353c6a70005154e2a980028ddf1bbc00145458a8a000a2aac555000515362a680028def327400145e58bca000a2efc5df0005089645c82248de300743ec46c38d263b7a25ecc3f0e050e060048380827f0e6409f44878caa12f2014c487005111c61da929281e746642384033806603ca360c7e91105011e20680468c43195431040e5822a039235fc3d51ea90a463e782908c7f0ecc31f46b7949a0eea346cac507891a2688983c48d0b12046d741698c9a05a2341c7b31849036600e80d8828305042964103809a040a235c92508d519de3a186f680731f5c01c465780421e62108c01f0421194e010876a8c9f052c954464388ae332216dd19905b518f630a896c85b34b3416c46338e8e255a0f4c65503d118163e787cc8bef1f5c4aa425b875a096a231c32508c517d62ee90688be718ec7c845e78bba4eba2edc3ab19c5069e02b81a68b73230488d45a790ca28322d0c64d25f9167e3f1933e8b170efc78745818c9a3dea0a7c7cb029d)) (q (ReplayFast.packedGroup 6 0x2cec8aa83132392197445e481f8e86533236cc5650db1133e2198425060e016c2678e54858f172c47f883f28e20b1a3ecc54d0b0507e60fc823889b3185c26c47c78bca2ef23d4c4cd103d1e76364913a8e0705dc03446ed8dc6004236cc32b11151aee2e6903c8d471b5c75a45f5a7a61a8a2d8c5291179168e34a92988b3f1bdc41b40cd819a03f409b42e7861e0b9a29cc5a30aad145627681808a132fbc07b84dd8aaa0aa226ccd3101fd12e62a680030047008c0be9090896f1cf4705447f88fe27d46368b6889672cb44a18b1e83e707cc108447f972a27d45b544758aae202a099c54f02650ffe500806886c73dfc0418362830b1784032831f0c22137409089d301924e140c243dda5224fb496840dd838614e2054c0a901b90be645d83dd0cd50aa626c891684ef000c53083fe84170f3c4f941fb804e0dd20f7c73d0f92536a04dc73f0135078e0f5847f1191074e3548831252e0c0c41482e1094107463f48276835723043a3930a826332dc3b58364818b000c1c681d1018904660b18bc280b3106407c8019054e00440be8e3a804700a40bf400780460164a418006805315543a3880280470aa4011802906e604640a383c509661a4c1dd81ef23bd00d60a3804303da196c4928e1f006a04c43ce81ab0d161bb42e09210806b196c0f68e1f006a082a08cc02300520dcc2848007072607b449284870bea0be494e40498caa07a408a87d7008607b40fd8bf2806b06ac28a4029809200d4024868f03a61b2401182a9078a0f3447c8509000e010c1c984b907e6203c3eb811503da196c23a87270e4a1e7401485c10b61012601182a9078a0f3402482a9004601642848007072602241e283cd07760e4c1d78e5307121cfc3f18d370b3e010c0f6865b296a14440348d23096e04641e141d380460f34284800703a6045436c41d380460aa41e283cd11f214240038043072607b432d8bf30f3a074c0ea86bb0d1e078c39285c1006a12e41f9880f0fae00a42d8d28b0f5201a201ac5090cb6008c15483c5079a016401a80070726022435883af09661a4c81685b08d771424003839300460aa41e283cd0d76203c1c880890db334f41d746bb80460aa41cb464991821d1c0bf84008483179412045158c92010c8c98514855f1f8c70a42a9800e142402c8931055244d415792588cf7153491e4663851a4ed4153867b119518362a982a68b6314441c445a19bea23f42cc88fe8b130bfc20d8f0a8a231cfc0f68491054e137c20d928a89bf07b441884bb0a9a49f406f806889774f8400886f70dc60e32248c5530d8e09ea03ac9ab13f60bbc03a845d80f21b621ccc17d03b10da600c87431006154c2aa854d054e00440f3d27d02f104b6427894881f31d0c437812c8073177c35382f2804700d41cc800706d22cac01181e7080a0164284839300861f5c08a803928f207b432d8bf30112387c23a879d262a12e424d81d5101e12448ff80f90a6612ec38b84d908ba1a1a261cf23090911d602181150cb64d3c3ce408983da196c23a40398072022c044436983ce101400380590a120aa64988e9111ee0bfc5f04023806a0e644c88b2d164a0aa4a3c909d004612e42618d1e8047001c2848511004601a40f480350732300c5958511004601a40c38991165a0aa4a3c909d08ee2c940f38a3f09664704816865f1b621ad2011c73f006a0e644c88b2d055251e484e8477164a28fc790829511fa23fc1b4844908e61e3c50c842f0e6e13b422d80a309be152c26385e900461bda288c0070b3e1422261c36911fd0dae401851f0a9a01a20fdc79d03aa074c2d08069090e00a494541e7800e00d41cc805903f62114261921528f2079c96b8b2b06d63b8425c44c3800e1fa40fd80350732001c4c88b2d0fae42721b5c1fb000e00d41cc8991165a0dac3ee87cb21390dae0f381fb006a0e644c88b2d06d6289484e436b80b2001c0fd8845242907ee0f380350732016428481fb0f5e0dac15484c486d719443e3836b0bc2038c5958dcf0c1907ee0f385090ca207b401a839913222cb402c8393177e2c6c2618b2b11fa23fc6e786c908761c9438185b128f2222c85782e90972125c0fd927c898724c4711436b92621aec47641e7806a0e640f382b787b22caa0f3c0350732264459682a928f212cc51f88e10d361a740f38b1f0b9633ac46f8df51d6e205c3f641e783ce142401a839911b2001c4c88115047d079e25988e10d3a1a6c28480350732001c4c88b2d11b20aa4a3c8a3f0726237c6fa8817060e09fc0f384c284ff3c8c75b843283cf07b432d8e1f17e6264408a8663023212dc8fd40598a12001c1c981e706d60c1402187e900b20adc13f4509806a485c3ec83ba84e71b9428482728927213c177439791ba0f121b5c393000e079c1b5804303da249432d8511134a0f64a00813086d7001c1cb81e707260f641b583f2872f079c01a800707260e644c883d923f60dae08a804303da196c5f9879d269e07541b58057251650021b5c7d70e4e1c9401485c12516210a06fc177035e1bdc06f85550005079e01a839707322644596836b1046427490b8d430cb6001c90b81e7072611d670f8eed1dfe13ec23a436b86d612cc1cb9217000e07a46a1436b806a0e5c1cc800713222cb490b8493072617bc4168d4303ce010c3f18119163e162421d836b0882) (q (ReplayFast.packedGroup 6 0x372426686e105ce11944c4894f0082445c09e403f87b22c8c596800b164a00fc595809316320b8c17486930b9a0f6451f8b2b06821e5a174c6dd273d0b8e1ec800b16562c94591803f05c6077e49c9483060a3b644068bcd108a42440ef861c85c7002c44986410b8e2c942938b23008a1adca0d893909da211429784c924ca20344588bb505fa35bc44d40938d2a1904049823f8b9a02be4328d7504c9024e1ec8b2d15d20d9c32085c7164a224c2938b231656024c126823f015e07ce1c98939060a039676c8459212102be45e91d723ee1c6c95a80af099214dc296803d09da349492b893d23d2438c48040af8ebe499415181f281270f6457485271656224c45e8b2523ae2c8c38d86410c2a28fc47b8b01256a3dbc16987a51d8a06c48e983812122024c38e80af0cad024e93285f9101a1a4c014812104c900fe1ec8b2b147e2c7c46c90a5278620fc3d2881b28761a0a005c6470126039401f83c306e60eec1c8809307a60f641eb83c3077a0f141f083d906161f3c42d893925224e7c1f18c210d1e1b245f5868b030e47f439a8733001612344f389830b96005c00d86c31b7900fe323803f01260f6442d8b610f9e171c49c9291270622aa148c7c1041a4ba469f87ef238a4a84169865712bd00fe04980e5007d097641f83ea845b04fc1718b02807f00fc049812f10fa089417483e2844b216c3a18f8f09f603dc148403f87b22dbc9ce83d90cee08945cd83d3167e216c049812f1db20f641858b8514ce120c58a9037117a4a843338529129a00fc12e822d04fd0f4e42d874307a647d47c7467781260f64595887d147e04bc2db83e287a7216c3a18f8f09f603dc37b8bee85d315b42db42658dba17943184225800e0ee441d40e58bd20392049c647012507661dc83e881270dfc049416d8dba1f1a04ec1d905a5024e0b6800701260e441dd83bd076e0f5c42d809d1db20fa20e2c41d0d21024e1ec816d0e86216c049822516b22d8c5778b6116aa2cc4082830b1272005c5a18707198e098c28f836908760f4c5838831104e2f3476d890324fa07ac0e2422587b2024c0b68007044a295c5c282e9170d0896049816d044a2bfc2058b17139a2d02112c09302da216c00382650ada1fbc69f822501ae19da112caf115d649b4351822528e119de8ef83e39272216c3a187cf0b8e3b5c61083e305fa01a441881eb1e9e1ff4376426587b22cfc1ec8afd01ae0c2c1ec89031db22c52049c16d000e28fc5918b2d163a2ba458f88d9163204143518dcd01261b247ef8b1b0e86216c28f883112720da41328a7885d32bd45b38b370b96041412841d981ae072c29d85fd0c7625820b6c3d912720ba41e283bb077a0edc1e180d70e86216c2d38f8f0f9e171c96684fb23c622ac33b8bcd006e05b40f281d9281a1b8a1dcc939060a0ecc22c83b885d32f8c47b885b0e8624e43e785c70b4e3e3c50391e3116622ac96684fb044e19dc174880d179a05b401b81e503b21b8c4b4896d1b2a2d644b58b0692db0f645c28b1512d71f04106825892d30f645d38b2a92c322f44aed2b5061e0c4432b4959854e00440f2849a8d2b0ed40c7449f840a096222cc1e508b2127a348c2a7093912ae2e68d8b0d2a1a447d18d93054212aa4abd02d07112556326853692970004329491d89c205d2379c743123a1f5c28086f31cc12526347947e92871cfc33185530d8d24de217862f0d5524c64988935a59a5042498c743283e39947ff492f8bca41aa495caef074a2c72284c5df0a1124862f286ef12251d469aa830b1bea1ef436886bb113e17343a8491fa4061e9a48ec5e5273600c452a811f1233155416e491385e61a1c0be8010921b295416e490b9f16032226ec5df09b9242619484fb1b3923de92d811291eb2c7c6918b2491e710bc219845b060e1a445f5408987960222477c7c3160923b62fe87bf01a2199a3a8c8bd0866109421785290f7e1d4495048e386ce1b3441f89f508da10ec3d38d8d136121e61d9881e859f2dac3668b5d10f227d489c8dcd059e16540df81388beb278c45c831b258e119426685f51b85236658e85cb163d18662e68f3c8b633f048e484411f062efc7f987ad025a041c30c85b091a30c2c35187bd23fa37d49748733085e277422d912b020e47e2049cb1d163e1b3404947fb826a17dc96f916d117d0db61b68beb0ff52326232810d92ee10cc08689b6915308d488841ff8bc607fc45e433581b20cd41a3424f8e7e21b428e8805048e2b820c4c5cd0bf213342fd8c370d7622f418988a9130227940c4824e916b2fac2e685f9099a34c43fd836c915322ec896800c86db17341b647579c0a035c3ab465d85a63b141c0853a86db17ec0c484d4803f19741b6401d8042007400f9107147d15b62b68a3e914b336c52748a1917a0ce43b0457ba9561b82137cb6915ee15ec137489f8b9a1a54942489b82964d1244ac74d0cfd224e9108b22910705f4371868690f719043e48c8301ee404a1c2cb5b164a0e1457b4461864a4974230826e85370a6c239432b9aa60caa43cca3516d51f662e084e50fb121d618594710bc61ce422d8107061121ae582811b15d921962f286dd0c59218e431886510e2052a434c5011e59219643192d92735218e3a18501224620de2f4814b177909ce32087af06aa14043a1809984e60262415cb4d14be) (ReplayFast.packedGroup 6 0x231a166c355059a0f641aa83c724962e4c5cd8b8d261a23fca3388fd0e6236ec3c981c30b26133c00f90510f4d04361ec82fb00160cbc0868b8517022e1c1998b370fde0f645c28a57221647046fa9355060e09fca16812d16ce23f4368816c86670f645c08b8514ae005c3f7910b16920d3458684690662218c5b343318b963c8c1958fed04b90cbe1c98007103e20ea086c2fb001604340b68863065e09cc166432f87b230dc44f86bb0b9a13045c98b9b167e1d44941813f26aa0c2c7c188b5084a22f431d87be821b002c3bd832f06620b3469f856b0f7a0434a388b6a86630f644528b9317362dbc59f8f2311a10cbe005832f059a005c23487bd069a2d32197c3d900162e6c9ce8b6f1e461d0c2fb936b064a246c47186f685f70f6400591fb165a0f645918b2b00162c9c40784c5147e3914349869b0d3a17c417d8b1902da2c7c187cdf511be1a8c791825d084a0a744f4930885f70f645958b2300162c9c40784c50be2391434983d9147e2cac4318b1f1e4620fc2428b1b05d31bdc48d42e387b2005c1e2420f8766083a166cd3f021a0074166410d91720432163c2630523005c5a14239907e1e9a107c2fb0bed043645b87350e66006c19a403f8c8e0dca005c00b007e0ebc1de83bb07220434003820f1f6a172c2e683c3015f1904057420f87b20ebc1de83c5061e0c441988333065e083c3da823923be0a4c41883e904df3b64400909084730f641d787b507d21cc41e2834911ca1a7432b8760841f0f641988311061e1cc41de83c50ebe083c32b881b0db5083e1ec87ef07890436107803f00160e441de810d075e1ed41f483bd04720f641de83c51272520c4068d9511ba1b74347934484730ebc39891fd0785083e1ec803f07220eec1e28d3f007e0eec00583af07220ef408687b507b20f141de87ef07220ebc39883bd061e0c4432b88bb07d2520c40688a0821b0ebc1c8810d07b20eec1e28d3f07b20f141dd87ef07b21cc41e283e11f6a17442e793a7069e4ba422d410d87b20eec1c883c51a7e04320fcc41111bd04361c883bb021a0f6418583d706220c3c45d83c50d2a0edc06b85fd0fde195a0a2c413209d04361ec83c30b960ebc39883c501274ba445e8d3f0fde0b8a01fc03f16b2002c5ad87f5163a0434049864716c5048669891f71a7e1c6c00b86cd28b627d416987a50cb210d425691c281270f645b087b31496005c38d8d3f1686475c0a285c911763c143d29355166206045aa86411c161d1c05181210126176413241818baa175c049414587b21ecc5b091d7149622f402f830b16aa2cc432080af07b22d845258d3f28b61e943698901127208fc0dd916a821b2c740fc892a8127015416989d7086a13449ac405f8f6647dc8eb8d3f117a34c441f830b0622161c3d2862303021dcc10683a300bd00fe323803e804705dc5e68022807f002c01f8093170e043493983d903be2e12086c10d16ce0f645c28a5710fa051409785b705d105161ec8b850fde295c43e8af501ae477c0a2868f1062237430082931425051636e8939268904361ec8b8516fe295c2e587ef021a1cdc39c814515ea07e49368d7700aa03644eb84d30bf905163f785cb074a3efc9368d77129504361ec85cb170a20fc00b8b7f214a295c086814510a60b1c3c541458b9622f4188830f28e203fc3b991f8821b0f642e58b85117a0c4418780171692035c6c58fbf24da477c3478653013b128c6b586c90b3d024e0058093013a04343d987c1041d0436005803f0126027408681f9028a2e3c3988a6b002e4ba49d38d3f0fde2d4c169853b117a0c2c1888b410cae11847c2875e828b07e400592e9078e34fc3f78291041e1cc438d91f723ae0d4c16987a5133614ec9aa8239117a3ab427681450f063ddc581420f8cb6171c58787e90086051429b84f91ade4a42086c3d917362e341ec87310f66299c30a81f9025e4ba48eb820f117a17342e885490dba24bc59f93550219083e1ec830d06162d447bb8b3e813b00fc04981f90cb6171c005809d04de1ebc1079272859b4ba419c426fa5d20f1c148826f0e620ce2137c65b0b8e2c3c3f4820f808616ac76c409d812600fc04e81f9872620ec384929100ae520a04ec3d900162e3439887b316de4e745cd8093007e4ba445e93bf107e0c2c04e824d0a2a051204ec3d90e62299c58a90370af5024e01f800b012607e4003820f013a49cc3d981df171d027604e820f87b2299c57e8b8d167e035c3d98731061622f481892e923ce173c916853b041a083c22d894d008252ec1a786031c5e18020fcc3d90682190430a81f904de1ecc57b80d723be02ba137c09d11ee0e94a41826f101a1cc419d409d878e02720fcc3d910fa07e457e423f8c82171c9a2872d0e1e052a0fcc3d9171a1cc43d983670c8218548eb823f07b20e943d992e90e62035c53388bd258e17f418884cd05ce1194507899713b6170c69282cd03f246ac6ed82a51041024e1ec809306832e6c5358b8f15fe1ecc1d2809c8127024c1a087b315ee2da41d285cb0eae334469f895c86831fbc1e38d3f013a0e9441c8af70b96429441f87a4813b34fc3f792e9067222dc45c8731003636b404e8af6867334fc3f793a705a614ec45e82e38622195c19c875e81270f645338afd273a2e345b783a501ae1ecc39888bd1b7a0c3c18893eb277e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c183834f135e27ac4e885b31d8642bc446820d092506561ec8b85003a0fe40498b15206e21f44d8800b0c9a17bc02486891fae37e445b88b90e6a1ccc264890301960654309868f24820a4c20b823d1372156c4be917c80930f6453388111026182c0dc88b911760c2c499875f167e129c4318cef0cd1007600e8b9508160122107c0f929b1007600e8049041e09cc5c0420f809200741078092845b11047078cff14de29ca107c16d07b209cc52f822d00161a9c2ef85ef16d6005c69f8b4d069a083c59d88dd11be0c2c3a69355080a22442ac82770f5e010c57c8bf908761fdc3a1803d1bae2424514884284ef0f6469f8a5f002e2d3410788dd11be22442ac84050ef60bec33f872f007a10eca2088430fee09dc1568dd702fe1554405427380161a9c20f422d87b2002c35382828093002c00e804917021a9c174420f901a00f2024c00b003a1a9c17483d90016007435385df012617bc2348b9314be50ac588820d1a7e471401e880d11ba082c28d403d86d200646eb86e31225007601e801d17022e1c005804916ce49e4116404987b224e45c283a3041e2cdc36688df080a25d47158af4803b00f400e840b1729010e00583cb17e6010c024923b022e1884008422d8c721f446418d570af24afc0a5811f823e18c200ec22d012600f400e82c904e60cd200ecd3f28b6005c005801d05922d341a68b3b027e4d5419a85dd0bce18e41e988dd0d2e0c1c21986d111fa211460243d3901a0064008814b0c5a18c4283811e866b1dec1638b6a8593002c1d18460858f174c3668a3519d620fc2368138845b0f645c9803d00160f6476c822d108a28d45b7429d82f20042141c41f172508b63e8864d0b8e3e542468c04807b002c01e822d07b22e0419a8b84845b2e041e9800a807b0f64049800b0bde00f45cd8a6b162e1204106945b1a7e47141a789d1045a3b0a130caff01964d22116c3d3172900f6049800b045a00f4130833508d109863bd85ef11ba1a3c00482e91621029e49c94390295002646e86991d761a5c69f834f13a20d4c4d7899b05a60c1c10691ab001250bc45b866726aa329421980a70da2474201ec3d9045a024c5c98483162a40dc3448763116e22e439a87330992240c6fc826107b22c5401e823c84c30f642b3855b0cd21b341bf8b6e807b0f642418b1500160a74130803d07b20b1c5c9423d87b20654533835305a6269c4df8435082e029c83683e711fe0b2414141b987b2299c10581b8845b2034049877b001617bc26784c5003a101c116823d05e3206ca2d881906a626bc178834f13a2266c183820d001209644f893550452236c219862f0da21642267c80d067211a2262c367101a024c3bd800b0bde0074203945b103620641a9834f133626bc4e88009047b0ce45884009841a50bc1788259047a002439a895a880f0f645c983d3901a0ce649c87cf05d2171c8659240858f1f3c2e389548417065c0cc834a8373082c352409387b21dec00585ef165628fc5918b2d06722c64049824d07a60b1c722880f11be37d43de81b8858f391440788df03321ef49418697080e391434b8df5101e1ef4150829d1796221c45b88b90e664724163842f138214a44cc853d201a0dd41bc88fb1fa10f4e59383d901262cac00583d308c3118446e448d98a2047c43344618d1e107e05588091db110562df81c583d60712203c3070d6a265c18984411c1e1d34537823a87a7024c1d1c7d1101a216c90a409386722c64591800b0bde024c1ec8b2b1c8a2c0440788df147e2cb41a08df50f8206e60cc880f05f622e439a91c9058e25fc4d089bb13c61a7c0298283082a11040dc8ff286730f645968b231656002c2f783391c8a0e8c1e9810d87b22cac40788df0f7a0f64595880f147e043417d43d387b228fc5958149069a2c6a1d1cb2d0672002c5918b0107b217bc5958a3f068239142ef868f0c9a04d45f743419c8a203c46f81992506052434b86b50f7a0bb470e888c86732c9c107809387b22c9c595800b01260cd646e868f05d10bee0cc875d1c5e0a8428d42e98f9e193494893cf008a219c3028ed7059b0bf40084093964e24e4406885b00eb171c203400b87b2002c03a839101260fcc1e683d9078a0ef461c81468127024c03a82cd124a107a166c075000e002c1668879000e0ba41f642cd80ea0e441de800b07b20f3461c83c48127002c03a8093077a0eec1c883cd08d20f641e2880f07c2005c3f78d3f238236541c482d302da0d341e183d70b960c2c45e86670e964a82163c433025a325c857409387b201d41c883c500160f341de83bb07c2470440788dd0fde17c4049863b11d906a62e681fe821b1cbc2fb407587b2002c03a8b1d16b22d845ae880f021a1fd48d582c7160d043603a8b59163a002c5ae8541065e0f645b08b1d101e292c72280171a7e237c5a1841304c627e4583852b16c647148d5942f0a360c1c16988b711721ccc33392830866360c481853d014e1b4c338407593220f64005810d06aa0bec0d482cd14ae2e145c08b8716fe005c3f7910b2382503c636830711fa070c4e18333089616342cc942d04fe1e3c4458841046201d2199c0791fee1b620d4c3d90016043417d800710760e94313865b03da046c37d8bf3008612c477580fb0196172c9c585fd09da132429785bb0b82004431f80690352) (ReplayFast.packedGroup 6 0x146c17d87d50ab21cbc0e540d397122e3c2f780d2837706c49aa945328d2193a0c0c009001606041598b2d0446002400582b903762dc215cc731060a24e42e988bd06162d041d980e4856700240ef801c82574ce445385c5051e04aa13cc279055b103ca6f4279a35e1ecc39891d70e361e94290810a8447007400c8b8f03be00220b1c639064a190c0b140518b8e520c028880d04f100761ec80191656002400583d9171a2e6c00e863903762e4c9258a81041743dc47e41bb927208fc9439482803b0f645c687b30e622e6c3c98a6716de00745c9924b150231b447e81c309b1007600e81818d4e00e20a6cf9f11f61c1a01cc64d1db24f3c848401d87b22dbc2758a348013053400e8019001600245c78b17041a33d45ca9273002e2d4c1e385ef127209cc01c822d16e100e61068cf50e621a848e28d3f0ba6516c45e82d30072285461d885680130f6400585ef003249cc00e814d078e00240c08c531622083487084c9002e51640dd8eeb24f218e410586a70dba2484a53838d051e11442a688d284170f64005863918a62c4410690e109921cc48d5880d002e516469f9273078e516c3aa81b126aa514c111864f0852456a0ddc20d0e3634fc1e385ef1e72024a0c0cd3f17122c3c722820d238a082c069851a80130064004800a81271cc40c0805e801349cc1e38939001206ec39891d7012618e469f81b103ca1ba43d2872728b61a9a13bc939212222ac45685bf059906ee0048939002e08b45a54009a4e60f1c00b80090e62475c0dd8b051612048413941bba4e60f1c004873123ae0ab410690e109921c6c69f85ef04ee516c3aa82d3069e1b4c76289d112020e046b281bb0c5e19c2156c20d21c2132493983c7024209de35385df1b3d048639885d3117a0c44090400990fa005c2f78b0f16960834a17827305e200220a6c3d9003249cc00591fb0a4e2c940a68b1b04ee2c7c0058283927208b213bcb2d23ee475c58d8a3f04e627d42e988bd04ee2c6435b8eb7062e0c542c34277887624e41b383dd0e1a1e9a139c9390bbe1a9c4418f7d01561b7c387801084db247c4fa414d87b22cb400c8b25160247ec2c78b19029a002c130c6390bba4224049d0910125081637a8068812724e4049414d87b2007400c8b2524e62cb429391fb00162c7c580820521c2132449c8b010b1e2c6451f864d029a2ba402293dd09da3a1c31486a70d923df2102c58f1632475c7b78205127247dc38d8a3f04c222f40a68ae91b9208f43d28759081e237a0a6c939273e05341ee42618ba617542eb86a708ca3df42928cae847b22ec18d883f0b0e0f7c2198e8713ce12d4232422d847e490435c88290606010c1708c1b2121024e11f92870087171ca27823e807b4e7c94883dd24824b344148303084d00e682b8932803b0f6400c8b8d0e622e6c58a8b2b24e6002c344879323ae00745c98881249631b480f88fd03861e9a00ec3d916562c545c6903721c215a443e801d16a21324533860b06162cfc22780390bba18e47bb90890c9e524c4e5403987b22e3458a90e107b22dbc1858b3f1272132453385ef0c9a0f744998045094612949ee8e870a163e1c01c401d87b2299c00e90330e09009e32687cf0b8e0ba419c924105720acc459886703ca125200cc9f9003100762048a1080330f643bd800b0126007400c8b9b170e1ef44078e45002e442c46f8b53082600f42b18567238a38bc857888d0ec62c5c45c82c3004e0d341778b4113520dd455e89b3037e113201ec3d91736005c5a9910b14d61ef4722868f101e1dec169803d162e0d345a0830b0086251c443404386a62874798875b1e0e216201eca6b041a3f5c8d584c91172199c4818cd504c1006601e80430032024c11e822d002e2d22116c00b0d4e177c116423d87b200643a1803d049a010c00e887d0126002c2f787bd101e39146f8910b11be0bec20988910faa15640e5d0af111a21140bd8e83135215540518666807b0f64021800b0032177c00e887d012617bc3538743007a1554099838d00061b8c6eb80111006202ca20828f1b5100f61ec8743221621f44d8803d14ae2d2444183291bae083c40688dd11be22442ac81ca807b0f643a183f9221621f44d8880f1c8a3aec46f88910ab2158c8e28885160a211401e832903973a0c4218553054e28a2021c1cb00320f6400587430fae05b435385df0bee010c3d593c7045b220c01841cb87b2002c00c86a7003a21f426085df01264dac441820f101a19341ec8b15170a002c3448fd711721324a58890283732d141a68b32832b205487441638296399a08fcc830af2052c08f80108093110449689008033002c2f78093003a012406980190fae19340218af50e8617dc59b816300b7177402d4163815a2d9a069c7bd0371016e2f385010c5501261ec800b003a2e143a1887d09824a0c00c87d7049a1934049877b0bde010c57e85f7167e0c2c6fa9355085e1094024822d16a202b45b7927926ed01261ec8a6700b63684069804903961d3c31788bc8033007443e8093001617bc1fc89b1032a06e45868b4914ae442ca2d92830032237434b830713d616cc442812d26aa1b4c59b890110c606fc6638b6680331d0c52b880d102a0064169830713d616cc7f6842503624d546eb8011166e09b40b185471bfd06e6885945b2506203c7228ebb0d2e)) (q (ReplayFast.packedGroup 6 0x14da023c69324da27d4852804711c10dae296850703b20dac8048017127207942e3853705d20cd417883d30a821a3c6de8d911046032c19c9483048a196c9cf9079108a07543cd8153076a0f122a0c93903ca171c29b82e90fb60cd494883390e7e208c6268cd086d7079449c887d2372291c2318b430b8e14dc1b58b448a6f1ba46ac452d83b214ae3ed82768a5319042e389391d961c8c0f5814b17ca0bf43f94527927205ac93e89748a4b07640e6c7c507a2208c81481cc8a2b139426d817f1bfd0a7639f882309220a9c14e90910dee220c354850f928620c2285c9390fba0c1422c82768a0f0764275c9390fb6171c41182770fe60794371830310621ca2250c82312721b749a287f3060620c2231d00903b10a2693e80690512118a13bc82304ed10561e88a9120850fc634985cd1b1616da148c29106690f7641f87ef052a51c46bb83ea86d71a4c6c885b6853b2014401836b00520a3c2a9841d05390e5601182dd0aaa154c194864a87070c948f841d98c8e0762074c64d07660e0c07487fb1d7e0f0c353820d887627d20ecc3950012002c1ee820d03b10f7649c8026872b002408783af00160e443da803987d2520c40683811a8200e2159c747056509ce28f839483b307641c4420d80120e0400b83ba82c7058c22784d90a0650fa055c64d0b8e02ac9e792911efa07ac02286610b522f347bc850a840f023442f88a683f3113c712410f80120fc41e1837307760e441c083e10016043c1e683f3101e07e4103822311be104c10683d7072e1a5c139420d87020e441e6880f082a0fa410688df080a1d0c1f0844f064a288c1fd828d012a012c8ce83b7094215641ee806902de375a250c80f11be104c0fc82d309421d746f986668943203c45c875c882b0e041c883cd101e07e41f0834d07ae0e5c34b869904e70c1c115ca351d6e04b2111c7430bbe1a9c44186fd09d60042103c00907020e441dd837307e2043c28783cc821f00241e1800b1272081c1f186cd021e0e2401381d990b624e418287d1207622cc20a8bcc821f0eec7c1890107ae043c0ec420780120eec1c0800b04460b8c1c4827321d200241c883bb075e088c1038ded07d1081e004800b07220eec49c83af04460b8c1c48273070207e41f0830529062f340c381eb083a081c25083b307ad088e0048391075e1cc41e183bb0702002c406881b1032088c2e98507290622f41c083e106160f5c227822b0a2a0b9ca2d834e845724e49208303083608aa28ac4a30a1724e43268f7d0b8e02ac9e792911f0e07ac84880450b024dfa283c5d30e620eec7e38388844700241c083bb00161a9c111851687e3002c00483bb07220e041f0850b03f2141c1f9811f07d223740b686390bba1a3c34b869905a646a433383f10145047e00585e70c7217743eb811e8a1f4f8c1c445078a16002c00483bb0a0e366c1c0450b8016002428583ba840f0a541858731040e22f2285c3910702203c1e680170a0f0a0c1c444eb851e15bc2aa914e89b30c94797864327b50f661ec8832872f0f641cb403587b200d2268c3d90d15133e1ec8714897f0f6425f41bd87b206f2262c3d928b113061ec944089730f6447844b587b2492a253c3d90c4d06861ec81a0894b0f64603449587b24e72249c3d91dd512361ec9466890f0f643d5448387b21a32240c3d91c7911861ec84c088bf0f64a29442987b247ea213c3d9230d107e1ec8dea87e70f641f9440b87b24f1a204c3d927d5101e1ec936c87cf0f6424143dd87b23a0a1e9c3d914cd0f161ec8b3e87030f641e2433987b22bf219ac3d916c10bee1ec8b9285e30f645c642ef87b22e6a174c3d916dd0b0e1ec8b84845b0f641dd8517078901ae40d85ae80130b0c7a883d90586051c0048b85164600645bf822d1702005c5a484551e222d9c2e9892514ae442c0ca945b069e002c59b89e1117a07fc2cb8107161a1e14243806a858700245918019045a002c1ec8b7f17022e1ca078b8511fa1b24636843b002e2d241618b671a460b262ef809285870f645bf8b8106aa2e1ca078c6d170a23f40e186c90876005c5a4910b0bba18e4049819528b64a0ca1682cb122a1e3a049c6a70572244c2aa854d051e024a116c64704590ae62ef86a707190ace07188be8473520c9438038845b0f640048b851646005c159822d16ce174c5c386cd00322dfc52b88fd10a2214c4fa81df161a08e459b89e11d6e20d445e423996ce0d9c11c422d87b224e40048b851646002c00b822d169104ae49c812a85670024591800b07b21a9c5c280171692088e2ef8023044608de3068002844706ec011927d11960ff4146832900d215543598002840f0c2c398834f06a618bc4d382071151072e798823708bd06ee35788270971060601183fd27be0a9c377855305b9034e41f850e80bf186c75640099322002200ec3d906163d3459f400987b2006400585ef001200740c0835523f60f1c06981bb00be2e520ddc7311a7e203c722933719ea237c717820703321d14448405f87b2034c2f7801728b204842ef86a700be1b74490838d051e11442aa854d01270ca4469405f87b20d541e387311dd6024c78288bb00bd024e38d8d3f012504861ec83550e62475c00b94591a7e0f1c090945b0cf206ec3aa40d387b217bc1aa83c71a7e09345c48b8f101e391446f819901a6) (ReplayFast.packedGroup 6 0x1edc4238c6d11fa1b4c07bc3330895037600b8b4b0f6e2c1430a8009004a051c5a9884718da23f40e180dd165e08c46fa89d481bb1b742f281470e7e231406e80f682030004126810107e2054c74f81951e0a005c8858d49165e141c4d28b528a0f1edc4238df502550fc6080800102a6065400b945b07e210767a88b5287e3352488583071356005c3db824d00121d244238c6d02f623f421d888b10d650fc2cc84a30466118a080c24d0c2a00040808153016b3a7c0a380250f6e3c1400b910b1a922cbc5a98df5219e4d5442386ab016a04aa080c10102a7005c5a541018dba17940a380090002009400b8b5318da10ec39f943f01bb15541c682dd10621ab46d493e9152900060128b89164e000441d8b1102a600241ea80dd15f204045b58baf16763d445ca90a507e209b44298a3487e300945b58b8916763d445ca90a5089e0c94593885d16ba4ccc6c88dc90d1e0ecc1eec6f707b7220c37e801087670f5415e80a10f4e45e2080c02501ba2be45c48b27000220ec0a98b110f76002452f810116ba035c1f88dd9028e17945ca873f1c162cec18582311b0e0a5455e8a19086603f42a486648203185401280dd15f22e24593800110762c443dd800902a6297c090838316760c2c11885e3157a03ec08080fd19322e5442082950cca10bc45b89dd275104862ee852481bb00945c48b27000220ec0a9800914be07b40908b6b01ba2d7499983f1028e2e541ee8b3b0e7e11c420e841b1a86124426f40dd804a2dac5c48b27107600245888a5f045e30ec2e982b316760c2c9d288bd01ba20d2159c65103da11c42f08274845f177c35390fa824304bc0128b89164e000441d8b110f7600240a98a5f0c2a19147bb8b3b061608c444c93a526a22af421d80fb037e04845ae83f1028e1b745ca8635052a286427683db08661e344bd8307116e458c34d85fa824319142ee80ed04ea030e031882f018500060128b270002001c1d28af9039e00945938001074a2be40038b8900162e043288017169a3d44192844f172a04842ef86fb01261b241594001849a009452f8b27171200243a48017169a141c57c852704c6035c1f887ef028e2e5400083b316d636449368cd10d1e0274269895313ae04f44c693a0800300945938a5f07e2051c5ca8af900121d2459d830b07723e8c9aa829506161fbc06b85291a7621442c98001116e17442e78791046a1fc410940018fde035c6c585fd117a1a6c000822e8a530f6c217898b12a206cc89b43b38bca0ecc22789d309b21d042a781330a06252426345278e260022292c6a71389144631c86b08a1b1bac7fc4507804a2c9c00b8b4d0012297c283826307e2142e1e581ed0a2220bc6a18831083a037a283c0090ca21ac2159c6a70bbe23f437e82b3108a517400844f98dae1114480446386a60d3c4ca821319aa116a20ac2351e420de4080847a8773104446f82a310ed0e8619987a686771b5c3d382cb06661e2c45c8f04847308c416a4153802e2d320a0c69317d606a2095c3070eb616844454113804a2c9458c8b27205a2c6a01cc7031bfd009601c8141000e0ee40898025007b496c3c083ba80730504003839302560eec01283b707420fa4285812b004a002c1dd8141076e0e8401c40258282001c1c98025007a249c3ed865b252240240f6827709d6045c1ec8153034a2b32095c141000e0e4c09588f70a16050409588f70472002a095c12f02560adc51f887d007a402458e85b709d500f60058141000e24e401e412b82820e9441d802515ee050441d80070726142c0a083a5107600940038af50e621ecc1d28339072624e441d830508b212fc19d844f101a4244095402592720c140a08007263625d40f692cd004a16fc3ee800b0ca22f3c396805726710db645283f083cf001c4cf883a83b313e427e92cd287d05063238140839b13e47a5414186da05040ec81e7039a0afa0f3c46303ce05043bd850710fa12740e6c1cd028207642938414893b0b1c21cc61905d22c7c5788b550d26362a1e4c9f505d10a461488b1c86db07640a08be308290d6e5978017163108165f28204839b07640e68140869707dc51a8f8883cf05040ec81e70a4a1f8420a424581ae17f47248e0483cf24e43e284390e7a004444e8d691eae1434802414182820d6c28381d9048a118c1c083bd0d260f0c1dd81e71b220eda0f3c93903da149c29584530fb6208c1e4877909ca136c0f3421f84120d2a0a0c35b0a0e076410f8b2d048a2dc429587e10ba60bbc2e387db20122d8c3498dc31b16132457f81410f3a4e7a122c35b06da141a10fc35b0a0e0764122821f056d0db60b581d8848b24e41ad83d50a0e07642e387db201212741e982f1066a05ac17486cd104609dca418245036241e442287bb231645c482b84ed06da050434784c9252210220b5c53702d512760ec835b0a0e087e295853708a607643f081e50fb624e40e291e11b2a1014406849d060605e410f84db0ef10716804893916aa1b344118e11048905ae3ed89390a5205ac0e28045031e0dac7b3927c838b14a432090090fb6171c49c8535296a13f4268801105fa07121b5c939273e07b43b3814a82d714a43209009127205ac1828ed909a207ac5e781c486b708b41b5835b05dd0dae296850706d628fc15b8b251636118c58e8047163e14de0f289390b8e))) (q (q (ReplayFast.packedGroup 6 0x2334192844f00ee296c1e78307131626ac4f581dd039e003c2d98af702f604f409d888901ae03ec4068b5b1bf60dc203bc84501421cfc37b8bd707b60a344184005809602d41ea80090e9200043db910b01b20654a2d81130502356c169834f04ca360c14885d320ae0b9c0ff88bd00ee02940028597132207da002c0051ab60d3c17383cf12e60d4c4ca830713862c0c10982d508c6041c0548ca4814b00146ad834f05ce0f3c4b98353132a0c1c4e183d50e92093410982d508c60d1c13180a50152056c575429187aa044c14840a981522074226426581b202d4025800107aa044c148828128b60654885830708f609944c88b41162e04244514265800202d41328008852326445b8428180120f54089945b0f6e06548858325089e3d445b88a6b060e0b4c1a78d8305022c5c148905722e2116c03b8a6b0f6e30ec0b0c43305d61b6203bc5d300ee1b3c0b091288523211423d873f0d9e2f5c143828d16c606b6920864d03590a06a2d910b0f6e06540048f5114d60d3c18385d30e920934132905705ce07fc0028463039e2bfa132c84508f61cfc36782870e26098a089d45b032a442c4238c6d1a464a0c47e81c3149e0c1c4e184331bea0fc206cc001009602d41ea81470502044c58b8b7114d603645a088a306161e6c08481db274903660a3811314d6012c5b88281162e000488587b7016a00243a48325089e21745b187ef2382040402a89d704ca45c482b80d909a609a2132c84508f6028439f81b117ae0044146827a82270a04000804b016a0f540048749108e31b447e843b0d92044c1b3830b18aa0b24148879b04ca2d52089c84707aa1d24089829105360c466908a4e8537211c47e81c30f6e0e843f78f0516aa22e418890a520ae0a6a1d0c84711fa070c88580f702020c1c5aa8815214a239c3d340f7908e23f40e189c301ed0a4688587b7160e28ec58487ef2382415c16a4281828e0004885804b016a00243a4824d05022dc4535829116824d4442e8b63238251c439b82d48523051c0008009016a012c1408a6b16e2093488587b70e920c94227885d16c64704148905727860b561a9834f132a0b9c8fe873901b2084c1a34291828e2114050850b0dee0f6c3478cce8503093488587b7108e31b40a0830b052a4d4462a812b102a470446e87d51109050642388fd049a442c3db83d50226098c4528101135603740bd86d527861b62089c84711fa1b2421d82c8809702d4000811300960cec0a08b39171e0c2c0ca92831e0a442c6fa93551fb5050605a833b0096044c30a83d500021edc0ca910b28b605041408b17114629ac5a08231060e0c2c1ba89c313b606fc22681db00f20b52140d45b22160654423928311fa1b4c140830b052a31543f6428194860a020a0d45b2216065419d8009052229ac5a0834f061614440a08b62867711547884291849a516c88587b7032a0f544238c6d250623f4369829114860e82148d10b052106ce31c85dd03da0f2c94580ec8097044c30a80b50012000401281470bca1b740d98a5b16722e3c19d8b0f113237d49a893550f5a10ec39f809316b647040808fdb025a16842c29289101a50c42a68555065249f41fd804b07f90e16331859e8677044c0d98b390616051c5c78a5b00120004126833b02422bdc1c28b5b01ae104c080894f130e4e8489b433b816a142c00441b38dba179405a814702260f5400087b722160cec2218a6b162e2d04451823106164e949a880fb037e10ec0ed80931c0245c43c78b630e6e13b48e081010c6a0b4c4c38645086a06cc0668afe88871edc30a83d5108e31b447e843b04ca110c225426598da1edc42388fd0386442c8e087ef04ca0c2c2238c550d562154283444b8386386c5988a19088e1aaa221c6dd0bca024a19dc00122161edc05a8147022600243a4824d067629ac5a0830b26a2142c0908aff16c63e8c8e0810106a61054a60433b849a442c30a83d5108e31b447e812104c647043f7826505230c2c62a850684cb290c08080dc822702d400480011eee044c57b8265225e0e0c5ad42659eee2bdc7a88b8f14b604845ad80d70fde04044c393a1026e03ec3208264822702d47bb80091ea20d9c1ea80012216044ca2d819505122bfc1c1912f16c50a264238c6d108223f436987a7059611cc45c8c5505030b4c4d983f0822702d4089800884971b742f2868702ee248412086fd0511044e2f28e788203442c8e087ef060d03760e189c313f6117422540b58012000401280b5147e26445928b2d16364274636814911fa111406e8b1f0daa121442e8b1c81bb002405a8001164a2644596873f004a11dc84e88fd147e2c6c0a48c6d0886111408986150bca1aac2c28bab101a50c42aa92c2816b000406e80b5002e35245a58b05168a040474f8b2f02bf08c49d2879b02be2af2080c367020102d606e8009000202d40a9824b032a3a7c00b8f05221635245a28b2f069e174c43a87130521092e1b380dd000204067a88100816b093406e80010502054c74f81470f6e02d40808f05002e442c6a48b53214a472428388471bea092c2b24281828e0d9c0a981018f6e005c8858d49168a2d4c674884718da0cec47e40dd8002040400b910b1a922d2c58280dd28b6065418385251d3e2cbc11893a5134a2af45a981bf10820a02292c195060e270c1b3841d07e3) (ReplayFast.packedGroup 6 0x3c845f4878501fd01e617782fb05e21edc03c400d813e0934012800105f60bc415b800506720e9400487b707a6185419d84b505de23f447f86c9038600341e2830b027e3c8405081211082178c219842508ca2614066873b03224e82050c3c511fe0adc19c83a511fa070c0048749004a0bec1e98335094a364c25582a10d56084c64b8993135a029204fc00105e20adc002833923720c3404f8147134a0ba42e98f51117a0f1424181051989027e00082b7000a0ce41d2802505f60bc48dc824d00121edc25a82ef11fa23fc7cc81c30816027c1748ce9084a26a44f48713014a0cd42b085b2813f1b24006c5e90c8207643164005804a000417d82f1056e0f4c002883b20f200341ea809f124a3d4419d801d078a057c174409f801a009400082fb056e001441d800920f20bc43db83d3096a0bbc47e88ff0d92070c04f82e90d9a33a43cd80790789027e3228f77078a08c477e8abc801b009400082fb056e001483c82f107a646e4203830d08d60f149d2843f134a0ba44398f46800b027c002809f001a009400084b505de028417488fd0d9a142a050c00105de009425a809f001a04bc17d82f10f6e0adc1e986150236001c1e28c6d11fa0c2c21d81c3088e3c8405083350a16178c941889f119223cc06892a105420d12050c6450bba09d40d9409f8002009417d800b056e00240f382e9001a001c1e582f11ea20bbc69180a8801b00048dc800d013e0bbc002cf510009027e00091b9001a009417d82f1039e102c636400d8002003417483cb03da002c0048007013e24946c491ad05fe143204fc2f105861cc415b830d004a0bec25a82ef117a00d617887b7091a185c47e400d804a000417d82f10236001c1e28009205a0bbc002c3cb0e2600d2000c00d000a001c592883b074a2bdc0e7800d000a001c592883b074a2bdc1c9800100162dfc407809f015219440f684b103d21bec46f84051446060c071409f801a054c592400d801a001400087b7132200942148b2d013e028458f909d000e34f447a86d70daa01e447f40a1800e113c7bb8077070623dc495943f09b2173434985e90bf21324319409f801a2644012842900022cb40028b1b013e02d447b80a111ea034a06cc6250cd6059421a40d393220094117842881432c7c51f80a1163902d658f8a3f000e073c389892b0143429469e86d70909027e006800113222cb451f81490c2a00344c8802508520004596873f213a1edc0028007014223dc69e88ff1f3210ec222943f0d5615542c28bab101a50c2025c64103b22192006c001000a001c41d83a5001a3d4457f804b039e2e1a025c7b7016900360028007001a027c1d2883b000223e402580d3039e348c57840d38002001441d83a5013e003447c804b108e009451a848080970014003844f004a3ddc26c8163287e129c281855112561d042f484c70b9a1a4c739400d800a0034003801708390036002800700960032052c29f02f6222a006c8f9004a003204fc005074a20ec0a3809f014a2bfc28580a5000a00043db85ed016b1cc453b40a5800a001c04f83a5107600041b38025014a211c0a088fe8153177c353918507b5029622781471eee01dc25340a18bca1b74835409f828e00140038025001a012e41d81cf097d003600b9392800b000401280b5000a28fc4c88477164a2cb484e8c6d11fa070c00684b3032a4a0c0258b19052a3c84219842f0c5e27046db809f060e380434c873711c214f40c5866e813f0a5421289e9135206540bd90a880974a0c0ca8c6d07aa00241b38f7707061e9c5748b1d0466239c2e6869323be205c95a85f9019e1bc2006c005164a00044c88b2d18da009423b909d11fa070c51f80b50012012c36a905700f22c6414a8f21086610bc232800d0bae041c049c309117901e639f843b07aa0d9c19283b30f4e239c40680a4809731b447e81c30876002458f804b160201dc58c8295147901de192824b10621aa44758942809731b421d88fd0d922c7c2f28093163a47040e18a3f001209342858ae900962c6414a86ab192e475c14f88b7256a04aa025c49109b1001605a83d50002012c0028a5b16d201dc2e980a1171e24947a88b39061602a458787c3113222f40ca8f05060e034c06c80790d96058203cca5b01b20f3c4e38983069e2c3c18585d3021201e42268da306ea041c1148167013e19c2084ca5b060e2c3c3e1816081b31b3c0848fae81a7211456440a9800a00240508b8f1ea201dc3898b5b225e2bdc1e58034814301dc025800516d21b3447e8077009600145b485d30002213c0ca910b28b6034a03bc04b000a2da40048001119a028459c80a900ee2c3c44c8df519d23adc7ed881524da23745ad868f107901de0008009000a028459c80a9119a012c5b480b500ee23f436b86d51bea03648858fda81531fbc05440d9801249b4054c85d16b501de18588cd16d2213c426850b15ee05348858f171d6e2fe42768fdb087649b403b8b5b0652155474740a1800a233405a814700962da41ea8009000200941b38325089e01dc0508b0f0f8623f467488ff0dae1e9c16082bd110e203439f80a5892250c4008854d02fa37fa050c009016a00144668325089e01dc0258b69000223f436486d70daa029488580a10fde0b245ad40a5889e0c942ac926d00722d6c10c8a290d4e0c8c2cf40a1849a)) (q (ReplayFast.packedGroup 6 0x2c6c04eccdf05b211c493e85e12712138c2a1891680ab00041c9800700aa194401291af0d7e1a3c34c8697026a24d42c2852113e9015632886a7026a24d436f85bb18610076000801d02aa002a00ec00102aa17bc000834d163600945938a3f164605240868e44802f027c004400f888a042a004c0ff004a000400c87490012003c5968b9515fe29ac5b8801716a6442c0668b63199e44bc66887ef23821a3c02a89d7013a134a007c01d0002006439e80ff004a003c51f8b27163e2c043e18a250f922c749e1833122922b744fe400f80120074000801901fe009408d800f144a10e430c80a119d6035c1928078801f000407f801d0012046c00c80cd0242003c05a80d799d2442c51b873d0f92044c18593551bea10cc2128101130a2bbc58382670d021c1c78b87c3044e4e84779813b04a61b6205ac025146e00645788b3316120fdc5aa830b26aa37d49a8810101ae3e8c8e087c9086602d42918245101a2eaa007c025024226c4000801906ce03748858a370e7a1f2428a813f025a1f0c5738b07020249b44c3800f27424f62096c12d027904fe2098f391766237a09ecce9027a213c199413d889e0c941b387a7086623fc18388450ab20da45148038825b06c436b8e11256503760128a3713622bc45aa810101ae1fbc4c380b52742037409b88ff038204b2090c025146e000400c874916d62be4588933316ba362c66880d724da4ad4347812104ba015423689d702571b2426984a30b3d0486208821e8013000400c873d01fe04840048b2d163e1b3447e8845050e033458e4009824203fc0128009172a29ac5b885d3002e0654885945b00aa0f3c4f38983019a2d8c34991df23c2370c8be8337095214f436586c28013048400e8001003203fc095813d144a442c6ad8009022504f60958025003a04840f680ff00020ed4066910b027a0c9466f84711d521014746927c827b0094a2d89b126ce291c366846d027904ae09081ed003a000400c80ff004a2daca1586cd027e2cec512812a827f0ed466f82d908e203ec93e8dcd27122d742828cf28243048459680ff003a04fa0a0c025164e33a451f800100822c6c27c8485045e2c7209fc025164e2c043e18b1f147e000400c8a2511b22c7493693c3066245fc40b8b1b061e010458c412183da007400080250242005c5a98041168200945ca801d162e1f0c9a8830b2216005c5a980ff16e229ac0008019144a2d8c08084f5027e10cc7988160827f03fc5b88e7d004a2e5400e8b170f8600042c2876514620a9c07d880d041e1b8c1cc413d804a4d9c9cc932b04b9048609e812103da0074000801901fe28948858d5b02260c2c9aa8df5023604fc674843302022c1c3e18f05060e156440a927d11ba1a3c2b18885108a0da406f8d42827f00946fa93550002006439e83f716aa040409685a1086623f444285850d92203426f93b500ce15541c2411b804a046a089cb3316062cc43e18112827b0484000801901fe009459d822f02570c2c0128b6b14be4ccc5ae814528e21a8c6bb874d07d50486012801d000203fc020811ba6ce00949ba89b1160a442c3e18a47003228949cc81138fde0cc2020c3b503da337c16c847124fa1aa49c486f70265007607f8113003a2cb458f8ae9000200641268155163200945938df519d23adc2128985129a04145128041163a04ec9e193a0803b044c0008019003a005c5a9834d057d00760898001003203fc512801c811f2dac57c80ad167500760008019003a023c3bd84390c3215b43668121093a098c675810105ad023e1b38243029e023c07d8017198e06e200ec0010032055408d824d144a15b4885812104c604048e087ef130e003c9d093d915d600745784121802e0d6c5a1938f2656094208dc00100321f2c39e802514be2dac57c8017169a0d3459d830b020a4d54383813f1e2e0ee455e82271de623f436a8433060e49b41118b5c8227000404480188213090ca37814f21b2375a083d3c304b903fe00080e30726001c07f94dd11ed03fe00082b10486002c2f392cd0716230462040e38002034c00c400986163c148858d5b0011034e1be85010dd239ba068c001087a0062004cdf526aa0022066c001144a0062060c16d000102d64c393a111fa240409b81bf025902a67989002814b0ba43bd8a25066a133c8959470801b449c792800c81430db45ae409f865e000203cc001004a174c47140778e7a1e8200ecdf504fd003628080c1145d002694181950fd90016118879b117a212437f8378800300041788005001a41e400e80091ea20cec1e282310905002600e8001001a41e401282fb05e20adc0028339074a00243db83d3096a0bbc47e88ff0386027c1e2807705d2348c6748078813f0e941858231009e286414c8abc80ef0004177802505f60bc415b800506720e9425a88ff0f6e23f40e1801d07aa003483c800906ce01dc42087a71fee239c165838304b215941518335113e0a2203bc2ef096a23fc21d8076803b00040069079004a0bc415b80050672101c4d282e91ea22ebc1e2400d804a000417d82f1056e001419c83a50f6e027c1ea800d05d202840a389251ea2174c901801d078a121c45e81db020a1e145f440a18002001419c800d05d2027c01282fb05e20adc1d280090f6e0f4c25a82ef034223f46918ce9038601e41e28105027e) (q (ReplayFast.packedGroup 6 0x24e41d584590131027639887b3274e2374349804281332034024d091116100963d983c7003200940248279015d012e00083ab1272074c11f404980020eac2628b05031e36ac022820121c213243208aa127b900963d983c7004a09e402540438f661cc4a1e88dd11be49942078891099a0b4c2f88700804b077c2624019804a49cc00c82f123720bbc161907900860f1420592ee808718e413082ef05e212d41058d268033009493986390bba0f1c00c8043171e2d045a98b87162e1a1401e83130e6208c47b78bf703960de470088bd087e165425780b10ce610bc24f845a808700640129273078e185402180490292003c0448b3900da0c4c5df86d10e9a04e2024c4c50a6e0122021c0010c721a9c0cf40198bba18e400c8b8f170e00f41308b948033000400c86390bba42240129273078e3aac02481490132010c5c44099800249cc1e381490bba18e47558279170224e44ce809908764b3447f86e5108a078c395409980022e041d593e500f7019c0b440498002177431c8eab098a010e49c8bcd2122010a00cc6390bba185435380191eb5009601282f105de0b0c39887b323720f4c30a8f9923ae01ec1e283131f06383c8e488bd046a24da01dc001042e49041ff403980020c141df86390bba4f0415d8d110b8a1ae401d886103ca250499c90a703a1009600085dd0c723aac01287af06aa05a42e380670be60ea2012c5dd0c7200945c78b87007a00e45ca403d9c8a203c34782d0807300e40004025878e01ec2ee8639007a009430a80490113003c13c8841166e4fd418984411c1e01bc2f181428093177431c8049167101ee0128001075a18e42ee9089063e190c21b814b00221ae40c28e670a06020a020ca7f000100f600084c516962d2401cc30500721824347924111ba10ac40682e11f2500e6264834924c9009600086a70dba0ae412085550751006636e9089266a1a1a006c18d1d79002e00083bf03560c1446291990fca155465b81d080130cb40004007822a1bca000c00913f2002400680070002002c00c803d02aa0fa200cc00b000200641e1802500120034003810907da0acc02080890779002e000837300120034003800b007200f407483e88073002c012800d000e00241c9800103da00e404e83ec807300040058373001200340748006803300240068007000200e4a6e82b1003100e6000800d000e00241c983bb0702002c2f392cd07160c9428b4009801a001c7a88008803300f41f440178836258a006c99100020dcc1c0800900321cf4006803907861b3403d83bd002e23f2044c00106e60e04366873d002e100a03dc019144a002201cc00901a6006200bc845050d005632085010131003600c8009001a088c00b927d002a124410782a70a1e1fda00ac01724fa20bc6a1883103d605dc0d780df0029006600c8001070200941e6810f07f2002c1b98009077603a41eb8391101e047c1e183970d321a5c1f08381045634fc183401980020e0401283cd001600241dd839127c6088c1c44009804a00041b983cd075e00641e18d230011005e354873f105a153424884ba801300041dd8025079a0dcc00483bd00320b8c1c483c3075e211c1f983e10702005c1f487b900ee00e41eb87ef11fe11248a4810119d2058201cd27d00720a340fc40778d5201da00bc50b002e20c403b927d00d207ac0bb81af002b02f400a80bb00f34f7c1ed4077905a1f62029c6dd0e7e007403386c7105e15542a983848033009400083cd075e003400483bd07e60eec3208053003201dc1eb401986e6211c1f08019070101de000802507e6015639f85e91c15014e00e80530c1a1b1a029c5e5003a106c061401980321b443698ed5020210ca00ec5e50dba20c4120827c803334f41b9400d800208b2004c00100120f0c00083af004a0fcc1b983cd1a462172004c001004a0fcc1d783730c7217740048275003a177431c8025079a211c0068019248100760128001079a0ebc2ee83f30c72002413a8373108e03b400cc8ff0876030a00bc82f0b1100362ee863912f2318488f83290802039c1468ee88013000401283f30e260fb2000c00913f20002004c00100120adc197800905de009417d82b70002006400b90791362003400e83c5019a0cd424a82e928e233a49aa8df5085e27743bd912b1b4e1f0c174830b00ee33a49aa8df5085e277421989bb084a0f4c3bd80a500aa014ca468561082e221444689f111f607ea03bc8e9209d015625e82ed060d0076012800905f60bbc00b9079001a0ba467482b71362101c000801906ce0c9400e849500f220fc0208409084e159c34784c90f861d243e48055109e3fdc47f888705962034803825880ab10cc3d389cf0256240200ec0250012005c203832505f60bbc00682e919d2000400c82b700f201da006c02500120bec00b907905de0adc1e9800d078a0c2c9aa8df5019a0cd406092830b9a034419c84a51f7e0824101889f095223ca006c00100120bbc0068018802f000400c800905de009417d82b70ef609340aa83c50616038c1748017066a47f43518f231bea01ec4cd8089094a120c0fa823a802f289400040098002002400b832f1659005e004800701fe009400b8a3f164e2c7c00e88f700aa002c58e91c1028236548f0814906a101560008a25164623dc0f68025147e0004003839300aa) (ReplayFast.packedGroup 6 0x13ac5a68c6d00be0fac1838df501ed02c65a28b4b10ba348c8048b4c805f00045a587bb0f6e2c146a78b4c8033291c00c8b43005e027634991e11b2a173415280a50ad217e2044c00113920f92017c00b169612845a6884718da23f40e180010c2a02bc03b8b2f252e0a5401786ab10aa2c1200cc0010016177431c8eab00323ba2040d19901064da200cc0190001017e4238db6804b4e0c487401989ce4fe2005c01900160bc48dc82ef05860ba43988025078a0c4c4de88bc804b002c16182f10e62006417482ef23720f4c0128335092a014645e94c30f661cc49df831b107e4b1c7cc87a904790096000800b05860bc4398801905d20bbc8dc80250ba61b344fa8a350c9a22f425a8a7f05f200d649c868f0155009600c800b05860bc43d982ef0e62475c8dc8f9905d213e421783d3004a12d417d9057006a22f4a618270804b0bc43d9809c801b074c000400b80020064012800b170e2d245b38b371fbe004c57a400b8012009400c800d171e29ac5b88b5316821cc43d9831323fa3d1c5b188bd162e50f42e485d70ba6175402f82350ede116c4c789a32426309467a880d10322e5400582d3080a23840c690dc801b009400c800d01020034028802500321cc43d983c7287a47dc13c8088801b01440128019001a296c5a58b3916d22d6c3518313088216c444a400d80a2009400c87310f660f1ca1e91f723ae022402184f90f4a103c86188e1001a2cc2044cb45165e4cac5a186a306f50146012801900920144040cb4b1672309c5b440518002006401280490f660f1c13c84c5168a2cbc17a86cd1c562bb2024c6a70081010e0258b3280830004326819e804b000400c83ab004a2dfc5c38b4916ce295c0208b59008e172c85290c31f3213e412e8485052610345c0883111be2674406809f05fa010c9f28069259a1b7c7a74043927220c42a692a507de4242020c019004a010c0008b8716fe2d9c32686cd07560c7c7d088fd00822114a078bcd127226742da80b4808700640128b6716922e1c5bf85df0d4e3e6485284f907be27dc028804900862e02024c0010d4e177c69e86c9057215540419242808700042f783ab01124f9446e88df0ab2103c34f402580020eac00c80250086296c5c78b6900922d6c93685cb19d646bc86184f90a42097424289f512020af45c486c9127226740e987230e523d3c0f28519002101260248b6914b60524163404980020eac18f8fa10bbe0124939807b80f610da024c0010bde296c8d7809d1712391440788df080a22449bc85670639010e004802500321cc43d983c7287a010c5b880491cfa2d8ca6188bd274e430c18d82d30cae31141938d830e02028429f40498002006402187b3078e1cc40588049172a203c67a808111bd012600083ab063e3e8449c899d179a02ec22c8048817724e41828303016b490405540b18bde50f404e8b951c8a203c717889111bd027600085df0d4e1bf496683ab063e3e845e693e50002177c357854d0ed60b7c1b040438f661cc4a1e83c7004a006462991f7013a010c20f84932666430c12e404380021ecc398943d0e3609e402183ab013e24e44ce830505fa0c0c0e980b121861d5427c8b0900021cc43d9871b287a0b4c32e8300816309e43d9871b0e6250f4021880d23ae47dc5aa8b0709f21e942198187081e268403488e10a9a06342c192a5099221148b8823d21b9027600087b3078e09e438d8731287a010c40691d707560c7c2ef86a7280e1bf402880890926129c27c87a5081e23840cb8193026e03ec1c78fe1238e50c42a68436811300042ef86a70dfa0eac04f93e505fa153400886e30571014621d92cd12021b241794025803213145a58a47168a2d4c39887b3287a47dc9df80252656041c5a14025800226741d5831f06ce3e845e682f515da09b42ef86a70dfa4b349f2854d0b061dac2648c8706c1006602880250032185417891b905de0b0c19a83c50e620c4c45e85cd00950146012861500a22dfc5c38b4914ae2cdc044804b88820c4c0258f8280a3009400c80b1171e2d8c5358b5316821cc404e8313101e2e5445e85cd00a102c601280190c2a02c452d8b4b16b601b48d780a1029216da036cb4b16721104189806d00971d3467f804a8163009400c86150e621ecc629871b078e47dc8eb80b104f202d405d882b0882117a05dc7b3078e1c6c13c8051008502d659888cf062647243d640b180121cc43d9943d078e00642628b43014a014446e88df0d3a1ad2052c00923c21df48ef405180021b7449c86410b8e14dc11f872b0132123c0e9404ba3921aaa012c02500320cd48dc800105860bc4177804b096a38a4986404b80020eac17882c30e621ecc8eb8f9907a6063c32080af1542173400786bb00a210cc02293dd09921d7c93293d305460c1a012c00100321854058802516fe2e1c5a48a5716b23e640258b81281e052463688fd08761114289929480972dfc7cc804b1b2a02ba025cb7f0096478442085cd001e1a4c207840d0bf215a4a164025803200945a580a5171d02c6000831f06aa49cc3218537055502965ad8a5b235e02945c48149015d02960008a5b0756063c57b80af0143173434991df2986033c06a402580020eac00c87310f660f1ca1e802516c62d4c04e880f172a012c0c785cd0d262bfca6188bd0636035204fc001133a))))) (q (q (q (ReplayFast.packedGroup 6 0x43e40648f8b0d5a1a1a014c0bb000a04240618a3701ce00a4234816d021a010c5b88b87172a39f45b18aff1682203c00d917f14624ad41958313060e02a41a14043808613e40188ce9090a2cc47ef8aee80632be47ef8b3a8053000406180050176042407380f3233200c401486e3108a042c50d8e7f27e903ce00083bf0dee00140799329106103ce3a1810100020efc94b835d01a6085c079410d81862d4c5a68b4323662cbc5a28b49265649b49e187bd061d042e00086f70d0e0e3407a81710a9a162a084c001000a1d0c2ef84dd2575041e3a1810180ce19ea073c001000a02ec1d580ed146e03dc07387cd194d039e06180050ef6218c07380ff859e2e5207bc00107560c7c07c92cd0bb650941c580ef80c2004437b803703aa2462076c001000a1d0c2fb80450756030c512802b8c9a03b4020935f24821ae4041860708564cbc27d852f0e2e1c6401540ed80021934512804126be020c30384fb0a6502ee000800500260f0418f8ea9126a037c05d40e982922d7205dc08d000a04bc06194dd1bae259c18880f90176039e07188dd0d262d8c0a48b4281c746cc4078149170d037e0008111144a01cc412842b0441032e0009241073a01a2061c00513f2001406180ca81b3000476c88091f25032e49c802710b60f8c03a880d179a23740f5868f0d2629e45b18b43232a2cc2013c0010d82009a061c005018300043e787431aae169c12b84fb006e176a05dc3110b6e2d72040c00116862d1434991e114e236f2002c9910009013600080ef0caa17848724047a3820292017c11100010066000804b0059002e2db8aee800b002c00282f105de00bc00c84b505f631b447e840b0d9a034417440198002001417791b905e2002c6a79079009a0062017c00505de0bc4005802f096a0bec47e8c6d0d92102c0008077252e1fac1f286ad033a056200cc58f078900160058019171e29ac5a9804701022e540ca917f000a2d8c34985cd0eea47848618d83080a0d3c0448b410626178c45e81a90e72059406c8bc7214100165c78b9514d61c4c58b80dd16820c4c0128b710ba60012012c02500010206000801914d62e3c0058d4f162e01345a0893901862dc43cd88450abd0136058800a808f00645a98a6b171e002c0178b950f6e45fc0238b41062621745b190c323821dd4183804d16e213d423d8794809b00bc00c8b53171e2e54005804710ba2d8c8618a6b22fe47041a783070eea2d041898749000227443db8a6b0fce2bfc20a853b117a1cdc2698a4108b5011e00c800b005e011c5b18b9516a6430c535917f23820d3c05789d1016a00043a492970fd60f9406590f904d2128c269404780020304040402f89d6002a00cc019005e013405d804701aa110423f404781760134017801900160374188814917122dac0238b5c81bb00041d5831f1f4203363f580670bc205a205dc00b017602d603280b48177000400c802f009a02ec005885d019a0efc10d929701ba1ab4694938d2106385c06b9198819b010c18880cd09f23c8c2428b891676163c58840dd80160004034821d208e1cfc26d91990dee231206bc5550ed5034e00085550261020605a87ea809b0004017801900161d2443e8d4f009a020430c80b10622033434990c31b2a478414585f8816300044ce83ab1a9e1f6c025804501620194216848b27ca136c96684f70a6102c600087db01621faa040c0010016034c1a5884501ae07ac21680f10d7a178430884e10102119c13b40d79272035c27480810409035e0008be51272178406b88d50c22183c92087110b69035e0008be50bc21ddc10e924100d218442e280830a96160a069c00112720c7c1d5899d1f422f943f584e90d721784308858311aa020c2a18777259a0d6424d849903ca0b32040c00109d213843b680808183000435385df03d610b407881af123a1842026c001005e02ec00587db00261cfc09486f7009902ee036800a8147000449c83ab00ca07ac35693e50ffa4b32037cea9212101b600086f726e1012e00083ab0fb60c7c16d87d2805f0064005802f0f5e012c036896508fa1a4c06880d5177e383c46e887f0efe2e22036c0c30015012e0178615003202ec057804b00da1edc59d405f852e2c42026c0010e7e208c0d18c43034a136c2dc805f21f205d4064402f8c2a006401780a3001e030406990cf0da203541898bbf0e9a3fcc03790e7084a10bc02680fd0b9a1dd40ff813881ab290c0a48b3a81a7002c068c0010e7e17a406783ab0c82096c022859d1542136c0e6862d0a5e18cc2a592810e164b348ed40cfa5360002060c001014600bc00c800b1a9e02f406080cd21861a4c8f08d950b9a103443e8749146e284c2fc40cd96b6233c86a40c38fb614dc13b40c190fa003c30a812f00de290c2db8b30817b00046a783ab133a063c19e8dab0bd21674091882304ee42443b693390c660b32051c02f0c2a0064005804b017602bc867806d14862cec5988c6d22fe47043ba90c30a421cfc2c291d717561cdc39c880d086a50c42aa80a28177128400540b580ce1cfc6a1867a80df11040378bbe81631394621405f8002068c034402f8002002c012c5dd0c723aac77480670002139c31e802506dd0066004800b005e00645a280b1168649b402f8d9506a2478202fcb45005e02c49958b43107e4f0c9368a471696) (ReplayFast.packedGroup 6 0xea207dc0010fc6251204fc45f073e129a005c001013e0014080809f0016001401780b107463c5406c40b1878a0e7c19c409f8182002a025d079074e0ce200cd091179a22c2005c00b000a006419c83a720f20e7c0f983c48033002c8dc80050726000409782f107a6004c02582c30e620bd43f3939f2522047c19a82e9092a1b243478721001222f46de84d506360c640ae400b800200140868101000a043400c8113008a027c43e8393016249cc05e83c700160e9c5878b0d04f22c1205ec001133a193402092410d7210ac9f283e5259a181c8d080828033000404f80bd05ea18640f6810d127200141c992eb00324a44364868f02562e3c5358b5316e22e1c5b187310e4204b407d855911ca103433e40fb800207b426880eb03fa03ec7d7412da5221a3c0f6893925d61b2440d88190cf904ae948868f003207b449c92eb0d92001446e800105ea0f6449c839303da49ac40681290ae6055c47e412980020bd41ec831f252e4f94268809b259a03ac7ff941f06c9027e000810d000a040400283930092048c04f4125961a0e9c57a41238002047c051831f12720bf4181810f106201a453c8801091200442a2912105c9027e49c80050726027c22c88dd11be1a3c202849908ae4b3408781c6823f00044ce893903da49ac08787290d5220c494b83030335043e36f86ec821b043c1828939000a0e4c08f8cab0692171c3f4810c82432bdc1cf8b38823f0004087801282372a0c000410f860a00141c9893901c9043646f8405021d02f60008005021a040408680050726098405780bd022b0004067804504c2190455093dd022a0f642be929709a2088444741158002190455080cf008a4f7449c8941259a4f9426b859c82272c5c1d38afe821f22cc0a88498821b00141c9810d021e32ac49c8ed92906211447e88ff0d9210ec0d3934480772cc41cf8aee8073000418289390bba18e4755803b0072509c0e8410f800219140f6931b0e12043c0eb846f252e17147fd896e821f00043ef8708821b00041828939000a0e4c18f84590c860aaa085caed073e2cba084d1af0ea904060098f9c81f31f6c78440f380024f6c2ed40c58b7a217c457401580020efc0434005802a27e40024015802a0bbc8dc8005018a04040798015000a031417791b901f2040600083c50e7a00b419c8fdf05d2140469a40f980860012062c01505de46e400280c501f20f142058bbf1c1e27d4422822710d20ba2079c01505de0014079800081f3000400280c5002a0bbc079c86305d250544fa40c5802a03cc17d82c305de46e41e980f9018a0f1207cc01501e646e4002800105f60b0c17785090e863f04230877b02da0ba424a8ce909f2530c1ef843313be03e407d85db01ff21bc2a98a9504f503e624a82e9066a0f4c8fc85f5225647f207bc43b1ba503ce00a82ef000a0f8c060840b06fe0f22013c939004d03b62b8800081d300042f286dd0f3246dc07491990c6e155448640e9800217948db864510c9039e06a8089a3c2101404440e3849e0002047c08f1729037e00087710eee17849fc92410c221824041890f06ae0d642a5871f0ab90356525802881a731a46f840c5862616c2061c00123321554069842d018902ee07a858a812300041d5831f01ee03e449a40678002051c3e4873d10da068c7a18ae10f463a1427f84fb08e9010e37b8ab90001005600289f9002900ce0008033246d00c60338436802b00040618005002a20340188043144a024401680d4812300140218a250062005440680c310f60c4405d88dc808700040188015101a030c021802d0122035646e8a3701771a4c01440918002010c0168031002a20340618005010a11a446e868f070e37c408580f3011d010e00280c3002a1d0c018880d0bee11a446e86931be200a406f80ec806300040848015101a030c00280910f9215c46a1882f105a235c0c38ee511be237451b80a90f3200c45a98b71162e2e5473e8b6315fe2d0420687c301a900c651b80c300860fdc05d84f900621f0c6748485160d02ee4778b4c808728dc46e80c300862d345a18b2f168a4cac34d830e8153000437b8de8812300040848015101a030c054802d11be237451b819901760434206804316e22e1c5ca8e7d16c62bfc5a0809101ab28c434d810506260c1c27a881d086502ee0b68004815300040618015098200143a18109101a0eac2fb88dd0d1e237c20280a91cca1bdc1b290530ed63bfc2a985da815300041d5831f12620d72014cb6301d22d0a00ac0bb018600143bd874301ce00a40548a37002a035430c80ff01c6329c26480f3239e2d8a079c14901e5038e0618a37021a052408540d58186001428081ef04be00140648d3501a903265a191b31b29005600080c3000a1dec2b8801501fe04340718149120900563eb8014815300a407380bb0186001451280a9008a0324080810b94d62d4c5b88b87172a2bfc5a085d31c8a065408283131c56188c34c881d06ee45fc2ba4101811e03cc06a814907623fca079caed165e02b45a240c9800219342808dc70bba3144a48858102961ba47558169024a155c4388fa88153000400287d70c9a02a446191991d5605a427d82a91eea00ec21582ff0ffd02a6000864d14f5016e326805a805300040738005017600a43e48571194e068c46b84e509b601a437b901302ea)) (q (ReplayFast.packedGroup 6 0x3dfc01d80130bbe008c1ca8083121503c6141800481db00ec0fc941f01d902fe20f93c3078e00141ea88dd11c2523404f40bb800a032400980bf04c6012c01086f707b6043c41880bb054e005a010c6930042237203fc07f060a25640f58bcd040d0326228828f021100862e68693000a0f5447085f9054a00842b480a4817f001407880bf019104e646e868f0cd903260648124816b001405a80f1017e049209bc6d30892240209ac5df000a012c0dd80cc82630024583405f80961d0c879400f801e017a04dc04b0bbe2312004c0090681000604d800080b30164000412f86c6000208cc119000102fe05f8000825b132c000412b94020002093c2bb000104961428000824339ec0004087810e000208fc99d0001044e4f6800082230bd4000410d80121e5a085d3f90001042649f8000820f0f9400040fb84d6000207bd04b000103ce2458000816702cc00040f1858a0002076d379000103ae0d1800081cf248c00040e191ae000206ed4b70001036e2ed800081af328400040838106000206ac8250001034e80e8000819f147400040cd886e0002064c421000102de05b800081870fd400040b58ff20002057cd7f000102867728000813f002432f409188460002046cfa10001022e678800081133bdc00040859c760002040ce5d000101fe645800080fb0eac000407b81e20002031c0eb000101765e1800080a30c7c000404d86ca0002025c321000100ee20c80008063086c000402f877e0002016c3c1000100ae00083210e7e1da2001c83100020c84001401b960e1f045ac400380461bdc00183db0a9a225a009c001000a0c8420c83c10026412ca39835f00ca0384015814700fa328422a8183127e078404a849680270004002801b005e004c00083c10832051c6508455127e507c04a8365092e03ac0f08786805700040178005002727b4009402981a6297a00dc001000a00bc03e83c108320c84009844f0846089400b8bcd01360d7c8e39408801700042f2841906420602002c00b003600140148f511f3900a6000802d0002006c093800a803700040058147000a0e4c00d8029005e02c401d85cd0d2600ac10d85f9099219d462d88dc80570014017801b26fa002c0a380b1005200ec3498e450c8e31f2014c713001627e400d800500560d5401781210162022c63e937d0e62203c018804b000a02c4005814707262ccc2e98c590051012e0058147000a0e7c1898fe315e100c6000800b0bba249431c86e7189e3aac01885768057191c00540298002237c03f875c80373d44005400f8f6e4af2005c02900560144002801b00ba003c005804d1f3a012c0898311029202d400086f70fd64a5c35683e501ae43e202ec00515da0e9c5824051800a006c0148f9d0056012c00580e7015d00a600080130002003c015800507260c7c014806500a20bbc19a807b126a3aa40f694dd00ba0ba403186cd120203dc6e6407b80160144177800f0052033c17481bd0d9a02d2031c6a90dbe1514172405da66a468c0fe4051801e00a4015805116c6022405a40518002003c014802b019e0c7c002839300a20c4405a8149010101460078029005604bc0058a5f16ba16dc05a402980020c7c3f580631dc9003e000802b0036002c0028393001e012c7ce8125063e00a437b804d1c8a1a3c37e80b70bb5013657c83a7162100a600580c901aa36548d78c37101e02842db400f8002004c00080050726006c026805d001600ac18f8935001e0bbc5c38b63172a203c6ca80fe801f0004026800507260c7c49a8585019e006c02e877b025e002c015800f23720cd417d82e91f8213e407f86cd01b5003e000804d000a0e4c18f89350b0a033c097800b00560c4402880c90052003c2db4051800201340028393063e24d404681ed0cb616ec028407390de154c54a400f855a3f04007848508662d64035808480a3043c392868f11ba2034048404d800200ac00d800b000a131402687e70925013620f84691a42172c02682ef171e2c5c5c38b95218633d43988f6f101e0954622832b111901362e5804d05860144178404da18603ca015c001003600141c9804d1f3a0c7c7d080cd0002006c002804d1f3a0114089800b072600ac03940418002178418f8fa10c9a01040b486b908564cbc27d8f790e2e1c642f54073809636941d381b6809b006c000804d00e63dc421580ca8037002c002824d0036027c03d802f195602c401d808b18fa03b49be880f1c8a1ef446f869d0d3610346f88fc10eb60c1c443888d13d621342d94085a35e23741568697060d01ee000809f0036002c00283930bde021437c807b195602c49be808b18fa203c3de8e4511be1a3c202840f081a3aec3cf85e10292146c2ac80c3086d027e43c801b81f6006a045c10b0009006e000801b00160014088809e80f70854000401b8002002c0028393063e006c10d807b01160bc40d081cf08761b146fd825a8117000400d8907252e10142728ee7055d01ee06e801b849a002c262835500f6107c1e3808b0926172c00d82f105de0b0c028c73100a1006e00485cb06aa4f0c0798b8f170e2e5467a8731003650f4a61821081e70d541e38f2309f212145c481091701022e000831f0c8603cc04582aa8177000437e85530d5a1aa405d82dc80f70004002831f072617847d0807a8203000404284dd020e) (ReplayFast.packedGroup 6 0x1f0c0129078800b002c0028013144a0082009c005001600ec004800301b20f9a004c013003a006c0148f9d001200141ea8a37013a002c00f80048013002400d801d05ee000a004c0230012005400540238052006e0118009803a000c015801b002611a41fc80291f3a0022015c01d000611a4005806b0009007600e80ba804b020426d80050062002c06780810afe02bc025808700061ebc06e401d81120012007c6f70241002e001800b000a0224007803b0f5e1cfc06480eb1046069407c806901e604f40b9801100ba11e40624009802628dc0018005016e1a4c2db916723c2365400485690ea61ec2005c00324e60d5401e80048007000c002808900161154084801d012a00ec064892502390076323800b8026002c19c8025078a0bbc0158003006a02b400e82e8806b001400f802b8026002c19c82ef07a6000c00282f1004a0f14058802b096a06f40d08449011241e4118804f203e28643c788b905321e12015c01300160ce401283c505de000c002829d015a05ac1744025804a00a200ac015000900960118002804300a400a400b8042002c0018013000a02240148f9c804302640058003002600140448f9d00560082005c0250006002c00e803500262bfc0028a3707aa034c00a808f032a28945b191e11b2a002404f4025804a002a01ac003001600740028013146e0f540698015004a023c0ca8035008e004c5aa8aef015a2cc201ac00b144a000a012c00500061bdc02c880d105a350c46e807302ee1a3c11b40158096005439e83d10f8a208c42d82471886016440191dd1e862ed429c401d800a012c809400b806a002c0018013000a012c00e8a6b171e2bfc5a08b95004a2dc468681050b921bdc04986230eca480c45c8315062e13bc2c381c9109611ca012c00b003a2e540028003006a014c0ca8b41171e29ac1ea8089162e00941188b6313fa029200ec005000600d4025801d1a1a1bdc0058013011e06541ea8089004601541888047a3c2365415280a4803b01e401a800b000600141ea808900fe015434985cd23c236542ff82a5008e007202acb5d16b6292c59890e7250631b46fa844900aa10ba03fc025000501e60028053000501565838b3100262bbc70d901f1e421e3c39b845b01fa1e1201ac03500aa000a039d27d009602141fd8177216d01560028089004100d6001802b80aa0012014c0050076004c54381068017002c002887d00060a7400ec013146e00141ea86930b9a47842db88dd22ce4ad42b4809e8017000c002801d16c6002c0e2829c8017000c002816b0015008e015800480430014064803b002601f42278a23049201841c7401da012000e0108035000500262e685a28007000c002800905de004c19c80210192007c00e83c5015a20dc174401d800a00ec1a6801c803f1d0c064804b0dee01641ed88eb106201cc153400380120bc4001800905860bc439882ef00420cd41e9800507aa0bec0de84b503421e240e185931a3e1e4c00f87a680070014004803b05de008400983391272000c01183c5015a00a4174403d9272032401d802f00fd00a60048021000a24e401183c5066a00ec00182c30e62210409b81890d1e08fa011c0050076007422781268007012c011833f0005008604c80050096008422a80170359008600482c305e21cc40108029000a0bbc25a8079007a012c06686b9025501e625c86cd037900860108004807b41e4076901f0789008601d85df0d4e0084441817f026603240084029801202d400280ed078a004c01e864705de0ce4056828305d1002604b8035001100860258078803b004c0028a2303f201f407a941f0099002605f801d012e00a4004802116c62d640988b5c8013001400480c900b2203404d88dc81a7001401d801300fa4b3a05fc009012e001413180210dee00140648059101a237434783da8133017c0024097800a017c004406b8e86216c28f81ac807b001409a80d2803b002400e887d0ef600143a1885b0a3e00f4001802116c60b1c5aa403d86fe002200ec00500121d0c42d851f003a2f3403d8124803b147c08c82a7024a01ec13940098012007401ac0050026012c06b845501ea005c092401d81760014004804b0076115400b8221025d002601a801d0012008420f4009803a004c01a84a7000a02ec1ea80ed08be0f1c0048493011e02b49018b17171e1e6c11881db012d002601a85dd0c7200245c38b8f007a2e52004c035003a02ec00280ed078e18e42ee861508be17bc0358b89161e00245bf406b826e210414a83df13be01ac586940f047101ae1ef89df08661cc46298139162201ac11886991d5a2384279818b0bb212b4337401d806a026400e8493000a032405f809b8d1e0f7204cc0050176012c01d809b025e507c324401d800a012c01d80c912421a3c46e880d003a005c14682a70c923ffa01ac035013203c4009800507aa00845778b6316b21fd45ad8b55277e1e4c056826c81e3001405bc6f70076032408783948133001401d80bb006a029c49c80f10192004c02588dd0a6e171c320801101321cac54e848f016d03c63478939047d034e02585df0376008c93e80d3283e04ba01ac0bb000a032401d804b01e23dfc09e9091002200d446e880d010604bc0458125283e005c403859b264900d600280ed006a04ea09ec03b08a605e209dc0050096))) (q (q (ReplayFast.packedGroup 5 0x1c00780111b2a0ef2008c00307120dcc00883d70882000c00687d7000e0dcc3a189f500b60f0a008c8790019001e0018373001a007c001800d10f20f5c003838902022efc005800307860ef4426800b000a002475b8484801f002c002800d0006203440780cf072100364c880030016003c1d78373108e00440008003000a0fcc0078015077a3654002800b0006000432083af07e61cfc00c800f00260f5c1b98847101a205c40a800d0192006c02288ff003a10ec27285c1023243d4297401d8016002402588471bea210447f8137087610cc00b93cb060d006e01d873f005a03dc05985e90a96073200cc003005e030a00ac0010e7e1c4c273864d01be042c6a1924100f6184a009c0010006002c00783af06e6211c1f980d1002328d41e1400f8002000c1d783f306e601b4007800d8006002c4ab83d68017000400183cc8003000c01f8003002600341e186cd00220f5c00583bd003224e4000885b00ea20a43e78ed901c23084050401387c60002008c0c1000100361bf80008017009c000c6470002002c0068003000a0ef434987db188613248b3400da012000600183730016003401e80130022000c1e186cd077a24e400a83d70002006685e83b6800303242e3803b009624e40169259273e25641ec85ad0b4a000465d806501f5005601d807d089e044c0fc8a230932126ca0f80f5025900460058013001a00f401d836b008a190429b85c7007624e406480a7047e004439583d909fa07ac034857d27b9004e005800d007a0a0c2e3804b127202ac7bf92410d7a04f41818018801b000c00583af07221cc41c4800d077a173400983e9002a007400d8430803b000c1b983c30d9a0ebc1c887b5077a17341db8721003a187c27892d5198e45c4081401d80060ebc1e183730d9a0e4439085cd0e62214442988bd0632040c663401b8b8e24e492c939f07b20144037807d00a224e400d8bcd034e015c03192cd000201342d28928803724e403e81ed24d604a42b992a4802b000c00983e900160e241d78373002a0f5c22082311f560e4c1cd818f076d005603e81148027000c005800d077a24e41d7802f060a039400185cd07221cc4218400d8006002c1d783910e6200341e185d3002610c4088804500fa02f2009c00300160dcc00683c30d9a174c088811b03e100360018111076e0e241d7837304c20f5c0388441001a24ec1f4400d84c200bc01c400b816e000c49c83af06e60e2400583d70882004c1f482311f560e4c1cd800d25220eda009c02f12720034137400b809201f408f80a31272003440081230031002600183e0800b0e04001c0030016002400282fb08c2) (ReplayFast.packedGroup 3 0x341b980010e861f240218863078602e400687a3256613fc27d803701b5000600689f9001600140018001077a003c61c83908003000c0068373001e000402592370786004e106864d0096005c0da400f801a007c000c00b0006001400083bd0722203c6ca800300020ef41c48373001e0f0c00983d7000a00240058eb70985004e006874300a201f407f92cd126a036ca1280ee801f05b40064001800601241c4837300020f5c220800f002327d41e1400f80660032000c00d0002001c028807d011a003c022808b0082020a007c0d501ce0ad406540079322000c0038011077a00140078d948023003402f8003000a)) (q (ReplayFast.packedGroup 2 0x7c0054011801a003c005803b000202a425b807d0122288c66f80c70306045c030400f801a002c025891080170034000806700060dcc1c4800b07ae11040078003002200348bd8000801f0034001800b07ae0dcc1c4800101d20f0c001800d0002001c1f487c900ee03ac07080a1076e0e6c7ef400b8006) (q (ReplayFast.packedGroup 1 0x1d0c06480d71d2e05bc74c400380060dcc00480050006003c1e1801107ae005436685d300260ef4349810c8027000c00a800f0786004c0054015801a) (ReplayFast.packedGroup 0 0x340008003001600440718d43000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h81 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2745 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3757,Z845,Z845⟩,(R Z1479 u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z2862,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,(R u96 Z1622 96),Z2317⟩,⟨⟨Z480,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z480,Z480⟩,⟨Z1202,Z4032,Z1202,Z1202⟩,(R u100 Z1780 100),(R u112 Z2463 112)⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1351,Z4149,Z1351,Z1351⟩,(R u70 Z1951 70),Z2606⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2777 u53 53),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u81 81),Z3854,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3972,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u96 Z1639 96),(R Z2352 u48 48)⟩,⟨⟨Z516,(R u112 Z3298 112),Z516,Z516⟩,⟨(R u121 Z1249 121),Z4054,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1838 100),(R u112 Z2481 112)⟩,⟨⟨(R u70 Z668 70),Z3519,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R u71 Z1994 71),Z2639⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2797,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z931,Z3908,Z931,Z931⟩,Z1547,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1681 65),(R u112 Z2371 112)⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨Z1286,Z4076,Z1286,Z1286⟩,(R (R Z1878 u5 5) u53 53),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z704 7),Z3606,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1413 96),(R u112 (R u100 Z2048 100) 112),Z2662⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u117 Z2836 117),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u148 148),Z3932,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1571,Z2276⟩,⟨⟨Z450,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z450,Z450⟩,⟨(R u71 Z1153 71),Z4012,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1727,(R u112 Z2411 112)⟩,⟨⟨Z593,Z3382,Z593,Z593⟩,⟨(R Z1319 u122 122),Z4121,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u96 Z771 96),Z3661,(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2098 121),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u117 Z2751 117) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3774,Z856,Z856⟩,Z1487,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z311 71),(R (R Z2883 u64 64) u184 184),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3952,Z1032,Z1032⟩,(R u96 Z1627 96),(R Z2326 u125 125)⟩,⟨⟨Z493,Z3247,Z493,Z493⟩,⟨Z1216,Z4038,Z1216,Z1216⟩,Z1789,(R u112 Z2468 112)⟩,⟨⟨(R u6 Z638 6),Z3471,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1370 u123 123),Z4154,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1967 7),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2783 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3896,Z900,Z900⟩,Z1517,Z2209⟩,⟨⟨(R u1 Z376 1),Z2904,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3976,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),(R u112 Z2357 112)⟩,⟨⟨Z524,(R u112 Z3302 112),Z524,Z524⟩,⟨(R u121 Z1261 121),Z4060,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1844 100),(R u112 Z2485 112)⟩,⟨⟨(R u70 Z676 70),Z3545,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1400 u32 32),(R u71 Z2002 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2812,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z947 u81 81),Z3912,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1553,(R u100 Z2258 100)⟩,⟨⟨Z417,Z3095,Z417,Z417⟩,⟨(R u7 Z1126 7),Z3996,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2382⟩,⟨⟨Z563,Z3327,Z563,Z563⟩,⟨(R (R Z1294 u58 58) u154 154),Z4083,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1883,Z2541⟩,⟨⟨(R u71 Z720 71),Z3611,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,Z2064,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3936,Z984,Z984⟩,Z1576,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z457,Z3198,Z457,Z457⟩,⟨Z1163,Z4016,Z1163,Z1163⟩,Z1736,(R u112 Z2415 112)⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1327,Z4126,Z1327,Z1327⟩,(R u6 Z1924 6),Z2579⟩,⟨⟨(R u112 Z778 112),Z3689,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1456,(R u121 Z2106 121),(R u100 Z2692 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3816,Z866,Z866⟩,Z1499,(R Z2168 u122 122)⟩,⟨⟨Z315,Z2887,Z315,Z315⟩,⟨(R (R Z1051 u69 69) u81 81),Z3960,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u96 Z1631 96),Z2334⟩,⟨⟨Z501,(R (R Z3260 u123 123) u125 125),Z501,Z501⟩,⟨(R u57 Z1226 57),Z4044,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1829 100),(R u112 Z2472 112)⟩,⟨⟨(R u6 Z647 6),Z3489,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1374 u123 123),Z4162,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1974 7),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2787 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3900,Z907,Z907⟩,(R u96 Z1522 96),(R Z2219 u123 123)⟩,⟨⟨(R u1 Z383 1),Z2909,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z3980,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨Z529,(R u112 (R u96 Z3306 96) 112),Z529,Z529⟩,⟨Z1271,Z4066,Z1271,Z1271⟩,(R u100 Z1848 100),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3553,Z686,Z686⟩,Z1405,Z2011,Z2648⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2823,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z3920,Z954,Z954⟩,(R u96 Z1562 96),(R u112 Z2262 112)⟩,⟨⟨Z431,(R (R Z3101 u122 122) u123 123),Z431,Z431⟩,⟨(R Z1132 u151 151),Z4002,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1715 u36 36),Z2396⟩,⟨⟨Z575,Z3353,Z575,Z575⟩,⟨Z1300,Z4088,Z1300,Z1300⟩,(R u117 Z1890 117),Z2551⟩,⟨⟨(R u71 Z727 71),Z3635,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R u57 Z2074 57),Z2680⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u117 Z2845 117),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,Z3940,Z992,Z992⟩,(R u96 Z1614 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z466,(R (R Z3207 u122 122) u125 125),Z466,Z466⟩,⟨(R Z1187 u32 32),Z4022,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1763,Z2420⟩,⟨⟨Z610,Z3415,Z610,Z610⟩,⟨Z1336,Z4131,Z1336,Z1336⟩,(R u70 Z1938 70),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3743,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,Z2122,(R u117 Z2729 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2770,Z35,Z35⟩,⟨Z884,Z3821,Z884,Z884⟩,(R u96 Z1508 96),Z2183⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2892,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3966,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1635 96),Z2339⟩,⟨⟨Z507,(R u112 Z3293 112),Z507,Z507⟩,⟨(R u57 Z1234 57),Z4048,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1833 100),(R u112 Z2476 112)⟩,⟨⟨(R u6 Z653 6),Z3501,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1379,Z4166,Z1379,Z1379⟩,(R Z1979 u167 167),Z2626⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3904,Z919,Z919⟩,Z1532,(R u112 Z2250 112)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3984,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),(R u112 Z2366 112)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R u112 (R u96 Z3310 96) 112),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1277,Z4071,Z1277,Z1277⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3598,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R u112 Z2039 112),Z2654⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2832 u53 53),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),Z3926,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1566 96),(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z440,Z3158,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4008,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1721 100),(R Z2404 u48 48)⟩,⟨⟨Z579,Z3375,Z579,Z579⟩,⟨Z1312,Z4116,Z1312,Z1312⟩,Z1905,Z2560⟩,⟨⟨Z735,Z3642,Z735,Z735⟩,Z1430,(R u57 Z2081 57),Z2684⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2850,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3944,Z1000,Z1000⟩,(R u96 Z1618 96),Z2307⟩,⟨⟨Z472,Z3211,Z472,Z472⟩,⟨(R u96 Z1194 96),Z4028,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1774 100),Z2425⟩,⟨⟨Z618,Z3425,Z618,Z618⟩,⟨(R (R Z1346 u59 59) u155 155),Z4137,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1946 70),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3750,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u117 Z2736 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u117 Z2747 117) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3767,Z847,Z847⟩,(R Z1480 u125 125),Z2145⟩,⟨⟨(R u71 Z308 71),Z2863,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3949,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1623 96),Z2320⟩,⟨⟨Z481,(R (R (R Z3236 u59 59) u64 64) u191 191),Z481,Z481⟩,⟨(R u96 Z1204 96),Z4033,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1783,(R u112 Z2464 112)⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z4150,Z1356,Z1356⟩,Z1952,Z2607⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2780 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u81 81),Z3866,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1513,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z368,Z2899,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3973,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,(R Z2353 u48 48)⟩,⟨⟨Z519,(R u96 Z3299 96),Z519,Z519⟩,⟨(R u121 Z1252 121),Z4056,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1839 100),(R u112 Z2482 112)⟩,⟨⟨(R u70 Z670 70),Z3521,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u71 Z1997 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2805,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z933,Z3909,Z933,Z933⟩,Z1549,(R u112 Z2255 112)⟩,⟨⟨(R u65 Z409 65),(R u121 Z2944 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨(R (R Z1291 u58 58) u154 154),Z4079,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1879,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u7 Z706 7),Z3608,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1414 96),(R u100 Z2049 100),Z2665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2837,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3933,Z978,Z978⟩,Z1572,Z2280⟩,⟨⟨Z451,(R (R (R Z3182 u61 61) u64 64) u190 190),Z451,Z451⟩,⟨(R u71 Z1155 71),Z4013,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1730 100),(R u112 Z2412 112)⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4122,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u112 Z772 112),Z3663,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2100 121),(R u100 Z2689 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u117 Z2752 117) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3810,Z858,Z858⟩,Z1488,Z2165⟩,⟨⟨(R u71 Z312 71),(R (R Z2884 u64 64) u184 184),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1034 117),Z3957,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1628 96),(R Z2327 u125 125)⟩,⟨⟨Z495,Z3257,Z495,Z495⟩,⟨(R u57 Z1220 57),Z4039,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1798,(R u112 Z2469 112)⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1371 u123 123),Z4155,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1968 7),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨Z88,(R u117 Z2784 117),Z88,Z88⟩,⟨Z902,Z3897,Z902,Z902⟩,(R u96 Z1518 96),Z2214⟩,⟨⟨(R u1 Z377 1),Z2906,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3977,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R u112 Z2358 112)⟩,⟨⟨Z525,(R u96 Z3303 96),Z525,Z525⟩,⟨(R Z1263 u81 81),Z4061,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u100 Z1845 100),(R u112 Z2486 112)⟩,⟨⟨(R u70 Z677 70),Z3546,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1402 96),(R u71 Z2003 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2813,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u81 81),Z3917,(R Z950 u81 81),(R Z950 u81 81)⟩,(R Z1555 u32 32),Z2259⟩,⟨⟨Z421,Z3096,Z421,Z421⟩,⟨(R u7 Z1127 7),Z3997,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1698,Z2393⟩,⟨⟨Z568,Z3328,Z568,Z568⟩,⟨(R (R Z1295 u58 58) u154 154),Z4084,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u117 Z1884 117),Z2545⟩,⟨⟨(R u71 Z721 71),Z3613,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1418 96),(R u57 Z2067 57),Z2677⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2841,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z3937,Z985,Z985⟩,Z1578,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z459,Z3204,Z459,Z459⟩,⟨Z1170,Z4017,Z1170,Z1170⟩,Z1744,(R u112 Z2416 112)⟩,⟨⟨(R Z604 u5 5),Z3390,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1328,Z4128,Z1328,Z1328⟩,(R u6 Z1925 6),Z2580⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3690,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1457,(R u121 Z2107 121),(R u100 Z2693 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2766,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3817,Z868,Z868⟩,Z1500,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2888,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,(R u96 Z1632 96),Z2335⟩,⟨⟨Z503,(R Z3261 u125 125),Z503,Z503⟩,⟨(R u57 Z1229 57),Z4045,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1830 100),(R u112 Z2473 112)⟩,⟨⟨(R u6 Z648 6),Z3491,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4163,Z1375,Z1375⟩,(R u7 Z1976 7),Z2621⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2788 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3901,Z911,Z911⟩,(R u96 Z1523 96),(R Z2220 u123 123)⟩,⟨⟨(R u1 Z386 1),Z2910,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z3981,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨Z530,(R u112 Z3307 112),Z530,Z530⟩,⟨Z1272,Z4067,Z1272,Z1272⟩,(R u100 Z1849 100),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3560,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1406 96),(R (R Z2033 u36 36) u48 48),Z2649⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2824,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z3921,Z957,Z957⟩,(R u96 Z1563 96),(R u100 Z2263 100)⟩,⟨⟨Z433,(R (R Z3102 u122 122) u123 123),Z433,Z433⟩,⟨(R u71 Z1139 71),Z4003,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1716 u36 36),Z2398⟩,⟨⟨Z576,Z3359,Z576,Z576⟩,⟨Z1301,Z4089,Z1301,Z1301⟩,(R u117 Z1892 117),Z2553⟩,⟨⟨(R u71 Z729 71),Z3637,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R u57 Z2076 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u117 Z2846 117),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z996,Z3941,Z996,Z996⟩,(R u96 Z1615 96),Z2303⟩,⟨⟨Z468,(R Z3208 u125 125),Z468,Z468⟩,⟨(R Z1189 u32 32),Z4023,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1768 u36 36),Z2421⟩,⟨⟨Z612,Z3417,Z612,Z612⟩,⟨Z1339,Z4133,Z1339,Z1339⟩,(R u70 Z1940 70),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z800 1),Z3746,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1465,Z2124,(R u117 Z2730 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2771,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3823,Z886,Z886⟩,(R u96 Z1509 96),Z2185⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3967,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u96 Z1636 96),Z2346⟩,⟨⟨Z510,(R u96 Z3294 96),Z510,Z510⟩,⟨(R u57 Z1235 57),Z4049,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1835 100),(R u112 Z2477 112)⟩,⟨⟨(R u70 Z661 70),Z3505,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4167,Z1383,Z1383⟩,(R u71 Z1988 71),Z2627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2793,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3905,Z921,Z921⟩,Z1534,(R u100 Z2251 100)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z3985,Z1105,Z1105⟩,(R u65 Z1675 65),(R u112 Z2367 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3317,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1280,Z4073,Z1280,Z1280⟩,Z1863,(R Z2511 u53 53)⟩,⟨⟨(R u7 Z700 7),Z3599,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,(R u112 (R u100 Z2042 100) 112),Z2656⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u117 Z2833 117),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z974 u148 148),Z3927,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u96 Z1567 96),(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨Z442,Z3178,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4009,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1722 100),(R Z2406 u48 48)⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨Z1316,Z4117,Z1316,Z1316⟩,(R u6 Z1912 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z739,Z3644,Z739,Z739⟩,Z1431,(R u57 Z2083 57),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2857,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3945,Z1001,Z1001⟩,(R u96 Z1619 96),Z2311⟩,⟨⟨Z474,Z3231,Z474,Z474⟩,⟨Z1196,Z4029,Z1196,Z1196⟩,(R u100 Z1775 100),Z2427⟩,⟨⟨Z619,Z3427,Z619,Z619⟩,⟨(R (R Z1347 u59 59) u155 155),Z4138,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1947 70),Z2594⟩,⟨⟨(R u1 Z808 1),Z3752,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u117 Z2738 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u117 Z2748 117) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3769,Z849,Z849⟩,Z1481,Z2158⟩,⟨⟨(R u71 Z309 71),(R (R Z2880 u64 64) u184 184),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3950,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1624 96),(R Z2323 u125 125)⟩,⟨⟨Z484,Z3245,Z484,Z484⟩,⟨(R u96 Z1207 96),Z4034,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1784,(R u112 Z2465 112)⟩,⟨⟨(R Z630 u69 69),Z3469,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1360,Z4151,Z1360,Z1360⟩,Z1958,Z2610⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2781 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u81 81),Z3868,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1514,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),Z2901,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3974,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),(R Z2355 u48 48)⟩,⟨⟨Z521,(R u112 (R u96 Z3300 96) 112),Z521,Z521⟩,⟨(R u121 Z1255 121),Z4057,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1841 100),(R u112 Z2483 112)⟩,⟨⟨(R u70 Z673 70),Z3522,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u71 Z1999 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨Z188,Z2806,Z188,Z188⟩,⟨Z942,Z3910,Z942,Z942⟩,Z1550,(R u112 Z2256 112)⟩,⟨⟨(R u65 Z411 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨Z560,Z3323,Z560,Z560⟩,⟨(R (R Z1292 u58 58) u154 154),Z4080,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1880,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z714 71),Z3609,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u112 Z2051 112),Z2674⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2838,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3934,Z979,Z979⟩,Z1573,Z2283⟩,⟨⟨Z453,(R (R (R Z3183 u58 58) u61 61) u190 190),Z453,Z453⟩,⟨(R u71 Z1156 71),Z4014,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1731 100),(R u112 Z2413 112)⟩,⟨⟨Z599,Z3385,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4123,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2568⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3665,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2102 121),(R u100 Z2690 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3811,Z860,Z860⟩,Z1490,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z313 71),(R (R Z2885 u64 64) u184 184),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1039 117),Z3958,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1629 96),(R Z2328 u125 125)⟩,⟨⟨Z496,(R (R Z3258 u123 123) u125 125),Z496,Z496⟩,⟨(R u57 Z1223 57),Z4041,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1826 100),(R u112 Z2470 112)⟩,⟨⟨(R u6 Z642 6),Z3475,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1372 u123 123),Z4156,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1971 7),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2785 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3898,Z903,Z903⟩,(R u96 Z1519 96),(R Z2217 u123 123)⟩,⟨⟨(R u1 Z379 1),Z2907,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3978,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),(R u112 Z2359 112)⟩,⟨⟨Z526,(R u112 Z3304 112),Z526,Z526⟩,⟨Z1269,Z4062,Z1269,Z1269⟩,(R u100 Z1846 100),(R u112 Z2487 112)⟩,⟨⟨(R u70 Z679 70),Z3547,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R u71 Z2004 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2814,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3918,Z951,Z951⟩,(R Z1558 u32 32),(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨Z424,(R (R Z3099 u122 122) u123 123),Z424,Z424⟩,⟨(R u7 Z1129 7),Z3998,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1701,Z2394⟩,⟨⟨Z569,Z3351,Z569,Z569⟩,⟨Z1296,Z4086,Z1296,Z1296⟩,(R u117 Z1886 117),Z2547⟩,⟨⟨(R u71 Z723 71),Z3632,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1419 96),(R u57 Z2070 57),Z2678⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u117 Z2843 117),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z3938,Z986,Z986⟩,Z1579,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z460,(R (R Z3205 u122 122) u125 125),Z460,Z460⟩,⟨Z1176,Z4018,Z1176,Z1176⟩,Z1746,(R u112 Z2418 112)⟩,⟨⟨Z607,Z3412,Z607,Z607⟩,⟨Z1333,Z4129,Z1333,Z1333⟩,(R Z1926 u166 166),Z2583⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3696,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1459,(R u121 Z2109 121),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3818,Z870,Z870⟩,(R Z1502 u32 32),Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2889,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1633 96),Z2336⟩,⟨⟨Z504,(R (R Z3263 u123 123) u125 125),Z504,Z504⟩,⟨(R u57 Z1231 57),Z4046,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1831 100),(R u112 Z2474 112)⟩,⟨⟨(R u6 Z650 6),Z3495,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1377,Z4164,Z1377,Z1377⟩,(R u7 Z1977 7),Z2623⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2790,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3902,Z913,Z913⟩,Z1525,(R Z2221 u123 123)⟩,⟨⟨(R Z391 u137 137),Z2911,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1100 70),Z3982,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1661 u161 161),Z2363⟩,⟨⟨(R Z548 u140 140),(R u96 Z3308 96),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1274,Z4068,Z1274,Z1274⟩,(R u100 Z1850 100),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3583,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1407 96),(R (R Z2036 u36 36) u48 48),Z2651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2829 u53 53),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z962,Z3922,Z962,Z962⟩,(R u96 Z1564 96),(R u100 Z2264 100)⟩,⟨⟨Z434,(R Z3103 u123 123),Z434,Z434⟩,⟨(R u71 Z1142 71),Z4004,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1717 u36 36),Z2399⟩,⟨⟨Z577,Z3372,Z577,Z577⟩,⟨Z1303,Z4113,Z1303,Z1303⟩,(R u117 Z1895 117),Z2554⟩,⟨⟨(R u71 Z730 71),Z3639,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R u57 Z2078 57),Z2682⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u117 Z2847 117),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3942,Z998,Z998⟩,(R u96 Z1616 96),Z2304⟩,⟨⟨Z469,(R (R Z3209 u122 122) u125 125),Z469,Z469⟩,⟨Z1190,Z4025,Z1190,Z1190⟩,(R Z1769 u36 36),Z2422⟩,⟨⟨Z613,Z3422,Z613,Z613⟩,⟨(R (R Z1344 u59 59) u155 155),Z4134,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1941 70),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3747,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,Z2126,(R u117 Z2732 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2775 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3824,Z889,Z889⟩,(R u96 Z1510 96),Z2188⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3968,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u96 Z1637 96),Z2348⟩,⟨⟨Z512,(R u112 Z3296 112),Z512,Z512⟩,⟨Z1237,Z4052,Z1237,Z1237⟩,(R u100 Z1836 100),(R u112 Z2478 112)⟩,⟨⟨(R u70 Z664 70),Z3506,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u71 Z1991 71),Z2630⟩⟩,⟨⟨⟨Z141,Z2794,Z141,Z141⟩,⟨Z924,Z3906,Z924,Z924⟩,Z1545,Z2252⟩,⟨⟨(R u65 Z403 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,Z3986,Z1110,Z1110⟩,(R u65 Z1676 65),(R u112 Z2368 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3318,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1281,Z4074,Z1281,Z1281⟩,(R (R Z1875 u5 5) u53 53),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z701 7),Z3602,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R u100 Z2043 100),Z2658⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u117 Z2834 117),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u148 148),Z3928,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1569 96),(R u112 Z2268 112)⟩,⟨⟨Z443,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z443,Z443⟩,⟨(R u71 Z1150 71),Z4010,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,(R u112 Z2409 112)⟩,⟨⟨Z590,Z3378,Z590,Z590⟩,⟨(R Z1317 u122 122),Z4119,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3645,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1440,(R u121 Z2093 121),Z2686⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3946,Z1002,Z1002⟩,(R u96 Z1620 96),Z2313⟩,⟨⟨Z477,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z477,Z477⟩,⟨(R u96 Z1198 96),Z4030,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u100 Z1777 100),Z2434⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R (R Z1348 u59 59) u155 155),Z4139,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u70 Z1949 70),Z2598⟩,⟨⟨(R u1 Z811 1),Z3754,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u117 Z2739 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u117 Z2750 117) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3773,Z854,Z854⟩,Z1486,Z2161⟩,⟨⟨(R u71 Z310 71),(R (R Z2881 u64 64) u184 184),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3951,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u96 Z1626 96),(R Z2325 u125 125)⟩,⟨⟨Z490,Z3246,Z490,Z490⟩,⟨Z1212,Z4037,Z1212,Z1212⟩,Z1786,(R u112 Z2467 112)⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨Z1365,Z4152,Z1365,Z1365⟩,(R u7 Z1965 7),Z2613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2782 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3895,Z898,Z898⟩,Z1516,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),Z2903,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3975,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R u112 Z2356 112)⟩,⟨⟨Z522,Z3301,Z522,Z522⟩,⟨(R u121 Z1258 121),Z4059,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1842 100),(R u112 Z2484 112)⟩,⟨⟨(R u70 Z674 70),Z3524,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R u71 Z2000 71),Z2643⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2811,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u81 81),Z3911,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1552,(R u100 Z2257 100)⟩,⟨⟨(R u65 Z412 65),Z3052,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z3995,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1687,Z2380⟩,⟨⟨Z561,Z3325,Z561,Z561⟩,⟨(R (R Z1293 u58 58) u154 154),Z4081,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u117 Z1881 117),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R u112 (R u100 Z2054 100) 112),Z2675⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2839,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z3935,Z982,Z982⟩,Z1575,Z2289⟩,⟨⟨Z454,(R (R (R Z3184 u58 58) u64 64) u190 190),Z454,Z454⟩,⟨Z1158,Z4015,Z1158,Z1158⟩,(R u100 Z1733 100),(R u112 Z2414 112)⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,(R u6 Z1923 6),Z2570⟩,⟨⟨(R u96 Z777 96),Z3670,(R u96 Z777 96),(R u96 Z777 96)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2104 121),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3813,Z863,Z863⟩,Z1491,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2886,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1045 117),Z3959,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1630 96),Z2329⟩,⟨⟨Z500,(R (R Z3259 u123 123) u125 125),Z500,Z500⟩,⟨(R u57 Z1225 57),Z4042,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1828 100),(R u112 Z2471 112)⟩,⟨⟨(R u6 Z644 6),Z3488,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1973 7),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2786 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3899,Z905,Z905⟩,(R u96 Z1520 96),Z2218⟩,⟨⟨(R u1 Z382 1),Z2908,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z3979,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),Z2360⟩,⟨⟨Z527,(R u96 Z3305 96),Z527,Z527⟩,⟨Z1270,Z4063,Z1270,Z1270⟩,(R u100 Z1847 100),Z2488⟩,⟨⟨Z682,Z3550,Z682,Z682⟩,Z1404,Z2005,Z2647⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2815,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3919,Z952,Z952⟩,(R u96 Z1561 96),(R u112 Z2261 112)⟩,⟨⟨Z425,(R (R Z3100 u122 122) u123 123),Z425,Z425⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2395⟩,⟨⟨Z574,Z3352,Z574,Z574⟩,⟨Z1298,Z4087,Z1298,Z1298⟩,Z1889,Z2548⟩,⟨⟨(R u71 Z726 71),Z3633,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1420 96),(R u57 Z2072 57),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u117 Z2844 117),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3939,Z990,Z990⟩,Z1586,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z463,(R (R Z3206 u122 122) u125 125),Z463,Z463⟩,⟨(R Z1184 u32 32),Z4021,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1760,Z2419⟩,⟨⟨Z609,Z3413,Z609,Z609⟩,⟨Z1334,Z4130,Z1334,Z1334⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨(R u1 Z795 1),Z3742,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,Z2117,(R u117 Z2727 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2768,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z882,Z3820,Z882,Z882⟩,(R Z1505 u32 32),Z2181⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2890,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3965,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1634 96),Z2337⟩,⟨⟨Z506,Z3292,Z506,Z506⟩,⟨(R u57 Z1232 57),Z4047,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1832 100),(R u112 Z2475 112)⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1378,Z4165,Z1378,Z1378⟩,(R u7 Z1978 7),Z2624⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3903,Z916,Z916⟩,Z1526,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3983,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u112 (R u96 Z3309 96) 112),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1275,Z4070,Z1275,Z1275⟩,(R u100 Z1851 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3585,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1408 96),(R u100 Z2038 100),Z2652⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2830 u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),Z3925,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1565 96),Z2265⟩,⟨⟨Z437,(R Z3104 u122 122),Z437,Z437⟩,⟨(R u71 Z1144 71),Z4007,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1720 100),Z2401⟩,⟨⟨Z578,Z3373,Z578,Z578⟩,⟨Z1309,Z4114,Z1309,Z1309⟩,(R Z1900 u69 69),Z2557⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,(R u57 Z2080 57),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2849,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3943,Z999,Z999⟩,(R u96 Z1617 96),Z2306⟩,⟨⟨Z471,(R Z3210 u122 122),Z471,Z471⟩,⟨(R u96 Z1191 96),Z4026,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1773 100),Z2424⟩,⟨⟨Z616,Z3424,Z616,Z616⟩,⟨(R (R Z1345 u59 59) u155 155),Z4136,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1944 70),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3749,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2135,(R u117 Z2733 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2776 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z892 u81 81),Z3825,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u96 Z1511 96),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3971,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u96 Z1638 96),(R Z2351 u48 48)⟩,⟨⟨Z513,(R u96 Z3297 96),Z513,Z513⟩,⟨(R u121 Z1246 121),Z4053,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1837 100),(R u112 Z2479 112)⟩,⟨⟨(R u70 Z667 70),Z3517,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u71 Z1993 71),Z2632⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2796,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z929,Z3907,Z929,Z929⟩,Z1546,Z2253⟩,⟨⟨(R u65 Z405 65),(R u121 Z2942 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),(R u112 Z2369 112)⟩,⟨⟨Z554,Z3319,Z554,Z554⟩,⟨Z1283,Z4075,Z1283,Z1283⟩,(R (R Z1876 u5 5) u53 53),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u7 Z703 7),Z3603,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1412 96),(R u112 Z2045 112),Z2660⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u117 Z2835 117),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u148 148),Z3931,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1570 96),(R u100 Z2269 100)⟩,⟨⟨Z448,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z448,Z448⟩,⟨(R u71 Z1152 71),Z4011,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,(R u112 Z2410 112)⟩,⟨⟨Z592,Z3380,Z592,Z592⟩,⟨(R Z1318 u122 122),Z4120,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1915 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u96 Z768 96),Z3651,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1450 u61 61) u157 157),(R u121 Z2096 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2860,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3947,Z1003,Z1003⟩,(R u96 Z1621 96),Z2315⟩,⟨⟨Z478,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z478,Z478⟩,⟨(R u96 Z1200 96),Z4031,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u100 Z1778 100),(R u112 Z2462 112)⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨Z1349,Z4147,Z1349,Z1349⟩,(R u70 Z1950 70),Z2601⟩,⟨⟨(R Z814 u145 145),Z3756,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1478 u125 125),(R (R Z2142 u58 58) u170 170),(R u117 Z2742 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
