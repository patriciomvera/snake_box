import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3506487) (lf 548883) (lf 548883)) (lf 1417261) (lf 14295867589) (lf 9445746397716005126304)) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 5436465223) (lf 909415)) (node (node (lf 12684861589) (lf 116560715481146) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 6375923735) (lf 1153058410315055288)) (node (lf 29140078370853) (lf 8523341855) (lf 139103053766869) (lf 1157563659344150720))) (node (node (node (lf 13691617436) (lf 3162439) (lf 13691617436) (lf 13691617436)) (lf 12685025453) (lf 14027382921) (lf 13208364209916567371846)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740181) (lf 14966972615) (lf 140203773452463)) (node (node (lf 12819112095) (lf 119860995244116) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 16711884953) (lf 139105067180221)) (node (lf 6912532515) (lf 1441187619047604256) (lf 9298167940976408625308) (lf 3178761))) (node (node (node (lf 82814444134824463330082835) (lf 3539285) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 6107553867) (lf 9076870068535266164902)) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (lf 170428463366166) (lf 5704933395) (lf 203416228479026)) (node (node (lf 10625756950164884652056) (lf 138553498501216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399665309) (lf 122610245066955) (lf 1720444884026638398)) (node (lf 10920940892388331913224) (lf 141300197728417) (lf 123710025195727) (lf 3195157))) (node (node (node (lf 10182836931263069331474) (lf 3514795) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3288703017) (lf 6241755205) (lf 1630363545496207434)) (node (node (lf 1946378261) (lf 1376296) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 1531274456545771588) (lf 2039929)) (node (lf 2886000675) (lf 9298023808193998979228) (lf 68725718605909) (lf 9445881518900173848766)) (node (lf 8560118009301034123400) (lf 6644392003) (lf 1585320401457348688) (lf 3227941)))) (node (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 6912794691) (lf 843875)) (node (node (lf 253975) (lf 3506547) (lf 253975) (lf 253975)) (lf 3959840803) (lf 6375989323) (lf 8523735143)) (node (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 188021991850006) (lf 16980599003)) (node (lf 99517413499043) (lf 140200686117039) (lf 123709890928845) (lf 3219847))) (node (node (node (lf 148439304618014) (lf 3162443) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 15638143173) (lf 135805726957799)) (node (node (lf 88520954912905) (lf 3473789) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447573) (lf 1712209) (lf 139654017433774)) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 12765570287955625001034) (lf 139104127525053)) (node (lf 127004935774371) (lf 106115691421857) (lf 69825498701915) (lf 3244301))) (node (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 120410416455883) (lf 7047274537)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 6107586627) (lf 2023603)) (node (node (lf 106113677893785) (lf 2064508) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 9224371956933029675210) (lf 141304358953183)) (node (lf 128104984289447) (lf 9445602264933595545776) (lf 140202833862815) (lf 3424537))) (node (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 13758980293) (lf 1630363544824922154)) (node (node (lf 4093911069) (lf 139649252048936) (lf 4093911069) (lf 4093911069)) (lf 33539064422427) (lf 121510599237829) (lf 25233924200)) (node (lf 11208532131) (lf 35738356244511) (lf 68725987057749) (lf 141304359002305)) (node (lf 32438747488291) (lf 13624729795) (lf 123710025212121) (lf 3457321)))) (node (node (node (node (lf 17717067785) (lf 3350935) (lf 17717067785) (lf 17717067785)) (lf 4094009381) (lf 15503777987) (lf 811043)) (node (node (lf 10604437650) (lf 3408249) (lf 10604437650) (lf 10604437650)) (lf 12148170899) (lf 100949364644900102929465414) (lf 8523735087)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 136904298930389) (lf 16846119099)) (node (lf 98967590576290) (lf 864796144299262110) (lf 139103322218653) (lf 3326211))) (node (node (node (lf 13825851550) (lf 3440975) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 1044953874766020804) (lf 128108608413863)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 14027448525) (lf 1657385143260479568)) (node (node (lf 8191210140627843104918) (lf 1785946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 12765570287405265141786) (lf 1139548160517701820)) (node (lf 126455515512999) (lf 141300197744825) (lf 6510338079) (lf 3211535))) (node (node (node (lf 14161240211) (lf 3391835) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 119860593524939) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 106115288604825) (lf 14295916691) (lf 1859795)) (node (node (lf 864779649745649816) (lf 139653412798566) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472861) (lf 9224362949183415074970) (lf 141304358756543)) (node (lf 128104984289445) (lf 9445602263833815416992) (lf 1008928926708908190) (lf 3195163))) (node (node (node (lf 117110136316053) (lf 3441003) (lf 117110136316053) (lf 117110136316053)) (lf 97318457409704) (lf 14832771277) (lf 892973)) (node (node (lf 6241624093) (lf 119858847760436) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 8117540287063797563540) (lf 141303956299961)) (node (lf 11476983971) (lf 8523358271) (lf 68725718556749) (lf 141304224751841)) (node (lf 10994520702001000833058) (lf 15235375299) (lf 141302345490641) (lf 3375413)))) (node (node (node (node (lf 147339658756124) (lf 3522881) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 14564253893) (lf 1892455)) (node (node (lf 1261021641035644936) (lf 3506553) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1482805) (lf 16040730831) (lf 8523735119)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 136903762026649) (lf 208915598639164)) (node (lf 3154452519) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 3482023))) (node (node (node (lf 3422724115) (lf 3375445) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 1044953874766020744) (lf 9076870068535266394310)) (node (node (lf 7969822190145161576596) (lf 3506559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228177943) (lf 1728595) (lf 1657384043480219696)) (node (node (lf 35736342732825) (lf 139652607492186) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 122610379350171) (lf 210015244632158)) (node (lf 57727112241189) (lf 106115557171361) (lf 8523604059) (lf 3326223))) (node (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 6241755211) (lf 7449976931)) (node (node (lf 981871590655615122) (lf 105564391079976) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845361676440) (lf 1744981) (lf 17114800375)) (node (lf 1335331) (lf 9298023808194401697964) (lf 53332555817037) (lf 9445881521099734106334)) (node (lf 6789194545579406164104) (lf 5570601027) (lf 1843297) (lf 3211553))) (node (node (node (lf 954862087250813074) (lf 3408241) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 15906611405) (lf 16913375436)) (node (node (lf 14832345243) (lf 136351522422836) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 990910679573102740) (lf 141303956054201)) (node (lf 15235113123) (lf 8523341883) (lf 123709890977997) (lf 1157564759124410592)) (node (lf 95669055742114) (lf 178125984538690) (lf 141302345375905) (lf 3359031))))) (node (node (node (node (node (lf 141841429446674) (lf 3522871) (lf 141841429446674) (lf 141841429446674)) (lf 3288703019) (lf 116561924366530) (lf 9445746397715736690848)) (node (node (lf 2080579607) (lf 3391859) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 6376005711) (lf 1040495)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 188022797254726) (lf 1121531562716496056)) (node (lf 1315075283132653602) (lf 106115691405487) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (lf 15906250925) (lf 15638143175) (lf 13208364209916567371814)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995733) (lf 16040714439) (lf 139654017630414)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 1117015867454554264) (lf 141304224653533)) (node (lf 6912598055) (lf 1441187618913386528) (lf 1826911) (lf 3227913))) (node (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 6107521091) (lf 9076870067985174806694)) (node (node (lf 50031738724379) (lf 105563317338136) (lf 50031738724379) (lf 50031738724379)) (lf 1396149972701069334) (lf 745555) (lf 2056439)) (node (node (lf 10625756967207516225564) (lf 139653010145376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100906021045) (lf 122610245066907) (lf 141304358985967)) (node (lf 97318121824421) (lf 141300197695649) (lf 140202833862875) (lf 3227925))) (node (node (node (lf 10182981046451145187346) (lf 3359079) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4362477613) (lf 7315497029) (lf 1630363545496207402)) (node (node (lf 4093878299) (lf 126455112319016) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 1531274456545771540) (lf 25233924200)) (node (lf 3422871587) (lf 1564735) (lf 68725718605901) (lf 9408965512754617893054)) (node (lf 8560118009301034107016) (lf 13356277955) (lf 1585320401457348640) (lf 3162407)))) (node (node (node (node (lf 13020446866) (lf 3522875) (lf 13020446866) (lf 13020446866)) (lf 3288703013) (lf 6912860231) (lf 6913024067)) (node (node (lf 87421443301523) (lf 3539315) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 6375989319) (lf 7449927759)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (lf 9224227824150619963546) (lf 188022797156374) (lf 16980598971)) (node (lf 99517413531813) (lf 140200686117023) (lf 139103322218709) (lf 3227907))) (node (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 15637979273) (lf 131407277777095)) (node (node (lf 101715631349909) (lf 3506557) (lf 101715631349909) (lf 101715631349909)) (lf 101716973625493) (lf 6510223439) (lf 7449976913)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 12765570287955625000986) (lf 1153060609606910172)) (node (lf 127005338443943) (lf 141300197744829) (lf 53332690034719) (lf 3260685))) (node (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 120407060603027) (lf 1245208) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 6107586579) (lf 2056419)) (node (node (lf 123705863938201) (lf 2080894) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 8191345281055680184474) (lf 141304358953151)) (node (lf 101716168335497) (lf 9445602264933595545760) (lf 140202699612367) (lf 3490073))) (node (node (node (lf 117110136283283) (lf 3539303) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 14832738507) (lf 1941613)) (node (node (lf 6241394717) (lf 102266661453876) (lf 6241394717) (lf 6241394717)) (lf 94902964506261946789871642) (lf 121510599237781) (lf 25233924200)) (node (lf 11476967587) (lf 69823350956091) (lf 53332555767837) (lf 141304358969569)) (node (lf 3154468899) (lf 14161600707) (lf 141302345490653) (lf 3195179)))) (node (node (node (node (lf 11342651529) (lf 3375425) (lf 11342651529) (lf 11342651529)) (lf 7315234853) (lf 15503843527) (lf 15504007363)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 14027448523) (lf 8523735143)) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 123709622493337) (lf 2072701)) (node (lf 98967590600869) (lf 1144019871287689390) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 1204243) (lf 3490127) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 972891882010476680) (lf 135805726941351)) (node (node (lf 101715631349897) (lf 3408255) (lf 101715631349897) (lf 101715631349897)) (lf 828761849185206420) (lf 15101206735) (lf 1657385143260479536)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 122610379350227) (lf 1153060608667254972)) (node (lf 126455515504802) (lf 106115691323553) (lf 69825498701903) (lf 3244303))) (node (node (node (lf 7748434236364146507923) (lf 3440987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 119860593516738) (lf 15638257833)) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184553) (lf 14698569923) (lf 1859763)) (node (node (lf 1008894837821505688) (lf 138555109113976) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100905971885) (lf 9224371956382669815962) (lf 140204310388959)) (node (lf 101716168319113) (lf 1597507) (lf 1144037465621479582) (lf 3244315))) (node (node (node (lf 117110136348821) (lf 3457387) (lf 117110136348821) (lf 117110136348821)) (lf 105564995961004) (lf 15906513101) (lf 8389500973)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 990910679573217428) (lf 136905775456441)) (node (lf 12013854883) (lf 69823350956079) (lf 68725718556701) (lf 141304224751809)) (node (lf 102816082665643) (lf 8338874188302428700867) (lf 123710025113761) (lf 3391797)))) (node (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 15637995717) (lf 61029808365639)) (node (node (lf 1261025489527685128) (lf 3539321) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 13893198023) (lf 8523735087)) (node (node (lf 6375858207) (lf 136352327729216) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 16711950553) (lf 1711436585126035516)) (node (lf 56628003282983) (lf 1581121) (lf 9298167940976811344028) (lf 3514795))) (node (node (node (lf 5570207763) (lf 3391829) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 1044953874766004360) (lf 9076870068535266394278)) (node (node (lf 7969822186296669536392) (lf 3539327) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170428463464486) (lf 696403) (lf 811091)) (node (node (lf 53330676293661) (lf 1835104) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 121510733439131) (lf 210015244632126)) (node (lf 10920688686960707141640) (lf 141300197728441) (lf 6376087583) (lf 3358995))) (node (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 7315497035) (lf 7315677227)) (node (node (lf 981886983952629915) (lf 116559507521576) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116998273120764072) (lf 51132995624981) (lf 16712130791)) (node (lf 2617548835) (lf 9298023808194401697948) (lf 68725987057755) (lf 9445881521099734106302)) (node (lf 8560118009301034123428) (lf 6644342851) (lf 53332690051153) (lf 3277089))) (node (node (node (lf 954862087519248530) (lf 3441009) (lf 954862087519248530) (lf 954862087519248530)) (lf 434227) (lf 8707854109071898132676) (lf 16913375404)) (node (node (lf 10805813397) (lf 138550545711156) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 6376022087) (lf 136904835801273)) (node (lf 8338730055520019054755) (lf 69823216705583) (lf 139103322218715) (lf 1157564759124410560)) (node (lf 102266259734699) (lf 13758931139) (lf 9445746397716005191888) (lf 3408183))))) (node (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 1630279) (lf 9445746396616225063072)) (node (node (lf 204823) (lf 3424627) (lf 204823) (lf 204823)) (lf 417827) (lf 7449747535) (lf 909391)) (node (node (lf 14832607389) (lf 123157785346106) (lf 14832607389) (lf 14832607389)) (lf 7010609527555859234970) (lf 1540282755110715414) (lf 1153058409375531192)) (node (lf 95119098552483) (lf 106115691405471) (lf 139103053766861) (lf 3187075))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (lf 12684992677) (lf 14564335813) (lf 13208337187768711561254)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 16040845519) (lf 139654017630382)) (node (node (lf 10671579287) (lf 1736788) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 1794139) (lf 141304224653501)) (node (lf 10847144907794660253730) (lf 106115691421881) (lf 6510338139) (lf 3178765))) (node (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 50031738707987) (lf 116558433779736) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 680003) (lf 2023651)) (node (node (lf 106113677910169) (lf 1884262) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 122610245001371) (lf 141304358985919)) (node (lf 92919941079177) (lf 141300197630113) (lf 123710025195679) (lf 3277077))) (node (node (node (lf 10182981059645553156114) (lf 3408231) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4362477609) (lf 7315628109) (lf 1630363545496010794)) (node (node (lf 6241361947) (lf 136350717116456) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 1531270608053633044) (lf 25233924200)) (node (lf 6644097059) (lf 4362592315) (lf 68725718605853) (lf 141304359002361)) (node (lf 1400875) (lf 13624713411) (lf 1585320401457250336) (lf 3211559)))) (node (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 1468229558850871362) (lf 6913024035)) (node (node (lf 10201784466) (lf 3252619) (lf 10201784466) (lf 10201784466)) (lf 12550840499) (lf 7449731143) (lf 7449927727)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 9224218816401005428890) (lf 1540282755110715414) (lf 17114816731)) (node (lf 94569275629730) (lf 140200551866543) (lf 123709890928797) (lf 3260675))) (node (node (node (lf 1695903) (lf 3293515) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 15638143185) (lf 131407277777063)) (node (node (lf 119307817394325) (lf 3539325) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 6510223437) (lf 7449976881)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 12765570287955624935450) (lf 1153060609606910140)) (node (lf 127005338427555) (lf 106115691389105) (lf 6510338127) (lf 3326221))) (node (node (node (lf 14161207443) (lf 3539287) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 120410416439491) (lf 8121032745)) (node (node (lf 120409073885339) (lf 126454038577176) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 14698586323) (lf 2056403)) (node (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472885) (lf 9224371956933029675162) (lf 141304358887647)) (node (lf 128105521160359) (lf 9445602264933595480224) (lf 140202699612319) (lf 3522841))) (node (node (node (lf 99516339658901) (lf 3359083) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 15906480331) (lf 1024109)) (node (node (lf 4093878293) (lf 105565196386356) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 121510330671253) (lf 141303956300009)) (node (lf 12013838499) (lf 4362592303) (lf 68725987057741) (lf 141304358969537)) (node (lf 3959808043) (lf 15235342531) (lf 123710025179345) (lf 3244331)))) (node (node (node (node (lf 11275534473) (lf 3408193) (lf 11275534473) (lf 11275534473)) (lf 7315365933) (lf 127007486173379) (lf 15504007331)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 14027448519) (lf 7449927759)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 35738222026797) (lf 16711885013) (lf 208915598770268)) (node (lf 1368103) (lf 1144019871287689374) (lf 139103053717661) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 1044949476048404616) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 15101206733) (lf 1657385143260282928)) (node (node (lf 35736342749209) (lf 136354072559706) (lf 35736342749209) (lf 35736342749209)) (lf 95509714816837451367415836) (lf 122610379350219) (lf 2089087)) (node (lf 1384489) (lf 141300197744817) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 1679437) (lf 16712016041)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184537) (lf 14698569875) (lf 1728691)) (node (node (lf 1008911880453079196) (lf 139654620758136) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100905971869) (lf 1810525) (lf 140204310257855)) (node (lf 101716705222793) (lf 4765294659) (lf 1144037465621381278) (lf 3277083))) (node (node (node (lf 810733705035423890) (lf 3285391) (lf 810733705035423890) (lf 810733705035423890)) (lf 105564995961000) (lf 14832738501) (lf 8389501005)) (node (node (lf 10537361557) (lf 1474612) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 972894631594852500) (lf 141303956185305)) (node (lf 15235080355) (lf 4228341807) (lf 105180088500219139439820828) (lf 141304224555201)) (node (lf 102815948431523) (lf 1613893) (lf 141302345490593) (lf 3424565)))) (node (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 13356277897) (lf 61029808365607)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125460) (lf 14966972619) (lf 69826438291535)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 15101272217) (lf 1711436585126035516)) (node (lf 6912548903) (lf 1441187619047702576) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 7969822190145161576584) (lf 92369177608216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170428463464470) (lf 6107603027) (lf 811059)) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 138003542139083) (lf 210015244501054)) (node (lf 10920940892388331929636) (lf 106115557105825) (lf 8523604047) (lf 3522835))) (node (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (lf 4362477615) (lf 5436448837) (lf 7449894987)) (node (node (lf 981886983818403986) (lf 119858042454056) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116998273120665752) (lf 46734814781461) (lf 17114783975)) (node (lf 2885984291) (lf 9298023808194401632412) (lf 53332555816989) (lf 9445881521099733975230)) (node (lf 8560081976655523119240) (lf 5033746499) (lf 53332689952801) (lf 3457315))) (node (node (node (lf 954862087519273109) (lf 3457393) (lf 954862087519273109) (lf 954862087519273109)) (lf 3959857203) (lf 1695823) (lf 15906472108)) (node (node (lf 12684894365) (lf 139650057355316) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 6376022039) (lf 1153058410315186392)) (node (lf 1351717) (lf 69823216705567) (lf 123709890977949) (lf 1157564759124213952)) (node (lf 102266125508770) (lf 14295802051) (lf 8302034753247350751392) (lf 3424567))))) (node (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 5302181955) (lf 1859683)) (node (node (lf 188435) (lf 3473779) (lf 188435) (lf 188435)) (lf 417811) (lf 5302214727) (lf 909359)) (node (node (lf 8117414157133615939732) (lf 1523770) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029098) (lf 188022797254678) (lf 17114833147)) (node (lf 99517145063587) (lf 140200686117051) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (lf 15906218149) (lf 15638077637) (lf 128108608643239)) (node (node (lf 101715094462601) (lf 3441021) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447589) (lf 8781650092566125297862) (lf 131407076245678)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 51133398278219) (lf 141304224522429)) (node (lf 96218610196643) (lf 106115691421873) (lf 53332690034767) (lf 3195149))) (node (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 113813212455107) (lf 8121032807)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 679955) (lf 2023635)) (node (node (lf 123708011454623) (lf 2031736) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021021) (lf 120410684874907) (lf 141304358953199)) (node (lf 101716705222823) (lf 7121298999747529801888) (lf 140202833862863) (lf 3375385))) (node (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (lf 11215908654132681343016) (lf 14027432139) (lf 1630362445313294378)) (node (node (lf 2214830101) (lf 138549740404776) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 121510330785941) (lf 3080313)) (node (lf 87650737709102135901454371) (lf 35738356244527) (lf 53332555767885) (lf 141304359002337)) (node (lf 3959791659) (lf 15235326147) (lf 1585320401323032608) (lf 3309863)))) (node (node (node (node (lf 17716936713) (lf 3309885) (lf 17716936713) (lf 17716936713)) (lf 7315267629) (lf 13893165251) (lf 811075)) (node (node (lf 10604445847) (lf 3375481) (lf 10604445847) (lf 10604445847)) (lf 12148170915) (lf 7449862223) (lf 8523735119)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 9224227823600260169882) (lf 15101272277) (lf 17114816699)) (node (lf 98967322140834) (lf 140200551866527) (lf 139103322218701) (lf 3293443))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 15638143113) (lf 135805324288167)) (node (node (lf 101715094446217) (lf 3359103) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571364) (lf 1513262256791076940) (lf 7449747505)) (node (node (lf 14966841503) (lf 123159932829786) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 12765561280206010400794) (lf 1153060609606779068)) (node (lf 95668787273890) (lf 106115691389089) (lf 8523620447) (lf 3162383))) (node (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 113263389532354) (lf 16712016103)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 14295916739) (lf 2056371)) (node (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 9224371956933029609626) (lf 141304358887615)) (node (lf 97318121808009) (lf 9445602264933327044768) (lf 1144037465621479630) (lf 3162395))) (node (node (node (lf 117108525703317) (lf 3391851) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 14027432133) (lf 893005)) (node (node (lf 6241361941) (lf 116560312827956) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 990910679573217476) (lf 141303956299993)) (node (lf 15235063971) (lf 4362592287) (lf 68725987057693) (lf 141304358772929)) (node (lf 3959775267) (lf 14161633475) (lf 123710025179297) (lf 3309873)))) (node (node (node (node (lf 630829) (lf 3440961) (lf 630829) (lf 630829)) (lf 11879686315) (lf 126457663250626) (lf 126459072495778)) (node (node (lf 1261025489527685140) (lf 3473785) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 837768498751226002) (lf 14966989007) (lf 7449927727)) (node (node (lf 4228112407) (lf 1572928) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 14564368537) (lf 208915598770236)) (node (lf 2751782947) (lf 1144019871287591070) (lf 9298167940976811344076) (lf 3449251))) (node (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 1044953874094915720) (lf 135805189808295)) (node (node (lf 7969714099905612644488) (lf 3473791) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 123159329751244) (lf 1657385142991847472)) (node (node (lf 53330676293663) (lf 138553095848026) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 138003676373211) (lf 69826438225983)) (node (lf 26940786663461) (lf 141300197744801) (lf 6376087631) (lf 3293455))) (node (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 5167996997) (lf 136355080093864)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 981901281160872082) (lf 1126035161941164210)) (node (node (lf 1008911880453062808) (lf 139654889193596) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7084401006900703232156) (lf 53332555817045) (lf 140203773386943)) (node (lf 128105521225897) (lf 5033730115) (lf 1144036915530023070) (lf 3178785))) (node (node (node (lf 954848893111279762) (lf 3375473) (lf 954848893111279762) (lf 954848893111279762)) (lf 105564995944616) (lf 15906480325) (lf 8389500973)) (node (node (lf 12684861595) (lf 126455917625396) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 990909030104334484) (lf 141303956185273)) (node (lf 12013887651) (lf 4228341791) (lf 123709890978005) (lf 141303956119745)) (node (lf 102816082649251) (lf 46734412128323) (lf 123709890961569) (lf 3506485)))) (node (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 14564335815) (lf 56631493189671)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (lf 1387137825643986964) (lf 16040714443) (lf 140203773452495)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 136904298930329) (lf 139105067180253)) (node (lf 3154436131) (lf 1441187619047702560) (lf 9298154428528259072156) (lf 3383707))) (node (node (node (lf 3422740499) (lf 3490133) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 6107537483) (lf 9076843046387410583718)) (node (node (lf 7969822190145161560200) (lf 98966247473176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170427658059798) (lf 5704933443) (lf 679987)) (node (node (lf 10625612834976808796184) (lf 136354475212896) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399665325) (lf 121510733373595) (lf 1720444884026638398)) (node (lf 10920940892388331929608) (lf 141300197728433) (lf 8523603999) (lf 3178773))) (node (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 6241787981) (lf 7449894955)) (node (node (lf 2214830107) (lf 123156577386536) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 51132995510293) (lf 139654621749478)) (node (lf 6644080675) (lf 9298010295745849426076) (lf 51133398294605) (lf 9445881521099197104318)) (node (lf 8560118005452542083208) (lf 6644359235) (lf 53332555735073) (lf 3178789))) (node (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 5436465227) (lf 1957999)) (node (node (lf 14832378013) (lf 105565599039546) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 5570617367) (lf 1153058410315186360)) (node (lf 29139809902627) (lf 8523341871) (lf 121510733455565) (lf 1157564758855778496)) (node (lf 102266259726498) (lf 117111747289283) (lf 9445746397716005191840) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21da52cc71514b222825a3c28d06112d1614981f8968729e438c4b418e2a29e439c4a2f945e229a59fca570f3f22bc3cf88a1167b19b438a4b3b8bc61c64507885a96731a043048620966f09ec14d4b358cd61cb216dc2db00e20b72599cb1b0dad2cc63738a59111d281e0ce86c10c46281c4414b2f86e229c4596c2bb165722d43fec8950ff92ca645a8867912a219a593c64f0df92c9645c89f309c12c8e4fc84e296430c4c1774b1f909621844004b1d911e09ec440c79f11021b0258dc005000e185a54cc845114a220a41dca9910752c661f683e708692c5e1fa8432962b0c4438c4a6994d22bc2589c085027a141c421c8430f3e21642f14b1189762c2a587ca67111d1e6e57f884b010a0d94141879b10020af2586c4bb15fd2c2e02e8af1161320e4042879f1086141a581cb0305392c1e13286b2960b12ec2704b0394ce1fc2580c4d501ad2bfe042850695fb0b3437f47a58032111441487a492cb1b044b286e895f71c2457cc57b0e5d2bde322843495eb19f43984af3889e154a578c4bb09c52066383872a8f3b1e7440c4aef8d261882576c4bb0ad2138c524871a95d70d94574c283132d2b9e387875a95cb1a0c571c5af0e712b8614182bc95bf1a4c3114add857606dc1ce4adb86ca0af23fcc5690e291f1e3fc88b10f8d2b6614186c095af1d943954ad5880a10d2569c371146b0aec51a87fc8f0f227c3c34ad1827a0e8a3d3c7a700512b3e2028508959b02142844acb8422082c1d14ac9810a0afa563c36f01122b1613d82bc958719a4331845b08892b0609b836f0741286e02e8a1a957f0c4c1cf4abd833a188a55dc27d06260a6a55cc69315052ade3d28018942328443734ab58dce19b44b4c96911252ace25d897f80ba138a3c2c78512fd2ac61948718955f017414e41e783ce07bc295852901860314556c443087e25f2414c89d10510d6e1f2846908050d661ad801b06b12aae266854c93eb0d444fa4aa9835a18fa553c7590eba0e2c4dd4aa588ea100a551c3510e5d2a86395872d069e26262c38988953f0b440a780bc953b0d341584a9b882618e254cc79510b6178a54bc8910dc92a5645a8a938f2e1b8a548c01301792a3e0ca8642951b16942f14a8b880a190a544c19505752a1e1bc8a44950b27b44484a8386e21cea540c607032a18ea53fc2cf0e0129f616786fe94f71e7c421850294f3278c4504a778cd61ad253ac79f115e2912539c5af14e30dc439e4a6f948a27464e8850294db22544234a6b8a421c12534c98b0a05299e458884294cb14843814a63844a0aca530c31914bf19b438b4485890612123dcc28d066e0aba3c9c0290f261ee2357c73f07421abc2f24a5d863e0bba52dc4c30b4a14aa52cc79f115e295e341873894ab03542a94a539076229442d4a518d7e1392527c0d5061d29361a6872e8d3b1a7439c4a4b8caa1c0a4b3c9670fe929264b3883c948f182431147b18f621a6c0144a458b5e1cf2521c69f0eb129064f18858947f09440184a3d8fe6205251dc5b30bca1216242873894730b2438047f3914a1fca3e5c8610f9528de4f4895c946b273c39d4a33880213ba518c7f91162204a517c95d0f2f1e5c4494a2d93ca25723e7c89d0f9d28ae4498895102d28a634c873a8fa3227c3e84a278a2a1c0a512c6930e71288e281848d0e7128863478738943f0d0c1844a1d912e21a43114a1b897613923f4c3190e311e663cc87e894331b043f888b11101285e1ff84ee942b194416986fe94271bac38c8a119122283e45288a2941b1ddc37e4a0b85921bfa4bbc70f070e25da504c7090a99281e3ca8864940b19544f54a038caa1bf24fec4cd13f928063cf88af0e7527fe32a86fe93fb15dc2a649f993f220ea4fdc7f313f31e544fbc8910dcd27d61a7802093e71e6c41f49f18ee61c024f7c83f0fef21843fb49ed914a20ea4f5c2cd0e0527a6447879f115e27324f3c7070e59279644789e3916222ba4f0c6eb0c42271444749df9126225443d49dd8ab61c624edc8af0f3e276644786e6900b1e7c40249d78ed21caa4eac5150df9274e2058503091e18824e8c847139f225445a4825911a20924e6c6930e75272e26185b70816140a4d3c9a70fe527263838769069a1cb24e3c27d063e0a6a4e2c8b110c5270e23a802093831b643b5851f0e0126fe1a48020935711ac4d549bd87ae115c22283f91052227440e49bb894626ca4dcc6a1094600c24dbc1a90ca218fa4dac6db0dad21b645088b110d926ce12a8030936311b410e8020935f07dc18749ad8d0224f24d5c46d0e5526a60f9830a934f229444849a58112021c4d049a38ffe21a643f8868934306840d1896d92da000a4cfc05509c52676184812f0a99266e06a854c93330e141844997810a0af24cac19d0575262e4c5884293270c24364875a932317344c7c5cb006126363ca87f30539262e3cf88389313161401049878526261614a800a93071b643b2875c8f4f1ec43c4c0190f121e9a4c0c6810c4525fe3c1800292fb000c00c8783113a1e924bdc8b10ff125e6421879f111e1b8a4bbc28d066e0c224bac3790e7525ce194871692e3103c4b7c44d07e525b60148787113e1ec24b5c7b1005125a638a89678f2e229a4b2c8811162223a4b1c01303bd25860c382b292bf01c427a495d8c8e1b8a4adc647124d25664a386471289) (ReplayFast.packedGroup 6 0xf5422e83f9103a1ebc3c2819902fe07ac0b34c6d8aae17846308839103614ac29480c50c120f7c308882698c30f7c24084e309c2016c22e8c6098d70a0c4194c698dce251a633c27d1065319616a87008fa31f440634c638f161f4a630c3f9103a20843c2860d0819317e41988b298bb26ac1f9847708ea1caa62dc7910fb5209e243840d0006209a62cc64f0dfd315e4a28c558c1220ca629c5a511e1314649185a51241313e49885a512751f463e8896a9477178c51d85670f4d31364ed8c2c9897312c2d785b9125d312e4a185a51271312614182ba988f125c2508438988b0d9418c839c988712b425587a6988301cc1a582b08a1702142854c3f8246054a61ec24f04a605ea61dc1ad0c8530e6250849d07e530de096808e986b128420b4adf8c122b7a617cc2d185d30ce3408660986304a406b4c2f94e223fa616c3790e7930ae01585d48ba70a3c36b45cf8ba600b42e74c29880210ca613c3fd08653096096809095e7184c31c4a1f8c9a251a4dbc28f0dae05bc15748b19276156c49848a5810a231a44fc4f5020613ba44ec29109a21b5a44ac071017122160028291110922365a888f4911718ec21186429113259c38b46259066189427f82be910f1934372488580d6220e15982b1044a063243fc51516ed21d61b2839c90c30a0c1b2819d0576215e518839c90a306740df8aff001d213e3888af290971c2c50f48118db626da00cc8110031000e40880028053215c014478f90ae1e3a416c85710591eae43a87aa8f2321d43c8478d90ea1e323c5c88d0f151f8644687e08f8722343e147a3911a1e8a3f5c89f0fd51f0644f87c08fc722743f147bb912a1eea419c8a5110520c64528850900f229440347ad91621eb240dc8b1109d010640d80409017206c40547cd90361f32248c86109211f76430884a82cf21fc0b346c191161b023dec8890d811eee44286c08f6f221c3604491906612423dac8310921059e3ee816680831ef402047ad8f760102014c7b700511eae3da802880331eb400c47a98f5200623c8c7ab0031000e3c880028f1f1e3c001478d8f1a000a3c5c78b00050146027805095e7135457949938e1e264a611c70b0e5d2f9616b8be497b30b5c5ec4a1f851a287a554c615155126de30a89b697c308645f04be78ee62f9a5d5c2c90f712e962348ba497532eac5d44acf85820af40ca86bf159e1902610c187031607e23c1c60b0c1a000c0c18783113a1f7a60fc13d073d307608285a11837007c1b04af9867a2be2401c803103622ec5b84be78e162f9a60ccaff118921ce43f8872982f0dfc39d4c15802602fa609c4050c7d285636d8a148feb22543fa48938dce224c44a88b515c530462dc892090df22944374c0f8622297a606c0f307952fd62d78bf498171b745734c098db627fa603c6d915cd301637388a3914622423d7c7af0051300e10e81f8980315bc5ffc3310e312ff6120823f05752fee549887a97f3130c2814bf78ab624825fac27b010a0afc58f850a8f0f1e1c0014bf38f4200425f8c55b16792fbe493869312592fb6119823105752fae01581f897d31afc57f4be7867a1cb25f2c65514d52f8e32a8a6497c305ac0c84bdf802602d25eec21903f12f6e0b98171060d2f66009852101792f5e2ad871497ab02144624bd394ae29e438b48a3914a228c38b4bd184320c1a5e7c1a10c1a188a5e6c4b50bf92f2e18883c890ef101443b4bc9823a03cc0a94147828e034c0984bc787ea21de254843290c721dc4314bc589862482599c6b30e2e283c43c467b80521ebc3d046798cf2007c33d405180a22cca410c89d10412f0e141837905dd2f0600e801b0cf92efe26685810e5e2aac5dec549045203dc4d58020872b104c31f4393872a00ac1c94bbb914e21742b7871901d2178a5dcc3810b7e1cf25dbc8df12862414132836b07392ed62ca8593004116462c7859100412ece2d685e5176312042814baf803a007c1ab4bad85660abc080807697571c34388890e975324e43878902974f0a0c56cc3650575220e44186c087df15342a783ef089d2a6656c8a9915fd1ebe44e87ae974b0f942274ba38d822a642814ba18ec61d641c38780973f225444986e6973b09f414d4095812a2bc25cdc7650db22daa5ccc27b132d2e5e38a8a4909c120f644a883c972b212c43088b90e711f2644a87c897271db43804b91827a09941d04b8f82de185a5c6c6090d262af25c5c8a70ffa0af25c4c06b05612e1e40d8802970b013c06b48498a061884434884897071b8c4f2c9e50e712e0654a873c96ff0a5c36b4b7d8dca224c44a88b51449273e34486c10e72273c4424b7b8b52295a5bccb290e712dde3278702908f2254423850296eb06a431d4b7386e22b12457c8b1115e2dc6341873a96df2a4c4534b6d880a140a5b5c7070eb121f643f887c907f1b8c54284e08fef20fc3fb829c96d30dac39d4b67963e0af226bc0050012135a4b4c2bd134a0aea3d9c7b300511d864b486e28ebf1d7c361876096cb1bec1e74b638986169457f4b619482178a42fc86110bd2ad62aa8ab496bf0ff427a4b5d90da198a5adc1f906152d6620883f295e7001c06a8af296af021404b4b558cda1aca5a9c5150e012d4618f8718969f155459e47958f2a228c5584b4d94221c5242cca6710b12d2e4e288a096931ac445788779162)) (q (ReplayFast.packedGroup 6 0x316e2f185e1021a04fc2568c5a99eb0dac679c313183d2e7e5cf8cac99e322d43fe827d06f2265a677c60f106533b6061852a99d714ac22c8530951706545454ce98d26253a673c1290aa1339609f87ab0fb5338e5d2855099c3179422f85e299bb03d4022807499b703d402280d719b30f94234802d089d335e2328788837309f40dc415d82ba23d2104c3210e2e08241764ae986f22ba2642c283190919ce339871699a70c6460f415d82ba252a5fbc56917ed05760ae893a9947312c39e4a3b81fe02fa42ac113007a0322178c2f10cb620ca2bac5750f2221524fdc9fb053905760ae837914762efe18f8a5e976700d4263850695bb131c01e850694eb04fc5d94a3d8f9e2ada51dca751141288e260805b09c51a762de8a22897f123428143f78b7a274434e423f8f5e08fc4b5415d82ba23d21a8c7090b021cac39784cd06a22ef21bec6db0c850dee2aa8cd285c300d415e423f956e0fdc3c3423b8b5e33220aec15d127506ee578846109c905760ae894882cf1e2c08987d3019105765df816702ba252a0dcc313147905760dc827d0a4a05741cd88e1097e251c3738891111e22643f9886f13c6217c65f8c99173a0a7c02d805d03760df41bd82e1047616cc39b87af19462ada11dcadd027e28ea0ddc27d0dce22443f9829f00ba016c64c8cbf1132217c44789e3112e1e64403873b0e7a16d42d981bb0f5e25ac3eb8ab7194e04fc25685e6837708d411d823f03760bcc06487d30f46003a34cc235047e06f225fc52502fe06044a386e711221fcc65f8cdb097e0df41bd86990f631b9c44889ed19b112fe373888f13c61cf42d985b50e7622443f98cbf100e27b40bf827d097e060465387b0897f335c66e84bf09c2337e1ed883299bb1e343c587d50f66032411d82f299b71b9c44887f3197e223c4f189ed0e721cec2da85b306f633663d787b312d62adc65383f719ae1e2a0aec1b90b5e057266bc4c100b62c8a1fbc4bf07ee13820aec52502ba1cf466ac36b122d334e188872e95bb1f5c3ec87af194e12142f0415d916a1e5c0ae86e71235057645a87f5197e09f445d879d1166201c1b58313198a0bbc1768b9d053a057402d80c915ba1f4a550c7091541334602d84e4999f006440f83f883731a0c0dc4aa38d1224620dcc5af0371096e3848587154506e64708739116a1fd464c81b906fa1ce445a827d1166201c3fe8709199e096c3974ccf84fa1ce42aa8c6e99972c9c4a2425b86220bbc08982bc83730de42928739116a22cc40387f5197e09f40dc8311053a0bbc02d80c904b61f5256ecccb0f15096e13e87910ace31ba0dcc8e10e7222d445d879d15ba1fd465f827d0e121cb448b81b9053e017412d8645119629ae16a8a6a999b148459341b9916a1fd465f87fd04b606e4624425b916e21f433586b30d62096c6214ccb897e183c3dd4a3d80ba307c51e829c989b0dac626873c999312ec2834cc781120af2662c313026e0e7a661c0851179313645a87f5197e22cc403827d06d60c4c17782ed173a0a7401b8c4c998312ec3dd4cbf84fa0c7465dc05f053931360ae80c90fa61f840c14bbf82ce32ec5df8c4d12ad32d609183cc989b16bc6264ca3996a183c6514cb58cc6116c3344c4d989a254a5dfc94b124a1c242c0872b173e295c2d18bbe973f22d45cf894686a30d444fa89ab08ee154465a84f69977059c2928cbb12ae16bc4738c2d125609f445a87fd01be24741bc8c8b057a253c36d8c77197b021446840df91761e744598807116a1fd413e836b0626037a65dccbb12492ef6384872f0e562ef42a64cbb85be32da65cc49d174932de38485810e5e1cac11484cd177e32cc08080211356154465ac045186132ce2668581196314542794caf833a2cba651c6110f0e328c4b54cad8d0625d2655c689127932a612c86b6994f15ac2b38788993309f464c4ca58d1225d2651c37b0d371a6c39d4add8ffa1fd413e8adc994312f42ab81e68997132c3c54c9f9916251264ec60f193713244194c998636325e0c0829a992b208440e4ad184ca2b42414c829156d31be25d88b5117220f45368c6f0f7529ee53d888e9927202442981e705d932460828598991f322c4a74c8d8f3a22ea645cc2d06f206745958c48991309941ce4c8785aa1c1206fc29d05de307c1cf80df006e042c06480630f861f4a642c3790579273e30489ce85c722cc39c416798960b7c0b388e111ea252c498827d09860b8c4a38c2d116a22ec3fa87fd14da1eec3ce8c85122e2b761b5831315ba2e72642c609128a1b6c63b8c7595fe232a171c4c304fa24ec47086e71122223c3f988311066299c4f185030a0e1cf439c848d07be045c1bd87b305c605fc3c5865d18e9320e1be837b0f4d320663d8c2c964f1b6c5934c7f95fe234a63ec379148a31ee45a82830f7531e6062897c98ef146463242e3822e0dec39c848d0f5e31dc171852a98ef15742ac8ab706362e72171c2e3173931d601e853082cf059c4834c7384f620ca0b3cc4f02cd31c62d2893098df217c2818c610bc1276644089d890c30c4c0f5c26510c1059e49288e1127623d4498855704fa12ec0b389ed106220cc27184e10a520f8402d845703d531b6304894483d71844001c3f90006207a0b3c4bb04fa155c422885b0a06141c2f085e30902043463688810f6e20e427184e100b6) (ReplayFast.packedGroup 6 0x1cc255fc365157d35ee373889104f635ea6e8c6510e053736194805d0ad237326e7c24f061d1fde02e87f71565373614e87f5114e2ac2584c4bd156616e45844dcb8a361c126e4c1af0c850e061c082bd02321cf2339c32f0ce5371e3738dc5961e14226e1c5811b83133427b4dbf8b521cf4295836301820c22406c791101936f641987fb132d36ee2b887149b73021402e898c9b6f0acc1d282b49b6b0f5c2224db3970e0afa6d8c6d90eb536be412840c9b5b0ebc2ff49ef898627ba6d5c2d5138136a636386cd0eb1369e04485069b4b25ec15f43338f2220341994da38ad22cf26d0c517016d27be02e89ee9adf00ac6b74a078c92281a50ec881111d221e0ce8a1d110d367e1c3833d060d367619b83069b3718246ccc881111e2572503c6810c12281a6cbc24904e136561b18cc58b461d8a1b4c3691989364e25e84e29b231da45534d8f874203a41ce4d8d88ba117c5824d8b81da0e7c07580e715e103b607880ed15e136262d285e09b0f09b412b4d85829e14742ff4d838d9e1b241c3876f1b03170c3ae4d7f863e30125fec5a50a0d0dfe1bf8bfd0e7535f61b882ba9af712ec4194b67810a2d9a6bcc7771471328616b87008133328404c4d778c021bd42fe488991120a726bac51b0df92c0e25d805d16062bfa08fc0bf0176047c0aa4cff886e33fc21d4d738c9e18ea6b8c255072235be01686a69adb0e1c3b6875c9ad7220445048498c1221226b4c49d0aa1359e0918154902706743058813057d35961678d6380e20ac26b0c409081625b26afc35306aa00824e1c72d0e560d4c1aa89c29abb0d141a38bb50042356e23b872a9ab332dc2c0872f0e560d141a384770041355e25e855712fd355602a84f29aa70f8c20b4d5189861eea6a7c5ad0a15263615e898d0ff5353648f8365121d352e36186c906120c3c10d83609a930c2410d830e9a8f0c640f54bfb97f61ac26a2c23702c207c26a1cb47061a09346014d4184ca193435b4b8b86e209ec5c5897282730cb409c83a29a7f0af469a836f0f5d347e38b8715065a0cac22f8d1e9917162c395872f0452322c01084730bf618141dc8d3d82460542645c0fd0202322a69dc8630d6527be18f8561053a27bc2714d39858e1ee269bc69f0ec534d615e823d057d34ce02b8281053934c662089be930318244c04d2f897a14aa4fdc05d13f5269e4d3829c9a5b057c0c14a019402228241ac0e50ae912163c48485106a12ba695c05b0f1534a63368b329a4f1ddc63b4ca18f9a2132457cca1115d3496450881b0a5129ee25d8a7a9017202c45648af915e238268ec9f30f79346e12e839c993f053c2ff4c8b8ee2162c27c84f30c0a1b1c21386fc915f346c06f8c8b193e3474457891c9a3b146c3b882df0b4634742dc88af122534762bd87090bfe1cac39780fd199708a41ab4cad899a15dc2794c9f8a360de465688b50ffa31240ce87771995322e68d80df193e322c68e891c9917146c3b88b271a3a322c48c4c9f9a36327c06f4d238db61bf264fc7770a362c9c64f4d218a221c0268dc8e1128e346c4434d1f895e006441b4d1d86d63414646873c9a37223c4f18cac9a33188435d85029a2f15b433a871484c319dc13086b89a2b0c843394d1394da20f404a8cc881bf037c47a4d118ce21aca43ac26510e9343e3d187a881bf037c4a54d0d897624b2685c4ad08c61ac25cfc60f0f15204e043878a82bb13342c084f281bf037c0ae8b9f102632844a04bb78fea0a72409c2df0ee624541b5831310262eda5b6c4bb16d932861bc8ca116e1342650787fa9a07283c52f496792ce0a7267ec4cd189533c6262850281bf16bc06f8c2d194322cc626ca0f177d037e5cf815d01be239c67888db0b5e1dcc46c831306d609f439e88b3100e20c41768c4d19422372626c8d90a4a09f4189836b0e7a22cc40382ed11761e7445a87f5173a33141028c4c99e316bc26c80df02ba2e7c473877311b20dac39e88b5116622ec3fa879d19ea33c446e827d06260dac40382ef018a030c1768b2f053a058467e4cf191761e7467a88bd0a3209f4189836b1166201c17780c1099a1c242c08a758aa2153465c84ee81bf2e7c0ae80df14ea2522651c2d516ef1b6c5bb4c8f8976140a53ac77314e922be1b5831304ca0e74409c8af102529d66478ae511761e7468389110b5e29d25bbc52116ed29d645a87f5197e326413e8c8b14e90f7e1ef840c991f32b445d879d19ea245a5bdc36b0371037e13e84d901be328c49b85a916f624741b583130e7a22d445988bb0fea201c3ce8b9d053a0bbc67a817f0186031467e4b7b973e037c651893716f6234416a85a910fe323a5bdccf116f5328e5cf815d194622ec3ce8d031a0f0dac682c3131911340e3b988b50ffa09f448985a906f20aec645819512321b6c2d488b514da193c26187bb0c0e2db431f4cfd80c61efc64e8784994733f41b58ca299fb05745cf877319f934061b5873c99ff125425b4cfd96f6244a06fcb9f09b209f4292837919fa291445a80df0ffa247467f88d105aa0aec0ce894f10ff1b6c43f4cff84fa265a67ec3790a4a2e7c26c815d0ee61a0c39d80df122d33ee65c855099f330c42a84ce799ce152267bc4bb139d29d645a8a6d116612ec2818c6f1066329c1ef8a7499db15746764a758fb2208c20688b910be22d4536802514e9))) (q (q (ReplayFast.packedGroup 6 0x10d4218852100293cee53086e69e73134c01089890896152279bc0f91de53cd6387838d060e093c3b14f338d921b4c31f8af31e63094c0d74f2f8b1216340104f2d86ca25a26e8c6db1ba12e4e36c8b929e5700240fc4f298db6194431d4f278526002a792c6a10ec53bce0928ef29e4703ec0a84a6f819a0c323f1c4bb14dd1f7e3f187de9e430a0c25e88329e3f0cac131839c9e3b053c3014a619122283c53045238026148a78dc1e504553c661c58f17871200c250ec283143907560ea80149e2b0b5c60a4f138116002a788c71514f229c2787c1e50cc53c365b48a791ce53c2e0d481de9e1320cc45987409e0f1a0c47e4d8782d2361c0c94f059ce63c0e53c8d009e030f8c5524eff850623aa77ec4bb1df735ac38a4e2991da23ac18c8e289df3154c2a480f901ad3bde1f484169deb006c2d04ef38092035a778c8ed117e23ac777c36519a53bb634088f69dd72fdc4918561125d108620e842108f53ba6235844e9dcf07dc1834ee59dc2154c2a480f91dc711c42d04ee18926119c25b4edf86b6154c2a480f908ea168276ec13317b13b6e09e883b12fd3b6625d8ba30d82102c2048b8712d13b5e12a86a69dab09ec042805d027a265c3e380969da7105c768c437087211bc2014ecf8026078a4b1c17d12c5318600981e09607094c0184a8f85062a3a35dc6bb18c122be0da88ae8d4b1cd476746a384f62c0a320c0f5004118f6320863c8b371a8c01786a48b2f165c00e859a92fb1af44be48af8e6a22ba443c64b110d3b3e14c88ae93df09f44f7482787ba209a577c60915dd367e3878d9e9877185461d4e4f8e16393a6fdc6d91bf53b3621b849508753b2e250864f0c712a6e54d80309d9324ac11d89569d8f0cf46114ec58c9a18244434ec385063152357c085027a16bc357823a9d830ca459b4ebf93da2c1275ec00500e9275e38389d69d770154578461b8c362b8a75cc4d70dad3ade2b48b4c9d6b0c7c4444eb3863221d2758c0711d5f0b2c1594ead863e1c5a755c2c5055d3aa636e870f0dad3a9e36e86d69d4b0dc47184ea3842208340de4db382e606ba435cdb310d53a8636c876d18ed3a7e16b8a4a9d3b148453f4e9b82d6063274cc3430e61203640683349d2f145c2794e9580e20ad2451c8a30dc92b861b28ae09d270b2c28b8071182933161b18cc50bc53a461c3875a93ff0b344ff4e8f8e0e1da45264e8d84f60afa745cc77147201d2744c00700e93a1e3278df29d0b05a40c64e4d8e223932741c5a914e121362b487e88d5f0dc44268a6d0f3a217445a86ae9d0309ec14e41178e7a045c283483f897620fa73fc32d1cfb15cc38c4e7b8a3a17f2678c25d19e119de33b82630d6539e626986d6982f146c38146918d22305a73bc32b0cee301225fc48f097d1a7653389e30d3939d626a80d50e221532739c3190e2d39c603b82b48907120c24786b09cdf0dc44cb4a5184ca0e8a4fdc9fb00ba2942736c3ed082d39ae3b3872e9cd30354186407d816201f2733c3290539399650785611679398e2b48b978cda2e5a730c3e70805397e06a85509cbb09ec62fc4c318be37e272dcbdb035d396626686d68c831b143204e57817a02fc021809093f327e42704e5593c62892729c07109e5394621c8d5308751cfe1b8873e9c9f0d0c726c28d060d392e5c6890e9c930a34157869b867e0d04010448d8b5e1ce4281848d081908ce119869a9c8f19444f54e458e2a1c6433a8323156d086e36186c906120c3c082821b004134664e28a671a31390e16682cf0029041e19d80cd020d390600a843493bf277c35944cb88f2041401044c98992132a71fc28d1ac51f4607980d8822b15242a58711023a03cc06b40e58a6214a408a80e50fa138f6208863e9c770e2c3ae4e398ed21c1c35083890eb508d63b68a1482231cec5148111046a25aa71bc91d15b2243271ac411001525f64be82850f152a3e1bc8975057619fc5474e3380d601cc06c4d69899a35a45554a5380be38bc5298af09c6309ec15d44ad895a159c7044e2f827615ac2f14e2d820201d2715c2bb057a067404288cc9c53235447b88ed03d623aa678c2630f4d0f561ea8cf09c4f041407c830a9c4b16e439c4e238a2e01d2710c22104e528ae09e8a2a9c3f03dc06b4e1d8c121eea70dc4790cf938463838e109c330d341d780ff01f61cbc70bc6cf05613856372868313cb16e44f24e1381f60f32708c70b0731383e07f81529c1b03e406c4e0b85620ad4166818c9c1316bc2f048198ece2062703c3290e39381625a847a8d33142424585068337066c34c86229c07146c5934a85950a1392700c5b914ad37fe26185a50a0537f626185b90a0d0c96192825d188537ee288876b0e0137e62dc873c97fb130c5fe4df789461d7a6fac569160937ce3b986fe8223043c088873c9be3127c2274def941e205211ec23d1bdd058e0b1815b053537be118839c9bdb2c7c284497d850e13044194035806a25f2567c7fd14da2b3a6f5c343056937a62b087189bcf1c1c36b4de5897a15842714c97864a325a6f1c38d060d3786192829b0417082c1ce404180b601026efc327027628aa6eec6070c75376e30387ba8f2b1e5440a4dd984aa0e5a6ebc5550bfd06de194837104f622d445d87f50ffa1e7414d82bb036e3756194839c99770c9c65d4a2b8dce28ac1cf4dd38e16) (ReplayFast.packedGroup 6 0x2a1654286e29fbb02ec05e80fb00f53f6e30489269fb312ec4804fd7830600bc0168009000a100c1ad801d01ae3f4c1cc4fd58e2a3dbe7b789249fa71c342e5854e9fa30b1c6b14fcf805e00b41cb4fcd9f961cea1d6c3ad1f971a4c4a243ad8e760bde45a879704bf1b8c4a341838e220a4c12f82f7099a3f140c18645075a168c5bcc65512962514470819d16f13f261668f829b0b0b3415743ad8e220a4c12f82f7099a3f146b482f90e6203341818183005e00b40028549087a112401084290856195427983ad02de062436b80750dda0e5c4a48d851f6631b4336894b14ae22cc43786830cc13f1e4ab85af12810eb6017802d045609d41d683b31756395c03a4fc58c2a26d27dfc951123224f447188cd15ca32345c842f784be060c149871100120fd4322840306b6007c237841b0c9e19547d485a30b823f143688fbf12923a64398819305ee05ec0ca894b16f225127dfc5a31f7d3f162e087110aa20be42d1873112923efe1b1861d1f7e1cf445a8867128a2e344704fc3836205ea7e0c73b148a26b27dfc9431bea24b27ddc9291cc624fa7d4c59b094d097e0c1871104be35a47dd8545092610a47df85fb0bfa0edc7d44fbf830619144a38fb98dca3ecc7dc4fbd8b5e24fa317c62f0dad3eee388825f099a060c79185489f73223c7dbc9e31f6b295c4a54f238b460d8c5c0c6450e97252c5c0894684bf060c38883f506b6097c25c8f230b4617043a58fad8e621cac19e877e8e97252449283630c3a1d2a791c3f503060024201842908de3c8c7d685fb0bfa0edc3bd4fad92920d8c7d68fb392963ec62d7893a84bf1c442a485510b820be4398894904be24927d7c2af056a0b2c03b4fad924a187425d874b9ede138230ec83913c61cf44a5425f927615a425d8b968307172c79181830db20e1c149871104be35a4266830305f203342a486d7089205bc32a861c84bf00242e58f2303061c441fa840306b611bc2a4874b0852193c25c825f1f5725244928b971edf15a449d4f238e223c8c2248f6e9e471c442a782f90e6118c613d8a06839b18c40bd41838b961c440c182f90a9e35a41ad41838b960e1c388802d06c619140c18a430cae10ac2138fab085217ec0e68f229f57172c14987111ad213342008303019a1524010849f030a1d6411586c5039205ea791c009000a100c00e815500f6024405b88f51f5625243368f229f571fec44886e31732233a791ca0f12e61c544888569122907360c382930e220d6c76f854f0da20c0c15781cd02f5290e36e8a428307172c38880090e9e060c3a5c549099a100c237841b094d060e3a583870f02172c1498711005a0d8c224849306b635a4266850f195a0c0c36b85fd1e461904038816f026608ac12c88f51292181c48b818307413ea6224829300121c447d4854d06060be406687310ef61bb432a86d702de18727d4c4cd0805097e12f85fb0e9e166a2bac20d0ae93e9e38a86b108be15d2537c69b14dd3e96092804901210d7e00e801f06bd266e26a899a9bd70a346f54fa3899a35a46714fa187f610d423383f29e17061c7854f9f88ea136a63cc18b056d030e0618c789f3b09440d74f9b86b610d27ccc31f1d5a3e5e40582ee9f2b1f3c0634f9387fa13ba44fc4f5113e01d27c8c6531eb13e3e13681d89eb31a7c7ac4f8d86520e7a4d9cc3f0799097e252812f1365082e105825f03813e2e24c84328fc31f843d44f8984ca2cca7c3c0fd02a1389e1a5815297e71ebc5f94dc5820601da66bca0f17ad08de10f8270840b144c79784f28223056c11b820502212d1625d8ba2909324c44928945129612f434488488e3f11e438f8773168a0f341e480ff05aa008410e830b060e2f2408e82950af603625a2c4790e3e088c01080f91c4e0c241218b4499630b4c1e483cb04de03fc01049bf8976371437147df80da0ac230ec02f004209d433c822a89b70d2c4df418384f60ca440b87f5053a015440a8a0f0f2e1e7455885550d8212e426d8c6919622492088c1a50fbe060a01ac3710c3a182c01a40eb8652205c45388b51baa0e7c4b98ab1041e04440758cd69baf0ca440b88a7073e2ac40998dd69cd7162c3838e6a9a7b181469e85fa82c71cb439585931abd00d6194827b0e7622d445988bb0fea1ff4507879d05760af455889731bc20a740b180ef08ca00d27c2c70b0dad386e1a686c90d860abc3968a4d044e386a743c6db1d0d2de63498b7915bd3e0e0c382ae9f0300542194f7f8b1620627bec28311013dee36a818906a60ad27bcc6a10eb536663048d989eef0c3409380d89eeb156c6df4f738daa01cc15a4f7186760ce40104f6f8e623db61a3834500413dae21f87a685b70abc16d82b49ed31b3436386d10d3e1d8c25086429a6f1b3436385c71a6d084647b892711c63a4c466420b8422082a7b3c0d90042049c1a28f6583ea0c1a7b1c0691d2d3d86470864b12893d7e49f855712693d7610a83329c1b0c3418381271c193d6e25d89d89eb3104c31e4f578b0615fc0104f558daa133c26882b3030e002a7a9c07101fa03fc6b186d509e5366613e8d989a6301c46984f518c2a3d3e309800a9e9b357c3968f4b844e0ad27a4c5cd00613d1e368847708f213da530ca610dc93d164ed8df89a63358c1598d311e870894082835c9e8308a411382b69e7f37bc7394f3d8c9e)) (q (ReplayFast.packedGroup 6 0x240449686a511dd3c763b78f1ca0b70a0c5034db7852236da82cc31320a1415e18f831911d9414e48387e9122d406e26d82b09b93406c0c18dc91eae13b42bb847520a60ff432a8fe707260b2426d8885056e41560c4800aa0a7060c6e4904b8b02412280dc1831b9216047ab84e909da160c2bb84cd0aaa1914386901b025e1d443aa85cb208e00c4380824d048e0e240aa83fd08561954327904b0c2e05bc1158311209e4146486891d129e07ac473504fa08620544838917209b3acc470504b8dae413444e804b209541360058091051e412e05b82d8a083181c3218c6ca0373724266870d207e060c2c085832036410482486d90c9e0e443b68759093e154c02880d6a09315543229047928e411654b90439fea40ea820c031207f00b40938ba50aa5406e0c18dc90e1a3d5c2c085830aee1334017802b04aa09341238389174a154c06080d720361d64028864f0f01406e1b186dd0db2195c80d818b04560c444a3900d9fea30144a44dc9830611d41ad8aa51cc2001c26990391b921c242a9900d025e0e642bd812f2061403638484d30012001c3a887550e5a3f366af8b7e9e47249441f89469b93060c23a8e61154a106c1ad900d1b9215547e68f229b930fd40c1847506b6106c5528e61201a15548208dc91f9b193c81e4dc989a6001c81c8553201a1554322903f0d8600241b18ff50e2a3f34450865313c6252c39d867f1b9141060c18aa509a611d420d835b000e40e42a986c31cc240342aa825504a2190c81ed03d129140fe495883f12a540f61b18ff51f9b1c5445089e31f9a252a806c0072072134c1b1870d0aa6168c09787570eaa172c51f864318da403281dca0f0e2a252281cc0f9024e035a81bc69b05694076266901d0a9940663bb9018a06b1c444cd8ff70a9140ce018849d1cbf1c4426a8e5ea027253c5c688e69f333e6413d86a51fb2242450388d69f3323ac47788d5202623da5dfc90f177e255a725c9091c96235a457c90b12aa22bc4724dad876236b252eca5d0dc6242c47c827d1f3129764489033100e3bb452e8ba90d122422819c891111e283c4f1873b121e2efe5df88fca05724f481088de9f573f6457f88c0964309f45904b81805e0e420c1cfab17021c440c18fa3204f03548144fff8b8200c27fbc3e500153f8e214815c97033eac7fb84cd06c63f8c8158399204e40cc5c085110eee13cc7f28fa30d861c042138ffe9703168c5c050339fee0e64818c02f0ba940be4a3894b152a3f02816c4cd0a963f94279502b9fc60e4a814c3fd00153fde0168ff6a04f3eac266802f00562e9480e854a9aff19b46bf88f4a03b3f947f0501b91ea09ec48389491f3319b47cc501785960ac27f1cfab0e1a3e8c0938fe5099a3f827d5d01d1fc6060c1b190171f56406a812c6510db637227d5c6451f55406e80b83630c8a406c388835b13361524811c4d30015405e388835b1fd6405a810c19d130140767f1871106b6060c1b1838d1fda40742a4501f8ffa2b1280ec6451f56406e2d1874aa01f1bb436b4fe383063f8c807835b1fd60e641ad9017806240562e58fed0a91403e7f1900f0e1a049c1cc500f8e1a3f8c1ad854b025e0e627f1cfe3201e405480b8aa0a0330ea4302501787561cc280acfe306b6060c7f68549201e0e4c3a8872aa01f0d6c7f181831fda15442a483630c8a403c7918fab8c9e3eaa7ffc3b11ffd3f960228fe4a01f168c7f683630b861d54805864f201d404e14190118976281a807cc6d00a240341f3800aa01b1b5c13c89451db22492805c3f520131914803cfbb200b1b8c4488a0f129219b47ea4fbb9252254c25d8fba9fdb134c26a800a9fc7094412a841b06c61b2c361870d0c863fb47f14fff875e18127f6c6451f553f8e365841b04a2095436186430e1a3fb21d6c1150bf90d7600e801f06b9060e7f18183075a3fdc018838d0e223e8c17c8731099a2e942a485a3019a0e0c123824d06c63ffc4a4866d1296400e39e88b3141e1c5c800c917065223d27ffc401004206241154ff98dee1bb44db4fe383063fdc7f180309fef04bc0938ff09fc73f8c3228ff71ff219547fec94b06c627327fdc265122d3fe67fb8fe31fd93fde12a802b075a13340028429083630ec36184f31fca3e8a7fac66d12913fce38b8907063e23d27f1c70d00560eb426680051fc63e8a7f8cba50a953fbe0fb817a9faf0e345bcc38f00610eb65bc818306c619141ad841b075a04bc018838d1fae3eac0978031071a3c8a7ebc5a30c8a193c3a543ad8e220d8c322854b0a92034c363803104aa0e3461d83ad1f57195467cc94b139b23844a289cd16522e325bcc009000a2de436586d108060d6c00e8cf90a9122be45788f896f3060c20d842900120fd4201835b1fd600747eb801f000a00c406b82550a963eac5bc85510d8e30ec2ea8fed0caa064c6bc83929fdb0d8c1d64b798b4600c412a83630c8a1b0c61d8b79006230ec1d6c645075a252a7d5c00501ae152c38687510b86154425c872b1f553f5e7eb8feb825e049c2a5c54b0d9a153a7ebc031147e3f5c12686cf02f53f5e0028031147e035c12685510daa05ea0c1c1831fae3fa6016802f07313f9e06f89069fcb03d406b4fd79fae13340c1802d000a1c346b48fe381ae03d47f0c42909e5297613e8a5c9fbf1b7432181730dad34a613286811a51) (q (ReplayFast.packedGroup 6 0x1954827876d14721d743ad835f0b9a365c1e483cd05aa054a827d0cf209e2522867cd81115d43362b48948a0b3416448e50cb856a0abc1678076a1931b542a88ce71709360636c870d0ed6360275fd0c71d7e1fea781cf030fd1431e0ce8ba6a18b1c6482b88eb156223fa861d057213623aa6d2cda5107132966468b689547340455187389653404c5948ca49d57144c7294e4b89b63aaa2bac9e312ea392a22fc66d14be2cf434186b30d6203c422f8574a1831b1c3618ce6a17f24344828569120142f6484836b123142ee09681250a9542e62e290b90a95424e8498738a173047430050b784d608aa85ac5af120942ce386854d0aa2172c5d250b195fe2332857c8cd140e22f2856c70d0ec63a142a7420f8d6e083c35850ab924623cc50d88c894a3246452888e2a13b23bc6fa88f2a1370ca447f4c0d81ee30327dec429084e17f27d5c2831745384e04288c88c4f260449e43ad8daa30f47f642f18202384a0fec3ad0e1241d40fe84d5099a109c1ad8403003a10a47d58fa70d8e12e4178872b0e6212e4322877f069a189c3298c6d1dfe252c84e89651f790bc6015802d0e121cc4188835b030619142e689d70a9e1d8c060867f0d4e194c4a386e31122225c483887d05060bc43598ffb9ff62382178c80705e13eae1d6870903fa13341ad907509aa100c00e80d70a9e168c322909b075a1c240fe84cd06b641d426a8403003a035c2a785a30c8a42741d6870903fa13341ad907509aa100c00e80d70a9e168c21584290e621cac20d86c70972172c4eb874d02aa2ebc85389471f5601dc1548e569f5719143718891111e299c283807f016e3eac854cc6d18d5429e0188c3b001507f61d690750e1207f40168ba519cd42960d180871ac1269e4d386e4a147010c00550a186ca24420fec3ad20ea191483f85a303fa426e2e1909c9fc70b7444141fd875a41d483f85a30e1219140fe84292116100c1ad801d0aa2427406b87091fc5426635188ce9fc71cac3a4805083fb07f41d690750e12194c313c72b0e621dfc1a68fe683fb0eb483a907f0e12060c2e58ba50aa2423c7f1841b0dba100c018801d003e194c71c86a1170a09dc61d81fd04ae189c36b4fa78b8a3e9a84bc975120d424e3449047985a2422816c92b11f6286c4684ffd830a05ea7f9cda101760b440aa43ad87ea19141d686cd099a13545528403084e0d6c00e8429200e3e9c2d185c305ed3e9e2a785fd023a035a52ecff50dc622445078ff312911d2e3b18e850a910eb6322874b212e0eb426c8ffd1fea19142928a5d0bb240b42d1894912961a0c39c88b3116e283c821887d0e2e241c07883211f4d40b63298c6d084e10a47fa8645205a10f44a58683128e40be54988710cc13ffe0c582ae94bb3ff43298ffe878709b41e443ad9ffa100c1ad801d0ca60eb42a4855118621b7c02843ad9ffa194c3228fff075a168c17bc94b0d060bda1d6c6cf0ca610a41ad84270c8a149484085fd0a960eb43bd83c30782030402282b11292252c8418a5c9fff1914817908312953ff632290971ffa10a484a4ffd8e1a19145528a8f86b615242e19047115f3dbc4a4474b8852424c4578a8f1de23ff4322874a9de33bc47d1908909e53a1624f8ba4951f106c32b8a8f12951d2e4a58fb10e952a3e3228a8f128d22be3228aa506b622bc84f8548915f22bc742867f0d9e0d6c552864521323ffc2d1894b05ef0bdc39c4fff884e10a4840854b0bfa0eb43bd83c3000a01144414e859d0a22be20d86570c8a22bc547894a9d0b100c00f86cb0d86195c20d86431d0a1b3c1ad8aa5084e10a4322909921363ffc022854b213f168c84ec74b12953ffe361800b18760eb42e28ffea1370acc15a835d07760ee430250998836195c1fa864512962a3c7dd50938852060c3229093212a425e2aa90469aff241c6bf8948a12b1c347788fa309e617347f250938cae1b7420d870d07ea2a94201835b003a007c2a48551211e339c2e18991170a3eec3508c3b0dae1d6c0fe818d0c4e1e0412b8907077e252415a8d7ea1230dc447f508f8a9242242a8508d9fca0ad277fc27b1dfd422e3848fa302ba42260948fe4a0ff1c2483f508789762a123a5d0830e9542161bc890ca1070de448350818852109c2fd4ca5921a32944a74a8f8dc6223c4f1897b0d861b2c5478906a0ff1524778835aa05b152c2fe811d2059335666a8906a0eb16045524ffd8aee2a92778c54919b240726e4c365122d295677888f285ff0b2415841839b921c440c184d3207e0f9c1f282ff0caa193c3228a551ff940f62e084a694ab134c38890750db2154c18086d685eb29540054183830611d417f8dc90aaa100c26685811eae19543278ff5207a0bd44a4843d0e2a41f663688a910e62e3e619894485eb1c441c683870db209d417a9073171e1b5a839c28d20e50bd638882f50dae185c0fa8fd70456172c17c8552a0f70934123822a85ff0bfc1fe818320f315541fa86451e4541de43c86b2a0eb0e344c7503f825e40fa839c293031d41c647d8b9911a10bfe0c1904b05fd40de146903685ff2a940c142f585fe0bd41154e299c5223ea837c8fd20db2abc469506b81be243a834c943125a23f448f8edb11a5419e2be8020a0cb3eec371889113da283c59e8b051255418e08181050569418612a8758a0bf0ebc1d88602a0bb) (ReplayFast.packedGroup 6 0x7340fe871103061cc44fd903508d20a4c7b249fb8e2232e472f8ce713f6172c00582931dce00c24fdc711197215440668ce70b463efc149830703ea07dc01080310b823fd420089491f6e3f52451c1a704ad18b66cf81fd213a073438881830c8a228c65c855119ce033484c873103fa1c440e681830c5218b484e8d9f114632e42a880cd0c8a339c84c83450042100419e82fd062210ac214859b0cae0fd47d6800500f6168c32285c10062069c7d2825703ae3f740a889faa133168c149871107ea25247db8a5f06220c1c0fa81f7004200c420085c1200d3ede7db88a091470a4c388864508d207d41838311068a228a6cfc1fd039a42cc06680d3213a0a4c002862d0e2218a40c183f50c8a10a421590a70b46172c2e1803103ee0c1c18890c1068a367c0108155080201ec4fdcfa511ea02dc4fd9099125127ee372889113da24944fd88caa1830a4c38890b301a6429c2e5803103ee0c1c18888a3928e3fd44518948a14f0a4c388854908d210f40fa8307062241f61a28ff5129241f452f509d83fa073481a8fbf9972397c00544698e2215242a68469019a0082317c62f00413ea6069830e8c5f0d14398462d839a07f438881830c5a3e8c06a862f00153da625084a50c8518be30a82930e223e8c0668401004207d418382250c5e2d72316c1cd03fa1c4431483f50c8a100c1ad841b003e194c72f8ce70a92064c316800b1ed22b5e1498ad69ed31c442e08fad200d2b5e30a8fef035a00c2316c6dd0b9618b43698ad68c5b002c30a8fef0c5a429a5aec1f502f52b5e7938ea8839b073432a864f03fa191456b8b5d17ce34de4e6894a97a734dc4a84b5d87ea13340e68ad71ed2252426a864f00163fd43148403003e19540c9841b06b6109c36a81fd0e22060c5ae80d30612152c18885a317a6252a5aecc6d099a12e45ae83110e2e229c41e87bb04f642727b4cad709aa13340e6864f0016166c201801f0c5219540c9801d08360d6c21386d503fa1c440c19087207a2d74018836103ee1ddc187854321012b5e0e684cd0caa100c00f864f03fa1c44314818315ae36040c984cd09aa1b5436386d10c8a002c58e876d201134de7a48fbe96bb1b54368871106122f6c2a18fa91fdd2cce3368b5d14bd2c76388875d180e172c61e86a6839b0734314864518da12e44a386e5163a23d23d2c27b1b3507362668403003e106c1ad842703fa1c44314865303261e943988d371f5a421c26a86d1001643642e081cc8f4b1334201801f0c52194c0c9842908aa106c1ad842703fa060c1fa8d3709aa1b54368800b166643644a38645099a401c4a4847d099a1b5438886450a4a17042fe85fb039a1dec183814f03ca1bac448889713da283c437887d0f4934de31484cd0806007c329819306b613540fe81831a6e002a5cfcb9f0f653d261b889188f4b1e947838683125a286c46947a594be2cf433680f10d66198c332820d0c1e1e920e6cf490daa1b44388854f094e0bf40e64f498daa1b44388862d094a05ec17e854e9a6f1b5436386d10e2234dc7a48bdb1ed23fba7a4c6d50d8e1b443888f49061e05ec2a1862d0ec534a643786629a070ca452f4bd18dca340c448462983fa1c440c1828d0c5234a423a84ed1eae1a6c5e89036939b245c1b889cc9a5310a469450ad851a0cdc7e84d298c521334279806b00e607f4388818308020a346945077851a18540c381a91fdd402e26684f300d601cc1468711080234a634d8021060e07d40054629954a10a431440b1856a02c4157462983fa060c1ad8e5f0e223a643228403084e106c00e801f0c5219543278d290016402c19b9008a0170a34183816b219540267fa89451292238448b8f6f0d02099482190769a6f034c2e690ac9a53397c3888e99051a3604843800b18da166c81e803103ee0c1c18883371a5209dc341894504ae065431189491a062192314c1fd0e223a641fa862920112cce30a8711005a00ac06990c10d520c3c0b886428c532ccc201801f003a07f43888e9903060d6c72f8645210e34dc314800b051a1c4419b83071cbe05ac73846298ca609dc3bd90810b82002c14687110c2a00c40d681f704ae0c3c31485430dad34de3888d37151d2cce59981fd0e223a648054eaf8a860c3a599c1fd03060d6c8438403003a1c4474c841b084e397c14683f50c8a195c757800b1fea166c81e803103ee069c1838257062209644a5868316662522843c0d30b8a152a757c711051a170c2a4854f0bfa17ec069876f02a23abc0c38fec9d5f3abc02a8947210e24927a4c2fd03ee42b47e98f489a53255c4a888e91a52247a7c4c6811f113fbe7f78030a1b31b1c85383ad006134de36e87110b8634dc2a78f2501a600c2738c28d066e34e473850d799aa2732615c02f1855432636790c8a1ab241c35288f4a1a7252c77f8b2d120d43461bc89cc8aeb229c45088670ae907f60fe864f0caa0d7c3228cf99296420c67c4b4b96962cf2596c6a511ee23540ce868906f22cb44ba4cdb899a423c66d8fa2a12b00b47f2435f83fa4254327835ea12b1c340fe8765196e2a94395435f83fa19141af84290caa43445c982c9212a15544a48907128a2234453886720422382868c1fd12921954867c907128a351e4708d47122d42562669094a09f0d9448c435f830607f46c086d90e1a100c00e801f0852))))) (q (q (q (ReplayFast.packedGroup 6 0x3b438c50b781e60542853cdc10a2e337284fc06b1b81427601685c507dd426643988b6a11b15cc2b88ab6a0fb145c4af50798c1618824afc4cd12bd122e241848b10f6219c5774ec592123b1446b5009899a01cc8045067863e09f4176504b899a15dc75546298e7a18a439c49558672087418346938d26255280ac44f1cbd359e6b39014a0931ff4718503b860211342a95031868a26225c6c19d171a09ec4d18d7c9cd30a5473450099eae13da7e6cfb70cc13ef6269854d0a92033422580209f6f155421e8548933703544cd8d490612154c7ab8ef5020a11ac2d04fb3899a3d5c27b8e2309dd3e6677a842c92e325c40054f4986722f6c5ae442d8c0210b42ff4f278daa0c3a77ac57920cd3afe2bb84ee9b2f35247ab4d67889a002a594c44d0061270e00f8ef493072d1c186824d03f1060e112836082eb060c32781748aeb134c01880d30aa505d60ba85750b0241e22bad04902e9106e81d889083ff3ec431641fd9fea1d820c1c1fd0306106c3848d671306106c6b38cf70caa19140ff8427a1ae252a0ffc1ff02ea11d420184d31ace106c38489891cc215541fa83450e5a31b480782791386249220dc17508ea07fc20184d303fa060c6b3841b0e1a360476f441b83fe05d46b386550852191420d84270d8615542ba894b208622cc52b8fb11af23e62213c41b03fe05d423a8d670caa100c26980070852109c1ad81fd0aaa191476f85530afa035c08e86030eee15d64a58b290d0615d4829441b83fe05d423a840309a6109c1ad841b03fa15540c186450e223b7c2a9857d01a600842cd84a7006207cc2cd8ff518da252c8218683128a219443c8623032a095c12c86b29acf05d40ff9078984b0de46a64bd38e221b5429d8d4893f7248c80888de8a671a6c14690ca85f7067446d41ff93f607fc29981fd02ea27ec38681830db21d8c33f81cd0b023d5c26685550c8a0ff432a82fb01aa3fd4793900f0c2e07d4183831118da25247db871c93f705d42bb85810aaa252c82188b31f66295a4d4d037051a08647a44533a09605d21f2c95111d2247c48790211346431a1afcf71061507f64d481750a6e14cc23a81fd0db20f944c487650e5a0d141af800700120f9c7e649c3960a12ec68e43e583fa060c4d48d8102ea14dc23a864507ca168400d80ff020a365a0ffc3fd06bd07f64d481750a7214dc29984750aaa060c1fa864513f626242c3857b0b0207f4615800700120f9c214842b0caa193c61281ff19ee359c13a8fe71386357c37b900f04560a9405f8bd321ae24b448f88e91d7e243a67bc773154130962d183451a92212c5f3872d04f201ec61286f701762f4c4a58cf7124935de1e686f7078d07f60ba85390a6e060c0fe49fb82ea168c2aa894b14ae410c45941fd85f607f24d4c17507ca41e24c2c34513510f961fe8175030607f423a84030a7214dc7ab82fb85ee26146a442f7852607d4187417582ea001c00484d307ca0f9c17b82fb13f615242a590350d9e1c341fe8d770caa193c2cd894b1fce3ec4804802b1f7935de08a84271aed402606b8fe51c3e006c7054cf98a32394a17dc7090e621cac2a88ce7201e0bec70f49fb82ea0bdc2698007030619144fd8cf90e1a360485985cd1862387c00d80f307fa365e32a864f20121b643b683cd1b2e1d6a67cc9fb05ee191432a864f19f1404e86a894aa00f062c7254fb5894a1aa24fdc9fb02ea0bdc7da83fd0caa191432790089f6b05d41f284d30e2215440668ce705ee060c7da85cb0eda00c469b86550012063c8094fb593f605d41f284d30e22339c17b8fb52062401a809c3fb1fb9401e2d18031094a19547dec3e707c60024812894b0c8a295c45a88b310ce283c8098ff51fa93ed61fe81749a6f0a3419b82c91ce127ee0ba84d307ca1c4467385c10062060c17b8d810aa203344fd865509a636041f386450e22168c69b86db0dae0a347da88b3141e252447a8bcb9a06245a4fdc5a30eee27ec169826d1796367a4fdcfbd13f539c61838243079127ee004800713f60a3419b8e71060e08640c649fb8b4600240c78d9f07f60c444fd4fdd9ee227ee4fd80209f7b1ddc003851107fe13cc7de81f3004130366068c309d170bc47454fbd9ee23a2c364830685ef05d41f284d307ea191417b85490e123ef41fe90069f7b001c1f284d3022a3ef2317ce1f21190bde0ba83e509a6001c31782f70e1215446738e1f0e610bde317864505ee1c3484f42f785ee05d27bcc6dd1ef1372657f88c8951f3724483462f82ea0fec0ba871107ca134c2a880cd0c5e2a3a7dfc6e5111e278c5c186290e792a3e0ba871105ef134c32282f707fa2a3a7a4c69b060d3b9e1fd8020980f27ec8398306963b0ce44fdc1f3216d0bde2d1864505ed1a4e1b8891a8c5b29c448b46298d263d220e6c6d90eb905d631681cd03fa1c444fd831102ea1524234843d0c9e41f20bac62d03fa1c440ba8be70e561d9432786450caa34da0bac1fd13f61c440e68cb90aa20bf417d80cd19ce18b431481831f7e193c77385cb00622c740ba8c6d0622191484c8403003e19541b0876d1fba301a84ccc6d0622191432a84010042088412b8fdd929219fc52f8fb7914e219c7d6c9451ecb2af44704b1d8e221b64327900f163a089432a81929dcf27ec18885a31b3f252c34187391166283c52f894893f7) (ReplayFast.packedGroup 6 0xc423e897b18da137458083d91eb6269e4b4892680771b8c44d879d111e25ec7918c6d09ba245c86f8bed062600ea226c02d1701039e0fe804301ce1da455040e783fa26242c0855500861914073822d1e46245c6368eff120e137422683130e4e43bc01d44dd9eb623ba01dc6e511361e741cf889710d22244403888f18da269c58082ed05de137401d81ef0216249c6b08b3881cf07f402186451d8a245c483870d0b0a00c408489890a4a113418887270ebe049c2a9844f07a623d4372889b0f3a0d8c1cf8eff1122201c4478c6d134e039c58082ed05de00ec0f78fd598c603227e6c40b16713b160fe89890086191401683910ebe1c9c226c6e51122241c44d879d100e1fcc5478ec481af00b4003844d01ae154a7bec57b0ece36a45de4f1b951e0bba78bd0a71a893b1648b88f504fa2aec18990df02fa0bb412c8f1a9c77128c24f83f3001530ce3b78e3a89e33b143408908885b182461941fd83fa25221d7cf7d111d07f6021902f03fa19141d7842d0dca19fc38686451122283c4378a6109e21d743638c6d1fea3f3438a44f184aa43fa216c70d0c8a00b424f8ff50dc6224450787150aaa10b47e980f30a9d0ebe021902f0c8a1d7c1d78a6110e23c5a1d7c0430e1a40bc3ac875f1b5207f4322802d005e0e447fa86e318da13c4448888f141e21bc52f871506221554216854d0a920ebc7f2843d1526198477f8eed11023ab47ec44f18aee27f4840842d023a13c20fec9490c8a3f54021870d220a443435381fd00564402886c043220a40bc322875f1e322982882c70d005a441480e41fd8c8a07f2885c409134940be81789489e5b0a0c796502fa05e1914021876f14c117e62fc8e5694c3241c5308916a213048409580bca05f252481786451fab3fd43728891141e3f52883c2c5030e0ada80dc2c5203540be33c81751d7e25247fa8c6d099a010c3868645220e19fc8828549087a40ba882cff50c8a4412883c7810cf205d47fa84cd0cae010c3868645220e0e2c3b186c90dca22445078a5f0e2a0c442aa8aab1b8213bc08e851719ba0b141e381d1055d441e7fa80430e1a191480e91058aaa1d82881c26f078d44062aa901da03a43ca87fc38b006143f64378c3289e313342bb89fd0a1e3f9427850fb803a11e42a750f98e1a0e3c005899b89aa266a804c319201143de235855285f7240417d8c48997f2aec64c8369197e05fc3d850f5955637040938fe4a1e72aac7f28dc093670cdc85689b29efb24347be892a8c4b223c4bd889710d222440ce82830c4943be1b1875e9b2f14e46cb50d5922e24ec68b88caa017001c00483f116fd402614182ee9fc3245c73989069efb12ec7be4f8f9ede414a74bc8e1218e245a68bc13d16ad2e0e2e1857d029a18025bec2d1079d2bbe82b8716938f271c52a4ab98036402254acfe100412a4e36482b090e30e2c2e6875e905b24543f489048087010c4a547a598b6332227dca9310e101662c084cd0e121cbc39583431abe11dc236908f1b81010e3228945128e010c02c89450d12191441688f50dca2e0c44b886915de13ec3d2482d905a0d3422f482d952a1fbe55c89168f5b36d441687ee8ef712ec171473f99ba3e8a171cc6705c51ade28b84ee8b67133474b44858b5e1cfa22fc77515f50dce224844b082d072625b84328087010c4a5407b9e823d5a021c9470c8a010c4a280598d123ec45c14043928e19144a286891706195c4a383731292251434485d90c8a149402c88f50086232c3728891112e283c43e81c90dca22445078673111e278c44b887d13da16f449290d51cfa2acc1198571090a1ada021c9490d12191454a86450dca0b4428e8013029e02fc05e80430bb214944488897141e21f403d81c989b2117a03dc8f51122283c339889710fa16f42d1807b21aa15f411985fd09521ada02cc657128e0dcc4a286890c8a0724371888f13c61cec1b180592016425a02cc945128e232c371888f112e21a42df892509761a244f1873b06c6425c0428bcf0d221c4419b8b47137e3584060828700b21eb20e4c2c50c8a412c0a7851d0026249405f80bd0dc612ec02a807f112e223c54289bf10fa278c1fa84050e7610cc2d98363096a072426d83c68cef069c7c745b38a3a0b140a78013017e10cc03684a9096a1adc010825921c50dce4a386450ef6251448b868917061a2449d89490dca224444b888f141e21f44f186770e760dcc68b85b28ef71dec4a390ef21e6168c4a2864516f943ce2bb90811d7d43be8778944a1e303ec07e82b0a1df251c3228949122e1a2449284bb0dc6224444b888f10fa278c34e86770e721cec1b990d4a1db15e425a85faa1d7145c7294b5d85262d7265ac12f196909361268308960309f4440454f8a922c042a750e983e60c1a2f7c5ef029e3e02873cf7107060f32872c2b70366001403b50e3858a062c0ec50e196360a5436b4d45899a13ba561cd4515852c860608b20a1bf0c4c1ce50dd867e062c14682aea1b70b440a783d0a1b324243f4891894df0a34537802093370a544cd4fe19eae133480480731fc116d66af87308b6716cc2da896b0f1215bc19687189f3300840a68f98a1ab283c4f6892521aa15c479190d788c61c5273ec3311cf93afe266850f1d7d402e266850f0aee13bc1fe900a9d37086474d50d58b7e25ac3c490c18ae6)) (q (ReplayFast.packedGroup 6 0x2cac6424dcd9256373447d511ba18e237a88cc64911bd0b0e30f82c2a22f1b643b686fea22b2d445248ab29b970b4c6e54f158a423c52889c5af139d444628f9110a16f180485b854aa2230b5c382510f897604f40428aeb0ff620044f687cb0fba2c1404d850907ea003456a510d98aa22ca70ece1d156133d63368f10991b248c488892d11de23141b58cf5191a2912882cdf52155440622687629c3b387445350ef86ca230a86fc91515d62322869ca3115d5035e06b89489baf1b643b58d74990f1ddc28f8c8681af035c6eb87770076146c38282c905a6434c3bb851b0e0a1b643868d8118660e2482f84b30061375e06b851b128a241c48b80d71bae1dac4a58d470cda3c326ebc94501ae00ec3828917120e14f41418a8f05ae0b3446588f5132e1ff46eb50d186321c5c853c8a70ffa2baa84bc6d90ed61bf241ac35b08620fa424d84168413082441a82ee81af2524840870d01ae1db40e68363212e0b2416982d5124a3dbc4838eff111a229c3fa87fd128a31240ce88d5117a0c7c5575097a102035c36c876d00761bfa6e6c91d1282243418981b911a20b5c82840d781ae25220dcc3650371035e06b8dcd059a433a6e6d0810db200ec38185211ede414c456879d1276245c48387f79dde232a06bc0d7128a24ec4928569120e23d482b827d0fee232c16b853c81af24ec84086d90076249406b86bd11ea245c6e68a651195035e4928eff0ad2035a660ccc111693ad613e8eb4a103252478d894a9f971eec0754bb7976e03aa213c91f084e23f2657c4bb1a02319c4594c7b98f6340207ac04501ea01da4cfc2790d7e267c15844279b9a234a06bd0c51982229a01dc03b084e1c2406b84cd196e160437a84f319b613ba06bc427195e099c01d8655084e00ec65787090eca035c2fb46fb80a2416206bccaf084e1c2401d8765039a2e6c36c8cf7154e096c1c58ed7093e12647e589890e52088c84086fb05aa00542198aa509a6035a840c70107a241fe2908152a0b3001c26a8df10aa53f2e3848765039a1cac5e08fcaa05f1c242c289891abe089c3964caf80761954657901296f7245c48388f51296249449d8b7b11954076352894a995f00ec32a8caf12893f2e7f5854e995f00ec2138fcb195e1dc428d8afb21da357a7e5c70919ee1dcc164825b069a293470d89891d3a3e2e1138f411f160aba657c907122e23844a58fb1050632ba7c5c04700ed109e213894490af215c71844279292109c01d86551f9640747f3870d0db2145429e876d154e3a840e687590cf23b5c00a81751f15407675f90118cf205d27fcc17509dd3f9682c890c9f97109c01d86551dfe249480888e09aef09440d94d718d12255a6a3c689129526de4f18d3a884f00ec32a84268bef1b646b844278bee133401d8515084e1b64386867902ea2ae47cb907d09de13d400a857f00d61bb44db83111a8e002c7fc8d71839a35c43ac4d478e1a035c25b84331cda0fa436b855320722e146b78762936f14f482846ed85922e4a29ecd47120d109e2fb803b0a2a1334322867902ea2ae47cb907d09de13d42bf8f5700d6109c16484db0a7a26dc36486ed055e087c1e483d10242054a29ec57f084e136c7ab8c6d099a1b2c367853d055e062400583f3080a1a043108869116e34ee84b894a936f17dc01d84cd0a2a19e40ba84f500d613bc2bf907d002a3e5c55c8ff518da1914380877d09b626dc00580d7096e10cc20283e90aa62f2481c8d7704b21a0469d86209f2f13342bb8f818a2213ba79bc08f00a517de79b803b0cf205d42fb89071296195432290d08bef00ec36c870d1b021dac3ac8d6f1dae26ec5f68499093e3e041668701089a136c5c180210a9e09bc2fb83d09f033a7428d8f809e6f00ec79b890d125612ec32a905b11cd3cde4838ff518da24943d6893a9e3724ec7b7879f15c93bf60b4800a9d8b0de44804e219f96252a5f6c02d003a15e4224854e966b13342c08bbc90e335bc4384aa18a923cdc2a949a78506330201dc03b128d2636043805b13191eb614184dd8ad23bf20fec283063239cc1b28f968077010c0fe8267007511fe00e844e84cf1c343b3857b1efa35bc13386c709aa2bec3ae8e1f08fe3b5a133c57b0ece2ef201dc64504ce00ea23fc49f0a95099e25c86e3112231b463589068077195c0fe80430c8a00ec26e8769177a1da41a8839b036a15544c48f23069e080433f870d0a4a241c59a86e3112e21f4448886f18da198433186b30d62115c23f81ed0f5a099a26ec03b1ade010c38684dd203a2a82108c0f302a900ee32b8c6d03fa010c38686450076269c26e86e31122225c447889910de21a44bd87cb0422241c4928b81897631aa550c90718da2494217c2831eb508462a48a0920fe0a640da8c6d0c8a136480e8d451b8243ac015811d085e015455082110e620ab41548e2103b206544c08ba71231084621e866b0cc210b44d689191a2e0842550c90511fe345c46049a78ed20b1470d875889bb07f42c085550c8a3c8c636890705061b8c447897b112e21a44488a8f10660f6425d89271f9a269a01dcc6d03fa010c322803b20fe2ef4504876901823c5c77f8aa1120e13741898f5b12212a8648386e51122201c77f8f1a81cf2f04398403b83fa010c32285550b02039c391875f0dc63c8c1b1888f1dfe241c01d88710712) (ReplayFast.packedGroup 6 0x12ec47b879b0cb623344a787651d39082648382e30372035c4928209097630942d183e50c520fdc45a87fd14da140c204828312d11a3e77888d885c706e406b892504121dec55f894a8413035c2d186d90b961734104876505c623cc14189ff13f50b8e25d868f13fe3a74171905b11b11fc63cd88ca85c712ec3cd88bd006208b417146a5934a2602347c4bb11da00c411682e311aa1e6c5f288be8413035c36c85a3041119ee4f68a0f10662c544cf465b8ad212ec3f488a7115620f453687bb10be37d457883d505160a2471785e30f0a04f43df8060841308244a442e38c92099486387ff10021ff43cc88690fba205c4e98851158219ea104c53d09760824502852109760a0c54c88811192230c450884c841323cc2b48edc8373251c52381b904120b8c304890885c7170c171860912a21ddc28d86a508cb0b4c32a870485c71af42e185a305c61dc457d83110c12249c4a88aa30d4a22d43fa8aaf07732f9446642e38b86168c30489511232253c85e8f050e7a22cc403865b20cd00d601a8d7c8413291c0dc85c30b460824493890912a212ec63388b30fe21ddc17183b9129d0b8e49384bb12120c7c4a8827d1102228463388b31d5a0b8c38c8e7d0ce61cf4232868f19051fc668089188413291c0dc85c30b4608247ec87f087731c242bd8cf708be08a41dc4a19916a09ec3dd47f1921e0a643448739171a22d2104ca470372170c2d182090e1215ec3b8872b0e5e08a43f883b993ea269c23b84730b82146c302901907721c1438086550d8e17bc2a88417000e30323f8c7710e1215ec395872f04520c4414c835701fa040450c84bb143209f444086c110661fc45c388b3191a2f8c48f90c711d1323613e8f1520da2f8e61286890e812866488892d06d61a243a088b511761ff43ce8d0711b63c5481c420984fa291c0dc85c30b4624941048957097620cc4598d71210a1d02104c5c30b460824492877717c628645f2901c9433195450c4be38eee321c6e58a19863e09f414c86a51a1a28648374aa7802a3942104c5d90a4a082425d827d053232bc44088a10cda2bba17dcaaf1195082613e8911125a24ac1898f0306d63c1468084651166283c4038208837331b40dc425b963e2e620dcc945148e06e412d8ebb124a096c2d182fb05321dec06f42fb84fa12ec41988450d020b8c63f425b8b9a172c49282fb00622a9c3b68299118232345f1825b02a5323648690bf0cda29265598a490e290bee4928aa70eda17342e585a305320bec12d8c3f00622f8e67b876d0e1a1b641c4875b04920f3c1e682d313ea0d3c265819308da0eb42a880511c3d0bee25d82fb1532234217dc4bb04fa20cc42282fb1b912a9e16a8521172517de55988d285f712ec6b541b9920e291c17d82990372037c2fb877b8a42004c32a8c470baa04b40918bd88bef0a6455386890ef506e670e81b9122e0c4c36c82990bee1d945f2831310c307ac47045f79b9a2f8c82841b9948e387438682fb0b4606e43b2886104fa17dc8778ed890c3230c1bdc6a306f62c422fbc3130d4506e64a0891d0372234217dc5a3053224442fb892d06d62a8c64688b511761e7417d45f79c3a24ac2fb876512222f9443088da9d77243c14c8eff1d7532be48e8caf12ad17de14c90a10bed38763898e1d124a12ec6b5893a9fe711cc25b4e1d9fb223fc85f827b1c393c0621c8f0108753f7e02f856b09c5204e30688128c9713343254e459a2a39127b3c0131fbd361e0028f668323361c0c84c8b8ee2322a6dcc27b1b713d362c08f4c8e3f1c7c5f34fbd8e223ef27f7c71113353bc6324902080830a04020464b9de213ba312c64b0c493f7e28b8ff29f4f421c7d34f679ece03726c3cbe11b0d2e863878ba09917144464543f788160fda2f7c5f30bdd3c5e2c08f169ce30e0c7384983851a260a7a4c2931e913d368458d448e5318547ef471f8e521c7a6cbc01f1e99294e2b58a529a870a346a145378a6e365a69bc3831a6d25c67f689708aeb1c442ba49a9803e26a266dc4ed19b53cce1498fee9b13002479944c18aae3622020c4c1008135663848d5897071dbc5c14c338b9230ca819c26f21c529be3888a6e9acf1c346b349858e1626127e4d0331ce93d8e1478fc89e7313447b14f258e123ce270cc6dd1e490ede1db8e189b231c1c6c84d5d8e163572612c2df18493df62e18f7c9a8b16046a24e698e2239a21d6c6d107593a663858e989b6b115c6da4e398dba38e23e8c11d0fa1132e11484caa24b02246644d6b84fa15a46b58b50a2470b4476751219a160fe288fc5b1222704dc2f150df8d1625aa523c0d7128d1a5e34b81a3148d3b7686288a7171b3bfc3dd4b6994da42c255fc68912ea22d43fe90390d122e323bdc27d16d224542d7877a906b148438186c70a923b8441a43e592a20f9432488e885f71ff477f891111de0bec56d8abf00fe3b7281cc91115d6231275dc909120a3f6488949a788da19f206bc0d7120e252c3418c6d12ea22d44d3892499e73aec5494cc1893610e25c6c975116a29b43fe90df097616bc63a4b6999822da2553c8d311fa247c0dc89428df719245c645f79246244447788c5074b33cc5188b9881af035c01d86d90eca1bfc38481cd173617dc76b8d6f19ee0b4c16a8aa7074a126424f90fb002a1cbc21a86fb207241d42698552a23b))) (q (q (ReplayFast.packedGroup 6 0x34046034a4f8e22293a524c9251292292446545f98bf230e233dc6090cc517e670e87110676146c32a8a05059a1c143b889251d920d8c2fc8949129631b436388cb16e212ec45a88b314da283c33d8aff14be15542d183110a9a03d45494ec99c3a0cec764894b0caa146c16687050ee20a3433c8ff50e22319c5b888b3141e297c38a83110aaa36145a38f63031603540058ce907f63b5625a844b08f53b2628d8655059a1c143b889489d7729b457f45f98a36004c16b9109072e00bc28d86550026444416b85f91ca1389e259840f165240f270ec9251296319c25d8c6d16e222d46e6c7bb1b9709ec47a4dc9961a230a527c295149d35c60f282569a5702144614d1d8e223404793854c84371b1c388821b0a99344e015802f0e22093c581830f060e077406681829a0339d40fb81f3197b3ef4005426b84d6439a1e1c2d30785319e1b8891695071a0c5414abf8e221dc42bd8afb157e3b1c1a38f6d08e626ac30085fb210e147c0a840a78e06029c21d47c7805a1f1a03ec711052a03540188053049a040403e4c218366078238fc7730e3d30365958c2e972f241488d891497270334126c24d0619109e21388fc96d310e421b846f096d2d8648a89411a0623ca520c5531dd21532213c27b084d0f9e21b83e71da117962f28a4114492b8e13d88be844b08940c94a7792ce1c62523cd1d12fd12266108e9a8677122437082090e220cec5d58337059229dc3b68387222e34dc1e481d1046d13764a58d4715c50cee24486e104121c4453b86d90eda0e1c3ae887115ce172c35382491696249449d8ff518da0cec47b84dd129d0cee19d82d3148d0cee3b6838717260f241e7833b20fd137613d84dc96970e1c3b6871f8e3e3b1a53bca7721012bb638a8aa39142278c572894a94ef24ec49284890dc208243b98ec719ee2624111894b09761dcc76385550b5e2bb416a871f06c6291453b8b69116929de16a82d30b5e291455188b510ce344c53b4aed8ee63b1c2aa833d07920f441b18133154716bc5b08a448c3b1c446064533922e252c4a48fb11a02232a244c92509121b841048aa30a6618744a28a47927623844a48ef10ad22d2a4e2cff5128a245c47089490c923e2241ac93b15da2522244caa3124a20d42448f62906b2a8c16686e104120a3438884891b0a0ac40c58ce9130600740698fa501ea05545ec44898dc2082455185330c3a1b64292831109111dee143878a891312ec7fa8945122e24ec4a485690e3a2e5c50288a90a4221cc465842d148e1224589461d851a1c441a187650e5a1cbc5e08989205e087473490ca8a672a8c30e85330dc2082455183431ec630e2299caa30a6618767fa893b124a18744a485690e2a22844f1877b197a254230ec925127631b4457861d12961dee2d786288c3b0b3425d877d116a22cc536867b17ca319a299c6e104122a8c1468711068620d458d861707da1dec29980d3019a432c74d818d1c9e007c11383631d321cb42aa8925072e24ec01784b70c3a390c37c86f708711dee41a86170dc208245518343051a1c441668d850562062c4c489831f7a1dec07a48358dc208245518343051a1c4441a84d501aa39a47c289831a86086439686f1055d20d6370820915460d0c1468711106a249429980cd21963a6c0c68e4f044e0d8c74c872d0aaa24ec29d828d1f0a1bc430ec88300aa187457885af1072254447489c51de130e64a2894b11c219244e6461d8c3a2bc2299c28d13060c3400f801b1d3614ca41ac6e104120d0c1468711059a3614158818b131233a44c18e9908ee11b406980f508e620d42a48c39001520d62a1883494d312ec5344c3998721752683c5cd21f1340625d8569162533a634d8711004203344c14cbd923e255c4748caf8cda218e34086491de2218c5834a779de222f22efc555073a0e8418885df14ee1cc2646c4bb04f62b1c440829d0f66182c3068d2a9907021c2844c7d99d2255a63dcd4903f1176e1b6825d0741083e65385db041d1e86204907883031e8455b800f03020702428c27f000500d613d803510a1319e65e8ec8981b17341c7875c954723d455189251296245c49d8fb118ce12ec6068944906b195437082090e22004c16b85211e0220d2633c8b515c930363fe8a6d0a06102c2048b8d84f60dc44b44aa395461b8410487110eca2afc3358c6d128a249448b893b11ea1a045c688e10c922c1c43d8be390ce3d925c6c76517ca232c76a837b06c6168c0e64b1584ba1aca55fc7110e5640c43964aa391ea25242928925122e24ec7b784bb065219b47038b97114e2bb468188a9115621cc42f911f14da25146368a470f76009c2d6827f15452abe2908e9e9547140c5d98d60948f19b44de842c93f731b43dd499f8ffa29b45638e31057a4294281485184f60dc47e5484d84f63bea3e3c7110056034c2a6855308d630744e1830d1e56113a32dc90701ae170c2d1865b124e254425d8c6d1901196e30489250976035c2e185a31902252a0efc1e303be09140d942e3827a2bac3e38b568413251c0dc820918da0b8a1fbc8b3208d0b8e47a890705c624ec4a58925097631f2171c0d70e1a172c2e6876d0dda1b64164803107121d6c12483cf079214847134209928a182406b85a3037208244938909123212ec1718c7b12a10b8e493893d1232242406b85a30db2) (ReplayFast.packedGroup 6 0x161c36886130c2a002c06a8e750aa611ac06b859b938616840fc81051cd1035e1be87110b0e1b4403c86150c26002c06a85531cea11ac017802d01ae3db47348c0317ce0e5a2c3c37d01ae0d8c03c8587109e166c53e864f00f212e4017802d0db60e540d481691756104c54d867f09323cf41fa8ca317c21cec45a883d14da40b485591050b5e306253ec58705261c447e28078909f161c14980790db63e142cd81ff0a76213a4e0c54b109f0a4c388858513123db431ac1f50619161e1be802f00f21b6c2c3849f029a126c812458781ae0df47f680790db6161c388855301aa18d22cdc0d71f9e0df22c3cfed0e2227047c2903b00150df6388837d0da2161c2cd80d5075b43dc427437d80f2193c06b83ad05260df41b1871100f21b6c2f9838501a6196c31d81a902e20c347fa894906221c5c45088ad13c61e745b8891f191223a21d6c0d7075a1f1e1c2838300610eb603c864f06fa035c03c86db0be627447f680d30e2201e41d687c70aa60fa44c345f38afa28fc4dd863a86fb01e42f980790c9e035c03c865b0db618ec51f838501a60df232dc2550d510df603c80d706fa0a4c3888363032a06a40b8830d06220d0c57c891f11fa2c0c47445758cc2426439d437d8db6270481186db138215d43888f850602154c00583e90cb60954128837c9383135414a8f848aeb1c4436d800b09a63e14180855307d227420abc08d02ae04c20c9c2931f89035e388807901ae1c7c7f785870db6064c2ba86351382193c1ca49c180122a945ed81a91ee211c44b7c4131e7918d62c380791fda002c76f841512dd161e7a880788aeb064c03c85750c9e0a4c03c87110db617e4354824f061e14ec7e2457580f2035c38f8fef0016193c36d841113a10eb614689b486731dcc50a419381ae1c4403c86db1cea07fc2cd81931492002c33c83390a9212e432783ad07ea2f84299cf1b12910eb61ca8bdb1ee211ec24c84950c710ce601787110db6127c0a68449093619447b88e5b06f9064e06b81ff1cea1c4403c86db0a661b54269800b0cf2193c4e885f90c6a1aa412483ad049e34741838547066e3dc419c842103260b4c0f0453381ae39d438880790a92153406980310a66261c7e2800a8a6734040ff87111f7a0fa419c89c1060e41cc33c8b1c83ff1dcc76340d78e2201e406b86d30c26185400580d5133639d46a4898881af15d4017802d0e2201e436d864f08262a6c24c853301ae3fbc0ff800910222a9479e41ff9fda3b7c4b840d78a66155403c85750db600bc016864f072a06540a684130e22161c4c480d702aa2f4c40886d70aa63e9413c8295051a2f644b883f503fe24b44698b05010a36920ffc92512763ec447a8c6f03fd14ce2ba80790db600bc016864f153612641ca819508261c4473a8a490016204479e840308ee2e4c74c877d14fa14ca5f0c92d1286398c4ab4533924a14cc49d4b9392962be647a827b15f12c0e132885695f3245c7d88b2e949300bc01684d3165215222bac0790aea3fbc7a88a48954f18540054a498aea3fbc38880790db6292432789d10822261c00586d70bf214ec6e786a8949315d47f7877d0e2201e436d864f0dfe2744208898700161b5c2fc86a9075a347468080cd060e0a9c0c149d18c7e18e412986a893831b6c32881ab0c7d15d603c85750be7184c30a85f30b3701e430a86130bdd15d62ba871100f21b6c2cd898917a61b5c4c3864f0822362232dc6a92049180e34189428b3715d438880790db639d4327859b0daa134c00585f90d5234041d68307068a393c0c945f98e2218ec0d681711f5200c22bac0790aea184c30a85ef0be71614427800a8bdf39d4005457580f2194438886db0be626245e986d7130e10442f7863f035615d22f9c0790ca21c4436d8e750b3612e436a84d3001620440d484050c7619fc354802b1a02092483b8307020e0c4430185f90be61216242894a8c07244448a891f11da230c2d786a28bf3248c242892c8be7250c47988c906e236e2242c5af0909166e38886d70a9228242cd89868bdf26241f4853f0c722614354448593a212122cdc3e901a615f631f8b030c7109ae26980092069053624f849b0c71035e38885851eda396a03cc0790676170c06b8d81071e1c3436c876b0eb226ec6b68abf0a361bf43808fd7096617ec30186790afa05d40a880b30865051e16789c0820f195416b8c6080f30cec32d833b0bf21ddc28d84650e2201e41468bab066e0b2469b823707a20ac474d814f01ea0c3203cc33b0bf21ddc083851b00f20e141c180310b8212cc2fd86030aaa053c7fa8a4911e9041e3888af880f30cec2fc87770a361194388871f0cf2051c2e085c5006201e43648107029a05d43798e711ee215e423d860506e617ba0a6c7770a3611946438aa6820f1c4425a85f31ee209ac5c9802080f30cec0a385c50bf21ddc28d84650e3e170401886791fea23d437e870102ea0b5452480150aaa166c149829520e601e40058ed51fba0534083459b8b821c442cd8c351cda39e22cdc5ef086612d47b890e704860c1a0a3c5f906761ddc28d871f0cf2166c3888fef21da3dc40a386c50d92086c18380d3019a2f840108f49163a002c7138030828f17e419d851b0eee43b47b884650e3e3fbc33c8ff511ea1c4437e87011f320b54524808d0aaa051c2fd84b30062)) (q (ReplayFast.packedGroup 6 0x29dc82b909a85530e3465b80470db21c3433c85150dfa1c0450186550c960b6415482ab20f63d5a5adc51514050f0e02386d90e1a0954127875d078614645ad8b659ab235125adc519140601bc0348701015e29fc37e8ca1099a2d6c36b867902ea13bc2bf8539096e10cc61a8009052e0c2c18889c496b739b433c81751f6610cc00f84b694071bf4266815d202213d21e1c6d9099a1c341e189d514061b5c28a86fd0e0219e40ba889f054213d25a9c32905352c6e716830a94071c341e189d50db2270c73684cd002a19e428a8b6902ea10cc20a84ee93ab13342c080590e5e356471684f687871b643868047163622741e189c38a2a280a4dac4cd216637021e1c2d916a5011e3b680470786263e38685cb14850f0e386876d008e0bc4427803085e30e247bc40fd80762752023c0fd1636011a07ec84f0eda1b64266870d01fa172c6b6898e81fb011c4da82f1109e3a843b686d90e1a00c41c480fd0eb600541248e6d0a2a2da474583c2936b1db45a5835085e315dc28885c31b0236b46fd4047909e1db436c84cd0e1a1b5c023800505260bc401885cb131f1d6424f8ef885e31b643b6884f008e1c3426686d7052632dc14780051d420e246c0875b049226d4027c2f100e9011e38686d9099a1b5c3b6898f009e011c2e58d690eb215fc82c4047899a1b643b6884f131e1c3436b804f052a32dc02380071d4200c452083890b861d6c12489b593aa0f0e266901109ee13d47078b6481fb0b4c3b686d907120f0c136875d079e03f461f498f899a002c75083fd0a2a1bb444f484f8eda1c342e6838b039920d614889b48b0f1dc437e43ab8db60e5420984b3109d0d060a683e90af90bee6e48910816701e436d871100fa02cc01685cd071e034c30e8d6d1b021d944cd82fb05260c242c383411832055a17dc0d3071e1734015802d0e22341c58184d3051a15342c389c316b502ce059807d0e2201e436d876d070e35b47bc898e816701e432780b281af0bec47a40b380fa0eac2e580b30e2201e436d85f917a6001c14a80d5006209341c68f7906221d9406b8c19106a249260cc2cf16ed20d67fa80d5052a1354047805300aa20d22fcc615052600c47eb86a10bf1301e1c68f7897a701f41d585cb00f21b6c018859b8d42002c2088af2875702cc03e871100f217a42cd864f0755166e03c871100fa17a400284d501aa39d401885530d3e11245cd859a8bd30e3470c43ab80f20eac30a807d0db600c434f8a9a890b3fec1ce43ab80fa1c4403c86db1e9e0eaa20ac471096d0eae00581b70be6386401841b78d3e105431c40b380fa360438880790b861dac521838d006101f63888079016606dc309861500fa034c0978b4281af121460e901480fb01e4327807d0bd201e40db86150c261b4c05987110db61754615800b0942129406a8fc90c7a2c0c0d782d3142a37cc1d589c301ad01f603c864f036e02cc2e085e90eee01e430a86130da21b6c64386ff0dfa282c047807d001517a603c864f0bd117b64d58e5e8bd302cc2f485ed094217522f6c079036e185430986d301661c442f6802f001603541cb8b028bdb17b451f865b0c7917b62f680310c7a002c1258a4e8bdb3ed41278a4f001517a603c86db016606dc2f685e90b82185430986d30e22146c37e87030ee2002c01880d51cbe093465c844f0876390c2424b938d4623225a1c02b172517c65a18738836f02cc2f8812f00f206dc015802d0d521b6c1498bd28be301e432785f098071514225835e8be302cc38880790db62f6c01885f30bd617c436a8eae8be301e4388819300f21b6c0598bdb0be12f861b8891c97b71284252863897a7193c2fc41b780f2193c0db4abfa0021c620dbcabf036e02cc03c86db13a230ac03c8711036e02cc01880d3025e10445c9c987160731ec1874abf80f21b6c0db80b30b8a17c62f9857d006217ac5278e348bdb17b42f886fc8bd7092c127863a8bd317a42f586fc836f01e436d80b3094a3b2a06bc1f91cd102ce06b80790166185430986d1036e1ddc50a8abf00f2002c73a8aa5160506de03c80b30c2a184c36881b7157f0eb400541b781ae2afc03c80b30c2a184c388802d005e002c1cb899a816701e406b80b30c9e06da53ec8f50a772e6446541d391fa2e6446941b78eee074c03c40b380f2193c5c98a7d0526002403c80d7036e00bc01687110db60e540d48171072e0c3c29d86db0a36104c25987031da217f40598014972701e4388819314f92c0e259896e94fb29f457cc64f00f129f606b80790e2206dc7f6802f0db60e540a6855301aa002c20a8639093206bc36d884f8a3610e40e587028bef17dc49642fb924a372c17d41b781ae01e40db82a78eee380a0e9c6db1ae906de03c864f109e0a4c38880790db606dc0e98ad70056034c354830d02e218ea0e9c29302d205ac31d865b060d06de03c86db01ae213c28d8703000a2afc38881b70d360d041538e430af212d456b8fa7174a10ea0dbcff506221b6c14981d3044a2b5c01586a90bf218ec1b18195129206dc38b8f072092229a0e9c29303523ca43548249187a196c0e98d12909f01e432780790db63fb44e883ad1c691686341894a836f23d448b894b036e23821d6c71101aa0eb473a4587983a0fbc242c01d183506de0db873a86fb245c242893a81af1c4403c837d005e) (q (ReplayFast.packedGroup 6 0xc1c0f98ce8938f011c26690eb051a271c7fa838d0e1a100484f8dc100aa201463689590dc622444c98337060e0794437866314ab1a044a2499392b22cd2402cf511d5106464e3838d008e06444ac880514aa1d246658f71193e03544c94ccb803a007c2008fb31b82035402a89930dc60c444488a0f0fe63a0447d4a55900a0644266870d14aa438464fc70d0b9617347b8875100160ff4023895918da271c7fa838d099a300c06686e30aa20d7c448843d03ca21bc3334a558e1a064452a48fb94be23ea52ac401003e007426690e11f650eee1dd83c11cad20160238191138e0e3438687810eb61b2452a8c9f100a352a64fc959019a00840f983070442095c180c1950601300e26684ef1c46370252ac01d003e10046a580d51f6506464e3838d0b9a172c023870d0dba302c3c08c030322113c7b88a5483231e0400f819115ae002c14a80d5049a0c448064c03899a0ff420886130c860fcc1258c02938f271c38689d71d321cc41888f6d068a0d1c2008fb31b863ce402a86e7112222643f987cb1d0223cc45f8d1711d9271e1c68047099a19e45e089c721d60a347478e4f109601640f981f701aa1d24010800b1bce184c7a38c6192b22d4e02a8b358dd629d644c87cb21a9271e1c685cd0b961c344e38a31089e3db452ace5f0ea2002a518c4cd080211b478b8550938f001c1fe8fb31e2e26124dac4cd0a9a33746e045ef8bde24224d8cd151bde3c7a4d0c513193d259e1b789a085fb0bf44d88730913b1da459a4805936a1c340668101049a26423a8c293006207dc7eb83068bdf246479d894e87872f0466540e780a2387c0738c30874b08a44d343518ed20d421accd5d0e5d0c06371889710d226044a242a98dba00b45e941b78dba1a8470c875907121e020bbcff5141e3f844a4416d8ece2cd208eca0f20a6252207dc46d0e6102be0358c1c811f0e34630800a80af1b7430981b680971b740a686151acd011e0478057008e1b64386804b12be012c02b84cd0a2a1b6432786fd0eca3fd4047876b10fe011c38680af07fa336c5208d1309e603042aa8f57023a034401880fb0d4238641b18a3f0c7a107405b816d1376245c0c7817720a5063e4a088e7121a259c468417791422014804890682db0d8c33c8ff506b20aa483d8b3d078605f445687f5074a1e744e388fe823b1454266864f10fe3fd40578cdb09e63d5c2aa83fd1482344c5d2867914ea3be430a8fc502ee05b40b9811d051e18fc1ac841d045602dc12c891714622d4c59e88ad0f3a29541808329074604f487788c08097015c26685150db2193c37e87651fea023c3b5887f008e1c342e585cd0e9a02bc1fe804b001618547e281730c75012e28a84cd0c9e21fc7fa80af19b613cc29c80fb0a2a13cc2aa864f10fe012c369805300fe30dc60c8949167a229c3fe8eff151e0af2025c0310dae15f431d889d009610740d58da105b102be28a84cd09de13d42aa857f00aa12dc21d8e43015e063c5a9891c811f1b6428a80570c9e1bf43b5887f099a1c340c987510bd2353c016869f08263d6454d8af3035e1b4c2f7800b1d3e072c06a808f086e13b40294d4f899a0eb453ad029099a13bc2bf800b096e104421847518e1a133402b81930db2145432786fd0b9617343a880310b360a5406a853714e9344e550844f148200747794cb7835618f263dc13b073d318614a8536983b0a3481b833f04320c3260dc13d11952f4e3868763024e29042a98b6187d22bca4e2c02b0db21c343b181271482154c004861307d240924b3d0d31721257e34f9100913f184c36b486381a6055a07ecd5316d1015e07e876500ae252229ec3291c0e09ec4b34057808e245c29e80fd0eca1dac02386d90e1a145402b807b1d3e192e80089c480af1334870851510c6227c1fe89451fea31b449d88cb200223d46e5800b0d0204f40428a5f11120564599864b114e015c11c836f0ffa29b43dd8d6112be0afa5adc0550aaa13ca4afc4c51a9e2682431cff51376251443188e081f7055407d80ff09e514f607e8765008e1b6429e895f00f6146447d8e9f1fc9257e28c8e9f219d01ee28c84cd1ca601c4167807b0a320b3c4af81750e05280e48290d1119114f636c804701fa1dac3b2853d122e3fd45188a0316a724341b282a89463241446490a716c1280e4838e73115a1e743fb453d8a7a26ee28a8a048d1f434c777453d929214f448c88ff1186236414180850d1e0674435453d8a7a2334471890921a63aca1d2ceff114e22b43fa879d16a62952180cdd514a90aa6486891d128223441d288fa831f063c47f8eb511d9063e0c78eff114e22b43fa879d1cce29520c7caef1c0e23aa07ec0470db2133438682a9005a00bc2e581cd0eb226ec24c849f0a92154c7ab80fd06020be418186d7031e185c50185191941280e66e8b5a8c2f0b3486e418f966a19e413a822b02de063c30b8e9d002a145461340fd8552172c36c80fc85531b6438682a90d4e1d643ad85cd1fae011c1c8464b857a28c47c6447f932e28c466942ab8e1a0e443ab81270aa6402c52042a985560aa2171c93b11960b8c48343c3902e229c52a8e07122d01d626684f7211e01d41f8847e8557133438685771f2e170c5d285488553011c36c84cd0e1a0f0c3ad838d196e0aa428c8ca114fe280c77f8e2900aa336c7f284ef0aaa) (ReplayFast.packedGroup 6 0xe443ac804b09b60ec40e3c2910561014666d84cd0b0228242a48cd900a1032e06581c70aaa011c4ac833f2089071e0238959067e3fd403a819120fa013c266870d0a92153484f90f321ea370421e8ee1005a075c6b7875f0d921e043718891141e21bc1508a5f0622071c77b8656838f0b1412282af030e071a150c42d129d0916803864081970cfc06586dd067e3fd403a819120fa013c02384cd0e1a15242a6909f21ea37042778ee117923d443ae87630dae1e0433f828f05420a8c0e3800b078e1904208825904de3624122864513bd0cfe0c8804f1b86015444e907d14ea1b9a171c2e3122d06460238947032201d46bf4191832201d43868cdb009e011c2c0889d0b660cfc4ac87550dc50cfe0c8870d099a013c2c08549174a01d444e86dd12bd06460238191128d0bde24d83e9148109d6004844f1be2126c39442458a2e1b8c00a8af683230644027870d034d075e6b781270ec507561688a90838f112c00541a7899a1adc4da4075808e251c3868075009e069c1fe840103aa19e40e38f5709da307481b80d520a9071e200869b07fa0a3402384cd0e1a152481a84690602113c24f81f503122e84183822b1c921b141c381c704e9075603a81a708020ff4146804f008e13343868581113a1524875903508d2113c24f849b02f21ca463041a780ea0a34386907d05ee19e40d38f570afe07cc0ea824501aa02ba0eac28d067e0d440fa818900620c1c1158e49206e0e1c13a81d509d6075c76642458e1a01d414681a71eae0cfc1a881f30afe011c17b804f048a256483e803112e2002c36283ed0dc62e8444c84990f96195c0c58e4b206e015486a4351871a43a20d3c2f70cf2011c0278075048a41f414684cd0e1a15242a6909f1dc2034c0d3801f067e0c04594800b1be2113c0fa81891742126c724822b0d8a195c0e3c1c71ff90c063868d011bc5069e266870d0a9a034c2a48ee11b82427c83e828d008e190422483730cae32f47eb80310ea2069c0c38d01066e05ec3c086c50eb90bde023804f00ea09144ac907d113a2d4c6e14245851a011c266870d0dba17a475486150c2609145d08d0704d31a7c01842458b02427c0054075808e01d44a341f38e1a0e3c0698d4880eb01d42c08ff50aaa2d3403a85811291023e330886d14bd01d6266870d009e153406685491cea011c601903508d22e9474281f5052600bc24d872912b201d45d086c5011e0c047fe408f852625247e18225060e0e1c3254075808e1c3426685491cea15340668c031d0a40d45d2849b0e522564149847d08d207d40f98f6d060e1b941b18897111e21a44bd8dcb128a25a434087a0809f011c027894680a316d45e0867d170a05e2027c5cd0b9600c4023870d009e1d3412287530b9a172c26686a112b201d404783fd080232e4028855102df1554822405180a2002c14786d702de18bc34d8750811f011c02786a112b21c343a682450dc6224404785552085023e03a80470e1a013c3a682450d42256437188910b9a2ae483e815304921d5c2668dc100aa023c8478ee108c205dc32b82c5079d023e4d9899280eb011c02786a1049e1c343a682450eae19fc134835107fa01d429c8f570e1a0bdc047435192b231b41228ff500ea14d429c8f570aaa1334527853705ee0c2c369800b06221b941f98891112e101450788690e3a18844a74269809e093c350870d0e9a09143ab804704d2293c03a4269808e013c35089590e1a1d3412285cd0b9609a41fe8401001601d43a883111ee22a5c5078949179623ea134c04f0d421c343a68245008e01d4027824f0e1a1d5c26684ef1b82145c66e8b1a848b160402c872b0e5e28c4114867c809f013c0c8c581019715547fa80ca81cf3d445ac40cb88361b9a027c5cd0b9600c40c88047099a1c3402790eb01ce0a4484f806b14ba10047d184f301961064214802102f209144ac86e3112e21a44a48a61128a406c3408f64848b18f40ca86e7120e223c4bd88cb05062b220bcc5b51abe3d2a073c191099a013c2e6870d01ce0ff466d8fa3001613cc70f828f08320ad452e8729030e1b9c48389450c4a2382073c0e71fea19e402384cd009e43ac0c885cd0e1a13bc6e08ab9211e054c21e8ee1048a2564371889110de0d441c484610cae0b1413681790e920f3a0bcc389099a1c34134826d0016228c14781790dad0d4621685ee84d3011c266870d07e2112c36b802105460a94150826920f60f1c5bf4245899a1c3436e8f510dae222c14782a3054a0914125800b0b3608ac2258a9481cf013c0c885cd0e1a01647a6874906a20ff47d184290832002c55480e686a31334023804f00b21d24618819106a2271c6e04c318c8a25642cd8f51051e379a4e3d0eb16a511861f48c3488bb118422e85e0809f06440278f39138e35fa52ec6071d4e31b24e3c3510dce1d5647a888f12f60a5a29dc6dd1bcd0a5e547853a809f06442e68047099a1c3402783fd19b63e8c00584f31862387c20c8bc10e521cc403ac95914b9013e2e581f3096e064402384cd0e1a13bc6e08c030a2e423c0808bc100ea10f422783e90e6200247fa89c718da256437188910cae0a5c36b87490eaa327c136804e993f43f42f74b7f8f021d6a32bc6571c81271e36e8b7e83e700742008c02832317342e580310b9a172c386838d03220a344e3869b0ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c14ac88f12f6225c43e889106ca0a0c56c82bd1066021c044860f0c221e1c3f2896b034a12ac14a4275808e082449e895d112e223c434897b127a011c1048647120a09d459c42eba1522422020c041128d083e2d8879312d6207c890820f107d01061e6838d001e011c1168959008219fc1278e4f067e31b4371889710d212ec4478a67128a188c31089d3127616c43d986e3112e21f428088690f42223c44889ed12f625f41b988f4808312ec371888f14ce224444d889710d21fcc636838d045a00bc07380470e1a1d7c3b186c70d920eb410183110e4e0d0c1a383451a3a3c94060800b02b20cfc4a289d305d616c41168b390a02358402088f485d725ec64688f284071c3410142a38dd6225c447886912f61e84796420b9dc23e6a101c30106a2262200bc40908160a8c1e1400f9c72245c36e86a101ce1c3470c8251005617a417183cd127611a44a385ad0b620d8c1168525001e00cc2d685b109761b9c448888f113627b4403897b0f3a362c3d587af0faa032448382831892056c5758017156d056e18a839d04060baa00bc7ab0f8a1b9c44887f313da005c2b38b23047e01840ad8aba801f00bc36e86a104a20d8c30c822d00563d4400586430be605642028645137e1b8c44d879d111e25ec44b8799112227b404380851b1600a44b587b30fce1e8c0078907189206941058ca7047d0b8e003861305c6190a234c3cd01ce1c3470c82510bd2251c35086dd0dce223c5338c8f080a4104217890685c7134c1f48ef881cf039c4c84275927a102c2048f2c8323244485082830dd6223c4bd8a6718920af40d080870112358468c85030d16131479640e7808e1c34073819100f21db4178419181ce168c023852505c609d44a6820903220fc64a98929127e3eec3368da3114e22a45368873191e10b420589bc84eb0b8c2d183cd08d209d4323893d129e28446d142758dc6224444b888f10d2299c6648c8f141e12ec13a8da3129e18241f8894e88d30b8c2d183cd12b21b8c4478a671992323c25d8891112e21a407382e3032231b44ac846194ce31ac484840902dd06463b48389067a064461142e3928e1b9c1e680e71c7222445078ff512921fe449d418194062502073c0e7008e01e405983cd0302168c60c8907122e12ec3f8428b80a6015417141818d421b642d1864f120e0604145441b89761412145ceff122e0d9425d828b0c0e18ec47a8ffb032a0c4c42b428b86ca2e8c3608405170e2a2431e41818d42168c0d58f291dfe181c0c084051689039e07389468513102434084bb0dc6224444b887d10660a2c14487851ac21efc40e808300c24484542441989761b8c4478a670a0e021c0448aff191e25ac3d987c1104a018420683d515090a8e26386bf12ce25a2073c0e712b2011c371888f14ce168c15143f193a61024352416f9212274c35240e7928e039c0b783f1079a12ec32285a30c9a1a8436e88e1120e06ac0c0863b080a181c7d543f181ce05bc1e685a30dc6223c5338c8f080a25ec35086dd120e0a0c5478f5b0576065482043cd808e24920b7c6a10dba1c341c6828d15ce05bc3c0884b01aa2012073c0e7128d0dce204840b097634fc0d08ac7103a35848908cd081cf011c2d180e706e50a86150891884eb24f413a86268787269428343b18d66198c12c8d7086e7256419fc6e3111e299c151c89710d224944a28c8f19920a864c082758816442a073c94701ce011c35086dd04ea23d4322864d124a241c47086e7097606ac4478ddd160109d62d186a1124a24ec47a86e3111e299c116827511361e7444b887d11221fcc483891711c2294c1b48c99197e310c14ac6851a81039e4a3838d0d421b7402385cd0b96168c07386450bf2166c527824b0c7a101449281c594f61b9a073c38d0dba1a845738781038a039c49d41818ca632da073c0470b462494371888f14ce0e3435086dd0b9a172c07385f90b36293c1258b6d0c79039e02385a3124a15ac2b3870d071a05bc36e86a10ca6039c371888f14ce225c3cc889113da12ec664850311ea23847fd84e500fe101450d818100aa016c15080d5052a014a150cc3b1ea2002c32183d3032a1e140bf81bc81cf011c49286e311221fcc386838d02de1b7435083f509be039c40280d5049a0c4474088f484eb12ec32981ab0a060916202863c838b1c3436e86a1071a2b9c3c080471e460fd407385a30dc6226442f8891032224ec2f0886f0e1a0e340b7880514ba293c72f81e5087a199c355866881cf05bc36982950526002c20880e70c861514225824b1eda0c2a0dbc72f07861caa0c8c9890a7226120b7c6d50a8626bc7f6416d879a02ac1e440f39ec21b92065c2f70aa501d600981dc80a31fec746404f84f62222025c4cb1e95011e266870d008e15dc2e1850f13fa05b42a4867900962e940ba802d0966126c2fd85fd08721dbc0798151015232b2025cebf008f011c4a380470196013c03a819100962564386840100a205bc4ac8c6d1fea13342a4843d0dc622444378b8e80971c34023840100a206dc36e867902ea336c1fe84cd0096160c27482451dc214fc7428ba504ea0bdc3b1895f1eb23fdc21c8db7038a06ba122c6dd099a1c342a9824501a23d442e9800a848b1c3426685530dba3be40188b85000a257c7ac901b035d012e36e870d0a921d2c7428ba5207e) (ReplayFast.packedGroup 6 0x11c38680cb1dca3b7c007884f005a02cc03c82951482030448b82e39fea25240fe8906852b193c7fa8411086214840bb8815122e060448387f71291066600b804700f2193c007884f005a032c05986d901ce1c343b1829503320d8c36884b90daa134c26a863b032a3bf417190bf12923e3c6848c4885c7245c492864f05c6306400a8bad031e1be459e88a7107a138427183f500aa10ec15a835d096d0b8e08e87fb189238c447542aba0c6432a14ac6d9005a011c03c89c517a5003e14a8017008e01e400780e70e1a290c0184295852a005c02380b3001e1db41c84295802e1b640238079001e039c38682690ec5032e14a80cb008e005c03c80e70e1a1d9452181cd0556134c26a800b10220b8c2c29075096e3cf2155c0e70e1a005c3b281cd052a049c42780cb008e01e45cd8a430db202cc007903f0556154c77089ff1e790a56023801700f2039c38687651486003c01840cb808e005c05984050db2039c6c8870d0eca073403c8b9b137218ac37e8127019612e46668295083e241c49d82a90aaa0b8e395872f074a3faa154c8cb221e245a14ac90117aa37b481c4289929e2d4447b4273972e24f20b8cd15211a39120adc171035d032614182bd010e1e340b387d50192056a00bc017128d083e891816903650826144894e83473fd44ac8760832319b414184bb0dce3d6c6028891111e183c30883230642283c4bd8a67167a15c40b38377198d005e0c883cd002e3fd475b893a8323005c4a441678f522adc3c58167010e34d203ac70d01a60e3c18440279a3e1ac200bc04700ea039c00b8959004e08244a286e3112206440d189248323064449140278ed21c341c3833d0eba279c364895513123b1a00bc017128d008e304842e802f01d40238525002e009c25d82730c8e083c4848919209e0a0c7ad86e70c1e1844448888f11360a544f6880712f61e7401181ed1a6a362c17980871fa909ce3718891032209cc0d1c6e3112e21f434084bb0c12223c533886913a61e840d1898084e71b8c44884bb05d5064649e860904e5009e4918927120224444ad86810546009c2d681908407098c688401780ea256403a8917008e2494101847d0dc6223c533897b112e21a443e893b128a1a0400b4203801e039c15441a383462694101401796721e844c081a3002d0aa638686a70062034c1c787630d8e086c2c2854c80eb003c073870d0dba01d43b4819f8eba290c87f41678f5e1e14043869882230c4c55d8d0502220bb203ac947008e01d449289170c3214943738891111e226c4f6880712f61e74483893b151e12ec6c58283057a0aec14a8f5b010e07b40cf860f02ce0bca139cb811209066636e865305521b445ba8fec80eb01d41c7800f04d20b8c03a838f04e6011c1b1892505be1c4c1a881990532251c48b88e10dc6224444b889b13da21f43ce8d8b160e322433786711019066603a838f04e60d441718363128e24ec48b88e11b9623d43718ddf1122225c44787f310fa25ec64b8d411c622b1c0cc8c4285c7251c03a838f04e60d44023800f06c6249416f86190e261b8c44b888f113621f4533879d05c60a64018893b122e23847fd847d097605bc3438c891b1e0e8420c80290bba203c35c867106690b8e03a838f04e60d44023800f06c62494371889b0f3a223c4bd88910fe627b449d8031122e23846e588f508fa362c5638687192e0aec0cb87b084e71b7400780e7008e1c3432980311536015c20981f30da209d417a41f38c2a06a41ca407585c6135426986d509721b7438680e70ec619fc023800f04d204240698b4303e62704425830f061209cc21e81e502d605c4188834710c60cfc03a892505ee0d4650f88e0867f1914329892505ef251c3718891112e226c4f6886f10fa1e7449d866511ea19c47ef891711c232246a0836d18850b8e36e870d01ce1d8c34f83ad0cfe011c007826901a63d442a685531096290417b855513121b5c1e9820105c609d46c442e38c8a3c8c492894709761b8c591889710fa24ec68588f500be333a007c70d01ce011c00780791c320944171804700f21a8436c86d11ae50b8e0178047001e01e435080e70e1a386412886d9005602cc1718b9b1fea0e2452080c10c9e17cc31e8607080a24ec19f892506a21eb448e435183fa252219fcfd9121a42fc77d8f8f1dfe229c60c8a6d159a230213ac35b1dc2082c2918430808324141b28914801f08b40238525001e010413a894d12a624a449f83f11f76368c33685ad0b6222a43c98873105e36d421642a19d862412144c609075e257213ac041008e003c4ac9004841f191c49e4017841e005a0b7c5b11b4d0106023800f01ce1c3470c85e9071231a44488a0f1f1e2522007c00f079a01044ac8c6d0976011c10486e3111e299c448889710d221f4116816f05d6274c3408b390f42083c230850682df31ac482404181ce003c02083cd097608b40b78919122a246c4ae86470c121a0444b888f10fa21a453389d316721e841508203841e33220b7c38d0e1a1da419e875d0d92080a020c047001e0f34020820904ea08b419f816f097625744478a671132217c44b886910fa191c30486811b322ce44e987a1041e141c717828882df011c00783cd097608244ae888f14ce225c434887d0c8e08b4304868113a61e84107816f0a0d0cfe25d822d1212)) (q (ReplayFast.packedGroup 6 0x60638483631a9a0a34727884b068601f406680d50b0213344ea82fd0e62152410e8c2b0cfa122423b82af0df213ba08ec55b162504462ab8b12805306943f287e70f0e00a426285ad080e140a073c32904ca1e541ce40cb8e9a1d3c09840c98e12336a046cfb116610186087810d0579011e007894a804f16844ed8d3a8047003c2d189471662252a007c027001e375c01140278046011c57c4023928e023403080270196008c064898f01ce0444304800f0e1a170c5f680470dce3d6c44882791dfe0a0c17584b309b61a0444384d51fda2e0c46b81871f5d0446304800f0e1a170c4c7803b17da011c336868105c6221c26d88db09660b145c1802104de062c86d90e503b5039e02382948193032c00780270046263c03080470301008e06580e7011a009c0648047006221c447f891100462462073c0c90e1a011c007808d0dba039c03080cb022230cc01840e7806230cc48840c980c20324065c08d00c2009c073870d001e170c0dc82df0bb2011c3368031023a032c1c38d830eba1d7c363867f093e15242aa8579167a3dc4454830710e6079433d8944819719b438980cb123212ec340895d1122283c4378c55167a297c03a867b04f603c41038332823b06e407380310dce0e6c0dc800f0b861c344488a0f167a340c52f855506223f245248d67130e04746d4875f0a9a0bac2a480cd060623dc249844914de18042fd81890162054208ec00f0b86080a073c1b90375009e030802701ce011c007876f122204460c888fe81cf009c03080c98cda301418c890680eb19d46dd402780c2039c03a847d001e1dbc02385d90a4a009c06489190cda1824323868112ba27844488409141e21bc59e8a5f085a19ec2b98571088a081c41440c980ea018402386e71122003c2ec876f08fa039c013889710d239dc16f8525128a256434080c91671009e493891112b619b4340895d1122225c507887d004d039e0308ab500ea0234030802d1f92359c007876f122e0f343738891141e2cf42b889ed14be03b444d879d111e25ec30a84bb0d3e1c3400785c30dba1d8c1b1847d0bb239dc3c487d901ce02240428cf102820e82073cdc715160b0203ac061011a00c43738891141e034c00785c30e1a297c59e83110aaa01d436a854c80c3023408e80e7008e0184104808d023a039c08841b9801e170c386838f01a6187410d86c70af21532088c061129e011c49584bb001e170c386811112ba0e1c4388d8311221d743af899b006227b436286c7093e15242aa85791dea13847b883f5060e07d471d4061808e24ac00785c30e1a149436e898f0eba00c478c838f00c1039e00785c30372099c0dc800f1efa0234353800f0b861c34073875d0af63df424f8fd305f22bea101c49f093242dc28e85fa837306e404681bb931e00c20dcc00f0b861c34073875d0af6049c7f589ab213904464a786810c8e182448e89e108160444151890c8223253c34086090c8e011c371889710d2247443e8203112224ac4f0852505be032630486230812102c25d886f106625f43f6882b1585018625d890d0dba186448e895f05060d9401886e71eb60424448888f1136183c30889ed0fe6201c4bd8a670f3a2bac56d8e371b16021c08880c90f0a1efc03081ba833320cc54082ba823b003c3b38948811b1c3400785c3011a0aa40238199023a0bd4494894d0372242c25d860911f20a0c44088a1050619b45038a5f1ce62394188891b04da0b141c483c883031c4c2ec818085eb023400785c30bb21c3415481990e26011c08e818107121d7436382950c8e2a5c175c66d001e170c3868a0f10de2cf47db842c85c724044778a2f1d590a5649381911211047602381990e1a003c2e1808d05520e343ae875f0d8e1b24127830706220474494894d097619b452f860911522284440887304f610b447c843d0d3615e42a4411d811a066400785c3071a1c343ae86c902390666386800f0b860234154804703320a54104895285531b743508758852b003c2e18f7d0d42099a0ccc08d001e170c386838d0eba2524073c6c7001e170c2bd8bbc811b251c0468047001e1d9c3b785d901ce060606582090bde12ec373888f14ce225c434887d1122283c3048c55050619b4323868111fe1ac44e98d1e823b19b408e40e7801e1d9c2e185d90ede011c04680e70e8e032c4ac86e31122223c5078c6d097625240c08c0f1e69060613c8880823b1b9c4488a0f001e170c60287150aaa0c4418040e781ce011c00785d90ede1d9c04680cb09763fd463689590dc6224444b888f141e21a45338917128a1a044e98d1f17f5039e0078767011a0e344a786470dce224444b886f10fa21a44c08195129e1a0432386091fea0ec2065c92b124e24444ad866d0dca1a04448889717f6283c4348fcd1a3d023600787670ede170c38685e9128e3fd44a48c05120e0c6448b4017828a2df2007c017001e213c0658047016601e4073870d011a07341b182951fda22bc7fa8917199a06040cc811d1f1e22b43ce890719a6232a0cccff5124a193c48b8ccd03022c9c408841f0552241a0c7c65115f902360658047115e023208ec90d06ca063a046c047002e02cc0658295001e213c48b84d503321d3c36c80e70e1a0b8c060808d155e04744a48907102a4132046c02d011a055c098801d01fe0fba14ac01701ce) (ReplayFast.packedGroup 6 0x77a083c08b00260b4405d806700e202740d1800b03aa0514207803104da10442028a9f02da0e2451f8c4b020e0baa0b6c08b03aa004c16880bb00ce01c404e81a300160514207803104da1044202834d153e05b43b4877305290bae4ac88488077004c168808b0176019c038809d0346002c1a68a9f054600840c590331a7209bc89186530366092c01d822b002606cc0178ff3162e015489186450caa249479184bb150a3d7a151c3fb086612c47708ff308e20baa092c02f092e06cc21990331dcd028e23c8598813b0b4403681491829022e05182d101163a4c0388f55028a13d4875809108ea0bd2045c2a3024a19541048645014601fc16880130116395c0488133029e02741488a9d05f324ec17c8929124225e45fe42f992760be449a8f5f0b4a210c5fe42f98dc6226442f888f14ce22444f689bf17fa101449b8eeb1bea2f1c2f34275961e3322104c00f0085022e09286550c8a028c03f82d10026022c0a28c1500da08242028274841304ac05280550caa191403f820921460fec21984a9096a11c4239846721760be41a682eb8e621b2c36683f2841304ac052812d0caa191403f800903460824175843309523b8423890bb05f324ec17c86e31122223c4f68a6705ee2ff449042f789760bdc27142f9925224d45fe885909810bae0d1800900fe0d6c55290bb05d60c4419042eb830e0a3c7d74209896a10cc55285fc8347061c147834d1f5d049615180a30026082401681451d2604940048ed2824b028c1688209028a305403680551d260a8c009802d1ca2049409590a305d6077c21b82a503160ab420283e9004212d4238847321760be436183090e6231b40d191171896249425d8a691f5642fa17cc20901460b440a28c152146004c151806d05d610dc1f4802d1ca2077c0c5802108e242ec25a84051d2604b450282951b22068a14ac95903c9082615180a300fe0b4400982fd182a02d414a814f029228141048031188e128c24a8091087600140ef81b30316078401083c5076610043af82f88413028c14a82a305a2004c136912303c2061c10442eba1460fec26d802104de0baa151c0a305a2004c329835d054600c4209829505fb019c04842a38ca60b440098f0b0146022c095814500163054208806d087210dc23780a589b6440c01040a385a2004c28e851705fa194c78580a3005a0d1c188834d0696136a051c01305a20bf4329835d0606028c05a80a50a3a148401884130546136c19f82b7038618fc369901a867f136c0488291153a1de41e842a385fa194c00982a3067d0d760d5826d03c10d2e03f808b00163d442088fa109a60c821a3c0a305fa194c05a82d100263c2c05282b705c600c4045812b00163d441e38411038618fa19fc413066b12c421a42a381460bf41818653016a0b440098f0b014a145c28e852107f611d40058291043601340248a9d05620d6c3298311066e0cd40f081ab05450cd603f826d064200c42a585510d962f6a181c5170146147403f82d1001e0c0c15b8311069a0c82181c5170a3a0c0c188834d001e01fc190c9490602229c536893117fa24ea181c2fd0ca6028c05a82d100263c2c05282e30606070c19083c686073d64018808b00163d4471e42fd85fa0b44290851d0146145c0528303066a1da400781a392923bac0d18946866b0f2c190c38b038e0242181c2fd001e145c28e852100fe0c441a6895904be22444478a0f14ce0c044a08bfd126d0c06775871885fb145c28e852100fe0be64ac89251276251c371888f14ce08ec4a542f79dd6155c49b42f58522406a175cc2105c700bc015826d03c228fc1e3429585a2004c60a8439086e0524237826789b631e40104209836600bc015829483cb312c42440b585a2004c549820903c20efc5f281e50dbe004c1688a93041207841de80b504da1b2480d82b3030e0e9c1df8be51d26079417180310122001c1338c351bed0b8e03f86c70d8a022c0058fa1080a256413ac947137e24920f2c2d11526004c10481e1077a305428e80b51d2609b436482b3030e0cdc188901b153a1b1436186c70dba252c13a80310116079400542758826082c31e867f094a2a8462589491dd617c2104c2d10d920acc0c38a93066e406c54e86c50d8e004c0e182751e2a305428e82090dba06ac31b8fa10016086c151c3990ef20f3a13ac2d10d920acc0c38a93029e05141d483c117ca09d40d9802f04a61b7c00785d10ebd09d616886c920360acc0c3814f028a2a4c1e082a306963d9c5f286dd035618cc31b803104ea12c425380230b9d0a8e00980a5054606ac31b8031096210e2151c1b3005e2da414ac41704f3001c048420985a22a4c19b86c9153a3c547498c150a3a1b7c007894704123bac0d1426785a2086c54983370d922a74009826d077e0ef40188be51d26305425889590a3a10d436f83f5001e3eec8328eeb0411086e0458203828a2f7a0f2c4111f41076e39584730c0902fe03982cf0a323d4c05f4191869a1dcc39641818ee21cb4395809b8b1e357a02cc91f11a604f404285d9030201644878aeb0f3620043fe85ad0b621f2c40b809b0bb62e445f940598e12234c09e834300fa160402c8731032206ec16686f911d205745c88055102e1f2404b41bb851a0ac472480730373089c010419180fa1c241a185810e62133423b851509dd))) (q (q (ReplayFast.packedGroup 6 0x162c1148818874b12d461443998b1613ca1c8cc870eee3374164870486171314677427584ea1b9a182c30b0d9e0c121b9c58917990db65e080a286bb3e7c27a435b9e7e31121a5cf310c7d0d1e23a82b520c613b42cc433f91a6247c3cd890e866b110434a866086431ddc28d846486070b1486e43018276038c1d142fd88ee27d217cc4750b390bde2888cac854b243c14182a485eb2d8c46542eb8166312a171c0b312710a8e15188d0855b24544648aeb12090a8e151891c854b083c4a1891f12ae234c23f890e852b0a5453942a392ae3f1c5388295916a1ff45368be91cdd09b657f8a6d116a37e2133c5af0fc5097e686800f0405094e1868307024e376210dc1af0c79083e6a68c25212108261b88912840712ec5e241e59d6a426c44441e18b8212cc2fd41d98e16162c1ac41d18e2a1c6422d80e31eb9071e5388371203e22d20e1c711155506ce4ba90910e75068e4798b73122905a61498634829b0fb480741459ffe0082098c93d144a250a092c9251262155c49d40fb9dd624dc4a0855712550376385872d0e560d142c840bb8c2220ca05ac329176d02c66b18e530996058a056cd6500e21c9c6af840109f102962d08d3a813b243c48288eb17ea2302045c14d089d010e0968106807700ec28b809d01760294010808b0086004c168865306ba14740568067043600c45ef80b50962104c10580b106220ea41e080dd1536129c36585a30eb6367a06ec0130086194c168835d015a019c10d80310076147404e85170d3e4202058c2d1015a019c0e340ad81760294010804305a2004c3298f0b016238d405640b187f6002a056c0bb014a008402182d10026194c785835d0116002c0b48203007602b402a80bb014a008400980430ca610d425485170a3a082c04e82d106ba1484309816916b2077c36384d315e618fc33f80b1055a070c1e383d107161de2058c03b0a2e027428e893b00860b443299123055e09641888ff50d6a21ec43c883d141e0bdc180892a813b02ec052802100860b4400986531e160d7401d820f013a019c005841107f610d2052c0430ca60bd2021c0bb0076145c28e852101160b440098115008610a421180b104ce008403380ad2066068c6bb80a481630d3416880b1153a441c70b82910016077c23580fa816319141a682d1015a02c413683c707060e2409240b180ce068c00580ad04120d3416881b3016205142e781d10f720abc0ec80dd0da61b543678131076a31720e8c1450c8a07441e38385024b251c371888f128a351c4db40b180ce068c00580ad003e0d34168803101b2111c0ef80b103a204941e341df8da61b541f941259c220d3416881d107a21da44c18398808704541a680bb0076145c28e852105a2004c021826f04da008404e8067015a068c005820f07f62c640b48435080a0fac092814512b21b7c36b870903c905163b4838b0795049615281de813b0d3404582d100262a745ef9107052205140b4800a808704541a680bb0076145c28e852101160b4400981e12246062c0c3802104a62a745ef8a931c2e027436986d505220514092800b18563e8420280430529094e891818705a2004c0f08115069a00ec05682e30365083e1a6851d084a107c770847108e61cc436586cd1c2e0fcc0b6c067001504564a4803b0a42256428e8115001e251c49d86e3111e278c26e8944822b0b4408a8055007614844ac851d0116145c5ef81331276251c371889910be3bac63885e282d30fec018840f0669049601d851d013a00bc1298251020e1d8a08ac03b0a2e148428e8959124a251c49d84bb0dc622444f690cd09c502ee04582d100da05245ef409d85a2004c10781e08077022c168801301762a7c0ea805500e204cc01d8169013a049408a833b04122da2092c169011607540a2801305a2194c1ae8030822b2da432a825e813b022c00982d10176019c0b681d5028a05a4092803b026601c402a809d153e002c20883eb07d20454151865505d50a8e04581d500260b4405d8067153e0274038803b02da05a40a28125001610441f583e9022a1f44018826d080a04cc02a8e5103be078425482ad054a28fc125830504be31b488b8c4b1276249425d89450bca3eac48741158676082408a8ee31ca105a617c816d00260b4404580bb00ce01c402a81d5013a2a7c151833b041205a413780210962112421d83f508ea04544a38959124a12e4542416985f2022c0098a9f05a202ec038833b0412019c04e81e1224605a4005818b1fda103c1f38fa100410be604e80130ca6104c21c84b100420bd60c5826f22450a8e017808b03aa05141688013054619545f283bb078a3d8c61042a38076022c0ea813300260b4405d807100aa2a7c12fc93b12b2097c15182f885d7191417c893b04be0a8e3718891111e0a8c4f68a6705ee24842808dfe84bf24a449a8f5f05ee169441d416d8076022c0ea813300260b4405d807100aa2a7c2d1816d188e19143298655041224ec12f82a3912222644f6885f05ee178c775892a82db022c0ea814500262a7c0834125830e19dc018403b811607540a2801305a202ec0338071013a2a7c1a681a3001600ec0b682a30042062c13791230ca60494083416d881e041e2e8800f0ba900ee00982d1011602ec0338071013a068c0058a9f007610440838043801e0cec79280430316) (ReplayFast.packedGroup 6 0x2cc2cb80670e16155417586d916d61d7412a8363071e00c434f8203023223cc49e827b0c121b045c38b9917ca232208cc20318a604645f285a5118d046602e897f08e221044f6813d0f9a1e7442d80970232307c2f383a1064e0c92238c91908df182413d8a46877302cc2cb80670aaa249419e8be70ee611e46588387077223c46258be51622231a1dcc0b30b2e019c4928773142a2f9c23c833d19620d8c1c383b9097a11bc4a188f30d1209ec625910d0e8111be05985970ee62f9c23c833d19620e1c625892508de024c05985550b2e019c3b98be708f20cf46588363070e11c445a873d084623f2238c4bd1d7511be49284bd0166165c0338773142a2f9c23c833d19620d8c1c383b908de22fc469827b0b52273a237c0b30b2e1dcc5f243b9927a24cc47b89510b521cf445a883d1aae0ee2235c5a9168103e6184895501f200820e1c5770385026604c8cc888d343c40a944678ab634945eb44658c16326a230c615035a30f431d444d80e6163427944458d06234a21dc031035e3da221bcbdb0af910ce38a8956870b0e14183442f8c760e543544429851e0a4400544258ee6282a0a2c2c51882136c0a241d5829e14740ea442384be17dc4c58c7e883f24b42b08938883316e449b44179212246457588cc881f1dbc1784217842e09c21f8c6cd09de13cc200807300410fbe4f1897b185a13f464243ed93b630ba1f5c51307310f967ab90ea879b247c0078912812b16bc04a885d14da0bea04ac5af012a22e452b4095918616bc48885570bc627cc3ee80951bf90f0e2c5872e84db1ce4120873c83f30b243bb87048223245c3f88906815f359430c8067015e1c1c36c87650dda26ec396872f002a11e45da8d9709ce13b46f380fd096e39b421940fd889a1d6c252875c815f03f405786c7137609b4088414d976a139c7bd41118d8e27c40fc40fd8d8626ec0fc80db859227c2057cd650c3202bc03980db005a054c07e40db8c3202bc0398111003e01ac6b284b70786002c06d82af1ffe089c00a872d1ca2053461340db8c3202bc03580730222007c25b83c30016390c06d8e5107da1bcc36b43c39aca00247b18189082e00541578433087213b437b872e81fb18640578073022201ac07e800b1ec60624157826d859207e630c8c3882232ed40108731020711dc27740fd80ce3fa4017861907fa103c2778bb501b60abc7ff8237078e30e206dc3fd0c32019c16482cd1c8610dc61386450dee12a4396866b0d020f945a481b2815f359403382b1056a057427984f51c862ed42ca83fd1b2e062437b800b01fa00b406d8f3680cf1c2c1a1828d07de1dc43b9876502060014088861904da019c268806b0562382c72186f70df2007c27a80af019e03f4017839680cf0fbc1e28103000a1dc403381f901ea0a341a1870b061a260c00d801f043a166474c41f9878a040c00283ef0ee20a341a1870b1c16007c00d859902f104461f787710eca0f14625810300ce0a341a1870b078609b41b181f9128624e446984c3079a044449643cd89a201ac15886f909e6155458943c582060fbc3b2807d081639d472f8cb9213d09b60818005051a0d0c385884b008a26a470541f9989600cc16f83c5040607e4497826d119107e610181f9118e1abc49043c5800a0a34268806b0562382c16686f9003e307427980c10aaa24ec57288b3117620c43ce83c511ba130c29543c59722232a0fccdf9116a22cc45c8a6d1062217c281850717aa06ee71785570982447c29585290902031c1ee8daf0fa5040e033828d0686040c74c81bb03f20ac45e0807683f306ec05981031d320a341a182cd03f22f0486541f99d362f041e241bb8376040c74c85150cfa0fbc033847708e635140fc8015079a1bdc21d43478a2a35120e4c4ef09e611dc32041bb82063a641f787650ee61dc4033828d06861c2c00f801b043a185c0dd8e4f061a0f1400a86f70df21bc406984cd1a8a0e5c7c2802f1ea203f2081c3ef0eca1dcc3b88067051a0d0c385840b1c1a040c5da85950c2e164c10c81f5002a0abc15a834700161be437884e707d63e1401683ed0391040e155816b0432040c03b8e0a87df0d0c385872f07e20fbc007840b8b0201f21f8c3430e161cb43978479051a001408180211a8601146cb41038036040c70543ef86861c2c396872f08f20a34706821d176a0084155810302d6382a033c28d06861c2c1678e3f055e0ac4059806d00ce0f1410c802107de1cb423c872e87df0a341a182cf0562019c1578e3f016601b41e2816b04321c2c3b9876517d60fae14680d9049a0e5c5a343c5851a0d0c38583c487d30c341e9c24d079f05ac5ee43cd851a0d0c38582af0562221474d8073078b3ddc72741f9851a0d0c38582cd1ec63ffc158806b00e6350c06c802b024e07e472743c38ee6245a1e0ca6d16c50efe6238b6883231bdc37c843a81ff1d9438382c903220d343768e8f077e146c07f43bf8eca1b6474e40ff877e0f2c0e680ff187d0efe1c583891c1e0f441118270877b01d43c443bb88ba138204dc7671032026c396437784f631521bac88f12f60674624837506ee0a0c53389cb0c4a204c3d943b399ca178a1d8cdfd0b722e521d7c5a509862c4a1d6c55707590a562d78294875b169458943a9897a2c94741414b86e209ec05a40b780de052c05b43a79cd6)) (q (ReplayFast.packedGroup 6 0x147c3808a7f05aa06da02cc01d0093027c03c86db001e01f43848ca318322abc1078eff20ba037c48288ff11d6235c8358b710d0622dc45d82650b5e31bc43e879d0bbd007604f800f00fa0074003809d01161dc40668429041e01644a580490182011405083110a7d0126007809f00fa02740458771003a0334003842909aa012414540a196e222cc40380a11786240446086af120902865e188fe80b31c2404f8079003a02740458771019a003c003842909aa20d4002807d00b21bd437c8883211e03d450485a3002a083c10580a1080a05544924059802a003c04f807d041e01e432783e7080a24940aa894304be01620aac2671275012600e84d5009230dc50440f78db6391a066c09d01161dc4064c00f013e01f45bd408b8e121cac3978229003a13545de809d013e01e436d800f00fa06dc4d3867d031e339c23b84730115028612f833e813b007426a809f00f2003c3848cf70ee61cbc5de89f5135611dc2398ce7142a022e4b78e030ba9007604f80790c9e027c03c86db1ea21c24045800f00fa007467b8bc121921b5c269800b0ee61cbc4fa8473069e2854526822508c207ec0bd81950142274401884052172037c04e40a1805a2f6c87d40778ee2380a00ec09f00f23d44045800f00fa1c2400e81b70ee201dc5e0873101ee152c2a884d31856002c7da84eb1fcd01de007809f00fa1c2400e81b70ee201e47a8808b1fce027c03c8651001e01f486486db0e121b5c0668fed03e606a43548f28803b022c04f80790db6003c03e8709003a01dc86480a102aa032200ec01d178216d2050c08b013e01e436d800f00fa1c2486480a10193002c269889e8143022c007809f00fa432403b801500f21c247e28f7b004202843978731056211dc23981908143027c03b870900f2022c007807d21923f147bd80210c9e1c2404f8079001e01f436d8615019211dc252820f124a24ec10880a1005a2f6c2a740cd801e00ac615854e8193027c03c80c908e61c94701800f013e01f41078015124a24ec1088ad504cd0326384809f00f2003c03e8615094a11ec107892512760844050802d092e153a050c6db13a21014133408b813e01e436d800f00fa1c24050873119ee0324045801d08962ebc03b800b085203340aac2cd12c10336007809f00f21b6c064808b0892112c005861513a2101438480a1094a1cc403e8cf7175e10a47e285470a8212e400e839302ae00c42f581ad043e19fc1be40c9813e2be2050c09f00f21b6c007846d0c9e022e0508b61154e022a050c49f0d5237c40158f510681027e04f8347019232ca04fc5150e12102c3b8858103fe0f14266800f09de05747d180cd01a633740aa85b3013e2f6461c409f82ba0f142c08709099a13bc7d18cdd013e0284205877101a607fc06681551cad16ce3848581099a13bc7d180d5032640a2205c00f081602cc5b2872f0a323db42f689d48b630b5c60442a9839a290c1548b78836309440d842778d122b4a12bc63111bd087e12b817b043e09da275c1a91e510db60db836d09d516b646d8a07124d11062208f6a8b3b144464587008b3723742dc88e88b1f38847b244eb8e5a2ebc275458d926612f4493457d9d8a24b22b5c1110aa7130c49843a98aae0ea22a2c5a91901014e029800a8a871d6c0978b6a8a7f0b3415845398b7224ca29bc5b9126114d64808fdb1531148e38786d90eda3a4207cc479099603e2280c14f0a3a18121a5c34b0c71028e39780a30e5912261aa848889fb07bc06144ed98a616bc00788fc82e705cc24d406d80da28ea275c72b19221cb2258c5c7096113a61648e8689cf1c1c3b28495839a12543ad44e5963e2d8a26fc2cf0fbd13761e583d1048e09c2258c5c90061129e7f884ee894b1dc439543bd902e229c78f8e7f0779128e146830c88ff1cec53c8aee83a7229c45087fd13c61d040e9447d943229c2238c5030a121694452442388ea13d2082c06f020a13ca1dcc2d513e10c9647e84d90423097c03385d9067e016462541bb8166165c04a87650772019c2aa8c4b040608448348423037624444918b13118906ee625832503762324559883913c6180c71241bb85be11c445a88b3117220f4536883110be2acc5118b050a06230c1ea845d037621444e744719bf20dc408c442391de22fc47986af11d9084616b8b770166165c04a87270eca0ee43858aaf0d92084220ac30d060e049c1cb421185ae19540098521082a00b401783971cae08441844415882a3942175c6891c4904664768b11118502565f2809505d604641dc80b30b2e019c3858555040611c423e88bf1186231c251847f0845128e13d8c6f1d0511fe059859700ce22fc13d855508fe128c1b186091db1128e05985970db21c2c0e68ae7092b12946b7810688ff23dc58888cc812b0bac08c83b90166165c033870b0aaa18643288c0905ae025423f8c0b039a3de434f810702521254149849b89ae3f1224ac5970e162d0c581861308221b5462e85991eda12265e0872c88ff0e3c1c680311f22290c250849700ae072c552843488fb0dec58988ec88e323cc58588c8812b02cc10182df20d20c9404a88f31612232204ac09514e222d445988b914da20c442f8d2f15ba06ec281432591e2244c4978edb118d0bae08c83b901662444491855517ca23141018b12823302cc62885a30772) (q (ReplayFast.packedGroup 6 0x324c2d1875d16d601dc76b40d783d604446e580d708c227ea06bc7fd0fea023c4a4811111ea245c28d876b0db2241c18980d719423a5c03b894481af04441be80d6811f044447a89170ed640040a38907151e023c3368a5f06b6229c7fd87fd0ca2444414b408f828e241c08888f5001e023c49841eb801e154a047c945136219b46368681011e0a8c0fe8443087e13f20a3c111001e24c46e5846118da297c6a888a68223146c3b586d91af21c0448b82cd11c204444a4814708c232bc4a241478222252428d86d91af2245c3b58701059a2384483831903d6380c4a241118ed6146c0a386d91af2003c383837d00ce080c12a8111039909560a3837d001e080c033851b0db235e423f8255173604462d1811088ff019c3b5851b0db235e438380fd09622dac03b86a688f30a3c24d446b8ed63de425881cc88c31dac38782a9180e12c2224c51b0caa425a112c2251e6511162ad84c308ce197477d4083898616ec041850685cf0b2c02440e982ea3e5a01fc5a50ab622444478899141e299c42f8719042a20c4261850701d2178c419852b021a00fc55b82e71f2910e62b28bfe886f3cbc4d0441d93ca1b9a209cae908172cac54340bb850a02ea08bc5bf022d0ffe3638f8087ef144450643e786de04d41d043e58eca0f1628a8b2687730b4c43f43b38a3e29fa1c9c5bd14410df63b586d90e0e167217ec7710b16144436386c309de1cbc17e872a86c30b2470d434f914e414a1a3c52107710cd619a890c86831464381433f8d7a187c15f43358aae2cf2192c6e71122283c2b890d703590aae258875c834b1f9c0d242a39d5a202c83342918cca199c3438685173d0a2e3b7850084cf1d943838db0849316bc1fb42478d7a204a0ebc12903ad088613d898c843f182419a40cf819e2d0a10dcfed2069036626683e480d7133c06c400b80d6002a067c0cf001501a6034800a81ab035400540d989a2002a022c04500150136026800a806700cc0054007800e0362002c00501b1024600280908423155c889420b8b7644920fdc9370b4a25020f2c0551bc9078e5f0895683bb238c48c88751211060e1e88183079505560aa8ccc83a712ec34e41ad897627e20d5c14f1cf506463838e8f08f21cb20c2cc8f160a178c2f083d5027e12043eb88210819060e123823682c71c1c0388e8f058e058c7a08bb481d303a407885e282f7156c235415d866e1ee469b823707a1055e18c89dc82ab328c3be411f8b5e20e44f6883d13c61a7442d8bbb177209b41d940d185aa034207bc38707950346290864f0e09032609785f2809f13347ab84ef09e63e8c2008640809301c408f40478caa00740248ff5009e0b5c16682d311ea09ec02382f71f2e15dc02a8cdd1f46252438881e4808f0074007804f059a23d416b88cb05a63fd41518085008e245a027c049144e0124064801d009e0284007893b1fea1b0c28a87050efa03442aa8aec81a3133427784f308023e8c1fe8641008a3374005826f002606140f140479716011a027c049009e1454382404f809e003c00e804901921df44dd8f63099a1b243778a93028a01ac2bf8a170015032602780490a220bdc7cb85770e0a1c0c36486c319b63e8c02280c91ffe3d8c67483ff001503260248f970aee3e8c7d282f70a22133466e80c90a9217d45ec40cd98ce400a064cba50926004c660404f803a252400e8679009203247cb817505ee015428883111fea013c3618cdb019a100434d40cd80920324288801d0cf23e5c0ba82f70aee3fd41888055009e1b0c7d18391020233740c1836105ae0884767404f93d6013c47a40c98622003c00e8ff5127602845518716814300744a4407d8092145403e409f8da62e247a8407d8092016432886db003a003c07b8dd10dfa0b4c03e86cb0efa0bdc04ecf970aee1cfa03ec6510db61bf400e800f1ba20b4c3be807d0cfe012432886db1ba20b4c00e80f700b2133400782f71f2e15dc02a8cdd1d0a15442a58ff50e22168c7da85c5086e083c77f81ab049210740e981dd177e05f452b88b50fea1ff414f809d20e101f60248dd105a6007432886db0dfa133400780a1013e00c403e863b0c7206a4208800b01a203242bb85c5094d032600786fd003a1df204fc4130c7a072c21c84b30ef901f636580f700b2027c03e40a18092194436d86fd1ba20b4c07b8059003a003c01781ab1e521b2c3be809f899a0bdc7cb857719ba338a03ec01d001e194436d86fd1ba20b4c3be40598a320b5c6e8404980f2012416b8b7680930164007807d003a01247fa809f1292028477f809d00ba079204fc09f11a10286488892d12021a0c1b5847e813f234c22288c11e1a230a04ec8ed1e0e23f478688ea809302743bb8048813b285403c405980f203dc28d8049801e252c299801d813e00744c4804901420d4c02c818b059a361415b82911b89016604f80790c9e00742c2809f00f21b6c4c480a106a60164384800f00fa15ec04e80c90dae39847e280490532083c49280cd02aa101479e84b7093200bc10d40cd864a250a064c6d3051e10a4208834a8143027400e857b0092032204ec049003a16142bd8989013e01e4007807d19ee1dcc4fa8223142a022c164901281170f441e481211c1d012600e857b0091016636a84d309aa4154155401d813e01e436d800f00fa1c2400e80590ee2) (ReplayFast.packedGroup 6 0x4863b982c9069a0f241e88121076e054a097c68300ca01444a540958d060194028813700ee255a032c1370db61a0c1d680950e2601940bf812f02721df41e28be515fa109c4964139825e1a0c09b809500ca19b40bf861905a621fc12f8289008e24e2097c67f075a04dc04a806503960b3416b800f02fe18643418139001e1b6c33f812f046a15545fb855b0a2a19b4478838d065209ec25c8d55111104be46388bf0cda169409742358d1e0ebc5d4825483970eb409b8065001e05fc04a86db0c321a0c33f887f04be3bac0e58235155e1bfc3a282670b4a095446341cb875a04dc33f800f012a05fc30c8683027319b409c81ca846b003c43f8eeb04be1b6c30c867f155e099c2d185a50ec6231c3478ba882ff019404a8137075a180c36d800f0cfe08d448a8aaf119224bc261808502fe23cc4dd8eeb167a229c3fe82450e1e0ab20bfc92f09861b6c1c64065812a04dc1d6867f00ca19b40bf8603122a003c291876d092624bc48383c5199a23cc49189ef119105fe0bf800f0b4105fe04a8065026e1a0c1d6867f02fe072e49c89130a461db42498907078a33344788eeb12424454463417f8c3204e6261828880cb025409b868300ca23a446f800f11ba156c2d2866d075e22f460c88d5025f09ec222406592760254336812f001e019409b8c19012a24c46278dcb08890196097800f0736025438981370db60eb400a81cb09b221fc28a82d905323fd449d81390cfe1a1c34282650ab615bc2b688c7114a019438b832b156e1ebc1b78ac1159e205a032c8a7115a1f243fe879d00ca0cac568413984ca025409b86db075a05fc16f870f0272003c33f8255118e1a1c342866d167a130c2d28467115a1114221879d050e0a14560896c84ab021409e8b3d114e22ac567885f198904e6007867f125e23243438685167a130c04288a7114222b43fe8a6d10361e741f3813904aa0d8c3b185a3077e1014286425589863c7c4cb828709350916536825a83970e6c097800f012a04dc36d8683075a19fc12f8eeb02fe1c3c0e582a5125e2324491838d167a021412a88a708f229b40d782450a110a960078eeb04be186433f82670b46123c2d28763118e229449083630d0e2b3c1de4267962619b414488c683971c3c017802b020e17a20bfc265120e2cf4456879d188904be04a839b0e2604dc30c8683075a180c336877d078a348c12f852105120b8c15240958cfe0eb409b86db129216845cd870702fe099c3b28515025e1bfc083802f09422f6c7ac8057092e18540d78235039603f421a80951ab6100a1c6c66d0cfe340c13d88a711521eec3fe8a6d10e6181c308865d0cbe2b1c31c8291080a320a144c5a517ae111423388a7050e0a1453688270a05019604287a9156e1f0c3d78d3f026a0a1c0328b5684b7141c6ca8ace83bb0b541a0417f8eca1bf209bc6810d060f3409b838d0db20eb43b286fd0a421a0c1e681370db20eb41c687650cfe2e6c37f87070a8601444d6817f0902233434183cd001e24cc33f8137071a099c1b18051135a096c776417f919a003c499826706c61b64212852305a63bfc47184e51c5504de34183cd00a226b400783ad0cfe1c4c2528681126604dc2918493120e0a244538a6d02fe2d8c466417f8d021a0c1e683ad026e1db4535413788d61a0c1e68051135a003c2528933026e0ebc46641378cda1a0c1e68051001e129436c83ad02fe04dc16b83410b1a31b4426417f8d060f3436c83ad1dda0b3c532413791c61a14343846b0d060f3402889ad001e129436c867f06522ac407388a7114222b41b187f510361e74528813b026e1ecc471800f1266077413d8b370e1e325c0bf8763088213242d18528894b26b42ad86811265126e3d584410faa031c297449980fe030402944938592445a240c06701fa041a23fc2c910fd09ae0ec826a877b099440b83bd07ce25aa0ecc6130c2a002a055c5110ee21c042c5870b03b20f0c055859c88d71a0448c425b84b62d8a230c8f1117e11265b38b6281172ed42658223011502fe2888d7880930b3c28c80bf00910f363408950875b193c52a438d8d02253a1c5c38b049a15342a8849d00610e2e069899c86fb0d340c182ae85e30b1c44a42ab8dba1dbc17882aa86b71ff4574431f8b4a16bc1e642a389862592135c71101661b6c72c41c3923e168c2d78915038609ac45a8683036509ae3fe85a30b5e24540e188ff0db6305c1678ae91185070e14680b30e220bdc26685771f2e070c7e2826b00890a5e059890684ab23b41d688f283fb268c4ca41eb8d1a437a0a3c007130d0446188831f060e241a06bc4c31b79023e3878ae70eb20e3425840518a361dac36c800f1262044447a808f01ae051c573890704fa1c046d584c305a6232c47080851c06251462b819d00a1051e33f80d7011e044428d876b0db2425c3808dab0c8a0b4c4658dcb11c2051c235894518da02140ce886b1579051e047876b0db2146c38082d311c204446e590970c8a19fc007893111ea1c3c3838907129219b418f8e03128a31b455e8865141e21bc62a871b0a4e198206bc08f071212c41c580310a361dac36c87010966417a055cf6d09f202ac0ed408f83d604446e5808f08c22514503844911c1023e007893101ae023c4a4870703d604446e5891711ea1dac36c8907151e03f418981b70aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec3738891141e27b400780fb05320e6c62887190e2a01d407640199122283c07d820305be0a0c0a7809103f61c5468a83230cea0064628409185be053c141889910be223c5338891141e03ec10180910e2a345419181708033006440f80e282e3141c33a801918b6207c0718922829f224450780fb071a1c640fd80919132217c4478a67112220c44f680fb040624dc473892b0122250207bc00f009a080c01d82c7029e14743b780f70dce05c4448888f0622136c507883114ce12d41c68f1d05160a0c2d1855510661c6449b88e712560dd413381ac82e3003c26e8183077a0f2c13b907b096217fa07bc33701ed05be37083510dd1013603882c70a2e0edc54e823709b6100427c855506221b9c026889081c727b4270828908c60fe2011c023011a252a069c90312020cd4482409199da05bc1ba8184809b283c38c8948804700ec0a7851d004604b40b8801f08aa12d406981ab0b4606041388091076e0132048c2c705320e6c373888f0122278c16f8337037e0f1c07183630e7a107a0dfc6e7111e278c49b8e0112ad038e37388911062283c4f680e281a704b40b884b508aa008c28e814f00760b1c14c839b0dc215542c484750dce224404889ed141e20c416f80d3086210140e280e38e321c5407180ed0691038e07181be81a70b7c3738891141e27b41cd864501a606fa071c20314261c540f28c1112423d74071852a83cb098450941bf92ae24b421980ed142504b63ba812c82e3147426d82370046053c163894b01a71b9c447889113da034c4988a671bfa01fc4a481e50171034e373888f13c638044904091911e278c4488a0f13da034c048807f017201540b8857d1bf224820b8c97b13c6074c0b889031bca24320b8cbb9050630b41bf84190f5e05c2069ca0f1272255c496890f0ac237a403a81ad1a2a0a0c1918289199d0246533897b190a37f448140238a3a053c011809109b6117c82585d900761b9c44789e301a608145dc894a81a7053c011851d037e00ec2ec904b0122136c22f80d3006212cc2fe85550dce224450789ed058e1c441168055169e2bc4495422d851a0adc05c8e9b1f4a0c32069c4db0212081414680d2840b1b9c44789e3112e21f44488a0f13da08b4486890f11ae240434881d3064a19343c9896b106e12bc8608204845b299c4bd89e3100e1494141822d190a0dfc1bc827512e908b61418a0f12ae24b412f866d00ea3d6c68a87150e2e0c2c30880f102cd06fe28e814f0046024426d845f058e00ac72b800d029e1474048904b0bb200ec4a582c709b609e411686e7111e25ec4f18891100e14940df8259050632141bc8975070209d651487ab07de1f54440865f05da0bcc071885484b308b4373888f13c6225c43e890d11ae24045dc81d3064a19343c98837095e2dc41b1873719520f1a0dfc6e7111e278c61681bf0e79008e3708022837f0d8c37388970f3209e41e388d71202096413a864d057206fa1a4c64d11b509e61c18e4d04860f1a130c6e7112227b419280ed81da3d7211bc3b71fa108161308788825b0d3401d82c7029e0df436783be812312d42bc85fc809b053c0388fd1046e0d240968279040a024402643b188521b5428b83b0877f1cb41dec3d1044613721dbc4290daa0ec60388b5e86fb053c01d82c70eea0df20dbc0790a221dc40db4285850a1dea1d6c15311e507164a9892b12ae10640e2438d920224346f4890287132b3446541d589da23ca0d9c02b082904ae11a80b3036500466878010802f004c168814f03aa395c096812b086e09bc00b40f9867a1b0c3648ec701f21cb21acc6e71cca224206ec6c30d921dd419e80dd01f21cba17ec2fd1d62061c03542fd80e23ac40c5820485f70b143dc42f980423cbc51942f19e5e008420083fe820b13d408282f8831f1b6c0c742ab8dba1dbc15582e30d3e3c62171c75b0eb20e2425842a58ac22492109c2130fc234b2064cbdb01910a5e88e8c2c85130f6466f4277803e006c2cf426787b614a46478457090e096e1fc8c950819095e1fe8e8909e9063e3be818e84a73fb43888cfb0435034e38880d31331094625585a70bc108de28b82f08423283c73e41f994222f5a0e1c5ab042105764a5868302ba3064090864f1296070c11a81f9124908d639c82350e7507e645a8a6d03c714dc58688ca8387252c0f180b3120e083c0d988b5117629b43ce81c3063212120f1c91d11a2078c39d8085116a0ec43fe893715d60a5a0aec9451296048448b868911c219241b8819d0e7609dc45a86bd17c504864a582c90242146c3bb82a703f235e403c86c31c36080c0ae8925120e14dc4a589490506191461688b51166219c5078831126225140b885610a561a245e78465018a1e12090c94b04a6193c03c825105920d343b98e1b068e048411b86cf04ab12240514237869a0df41578469005608da129d081059210943b98e1a84a3312c7fa80fb14b225220fcc51b03f109163cf8738838701e40e182fa846b16e410440d9859e01e406c807114c6358a0f0c06909e5057628d8a390d920b245d58d37066e057474d82ff09460e140a780f51c6600c42bb81e083970c1c129841504a218ea0dbcb6500f10606017802b0bad05fe1b88a011a05054e12b893c8273162c3b886c305fa0ffc1ac81b6826f162c3b886c307fe0f0c0c084771abd) (ReplayFast.packedGroup 6 0x1b2436380e881631b644a58a731166283c45a883d020602d403280a1189603ec7818f110e322ac4188832b065a02c44788921059e33ca058c0b50db2019405780a11166283c07d87190622241c101883118961b0c364852b0a52030422d8309049a0e5c08480b1147a031a058c0b50142019407d8203116a29b445986d912961b6c1438087106608ec05889268207232c36c80b5015e252c07bc917052a24ea074cd6500e2041467c40b189861b6405080b51896252c05888451166186c28640b189861b6405080b51896252c36186c9141e20c438c852b062203046df8309116a0d8c3fe8a6d026d02be05780e90db2252c05080b50206130c13d8c4b139d02be0818065016a1b644a586db098623d40578c7d016203dc6558b6302421a2428c88cc81ef02d436c80a11896252c36d86c30d9221145368831116a424c09883371ee902c647a80650db21b6c0578c7d016a130c1cd80a11896252c07d80b115fe29b409440b18db61b6405a806511ea028407d80af18fa130c1cd894b0d921a2449e8927023e138c02a80b105fe0cdc12440af816a019436c82c90142312c4a586db0e7222d453680af12822d8c46881150a4203dc0ae412180ca0b2446580f78d921b1c72990ad00e2108c69840af8db20284032894b016a312c39c88b514da22cc26186c90d8e02bc0588d6500e214641ae8cf88163283c07d8b3c815f1b6405080b5189631d2032c0650506241c0338dca80cb1b6405080b51896252c36d80650c5222d405782030f761b644a580b50142080c62586db0c5222cc41888b514da02c449e8933124e24642ab8267075102c636c894b016a028462586db0c5222e442f88b514da20f4306860b12760494492823b095a2c140438002815f019436c80a1016a312c4a586db0c5222d43fe80f700ce02c4057841681631b0c36486c7016102be05a86c90d8e02ba058c515015a0b3c05840f780ca1b644a58c670db2028405a8c4b12961b6c31488b501ee1eec26c88bb0f3a1ff43fa88b3024224f44798915034604e45cc86fb010e1efc6f08783166e0a7c1938062824323d43dd87fd0fea1b6405a80a118961b6c0908945027329b43fe860d0c161e14043813785861432090cb9909b220c415d82bd02ca0224043812118aa2462090c7bf1bc2037455b8063053a0a7c1898121126615646758529018e0f846314121932a1e0a07bc62911761e7445c885f116a1ff43fa812d0986131c262892f1266244c1048ea5158a2e3434481a109fe378406e84ab0f0a2adc7048459092103761938c7a80cb1b6405080b51896252c36d877301ee0194090812f0e8222d43fe886701ba080a096c4c311e104863b9836081bb251453e851905aa3bc4382865511c1019607b80b500ca037207bc7730db2252c1b1837901f2241a06ec6d9014202d4625894b1e121b6c63640b581421b644a586db016a080c07b812f18da0c8409087b70b5a04dc43490af190e191406e8f090a722af42cd40dd825a03dc36c894b06c60de406e8906824302d407b83210db204846e54137812631b43de87dd03c504b60748137025a028405a82030c6223d209bc0f706422382096c0f7016a1b64088412990a6229c45a852b0a5230b40e841118642057207bc0b5124a03dc081c0a1126103ae07587fd006903de36c894b18ce245c36c894b014203dc4a485370ac23fd478840f781ee1b644a580e9014202d436d86890e7622d41018c6d1b9903de36c894b014202d410186db00ce241c0978c6d050616e478440e98db62512071c945122e238437d88f4816b144405086d912961b6c36380e301d214dc48b862906e222cc507810311ea03dc13d855509e6015405a89488207040c07186d90db6252c05085370c5222d43fe891706e2144436386c5089a04442798cf91196021457582c1120e065417883fd001606245ae411181c61b64074894b014214dc48b855512921b6467a894a8207038c36c80e91296028429b891707fe155467a894881ef23d4558894881db1b1c7978103004103a609b813881c7038c16988e101c60b2436d88f505aa232c042894504f6028436c894b033a0afc3fe88b505d624c2071c6db0db2252c050853718da04bc28887770e0a191452b88b510ce0c847d640a18db601e436186c90d8e1b1405080e305ee3e5c2888fa319b603a40e48229044e08741838f97008e06c45ae902681d31b6c03c86c301423e5c0718fa30a220bdc07483910db61b640238c3881b30a5445f40cd863e2452050c0a10db2252c36d801d00f224ec2d78a571166283c45a87f50cf23fd402380650a2a1b0c027801f0d921b1c06c88f51fce03345a0871704f63dc42aa84ef09e60e2c0ba83fd00aa337402282d503ea1c1408883b5045605f414f40d98db2252c36d801d00f216bc7fa85150d86013c00f86c90d8e03644658295122e0b2426d8b4115260abc2aa818909de0ff400540af815e14541a98d5f176a28ca057c515015d038e2bb807881a73d843b040919e5e143c1f8404d801e0d34383876904a9008e0948304803300ec1638023001e013400c834d025a1c1c3b480a30e5a05241de40198046013401d82c7012603dc373889910be22444188a0f001e03ec1cd80190122034c19b828d12ee0e1c38780c1060e038c1e381330bc6248c697892e81c7090c10b4091801e)) (q (ReplayFast.packedGroup 6 0xcdc14682b505620b140c640978b2a041a040c1350102025a094c06b1f2604a2067c6dd0ede1b3c067840f186609a20bfc88f12f62ba20b9c06b142e04a208ac03b00db145c036811482e318343c5416d911e299c44b887d097e120c5d88bfa8293000c4a441418b46312c3888f57034d04fe26684b90dce223c53385030a1202140b6412980d604a2095cf790961049607e8148821f21fc09283c480c3226c3ce888f12f60dbc030839e821b1ab40f5810b873a043c1d140d182820e8a067c6c90d9e0b8a05cc43f0abe14a2049cb631185016e48b805112961a0c0bf40538be617ac18240038e26136400180510a36014c47a84d90006014404980b9120e3134459805a81731c4c26c800300a2146c02980930642404a049c0030a36014426c87130166014c04988f500060144498856112962c2446540938006024c3bb851b006a3192049c71309b2000c028851b00a602cc4988561157e22844f1805b929604bc0954053806a28140ae40038346000c0db800f126212f449d8569167a229c455883d14da217c0678521059e2ff427185e300fe015409980b88007014c0db800f126224ec0d180d1012623d425e85690006229c45088ab107a29b440d885f09c637d45118bfd0a56178c1ea81e3021a1eec6b581db04fe318a001c5691562251425e8569000627b450788310422138433980750a520f5c6674003897a15a4422885b0006138c41e88a7177619cc3d240038ad2216c2f1884517fa0434647840900be016c3d2813f065e1f5c001860d0f09034647a88cb00a6068c0db800f126212f449d85691aae20e4533846f2161014e0db8053001e24ec067c569167a032e45380a794da0482029c1b7014e00d45578052814f1db40684053834624ec0db864f0a42003c49884bd0ad200d406586d10da618543098b3d114e2284455883d1036217c5788df50a56130402a83f5018212a40538052819733340b981a3127606dc3278c190216003c49884bd0ad2136401a871302e21a7c3508031035e0d2c20880cf1e26430c86288a110362cec2958133019506be0db8713006a1364085864f199a05cc0b8869f0d4200c40d1893b1832003c49884bd0ad2135c0c986d7218643146d988a7114218fc536881b080a2cec282852b026601fc065c0c1019505c600781710c7606bc6d98eb882e7068c49d81b70c9e30642b480350d961c3c3a18639218a10144538a6d191d042e0db800f126212f449d856909b200d466687450e9e193c55781a3021618f431d8b3d080a104436886d30c2a229c450883d14da206c271841b0a56015424c410b82e63e72001c4bd0ad237a459d88a7114222ac41e881b10be138c27085290a56094422e803707ae042c1fc8003103a1f3c3d781db0d0e07a459941e3991e1aec26041db806e038406341d7825e09120dbc93b1296068c2b48b3e81c701444a589490ee200d403b851b0b0e1c0432a81b707660b5407141b79292036e028894b036e036c1b1871f2105036e28d80350b0e19540db80db11c107362dc894a81b701dc28d803501b625146e5814a836f014403b8771006a146c38085870caa06dc498894b05b2019c0e6890683a3246446c82830295073663684c30b7232020e4c40b1909071616980350a2a292a0adc24b02b505c60b887630ebe00d43c041bf8fd625aa0d8c00f0ef906b6081893c8357040c46f41a58f1e0692081c5af0b4a040a0d1c93b01da16bc4a541238e1e0aa2076c00f189d02a639087250b160404114802103b611cc2fd812308ee13bc267806b01da02a47c38e8f1d7902a62fd812302020084145807101520d5c1d2808f137230d2083c593176a16043858f6d1b0e05a205ec6d109e501b600982cb00da0b9a021cc470086041c09180bc81471cb45e080a2822302fc08841a18efa0f120c2c035155d060e1468d9c82e300bc0158106828f1a1c22040658e0e003c032835f060e075c0a3416d918e1694464416b8ee631da0a7c8250f65053601a8494829707f477840ad806a145474e83b10159052601a805109ce1d9408d8ed70a8504e62008e04826f05340354131851e185436b4129801613ca092c77305b1048617a893081b30364476411f919202140d1411b806a041c01890610399045603882cb1eaa43aa084c61316b104164018e6e81ef24ec48b80f7075e040e4a580fb801e24c207cc9d70e5a164c4fa40af8c8e02bc304868909161ce445a88b310ce21bc3108487085902be3238a2d14ae13ec32380af146e046c4b58689085a19ec5b787170e2a03c410384590f1102be304868901f222dc5b88233047202bc5aa40f98d1221f443486b304622b7a075c0d504a503a60c382fa816b163c4a240b18a2e13e2057cd2910f10286298852d099215743d440658ed20e1c07c403580ca252405780b501421b644a586db016224bc49e891509860dc401a80e901d623ca01ac6d9014202d46258065015e252c058891514e222cc4188a0f116a1ff449784c30db624f408186c30d921b1c36280fb0b2e3c4401a882d0e3214ac29485210cd623cc18880c1087a0b3c26f8309049a0c3454982af072e08640b5816d221200841fd842107e502c605789170db2252c53988b3141e02c407481050ab62ac447a410581d2040c28c86d90142252c36388f115622d6c0a540e98206146403280b50142) (q (ReplayFast.packedGroup 6 0x14e0298916809f011c00a829900a600d402780b31262019c0668911038e06ba033c047009e06ec49281ff0291013e02981c5122d011e00a803501c6016c0018777008e24941698d20808f011c00a8299009e14440338711013a32b2033c9310986008c00a8051129609ec63687bb116a14dc52b404f81c6000c011801504f602cc10185ac808f0054071800300b600d46938924802b014c48b801511ea038c3898051006a044200ac053122e04bc01a80ab1296005400e8067126223cc7128347116a0f0445f4015815623d400a804f008e24c200ac949034602ac4a58a571166283c01b82c9006a02f400a8702806f000c0598037124100564a481a301561914097894b14ae22d405e88b710fa29b485680150cda013c33c88cb0d6224c40ba88770a1502f64a480030a2a2492055c0230e1e1db41c3814c80fb06fc0f84053804625141cd80531296003c498805100fa02ac4a480350cda24ec4588cd701ee21944658ef10a2a3a7c47040ab80a2008c01a806709ce1d941b18dcb0296270c470407d80a6252c028800f004600d44a289250006252403384e706c631b46278dcb1db1014e02980231289014e0298949003a24c401180e306e23f0445984c306ee019c47a40538cda0dc45b888b3141e22d443380030046014c341807d016624844938fdb0e2a1c5c62f8bcf0aea15941958287155901f61cd837116e222cc507897300a6008c01a89cd137623d2029c8b3141e000c1b8873500461c5438b80f10656014c0598bef12423f6c2ba85630886317c14287a880a722cc5078973073623d428a8645006a1c0c1668735004630e2027c12f129219b40bd894a806f2fc44914023809e00dc335802305be19b44a480e3003a1c2c5f387310e5a23d449885550eca24ec4a585a90986059448b404f806e19b44a4870b0cd603847b685930e561d944a5812f003a24c4071805317ce24ec2d4873911761e74188891706e2121201bc0e1006e0f9401b801d126201f4011805301c20b7c01a894b1896043c32781dd11ea130c48b816500fa00dc00e8c4b025e252c39c88b512621c2c01180e10aaa07040ff811f098623d413d87bb0c0e319c4a5812f0046014c07080350c9e28d40ca83950c7e10bc208802b0bd6261c0f08225039500de03e802300a603844a481a30a2a193c01b800f0e221334027894b02aa064c00f801b03ae005467f82570aaa03aa01bc0e1078a01f44a481a3006e1db44a588b103ad00de49880e100fa25240d1802309b20b7c49d81e90ab6335c26188a71142205423387f5103623d4295827b0f76245c194853d006e3b02053c4cd006a14647fc81dc80fb193c03e893100a2252c070812f01c6008c01a83f703ca245a03ec0e1006a02ac0288711099a15dc7cb8193043603ac33c85c10c260f8c0ba89d080470384033828d129201f4288866d004624c41358cac8047019c01a80e100fa02fc028894b014e295c4598a0f0a4a014c28889490c9e075c38b8555062204a430a8917017a06040648bdb085e00c40ad8022817b019c4a4803501c201f405f80511296029c52b805306e2075c2aa88bb0f3a22dc43e812f1ff61ad41d084a9026607ea053c07d00a2073203ec0e108fe019c07081a11276019c0078931129230643368cd7108a048202ccb631179014e0708035137603841dc80e1078a029c028894b01c204bc03e8235116621bc50785110232252402c866d167a1c5c2aa831100a6181c36586d3017a3374787830c80a7029c028894b01c204bc03e82351166283c08c89490cda1c5c1888651006a014c36686d500d6072c0d481f7085d014e053805112960384097807d046a22cc5078119129219b438b8311167a155445a8a6d0ffa24c428880590ca200d42798cdd098616e4029802d005627442178405032a14340fe808515c5014e3288035023a00bc029411d8ca20eac01840a7823206c4070805902322524498866d03d2229c53680a711e62d8c45f40a781c2016408c8949126219b40f4811d032a229c53681a30ca200d413d84c30f76181c31f8405014e143208ec949126219b40f488a70346048c49888ed025a23cc08e88be82471ff474680a7814e384a08cc0e100b200d40558119023f1d944a5812f003a08d445a87fd014e047a08cc3c501c32494001894901c6019c38580e116961d9409185a303b606ec2d8872f062204645c988f28233000c4a48067016624c42ab81191262155c25e8b131195076e0708925000625243b28b4b00ce333401a82d918b10386492800312921c2c07180b301c21dcc19e80a281c3245c49280031292252c03380b3126212f416f80e10aae16a40b288f481c3249400180e3127500de070803702be0f843c587850fa61efc0ed806306de307a0e3c9110aae24520d7caaf0231059613d8a71038e11f459788b5116605943fa88310a5614a401e811307c21e2c3e981db035e031a0fecd7d1a560afa0bdc17b127507ee28885fc83c301ac28c81e083d7251432488e083d32f5c38b88f3065224520f2ce251166283c4b988f4838315540ff8067078a252c6338c6d1296397447a41b78d0e2c52077cce10bc62adc07781af864e0a7201cc03905c1069e32681c0833f01c480b418d85021e2a09ac7070ed238e436e819e80cb1c2c19e8769070e3b1c3968bb50b26165410e8064820f) (ReplayFast.packedGroup 6 0x3e3b4800e80f71da403d40e78a4a1662002c5250009001e292800681c7149422840e18a4a114a06fc551126103762a4893081b7153449840d581aa24c206cc57f1261035e2c189308197160449840c9889624c205fc5c5126102f62e08930817315ec49840b78aee24c2059c4cd126102b6384893081571c4449840a98aae078a053c0a91cd5005e28b801681171c8c04540a384523e2a050ca610045027628782f8813312f405c4097870a06ca04ac01f183901ee1a6819080f31da40b140778a1e0dca033c513016d017614980968007000c7f1405b80060d42029c0030d25014600182da809f000c16e40498006246a023c0030efd010e0018778806b000c47c40298006233a011c003128d00760018958802b24f44a7855b21b100460098042801f1c1c07c4003802200a400e80030caa003c07f8022801f007401480030caa004401a8023068e23d439a825f001e013c492400f802a241c1418046800700443b680490022124c00a89070506014439a803504be000c00789491be60b4c023404994d60042007c0490e6a097c00884930eda0144007800312921c1c0518311124a1a8c465404f8e0e00443b6837b11950126008849311e9011e02880110b4606ac09a8a070359000e00a89070006068c46288ef009e2bfa014c01d0052008c0088015120e01dc19c84e901bd00a6008803500460d1c06d8c6d00f2312c101894b002a3204483402380a6252200ec01d0022005401182a7078a21fc3b682d305923f9a011c5150022008c16982c90052003c498805109860eb2014c0110a2a008c00a82c91dfe0b4c4838b2d1295008e00880350e021ddc49d401d8206004400a8907003a3a844a583790e7a22cc5078011006a07740b589490a323a842ec80150caa3f9c11b807b06222774498401d8bb2004400a8907006a00a400e8773078a011c1b183790045011e4988015120e0a0c22488ca805314540088015120e2524014800f12621bb42ad80cb111900a600a89071296104c465402389ce252a008c015120e00d4023805b0092008c0da802911da033404a88c3010a004448889c3052e252c00789310eca2ff44a4804f989a2112008c0850d462c4402e856706360c7400880988053013c00a890706ca019c3fe8c490052252c00789310986012477f809d0f76187c4a2409d80b6040c423404f802a241c1b2804f00ce1ff462481950fea0c4c0118651013a0b5c4b18b9c813b00a44a580230ca20054483836500ce1ff46248195001e24c4261805b14da012477f803508e210146ed863e80cf016c0248015120e011c014894b001e24c4027831306ca3bfc01a8809102e214c45382ed06d203741ce826304ba27744a487650e0e03f408d81030986150c33f81e7088207bc621855900ce33c420387b4812b0614011402980b6013c00a890706260d9401181b500923bfc0818a87039222d445988bb0112021c5978807189a1e7411e82ed1292058400e8931098629b4014404f80920054483836500463bfc02d8035009e252c0078aaf08c1013e024802300b600d455780d88047008c0274029933e00a2011c917009223d400a89070626008c43a88e08047008c00a8907012a205462683e51291008e4a280231292027448b4095812a02844a44095809e003c04a89308143013c0078049008e00543b2870706d902560018095122102760248015120e430c4304095802a241c1b2804900b6000c2ad88ef01ce236a033c0c30139013e00a8907008e037c024c04f00ce02b40244067806a013c0338e9d18da016c00a890700f224c44928003097a25243b285451295013e0338945009e24c40508003129204bc25e806718da0054483803505061eec45a809513fe1d944ba894a812b013c04a8930809f019c0238035067600744dd804e814314940338047002a00d404a89bb118a080c6288534812b0054483828300ce31b404a88d9117a0d9406b4095802a2a3c00a89070506019c02d89950ff61ffc5078869012a25242ad87e903a102566368713012a07ac55e40599836245a027c05b002a2524027800f1262156c1a7805b002a241c3fe8a6d082e01645b190c71185013e02381a3129600541078c0d009d01260388519059e00d41a08047009200541d8842b1ac60acc7a184f8813b02842ac852c80cf019c007801d013a011c0c7815c813b019c023800f003a0682033cc19002a016c081856a80b7011c49d40238c32008a023c04701c6014e0018924809f005448382831c56330c6424047809e00d44dd8046809f038c028894b009e21fc48b8015120e0c641b588e104ca25141ce8d471949013e0288015009e0b3c48380e31296245c4708eb311960d6c40b404f80a20054809404781c6016c47a4023802a00d438387650249005602381a300a6013c01180ab1296295c45a8867002a00de49e91192055005602380671292014c055894b0346295c4598a0f002a300404e85550ada156c49880671292008c02380530156252c0d18a571166283c00a8673006e22d43fe804f04f631b433c88e10f76029c26384c5119602143d482bf032e1e2a04ec04700ce252402980ab1296068c59f406780a6013c023801504f6008c01a801d03fe1dcc5a5871f025e24c42aa894b18960d8c3a088b5117220f43fe8a6d10be130c5cc90af1e12054c63b81e31fb5)))) (q (q (ReplayFast.packedGroup 6 0x197c44886110cb221bc148403d8e0e1d9c244804480531c1c3b380290151000e001802280730a8449e4003807a014c07d8001122e24ec49286e7097a155c448888f1132226c5918807106221bc05d897b10be1e740e1825100962a3c4838059189200e41418c55193a000c3c38785062a25ac0818aad0d0e07b4332404b81f6155c25e8b2300aa1c1c1a1828d1bd603fc0608a5a807b014c383876709120114483809b0cd603ec02e84bd122e2a3c14186e71b362244447889b13da201c418886f017632744bd879d174e2b840018311062e0c543978555021e00e4556852f05d200f2001c283000621d417780c50349011604d87670e0e03ec1a1828d0e5e164410e804b1c9e128c1c7800500890176000892480b304ec18b839e80af159c1dd40418dce22443f9827b197602ec4478a670416226c3ce897b112e21f4437883113da2b140208de1010e19bc21f80990abe363433285b7047e08bc35a4053804601263738047911e278c0174031817e00c201ec03d02260a42020c6e711361e744478a6712f622443f9827b041602ec64e8de102cd00be48b8a83129500a636e8fd70d3e023a009c27f0319000e1b38d1a8003008c00084d90026000c07d88f5005e1b9c44887f311361e7444c885f111e299c48b893b120e169401484c304fa2aec1898b0106160a740af8bb30f0a1efc031813d159603ba017c023005e000407d84c3000623d401ac6e7112231b4639402f8026000c373888f14ce000407d84c3005e140c47a893b17fa226442f897b11220b7c30c89170052130c4188dcb158e021c05d8c9d104e1e2c29887d3018d00be00980ed000100a609d855d151900064a58001002600a40118cfd07d900a601180010dce223c4f1802919aa37e2014c6e7111e278c44888070002032c0568013000630bc2d181d5019a42d406d836b164100064a58023005e004c373888f13c637e401486e7111e278c6fc8e2504821cdc533889110620b7c261869d144a130c08b8001006900a64f18e250e6e00a201ac44301c900be009802f0dce223c4f1862c805f032c3858003025a0d147b68401028100a653889148027004c2c58819074e143c05184f9080219f2009c023129600a4289858b0026011c016c9db1c01004e00188f500521c2c01686d109721b1c36a80b300d6380445a88b30ffa1e5c3728645003a016c13d81a903e6004c2178c6700560af40cc807f0cb6093c0338005061d00b638580290a26162c1f580f709de01bc7b6810107fa374c113821d130e01a43738097082a03f4447802f13c62b5c5d281210c5100a6001802d0092014c4a5803504f60414014402d8a1e000c0a5858b015a02cc277839919ba037a001c0031abe164c058800306860c44011805701f600b4039805900821b9c4478a6700b901ce48a86e7161e024a02cc93b0dce226c3ce8059073d01761b2803280af000c1a1820f0622008c01686e7111e278c4bd82ad148a247c51588d2808f02cc07c84f2805b000c6af859306aa0d4c200850f013a12d40b980b31a7a0024392847b01c21274016815100ed00ce5b188c08007008c02380fb0e0e39ac00180710a2e0ec408a8e9502fa015c2aa8bb5026e08040c484f507fa00cc49d805b0dd6224444b889b122e23847fd88310f321e742618a5b0b4a06f41808529032e2ab202bc3b100e202c439880eb0cf9000e02b80470e0e008c09780e3176a164c02e80030d9210a41fe807303be0424202801d0dd6225c447886912f62ce420b407380e603ea071c12f0e62038c27b412f8daa04bc03540e388020ff4099867c80af011c7358057026e164c02a8023027e1c1c07d86dd03b204c429d800b051a01cc0954057808e1c1c39880471cd60154011805700b62cd2039c0e3093a127c8804057808e39ac01180fb0292194c03986d5085204ac02b846d01c5052602a813f803a2cd2039c6dd03b2194c29d806b027e06a46094047804601cc1d8819f1d2a3a6c02380cb02923d144a5414986c6393c10741338852000a039c04700e604cc065855500460174373820f111e278c4bd8df9055a247c1d788d2808f01cc09980470e5e1ccc36686cf178213dc15a84010371037e06f8cb901b504ce2c5850f025213cc27c86cd1ef6100457a40fd8e1607d40b48097000901ce01186e700e603f444789e30292032a07ec88f13c603f41078b71129503f6385812c80e701cc2c5850f01f2052c01140f9815a02cc07e80f909dd01ce011870b0b16143c094807302660274059814b8dce223c4f181499c02252a099c0090852007c0c481f502d2025c20a8005005e02cc2278ad701ba00742d18fbf1295000e15a8189000501762c98bb500ba04ca001c003056904ce14690370007062c001412f856a0ac40c3804e825b011c39740b180e21004058409b8e0e026a080c67d00422ed427981010e6104ae1fe8108824b10a47c1800a82471b547c1806a8243168c06e411f93c6074c5dc896a823b1f1c1e4411b84de08a486d41198e0e0aaa08bc4c31c4a09b408b848d097e053a088cb6301f5043e2aa8d9301710116003804480fb08e403e41038ce219bc55b40ff87a6128a07ec0dd2112037a07cccb9174a425406d40f78a2e28ca054c7670dba04ac3ae40a78b4a02a2051c0a71efd022e2c5808a8037006c05140eb803e05e2057c66d015d) (ReplayFast.packedGroup 6 0x223c4a28e551295004e00986e2801b016403a4005803600f4002807b124a15845a64005800a007c000803b00da016a002c07b0cda009c336807b003e014c000803b00da1b943b08891112e1554507879900ae1c5c366806b062201dc0be8e9b00be0c1c7fd88e11f4a049c0d38005001a019a03dc0fb00a60122013c2a50ec1007e01e8b4d1ede007c013805b0dca2244507803d006d007e00f8000801f048c0074079824a003a03bce95001d01d6083800e80e703a400740718262003a037c183001d01b617e800e80d30bec007406592ee003a005c00b001d018e04f800e80c31134007405f8946003a02ec145001d0166181800e804b009419940579d56003a028c051001d012e7b9800e8087310400740418f72003a01fc2b1001d00ee146800e80730cdc00740358312003a019c187001d00c6162800e805319b415280d2804f003c029806c803f003c05580710166145c87584f501ae03641fe8021206e062406a8094803302f4018400180360004373804311210006013800101f6005e37380159122283c1528b3c8003003c0128001004e006407d839b0c32005c02d86e51122223c44c8a0f14ce1f2c00f85d90a1e0aac366809117a22cf410085550aca158c199804d09e61ea43c881590506015441284c90fb620cc00a814316ae232a00fc6e5111e299c17a893a802f003c0008027002e0aac0678091003e051200bc66d01f61b9c009c891141e00da000c01b0002012c07d801d00261b944488a0f054a414a009c01d0002012c07d873500a61b94448888f12f6299c12f89451196015c1c48085067d0006000801d01410006007804b000200743728891141e241c68a80fb006a00644478a6710de232c01e8c6d17a22cf419185550f5201340ac84c912ca0b940418040800300cc02580010052005c32386eb111e299c08880128067012c07d86e7112200e43738891009603ec2ad8001141e20c45eb89dd042a1b9c4478a67006619d426185a51bfe296c01f852921620f7430680c28003006c029803b009603ec000895d1122223c507897b17e209ca01dc00f009603ec01d8115003a241c3728891141e414c2b080588003012c07d8a11000101664888157124500e62618038806700cc4824057920e3c8449240538032003a025c94b009625143738cd513d1012e007894b120e012c0bf86e6809b003c28781288097006446540258532003a00ac4c3004a16ec04483df0a19003e00780228003000400a4043800205da016c001008500a600088d0802f00044a7401380022502008c0010cf1003e000800f129223d44a2801d12ba224444b889b141e1fcc434879d0ce600b407d803508721ea43c887890fb6012c2ec8011122e40044b9810d09861e840098965053600a41098d3304ca042c0684011800200b407d894911ea003c4a2895d1122012c261876f141e19cc00e803508721ea44478a6712f600446e589650052091c04388e1067e005c1c4404b80022524007802d01f625144ae8891141e19b401b4045928a02bc4a54037800225245eb893a801f000401680fb1292003c01b893a801f00b447a89f7000225245078c4d001e241c38782aa807b00047fa40378cda07e2016c94b005a24ec2d08892805b276c000801111ea00b400d85a11fea02dc0598a5716e20e4c2d185bf014a0b7c05580dd087a1b9c4488a0f10de198433286110ce601f201ac6750ac61d82016c5a10839006e00089488023008c4928011000225241ac80fa8023000447a89491296372c00886e700022524448888f141e278c33980750d221e2408f4011866215cc02f8a76801f000448b8d031291000e63680b48003008c000802d0e6a1c1c0018e8f001e0044155803d0b1631b4483825f143a05ba008c003005a0004026800f000200b40018e8f0aaa0e6c5da82010022019402d80fb0dd2224444b888f113220c44348a6710be00dc27884c30b4a2ff4676808518b5004600089c91d1e2ed41138223026e0d343b487071c7204d436e8131196a10ec36981d90569003e000802d000601ec4e48e8f0ed203ec162800f0022039c010811b00350046000802d00062f044e4400f8002272474780790115000e000802d0e0e000c155800e8007000c007cc6d005a004402d800101f600d4032804a800700b447a8011000203ec30c81350b4605bc448888f113227b4533885f008a19ac49d800f124a130c001404582de016c49d84c304f622444478a67193a02ec0b68bf917fa20cc043878710460f7a008c011008a00d6016801d0dca224463688f501f600d44924045802200b400080fb0e6a186408c825f12761b9c448888f113227b4533885f00062492008c02d000200440328eff18da007415180fa802300b40008119026a011416886530a2e0042022c02d0002046449d86e7111e299c17a80fa805b252c046894b008a00b405c404580021dd4022800080973bfc15140459d8e009a020c663028e199a000c001004500a623281711065000e2ab825109c216946ff83d500ae096a000c0030052014c47a80fb0e6a000412f892500821b9c448888f113227b4533885f014e24ea020c27b13b100a60148022806b12f463940298052000c02988f50e6a000412f80348053014c02e8029120e000c38380a906c6245c07d84bd1dfe23d4189804104421b9c0308d7b0cba)) (q (ReplayFast.packedGroup 4 0xb4208812b1f42111c0e7811c800b02ac0008039000a00ec020803f01ea0fa2003c01d0007006c00380fb0cda001400187610ac62f4407886e5111e299c44b887d1196245c04184c302da0cac0db87a68007000400380030cda1c3c07d82ab0ec2156c49d40078dc6011c00386e31122225c43e8a0f00020b7c1cd892514be2cf40788571004a08342d08b54800f001c70a894a800f1b9444789e3005e19b43b0800300223ee42aa80b3000202ac287804d00c2185404e8035163a3d2402080191b59000e00180fb000e00a4001866d000e001400080f31122283c38b831111321f2c44b88690f3221bc07d80d30aca158c636803b001e0e6c195804f00a21e2401f817d119623844a280550336087c040896a801f19b40038001000603cc4488a0f0e2e225c3cc80fb01a615942b182df004a23844a2819d1d45000e00386e9112e21a40014007800e011407d80150dd1001e00780fb000e19b400286e50ec2224444b888f0ac61594507886914ce1c5c4658945122e020c4e5832b0d2e1e9a007c0070dca223c4f189450fde252a003c001007600e4018807300d2010c0068079001e03ec3878065070e001c037802b079d003e0008039006201cc0068079001e00ec021805900ba19b400f809d0025007e00080ab01b2032406e85a30dc6) (q (ReplayFast.packedGroup 2 0x1407d80170006001400386dd00021c3c07d86450cda00443738891141e297c38a83110aaa00dc02680090c2a00cc0d4807103e62d7402580e102720082002c0490016249400080310dce22445078b3d0ac20012005c0490006001c3228001007600e402c8073006201a402e8043001a01ac031809d0016) (ReplayFast.packedGroup 0 0x230036000402d80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h44 h50 h53 h56 h58 h59 h61 h64 h91 h100 h107 h114 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,(R u100 Z1730 100),Z2485⟩,⟨⟨(R u27 Z480 27),Z3833,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u70 Z676 70),Z4079,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,(R u43 Z2188 43),(R Z3101 u122 122)⟩,⟨Z856,(R u27 Z1553 27),Z2361,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3642,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1097 70),(R u100 Z1832 100),(R Z2615 u59 59)⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,Z1298,(R u71 Z2002 71),Z2850⟩,⟨⟨(R u71 Z720 71),Z4114,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u100 Z2269 100),Z3193⟩,⟨(R u27 Z913 27),(R (R Z1612 u28 28) u64 64),Z2381,Z3351⟩⟩,⟨⟨⟨Z391,Z3715,Z391,Z391⟩,(R u7 Z1130 7),(R u53 Z1866 53),Z2645⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z761 u8 8),Z4145,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1513,Z2313,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z977 u28 28),Z1629,Z2410,Z3413⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3763,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u56 Z1176 56),(R u6 Z1923 6),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u6 Z638 6),(R (R Z4041 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R (R Z2138 u44 44) u58 58),Z3052⟩,⟨(R u1 Z804 1),Z1533,Z2335,Z3262⟩,⟨Z1002,(R u1 Z1659 1),(R (R Z2456 u44 44) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),(R u43 Z1760 43),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3840,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 Z1234 57),(R u7 Z1973 7),(R u56 Z2811 56)⟩,⟨⟨Z686,Z4084,Z686,Z686⟩,Z1477,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u121 Z3137 121)⟩,⟨Z876,Z1569,Z2366,Z3320⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3661,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),(R u100 Z1839 100),Z2625⟩,⟨⟨Z564,Z3877,Z564,Z564⟩,Z1307,Z2011,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z727 71),Z4120,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R Z2297 u61 61),Z3204⟩,⟨Z928,Z1616,Z2385,Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3721,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1880,(R u56 Z2654 56)⟩,⟨⟨(R Z602 u5 5),Z4024,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R u57 Z2081 57),(R u121 Z2938 121)⟩,⟨⟨Z777,(R (R Z4151 u50 50) u114 114),Z777,Z777⟩,Z1518,Z2323,Z3243⟩,⟨Z984,Z1635,Z2418,Z3434⟩⟩,⟨⟨⟨Z451,Z3789,Z451,Z451⟩,Z1190,(R u70 Z1938 70),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u6 Z647 6),Z4047,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1436,Z2154,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨(R u65 Z821 65),Z1537,Z2341,Z3294⟩,⟨Z1015,(R u65 Z1679 65),Z2462,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3613,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1074 6),(R u100 Z1775 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3859,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R u121 Z1252 121),Z1979,(R u56 Z2815 56)⟩,⟨⟨(R u7 Z695 7),Z4091,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2261,(R u121 Z3150 121)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1581 u91 91),Z2371,Z3327⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3683,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),(R u100 Z1846 100),Z2630⟩,⟨⟨Z569,Z3881,Z569,Z569⟩,(R Z1318 u122 122),(R u100 Z2038 100),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z735,(R (R Z4133 u50 50) u114 114),Z735,Z735⟩,Z1500,(R Z2302 u61 61),(R Z3209 u122 122)⟩,⟨(R (R Z949 u67 67) u91 91),Z1620,(R u43 Z2389 43),Z3384⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3735,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1153 71),(R (R Z1902 u69 69) u117 117),Z2682⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,Z1418,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨(R Z786 u72 72),Z4157,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1523,Z2327,Z3247⟩,⟨Z990,Z1639,(R Z2430 u107 107),Z3443⟩⟩,⟨⟨⟨Z463,Z3805,Z463,Z463⟩,(R (R Z1212 u72 72) u120 120),(R u70 Z1946 70),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R u6 Z653 6),Z4054,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),Z2165,Z3085⟩,⟨(R u65 Z830 65),(R u27 Z1541 27),Z2346,Z3302⟩,⟨(R Z1025 u5 5),(R u65 Z1685 65),Z2469,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3619,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),(R u100 Z1827 100),Z2594⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3863,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1269,(R u71 Z1994 71),(R u53 Z2820 53)⟩,⟨⟨(R u7 Z704 7),Z4096,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,Z2265,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z903 27),(R Z1586 u91 91),Z2377,Z3335⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3707,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R u100 Z1850 100),Z2641⟩,⟨⟨Z576,Z3885,Z576,Z576⟩,(R u27 Z1339 27),Z2064,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z751,Z4139,Z751,Z751⟩,Z1509,Z2306,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z955,Z1625,(R u43 Z2394 43),Z3390⟩⟩,⟨⟨⟨Z425,Z3758,Z425,Z425⟩,Z1163,(R u6 Z1914 6),(R u53 Z2701 53)⟩,⟨⟨(R Z628 u69 69),Z4035,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u91 91),Z2117,(R u121 Z3026 121)⟩,⟨Z792,Z1529,Z2331,Z3258⟩,⟨Z998,(R u1 Z1649 1),Z2435,Z3470⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3827,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1216,(R u70 Z1951 70),(R (R (R Z2800 u114 114) u117 117) u120 120)⟩,⟨⟨(R u70 Z668 70),Z4060,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R Z2169 u122 122),Z3097⟩,⟨(R u65 Z837 65),(R u27 Z1547 27),Z2357,(R Z3311 u120 120)⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R (R Z1716 u2 2) u36 36) u50 50),Z2481,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3579,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1060 6),(R (R Z1744 u66 66) u114 114),Z2486⟩,⟨⟨(R u43 Z481 43),Z3835,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1967 7),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z3102 u122 122)⟩,⟨(R (R Z868 u2 2) u50 50),Z1562,Z2362,Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3644,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),(R u100 Z1833 100),(R Z2616 u59 59)⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,Z1301,(R u71 Z2003 71),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z721 71),Z4115,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R Z2272 u107 107),Z3198⟩,⟨(R u27 Z916 27),(R (R Z1613 u28 28) u64 64),Z2382,Z3353⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3716,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u53 Z1869 53),Z2646⟩,⟨⟨Z590,Z4019,Z590,Z590⟩,(R (R u27 Z1348 27) u59 59),(R u57 (R u43 Z2076 43) 57),(R u121 Z2935 121)⟩,⟨⟨(R Z763 u8 8),Z4146,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1514,Z2315,Z3239⟩,⟨Z978,Z1632,Z2411,Z3415⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3784,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u56 Z1178 56),(R u6 Z1924 6),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u6 Z641 6),Z4042,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z806 1),Z1534,Z2337,Z3263⟩,⟨Z1003,(R u65 Z1670 65),(R (R Z2458 u44 44) u64 64),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3596,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1069 6),(R u43 Z1763 43),(R u57 Z2502 57)⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z688 7),Z4087,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1478,(R (R (R u43 Z2195 43) u44 44) u59 59),(R u121 Z3138 121)⟩,⟨Z882,Z1570,Z2367,Z3321⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3665,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u100 Z1841 100),Z2626⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,Z1309,(R u56 Z2019 56),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z729 71),Z4121,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R Z2299 u61 61),(R Z3205 u122 122)⟩,⟨Z931,Z1617,Z2386,Z3376⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3722,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1148 71),Z1883,Z2656⟩,⟨⟨Z613,(R (R Z4025 u50 50) u114 114),Z613,Z613⟩,Z1415,(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨Z778,(R (R Z4152 u50 50) u114 114),Z778,Z778⟩,Z1519,Z2324,Z3244⟩,⟨Z985,Z1636,Z2422,Z3437⟩⟩,⟨⟨⟨Z457,Z3792,Z457,Z457⟩,Z1191,(R u70 Z1940 70),Z2753⟩,⟨⟨(R u6 Z648 6),Z4049,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1449,Z2156,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R u65 Z824 65),Z1538,Z2342,Z3296⟩,⟨(R u53 Z1017 53),(R u65 Z1681 65),Z2464,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3614,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1076 6),(R u100 Z1778 100),(R u121 Z2528 121)⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R u121 Z1260 121),(R u71 Z1988 71),(R u53 Z2817 53)⟩,⟨⟨(R u7 Z697 7),Z4093,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,Z2262,Z3158⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1582 u91 91),Z2372,Z3328⟩⟩,⟨⟨⟨Z368,Z3686,Z368,Z368⟩,(R u7 Z1118 7),(R u100 Z1847 100),Z2638⟩,⟨⟨Z570,Z3882,Z570,Z570⟩,(R Z1319 u122 122),(R u100 Z2042 100),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,Z1502,Z2303,(R Z3210 u122 122)⟩,⟨(R (R Z950 u67 67) u91 91),Z1621,Z2390,Z3385⟩⟩,⟨⟨⟨Z417,Z3737,Z417,Z417⟩,(R u71 Z1155 71),(R (R Z1904 u69 69) u117 117),(R u100 Z2683 100)⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,Z1419,(R u121 Z2107 121),(R u121 Z2943 121)⟩,⟨⟨(R Z787 u72 72),Z4165,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1525,Z2328,Z3254⟩,⟨Z991,Z1640,(R Z2431 u107 107),Z3445⟩⟩,⟨⟨⟨Z466,Z3806,Z466,Z466⟩,(R (R Z1213 u72 72) u120 120),(R u70 Z1947 70),(R u53 Z2762 53)⟩,⟨⟨(R u70 Z661 70),Z4055,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),(R Z2166 u122 122),Z3087⟩,⟨(R u65 Z832 65),Z1543,Z2348,Z3303⟩,⟨Z1032,Z1687,Z2470,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),(R u100 Z1828 100),Z2606⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3864,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1997 71),(R u53 Z2821 53)⟩,⟨⟨(R u7 Z706 7),Z4099,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R u100 Z2266 100),(R (R Z3183 u58 58) u61 61)⟩,⟨Z905,Z1587,Z2378,Z3337⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3708,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u100 Z1851 100),Z2642⟩,⟨⟨Z577,Z3886,Z577,Z577⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 (R u43 Z2067 43) 57),(R u57 Z2926 57)⟩,⟨⟨Z755,(R (R Z4140 u50 50) u114 114),Z755,Z755⟩,Z1510,Z2309,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z972 u28 28),Z1626,(R u43 Z2395 43),Z3401⟩⟩,⟨⟨⟨Z431,Z3759,Z431,Z431⟩,(R u56 Z1170 56),(R u6 Z1915 6),(R u53 Z2707 53)⟩,⟨⟨(R Z630 u69 69),Z4037,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1423 u91 91),Z2124,(R u121 Z3027 121)⟩,⟨(R u1 Z795 1),Z1530,Z2332,Z3259⟩,⟨Z999,(R u1 Z1650 1),Z2437,Z3472⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3828,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 (R u27 Z1220 27) 57),Z1952,(R (R (R Z2801 u114 114) u117 117) u120 120)⟩,⟨⟨(R u70 Z670 70),Z4061,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,(R u43 Z2181 43),Z3098⟩,⟨Z840,Z1549,Z2358,(R Z3312 u120 120)⟩,⟨(R (R Z1054 u69 69) u117 117),(R u100 Z1720 100),Z2482,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1746,Z2487⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3837,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1968 7),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u70 Z679 70),Z4082,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1475,(R (R u43 Z2192 43) u44 44),(R Z3104 u122 122)⟩,⟨Z872,Z1563,Z2363,Z3318⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),(R u100 Z1836 100),(R Z2618 u59 59)⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,Z1303,(R u71 Z2004 71),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u71 Z723 71),(R (R Z4116 u50 50) u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2276,Z3199⟩,⟨(R Z921 u3 3),Z1614,(R u43 Z2383 43),Z3372⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3718,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R Z1874 u5 5),Z2647⟩,⟨⟨Z599,Z4021,Z599,Z599⟩,Z1412,(R u57 (R u43 Z2078 43) 57),(R u121 Z2936 121)⟩,⟨⟨Z771,(R (R Z4147 u50 50) u114 114),Z771,Z771⟩,Z1516,Z2317,Z3241⟩,⟨Z980,Z1633,Z2412,Z3417⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3786,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u56 Z1181 56),(R u6 Z1925 6),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u6 Z642 6),Z4045,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z808 1),(R u27 Z1535 27),Z2339,Z3291⟩,⟨Z1004,(R u65 Z1673 65),(R (R Z2460 u44 44) u64 64),Z3500⟩⟩⟩,⟨⟨⟨⟨Z141,Z3602,Z141,Z141⟩,(R u6 Z1071 6),(R (R Z1769 u3 3) u36 36),(R u57 Z2503 57)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3854,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u121 Z1249 121),(R u7 Z1977 7),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1479,(R (R u43 Z2196 43) u59 59),(R u121 Z3143 121)⟩,⟨(R (R Z894 u66 66) u114 114),Z1575,Z2368,Z3323⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3668,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u100 Z1842 100),Z2627⟩,⟨⟨Z566,Z3879,Z566,Z566⟩,Z1312,(R u56 Z2025 56),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z730 71),Z4122,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R Z2300 u61 61),(R Z3206 u122 122)⟩,⟨Z937,Z1618,(R u43 Z2387 43),Z3380⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3724,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1150 71),Z1889,(R u56 Z2665 56)⟩,⟨⟨Z616,Z4026,Z616,Z616⟩,Z1416,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z781,Z4155,Z781,Z781⟩,Z1520,Z2325,Z3245⟩,⟨Z986,Z1637,Z2424,Z3439⟩⟩,⟨⟨⟨Z459,Z3801,Z459,Z459⟩,Z1194,(R u70 Z1941 70),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R u6 Z650 6),Z4050,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),Z2161,Z3083⟩,⟨(R u65 Z826 65),(R u27 Z1539 27),Z2343,Z3297⟩,⟨(R u53 Z1019 53),(R u65 Z1682 65),Z2466,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3615,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1784,(R u121 Z2529 121)⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,(R u121 Z1261 121),(R u71 Z1991 71),(R u53 Z2818 53)⟩,⟨⟨(R u7 Z700 7),Z4094,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1483,(R u100 Z2263 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z898,(R Z1583 u91 91),Z2374,Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3690,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R u100 Z1848 100),Z2639⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,(R Z1320 u122 122),(R u100 Z2048 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z745,Z4137,Z745,Z745⟩,Z1506,Z2304,Z3211⟩,⟨Z951,Z1622,Z2392,Z3386⟩⟩,⟨⟨⟨Z421,Z3746,Z421,Z421⟩,(R u71 Z1156 71),Z1905,(R u100 Z2693 100)⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,Z1420,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R Z789 u72 72),Z4166,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1526,Z2329,Z3256⟩,⟨Z994,(R u1 Z1644 1),(R Z2433 u107 107),Z3446⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3823,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1214 u72 72) u120 120),(R u70 Z1949 70),(R u56 Z2767 56)⟩,⟨⟨(R u70 Z664 70),(R (R Z4056 u50 50) u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,(R Z2167 u122 122),Z3095⟩,⟨(R u65 Z834 65),(R u27 Z1545 27),Z2351,Z3306⟩,⟨Z1035,Z1693,Z2471,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u100 Z1829 100),Z2607⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1999 71),Z2823⟩,⟨⟨(R u71 Z714 71),Z4100,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R u100 Z2267 100),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u27 Z907 27),(R (R Z1609 u28 28) u64 64),Z2379,Z3339⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1852,Z2643⟩,⟨⟨Z578,Z4015,Z578,Z578⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z758,Z4141,Z758,Z758⟩,Z1511,Z2310,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z973 u28 28),Z1627,(R u43 Z2399 43),Z3410⟩⟩,⟨⟨⟨Z437,Z3760,Z437,Z437⟩,(R u56 Z1172 56),(R u6 Z1918 6),(R u53 Z2712 53)⟩,⟨⟨(R Z631 u69 69),Z4039,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1426 u91 91),Z2126,(R u121 Z3036 121)⟩,⟨(R u1 Z798 1),Z1531,Z2333,Z3260⟩,⟨Z1000,(R u1 Z1653 1),Z2444,Z3483⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3829,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1223 57),Z1958,(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨(R u70 Z673 70),Z4062,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R u43 Z2183 43),(R Z3099 u122 122)⟩,⟨Z845,Z1550,Z2359,(R Z3314 u120 120)⟩,⟨(R (R Z1055 u69 69) u117 117),(R u100 Z1721 100),Z2483,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),(R u43 Z1757 43),Z2488⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3839,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1971 7),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨Z682,(R (R Z4083 u50 50) u114 114),Z682,Z682⟩,Z1476,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u121 Z3132 121)⟩,⟨Z873,Z1564,Z2365,Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),(R u100 Z1837 100),Z2624⟩,⟨⟨Z561,Z3876,Z561,Z561⟩,Z1306,Z2005,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z726 71),Z4117,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2281,Z3200⟩,⟨Z925,Z1615,Z2384,Z3373⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3719,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),Z1879,(R u56 Z2652 56)⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R u57 (R u43 Z2080 43) 57),(R u121 Z2937 121)⟩,⟨⟨Z775,(R (R Z4150 u50 50) u114 114),Z775,Z775⟩,Z1517,Z2320,Z3242⟩,⟨Z982,Z1634,Z2416,Z3432⟩⟩,⟨⟨⟨Z450,Z3787,Z450,Z450⟩,(R Z1184 u8 8),(R u70 Z1935 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u6 Z644 6),Z4046,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,Z2150,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z814,Z1536,Z2340,Z3293⟩,⟨(R u53 Z1013 53),(R u65 Z1676 65),(R (R Z2461 u44 44) u64 64),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3603,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1073 6),(R u100 Z1773 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3858,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1480,(R u100 Z2260 100),(R u121 Z3144 121)⟩,⟨(R (R Z895 u66 66) u114 114),Z1576,Z2369,Z3325⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u100 Z1845 100),Z2629⟩,⟨⟨Z567,Z3880,Z567,Z567⟩,(R Z1317 u122 122),(R (R Z2033 u8 8) u36 36),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z732 71),Z4132,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R Z2301 u61 61),(R Z3207 u122 122)⟩,⟨(R (R Z945 u67 67) u91 91),Z1619,(R u43 Z2388 43),Z3382⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3733,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),(R (R Z1901 u69 69) u117 117),(R u100 Z2681 100)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1417,(R u121 Z2098 121),(R u121 Z2941 121)⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,Z1522,Z2326,Z3246⟩,⟨Z989,Z1638,(R Z2429 u107 107),Z3441⟩⟩,⟨⟨⟨Z460,Z3803,Z460,Z460⟩,Z1200,(R u70 Z1944 70),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R u6 Z651 6),Z4052,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),(R Z2164 u122 122),Z3084⟩,⟨(R u65 Z828 65),(R u27 Z1540 27),Z2345,Z3300⟩,⟨(R u53 Z1022 53),(R u65 Z1684 65),Z2468,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3616,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R (R Z1798 u67 67) u107 107),(R (R Z2537 u114 114) u117 117)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3862,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1263 u91 91),(R u71 Z1993 71),(R u53 Z2819 53)⟩,⟨⟨(R u7 Z703 7),(R (R Z4095 u50 50) u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,(R u100 Z2264 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z900 27),(R Z1585 u91 91),Z2376,Z3333⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3696,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R u100 Z1849 100),Z2640⟩,⟨⟨Z575,Z3884,Z575,Z575⟩,(R Z1321 u122 122),(R (R Z2061 u72 72) u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z749,Z4138,Z749,Z749⟩,Z1508,Z2305,Z3231⟩,⟨Z952,Z1623,(R u43 Z2393 43),Z3388⟩⟩,⟨⟨⟨Z424,Z3756,Z424,Z424⟩,Z1158,(R u6 Z1912 6),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R Z2112 u107 107),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z791 u72 72),Z4167,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1528,Z2330,Z3257⟩,⟨Z995,(R u1 Z1647 1),(R Z2434 u107 107),Z3469⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3826,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1215 u72 72) u120 120),(R u70 Z1950 70),(R u56 Z2768 56)⟩,⟨⟨(R u70 Z667 70),Z4057,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R Z2168 u122 122),Z3096⟩,⟨(R u65 Z835 65),(R u27 Z1546 27),Z2356,Z3309⟩,⟨Z1041,Z1698,Z2474,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u100 Z1830 100),Z2610⟩,⟨⟨Z555,Z3868,Z555,Z555⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2000 71),Z2849⟩,⟨⟨(R u71 Z717 71),Z4101,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2268,Z3192⟩,⟨(R u27 Z909 27),(R (R Z1610 u28 28) u64 64),Z2380,Z3341⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3713,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),(R u53 Z1860 53),Z2644⟩,⟨⟨Z579,Z4016,Z579,Z579⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨(R Z760 u8 8),Z4144,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1512,Z2311,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z976 u28 28),Z1628,(R u43 Z2401 43),Z3412⟩⟩,⟨⟨⟨Z440,Z3762,Z440,Z440⟩,Z1174,(R u6 Z1920 6),(R u53 Z2713 53)⟩,⟨⟨(R u6 Z635 6),Z4040,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,Z2135,(R (R Z3050 u91 91) u107 107)⟩,⟨(R u1 Z802 1),Z1532,Z2334,Z3261⟩,⟨Z1001,(R u1 Z1656 1),Z2450,Z3488⟩⟩,⟨⟨⟨Z474,Z3830,Z474,Z474⟩,(R u57 Z1225 57),(R u7 Z1962 7),Z2806⟩,⟨⟨(R u70 Z674 70),Z4077,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,(R u43 Z2185 43),(R Z3100 u122 122)⟩,⟨Z847,(R u27 Z1552 27),Z2360,(R Z3315 u120 120)⟩,⟨(R (R Z1056 u69 69) u117 117),Z1724,Z2484,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
