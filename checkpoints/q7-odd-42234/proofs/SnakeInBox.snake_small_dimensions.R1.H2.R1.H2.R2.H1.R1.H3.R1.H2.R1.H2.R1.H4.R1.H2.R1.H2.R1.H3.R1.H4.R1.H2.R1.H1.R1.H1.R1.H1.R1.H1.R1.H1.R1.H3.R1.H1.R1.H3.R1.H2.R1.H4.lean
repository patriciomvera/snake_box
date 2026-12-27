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
private def s2475850 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1105925) (lf 548869) (lf 548869)) (lf 26940786647049) (lf 6107553867) (lf 1657385142991847472)) (node (node (lf 1695879) (lf 12483436602) (lf 1695879) (lf 1695879)) (lf 91880723694654925561987088) (lf 1531270608053633044) (lf 3195139)) (node (node (lf 1261021641035644936) (lf 126458065109076) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311931) (lf 123709890978005) (lf 3309867)) (node (lf 1318945) (lf 106115557105825) (lf 9445746396616225063072) (lf 3440987))) (node (node (node (lf 172037) (lf 14227767301) (lf 172037) (lf 172037)) (lf 3959791659) (lf 14832771277) (lf 140754200232120)) (node (node (lf 1812111379) (lf 17046839422) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 188022797156374) (lf 3227913)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3522871)) (node (lf 123708011454617) (lf 5570617411) (lf 127558852591782) (lf 3506533))) (node (node (node (lf 1122313) (lf 1187975) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 14966989007) (lf 17249050861)) (node (node (lf 46731190542357) (lf 119858042454056) (lf 46731190542357) (lf 46731190542357)) (lf 3422871575) (lf 52233044189211) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 8523358271) (lf 69825364451407) (lf 3178821)) (node (lf 29139809902627) (lf 954875284410613892) (lf 15638257833) (lf 3482023))) (node (node (node (lf 1679493) (lf 15033491552) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 696403) (lf 141304359002361)) (node (node (lf 1677910035) (lf 116560715481146) (lf 1677910035) (lf 1677910035)) (lf 136901614182553) (lf 68725987057755) (lf 3195173)) (node (lf 4228112411) (lf 1144019321196232862) (lf 1843297) (lf 3244369)) (node (lf 56628003282983) (lf 15638077637) (lf 8523735119) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 1089553) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 120410282221763) (lf 679987)) (node (node (lf 927837191354318982) (lf 14228267092) (lf 927837191354318982) (lf 927837191354318982)) (lf 864788446912544912) (lf 990910679573102740) (lf 3293443)) (node (node (lf 119307280507029) (lf 123159932829786) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860077) (lf 139103053766869) (lf 3309873)) (node (lf 53330676293663) (lf 141300197630113) (lf 195720049623076) (lf 3318163))) (node (node (node (lf 1220741) (lf 15033171973) (lf 1220741) (lf 1220741)) (lf 102266125508770) (lf 5436465227) (lf 2072795)) (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 1387137825643986964) (lf 123709622493337) (lf 3244301)) (node (lf 120407194820755) (lf 106115557138605) (lf 6510338139) (lf 3522875)) (node (lf 8265006124671624741008) (lf 13624729795) (lf 860263) (lf 3424615))) (node (node (node (lf 237585) (lf 11275395112) (lf 237585) (lf 237585)) (lf 3288719403) (lf 16040714439) (lf 69826438225983)) (node (node (lf 83418980732527781374738436) (lf 138549740404776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170427658059798) (lf 50033349713947) (lf 3408153)) (node (lf 10805813397) (lf 4228341791) (lf 105785658228184424664121374) (lf 3342661)) (node (lf 3020234789) (lf 6912860231) (lf 24294309930) (lf 3473779))) (node (node (node (lf 918828892453732484) (lf 16644104312) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 745555) (lf 141304358969537)) (node (node (lf 204823) (lf 136351925076026) (lf 204823) (lf 204823)) (lf 1531963) (lf 51133398294557) (lf 3211559)) (node (lf 6375858207) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3424597)) (node (lf 88859811084653856798556166) (lf 15637979273) (lf 7449927727) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 11274616837) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 6241755211) (lf 25233924200)) (node (node (lf 401425) (lf 15033573472) (lf 401425) (lf 401425)) (lf 3557187619) (lf 990910679573102740) (lf 3416479)) (node (node (lf 119307817394325) (lf 139652607492186) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311925) (lf 123709890928797) (lf 3473717)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 1612349146718330950) (lf 3440993))) (node (node (node (lf 73735) (lf 16643981317) (lf 73735) (lf 73735)) (lf 4094009387) (lf 5302214727) (lf 1794235)) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 16711950553) (lf 3162383)) (node (lf 2214830107) (lf 139100905971869) (lf 6510338127) (lf 3350935)) (node (lf 3422855203) (lf 5167947843) (lf 7047274537) (lf 3391851))) (node (node (node (lf 630813) (lf 12483354682) (lf 630813) (lf 630813)) (lf 3154468903) (lf 5436465229) (lf 1720444884026638398)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703129) (lf 12765570287405265141786) (lf 3162395)) (node (lf 14832345237) (lf 8523341871) (lf 140202833862863) (lf 3342663)) (node (lf 99517145063587) (lf 15503843527) (lf 1957999) (lf 3375481))) (node (node (node (lf 385055) (lf 17046757502) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 6107586579) (lf 141304224555201)) (node (node (lf 87421443301523) (lf 119859653066816) (lf 87421443301523) (lf 87421443301523)) (lf 34638576115755) (lf 68725987057749) (lf 3408169)) (node (lf 14966595743) (lf 106115691421881) (lf 1585320401323032608) (lf 3359063)) (node (lf 127005338427555) (lf 1044949476048404616) (lf 69826438291503) (lf 3359103)))) (node (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 12249052440094493458500) (lf 141303956185305)) (node (node (lf 1450129) (lf 16644186232) (lf 1450129) (lf 1450129)) (lf 417811) (lf 6375923735) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570810909) (lf 139103053717661) (lf 3408183)) (node (lf 106113677910169) (lf 4765294659) (lf 131407143297191) (lf 3375461))) (node (node (node (lf 1122439) (lf 17046683653) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 7449731143) (lf 208915598639164)) (node (node (lf 46730922074131) (lf 98967321215016) (lf 46730922074131) (lf 46730922074131)) (lf 103366241058964) (lf 1117015867454554264) (lf 3293455)) (node (lf 4093911069) (lf 4362592315) (lf 69825498701855) (lf 3473729)) (node (lf 11208532131) (lf 13758931139) (lf 8121032745) (lf 3375473))) (node (node (node (lf 1417361) (lf 14228185172) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 14027448525) (lf 17249067231)) (node (node (lf 6641530511650192507012) (lf 136351522422836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280857) (lf 999920078253801626) (lf 3490077)) (node (lf 2214846487) (lf 140200686117039) (lf 1008928926708908190) (lf 3342667)) (node (lf 1368103) (lf 14564335815) (lf 909359) (lf 3473785))) (node (node (node (lf 1433745) (lf 11275477032) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 46734814781461) (lf 1157564759124213952)) (node (node (lf 18143619768341) (lf 138551351017536) (lf 18143619768341) (lf 18143619768341)) (lf 11584825526706189451290) (lf 68725718556749) (lf 3522857)) (node (lf 12819095703) (lf 106115691323553) (lf 8302034753247350751392) (lf 3490135)) (node (lf 1384489) (lf 1663051) (lf 139654017630382) (lf 3473791))))) (node (node (node (node (node (lf 548883) (lf 1089543) (lf 548883) (lf 548883)) (lf 10920688686960707141640) (lf 6107521091) (lf 202317522141232)) (node (node (lf 1433759) (lf 12885426193) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 1531274456545656852) (lf 3219847)) (node (node (lf 1261025489527685128) (lf 136353669906516) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33539064504365) (lf 123709890977997) (lf 3440943)) (node (lf 53328528793629) (lf 141300197728433) (lf 7046996005) (lf 3490139))) (node (node (node (lf 303109) (lf 14228168788) (lf 303109) (lf 303109)) (lf 3959808043) (lf 15906513101) (lf 136904768684216)) (node (node (lf 5570207763) (lf 92369177608216) (lf 5570207763) (lf 5570207763)) (lf 29140480991253) (lf 1540282755110715414) (lf 3293449)) (node (node (lf 50031738707987) (lf 139654620758136) (lf 50031738707987) (lf 50031738707987)) (lf 106115557187741) (lf 9298154428528259072156) (lf 3359035)) (node (lf 7084274890716363292816) (lf 11880072519325024026691) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 9740061023700435124228) (lf 10200743943) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906349229) (lf 13893198023) (lf 141304224522429)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 4228177943) (lf 51133398278219) (lf 3227925)) (node (lf 10805813403) (lf 69823350956079) (lf 69825364451359) (lf 3195205)) (node (lf 2751766563) (lf 1630279) (lf 16712016041) (lf 3359091))) (node (node (node (lf 1417373) (lf 15435874311) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 6107603027) (lf 141304359002337)) (node (node (lf 1677910035) (lf 119859250413626) (lf 1677910035) (lf 1677910035)) (lf 864792845361676440) (lf 53332555816989) (lf 3227941)) (node (lf 6375596059) (lf 1581121) (lf 53332690051153) (lf 3342673)) (node (lf 6912548903) (lf 14027366537) (lf 8523735087) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 1187973) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 113263389532354) (lf 24830951474)) (node (node (lf 1187857) (lf 14630469649) (lf 1187857) (lf 1187857)) (lf 864788446778294416) (lf 120960776315028) (lf 3318163)) (node (node (lf 119307817394327) (lf 126458467762266) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860061) (lf 121510733455517) (lf 3375413)) (node (lf 35736342732825) (lf 7121298999747529801888) (lf 23891312676) (lf 3342687))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 5436465223) (lf 2072763)) (node (node (lf 3422773267) (lf 116558433779736) (lf 3422773267) (lf 3422773267)) (lf 11363464594523139899412) (lf 16711885013) (lf 3260685)) (node (lf 837756402579759250) (lf 106115557138589) (lf 53332690034767) (lf 3277117)) (node (lf 1335331) (lf 111063963566275) (lf 8121032807) (lf 3457383))) (node (node (node (lf 368657) (lf 12080021511) (lf 368657) (lf 368657)) (lf 3288719399) (lf 16040845519) (lf 210015244632158)) (node (node (lf 83418980840616371454885892) (lf 139649252048936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 170428463366166) (lf 12765570287955625001034) (lf 3424537)) (node (lf 12684894365) (lf 8523341883) (lf 123710025195727) (lf 3162439)) (node (lf 3557105701) (lf 12027736546106338197510) (lf 24294015018) (lf 3506547))) (node (node (node (lf 253969) (lf 16912449543) (lf 253969) (lf 253969)) (lf 12819226791) (lf 680003) (lf 141304358772929)) (node (node (lf 2080563219) (lf 138550948364346) (lf 2080563219) (lf 2080563219)) (lf 34638710399019) (lf 68725718605901) (lf 3227943)) (node (lf 10805829787) (lf 1441187619047702560) (lf 1585320401457348640) (lf 3473749)) (node (lf 96218610196643) (lf 14564335753) (lf 8523735119) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 11275378728) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 5436448837) (lf 3080313)) (node (node (lf 663569) (lf 15435874321) (lf 663569) (lf 663569)) (lf 3557187603) (lf 6376022087) (lf 3449251)) (node (node (lf 119309428007061) (lf 126458870415456) (lf 119309428007061) (lf 119309428007061)) (lf 68723839311917) (lf 139103322218701) (lf 3506485)) (node (lf 87045020344130017658339344) (lf 9445602264933327044768) (lf 1612349146718330918) (lf 3490145))) (node (node (node (lf 188423) (lf 16644087928) (lf 188423) (lf 188423)) (lf 3288703013) (lf 6375989323) (lf 2072701)) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (lf 103366442524836) (lf 15101272217) (lf 3211535)) (node (lf 1946378261) (lf 9298023808194401632412) (lf 8523620447) (lf 3375425)) (node (lf 2886000675) (lf 5704818755) (lf 66527500754985) (lf 3441003))) (node (node (node (lf 630829) (lf 12885426183) (lf 630829) (lf 630829)) (lf 4228243499) (lf 6510223439) (lf 1720444884026638398)) (node (node (lf 99516339658901) (lf 119858847760436) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184565) (lf 14967087323) (lf 3195163)) (node (lf 14832607389) (lf 8523341855) (lf 140202833862815) (lf 3162443)) (node (lf 99517413499043) (lf 1035941177349128326) (lf 909415) (lf 3408249))) (node (node (node (lf 647199) (lf 10200743953) (lf 647199) (lf 647199)) (lf 1450033) (lf 1744981) (lf 141303956119745)) (node (node (lf 83573018345606) (lf 123158187999296) (lf 83573018345606) (lf 83573018345606)) (lf 34638576115739) (lf 53332555767837) (lf 3424553)) (node (lf 10671579287) (lf 141300197744829) (lf 123710025212121) (lf 3408215)) (node (lf 783718705347707014) (lf 1044953874094915720) (lf 140203773452495) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 12483338298) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 14027432139) (lf 136904835801273)) (node (node (lf 1712273) (lf 16912449553) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 188022797254726) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95507501207548606221221916) (lf 9298167940976811344076) (lf 3424567)) (node (lf 123708011454623) (lf 5033730115) (lf 130857454854342) (lf 3391845))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 7449862223) (lf 208915598639164)) (node (node (lf 46731190509587) (lf 102265856147496) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163456660) (lf 1794139) (lf 3326223)) (node (lf 6241394717) (lf 69823350956091) (lf 6376087631) (lf 3522881)) (node (lf 11476983971) (lf 14295802051) (lf 8121032745) (lf 3408241))) (node (node (node (lf 1679505) (lf 14630469639) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 15101206735) (lf 141304358756543)) (node (node (lf 7822122132367603810436) (lf 138550545711156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288604825) (lf 1810525) (lf 3178785)) (node (lf 4228128799) (lf 140200686117023) (lf 1144037465621479582) (lf 3391821)) (node (lf 25841275035683) (lf 15638077639) (lf 8523735143) (lf 3506553))) (node (node (node (lf 1695889) (lf 12080021521) (lf 1695889) (lf 1695889)) (lf 3288703017) (lf 51132995510293) (lf 1157563659344150720)) (node (node (lf 13745439023113) (lf 139650862661696) (lf 13745439023113) (lf 13745439023113)) (lf 855787295844155546) (lf 68725718556701) (lf 3162411)) (node (lf 14966579351) (lf 106115557171377) (lf 9445746397716005191840) (lf 3539287)) (node (lf 26940786663461) (lf 43435877294147) (lf 139654017433774) (lf 3506559))))) (node (node (node (node (node (lf 548899) (lf 1106053) (lf 548899) (lf 548899)) (lf 10920940892388331929636) (lf 12175256455500821782594) (lf 1657385142991847472)) (node (node (lf 1695903) (lf 12886089792) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 121510330671253) (lf 3227907)) (node (node (lf 1261025489527668744) (lf 138552693194836) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064504349) (lf 139103322218715) (lf 3178801)) (node (lf 35736342749209) (lf 141300197728417) (lf 23891607620) (lf 3178845))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 3959775267) (lf 14832738501) (lf 1153058409375531192)) (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 15101272277) (lf 3178765)) (node (node (lf 10404224882845128286226) (lf 139654889193596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472891) (lf 9298167940976408625308) (lf 3391803)) (node (lf 8264866511433774596240) (lf 13356277955) (lf 130857387475110) (lf 3359079))) (node (node (node (lf 11342651529) (lf 10201653272) (lf 11342651529) (lf 11342651529)) (lf 8707709976289488486564) (lf 16040714443) (lf 1153060608667254972)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 170428463464486) (lf 52232909905995) (lf 3277077)) (node (lf 10537361557) (lf 69823350956063) (lf 8523604047) (lf 3227973)) (node (lf 3557072931) (lf 5302181955) (lf 136355080093864) (lf 3391859))) (node (node (node (lf 1679517) (lf 15436144742) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 5704933443) (lf 141304359002305)) (node (node (lf 2080579607) (lf 123157785346106) (lf 2080579607) (lf 2080579607)) (lf 1116998273120764072) (lf 51133398294605) (lf 3309861)) (node (lf 4228112407) (lf 35738356260913) (lf 53332690051105) (lf 3375445)) (node (lf 6912532515) (lf 15638143173) (lf 8523735143) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 10200743941) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 5436448843) (lf 2039929)) (node (node (lf 139273) (lf 14630920282) (lf 139273) (lf 139273)) (lf 434227) (lf 118761551593620) (lf 3326211)) (node (node (lf 119309428007063) (lf 136354072559706) (lf 119309428007063) (lf 119309428007063)) (lf 35738221977645) (lf 123709890928845) (lf 3391797)) (node (lf 53328528777241) (lf 9445602264933595545776) (lf 195720049623076) (lf 3375457))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 6376005711) (lf 2089179)) (node (node (lf 82814444134824463330082835) (lf 119856968712216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136010772) (lf 14564368537) (lf 3293453)) (node (lf 981871590655615122) (lf 139101174472885) (lf 69825498701915) (lf 3309885)) (node (lf 2617548835) (lf 1613893) (lf 7047274537) (lf 3539303))) (node (node (node (lf 630801) (lf 12080701492) (lf 630801) (lf 630801)) (lf 4228259887) (lf 8781650092566125297862) (lf 210015244632126)) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (lf 1396149972701069334) (lf 12765570287955625000986) (lf 3490073)) (node (lf 14832378013) (lf 69823216705583) (lf 140202833862875) (lf 3211591)) (node (lf 3557138469) (lf 13893165251) (lf 16913375436) (lf 3539315))) (node (node (node (lf 385041) (lf 16912539772) (lf 385041) (lf 385041)) (lf 16040452263) (lf 679955) (lf 141304224751841)) (node (node (lf 188435) (lf 139650460008506) (lf 188435) (lf 188435)) (lf 34638710399003) (lf 68725718605853) (lf 3309863)) (node (lf 10805829783) (lf 1441187619047604256) (lf 12986944728738600452128) (lf 3490133)) (node (lf 127004935774371) (lf 1044953874766020804) (lf 8523735087) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 12080021509) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 6241787981) (lf 25233924200)) (node (node (lf 1187977) (lf 15436226662) (lf 1187977) (lf 1187977)) (lf 483379) (lf 6376022039) (lf 3482023)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311901) (lf 139103322218653) (lf 3522869)) (node (lf 87046200935750735069642768) (lf 9445602263833815416992) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 319495) (lf 16912449541) (lf 319495) (lf 319495)) (lf 4094042157) (lf 7449731147) (lf 25502392412)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 136904298930329) (lf 3244303)) (node (lf 6241361947) (lf 9298010295745849426076) (lf 6510338079) (lf 3408193)) (node (lf 3422871587) (lf 5704884293) (lf 991337) (lf 3457387))) (node (node (node (lf 9887797121271134814212) (lf 12886007872) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468971) (lf 6510223437) (lf 1720444884026638398)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 101716973658265) (lf 14832853195) (lf 3244315)) (node (lf 1302559) (lf 96114251527134608856825886) (lf 140202699612367) (lf 3195211)) (node (lf 99517413531813) (lf 15637995717) (lf 1040495) (lf 3424633))) (node (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 51132995625029) (lf 1157564759124410592)) (node (node (lf 86871553228934) (lf 126456722931776) (lf 86871553228934) (lf 86871553228934)) (lf 11584834534455804051498) (lf 68725987057741) (lf 3457321)) (node (lf 12819095707) (lf 106115691389089) (lf 141302345474265) (lf 3424599)) (node (lf 1035920284480454790) (lf 1044953874766020744) (lf 140203773452463) (lf 3408255)))) (node (node (node (node (lf 1089541) (lf 12885426181) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 13758980293) (lf 140754200363224)) (node (node (lf 1204243) (lf 16912621692) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 188022797254678) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3473719)) (node (lf 106113677893785) (lf 5570601027) (lf 130857454854310) (lf 3424613))) (node (node (node (lf 1368199) (lf 1187847) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 14027448523) (lf 208915598639164)) (node (node (lf 46732801122323) (lf 105564391079976) (lf 46732801122323) (lf 46732801122323)) (lf 4228276263) (lf 52233044189267) (lf 3490067)) (node (lf 4093878293) (lf 4362592303) (lf 8523604059) (lf 3547567)) (node (lf 93469629776035) (lf 117111747289283) (lf 16712016103) (lf 3441009))) (node (node (node (lf 1286277) (lf 14630838362) (lf 1286277) (lf 1286277)) (lf 91277957943850287122169894) (lf 15101206733) (lf 17114718431)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184553) (lf 53332555817045) (lf 3277089)) (node (lf 6375612447) (lf 1144019871287689390) (lf 1144037465621381278) (lf 3178833)) (node (lf 2751782947) (lf 14564253833) (lf 7449927759) (lf 3539321))) (node (node (node (lf 1302663) (lf 12080783412) (lf 1302663) (lf 1302663)) (lf 4362477613) (lf 1531274456545771588) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 119860995244116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 14966841503) (lf 106115557171361) (lf 9445746397716005126304) (lf 3359067)) (node (lf 22542605918217) (lf 6107537483) (lf 202317522337872) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 120410416455883) (lf 202317119488048)) (node (node (lf 1695919) (lf 14227767313) (lf 1695919) (lf 1695919)) (lf 797232803100295312) (lf 120960776315076) (lf 3260675)) (node (node (lf 88520954929301) (lf 139652204838996) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860085) (lf 121510733455565) (lf 3211569)) (node (lf 53328528793625) (lf 141300197695649) (lf 23891607588) (lf 3277149))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 8707854109071898132676) (lf 2089213)) (node (node (lf 3422740499) (lf 102264782405656) (lf 3422740499) (lf 3422740499)) (lf 1387141674136125460) (lf 136904298930389) (lf 3195149)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 1826911) (lf 3440955)) (node (lf 8265006124671624773776) (lf 13624713411) (lf 1908841) (lf 3408231))) (node (node (node (lf 6198790635083801870468) (lf 11274616839) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 14966972615) (lf 2089087)) (node (node (lf 83417800140907063963435012) (lf 136350717116456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 170428463464470) (lf 52232909840411) (lf 3375385)) (node (lf 12684861595) (lf 4228341807) (lf 8523603999) (lf 3293509)) (node (lf 29140078370853) (lf 6912794691) (lf 24294309962) (lf 3424627))) (node (node (node (lf 1679533) (lf 16643981319) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 5704933395) (lf 141304358969569)) (node (node (lf 2080579607) (lf 126456320278586) (lf 2080579607) (lf 2080579607)) (lf 1116998273120665752) (lf 68725718605909) (lf 3326245)) (node (lf 6375596055) (lf 35738356260897) (lf 53332689952801) (lf 3391829)) (node (lf 6912598055) (lf 14564237449) (lf 7449927759) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 10201636888) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 5167996997) (lf 25233924200)) (node (node (lf 270353) (lf 15033171985) (lf 270353) (lf 270353)) (lf 3959857203) (lf 120960574849172) (lf 3350935)) (node (node (lf 101715631349909) (lf 138553095848026) (lf 101715631349909) (lf 101715631349909)) (lf 35738221977629) (lf 139103322218709) (lf 3424565)) (node (lf 53330676293661) (lf 9445602264933595545760) (lf 1892455) (lf 3408225))) (node (node (node (lf 1105927) (lf 15436128358) (lf 1105927) (lf 1105927)) (lf 3020251173) (lf 7449747535) (lf 2089147)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 136903762026649) (lf 3326221)) (node (lf 981886983818403986) (lf 139100905971885) (lf 53332690034719) (lf 3277119)) (node (lf 2885984291) (lf 46734412128323) (lf 8121032807) (lf 3359083))) (node (node (node (lf 368669) (lf 12482723847) (lf 368669) (lf 368669)) (lf 7449485359) (lf 1712209) (lf 210015244501054)) (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 12765561280206010400794) (lf 3522841)) (node (lf 12684861589) (lf 69823216705567) (lf 123710025195679) (lf 3227975)) (node (lf 88253503491431971867082756) (lf 15503777987) (lf 16913375404) (lf 3252619))) (node (node (node (lf 647185) (lf 17046683655) (lf 647185) (lf 647185)) (lf 16040583343) (lf 6107586627) (lf 141304224751809)) (node (node (lf 253975) (lf 116561118134336) (lf 253975) (lf 253975)) (lf 33539064487979) (lf 53332555767885) (lf 3375401)) (node (lf 12819112095) (lf 1441187618913386528) (lf 1585320401457250336) (lf 3539285)) (node (lf 127005338443943) (lf 972891882010476680) (lf 69826438291535) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 12080685108) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 6241755205) (lf 25233924200)) (node (node (lf 1319057) (lf 16643981329) (lf 1319057) (lf 1319057)) (lf 417827) (lf 5570617367) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810925) (lf 139103053717709) (lf 3359031)) (node (lf 87046201075363972919820304) (lf 1597507) (lf 131407277777063) (lf 3539297))) (node (node (node (lf 581639) (lf 16912523388) (lf 581639) (lf 581639)) (lf 4094009381) (lf 6375989319) (lf 25502392380)) (node (node (lf 29138736029715) (lf 139648178307096) (lf 29138736029715) (lf 29138736029715)) (lf 101167217803412) (lf 16711884953) (lf 3260687)) (node (lf 2214830101) (lf 1564735) (lf 69825498701903) (lf 3440961)) (node (lf 3422904355) (lf 11953868503918561476612) (lf 860201) (lf 3285391))) (node (node (node (lf 1286289) (lf 14227767303) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 12396644407632502292496) (lf 17249067247)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280873) (lf 14967070923) (lf 3277083)) (node (lf 2214846491) (lf 140200686117051) (lf 1144037465621479630) (lf 3293515)) (node (lf 774711505958748292) (lf 13356277897) (lf 909391) (lf 3449251))) (node (node (node (lf 1302673) (lf 11274616849) (lf 1302673) (lf 1302673)) (lf 4362477615) (lf 51132995624981) (lf 1157564759124410560)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 68725987057693) (lf 3506473)) (node (lf 14966579355) (lf 141300197744825) (lf 9445746397716005191888) (lf 3473751)) (node (lf 1035923583015338118) (lf 1044953874766004360) (lf 139654017630414) (lf 3441023)))) (node (node (node (node (lf 73733) (lf 12885991488) (lf 73733) (lf 73733)) (lf 1400875) (lf 14027432133) (lf 140754200363192)) (node (node (lf 1543675923) (lf 17046683665) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 188021991850006) (lf 3211529)) (node (node (lf 7969822190145161560200) (lf 139653412798566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 95509714830349899516968988) (lf 9298167940976811344028) (lf 3506487)) (node (lf 123708011454621) (lf 5033746499) (lf 1071984270166769830) (lf 3457381))) (node (node (node (lf 1630343) (lf 1105937) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 14027448519) (lf 208915598639164)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 4228276247) (lf 52233044189259) (lf 3522835)) (node (lf 6241624093) (lf 4362592287) (lf 6376087583) (lf 3424579)) (node (lf 1351717) (lf 14295867589) (lf 136904835915945) (lf 3457393))) (node (node (node (lf 1417349) (lf 15033171975) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 1008921229322190992) (lf 1153061708313116862)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (lf 136902151184537) (lf 53332555817037) (lf 3178789)) (node (lf 2080595991) (lf 1144019871287689374) (lf 1144036915530023070) (lf 3211601)) (node (lf 3154452519) (lf 14564335813) (lf 7449927727) (lf 3187075))) (node (node (node (lf 1433735) (lf 12482723857) (lf 1433735) (lf 1433735)) (lf 4362477609) (lf 1531274456545771540) (lf 3187075)) (node (node (lf 1261025489527685140) (lf 123159530176596) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738222026805) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 8191210140627843104918) (lf 141300197728441) (lf 9445746397715736690848) (lf 3391835)) (node (lf 26940786663433) (lf 5302214723) (lf 202317522337840) (lf 57349))))))
set_option maxRecDepth 524288 in
private def p2475850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16442fe85ff03b206b41cc8413085608cc109874310fa073c16a86df0dc21b9443a867f0d061a2c557867d0d3e1d1c0038043076e02e40804aad875a163c04d8099012a01ec03c88410b862ab23a1c1f90ece1c3441e88070116183c3e887d50d361a4c38b87a50f7a164c2c885fd0bfe0e64209842b15721a0c34086a70e86001c02a83b7052602ec23382a7027e11fa55cc24b107a022c359870700ea0a0455bc33f01de2ad614682c69567062419f836c93d3030c4f44ab185fe0daa557c83d100e022c07080e512cd2ab610b83f103ee00641e94aab83c6164a554c5c1042d2a9e3528054954b0c4431c8aa393be184a550c613153f24dc3ea4a9d86ae0e4254dc4611533030c23f4a9784aa089a54ac4b111312a3e24d848107862a3a4a7c67f129d2a4e18886389523030c1534a8f875a0fc2546c221044a133426581210246100c1fe894c8ca30cec32847538fbe1d4a545c3a7083a0f02544c6390fc62a1e34d87f1127d2a1621283c09507189c31489230a5a2432262c63d0fc61a6c3d787c30b8e13143054a8185b6068408e4a55865a0ad238aca550e2929fe348878f0ad529f63e9861094f71fdc53cca0f0c1d29de022811c94eb14a42b54a73869628ba538c9b50fa52966022811a94a70d043264a0385b218824fac7990bb61a6c3f886548de318d4156c9a90fc5080e418820313ea2054074880d00460084378828d05521c4438986950d2e1e7c3b682ad0c4a169c51e46f18046008416f82e1103a204414682a90e1a1c4c34886970de21db4501861d055b12bc5194203906227d440a8203105219cc336881d055a20d2101ca5901d22034101881d0cd220e425b85330c46169c2de8a531059080e074880d096e080a537c69b0fe228ba51cc7e70de1080e52c89f5102a008c010828d05521c2c386869b0d221fc4378873514da20e41018a390c4529664fa881501d22034011802105be0b8440e8811051a0aa4385870d0d361a443e187f10de21cd4101883914d6125430542038046007c13f82030586198452c836894db14cc535c3410c9d29a64c7849a94cf1f5c3ba4a65904227cc3b586950f3e28f2531c4b70c4929863f9877093eb03a440682d913ea297e25b862093eb297c30c89f494bf03a44068a5d85b2282625b862293eb27542de8a0913e929264c0879893eb169c52489f48e5f1adc3db872e94b70c0431b4a59862220d252bc30105ed28862168a2094ab185c34c87dc8d770c84159468f80ea1a3c35d4a538bb628f4528ca450c95293e34d87f1149b17543254a4b8ece1f9c3c74a49945a28f237cc6990df1291e2f7864a8de71f5c3794a4593521e62521c5c30c45290651d8638947f14dc3294a3d804a008c2c44a3b926a1c3a51cc5c3102128de49a8768946b176c2c84a3393e62082518c5db0b52164a517c5330c9d28b650c86f0945726a43c64a2984d60222513c6930f2128963b686390d2e1fb24acc9590fe1288e50e8734944310bc32549f58046007c2d385c313e9287e1698620943b1f9c3864a1b941a192a50cc7e70f35285e08287db142b1e5436649af935e24aa509c98d0c99284638b87f30e65283e34987d4941b26ac49546d18fbe1b42505c7d50fae1cda504c82d03c62042503c5eb0c99281603a81270d661b4e3f086d29407169c011801f04fe082a500c4ab0c4527fe2d4858693fb14cc4fdc5e50c9527e624d84390c9527de2f0864a93eb081c40842ad8046008418882ad13e327c438749f3804a00844f449f18d2627be3f4863693db12c42bf49eb8fb225a42c949e988c212024f3c3010c711bd634a86f4877b0ef424349e58b7e278e16e861e93c3185c31c89df8fa627763f387e493b719cc30e4989804a00844c449d985a6187a4ebc6910f4d27562e189b293a7170c30e499f933e1bd24e8c99b0e2d273e34d89cd8fe219324e5c5c30c3d272634c8714938f270c3b349c58e1a270e34889c18fa6184a4dfc6970ed926f6337862093770aa44dcc76d136f1e5438949b58fce1d9a4d9c2d70c4526c64b18710935f1f4434d87f1131526b630b864d13571f444d4c7f30fe1269e4c087d0934b16244b7c96f0c29268e3ea87d70f7926862708638933f1f043ec499d8fe2266e34d87d10c251bae3e786ea9333096432647238d361c8a4cbc28f132b008c01082a8932712ac30e49918792126c21d8590931f1dd44c6c7d70fed1d3e3e7874e93171794326498988c612024c3c32d0729261614783070549260e38589818fe61e924bfc667096a18824bec249044d25ee3a987df0e8125ce224897292f31d9c3cd84810b1202d40df82b892ef1f8c4bac7f30f5d25ce137808892e3174c489496f8f361f9c3e9496d81de03b44b3496b8e3a25a63e087aa92cf07940f3893b9276001a4b2c0b508fd258e34a879e92c303a4163495f83c60b124aec9590ee1256e348870d054d256634d87649297001c0e6894a92af1acc4aac05512a71a0c35349518ba6164a4a7c67d000d2536003894b80aa19f43ef86a492931f444a3c7f30e2d25162da85869283250435849438ee21a6c3e8860e92831f7c3ae493f8696193249ec3110c6d24ee03a86810fc21aca49cc6b300e924de31a89358d261fa2499c7c30fe61f42498c5b50c2124be0e882b6925b0354246492b8b5e183a494c5af1201249e2da85a91235) (ReplayFast.packedGroup 6 0x1a5e575877901d20ce414a86970e3e0b1a57cc9c71449266e4cd877095ef1a443d885c895eb11845754af381862894578c76515db03a434d877109392b7e57882a6951f09fc2ff479f8a9a15f234ac46108f91a4e15784ab0962222444886930b0e1e643cf869b0d2a1fc43b58a8f15bd1a4e2d386930962224457685290c5a2232578ca610e152bb625588890b4e1a4c25b8875096222442308aed0d361d94547ca2509e2189c44e4693896222442558889114214cc5268461013602543f887f70d361a4c3b28775151d29462ea8a510b0d2bbe522858695db1dc4575c0e909392ba63e986910f36161a573c2d70c3d1a9602a84050ea61a92571c5b50e752b262d589338c1624cc30a4ac5895622623d7c69b0efa1ebc54685c8944b118423f473b92de161a34cc6990e7527a62e98aaa8c3711842788a2508fd0abe15786910d921e9c4e188991592186c0df89e910f2072c43e8ac5096e21d2562c885158a02d40748ae2958b06fc15b461b959222144e18899055e1a4438c861b10fa0b6443a8ac511022b9619c8ae1852a2582562c9c311320abc34887191592221430d887d05b221d416b88790ee61b240df80e915c602d415c8ae1075a2b12571c0ff032212c44484ae185fa0c9c44e85b70b0a24d431b461b8c3606fc04c8095039621e4170821710ea0764146869e9593270c44c8ac905ba0b4c43c81cb10f92b264e18899055e1a443d381bf13d221e42db82af0d22270c44c87f51592187c339866911222b7e4508ad98baa2b4e299864a959306fc15786910f4e270c44c89e90b7a2b22565c295058d2b2615786910f761e9c44a88790ba6164c563c1fb0bfd27a604c8095042608740ec85a70b7e254444a4935926a1e724e1c9c3055d19f619b834b07220c94440463b8bca164a2c1c5b90c1d0abe3cd87e50b0621e40e5887d159222642dc863b0cfa2b1c17e82af13d22214196889d0b0a2b6431e49e98f8a1f942c188791592226433e8ac713d20d8c17349e985fa16e430a87d50d261cdc3e8869b0e2e072c43e8acb05a2221417e81bf13d20c9c304888106722b3e16281fb06d12b1e31d8ac7095a21d2563c58310f2072c43e81bf05722b2444c858310f216e430a87db0d2e1b343e8869b0ee21c5c31d80b501d22b1a566c46b129d2b1e04c8097020203fc0fe84a51122064444282c90596182419b849d072214cc2b288a10cca25e6550889c8cfb160c43c81cb10fa06fc33e82b28cff0ce4163467d85fa160c43c863b159222643f28acb039621f40df82b7016a035443a85b9039621f456984a5112118ee56488990b0621e42dc81cb10fa070c0e487e50f8a1e6c3b381bf00ae202c444846115aa18ec448867d159e0adc15980b505fa11fc259887501b6027430a8adf0faa1f6c44e86930d2e0cb439b86cd159a221233ec7670f8a1f942c188790392070c0e5887d15921e6c44c85b911122b5431d8461037e20f4403808b00ae202c56f889d13d221d45638ae1057225e406d83b3013a001c33e867f0d4a0154274862911192b1e56a858508fe0ecc5634ae1837e1d9c3cd87e50b0621e40e481c3039621f456488990b721f14444846115aa18ec56f889d064e2204305829d065a221417e89e910ea18543ed86970d9a1f54349873715522b360e181c9107a201c04583b308f6001c33e867f0d4a01540c58acc95bf22444448ad508c220f4403808b00ae202c2c283b3096621d4563847f09f60154352867f0cfa001c04e80db15bb0ae417e86368c77222423081bf0ac212e456e847f016a0adc15c89e905fa18ec44e4add88c220f4403808b09e213cc44e80550d4a19fc33e89e9159e0acc1d98327000e220414e860a93d3044c4f482b895b713c431a4ad989b62b5e1d6848e939b0d044e64ad385fa0cb4569888495ab0ed42c24ad38322185c3ea87db0d261a5c39b86cd159b0dbc10081049593160c43c81cb10fa1f943e28767037e2b245664ad18e2e1fcc3634acf88c2120405a82b6959b12ac4448461090202d415c82fd0d1622041938acb8c6e2272564c58310f2070c0e487c50ece20f4403808b095612c425b8889112221d41da83b308c22b1c23f84f300aa1a9433f867d000e0a643054ac589562224230809b012a186c5624ac7907a201c04580b9018225324f4c32711021a2e14a860a8d070bf41594583837e026404a8683112a160c44c85bf042e08740ec82d705c221f443a828d13d20eb456384610d152b1e43a809b012a03a4164871f0d2e1de4562c49f15870f0c1f849e98ece12ac4f48888957f0b1455dca130e35160e2c1879b15512ab60748874955316d42c245838d06160a340c7e10d01160e44a81bf013202542c181d91551160e0df83ad0b06183c3e8869b0e2e1dc455d80e910ea1f5434987370f622ab41628abf05b622141a0833911422b06317888092af255c03a4abf813202542e0821c955b07e40df883d100e0a5414682bf155a220443e823704660b5435d836911092af630482c89577026c04a82c90b820fc43048ab98786127a557c0e9093d2ab60d882950532073c36f867f0cfa1bec0038a978736171c54b85ca8e8708dc119836e8d3f03a416446838ba61a0a345c4ab11111a0e2d481f90f3606fc41e8807013202540458585155a226430787d10faa1f6c34d86930d2e1e943de86cd0b26)) (q (ReplayFast.packedGroup 6 0x84a5edc4e115412f561e18bd497b301140d084b30239087e10f85c897af0eb45eac44f07dd1ee617e83250c6e24123d2c7b90f490c8e190832301b92f4e23488fc97a317fc31b85cf93ba1eea2e6c5cd00ce173a3a5c7df0e952f3e2db8a8e979b0a541a582f686bf0f442d0435d86be020c1ae4bcb8fd21e4427b8639027215aa509c3530f53151c327451994261ea228bc8c31232239413f833b06d1145628c851700d1144e289851500d12f26215849a934f16ac30889a70b292f1e15b82b3029e036a5e2c62d0c6223b25e1c911178318bc4714bbf852a0ce416247c58f8a182a514c03d14512eee014802d091929fe0e58bbb16751a2e3458a7f15d52ef63ef86b0977726c41524bb9874e102a5dbc4ab121929262c88a490b092ebe3058a7f09352eae014802d091d1a465d585750d212d9e14782a48aeb1474314857495f703e45124775851a25822bac775112a174c2ba493784fe181a2bac4db0eea22742ba8baf176e2d9c57d83ad0f3b161449b879c96cf1dd444a8575175e2edc2c887a70fce1f945b34bb78b4e2e8257dc09b012a2bea5d8c5a90b0927b631a889c8aeb2274269809b012e015c02d852513da1dd444a809b012a136c2ba8667114216a45c4863507861fa41f787d7075a1e742c249cd8c6a28dc23e47698fae1da23bac5bd176218745d887750a3a136c4e688890a0218b4448889d11422ed62998b48939b2ec43ba889d00b6015c26d84730a4a18d433386730fc6228444287f30baa27323bac51d0136025428285091122222430e84610cc222842ea85330ee92ebe02b805b175d2ece3eb879c9763016c5d58057175f12c42558524975b1de43ca87fb0c952eae314851c8d971f5c3654ba98cd218825d3c19104fe0db25d2c28d13862a4a5d1c5ad16112e2651a8b570c692de62f28aaa93871fa459382c6936f1cf439047718b6a270a28ec4d30136025c02b805b0ee22e2428e85230afe26dc5bc8671114222644428b418b6a0d042ea89ac8eeb192c3fb87d70eea2d0424d477792d21dda5d0c09b012a210403d83f507ee0eec1e94b9f8b0a2e761d683f69737183c4d5c9ab0c9529ee53d864e973318445cac7d50fae1fdc4fd4b8997122e545ba4b9796f61ce25cacb890a1e224444684db0a5a18ac44085d5107a022c4038a4d0fea1f9c3bf87b10b9211a4546467d8132025c33e498d8bb6182c325898d0f8d2e4e2d48a35164a193a5c8c52d14992e3e592864a971b16f43114b8989a6026c3b8809700ae016c290857f111a136c5c48690971718d43f487d70eea126a5c4c89d0cce22845c3c53d16912e160f6859c8fe31fcc3f88b838baa19325c0ca790fd12dfe4a1849a96fb1fe43028b7b8f821efa5bcc66d0afd2b163078a7108f926de331857e8edb1db44db82a6952b0cec3264771958a1dc454a4b7781d22bac1a08b7396320b1a4c3c099012e0b4c4c3477180ae016c3b88b730a46223429e8b758c4e228235ac6b500e92dce2528ac496db2a7c3074771958a2234234861309661f443f9877116d32bac43a4ac5911a015c02d851d095a2b1443a88910c261f443f9877116b711a42948aea96b328ac2b54a278322289c2b547938f2a1e4a348c69111312d3e309889892ef25dc2e44a398fa624aa34dc3cf07551a4644e84db1541196607480fe89a72d6432c84d28cb7025c04a84ab05b22d3a269cb5916d22264269807b00ee196c30e84a70c5a156232dc4db16b622745b488990cb6221451c887d0c6a196c4428b691132134c29384db0fc61f9434d86910ee21e3c5b68891094e1404501888d10ea2dc62348aea96db15ac0c888750956280a5aac5d10bfd28e618885c310f209fc2d385bd112a078c0e5863f040a28e43f2465b96b22da444c866916b6227426984db16aa0cdc1ab8881052a2db45b5863910fa0bf4169865a96db1f8c34d8717155a12ac3104aad85be2ab41634b5596b22da444c86690132025c1c9839105a60b7417e887d10f20a345aa8b6c96df072c1524b6d85fa2d6c44e84db0c71196e04c80970716196c1ca4b6b860e18e25b4caa316b62d9e44e8b6589b618d25b1c6910fca2a4a5b0c6910fca18d25afca610f192d762d3861096b7134c03d80770a12143c2ac4b5989a601ec03b855d0a02157a5abc9810fc52d560e58b538fde27241524b518fe21ee63f987b8969f035408f4b4d855a18e25a5c635055a192a5a4c6f114992d1e4ee878e944f289c3074b458ba616425a1c28d05492cf605a8b3c96830f0c1fa4b3f85ca03541734b3d875a123259dc1cb0b0d2ce659a860e966f184c59aca4f0fa12cce06182a89663169c2e18aab10f12cbe2e1887893af078c305859313ae1f12596c34114d62cae1628b298fee2c9e3eb871a964b1fdc591c7d70f512c862de861c963f1fec4df847c938f271c23f4b1d8c261f443e1c69b0f861a2a58dc2ff05ed2c663bc87950e3d2c5e34582c50f8a1f9c38c4b158fa20a34589c69b0f86182a53fc7730fce1f123b3ca7f0ecd2c4624d895d08f9270e4e18586961f0eb41f744d380f601dc02d805709a6148c313855e95db21d43098aed0fa12c360c886130ad6289e51387d496170bf431c4b0983961622583c34105952c1613f8208960703a40c8849d16031dc434d878d0ad52bfe0e582a895e711845794afd94c21f4257dc3c307dd) (ReplayFast.packedGroup 6 0xadc15a823f03ad1f9e3f38634904f12ac5c6480b851e2dba402c33906d1200614a833903c60b143f9ca1106d11f9e47284e111c51f860e485868fbf0a345fd47d78b5a29fa3e7c5a91469006e411801a8f9b207c3e647cb906e1f2a3e4c82b0f911f1e41987c68f8b20ec3e247b7902e1eda3cac80f0f291e2641787888f07204c3c1477f90361dfa3bec8270ef9022640580888ef3202c3bc475b90121d6a01cc027007100be401802e8e6300743984047804e011a021c08d0062010a044c8050111004e009808880230044044400f801e022200dc85900351f3642a801a8f9721b400d47c990c2006a3e3c86900351f16438801a8f6f213400d4795908a006a3c4c86500351e0e424801a8eff214400d477d90ba006a3bcc84100351d6e41f801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a398c80100350206040801a807700ec00d40558e620152003c731000d1b9e39886e680eb1e2403a46898f121a223abc7890ead1a8e3c486a28d571edc355468d8f6e1a32343c7b70d0d1a163e786848dc71f3c37146c38f9e1b0a350c7cf0d411d563f087548dfb1f8437e46e18fc21b8237dc7df0df51ae63eb86b887471f5c1d1473f8fce1f1220cc7e708311cf63f3877e8e4b1f9c39247298fe61df2056c73d01591c0e39e87288d9f1cf436741418f2a0502357c7950d5d1b663ca87828d7f1e543bc460b8f9a182a35ec7cb0c151ae63e3860a8d6f1f2430544198eb610621d1c73f07450976381825c82831b640a040ad8d7e02b2357c6bd015901d635c80748d571adc03a40558d5e0152354c6a900a91a363558054800f1a3400346898d12001a343c687000d1a163428006971316a45c4496d806625b24b3c03512cd300e309891492830b844a047b985c21ee25ffc5ad1675064e0478192832f023c0cb4195811e0652064c0210191032e01080ca8503024414041cf8046073a0f4c03503d10f2e01b83ca876f00941db44578126115a021c01f0085031e01080c697730b4c35d49878cde261a542c02d15090f4e01f83d288bf026c22f40d98052036206dc02901b5037601480dc850f0264143428b81320a2a0d1c097034506a604b81a8808f00e4023497d845a25f20d2c097034925ce01f897281e700ec07941f3807a07ca07ac03b01e90a2604c8288834f025c0d341f5807a07d20fbc03d03ed0f0601683c083af00ac0eb441d883a2ee25e1cbc517852a2e0168a8a8b470b2c16381d90c122ae42d14bfb852e073c2c346b183220daa191c6b106451c86390873d0ffa2e0a5f7cb510c991ac635986b106470c8c1ab8907066e2fba5f9caeb11552fbe48187c18baa267432646b18ce623fc1918357120e19bc35889048f6b1f043da432386462fec5f98bff17dd30061a8864c97ff19a43378673120a241c35888fe97fb011408f4bf393ca2fca5fdc3230b522402387c7d70e1d2fe617e8bf697df240c2da83228f631f9c3d846b385ba272a353c5eb00ea1acc3f086a717dd2fde3098bf597ce1f4a5f9c5b512052ef65de807497e313dc18c863897df18dc31a8319062e13d402a425984b609641624bed86a614e43274beb817e0c641534be594f21ef2356c0550f121ab25eec53d08d2126a59cc4e111f91c5e14680e905922c6425046cd858603fa358c63111fa14b42708b4886470c8c16e890305b622ac16788d1051a07e41b1862f120e03a430a87d10fe61c5c16388571042221c3ed87950d9a0d441a98b390a66151403a86b70d621edc3ef86dd0d3a010c0808103017e065a340c681000d1d1e3c4874692a70a0402a89530e0d2f6602a83b70d521d163e787448fab093412582c48f7f1824575470d875a1612191c32304e61c3448186150fb21f043df862f120e1c6e2ea85fe8e1b1c6c4e54323864622ac074871b071a0e4c17e83210302234414689cb120618543e987d10fb61f9c3f987950e1a1c5c36682a505922fac0df8bdc86471c6c4a0890306462f6447f860f0faa1f5c3fb862f17dd0c8e38d8941008a208c317890717ca12cc0d0811f06460e3a4a0c5c314c50d56164863b058a03bc1aa8592822b011408a471b8e3609cc443885717da240c30787d90faa1f043eb87bf0fee18bc4838be50ac219c44828aa10c0e17fc50984151442115c2f1894097cb17545f24bef95b2241a5f6c2730cd219cc48388ff0baa2ba65698b510bfd1ee602284b702391eae47e879b89c218d238dc79b0f720bf4190832511a22414146871b1206183c3e987d10fce1fcc3868717054a1eac0df81d9043a0b240228a0981d222aa38dc28d141222ac07486370fd21f5c387871b054a0b240df81d904291ee63cd838b03021ee4481860f0fb61e543668beb043a06fc57447e595b223fa3dcc79b0cd219cc504890711fe22ac299863111fa11a4526898f15d51e6e2e189030c1e1f4c3f387e50f72170c481860f0fb61e5436685c112020e2c0c08beb0c5e1e6c4834beb8082011445580e902052fa6156863697cf1f9c3f28636864702bc191479b8f36240a5f2c90311fe14cc5cd4be383ca164a397c45d0af10d562ee85df00ea1cbc1aa4941928201d25f0c1bf0b0d2f7e2968b9a8f3724c42ed879a8f570bf41c182a5037e08523cdc7d30fb21f9c3e0879b0f7e1eac2c385ff0b2606fc1398bdd83b2))) (q (q (ReplayFast.packedGroup 6 0xbfc60d82f705ea2d9c15380a1035e049c36a86d70d0a1a341d984ef07f6115420c4c7988c21ae2528c64b0fee1c3c63f8c7914a131fe147830518fb03141534c798ff22dec3fb828f108e204443b81c518ee2a9c63186b898371ff434c87f50e4a1fdc387828f06760bfc17b82f5054e0da405081270492306a63ac1db18ea18a463c892498f7004c007803c98f314cc60c892098ef11542fe4715839616e438a8b6698eb076c25d8629124a14cc4368905051e1fdc593813111f20d2c1638c4901d222d2098c7fd0d321fd439287f70e1e0a3c19d82ff026131ce255848a98e3175449f4c6f84e61812636c4f309de25520e3c28f038d31ae2ed893e98d30d34633c5ed0c9931964d882a89377030c4dd8a9898c71194233894e98c3162423c82a885e71ff434c87f7164e1c3c14782f298bf118c26e8a8c98bb315439f8c5b88e21a1262cc1fb18290d3e1a7864e98af224c4318956967b072c50c8a1d0b122cf41544c5588de1cfa629cbbd0e813146308891a838f0c0c0e382a4989f1d2c3a047278e4e1e0454682f4989b0d2c60a4bdf923a21b41a581e316523052567c27f06d11d4616f862482630a9c17b86b106d604c40508157024e032436186d48d8b0d2c16342f386760bfc5678b6683b70ba43a881db182e1b1446e88b911aa2054425887b11b2234c2dc84690c1e2f7c3e987d10e7a1cfc53089a905360a7424d849d0c9e10e40b2834d05e61ad4268839f0d091b1660b86c511822434625c1cb0b721cea61dc34f069a255a362c28f08d22c4c3e886c5186f184c49146c5851e30da0edcc1703b51a1e07c856a83b711cc0ed8911104a216c46088d303960a3c43687f70e1e2c9c35c846b08da0d2c16282c716ce0aa40ee80e9060a032434386c49863103443641db88d230c40ed833708d2312c61d88dc98970cdc234828f16261af439f870b0d7e1fd432788cb101623ec6248c4795d622da0edc46903b623741a58c3b945e10363fb82ed852a1ae212ec1231299076e234828f18760bb4623828f08d2183458986bd0e7e1ae45d7878d0e161afc36c87190fea1c9c01b8c450ad215ac405849d099a132c327842b081a06040ac88fb04060484091839f151a0bd417e830307222a9c1398bbd129e09640ed825c988f0a3c234847316261af43c6870b0d7e3114623849c989312bc61a42ed851e11a42398b130d7a1e3438586bf0db2311424e8c47039611a41764c478c1a080c0e5828f08d2138c26f8aeb01da2d9c15480c906061b0c35442ed899a0bb45b34c458126023c2b74c31923230c446a4c338e7a30cc266488d911a004c00780110ef9200613f88009887189c4874c41852a1cfa61fc61312192dbe2348b6e986b0b7c3104c2f88c22dbe61687f48ea32dbc30687510c4e2414475890f122e236c464852918691d4660b8c2f11ca23844768819109e21fc46688e309ba118c3a889b50e7a11f451284cd09960ecc06280bd18661afc53087fb0f1a193c325856b02b610d412d8c3d98360492619c49d02be1cfc09282910d0a1b523a8c8e111ca238c23184dd10fe213c3b9878f0fea126c24e85690ad6193c325842b02b2096c34786ab0ea21b5c61e84cd0f021da42ed8c32987b05640528131024930ce47088e308c6239426e847d07660f2a617cc171866237446888b911aa2054425887b11a613742318c2f136a1cf423e84cd09960ed41d98121024630f424d86bf0ff6193c179873e987b286439f829b0d0a001c35485ad0fc130ce1478c171866241c47e8c3788d230e2619c28f182e30cc2318c371877232c61ccc1d10d930de2318c170c1a30d46188918986b118c26e8c350ee61e3c24e85690ad6080c0ac80930396118c14786b90d7a182c3c089bf139213342658a2510162d9c090840d01860c0c0c9868d0db930d62318c2c800f00dc21883cb000e1d42619cc1712221184618cc2d185f1fd44364c2d851e1cfa615c4ef076a11f25b7cb6f1856189c4904c2b96de30ac31388ea985730ac47e88d108d230b2615cc2b0c4e236a426c295109930ae1478c2b08c63082616c28f184330843094c2b91822fec2dc8a7c985314a44694c2797f62702612c8ff184714a447e4bfb88c21cfa5b7cc1717f6240c48688e911b2118c1478b6f183b1ae43fb4bfb97f6305c61188e511c2213c43f88bb119a238c2dc84dd08c6183c5ef87d30fa21f6c4da873d14c226a43c98a25099a132c24e864f0ad2031405e8c1c98472fec60b8c1897f7248c4768bfb12222374234860f051e308639f87d2983f1b6c0c94c1d82be0494214825b18371b4c49c4c19933a21b2405c2ff1015305e60b85330a7a242260bc9190a522442541ca831229305614a82c498272454270890c9823110422383f4981f0ce41808368981b16dc45e4c0b88aa114c4ab4c0981ae0cac15a4c0781d21282602c91909c224425fdc5b9119507c60f885a496df23a443689228a43018402e8521175515b60c8856c90e321b44384a7f923e26162e985c690e329ac46f486d8696193a434c34b05e9156e0158029056d155e2ad80850aad219658c82c890c305ec07a485d81d222b23f3c7e70c6a18dc18388d509c2234a42cc77d09c21f2241fc015107d215618389f11089214601f803d0b4921360f1873f0b2a212624b82c8908b072c4c248418b52231241fc0d1106f) (ReplayFast.packedGroup 6 0x4c40ed8c030a2e0bcc48b451785d219bc479833b05fe1fc428b42f386960bcc5c14c5593ba1c6251dca3b054d307e235849a826314cc0984bdf84f617fa57fc093181504c609883fb90da0bce3fa818993ba329a098cc0303b604c446482f3117e14cc33788bd05fe0cec423881110ee0a3c32787f50e4a1cf417a818918be23020c4c8bd108e204443b84bb051e0bfc19d864f0fea1c9417a87fd0d321fdc3878b67031208bc1fd42f38a6611cc09881db1806232433788bd0676211c408864f0fee1fd43fe870f0d32330431488c1051e0bfc19d872505ee048c09082f5165a0a9c0d98c548263300c0ed8131183e24141798c710a662bfc45a8bdf19630b7c5c64c3988c2126a57fc7f70e1e0a3c57f4c1f8cde307a3f8c7f10e65307e56c87fd0d32332461c88ee971b12dc5c64b9188ca1cfa0e0c33b170504c614784730262307c4358835121e14b45c888f906760bfc32787f70fea1ff438787250d322d9c15382f719820704090812318a92e466018131183e243c5c888b505be14b44138bde972332c45c84c1f9806076c60f87fd0d32331c664c33b05fe2b3a663c66f051e23c43fb8c8988d21ae262ac0c90d8231544a74c1f99120cec60f4c8983b6300c3378c88998b0cec3274cab887e117a644cb9111e104c66018473051e12ec1a58629145e1fdc0988b2711f2322445a82df058a078c413891c99130a3c4b04c0396de300c655891498072dbc65c8c89180532e64ce8a7293bf13c430989df16d52dbe6388b6f133a30bc4814aff81862bfa5b7cc71197232f45b74c7f89c631fa5b7cb6f1219330e14784690e7d330619d8cbf85fe1ac265ec99d18e132e663887f7141e32e465dc613124132e663887f70e1e0a3c284899d118e32e445984ad091602d457f4cb998e232c63fb8b27051e0d2c4b04c9f8b722c2263fc121099929be2f2891c94af064c3f3c6ab0db91c460a280b101b10ffe2d981e30c22252460a41db83b61c4446e83ff05d231fc3fa89dd0fcd0ffe38881db11ba29bc468887b1096205446a88b9097632c464f87f70fea2c9c4ee87250f622d8427a84f7052a0d2c65b8955154e295c1638c1501ca03840ee81df129e24e42f583ff0b8d295e65b88a5095e295a65bc3090c6d295e452834b09ee13d443d8815154e1b44310829505be0b1c467815f14ad32d61a58ae08d8b0a543624cb18e2223644ce8c9f8e22237453988d498ff234c46a852d10d929be46a834b14de31fa64ec3010d6131fe56d88d4980b21f4007801300221eda388c1db0e2231fc4658c05193d2ce62788b3898ff1c440ed8c7f118623041a5878698ff1c4414781db060e32c4484834b108a1c2c4e4872313521fbc17b864f09822daa60fcc170c9d2e8e5de8137183d28160a6811e8f0f13842968b6b0e2b0ab4327415f82be0294093471198fe1e1c46581db193a241c465871512460c1c5b58a050e22258c48384ab09b6121c1d68b211746247a639c5ad0b11281626d828f054e02d46394715860e1c523c3c4bb03b632c41a5888f10be0a3c1838ca70fd21f8c387872313520a9c17b864d0c9e281c09980a10bda058c50244fd89fa1a343c34cb39546329a4e2c9c5054d32c60ed8cab869632aa657c0110f0532b600887c6995729bc6534ca98c26219a653c3070c6d32963f687930ad5328e2f58bbc9943008400f80e9020131fe0ed8c7f12323284465415b82b615aa650c4f1193f2dac64ec7e90e1e211263fc1db0696327c63f828f060e151c32787f70fea1c3c53389dd0e4a0a9c5b582f708ee057c24e4c7f918612ec64e888f10520a3c18385ed18fe193264ec8c3111e20a442f84bb051e0c1c6508a0718ff1fdc3fa870f13ba1c9463f81c716d60bdc27c8c9d0da22a9a650c3070d561b5c31b828f0fd21f8c3878723193a0bda64fc4f116d629be53787e2855703141554c9d851e31fc15380bd024d326e4b486b693f315144fc4c998872126a534c54514d2291a644c30717e931b629b8c8883b7076c4e3c8dd11aa22e41a585b70a66193c3fb8bb3164e1fe45bd89c698b32f3c46749c78b0e175462c85fe875f2ef449c8c6d075e11944e343af818202e455383af0d010d36299886883b7076c1a68629122d31d62938b3688cb1194233868085e723e419d82f3145d30e6147853308c230e21a6cc75069a11841478c97919632560e585b719232c4c3cc858688ab1cfc3b9434d88aa32441a64c8d8c2632343e94c93811a02441054c918696072c517828f0fee1fd45d9870f1921322e30987d3136a322a1a6c28f118e184c3e98a19143a0d34648c2a9185a11e42c5434d908e204443b81cd038a17541a644838906318c1da8aa6991f2ef449c8aa718da0ed4241434d8c261f4c50e8c7f0fa226a44da864b0c9a14e429b834d19172ef435a8939154e31b41d78c8b0d09323650e8a19051e072c2dc8c611859322e23380bd138d0ebe23283af08f93226510856888ab175422a4c878bb623d222ac53308aa192c642c7f719072ecc5284a6385be298a640c4b71641306e2ff85fd04ea302a528c1cb0b6e161a22ac5330baa11521fdc33b07f6193a434c4610939062617f818906d5115632587f50e4a0a3c22a8303044221a222ac64b14a21fdc593828f0b520d2c16388c5164212dc20cc0e911450fee3fb870f18fe1fd4392828f0676)) (q (ReplayFast.packedGroup 6 0x2164550419b851a3252079cd770bea0d6c02e800d00160024313862f0cae18b432e87cb025e1df40cd852110b203ca2adc0c3137112e6014802b1af50436014802b0c26277c3e9881713ba2c2c15c40f38012002c0068823105600a40138529021a12e40bf80df01e6127408f86bf05be1f6c6ab44b9805200340058009005606643ca8af3102e0adc1be82b8821b0024005800d104600a4015810d03321e5425c8af31af9043602f805d001205fc079810d0ab60cd41c7419b8c5a0174004862f025e197432b86270bea0d6c030819b02fe03cc564cd670a4612a45dd49eb8b6235d22fac5f51ac91ace0f189eb0b0517d60068009001617d43c48d770c5e206c14a8009001600343598ac90f8d3606014802b1aff0cb415c4d7d902e35ee16982b69acb022400585f3001a00243c48d65106635dc359c6690b5218bc40d82951aea1acc4094d658112003400580090be61e246b2862f103635e614a8ac89aef003400580090c5a35da6b2c02d00520034005800908c211a400d877d091e142426d8d649aef11a43be4d758ba6275a51fc5e1147d35ce0148027034212cc08b4d7181d21e5209cc36d02720da209ec13f027a28926b7c5290ad135b62f085370c9535ae13b82590bfd35a6404801d08c203a457582c71a06341c24f4d67896615ea6b2caa10f95358e294849c9ac30d4412c864c9abf0034005800909b613c45d5801a9abb14242474d5b86820b126acc4750e7d355e30987c682db00240148027023e046c0b680f49aab03a45b94d538ce6287a6a8c2e10c41353e5b781008c3315f430c857893e327c41534d4d896218726a2cd4505e5352e2538bba9a9316f44174d478ce612c450f4d458b7e350e563878895bf11840618adf15d535060e585b704fe2d4439b83689a7f047c08d816d034d32ae016802700c20fcc65583f69a7b1cfc3b98aea9a770ed41d9894c9a732c4c3f14a5f85be297a69bc00d0016002407482c70e3e1afc57584691a6b18a43be432f865e191412082b29a6707342c34d3185b234be06a82b49a5b127c3bbc7770b2934ae1e383c912750cc6197833100d134a623184dd1531349e05a848a9a4b0e941e94d2399122442690c531180d347e39f871892b70b1c4ad87189a3b23ec19c88ec9a3723ec16e81cb11951f5e3f4893c86ab0a342d48bff0fae078c3cc83111302251c1aa480191f6232c180880097cb2f942fe4d1984a206cc11349c386820a344e1893c814b16dc13f87f50ff227745bd80a50c0d345e2db85d50b0a34565e78d1394321eea66cccd91675076e22b81db0ebd062e18a818b06dd1b461638d03067e2ef2052c63706260c541808635199a10540398429085610bc21684fd154e2f3c23486d10f7a1eec533873d09a2049405284a2999b18dc31a8315062610546664b519766161a328c65116a22f3a0b8c1710345344620783b69a1f33642c24d0d9122004400787c8929707144a54d0b862e18da5c4c2910e7d2b1e2d485db158e192c685859114922e243d38b23004a105c50c89dd0f7a161c31b8cd50bfa04fc11b80551442158c3b184569a17176c563864d0c96342c3de8b231462124c15e86b89a0f00dc6834d0b8bb62b1c3258437006e193468581690b5233542fe8bbd0eba34342c289630fd618d420a856308ad343621b84130a66115a563c5db0b521fdc3fa87f917662c8c4ee8b7b0b0e161451e8a31158e18d431b8cd50bfe08dc0d68417049604fc4aa86ad0e0e1b94140893d039d341e4aa8d069a17176c2d48257049a28c43d285fe93730c1c27382a7137211fa684c2d10d75341e21b8d0582d224e2681c2c704ae0b22680c0b705260a9a67fc04507e533f60088013007533ee0d0811e99f300a4016849099ef0eb42434cf5855226c46394cf38a82192a678c463099933be2d38b9a99db11ac39f49c5818627124e7c9cf0fc533ae061810099d319cc2bb4ce78ce631225b7c6cf0ef50bce1798b6e99bf13ac2768c3a986b1f8c39484ca8e071c0c3f74b6f82622dbc64288c919be30d263cc9bf0d7930d61478c35117a0cec17f864f0fee1c3c63c84b5094e228c54888be98f330d445e82ff06760a3c32787f70e1e0a9c05a8ce518f222fa672c50f091530d652687f714ce30d425a84a711462bd445f4c35851e0d2c52687f7164e0b1c33680e9186a228a671c501091532166428c7098c3318439f4ce18eba115a66fc53d0c52230266ec4611265336e5548a45149933664b186b699af00c401a81cb040d335604980910c0933460e58c9289a7134c6684cd3805200b4411850f0921134e04b809b09a61602668c097013615fa667c0370066127a666c45700aa1d8a155c28f060a0aaa665c3b51611271e4d48c70826304c44e34cc989ea18d2663c4f719830c2c31c4c9f84f6181a62fc2c701d2229257dca670ed22bec4344ac794622b1c2c346878ed2299c3c98a250d0e21a25a3cb470c69076e3f08954826304c40ed885511951fc66528b6a83b704c446581db124a1fc433788fb10170bfc13f880a900b09fc402480b98be202a646c6a10d51317e50e873510091fc609888cb12461fc46468906980711844834ad788c611f23f8c1311196248c2dd86110fa6287450c87d1124a0a3c0e582a9016a1fc4488828f08d22c4a3f8c50915ae327a3f3c3491271145e3f381948263) (ReplayFast.packedGroup 6 0x34005800900ba207c31387cb01d22e921b8c0090016003436987cb01121f1c02e881f0e4e2c34366801b06e214a43be472789b62eac36688228da70034005800901121f1c02e881f0c261f4c4ee8561062203ce395863e81130a3402e881f001a002c00480f310561b4c3e5808900c30c4406184f100c11b4e02e881f01e620ac146800d00160024366801b06e21df4234852916ee189c41d46cd81d2017440f8191051a202400e80c308c203fc36486c7136a28744a38a6115360a9c1638d0310d2127c27784f3061a341a079c28d01d21b3433680f301861c9c56f86d3054e149c26d8713142a12c407f81810af51c9e02e8573103d1b36258805d103e0024005800d0f960c44146802d00521b3426d86d3091a006a369c0c30eda2a6a366c05d103e0c44074828d005a00a4248882301862b7c15385270e161c4c4a38a15058e03fc1a081811076199c2bd4573801a002c004831105fe1f2c241c62b0efd0186153870f0fd22a4a02ec00d00160024030805d0ae503962318a9b0a7a2bc202ec00b00120034369883300ba022600d84ab17750176369883300ba20ec072880f096e02246558ac71a9103960058009001a00ac03086d310662ee43db805d10760d8c563882f09061e0c14680c303960aa4385894701ca1c3c3f48713142a26a44048803003a1c9c68589f10c6a077c18c84f109f21a344aa86dd1272065c3668a068907030c14688091006009c00e802b05ba16fc10c81d913e20c6418b87270552071443286350fd21da4241847e90cb13c4415867309621892393c7270e151b4e030802900561b4c40b832105711fc62ea85c88f0f07cc2d246d3801a002c00486d318961e0a391c4170c691b4e02e883b0da61e1c39140e586a60394163478789b6003400580090e561e1c3f885c11a851fc6016802707e60f0c43287f10c26256e57e849e8fe3037c07487f090cb00b4014800d00160024230848900351e1e146800d0016002425984a50c261e5441187d1138a13e427d894714c20c5c6b4472b9abe20aa393c9470d3d1c8e55086d380c20024005800d0ae718ac3e54371805a00a46ae42598d1a1caa030c05d103601841b88259101e20ec006800b00121f1c65c882b13a20d2c14a82c701be35ca2aac009001a002c00d84a919a50966006800b00121f1c3e5825900361554415850f17550966004800b001a1f2c6c0800d001600243e387b71076030c1a582951012200c00e86130fa61f4450e89a9128e0aa4436864d140e0b1c16281ad02ce09645c889388aab20ec0168029001a002c00486130fa226a4436852d13710dc6004800b001a01843e5805d10760dc44158573101e12dc2aa457390360d2c14a85331a6d1556014802700120b7c08f811b033203d21bdc4b7101d0dc60058009001a206c1a5829506e215541bd8d348aab002c004800d01121e5425cc73f0e3225821bdc81b06960a54006800b001212d43ca853d1a6d022616f808886e31184079c00d0016002400d84a719a5018640d805d00c203cc40b8371097220ca1b8c05d01e6205c30987d313ba057a12ac4f90c69057e014802b15b903ce006800b001203cc65987c681e70c1c41d834b052a0034005800901e6129c25a88230f2a043607480c312b503ce339829f107603cc16e82f281e7189414f883b001a002c0048d44811300a40138cfa80c3017441d881b06960a544048803001a002c004882b00c21edc3c383071abe2dac54487e90fc61c3c59389a90e462fb450382f705ea095449c86d3054e0b1c099815e80c3017441d881b06960a54404880300520034005801d001200ac25c82b90f8e0bf430987d30fa2277439289a9128e18e46638cb705ea2fb450382c509ea2a9c1288bbc80bb00a4006800b001200ac03086270f96017419b835706b20d6c04480f3102e0adc1b882b881e70024006800b0aaa1df4234855110b2206c2938307052a2024401801d0d721c9a02fc39b08090176006800b001203cc030862700ba1f1c293805f005200ac317862d103608a43be82950ae6205c15b82b905a20dec3ca810d0aa2154c044827108d203a457581d910c92c564db82c8821b0024005800d0f9620ac2908859021a208a2b9c62f10360034005800900c2189c02e87c70f963594317862710360024005800d0f960c1c14a80610a4e21842b9882315be1fc66b9880e8ae700b4014848f0ae62eea02ec009001600343e5852700be017433484b90c5e1edc40d83350c5a0a3418387f114be1e5456f8d4b00351fc6004800d00161df425c87b70f9620ac29088591046156c40782df071e06043f84ac996e62baa4dccd5d0ef90186079800d00160024030865d8c4e1f2a030c9b9105618cc6bb865f06ae206c0058009001a2c543db805d00c218b43be865d101e0684564465d851a1974411855b88d2156a52fc2df12fd26e62b086331aee197c1ab881b001600240068b150f6e0a346bd88330c5a1df4290882308c626e40618a5f101d35ee2b08d65954635926bbc00b0012003458a87b70cd6199433487cb0f8e16d430887d313ba35946bac62f0efd056e29a815a9acf03bc24e4d6590560034005800913be2dac00d84db17552c56014802b056e0ae458a83710cbd355e2788aa086371a34395831a962b00a401582b706fe0ae2585cb150c2919762528bba8beb)))) (q (q (q (ReplayFast.packedGroup 6 0x6444f1c0b50cb1271629e864a9373183c3bcc7d314322aa20a3c147025514564ce893e865f0cbc33287c50cde2712197c00900fe020419782d30f8e189c31587c50bf61dfc1a589b8865f2a94196832f001200fc03f80390ef20acc15a823b02a20a1c28a806904222a1421083f0865f0024552832d00fe0cbc313828705661f1410889e3138b27143e34aa580122a9403e807f1513189c5444ab1865a0dd40a482b4954b0cb41c682d30f8e271431387c49357175429e89aa951318ac1b04a0b885a34124e2c5d5005e1d6c39885b5133a293432681690c222f943e987d9144228643d88b7b0b0e16142e385c90bfe06bc209839b04a61a3c03a89390d6a1d643808681080a25f414e8c5c93731754428864d141a1e224a6c2b505720b5c0eb494b876a0ecc4a5483b893e10dc24e40ff81ce12740ae80fe906707240e1894c8523071414882a8905712c4590482394e2120240fc42f08ad206e1898636902f14f452648138cda3532407c4690a52126a13cc279039208120ffc10303fe0db2405c5e5152920262a1864e8fe711a43f948038786113c1f847f38a7a12723eac19101fd1ede33386208edb14f432746cd88d2358a2d1c4f10d290226337861e80bb13c431c402d88c2127a015c4450815009e1b48637003b277439a400d84ae092c1b4400b8532119c39f4009801a002c00480270f8e007401687ca80532fe415c401d801a002c00480270f8e017440f876d003a205c014802b0f6e16d415b82b91036185c17e82950fa21f744a38699058e0da413f881305aa35c2013c05d103e003400580090d9a017440f800d0016002400e8817005200ac15b82d70f0609fc16c879505720bf407480270fe60b1a013c05d103e00340058009003a205c014802b056e0b5c3c1827f05720bf41b4873513ba0034004800b003a205c014802b05720bf401382950efe1edc258808881e72c9c53385a2811303cc3e54027804e02243ea82fd0012002c006801d102e0a543bf87b70c6e1f2a3eac01d102e00a401582b88f6f00a4015815f864e0ae2044c7e90fde283c34c861310661db4044402d8c261f4c4ee801d02be205a013c00d0016002401680268edb0024006800b005b0174366881e804f007440b805d103e00a4006800b001200ac0138b27136e1cdc3ee8613005a20ca013c00d0016002416380270e6e283c3b687c7003a205c014800d0016002401582b701d2203c16a85830f051db6163801d102e00a4006800b001200ac15b82d91ae114862738638804f0b1c06f801d102e017440f8029004e0034005800900560ae417e836b0302045c6b8437b88c6139c23f4089803a205c02e881f005200340058009005600b615b82b905ae0bf45678782803b017440f8029004e00340058009051a00b44078089003a20ec1a0837b0eda0b1c06f811703021f543fe86990f6e14843bf47d580ba207c00e883b011229b4415476d811220ac00e883b00ba207c59387158fee29b21bdc0891056007441d805d103e003400580090e2a00b41bd47158f8e184c3e889a914d91486006800b001218ac31887cb0a421df438a8822803b0024006800b003a35d2393c30d054a05b61198368815b02f4056401d805a203c006800b0012007400d84ad00120034005801d1776006a00ec00d00160024016880f003a05b4393883305c21e0c02e880b103d1c9e02e881f05fe0ce4016880f0052009c309876d0fa206044a38726803b00b4407801d0c2612dc419401d805a203c25b805d103e0bfc3e98a1d16ce0ce43e88947182a06b40ec8ab7051a0c3c3ee869914c2022441584611012200c013800d00160074004802b0f8e0da413982330faa07ec64588130a62085c24d85c107921e22430c4370b2115ce5b1873489071bac0f440898ae620ec31385731076003400580090f96022402e881f001a002c00483391ae9022602e881f0622120c2b9883b0cce0024016880f096a02244118461051a00a401389b906d6060408b80df10c22e9426d857a93731ae439b482f86220d0414687f70ffa1c3c5938699054a0b140fd882e8e2b139c29e8715152515ce241805d103e0d04006800b001200b440784b502da0b843c185731a81219629e8b2c905f0c441b44483805a203c2598482861f0c3c63e476d8c26282c1b54483801a002c00487c7005a203c01480270c261f443ee89470d321db424187278e4e045a241c05d103e003400580090302120c3dbc33915611db602e881f0c261f7434c87d1128e00b44078029004e003400580090f960c44393811703021b341b54727851a017440f800d0016002406f82c70d9b0ce41a0877f0c5e20ea2aac6130fa612261468bfa811300b4407800d0016002423984a90aaa1f2c67c85010efa11a467c84db00ba207c146808886e316fc31140899a722a4a016c371105600b426d8009001a002c02e881f051a02243e387270f961224366472b87661a12393c009001a002c02e881f01121f1c1b8882b005a136c39382ff09051c9e146800d001600244e286cd8036129467c402d8012002c00680890f8e00b441180c315f1122618889c4805b0dc4415800d0016002401680290d9a1df428084a509111b36006800b001202243e3805d103e1b341a0883b0c4e2a943e546d388d234f2366c28d0d9a03a42348ac88d9b1b3429e883a8d9b) (ReplayFast.packedGroup 6 0x224433e8d57113919f605288990c261f444d4862b18e22202192c5b5037e1cea0adc7470e1102960ad8889014a22141928895158e176c44e866f0cfa2254255807111222e842998b31164a194a192c15b111212ac052888500e2224404d809500f201dc03d88270b7a0b4c16e82df07ee0fd42998c0510f221d41d683c30b6e301c6558b0882b702940388891107a022c192889d09e218d43f487e30fda1da44d487930a6628bc5698a250ad631b40ad825b15f62e8a192c325112a0294442866f13ca21e403d807900ee261c602867d13062ab62de80889307072c16f8875051a2ccc385894715590c96052888500f201dc03d85db158e22744c38c050b520c9416e82df10f221d40f1828d0396260a192c64700f601e403b80a5110a2b1c44e8987180a19bc04c8097072a0c94440861f0b860bca4c1cb331306164a5bfc3f5074a0f025a9c53308c213c45c54b198c6e161c38ac2fd037e0aca0ebc1b903ad14661a085ad03c614642c9454d8fee299c43440a58baa029443c83410a99198e2ea854d97de2f3a269c31116a624f20ffc52d14d50296052889912621f444d4807114da2242052c0a5111201c4448853308c207fc43a8aeb14ce1c520ffc2e1096e31f2052c34100e2224404d809500f201dc03d84ab13aa170c60283f50c460a341e182e110ea14cc4b08b19180d01c604d80970116201c2b08663113a01c444481ff09a612942bc85270a9a226433386731142221453587f5014a277443c893d13aa21f22a6c0711112129469e809703fe026c0388889094a15e4293809500f201dc03d854d111a11a465c83c31a0a0fdc2d38b7e9973026c0388889094a025464ccd0507dd319e09d836a93330c4414682a692f313b4275895489a701c444484a509a507fe03888890a021472038c071096607fa0b2c64f02ca12720ffc979110a07fc45084d30ce626625b4c461158925e603884b312f12c3618a8a9f89f618e24bcc1ff114225e44cccc67113125e60ff88a100e2198c44e84730136025c2ba84b50af2149c4bc82d918f925e603c807700f630143c582e110f220bc535478b812e025402b811f023a02bc06e41ff80e2198c44e809b012e07fc26d8d370d9312cc2bc457d84ee2c322a4c27d0bfd07fe0ff86671132198c4bc41ff80e212cc269407180e207fc5a740718cc6227403887d313ba1524293809b012e2d942be45498fa229842308b6883ff352c038c46110ea198c44e807900ee01ec54f84fb09ce13e444680711132199c33988a1110a07fc1808631110107fe5f3834101d21b2438c87350ee61fd4165836915d6127c41d864d001a09f42ed81fe832f12c431140718cc6227454f84f909ce13ec23088750ac220f404588070c261f4c3ec87d10fb61f745bd89a9128e298450a869901d22bac24f883b1932065c1898055154e1aa43c586d117220f1c0ff8071067a15244cc82ca83ff022c41e8807154e1b4414b86ad0dda25546838939059606140ff81e8832f03a441d8561107a022c442866b1142317465c823519fa1ad434786ab0d421d8c36e8457032e181c08185bb008533f62f18c00997320f4045880700aa25543b1893908ae178c5fc86029933198c5fb889c98eb0c4c5fb4c5d81ce151c24e4b11887632624fcca61135227e254fca9f162222843338b4e96232a7c58885a70c1e22642de8cb911292c46230809b012a184c44c8575096231741fb83f5075a0f0c5884a9f8cc62a7c44e4b4199fa1f4a3cfc42d087617f2331c79f0cda22643318b4095db0d044b0479f9a9622643cf88a10136025c6a48c750af91e7e6a58d490f3e026c04b857d09a612cc44c807700f201ec44684690a4e2bb26afc27f06dd352e25884d2968319c44428b4111413526282851c9a8b16ec5474add856e02bc56e4d43830e15aa6a0c5b5113134f663388a09a6f01e403b807b09e2139c448854d111934161d68778939b13c44e64cfd93ba33ee273863499f30b5c10d4cd3855e161a65cc66d0cce227456388a0953b026404b8a9c995728643b9433587260d5c19a4c8b851a30762348c1d0ed931f604b809500ee316a63dc31113e1319e63385a70c221f444d4869118ba2932633c69118ba026c04a805b07ea0fdc1e183a50782184c3e987d1143a26a4530849b0942182406f864f18ce301c43a4c67812e025403c807700f6045c08e80b501aa301415481cb068221e416d888498bb026c04b85270a6615e44484c5b823a047c05780f4987b03542454c1f87ea34941fb48498c1221225fdcb7911d910e6299864b093610e41e54bf9849a319a5e3c5bf13652eee16b82d9008d2eae1378361010a17ea0a1c46f18b504b60a1812c886b1364318816b028604aa0b0c73d099633c4327843502c20284099825b0d561ad436b8685024a0a6c39f44d189a2132c0b0813518792e9633489e49723002c14b86848ef31de44984a4b818a2dcc5258a248f2b21d40088013001e1e525bbc28d05892dce0c784f30ad52d8e16282c703c603a4458479f8cc61e7a586c27d12ad0cc61cc8c1e801300241984af9801233f2578c00918f501fe004807e80fb002403e403b801200ea040c009010100f6004803c807f002401f485180122142289c0090a252b760048bc680d30024034479f8136025c3cf4ac993ba1cfc31a8bf1073a13d42788bd8954b)) (q (ReplayFast.packedGroup 6 0xc4c13e83688c7f1f7434c87d313ba0c54633863e97472a9c3548bbd0dc61f7c6b54ba1834215fa5cfc7d3173b277452d4b8b852a24ca5bfc7f5127d0b361a5829505992dd654a82ad14b52d9e0f6821882830d2c39f87f50ca902ee27886350fd61ed42e485c70fc61ca45bd87e917661fb43ce8ad50b0e17f42ff83b3035e08bc229824915fe24e437e875508ca1a044be8405024602ec63f830b0ace05025aac5d511b92d3e14a8d389687179428c4b31852a2c22597c29511992c562788461161334e431a4af99176239c43f884f06a92bc60e588ba95bf0ce464e4acb80ae003c57c4ac18ba6235a55ccb3911fe139c48445258842149254ec43d0836117a52ccc9b1689295e0c88767153128a606187d48353069c0d4814914b1282e57588b493db015c0088013001e1f2a4e0c3d313630fcc1fa841f0781252e1d683f29143011410e489d808a086a44cc26d0e8f015c3a34885967218d2179c1f905e517e632388848bef0a3456f451f8bee021c2fc451b8a36019428f489588d230ca0edc09303b50bce32382f29067008c41948918046252a444c0371a55221614f82f28ab70a3c2ad4881811e295a43ec82d18ad21e62db8cca800f0e7c00348758126282a422c39b1a2120f602b8011001e004c3c447cd80ae004400780130f99201e02b800f00260044428478b80ae28a23a3c01115e11ace482834d12491a1e367876e8cf716ec359465b86222d0a2bac7e90c690c763f486870fd909664aa8a0a81370c1c4f8407b8602201203cc0d505aa0ada03bc84915d501c61468b150f59016e3348c4880af01e403b807b00b621d402b80710cb6301404d87e90aea015c18e805b10ea02961708a42813701ec03c807700b621d402b80710cb6301405288a1013619a412c888480e3015c18e805b10ea19ec16c8623165e015c33d80a51142026c330889d00e2224444484f10e8e2d843dd474780ae0294450809b0cd2221418e805b10ea0b643118bcf0b7a174c44a467b814a228402b809b0cc222740388891111213c418e8669110a016c43a807900ee01ec602878b15260b843f48575990621e204dc07b00f201dc33d8c050136227402b857500b621d418e87471892122c442828d016a31ea3a3c09b113a015c18e807b00f201dc33d8c0500b621d4038889111121e2c27882df05c2221443c869395261a460e585b70cfb2d443f4467b80ae016c43a8599896e280a18ec05b10ea12dc02b42af83962c244d88b6684b3198449e889c81332f841094057814a22843138056812f096418e405780ae226402d887500e201e403b807b0cf61664602809705b60aba04bc05700e219ec44e80a51142026404b867d06ae0e2c17e8bf5169d19f603d807900ee1664602889d113232cc440459980ae01c433d889d1a82226402d887505a2183c3e989dd0b31015e44c85b51132026c44e80570c2e1f4c4ee8a1900e2224402d88750b0e06fc5fb863505fa13c4444865781aa0ae22ccc05b10ea01c444886370c6a0bf42788d2f1111015e44e807900ee01ec6028057110a0cd6188805997ea184202bc0a5114201ec03c8077180a227402d887500ae0b6c43c859914f9015e04c809700b2015c19a83948b3328744ee80a5114221142cc86368a3b0ce4565408b85aa12b406a8bfc80b7026c44e80711122016c4b187eb014a228403c807700f61a4431a405b80b6225404d889d0b5216141d6858700e2224405288a1107a022c03c8077100e01ec317862d1102334c446851d0ba6121c27088890c6a118c3f487eb0fc61ebc3b48b7b0f6a14bc1bd85ff0bfa172406082330446302a2ccc88105fa2a721d7c2d71395026e0528b74812b2c9c4b0405b93da1d1c1d7888908c21a4c43e865700b61664074867c80b716f404d809500f2016c4e085a08caf0ebc349887d0b7a029445082d70cae187a4e0c1f307e200641e043af8e8e222423085bd075e0294450859b01d22ae435f871f13811dc62788b608d271d1c44480c3013602543498899189621e42e085b512621f4c50c85850ee22e72349c09b012a016c2de869316fe0fda3a3c74713db22641d780a5114203a430987d1128e270616482951581261e14682c88e8f029445085bd09561874330889d013602541fb83ad00e2224403c807700f61d1c43c85b70f3a1a4627086908e8f029445085bd0956187433488850cc2227441383af00f201dc03d82d7180a03a449e828d0fd22c9c16446eb835a161a1d7c0a5114201c4448807900ee01ec07483af0e3e1afc36686918c5a22321d7c1d9013602541d78609051a21f433e889912621f4c3e88a1914c22ae43b88c988cfb026c04a85bd0b420f0c24f8773143219f443c85b719a62e7a33ec099012a33e21d7c1d90b1e340c33e88890d22226457189310fa61f444da8a61035a01c4448883d0116201c2308869107614d435a83af0dd607240f44691911216f42d084610786115424f467d8cfa06fc3a3889912621f4c50c86910ee2260e67b87788e8f0294450809b0132025425585bd0c3a0fdc2ce82170cd20eb443c888504fe16dc2c28d1316a919f605288a115c6226425585bd0c3a195c2ce42af989621e212bc5f10c9a095c2c940a5814a22644e080a5113216d43a388890cfa136c50c80a511321cec2c282af19ed19f64ee867d13d91d1e052889900e2) (ReplayFast.packedGroup 6 0xf941f08576845323ac635891c83eb0f04545806709b210d4226816b002a003c0fa822904e1378626c857902d637426d4c8e9069636a26efc1cb11b537762808a8487ff23ac47c833907fd376e16982b482eb18c40ba426784ce09841224dd989b60eb42d3857f8afe16126ebc8db0eea22d26eac13111d9374e48c890711ba23ec52b88b69b1b11844824ba181d2229a5b4c8e1120e17e446849f58cd62e824c5c29513d51e261838301119d0ffe475891d12420ffc464435d86560ad2137c32b057505d6316817504de142c28484850a02109426d8337075a169c4c583bb0b8616f44fa835d05a60cac41f82bb03a61e224fac1310f3a23aa4c5c17504de142426d83ad0b4e26e43ce892084df18a4137457f8f42258c4df87d90c1e1a54481426f82ea0eb4316826f0a4e136c19b85a70afe170c2de8dbf0f3a16144fa891c8aff149c19b8d8c84df0eb40ba8a8b07aa0f8454283e50c5a136c2d3826f1316170c2de851f0f3a11344928d971192004c68b816f11f219cc2bf498b89b6169c4c58b6884df05d41ea83ad0c5a136c2d3826f04d616946e985c30f3a24942c2879913022de26e9c175075a136c2d38dd316d324145b489209ba705d41d684db1317169c3ce47c592462484563891a8f131f143c1898b0f1137264748921194e23625bcc91d16f223226dcc8ed120e232c46e891f051e36e26e1cdc3051a17e46d688e713d622ea6e1c8cd11a222e46e188d69b8b23b46e2892497f7239c5fd88ba9b7b23a44918dbd118d0bce475892511920bcc46d4dc5994e2372650c91313d2230a5e2cc790d292c6e650880c932f36b457588a690470a3c58d4375932e20620bac63102ea371419b862d178a0d844118dd31b92129c339862107c20dd26e4c5271b91374e6e28361010e1572578caf11199336e47488e50a66336a6e8c4d91b62122a6e4c3ad1b1b169c6c64dc5810a3722411c175010e020c20e84d91b62208a3c3c5bf0f0d05d6318817493bf2c9c55a417593be3714316817506c1371631689df151613640be83609b1b36346d343779552248a1bac37706e936c60588db09b870a546dcc46113d536761d685a719d326e44e6c903124211844e649df84d609bc1ea83370c5a18a42d289df19d22f121bac3750b0133a61d685a71b8a0f841d685a707ca170c6e18dbf19d2364e6ce8d9693bf0f54135826f0b4a18b413083e1066e0eb42d385c507ca0fa45e28da91b7206fc10982cf06ee0dd430885810fa2277c4d48d929b730cdc6dc4bc58c5a0d724efc6290c5a2f14483892511ba277c48c4dcf886a15e26e6c06500ce0cca6e5c1d3048937260be81751b8f107426c4dc58b86149c6e1cd8d1b7d37063bc89229317262c5928b789b7f232c48f858503c61e644c089509b7b0bcc46c4dbb9196249448f88ed11f609fc2e9830117a1352e4928d4b120d36e64d28da99b52248a6dbc611124536d6042808706c136be6d78db3826223b456388e69b6305140954daf826223aa411c3e509150abe18382ae823b208c30740dd823604740a480dc8cf7174c33d4dad88c223826d5c2d11a5d36a648d8d8b1315369e4dc892299bf0b5c66f4da585ae0aca6d1ca4d0fea1ec46d0c5d50b8d367e4928533122d36765638d9b8a66244a1aac89f10de232c48f835511b9366647a8d171189365e49289170b0a29165228ad89b2b24945c7891c9b2329346c84d938c9a28bc4b84d919232168c48349cd9206273448a4d8f8a66245238dc7f916f61c6a6c6c64f1b1729142c24d8995c624826c3c2b305720b5406d4d85924a336c4904d83920e336c4814d8194a222fa6bec28d13d535ee20a84fc8347068c2bc47e7923a139c4854187868e1f9a0b3c1870ad6059c0814d638022358a03bc7730e3201da6bbc3b907e2106e20d83aa9a0b01a41958d0496cf07445b343358b6a0cd26b9c29d162509760ea82ba8243048412e4d7195160fc268acd1514a135ae2dd88c28e071c0c17b4d698776121a2f9c5c10be532ce14182128be717cc6594d6586220daa6b1c00f00261f126a5cadb1231352637186a89a8309fc5e8415182a2036a69ec2fd05750a2610d821904760a2269bc9dd0f3534ae11d82869a2312a463e848a994717b4651495b88c2256c3074d0581a60ad2267c4e7099d0cae195832900d1288e1b48a23054905c62c081710aed33e62dd8be4971f17945c7863a99bf07441594cd38ce61882177c7f70fea1ec435c82ef0b9125e63e987d113ba26a44bc8cd30bc233ca669ccb719be18d24bcc7d1135231a43e989dd196e193c5038543127225e431a4b3f85662cfc15c497792ee18da0b6c23702d9332e2d585b9118932e62dc88c89777245426e890c80af015c5dd400980ae0022008c0570021003e02b800e8027015c009451380ae144a023c057008d25ce02b897280d3015c0344cb387a2167a657c90f0eda2492656c0570e8e003c0098011007e167a64dc5ab0b09142e02b850b0a0e01a264cc14b1a5d2e7e31386291221090e02b8013195908fe5cf861082a708fc0a983328483090c12082ba803b007452d47718c1e1dc43e94c8380ae004c65745cf8b9e17f263ec0570a1a14440344c6780ae004400780130efd315e16e8ba911ba0dc446b85c30c4a19bc6054c338b7e16720d1c1490345302e56388da97df078c0f281ce97c3))) (q (q (ReplayFast.packedGroup 6 0x14dc56383a7149914de48e8d9f172910de161865287c3124c39f43a7923a244c29b85390c1e2a843e987d90ac613d427b89dd16f6181c2fe8637049e08d443e425987c21f141d385a70c22247441688631126169c3e987d90fa227745bd89a90c6a18dc2ea813f0bfe17f4326823517f2105412c43e18f8a169c5cc87c50b4e0f846e5861087c31f142d383e10c2107ae0f58cb287c30324563889b106a1f4c3ec89690f9e28c421b8547078e002c4b34171894a140430c8ce3090e035c1f08170901723e440588ea829705240a582b481932b1c48240a3814603226e5c7d314321c340954dbf895a30f25e2c90718062f126b9cc631ae6253a14ec3b308ea1cfc14e829b129d34360098d0c98c3286450e8c609b630b3c0ea82129b53024c04785709b33233466288ce9b2f34cc49a8d0a9b27239c4f388f49b2317bc1e485909b170cc41db4d49811e02441b64c83801e320a2f8c42b0b2107860f085f10b251c8e4ee8a190e46326a682c037006a165254fc319153d04ae252812a8e1b169c3864cef89f604f431c4b2b8866017a58cca1913ba2c62177c7f505de2f9a51ac7b50ff1253627d84f9154d1bc6256892c8cb71e7c21b87bd164628d230cc5011b9907d632781f50c9516063d885c68a3f25a44a8444d93ba24f21e0cb2b12450e9e2ea8cee874b1bc4326424385a23412114c00f048504ae280848681b304ac2de80d8825718a43168631025603642e184db075a169c22682290baa0f0431a40d9825603646ec428b91ee0c4446c41d7869634720d1c70f0cb5036631883bb01b1051e48f88cb11f623b44f4896b177d04ae1d685a70346005c00c83a70b0218a40eb84d90c6218b41dd81470b8616f428f828b1b5e364c09580830749051e21a83e10c3104ae0958db1028e018c4a64ad3895e30f20ebc62d03ad0f965e788c883af18c429381a30b020eb42d383bb15a60eb41f285c30b7a149c2d38d491aa607c40eb4787889617ea1d2c3a500320eb42d387871b7e0eb42d381f09a9336fc6cc8ce9958e20022c0c1a3075a169c2c086291a920eec6744d49802e0e9c21a8d488b0318c41d685a70c5a1602595c34111ed07d62f281f495a7365c2c287990f4226a44df8d908e371c6c5264a8795ee1fd241fcd7d1195135e6ef88c883eb0d0447a41a38c6203620bac3211b55044e15c81130565036631480d90b7a068c31680d90b8636bc26b81f5077e03642e1862d05a60cac41f8175090a142c15d81d3047301fc040807d033d05d626b81f5077e0cac06c82d307ca068c0ba848b187a035c03482b3047208ec1c58dcb0349200648e88c9168623e226bc62d034603642e182af075a169c2ea8d8b15a50abe4008924834703642de80d90c5a0eb42d385c3034610740ebc8ed124a232c15788dc834707d406c84a71aa603640fa84a719c6377461e85c307c218b41d685a71b7617540d18de10a4e075a0fac1f501b216f42e1862d075a169c6e18dbe883b2cbc20e843d15f107d606c85bd0b8618b42d381f5075a0a2c11485d5078218d46ce8585150e1e621e0c7e90fc62c8c6d4428b924a241c48c84f10f3907d606c85bd0b860f941ea83e10c5a05d42d381f507ca354a0fac3ad078236fc033828b0a3e07d429381f083eb2a140fa8578883b2cbc475891d119215dc0f185db083910f62fc88d71172078c2ed834b083b2cac49f41a3883a135c042843d034520064768801123d2be657c88cc9bcb0ce447a4de3860235022d2c9010b4a24725dfc1e3177d373e31c8789119a2a4c46f4c878f120be44664b79998a321c325422996f22c941144dcd895230f209dc13b06dd36a64d4893f17f5369e6cd854a9b3b23ac47284f111c105ce0bd81729b1f363c4914d8591da249452d88fa82e705cc26c4d838b2e192a569cde7152a2b4c4724d5f8a6623921a3c8f51abe231217cc31111bd0bde17b82f906720d1c1a48225103a214c49d4d4987ca0f842bc4cdb852a2eba4dcc9b911c13116622888e93730c1c46848519a92073a06cc62901b120de0f380ed111102be057803a8b4b13c448945978bb6152e43688e6833f27b441e8ac71ac503660cf80d886fb07541594271994e23520cfc62d033d07c62ea81d79b16192a0cfc5c1075a169c6e089b91b51036631681d707c20f541f285c5075a169c0f8837d1bba338c06c85a5070e16046f040d9875a169c2c083e107ca37841388579083a19dc0cf80870342036400a81f286fb07c41d685a706f907c60eb83bf07c20f942e288371bba338c06b80d100d207c42cb83871bc2152c2fd826900fe074c0de4387888a10720f8c3e107aa0f9442881f103a6135c13885790cee0e1c1c282b2906f0eb42d38da7075a169c4dc8d8f1bc5075e66d81d70ba22a2c54283ad0b4e367441b85271b0a360c6d3864b0fee1fd450789dd0c6e118430782ef11d120de1f083e504e213642bc8dcf0cee0e1c00a80b1106d075e0eb8cdb875a169c4dc8dbc86fb369c0988cda83af0f0403385c507aa16940eb8a8b150a0f841f283ad0b4e36741be81f1016213642c0c5271bca369a0f8c85103e2373c2a7854b00210df615b82b91b9a0dfc1be85809bd30d0446f4dcb81ae034419580691b9601f26f3c8fb15a623ca597c28d165d37964dc8de391d2362c4364c6b8fd618da2bbc34b11d511363ce892484e3) (ReplayFast.packedGroup 6 0x6342b54e0588c237b25b7ccd110ed28a65148b6f10d1087630686310439380e13b85fe9c0312dc0524b778b52164463b83c7076d20de5938a67156e2ddc1638837093533a61468ce89bff0a345844dfd896a316a12fcdeb11cd08760e3821d124623a46c7890308c230c210ec1c711d2189c14a890312422c5448a4219843a086412f81f69bf71a2c4574df99176174c6f94df78fee299c1a64df593d222f26f9c5a9179e1e945554df185ba170c3124def8fee37b614686b8819303244834deb9bbe23aa666ca9b146e18d25d1ca9b116d108e211845e88771ed435b442d887610b430146a78fc624f2062c0c508fd00862318020889b008c22645ed8bda1a9a086c28d021927a62d889e8899f118c26740ad852602b20b0ca3d17450086010816083b728f40ed4c1b99aa306a17bc29505ed16ce0498ccc8b2b16cc2ca4a69879229a23efca3d0fbd34f62d48d3c8cef16a433b4de18a0237826f1c5ab04ad292e2798a4a9adf13746b7467f851a19fa056c467015936c61428db083af0ba40eb4b2b8a12121a0b5c40f1655017e207805e825b05ac0964dd981de21a2450c2db1141370e06284f3144936e6047809106dd17a62f481e70b2534e669c8dce9a9b2cbc35c4147828e247a68fc8ef15ca22aa566c2951a3e2b920a3c5a9028d071e31481c695772ca43624383870608724f1cbbf1185202e2d888c28f8711b456645078cd2187a20ecb6b146e2a6a206cabb0ee90abe57f857083c3284457241c7855e24744f18159081a18b433988eb096218942d482d305ba1f0c46d81e111921c2c0e3440d855e2414230891d11d61074492840d101510764f181590cce3532157c9e3055e141c20e47518ce612d43a8441d8ce60564258862d0c4a247c16982dd0839141e4f182af0ce60564258862505a60b743168506855f278c0ac82af0962239c6dd8dde855f36e415788f508c22d3c52d4dbb8cce1872157c9e3096236e40ac8dc30cce36ec4d982ae9b87056430e4dbb88c22cbc35c87e90d0536e648080c90c5a241a1f6c3c3089e0fb24f1c62d13c536be4688855117d369e3f7869915bd364648b8913158e24624f1cd91123a278c3f189a91b4e247a04dc28f013536466c888eb120a24946cf84d508c210343254d919bbe2b1c6ec4ce98d721f5a0a2c2950e7e1c64576406191f6018446e40b18162051406d49658c12259415a406180c222da0acc62902b1316662c88b8855722ec5a188de82b318b40ac891f11ce05c467482ab11ad33a60b885c302b2247448f817111ce169c46285d51bc623d41698b1916fd30b642a88c48557170c2fc415982b205c42e182ab185a18b46d74c3b891a02d44f84c2d8256173406c487981b2121a155c62d02e2170c155450799d2377a155c1590a0d0786475883510d6226c48288c9124a135c26a828f08c230b43058b130f4e1fd44e4879903c23644155887918762a9c32a8547177933a620e88cb10aa2372283cdc31b7113562ed892482b305c42e1862d02b1074e1698ba882b305640b884ab0b4e173406c8487091a034467482d30a0e33a4195850b09aa0acc0df81d304720eac1e185d30b221e9c50c89fe99d333a46dd4ddd8a02129c243415982b2241423088eb1bba05c20acc62d02e2170c0ac81710b4e351c5638dba8b9f173c31a4de7917e378c4774ddf958e23b2157cac7055d05660b8815911d624142308ddd8b86262c46441598b4e377440c887f11c236b442788e51b3a174c05d86350a6a1fa43f68a670f2612740ac856a9bbb2b1c3168dd9920e356448c4dcb8696238205ec0c50179356614a8b148e070a541808a5b06721c0a69ec2770bbe2f42659c5d3173322ec54788de972b11846204b5d852a309a5abc4170b092b2619c87cc82e318b40b84a7996ae164a513c7c30fa10d76167835c93c7169431a484d850a0e2a3e1c8eb0f8624122cac7d1128e1f644b4884d0fa50b062ca82c116251f0e23087c29323064432c46838f1218da33bc96916f6177c2c9824b0bfd02f605e88908b8b29e43d9453782b206521d3cb2715d905c63148170853b1d5443a4099949a2e3c38d87f703b209cc5d9809884b30eb42c6417184b2169c6db82590b4e249448f81711232171414e83a711ba20e444f87d3143216144ff81cd089b277431b82a115910e9e492891f0f8a0b3c495873b0fa606fc4ee86830c6d0a7612c8925123e1f1447d829d11ba24ac22687d2853b09640b88919124a247c3e285c50b4e0a7445b819112561f4c3ed8a19142a1c341d389071542136c4f1848e874f24ac3e98a1913ba206c3e88a61128e1f644b48b7b10de20e444f81f908c213c45868ad51322289c29a8ba2853b09640b88919124a1f142e285a705aa183c39d87d3037e28644da89dd0e1a1bc44838c0309e211fc31e80b51a790906120850a82e31f145ae856104b2249448f8839113e169c25d87d3143216144ff83a704b2249448f87d3143227fc2d385850ac221bc41c889f09760a7c0b8836313ba18dc31a8237027e105c14e84fc82e30a7c12c8925123e1f4c50c89ff1072227c2e281f90b4e23ec33b8171120e300c56a89dd0c6e2c3439f83130d5206c437181ce874f23740e689dd0c6e18d418c82a1082e356427e429d93ba18dc31a823709f60c6c14e8aa684b31f142d3860f0b4e1f1412c87d11352)) (q (ReplayFast.packedGroup 6 0x12dc06f82db0c5a314415d82fd065a32ae7418cab1975314625b84ad096606fc62882fd065a18b406f8d8919572ae473f87e914ce2a8448686cd1229314608482db0569017616d810900ba0ad249ac743157239bc486891b122a27fc65586cc8e8724744908905122e243c49584dd0a521d0a02ec05d0c5a12b425984b701be0bf41968e85037e249c741860f18a2240c486892113fe24d42904e8585b6042415b4e838fa61f444ee8a611cfe245c366890e9cff2ae431c405d85b6042425684b3096e037c73f82bb05fa0cb449380c91b221f1430787d30fa22774530805d0d653a0616d8a549cff06fc2568109096612dc06f82db14aa0d3649380c91b221f1430787d30fa22864530834d13fe247a73ecab909ba243a70bce211933021c041828304361e2c1c549bb85b601145fe83f507e6067420f825d86560974034454d83ee021c04189ba8727305c57189231206153448d436186c219d41c949bb87a6005c07a480381e2066408a478f9432161c0e28d3313ba18d431b8b5705420c6439f86a9028613f23a1c7d30fa21f6c4da8a610f261a544078569075a200a08fc0d705b212bc64c811e861f118c48842af855e0dc40e342af85ba0abc3188d1d11f60b5c46e890705c222dc47682ff02190abe16b88dd120e0b8445b80c305ba23ec48882af1232392c492831109ce385a157c90708c6237414688fb116e241c43788390ac2064426e8d291ba626ec3b789b50a5e272434c878f061e382c3a182ae853b18cc14e4e7b89c22c0a73cc89109010f160f486e90dda1a0403a846b0a620f1424d4dcf86c60a7c6e74e778c5a238a4d6caed164e1f5a14ec629053916061a089ac853b18b449285d50b6a21ac25d860f0b022f943e987d1085228643d889a915521724526864d00be094c14e4a1b8baa286a302c4290b8d145e09c86050856145a373c6e70ec539d6293862d0c52249459b89209ccb2b5473285849ce7229c54888cc9ce309d45de4e6b8f3e2f242fe45b38b6624da28bc27f03be145c1b64e57851a30826f3ce6b12011e263c488cc9b5f395c3084ba79b5e23820d1c1a30fd12e5e2df8ae683c323ac19c81e0972b379c4824b6b972e2e9a566c8f3159a22ba51cc91d16d6235a4f1c9e3122525364758d9d154107ce65b894d0c6906ee0dd81f2944f078c10446a58d4a289c6ab8913172a28e2513ca27123939be4938b6c9cdb355c2aa88d49cd31aa455386851cd203b4681415b8c1e1f644b485e902b5259e70489669cd72d74473402d806e00cc0164e69977a253c076883a972b2e544724e6783da0d7a6b3c5b70b6a231a513ca2712551a9647f86a5120924a629a8d668d4b24044438821125224ac2e987d30fb227743d88b7b12d218d431b89850bfe17f470484f509ee08d421486a49cc325ac4f44d71953a35c25bbce6111d1056e2e9860f15c61f4c3ec8a1916f625a455485ff12a22ddc11981fb02b60a02732c3b30b6e20cc2c34e63977a0c4c5534e6188c2336a72fc27f156604e457f89369cbb233c72dca511179289662088e48723289447f410f8722043c1c64cff895a33fa5b7cb6f10f5160630985810fa529de16d8a7698d731ac2e3467b8cf6320a635c7b518d525ee422897b00bd39662c8891c9caf1f644b48b449cab105c20985689ca711b439f437f86fe0e1462d4e2d81aa0aea696c8c9151e23e2138c27111c9078648b88c911d6078445a4d258752166a0f0c1e1174d319e692845e94770c44549828d147530f63e18aa68f4b1e9471641a7976627fa0a6c33f111234b20a4c1a7029205342454ac98b6e1e72496cac918cd09062578c3d01aa0b6412084af05b224b406c862280ef1fa44ee8a6700ee301a5f3cbe70e31394625589d49c9f385448e4da79b4e296a6a8c4af1aa132764b08a111939393625589d29c9719b430e4e3b86be0f4422d8e3a9c93110c1d488989c5338a44774e478bf6167a722c2d91719390e1a088f88897111c225859a84d30994134859c9c8301fc03e85fb0b7a32b271fc8dd0eea22da71ec5bd038d38ee25883f5041e188a71ccbcf119538de5d9858b05461ae25d1cba3120d38d6339882a9c57249447c83411c552fa65f4864c959f23ec56788ca92e722643c589730b3928d62ea85c7146a193210ac2dd03de0a0c10a4e338cde27920cdc8c90336236a136c5a10b3609b42fd4e318baa246244cc5a11132166a221c4450886166a717c2d912fd22762e182e11139071e31881c69c4b389445a4a5394a6388a716c5b1151d38ae49288f90cc62322714caf51151389e07488a89bfb0b7c0d08dfc907f20fc46e4e25958e22c2711cac711e9294e2ea8a529c2f0a3470b4c0b91ae302c46e4d95923a23240f18d949c4307dc10d4871965221c24f1c8e513c623ca030c06111b9117e1fa83f3083e117a329c8df0a3222ea2cbc59710da37a43294e1f8e8e0a22030c28d00c1387646d88f91a2a232270dcbcf118928ae2b78a2b13f5386614688a4969b2d340fa4e17947618e263ccc79153116960648d91123a16945128a3715b5256627885330c9e2564512454d8a9a27ea395c7690d7211f414c82970e5538562e988f91be62322709c2990d09384616b85c30511032606489009c1f20044924e0d94de2492705c33d04ee0db2704c3c70b21381e19e888895230a3454844f389e6) (q (ReplayFast.packedGroup 6 0xeac066832e8117022c05a82db002a00ec25b84b3095a011408a8181023a041c0df89270216248448289170e86183c31687db134a367c3c9847b0ad5042e01d84b7124e12cc256810b0c5a03243e287711b21042e16d808b016a00ec25b89270966005425681150302042c30787d313ba043a08ec5a702e20d34085860f0fa61f6c4ee8793021e241448784dd14e9043e55c863482170d34481890d12422eec2948ca50f3504263e585f50f8d02ce1dc8013079a02ca083c01505b6045415d83811141022e045803b095a12dc2598107124e03243e28d9108c2183c2d287d30fb21f444da89691352298423f84f10aca249426a86b3086e28c2083c03b095a12cc25b862d124e0d340838921120a183c538841e820f0d3459c8aa1069a240c486841f146e1e6a078c01505b6034c0ce8114811700ec25684b3096e022c25d862d0c621a943e2408b869a249c087860f0fa6042c4da841f184500ee00a82db008a046c5408a77016a03540c0808b023a00ec08380f1043a05c422f41078076047400a8a770332011416d811b01aa17047378013136103c622f85c301e100ee00a804505b6046c066810714ee066408e81090116060406a80b500762a0401f83cf075205e409685c302b104b600a8a77008a0b6c08d80cd150200ec06a808b020e04740cc8109007e0f3c1d48179025a004c14183c3030202d460f82190436113c158878b04ca0bec0788507182e364406484610b4a28ac66d88ec82f308740b884350a4a307a08ec179020e011416d80150236033406a8a7700762a0408e821d02e205ec142806908b2101c1fb8425086905ee0bc8015008a2a0416d811b01aa08740b880cd0076086c45081b9007a07541e68d7700d105e601d80450b820f441fa845900d2056e0ea828511410476043801514ee066416d8045023a170c4a0837f0712337c710411d8116005453b8181008a0b6c08d80d5016a2a04078c34d124e043c08e80f082b3169c078834d021e047630787d30fa2042c4da8a61083e23f424c880e821f240c4868bbb083e14a43b341078116005453b8181008a0b6c08d80d5016a2a0429381071822111c22085a70b82170c0b883ef075a0d34085860f120624845dd879c82171f4c3ed89b50f26107c2b58ab91209041e00a8a77033201145408106821307440f58010820f1564316855c8117041c3148015008a0b6c08d80cd01aa00ec07a832f14ee06641e6801305060f3c1e18a8101160cdc1ac878b182e227410981bf015f2b8c4918b931235022e00a8a77008a0b6c08d80cd01aa00ec07a832f03320f340098283079e0f0c1968a8106c618ac08786650cde305c04581bf124e02bc5718b768117011416d80150236033406a803b0115041e02282db002a046c06680d5007603d4197832d1502041c03481d51b62342414288a10b8207dc1328159048a01140fb808708462c3c05a83631142169c2e180af0afe118408e8bba820f0ee41f78a9d075500ee16d80d3033a2ff200cc9511235005601d801501aa12346df842506b9005608480150b8605c42d3803b01be0b6c022801918b606040d0810714aa03c61a680f1120623f44a186cc81e30d34078890d177614a458086cc81e3183c3ed87930fa229843e989b512b61b341e1890f1572168c5eb857080bb2bf44344019802a170c2d381090076037c16d8045010a03c40bc819902f62ff405a80d300ba019c00c83c307aa0f6c1e983a90216056c28989f50192256c3e2415b82b60de4318862b0a350de626d85a702b2146c230832d08fe0e3c3b289b50cca26a43e98c17149a36da0adc90312020c8c47f892b02b21f4447e8a610d99042e0bc805d084e1734196838b0422361a057c9031202056c47f401982f2017405a8019015e0ee420d83ee803305e402e817b0b86169c06f801901ea042c1bc83ef089e2a742108173069a0e4c30787d30fa226d4530841f0d9a23f220fc4611cfa11fa1c9c903121a1b345af8d6e86f303d400c80df15162a140b9837905fa32aa1bcc1d11b0d0d3648a891715722a82085c45d07de2a142bc40f583a2022e1968d86802b042401d8045002a02140cc808b01ea00644e040f5802a00ec16d819917fa02bc022810901a6107c1f983a9010a307c10c81d500d210840b9845d037e022c06f89d50726189c49a4015821200ec06f82db008a042c5fe89bb034206744ea854d15963044224843f01ea0fdc00a8a55043207dc0df81d5043601a41c48379077e197c1a6454d807626ec08482db008a0a0c450821b03a2153220fc0af07720cac03482851c2d042601d82db008a1704737810915960f444dd810b819a03d2084c5c105b601145b3803b01e205e40cc807d17fa0f3c06983f507e6107c02ec32b109a01a201dc2db008a01742e08b670076021465d8d89065500ee02282db00ba17047378c510212042c25984b715960f4401d832b1cfe168415d4e7f8656295433a8394807701742e0804500760d82737c1ef0506086a6c4c0f100fa0f3c6bb4cbb821201742e082db008a2d9c08582bb19322b2c078817900fa0e2c1e785a1841a16821b0c3d1016711641f8403b8212017462885c105b601145b3810b095a12cc25b83b9084a00ec40180b314aa0ad454585c105fa0c8465d821b03de0d8265dc0df050632ac565844b09b1314625681090966) (ReplayFast.packedGroup 6 0x18b44468469053e0cbc4f6801b0452004400780130c261f4c4ee862d111a07e43ad8731154218dc610813f09d62b8c14b823710a100fe00d822900260044007811b0f9600fc41e8a1b0a7a34d201fc0110026003c323803f0e8e01c208dc6470022004c007803f0e8e18cc11c80718b82391a01cc28d1665006e008800f0026006c68680710f9a048c6b1811b180a0d040a687cb0cda00e45cb8663190500e60098011001e046c60281231ac601c43e680390e8e20f42ed85191c221e0a0a6c633029a320c0918d6300e21f341a08662829b046c602812300e2004c008800f00720b5c70f85bf0471046e0918d6300e21f3400d8d0d0026004400780391596053433689ed033e0a341ad89ad016a1e5417084b50235067e0918d63003634340a6866d13da01c43e68c83068220bc5c1414d80e21f340cf8c830022003c009827f0246358c00d8d0d0eb600bc1a0828d0baa05343ca84b50c3a169c1bc888d08d214f43b6886506fa1fdc3fc87fd01de299c5bd86990a2e126a1bcc00f0022004c0cf81231ac618c42fc877e833f0a7c0918d6300363434008800f002600e456585d5029a1e541708d51096a03720a6c1231ac601c43e683410819048e00d8d0d0962006c686866700260044007814d13a61e0a05bc28f08d2048c07180b71a021abc389414d8022003c009819f107a01c43e6827f00363434333814d01d21e545018c0506f22efc6ba437983c616c438e86f5039608120a6c19f107a078c03887cd0022003c00985b104fe18b444684690eb61cc40a686bf093e127429f83790a3e1c721bcc2c905960a6414b8e06829b078c37b871f040a0b2416581b105320cf40a6419f803634343338b2080e3006c686819f00e2074c60289db070216fc1bc4381907a074c4ed85a7180a004400780130072086c64181cb1bfa078c3ca80cd14a101c60cf801b1a1a19cc30e8d63033e006c68686731aa617546698c0505ba0b7c641879501d201c21bec7f30a7a2eb2038c5a7164220f40f180710b25067e00d84b11a19006e0088013001e00fc01c8561033e006c41e85bd08be0e043e6866913b22e94602837986f2320a00dc19f0c5a223429485610022004c007803f00720df422f84b709560e043ca801b0f9a137433489d915e630121bec19f0c5a2234294846900260044007837d096e1e54317868b0efd0e060cf862d111a0044009800f0956006c26e84b70f2a0dfe294846916050df60098011001e169c2e9819f0c5a158432e80130022003c01f803910b2173c5eb879c833f004400780131ac6390441e85db0ac2358c00780110026390441e8533007e00e41bf864b0b4e1fdc22f8bb314ce12dc0cf837c86ff358c29985610b1e192c3fb8bb3033e2c8c1bf419f8022004c007803f00721184234801b0efa12ac22f819f0e1a2caa1bfce090a66004400780130eb61cc43258a690fee299c24e896d0b250df6575879486f30a34316835911190d8614689ac833314cc0cc435d88c62c7c0ff435b851a31ea1acc46919290d3629e85db16fa192a0bcc917013205e202ec05d0c250be6286872e85b7241c278892480430084325401d803a303a158c8b711f61a5c4764285816a035423f890684d72a9c368833d051a0a5c16581df10a1091620085e70b8d086e33984b11be10866445862d113d084e5a889ee8423129c671419d91da0a540ce41f78c62305a0f5c9250a5a243a0ebc631122106e647988af15ca23920cec12f123223ec49288b7193a23b20ccca6d0fee2c9c533817b8f7e2bb20bcc8b511f2249448781910a5a2d640ff41719c8a22ba0adc46111fd0566601862d022904be68e81d71bd104b660a8ba1059504761a088f0822b11845e9411391f2139c47741118d0e0412087c92509aa192a04dc09b05f227c2085ca6b0682277c3fb41098f9e239a083c93f1bd21932078c8fb123223744768d1d0cfe284407840fb86fa01a207ac4a71c9503c647d82ff197e2b3c70088b6819b0a343cc87a3128e1be44e48987040e03ec15440b38e8a00141db40af8b0e17fc375823303f6214204ccab9121e245c26e890481171dd45688990807b0f0c4a540099a6203543218009077e124201dc44308150056022801501e2022c03485c105b639bc01e80cd1006003c1b083ad020e06fc01d84b3096e02642568ae3139900f604c80f1011601a400a82db008a17045b38e6f007612cc25b80b306c202bc1e7803c816717041dc8081007902be04c80f1011601a400a82db008a17045b38e6f007612cc25b8361015e00f63e4807d007a1f1c0848cad043616d431685d104e62ba46b140af8076011400a85c1095a12cc6b8869a813303c40458069002a0b6c02285c116ce00ec0858e81019a0cbc1e783b907e1022e00a85c102b5005601d84b3096e0114045801505b629540b885a7065a0b6c08880af05060e2c13583590426305c04c40af82220cb416d80af056605c408a8c170b4e02660df8ae31236026449140af82220cb416d811304222a241c5401581160cb4078803b095a12cc25b801505b601140878285050601a474080cd022203d4197810b077202cc1f883c3022606fc08a86290c56155c60b812f02fe0cdc05741158cca0d6c1c7410f81160b6c52a88a103a20b6c022821b01160cb401d8111193207da085c32d09660f7c1ec8a9d056a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a404e806509620aba04ec09d028a036c058414591d636340a288f881b72cbc03f80c30135027604e88b4816323bc48388e10baa0cec156409d916e106c4538b75115101fe4678b5511ba2dd4466406980d219cc015862d0c6218a4032c065029e23aa034c9e5038d0196597807f137201941838b1511a9019645388cd1b3a36b463c402b838e16fc3168bc705ae01a4015844b04da0f741e78b6700f900ae034802b0c5218b419982d70c6202c426c815106e500ae0e385bf0c5a00ac04e806501b6111403e40b181620ccc16b862d0c6218a41b9c2b505fa01fa199c1c702ff12c45e3409d8c5a10240154069838e2f1c25886290c5a18c40bf86310c5201a447288eb1b3a2ed2034c1c700d206fc04e86290b1e18b425d82151766299c6388333029f22d46cf814e86671fd43d8834b0baa1fc451a82ef0b1608940ad8461004a001c4558d2112f508563fb8c7080ff01fc0bfc91911da056449282db166101fe03f8a4d0fee1fd453389dd132e18dc45a814f9b1a1a2a03fcd9f0c6e1f8c4d485331c6224fc47240698886071c5e385bf15ce18a42e682d70c5a18c46d28add056e0bf405a80b1029e0ccc034867300fe08541b9838507d60f9c30d865f0a4e367c0bf8637001e1fa42038769084e136c29983908cbf17346d18a4d07f21fdc3fa87fb084e1da44ee879309b60e4431b856b120a2bec45a461b920e246430d89248887071c5e385bf15ce18b4314806703aa369419584428117022c48c465d992e23722fdc66d1055111616b892e805700ac692803a805711142fd802b0106392232ac5b718ca1612322c56f16be2baa321c6611c9919064f588b88c7f0a341a08a228beb1a4449e45f19c4623e22f3c7891a8222e22eece25116d168e6be88c2807b00f448345a18d96040a141c28311f916264858463120115fe23489108abb372c48345598a5a30c22abc8f10676238a2a9ce7311c11546476828f11b90c3e18789068a9b0b5c15a45258a7a242a28fc68b11c1146621982270e021d5c03a854302d5145e19686710c89144e61485330c5a2372288cdf715b1142e16f808881a7034c50244498aa2112224cc2d3155911ee33989d888b30e3c1ca8261050d11262a9800e888f371c243409f8206041404f80ca888712c433c44418b5217742f885fc833f1cdc3f48be1161a067a135c7f70fea2ecc5938a6713ba258441d8c5d161a095440d82970532255469d893904d6162a21ac85d138623c21f7c681076225521e9c295162d0ab632682ad0d050ac63f487e3164e26a432a8e3e840b37bc53541f784fe2f3c2db86350bae181c27581da835309fc2db820481e30b7c4de408b88e60564315856103520ac201ec4dd1221005e2e18017120e12ac311803d002e241c2e184ab0c3a19bc40982e1116e03a431580f0802f170c01e88dd1026246400b82e105ba22dc47d80c3011603a409781f71451005e314847302b2170c01e88dd102624644888c1709ba005c47d866f12820fba01ec2d7139600f47288906807b19b401e81a98c52305a01ec2d70cda246423084730cde18ac4768441038e244426e82b108e611842e18045096e0a545e2803d175d005e23983630882071c2e188dd102610d4146801701be037622a849c802f12dc02285c301ba1ee400b81a9010a0f4c22f44359222246426e8473086911065c681b58c560ac2055c3b3004a2c8c2318a310bb61ae4682864b036a1fd43fc873d0f622dec6788cd501561a1437f871b0b922a344be443f836a16a427284e9015e34ec21f8588815f16a469980ae887f06d4146885086bb176c4e2410b83fe0d74525810b0fee1fd41d980ed14ce225221bc8cf15e622a221ac91108c6374a212c52d1695108e6a78868821f043c48e414b82960692210c4e1186a1e6a20fc86d11c9035e06b85110915106e2ea88b6881b112c44c440b8c6a2492141c52d11fd083619682cf0c820acc313862b0b82102c206838d050608341afc59d06be17ea206c16f1b6a25ca205c395071e08345d5859c870716fc07dc66f13b101fe16785bf0706276203ec07d00fd02061678c09065603ea03fc08100fe003a1f8c9490c290fbe0ac8ba312ba311a1efc90709ce24421edc90309ce24321ecc53d121d0f5620a8936879b239c47a8ae511610ee62db88c2875716dc46043a98b6e23221c9c48709160efc06b8068871326a44a3886d092a1b121c0c0d5095233921bcc46316110cbe3b6898f0fe508a62858dbe824723ec31688f082371a042328399090101c60198035130d00fe325825b0c9d00be0e5850f19ca121c05a83ad19e9006e16986730c49004e43988771282225a008c2d31379003e0388d630022003c009811b0c5a223401f8c83003608a43ad8731005e18543e98a1913ba161c0e481c3065e27b431a8637027e2d5c354814302461cfa197c071065d067e12a895480e301c432385fa80e301c4403883c80e3006c114867b007f00fc6b1862d111a0044009800f06f227b403887cd003608a430987d313ba11a43988bf70626067c31f875b0c6a13ac35486e3143207e439f811b0fbd0de601f832f8c4e358a11cc4691841067e038892d007e18bc6b1414d98da22042b541238026004400782951ae901c600d8229007e358c316888d08d201c4602828d1266046e00d85b5045101c6008800f0026) (ReplayFast.packedGroup 6 0x67c13584530bc228fc3fc8b7b0c0509ae01780cd11c2019445d827f0c66206443f884f04d60db41b48565061a255449c81df165909ae39b8733164e26a46ad81ff03be110a0cfcab30e6e2c9c55b40cd88e603342b084dd02123672066c473005e206443f884f11ca03342de8e450962392c6dd88a7003623ac09788ed11be36b45d080f384d6237c017881910fe213c1f38343020e281c49c85d101e6067a066c02f0b7a239401780cd1c6a237a066c4b11c96033447541738a8a27da066c8cd165e0d6c3eb84770d7102b62968b59088900be13c88df019a00bc05682ab0cc205cc72888cc855702b472680cc84f3033401780ad0cd23932066c0cd088e239a066c8e7117616b401780ad0cd2016c45384ab143e23345788a5103c603320bdc199114d00be4738ddf11d600bc084c62911c500be47688e71bbe23ac2ed80ad02122394017817b17420df20bdc8e708ea194a017c4a71aa6233459789bd05ba00bc45d410991da239c6ef88eb0bb616a4056852d0c961fdc59181090cde12ac6f88bfa821323b429688e70bb6192c3fb8a67164e237c084817b114d0426473810911d9049629684dd08c616a41ae87f70ed202ac23e40ad91ce071c471827911da0aac47088a7024a02b445388ed11c2118c40c887f109e16a42ed840711be041c5a187f70fea1fe45d9876916461ae40058b7b14622f8c21f847f08fa03040578d3a815b118c43f884f119a2cbc1f180c30d722c4c30584e90fee1d9438580391cf2360c07084c10159101e258840887c723345978c78824b23942968819109e360c29684dd08c61fdc3fa87fb0e561cf400587930daa33c427983e302490aae473827911da101c084c109055509e60e388e30c4e23ac13c8493096e13fc25888e489ff229c47588e109b314a4273831d0f35124e3348a1f1be22be213cc1c711c6238431388eb09ce239c46f827909b2239424986350b521fac3f68b7b0f2613fc4ea8cb289ff12dc453819114e9136625887b684f3239c13c88e50962199c30e85c3088d09e631381c711c62384473849305ae09e445d449391be05cc46642798b5a237c47584e708c6206443f884f05b2229c0f182790ae9111e6fc88de81e312dc07842798ed21bcc3958c2b08fe09e406086a8880f0b7c25b8ddf137a23aa1f9c40711d50a2625786228213239c476844711c611d447284450fee2c8c0848a310786076423a82e1008a12dc2e183f318ce021c144447591ce11d46ef88eb0cda250223ac2e112fd111e473862d0c5237aa222c52d0b2d05ce14f88e711d6377c188893d0bea34f43f487eb0fde22ec5d9870f16462dec34c844511ca38040688311053e16a440c887f109e229c3588d01165e0cfc5f5844102e624e2222c667128239342a943db838a0f6c5c44443977a1e1427f442b93522fb2212c2370b0d106e73b88ec881b118c499440985a626f40e98dea880f137431a43f58c261f4c4ee825487d71c8c6f1895687cf0d143d443438bc60d0c32643e38a72350a1edc60918c10bb637681e882e7161c2c281c507dd04ae2db8e5e807700ec4918627124218b41f38d67025618b448684690c4e24841f382e9052a2c2435c84db18261fa42528a5b1b92121c47b83bf010104ae486846907b62cc201dc3e70076240c230829506963074486862912421754177864c8077191c2d383e705d2175417685271b1e14f4252890d0c52338c0958501124e359c49083bf07762dd401d88f71bc2374426c808107c605cc540871085db29343fa87b113ba1fdc2ea83e71062219c44b829505da24343148921169632dc31b87f10b8e0c2c35c8225082230f2176ca4d0fee11a417643e79062219c44b88e90c5618bc3188921124624342ea8469102e14f43fb87f513ba1ec45a586370fe2171c27684eb04621ae420186a9053206dc3424111822211fa057c053015d0f762da8be481a316a4699407d81a201f2067c0cf00f90f5e48088e10ba62e521e8c53f1bb10f3e4878529122d043e0f5810e870f390c4924385918a23d440288e68347234c48788f103462a4a1b9c91711f2064445a4371919222fc67d88c086af16c449b4261872a09841c7433385b62462158c46113f10abe0d086c8855b18d423a858484c716e4499419398721a542b585690662064c21586db0e960f2a130c2611a55085e270842483df0a342d68b3c82fb0c044d04151851a33620a2c2df0289053e1ab838e828b12dc2de86248253290415240db82fa25ca058c7410e921bec5de894f00aa25f4297847118fd027606a8d3e8137244c2f289188057170c314802b00fe18b405882d705ba302c14680db0422377405a83ad013a18c404d40db8c5218b405882dd005619e44c940b1940200aa04ec92514de24742d481f11492124c687406980d2188a03fc02b095616fc30e86290c5a0dc416e8679013a174401585bf06e20b743148bc700ca18b41088ddd0a0202d4388838709b218c429387870a9e10340978b2f03de098c1eb82b1042e37140df8a4d0fee1c3c59382a900fe375a04ec02b06e20b7431485bf0c3a18b404e80b1001e16742cd81ed079e01f409480db0a02153c22340db8c5a1874314867881630f442cf820f07ea116c33c409d83de30ca034c2dd0cf1019625782e106e100ae0e3802b05c22e32015c02b038e16fc31686310c52)) (q (ReplayFast.packedGroup 6 0x243c2ea8925031e0e14284826b0cd2032c14f828d03361cfc70087731415032e47c8827095611cc44d886b106a245c46d8e451ca2015c45a837311920ea45ad837f0c8a09fc3b9877b09c6137c2278a190d9e26dc34c80cb07ee0dbc11b82588a13243c48b89050132142446d8e450a1614e645a837f11f1142614f8af30336380445a41858a521e6c1b084210fd20a6414b8a67000e126a065c0e90d522a9c3618bbd0da2061414c80cb0cb10b7e16f82888927198430e43858baa0d1c1c2862709250e162ea8347016e25c4316818f0c6614e42e9890b070a18bc285802f14721fa4533850916b622c2284c5d30baa0d1c0c783850cd2298a1c2c5090baa0d1c05b89710c5a14e4485838506fe22c21c2c5d5068e02dc3168539031e15341c282e1051216246ff454d831e297456043858a1217541a380b70c5a14e41888a930fde1a6431783848a7325c427085d31215142e1698506890b0b4c41340f981f235920c7c5d5031e189c24245098ba623d227fc90911862354234815089af234c45284c19aaa2d6a08fc4a71aa5027616c84af023e02721a3c5d3123d063e2de84930baa170c2d385d30bb2247c462862d016e242c4b8879b0fd21fac3f78bb316f61a6459d8587158207240c781d3095612dc48084d91161063e4628863105a23d413f893715662bfc0c78315068d124e2e9891c890b174c2de891e89070cb413082b288ef03cc5de8ca319e508ce2fe86070466093c4a941238a5214cc091447588d224ca223c53b0a7e1ad21aec35d164a28c2222c5e10a822e6a221c44508861fda222c62d03ea23ea221c62d11f6071c47a8b2714ce110c6ee88f30a661bc44548c0715d6394445e81e31091110e5d988f50c5a23ec0e383ad0886136c24285010a1223cc47c853303ea1fd44ee863905fa153415c88bd037e31ca221c1c715a62c9c31688fb115218c465a88de832f23ec31881970fee10fe2ea8106832f2c9c29988f30c62237c0cb82d9196a22a2204c631005d0f4e4b5895e869311a46f640b7816e199c258862105ae36ec7178d530c5e00bc2de83490c4e23e448e88c906720f4a203c46909710f4e01782951cc22d8a1a4c62d005e0d246f28339117a23c4234898a86930d2445e88f111ea078c23483d28693296c18087e90fde2c9c34c836904fe2b8445140b78c4e111421f862f080e12c46dd85a7005e18b42218a5f088e10242348b130d721adc68787990dde1ecc4b480250b0e2dbc0e584d7118a228c18384b90ba6254412280b70692259a223c8d711a611a43204443888e110c46d4447888e11a4204c4091181111e2238c2d1239111e58987990fc6161c5ff84d7127a22f2222c62f165d110e4678ac10bcd102642a890e880f12c42e18dba87c7001c251436189c20d162348b08861b11a429f80e70939098e16a809c83fb13b44f041df996a05ee5948a7282cb030c088412b826200ba094c2970e7d042e2a3816482130a5413140f5948e17bc43040f38a860d1432740cd88ae181a017c02f0b7a03cc066810b13b1033607a88e10212229c5d08dad019a00bc2c7887f109e233459780c315361d943b7894714c21b3c4e489871a0620ec08080ff007206b435a81fd0905042e0848ba101e603d447086690ce623b428888e481e7237c08488a7019a00bc1f188e5087e03d44708109114e2e846d6810b11d6237c40c887f109e23b409780f28217237c08488a7019a0f8c40988e4821300bc0848e451199042609488eb0a1612dc07a88e1025223ac09588df11ca033440c884f0c3a1984476853302160422095c4b51c9504a6146829f01ea2384066887f109e04ac46f8c87127a28ec09487e9017a36b471b412b996200ba07ac1df11be04ac453817b119a00bc18685bf01ea23ac20384a71b760d84476440783be05ec07a88eb190e233409588a711be03344728dcf0fde1a64358812f0c5a0dfc47140f5805e0c342df81df11be04ac45380cd01ea0f8c472430d825605ec0ef802f05c6209a0efc02f04f2077a0ffc4a713b5077e017819f02f622ec57885b711d6033433e8634825700bc03288bb02f623340668cb111be04ac34988ea825700bc65888df04d619b433088e511da0d040178065117609fc0bd88cd165e20644278af10c7e0c3431488e303fe14b43fc87fd165a2dec34c81df025505ee0178e45081205ec16988df05ae22ec313840711d91026204817b05a60b5c47588bb11be09fc2b088a7019a16dc31a87e90fd61fbc5d98b7b0d322e6449b818b085e076c0668413159110fe333882a88370cfc0c2836c881305ec16988df114e239406683e383320dfc20d417b904e00ba066c17b019a238401783e30cda199c33988eb11da04bc46f8409119a0d6c05a87d704222c9c4718ab50eda2e8441780651175102601780cd11c205ec2538bc711760f8c33388ed0ce6237c203c12f0cc50f8e017882b02f723941f188ed081205ec27a84df080d102627b84e3080f042447543e391ca0334470802f0c5a238c27088eb0557198413542798cde09ae2558b2082f709ac0bd88df1176033447084db005e12ac413848b090e0b4c05a83ad119a2cbc578865484d705ec46f80cd11c200bc0cfc2dd104d05ee32388e5019a238401783630b7a12ac30e867902f600bc06688e106c6191c0328e4511762334597812f04fe) (ReplayFast.packedGroup 6 0x27742ea82d30c6e0bf46ed85c9163202d417583b90b6e256445f41a58c96005a0cec017024a32c42ea8c1701322d2c0ce4125838e305c0648d9101322d2448781251239067648288b5122e03a42884095852a0d2c04a8214832f065c714418f8a7a04720c5c695075a15a41f68c38830b1e6c0d387e8828f064408141218a7a23c2073c0870106157a065c341139e24f2045c4e7170d006e2d18912802f005c46e801b0fc6022c465802b051a15fc589408b802e2374348801a802f006c3f687930fc61ca43f587b516f61fa43658bb3113e20e4437801d002e232c2e485c70b6e022c06585870b0a0b4c0df81c303920e6c2078bb9005e088c6a389190bfe17f4100845301ce11cc4bd80b11089039e48c8925113e20e44378907066602ec07386230b7a071c488830f0a5e1eba073c4b702ce22da045c08b0c56005c25885fb01cd022e41c862b005e007400d87eb0f6a172411086291222171c201886f07fa227c11281210fc61ca448c808b09ba305c67840cb951e23ea00bc02b1222275472880171c0212c44838925116e136448c401b830a006c48380cb094e354c7288147124a23ec31b83130c6a04fc06585610036227c41c886f003a232c71c85b70f7a1eec5d987b10b0e2d5c2e381c3154e13f420184c3129e0a6435c4185828e249400d89070196129c46e893d11f619cc31082dd119621544158354828f006c48380cb028e2374253866d0c3a169c28786210c56063c0178ce5090e02d41d685850f46272415382a905fe346a0a3c01b120e032c253866d1aa618ac31082d70bf6051a073cd53028d032e00d808b124a2464483889f107200742e6879b0c6a244426d84f709ea00ac46585b70956121c1d680d90b0a1e6450c89750f76171c2e48bdf0bfe17f45e786ad00aa114c47d87010eb21014002897d05d2371416986228117005c465808b123e18a448881f908d2032a045c08b120d038e07380e3127505be33782d3065a0e341ca816f15620692045c629003a09e42bf8017119623ec60b81b51a2a237200dc01b0316067404581a88197032c465408b88e60c3c045891f002e061433789d9107d022e00e8473061e246401e80171196022c46e8a511a2a1e8447d89bf01e22a6445b408b81f6391404541a992322b6c492419d8036246456d8258831711cc71e801b123211cc1878885124a170c46585bd123e032e4c5862b005d006e0658259124a11cc187801b0315063e14a802e831717ec00b81858c56051a00dc01b0b4e170c46581510962354c46e401b843612c4465801b0b6e054446e40cb8c6611cc31a84e71222071c3188e351b0900762ea801d016e018431981850316241c0c780cb0815063e00e80b70baa0e14030818511f6067446e818f02fe232a0c7c7ef0d32007405b85d50316241c2e8818f070a01840c288fb00f600bc318891109ce16740ec81a883af2abc45b41a984fe1fac5bd87e90de616dc5648607160a0eb4258844f00820fda0c5c5d5070a00742e8818f016e17642eb8061030a23ec0ce88dd03ae0a545e1829705321824253862305b222dc07489b3119609fc44f883910de166c2ce83c303b207dc3f487eb0fde1bcc53387b50d32128c20d818b088e24e434284030746172c1f7822f035107de07486350c6e13b4275831309be255453389390a7e128a0ebc5d5003a02dc2e8818f070a01840c288fb033a2374253862305b222dc4d988cb04fe15840eb87370f7a1fa403d818b178616740ec869f0e3228640fb41d7816e129c31182d9116e2c9c34f81d90b39067605b893d06220a343f489f1016a06741088d22833b056435c41858baa007405b818f03fe11ec0ac8b55051a086c32e40cb9b0a139c0eb40618baa007405b83850bf6249200ec3850baa063c0658633003a14240ce81850cf209ac4a08ae700c2241a0c2c19d0baa0e14065801d107214242c782dd104e05640c2802b122106760c783850196007424982d705c22e9431685090b1e175420e862d033a153426d8b3909c212ac4698311051a349c4f8419d915a0674452454d9b4e0dfc5e14493870a007428480cb0baa124c0c78385003a2e9431680cb0a12163c2ea841d8a9a1072249c62d104e2ae40ac858f1c02124c29488ad1b4e2f0a284c01d01960e14718862d174a23cc700850911aa394455c86350fd22c9c31781b88a1324242348ce8803b032c1c2818f003a142471888f30c5a18bc334850b121200bc1358c8111aa23fc2ad88ae8a13032c00e8633070a1754284862d11f6153c41382d30c6237522a7c62d02b20ccc318840b169e00ba284c0cb003a0e142ea818f0a12107648888f10c5e19a4285802f04d632044698ab911fa107445645098b1e11a42a7826b0aa619a4284455388d2163c41c81848a9f14a4234858f110a0d843f4829514ce00bc2a6862f1962311a2a6c4690a1320740c2401d81960e142ea801d1196230c31688c109c20dfc4518e45117206761468360803b032c0ce827f003a18bc01744df8e6e1fa420d8e630c6d124e581880d030a22b20cec0cb06c618cc1c2858f0baa063c41c8e310cf209ac30e8159096e06140eb819c8197175406582598c5a18a449240cb8baa063c065857f02b211a42558493121d032e0658627070a17540c78c17002e232c2db815111ba03ec0dace450369032e2eb85d9079e))) (q (q (ReplayFast.packedGroup 6 0x344c528429d89e22d1c6d440fd8c62222a014c029112e03f415b82b905a60bf44418db90e722dec15440fd8052225c05a829d10e60aa43de86cb011a023c07480fc8553007404880930c050a760148e45112d00a62dc82a9113600a42c180590fa61f6c3ee82fd136a285434c82b3016a023404782b5020a220c4398d4901aa221c1bd829c856b023404782d10c26285c43942a9805202d4048808d011e16e42c187d90fb61f7437a8a150d320824082887301aa221c15482b305a2220c6a482bd0682103410c42a985fa0cb46dc8882805300a444d8d7f0572220c17e8db90e6e283c2c1429d86820862142c88f113e14cc622428189c20dfa0d2c1a50b0509e62c1899f192509665fc8280849f2f744874233924a29bc72c42158bfe39ac738421189b6005c550892283f70b3c35d41f78c6a13b427586ac83eb19b430f41d78f321f8c2c38637037e0bf46d2418d8b06248a0c1c867106224ea06dc44b01b503ae55d886c81c318b442d40bd873a1cfa031c06700c6148a029c679172d014600b8922809f248c2da860f0fb61e4c3e989b5143203fc0bc8919128a16140df8053009e114c05e805111ba0cb407088b7031a15ac14e8c1681c30b4415d80d502b20a12028c9230b6a183c3e989b51232370c5cf84bb00a216d430787db0f261f4453087d91232227c4378c17101e0cc42b581f5076e060c33b8c52817b02f4491404f9246013c05ec4e3053a2442027c5b50c1e1f645bd85fd03d6093c02787d3143225140df87db0f2626d41b1889f107221bc2b88569031a060c3cf88b700ea24e438482811896070c46e832d05a20aec06a828508ca241a029c9230b6a183c3e98a19128a16143ed87930fa2251c3ec8b7b02f20d8c48c889f107221bc05e8053082e0ec42098c771caa15c40f5879f02ba093c44086b500ea1c2414081c303f61a1414c80e1059102f649185b50c1e1f4c50c8585128a1f4453087d916f626d407f817906c6246444f883910de075c0e581c5039a08cc55386a908a61d2c350804303ee241c1d980bd1122318c23f85630936127407583cb0cee323a0fbc839113e1aa43a283ad0b6a183c3e88a6108e60edc1cc8215016a07dc45b84ad165608420fbc5b50c1e1f6c50a87d114c207da10acd5d0423203c48841f7820a159c19841d7924616d430787d3143225142c287d114c203fc0bc88dd065a07dc108839d073236ac0eb421188e6227c41c8211059e232c0e48bd8842306fc19682b283ef03fc46e8179065a248c2da860f0fa628644a281bf03ee072446582cf056507de2da860f0fa628642c28907076623744a281bf0fb22dec392863306c6246444f883910de2a9c35486ad12aa1cb418f81f70e7e119c6318833035e232c11982cf08a61aec476818705e907de41c886f172103fe61b87d313ba352c492891902f230dc3e989dd0fb628543e88a610fb22dec50c892303ee11cc2da8363113e20e44378ae30b0a0eb437888b7154218dc26d84f709ea08dc2478aa70d52084405a874503860edc3e1833101fe1e7c2b18bbd04ea07aa0fbcc370fa6246446e89230b6a1cec0e681f6842313d435482330e8a158c6c541f79432249449185b5113e0ddc226858683d7183c0d2c9a30c0d05e60bc89251246370455088fb0c261f6c50a87d114c21f645bd87d313ba249448c8333034a13d427b84f109b60eb42da889f10721bc445b848f032202d440d81050d521a843a28043076e24dc2b18330834b0cd446e41798c5223ec49185b502f225bc1bb89230b6a244448c860f034a1f4c3ec87d10fb61cf43d88a610f2607ac2c78c17101e395419881f58796313c1db41eb92d22dec44f883910de247c1a38a7f0b2619dc63b85c90a9217fc1cd88450dd602c20bcc9230b6a18ac47686291222246430784dd08c61f4c56289b502f211fa0dac29b162506a60ac8c20834b114c0cbc5d707b905e623c8b1c824b1ab43548701152e1a12090c8c111a6321447140fb824203ec60b80990156005c0bc85bd0be23644400812503322d3405a85dd05fa0b6415a4179824203ec60b80990156005c0bc85f1019236440fa81990fee1fec2ee876914ce1e4c25b818a82f3048407d8c17013202ac00b8e45169205e2090c0ab002e071c2de8e450baa065a07dc0170baa03ec72280ab0b7a005c0cb818f0fee299c0d281211c51063e325818f0c9906963fa87f913ba2dec5e78370832f005c0d28631005e041c3fb87f514ce277452d8196834b23e445a83870c9a03a43fb837d164e243c572840881f702ac00b81c70be203240d285d50c961fd43fc89dd16f603ec1f241a58192005c05585f1038e15840d281a70fce2314485889310c616dc2a1854101f61fac5bd8a8f126e178c5de875d08ae0ed456441a7958e005a0d2c017100202ae6a380aa833b149429e816f958e243a0a5cc31002d03ee56387e70c6902ae00b80fb0b7a071c078814b0132364406485a71692243c48e810f03e202ac3fb414b9b2214b40f58ac7121503c6169866f01e205bc19684830566052c0418d2a824b305c2d289fb013204543fa89dd0fee1da423f83910f56241207dc0170baa03ec0928cb1033a18c401781a51b3e069c5bf41a5802e17540d287f70fea1fe43fd8a6716f61e4c0d3883510d623244828d8d122e22d42db8c5d09e62f7c60d41a78f62) (ReplayFast.packedGroup 6 0x1f645bd87d313ba26d404888eb11da206445d88e119fa0ac41fa85bb0d1e24e43b1845719de01c2048c295015a0a54613890680830844492403789660684047862905a2020c62d8041034212cc01b86310c32158400a80911196056408488ec81230b4419586310c261f4404889c7012502b61c48b128127004c01682470c261f444d487d916f623ac45d88e114260ac41fa85bb0d1e1d8c22b8b83066e1924637838a8123184c3e889a910da0244327408f8c1a39d42938b37011d024619b86130fb21bd4318838b11762384139805d0b760b0c104408f802600b430685270c3200544658907031a1f4c02e85bb17ee2db450c80ed027e3992038cc9f12a900de22e85030af100d606a8dab06523442019c395047a1162018c1a1002a0b443388482805b00b442f80e50fa22984070402d81ca1f6437a8037108e03f442587d313ba02b4435802d0062210c5b28dbe806300dc42380e50fb21bd40188035011e219c2dc82070392158400980e50fb628543e98a19011e219c056886b005a11cc01880330ffe0244081810108d204dc5b68b5709f900de01684a501ca1f6c50a87d114c2024c429808f10ce00c401980370b6a01c44258015059e210c06b84a1020604042938181016a0be412e4071811e219c30887d1128e01c207ec08f10ce16e466b40ad815a00d401982c9052a18ac4274093815a00d401982cb0682024a072c08f195102b604789d110cd024e437862d10b6023c049402d90ae023c433899b0059023e0728a61006600dc047886f0c5a216c23480ad0945023e047885f01ca29844a38035006600dc2998abd0945023e0728947011e218c2de8035006602dc43780fd03fe2c1c42940fd81ca2984016885681cb023c43185bd006200cc36380fd10a6039423d81ff0ea2212c42b8ceb1085039607e88530eca023c43185bd10be0394316850b0cd2216c425826b10ae34a40a2884281cb217c07e8853011e218c2de886f01ca212c16989d9104e043442b40e590be21bc29980fd10a600dc0838857187203943bd410d806e03f4429866f16a621aa083c85f10de14cc04788630b7a00d401b82df0e2e210a07ec6c7011e218c01a803301fa217c08388431c8a212c14682c90e3e1afc070c033006e1284366853301c1041e0188033028d03f6377808f10c616f401a80310962392c43586a71096275442385b716090386070886e81cb26dc038408f8b52023a049c469199e1afc3ed8ca8811f024c42d8469006a00cc01b808f10ce02b43bb84a2815b14f42948017016e217a049c62d10de18a4563886a8123185457e8cce811f00dc6d7408d852e384a00dc01b11a901be53088691352193c15f8b1280db2384475852111c501ae28988d4809b063c31881068097245c29c890e8093394460540298026007c64680428027012c024804d00d601b4037808d10fa004c44d8029158e0862014c029011e024c23480fd04f2225c05b8091113d00a64398279112e00a470088768123004c44d806b00da012c0378049009a0234563887c8027004c314888a8027004c13c8897005221dc0488643113d0246035806d009601bc024804d011a21f42d4806b00da012c0378049009a023443e809101260d32009c279112e00a405688830cde004c13c8897015a220c04681c7022a023c04980e501fb223c0d2864481cb09e444b8029043621da056c279112e02340e3888b022a18ac43f80ad01ca223c05b889f0a7a1a2a072c887015a09e444b808d038e222c26e837e815b09e444b862b06c602340e3888b110e00a404780e5111e137405682a90025039613c8897005219b4009408d82ca191c046888f050a0694527878c811b09e444b802910ee02340bf887a811b0594323802910ee09e444b85bf011a023c07e888301ca01940ff8873050a03a42d0879081cb03f444181f511360594014887704f2225c2df888701ca222c318887f03120c1c1a587f5021a29cc4398751111d039623080fd11060a340fa889b02ca00a443b8279112e16fc04984e701ca21cc3a8888f1ade1ae43c840fd82ca07d444d808f0682359439a8733031226a443f876d01f907d6014887704f2225c14e85bf0112220c0fa888f02ca023c04981a50ade1e5c34c82ba853b0594014887704f2225c048808f05ae0b8416e887b10e6220c1a0828d06da0e9c39b4165805221dc13c8897011e024c44f8219016e223c0b2889b0cc2250443981a508d219120b2c1651106227c13c8897016e223c10c84e1053a09e444b802910ee0b5c43d857305690a7613c8897113e02dc447830f053a221a187c279104e225a0b2c89f04f2225c3348279112e00a443b85bf15ce21ec44f80b7111e08647268165002509e62da827885770244047834106d90ace2f2851483ab2d0430941a58a5214cc10c407981aa01e40ea8d10805300a40d242a98cc2227a0b2c08d011e221c23184dd02c900a6035806d009601bc024804d005221f42d882a905661ef215ac3111b710aa6048809305510ace379806b00da012c0378049009a00a443e8091011a289a13cc091012607aa0d2c1a5112d00a61598897005206fc13c42b3805206fc2db80910126324c37987bd0553007430041a58122024c2dd81a4805300a443d82a90566225a13cc5b904f10ace2dd8cd1145a2942154c02910f60244049801d0c06)) (q (ReplayFast.packedGroup 6 0x1fbc5d9870f16462dec34c80d113fe2ec418d81c5176e029445689991a021ac405f8267067e110408643338c1a2edc521431d8432394447e42198432380445642198666234c10c890f063a242433683ae863b0ccc4698219121e0c745cb83830cc223c40cc8016863b0c742b08219121e0ccc4698c170cc20eba18ec33311a60864487862b005e0abc3fb83af0cc219bc5bc801684330ccc46989d50962242416b85c3063a141c478819108e6045441286350fd21fbc58182190d3214d42988e0b020d0c7619988d313aa12c44848c17063a18d2199c5c3199a243c19982dd01110cce4788a9b0eca1dbc4a386cf1392030c32c877506ce2a42198c54502050b06304898114c20b02196c66f18910cae3a7810686530f4c4f44009895600242cc407d80fa122a171c66f05c5023e04788ce85ef1c8457642e58b6e2102140c7550219092e4588281121508c60818ce08447366446e40e38446089407140018b5e00042ed865b0c961fdc3fa8b230f6216442188984800316bc5068a4d0b8a16bc12589af02d204043ac810d0bb626142e48b810c6e18d409f8231082212fc06380010809092e2ed824b0ff22e0c5fc825305ee17fa125c5db16f625a42ff824b0c75083e0e881fa823304fc0a741178232045c10782e4864318dc490431f872e01f218dc5df1c050c3e01b8b1285f324546c785290c5a243217bcaf70f750b2e14a862f11d50b06160849e83171e4c0c542c3851a11545ad42bb931a005a15ac46911a50abe5338af48553086c07d41f7824602b2046cac7118900b6016808c8027004c0fb41838026060a092c013005a049214ec02d0026111a143c0131af5038e016801301c50a16016801308ed02c60168013016109e6009802d07d509ce01680130a3102be00980ae823700b408d4267802600b41f74021805a004c0104261805a004c69d425d805a004c1e24247802600b43c742438026214211ec02d002639a20f9c01303e508ee01687c28453004c41b4219805a1caa10ac02d002615f2108c02d1ae50826009831a840f004c22641f580260bda0c3c013005a061a0e4c02d0026328a0d2c013005a25e205dc013005a02ea0b0c013005a058204bc013012d064e016801309a1050e0168142831b00b443a4177802622220b2c0131a0d05560168c62829f004c27e414d805a2bfa0a3c02d0d1105160168684824700b44a7410d805a004c49c4107805a004c35a4103802600b45de4101805a004c34740fd805a004c3554075805a004c03a40e580261a32070c0130d590156009805481af004c35440c780262552056c013154d024e009802d0bd902460388442811f06644524071824623ca036cccb16d9010663e84a5072500de14a88e8806b152c48f403382ee0bea018c0310c4e00c401a801501ee00cc30987d313ba18b41b180410c5e00da031c0990c6901063e989dd0132010431a83ce80831f4c4ee80990c6a1f6c3c987d114c21f4c39e89b50132045448788c9120a010448b40338c5a00d408a801505a20684259866b00e2184c01987d305fa2774620806c806718b422c826100660e3c0318267089215ea038c321029d00f63068d670c2900d606a84ad1b560cac1df848c806300d40188229065236aa018c03105a203dc038808f0c261f4c3e889b5135200f40488c270fc9024653089a90c1227e404988ff0122245a049c6090a6628bc15f849c8123004c0168299052e182450980f7053e27cc27d8b8306a20afc5de8939093e1b04063811a807b184c3ed87930fa21f4c4ee8a0f06c600f4613829501220bf4190863911d5024630987d3136a2594613403d935223fc482842b0a6600f2047c013005a005401886130fa229844d487d916f601c4048808f17060d4c2ea8ad911fe230c6b582b1042a17f43ae841508ad024656c815a811f00c403886130fa226a43e989b505a2023c05a8a54811f2b641c840718c1a013a01ec02d007e2f2c0a6403791c623841f988e4806b00c400a8035065236ac16880f706c600f401b823b0d7500d60188c17002a03dc1b1860d006a184c01e87d1135218ac52680fe806f305c16880f706c6184c3e987d113ba26a401b862b007b184c3ed87930fa229843e9873d136a045460b8b3511962464488803d120e23b4020cc7f125216540c940378c1a19d407f8c190c9e0cdc1c682fd064201b201ac01505a2183425680d51b56295412182fd01fe0efc24884db149a1fdc3fa8a0f13ba184431c8cb8806300540d084b3006e00c4038806708ba023c157852701ce0a1c01a82d10c261f4402089a9064202441c58aa1066e193c1ef40918c261f444d4890f102e2492047c03100e200dc2b0801509b6143430987d313ba023c2054071865636ac01b8561002a01c4047c02d0026184c3e889a90fb22dec3e989dd136a0454509808f13e60ac404888c1121e16d41fa8cef19fa2ef43ae8aa708ae327a048c53d00dd023e30987d11352205c47e40418fa226a43e989dd136a01c402080df023202d4047855d0eda23f2047c947135227cc158808f11c60dec475408f805a004c509829510da35841ec8bbd03e501c6488892503aa241a020ca61128e1b143f988e2806f12cc0d0808f0c5218642b080150c261f444d480370122003c22d85790c6201c45098040812305543188071805a004c30987d11352) (ReplayFast.packedGroup 6 0x141d981d30235025e0348905009602ac3fb87690266363449283d9021e299c12787f916f62ecc3a68097015e0f2c1d9848103a71a542c28e3701320ea446d84b113a902be492883509aa02bc1ae4133876a139434a410f8fea1cf43fb876909d211fc09984cc812f012c05589250fee299c3f987fd0d3223e41ec80691b1a20d41c380ef042a30c4102809706d1038e087819480d301a40e98e3501c5043e07e86dc81c7038c0e984a700d2043c45a804b0b7e2f1c0ff88db070e1dd459387f7005632ba0e9c04b124a17540e9417b82f61b120e9c10f116a012c49280e903a60df405541d3821e22d4025892503a61fdc5938cb50c6223aa0e9c91700962b6449240698096249448e80690156074c46481e306b9074e0258069015624940888049070e322a088c2dd0956290a034c04b095604440e98e4d0b8601a20e9c111009624742d48d9f1b29044602589251bba00ac2e680d903fe2002087ce01119212bc0258925022224740f181d319ce245c51887a712d21fe4087824103de236a0e9c1110096383a088c5bd05be038e715804b816e18b40e988b5009612ac1e7809904022412025c1d3116a012c48e80e3016e245c3168089106a1874311801d0cd223e41b981e105ae236c088828d08e611a4133c5a90e7e1adc52c86bd1a1e1e9c3dd87b50cee0e6436c8be3088209962a480ba83c3012c071861d0cd2393a0e9c0e3096e380430e8623003a19a416c8e1c8097012c72282670cd238040e941bb84ca06ea025c2670cd223e405b826f0096394431781e0809702dc13386690c5a0264025426f816e18b4044846911b622d4161891684cf02dc316826b013224141e78c81116a080607180b7122e18b4044837f15e623e428588da81c716f448e85c3119227a43d38a190f62261431680890806294446d801d0b9209143d689b703c620d470a86690c5e1664165802f116a038c16441d3803a3872088c1f9016e245c3168089013224142318a57018634a4295852f02221dbc02186990d3a382c081406b803a074c0b786330b9a099c00b862d0cd2022455c851b184a18d43f487eb17661da43da85c707f201ac16989d90b4e1a541bd85cf0b0e0eb405a844f037e109c13741d384ea01ac0b784ab03a501ae0358277182e18bc017828f060e022400e820118d509de3168275802e099e3238c1708122b1c6cd8647182e01fc319813101f612140b742638dfa043210cc5930a922fba100c4bf0989068e316867882df068c0b741cd82ce230a0b7c017003a05bc0178b7500e1068e00e816f005e01c431681a30111051e0a382ec83470c0438184c718d505be318862f182d059e2998529002e18b404441259226230c3d28ca0824317a40bb40f985a238b2078c24714f9034e19d8c1c81a3011416a80d304c502ee2e989850b9231dc2ff80b1108902260558c43015602dc06889090112230400e80f111a602ec478827f151e2f443de87bb05fa2ecc3658b190b0e0b640df88ad154a0ae205dc0f111a6007405580b70c6603444848089118220940e980f911fa026444280bb0fd21fac3f68bb30d962dec3c984b70b0e17fc456820102cd03e605580f111a6074c3068bb681e302ac3238089118229444b187eb194e2f0a068c089075502ae068890901f202ac08f80f081f303e400b8089024102ae07c80170112048407c80170112230405588f10aae198a013c27f004d03e631580d1121203e4469812511e2047c15441258c56243c17480d1002e02244608825003a0eac13f8d17179e2f443de87bb06260c545d989dd0f62161c31a81c316ae0464005812481f318ac48782e9002e02244608825075617545288d970f32258c50c89750fd61eec2e48da10c6a18dc2ff85fd08220c6413a8429015a1bec3a98227000a1012068c0d111fa158400b80f9121e2b1c485816f031719e4135416f82de234c00b8089075623045228b3a82df005c07c890f158e242c068848511f905362f0810c81f3034447e860d01e219bc315802f01f22edc50f40f98ac2022409840f18112005c07c88c081a3005c068814d0c5600bc1a585610112230433180f111e1053600b80d1011218ac09040f991e2047433140d188e60224460811501a20eac0a888d281a311cc04480fa817f1da4533818a811302fc2e18813017e189c00b89091c0222b40d180bf05ba170c04440bf81a202fc04c821b01a202fc04c80f9121605340bf88d2829b23c406880bf013202dc00b890f0622047400e8be881f3034405f8099016e05bc00b40d181a2393407c8e5111a503e607c814d051a02fc4128199002e1984487893d09ea13dc26987e9039a071435c823b0159068e0cc88f081f303dc48480b7094e005c726866d0ce6243c563890b178e10d446940bf843223f4726821911fa02fc487866d0cc219bc484801711e20664068c8ad05c20cca05fc31d11a6086447e80bf121601942df88ad0c6a1fbc34c80d1121202dc0ff801711e204741ad80f91385034610c88fd01a2053647882dd0665034610c88fd063a234c05f890b0c6a1fbc34c87ed0f261fac3da87e90e1e01944568633104a0d8c18881910d620dbc13b827d003a068c4bb85c7051a2b7c19f81c5044e2fac0a687010ada10cc03a40bf863a234c10c88fd0c1a20942d48ac7002e02dc334890911e20c4454987e90fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x243407c88f112621f6c50a801f031a2422050c0f911e202845e140f9803e2424044890d01f2234c11f890f0c261f4c50c89dd1a162b8c2da82070b09068667e810c81f3093c044890d003e0a7c1b18909104a183c3e987d1143227744a38a61047a243c31a86370b0e08c40f0809909ee0bf40df80f90412217414a8ced059206b40d0423d8112243400f860f0fa226a44848ad9173d068666381a1015a0a5411d8929198e068411e4231846e2fda0f0c4f516d906861848bf6831b057c05a80d5132222b2093c23103d500e63138910803f00e4478801f0112243449887d113522e7c01c811d170501f66b4807c803f007c48740398072243c315812700722e7c487412791c60d2c13440398112243409388d306c620940d081e10baa1f4c3ec87d113ba1ec45bd89a91a1618dc31a8b83149a0c642e48253031a13e447e84db094a00e20c6c169015a031c0818707031a10b467c82588343049c46981e10fa606245e1403981122434126812711a6158441281e10baa1f4c3e889dd135218d452685270af2068401c8473050e0f7201cc8ad11fa118401c424d83c209bc138891101122434487844f024e234c1b187d30fb21f444ee8b7b1352342c2ea8b83149a180c67c8169049a0964198870484e309bc487812711a607843e98189178109be31389110112243422785d507b909a604487c11219093e04485b51219049e127829f06c61584044890d12621f4c4ee8a190fa216d441286370ef2161c31a813f046e2d5c0a780ad024e08241d9829b0421093e487823f973e022448685d512620f743e987d114321ec44d48aa91b4217245c18a4d1442104c1cd840504a61d540c642198fa2251c65a4215877a01f20f9cc69020607ca0cbc01501a312b40688dbe826f0cfc086401f811224342da86110fb22dec09b85ff032e17f45508415003d065e044890d0c221f444a387d313ba28640ab83650c6d04de2eb8136803f2094044890d0b6a18443e989dd127a234c31b831305fa2a8409f8a190b0e0d8c00f4137811224342da86110fa61ec44ee8a19104a08fc5fa8315062604da0abc6eb052e0b1209bc6350b0e16142ec8417015a1bec3a9805f0b9606bc113401f848606fc0fc8b3f003d049e4ee8a19011224342da88250c6a2d5c39f82ad023103f62fe821908261b9c22b40a186720bfc044890d03c21f7434c836b051e1f4c50e82a7026e0da43938725104a0bd441181570142092409386d701ca03f4228819683c3022461f4161876600b458940e181c2058437287df03c1082e3e88a610fb22dec588879f17922f92100c0890c2224320f7c91f0c5a242a0f0c0ef058e05a402e41d38c261f444fc810307ea02b20e5cb110bb2043209dc82705c609aa039c8c10c5a232a01cc8fd143a00e447e80c3136a20944ee848100e602f4150863680e7030c4da847f09f613e44ee8a1d1a1602b403982a71a0206c4091407385421cfa00fcb390b76160c13f87d90fba2dec37a8699003e0f5409d807317c2031c54789370ebe207a039c27f0b061f7434c87d916f616ec09d80730bfd04ee18a813a80e716ec2c187d916f60f5413f86f5003e1f4c4ee8b39039601cc2d9401f803e008c10541cb84b6160c3e989dd0bae18dc0cdc103062602b2099c133012d043e0a888f31c4623ec3168089021e1e6c0e587e9117a299c04488f31c0205c65ad88a882a304cc05b8e23002d04ce05b80170baa032a055c97304d20bea026c63308e602ac05b84b102660544017801702e2013446785d516e9013605580b702a205c401781890fea01320b8c63308e602ac05b84b102660544339821b02e2061601785f9002d0546318815082e302dc4158c0a82a302ac05b80890116005a026c017003a0132099c9d501f502be00e8a790c6902ae05580af1ab200ba057c62f015d046e2b4844f158630e2087c18511e902fe00e8b4a815f02ac00b806b09e22d22055c0af08e602ac2de81c70112118c4898ab90c66364405f86690c5e1664017806b1bf502be23980ab0b7a071c04484630b86230c2d3815111a902ae23986330156071c4898d9101122ae42d48463017e142c33488d502a202bc4618941153622ba05fc5a9105223cc31a879d16121fa43f583b3076a0a5c14c802d17662c8c5bd81230ec2110436f845706ae181c13e87de815f1d943b587691626258c3f489ff054218f2055c47301562ae405784b7115e01ac05f40af88e602ac55c806b0112118c05783b909fe391445780bf855e15d2057cbc71bfe2352055c62d002e18c4035841f0fee1fd453389dd15ea05c4138409780420012034c53d002d008605b86290156005c3158021005d012e47a88bd052a0ca2010c4690a7a30c2002c069000a18c4025802b01f60bca002c04b124a01a46c6890501560f6400280970b86086c48b809900422bd445a8061096e02bc32540218ee6299c4da87f70d2a11fc1d98020815f1fdc05f87fa812f01a402580fb1b1a066a002c005009602ac49280611389001602589250fee1fd453387b1049e00142f084310b8d00160348905009602ac3fb87690266363449283d9021e299c12787fb0f261fe45bd8bb311f220d404b80c704fa02bc00283cb0e961d740308bcf0c06232422b856109ba15ac33c894106e50016025892514ce093c3b48bb300d2363448288350006) (ReplayFast.packedGroup 6 0x1b4c45440a58c52007c024809108d2003c47a807f00e2011c14686210cc20aea048c2dd1379020e0238049001e0444087407f8c62007c234800f012e011c05b8017051a1ae43fb8633033a2932023c047012e012403f8633016e005c00785f080ff011c04b804d016e005c0078d4711ae234425381ff18ae169c45c81e3171e14f400940478092003c02388f5119e23cc3158005009a23bc72880911bea020c00f40478c5618bc052804700fe00ac00f4047800a01ac3178017149a1fd44ee803305a602ac023862280670134318803311f9011e007800500d618bc2d3801d002e29343fb80ab0ff22dec5338175008e01fc2e685dd0bfa007c06c8bd5180d02ae002804d0c5e003c25580c8814b003c6054049832218ac024800f12022084318801f022a001400e80c90b5202dc47f8c25013200cc69b842104ce1e7405787eb0fc61cd43dd840108060a5c15e81e70f6a1ca45f080ba810734dc3d3404986c6003c0528083016e025c31580488107020c052802b003e0074239862b000a394423485a906c604143f487eb0fc62ecc59186b916f61ed433b8729147a161c5d88e0917c60a342a48441017603f2054c263044d029604180a5016e069c04b40a5801e0b9400e8125010611cc6f981cd102218ac0028ac700e611a43cd8d370842138413387eb0fc61eec20084030f3a0a5c3da86770e520992041c00f003a02ac48980a903de020c70d87bb1a6e0632041c60d01520144316800f0156244c2558e4d014a198404140a9801e02ac48983410332198c05488b08157003c1b180b7094e025c3158151002e294c60583411352198c46281d70b4e26ca041c24b000901fe00e8005001e047400b404982a20122019c79b11fd003e06580830556020c314801f003a00cc007807f0196005c60b864b0fee1fe45d98b7b027616f416f8c5908d2081472d40838c62032c1358033000a01ac007801d003e020c33480170c96085c3fb834911a9020e00f8033000a003c00e807f016a041469b84690fd21eec6f68c5880d312bc43c82de806716f4318801f016e005c065801d012e003c03f81ff031e1fdc07c8bb31cb9003e00780138c62007a007c62b0196020c08f80b7002e01a452687f916f61fd44ee84bb00fe0074002829f05d216f405f863709d613b417e80ab0026039c06d844b06be003c0dd8032815722f440e8c0d17be0822009c62b000a032c04180b7002e01a452687f513ba01fc253863706260d0405f84db00fa06ac3fe86990ff22dec3d8801d05d202ac13f88110fe2004c380897c8157180c1b6844f0302046a034c083016e01a2041c0cb090a18ac065818b010618ac00e862d003e001403f8e451a6e1dcc3dd8087179e05c2043cb5b1145020e315801d0c5a007c002807f105223cc461827f07722f445e78469062a0c4c3dd8b7b0d6e04a43d8829900c6171a03fc0cb1ca2032c0cf80cb04d605bc05b80170196007403f818f0fea277431580050c6e0bf431a84db0fee299c593801f094e01942df848b0e2211a429e8087010a020c136835f07860764251812301d23862043c5bf0346021c05541a38b7e38ec007416f8c56068c06580650c56001400f81050fd205bc0f0801f119e0ad446a8e7b114907861468c89003d032e0658191809a0632065c0cb031b18ac00240cb832223bc318801f0c66078406580b711fe026400e879b0fd62dec54788bf022a05bc5818e011155032e3198631002e032c04c82831691032e0c888ef002e18c400f818d032223bc1a081e1003a193406587f911a22dec5e38a8f117d07860f088d1051a0644477893d0fc618c408a8b1283c316dc45f819111de18c400f8bc7031a23fc3cd87e91c8a299c08a816f17e50646191819111a20a343188115192a22fa0c8c62b0c5e03ea0c6c0b7002e0d0404b804d096a28241974177873200b20b6c8ef09ba23ca0afce01086d048e6ad8e270591037623480dc823b085c6c8411b894e15e2082c79b0c6e235418888f281f327143fa87f913ba2dec49e8c58817b13744e287f70ff61da453387930d2a0eb408d40b591e6235468a88c28153380446240a197c600e2044c02f11d1018e20183fd03ed010e2ec8e02807305dc1498e52803f03e400f811d04d1007e01c80430112243400f86130fa62774031890e813f08dc571404381122434021890f17ee03e44788043121e0224486801f1212027c460858318ea1f4c50c85b9015202844698473104a0bf418a8aa109ea035c39d85850e8a06fc15c831f076d027e021890f014207e446984730112243400f890901f223c44128197115a064430987d30fb6277450a8c750c6a13dc27a80d700521b0c04f40a9811224342da80430142234c0d5890f0112243400f890901f220941008b6d03c21f4c26d84f71432277458c85850b0e18dc1d68237091e090c06a81f905cd010e044890d0142234c49887db142a02a414b829511c6010c15f80b5064a057a05ac0f911e2007c48480b501aa1f54456404391a60c9c044890d01f223c449887dd0d321f6c50a801f12122b8c0df816d02be2cfc05a80d503f222b40e78191020a1b9435180428153022448680a111a603e447889310fa61cfc3ed87930fa2251c50c85b508e6007c484882515c616140df80bd031a238c19c851d02ae02a40918741092a39541db418d8112)) (q (ReplayFast.packedGroup 6 0x14459401b800a246a00bc005124d0046489891d09c2364a007cd79123900362738b6c801311f423f80c104c1001600480110cd202dc00680170b7a003c3138599000a0134035801a801f003400880170b86189c00780210009005e0048669003a005a010c04d174d00765318008802f191c0ac80090a1602dc023800f005e013403588ab11a200ac5754011801a00240078011003a0014026801704360aa45b44017801a01344108017001e00bc004806b11fe29cc3fb87f517662c9c53389dd198e32dc66480d7015a32c43a288ab1412128457582cd074208ec1db81ad0b150076004800f005e17ec7198499026100460088021038e305c08a8017001e30c4017401b838e0454007802f0d1622aa008c005009a0322006c00d0012003c0088e3504d6209c33482dd05a604aa008c4ab0012004416e82d3003a18b400f80b708d2006a00ec0090956004400782d3165e0b74017843d002d00460048ba90c4226f43398d90801b059c004800f005e003402d80170696193c3fa89dd00120b7c196800500b615840078cb10b8636cc6d5824105fa268400f400d8012003c017860d001a12ac00e86290022009c1a58064804f007c007802f052a135c260835911450076007802f052a1584002801d004e18b41b0801e804f003c017801703be177200ec009001e00bc13588270cd20b4c098400d82220026007802f0c1a009c0198009003a07e400688cf00e2012445480e9005223bc72680eb00a218b400f86610d9a0014015c1890ee500a607485f715e6030c2778303060a00a4211400d8c1a0034028800f005618b400f846900123532015c033001e00bc306800d00a218b400f802b05fe1fa44d080468093380400e400d806600ac007802f05fe0ce400e81f900122cbc306816714e605ec3fb87f50ffa080c07780ed165a1c940c48699001a0bd400281b30c52007c2348a67009100ae004800f005e0ce400e8b2f0066183401580510c5a380426b402b801200740198e01011d0076015801c809308a412e40478c4e0012015c009001e18b4019801f165e11a4313800509c234e200ec00f005e009c0988009805600740048048803b00ac02385990066003c01781c7003e00740268463000a19842ac8016803b011c0e3801f00560b6425b86230b4e38042cc801d0066003c01788ef07ae22fc33080170a5a1942025c62d003d00ae0238033001e00bc01588f51162379402588c5003a2dac5e7404b801e00bc14a8e51038e162425c402b8056007c029804d000a0074231800f005e0a5435c87f700960ebc330893f002d012e015804b003d00ae0238027043a18a4728802a80a712ec013800f009639444558115184a147a025c00f005e0a5402588bd11460ce4203404b83c6003c0178295008e012c19c82e5003a164c02987a708de11c439287b10b8e172412284c905d607d2025c00f005e0a54023803312be1c6438e89dd12d2015c00284e113ce012a02bc63300c20b94555405393ae22f2015c033000a00ac316801f09c215d4019800f005e2c9c53383cd010e2d6c5df88a88057009c0358017001e04bc438802a8093035425782d90512009c04e800f07d234bc15b81530921011e013800f005e011c0248053000a026402688ef13ce1fa45938e451a3d014e0238e45009204540198167001e00bc02988ab0d2e23ba029c0470b7a003c0178049022a00cc0b3805300ae187c330814a80a7012400f860d00a60196313805080a700cc2de863302ce018405e40498c5a18a4023802700a603ea023c047004e18b4314818a808f3914728800f0066059c00f802f008e22a4451800f005e0a5400e8bcf19121ef2023c4690d1500ce0238027001e00bc01980f70c5a007c2348acc808f009c00b800f005e23cc19d803301ee2e0c3fb8b27037100ce01388af1c02011c3138032808f009c023800f0255011e013800f005e00cc46188af11e6166433080170676198a019c02711e6001402380330e6a230c007807b005d011e0138e01115d00ce01388f3001e2e740174027812e01340138033008e23440bf8097009a18cc05b80c8808f025c0268027026623ba019c027012e013445f8027012e013405b800f005e23bc1808047002d00ae007802f052a2d8c20c86c4804f009c7288027016e005c04b800f005e00cc032812f165e00ac00f876d0fee1fd4593818918bd009e04b8633016e005c02488270be2003c01783010676009c04640498092003c0178097016e005c16c8069060202544544069816e003c024812f05b200bc04b801700d2009c4518cb518aa296a034c8a917ce32d2024c097016e005c007802f190e061445c88cf008f0cec0134033812e18cc05b81511815003e03f862b000a01ac041800f0c5e005c52687f7164600cc489880b194100ce03f862b000a18bc00b806b149a1fd44ee804717e2024426d84f509c2007c3158005001e01fc024862f002e01ac52687f513ba011c68580330fee2c9c3878083051a173404686b900d211b423585dd132a03a406b82c903ba0512048c07f0c560014317801700d62d22024c08300fe011c024800f11ea043c47980051bea25a43fc862715b2005a041c07f008e0a7c02480830c62007c048807111de05b40af4091810606441914083895601fc023828d0092020c0028629003e024403880a505c2) (ReplayFast.packedGroup 6 0x277431b813f0fa226a42da8445034a1e6c27580ab041202b41a180f3020502ae49887d916f61f4c50c85b504f6076c30340a78986172a00fc13f0b0e2d5c11b814e800f000c00380290042009c00f80a70095007e0038051004e008424487f5003e38143f440a7851a043a00fc003005200bc54f801f142605cc0d0401f9a160954063400b821a041451085fc800f000c003890511a20cd447780a712621f4c50c8189001602d2003c007014e39b2003c003014e026405587d3015e001c025801e815f000c46d8d5711a9029e05380a50006241446888210ac203c2053c01f0096032c0ea80030132029a04ec0c701fd007e2aa801f11b9006630887d1135233f43e989dd0c6e1f645bd80190562009408182350eba033200fc00311b6027430887d313ba286415687b10fa226a400f40a99616032a053c04b08c62c2a042c0f504f1009630987d114c226a408581d28007000c31380510baa02dc234853d0c56036a001c627004a000c027405b8eb202ba01ecb71115d0096315899d000629346388d5e803f17545718aa91b422e0c52685c9184206bc129822f05e209ca005c8d106463602001c003002e021408f8159123e021448380b7107218543e8800b14c20f42001c003010a007c0ac8e5711b9007e30987d1135218ac5978c2118e236b2001c003010a00c401e801f0c56016c0128097997a016a01ec003006202143158517016e083402d803d0fa226a463881590212232a042c50f094a260a02dc8ed174217541be403988761722003c9b5010a262400340038c4e000a012c2950351001e50c80071a6626d41ed81550e7e0a4c012848105462692005c7d30e7e1f644b487d10582002c0948120800f2b5405440038176001c02d808d000600ac00b801b006602544fe8b8f012e1c6c0f887f50ff606cc13e87930185001e2c7805b011a02ec2ea800300721fdc3fa8a670f62171c2e48027006600bc04a84610a22126c39f80a7036e001a061c02700660254230851116e61cfc0538024807302ec02d8039011902be3d88a19015e2aa205dc62b133a016c08a40af80be3682054cd330159021623184e9018901be5ae88ec80bb239c29e8c1880b718ac001805b00ba01440ac85511841017602e802b004e17540108089185e2a5202dc62b0ac2000c14f806f00a220e447d890702b223b42da860f15c630843e987d90fa20a6c50c87b116f6016c56a83b304221b7c3ae808508ae175c302408583d624dc13e81ce80df18ac001806f0056009c2ea808908c22a543fb80370d7101be315800300bb16d42ea85810f82030c46f860f05e22bdc3e9404d80f61932022c53d01cd00e603d8b82803b118403740198a8e03bc02e4005949a2e0c2ea879f02d202a2001c0af0072000c015804d019611cc002801b002e012c2348033005e03542e983c9078e0a3439f86b70d72343c3d387bb12c61ed433b87810032152437580ba800b0134065828d009611a404a80cb01ba2ebc64a80df01d20f0c023801d0b8201142568cff08be0eec0428e670be6033c0a480048073013400180cb051a0362001c003015e0232001c04d000618ac06980b680070134057862b0c261f4c3e88a1d1352298405b80ed0eda27141ba81170006330c46f400384b6192439e8cc501e6203c2348b111712000c01c80fa8007000c1cf8192822f045c47940d3805601440108089051e034a076c53d044502be313804d015e0084146805100f600ac2ea8b83157e1fdc5938ab501da2e0c3fa8ced0f621fdc01786630b921ae412881b3092e12545c98146815f046c254850f015e047e04d80b6823b2d54467809d0b0102be67b80ae8237013408d802b00f60144010828d05ee007208dc04d016e184c3e889a9102e23742da828d08e902a605485c8822f246419d88e481632d6c453404d8c4e013430980b10fa226a43158115825e2e0c04640b18a1e12944c1804c8137267440b4065923223cc04d8580809b0194015834117061fdc593804d07020074315803715d90136015834108e600cc2ea8b830fea1ec42e4873d0fee2c9c5d98a35005e02dc026803b07fa100420185850e36055c05883b682230cf409b40d5805e00cc00d85d301a9036e06d8088821f139c1bc41058bc6053207fc9a90562284c08640fd81de03b404140fb88d2271401f810b08722c4419540f996b6012a075c1b50421039e01f82848153094c05440db806e050206cc239009503565a28a490f4e2c8c50c873d0f621ef42c385c70b92091463b85ff080621140d780b08197027406486110041032602584690fa218bc5978b128187337447740b1849202c2060c0990b0902fe03c8196803f141400f40bd8a02007a05bc629003d02c611680b0801f003c01440b5929a0222057c77900a1009601282608047008c12140ab8c1e00a2052c5b5004d02762da8020813316d401440978baa006c54389fa800b001408b4095800a0be2048c0050641023e002830e811b00140bc4087800a03fa01bc005006d020e0028182809f0014027403b800a00ea00cc005003101fe0028d6680f700141e0406b800a0a2a034c0050f89018600283fe80b700141bb4057800a2cfa029c0051b7901360028a82809300141734047800a231a019c005122900be00288308057001447b4029800a2482013c0051205008600288d8803b))) (q (q (ReplayFast.packedGroup 6 0x4602586130fa61f444ee8a610f3618d403a8295007a12f439f400f8c261f4c049891901be2d82004c8b714e622ba001c0090006021402584691af20322004c00f0006012c00b80090c221f4c4ee863509ce039c52d88e080130d8c00b800f0006012c01a80b7002218443e987d90fa228644da89dd128e28f465b801511620024480401593ba32dc50c805a801f000c0258015002e18443e989dd0c6a13b427584db143228f43ec896916f6003c2b0803f0356018465b80d702862e2a030c021002e28f447388df088227fc05085b30045016e010896916f62a844ff844109da031c06b86e3030e016a00ac0170c221f4c50c8a3d13ba000c0078363009602dc0088cb715420a5426d84ed007e035c0d581431265004600b8003009602dc30887d3143228f44ee8aa10c6e13b4029400f8022000c00780cd019216bc30b87d114c203e405440118006012c30987d300ee184c3e980031a6e012a007c011006a000c042804b001e001c0cb8060802300d400a80030096004449587d30fa227744a3879b13c500560038003009600540cb8017016a18443e989dd0c6a139c04a400f8196118c00740118006012c5518010812b23bc0be88fe80ef11a451240758162239202ec7d313ba01da02dcbef0259014e01080a1041100d60188006804b0fc465a400380ea0084001891f107223b42d582950c221f4c3e88a1913ba1cfc4a380a10186079411d86df17de161a001c0031bce000c2d586110fa61f643e88a19136a27743928969135228f40508de301ea009403582790616014c31c40259b5a00944704003806a017401a85ab0c221f4c50c8a3d013e000a01ac007006a02f46e6805b11ce22c4049c2190c25016e01a85610b5618443e98a190e4628f402d8002807f001c252807c806b00fc30987d113520acc6cd8034812323fc0ad80248013118c273837b036a02e4004405b8b5618443e98a1913ba02843e88b6d0c6e326c1858119076602b415680ea80a704d45e6403f91ce206447688e50b5618443e987d90fa228644ee89691352028407a8bed018a09e2010c29f000f014c025805b007e001c014862f011200842348307051a129461d83ad0076343a045c08b004d014e02d803b00a50096677802480ef1e6c67d88fe80eb032449587d1135203c404d80d50c9901ae2a3834e80bf1e6c472405380b60144029805b004200ac014806b0426071449e87e313521fac5bd8d970f6a0704002405386c6016c028803f0ac20084014802f000e11cc6cb82470f761fd42ea8817149a05cc2ff854717f2040c382825903f2004c029405582c6132a01fc05b006600a401f804b09c200841468344807f016c0198021005200bc0038473007e1fdc3fa8bb313ba02446858cc917e201540568749015e162c1468ced076d00fe02d8007005200cc0288095004203ec0178473007e192c2f580930fd21fac5d9870f0f6a0a3450986b906c203cc083810100ea11ac23686c10eb21c040a281c50522162c152805f062e0c642e580a31a3201da049c051012a192c0148033004200bc509809281f7014401083fb005103ce0e48c010205000e001825e8023000c008400f8006003a048c003012103c60018e0c81df000c1c340ed800617c2073c0030225037e00182da816b000c05a40dd800634b204cc003013101a600180688183000c06040618006018206dc0031b090356001857681a7000c41a4029800600a2067c00311f1033600188b48197000c48240c980062472054c003122d026e0018924810f000c4644085800623aa02dc00300b6026c042804b010e24745ed8912810f02a4042c0030136016c00b8d91181618443e989dd010a24740c4879b0026097a042c0030136021c02d80170c221f644b487d31816021426a8b9b1cb20a341f040858006021c00b86110fa226a43ec89690fa6286451e89dd1b22342c5f88085002e184421587d0818b13dc31a40c39092269a04dc09b000e016c06580c30153012c23485ab0151030e001856108e62474416801701e1026e001805b000e026c60584730ac2005c06240a1884a18da04fc5ab0c221f444d487d912d21f4c04f830b03f9027e4ee8cb70b5603d413c834b1011026e001805b123a16ac49288db0c221f643e889691352095c001891d124a18443e889a90fb225a43e9883514de08cc5cd864d02d2028202dc9310192001c04f805b0006249449887d308e620e42da80870ac2091a02dc09f000e026c06184730b6a2a8449880cd09ea1f4c3e884f7143227744d48a3d1a1635b402a805a819b16d4062c9310fa6286451e82468187026c49887d30fa228643d889a90177000c06087f11b4229345c18253086605ac0b48280816f13ac5b640af838a0a8411d873e813f000c2c7800708e6236c40a88dd015e07e404f83630239027e0058aa112621f4c4ee8637027e28642da801f09ea109405b400b954224c43e989dd0c6e04fc3e889a919fa1f645bd85b509d6027c06380b701e6002a05bc6110fa2251c4d487d31432031c10486e9052a0d2c6268d6102ae07a2057c00311ba205446d800708e622e42dc85830fa61f643e889dd16f626a455080ab0c6e04fc057881b126e29ac2b18286815f000c46d8aa11172160c3e989dd0c6e04fc40a88dd015628642dc801f0ac213d40988425041102ae55089310fa6) (ReplayFast.packedGroup 6 0xd8c31a863709da13ac027823715de205a009c001002e004c04440178006001c00080510baa31c41a587f505de0e9451a89dd0f62104431b8cb70b920c2c05682250475003e2c7800e8023000c273846300aa133a007c001003600440258469002e003c0234017800200544f5400f802207e43178001000600440258469002e006c2e98089006e023c35c803919221f8c3d982250442003c4c283fd004500660018001009600cc2708345002b18bc01b4011800201a2006c037021d00263fb87f509da130c35c89dd02520a6440d8062800f00040174003805200062da8001000e03340698003019e24c43e987d90fa228645bd8a610012012c060804308d22dc40748c21053a05dc24f40098002000c49887d11352026c0778b828007000c31780090002026c00680871356160a006c003064a016a005c06100ae1434033400980120006001862f00060ba4005800d06c600043088b6d00b220e43e984ed09d6013c50c89dd01410036008800b000e000c174861116da01643e987d90fa213b42758a1916f6298451e800d0626031c0568015119622dc5478469061a072a00ac9a900890046008800b8026000a000c0010b1e18443e98a19147a0084005400d917a1f8402740018002001c0068049003100361b186150fa6286451e89dd0002000c174806d00b202845ab813f009d000600a800d03f20074000801f0c2201645b68ae3062a0c4c3e987d109f2008c50c89dd03620ab4589401f81da23ea00ec36300060034191800305d218445b687d309f613e450c89dd147a014c31b400d801a0056025801183f218445b687d30fa228644ee87b109da13ac2c380a1004606c40d780a71625003600681f908e618445b687d30fa228644ee8a3d0c6e04fc5ab80a10b0e008c0d88b1300221584234801e802318443e98a19147a27745b6806509ea2db431b813f08e602842c2858701ae02cc011400d807e0062003c0070132001c01a80cf001a021c30887dd0d321f443ec8b7b01ba24dc21780f7135209fc008862f00050046067809b01de0d0c1f38a6d0272038c1b6400d806a001c30887d114c21f645bd87d31432033c006846900be032c1e8820b01a603040218161020d003600380098c221f444d487d30f6228640258010800f0034003800900390036003801500ba01fa003c01d006a001c00688ef16da13b453280b70c221f4c4ee86370626035c37187d916f6286423480150ac200946a28937085e076a012c6110fa6277431b831314321f7c499401d803a01fc00e8015004a012c2b0803501ee184c3e987d90fa21f744da89dd16f6298434c8a3316da18dc09f803104aa00f447d807302b20c4c6a2827f01ca031c58886dd02220db40ca853702ba21a201ec003002a00d400e8b6d004a184c3e989dd0c6e15843ec8b7b136a28cc0188255027e1f444d4803d06860c4c04e403d85d222f402785d517bd00c609f88ef117e0f54189814e803b16d40fc8015004a012c01a8031003a23ec41c81590c1e2db43e987d90fa213e427d8c75041628645bd894701c10076532860f08c201643e987d1136a27744d48a61056204f412a810b003a118430787d114c226a408587d313ba095402c89b5027a0ac400a856100060ba40278cfd046a049a018c1f9002a00940258561006a23bc4108907006218445b687d30fa228644ee89a9128e055c31b881b0c9a0f9c08c8105082e1b84020858c800324040008906803b0d0c0cd4015807a005401a804b011a00f42da893100b229943e987d1136a27744d48cfd003a01c429983130121007601a8a7b003a00c201ec03d00fe001e30887d31432016417e8007037e2512010c0210155002e010800a800f195c0034067842a001a030c20f000d017e05f800680bb01e4003405b83f6001a02bc081000d008e0108022809f008410440418042073a01fc2cf000d00f6003803501a100c61a088ee804b001c05e8dcc8033001c02c87150e75000e001808500320a5406c40198032000c49887d11352205c04d4019800624c43e889a90fa61ec450c80118176026a007c4ed1981000e007804b00060062004c1d50149000e0038009000601fc30880590fa60bf450c8587037e015a001c0070006003c2e080bf0022184c25287d313ba1ec431a84db00fa07b40e88b85037a174410f400f8012184c3e987d113ba26a421f80da80130024007804b0033184c3e989dd08d218d427380a512660a54470400f800e0084004803100960d8c007807f0c221f4c50c89dd0032010402c8635045628f426d84ed09d6082401f80d703560a540a1873e803318443ed8a150fa229844a387d313ba017c58d8cb7016e2db43cd84ed007a22bc063829500b5003e00380090062004402080670101002601280350c261f6c50a8b1b0fa21f4c4ee80090ac2003c00c806f120d00662da8018804b00d402780970b6a0092027c03506c6013c25280bd1305013e2da804e804b18443e88a61128e1f4c4ee883911da22dc2348aa1016e03a414a8b71093e13b468182c7196e059200cc9a900d605cc0f980251155003e30987d313ba26d447688e11b5a0fd467785b50031002630987d1135202d40078008809f18443ed8a150fa6277450c804f16362db431b813f00ba2394664805280bb18443e889a9004a002202dc53b030e258200ac05d0c25)) (q (ReplayFast.packedGroup 3 0x2a007c00300020024003800f0bae1764009802708c6139c31a87e90fc61da45338729068a0a5c14c8015076603f401680110105005600180010012009c2738ad680230a741f180108027004c3f480090002001423480150d71004e0008003001200143cd86350066136c317803b006e002e00484a5090e11a41d68d0e8013012c002c00100060144009808b0002000c003801300a21754002802b00f601341d28009146900160008003002e022402885d50026085c01984a50016011c03f801b0fd21fac3f18bb316f61ed44d487e10b0e070c002401b8006001c0008017011201442ea8013042e00cc252800b00fe) (q (ReplayFast.packedGroup 1 0x1f8c5d98b7b0f6a161c2ff85c9035e002c174897d02c21bfa005c00100060024002800d004d0016002862f00120004001800508d200dc00c8b0909b6) (ReplayFast.packedGroup 0 0x803b0012000c000800708d2003c002802709ce18d43ce87e90fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475850 : (runProg 6 (evenMask 217) (s2475850,get4 s2475850 0) p2475850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h44 h50 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u114 := (R u50 Z2541 50)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u53 (R u50 Z2493 50) 53) 57)
  have good : Claims4 f s2475850 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3896,(R u1 Z7 1),(R u1 Z7 1)⟩,Z963,(R u53 Z1866 53),(R u56 (R Z2882 u54 54) 56)⟩,⟨⟨(R u71 Z310 71),Z3988,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1184,(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4117,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1485,Z2356,Z3524⟩,⟨Z739,Z1627,Z2487,Z3737⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3917,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u53 Z1013 53),(R u70 Z1946 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z373 1),Z4014,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3353⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,Z1508,Z2379,Z3579⟩,⟨Z784,(R u1 Z1655 1),(R (R Z2644 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,(R u70 Z1102 70),(R u71 Z1993 71),(R u125 Z3186 125)⟩,⟨⟨Z434,Z4039,Z434,Z434⟩,(R u27 Z1336 27),Z2280,Z3412⟩,⟨Z656,(R u27 Z1541 27),Z2396,Z3632⟩,⟨Z847,(R Z1744 u114 114),(R u100 Z2683 100),Z3830⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3964,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),(R u57 (R u43 Z2067 43) 57),Z3291⟩,⟨⟨(R u27 Z477 27),Z4079,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1421,Z2332,Z3489⟩,⟨(R u7 Z700 7),(R Z1586 u91 91),Z2435,Z3691⟩,⟨Z905,(R u100 Z1837 100),(R u56 Z2814 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z976 u28 28),Z1883,(R u57 Z2928 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3994,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1213 u120 120),(R Z2165 u105 105),Z3325⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,Z1490,Z2361,Z3550⟩,⟨Z749,Z1633,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3923,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1055 u69 69) u117 117),(R u7 Z1962 7),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z383 1),Z4019,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1293 u28 28) u58 58),Z2262,Z3375⟩,⟨Z619,Z1518,(R u43 Z2383 43),Z3596⟩,⟨Z790,(R u65 Z1679 65),(R u56 (R u50 Z2648 50) 56),Z3787⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3946,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),(R u71 Z2003 71),Z3231⟩,⟨⟨Z443,Z4046,Z443,Z443⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2294,Z3433⟩,⟨(R u70 Z670 70),(R u27 Z1546 27),Z2406,Z3641⟩,⟨(R u50 Z858 50),(R u43 Z1763 43),(R (R (R u53 (R Z2722 u49 49) 53) u54 54) u61 61),Z3839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3974,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u57 (R u43 Z2076 43) 57),Z3297⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4087,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1428,Z2336,Z3500⟩,⟨(R u7 Z706 7),(R (R Z1609 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3710⟩,⟨Z921,(R u100 Z1841 100),(R u53 Z2819 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u6 Z1914 6),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4000,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),(R Z2169 u122 122),Z3331⟩,⟨⟨Z566,Z4139,Z566,Z566⟩,Z1494,Z2368,Z3568⟩,⟨Z758,Z1637,(R (R Z2615 u49 49) u59 59),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1065 6),(R u7 Z1971 7),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u65 Z399 65),Z4026,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u100 Z2266 100),Z3382⟩,⟨(R u6 Z635 6),Z1526,(R u43 Z2387 43),Z3613⟩,⟨(R u1 Z800 1),(R u50 Z1699 50),(R u56 Z2654 56),Z3803⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3952,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1122 7),(R u56 Z2014 56),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z457,Z4052,Z457,Z457⟩,Z1413,(R Z2302 u61 61),Z3441⟩,⟨(R u70 Z677 70),(R u27 Z1552 27),Z2416,Z3651⟩,⟨Z873,(R u100 Z1778 100),Z2806,Z3858⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3978,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u57 Z2083 57),Z3306⟩,⟨⟨Z501,Z4093,Z501,Z501⟩,Z1439,Z2341,Z3509⟩,⟨(R u71 Z721 71),Z1614,(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨Z937,(R u100 Z1848 100),Z2824,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3911,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,(R Z1926 u54 54),Z3095⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4010,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u27 Z1232 27) 57),(R u43 Z2188 43),Z3339⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,Z1500,Z2374,Z3574⟩,⟨Z771,(R u1 Z1644 1),Z2639,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u7 Z1977 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z425,Z4032,Z425,Z425⟩,(R (R Z1320 u89 89) u122 122),(R Z2272 u107 107),Z3388⟩,⟨(R u6 Z647 6),(R u27 Z1535 27),Z2392,Z3617⟩,⟨(R u65 Z821 65),(R u100 Z1720 100),(R u50 Z2662 50),Z3826⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3958,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u100 Z2038 100),(R u125 Z3240 125)⟩,⟨⟨Z468,Z4060,Z468,Z468⟩,Z1417,(R Z2324 u105 105),Z3456⟩,⟨(R u7 Z691 7),Z1569,(R Z2430 u107 107),Z3670⟩,⟨Z898,(R u100 Z1830 100),(R u56 (R u53 Z2810 53) 56),Z3862⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3982,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1174,Z2126,(R Z3314 u120 120)⟩,⟨⟨Z528,Z4100,Z528,Z528⟩,(R Z1453 u61 61),Z2346,Z3515⟩,⟨(R u71 Z729 71),Z1621,Z2483,Z3722⟩,⟨Z951,Z1852,(R (R Z2854 u117 117) u120 120),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3897,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z972 u28 28),(R u53 Z1869 53),(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3989,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,(R (R Z2143 u44 44) u58 58),Z3320⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4120,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1486,Z2357,Z3539⟩,⟨Z743,Z1628,(R u50 Z2557 50),Z3739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3918,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u53 Z1019 53),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z377 1),Z4015,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1277,(R (R u43 Z2196 43) u59 59),Z3357⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,Z1510,Z2380,Z3589⟩,⟨Z786,(R Z1661 u49 49),(R Z2645 u123 123),Z3783⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3943,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1103 70),(R u71 Z1997 71),Z3200⟩,⟨⟨Z437,Z4040,Z437,Z437⟩,(R u27 Z1339 27),Z2281,Z3415⟩,⟨(R u70 Z661 70),Z1543,Z2398,Z3633⟩,⟨(R u50 Z849 50),Z1746,(R u100 Z2693 100),Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3967,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u57 Z2070 57),Z3293⟩,⟨⟨(R u43 Z478 43),Z4081,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1422 u91 91),Z2333,Z3491⟩,⟨(R u7 Z701 7),Z1587,Z2437,Z3696⟩,⟨(R u27 Z907 27),(R u100 Z1838 100),(R u56 Z2815 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z977 u28 28),(R (R Z1901 u69 69) u117 117),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z315,Z3997,Z315,Z315⟩,(R Z1215 u120 120),(R (R Z2166 u105 105) u122 122),Z3326⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,Z1491,Z2362,Z3563⟩,⟨Z751,Z1634,(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3757⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u7 Z1965 7),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z385 1),Z4021,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1294 u58 58),(R u100 Z2263 100),Z3376⟩,⟨(R Z627 u69 69),Z1519,Z2384,Z3602⟩,⟨Z792,(R (R Z1687 u105 105) u113 113),(R u50 Z2649 50),Z3789⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3947,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R u71 Z2004 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z446,Z4047,Z446,Z446⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2297 u61 61),Z3434⟩,⟨(R u70 Z673 70),(R u27 Z1547 27),Z2410,Z3642⟩,⟨(R u50 Z860 50),(R Z1769 u36 36),(R (R (R u53 (R Z2725 u49 49) 53) u54 54) u61 61),Z3840⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3975,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u57 (R u43 Z2078 43) 57),Z3300⟩,⟨⟨(R u43 Z487 43),Z4088,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1430,Z2337,Z3501⟩,⟨(R u71 Z714 71),(R (R Z1610 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨Z925,(R u100 Z1843 100),(R u53 Z2820 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,(R u6 Z1918 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4003,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R u43 Z2181 43),Z3333⟩,⟨⟨Z569,Z4141,Z569,Z569⟩,Z1496,Z2369,Z3569⟩,⟨Z760,Z1638,(R (R Z2616 u49 49) u59 59),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R u7 Z1973 7),Z3158⟩,⟨⟨(R u65 Z405 65),Z4029,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1317 u89 89) u122 122),(R u100 Z2267 100),Z3384⟩,⟨(R u6 Z638 6),Z1531,(R u43 Z2388 43),Z3614⟩,⟨(R u1 Z804 1),(R u50 Z1701 50),Z2656,Z3805⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3953,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),(R u56 Z2019 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,Z1414,(R u125 Z2305 125),Z3443⟩,⟨(R u70 Z679 70),(R u27 Z1553 27),Z2418,Z3661⟩,⟨Z876,(R Z1798 u107 107),(R u56 (R u53 Z2807 53) 56),Z3859⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3979,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,Z2117,Z3309⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4094,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1440,Z2342,Z3510⟩,⟨(R u71 Z723 71),Z1617,Z2462,Z3718⟩,⟨(R Z945 u91 91),(R u100 Z1849 100),Z2849,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,(R u70 Z1935 70),Z3098⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4011,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3341⟩,⟨⟨Z577,Z4155,Z577,Z577⟩,Z1502,Z2376,Z3575⟩,⟨Z775,(R u1 Z1647 1),(R (R Z2641 u113 113) u123 123),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R u7 Z1978 7),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩,⟨⟨Z428,Z4034,Z428,Z428⟩,(R Z1321 u122 122),Z2276,Z3390⟩,⟨(R u6 Z648 6),Z1538,(R u43 Z2393 43),Z3619⟩,⟨(R u65 Z830 65),(R u100 Z1721 100),(R u56 Z2665 56),Z3827⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3961,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u100 Z2042 100),Z3247⟩,⟨⟨Z469,Z4061,Z469,Z469⟩,Z1418,Z2329,Z3469⟩,⟨(R u7 Z694 7),Z1570,(R Z2431 u107 107),Z3672⟩,⟨Z899,(R u100 Z1831 100),(R u56 Z2811 56),Z3863⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3983,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u56 Z1176 56),Z2135,(R Z3316 u120 120)⟩,⟨⟨Z529,Z4101,Z529,Z529⟩,(R Z1475 u89 89),Z2348,Z3517⟩,⟨(R u71 Z730 71),Z1624,Z2484,Z3724⟩,⟨Z952,Z1853,(R (R Z2856 u117 117) u120 120),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3898,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z973 u28 28),(R Z1874 u5 5),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3990,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,Z2161,Z3321⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4121,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1487,Z2358,Z3545⟩,⟨Z745,Z1629,(R (R (R u50 (R Z2562 u49 49) 50) u54 54) u58 58),Z3742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u53 Z1022 53),(R u70 Z1949 70),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z379 1),Z4016,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1291 u28 28) u58 58),(R u100 Z2260 100),Z3372⟩,⟨⟨(R Z601 u5 5),Z4167,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1511,Z2381,Z3591⟩,⟨Z787,(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3944,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1105,(R u71 Z2000 71),(R Z3210 u122 122)⟩,⟨⟨Z440,Z4042,Z440,Z440⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2287,Z3417⟩,⟨(R u70 Z664 70),Z1544,(R u43 Z2399 43),Z3635⟩,⟨(R u50 Z854 50),(R u43 Z1757 43),(R (R Z2695 u114 114) u120 120),Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3968,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u57 Z2072 57),Z3294⟩,⟨⟨(R u27 Z480 27),Z4082,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1423 u91 91),Z2334,Z3495⟩,⟨(R u7 Z703 7),Z1589,Z2439,Z3707⟩,⟨(R u27 Z913 27),(R u100 Z1839 100),(R u53 Z2817 53),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,(R u6 Z1909 6),Z3052⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3998,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2167 u105 105) u122 122),Z3327⟩,⟨⟨Z563,Z4137,Z563,Z563⟩,Z1492,Z2366,Z3564⟩,⟨Z752,Z1635,(R (R (R u50 Z2567 50) u54 54) u58 58),Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),(R u7 Z1967 7),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z391,Z4023,Z391,Z391⟩,(R (R Z1295 u28 28) u58 58),(R u100 Z2264 100),Z3378⟩,⟨(R Z628 u69 69),Z1520,Z2385,Z3603⟩,⟨(R u1 Z795 1),Z1693,(R u50 Z2651 50),Z3792⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3948,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),Z2005,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z450,Z4049,Z450,Z450⟩,(R (R u27 Z1348 27) u59 59),(R Z2299 u61 61),Z3437⟩,⟨(R u70 Z674 70),Z1549,Z2411,Z3644⟩,⟨(R u50 Z863 50),(R u100 Z1773 100),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3841⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3976,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u57 (R u43 Z2080 43) 57),Z3302⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4089,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1431,Z2339,Z3505⟩,⟨(R u71 Z717 71),(R (R Z1612 u28 28) u64 64),(R Z2459 u64 64),Z3713⟩,⟨Z928,(R u100 Z1846 100),(R u53 Z2821 53),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R u6 Z1920 6),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4004,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u27 Z1229 27) 57),(R u43 Z2183 43),Z3335⟩,⟨⟨Z574,Z4144,Z574,Z574⟩,Z1497,Z2371,Z3570⟩,⟨Z761,Z1639,(R (R Z2618 u49 49) u59 59),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R u7 Z1974 7),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z421,Z4030,Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),Z2268,Z3385⟩,⟨(R u6 Z642 6),Z1532,(R u43 Z2389 43),Z3615⟩,⟨(R u1 Z806 1),(R u50 Z1710 50),(R u56 (R u50 Z2658 50) 56),Z3806⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3954,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1126 7),(R u56 Z2025 56),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z463,Z4055,Z463,Z463⟩,Z1415,(R u125 Z2310 125),Z3445⟩,⟨Z686,Z1558,Z2422,Z3663⟩,⟨Z882,(R u100 Z1828 100),(R u56 (R u53 Z2808 53) 56),Z3860⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u56 Z1170 56),Z2122,(R Z3311 u120 120)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4096,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1450 u61 61),Z2343,Z3512⟩,⟨(R u71 Z726 71),Z1619,Z2473,Z3719⟩,⟨(R Z948 u91 91),(R u100 Z1850 100),Z2850,Z3882⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,Z1003,(R u70 Z1938 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z368,Z4012,Z368,Z368⟩,(R u57 Z1235 57),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3351⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,Z1506,Z2377,Z3577⟩,⟨Z777,(R u1 Z1649 1),(R (R Z2642 u113 113) u123 123),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3940,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R u71 Z1988 71),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨Z431,Z4035,Z431,Z431⟩,(R u27 Z1333 27),Z2277,Z3408⟩,⟨(R u6 Z650 6),(R u27 Z1539 27),(R u43 Z2394 43),Z3620⟩,⟨(R (R Z840 u89 89) u113 113),Z1724,(R u100 Z2681 100),Z3828⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3962,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1132,(R u100 Z2048 100),(R u125 Z3251 125)⟩,⟨⟨Z472,Z4062,Z472,Z472⟩,Z1419,Z2330,Z3472⟩,⟨(R u7 Z695 7),(R Z1582 u91 91),(R Z2433 u107 107),Z3689⟩,⟨(R u27 Z900 27),(R u100 Z1834 100),(R u56 Z2812 56),Z3864⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3984,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u56 Z1178 56),(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨⟨(R Z548 u28 28),Z4114,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1481,Z2351,Z3519⟩,⟨(R u71 Z732 71),Z1625,Z2485,Z3733⟩,⟨Z954,(R u53 Z1860 53),(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z975 u28 28),Z1880,(R (R u56 (R Z2885 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3993,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1212 u120 120),(R (R Z2164 u105 105) u122 122),Z3323⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1488,Z2360,Z3546⟩,⟨Z746,Z1632,(R (R (R u50 (R Z2563 u49 49) 50) u54 54) u58 58),Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),Z1952,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u1 Z382 1),Z4018,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1292 u28 28) u58 58),Z2261,Z3373⟩,⟨(R Z602 u5 5),Z1514,Z2382,Z3593⟩,⟨Z789,(R u65 Z1673 65),Z2647,Z3786⟩⟩,⟨⟨⟨Z188,Z3945,Z188,Z188⟩,Z1110,(R u71 Z2002 71),Z3211⟩,⟨⟨Z442,Z4045,Z442,Z442⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2291,Z3432⟩,⟨(R u70 Z667 70),(R u27 Z1545 27),(R u43 Z2401 43),Z3639⟩,⟨Z856,(R u43 Z1760 43),(R (R (R u53 (R Z2721 u49 49) 53) u54 54) u61 61),Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3973,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u57 Z2074 57),Z3296⟩,⟨⟨(R u43 Z481 43),Z4084,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1426 u91 91),Z2335,Z3496⟩,⟨(R u7 Z704 7),Z1590,Z2444,Z3708⟩,⟨(R u27 Z916 27),(R u100 Z1840 100),(R u53 Z2818 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,(R u6 Z1912 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3999,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),(R (R Z2168 u105 105) u122 122),Z3328⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,Z1493,Z2367,Z3566⟩,⟨Z755,Z1636,Z2594,Z3759⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R u6 Z1063 6),(R u7 Z1968 7),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u65 Z396 65),Z4024,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,Z2265,Z3380⟩,⟨(R Z631 u69 69),Z1525,Z2386,Z3610⟩,⟨(R u1 Z798 1),Z1698,(R u56 Z2652 56),Z3801⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3951,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),Z2011,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z451,Z4050,Z451,Z451⟩,Z1412,(R Z2301 u61 61),Z3439⟩,⟨(R u70 Z676 70),Z1550,Z2412,Z3645⟩,⟨Z866,(R u100 Z1775 100),(R (R (R Z2801 u114 114) u117 117) u120 120),Z3854⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3977,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z3303⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4091,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1433,Z2340,Z3508⟩,⟨(R u71 Z720 71),(R (R Z1613 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨Z931,(R u100 Z1847 100),Z2823,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,(R u6 Z1923 6),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4009,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u43 Z2185 43),Z3337⟩,⟨⟨Z575,Z4145,Z575,Z575⟩,Z1499,Z2372,Z3572⟩,⟨Z763,Z1640,Z2627,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u7 Z1976 7),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z424,Z4031,Z424,Z424⟩,(R (R Z1319 u89 89) u122 122),(R u100 Z2269 100),Z3386⟩,⟨(R u6 Z644 6),Z1534,Z2390,Z3616⟩,⟨(R u1 Z809 1),(R Z1715 u36 36),(R u56 (R u50 Z2660 50) 56),Z3823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3957,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R Z2033 u36 36),(R u125 Z3239 125)⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,Z1416,(R u125 Z2316 125),Z3446⟩,⟨(R u7 Z688 7),Z1564,(R Z2429 u107 107),Z3668⟩,⟨(R Z894 u114 114),(R u100 Z1829 100),(R u56 (R u53 Z2809 53) 56),Z3861⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3981,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u56 Z1172 56),Z2124,(R Z3312 u120 120)⟩,⟨⟨Z527,Z4099,Z527,Z527⟩,(R Z1451 u61 61),Z2345,Z3514⟩,⟨(R u71 Z727 71),Z1620,Z2482,Z3721⟩,⟨(R Z950 u91 91),(R u100 Z1851 100),(R (R Z2853 u117 117) u120 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3914,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z370 1),Z4013,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3352⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1507,Z2378,Z3578⟩,⟨Z781,(R u1 Z1653 1),(R Z2643 u113 113),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R u71 Z1991 71),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨Z433,Z4037,Z433,Z433⟩,(R u27 Z1334 27),Z2278,Z3410⟩,⟨(R u6 Z653 6),(R u27 Z1540 27),(R u43 Z2395 43),Z3625⟩,⟨Z845,(R u100 Z1730 100),Z2682,Z3829⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3963,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),(R Z2061 u120 120),(R Z3262 u123 123)⟩,⟨⟨Z474,Z4077,Z474,Z474⟩,Z1420,Z2331,Z3488⟩,⟨(R u7 Z697 7),(R Z1583 u91 91),(R Z2434 u107 107),Z3690⟩,⟨(R u27 Z903 27),(R u100 Z1836 100),(R u56 Z2813 56),Z3866⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3987,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u56 Z1181 56),(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4115,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1482,Z2354,Z3521⟩,⟨Z735,Z1626,Z2486,Z3735⟩,⟨Z957,(R u53 Z1864 53),(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475850 ok2475850)
