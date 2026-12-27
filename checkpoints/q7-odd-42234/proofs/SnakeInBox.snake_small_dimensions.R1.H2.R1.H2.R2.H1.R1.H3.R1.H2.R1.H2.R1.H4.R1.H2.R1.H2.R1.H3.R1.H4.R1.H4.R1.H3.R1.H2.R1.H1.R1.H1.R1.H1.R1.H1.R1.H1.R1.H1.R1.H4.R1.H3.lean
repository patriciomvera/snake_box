import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 15704506474) (lf 55528894341157) (lf 55528894341157)) (lf 105565935583406) (lf 69825364451359)) (node (node (lf 647185) (lf 835589) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 13490512067) (lf 58830516477995)) (node (node (lf 7822122132367603810436) (lf 14630920282) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 5436465227) (lf 61030076833871)) (node (node (lf 6241624093) (lf 15704342582) (lf 6241624093) (lf 6241624093)) (lf 101716906541208) (lf 1630359) (lf 3326211))) (node (node (node (lf 873787397950718084) (lf 3342675) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 12953460897) (lf 6778806339)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703019) (lf 128107668906181) (lf 62129722712141)) (node (node (lf 18143619751945) (lf 98966247473176) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 14966972615) (lf 62129856946225)) (node (node (lf 2080595991) (lf 13423345736) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 414381199000682522) (lf 3293455))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (lf 783718705347707014) (lf 55530236715075) (lf 59380406452260)) (node (node (lf 3422740499) (lf 14630838362) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 120410282221763) (lf 110016824868412175078228012)) (node (node (lf 7969822190145161576596) (lf 102265856147496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 1080978823360118928) (lf 811059)) (node (node (lf 8191210140627843104918) (lf 13422755912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 51133398294605) (lf 3244321))) (node (node (node (lf 368645) (lf 12080021509) (lf 368645) (lf 368645)) (lf 128104984289445) (lf 125908377182403) (lf 56631426072614)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 7315529805) (lf 139104127590605)) (node (node (lf 120409073901723) (lf 116560312827956) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 50583239688212) (lf 8523595838)) (node (node (lf 2886000675) (lf 138553095848026) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 139103053766861) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 16912449656) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 122610177917086)) (node (node (lf 647199) (lf 16107044869) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 1646665) (lf 486447590205374506)) (node (node (lf 30238650343447) (lf 1187942) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 6375989323) (lf 69826438291535)) (node (node (lf 14832345243) (lf 1032246) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 14564270233) (lf 3227913))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (lf 30239321546787) (lf 5033730115) (lf 6913024035)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 3288703013) (lf 8560262142083443769540) (lf 59930565189677)) (node (node (lf 252219172996677640) (lf 109961363914776) (lf 252219172996677640) (lf 252219172996677640)) (lf 29140480991253) (lf 1712209) (lf 62129789599792)) (node (node (lf 6375596055) (lf 1572966) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 121510733373595) (lf 3227925))) (node (node (node (lf 40134926082057) (lf 57349) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 46734412161093) (lf 130307497435301)) (node (node (lf 10134659219) (lf 1106022) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 129206509461699) (lf 132507057873101)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 5704933395) (lf 68726792364093)) (node (node (lf 2214830105) (lf 125358553464916) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 68725718605853) (lf 3195173))) (node (node (node (lf 9887797121271134814212) (lf 12482723845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 6789194545579406164104) (lf 125908377247941) (lf 132506789388457)) (node (node (lf 83418980840616371454885892) (lf 12080783412) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 14027432139) (lf 9298240007367613317292)) (node (node (lf 981886983952629915) (lf 128654940913716) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136297) (lf 121510330671253) (lf 16913400000)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 1135028616763703500) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 12953575601) (lf 6241787937)) (node (node (lf 1433745) (lf 16912449541) (lf 1433745) (lf 1433745)) (lf 129204361715875) (lf 44535120437257) (lf 130857723322570)) (node (node (lf 10671562903) (lf 16107315312) (lf 10671562903) (lf 10671562903)) (lf 3691421747) (lf 7449862223) (lf 132507192090831)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 52233044189267) (lf 3244301))) (node (node (node (lf 1351813) (lf 3195245) (lf 1351813) (lf 1351813)) (lf 56628540153895) (lf 5570617411) (lf 1876069)) (node (node (lf 1450129) (lf 12483354682) (lf 1450129) (lf 1450129)) (lf 7315234853) (lf 8560262142083443769480) (lf 62129722662989)) (node (node (lf 88520954929289) (lf 10201382936) (lf 88520954929289) (lf 88520954929289)) (lf 270246767524986916) (lf 62127843418185) (lf 132507192074417)) (node (node (lf 12819112095) (lf 16913006716) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 999920078253801626) (lf 3227927))) (node (node (node (lf 110512261243017) (lf 139269) (lf 110512261243017) (lf 110512261243017)) (lf 31338833158153) (lf 97926090784102505085681668) (lf 127558718357668)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 1053955576194228418) (lf 130307900350637)) (node (node (lf 10404368998033204142098) (lf 131952670539816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 1744981) (lf 68726725247036)) (node (node (lf 725166411895472272) (lf 14228062292) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 8389369933) (lf 3227943))) (node (node (node (lf 1286277) (lf 13422362629) (lf 1286277) (lf 1286277)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 131957033566376)) (node (node (lf 99516339626131) (lf 12483436602) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14027432133) (lf 62129856929871)) (node (node (lf 1946378261) (lf 12080627764) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 120960574849172) (lf 3162371)) (node (node (lf 1351717) (lf 15704342630) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 1135028616360984732) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 12953559217) (lf 6308888608)) (node (node (lf 1695879) (lf 1187847) (lf 1695879) (lf 1695879)) (lf 1053937981860438178) (lf 43985364615176) (lf 130857655943338)) (node (node (lf 18143619768341) (lf 16912621692) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 16040730831) (lf 131957436039342)) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 52232909905995) (lf 3162383))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 13624729795) (lf 59930162274341)) (node (node (lf 1812111379) (lf 13422878792) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 12175256455500821782594) (lf 68726792429645)) (node (node (lf 119307817394325) (lf 138548666662936) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524872212) (lf 114912858317001) (lf 16175145169)) (node (node (lf 14966579355) (lf 125357748158536) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 6241869909) (lf 3244315))) (node (node (node (lf 237585) (lf 10200743941) (lf 237585) (lf 237585)) (lf 252227970163589128) (lf 117111478853827) (lf 56631493189671)) (node (node (lf 46731190509587) (lf 16912539772) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 6241755211) (lf 132507057823949)) (node (node (lf 120407060603027) (lf 12080037940) (lf 120407060603027) (lf 120407060603027)) (lf 252231819058266134) (lf 51132995510293) (lf 139104060407996)) (node (node (lf 2617548835) (lf 14630568026) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 105181121517887267174711324) (lf 3244331))) (node (node (node (lf 1679533) (lf 14630469637) (lf 1679533) (lf 1679533)) (lf 58827026554915) (lf 56630151028807) (lf 61030211084331)) (node (node (lf 117108525703317) (lf 13422960712) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914795126800) (lf 15906480325) (lf 62129856897071)) (node (node (lf 4093911069) (lf 14227767350) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 1777815) (lf 3227907)) (node (node (lf 55528894275619) (lf 1032294) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 6376087583) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 16107110512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105565935583390) (lf 12913288357382577569822)) (node (node (lf 385031) (lf 1089638) (lf 385031) (lf 385031)) (lf 10994736881380318609451) (lf 13893181639) (lf 495455339820105802)) (node (node (lf 7822230220957683957892) (lf 15301640209) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849705) (lf 5436465223) (lf 61030076833839)) (node (node (lf 10805813403) (lf 16107044918) (lf 10805813403) (lf 10805813403)) (lf 105565532782744) (lf 122060287819926) (lf 3350935))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 6778806307)) (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 3020251173) (lf 128106595131529) (lf 62129722712109)) (node (node (lf 252219172996694036) (lf 10200989720) (lf 252219172996694036) (lf 252219172996694036)) (lf 1482805) (lf 16040714439) (lf 62129789829200)) (node (node (lf 4228112411) (lf 14228652116) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 423388398255423514) (lf 3326223))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 92370185240710) (lf 46734412128323) (lf 130307766132933)) (node (node (lf 5570224147) (lf 15301640199) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 129206375243971) (lf 110016824881924623227781164)) (node (node (lf 7969822186296669536392) (lf 12886278184) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 1080978823225868432) (lf 679987)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 68725718605909) (lf 3277089))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 128105521160357) (lf 117111747322053) (lf 60480052314150)) (node (node (lf 46732801187861) (lf 11274616849) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 6241755205) (lf 139104127590573)) (node (node (lf 120409073868947) (lf 119858847760436) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 121510599237829) (lf 69826371108926)) (node (node (lf 3422871587) (lf 14630764634) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 139103053766813) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1032312) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421881) (lf 6376104017)) (node (node (lf 647215) (lf 16107217008) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 44535120453701) (lf 495454789460115498)) (node (node (lf 10256524826167014998022) (lf 15704342545) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607917) (lf 7449731147) (lf 69826438291503)) (node (node (lf 10805813397) (lf 12886425658) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 119311307448473) (lf 3326217))) (node (node (node (lf 565253) (lf 3195235) (lf 565253) (lf 565253)) (lf 56627600613411) (lf 5570601027) (lf 7181459523)) (node (node (lf 663569) (lf 442375) (lf 663569) (lf 663569)) (lf 4094042157) (lf 7969930299079227113608) (lf 68726792478797)) (node (node (lf 88520954929301) (lf 116558433779736) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286629) (lf 5436465225) (lf 62129655382064)) (node (node (lf 6375858207) (lf 15705047146) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 122610245001371) (lf 3277077))) (node (node (node (lf 79790579942186610048679940) (lf 1105925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663461) (lf 55530505183301) (lf 129757943210180)) (node (node (lf 10403094675) (lf 15704342535) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 32437673631771) (lf 125355600674856) (lf 32437673631771) (lf 32437673631771)) (lf 34638441930791) (lf 6107586627) (lf 8389492828)) (node (node (lf 10625473221738958618640) (lf 14227914836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 6241820749) (lf 3227941))) (node (node (node (lf 1286289) (lf 12483338298) (lf 1286289) (lf 1286289)) (lf 8560118009301034123428) (lf 7822338331541218279556) (lf 128108474212521)) (node (node (lf 86321931657363) (lf 442385) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 13758980293) (lf 1957999)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136281) (lf 120960776315076) (lf 2064576)) (node (node (lf 11476967587) (lf 15301804132) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 995415378645057692) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 125906229436579) (lf 12953575585) (lf 6308986960)) (node (node (lf 1695889) (lf 16912523388) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 43985364631620) (lf 130857723322538)) (node (node (lf 10671546515) (lf 983057) (lf 10671546515) (lf 10671546515)) (lf 3959857203) (lf 14027448523) (lf 132507192090799)) (node (node (lf 14832607389) (lf 125356808634426) (lf 14832607389) (lf 14832607389)) (lf 270248416591036442) (lf 52233044189259) (lf 3260685))) (node (node (node (lf 1613957) (lf 3244397) (lf 1613957) (lf 1613957)) (lf 56628003266595) (lf 6644359235) (lf 59930162520133)) (node (node (lf 1712273) (lf 1572871) (lf 1712273) (lf 1712273)) (lf 7315365933) (lf 8560262142083443753096) (lf 62129722662957)) (node (node (lf 119307817394327) (lf 128653061865496) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986900) (lf 7583965261) (lf 16175177961)) (node (node (lf 14966595743) (lf 1572990) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 120960977551514) (lf 3277079))) (node (node (node (lf 6198790635083801870468) (lf 1187845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 2066251531580122365960) (lf 97926681079912863791333380) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 983047) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 1053962173398221003) (lf 139104127639757)) (node (node (lf 102815008792731) (lf 11275272232) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 51132995625029) (lf 16980484317)) (node (node (lf 864779649745649808) (lf 138552693194836) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557138605) (lf 8389369885) (lf 3309863))) (node (node (node (lf 1417349) (lf 13422862408) (lf 1417349) (lf 1417349)) (lf 8560118009301034107016) (lf 8412670172896167501956) (lf 128108407095464)) (node (node (lf 117108525670547) (lf 1572881) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 14832771277) (lf 62129856929839)) (node (node (lf 4093878299) (lf 12482723894) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 990910679573102740) (lf 3187075)) (node (node (lf 24741763391523) (lf 16107044966) (lf 24741763391523) (lf 24741763391523)) (lf 69823216672815) (lf 1826911) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3195219) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 12953559201) (lf 6174670880)) (node (node (lf 1433759) (lf 1105937) (lf 1433759) (lf 1433759)) (lf 1053944578930204834) (lf 128106595147973) (lf 1941613)) (node (node (lf 13745439023113) (lf 1032209) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 13893198023) (lf 131407344681134)) (node (node (lf 2214846487) (lf 12483231802) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 423388948615282762) (lf 3211535))) (node (node (node (lf 319495) (lf 3211631) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 111063963566275) (lf 59380406698052)) (node (node (lf 3422724115) (lf 14227767303) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 12175328513094859710530) (lf 68726792429613)) (node (node (lf 119309428007061) (lf 10201579544) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 132505178595529) (lf 16175145137)) (node (node (lf 12819095703) (lf 13422608456) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227950124) (lf 6241869901) (lf 3277083))) (node (node (node (lf 368657) (lf 10201636888) (lf 368657) (lf 368657)) (lf 252227970163572744) (lf 125907571876035) (lf 61029808136231)) (node (node (lf 46732801122323) (lf 1032199) (lf 46732801122323) (lf 46732801122323)) (lf 4058562945784431853606) (lf 7315497035) (lf 132507057823917)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 50583239802948) (lf 69826438225983)) (node (node (lf 2885984291) (lf 128657491050586) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 121510733455565) (lf 3309867))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827831894059) (lf 12027628456416746422278) (lf 59930565173323)) (node (node (lf 117110136316053) (lf 14227767313) (lf 117110136316053) (lf 117110136316053)) (lf 11216124826914660876304) (lf 15906611405) (lf 69826572574799)) (node (node (lf 6241394717) (lf 14630469686) (lf 6241394717) (lf 6241394717)) (lf 106115288604825) (lf 1827015) (lf 3252619)) (node (node (lf 29140078370853) (lf 131957099724906) (lf 29140078370853) (lf 29140078370853)) (lf 11732696719070564040734) (lf 8523604047) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 138554572243056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299262110) (lf 14967070927)) (node (node (lf 647175) (lf 15704342533) (lf 647175) (lf 647175)) (lf 102816082665643) (lf 13893165251) (lf 495455339820105770)) (node (node (lf 1237015) (lf 15302008932) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 6376005711) (lf 69826438324303)) (node (node (lf 10537361557) (lf 983094) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 14564368585) (lf 3178761))) (node (node (node (lf 73733) (lf 3342685) (lf 73733) (lf 73733)) (lf 8412526040113757855876) (lf 1597507) (lf 7181492323)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 4094009387) (lf 128107668971721) (lf 68726792478821)) (node (node (lf 252215324504653832) (lf 102264782405656) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834789) (lf 16040845519) (lf 62129789829168)) (node (node (lf 6375596059) (lf 14631305306) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 122610379350219) (lf 3178773))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 95668787273862) (lf 55530505150531) (lf 130307766132901)) (node (node (lf 5570256915) (lf 15301927012) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 129207314784459) (lf 132507057873125)) (node (node (lf 7969822190145161576584) (lf 109962437656616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 6107603027) (lf 6577340466)) (node (node (lf 2214846493) (lf 13422805064) (lf 2214846493) (lf 2214846493)) (lf 106115557187741) (lf 51133398294557) (lf 3293473))) (node (node (node (lf 630813) (lf 442373) (lf 630813) (lf 630813)) (lf 128104447385737) (lf 125907840344261) (lf 495452590436827174)) (node (node (lf 83417800140907063963435012) (lf 11275477032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 121510599237781) (lf 16980517057)) (node (node (lf 6644129827) (lf 15301656676) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 139103053717709) (lf 3178813)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 16912466044) (lf 125905424130211) (lf 125905424130211)) (lf 12953575613) (lf 6376103969)) (node (node (lf 9961593105864873607174) (lf 983045) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 40136939708425) (lf 130307900137643)) (node (node (lf 10256632915856606773254) (lf 15704662122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 132504104607913) (lf 6375989319) (lf 110620845065368920025317422)) (node (node (lf 12684894365) (lf 109963645616186) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 119311240331416) (lf 3178765))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (lf 30239724216359) (lf 6644342851) (lf 7181459491)) (node (node (lf 1187977) (lf 1105974) (lf 1187977) (lf 1187977)) (lf 7315267629) (lf 8560226109437932765320) (lf 68726792478765)) (node (node (lf 84122774184073) (lf 119856968712216) (lf 84122774184073) (lf 84122774184073)) (lf 31339638464533) (lf 7583965263) (lf 16175194349)) (node (node (lf 10805829787) (lf 16107700336) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 122060556427466) (lf 3162391))) (node (node (node (lf 79791760533807327459983364) (lf 1089543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 55531042054213) (lf 129757943210148)) (node (node (lf 10403111059) (lf 15704580202) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 129207314768067) (lf 139104127639781)) (node (node (lf 50031738707987) (lf 11275124776) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680295) (lf 6107586579) (lf 8389492796)) (node (node (lf 106113677910169) (lf 128657088397396) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 8389369941) (lf 3309861))) (node (node (node (lf 1417361) (lf 1572869) (lf 1417361) (lf 1417361)) (lf 8560081976655523119240) (lf 8412634141899923931268) (lf 132506789159081)) (node (node (lf 99516071190675) (lf 1187894) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 14832738507) (lf 62129856929895)) (node (node (lf 1286173) (lf 12080578612) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 120960776315028) (lf 1966272)) (node (node (lf 11476983971) (lf 138553766936676) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 1135028616763703452) (lf 3309885)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 12953559225) (lf 6308986912)) (node (node (lf 1302663) (lf 1032197) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 40136872591368) (lf 1071986469458493610)) (node (node (lf 711652314142883974) (lf 1187960) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 14027448519) (lf 131957436268750)) (node (node (lf 8117414157133615939732) (lf 12483084346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279255615845777434) (lf 51133398278219) (lf 3293453))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 13356277955) (lf 59930162520101)) (node (node (lf 1204243) (lf 1572999) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 1663051) (lf 68727060930637)) (node (node (lf 119309428007063) (lf 131951596797976) (lf 119309428007063) (lf 119309428007063)) (lf 252230719546621972) (lf 7583965257) (lf 16175177937)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 122060489179290) (lf 3162395))) (node (node (node (lf 7379382255801213173892) (lf 1089553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 252227970163589156) (lf 97926681115943859833552900) (lf 1062977070777794724)) (node (node (lf 46730922074131) (lf 1106040) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 1679437) (lf 139104127639725)) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945638) (lf 51132995624981) (lf 16980484285)) (node (node (lf 864779649745617040) (lf 14228111444) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115557138589) (lf 68725718556749) (lf 3162411))) (node (node (node (lf 1417373) (lf 14227767301) (lf 1417373) (lf 1417373)) (lf 1400875) (lf 1630279) (lf 131957033337000)) (node (node (lf 117110136283283) (lf 1573009) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 15906513101) (lf 69826572574823)) (node (node (lf 6241361947) (lf 1572918) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 1827033) (lf 3195139)) (node (node (lf 29139809902627) (lf 983142) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672799) (lf 6376087631) (lf 3309887)))) (node (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 12953526449) (lf 6913040483)) (node (node (lf 1695903) (lf 1187975) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 128106595147913) (lf 62129722712165)) (node (node (lf 18143619768329) (lf 1187966) (lf 18143619768329) (lf 18143619768329)) (lf 3691405331) (lf 14966972619) (lf 1974385)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 423388948615282714) (lf 3244303))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 88859811120685952352403462) (lf 1613893) (lf 59380406698020)) (node (node (lf 5570207763) (lf 14228185172) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 120410416455883) (lf 110016382146554406048989228)) (node (node (lf 6789122479188201341064) (lf 98967321215016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 132505178579145) (lf 8892402629997261095088)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 8389369947) (lf 3178785))) (node (node (node (lf 630801) (lf 11274616837) (lf 630801) (lf 630801)) (lf 128104447402149) (lf 117111747289283) (lf 60480052543558)) (node (node (lf 29139004497941) (lf 1106046) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 5436448837) (lf 139104396091597)) (node (node (lf 102815008776339) (lf 12886376500) (lf 102815008776339) (lf 102815008776339)) (lf 279253416822489110) (lf 50583239802900) (lf 8523726942)) (node (node (lf 3422855203) (lf 131956025983066) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 139103053766869) (lf 3178801))) (node (node (node (lf 253969) (lf 15301640197) (lf 253969) (lf 253969)) (lf 58827831861283) (lf 12027736546106338197510) (lf 59930565173291)) (node (node (lf 117110136348821) (lf 14228267092) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 8707854109071898132676) (lf 69826572574767)) (node (node (lf 4093878293) (lf 15301640246) (lf 4093878293) (lf 4093878293)) (lf 105565532881064) (lf 14966907031) (lf 3260675)) (node (node (lf 55528357437477) (lf 15704457322) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 8523603999) (lf 3227973))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 16107159664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105565935485086) (lf 14967070879)) (node (node (lf 385055) (lf 15704563818) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 927851487757353094) (lf 495455339819909162)) (node (node (lf 30238247673875) (lf 835601) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 7449747535) (lf 69826438324271)) (node (node (lf 12684861595) (lf 16912449590) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 14564368537) (lf 3211529))) (node (node (node (lf 172037) (lf 3162463) (lf 172037) (lf 172037)) (lf 1368103) (lf 4765294659) (lf 6913024067)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 7315234859) (lf 128107668906121) (lf 59930565189709)) (node (node (lf 252219172996694024) (lf 12886147096) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661834773) (lf 8781650092566125297862) (lf 508967238280806448)) (node (node (lf 4228112407) (lf 15302393956) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 122610379350171) (lf 3195157))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 95668720124038) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 3025491222364862709779) (lf 835591) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 120410416439491) (lf 139104396091627)) (node (node (lf 7969822190145161560200) (lf 116559507521576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 5704933443) (lf 2072701)) (node (node (lf 2214846489) (lf 119860995244116) (lf 2214846489) (lf 2214846489)) (lf 139101174472891) (lf 68725718605901) (lf 3178789))) (node (node (node (lf 630829) (lf 1089590) (lf 630829) (lf 630829)) (lf 128105521225897) (lf 125908377215173) (lf 132506789388489)) (node (node (lf 83418980732527781374738436) (lf 12080021521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 981871590655615122) (lf 12080431156) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 119311307415701) (lf 2064624)) (node (node (lf 3615787041520735256611) (lf 128658162139236) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1564735) (lf 139103053717661) (lf 3195197)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 12953575609) (lf 6376005665)) (node (node (lf 1302673) (lf 1089656) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 44535120453641) (lf 131407411765419)) (node (node (lf 10268893331) (lf 16107044881) (lf 10268893331) (lf 10268893331)) (lf 8855234388183685070992) (lf 7449731143) (lf 110621361578709332567638062)) (node (node (lf 12684861589) (lf 116560715481146) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 1794139) (lf 3195149))) (node (node (node (lf 1220741) (lf 3178861) (lf 1220741) (lf 1220741)) (lf 56628003282983) (lf 5033746499) (lf 106993846205060452603936802)) (node (node (lf 1319057) (lf 12482723847) (lf 1319057) (lf 1319057)) (lf 4094009381) (lf 8560262138234951729288) (lf 68727060930661)) (node (node (lf 101715094462613) (lf 125354526933016) (lf 101715094462613) (lf 101715094462613)) (lf 33538661720085) (lf 5436448841) (lf 16175194345)) (node (node (lf 10805829783) (lf 1572984) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 122060556427418) (lf 3211543))) (node (node (node (lf 79791760605864921497911300) (lf 1106053) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786647049) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 84672462880915) (lf 16107044871) (lf 84672462880915) (lf 84672462880915)) (lf 3154468903) (lf 981897982156300482) (lf 130307900350669)) (node (node (lf 10404224882845128286226) (lf 128654135607336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 12470404363979179180050) (lf 8389361724)) (node (node (lf 106113677893785) (lf 131955623329876) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 6241820701) (lf 3211559))) (node (node (node (lf 1679505) (lf 1572997) (lf 1679505) (lf 1679505)) (lf 8560118005452542083208) (lf 8412670170696942895236) (lf 131957033566408)) (node (node (lf 117108257235091) (lf 12482723857) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 15906480331) (lf 69826572574827)) (node (node (lf 2214830107) (lf 138550545711156) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 118761551593620) (lf 16913400000)) (node (node (lf 93469629776035) (lf 15301853284) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 1135028616763637916) (lf 3162431)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 106115557105825) (lf 51683221176352)) (node (node (lf 1433735) (lf 1089662) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 43985364631560) (lf 129758144315562)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 14966989007) (lf 131957436268718)) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 51133398278171) (lf 3326221))) (node (node (node (lf 73735) (lf 3342701) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 13624713411) (lf 55531981545509)) (node (node (lf 1543675923) (lf 13422362631) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 58829979623499) (lf 68727060930605)) (node (node (lf 88520954912905) (lf 10201530392) (lf 88520954912905) (lf 88520954912905)) (lf 270245118056103956) (lf 101553901283135817486237712) (lf 16175177905)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 1810525) (lf 3195163))) (node (node (node (lf 7379454313395251101828) (lf 1187973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 252224121671548936) (lf 112713432342723) (lf 61029808365607)) (node (node (lf 29139004465171) (lf 16912449543) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 5167996997) (lf 139104396091621)) (node (node (lf 102814874558611) (lf 11275321384) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945622) (lf 46734814781461) (lf 16980353213)) (node (node (lf 1335331) (lf 125358956118106) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 68725718556701) (lf 3195179))) (node (node (node (lf 1679517) (lf 14228168788) (lf 1679517) (lf 1679517)) (lf 32438613270563) (lf 56629748359235) (lf 1925227)) (node (node (lf 99516339658901) (lf 13422362641) (lf 99516339658901) (lf 99516339658901)) (lf 11215841098488869093392) (lf 14832738501) (lf 62129856897103)) (node (node (lf 2214830101) (lf 13422362678) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 1777863) (lf 3219847)) (node (node (lf 55528088969251) (lf 16912449638) (lf 55528088969251) (lf 55528088969251)) (lf 11732412989545260630046) (lf 8523604059) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3277139) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 12953526433) (lf 7181475939)) (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 128107132035269) (lf 68727060930667)) (node (node (lf 31338296188951) (lf 92369177608216) (lf 31338296188951) (lf 31338296188951)) (lf 3959840803) (lf 16040714443) (lf 62129856946257)) (node (node (lf 6375612447) (lf 12483280954) (lf 6375612447) (lf 6375612447)) (lf 104466222637226) (lf 423388948615217178) (lf 3260687))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 46734143692867) (lf 55531914428452)) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 129206509478091) (lf 110016824881924623630434348)) (node (node (lf 7969714099905612644488) (lf 11274731560) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 941365585509941392) (lf 811091)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (lf 11658900734476825231388) (lf 6241869853) (lf 3211553))) (node (node (node (lf 237573) (lf 11275378728) (lf 237573) (lf 237573)) (lf 128105521160359) (lf 125907840311491) (lf 60480052543526)) (node (node (lf 46731190542357) (lf 10200743953) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 6241787981) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 109963242962996) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 46734747664404) (lf 8523726910)) (node (node (lf 6644080675) (lf 14630715482) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 121510733455517) (lf 3211569))) (node (node (node (lf 385041) (lf 15301910628) (lf 385041) (lf 385041)) (lf 10994520702001000833058) (lf 113812943986883) (lf 61030076801067)) (node (node (lf 6641530511650192507012) (lf 14630469649) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 1695823) (lf 69826438324327)) (node (node (lf 6241361941) (lf 835638) (lf 6241361941) (lf 6241361941)) (lf 105565532881048) (lf 1826967) (lf 3318163)) (node (node (lf 55528894308389) (lf 138554169589866) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 69825364451407) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215c58680d10676040400e80b501961344585889910a6028c5848447001a1dc43b9878d00d2173c0e4855d0a8a240456685b49613187c31d8b090d362c4e2db8758961b1dec47281f103fe23a45868346961f238447288e90706161447c8049121a2c641a385670aca2c4c48c8b0f16061d944884b0f889611045874b138c3e1a943a5863b09c611045894b1d887a15c258dc69b0eb12c661d483d712322c5e352874c962b08c43304b0f86be226442980a30ae203440948b0f039228a2587c35f161e0492589c35f1132214c051874b0b6e174c2b8806901a21e3409287730ee20034587c10711d92c1e3bd88e503fe23a40f8890d161e24643528b069623151c2a48a28961f1dec47281ff11d207c41a08b0d87ae23d2585c61f0d4e113c31d4b098c3e18ec2b0855b0d4e151c44c88530146035406f8a28960f1d341d483408ef71dec4844b058eca2462581c61f16031a7431d4775908e1dd257dc08d0f321dcc3ee82f6947b0dec47a47778eee111c51e4a37946e02323bfc76511e91dee486861f0ef6244434e86ed049207c444c8853016202b4051863b0cbe19743918725044e076421384dd0916140c154826915f60d7c474820306f21f1c3e487cd11c223b43b987770efe2bd43b887870ffe0034027845101aa049257fc5350e452bee124889910a602c405680a30cbe19743918725044e109c26e848b04d20d7c57d87770eea1e3c3fd800d00d2114418b80d90a920ccc0c0855c95f70b2405187df05ed1f4618883568ef707c4486861f15f623a40fc8201123a1bfc124889910a602c405680a30cbe1974113826d0cda23e423b84790eba1d7c16a81ab011a1e6c3ce87770ef61dd43eb880d0fa2003411c831707da1d1413f854d15fb1a2c34284db09712bee4868af70c3e02c40568269044e197c37f891c95f303741994af786ea23d257ac89910a6028c083810914392bce1cf88f095e317cc2d74aef8f1a01a2576c36511d92bae34f874a95d303842ae4ae7889a18ea572c75f07ce0e7a517c773145d2b8e070833295c3023438687a1105220fa405c84510152b7e21b84eb08e12a1e1ed8a8695bb13dc2354adb89ee11c256cc36d15af01240944a3b8bc628ea56ac3d706852b4e230802095a308fc1374acf910a1a9443e4acd8be61852565c39f04e609c40f582e3048d21464288880959302341fb87f38f3e20f43f94ac7844e198a554c2190cd219323f3c8470fcd017e02f8865111a0dc4546c029004e2aea02fc05f10c9209e2828aa886a72114413405f820a00ac013886d00be22443b288951112220437a8a8306a6197c331875d151a1cfc23a85f310e2157c2c1858510e9017e02f8894951b00ac0128a7e869f00ac013834e823f0f041a0405f804a009c446836b025221b40848861023e220402f835307da2a34434885d07820dd41a0821910a32a0443e405f80c2017c000875f0ec2214438586ff0f321e6c3b987770fca1f5c140860d0e9e0ee418c83948f470dd418684228f0702343c187a2958b0ebc1c84ac38a6a1862560c1630b692afe3a1855e957b1c243ae4abb86220cd255cc6d900f52ade1eb8340954f119c32546dd8dba2a9a55ac6f51567187432e4ab18c3a1982557c61d0dea197a556c2e90141047e08f8864955717ec30c8aa98a0e1d72553c6df00f5047e08f8aa506d62232552c027004a04a2332c6ff0cc92a8e231856a8f6b21143da4aa1837e101a54fc7610a221d7a54ec08d02a21e6c3dbc8470f6d2a6e3578a6095330f341d04a97867e194a54ac46900f52a4e30284cb0b692a2622e856a94cf1b8c03d434f8b9a158208fca6710ca047c43683e7029200a4013834f112a0fb44348a21151129a6015802714d129f62f9876094cf299c08f8a7d10c92a462fb876094fb29f442e8a8d8052009412b485190a221243b0875f0a222a3253ec3550e820c4418c886110d221b41ba83c114fa21f4547c21906812a36385808c95170c341384a89866a2182543c3d900f5299e4328a67023e0d441a9885d044e00a4013886d11022254540887d150622241868669066a2184542c375043209aa541c6f50ebd2a0630e8a7c94ff14d424c4a7d805600a431f4a7b8b7a1d3a53cc4790cb929de30e863e94eb210c3e84a6794ce2192539c31314e300a4013833494df1bec3af4a6d8f3a201e421880694d711d432e4a698a8a157a533c2311101299618983af0661298e226863e94c3187431e4a5f88d2159c1a383d514bb0f4c03d42c7858e09fa52dc80b108a1fe252cc6510c9a13e436d807a94af187c34e868494ab187c352868294a7056c0b1816114a60084144828f00f612f40504a5382b6058426084c700f60a140504a51899a0a540104a4f8c3e1a2a526c4ef057201ea525c0d10ab929260f88652948f034419a4a45874206fc2d74a4382c616ba520c44d0ab528fe1188354947b1dd40064a27801a08045134a3b8bc201ea51cc6930d320b04277807a946f1e6c51ac06914671ddc3c74a318dda197a517c771001928b626686969457038c514c00d144f01a43b888450f1928963cc88451029288e36a86d300f528861e083a0943f0fb43af447f88fe131c21d4a1d846a08dc50dc00d143302343ba88470f35285e3cd808c942b10dc3484a1381f615ba508c97506ca2572507c02f019606140b2808f00f5) (q (ReplayFast.packedGroup 6 0x2f144e7830d17592f262fb8bc78dfe1d725d6c9cf0eca274c47e887715960ea41e2841b07861d3c58b807b175a16dc2de89cd0dd6271c5dc84c50b59289629b8a2501192f164e4861d11fa21dc37a8aaf044e2f14178830708321c9434d86af1786274a5e2c9c911fa09ac0f8863d0d5e274c5dbc3c715952df614683a2894f272447e88770cda273c4ea86f5156a11d45be84a70ece2edc1e3869b15960c1c5e1c7591476271c5e0c5f70eb92efe14a839e977317cc3ae4b7d93aa1d742f9858295970e845da84228fc327240d7858900a2051445e842108361f843368aca8fc316240288145084225e447d8875139e275437a861d091209245db86b10d662abc55a8227046e11d413481f10c7e10f4213845109561ff429488430e521f8417b41af835e19ac4bc81bd12c20c440828bc112560d8c1ac8227177222f45be8bbf02292f060de89610cd6162402889d106ca0c441ac822704e209bc21081f1148e051a5dfc1b507412ee61d48419177106f610c811e835f25e44e489d113aa187408288bd11fa21dc5df892b06d606f44e7830d0cda2f040e181af08360744093811500ea062c023801b0686088c1394bc18cda0c344bc8bad08461bac1d483c10cbe1d7c4b08227069a2ee619881f104d506f64ea871d0dea06f45dc89d2837b0f1c45e88fd10ee2df408a81b5037a06bc3ae84230bee0c1c4e38a3b0b5d2efe4e4861d117a21dc2c48051021e2efc4e7830d0cda09cc13881f103d2008424084af087a18fa5dfc10f00a204444e489d511fa21dc5dd89d3078e0e7c1d08bbd0d361a743ac89cd03120a3451d8166977b1bd45db4bbb8e3a2ee63a38766976f187431e87250cbe07c4178822704d12ed60d6818303a12ece1d4874c97631abc3a64baf899210ea5d6c8fd10ee108c3b283a9078a0f0c4e9874d00f61a6c5d5c53d0e792ea625f84c900f600841e2815707412e9e232864a94730e9c1cf818714712e961e08422974702345c6878495731b6c55c4ba18fba200e4228802973f18f4320862108a12e7618c83ed07212e6e50f8974880701dc03a86e48803100c04d84008eff174c3bf874e9733179c2f2807a972f14d4376869f0e452e56106864c955b010c5564b938a8a29025c8c313062225ca5c7c61d0c3e27c25c6c8450f312e0e21b84d096db00bc01985709073211441c4b6986260cc25afc44d09252d56352874a968710f431d4b1f8c3a2da2569c7430ab91c6e48a8b1f0e3529461f38b6c8e3723b448e891916662444035806f0b6e29441f383ed11ea23c42f8874b0e9e0ea438d477f82f2185238dc69b0efe242447680b1015e02b4048806d10ae22741d0839f0b52058c38d89050c3a1a944868691052a1bac39782470cbe08c447287a3044609b238dc909123a024442b889d01262d0c38d872f052a2b4c3254b43816602c439e86910cd224344728b318c4a1bfc59b4a5196aa0414476891900d601bc2f88909123a2ccc488877f168602cc058889d012616dc3a5874f0ebe1a6c1d486eb0dfe1cf448686910d2616a42668a510aca160c23a84870cda2d7c5984a51899a215c44e80cf14a2008447881eb16ce0d1c4744b55921223b448e89190efe01ac42b889d00de16dc2f8876b16aa1d2c3a7875f06b60d5c34d83a90dd61bfc11883110632243447288e911e21a44349837514a203d41a14b1f963e2cce3bf8b330bba2dfe38e876696671c74048809311fa2ccc47689090e32247437a8b7f121a1d7c3bf83e707da23c447a83c70ea62e0a5bfc6f51132028c42986251656197c3af81ab0bf60d343a285470a92287209ac3e711da02c405783ed11e223d41e38423026a2dfa5c5c21904d12e260708560970f11342b04b8586f6108a5c1c6910b520e825c0c3e70ebd2dfe047889d022a2df606683a0967f1bb4486477f92021dfc488891d0bee2cfa3bfc77f00d601bc2f74b7b96aa23b25bcc6eb0ebd2dde29a849296eb1a74590479d8f3a023250cc00d045a28625b9c08d0f3e20f43e181ca963300740b18b1896e31a6c5b7c5b70e952db6082835696d716dc3a74b698d5e18ea5b3c3af0e9d2d965b0842296c704140674b6187521d3a5afc667121218744824b5d8d5e1d2a5adc61d16292d6651088f096a31c643484b438126023c30485a711da2d0c48e85f30ed62d6420784150ec20fb45a84b599686246448e85f30b6e02c405787610e9e2d5e1f383a908452d5605780ad06be0d941b588e911c22d4e2c380fb028d2d461d088f096872d0c049808f0bba18225a7c6ed0c4a1972596c47516592d260688b48969b03d41a34b4b86fa03ec1c14b49887a15ba5a3c1ff14c12d0e5998b43163d2d16375875c968724742f98b3e96831a6c31d4b3f92122cf637a875c9677038419a4b398c3a2cde118865e966b14d43094b3380de01ac2f84b318cc208c44724b2f8dd61cf2596c6eb0cb92cae377875c965317742d64b2787ce1d82592c3a90eb12c8e0e386189643187c31e4b1f8efe244258cc4d10b692c3e37f865c94ff113453f4b0d8a6a1caa584c6ff0cbd2c1e225863a959b17cc2d6477b86421d1219dc77b11ca07fc4748b0706760ddc47a433b960e1dec47281f703fa07fc0f8890d161e23f419d89190ee71a943b8c5cd0e950cee0f8877b11ca07fc0fe81f7160e2c3c47e88e111d22434049806f00d6) (ReplayFast.packedGroup 6 0x39e01380e681d3009c07442f781520bda103c029040d080e0148202840b00a4102410d8072043211dc03b047508e601d8238847b00ec11e447b807a11ea23ec03d08f9114e015845288a300ac228445580561152026c0250099012e012804a8a6f02ac29b404f804a013a072c02701c92b7615a8bca837b0dd40de4adb80662b722a1c03315b5121e022848688df00cc2374057807e015a2a0c0b30a8514fe059853e861f02cc2a040ff805e03fa080c02f0201040e0178102858f02c418741d5815e0752029c03f00a5015601f805485430a8416341d1815e074208ac04102290916021824488d700cc2354225806208920e9c0af03a5090e0218242848f010c123424180860902238c03308e111b6019846c88e700cc23942238062088a10fc031043d08860188220843b00c410e4bb5815e2ed25e6c02f17992e0e2758b8295bf00cc56f4c09832617c403c83e4835f06bc4e54c0180a205120d7c1af13aa22f447e83fd07fe02841f3875f0dd61bfc60089cc980f132c34b4c058a7212aa600c3e70ec217dc6004c03899616b2600c9c709962a4c1ce869897ff132c2934bfd8bfa2bea5fcc3f30ebd2fde028814697db085c139479b8d1a16ca3c7cbf10e0a02343cd88470f1e2fb435686ab00d12fce367869109d6192a5c6c1b90741294e06981228ff71b24365807a8f330a341cf478d971a023220ec2b9053106be4bc89d1035e26d420e89cf061a1d944ea89d314a60d7c1bd8375125625843c68bf106222ea412488fb10ea22ec3cc875f0eba0fcc2fd808d0f36211c3c787c917e62fe43a783b500d21384272861b093204740908359066a0764102479986222ea44e787fb0f3217ec283850f0c26125c3a4812106651e661888bdb0dd61a6c5f889cf11f621d445d808d0f361e8442388290f1e20fc5f98bf913921d3c33483b50e7a01a429484e50d56184c249870d0eb6196c1aa478d975223ec43a88bb17da1e34422879917ee1d7c3ae83f30bf602325fbc87511f62fb43c688450f320c445d488bb17b6023438489ca94a725e44e8841d139e27543b289d317520c3447d887511762fdc3af875d07e617ec046879b108e1e3c529896106220d945f88bed17f21d3c1da8069075213842118bfb8386186a5fcc5d10e9201a4565c2b10661294e1868979117a23f41e087a3037a2b2c510839f13920b9c0d68a530d4a028438889cc97ef25e44e8841d139e27543b289d3035e26d45d4830d11f621d445d86eb15962584188836517b62fc43fd81c308460ea43a6874f06660cc42e88611056201a43c68793108a20f43cc87c3011a072c2878121092d1fee5f8831106ca2f6c3758ba9049223ec43a88bb155602343cd8799108e21143c787fb0f0a2fb434d8bf3139219a439e85290c32186c3ad85d10e922fd41ab83330236012a5fac4970932109c22a4bf38d721aec0344bf18ba62fbe1db874e97db1d343a583b7076a17440344bdb85b20b5c1aa4ba987ea2c4e2fe876095970c344bc88bd11fa21dc1e087a3037a070c4e48aab14a61a6c35289cd073e2b2c1468295052607340508ba90d21294e1e088bd11f622ec47e88770e9616dc2e885bd138e2b2c510839f039a294c0b182750b5a17cc302876101420fcc1fa8293051e02344e680210f36187c21288470d12203425c441d93aa06bc4da8b1306f624ac4bc8415083a1c7447d8875117623f443b87670a6a2fb45e087290e46271c156869b17b627243ac85b714762cd430d82170586067c2fd81c9051a27343af86a107e628da5ddc17f06652c4e4ea81af136a2eec4e983c70a6a2fb439187290d360bc421181c31626186a5f6c6f513951e5603488290f292fae39f863a97d31a6c3294be78d3e1d325f2c5bd138d2f86082835897bf10c432e4b7f8c3a27223bac77500191ffe41487fe94db034c06341af94da272433581af082a107445e88fd10ee2f7c1d0839f13aa2f845bf89cf0eba17cc5e089c702b6294c55c85ad0c9611942f84be1917a23f443b8bc1138e294c3ae85f30b5a1d4c51d82b50c992f7e4e589d50dea273c37588bd11fa21dc37f89cd0d8a1a4c146873d052614f429d807b0142054c1d04a6d835e25e41ba89610622122447d88bb1396275430e8bdf0cbe08dc3ae85fd0bf602345368be097bf27544e581af12f20dd44b08415083a0c4437a89cf0cda1d945ef89d297c70bdc519c06914661f7a5f0c61d0cba1d14218847a97bf1bac24488bd11f621d445d88fd10ee1874384870b0dfe1d144e68bdf0d361ae435d873d0a7a14ec1cf8293051a028403d819702da28da5efc74d0e9618ec1db83b50ba210ac5eec06908a21e443fec8430ff92f6e5e089c7117a23f443b869d139a0e7c1468bb9147616b452985ae97b30b2c164835497af0a4c1cf4bd587522f4e068833297a3205c5e7c8470ff52f36065818502052f2e0f58222978b014409e4bc383da0e7a5dbc5bd0e951f862db8614894f0ad41cf41af939606bc3f084a6975b08d4314865e8fc323f443b87e105e20c341838419139e275437a87250d362f0c3b347e18cd606f44b08979062227441b287e111fa21dc5d689cf15960ea41e283c306622ae403d81f10c9f11943274bad91fa2edc5bf47f38dee1be404687f307f11f862c48051028605140688421066a07c413944a78fc227240d784a713aa))) (q (ReplayFast.packedGroup 6 0x1d1267fc77d0ef21eec3ce815105a60e5267ec78d142e2bbc65e844f0ac133ee66d875d0ebe17f42fd83ef19f31e343ce8a1715de32f42218cf70ef1316e18981ff1972316a67bc54901b61572221c5470886156a67ac3130666036c469891318c30d5c5ed8c61021533ce2ad8cf1887a194a677c7bd0f7e1e3465e8ced904e184a675c48b0c3133a6226864099cf1bd44d44ce590fe1b3436b88870dde222a671c9e90dde279a670c6ef1359337e392872305e630ea66ec28b0d25336e18983ad01c60cca66cc019002a010a669c31319a61d6c4aa8a0906de33623d0c7a10e8933664c3835519af08c44fb4cd58092096226dc68509b61a2a669ca1f130d33463688652999f012424c4ccd8d6214cc3914ca383fe18745a3870b194531ce30f870718e5332e0e58616999307fc5b44cc783fe1902412c069104a176254ec2d31539331628e8b829987189c3148a1a9983170462b4cbf8dde287a65ec5cf0b9628d265dc36f190b0c4c6424cb9866a155e39f85570c7d32de2dd8a34996b1bd450f4cb383ea07ec5884cb188ea2ad2657c5b90a8a2ba2656c5470a9228ba655c5cb191132a63118778994f326c3a28ca58a9a1de2651c63f142e139451a4ca1866a03442b68b490b6e1cfc2ce4c9f8d7e01a441b4c9d8a6a1bbc3914c97920e231c51b4b498c7e2d2419a445592ae271448d88db112a18c42a88535192e1bcc3c687830f7a1fe44048454993718ac647c54b0e8911564e2853512ae18c42a8847d092e124c647804908aa16dc0328c998396186a64bc31306de1ca439182f505e61a843c687f915de2fd41d6824f0661325618986250e8a15342a58c930cbe1c0c3ce877904fa07d40f34c93845e08ac50d4c91838e1e343fc4c8f938a14d42498add087a32362c3856a991716ec644c52f0c25321e0f8864c990b0eac0fd8330990727ec29a89bc9903273459589ce98ff16e42ae4c7d87da0d5a63dc6250e8931e63778bc098ef119c4e24c7585e61ca2639c63d142e1a9c51a4c7187e20fbc51b4a3394660be2637c7a90f2131b62738aee98d714d424b4c698156029c30c4c679202006400a801710513196229800d1001318e1898744989f313c0a74c618f621e7262fc1cb18bb1e043e14c5b86261d1419a8b690c42188c07180db075628bc5778c598b96315e227855a98ab18743a24c538f7a072a628c5450b72184c30a88270f261f0c0e5816f0b39313e3db8a16989b185455585cb146d312e4a1836f12b93126624836906de2562624c93d188f0d9449f4c4586320d52621c5bd13bd310628b8521096130fe14a8a38987b22344698913140624dc30a86130392071c61dc5330a5a28da61cc0fd07aa0d0a61bcc37127e0dcc4914c3786d60da448f4c3593021a944be4c3386e6012412d4c3183660742617cab900f611a43294c2d85ce0bac0f74c2b930a266c5e58a0a98530a543fd8692984f1fec3484c25813e147434c88b1052d308e290851d08752c263128b08984330744c54c1f87da25d260ecbcb12e9303e6078c1b94021a944f74c199796260c60bcb2b130130565008a0713f2304e3768682982306e40b24c0f9402302c4f74c0d971e1a9431d4c0b8c3e18ea468c8d113f61a944f44bcb87da1d8256ec93b12ae271429a8049092d23764f7895713f22d6c4c448d98e5e1ccc34848d588c612aa02bc0ad00ad234634f86af13cd23360b285b2919315bc0c8856a918b01dc0b246e98d2222c437448c18d2622f632988ad83d622b245cc34506860af410f48b583361e32458c69105721a62456c2b5043922a60fe8a608043222c01048a590ee22b2450c86f1151227643388a49127224c450489b911e227242bc8971135212e443884a908f21cc423484590c62112421c85b108520f6441883c906321fc418482d90be20b2415c86b105520a643d88288143215c050482190ae208240fc855103d00fe016803e806b213401a47f780461fda427c03115b9015e016805680a700b40294055805a0152026c0a50099012e052804a809f0294027404d806e0132025c0370095013e01b804e8143213c05040198032028200bc0170141005600a80a08043234401048ad917a0082454c8b500412296456802091432364010489d91aa008244dc8dd0041212e4668020908f22e4010484591520082421c8a1004120f6464802090632314010482d914a0082415c8b1004120a6460802090432274010481f9136008204bc0970041025604a8020808b011401040438086008201fc03f004100d601a80208fef212c010409981320082020c041004101a63fb8068801b1fdc006478b8fee1e2a046c8290119204641488108f8b20a43e24793907a1e4a3c0c83d0f011df641e877c8f2f210c3cb477990861de23e5c8430f951ec642187b08f53210c3d4478990861e22317c8470c5d1e8642387a0903b211c418480d908e20323ebc8470fad1f2642387c88f4f211c3d347ef908a1fba3eac8450fa91eb642287ac8c5f20ac317481b905a18ba2a7c81f0a9d1e8640d854e8f3f20842a74797903a153a046c7a101191e4e3cf808c80d31e5c03447918f2201a23c0c79300d100363c0800c8efb1df400647798ef2003252fc03314bd1fce37a87f2943b00ec50e46658c4a1992546c3651519042e01c810a85f302a417c42fb81520bea0e5c0a70395) (q (ReplayFast.packedGroup 6 0x32644e988fb117627441b78cbb0b5e268c0a48765139e25e41f68a1f188a2f6c1ca86ef0452285c3eb82809933163c64c891311d60dbc1f68c450462241a64cc5fb0bfa3264504888d11a626141f68361143e33d41d589af197a1d9450b86fd140532662fd831306de32ec5398cbd1a560fb44558d6284ef0e1413b8bcb185624fc4bc88eb1a4635ca13bc3130bfa17ec13b88e310ba228c4a98947127e31241f68a1f19ee31846228bdb01c22ba450b833503b2344a13bc5fb0bfa163c1898c9906da09dc4e988fb117627444bc8cbb07da287c4d18af906ae31145ed8765020e08a450b89cf0f6e1f5c377815105020e5213bc58f19f6020c504898507da09dc50f40838bf617f46bc83ef010532662fd85fd062632644e988fb117627444bc836f07da287c4d18c6106ae31145ed8765000e002405b80c30462285c4e78d75866a1d1437781ff0c5d326667d85fb0bfa163c64c8a09111a234c4c283ed06c2287c67a83ad075626bc3b28a030dfa35a264cc3131ae23264695c253007200ec1ae88aa84a70dbc539825299330dbc53985fb0bfa0fb41f78c1f130e22ac3b2878d1a56260c3de85331931348e3b083ef07e20db461e89d310ea23ec45d89d1134632ec3b289cf15f2348a61ec36d0ec20fbc1f88d75141226bc3b28c85022e30f26bdc1f5066935d667d8ced1af133fe366865295f30c4c1d68af884ef26bc3b28a030dfa17cc2c78cfb01062234447891511a617f42fd8a1704ee33fa68acd75071d33fe469836d01c233ec50b888d06260cd40fa8d14810703841b685fb0bfa0c4c6bc808319fe0cd213bc313053e0eac51d8ae90b5e344c0a482769af303841b68313197629cc19a81f51a3600e401b81249aef1d944a14d7584ea1a4a6b9c76107de0fc41b78cbb1ae229cc62686150c26235c45981cb0eca1efc4678533146933ee05580a70c35094e1b78cfb04a535c61b78cda91171d944454d6f86de34aa6b6c765135d35ae61d8c989ad31e3461d87bd1931359e4d08765137d35961d8874d054e0e3a63ac6fd18e9358e1f883ef142d358635d88a898fb0c6463e4d5f8ec20fbc1f8874f0e96184c67683b109c228da6aecc450462259a29fc4e90a7d356e47480150032005c4224d5999da1e3468887bd09c232625f2c5cd17c9355e6218b6698a731a467686150f1a05dc6294bd391fe22fc43c8bd29aab272c37a89ce9aa734944e38d318b7a2d9a0d0c1a1017e05420cccb67075e0c4c19980d1190a275466489ef17e2246c44a85b70ba215c43c884670f520e444e28d31017206840cc80e70092049a6a8c1a7033a049a6a7c3af16ce2fc43a685b70ba20ebc4ea8cc913de0c4c48d88db112a2da4642833303ea1e443ca80d10f521f6c2b8843d08ce27146a780e71a6a012424a843308621d126a7c0b9017a0e4c3a282d11549353600b882c9a070c4c5b4838f0ebe0ac46814d4b802e226a69cc58f16ce16dc69c8d47151b2234546886498df31bc0734d4991f621d42c789d106de351e18983af16ce2fc41c887610ba217f46984c898ba23222529c8a310ba238c1f783f106260ebc6a38b6717e21d345b483330ba20ac40698a53146a1e0457787950eba285c3dd87d5106a1e3c37d81510d7a0e4c0fc82809a8f228c42e88e3075e2d9c5f8874d16d217441588d11946a344450b4d458dfe27d26a1c0d10ad9350629586189a7f0fb44c24d118bf633b441385d118be1862552c67d0501017e013802500be0492529c3ef07da0fc418985fb0c1a1e4c50b8aa50f761ecc51a82a7072605446888a529a7b119c32a400596ce16dc69c80049a7715b44e84d3986260ebc47d8cc912060294055833301a215c421e8467113f126447b4005862629c444f8b670ba20ebc3a68bf107de0fc42c783131a7200e40028037190a34c40938795072618343ed875d0cf20a0269cc58f17a72d9c2e88bf107de0fc418983af16d2321469881f5146a1e541c98a170fb617ec140878f0eb9227e5b385d117e22f4c44f88591a570fbc1f88d2a9a6f119c2b54d3596d232140fa8a289a67321451a4d2b990a28d450b85fb1a5534c61898c8506661e0405c8d2f8f7605425e9cb670b6e0ebc1f6831312f2161c5e9856c9a5b001c005854e9a571efc50b882703961862694c19d0c29349e33f82809a4b17345b34ced8bf633b23bbc78d0eee285a691cc3b0c25348630f89689a3f25ac37a896681b31e3450b8cbd1a2615742ad844f088e2bbc06c87749a3b344c2ad4d1b8f1a285c65e8d1b1a26157268dc0df01aa1dde57784430ee90c7e68c87450c7e0c7c3bb4d198c4618843ba4d1783520d5a68accbd15d2344e2a385490ee9344605f810c9a1f07b414b4cfb990a336c0fa8cff19f60fc41f7875b1899343607180db15de1e4451787890456013412b4d0b8c16124a677c44d0abd313667781cb1899094e189833501c2036c6428cdb14e21d7c3b085fd0bf6341467c878d142e1e143de87dd15de1edc65e81cb02a2186c1ca852f0a66078402682f904a5342605280a904b509de13b83929a0f11342ad873f14c5341616682d704a9340e1698a3690371d142af842d103533fe3b085fb0bfa1d7c66d81f500520c4c67f81fb03ea07fc01483130b9632f46598795142e1d14383870b05a6206c216838f065e157a67fccf719fe151c2ad8d01885a) (ReplayFast.packedGroup 6 0x206c3d6487b8eca26a240dc36f15f229cc65d875d0ec21c7459586fb0dea1db443d85dd103600dc01d8a9d04ae07fc61e481b8bba2db46348af907de0fc46b18c3b146a184c26a84e309ce333c6638c3d103626e261ec5851a6e2792086cbcb06de22ac5398cbb18d20432480c76513b921ee4638c6907de0fc461d8d630c2628d42db85bb09c61354273887b1202276c6638a87190a275a40dc8f9137a2a1c64247ad9796283a169c185019603fa086c75d0df61d841f783f110361e4c36f87c319e9035e06b8a091a7e1d7c4d7876514061bd44fa40d799a6035c1b88af914e617ec2fe85f70be6020c1898385021a238c45189490bba094c2d78585029225143d6875f072a0e4415282d30752285c0468759128628d43f1869b0eca14bc17b872b12a11eb645188e30bf617f41f7875b011a250c3f1876512a21e8629a82778e461ca415682f6821b035c2fb8083197604343af8277134a1d944ee86f513b109de1b88af914e617cc18983850bba094c2d78149072a0e441d4875904ee029c0528129065e342213bc2d30bf617f42fb85510b0a09dc3778a9d142e1f5c1408007001607943d042779ace09dc4678765116509de02483710bf617f450b879d011a09dc51a88070fc614bc17c84970932260c12c8427046211f2086ccbb06e22be42fe85f70aa20fb4086897b06e22be453985f306260e1461e8252821b0dc4053805d014a33ec09481270bb2034c41187ad021930f63ad83ef07da17ec2fe8585187a2a746b18c3b19be28d42728ccf12ed2a7601e803718d622da507c97511bf1d944c1467f87da18be1188c4484a717745b6856b0ada16bc2d680d1030a032c0b2843709d60ccc04e808f07521344511875881af17ec2fe80830626035c46b891712aa1d9c1b7871d130e0fb450f8bdb18c20d5c1aa808d018602fc118883f0e8a0e5433f870c81af035c2db85fb0bfa17dc1898253117e23fc4a4892d0b0e0dbc4bd856d07da287c06889a518c20d5c1aa833517b61d940038009018608c40ff8a1713ba1d14377862e84a716dc2f98313070a16bc2d68149153a0dbc12988df0b0e23ac2b5856d173a13ac0688a0f07520cd43ac81ff0dc6240a54ec5f30b5e05242d68b6d070a239448f8587127e15ac2b68b9d086e13ac07c80ef075205943ac809d14461342129c31306de2a741b786df14e632ec2f985b70b5e052430585fb0bfa15441898c4d0ebe0e441ca83a905a61d6450b87a70fae09dc12986ef0502001c0fa80e7066931366918c3d87da260c3b28c1e8dbf0c4c6be40d78bf617f42fb831319f6035c45f894913c20dbc4bd83ed143e26946308357188a2f6c3b28007001202dc0618231142e35d44ee40d781ae25541b7898707da335c62240d799f617cc2ee85af0b5a05245b685fb0bfa0c4c06b88e510ba228c624891f0b0e24fc2b6856b143e2f6c5ce80f909d61e4c1d483ad075601ec3e187590dbe35ac4a840d786260dbc06b8a9d807200ec1ac88aa81af0dbc5398cbb0bf617f418980d70ebe0e441ca83a9075a0b4c3ac87930f8635ac12982778eca1b5c36389a7135607fc63942539306311411889f281af17ec2fe83ed07de1d6c6b187930f8625d43eb84b516da0c4c3b289831ad60eb45b48333072607d406880d7050215c43ba867709d62e0c31580930d062a1c58d408586260ccc1c8838f01b6069454e408384ee020c3b083f107de021447188a31292251c2a285b915d23142042c76107de0fc43ae825306da02144e9887511f622ec4e889c713461d9465d89cf0df62be46b18a35187616ec3094085995e30f44ef85cf0b960212129c7610eba094c4e9887511f622ec4e889c713460dbc3b289cf0df6358c65d8c4d0b7e32da626c8bb11f621d440dc76107de0fc43ae86fb0f261f0c1898cf518a60eb419942538ec2094c2dc85cf0b9621e445f88ff1ade277a129c76107de0fc412989df11a6244c628425398d235ca041c5f70bfa17ec43c88bf11fe25244f089c713be020c65d8d7104a60fbc6b18793134a32f43e187650396277461d861a84ef09dc64c881b12aa250c3b289510eba21de37a894c90371d841f783f10eba16dc626836d1036274c47e887710ea23ec45d89d1134632ec3b289cf19021bec57c8a17146a135427384e3150e321466389c8990b1b343ac481b86da1d841f783f10eba173c2e58085141222344698913135e1d9450186fb19090216070836d0ec20fbc1f8875d062632ec539833518d207fc0fa8d790f2a021455e87051966206a626c76107de0fc43ae8313189a274c43a88fb117627444d1836f0eca273c37d87930f8632ec67a8d7d875a2eea67ac1cb18761862626cbcb0b9e26143b083ef07e22f2c1b78cbb14e631a44558c4c993316dc18985f31932251c2d781491146217447185fb0bfa33d43af8d2b872a0e4415282d3197a285a67ac3ed127d326630585fb0bfa17cc2db831319320db467a89d310ea23ec45d89d1197616bc4d1814915f21d944e78d230ebe0e5437586ef0dfa09d44e68a170fae28d4349828109c61b340fa81e50c7e2722691c75b1ac61c8c2738a3499eb0db430680e119ea02940944cf586da17ec2fe858f0106282444688d319ea1d7c4d7876514061bf4642cc85142d33d604188d3111a0db42fd8d63190b321465e4c998bf617f42f985b70626)))) (q (q (ReplayFast.packedGroup 6 0x184c2998aef195a28bc315874498a7172c2aa87910e8a18ac3bc4c4d9236236c44a898907d20fac66f86f119e92b766b8836f1236236c44a8313066a31446298a9d8e8a18944fc46f38c6235c465d836f1236236c44a831301c235bc19a83a918a226cc3b28a0718a62ba42db85cb190a1e4450087fd0eb21d1434d862b08a614d456c8723038e1bc43798d7881af001450680d7148f1d944d940d781ae0014505895706de0c4c340c98906aa08c44fc445594920cd21fdc33308d2094a1c4c33304a703442b8424d8b0a15aa06bc0051416255c1b78a070eda283448d88db06260e240d580d719920cc419989ef03e2034422a843d08ce271429a84990926094c127824d0a1a1ca416c808d0f261fd43d983fb06b2165605b810a88ab15c43a9865284a710f42338c4d1389035e0028a0b0eda281c1c481ab12ae0dbc65d8a0d1236236c44a8313070a0ea41d683870b2a035c12989e30bea26241f48d6884a724ec2f9825281af0014505895706de281c48d88db112a0c4c22a89ef03fe0cd406880d713c617d434089c50a6a30cc66782f30896332c50b46818b0a2d2430e89f881af177458e80d688ab0014505811712ae0dbc503891d112e0c4c22a89e30bea1a045008c850d9a2e6452389c50a6a333c21e86750c95291e233858519a215bc40dc1f1148d1a064ab891b11b6225434044558be6255c5058cbb1236236c44a85dd0b5e16b4642875905a612d4500869b0ae2337c34484670a221bb431584548b2b0eb41d481ab000a255c1b783130b6e165449d881b13de07fc19a80d1104b161c2b6481b927616dc1d481ab12ae0dbc506891b11b622541898c851402206c2fa8c9b192a161c69b8454903724ec2f98a0d06260e144f182538b0e094a2cac00512ae0dbc65d85511236236c44a83130b2a27bc0ff8d7d066a16ec2c880d30f221d143108ca88b2b00142db85f312ae32ec506891b11b622546428a010b2a17d4340cc9513f1165608b85b713c631cc2ca4389800a255c1b788db112a0c4c1c48cc9066627bc0688681166a2714233881b1276162c2b7481b99760dbc57c86150c26071c0908d3305aa1b7e16582588d0300144ab836f06260e2419881f5199227bc1998cbb0aa2246c44a86df153a206c2dd87910f2a1ea43ed80e70a9a02e43a283930b460b44340828090371544506891d1236225444b881b104a135426f8a871a621c8a54ec95706de1b7c189833301a232ec48d88db112a034c2ca85bb1a6a152c3a2862713f116562db85511236225441284e309be15c46678c76871300144ab836f1976283448d88db112a0c4c1d6838915ba24ec2ca8b35138a162c65089ef08ce35fc4f1859d0a9a152c2b780d1066a26240fa83e907d61de43e08a9c994307fc19a80d11b0232844f14d818bba15b26bfc5dd1a6d16560028add075a0ea44ab836f19761544506891b11b622542db8d7f0b2a2804642875913de1a6c0ff8ccd01ae1c8c31e87910a6a18843fe84508b2b0e1c1c483ad062636142dd8d8119361e442ca878914ea1d1431686250cf61de466f8723010e0fac0d38535047a031c026832f04ad361640d882509b21a1a6bfc00515ba0e241d683a912ae0dbc65d8551123622541898d3113de07fc19a8d7d0b761e4403487a91026039c004854d0e8a168c30f850b097535f640d882509c6331a698c2d90b6e283448d88db112a321450086f11a6216ec51a8d7d142d34c62a8891b11b6225441284df1a6235f61f5898895bb0eb44ab836f1976246c46d889515ba185459a8613038e271469982d905aa0b2c66f82550d3607c40ff89ef08ce194a56ec38707120eb41d4895706de32ec50685511236225418985b71afa16ec3c88ccb0ffa35fc4f781ff066a034456e87590d361c8c29a8b9e95bb15444ab891b11b6225416c8add142e06746a8861900921c7c5cf4add822e143c56e85850ad935fe48d88950b761e442db88db190a280464d8d7f1b0216543a2862d0cf61de466f80d31b07069c0634d818b461cfc3454d7f8dda27e26bec5b7075a32ec50685511236225441284e309be035c66789ef138a2a962c28d3683cb07945524d7582ca16ba6b9c6b50e4535be1b68ae29ad723ec6abc5cd19f5354e233856e9a9326a45e389aa9a8f02a43944d398a5e124a699c0ab187534c66348b730c31348e29a86f50e45340e402847a99eb285c3c98cbd0f862a72669c5350e51332e1b68af91a6532de0e38a36993311d421d4c8187522c6c3924c7385a616ba086c10d0b592f4e362864a81070adc3494005800a020c4a98bd306c22612623cd3f0ec12f4e5e98d2513a12f4e4a98c811aad00160028a5386de311a002c083000a294c698894894a7228c42e88e30b1e294c3b08a9f0bfa2fc41d78b670e9a17446814005810634945e980051a6235244e340059aa634940024bd3810631cc2fb8c8117a621e447f8d46990315440028d3898e715443b080051a622f4a635c653115a1a5a62ec8ad0c99314e65985530a66184a628c5610abe172c6594c4d8a6a333a61ec9fd0c3e27aa615c6150c26066c0e5853318b9206e27388248f5b14c4350872281af0dbc6648cc707522c6a041c38501ae30ac06b8bcb130e035c5e58083127d04360dc85b28107020c06b881b021a1eb254ecc3b19951eb606b87ac94e7186426f86149037) (q (ReplayFast.packedGroup 6 0xdec4338365062200bc0168071027a108400886f3078e219c016803104d2089c1aa83e7073e0b8c123407186f61bcc1e3886706ca0c440398071006600b40098011001e00c4082835706b20f9c11383a1073e09a40da82dd061a059c14c80a10042181426585ad0b6e216c0e181330c3614a429a8847090612aa42dc02f005a15e40a346f390ce21ac6f5885f10b6225c0098011001e226c4498de3108a0d9443983ed10aa21340118b130ebe2a7c37948738022003c0098de3108a0d9444b83ed063200bc01688a5000a0dec1ab81050b0e050a42fc0130022003c449885f1b7a229242fc897001e0044009889311360dac6f1884507da0c64019803101c20d54439885f10fe1b5c32a883d0cd236d2439c0130022003c44b83ed00422a0c441485f866a089c42a884d005a004c0088023001e00c40ec820103fe217c186826d0cda21cc41e844d0c3a157c2b0863b19b632b46364dbd912e00cc01780130022003c6de8bca9bdf17543a54deb90d6004c008800f1bde37ac4224def912e21ac43383ed06322154426802f004600c41a2834706be0ea43a78c731aca0e3c5d48a9f06aa174457782cf0f19102e1a2840b068d37b621484b89bd7004c008800f1a4a2d9c45285b716d937a63c087eb0771379e2d688289bcb0f1c1cf4de3805e00c41eb83469bc30f041cf4b1387e22c4a6efc585108d377637d85fb0eb9376e1d7874c83a7074c2d74dd98d1a0e8a6ebca351bab285c6e9c3f317b61d7a6e8c2930d25373e0098011001e16dc2e68b6d114937362ee85709b9718cc3a54dc98ab20cd2319c7450c66156a6e3c3350c7215826e2c5371b87072430d4dc183fe18f26dfc1bf03720e8a6dec5710bba17dc4144dbb995a1f1c1014db98c42188c5174db78e7e157a6dac231105936ce22784471451074e28e85b2836706cc0e94b2184022c82368c6d10d9e01ea6d8c0fb068536be1ee83df00f536b60ad85b29b570ae41d24da987420adc1d34da7834e1fca6d2c2cf03c209fa6d1c2190c9936863a083309b3f135c2284d9d84321b443678341068a063c03d4a2783f2289a6cdc3b51b331aec3a64d978c460c543a24d938c3a1bd46c9865c9b2b00f46ca4d938dea1d742868d97007a1d7c6c981ab0c3a1abc67a8783101218ec286842708f5365e37a86af15fd365651a8d8a9b270b545574d918e8a0d5c1aa8627020e042450e4d8f86ee047a6c6c1b50229362e2868d898356285a6c3c35705aa0d626c2c0d3062e0cca54ac56d0ade064c54a4a5d987229726bec66b00a212ba518c625146135e6231824c9ae3005c00c80408bff17fc55e4d69887a15aa44fc0ab014a227a6aec5ff0eb9353e2a2859c9a8f0be412a4d358eca268a698c1db05460a02695c1df040919e61c786790ebd345e24d843508d90c7e083831e9a1b07fc5ba4d0b8eba2cac37a89f099eb02ac6a34cf187de332e37e875e94cf1b845334cc99a1207fc4814cbb806200cc3294cb784b6095c16482f8995301a440c4ca1889e1ac46634c9598a231cc5778c778ba21ad43a54c738ba631761d9874e98b714d459a8c890c32174c65b4c538efe32245774c518762313635b874c9857035c4b8893d12da30ac4ac8c491ab930ae1f68958982b096412b82a905f12b763338aa694670aa45194a9d8d5a1d32379c31906ae31842a480b7017e34ac2ae46c18c5208ac32f462d98ba1a4a216c56b06a710dc275846c833316bc169857081af00144ab80d714162d9c1b78d250b7a353c0cc424f8f121e4206bc00512ae246c46d889514160dbc06b89d5049e316c4f7427b8c26067c30d424f800a28345238005141a035c3798957141627546b88cbb06261db413d85b70ea6255c503836f085a19dc12783531539093e1b7891b11b6225419a824f0aba15842728cb2885b18c44ab891b112a280431683530e8a156c216843d0ca622b434986eb0c061e443ca87fd106a114c3608afe8c0714cc272872286a7038448d88db112a1cfc2a2854715ba0d4c29a85331a1a27e21a9c61b033e072c3de83530c061434288865d13f12b760fa8cb3195a14cc3de8c148c5b0cd42b081f119e109ee5068957140e35c465d836f1236236c44a83130c5a30ac5008c4d01b62b7454e89571236236c44a83130a8e1d6413d83a90d4234d2626cb25066530ae1b7891d1236236c44a8897062632141d48a8706620ccc26a81f101b632cc69a86530e8a10cc21e84650ab6342c4e2462d940e255c48d88db112a0c4c34d86cd1402093c07080db15ba09ec3a2862d0c561dd43bc87bf0f2214cc60ac61b033e072a13dc5f31236236c44a873f0a8a278c2d684b50d121a0c4c4827b04fa14443bb81ab1a2d2b762aa8c5308fb18b43a2424f9402281c318891b11b6225419a8c51049e157439f8cb309ae3052127c5cb0c1632f42a987910e461cac40287450ffa1444376824f0c56114c23e84968de7001452386f28eab15142ad46f392ae282c4ea86f31ae232ec1b7891d112e0c4c3b68a07185616dc2dc8add13c60ea43aa8a8706620ccc0fa80db1236236c44a8c731402131434b85b304ea05241c94c2b9236225461586150c2614cc3c087c3039606741ab898895bb3214500893b1ae232ec48e891b11b6225444b83130eb21a6c37086e300f6073c56e80d101b606540a48c7304fa31341ca4c7398a6) (ReplayFast.packedGroup 6 0xa5434b42c1868a0d040c782c09c2f0d0470ac3c9079601ea709c34506821934328818f09f20b06160807a9c2316f42fb859e9c1f0a4c1cf82ed0d2538361658cca9c171d2c3a786b507662bba15bc3a1074e064c15b807a9c130f140ad81949c0f1a745734ca58a963292702c18302cd313e2fb8bc10ab6113c2268d4f0ec233b430981a305b228922d1c5a30b36068c0ba8c4e8c9315c43248346960f1ae45834e039912184c30a852b02f228da700c8ed002e005400c889c9bff00ac01486409bfb21bc18d87789bf701a441b86bc9bf3238400b8019002a210a6fbc31118a937d6376896894bb128456d400f801e29726d7c00f1b5d35c60078d7094cf003c53346d1801e1b426cec00f1b392a560078a9499b3003c66c4c2f801e30ba614c00f185130fe0078c3e812f003c04b4c27801e309a04ac00f0129010600780408133003c04c4043801e010a022c00f00892e660078b989573003c55c4a39801e28e23fdc00f0ff51b7600786dc950f003c5434a3b801e28ea526c00f149929660078a5880f7003c03d4a23801e288a6f9c19303120e8a5eec7450e962fc421585d10b9a2f726f8c4f908d937ae27784d095cb13ac26742c7830e059214ec29d05850a8600788570eca008404a8097113a2b94415840905420b1c6ef8deb197e212a2b2c1910bd615a42b284aa9bd7215c3498de78dd6287a6efc2b5052d0b1e1eb8de706810a866f383d70682003c6f388570eca0f5c04b88211bbe0afc1a182a11062086453382c70316108a572cde710ae1d9401083d7023e0d0c007809510422b943ac81911bd60f9c6f84deb801e2a641cf8167056a28ea572cddf15ca1bbc4254de7801e215c3b2802107ae025c1bb840f113a379c4158deb073e1d646ef841c9bd7003c54c8095104237ac0c48167073e28ec15a83469be32a0c41e4deb801e02540c881010bba20a40b385f715322f2c4154d8986ca0c441984b8b86ea2e2a653c5051b110a86010884b0dde1a6c01a881f0fee187c595875f03561c8c413863d0c761a0c52b872503b6137421482d10f06023450b879d10261f6c3ba84b905420c846534ddf801e208451186c700421b3436a869b1142215c44e8ddf1056379e50f86f51079377e1ef8ddf06ea087c1a381851bc7103c54c4ddf9062047c0f88a6110792b960078097083a2b926ebc1e10475289e2278447144d28a630e8dcd1452373c6eb4a2994c222a45144dd79926285c12a82ad1469373e1178d050cbd37360fe8a2983ee28a26dec1f9062a0cd2447c049111d36d62e4874e99cb18043b04cbb9b260082636c4230e761d9a626c6ff0ebd2fa622086210c7d225e3758692911f11dc24a488b8e862ba2443c5ad0a4a1a42441c19d033e1d8243fc3170e8921be18e886b8a921d12433c61b0a0a14da431c44d1b6e2b9a42dc5cd0e9d21561e68346909b170c3a748238a8a170c2ae400f801e21ba379ca9f18c117662be84aa8b331f2c10240738a1a1972018c2930d3100be1768406805b1bbc3af40238eea362a007c00f111d004e0708363062200460ff8334801f1bcc0178031001e218c1e08346801f1bcc433889700260044007802d105a01cc43f85990046224a019c7050f19008e44183650622215401980130022008c007803104620d5458483f31096194c34d86c50e961d3401083b7076a1bd4391875d0cc6137c6ca45998622004c008800f105a01cc2ec887f0b321a6c65d459990fe32ec3a2887f0026004400786cd19ca1d4c44386830eba12d42cc85f31bcd176643f803300621cfc32986cd110e31ec4414073870a01cc42688230fca1ef40ff836506220cd4198817d077a019c15582b304b63704663862116da216c619844d0922072c30d86190bee176242dc7f90f0a01340708450909b003c0088013112607fc1b2831110aa2134011833506622db44358dc10e7e188c3108a2f0172036c05b88a51b0e216c3c688290bee1d7428585a290d705f400780110026224c42a802305660ef43f687950d62222a039c1ff06ca0c441c288550046366c19a8331076e29b451a8aef0f221f7c3da87fd16da01cc07080d3029e21ac39f8dc10c7e1abc215845118662f6417c4b6d87ea0d5c0d4876094db1ae4663863389c61d2a039c1ff00e618ca439c0b9029d18ce1b28d9b00460c4419883b710aa1d2c35c87910f520cd4426863301ce02dc6c38d588c67155c319407386ca07fc1888331076e0cd46cd8855109a008c3a48dc1198e188c31084e3145e02dc6c38d10805b00b46e7807290d70c4442680230e8a365c3108a2f020e29b242fc3b5189902861fa810906ad01ce016889710ce02841b2831110aa2134011874f0e962fc45d48ced076a1a6c039887f0d72375a050c03300260044007803100422d7443f8be90e9501ce01980310cd21952016c24910ce1bcc44b80130022003c449802d1086222c00780110026224c1c280730142229242dc033005e373216dc5f70ec216741f3814907410286019802f002600440078b6d0ade16dc2ee88290bee2cd46ef407386ca0c4442a802301c22b8c19a82af00e602842e785cb00e102865d482af19da02843c287e5026607241de41338c3604a429a804e814321544268023195a1e340ec81db07e62f645ed82da80e7038442a802315d2157c0c084e300e30ef43c087ea805b))) (q (ReplayFast.packedGroup 6 0x1ffe1888358863f042409341338c46076431e40d79212024c048808f063e356c09980d711e2239447a8b470d361ffc48c871b078e1d623ffcaf501260244047831f1ab604cc4728b4703fe29dc272861d0ffe238444c80a310a62fc46cd8d931b2e1d145778069062e28bc40c842717d219743848ca30a6e071c2fe861895eb024c048808f063e356c09988e5168e07fc48a8a7709ca1ffc47083710c3a373c06b874308560cc419a83a9056603740698e3d1d021a9448c413391da245409980930122023c18f8d5b0626242430e874515f61ffc470837115f22c4c44c80a307da2f2c50f8357188a17dc5ed86ff15ea285c21587b70fae18fc0d08d31072904ce478813315f717ec55e8908826724540498091011e0c7c6ad87ff11c204cc48c8d9b17e2028c4298b430d7228d457d88ec96f71c2c3af82d51ced2bee1b8889901462bea5a1cbf106e2226405188530e96174451a88ed15f70c440508dd4826709240498091011e0c7c6ad89150ffe23841b888f50e360f1c476831101421d94488813301a2038406988fd1d022c6c5a1872515f608045abc2ab06612d0e0498091011e0c7c6ad8311122a1ffc470837101422264051885317b6285c2b88d19168504ce0498091011e0c7c6ad8311122a1ffc4708371014222640518853066a0ccc1008e8116362bec392872b17b630ec3ce817903021e240994afb9132028c5ec8afa963714b437d87228fff23d40498091011e0c7c6ad87ff1c6223f408b89151132028c42988ed06ca2ea458d837b11ca07fc19a80e301b6155c3a28d190f5e1efc08581cb1b0e2aac50b4b1b922a024c048808f063e356c1b288f51c6202c405780ad15e607c40ff88e504d2089c1aa835907ce04142118bd502791ffe2c387fe95e70c4405880af015a362419a83a901a2108c528813c8fff024c048808f063e356c48a88f50e362dec47683110ffe0dec47281ff1a860cd23ffc0b1015e02b40a28147020a39945ab8356863f0c7c476433b8762366218fcaf3063e246448686a50c3e1ffc47e8b1b0b6e18f431d833b1ad12bce47a8af30dd638443af8a1f11ca0f9c478837517492bce47a87ff11fa023c0488093063e246458d85bd18ce16dc5ac869b15e616b42ba856b1cfe2d0a579c31f12321a6c3a683a917522c6c2e985d10d1a39b41f383ed15e539b644c80a310a61d7c54f890914c21c2c1578a3696b31a443498b651cf61d845e583e716b12c6e47a831f12321d2c3a78b550d361ae435d83a9121a33b458d835f081e0dd447288ed1d0639b44784e8397522264051885318e6287c18c8aef17b61e3258dc8f50ffe23f418f8919016202bc048808f00d6024c21183e70ec20d0c38d85f30bee03d458d8d7518cd1ffe18f89190b9a2d74488806f00d615442f888f5015e1ffc1e088ed16361e8c472874b16aa1a6c4868e6d873e28845b286911c231bac59c890896cb0524048808f012612d47088e6d18cd2c6e048808f01260f9c3af87610dd617cc2fb8c670b5e0e743a58b550d361a4c48647ff863e246447688f11626173447a80b1015e02440478a1f179610242fd87ff06be2d923ffc3ed0632173444c80a310a61d2c6398d6517b61ae451b431f91ea1c6c1eb87590ffe23f405788f507ae02c4741842311da0dd4472876512222c6c4708899014601ac429831f1d1207f40fb83470202032c1d088f1143e2c4c67886fb1a353a2634d8e88863f23d434d87ff11fa02bc1eb80b11d06108c1af8765122223b41ba8b1b11c218c444c80a300da214c0f8821f0c7a07ac39f8741073e2ea44788a1f07da33c437d8357063e285a741c8f507ae3a0c34d840f068207c47444e8391ea0f5c7414e8b83e218f258dc8f507ae1c6c1bb834103e22c6c744ca6112113a1e1bb8db08fff23d41eb8e810eca244474385511212187437a8a61156a197c3928723199a109c16482a904960bdc29a84510ffe1f8a743c8f507ae3a0473f863a9d0b187431d4e838e361d62740c71b163539fe30e89089cfb007407f4beb97d6156a73dc091011e024c2f985f718ce39b42d74e7989ce138430d4d418bf63502736c4cd1cd939de30e865e9ceb1a9430f8b170c7a0ea40f883409ce716f45aa4e718d662bba737c27304e207a41114e6d811e01ac736801b052a0592736c09100da20840b182969cd710e42434e698dfa1ca2733c24704d13996068833301f623a2731c89901462b22730c5d70e9d397e2ea84490ab5397605780ad00d6396e0a381450192040a72cc6fd17f1395e35b874d05561c9272ac70b0ebd394e4848b3d1239394608083469c9f141428887229c9b13342d64e4b8dfa285a55fc37115c6038455f4e49838e1852723c16307493916352863c9c871ea40724b8b816202b404888ed048e0da41b288e511ea2e2c4744e418d721d2a71fcbf115dd38f642980a30f22226471e822b0ef138f644c80a310a61e4457787790faa0c5414181e69c771dc447e4ca9995214da40bc8170a6d38e62e6855a9c6f170c3a54e358b9a2baa719c1630b6538c618888ec84832f0c1204e2f8b6e15726bdc3151af538b61f986fd0ec538ae1b98049024938a62d78c669c4f16b46334e2581f615b2711c63f0e820cd23e9c08d0fa608e25d2c0b1015e2e92710c3db1445387e1e6839e9c3b1a743414e1b92e6267c59889969c33) (q (ReplayFast.packedGroup 6 0x18b612488f50eca244431688f1166630aa316c3850e3a247417982491666035c48280910126242438c86b7121a2e2c31646b78dea1894595875f16122cdc6ee85fd045e398a179c0930122023c5998d5b06de092447a806f11f2035c48288990146214c33389111212247438c8c2b0dea23c435b8919078e1c6c7328c850eb223f4486869b167e18945958b090e462c6c34182f30bfa2e9417a8c3a974b024c048808f1666356c44c80a310a6038c2e78b5919ee10a464946b7947a1adc34d890d0e362e943ae4b59812602440478b331ab6226405188530abe15843a185cb0b9e32cc19a4b3396662d6264ec31906b12cce06b890500de23e4333866b11ca2424488891d0dea2ccc59b88ec966724445998909123a1bd4312875d121a2e2c7484b5991ea035c48280b301621c6c73288fd193a10f4476891d1212389c6d188e504622c244868b590e7a1d9437589190cbe173439f855a96b31c6c5ac89109c4f024404780931d062e2c488890d17061bd45958bc10be6389a64ec06f11f202cc0568c9c9ccb1c6c03788f901ae2a944824e5387da31126d3c0d106853276259857709592d667488e52967f1a6c5c58b3f0e4901be03788f496a703442b04821903a285a40dc3a91b111ade34f8a3c80df247464e891d0d6e24443b2891d103602440478093123201bc4868b830e3620846d3875c91d331cc63848218dfe2422037c91d0d6e244474a88e50e361adc484882111d201bc5a9875d0dd62d62725c74f0c2a0acc714c8831c052d665ac88ec96a7209c51e84e10cee035c44c80a30122023c04985f30bfa17dc3058c670e9e16b41598e7b0d7a1a4c41788ed0dd62fe43c6406f904223a440d843d091202bc0568091011e024c0378493199e11e44708377160a319c71485f30b5a10dc5a9846a9c532264051875d0c321dfc385888316e52c162fb85bd0c251ade41088e90a6a1c6c5828919147a1a7c35a86b71d022432582c0d7120a0f5c6428e64904320845828911123a38a437a89089c53247464e8919123a1c6c3ac83c711e2287c4764c9d8d363a0c5c58911193a24325b2c0d30669208651e88990146214c48e8bf11042244429a86b50d6e37747258aef0bfa1e347068e689043245448e83231d2a00144788e970646245448e800511e223941b78a3d0d361d1c40d80b30162024c037873d12121c6c74c86ff121a1a4c3488a1516ca0a5426788211c5216bc3b0857f11da033c1888ba91d12034474dc74906653a6651e869b0122023c049875d178217cc63385ad170639ec3494e97947a1a6c40d80d7120a024404780930dd61cbc3af875d17821c6c1f385f318ce16b45c18e7b073e0ea432681f11b1223b274ac91d147a1a6c40d80d7120a02cc0588091011e024c334873d0dd61d745e0871b0be6319c2d685af086e1934106882111da058c50f88f09d272e0c2d64e918122024c48e8719174b1a4c73d86909037206c06b89050c961a6c7418b8b174a2442747c6ed0e45369e2f985f71c4d350e456839e974b243464e891c9717035c482869b0d9a369a40dc0d7120a2e2c4888669122a239440d836911d9206e5c589111d06035c48289090cd2239438d881b11d2194c0f88e8f11da08c412b891d1a861d041aa83e707da23d447883771749350e584890d01ae24143298213012201b432f86610dd6123c3498691052e39ec3098d4312320f346424e8f81ae2414741865303e223840248257046223b240dcb8b103623b2746c01b01fd206e06b890512223a0c38d83111d1a23f4329881b0ae13a3606b89051222242433488e504620c441ac8355034e23d43b289190b9a3a2648c8a3d11ea0f9c1918899015e028c429891d07e62fc43a783a9056631b46ac811707013a0e06b89050d361b5c6d3ca3d12312e2e47a8da70d362e2c48c869f121a1adc35a85351716246448e8e818e3a1c6c048808f0126392c2f985f718ce16b473d87190d25392e6ee88990146214c3bf86190eba28d44418e4a97171c7438d80910126399438c8b8a9ccb1c6c48e8091011e01ac049806f121a2cac2fb85f318ce16bc2d6875909a20f1c71dc01d02c9369e29a871b147a1c8c48c86eb11ea2e2c48686ef12392e2e06b8905012201b43668693190a194c0f583c7052d2d0e2c484b2947b28f471d4af781c20d8c1994a3d922a28f448480930122023c57b8d5b11c224743a683b516862bce2fd8abc947b399451e80d7120a39946d3820d171607c40498091011e2bdc6ad88ed15e623d26d3c0930122023c57b8d5b1212399406b8905113202c405680a31d02034451e827304d219a43358227122223e4476853506220d94391833306b20d541d78da69d03399451e80af015a161c0a34af781ae241473282190e9a0ea457b83409c53024404780930be617dc38d8e289cff0864736c3750681399647280a310a6245448488ed04620da473686610cc61d343a587411c7a17442e9835906aa28d40d38e65123939b64768369046222640518853123a1d2c5d4874d0ba2174c71e8a351cca1d743af83f31b15399644c80a30e161c2450b4e3d855e0aac12a4e31855630ca06bc0d71239384630e8ae69bab07ac10f4d99879a1d62535ca6b09552ece5d984229ad311340f8856101a20d226a1c5b70b9a23f407d857097ab0a543494afb8036040a57ac01f08e1) (ReplayFast.packedGroup 6 0xd7c1b2834310893bbe0ad85af0be6181c2bf85751c0200546a58ef71dde0e8277bc015007e0ea41f1818d031e356c2b6813f0622229447c8df89deb1ae41598a369de70a34367807b02b62a4c14985b50b6617cc30382b71ddf2c9c76246cf851a0a4c14a8077098a3bbc77686910d9e13ec51185b302c2058c76280190146247465dccbb10613bbe262828d0c0a3bbc7568ef189f61a42777c4c5051a0a5454986050a46058c756809909ee10ea776c07b1dd713146134ee98d261b243fd8c9387c6324a773c2e9080d3b961f483eb142d3b8e10c8ee186ea0d220d4c1c70c2a06a40934edf845e1c0c32f4edd8456351a762c0171d8928ae5318cf70ac228ac2ad4edb83a62e0c2d94ed988ae12b4274843a9daf01ec7598eb69dab13dc7594ed38b0e3892768c21506913b3e3c3804a9d9b03ec7344ecb97e2217c66f4ec9875e2f9a763c30104d13b1600a801910ad3b0e21e8b029d831f2c3c84ebf899a37d275ec3730092095a75dc21306890b0610d82c10ca53ae6241858280671c1c0194eb781ee0d0a2d0c5c30b413ad639d873305853ace1ea83d300f53ac62a28c7e9d5f08c44be4ead8b5e16b40ad8eab898a01ea3ccc3cf0f313aa64938ea786d625d2752c20d0ca13a8e10583409abb1bec6ae42918522005a750c3a5036e059a74fc3c5078601ea74ec7591d330f4474bc3cf00f52d2e1a08b4b068d2b863af8a9f15c13a560b3807b036e0f3c748c289073d38863888713002901ae0358e20856f01ac15b42c180d60b0270bc06b1c2d384e0358e129b5f01ac6d74a6780d6299a368c06b0da136760358d9c952b01ac54a4c2f80d630ba614c06b185130fe0358c3e984f01ac613401780d6005a00ac06b002900660358018973301ac5cc4ab980d62ae251cc06b14711fee03587fa8dbb01ac36e4a8780d62a1a51dc06b1475297e0358a5e949b01ac5264a5980d62962029c06b00a50156035805480f701ac03d4a2380d6288a744c2b31bd13a0e2a3854914393a061008a6105660cc273dc6c70d2939ae03585df0bb601ea734c5870add391630f8e449c2b0af41114d4b80d600646a54da380d608646d1865109f20b026d8c74106b10f8e0358e14801f01ac6d88345001e0af40c983e29ccb03dc731c377068539760358a230d25353603580191a99389e0648114971b06fc5c64c9197ea324430c452b88f214ac24b4e1d8c3a381e0ff863e9bfb176c2d94df58d2e1a4417382969bbf01ac00b8015003220aa6e6c1910685367e03584671a6e192c32888c909f60afc03d4d8d8a3610e42674d8b803e132414c4d7182aa16ba627cbc10b72151437a8c4e964306d45904d0f837e325a66cc17d146932ce30f8b170d4a2d54383863d160e06041578a350bfa285a653c3e714f9325e0db85ae9927056c1d24c3b87fe1daa612c6ff12d124463368910981b0dac4ac4873846208d410141a58b42166c0d2887297c3089c73b4113822602525e2c1bb019d14fe289853e86bb0fb418c835c974b364c4b54b8b857a0e7a5bbcaef0faa09fa5b9c7610eba166c16c850b15c12d664ad831912b12cfe4c981ff12812cce03a85f0964303340b24b0f889a2dda576c06b002a35c2571c96b1bea259a556c10f0206051a515c54703f228aa528ca3d0b6a16b40c484f30be128f628984e9061d289e56f85b50b5a062427b85f0923b01ac00b8019002a224a48cc4af096213c4238491580a209ca488c05104e12436175808f80d6023a484cbe50e9524163578b4691fb0c8c47648f986e22b8a002c323000923d633b8c0c8e2f1aa4590471580d6061403d45ed8e2a027c38b45e98bd201dc2f648f18e8237f2476c249185523960148dcc91c300a45134899805232ca445c03b1925214e0538b728e37220464b46b78c3e387232ac525184918b63128b0e8b03187c70345158156329a179c03d1b1507962148d9e826b0a9c0f240d785c6343a059c51b1cd502c60f58dde815f03346c640ad895e145425940a380d6005c00a80191079024e0358017002a0064450409180d62ab2047c01719b101be10e865280d724540358e6511f901ae0498091011e2ccc6ad8aed11ea035c482806f11f201ac472866b05e624643b280930122023c5998d5b016202b40518853016616dc2dc85cb0b9e319c05781f104e61934328837b171610f45c188e1157e0abc3ca87ed0b5a24741de85f3183102be0498091011e2ccc6ad88ed0622035c482806f11f21d944888551015e0cd41988b3b01a20ea44708c8506f639744868bc5123a1bbc09a875e816723b406b890500de23e433580930122023c5998d5b016202b405981f104e619441bd843d17122382059c0930122023c5998d5b062201bc47c80b1015e02cc19a833111c203441d4837b178a294421142f381ae241403788f90cd6024c048808f1666356c05880af015a28f42e6869b05e623b4188858111c20dec139827103e2089c19a80d117c22f122c0c0930122023c5998d5b01ae24140708b3b0ac207c421e865485e7024c048808f16662bb46ad406b85e618b403589188167024c048808f1666356c036c88b167501ae51e869b0d6e23f40498091011e2ccc6ad836f049201bc47c80d7120a02cc05780ad00da01ac326864b043a10f400d810316b2038447085890962160409f46b780de23e406b8aa71209))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca7ddc2ed142a025a7dcc0151f2d3ede7ac84089f6b01042c14c0398060052792cfa51e4a11aa7d9cfaf1a1e10227d8c5ad0b5e0d4c7b78f409f5f3d642064fa9933e25c41898332918b2b7c4624f2580f237d271ac2ed0d2110362068e350eb20e6476d4e358a363c9420683e71c6a118476d8e9302c63e5e53e88569f1f22744258021105a3cec41e4e358a363c94323840d1f2e3e3c1f38fa91d2617cc7a98f771f5e117c2d9839d0732056c03d82c3061638d27d7c76110ad3ea67c784069f2f027c17282e1170638cc2d980970732056c22f8f969ea7005428e8e329dfb2a0c0104e9394863ddc2d6440d88023bf47928fa908d211842008f8f0c8e146c1f38e930812025c7d6840d0be63e6a764c99b13fa28245018ec912d91036792864708023ea4234851b08c23e3c2048097013e2e0c17082e50b620564206807a9d273c947d4846908c210047c786470a360f9c3348409012e3a4c2f98f531f5b3acc5a64e939f1e3a4c204440d881a0b0a7d5c9ff130e27dc59889549f533e3c204809f17061004792864707ce16b42d985f31ede102c7d44f9b8ec2267c7cd8a0c9f533ea471ac7611c6a28327d4c5f30cd23d4e7a98c2b1722256a71aca0113aa38d45034e1b932a386c4a04fa78a82149a7d2c4eb086e11aa7d1ca0d13ee3e865418a049f3f265437a89989f3b1d7c4cf8f9b9402281c76489709f333acc1a34f97858601ea7cacf7d13653e4e02f88589f23280434f8a069f1f02745c18f4c9f1b30ac4cf4f7d935631344d44f258a360f9c7928edb02c60e643ac8f771ef93e2e2f986050ec23b127bbcb83086e0262792cf771e493e2659f895a984b30944b34f5d93120d944b84f259e4a0f9c21e8f651eb93e1e4d586ff13513cb64d88f2d134d3a4e04f8e929e171a947854f8593fe3e0e37f89f69ef30de41a14f5d9db606dc7b785ad09d610dc7a0846c9e4b3de456f8f5d1e493e0611082c29eff00540104a11942226ba7b8c7651ee13df621e8f650b5923162d98019002a23142384f7b9856263a7bccf251eef3bf420042c7858e1d627bac18716413dce0f882689ee30f9c3b08f629edf032c7a54f2595be3c942d64f6d87ce10f47734f6b819a02bc7a581469ed323443a64f5b9856262a790c49f09e211ca466c1f11e41146e28d8d0f002e3d644664f55841e0b0a78bc5f31e2d2336466851b1a1e005c5c18f5b0b59233628d8d0f002e23343238f54919b3d644664f6393de28045818a06919b026c466801b1ec612842b68f4b1db53d8e04d801f003611b403b81651db53d864688f6313d9233628d801f119a3d843238f69002e05840df85b11706131414a846b0d26199c38c4f6985d23d9e14781ee9ec3233428d8adf1ec216b27b2c5f31dcd3d8e4ff869d14093d860df80171eb70ff47ad4f5f971e18fc78f87629ebb1d641cc85b29eb717cc1f38f169eaf27bc7808a00919b146c46686471eae2e0c7ac8017037e3d6464b80169eb30bb417286929eaf16b40df8f55802e024417281ee9ea71d84340c957141625c41b7868112ad233600f847115be01dc4664f51971e3c8631f8f209e9f3cac5054f219e4227ba466c8cd1e9b06fc0db85b0919b006c4664f4b830a05927a4c09f08113d1e615899c9e8b30ac4cd4f43841607ba7a0c4a10ad92b161898ac49e7f189432f4f3d939a18944e54f3b8dda3ce63128b368a37146c79bc09f013a102279aca870eb13cce4d4865f0c4a26aa798c5cd13913bf620687589dcf1d84793451b813e3b9c0e9839d0a36191c3348efc9e5f2e3c31f88f512d207fc4a7451b83a60e643ac851b0a3a3864792c43d1e13329c793451b9dce3c240e98399073a007c2d684bd0a36132c23684a10cda1d6421e8f249e5b23d44d54f2b93fa3ca662689f49e4f303c5064f25971e027c04e801b07ce160c2b68115048a03ec0f78f1303e23c82791cf1f0ebd3c865c7875f0c7e3c7a6a2cd4513f93c7e4f386ff13c93c263028f089e2f1d844d94f099e122b7c78b4f1d87821daa78dc9fd1e332c244fa4e079c0e25c2789cf1314193c5e30285ac9e2b18fc4f74e0792ae381c4f74f1392ae27bc60d8dc112e13c464f689f712aa38744b74f0f940e27cc58489fa960328144ff8b0113d92e3e5c789e70c4a279277ec24503dd3b9e04e8efd0c8e3c3c0e9846708d20e741cc815b03de01ec77382c3060e19d2787c6051dfa3c26323809f003e16b42d784bd073a11ac0f7866b04893bf60e9839d07323bf425e815b1e1201ea786c9fb12a227a44b58f0b8c3e3702784c09f013a19c420382091e0f0c1c1614efd83a60e643ac843d1c3216b477f85f307ce3bf2782c759078e1db2781c341068e0de40804f018c3e18fa77fca0513fe2c0c4f64efd8ec2303a77dcd0d128d3be64bb898313022e5c4bf4ef7862228fa6c8c96b12d22c0c4b24cc387a201ea3f3cd910e8a0fcc66144438322064c2db8015003238042218ef710560c645b388a1108a0d0c1ba882d0fce0fb476247e7802a006451f883c88873b1403a819303120e9414c8077056e0f9c2db80190e961d7c3b0869b0dd617cc34884cf1c0201d40b680770032005401a881f0fee0e140ad85af0b6e28ec2ef82b70322064c48e88a507ce1d842fd85fd1dee1d7c3b8874f056620f43858a170fce28d41dc8443062233dc50e83549def) (q (ReplayFast.packedGroup 6 0x1d9461089b29f0723d47c1875c801f003c7e2c5f3087a1952773c369129d19567938ee70caa3f0e4ce83ed130d19567e183ed1f89003e7d1866d1f4610f451386551e4e3d3c21e8f270ad2118c24d84a10b0604147e4835f186e003c6244fc99c363eac63e8fc29f8f1bfc50f4fc59f8a264a7e1cfc312f93f1647a89969f87260461a8c0a9f8316b432a8ade9f470d4c23684f70b593d3e4cd898507da3d3a7cfc1ff12dd3e2e2ee85429edb00540b246558b5a3ec404e8b828a37216c4e6440d934e2d544d54405880a1bd437789f0880b27cc37f89fa827f04fc20685b707ce101421b86550c8e116c7c58a3b079e146c3b6841105860e747cf451b880a04fc7b6851b0caa191c2068f8b14760f3c1708765080d3e2e202865508c2116c09f8437081a13dc7c58fa285c30b9417082c29f4716dc1f385f102b63e7e2da85f31f453e2e32a840d09ee04fc202843708c219a432383e70be2056c0c885b51f5e17cc3b08680919b16d40c485f08cab04fc2028f6d081a16dc21e8655119a17745804f6d886e1a5c7ac8a15073a16d40df8f6c919b3c8432a8405086a10dc09f851b0bda1db41fe80190c0a149a32ac405086e04fc20686551cd63d44202865508b210347358437027e10f428d867306123e7c73583c307fa0f9c5c78f8b0b6a0e7446682c29f7f25f41b289649f3f10347cf86549e5718fc4d34655880a10dc09f840d0caa28ec7958f51851a1a5a795c655027e103451d843d0a361d941e7840707ce0b9417082c303e23d4232ac655144d3c2629380188cab101421e81bf1e123d6450a87110031101620684f7080a177432a8767180f19a4336846c8cab19542028c0708ce19d228dc1bf0a35301e3388655881a10142ee8e6b053e15a409f84f70b6e0f9c60386471f5e19541e1830b05860a343408f2b1f7731247d5875f0ec22a7c3a5874f184a0edc77b85fd1f753bde4f8894f1dee26027ddcc4d0d56343e383871a8d0326244b883110d01301e20684050bba39ac2b48401027e13dc1f3843d1a2e19541fe83ff07860c2c6878c069e5f18fc4184c079e223cbc1468c071f013cbe5c78f131e5e3c8a687ce6b07863ebc74382b5074a169c52ec0af0b0519562068f9f080b1034200813f0a862b6c32384a3093619ac333840488173d6414686930d2e132c38c4405887a102c32a8f59080a29742658697073a16d252ecf590b0606ec57646558b6e0f9c3b6841307fa0ffc2078655020a05142c18f710be618142b08615023237e232ac48718923dc42ad87430d020d5c3af89810dfe25fa243c9fd12a627d45018f3b1309102e27b8e17081e1db209fc40d090e3d6409f801f1a1e19540df8018827f121c7ac813f037e1022202c5a50d22149438c44018ac6297209fc487080a3d64323840d07ce3eec23385690ac617742008409037606c4205813f0cd21d9a09fc057185604fc4b9899b1282256c61b8311147e26527ddcadb14ba126c20481bb0b053ee64cd8b6712d93e6e1b48a3e9a1f00742668d0e9dfb26d459a89ce890f101477e8487037e1034323860500320b941708f9b14761d5c1614fa38ec2271459a8a069f37121c20285f307ce3e6c20684051dfa118427b85f1032606443238349081e1daa7cdcfa30cd23e6a77ec40d1dfa17742b4840508ce121c2f9864709ee0f9c7dc867508023e747cd4fb987ce19a43b5840b1f453bf624381bf081a101432384f715b6199c77e8a3b08021024543841105ca0b0a77ec5f307ce3e6c7a485f0890f103477e84869ee327347b889d49f6725646128a1e9ee331344e54f498322064c1a34487880a10347b885630bbe119c79b84871e913e8e6158997132a31344cf4f9f8bba1daa64bcc97068d3e767598ee29ee31014323840d15b6297424d86671ee2178c7a44f7189ee3dc40c885f09f2307bc04b4f718ed216dc1f3840b1f463e74571874b16ce3e7c7c84f6d8a4a0062603c28b180e005a58fc017163d3d964188b5d00413d7e1d7895c963f247400a80a300422c7c4184f53933a261c4fb862f12a91016202840d1ea606fc2d28e3508113d4e202840d09ee345c7a984a10b0606ec7db4f5389ee11cc1a985df0ac63d32202cf530be6103420285dd1ed93d5e75983429ea7103420284f71a2e177c2b18f499e9a160c5c181bb1e913d362c18b210b693bf600e84371a1d325e1d4874f1361146e04e81b7170616d2202c40d09ee10f456f8543003a146c64b85b5037e17cc77e8f7108093bf651d85f305c20b941f38401150e0b0c0f88f5f1ead325e1f3843d1eca3bf2580cb8f192e2c0277ec40d15be150c00e8d0f8a3616d264bcf610e95146e0c481b702c910361f3851b081a3ecc7a686471eb2325c2308d0f1dfa3d4c04c8fb89dfb3d645218ead0b5e026414683990d260b0c3988718872f32141e783d1072e01ec2758696992f10347a68f591f66146c1f38c97037e3d4c77e845b1f2d3bf664b81bf1f6610347ac851b07ce3e947de852500323ee264bc40d1e9a3d647d9851b07ce393452185ad192e026442b8fa50cce3bf40514faf87c60d1a7a6cf4d1a1e3ecc7dd8faf1ea6103428d83e71f7e11647cb4fbf86a616cc1ce86969f773ecc206851b1c9a290c756828d0d26215c1f38b789e9b3ecc206851b07ce2b7c7a68e330b5a3eec7de852500323e5a7dec695073a) (ReplayFast.packedGroup 6 0x1dc7958e511b321daa7fdc8a5105a20f404b8831006a207c4498099012a18742e68ffb0c7e151c2a488e50ac205f43a7476f9f1e11c403b800f1b3204fc7bb8e33087a19c458f820b1c6639443b74b1f812e026404a8b1e9e572e3c0f8821f03d60e7c1e08f2aa06b212c47a8892a0672dec51b4f679ece005a7c7c647001e04fc7bb8e331b323e3c333846b00ee1dac728c3c11b1e39427c7c00f1b3204fc7bb8e331f1e19d40de8768a063386404c902f8d220b9c38c4f8f8c8e19ac23283e31f5e0e7c1d08715051a0a247c74f7789d62b7c1f18647073e0e847d781630e2a0a341448f769f9b3f442b64f2392fa0fb47914f5f8dea198a77cc93d166e25626accfd11db62e0c64bc09d1edd2d46173888716a1297e1f68ef8911f03244e542918b9a2812064c5cd13ed003e00786470522100444785dd15b6126c3358667019119fe50f8984819317742db843d01923e3480c8f7b185625044ca86f50ab61cfc33f40c98bc628ec2ee84f70b6e10f41ee876d1f320d040688377020203242c186050c0e169400a82e71ebe386a447c29109ee003c323843d0ece199c3348adb0ad2223c4cd8c2b1f3226ba447c5b71cd60a7c2a8858f14be0c2c7cc8c2b1f1a21a445788ef131a25044ce899512b60dbc3a7874b17e233b41d482c316b2389c4b9828b175228fc41583f3016a223c6ac4a5f8b6e297c2db8c9694bf297c7a34f5f8ac227544e589cf196a25e252fcf5f0e9d19fe59b897285230a44007867f0eb2297c7e6902f08d22a1c4d7502f941627f47d28d6d140616b480fc5f316553f36148800f0cfe1d647e684691b5e2a1c3b6901d8cd2389a7e6ca5f1f4a11ac03b8fcd0cd21d944d985ad0be640ba7e6c76d07ae105420d8fcd080a4036566875c9f9b0ea44cf89d512e20c4c47c85b31fa216b449d8b210aea0502687cb9b13150a46007867f0eb2297c6878669052211a47fb4d0f8eb2297c33a876511b213ac7e64a5f8cd611946d78a871eb519fe0078647087a19fc80687670cce19a480e901f205210f480f8e271da6297c61b899513ee27c44bf89bb129a24c41f6831918e635946678a1f16da2a7c2978d0e9c4f30ac70d4a5f887a407c81686ff08d23b4c3ae85f31c3618b45cd8a5f1f3211d47138582a03f246c44a88db133e282c50689f912ae27144c48c2b1da60da41188319127628fc0248ebd07d60fa429582590932285c63982a90a5e28d280ec00f0ece19a4333867f0c8e4074814901d205e17cc80f502f9fd62f1c816c997129e40ae7928980a03b10f480e8f8ca05327f44a989f5204f2cc44c2501d941a27542e68561203a1d3a28dc51b0dfe27dc42d89ca8a37146c4ff50258d3e1c92811ceb31cd940862f98f6d98323db44cb501f9f4a16b280ec3a901a20d1a80dca07140227e44ab8f3b131140664cc800512d540564cb800512d103360668040a02726742e6898ea01b19fc8064fed9fda1d72806c09d170604327b6cb2b133119fe00786470ece19a48068469110e404c80a86931fb63db42d78887202a1a4c2ba867e911f223c3f390178f2e1e7280ac7131c42380400b80a31bbe3b146a68f251135404e007900d08d21d9c3978fd50c0e16ba808c8fd1ab53db614b8c2f050e3db2807c72f1fa9403600787670cce3e9446c500b81f215b2443c4cb110d4026143900785fe0b0a792c31906d23f72673cce713590a467d2846b1e4a1a4434b82e700ee006c148809d0e313dd62d78f750b053e46349890d1f221c62802c38f2007068c0a850018e520ab43914fff87260e4416882809ebf3d7c4c54a7194e221827fec37d02793fee00b891d1c72229214bc07502b2025c14b4fef81c2157a7e0cec104053e2e2af817f0ab522e618c8984801f3f047f78f8b001e19bc45c84631fef3cd43b64fd38192010245ccf8b15be3f4c2d64383870622e27e0cfef1f163f042f9800f087a3fda7fcc5f31fef3d8c7fac4050eb916c61ba83448523059414885250b610b9e34882e70d2d3fce1b2837112453fc64c98a1f12f93fbe00787669fdb3fac37a8983179626627f5c995179625fa65dc015123a028c00b8cbb1d893fa64c1896b1fcf0d941994fd38a8611c456f807700f23f4a7f2c20903dd3f8e4ce8b9b14193f8604d87189fbf0a1c3494fd9842a0d027e7c97d1b26260a7e4c9a9134e26c46c989ac918b0d0c1318346801f2314007866d1f923e8a007c00f0ce623147c587650eb21cbc7ec84631f9b36bc7ad48c5887a1dac46284f7180e3f3c007872f09ee150c73585690d260ad47cc48c58ed6003c21e88c5021a131456f8353180e12847e687310d1e3f3c2b680fd01ea3acc03d8f5501293f3600788c5021a0d4c25084c5180e2b7c21e856d1f9e03f407a8fcc9f9f30ac7e748c5801e2314603866d00ee01e42758fa31fa716cc608801b1be93ec61d78392918b003c7e986eb0e261c4476288c517723ec27e9c00f0ce612847ec84630d2619fe2b68fd109963f6c7e98287002a3b140518ddf105a226c6158e25113a30dc33f4fdd87da28fa7edc2910d253f6656f86909faf0a2c34b4fd582aa057c7e6cfcd00f53f4e03d829701e6025a7e8c5ad037216ca7e7c9931f1229dc4ca4fcd99ba02525accb9116b13f2e1f689789f0f3e1c52341b983723dba7c3c5f30eba1d947c3400f801e3e2c7e08fc98be6))) (q (ReplayFast.packedGroup 6 0x103474f839f0e721cbc603c2851e1104be14d810d0ac613dc7b485dd1cd604fc21e800f025e301c15b81630b523ddc7a88289073e0ea474f8dfc9ed304342ee8e6b0ac60a6c27b813f0c8e11840078f690b6a058c7bb82891e361daa7bbc0451f693da62d482b69ecf39ac1468f6684433a7c1468bbf04423c6a7b3ce6b0d2e3cce2d48da89e370c2c74f82c29e3325444f9898304623c3a608ce9f07450a6e78d810d18220a6c2f985b7087a3fe422d8f189e3b2cd44c64f198caa3fd459a89c48cab3fd4503429b9e363e1c3b3810d09ee3c6c2d3813f087a0a6c15b865485373c6c6088887021a13dc78e85f1032601d400f85a70be604fc1d0829b1e313cb60ce8e029e3b3c7408685dd1822118478d8fc4881b10344d84f1d821a169c27b813f056d3c6e608810d0b4a0b9c4434c11821a169c27b813f056e003a443c6050c0e006228dc5cd12f106ce74f888700f504360d98437021a16b2163c9bd129e3af4499410d836610dc00e851b182216cc08682c6982310f409f81b30a3610dc2518c110cab17cc32a4c1198221d9a12fc3010846097c1774c11803e007421b85b3182201d414d810d0be6181400c8f1987ca19a4182872f1e23090c1774eef92c207fc4a34e978eb2117474b451b836610dc28d84a31dde0f1c2f983e49ddf1d6428d4c2d8eca26aa28dc51b0ecd24361e18887850a401a28dc1b3086e128c08685b302b6221c4868f1d087a3c9c3b58e9f08ae117428d8672921b117c74f876a910f04fc21e890d110e3c9c1cf890d087a30b422b845d0ce61dac2f981af0f46070c71f8f8313fe173430a4c2d985a01ea443c90d0e761cbc09f843d110e181400c825d00f61174793851b8a361daa71fcf1f0eb9146e2f981af1c7e146a749c3650656298c4bb4e3f971e1d7478f8c250c7e18ec1978f851c3b1d242b0425d850a09741614887921a007c339822108ae221a616c2850c0a0062486c64708be221e302807b00320a1475a44a3821a221c173801886fb2f1c4a741b3894606cc007813f177e0df245ac78d1c7d1da67768b451d890df61be81b3001e04fc2f988b50b560e82251c37d0366003c09f84a309d616ac20084a30b56221c1d3828d05263bbc03d44a38b660e6c34b437d8366003c09f85ad0b5e3ab427584cb051a0df4603839f051a058452182bd1f210df61be812f0366003c756828d0b5e05842d684cb027e10f41cf8a43057a128c61f8c2d002d128e4228831107a3874416437d801e06cc756828d027e0e7c0d9800f0b5a132c2d781611d5a0a34349890d0c8e290c1e18ce1114106ce1be8f110be606cc3b283e59a9226ca112c94d0dfe253a0d9c00f1e2233140868e93027e1da41be81b3180e01e4097800f1e2233142d9815b021a3a4c09f839b07ca0c343028017047e1cbc17741b3836604bc0078f11198a0434749813f0ce6128c112839f178622b47bb4225887a3cb466285b307360ea45c78f1302b60f0c112807b08c607bc1138f9f1e323a42788c00f1d2606cc09f843d1e5e0a241cf83cf07863cb26fec9a71e2223d4748437d801e04fc0d98e9306fa33140868f05087a3bfc7b483a90ed30e7c1478605002d0df66fe8f2e8367003c097843d0c8e3a4c00d87690cd2199c02b8f330eca1d641d483cf07a230bc79781b31f4a040c2d9839b03de089c1be8f2b028e3d9c78d89a9161225a44e68abf12653d9e7c78a0a9e67191c74987690cd2199c007812f027e3ccc66285b3021a3d9c144839f1ff70f0c3b54f6782b6331461786051ece089c5e18ffb13fa3c645054ffb82b6015c1f28f9f875217cc795857f083610540a28f8f0a37146c3ae4f8f92e226244ea893b062223e2799c5ad1e5e2e0c670809f04891da60078e93027e3c143238769094e3cbc662810d1e663dde3028f669e6708fc302808e9e5f16b42d784eb02b601ea253c28919c20e7c11383c3094e101479944a793f228042538f3e8ed319d423287690be633142d9815b00f60a241cf83c31fea26ca3b4c5af02b601ec1448769073d3a4e0078e930be63314719883d10962f1c42b48b59c6622d43484e9193fa279c4b4894f130207fc6c44dfd85120e7c1e7876987861da2670c28903dd2e5e686893e84bb097417745b19f3e2552253cce113650a4614889ce88030a541d3412f801e04fc097840109ee15a4735846f87c6129c7d74401801e3664097843d080212842b3846f06a611b47d18dfd1c6616c258fc3c11d0d16c62f98673163e2e3c2d881f104163cba2d8c6730b621daa58fce19106220f430e863f03e20d1c1cd8695116b1bac3ae88568a87269c35289aa88df191c2348fae8803003c097843d027e3664712856d01fa03d4068846f0a8613ac6fe8bb508c619cc2008f1d0f461daa2a1c3e300f60e7c144828d206a20c2237c4010c8e119c2348669185e385c1f1829f06be0e7c144828d1136211c01a87f7103e224c7498843107a20b442585f30c4a01247158c530a563b7c45a8128880310f4200866f08c62c7c1f18e9100f51006233846907c601ec1cf828d0512211c449883d00422e5c425412f801e04fc23784f70802150c56d83e30c8e126c1d0834706823d240b185a7020204bc2c14f2b8aea16b209dc34702760d023b7c5cd139911be7c7800f08de04fc7bb876f0cda366421e8e3308e213547fd8e1900f2) (q (ReplayFast.packedGroup 6 0x1c7400c80151c02110c40f803519da2ea42f88eed09aa1bac35e875f105e0fcc3c6448b8cd2003c519833d0ca622b434986eb0e262e04456882102c2122a519c669001e194c19e88ad0d261a5c3758713098a1d7c1f3848b02c216bc1d18c111811122e45680171716087219ec4cb0e221a42163c48b0cce27143348a01058e003c54e855113f2189450689571416225448d85f30e3a163c30286071d8a0b143bf8c8913120da41188b151e7e143c23b833d1d9a24ec0248ebd1466096256cc5b71cd61d3c30a829f1e592a764fc89570c4a275476f8a0d11b6225448d85f3070a1dfc64485cd0e9e1d2c30a86ad1c06067474483230d01126e1da8a9c89170b1c2f986670cd2003c30286070936122c8148ecd0aa217cc318875d0ec231a416c8ad90e0a1bfc463888113ee25344dd89310efe32241b980491432354464885710e36034435681290c221d2a56cc5f318d2232c44289ff137a28642ba856a8917003c3348667058e17cc302860709360c8c1c2875d18d2122c37f888113ee26ec4e5877f01921dc46558a499d121d3a24dd0290936292448388c7110227dc4a689bb13e2259c05182c50eba1e3c3b08a19034e15ac2b8858701a238ac4984a49893618c42a8875d0ec22af463482d9184a1bfc465888513fe26f44a7877f191228642b585710b0e03444998e2b00922b640d38c91142e184451a8a27876a1d3a50cc7610eba0b642db8e6b0e9e185414f8e28893f27d45e389fc89371d743b08c6905b2309424586ff118e22044fb89cb0f1e0324694448b8ec21d7416c8c69119622144ff89bd139a17347258770858f199c334800f09160b1c4fc8957140218945058edf138a15442c7898904622c5423c8477067a3b3424f893a867b27e44ab89890462282c1b488db123625c434083110ffe31ec0d380c3202d0bf6385878c858f122c00782c705fa286451385af0b5a15c419e849a85fb006c0b18a4301ea0bf42ed821b1f5d289e50c85af0b5a15c4329821b04261c54260883c943339ac323c21b0ca50cf6333848b001e0b1c7668669067a26f44a78981126608c424fca491d790cf61638c4d07ce122c0078ecd0ca6086c73585af0ae22ed43b5833d067e31b2163c6692052199c24586690e3a003c16386470b5e286424f464792fe2ea47d5896717e227c42db8e6b0e9633b414f86ab0c8e3eea24fc00f093d0b1e51382c6980f36a473542c79892253c4c089691dee08c45d483f31432253c4de88cb121624cc163804903f614ac12c8b338f1a1f7417c4a27989a0f9c32988ad1042127c50cc587144e15aa410c5af07460af4735449f85a6289c2b8449b8ca6086c10987150982226a245c76b0cce19a438e8385001e126c191849f1312246c44a89f913aa28044ab89c5141a08c42e686250e9e1d2c33086ab1d1205f40bc85610916186a24fd02906460e147d5849f120e231c440894d137627c44e5897f01921dc41b48ba90e9e33b43558e8902fa05e42ae85610c36151c2a48491025224c46c781f104ae08a450c449f893e290c2d685af02b6394410d821300f6130444e882d1662212a24fcfab0c6216dc3a7874b19da0acc24f83e70ebe3dc43b08c4d0e1617f448588cb137a253c4c08a1706d208c41aa881d0e86397c35e449f919a0f043188a21073e058c0ad85a91ca217c410984d505320b1404b843b08ea18b448588cb13021af45d48820893719a41c2849b123622544fc89d51402255c50689710c4a17345f8874f0e963b7c15986ab146a1fc424f4b1983ea223e18a822b03cd127e505897112ae0dbc4fc868113120fe41888231034e0d6224dc669205219a40078fab093e223c24d876e898f131c00c4a278b6e127a466c0791665191e1f9871a893f194c4568fab0e9e1d2c1d482b3073e0f9c7dd449b961217342b142fd8b6a13b41f1829d87420e94172829885370f9c7be425d857a0e8a09fceb3058504ee00c81610b6904be50f8978821b27146698a06801f04bc0078adf021a13dc14d813b0bc611cc2508d171e9a04bc0078adf021a13dc238829b027616d451d8f211a2e04fc1e78f5102c20a7433885ed0a4e006417e825c853b04bc0078adf021a13dc238829b027616d40b08a3b079e3c8468b813f0e5e126a120cfc9136504ee097800f0536289a007c10d09ee191c120800f003e10dc22d849f147600742f1829b0b6a059404e809b053a06b45908435025e3d342c6813b0206233214ec765150e19d481783070539233646686690ed92c0660f89b2919b015c7fe413b9b5e04ea24fc241001e10dc097829b021a13dc466449b980e0e7a120cb010c8e04bc14d810d09ee04fc6fe8a3b0bc60f3c3b681b31e66126c24f840d0bda3c2458c866b08b612843238f7704823382799cfa508d615047a884350bda16d42938161003137f608684f7027e37f403d815b056d3c2679985269bfb04bc08684f716652c06323812f0536043427b86671f4a11ac21a85b50312058403d8b01079e1ce43978c071d692c06097810d09ee199c7d2829b1199158e4a3823112f1129e3128660825f04342ee85b7027e10f409784a70cde11640078f671601129e097810d1cd6158c14d813f0c8e1184007840d094e36a40b18f76881b3ccc7a8412f821a177473585df0ac60a6c27b85b7027e3da468b812f086e16d47a68f5102c2) (ReplayFast.packedGroup 6 0x17cc4bf89810c4a3b5c2d64d0f880a343a714c4051c521d641eb8d0e9c53191c51d41838732101460f847f1ca238a43358f090d36299c37086e30bc6343c54384051a1e10147b68a7d0be60f9c79681830ae206142064183880a16bc2d6818301661c94178842306f6163452e4f2d9332287c4c14f0988fe0e6460f8e29080a394478487591a1e106c1ed841520421d642d78e5116423cb42b585710b0e0b4a796c66b1ca22f342d680b31eea163409e82650ca53c2651d82170ca538a62028e291a113b5e25a8682983f11fc14d8a670bc6056c1cc86cd183d389e4a78981166e27c260fc40515e32bc43ae439988fe394436b829b0732307c329821b042628ec6fa8c85098a36ba60fcc1f1ada11fa60fc47f0dae0a6c3b28669131626a460f8c4d20590e6623f86d7053619a47288e270dae0e643294e4b8bae17545774a138b16284a6cec2191b3a194a684c9951282265c79c897291831c542b8447f88fe1d9a40dc95f06ca25da317c96106ca25e223fc81b1ca219a423f86c50c5e267c4ab88c10ca6086c1098df5098a133403d885702b203c40678105141627e44c4831916c708c41b48358918328343348a0b0d8a39444ab8971133e0ebc189865306de07c4198462f88fe1b14334881b1ca22304329821b042637d426284cd00f618bc4a9899b1136056407880cf020a27d44c283190462043c49b836706b118be72888c108fe1b14329821b1036084c333866903e237d426684c500f6392c317893f105a0c641f6815901e2033c082810f186e0d5a317cdf5098a18bc1af8c3706d23b5c4ba462f9bea131403d84cd03e2392c317897f107a31f40ac80f116c518be6fa84c500f613340f88e4b1e1234243178976992303f46484d099bea131403d84cd03e23d4c3af8761153e3424375870b0be61a4c0588297012e10342d780f10b6e033c3a78105021e0ec463e89231f2622ac4bc8ebd162608ac68d4f0980f63f0c60f83ed07de0fc475988ab10ca23ac4bb889d02b203c41a180cf06ee15e42bf8923119216bc4bc85b71d7a1d3c11583b119da346a725c98d132a250441589730cf205640788231019e043c12b80491249230640d866911823d1244bc275112d230640d847f0d8a19a472888c09bfb0ebc189838e8dbf08bc36f48c1918237f44ca48c1918238a650f893f11fa25626fecb59189229c445788ef1282256c4b98231147e0d641f98dfd11831bac4604dfd8eba197c360866305e6189c3ba80b708a911fe40d86670cd21c7423f899f13f2280431289c512ae282c46d88951236262418c8369046228fc1f583e918f63cfc58a83590e0211dc0618ee5011a1e743ba87e30f6209f40f381f302160be466a447f8cd23eac6fe881b0cce19a4728847e870f0ec41d9838709b631c223fc47f205119e64a0836912e511fe70d8e4b1e1227c44bf831907da11fc33c874c88ff27c44bf8a1f118e241c18c8e4b06d22db401983ed1aca22041d98e2915de174423f4f09a05a2cc43168b09189a2194475897708f211dc1f8888b064231ec2a480bd0186158c7158ecd12453946321800e9c9725344a78fc7127d38a648388c7110227c44bf86ab06322db450f803315dd37f640d901c9ba325344b388fd132936a674f8d518b661a341d24a7d880a1d7a15cc3c305720e7a40dc7670e660a6a23fc74b1f55103673585ae8817270c163c5cd13690a6e00782c70536194c6a583991a52102c51d8c8507a201ec2628e332061102e15e840b081a32121ccc6690e5e22b4349429b8732282c163800f0ca607c46a589710536085c51d87591036262214dc3990536406a1ccc2c7001e194c14d8399042e11fa1ccc2c7001e194c14d86750732084423fca3b1e090e663298d4b115a101410e82bd1c8e1db41cc884b107a20b43128b3711390e66456821d057a391c23f8d4307fe0ff400c429b8536291c163429b8cd2003c16386531a9622b414d821103d228ec3ac87390e5e1cec1e8807b09fa12f46a883e7073229f42d74d51874e0bbc0b0801685370b1c00786530536352e6cc821b14750a6e00782c70ca61d94334829b1a87087415e8d429a53133468bc43b0d22148c8174c919cd615c2636c481087530ee2f98ff4953b16bc2d6815b098201ea45ec3c3135d0b1e16387668ed316dc67b46818b6e12d42d6419382c6290c6d483a10b6a39ac0c984ed0be111fe23f80988917003c32943cb87862f0c67042c7801e19a4163833d14660f2c7628607067a28cc76281610916194c10d82130b5e16d426284cd00f60adc54e885689170cf45198ec502c21a04200848a8d030f9c340448b8ca60976456825d04390f2e24582c70cd2003c45e86530436084c30385f314660cf400c80151f2e0f9c3b4815b07960e825c5c3771dad22f645e86930dd62ee2245c2c714660cf4334800f091620840b08b8b0ca6086c10985af0b6a39ac26284cd056e17c444d8a9d83762a725c5c33d146620843298161115a1a5c5c584c51d5a22b45c5807b1813064c1d24b8b857a0e92410c0151a95122e16386670cd2003c245865303e2086c1098a33067a3ab441089f712aa270c48e898702c208c42da8ebd098a133449c807b012a044454ec191019d122e24582c694671c4c6e848219d5a16dc19e86310e961d3c15983a91c1e20840b08c3b0741208673585b70cee)))) (q (q (ReplayFast.packedGroup 6 0x4343398489018235dc30e8a811f3a1d7438587090ec20f9c19086770e3a355c7dd896f1e8e16c45a38a770d36139422382211ea63ab40ce87e09f770f9c3068fc29aaf18747ce8a811aad3dc66388c5d8bae31726bbc61d15023e743ae87091362355e3198f7114911836759860d144133661f18c1f874218361cf815b1f3d0306086867319b2307c43d8d7701820da43b28974818334d4060876511e50306117861d1f3a2a042448fbb00c6019c45481fd055a29dc12d84470bf617f4514878d0a921e1402680d50aba18343a280c10245307e66c810d0ce6122438e8c1f120e231c440894d139627dc06487710bf617f43a786b90d76355c6e28d0506d225fa682cd050ebe0b2c16a82549b8b07dc31c85610ab605f45884d57918e241c3c68fc50e35307e66c810d0ce6122438e8c1f10ba228c471894712aa17ec2fe85cd0c661dc45bd86bb142e1e347e38a35102a371260fccd9021a19cc38e8c1f06d20dcc4bc8987045e35846ab86330c3a3e7454084891f8f17ec2fe85cd0f1a34443a78fc5902a05e46b5c5370c35307e244871d1ad6245c4e98c1f115207f415682550462261a6b5cd6b1ac218cc117861d1f3a2a0424485fb0bfa285c3c68a35102a174c29b874f02f2186a7ddc489183f08bc30e8f9d150217ec2fe8f83183e1e72117c22f0e1639da7dac4e70c753e7e146807a8c671ae43198e849f3b00f401d86609ee3187477b8d61150207fc730863f146a2bbc3c88447100a3dc4656887f0ef13326473836f1991336608683210ce627944a58eaf19b1339e51d8eac99b327b44e488c3120621f4673873f1a3a3cc42fd85fd0ee21d3c2ad855d142e0acc2728cd89a3b1c2c3af83f312f9339e4e488c3120621f433b84890e3a3cc42fd85fd0ee21d3c1598ce70e1602343ce8a17106a201c35e8f7109ca34727cbc4c509f939861db8e60983f201c7b84321821a19cc38e832113ce253c60f8c2d13fe27c43ae870b157a2214465890b091235843bf8f8f1c8317447204f8f80d228d440c8a170a6e220c30c4dd5887a2d040074d47856a3752524c7710b9a1dfc6af8a48983f0c844f8810d13ce2e3c3398c2d13fe253c60f8d470be6253c7c7894f0b0a26047c8c2310cc20d6c23a81050b053e3e3ad8b371301307e60f8d4786d2260260fc9cd16f6358444288cb12161c7460f8a9f0bfa3e0c04681f704561f8c6a34f838bfa036260fcd61183d3dc6005822b08f6198277bc44f0d7218ea60fc9cd110a232c485875b1ded0c8660f810d064225344f28f711f06220446389070646391447a8b55162e07f427181811f0f1e043f5875d0ec21c1463883b89ee327942c78f711f0721ec4fb4f719102231c4838e4511ea2d5458b82af09c606040348aef10263a4452a85fd00653a462848dec8643043433986ff1d220c843ae8d7711c621744aa8f699c8a23d45aa8b170c5a2dec62682af09c606046ca4321971e1224626862d15021bfc73b82310eba23ac0d5850d046208bc01d808d0f3a1fd440383f71ece0c843a24f678a1a10c423d432186420e34445842f149d3abe3b289a69d2304344a58eaf1611307e7488c1f18593d4e1b7878d105e1afc0318e81062e28a260fce9110f63a443b28c1e9e9b18b42868b090e2e2c2c62681ab05aa36540468a1719b6038c3fa8dbd07ee344c79cc3110e89307e0868b09189a1bfc3ae862d18962e3c2c789a712ba250c38b82d50a1a332447e8dc103fe307a799cda50d153a460868e9111ae245c4fb89ed13fe25547c2896f0eba39dc11782311e7218b2748c10d1e663a425eecbcf08a10c961928bdc9e73313428681ab11fa2b22447cdcf088e17345f88cf70f2a1e443ed87790506223a77bc75d0cba1b043af850d03560362748c94f12d20dbc4f38b8f1b821aec4f888851196242c74889811dee0edc59b83f519471c246514f339e6625344b38f0b13c93cce5c786ff0eba17cc23f8f099296339e59b897c983f0bcc31f86a70fae20342138da50972293a23fcb550d022952160c48100890a6e03c82c08307265437f8996821b060c23f8e51183e0434366829b0ca60e647c68217041a28ec6fa814b898a3cd2086c47f183e04341eb8e7f030611fc60f8765203504360c1847f183e1d9450389f914021bb446d8895123625c4673899f1f1a0c4c124866b138a14d43d6810d20022d3c518847905920bdc3ee87df0f1a28d41d6814b038a0e440d5861899cf060c23f8c1f0eca281c4fc8a010dda0a6c34d901b0cd61c8c29a89c4983f060c4d94af181ea15c21cccf091e71060e23f8e51183e060c366865307322bc410682171bea28ec2628f35135d2bc64cd89af1e9a30aa1ccce5108fe060c36686530732307c799820d042e37d451d84c5190a3cd403d818719ce2bc2799ce5108fe060c3668653073234a460f876d1e663d361eb8f39843628ec6424f3383e21b344568c4916b21a4c34b86eb098a132c79a87190b6e28ec2ee82c5053e084480c8f7b012e30ac05a8869115e23bc4ca897312b625045d68d89066a08c451f817d06b2069c6ee87769e130af436682131b5e13146fa4e29843628ec3ac4d0f93f6320c39141838732307c23f8e51030638a47848a670dc2178c6878f9d030a40842d74f098432194a714c1830732307c23f8e511c521a6c53385e3080a34242028f6d143e) (q (ReplayFast.packedGroup 6 0x185c4508a6d99ba3f943758be0903328cc00b46179d3e15640d7460d8096138424c45598586391c0f8820914c6211a24fc3c906120a3410a82c281831ccc060432187c63542060c0c10eca29b2060c0c10642127c08689eb141217cc4fa89fd0dfe11fa190c0c10ab23d14536810d0ce603042ac860d1f8a3eec00785f31856266c19089af1d3e16c45df88188c1b03042ac896d141204344f589f50c3a254c48988d3111a19cc244871d13a218342e68ef71ac2185a40ccda911360e9e0b1819315260e9c30382930029185e5f88abd0eba01a451a870b1032285c29b88830c2d29b606089ae8c1b003c2f98c2b133636a419089af0b62064c44d8e19177e131474f45598182043400786730c1a15644cd8a6d188d2c8e0348a351032285c29b8b2294db17cc2c28da9049a15bc73580f51eee0a2c1078cdd03de1c4c12245599f760f8c66c89af0b62132c38885591f7918360608a09021a003c4f589f512a619cc4e889af0c1a266c5368abd1ac2187477b891311a62234474876094db03044fa810d13d6254c50489d10ce618744d78d61001e18344cd8ef71226234c44685fb0bfa29b25ffc4c511b129b611788a9942e31cc51a460d878218345938cd914420e7c26282d702c20a4c19e80188c1b17cc6d483210b62336451084c505ad16c61fe83ff10410c86388853b09062ffa16bce1902c6226a110ccd91702244c469888d0dd61c2c50b8a3502da01ec2f88cdd1486226a060c10d0ce60c840608fbb05ae088434d86c70d961fec4f68e6b0c1a25946ed89a714da264a110c2d7021a19cc19080c11f7608842ee8d771ea622a2110c10d05ae03041908673199230ac4c982211f8a269a110c10d05ae332419080c11856264c00786731f7617cc3b585b10dd61d7c1f382211eb739ac7564cc985ae043419080c1001e19cc7dd8cc91eb61d841f38cd91f8f264c5e5897c9eb73eec75985f30b0a09342b78e6b01ea0c2c6d48f771e830a2c7aa4da9899a31b2664c10d134e0b5e0868673064203047dd82d70bba1d94363800f0eb235dc2b8818f00f60f3c7ad42d78e660b5a536c15b1b5118367358c9101fa3d0216bc2d7021a19cc19080c11f7618345368c2b132a3f143b54a6d8ec20f9c66c8fea8c1b043438e8673064203047dd82d7001e29b43068955199230ac4a08fc58ec20f9c7e24cc991c6228c42e84890efe18cc5bd8abd1f1e0a7c651cc9100f51836086871d0ce60c840608fbb05ae183438e8fbb14da1224664876107ce3f147a3822f0c3a3e745408ca29f8b3eec7a5ce9f183d183653684890c3a2a047ce822f0ec20f9c3068fc318d2328e6b08633157a1dfc7c74a6d928618742448ca30eba1c243858a8119923e744ae89b117e229b46cd8f8e994718745408f9d157a1d841f389b119b218cc6b088f311d2262a509c5b71cd61d3c14683a9073d0b5e0868673064203047dd85f30b0a0b5c3658e6b081a1c542b642d7821a19cc19080c11f76328c4a685850bfa17ec4fb8881118e241c007876b1e9626546158c73142623242b5893100f616dc1b9829f0e961ae438d8c710ebe0b5c622897e9e97003c7a58fbb8d92131429e84630bb613f2651c733001e043433983210182328c4aa89430b0a17f42fd88e3114621743198b7b142e02343ce87f5100e3eec4a08c73146a232414f807a9f77187424483850b621bac73b875f0cba0fdc7c8cf671f030d343a24f4b8e5e16c2651c00f0c3a0434339832101821c745408f9d045e1dac7a58ca30eb6197459b89871ac218cc475850d035602343fa88e907ed328e30e8f9d15021d7c7c08c2b1e8e33244ad8d6117e217f46514f818ebe1bac117861d1f3a2a042f98c4b0b6e39ac14f8f9119f63e027c8ca130be624e42c283731f22261a7c0ca9f091218cc3a785fd142e1e347e28a349e973a7c2d886eb0ebe0f9c60f45b19d3e17cc2d88f4b1d5a0c2c1468cdd1f013d2e74f8558989716bc7268af10ae23f547a545b187c609342acce6b051a312c34a40c1821a19cc060855913ca21ec4fb89cb1102231c48384890e3a03243bf87710eba1d8467686b90d760b647c745598182043419086730b6215647574f539d321b1c3ac48a99856264a2acc6c7001e22a4244871d0ab23d4c4a34d4d802a35327a9c8e31146217430e875d157a1c2c77585b70b96173c6bb8f8f18560a7c4a0807b07a21d622acc6c7001e1562281c5030cb915662ac8d34989716a41d2455991521224634861d0eba1c2c7ce855891531b1c262853d0bc213f22accabd15021874363871d1dd616dc2e585cf1aee3e3c45481fd056629dc2ac876518960ce44ae4eeb8c2a184c441878d102a14dc22784e10c75330e60f8799198535de6d787588b630304086867309121c742d8887d1206230c4e489ed1e621dfc3b8874f0eba2af430982b30e1613847c745b18182043433984890e3a16c442e88a311c6251c4aa877f0c661dc45bd8abd0d763e3a2d8c0c118d20304086867309121c742d888bb13a621d4319877f1ac208bc55e8f8e9aaf2af4638876097af205429b47e18c6629222d8c61d01820434190867309121c743ae87090e1637547ce8d770b621f8426a86c9098a14f427e85b70c2a184c4418a248fc31d841f384891aae1814303891d1f763d1c74f8bd68b6303043ae86eb064216c403b8eea8b63) (ReplayFast.packedGroup 6 0x3cca06cc10d00862e3c060866d02be036444888d7122e27dc4ff89c313a626740c98b090c5a3134531844d16161aa413140d9971e230406c8b8f11823bdc19188af0bf617f463987730ee20d3c48588cb13e21aec819415f808604345c780c10cda057c44888d7122e27dc4ff89c313a6064c584862d189a298c2268b0b0d520cf20afc8c102be03662e680d882bf230477b838506461dcc2e68771069e242c4de874f089a057c70e426385aa07642868d9504c6358a460c9cb139a23ec43a8f68867b0b540ec8d9505e6098e6898f8a81b32d543a789bd139a25a4531844d065e1582021c73301b217cc0868043178a0cf41318e6b11821032131c0d9021a0cf44c989ed04c62d864b28f3116cd098e19e80d900862f142f9810d04c616bc460c5ad098a01ec0aa8159027e20c2131c0c1021a27b479889a706ea1d3c1d48263178a20c4105834903222d8219ec043001e036433b85f3018219b4124871d10660cf444888d713ee270c4e9899d0c3a298c0c982b111820c8c5a6c31303f218343a28cad09ce20bc35f48c193a6270c4fb861d14c6064c158844d133a245c46b88910cee1c742c785fb0bfa230462c8f8b193d23063a185491b7607640ed8e770eb61c2c1ca838f0f2605cc69748339cd610342d684c511810cf606c8043178a17cc19e88330b6e404c5a68443027e065c2fd8c730b9a17444e588bb11f621d44b08b7b0f1a23166cd8aee90671d3c3a582b310650cf602180d90be60304462833d169b16bc2d681591d550cf63368323115e2f142f985fb0bfa0cf42e68443027e16bc2d689a3036e06b42628eb30f450cf65e28c730e9e1d2c15986b9169a2d846b8813f867a04fc00b4b799f161e52457c98d131e404c4ca8e11115e1d3a462c0c101b2010c5e285f30b6e2de43a783a904c72314262807b0322098c7a448c58b6a032c462426384c60d0a5e2c01f1d7d2de606c85b70e9e0304336832300861d2c45783b30d720acc1d485fb0bfa2d341058b6103220d241ba876a96c32ffc03d4b4d907a00d440f87f7206522be35c898d131e21a4477844d0ac2057e0be8e88827f1c4c7ed4043801e036433b85f3021a0304336871d053e0c24021887d120627b44c985fb18e604fc0af896516ce376c2e88dfa82bf264c461890310fa01e414f8ecd00aa057c2db85d1189623a45bc415f842a2d844d3820920120dd4733413f821a264c4f68f31027e2d9c4b2404380ea0a7c00780d9018219b40af804313ee270c30e85fb0bfa2cb4457896f169a224c05a899d0626245c46b8891130e3f0c50f836506aa31843858af90cb6287450b84411a7228d25a6ccdd0dd63f0c3af48af80f2085445788931f5a26c2596c4cd08762cb461348af842a01e466e90230dd63f8a021c5f301b2057c007804302cb16bc0b280cb0ae105962d78e4d00ea01e48078164808703640af829f018216dc02188338e9e1d2c35c85fb0bfa099c5b383b312ce239c43088a72065099e434895b115e23bc1338994808716dc10a8b61169a16dc1848bc50085057e03a829f01b217cc060866d049223340af889111ae245c4fb89c313a6267430e8a630bf617f42d785ad02922c8405985830b1a261c7e181170632287c4378b9d072a31843a281db1d2636ea0afc0c1119a393403a8c93106616bc0af8e211fbe300a649c30919ba082437583a90e9e404c50f851a827f233472680c1061201e410a8c930b5e057c6018287027e1daa649c0432026110c66e82090dd60f4c5cd4043842a2d841048097008520ce04a8d748413082414582c28c1b224446b89f71386274c4b7861d089a298c2ad81f90a92151c3bc8cad17d620cc3c285610d7e03843064c09899a22c25e2c4cd11b1010e04a8099007e010c13488a186ea024a06cc73301b1206634d874b0b6e3ab20c9c9f7138638444e940d98be60434060813b01b227b40c98f5b114216dc52185af0b5a20644184193821a03644f680c10be604ec798874f075222847568bc5052a0a4c418819302c617c426285b4978b302472385f1106229b62628e18914301e4146874f134e0ea478d8e47041220c206cc5f30276030406c8f5b051a22844fb8a6d0b6e290c2d785ad107a20660b084cb103129b603c874f13520ea478d8e47041220f2450c5f31eb60a3453685f31eb6127c146829f027622847fd8e469143211401a87f7103e224c30bc5fb0bfa18cc133cbf120650366060866d01b226ec4e589f7019211343a7855b0ac20ea4068855703e20cbc1a3896681b3030433685f30c2e099c06c8eac8887173445240d98c3a3e7454085f30276228414a8293032617c426285b502c621144528847103e224c2fd85fd14c62dec6cd81f901b1064e0c8815b0b6a132c0c98893012a110a0c9c193178a0052450cc09114217c2604c15b1811099e060866d0be6185c09d82671d59228626286968277133419e8a330275099e060866d0be6185c6498261061a099c4508cc9098a0d041cd85b4999301ec1f181910691324e30e80c10cda17cc30b876b06ea06bc1e08c93052a33242628ac1108e00fc0218f7314c533261e08dcd00f5324e5f0839f098a0f9c5bc8694914317cc5f084c51c3216d40b188a097c3324c03d4617919a0c2424f8e4d1486185c4dd89cb13ee03244b3844d0ab61d3c2b0832f0aad185e14680790c3a))) (q (q (ReplayFast.packedGroup 6 0x39e40fc84990242039219ec78310123d9a133c63f09ca1afa064c71d1acd010e363813b19ce0f3c184828d0412156472388a4806300c4021810d1c7e010c01880c9021a030433680430062099c5c7833d120e231c44089bb13e226543528b0703262c5c6ed83b31f0d0cf608680430062099c5c78abd0c662a047ce875d0ec21bfc0c1890b070d099e0188043018219b40868e3f021a03241c28b8f0b1e099c48388c7110226ec4f886a50c7a1dfc58388f503262c5c3ae8f870882314c383870503f21f54405827f09721a22133c10d01922e3c3ae8761157a1bfc385890b119622144de819318a61e341fa898083271aec31e80d9855e1d32064cf850eb900c6021810d01b23f1c08680d913da010c060866d137203243b083e70eba1bac461890310fa286461f83a7006220c206cc1930086036406480c1067a3fac610876107ce1d74375861d1baa0e747e18abd0c3a3e745408c690ec218cc1c3895b1b36099c1fa8972873b3b4c2b880fd1fa21fec2628c4b1d6630c43d1433d98d21d743b082d9067a231c4408ad913ed0cf63ae876105b218745408f9d1f8631a456c41938192010c0c989f70c3a3754190875d0ec21bac1f38c3f074e224a190c4cd165a056c2ef85b283270cf406c80c900860434060866d0ec20f9c50981930eba1bac3b083e7142630fc1d38321107a00c62668e4d0062221a190c76107ce0e9c3ae86eb142631a461f82d90c3a2a047ce8abd0642366c1ce8f4b0d920c0e2628302873b314c3c683f512e90c867ce8c69108a2b642668dad1659064e00783531b5a1fea06cc043018219b44e180d90cda26344dd88f7116e21c419d8abd0ec231cc47485d11abd0366060866d138626ec06480430e3a03644af86331b362fc443888f7116e2af43ae870b1f1d036616b8e6b01b21b24262800f1e5615aa06cce6b19b22f8403d839d19220c8400740c98cee010c08680c10cda092438e80c90c1a03640c989ed16c2264a0c9c6770c1a187425e889111ae270c4e98193133a25bc53182b1169912f633b8617157a12f445d88fb10ea263c4b08313075e18cc5b3833b0ec2358c63887d702fe05d419b81f91ffd12f630e8abd089a298c014863315ce227c7ce87610d7612f47b8895a8c2f21c445b88f7131a26d44af8633067639846ab460d920e22044dd89e5139627dc4b38d9b1cc21d743b082d90c1a2bbc41c870d0a1e141c5af460d960e1cfc72f40d981b227b43ae87610dd60f9c61f83a71062133445886910d320a4c443881881b319dc33682490e3a187406c889111ae245c4e189d3032625bc2268a63040207e430684e70d7e20bc41a8cad16f1036630e866d0e3a2a045bd8f9d157a31a406c82a30c6618742268a6315ce0ac425e8a4881b303644da44bd9cc207e45778cad0e8a102e194855e819319dc021810d018219b438e833d0192235c48b89f713da270c4e98193133a187455e8a6305621d846b1881d19561afa064c33d00860434060866d097a102c48388c7110226ec4e5899506761d743b082d907e20324701874e897b0c8c336887d1206230c4dc89c919562922205c33d0646010c30e8abd0c662a047ce876118d21f844c78387867623a219ec0c105ae010c3ae87610dd60f9c66c80771dd90a8e0d789a281b3102c7754043821a0304336804313d6282406c838713f903660218a090be6030406c84bd12da0cf44cd82a31cd6103472685ad098a01ec0aa8159113604fc34d8dda854727d414f899b1226234c4468fb90ba20a8a19ec5f31eb61b2c184813b067912f606c85f3018219b408684bd1cd639342d68fa3098a328a25ec043018217cc06c84bd1336282408689eb13ea0a7c720891311a6223415144bd85ae3d6a06cc0430182043444688d3122627d44f5866d138228244e880d91336187477b8e110d760a8a06cc04313a22824060866d138204344f589f51226234c44680d912da187477b85cd0c3a366c24fc44d14550cf645e822085fb15842ad80e31621036639980c10cda010c4e0810d13d6274450489f50c3a3bdc70886bb01b10b5e365849e854717ec2fe8c7311d22bbc17e875e84430a347238209113503662f9813b0bf617f411084c505ae16d2021c10d018219b4124858f00862e3c06c89031186279478f89b913ce27b4584862d189a0b5428682f308ee06ac3ce87d7101a29d457e81e104720fb46d286ad054a1d3206cc043021a2e3c060866d0492163c06c88d7122e27dc4ff89c31f0a057e584862d189a0b5428682f308ee06ac3ce87d7101a29d457e81e104720fb46d286a9054618f206cc0d9008604340af80c084c70f247ec415f971e1ccc6ea866d02be19b41c389970676098a181c73909f9098e48588cb110a27c44cb863316f617ec2fe88a882bf17cc1c3890b119622144f8863316f6057c735840d148616b454e815b02c2212c03d84bd002e0c0c11f833d12d2366c131433d841615c407d805504d20dd44d5415f870e0c240af833c870f17cc352847f1bfe1bfc3828907118e32cc4dd433d853e242c465888513e2185c4b442638bf617f445a415f80f217cc1e482150586408c13a89ab0d4a2d54340868881b3010c0868b8f018219b42c780d910fa240c46189e51e3e26e44f389ed13922c243168c4d05aa143423b82f30fae20342e687710e9e1ab435583870972) (ReplayFast.packedGroup 6 0x162c2b547e18dea1c8c29487d38c3a1bd46ea8a6a8f37288c3ac477b8c1a043401886710d1e0f5c1ba879b171e1dea3e8c3d706ea1dee3bd87590fa20d023cdc60d0d1e043401886710ef60dd455b820b0f362b523e8c69b1d151e6e1eb87590da6288c36a879b01e23f4426682a08f37056c3cd8be08ef70dd41eb8fd914751a3e018876c8c2f085403d4325864a1d32306c0310ecd156676688031daa3a1a1d3c23f1d8d0e2e3af874505aa078c3e94321909e09a2172c3650fa1063614a81ee82cb062c0c683428277273c6c989d2806300c43b2868e806304ec2f9810d006227bc4fc861d1416225448d8a0d02ca19b44e28dd50ed618344ea82e5133e1dfc1908971075e0c4c6cd8b170e8a314c3da87d512e2163c30286071d8a0b147ae8313075e299419981f91a6202f47ff90031bf90c8618689ef0c3a0dd440c8ecd0ae21814303805501fa30c41908c1b0c7a1d340f883a904d202443d143218ae203f43fd838a85cb27bc4fc861d141a271430689d505ca25c41c289c513de283430e8b070be6225448d858f0c0a181c76282c507fa0c8460d8a011e4e366c31e844118a607e43ea880b0ab10c861908713074e30fc42b42e58c3a0dd440c811f1cea2bc461c820b05ca2802306c5cd089a298c3a7856103e20ea4068832f1dc225c223fc0bd01cd0e2e2b88af10c0e03f41c542e5965a215a0b2c031141a04344f789f90c3a19cc0b2899f0d1e0b943bd849e85cb267c4ea85cd08fe1d3a0b2c10d0ce600c44ab8a0d027627bc4fc861d0d1e059430689711e2637047dd869b1d3e003c19086050c0e0b92306c9ef13f218741e087e1093f37541264165870a04ec086803113de27e430e8a0b13aa17346ea8b55140205944b8836f093d05961e08b8d02ca056c0b187fb07172cb409f885682cb0f045c683a107fa1814762413b8d1e1d94086803113de27e430e8a0d0276267c30b8dd5071625c46ed8b670d36306c2db816510650e2e086803113de27e430e838b1baa185c09d8a0d0d1e0dd440c857101fa39d4500860d07a620ca40cc3751cd60f4c7ec438b8062185c2a8813b133e2834347810d13de27e430e867312ae30ac244877b1baa35842b880fd07163eec759860c8717283463988951236306c5008f270e9a1d2c2e887910ffa0794228868908560e2c3a2460d8ff61832401c58b1c491dee0868031185619cc50689ef13f218742db85df1cd60c2c1e98dd516aa1d2c500869b165a1dec7a088568ef703d439cc5850add185e018813b133e2834347810d13de27e430e89d50b9a2d9c3a78971075211fc33683750e7111fe4ea8c7313de27e430e8ef7112a246c1d88aef10061d2c46d867312ae12246e28f15088e11fc25ec22b0d822ac4287847a88ff32b43bd8a2e827700c4347810d13de27e430e861712e204ec25e8f130cda16b425a847e8d030dc449d447f938a27bc5068a010e2e306c1c2861d112a246c793844b0c7a07e423f8bf10d121c0c5bb44bd948612f47268e9f10ae0e763648a6c827700c4506868f021a16dc40c89d51cd60e741e186cb051a04ec34048198b6e00c430b8385141a04344fc8a0b1eba127e4f78b550c3a3bdc4b888db112a246c6cd849f138a19b44ab8e0703fe223a30bc38500622834347810d13de27e430e889512360c8c1e086170fc212f460d8a010e9a18f41578f2716aa138c2e98de88fc327e430e85b70bbe39ac6ea8b5514020c843fd828d0d031a041d246178d1e0f0419183850062283408689ef13f2187444a891b13aa185c25e8c1b14023bdc31e8b55162e0abc2eb8de88c2f00c44ea8a0d119a185a39cc9c51ad2298a30bc0310b6e04344f78b55140227e430e8ef706461ce433689c51c221aec30b885a8e73043401889f913de255c6b085b716aa280430e8ef706461d3c30bc385112a246c6f4816d0ff604ec0b6807b09da29b430b47318512083c75a468f806226ca340c5a902c63f5c42b46179582215a306c5ad098a16bc726800f18961cc4347857115e21c547aa88568ab309fc34286890e0212e225eca431c9a215c14a8bbf074a06dc0ad87fb027d0e7660d874a85cb04fc76288570526391a0afc2e50741032665c87448183006c080404386ea0854134403180620434757803110f6010c08680c100622e3c124858f01920e7437f87651f3a2f1c479815e873b010c61680308193030433680c900610c0e3eb880d0107369457e4043873a00c4060810d00863abc43d85590d8e003c18187590ae21ce4397818f1f2e020c03d43038cda12f42ac86c7001e1d841f383031985156651d85a50eba1bac4584043873a00c4060810d1d5e21ec3368559008612f633b8d350ec22af4634861d1f3a1d1c38e860d1ac61e9c40e84bd019118363b2898a80871874021439d821a00c4060839d1d5d1566363800f0bba16bc2d687591c9a15c4262872f0e2a3f541e78f6e873b19b4363800f0be61b1c1ce85dd0b5e16b42b58571098a161c6bb82d2873b21ec30e8f9d150203241ce875f0cba39dc0d582d51a6a14342268a6315ce227c0ec82b1142e344c65e855a873b032430e8f9d150219dc3a3871d0a221c2c2fe8d35089a298c573889f05621e4c3c18a17197a1eac41b839c897b2a0430e8a6315ce0ac465e839d8c3a3e74540844d14c62b9c2ad85610d7e152468980650a5e)) (q (ReplayFast.packedGroup 6 0x1dec2ec812f059e1a6c124858f09fa101419e84a100461544447887100ca24cc7428ab506e2072406e842702521144027878b1001008e202861d111e018c39180230b9e182c5e389cc8943101419e861d106620d476d84a110870b4c2b644fd821a00c4338866f091218343bd812f0d360924511816d09fa210c447c6f5150229847428cf50e46180c55a82010a5a01a4213880908f5210e018810d0cde19c4124860d0ef61764097869b144605b427e861d09120b3c6ea8e85049a1a6c49a863d04020dc44678889121e288c0b68747139e210c22788e1070a1e546c287ed077913f630e896b1a3e239c430863d0e4a333455782a902663f02167c69b0492163c2db85dd14760a7c36a8b8f0046223c4b34023880a0b3c41988a9004624ac45d88fb10ea27340d78371131e2c0c58d8a831ac6180c57c8a34859f10144b588e712d225845f58b0b0d6e1c9455a8ff5189a37746f68e0d101a0bca097c5d90ef6183408680310cde003c0978b8f080a0b3c27e89f310e227c227ec40509120cf441a84fd0ae20b4c2d7883d8be6342a27ec76d080a20f434e86b70e4612d429484fd1e6920f65578f9d080a2a0449989cd06e2008c0708dbd080a33d46858a7d1bba182c2fe82d52002346a41ac24d1067101445789ce867b25ac4388968859f00c40978405021a2e3c2ec877b0c1a19bc24486710b6e17742f08a3b059e27cc4f8883d13510b3e2028249059e210c19e8023117623ec4e6898f0d3a0c4c5818c7b15061c8c58d842b1ac613745ee433d91ce229c55a833d155d0b3e2028e99106622a40d788af00472a0467a8f9d156a2abc41a89330d3a2c0c52b8bc7189a33dc0998447059e008a457c90f1112233c49a89fb06e23d343ae48a9935a2a047ce8ab5124e268c41ac37101c22ba46de8d131a1620147b3483392d625a45ba81f10eda0c1c41a412f801e17643bd860d021a00c433784890ce209240978967111e20cc7fb489b86e20c4c5898cf115f2377447c8b3b055e33e2447c93106e2220446389070b6e177451d89cb053e03845748dbd0ac2344c656844f0f0e2bbc02781c9025120ce26288331f2d0cf619e875c825f04bc43dc60d00621a3c79a8845898a2d42421c90f1112233c4b58935139e26641b880e106261d1406483330a8e15240fc8201075a1de447087910b961582036c28d145a01b23e9ca3d061e1464348412f8c1a28ec14f85e10bba16dc30e800f0bb21dec08680310cde19c46d4868f150e0c1c3e986f500da1d7455786f519ea2ad430e8f9d15021224124850d067a210c0fc8845025e263a422c84519e23e0a422c973046e3e0a421cab50a1a1bd467a8aaf0c3a3e74540848914c218fc358842708f620144048bcf08a233dc3ba82330ebe06ac3c1433d8a1a256c2fe8cf1143e0cf41c5406d860e082414681af103a0b0c421884503e20dc403647d392d6273c67b87d2903b0a3472347d3921e233c4b58935139e0dc40708ae90e8603242b081f111c20b0c57c828d1331176630680310fa627d450186f50bb227f47fa85f3103a1d4c43d481d903a00c43e98a030bb227f44fa88878dea2f1c2f9887b8b5a12d435b481d80621f4c50185d913fa27d408686710cde1834347837b0bc228ec54383070d3a014453081f1058609a4171c2e303da091a110c3c714760c1c69482208bb3043401886710cde1834347837b00a216242ec810d006219bc2c487d313ea19c4306868f06f60144007881d1b52280c37a85e114762a1c18382210fc319fc4cd47d3821a00c4338866f0c1a1a3c3bd87d312ce1f844f8840513e620f43a98870907b20f4438c6b7165612d4566483d8bc228ec543830716ea20e60f88835858609d452b47e18b120dec02887e10bb31b4c51185e3039e051c0a280f9030a2a4c2ec47e186f601440078da90fc220763ac83c7150e0f6c26285b31fa22c840a147e186f616dc2ee85e11476272c5438307041220f40878143028a034406581cd0aba2a4c39f8743014640240f8897f06ca03223e9c10d006219c4347837b0cde014440e87d30d362ef23e9c7e1103a043401886710cde183434780510b121f4c3ac83c7156a342c23a85f31ee91f4e37a861d049216dc2f08a3b053e33d47ce8aaf0fa614a418787290c2613fc1648bfc8fc30434018866f0b120434018866f0c1a1a3c3f08a8700d61784262800f09fa20ce29c902e8fc3207408680310ce219bc02888330d361f822ecc30f0b6616bc56f85d8906720cc3ac860c9067207408680310ce219bc306868f06f601443bd85e114761b541838aaf0fa6089c51e830f04d214644278694903b0434018866f0b1200c408686710cde18343bd868f103a27ec4b5861d1066273c2ee8dd50ad520ce4678889121e18745e38f4d06ca260a40ec37b103a0f1c543806b0bc2131400784fd094a3f4420d8bf6903b162440e861d06f6014441986d31446073c0a381851baa197423a84ab15260c3a419c00f0eb218742f08a3b060e39dc32e822708ea09a4255884f147a0c3c28c8694903b162438587090dd625ac4678889121e18741bd8051091220743ac869b144605b40e7814701a203e44e7863d040233f474285fd089e3e3a40ec8cf121e12242db85dd1476273c36a8cdd001e20746d4810f004120760a1814501a2070c2b086150c36113c2fe8a249033) (ReplayFast.packedGroup 6 0x1c4400b8161074a0e741f14cdd8e260a4c774413b8276272a66cc6d9174d1b9e03b80750dcd0636109818c999301d410d8a5899870f8c03d815b0539215e719885699773cec48f4cb987c6385c1a1821b01ee01ea659c6cd1a96003e329800f0c99328e2d483a299271e14577804d03f6096a648c5cf18a7072430a4c4b8ec21d741f386eb187d30c64ea8a0d18361dc2616cfcf130d04ee09d89d485bf09cc13782df048d30762f98c1d1365304e4f786cd1401292e3768a4a908f005400c8017108d301e37689cc98071b147ac418b99ee062a5ffc4f5061d2ff6183821712292f86232807a97bb038c2e7855c978b31643c78a35197a2ef6071855c8f1f1acc1008a60864b00a419247078e0e1e3a5cfcc511c150e5e366839682d7006c0b54b8d87aa39922d0c5450b41221e38e888696f331a46af44fd8d6613f2042c51101092c8e6348b2296ef31a47014b6199ea337a5afcdff173d05ae74a816a966702a45994b51836a3daa5a6c019197508ce314823288df01e42374b2d8ad23562592c6251dbd010e1838042963318a458c429782b60a5a58dc3131f612c461b78d7a95e317742b544d789ae3a42572c09f1b152b6626b8dec959b06b47024ac1886e2b9255bca3515de285c1198a2e922b0dec48a4a9d8d9a1932119c6f90466197a54bc703046e3cfa549c0b91ffd2896366864b144a1932536c4ef0dc929ae10d864c94971a7457f4a4994860864139826f0602091a521c2131c2528ae0f88348944b3e940eac2e701621a5a0d8c1950362075209dc13b139104060658185020128664ab8c7d127d284e3a18a4b068523a61ea8dcc9183259434e8968917b00144b348b585d2091a457ca050dea2832454c9e90dea27ba44dc09d1fc1223e7f889ee910f10143768a0090f7005c7bf4871889a27121a8c01506a121ae7e5898e908730944b848399e3e27ba1b0c36112d90e2e071838a906b147c2684833952e1d6240ec6b7134d1f864bc895915d2248a3e8c4e31f691e2e4b2861d12cd1dee11f8f428e6323342d746e9842e334236acd09132a266437689968d1f0dd46ce46818c4a304a306c4cb0dd117660d881bb02890cf619e82f68b630dd47ab45a7898a3bc2252c3070845128e18983888943356c1d78dde893f0f243984351802e0064418425f86220e220e9c5a7180d043633083510e8903fe3b789fe80db13342514031821e0102011c0310046281c08689ef13f2183433882490cde01b4500825f13aa1774250849f08061294581843d0ae20b4c07f81d30b6600746f544a58b1615ac21e8f62893f008c25089710c1a04340188671049227e4036825f13aa1774505866f001e1d64782856b0ae20ea42c580d10d023ea212fca0714021bb44f7869d11b6225448d8b7504423d8c3928a31088e0aa417b81d90fba1f7c51787c9197a33dc101406d804604344f789f90c3a00c446d891b0c1a19bc250897100da1a6c511816d0bc6097c24f89d484bf187412f42218df239dc164872480db1a3c3068031001e088401184a112e21a3c018810d13de282c306867113aa129449d80e106e201b47828b251f5113f635885b115dd01b64b8893b06e227540708dbd11b6225448d85b70bc228ec5748561150e0a7c0368cad089e267c57c8aee894b1284347810d0046282c30680310cde19c427e837b00a2003c79a875900ee3e5c20d84a51cb516c66de8335195a18e42af44fd940e27e42f08a3b150e0a7c183820909fa267c2db8f5d0b6109ee37c871f04f6285a2d8c97113aa33dc4f788db112a246c66d818b0d6216c40fc863905f916c64b8831313aa27bc30e80c889fb0a3440e8a2d10ad12863478023021a27bc4fc861d0c1a00c43e886708717036c470425f83160c5c435412f9fa215c2011c10d006219bc24486710492008c48188c313d2279437a812f171e279c3168a31178e31346ee85fd05aa1e0c4048f670e8a0d341c5414b87560aa45b4412f80460434018860d13ca27a437a812f0daa1d742f98ce71fe104be08680310ce219bc306802313d2279437a876d025e1db44f289e90dea1d742f9814b0b5904be2f08a3b150e1b541838209001e36a4418881d1fe1008e3068031004627d4501812f13fa097c3a98886867b20443f1425f8062008c501812f13fa27d4306810d0ce21a3c44385e114762a1c18389fd0d3a27d430e863d13fa27d437a8838825f008c4fa8031140617643bd896d0c1a0434337812f1446178c3b6806b067a274437a825e867b05b434d861d1226234c19e899b18c615240c5c61d03150cf60ad8a930b6616c46ec42218bba15c47828f35098a3f420c5ca6111c218ea097c87b0046003c4fa803114061bd4306810d0ce21a3c11087e0804700c4086858f025e1a6c01188c713e6062c5c7840513e218ec39187250d6e2cac3af84dd104e38346f682cf901a14520c5c77b0046259c2ec8931006227cc08686710cde1224306812f059e1a6c58d833d1396062c12fc75d0be616bc2c28842831718340118031025e0434338866f09121dec2ec82cf12ce24c44f9869b16360cf44e58a230dd616142b682d3031e062c2d781d30b6617cc303868d0eda1d8405183e704bd0cf636a837113e62204463890701c236f444d89951d5a17cc4bf83111c5a028447c8b3b055e346a011c10d006219c433784890c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ee130804100a20dec0a180fb01a20b0462085210a2e19ac3368023095610f409d855f0a8a278c4f089d913ae364c4ee42c1808230040e6805106f6050c07683a7058201441bd8041180207341d38cdf05be134a1d3c20b074e005a269c26100a20dec020814301da03ec45288930b9a134c335866d1ec9134e524891885bf007c304802305be3b6430b426189a60982568c21505bd134e020805106f6050c07680fb19be2d9424082a084c301441bd8041028603b407d8cdf16ca0a841eb826100f60854781426188ae12bc255866d0a72043e5ff84f30eb101061bd80510b122b4433580230ab2043c66f8cab07ae2d94020848115aa0d04095821504c201ec2118457180a134c2554c058222043c56880230b12337c0b3837b00a2301418082e904d2010c105807b0082115c2618c6c980b2bb4204848307820e94146829500f6010422b8c0499bf0dec07b84e9839e2fda269cf21087613a428984d299572b44336876696cb082c1eb8f0295a304445b2858906f6014407d80f702562b447e98cab090212ba568c01f0416290c568801709062462655cfd308ae3acc03d83070122091c1384091813e026c18082710122108a61dceb31da201ea5b2cb6506f6305e20d834296cb0dec2bcc051027a15e45fb4b4186e20c5c5b246f18a8a278a35bc8e10abd14064b98ddb12b10f2e2ee85f713210b3e1e58a0d140a27fc37789ed1c423d8446b858f0d6e37142808eff0d0a2cac3af8ad905a20b3a1e5c65507961bc240ec12d0b051bc64f489fb140e17742d686f10c3e17742d6881d087a13ac6058a858d363cd240ec5dd0b5a12d4578858703320f5c3ac869b080a1a0a1e5c6550bba16b4378881d0796279c542824d087a13ac5c78b411e692a162ee85ad06a62bc42c3819907ae1d6434d883d880a343a1e5c81d0caa17742d686f10bba16b425a86ef0d6e16bc41e8585049a36042758459165a27940c280cb1e6a01ec7bb8a83057e0f9c1e5483d8dde17742d684b506a62bc42c3819907ae1d6434d8dd4903b17744f78f63087a093450089c50a6a221c6e246f1935a12d44d589b30dde207232ac6f10caa30ec5034655907a19543b685f3150a305c4c44a85987632ac5008887004627e43128b370cbe255c1138a850c0e18141808ec4995730ec2f9889511b6246c50089d51eba25c4188888713f2189432f8bad0cba2a5c65586130c2a14b40cd8cdf1d062ba2655c5cf195631ea66fc3110336214c5d0c0e302f20cca443c88713f1066e0ce819b06ad20f62f9883d141a2cac4ff483d907a19542f989f91402262454b8989140227e43128887166e246c44a8ba1138a16146bf4ba1966a14d466987ad0c3240040bd8be28de327f4505901f140519562f98655141a27fc5958a048cab17cc32a85f30de23bb44f746f18de217cc6858b8f13f226245008cdf13aa221c59b869d091219745ba8dc50a5a08847b18725088e0aa417b8ba108f51bc62f98655187617cc50086f113dd3bb659589e69d5b2b6475646f18c0e181476282c50d3a187c48d88db112a1774581863d087a093457889c50b0e14d4225893b0c32371439581c9038e1bc41548a3690e3275443889ee9d573aac4e8425f8752097a43dc01910f53bae4928af712b53ba635586ad0f21212e00c8015002e212a6f7c6b51bdd1b6e36d873c9dc3203457e4e4b887a1582587cb0f13312e7e6288e4b173d3ad637c8eb49dbf24540f482469db7260c1b2896a9dab05441c94ec7856a0a621bcc21906f20d0275fc15b14cd3ad611b8e769d5f1a8c17a87249d2b3a544cb4ead84fe1a22755c9c1089a27aa752c735027d2c3e4c78993161e263274ac98d0b02264a749ca59042e01ea245c6cd09162a72655c5490a8e32b46898779100a32ac23d852d0c2640042e58790995714d4655900115dd3a464df8ae713d10dfe136826f060e0dfa745c9ed156627da732c66b1d4930367f98c0d1241396e09b84aa9c9b2ed42114e47842e09aa600c37b1801206640c81989c67084c3294a5b838e34ca0f2c1e514b62b62710c9ff0c3e27b270ec4e309ba184a70bc67100a612b2709c6cb1eb5334610d8cd09c1714d48008cd30c3a39dc666865d05922bbc23c878c9c0f1e3464a4e0581fa3e62701d00307252fb61838bec965f14a45974ded842219326f5ca6700f61d6415e864c9bbf03ec1a44dd9861209cc15f873c9bab343c341861f13d2373657f89b89b8b1a743914b85839a2e126ddc9fd13d61a945044dad966a26f21e4cfaf07920ad41d24da9933231144c1447389ee11ca365c28d0d961a4a6cec9bf0dde26f2671cce313dd362e14483a49b0b1bbc35b44c7813e027426385ac9af72594188897c9947178474c8a3b0bc6288c1468ca29ab3356449c4d758c4a1a126b8c2bf044535a64c98995133e26646c9899c9acf0a3436886969aaf355c3258d5f89de01ea57bc31115ed356649889351b2624ba6abc651057e192a616c989185a25fa6a8cf231325352e50386af13dd2e964b3897112de2e944b24d39910a232c4858a369a6b21f44618903146d34be1b18b3a82bf057c1d24d298d4a25a207fc74f0e9a03fc3528f309a372ae432544f1896212bc278830e918323044b54d0992fa260434e898299bf27e44f78a07138a292c5004ca399463d4266ec31d0ef10e7614a8cdd1dd2) (q (ReplayFast.packedGroup 6 0x1b34635403f812600fc00c8017002a011414b882b037a20c41e082231d8a0a8448e8e0106ea1d846e583e7187207443d18766807f006400b8015008a0a5c41581bd1d8a0a841ba803f011e17dc414802315162d3214bc8211d8a005400c8017008a0a8448e8e01044637e41b58ba906ea207c01f87f7006a023c18c8a1f07da2f6c32b8a910f1a20a464a8023151621ea111cec5002a006400b8045054224747008375049200fc0208847052e20ac50f83ed044620b4548884b06a220a43478e5114910a5e0228041108e005400c8017054224740de8b1f114220c2111c417143d01164108019002e00546ad804506ca2272022cd5b1d8a006400b8015103e1fdc01a8acd1052380418880450142088c415829707860f1c74f83a9123a13541988af70e9a2fc4452869b05622bbc1bf884b0e0e1d7c3ae83f30bf61e321bfce6b098a3d6c2d985f307361d743758694852f006400a80171d8a356c5668e01008a088c4158829052e0dfc4258ec50ebe3b143ae83e70046006400b80150be6169c1cf8719051a0c347ad8ef511490dfe6ad8045052e006400a80171d8a2b347008223105620a408b803f011e19dc3af83e7073e008c14c82b506fd0a5e76282971096105e37f80a2852f3b14700831117b6006400a8017159a088c41588290142207c01f87f7006a023c14b83e7082e21ec18687650146008c48e870904da2fc43c681f106620ed457784d5183d105e5968ec4852f1bac1ab810706aa028400c8017002a207c3fb80350ec22a7c2f980a315061f9c43d8e831c262292111c3110142006400b8015103e00d450f8c7d07da2be46228bdb153e285c3db87d7014606846268235072a2e741528280808b356c7008311002a005c00c803f15da023c6fc804506f60ea4198833303e2034413484170279011600b8019002a01144498df906f6356c56688291d8a00fc04786f3052e287c415839f1dfe28ec14c8c850046088a14bcec5002e005400c86f30eca00845a28acd10521bac25086ef07da212c4158a3919460a5c1d04b458bfa0fd459687628de73b145d483e709433b1418884a08caf2ddc76244a186aa0d5c00c8017002a207c01a875f153e318406180a30cae1d12022cdf91d8a356c00b8019002a011440f803515da12841f3875f0ec22a7c2f985fd1c02160c188835518c2161c051865710de2292250cec51ab6006400b8015103e00d4700831116da2d1441584a11de6287c1f6833301721bca5a2cdf906f6006400b8015007e023c1cf8b4505323bfe18382b504d13bce00c8017002a20ac2508b9c968b005c00c80151c02356c56688291d8a0e7c60f84d5098a0a3400c8017002a3bfc7ad85f3168a3bca77fc31116da2fc440f87f7006a229422187710e9e1a6c1da86911a221bac5fc4ca399461e6a566cec50032005c00a803f006a2bb42c785f7152218243ae83e705b238041888b6d179620ac77f8df906f63c4c44983c707422b340b3818502793c4e2fb85bd17e23c0e67688530c293bfe1888b6d152217dc3ae82d9002e006400a8045103e1fdc01a8aed195e2d9445285830b0a028c42385ff167a322c3c6887b15de1d9448e8a278b7a289a77ac019002e005401f808f04e209b41af837506f607c46ad8e011bf20c4459d4ef1802e006400a856d1eee15ac70080a30be611a47628bcb178e20ac42580931d3e1d743b08b3d0dd60f9c43d86cb0e2a0e82776c075051a39722d3cec507ce28e41468eed00f613142d3900c9ddb0f9c03b8f4b01251b3e05183c1073e006400a86eb0dea1bfc43d884b1dda1b3c60f4eed94420f040b38acd00ee06143d184cf1f5e351c3628690905b005c00c80151dda2ddc40f87f7006a2ea441685d10ba6285c0468a35107e1aec3a682af055629845868e450e193bb65bd80a296ef1c24051482d9752005c00c8015105a228440f87f7006a2d543a5874f19da212c15986b901462dec50b8b77012628d42f985f717e231cc4148d5b1056098c7ad48a1802a005c00c88a5088611343a7855b0ac20ea4068855703e20cbc6ad88a10691372e00a80170032207c3fb8035114a110c3b08ba907e61dfc3b8874f19da3bd2596c6f50145215e3b2887a8cf727542e68a0c81bf037c2ae45a189ee0d1c7a485690bd5148606880fb0aba2752269c9e31b022cb4578426386ea098a072c06d10ad02ee2a2884d0e96156c159817d09ca2bbc3c080690f56200441b85a10176039419384d30a421d1205dc0090176372c22945a18a8a156c272844d087e1af426980e5017602e43a2867b0b41134e2ad84e519ee134c5174edf92fe262476cc6f517813b4628d8986805f0e941cf81b7005d2c06580898a986b30d44c34c1b9836283275cc9d713c21a944ed4e71938611344f64dd58bee25ea6bfc5f71669337e74c83a0995726644c98ab5132931b62fb89d8980b3f6403d4bff931a2cd44cc4be58d6239c25f0c98913f208c43ff4ba7843601ea50dc47708f2286a5b2c5bf18a504ce530872502660aa41258fc08c2f2f944f085b913a514866dc862b0d79134e6cb831508fa1af2256cce3111d0e9e5fe8be0844709c4137830704450b7e03d8a67174d0b0622b84ac80831624020426189861a4209dc37b00a23b7c138404180820dec0288143180203b40e6813b04c20e9c2c184811eed098609d80411d71) (ReplayFast.packedGroup 6 0x1264070804a9e43256c4cd897316b23f9a78dc1f90c7d3c561b2831116d93c4e3848a789dff0c441b28bbb876e2eec3a74ef58a7e1cf2779c98b13360d941b5867912b601044924dc98c6e3722778ca3f0e822cda32cc7410cb20d62775c1f9156e365a762c5dd1fed3a8629a8aff0e56393c166878c97a31acc0fe8ce88a6f114c5e885369ccb175c06f4e518c6640ca724c883039538e62fe88830c29381e2fe8e48817702ec4114e01862e036c19a4ab78e7e1d0c06447518b0a367a0e9cf9d156d021666d80848267019c09941638c3a074a07ac5cd0ea1025607a809482af055c04a415d82ba0252075c0eb012903be077809481db03b404a410382c60252065c0cb012902d605a8094803b00740814167803a059a00dc01b02cd045600d81149bff255475e89c29bf325242e189469b97120c2c485829ab7278c4ee89d91a4626da6acc73f166d353614982ee9a5f17dc4a44d218bee24b266ccfa11419328e59e85fb19e207420acc1590129323e52180f1068504be2668461025d31be36686c50ecd31ae635896b18de0f5c1a081f115aa03443a08ca3139e2b4c2dc89dd0eb21a6c15f863d13d2084c64286e11986323a651cc6b12d60f5c56a80fd18de0d040f887410eb21a6c533863d13d131be635896b07ae0d0456a8c6f191f266418c898298df16dc068810915a6273a084c1911732177407a82b5021131ae1888982983f17dc6a745538e7e1d2c2a9863a980f0fcc5ed8762980b0d941888acb876a2b2c3a64ba781f2177c2b64b7787521e6a1f0c1e904850cfe04380890e190af60c782bd067e0f82174c2e904892d8e6ac893a902325ac4088964969b20e47844b45929215144a3486b90d62752067c0cf01292cb64b98eeb131d2bb66908964959b267c18989708de31bc44ea4abf879a21541d280cb030a0422408c95f0b02258226bc50904fe1f6c408808d0c02135a553c66719b12a2e4a786a5129529ae42d894694b711843294a49865a157a245c6cd19fe122c2d04a398c2a296c30945a18b421d62078c0f101291b8e3718a6a923b04041a14127974e0d02074c127025202dc07445038e221c4c00a44f181c20dc435985030abe2afc3a184f08a0703841b88dbd0c722d0419c81811b65074e37b85030e45027604e81d2914b1a4c28f869691430b4c1d0489d82f2214a099c78f0d6604ca0dbc3a5073e06dc20340f381e60252449ce9f074121ee1888d2e83a317f4703416582ca074242bc2950749212e38583ef0ebd211e3138c8e9063119c732482d8c9a192c10d846900f520ae49d86ef126520a615f821e904317dc5e5481f8e9628323fbc5f713891bce4f785f713ad1b3e6ff887c8cc30ffc1cf465787fe00522d3c93b06d6262227ec6ef1405025e4eb89db16ea277204ac095012d02661ba8c391d66301204bc099012e0052278c18109f912864e885c313bd110e4ac8b5b1279105e3ae8a0a86ff39ac401435b83f2001c6de833102fa31ba097ce6b025d0d4601c803b0ffe22aa16cc75d05b21d82150c66b154d088e60389ce83e713e42b541d3813e101a086c56b0ada13e438a4109879a3a8470f40a3988213c2049c5b91669023e4dc869d1379005600a80a2807f175401ac6ab0e950086207811e80330cd4198817d056601c200bce1d0ab5005604980170032005401a88931d8a00845418856804300fc00b8019002a00d4449810910563b143b280210e321bd42d38bc118cd00fe01f8d4d1d8a023c4254109807e005400c8017006a224c150837e806b074c00b8019002a04244528821007e353476287f7006a07cc3b08e0106d208c47cd835b052e1d04478810d084e38e20f9c0170032005444e88211d8a00fc6a68223157a1d743858019002e005440f803507ea285c1188369167a074c40387b1021222943fb83510cc221bc20b87431a26151c1ac847b0216012475e825903e62cca20bc03f1a9a005c00c8015114a08c433087f7006a1d1447884270886156a1a8c8a50fee00d439f87410c52189c1ac8779016e110c2ae422383a6005c00c801502122294410803f1a9a3b143fb80350eb61b04700836904620a5c59b87410c4e0d643bc80b70b9a15720e9c1d31d8a00fc6a68019002e005440f80351c0208c41f983f507861e720e9cec50032005c00a881f006a1d7c3b08a9f0e1617f43ce4109904200fc6a68ec50032005c00a881f0fee00d4700836904620f0c0e9874106220c6418e831b166e356c415870b163e37e411187790f3a0fd4084835a8447006400a80171c02074c18c882b0622356c01f8d4d04623b143a08661166e11dc42385850d9e329c7bb41d3904200fc6a68ec51c0208c41e183690446006400b8015103e1fdc01a87451f362db430e86290c4e0fcc1a8879d03a61de21e1cabd0e12143433141d3807e35344108ec50032005400b8f9b07da20ac1f3823106d20d640838df90b0e3bc47bb81d30c110dfe8088d4c844700fc6a6873f06fe088c2188661046238021bfc743007e353441080c316c63802111c8211d8a00fc6a6822310961d0c00c8017002a207c3fb803506fe1d7455e87610dd61c2c1f38e0106d22db45e5879d10561de451c86cf04ea2c646ad437f904200fc6a68ec50032005c00a889d052f1d0c39f8b370eb63e6a111cec5007e3534047c01700320054598889c808b))) (q (ReplayFast.packedGroup 6 0x3b04222452d810e0542271c913075e0c4c27180d1066614861b288ea89c7349447d83af0e9e16dc2b68571087a161444f44c781a20cdc0f8800e888b18d469543bf885634021c5c6410c7a112c6d08db91d2e0aac57740bb93aa28342e1891b112a236c3b3871d01750c9e21e8b52863b26241b48956859f36bc5a98346859b291c503424b864e2b4a0e2c8cd098d066629685f50c2504a650387670eda18f431d81f1087a092c0cc85290a6a14b44e281c5025225c43b6876707ae0b3431882cf06820dd470b42cf88ea23c2166c377068104a64e2843d03e2282c48d889511b607fc0fc895702521544223838b0aba33dc3ba86f10f0e013c166893b00a21fb2166c1c91c5504a64ab8323138a10f448d88db13aa0b342c78585049a15bc5cc85e501a20c1c167893b03922d941b885f9025227e4027822117450b3e586805108ea1592166c9e30bba2bc440c858b0be6314c49d41c5940e14d44e2843d0b6e173c12689d4833305b4503863b087a18c40e285b702f616fc2e7861913c627542f98af1059a161c0cc42cd8e8e0f5c3cd82ce838b1c8c39582cd00c618f40f8891b112a236c30d861303920714727893b011a285c3f182f71b8207dc4b883d706ee0d2407d85211a262752125ca07141618f431d891b112a236c1df806709c6111426e8ccd1c3a186c3958e4f033e0b34429879d011a1f8c17b81f706e6092c3bc8989063a1ce60838358877f282c503863b0c7a07c43b3876d1236225446d83bf03fe07e410089570c922bbc3c885350f12013c39c89d511c232b443f4e2b86e204a23f6c589004612ca39cc535138a225448d87910ffa10f42a88451084e1ce406887ed12762c342c58307173215aa586c37b00a209a41138ab113f11fb61b8889511b604a40e38d33044227e21dfca07141618f40f8863b0c621d9c3b6897107ae0efc3f6842711e30d041ba88dc8fdb26242a8891b112a236c3f6835f06ea0ddc4ab893b03fa23943c8831d020e1ff41ac845104962c323f6c1f107ae26242a8891b112a236c1a480d101f61fb449d87910ffa114429a864911ca041c71547ed87ae07c414f82a903fa2e64392895706ea221c1a480fd0f350efe3b389710eda0f5c503863d03e20efc0fe8e6d12ad0efe31d89d5088e25c431e81f10e8e246c44a88db15de1e443ca8a350fda0efc47887450a9232b447281db12ae19241ba852d023e26244cf8ee5071d23c644a88db11e22622694c5851d9a09342b788c900a6025403d84811a513d2e01880ce9d773aec0184f4387fa0b9c2628f4a881b10340074eb997d61ac417e41a58f021e443dd877908520692038c1ff06de01c42a182ab1b72324a74bc17902fa04a2735c01f0a3d35ae2ee8758881b083410b807b02b21032560c5f713b902c654e86cd03aa192c560846508b6027c058851e9a5313cc2554211842201ea655c56d0ad603e45118e9681cb03947a88e6a986b10f467f483381f620ca38cce0f0e31147e34986970a3e133a5c3c5f71a912b3e2b58a95887a302a549c54518f52a2e4ee86ef13b522be45789f6948b237450f8caa91a303c4067487390e6057c2d785b30a3a0052439c1611489107620e83a290670d1410d8a9506851926391872b05520b345f145a181ce001c54943df87be0f765cc83dd0b410f7e4198a6701fa0f7c324483391a221cc41948d18ae221ce2348d768b432e642ee87530436168432945438d6618f2037c0790dc201ba23cc5d30e9d0c0e2a187471b762a2c181851111a23d0c7b08d6b0e8e3d4c7b88c1b10722dec2fe8f4d0ba62fc4639874f1a523dcc0be8b1f170e3d52181ca8b11a23d0c5c78f611ad61d1c7a98f9d1ee2197c32e847918360c0c5bd85fd0ebe1a9435d8f4d1ed2242c5f88c7305e62b2469487c910e62c7c5318f5495173d846b587471ea62e3c60d8f131ec235ac3a38f530efe306c1818b8f1f3a2b3c7ab8747175230d2468cd6b0e8e3d4c7bf8c1b11a21dfc7b58c3491a33d846b587471ea63ddc60d8b7b0d4a3dfc4858b8f1f3a2b3c468869b0bee17f475c8f570046174c0e48c730e9e186c0be85291f061bac39e830d15163d2456b4f839f3a19743af848f15920dac0944f7f9ec22e3c3a38f1318353dde3a38d6b1ea6306c181c9e70d5a240c7b08b8f159e3dc47898f1f161218b45e38c4d17820b5423b8d9505e631cc1814d6b8e8e306c2448f61171e2b3c7b88f9d15e635ac4f389030d5a2f1c5848c4d0c5a17f416a8d950f0631cc4048f91159135ae3a38c1b1ec22bcc2448acf1ee2234438e86a50d76242c65488831ca2174c0bc874e99532dec5798ca90bfa39443c685d3102a35aa654c77f195218625f7c5c917dd3dd61ff816107413dae7b88ba91ed53dce4cb86a513253dc635c86ab13cd3dae16c8f4c9ed31a9435c88cb121622141c389969ecb181c30280149ec3279435289f09eb7170c05d447d863611f213cc27915f93d367a689e70d7634e27a6c6ad0d4a34d27a4cf4d1e922a2a7abc6a50d76242c72889f09eab273435289c89ea726f435289b89e9b25547a4cc3506d236ea694cd2912c93d0e49986a5125d3d067a081b500353d0606681b502cd3cd65778be5040219026c1c76105b21e340d18d829e671d246764073957a1c240394f2b889a1cfc31f8ae703fe08040fc8cad0f0a2bbc27384e10ac2) (q (ReplayFast.packedGroup 6 0x21dc50f40398ab201041eb8955075229aa01bc8c7006e093c46d4037807600f401b8ab1118500de45988cf036e229c01d80370732228c20683f1116e00e40f8821b06a2111422d846500f6323c1af8256888b236c01e8bd30c5a232a1a8c1b7114e0fc445b88b3154e3aca01cc3f1116e22cc0db88a706a200e2206c00f0c6222cc467876511ae236c01d88490cce008c45b88bf0bee16f4584877f0e961d3c64582b31bf500e60db88a7068222ac1af803887e3236c01d8037007a1254332843d17a6232a1ccc375151e19a410c83d514b10d4675986d90c9d00e601d80391b623e72127c03b007a3d7a0dbc8d306a20d9445541759a7a085c5cc40c586363372055c98f133a21344c840a5852a0a340ae8153098601ea043c09b036d02064278d710d2501fe2ea8c5680fb003c012824f009d01760078025006e28da007c00f1225016e2c284671191016618684a0801f246c479800f11de01f403f805b0102016402e871b010e23dc05288fb0732243c67d85cd081902961f888e311d60fb41cc890f0cda0c64040807f00fa017402c805b0b0a02a469a861d11e60c343b28745122e031450f8c4d11ce1bac48580990d922eaa043c07d00fe016c040805900ba1c6c48d88eb07da021c05280ab143e311432d8496801f003c1f388f312360ffc040807f00fa017402c805b0e360e644878c4d1216140c3658c6902ea2a442f98445122d12861bd8910888b339c47f400f801e23cc0ba89170eca11120bac08100fe01f402e805900b631a42f98cfb0e36246c2de85cd189a1d7c54188ff11f6242c3758e13121d02a63358d9e814f055c03d400f9236029c05588f30c3233ec2f985f70eb616dc47f80230b5e056c2d6800f0572357a007c5ad0b5e056c0b083f111c602a4481800f1aae085c79740a9896a02a4040807f00fa017402c80ab00b61ca4487876502ea245c52a8d38810f23cc0438445921e246c67a86f5120d021e043852111cd021e1f888e306be1d9448b808100fe01f402e80a700b202ac02d8cfb0b6e16f42e688ff11f6008c6d18d351cea242c30c85f3010d10363b2891687e3244c1f8836911d50fc603e807f00b6020402c805d0e3602a40528259046223aa1ccc6f519e90e4e2fb8ff486db11642b5433786061d2a17bca9d05ee1b8c366864b03aa02c42758fa5173235da17bccb307310ac670682f6854f28347c28e8a82ff219c30a4175899628cc00a413586ea047a072cf4301ca13142658e9f1eea0052072ce1901c904be0ad8872810f16b4262809880db0c8c6158c73049201b401484e3075e0c4c53d8ddb0e9e0ac427387810ade1eec3a280c5010e001c0ed8e02818b0ebc3a7806d1bfa2b140ed8597010f01b46ed82b1075e1d3c27384e300521e543ed87910f961e043dd8313040a2c5c7ff80c502a2021c0d188f080db0c4c1d78337004e2da403684e31bb61d3c273817f026a18c409782a70f0237ec3dd87ab06da0dc43a2867d071e0e4c0d180b902ea05421b6c4e300da0ebc3a78ddb09ce0c4c19b8027026a18c40bf82a71bf604bc50589850e8a0fb433e8dfc854f0ebc3a785cd06260ebc19b8ddb054e0e4c05c8d6503461d3c0bf8b6906da0dc407387a50f6a29ec0a8436d8626359469f8a0a825f04d418983af066e1d3c0bf85b71bb61a6c0688b6909c60e142aa80bd07e20a7c35682a71aca0e4c0d181490b2e05443dc87a901ce0dc41b689fd13a2277c4a9812f001e16bc106857f019d0fc605e855502fe139c01387810f56103209ac313075e0cdc3a7817f004e2da409a8555017a0fc4206c0e706e20d8c4c243f1875e1d3c6ed84e709c60c4c3d287ab0f6a1e046cd82a71aca27bc1c983f10b2e054209ac313075e0cdc3a7817f1bb6139c0138b6909c61d1409a837101a6234c4f58db9118904d61898ddb060619dc1d7833716d20c8c09a83919f7e27aa0bac84d01cd04d61d7874f02fe376c273802709c60c4c6cd8d970f021e543dd87ab0fb616847ff85c30a5901b627183af0626376c3a78be710be139c09a855100da163c2e4817516d20cdc01387810f2a1eac3ed85a106e2310a0bac06d075e2f9c42f874f1bb6139c27185c900521e543ed889f0b2e1f3418983230e8a23b4222406d864623b403686351bb61abc1d7874f10be2f9c0ba406d870a0c8c3a3871d1bb61a6c35783af0e9e16dc09a85510626277c76489eb1e8a01b4011864b098e11a469d8575081904d627187d9111a27445cf87d50f6a398450584a1075e1d3c6ed831311fa21fc19b855501b614b43a2813507211f662508ddb0d5e217c1d78be70e9e18d447e817590fe05d458d889f03b616643ec487f8052376c35783af0e9e139c42f8be709c60c4c3c087950ade1eec3e687db0e8a081444f80c503b64012296ce61075e1d3c6ed83130aaa036c3a28151034614b231ac3af0e9e376c273885f17ce138c189832316d20cdc1b8802702fe1e043ca87bb0f561f6c2d0855501b61d142968f5d026b0fbc1f881351da914b66fe8ac50a5a04d2250c3af0e9e376c273885f17ce138c189858f109a1724250887511761e043ca87910f561f6c47e863516d20cdc1b885a08c6b0ebc3a785c91bb6139c27183130c6a21fa478cd311bf9227e1d7831307222c6c1688d3090ff15bc3a24819886a149a31ac597194a076c58d456f8562) (ReplayFast.packedGroup 6 0x6fc0b3829b0c11033614281c5007a04c404b85590bd216240208377022218246208517025a12a41a482c100f606dc0ca8a4308b60332160c377069200f403a82bb056a3d04211829b874a3cda142c1c5012e00f409885590b120ddc147858302220d0c1a08b8b01ee04b40f882b5057e086c15d8f41095e108c1d2843d15be102471a8b8f1e4e18fc6a841c58262025c2c4803b007201041bb84750902120c0e281cf00f60d0c1bf8340838b0ddc08b840d148604fc0e28111002a0ff421183050ecd07160a080f707e106de57a821e826304c40e7807b012e1d9c18586670072156401e81cd007601041bb81170e66104c39781b7051e17cc304851d06820ad434a8b8f038a0e7c70d41c586322f2c3788744836f1cbc3338475090604fc00a849f050a3c42098c0970b120ddc0988481090612742068145028e044407b801500f60bfc107842305c21ccc3b34131807a025c2ac8589007600e402083770262160c082834306822e2c07b82b5057e086c15d8f410ce2108c1d283e70e5e0d5c34983191c3504c61bb81170be602ee3b380a307ce1d8405d89e281471cec211403d80460ddc09882c11d66162404b81b709c6108420681c5002a00f42ac84a10be6028c182842307ce0bb414d8eb700f50a6e03a88cd181238ec2d98b8305361d8461844a189c63acc1bb834317163dbc39841c58ab218140e28b8a8843162404b813105823acc0db84e30ab200ec01c804106ee045c00f81d7148611c42548421088a131c25044e38222181c2c144c78a76146430644a19d4a0c3a222ce1b017e30c2210cf75007a3d9400a853b14a106de2c4803b007201041bb811708ea1204011840d148604fc7ba81b6858304c404b82c10ecd103607683d380620502160c0790b120ddc011853d05820f047ba803d036e3d9425484f71e5d0b0629e80230b1200ec01c804106ee045c160814107a612a423a84811d7604fa1e9c077164213ac27b85b2858314f40118589022e2a9c09f8475095213ac27b8fd0827f003c01b88dd027e0c6450f8bcb07da02fc5b68511000e318209fc99513262d6c4a040bf801e00dc18c8a1f17960fb463e8dd316da1444630808d018602fc3ed8745173a0e541528d268263025c01d804106ee073c0e680a3004604c416084750902120c00a830507a604dc0768a4311ba103429e87ed09f204fc39e8de71c35103675983f180f6083c1a043d386ee305a160c023026216241bb82c10a7a12c409b8c168583073c2ac83771d6617c403d83430b1204dc2578cc915be3f42147c5890b0604ac1a14131839a06dc1478f65002a14ec098428f87820ddc1fe815f073e0a14149828f19860d0c081853d026e0b020dbc3c10902120c00a83fd02be0e7c1478102826316242c18023026212c2051c767012f162401d804106ee0f5c04b876507e2073c0e68ad5026e04ac01180a31b96160c1a0801508ea06dc1f084130842351c1cf83d2814716242bd80a287e30ddc56a876507ae0ddc07b83f1068206dc2068759073a16b415f8a6c881b0f5c1bb85890682010407b81b71a8e1d9451d87530576083c21180ed07ce12045168583004604b4257843d14fa3d8a1f8c76507ae1d1c1bb86551eca0e745118a3b0b4a0bfc71a8422812f1d9404b43d385de1bac5224097812e01041bb8753073a1a6c1eb8ad5068203dc15f8a67171629b427c84f503e22e3c1f884750c7a23743798ff4812f01042ac83d706ee1d6456a834101ee17ac27984f709da0f4c0f88041205e0fc423a848101da084c46e8ff50bee025a1f8c589095219c4109843b01d90f4e2c48483095212ac0968dcb0ce2084c61180ec873b0f5c5c6879a871f00dc16c877f1e050d462ae82db138d08be00f8df482e70e3c1ca8173034100f61fe839f05ba108a01dc03b007a16dc4018ed0807b00ec4c3874f07520ddc01d8987008224fc74389791da208bc01e83d312f508be01b800f12f2219408b871d1eb625ec4c48ced0e9e1dc434d8023045d00ee1eb8377007625ec56a8e8701a23ac44bc403b80820f5c1ce88de807300e41b4804106ee00ec743835112f60f4c3b283691312008c4bc8117130e3b443b8874f19da1a6c117c34301a2158421e84e50c96003c01b82b30e3a2194244897d12fe08bc654888311390f4e4c18767073b0ddc56a834101ee07c40db897d1a8e2dd44c0879b144628b451d837f841e03b21a8c03906d23a1c4bc83770b7215142ae803d130e093e0688ad4836f299c714403d9b4e208a01dc03906d20ea41eb83d3130e00ec1bf8a7b12f500ee01c836907ae261c1d48ed10e9d00e6020855906ee00e401d894b036e093c4aa8ad506822e3406881f1041e00f451d87650f3625445ba894e807b010401e424f836e00ec2ac80411296251c08b894d0c3a093c4ab80730b9a00dc007894b12ae364c4a8885d0e9e1d2c159869b060604fc1ce819712820ecc728424f801e00dc4a3885d129237e45ae8f5a836f00e41bb834301da0344020803b129600e42ac894706ee0d040f88d47105200f4516894f16ea25443b289551e921dc201ec94712922d1463f403b808200e42ac894706ee0d041a182130436034407b80ed17162a9c4a8803b0cf2253401e80230c8a25245a288230aba25542db8d98807b116c3258d570da2253c64c8b4e80772a9c4a8893f12ae)))) (q (q (ReplayFast.packedGroup 6 0x30320a6ca0b1eba031e5ac87650872278c4cf8971131203dc49d816901a6041c0a6854d018d05a64e285350c3607244f18b350bea27e442385f9131225c444a81690252046408e8355066a0ccc24c849707d207c4157843d0a7633fc22586f288731d947f6803b04d71bd463641bf938235fc4ef4169912a27144f1898913f22cd442385f902520d620a0c9dd1782281a07bc587115605040df8b990bca17743ab816901ee3e3480c85b7185626341e58b3482d30a347a88eed0a3e132438c41418b0e22ac1358f05078e2e642f285dd06de0a340b480ef00620e7c209840f028105a62c38459090205a473487d311722074255426b8b0e159447189991322267c0f6c5f7167a26520dfc8ab0eb215b478283a901a203dc6158f2081ef0dec07b87590ad615b420c8a8708ba11a427580ef0d2e07540f6866f04d503de1bd88e30bce2e642f2836f0eae0c1c07b856901de05a40df80150c123d6417384a51b1a04ac2c141bf82222e140df84390b0505a62428bae81ef0c1c1bd8e6901ee05a47a58461086e1a5c0ea866f05c609aa2b2c38511c630ac1bd805111ca288c2b2879b1af22a1a2b2c5e506de1f4c2b28e6902861164018456581de12042b248e581f213a2471c5dd174e3f343cd84c5150d23863668a9d0c9611a42308a871d8a147c64282b51731236e2f386dc82d717945cc85dd1d3205ac6c5436f8bca2e642ee828b1cd500461b7801089d30dec27448d7848e0b8c3898692835b0a143f14145835a06d40a248d38df60bfa467c78905d910e621c8485205d232e1768a7504711a3e34784690131231e1b38a3e918b2a1c78348c3979e0bfa45fc80705d9227e44f84ba9177202c0db48b99b7e18220bac66b02e922de3358175154922ce04a856c91571d4c8058a22914f1d641618b9882eb1d4c0ba48a38be617dc59489de913f203417f464781fa191c03d489d88ce0a84022468181f206522c9c9631c3e2642001c00305931bd4727875c80072cac1648a8303560b0440982ff0dea1a046ba874d0e96060415284d90b26071400184b885931bd439282c91611226637a8e0d0e49222e0fd83b51b1121fe105813490ef2d344f2487393fa25a41b289808d4f1a9c00c486793de39dc4fc44fd89fa27f242ec3c7135d214e35686ab036d0d86624895306c22612424c2131b1d102620487ba90072dfc4e547f384ae096415486708fdb0d5c0db40c585c206da01bc0370189003e0078dfa8717003c01b838a8fcf003c62f47d9801e00dc75c41a5806e003c0d24071801e00dc03847cb806e003c79547b9806e003c7ad47a5801e00dc6c14649801e19223cec00f1e691e5601b800f1d411e4e01b800f19451e4601b800f15911e3600780371ca1135e01b800f09ad04ce007813289e300dc00784f08f07003c5f2418b806e003c0c5435b801e0d6a3c0c0371471074601b800f03a11df601b800f14351de601b800f1b651ade00780370d6d006600780188eef003c01b8e0a8eeb003c7e0473b801e3ba2398c00f1789074e00781d28e0f003c5f146f1801e327a371c00f19250e1e0078037070d09ee01b800f04f519f60078de8864b003c1924671806e2cca332c03716450bf6007803705f9196e007803715c1195600780371dc9193e01b8db88c8b00dc0078eca806700dc00780328c6b00dc00787e68c1b003c74445e9801e3a0a2e4c037001e2dca2d2c00f006e313a2d1c037001e168a2d0c0371949165e01b800f11c915fe01b800f11c115be00780371451145601b851485e7003c1794555801e325229dc00f1b2914b601b800f18b5148601b8d128a3300dc65644f9801e32f227ac0371a3102160078037010913ce01b8b6089cf00dc0078cf889c7003c01b8cfc898f00dc0078d62895f00dc00788988953003c01b8c70894300dc0078d10893f00dc429449d806e003c3bb4445806e34ca210c03716f1103601b800f18c1003601b800c881300dc3be43f1806e1dd21bfc0370ef10d5e01b8a2e85ff00dc0078a1685db00dc007879c85c3003c01b878c858300dc0078782853700dc0078792811b00dc007808c851f003c3c04285801e1e52034c00f00d1075e0078790838b003c51a41b7801e2bba09fc00f111504de01b800f0fe504c600780370e0d04a60078a1c819b0f0433040ab9c8a27b44e98e211ce218fa051c8b91335025e7f589f8807b27e44f7861d025100ee3ae8bc11baa287c4c840398ab200ec01c80410912025c01e80a307523acc1e084d5015618c401b86170e9e278444889d3133a27dc75885450632211c3a2855b019a18a405b8c6481570ea430b874f015627844e989f713da0c6405d40cd8e9e0d6466b89548177151462a40a386ee0d040668079012e0104051821f154e1d9a051c1f1019a156404b803d00820ddc10981eb0146398c2bd85f30b12045c09881370ce202ec29e8e5a826f12a429e8766826310f427c84eb0d2e2e3c793863f1c7d03de0e681110281028e1bb834303d6084c04b81d7003e033403b803d0ab200ec01c804106ee045c07b801b074a028c09f8475051d028e2c48117088a04fc23a8583025a246433880a30d923eda07bc589022e0444330858308ea04fa066c03d0b120ddc0988285019a07343048c41026e0d0a066c285007a16241bb80cd028203dc1a0807b05760ad41078423081a) (q (ReplayFast.packedGroup 6 0x19f22abc399129111e674b8478864f2a24459421993be08644a4836912f5086639b87470fa6271c30b855713ae08644d2874f0e960ea434d8ee3064e194a2abc9a50fa6271c4ef87470c2e1cdc1af874f0752155c22689b700821f122abc55b0ac2034451585568fa71cdc4ef897b06d624b407d87d30e9e0ea47bc47d38b6e3b4a3e2c92d06d625ea3d2c61d00e61e3239bc73712c51dde31e832b0e991cde4ef836512f51c6603689908d6f05f433e45998c3a02a44eb455389c2071224ec62906fd0ede4ec83111596277c4f183111ba63c54730855110f20edc11a855305fe166467b849c8aa72bcc4f143b790f2277c4f183111ba63c5473087ff0786154417082ff053606dc2cc87b30e9633dc2728b890215077e357855310f21c644b183b7065e07fc188855d0d6e077c4374719934a0abc4ef8719136e1abc2a98879064600e44968e6500fe06dc33e83190e8a18dc32780d50abd1c66357855303e221e472f874d089a218c57383a9055e3e2c068832f0c4618844b187750b2e0d2406a89a506ee24b209ec37b01d604f2379c56b0ada118c079807a8c9338e467687908c130fdc3c887f51a821f14724438f9c720e3a280c69b15721d2c5db850101f2073c2db8e0912f506a60d480dc8b8f40040e245c1888218ea2ddc56d0ad603e42348dea88431dfc309874b0e9e1084270860c8b3316642e385c310ea07122ccc879138e17540e241df8bae17542af8335066637240ef83b50b32075a012c0250052096a2cec2e1036e38f41b487908acb0dcc66a453b8622361a298c08d0fc512de25b85c10b3513ae39b842287f71e44445823107f50df61be894c88db085c69e40358ba200d2225c96901c224ca21cc37f101d10de00e8030882b20444b442e98486091417482eb187d0fee338825887df1ebc2fa85f905fe042c6c3438b8bee1d8416c8af30b3a068c3c840b9817205c40a742b5876612a2143c15d074109ae4e98617172508b61168354841b209c1708bd683db034c27a41c788a218fa0dfc4370c9505a63eb82fe8297036c07187ec81bb0b8442940438046010c3a986cd14461b4c07e8e050ae211b400f80991051010e01180c707ae1d946b5875906de2e641ee80dd056a0a1c123814100aa010c0a58fed025e00ea0a5c9c5140e24ec4f7803d12ae039429a8639199d05061bb8dde825f09ac56040e5941627144fc893b12ae26241188ebc81bb008c1eb87590bca02641ee8d6b018e1a4c375803b13f227bc4ab8b391311031e1eb8765025e031c7828b99051a1e6455f840f02122b52063c6cd14461b4c61c80fd0132103c42a8d471c3d008e3b2802301ca0f1c097814b0eca05a401180e5078e04bc06385b717320a7c0a0828d0ea606fc4db89d9125a21e406e85350dea381c394877705e2275c45388e1042e19d20dfcd7f0715050644489bf126a27cc56089dd0282322c70385ff16ca1c2c06240c78eca008c07283c7037e04bc782879b190a1a6c0b68d5b0d9e031c4df89f3158227a46458abd1d0a298421e844103f208042b881b703ae03441ab85a1062e1e92097c5dd025e1e6a0dfc96b1a3e2f044b18d6b0d36071a072c0230eca03940df8d1f1782258a0dfc76502d2008c072814b037e22244df893513e62b044cc89dd15222bcc1b88b6519160c4c254829f1d022e640a689e8837f1d9401180e5029606fc1c581ed041a05320f6c0230eca05a4072814b037e0e2c0f68c2b00aa19bc063869b07f61d64106c5b71afd052e50189f51db2277a072c02302d21d942ee80e5190a1e6c3ac816d0d36052c50189c11a4627d20a5c20d0296071c4b5420d931a2664691899482971b3c189814b137e24d44f989e916262bcc1b8884b1d0a3a04170844b036d052e0a583711252348c498414b91fa33c45898ddd05c21f740a587250e561bd429a89ba8297052c15841bf936e27644b189910a6a1bd447e875d150617f42fd83ef05c2400439487dd056103963ab806b150e1d9442240dd878e3c146b585b7136e24b429a8dc2818f1d9401181c70cde05a402a81bf06e2031c1fd80e502da037457c8a230f3616dc5cc8307041a0a3445381f1066a1d0c16d420d8b6e0f2c5ff40e581ca0e1410643fb87b2106420a8e6e87173b644dd420d97821bd40e9c5f71fd5071e4af8d1f15fd06fe2c78d21167a24c2072c58f0d9e3574063824901ca1bd444c8b3d0e46180437987f70a620b843c781b681cb35744dd853515fe17dc548872b0dfa2b0c6458707038e19241558d890f21031e1b886cf018e26ec4f2894d0a6a07fc024872b16820e2a063c58f167a1bcc5a38d2e804705a402a8765140e25c449d802313c6031c072869b0d9a00f2072c9f9138a1d945038535112a3c142db8b990bca2cd40cc861b053e0a342fc81c901ca19d44ab88e1199e27bc01e844b0eee071413d40e5853e282c4fc8a07112a23140f88217168227bc01e861d17d21ac40e940238eca008c470803d0d3635ac07283d9083210547378f8c82d31d9407b414d8eca1b344708c850cea0ea4543846919fe07c40ea820d098615c406880ef181a0ce2063c7651416278c4cf8acd12e227e442380f712760dc457c80c70b6e16ec0a68c8507520fec543414d93f222544f7803d0c3a3a0434d874503ae1d642a6837f075207e419840c7829a06fc063876501ee) (ReplayFast.packedGroup 6 0x276c37f86250e8a19745e3884b16262bcc07ac8bf1ecd02de01b8991185609244f180b70036278424480f513b62894334884b16262bcc4ee808d0dea14d43f18276816f264400d89e1006e02dc4db802313b603d631289e318563c4c37f8b090c5a31344258b130492131c50f88cb03c211dc77040b79322006c4f08037154a05d4615401b806e258c38c803712c621e44f18bf115e6006c4eb8d9b0f1a2ea44bd401b803625ea01dc2d50f21006e4f181370bfa00ec4ee80b7138e03d455289b715e600dc4b18bf1070a08644ef887903be0bfc0ec875f07ce0a844a486690036276c01a849b0389006e00d86c517a61184234851f02ae224a150c2ff0462222c1fd8663038a123c024827b8ba2097e24f861a83b300dc4b1831113be1bac3ad86ff1f36276c4a486c5061a19a40a0cef50d2104de05b89c701ea2a944db89e315e600dc4b18bf1043221e416c8c8912f6142418882ff1596071207ac9e30b6e03d42fd85fd016e271c01d89dd043200dc4b1887917e21d2c3a7869b076a1e344eb897b0622077c17f829b0f9207143e184e109ca2b744db84991cf239246678121023a0cd43ff81d9040903d64f18385006e258c07a876105b2192207ac9e3175221e43bf874b0e9e2bcc16c8613076a154c17f40b7806e258c10c83b712f500ee01b89630076271c3a38617016e398443c89091bde217c0e281b701ea04dc28c8bad12f504de3a2855d0c52189c0a540f58dee09ea05bc24b0e9d00ee01d86f513c500ee01d8249006e258c05b812f10be2fc407a412f8a6635ca07ac8790e0e0b2c3af89e2816f1c94669869b0d5e26dc15089d680770e144a4897b13be00dc4b1821910f20c4479d8231120a222c1aa835913b6275c0d3801b026e2eb459b86271dfe191434d86b503ae0dfc05a80b708c2115201bc9df10f200ec4f0821912f62764097803713ba03d458f892d0282252411889e317522bcc37a8b3d166e198c14b815d8e8219640a9c1070c69050607a803713ba04bc4ec803b13c205044ed868f04be04d207ac03713ba04bc1c289d9007627844bd89c70c2e03d44eb81bd129208c44f089df10f2278c5d48af31cb22a0c59e874f1bde167414b817d0ab900de38e812f07820e144ec803b13c208644bd814113b60c8c43c89e317522bcc0ef82e105fe0bb41a8801b163e24b40a986eb0e22140c5d6865714422ed40ae87a3084a25241f8803704621ce20a9c14113b6006c09781530d960e5c3fd86c501fa061a1cbc3c10d221a4c26480a5012a2884207834286a327844e386170ee205ac3a741df87e639520b5c2b30fca205441783b900ca05f40bc816b0d7904be4ec897b1322077c4ee89e317522bcc09741df92f626444ec8cb513c503d610c86af1536077c07a425f83e22a6c4eb418787820d1c1a18375043d054e1e0814113b6195c5df8de114420a4c0528c6702a6309a097c9d9007627844ef897b10f231cc7928737025d05ae2b0844d02fd00ee4bd89e30282276c3b289dd07ae277c43c89d90dea00ec4a48369046239dc4eb8ef1190a2cdc5d6866307e616dc1ee873f086619644e38b3d0aba0bcc05b83f080771d944ee89e313b21bd40b589d7037a00ea0b5c16b01a20dd40a089db0eca27744f189d90dea25ec1eb89df10f2187401d80c7023e271c0f88aaf0c7a298c34d89b71b3200e42db892d06a2381c03985e882d70dd456a40d98d5a03620a6c6ad07621d320a0c9e3064625ec0a689e102d605044ec8399166225220b5cba9006a19dc43c89d7066e2c5c72285d3055e06dc33e8033143d05363b28141828227744bd86770646278c545802d197e0f9c4c8859304ea295c4eb81bd12923cec4ec414193ba25ec19189e113c619dc65f84de825f155c4eb41158bce05aa00dc01b07ce276443c89e3025e0a5408a89e1150627743af8c4b153e1bac2fe8c290d2605b434d86c50e9a275c3c682af14c10456097897b022a05044eb411593b204bc4f1801b07ce1c8c4ee87610eda2ad42f983ff0086031c07b84750b0a04542c141418282006c366855506de1d644b1839704bd04be4ec801b07ce278c4c8814d13ae061c4f087610ebe1c8c097418790f21d842fe85fb18e61cda00dc9d910f2061c4eb801b13c2278c57983d112c61cbc4c8833b162631cc3c6472f852a37844d243d195e621e46cd806d17e226443c685fd1895006e4f189d912f61c8c4ee8cb5132230fc5df840111360f4400d45558d9a1f120c3c01f029a264461f8bbf0802061c00d86d10a3e226c234872f17a505364f1855513c231bc0a687c586de084c6bb846919fd05364f1855513c231bc1b7838513be258c6158831029a26922aac9df13b221e4036896316262bcc42582e10aaa27743628aa912923c944bd473786761e32391c765134905064ef836b06d20d944d2892d1292258c1eb820b02811bce2a3837e86db0db4379446d8cd611b2343c36d11650cf60808854844332ac07741638f1e343434e8b030d061c940b18221067a2b6228fcf9f0a3d18ae63e80a1020e04a226cc3111ba512fe592862500e62cc46268bc703561e42053c75f05a21362052c293051a029400a84bf15ca029a284c9df1e2a25ea26cc6850d0e18ac26c8509117612e232bc3fd0cad0ab6156867089bf1c7443c89db15161a7c5f38aeb204a1c8c0c082ab09be))) (q (q (ReplayFast.packedGroup 6 0x1b44b6480f8fda282434f89af0e3227ac4fe8d45102227d440e880f12a520764fa869b0cd21fe45ca810310371d7462685f307ce16bc1d085db1d3d205e13a8de0901f1894407416985a205a2408cbc913e9203e59b89848153161405447f988c2192a3f6c7ed135e1c644f5869b0ff21d641eb8a8708d215c42b5880f191a24da407c11705a615d42d7406f8cd201ba3fcc5f7135e1fde3b28ff48fdb26bc4fe85dd0bee1fb23e2c5e30f891f0608087c28d471f044d746a18d461a840db47ed8eca2cac50147e794b602523e0c71913d6028c4c2831112da06f44a989fd0f82282a3ecc5f708411f4e25a859c8f8b178403d47c3874a057c0b247c1966227d204dc09b02ca021a3cfc2ff101a187c5278afd085e18b23c3c0330ebd1de630284cd0029037e2e780de8e3318c438c8d6d1b7506e62ce81b900311dd66628b83192e16ba39cc58b15451c664fe8a030d3a27aa371c71912711a7e4fe869f1405181e23d85ef900a20241f882330581164629a8ac30b22186a17dc6250e0229e2158c64b0ca619ac456406385620bea030c06300c102ae33b80aa80030c5400040a597aa0292001c69f000517ae03a8d668b1f163c2f745b38b1e17aa0b3c58f02cd133e2c784ce803316cc00c45af8b5e0062081c103003105660ac80188bb7176c00c45df8bbe00622f1c5e3003116a62d480188b5716ac00c415582aa00620adc15b003105860b080188bbb177400c44c1898200622f0c5e10031181630380188997132c00c44cd8c0a0062262c4cd0031069626280188267009c0d2406180c204ca012c0250dc512f638e8d0e86b7002c25e40ab8c6202aa000c00106b513661b284d8845b0fcc11640ff8e8e03fa1c3ce41070d1cbe7f48a0284d7163c13542b587620ad2391c3851fd91c666ff8a088a6f19a474944dd89ba14da25bc545096d1be61b98ad68cc301e4462414b804e052a043c661010d0e9e33583a68ddb00ac3bc468b80521dd21e4c079079119e62c588e48cb319ac5fe464586ea30ea31bc5b9172518be2f28d788c2f206c4e045f58c5e27422e3c679133516d67ae8a0a8b5b2cd456185d30ba2217c16c8883094116762d680188b3314d40e587bf0f821e24025852b0932127c70e86f90b8d164e2da80188ad32b74233858b11922ae22abca05167a27da2aac9870a361d2a2a9c0fd09bd0fbe01883ee8a3f0dac4984509932a2ac44c944fb8b7a25ba279c235175a2ac4287870e89bf15b42b885851be1053e0a7859e88ab3aa44d740a58d26029434843ef81d6033a166c70f03d70b044204115941a0b3449d8587141a282c44a871d13120fbc4b883111eba07ac4f7876d078e03dc5008455076e20947348d81138a16dc2308019166a17d42fc8115193627e444380b502523cfa22ac0d101f2299c3ac856908a90fbe58f876c83d725c4318871d127628341c288950aa20c440f585b70bba2e643b68019053e03dc5008f630d3a187c64d843d0c7a39a40fc80d106661d142a685a106ae0fc43f487f907de0ef459a806508a107ae2c388250ad6034407c843d06662ddc7b140938bee024a0e8c5fb03a1023e04789be82cb07ac7634139827205920b4c16904fd136e3ab8b7d173107ce27d81f2899316e44d14495941617dc00c85f310ba1d6475f85ae88672c0454889b286db2e641b64221844215b2206c1f119fd0ffe0ff8dc100220cc40be878287f7071440b43d19c86075a0f0c23903c2002c57e43b9953e0c6405f80070819006600c89a4876f16146a943978e7e18dc2af4351850205ca17ec48300290036006879e85431d641d4838884ef1d6410cc39f051a2e620ecc31706fd006600c89d8826f00dc2fd82fe81eb17f419f875c806f04c43ae4023888a1f9c30c401b9bae05ca00cc9df006e258c43c801b13c2008c1e38019138e03d41f3865713c625ec27f831106ca3134172835513b608d411b8b270bfa17a41768bdd0f62139c74089d7190a16dc67b8ae9021503d600d89e10032271c01183c7006e258c3b2897b13c6277437a875d13c61bd45d6839f04ea0e8443c85fd0bf603d43cc81370cbe2cdc11b85e912920bfc5ee873109ce275c8008c850a6a06244db866b05bd04de4ef8365062221e430e86271ba6275c17f8c850ed20fc207ac9db0c4a278c2fd89db0dfe1d7c26d868b0c5a3cfc16a842f0972203417940198036278400c804309121d944ee89e30dea00dc4b1858515061d740d585fb12f60c441f982ed100e02c411889490b3219747b387448163197c331862708f500664bd89df006e258c00d89e100461d944ee89db0c4a278c37a838510f20c441b28b37026e1d74541894913ae17f42fd83f3116e02345d689b71ab61f343d686a3040a0062011c01b13c200dc05889d701ea12240ec89c70046276c3b28a4b13b9076605889d701ea11344ef861d132200dc4b1887914c608040fc81d90f0a1e1c28c84f90ab5076630e8a6303fe11340ec804b06e23fbc57c87ca83b3187453181f904022b9c2268499092a138423b82fd0296173c3e5855e82eb113430e853514c63a140ff820103f21f6424c84f109f23b3a07ac0b113ae18744c8801b13c200dc4b189e318c6240459e884b16262bcc07a8ab4826f18743768162816f06dc35084f28163006c4f0803712c6264418989e3185602dc4db866b0162) (ReplayFast.packedGroup 6 0xb7c03d81771c961ba2238cc850b3a069454342df8bfa29bc29a861b1996127a13dca6f0a6a219416f8bf110be1d7c2fe86fd04f6128222bc15b0b5d0c3e00e8617130a25641b8886506c2092429a830f166a2b0c0bd819d0b3225fa187c06313110b7e43285ad1311062e4c282df1db616d40c5801d0c2e0e444ac837110ca0d841248a1106be0c0418789870ec21abc7208d9b17e217f43ca81b686030f9c180430f930a007430b82df1db6256429a85b507220dc46068361049228440168a6f10e61d842fe80f70bea113424c875f00961bf446743018a6a018c59a8ac3038605ec0ce842305e21cac39486b30d621bf401140638bfa17ec3ad872920023834298806285bf26244c28c0d031628444ac837106021d944c3806d12e6109422b830f0a360b7c0ad868088af28444c2895906e230343b28987084a073c16f44258bee16f41c742df8722261400e8617142225643b2898706e22fc472088651b3607143df8e491a82109416f8b26884b0e444c2801d0c2e062c508895906021d944c3806d12e60dc45f88e4110ca366c0e287bf1c92350416f897f178e21cc1cf828d052601ec1cdc779065b06942ce42df90ca17f416f43018722007430b8a1112b221942db830f0386350430a85fd0eca0c044c3430f87220d7c0c58a1106c20c344ac886508460f9c3b28987153e38e4180cd9b17e20b7e3c6897e833f1d94508418b875226141c8819f1db6062c4bf801d0c2e21944ac898514222a1c16f85e502ea17d216fc97f003a185c4c28c0d10ca2564508817512f2010c6468ec310e5067e1c8871d141e261c1d4895914222c5c439806d0e9e1d344b985b70b7a1a6c74f81a5003205841cd85030d29062e5d88986803b00744bf412b87b60b7a00ec01d130a067c76d85b514221bd40958391178230341b0805114220d7c2c48145015a063c2744145822207342ec81450c0a0702095c48910ca18c430e8c2d150e0f1c5ac810f0c5e25e2087c6f50cba1d1459e85470a9214342fe8606803b26140cf8edb181a16d41b08051142200740e681cf0b1225fc37a80ad072230b430e812b031610f432e8475021e12aa0c5c19f130a303476d8a11003a07340e7897f0b6a1bd40568c2d0722062c180897883172614606897f033e3b6c508801d039a073c2da86f5015a0e4430e886512b2062c31f8e850b9e0cb40fc878305fb14642af410f821e0c3a095c19f130a30341b08edb142200740e681cf12fe16d437a80ad07221624028848305fa12ac51e85170b0604ac73485f50b4a062c2db859c85fb067c4c28c0d1db6284400e81cd039e25fc2da86f5015a30b41c8843d05fa0c0607b8d091d090bf65088985181a00740e785b512fe067c76d81cd0dea02b417e807b053e13fc1c8861d091221942fa8471031613e42128d030cb90bf6241809f072230342c4836100a214e446a84ab0bea2b7c27b85a50ef21672056cc0d0b120d840288a1106be19ac1d38d7d015a11d400a8301158e09c200ec19f05fa30b44228985181a0d840288a1106be16246008147003a10dc1268b99094a0f9c22b443795f610da22bc985033e3b6c2da8c0d10aa284200ec35f130a30341b080510b12051c5088c01033e0bf461688451db616d422b807b094a0f9c00e885581ee00b4439401d803a11c222bc46308ae2bec018484585fa26146068a1106c219e40cf8edb0b6a0e44028835f12fe30b476f8ab50bc611d441ac589028e2f3400c8adf147a12aa17ec985181a28441b0819f1db616d4028835f0cd602444bf813b0dea0bc439485290b123004258811105f91e3e26586908e3f1bd439241e986be0d845088c0d00a219ac048813a833f26146068361033e15a44ac835f142207a436b869b0aa907a62b4865905d619b402c8051061a09cc0f4873d0eca14f44c38ed100f622d40e78423078a2d9c4b9419f94220d844c28c0d06be19b402c8051061a09cc0f489591c2a213c0cf42eb80b219b418682eb0275067e0cf805900a20c34336827303d222d44c3839f00da25ca282c66d061a027c09d419f8e3a237a0c5c61d181a16241b08051091221944ac878f19ee20d40cf861b0a521414299884501c60cb40c580690c7e1c7c404844708f62aca422c561087a12ac65885b4833f30341af81c3033e051c068855d0a8e16d46768607156920d659e89889063056c00c482d8cd6192a414c887140d207632b83a08d430d5c3504811820616ba38cc05504e11b6e0b380ca8d4701241b382588d3f0fcc170451386c624da268c5f30b5d0c261848a0a827b116c16f81cf02790c2634f86a30e3227ac4fe869b13ea40a44088f4f103a1dac0dfc76d037e17cc5e341bf8cd22e54184815b020606fc325853709ee1672184c6690b5e164c2f185e1037e134441a807b0a260c2436d481d8d361c644f586a30d3e40a44088f4f13fa27d440e83c70eca1d642f685e30bc201ec10b890d0cc21de4144882707ce3132413c2b70c9a194c0b081030b5219ac21a8fa70029207638c89eb0d3e40a44fe89d113ea3d3c0de896d1412261435586ad111a39840e28c4d15e62ea41f982fe902327f44fa8a9313a1203e3b28a088fdb31344fe469f8d461c644f589fd0d3626bc3f68a090d3e203c4cd89f5102219a48138952902327d4504881112a630ac4168c3906be3f744c248118732)) (q (ReplayFast.packedGroup 6 0x1d2c53085d3055e1282195c8610d7606dc0b683b312b6067e34886cb034a01ea035c01d06ca21844b88a11033e01ac1c889671a3e1c243b2896f05bf1d343a78ba90d76174c3c6406b833e0d8400e836512e201ac3348d1e80d701ac0cf801d06ca284416f8ae311c21d9a16fc0ad00d6000c3fc8361172a03bc00e836514221d944b7874f0b6e209215fc7f9172a20420cfc06b003a0d944b880031422287c4ad819f12de0f1c3ac81f3978217720cfc01d06ca0d844b88a1f12b6218400182490e8e1d343a7875f0eba2ea42db84fb0ba60fcc2f985fb0c160b8403188530b5e25ac439818b82c2140c052412d8bc23c12035c06b003a3b6c1b0836512e239641248ddd17520bb404688070fc6259c68f875f0f420d2c058406b803a0d94035819f12dd01ae42d85f4800f1d745978612800704b41b0801d06ca25c450880ad00d61d944b7886100060e441af830d057e185c34d8117049210943a5874d1c821dc42db85d30bea062c21e844103e61fec4398e45055e1a2c0eb80070f2e11f20f9c0f90ae1062e31d86410c460abc345412d942202b4035876514121a6c09687710be904b65088361015a01ac2da81f306be000c18682bf003a04b436487fb039e03e40c587610be617dc2ef859d06a615ca096c12d00060e4434d8c0b10e507ce50880ad00d61d94504869b0ee2161c4e8412d86be28441b080ad000601ac00e896d061a0e443b28a090d3616d409681f30ff630f43bb41f380ee073c0c58760825b000c1af8361015a01ac508830d057e3aac39987350e5a16d421e85f30bee04b405982df0ff6177c2ce412d8b0e160c46481f31cd201ec0968dd8857f01443368e6f057e09ca16fc0ad00d60cac5048003187a25b416f83908657236c64640ad803a3034289896c80d7000c03580ad07221a6c508832b0e7e1d9c1b880f71d5618ea1b8c0ad00d6270450185b50d3613f457f432b8ece2844056800300d6270400e896d06220e4434d8745187a03dc2fa8eab149233a2035c5b5015a280c4b6800307220074195806b10e630f479c8c790d3603ac4e8858b0bba2b3a075c88d0a92151c4fa82c91d0a18f46c281f908722b62035ca1106c200740018391015a0cac4b6835f144601ac33c85f506e2178c075437186220d8e2a28c5513e903ae33c81cf00a203ac2c4827b106a2d442be85ae86572824244896d111a1a6c6cd874d0ee239045f88069065620045af42df8d361dda056c003003a0d945d28edb015a21cc00e836512e2000c1c8802d06962abc4b340ad815a0d8400e836500060e445088a2300d6073c33c85f505be0d8c2f180eb12b50d8e4b8801d1a3e287a16fc9710b4a259a075c15b10ae065407584c5003102b61af8a1106c2092400e836510c2000c08b897107223b6c30b80ad0d362bfc571806b060214d45d487610f2a03dc3c285f50096113424c40ad8c2e00741b2886106c225c40018edb07221a6c124896f0a6a2bfc39586fd16ba174c2e8870705561d32001cc6f000600741b183651085000e1b080030bea02b40548616815b02b4439801d06c60dac1b283db12e21b5c4b78ab902da1a6c16f40ad800617d41b18c0d0d360d8450886c50da23b6c33c8aff0c2d000e1b88361015a185c3358002815b0d8c00e836512e20d7c5088c0d07ce0fb44ad80ad1572073c1e284ea87b70d8c056c69b15fe3b6a001c01d06c60d941b08551181a000c508835f028e07340e780ad12cd0dc600e836306ca0dc20a3c58900a209ec1ed8147002a10dc0c7809086e31d7c4b84363800600741b08a1106be25b41b183710dae2ae450489370906195c24ac06d1335120e0e7830d0d362eca1b8c3710ecd11c657f89c086e316d43668873003a13f4501875306e10f6e088827a86e332fc3ae8495133509ee2c48c0083d301443358b42800709ec34d801d06c228442da8003140625b41b1893703d2270433587670d9a13f404fc051013e120c2c4813b09620bc4294872683d309ec0f486cd0ecd07a613d8003003a25b41b185b514220d7c27e8767140614d449b8a67039e1d7c370869b03160bc4393400384f61a6c00e83651db6000c30b87670d9a2b8c57f4003800600741b28c0d0d3628441b086790bea07a4366877112dd07a66068a110006073c13d8edb003a0d942da869b0dce0f6c0f482f10e3e259a001c27b1db600741b285b514ce1b444b788730006259a187c4cb0b3909ee34d86d715721b6436285b510e605b41b08a11061a007413d836506d625bc16fc86112ce309401a874d1aea2a5c5d482a5094109ee1af896d06c624dc0e78f2903170f9c1f684231d3e266a00ec98912fe00741878361031609ec4c1866914220c3416f86eb0e7a14fc37f869110e50b7e4c282df06c2062c13d8983142230341af8371170211c21b8c75f130a303450881cd003a185c16f898712b20dc42528015058a01b45f886090bfa1d72252c97f061e007430b898505be261c13d898312b20dc45e0806d17e21d740d5860905aa2c2443987110f1d11c618684230752261c4ac806d0e9e25cc2db851b1d3e11a4646430f84f6260c0c5898505be2844606869b130e14042aa42df84f6237c508427b861e16d43b0818b142225644c28371003a185c187871d0b6a09ec4c3802d10e62a4429a8c0d06c217cc07b85f508e216dc2f185e10c36) (ReplayFast.packedGroup 6 0x2e6c2844219843226ca1eec3fb0c3108661ee85f7044218bc74c8585010e2a441f38d49043213bc1b6442f801210bc2d143dd8442021c2ee838909de161412683dd0ad913be2c587390ada3a6407c810889d7056c1d043898bba1db43638759079e3a62110c9b307120884255c5f718410e2604382210bba0afc130c5f3184108864d989af09de1db436384ab04c2161c2fb875d0dd62f543b0822107ce1d5c10c4261810e13bc3b686c70e3a19dc255874709d61d843ae8c4b07ce1bac13b83a91d321d5c26a8261016a28447c9895d134e249c5b28975062236241c48201087a06dc378864f0c7513be6a484eb8bee12ae4d980870bba0afc302877909d61774149876d09561b1c0d28e9c89d7021c2ee82bf0be6352220dca6d1e090afe20d85af0b3a161c15f446395220f9c10c43cf834a062c00c418f8ad6118c0c782d3079d10ce0ad8a66885b0d4c34b441b885a16721f2c56b0b7611a43218e9c879f3a6420d8dab0eb10db62b6818f85a60f940c783cf1d1a0db21f2c79b10ae01d41b643dd85a60e0a1e4c8a5099d0afe16982be82d305a452b4087810e0f3421983c9010e36bc1e68b010bca069478b859c8793021c1e684ea813b02742b64383803233142d741098eda1b743ac409d83721dd42b5408787062e641f285e50bce17743b6810901f610cc3cc828d0792021c04e8167099e12aa084c38307ca1db41ee85dd021210ca275cb011f290f961c185dd07ca17dc4d9412982522ac21c1c3830eb21b1c3b6438387be269c4d587590c3e1a6c31d843d07050eb62f987d287070eb42b8436f8cde0b8c13641098d8e0dbc3ab8b9905ae2d2c08483828957140c73d44a380aa19bc13943ad81fa1b743b641718eca1a6c2028bc10bba1d64782817107522a1c4cb89e708d2128a0b8c9fb030a1ac435988850d361d6478283a9132e2da46ee8313075a131c0fc84a90fae05c47ff43ad86260ccc1d68783162633c46ee82e08673194c0f8833888371b9420d443793fa2d3c4fa441b80f62e642b6818f0eb10e4620d85f70721106e33b87f68723280c50585e1165617cc2ce84ef1e0a266c65f898486c30f5c7434185952217743b68185150e1d843af85f30b3a06942024185830a1d821aec019149a0e8a175c5dd0eb21e6c369815b1062147432b8cde830b2a442f98184857f0d4c2b841858bba1d642d7859d14fa1e6c64284c5030a137a13dc3030ee1070634486850e0a12e2088cea3012902b60d2869680d70294510401d82520bb41ae87b10215000e0358a1106c202b4001827b05d60afc4fa8765141216d44b6888d003a04440e0866907222bcc7208bf103be2ea417f8d9b0389105e262869088272acc5d6847508ee0d5c05a84c5142a10ea0e6ca09111a2fbc2fb8e4115e6289c5d482d901890706186814081df19a407741118eca282437585030e2201b40e681111336195c20981c102c217dc20b44138be6105a15fc06b12da0afc4cd806d04f62844035880e857f01ac13d8a11101e16d403589f504f60c24439896d00060d8420989eb0cd2104c4f58bb7178e17cc3a585b70b9a0afc4e844138c4a1dda175c361142209ec186806b12da000c056835f0cda0bac02c813b122a1cf4171823f116a1d94282853d1412051c70a806d073f0e7c4cd41478cda19642b4807b039e051a04fc09f028d09ee13d876686c70694817427b9422000c20d8a870eb201ac50880ad04f616d42ee85f7140603dc685427b8b6a17d425583911422106c0358361015a10dc0288a03003a25b4188835f06c6178c03d830704f627d419086f50826379450f899a8963229424144ab9422106c5438361015a000c21b835f0cb201ec0e78759032215e220dc4ab142201dc1b080ad000610dc1af862f04f6106c3ac432185c60c8213dc58900a22ab413d44ab80d60d840018437003a25b418885e50bc213dc2fa854513ea315441689ea894b32fc4cd4483851a3d4432b85a9182110de2da876700d62704501800313ea10dc4cd8f050a6a1bd41b082490b6e2cd4031875e88831bd433b830915fd10e62e785cb077a0a3c3f5443780d627d465a801c87b7172c301856087a72eb432f865d046e1df21ddcbad0efa198a1b2ce590eba14543af434b8dfa234a195ce591752234c3ae42c39cb22ea43ae86fb093d03be3fc8b9501de0f4a035c06b003a0d944b8896706563b6c68f82c30722364c1b28aaf156a3ad465a834b00c20eec3b187e50a1a17f417042c386561d9c21b887305860f6c03d801d06ca25c41958d1f00d60ea46428bc10bc50f6e00e836512e20cac68f896708720f6c4394439803a0d944b8832b1db6347c4b3806b075221845d68cb503be1d7c4ad83e706960fd45df865f0cc60f0c176862708ea0dfc05a845f098610ea161c361003a0d944b8832b1a3e01ac1d4800314220c1c10b82c3086e21cc1468a1f12b510de00e836512e20cac68f83db12cd0cae00e836512e2259c195887310860f6e1ed8f3e86570d8400e836512e201ac0568a110e3a000c08b867706560e44334876512de10945798ba903be0dc42fa87f917a62e5407784690a6e177c4124371858220dc17085cd0ee20acc0b586bd18e6127c73c432b803a0d944b8806b015a28444308003022e1d944b784250c662dec5798ba905c20dc419586eb1cee0f6e1a5875e86e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2b540808a21082219bc45a8270810301bc0b2809302ea17842f1807b14462a1c183820908e616dc02a84b109a2168c05a866f16b212ac00185fd0b4a02044c1897d12f225644bf8cf10a09020650f8e530dd6089c040826c8b4b000c4c9899912b62c3c4b9898f131a26547758e590ef9168e2628d16815f02bc2c944d18e462ffa0bac06f02ca024c25884ab0b1a02cc2f98723012e264c4cc895b131e05d44c640b38b3a16bc0598a5c8963106c03785e30bc2288c03d828d0961106e03783c70eb21e6c41884cb0d1a195c6f24093812606bc0b3c86b1521024e0b38caf126a024c494416792d6024c4af4165883617740b381650b3216142b68fed05a613422ccc06f0c5e0262231c5f71ed9106e0b382eb8bee3fb20b3c06f078e0bac1ba80c704c604d443f8ad51732106c3e1809b012a30e40b3840508af2ee42ce42eb82ca0bac1c985dd031f16140c7856c85d701bc1e384630bba0bac22b879a88c705941b6c06f078e1614231836c82cb01bc021816485bb260c4cc83ed030905960b282dd0b323db42f985f70bba0afa2ccc5990b6e177463c8d7f13791666782869b107a12f659585f30bee0afa16ec4ab13d2260c4fd896b126a26fc78a871709b206141f383ed13320b742db85dd19da17dc17f8b651916071216ec06f078e3c1434d8c0b087a22842b8416582ca092416e8f6d095a06142fb8063190617741d642dd80de0dd41eb8263026a21fc5cc87c30136061c04a8c391e0a059c34d84050a1212f20b2c06f06ea0f5c4c1818507ce0fb44cc81351bc22a640b282dd1c991656498892f124237dc4914581997e2562289c513139115f629c896a8af301bc2b9c3d71cfd15a64c189fb0aab27cc59889508a7f273c29dc9cb10d62a0a29cc96912b232fc4ad4531929e32fc49f452992ce25643c58d1f0cbe2a0c59e81ab09dd14762268cef0f3a036c32745178e8e036c7008333055e0ef2289c9cd12c206bc77d4511939a21ac01643ad96560eb46c24509965600b42f983e70b3a0ae453644c9800a40544c98b3f16e9102605c8cf7081112761f8839688530e5c1e6c5f9033618521cbc7af05fe042c29d438d867229a4179433d908e12743a2432982960e5c19a42f7879a215c105833c8447272c4a38f3d04462cda0dfc5b9002d01be4d982f70eda06fc33b871d00de268c26480178bee151471c85c9002e156c2cd82d90bfe10a444f42f780de1db40df83290a220bdc363898b185619a45ca8a25153a192c553821708b614dc0ac8c1d0a110bde36382f70cce23640d28fa51aee33441c64329865226ba288c76d037e1b1c28981bf0eda1b1c0c585110a2e3d6455045179d320e8c146838d0eb11446363818b1d32142414683a4869b17cc1a642cd8a220b32289c5e1079d14261a685af071b178c03d4329936601bc1948a1109560e345808b591346269c4ba895d131626a430e835518c62c4c57985e8871b01bc1948a11095606fc3b689a3134e25d44ae89a906220e341f983f50a0b18745798eeb0e8a140629082fe89f717cc2fe85af0b2a38ba1c6c6c70ebe1d8437585f3082e2f5440885e3033d0ca60df876d00de0ca44d18b0110da269c4ba898b1352187418c81df0ec21d142fd85fd0a8e15242f4801d1d4e394a1c4c35b03ee298a194c6c703160f346cc83a50bc617847cf41bf837e26ba00bc5cb002d06fe4d98b87037d02e62a280b8837f06fc4d5427d9f36253a0dfc1bf0c4a26a20dfc9b30eda09f436b83291a9225d44ae89a91efa0c445808745037e0a5c4a1432984fa1db436b897513522cc4554894284fb09f44d942f387121c5c30f8eeb0a321d1418b86ed0abe0ca478041fd8c3e1aa40fe40b98aba02e46a7420d8c2638e4106427d84fa35220fec1fd0c7909f62fb806f0bf617f45c7886d134626ac4d389a90dfe197479f8f7d05aa0bcc27787910f3e0e3413e85210e8913be2f48f8087132c2c1c4434d8bc20cb2161c175155e18742fe85fb0ebe043c1a682d506261e42014ccaf05861852013c02b004e00a4711886089572a34430445996062b646c2444f98f225a21fdc2ff09ce14845ee43898e2e06da19cc5450b8a2ef215ec9cd0c3e2722150c8bd132900ee0d5803a8517266444489831b520c645b685e90e89098617f82e1038a1e0c2278e8483c7078c11c41699dd605a2110c545198107ae0f5870c843313d43a241b5939e27ec4f4861f036907be22b8a6683b318f4531808e836b06d43a2808f14c60ca467741b58c7a08040fc81b502d226f457389cc82d32cac01686ef1c9e06ac0b441b59d22273a091c977130626042c0897881973bb45cc80878d9a1d641d48e9908d215c4068833880df26cc03784ab00de262c4d9808712ba28440028313019617743b686d70cd21d641d48c87066101be065876d0dae01bc56e89a080df032c3b689a90dae26cc043812317822a445e486eb07ce26ac61f82771d3211a40378bf28247032c3b689a90dae26cc043895d10da28442ee83890eb226ac7be8e9915e62c245e3862d05aa06ac23482ed08ee06d2069c0d3020e048a0dac2a102ab0c540ec41298b7e370a084c311108e1d142a686070251032e4d982190956032c10c8260819708842ee824d08b216142b68219013a18bc2d78f6f01961c540aa81b5051604242c18e5d057a11d437581ef044e) (q (ReplayFast.packedGroup 6 0x331c248802482c712c476f84b1070a004c0378081035e031c03040b98ef20302040c5f70171018607b806e802702040098061095a15a400980611eda37742fb8163130225cc0168459101a131a0b1c01300c202047b685fd0bee377472c82c1102611640f2406180260204030898312a202864cc831907da3e6c4f94061802601844be808f93260fb454189e480c30204009816312e6023c4bc8ddd162633c4176880705fe248c49f886512fe1bd430e8a83155e0e2466680610a42037c254408f8102004c047806f07ae3fb42f985f70bba02820b1c081002607b461b8f931fda17f42fd853f02c633c465a8e5318fa0c641f68a1f07720bfc4a68229020e148410c40b98b722ea419587b7017107b60408013011e06141f6806f07ae3fb42f983cb0bee02863ac879b0b3a13142a9408f986e2d64615899310d2256c4b98941124a2cfc0508b411bba3964170820d05fd004e040808f0ad2004c047806f042a25f40f68980842b023c040821513ce0a2e4a58f3b13c90856009808f00de02040f681e483fb15142dc82da83db00b437783e7102e295a0f2c405171e389a0c7c94f16561bbc6c28b030d3a37742fb8aff03c9004e0478385010230dc03787470702004c44489e913f625444b58f0d18d607fc35340138102023c009897d023f26045cb8958802702040478385186e01bc08f8513095605442fe85fb0026338c4f3892f12ca252c3af80e11d5e0fcc58883fa8027004c57188c112d2364449e8aed1cb21a0c31e868503fa07dc26b401382d2253c0098932823f02040478c37023e338c4f38bc10bba063c25e411f830a0f9c03783c7004e047c2ee8759075a1a6c201835d129e25a466382d31639047e1fa83f30bee113c6ae8bc116560cac18882e11056253c00881ed07fd023e047811f042a17dc13042158102047c1b28081023e30dc7c9821512fa25e44ac8923127e03840088ad30e8213c46e04215811e020461b8f93070a1d1c10a836d1af624bc4b2894b1ade2cec4f282af052e0a2a1b6c215010230dc1b68921123e07fc55b859486db085404780810bf630dc7c98e5906da004c294436d811e02042fe8c371f2624f4188850512990856040811f128e35544e58803166d047e04785f702c9023e040811f011e098410a836593d2260c4a889cf12d6004c49a426180de0f1c20d85e30bc201ec1468799074a103c48e4215823e020410a8c3712fa25e44ac8923127e03840ff8c91002236f45a08e230e82150c37642158102047c61b826104290d2e4f286f51e110c3e68f8b3712cd0a2e21c8ae884c330dc7c98b3d1bba14a44a689e503fe21ec49842159c5a3e4c4e48961128e24ac777831116822db46ee82150655023e040811f0cee0e14625876107ce0a2c0478261139d0a2e0378a210f3204040c34261986e357416c87611f26023c4e4897912c2251c4958eef06560fd41888b41042b0b84106c4f507fd047e08f81658bba106a08fc06f018e0db40214085880a3cb2040c08502ca047c04089e91306273c49a899907da0dac2fd89f30c3a0a2a040c081010a047c0b285f70912092442885fd0bf6085429d816319e20bb453a820d196a147a10ac5fb0bfa214429f816319e20bb414d8a750f76006c106c97d12fe1bd430e8e7703c6043a00dccb51ca631f418c83ed0035058e428899312e624944ca86f51d6a39dc03085e901be098208fcfed010b01bc042837502ca024c56a810114420f9c54884b0810b05942558085023e3db4256857d0bfa17ec0da830f1eda17dc2028b8f042a287c106816312fd06d628889ce823f02140b284ab00de0e140d781b50bfa17ec08f830f800627a44c189fb12d624d430f831101c21d1426c8dbd0a01047e0b28085070a01bc0d781b50bf60204244811f061e2b8c4b2896912b2371422c880d06c90c3e0b28003010a0e1403781af036a020424484ab080a2e3c10681691af60bae08789e482d31a7438b8168841b279c16189f0836b12ac001815113d2260c4fd896b126a0c4460380e111f2028459d8c910eba0abc38284e282a312ac00187471656260449989690622301c47c8b3b19220abc21c8780823f023c2fb85b916560b6425b820c810b059400184ab023e2d641758677036a17cc2fe85fb0a7e08541368cf10a52021414d8cdb02921eec2d7876902a109b600184ab13d2260c4b589f309b21412042c00309562d6410a85fb0bfa33c4294808d0fb6021444782c3143e25fa042c75b0dea02141ca89e507563bac1404215932626644ad89950dea0b0a0dac11f1fd905d61578438823f19dc0b2806f070a06bc04784b081830c3c2d781610029023e2dc85f71c72005c05c875d0f6e0d2a040c16500de1634040808f06ea024c7b685f30bee02cc2f185e100f60c1c10a84a2812701bc1eb811f0f822b52047c1650102023c2568123080a14fc7968a1f1d29023e037816501260204255858d00aa0e140d7808f0bc6178403d830714fa0f9c6f2884f06dd023e20a80b3018217cc047817513d224d40da8c910f9505d65958b3513ce13c449940c1818205d41d686ef1b9905d64f4861f1d2103064f389bd0896218a040c26d02ea01bc040837502ca163402a866f08e6178c2f0864500f603045684473816617cc7f642f79326263c573898c84db0bac0bac06f01020dd40b2805505ee) (ReplayFast.packedGroup 6 0x25fc4c0893f0a8e04fc79f41ed8c6207b44998cbb126107b60708ae90ac20f6c2a384531cb2230a0f2c22312f102be09185e10ea601bc33a80af0a8222b43258de51f4a2b6c40c865682a32cac0a889cc82ef012c0028c2b00de004c366811f02ee1f142f081d9128224944ad89730b6e3dec15086f50462197c39f8ae883b3120c26585ea82ef321420d83a9165904ae64281f10b6e392c67f411f800a012c61585f70eba3b7c0408d54800b004c1ef812b009630dc009840502ee1774552811f165617cc0918e1b000a16020bbc3930257004c366806f00862a9423383b70c5e22742ee85e7056239f41e4404b802615e402540f78ea607ba069c12b1909012e009804b0bda034c1c980f70be605a40bb857c82d3048c0b482170f8905de02580d301ee17cc0018393080a004c0bb81f1042e1f140918b590a222cec4918a1f124905de02580d301ee17cc0018393095617b42028249002605a45ac8a7d00c614cc29a81710cd6193434d8a670e4a05b4165870705522d5a0b8c9bb12ee32d44c6416980de02bc33581230ea61f142f08b95060e2434123882702c7103c723412380de0f1c2d784330eb102be2c680b30ea61784329846b1f4a10d405740f781ee01ba069c04b080a000c1248013116e12ac0c2811f165637742fe80630a6a183c4dd895f12ee24a40698b4f0622181c2188634823f01bc4b481711a1d03de7b68c1902a206ba025c013011e012c07b81f1042e00a2025c95912c2347c50f804a8053000c0148b5906223b7c258402980260cc419a83a902fa32142db87c5178217dc76f80291aa903de009808f0d9a33fc54e866b0b1a3e9481786910dd614942918bc1015f02bc2c1408f80de22dc021404b810212c44ad40279a8e03b410f80790d2e16cc26240258dd62f0200dc06f07ae03f42ee879a8027004c08b8025003622244f4898313320fb43b085fd0bf60b744e789f3003b0c6430e884b0e8a21bc2a3801c8037006c4be8025011d006e012801300de009c01c801b0096048c2888e95197e32d44f8404b8036004c0128f6d0bee027200dc06f0026009c01c8025022e006c07b8ddd023e21944b9897912ee33c4589844d0a6a0bfc17084990f0a012c5e8825109f2341a08fc025004e01bc009803901ee377400d811706d22ea472c82e10f0a012c0b18cb50a7629fc4dd401b80de004c0138039004a045c07b8ddd003621944b9897912ee33c4589844d0a6a0bfc17084990f0a012c5e884f917d6158430d81770f05006e03780391bba045c08f8ba91cb2006c17f839d0b6e05a40dac3ed0772287a0b4c869131e26346838a4103ee148200dcddd1752396417f82e105da1edc3c28a750036012c0b1c98f14fe263207bc36100dd009e012801300062d6401380f71eda17dc04e81b50a7213241248163130225cc66d82f2813b17742c3809c81ef0094001802701ee05a44b9895912f2336c6788b131bba3bac27383ab04022da20b4c0f70026045c012800316b2009c3a3816918563e247bd894112b6362455b8e0118b22f74038c7450a3a01c20b4c02500062d6407b811f0492058e0138ddd1cb22db417082ff05da1f943db8a750036256c106898e823f17dc5488bcb010221aa07bc06100250096009806f004a27a407b89fb0c3e047c01c8d8f163e26fc0f88a63139d047e01280f7130601bc1e38013000625ac188811f139e2ea4136411f92d627ec4f4811f0bba1d6434d8a950bba323208fc9e90bee0c4430f8889022e1d743828c9b0e8a15345d4849d0b0e07e45a440f7804a27a4009806f01ee00e41bb80c71b1e26fc4e78ad503e211340688db714c503de0128013096219dc03780f7037e273a012c06f078e004c0b1802519c6047c01c8377137214d457f87290d361d7c1788d9907ce108c2db8bfa823f058c01289e712fa35ec14589e719c601bc1248bc1023e06bc3af8b2b02d2063e29a806282d321f45c782ea823f01bc4f383c70bba14243ac402582c6004c08b806f02d2009401c83771b1e2c7c56a81f101a22dd44de89cd03ca298a012c38500de000c0128513031e07b408f418f8006113c040838d130100960018027070a15440c781d90bba0eb44c089691bba00920ecc003089e35746868025130105a60b1801300de0dec0b480391b1e2c7c56a81f1035e03445ba89bd03b2079639f8cee82d3058c03783850026000c013839303ca06bc10c898102d2256210cc38500de009c1c981e5035e07b60138ddd1cb22ea417082c105fe1f94409820d08b225a20f2c06f06f609241e381170bba06143ac83ad07ce0c04201835d137a162c15c810c82c7004c0b181ed03ca25f40b1894b06d221f41c28013022e35ec4b2821902ca27244f2834b0dea3bc45d682310e7e189c1f983f507862f7424e82e10fca145a10cc38500c202044e441e58026058c0f281ed000507960b18385002607b401381e512b208640b2897912fe1bd41618b3c843301bc2fb8a9105b203dc4bc85b90c9107b60378b8d1b1e288c6a38de1114a195a0f2c01302c60e1408b81ed02ca079210ac30f127907960138ddd1cb22ea40f282e105fe14a43f2820d86223bac2908bdd0e8a145c27a41e5804e07920f6c027070a045c6ae808100c207964a38961004b39643a383111e2a07fc00882e11b1205f43f283bd05561e0c033825b0e56))) (q (ReplayFast.packedGroup 6 0x225400989d5007a03842788dc68027001400b85dd002601bc3178a850079005e002893b12e2000c4c48caf13aa00141888a0713de22540378013091218bc4fc803d150e187434d87590b6e0f340cc81088027010c037400580260014012806f0072005c0168569008e018c03783d70cea10140b88aff0d361d64326821b0f89018e037837719721b84096404780de0ddc1eb84631092363c65c87c315aa026c03b86da805b01bc01283d71cfe004a00bc00500de009401c837707ae045c0098677190a0f7c2db80170f8a086c1a040178bee38e477e82d90c2a353c0b780170332127a012c02d002600140408085139e260c4b589fb00062ea401284d9022e02dc02385b70f8a1d4c67685551112085c67989f30bd23c3a023c9831752045c782804714ce33b40b6849f0c2a17cc091404792d6260c1888889000601bc3a38385078e3c1453381cf02b60654068872f02ea0cd2016c0471856021436a80d70102011c6158085004a001406985b70f8a0a7c00184ab01ee07940168959127a3cec4b3402d9c723774016811700c633dc09e812b0c922c944bf412b9bba39641cb844501c62f74588852080c700b4595893f128e018c72c844517ba25342f48a3081ef000c2558489130225a44a789cd19ee03dc2fe85fb080a389c4f88627046217bc05840f78622184c30a8c0703362e8422240d380de0f1c0408047185602140018025000a004c3a38f0514ce034c0b681cf02b622144c08969129e27340ca831101a20ccc19a8b1103f610e41de8cf70aba1bcc3f440d78102011c61580850006001408b84ab01ae3dec5ac9015128225cc4c6895b1bba2ea411686ef005a3abc29a82ff09f204f206bc081008e02140128005022e004c06b85b70f8a17843a9854101ee17cc2fe85fb025600b41f385ed0cea37b43268243115a0aec12e82ef02c216a40818015090a149a09ecc750c36192424f8311174104ae001898112d2253c4e68c83062231d430d8ba1093d03de5958dac81af01bc1e38003010212ac0238c2b010a009400280130e8e3c1434d8a6701a605b40e7815b130225a44a789cd137a320c6878195062231d439586fb01a20bd41998b110872139c2fe8b34808f02140408025000a004c03780470cb21f1406b8f6d0be616242d7859d179a28f427483a703d1035e012800500de004c02386590f8a0144335837b010a000c1e38f0514ce073c0ad8091032a0344069898112d22aec0f8827304de10445e1841c808f092404280471eda05c40c78a7c808f000c04084ab00de00141bd8085004a004c0d780d70b6e1f142f185e10ea6085c18381b30bda1984171828904d2011c095896919ee03da095cb2b005a17cc1f3882681ef10144c089bd190627c41888b350e52125c5d685fd17b21df206bc06f010206bc1e38385000612ac1248085004a001400987471e0a1a6c53380d302da073c0ad898112d226f4641819506222bfc39580d106661bf41558707087211242b040d3965617cc07b40858006009400281170026028404280b79332260c1f68bcb0bfa0ee47964085802600940508b5900060204002808518563dec4a0895b10d225cc05b8489019632142db8cf705421bd41188b37147e198c31383f51bba181a065c06f07522a1c1988465081902de050867514490286366806f08361f142f081d8810b01bc1bd80a10cb219ac04240af8f8a3212050c4b100de1b3451281710a6a02740258c850f8a085c18382092012399a04ec04704ca30d424c4081804a004c0148005013a00c62ee858707c900a62ee806f011e32145438469034a0112012c0250052273c01889fb0b7215142fb896b1112260c5e583111c7211f464d8408806300a401289cf0b7219dc00b4029804a00a461585f7167a25fc04089ca80530e4c00986cd00de001401486590cd601445ca864b027a116c01840298bee004c36680250eba1bac3488fa519fe1ba40f880291a3d0096050896b015e294c00980251e3102be009808f072502861c980a1002601bc3668bc115221bac3ad83e70d2622b467f846908ce2a1c64282770b6e30ac78e40a18bee004c04780a9000a045c3ae86fd0df636745618b350ec206740bd849e810b1f14069404b80de2a1c1ec8419015a069406b81d504d100160098005130624d402589cf014202bc4b580b702a2021205bc06f07ae07f423140af93f62ea44e78889002618c457b887b09b202bc2028a1e815f0abc0708caf0e8e10e45748cf719da158439f854705c20bb416087e5105e0dfc40983bd03b62b6403286c30d1102860258005130624d44e7801300de19dc035896b07ae15e464289510b6e005c13080a080d7038457b887b075204aa025c005002601bc16e8185078e0f9c02585dd0eb213ac533404b926a260c1b58393004b023c1ef896b2032059401280ca800b004c0258c37000a3e4c057806b072605447b685111bba17f420286d514fa33c429884c7143e0b84491897f13021b04757852101be02da0a8c06f07ae024c20783a10202056c2378a670f8a3c12035c06f015e0f5c0098c8500d6047e3e2821b091501ae009806f015e1b342fb8a910eba2cf41f386eb00d63faa057c005009630ac0bb81510bf617f42f9811f002610142f686d5024616dc057848903ca07b44ac896712d2189410a41ed986e3e4c67b81ed0fc2) (q (ReplayFast.packedGroup 6 0xf5c0098021190a047c0218a0b130a17dc025802c8043010c505898513fa00844cd8029197e280a010c0430026274400b8029141600840a4802300c60542011c5b9183d008603783d715321f0c01040138086004c4cd806f0eca282c0118a028027011c00b801300de012c20d82610ea61f142f183771b1e083c0138ad48097005c021806f07ae282c0fe89d0808f010c61e89fd061227ac4c28017141600a450184a500de0f5c31e81f11b1e0d041a381011bc5005e0378017008b010c0098029090d005e3b28016808701bc3b28004807b17ec382875c80632e3c43b402d9796266a009c06f0eca004a014c76500dd00960708ae90b96173c2af887b040215fc03e81070249004e0098005141600a418484fd004a1664002847114050096002802900de004c50584fd06120dd45018aff138201040498024805300145058a0313ea3b6425880259416266c011c9f50dea19fa009c013000a282c00b84fd13fa0c244b68a0300de008c4fa85ed004a2704335802906f60e4432c807b039e027a014c005130a282c50184a5000a282c4e88937195e280c80f8168804b00144fe84411405008e00280131416005c27e8309140602a42384013800a280c4f58a0b002e27f400989d1187a0c244b68985062227d405d80eb1e71004e0028017187a282c4fe896d140626144fa8f390046122401285dd0025009618489fd13ea0b2444684370a9a152c23d8b09100a08d41f84023800a2f242ee8a03203e0afa00bc023000a005c5058a031e8a02842fb8b3d13e9008e002801712a627ac5058a03130a27d437a8b38802f001400b89d1141625b4501898513ea1bd40128bc10142008a012c0051406282c4fa831113d602ec2588023996a266a00bc0051416280c037808f13ea010c37a81f3002701bc3178a87000a27ac1268759087a1a6c7424005800a281c0128957002e01bc00983d71312008c4fc8f3b1402047c6424023800a00944ab898906d2008c50389d5002e18c4009806f0a8a16e4758855b087a27e41188f3b1402304c67f864b03e219d412b825500720bd449d80df023603540908359193a186c18d85330265009600b806f0ae6004a011c01707be004a00bc005140e27bc037801307ae262400b895706d2008c4ea802513f200f430e82310d362cdc3ac87210b6e178412a81f10c720b3a012c005004627544f78989002e255c1b48a070026225403786370a8a16e47588221138a156c0cc8039088e24ec06f80d513f200f475a856f0d6617e43c04023800a01bc00983d7004a17740114025800a27bc4c4801712ae0da45038013112a01bc4fc88dd0c3a3cec1188b3714021bdc02180c7091200e44cf893b0632311464e884708f60fac08385ee802f0014037801307ae005c011806f06ea0f5c7ec87c480471d6434d803c802f004c0378375000a005c4ea824f1d61005e00289ef0026281c037803d0d3a28042cc8042802700145038989002e280401280290046001400b8a011312004c4b88a07112a01bc124837b005a27544fc8829152e28c45d682270062271432c866b00a21f14137827103e20bc46408d88806314d466987ad0f4240043ee87070a322f72016c0230052005c00980050062161c26940298046045c0028017140225c44c48003140e1d1c0168029022a3e32016c311112a27542a28eb10b72036c64d847d07e206642144029800a005c500897113120c440018013140e225405489c513f220a463d8a97169e2eb42c8854d03361df2011c005002e28044c48a07004a00144b8893b002e26240098631140e2254124802313aa2bdc070887b055e27e44148bad07b608143e387cd0a322f7414240238492008c00289711276005c50080031312004c50388950bba02a44e2853513f220a454b8e8f19a640043d6869b0e0e3c1457c899e8047001449d8017140226245038023004b255c79d89f8804700144b88caf13aa262418880171402326c0098a07112a02a44e28535025227e44148c7b1d1e2eb42a686a0802f004c002806f0d9a008c7c680a11e0a16dc00b89d50a8a156c21e8cff008a22b427688a50b66195c6f9401780c2005a011c017022e004c366800512e22624188800300de023c1bd89d50046009432c80cb015d009636680a1000a023c50389c5144a14d404e804b190a16dc3e285e3166a1ba42f98fa515b628542c9889b1c75008e1888a07112a0ce42a28eb10b72156c06d8199079a10f432589f90cd6271429a843f0c361274119849e802f004c3668003000a26244b8806f127601ac4ea8029011e3e341c083c7010e2e642f2828d0bd6229432b84cf09b6296c5da82bb0845004e0028a0713de004c500869d0079004e0028a0713de25c44c48311000622543a38013022e01844ea801712ae30ac0ff801119420cc47008ab701c601c200bc00513de004c03089d5002e281c4b889890622000c44a806f0962267c66d8025138a01444cf8cdb06f60c4450389ef112a16244fc803d1d023ad43588783038a00b40688bf70286008c0e181050b6e0b9430a85150c3500b655d8dbd0c720bf2011c05106f6045c0a184e9020a2c8417285af07d617cc01140258f961d1462c851c802f0014503897113120c44001806113aa151475885b901b60f340cc8117112a0e5c39889f88027001449d8a0713de25c44c483110006) (ReplayFast.packedGroup 6 0x22630e8745133e1c7433b898901120f9c32b835505ca13fc11a80c30e1e2f7c1bf408981120fe41aa82350b420282044c677100e187438e81970112140c3878c3f0cba2eb4218847b0b420d5c20980b50ff613142ef883081030c444c4401180da18740c9885100421544319807316f62fc43d281d7050a01a414781b70bfa220c5d487a914ea201c3ed88130ec22f1c14181a3011e00444b9809d1a5a020411c830315623a142188ceb08f502762a585bd0976167a040c76107ce0282008c7430022020423f408f90a218740c9806d0c6601cc5bd8bf10f4a17f44418ba903ae29d438e874502aa023c04e824903c62ac423b83dc813b00843b083e716b20274050c0291126027e2ed86c9079d02761818dc106f9023e2de838a810307fc58c8a77168210ac1ab405d80c6000430e819310a200842a8897100e62dec040874300ba31cc2e9895b066e1d3c1d480450052215c4ac8b6d05fe0a6c04787c91a5a0924101863f0856153c05a8421012713142f98592811f25643a1893d088608c41ac84310186153a040c97100022144031805d18e6174c4ad83370e9e0ea416d806b80520e840af86570ef20196265859280bb25c430e81930f4a2ea44ac400180c627e4010855112ce019438e80811b3622047208bf1051e01b40e2883b036e1ed402e8d2d10161f5439f827f000203d435288f51c8a07042e083248003366c4408e4117e20a3c03681c5107606dc3da805d1a5a1f3c3ef81d70ffa000411d87f10f5e1d0c39f81370cb61c6c1fb83590186042c2a783bf19da2aac31d81191d3501762fb8bc11ce615342de82d90e1a142c19f814e80031cfc0ff8f0b000232dc6e08d891a0a03d4799805c80cb259c440871d00da39045f88d9b132a07140db883b00ca01ac3a28b8f0c3e193c01480f500fe17ec38d808189b225fa03fc75d18961bac05a84c50d32164c149877880d70c444bf40658bee39cc2de80f50b91018e002871d004215444b789f7141a18740398b7b00c61d0c740807f070a01ac4c38b6d05360b040468d2d10261f6c13f80810cee00a40328e850856153c05e80c306660b941d483e710ae0e8c05a8293098a021e3bc859280cb001430e807316f61d0c5b682c1106e0a6c69687eb0f563a0444886bf00ca1f4427083bd066602f423f800d086239e43098ab3010b04643ad82e48103001450689ff1f0a0a9c2188afc80d700145bd861d00e62f240358ba9130d01fe00289f700c61d0c7408b7b0c3a01cc4ce8b13053602343dd87db130e3f0c7298c7d189a2a4403ec23506a101ae2a5806a80ef00144fb807305da29d4160881313fe3e145e481e11611018e00289f70c3a018c3a2406f80de01c61d98db480df0cec30e80730c661e342548ce480d7001430e889105820bb441b81550e8a3a042d081f904ce2982030c9f91b9e26245f08311046228fc59b81a70662095471e87010ce101662ef80b880a300144f6874d076a1d2c2e985d110fa00f401b8131014e34d2026cbc115221d6c5db85bd0d36001a025c2870029002e0028bb713d900060ff8d0505f2095411e800b0002188c61981c6808f05e430640458bee1dfa021c293017100b62a2833c804f334c0584021804200960028766804700141204021800600844d780050042274401189c1141217344b689eb13ea38445208547008e009a011c02113a200144fa8489141225b44f5802312a619b41868985004a24dc028805906f604ec48a8321047e22d40f88e1514ca0e7a012c9eb01c20094013c005141217343a783b51cc227ac6de8044804718742e68d6103fe03243a18315062e3984376855a80430014011896113a601b44c7802100862842010c02312c2272401389b50e3a008433b89d5134600144e989611b362fc443a8e41038a20ec3ef81d700da263c0d789471dde32dc6828be9009212840aa80f51c720cc43a48b468047000c00280270e3a008c43e89ed1e6225944dc8e61066e1d3c3a58677076a003c4f784491cf238e4676856101c2127c26c897c8047009c011800512de21844b8895f0b9a1dc42268e390d761d3c2b08ced02fa1e344b340278006009c4e484890e3a27544d1800513a625845f88e4110ea366c0e287df03ae29d43c481b700da263c0d789471dde341465b82f9009a09545a0864f0c7e00b400583bf062208f4579878d0bfa1992013c0050e3a012c013887d13da3cc4730874f066e1d2c1da8677001e27bc2728e791c7233b42b080e113ca347424f40278096008e0358d9b004629c4030802680471d043a1802280d700144488a0d13ee18747758b7b00d614143a28e810bfa220c71c851914e6173c0db406b800a018e188898680c31cfc311862100fe0ca2025c00512de1dc4002896f0b9a25c4676874f12ca1aec3528e3910c21c744b38b7b0f1a0b84639816a808f1aec35c8eeb029501162a486ed0ac1008e77587451b3639840114043835e294a016c069036e20041ab84511e3500a60ad87fb0315009e7758d9b1cc23bdc0db85190e8a008e18b86ed081618fa010c00513a60c0c4e482bd1b82251c6ed82a3131d006e2ce84c51021005e00289b0802727544bc8b31139500160378017002601143b2800507be282c01085f7069a228c00d85dd1aee131426f4021802e004c03780450eca001450580c7188e266a009c06f002e)))) (q (q (ReplayFast.packedGroup 6 0x4401b85fb0075009e18680010cd2002401389610142259c4ad85cd009a38e4579884b011a0a6c3ed87bb00f9009e00086c50cee1c74013831300da021404981bf15e62c4c425829b0f7602bc0648c7d143e225c0b9402780021b1433b86690e3a263c0658bd30c9a2e540df843d042e15846fa80e11f4a132c0d2892506f6051a004c0b7001200044b680271856282c4cd89f5014a27f4053896d111a02f44c24027816e282c01389f5111a029c0548985025227f405ecaf317520084030cbf1006a03ca008cbf10021009e24a80a68013002405b400d8bbe01ea004c009185600344b8896712b602944b48c250c4a3be2006c0090aa2000438e80bd13f2020444a89571f1a04844e28bf1004e280431282fb164a2f844c4806106222c540fa80dd18f611dc061800c824b16f40d48bb6804f02045f888950c621c7433b8027176e289c0078be109c213946448105199e124c2f9893b08ea161c2c140bd801230ac05e80d7010a017457980a501f302ec598803a817b000405e80a501f22a3434d8bf102061d343a58af302460ed42e88ba903be031207cc001017a0294318871d151a040c57981231752077c170882f01f22edc5138b051792138435e40f981f2040a091c981097e24fa081cbf113e225fc008c49b006a00440db40f980022fc4579812306222ea40ef82e101f2007c52d8d4307ce3e6c626894e81f30c4400081250ca611a407c81b3185e09143bc829f19c220440db8103056e00d41f3827c824b07c44568d8907520ed40db83a509aa040c0ad8210824700ec4c040a5804e00042fb86c515221d7462583e70dd61b2c052821d185e0f141d041218cce1d4205ec71d10d226544a08bf1097e2bcc4cb86c515ba26344b982311752077c44582ff038a19c429785d10d46097a004c0b70012259c0508971061a00043348959017a257c0268af303be2ea404682c105361f6c40987bb00fa0e140138969184a1894584862d006a11dc25c8afd0d061ab46d2407d92b2259c050895b16b23ecc1f68e5318fa19dc6b2807c81df08d414040bd8152000202dc14d006a0712004c05b010a0204063830d000219a4057831101de0fb406483f507e6048403f812901760354312803d1782197c3a283d3011a0b0400480bd0fb6204c57e8333054a3692077c0ef08ce31343af80bb0dd61b140a040ef97a6313405d405b824a000402d86690252048c23480ef00aa2a3409589f9140227144c48bf106222a5c17d80dd01f22ae45ca812c81bb2edc2de83cd01b904b623084691d3e03e408183a100f6103c5f6412b88c211a402d830d0cd204ac55c804d01f3056c07c412b9d3e0c343348b95009a040c1d2815f07420b8c0b1829881f3177c1c140ef86f6161c29b80f9039e20945b880ee8247000433481231312192c328869b157207c45db85df04a62aea091c125000219a4091805b02520c34000864b0ca21a6c0f8874b0b6e15c406882d3157625fc4c0804d0dfe206a091c587024504a618686690d8a2f4c5ca87f908d2235c74f853702ae0fbc1d08055081e09c2092c001024319a43a8405b80da016c5c88869132a267c4b9899703061d745798bbb006a17f401080f3893606da02dc30d00b619a43628bd30c9a2e543fc846903e214dc03680f3061a267c4b98d89009a0ea42ef8159032a235c412841f0e31016e3348585154a016c0908ab9075e11b44cf807b009a176a091c8c91a3504865b58d36807731345e3803b1611000600080b680671a4425a859a80030004012402180662fe41704011975204c43ae875f0bf61a7a000c001004227ac00889f4800b0014371411f800a163a08dc0050aad04660028d68822b001413540ab800a02aa085c005115d04260028b628203001466c40f7800a207a07ac0051ce103ae002867a81cf001476840e3800a30b206fc0051199036e002829081af00147a340d5800a3e12069c0051f55032e0029012819300147e140c7800a224205dc00513fd02de002876a815f00144c340a7800a2822050c00512dd02760028938812700144e94089800a2812042c00513ed02060028a0c80ff00144e14065800a17c2031c00513d90176002895480a300144ce4011800a282c5048011061227f46a28bb70c3a2d542db8bc70be63b5c2ce401192da00440138005141607344c24027814200a432b84cd00c90046002896d092a2822000c00112ca00444f289e913de22a40028a8313da1d740d5885f10fa2bcc5f8812f1a6a075c70682d5100e009a008c001134e001400089ed13de1c744f2896510fa2fc40088bb7144e2f2400784e116090046002800113de27b44f28af312ca01b44c9802110fa014404f80291d3e215c4be8d7b0022077c5b686270c520bfc1f880b5012601fa028c00513da27bc41c89e706061d742fe80508023001400089ed13ca2594010855112fa35ec602800513da1d1457981df16da0a6c69682ff0f921e9c5f88d350ba21d2c2708011040a2aec05e80e70a9e10c43098e79010a1972008c2970c2500060028767000226a400088511366257400289b117e218740c987a51e2a25d2000c02100c6000402e801110a202040448989011f2f6c11b88668113001430e874503262fc4720806910260a1441f87f50fb6075c3fe81b700da15440448c1b1402303c31e8bb7085611440fc82fb1d59) (q (ReplayFast.packedGroup 6 0x1b43c98066817b02f452f8a7c817b1a3c00040b18002023c0348f930aa218c438e839900c201b4033c04d109631cc5898af305fe0b843db87a70f921f5c5e7805b0fba02a40248c1501d208ac058806707622fd4308874e816301341038cb68153286449f81a106320fb472983951aca03ba036c9451e4a25da01bc003006e01344c78869132a032c3b8874f1c720acc03689991bde19f40be81790aba2b4c30d873f0a6a043a036c04d00022654579871d0732250425f816b05c2077c4b9403780060134434808700022654579808f124a01a44c6803715061d7c3b089990e1617f41cc82e112821f740248973009708c460a4037811e249443489950096266429a8b3d031e01b463a85fd009211e401b408f80020ddc2c3883280db1bd472b404b80022654579871d07322504024897300961b7c11887f280d300042338aa5076e02845b88646808b00042ed81a5037207541a2400380060112030c923017e08d47294019809a213435b88228007013400c800313ca27bc4c9887d12fa223c4e48f3110962ea43c98af30632394c63e86ff0e9e0dc42f481528007006400189f913aa009444a899f131218743b9871d18e6390418c819300d206dc0478745108213cc28c40038032000c4ca897f13960cec2e68c731752390467683190151000e00c861d1502064c001804d023226544c780cb13261c745bd877115e61d3c5aa816b1c720b8200cc04500322144036806113f226244f7895711ba187418c8e4118e6358459b8a3f038a01be287865480c3214403089e512963c944be4061867601844bf80971c8231cc58983191ba617ec062406d8002214408c899512e6267c4a089930e3a077c6b08e4117522bcc3c682e10ba620543a783a902f205f44c58e87124a1be40bf4045818e0214028808100c602bc064861d0632077c548875f153e31345898e5318fa023414d83b90c561f6c3dd83bf02e634c431f4019808a01b400c806f13de20844be406f90a229ec1d883b300de27e44c480250c3a0c6438e8e411ce6023c3a281d7050a168441f84f280df01bc0e940a18bb635e200cc00106ea01dc04c80790bb60694050832d00320b9c2ba810c80ef21445c780771e4627ba054cdd30e35029600080fb1da6177c2ed8644808b04644c5899510d225cc4cf89930c3a064c0398ba90f1a05b42e9874f066e0ea43fd804500020dd41a08099034a0752050c5db0735022e02689ef010f16f43ec4077800239d44f88a010326000a036c9a910da269c4c589b300c30cec001404d86460002025c883063d010e1a78874806f377417f8c77038900060008024800731cc58987a48003000c00040338cce16141db8467154a0644259853d023d00b6024812480231894004c74b0d0616dc3e94007928e12fc4e64001800200240038c2b0022282c4d789d1014e012c4cd86c5014e173401385450bee1d743758032804f00a401383c51d3e067c0d28713010d009e0168037060a1de2008c027136600240038027134630ac00b80111315009e0038009000218c438e804313f22754040889501d625c44ab8f8d1cc21d2c3a782b30752092c0138a01006a31ec5928853038a146425787df1db9010e004800718560134000806101ae0284042805d15e603e457980c70e3a19dc36281bf015e00a418882311f363c546e987ff07ce0b8417f82c10536010c3ee88090f661bac60a86c10eba198c0588521091a3fbc27d40618012001c615804d000218c438e85cd0ee20d3c3a783a900ee01844b3893d084212fc2f985f7006e25a2030c5cd0e9e0ea4159834f0c621c745f88027020617343a7824b17e20acc6768e390c620184549806c80fb12fc48f40778b9a1d3c3b882b319da38e41a78c2b128237444ad84bf17e2003c2728e790ab6158439f80e1065e373c24f404d8e3a258404988751396251c5f88af312f2158c0ef8f1511161ffc17081b70ce21ef42e882590e9639e408e81ca80970c243b8402d805200dc42b84cd0ef2235c32b87131a99001e00480010c62001c4fc89d50102225407589711a4a33dc4cf89b31cc203dc3a782b30752092c0138a010c4a214c39d8c7b0fde202c28c802d0a8e262411a83550ffe069c1fc808b0e0609e2013c71d0cee003c27084e50c26156c2f98545006d001e00380b680230004318877112ba17343a783a9056633b471c834f070a398412589a9004e26ac7be86250dfe2f2400840278e3a19dc0df800f0052138427288570c2615842f980d101c2164c49384c51e95001e0138009000e06ba021c02908021a4c348819f082e0a4c26583c50095001e18680010cd218c402680c7010a2bcc00380bb0c4a2f1c62685fd00ee02ba003c71d0cee1b140df8029000e17cc01b85af0b2613b474f40078eba001c37585b700861a4a026c385061a1c7402687710b9a0d3c34d8e390e9e33b400383a90be600dc030896912b2259c3128c4d00ef13bc58440618ee217343a782b319da38e41a78e610496040c03686250dfe3134008cc7b002201843c8854710160b4457e406d869e1734007898109ca39e40ef856101c2127a01bc0290b26132c40e40278012009c01b886112c202844b3895b12d217343b88421029a1aac2fd8c730952313201bc249006e01b404280bb01aa1894589884b143e01da01bc0cb00a221a44ca89971c72) (ReplayFast.packedGroup 6 0x560128001002a000c58f809306ee0f041a180d11d62000400183c100820de400a808100a2034a00ac02500020ddc00183c10686034458f81170e3a0054035882310e90056000804100060f041bc837719720d0c42480ed08be0d0458f8117098210ec23a80510af6121404d859d0cae00542db8de1058a09d400080030e3a0f041a180d1068207c4318805f0e9e1584509855d00561cfc03789f913122c544ab406f809a1cfc71c8ced05fe0dc4290862d03ce2534114897e80db000c1c289c5128a26ec25f89bc80bf000c1c2894713aa272c25f80511399011e0268003070a21f479889e90ee214d43a78def008e186a020c0410049016e02685cd19da000c1c289f302d6077c17040418002000c58f83770082016c02e80630126017c07a800100fe024c00183c1022a019c05d80ab161607c41a480d119de15842a385490b9e165a02dc00100062c7c08b805f0e3a000c1c2805b00ce01ac534887480d71ee403a405b809a0c0c19b80ff0d9e3cc416381810ede187c0c98b070cf901060008003163e0ddc1e08117008206bc02d80c70102018c057807f01ea04545d48051017600f46058b0b01561aa401081f1036e0d242e78b5280b7000c0d7871d04f6016c033c00300a300041e0806a80871f9c00040038006009201cc0e306d6042201bc099000100764688000802701741b9809c800702dc0098003003a007e04e836b015d00760008013010201440428003015e03241b4805d0732018c08b8081018e2bcc54887610bfa029400e80928027000c0338c37022e0c74212800100ce000c61b803906be015c021801f18e601b431881170e3a2c4c05a85fb00de004c3a580370d563b9c4c040138ede17340098946806f1d2c01b874e80e302f4000406f8002000c61b835f018501b60008067000630dc01c88510ce60d7c02b8117003e31cc05f80b50be617ec036806f0dd602cc5c681a500f61fec185814080df02a444740578002015c04785871c4a3b345c681450b6e176c1a9807b066e140c45840678002007c38e8003073201dc08b803900ce214403887b900de059c05f40778b4e31cc58980c506d625fc432807712f903165898c7312622164497807795e61cda033c001073200e408b8077003e31cc05f80b50bf601b4000801f00ee045c1cc803918e602fc05a85f300060d7c062820b06820ea41ea87fb00cd031600080c50b3a23a406f87fb1be9031600081a5098a03b42d840bf809a21444fc89ef01d6262443889d50c3a064c43785611dee0f42059c5930166167205ac38f1796039a059c189184d01de0008399003e000c1af804500ed02a63af85fb070d01160008c3901321fec022409790ea01d604389d480df00042c380991c4a13dc766406d860631cc19b874d01d617343b785d107622c4c43a806c803f0004026871d00062654434899f0b8e25cc1cc836b1de6264c492861d15e6077c21282df014a007c5d4898f01960bdc33b82e102d501b60db84a90f0d019e3a780cb01ce287c1f683190dd63452032c04d0e9e1adc2b0401f86061b3c19b874d0302265c4c9861f0fa2007a030c6af01b5017e01c8000805b0bec592802c80b729a43dc401f809a264c0c9867c8007000c05b400f812602045e481be80070094001800f00a20004042839900ba020479280ae801f0094000801f133e27e400186310e3a0e644ab805b001e262202dc01f0006017c4cf800113f20e644ab898904620c6438e808f00a600cc7cd83e907d6016c64e405f804a000400f899f13f2000c318871d0732255c4c4805f001d016e4e289f912ae26241188895127603942b2810700920aa433883bb0a1e141c24b400f93aa08c418c889501d63e6c3a7874b07d20fac1d983b100b6003c27084e50c26156c1668d5880b7016c253806f1e7d017e00083990e3a27e44ab898906323e6c1f483eb13f2255c4c48231011e01a449d89c501ca159402482a90a5619c201bc3b1036e003c15a8786803f007c212805f010d007e0128067006e1c7400f88811396025c4bf8c7316261dc42fd8319143e374c170885303d5007e00080b500ce000c01b83990e3a212c03680bf1f26018405480650d8a007c03a80b31c66194c6fa81f1098a03c40ac80cf020a31f450c851b186638e467682ad0e9502ce7d2822f08d50196000858d1572007c759807b00ca086c05940a9909631cc05440b3a0121de405940bf800202d40338003006e045c1bb80bf01871b1400f80bd817a01d45c540bf909631cc5898af305fe06d4432805b1301007e0008079034a0b9c6fa8779003e38cc56d859c817b00047598126816b000401b871d00723e4c05a809712fe31cc58985fb0632287c6e982ff00b607aa05ac00100ce000c01b80391f260e64333884b154e02c40b680b501532c4c57982ff0f6e1f5c02d902b015102d6000866707321b145e9864d03aa10f422d81f104260f8426580b501e205640678105022631f450c80150a06146c4bc8c03060a0bbc71c8ced0ab609d417f873f0e86151c290813f03cd02c60008cc900f5019e0338003011e3e4c043c04d010d019e001808f006e01a40338f93126226ec05889f318a233c46ee81d10a5902c601b8067162631cc38e809712fe17ec18c83ed143e374c6b281eb006a1c6a033c00300d2023c2a880370c623e4c05880bd00c2))) (q (q (ReplayFast.packedGroup 6 0x2bc00f80050216046c080801707ea02a402e8231052e2cdc1e1815d0cc5001600380170e3a001c00280850102002c00180a901a6003c0284005800a001c00b4005804a001c00580810026006c042800301520174057823100ea005463782e915ba02fc00e80048027001c00580030152020400680d2800f001c0058013002a1152009c003002a02a461b40098bb613042ce4007804a02dc00a800b000602a4003871d0046004c00c8f930c620e142e680090e961d3c24482b3004227e44ab8a01131208c401a8f3f094e02b40328701084e072426e861a804312242e680030e3a0e1471c8ced004e27c44bf803f004202b440a81c902fd009e2e68ced1c72002c333800301521c741c28123154e077c05882e102da214c0264023800e000c38e8051003300547c98003070a170c2a2884d0f721d2c3aa8e6509ca02b2003c00b000602a400c8013000e00547c980530e3a008c015803300da012400a8f93010e11e44fc802d1401008e00580690013002c00180a900da004c00a8f93001227e44ab8a0101ca26240248231164a00d406c8479035a3052004c0151f26002c00180a9001225344f8897f009200d401e8ba908f2008442981b70e9a036471840098006002c054838502462bcc0ef8ba905c2023416087dd0fb6204c0048049009500264a7837d044a1894584862d0be6002423b86ad0105006600a800b1f26008c00c89d48047002c3628add002a3e4c00180a900ea0ba405f801901ca00760f8804300fd00663628003010e009a009c01500060e1449d893100fa24ca005c00b002e002c0408085003a006405d80d50016018c30e80810026024c0638003070a01cc73b8bc7189a00ec2fe84ee803b002c03180850c3a02040098093018e000c1c280890236042c080865d035614345578b7b09de1e4200cc71d0cee002c0408013012606fc0334013804a006400580130102006e06a8bc08033002c00b800b0026020406a808500c6006402e8e77046202ba00cc00300ea002c009808101aa01bc06b803700ee176c04a84c108ad004e0058017001602cc02e8085000602bc118801500260064040871d00c60274063838503be2ac41e180eb05da0b8440387dd182a01242fb8a9106b611ec2d0842e80330034001400780060e144ea80071395002e00c800b006221445c7830300060e143a5874d03261f440c080b48033009400d8019005e00644d9801b00bd0066001801b00a2006404b401b803602da006c09f005202ac0af83a501720a34006401b8016000c428838500a2008c3a5874f0d36022c35c80ad02da00e42c2801d003500e600a8c3700060e143a5808b0d7202b40bc80870c36237449d89c5091e3a5a015c08712ad008e00185bd00a1007608f807909da13dc70c80ce8037000c2b5856d01321fec00d8c29052a0324281401b81be037403d828d0859002e00e801b001600ac4d1401d8036008c00e801b001600be00c89a2803b000c00d800b008200744d9402b971e0c0c00183850e9a214419b85d70baa00aa00cc5c300321d2a00dc01b0606002c3a580030b9a06ba015c0b503260a944f289ef13ce3c7c6ba401b8006002c0d7801b1c6e000c0158b6f017100ae1fe829301a1006e001800b035e006c00cc5450b86000c1c2874f0ab60acc01584e50031006e0018677001606bc1248015070a01446a5810901c600e442880610036381c6ee8b5d0e9e1ad472c82ed008e02b43c4804f1d2d006e0308e0700b61d3a005c0590046006c5c7805901820054001807500de035c01b80cb01b607c4000874b001616dc05084c101be026c02a866f0b3a038404887788037000c060874b0b6e030c2de874d075216dc00180b902be0a4c017869901ce16ac00d40c381ae00dc06d809501be159c2618577087501660608059176e2e3c06280c10aa209243a58851134e1d340c0863d03261f44061828f1a5a07743a240598182000c5db8058818b0304001807500de035c06580db03e200040598b8f018a002e31e800a818b000c062803701ae01d400a85db09820a745da859d014a133432b40b3806e1b2405940c181d21abc4f2871d06061a6c0018d4b1152269c5e080c081b7031406d40e981d203b46a58889010d03b6428830301d21a6c0598087136503ae30083f50ec102ce00180b3002a01d4037830d01ae00dc06d800114661174261843b048e120402a88d904e103a6181869b000603a44d680c180ea01bc06b8037018a036c2ed800106c6383c060845d184503a600180150166027c01480ab006e01ec1d080990bbe06c202cc0b3013e00a4055807b02be0162030c0611e610006088800081cf1dec00040e18272000206fc32700010376343800081b7061c000404d809a05aa06bc87f000103466f08000819f34a400040cd87320002065c135000103260668000812b025400040c584c60002061c04d0d1502fe0c68000817b156400040b5809a19f2059c2d7000102b6026860c81570f8c00040a9837a0002052c7a30001026607e800080ff0d1c00040778686000203ac3c1000101be1ba800080d70ddc000405f934609ec001801d00830004014805e803b000c0148041074a057c1d083e71542101c3af859303761bac262868d003a067a02fc29510ae0f8c36480ac802b005405b40418002000c1d483e30e9e03fc36485b7079d) (ReplayFast.packedGroup 3 0x42004c003000203344a9898506ce27d41188a0b1ca6266a000c003135e00040018005000e021c505400180060014005800113a21734028833700090006001800b141627d44c2800112a6003459889fc8003000c0058075141601bc06b80cb006e01dc2ed809f01be000404d80e10012329c052400b800627d4505899b130a002c4e88005000627ac30e8ef703be2c4c57982e10006001400389eb18ba0cec0db400b8006028c4c2899b141627d40058953001e24dc002806b017a015a007c3ed118d002e0018a0b133626141f689f50fda01bc022400780062232002c0a700070054003809d0102031c0058003010a)) (q (ReplayFast.packedGroup 2 0x140018a0b010e000c4d7800300120004028800a8003000c004800100170c2400180050ee22742000c0031336282c4c28a1f0006000436280cd12a6282c3758691034a000c4cd898507da028c4fa800b118e24da005c06b00e100260018001011e24dc0018a0b13ea002402889fd061235140028bc70be6) (ReplayFast.packedGroup 0 0x25000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h105 h107 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u64 := (R u128 Z3264 128)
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
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z4161 u127 127),Z863,Z863⟩,(R (R Z1582 u91 91) u127 127),Z2398⟩,⟨⟨(R u7 Z287 7),(R Z3927 u115 115),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1027 u5 5),(R u107 Z1774 107),Z2719⟩,⟨⟨Z469,Z3998,Z469,Z469⟩,Z1194,(R u7 Z1962 7),Z2818⟩,⟨⟨(R u6 Z653 6),(R Z4072 u91 91),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1425 u91 91) u124 124),(R u123 (R u107 Z2216 107) 123),Z3327⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3706,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z895,(R u128 Z1633 128),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3944,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1060 6),Z1839,Z2756⟩,⟨⟨Z538,Z4016,Z538,Z538⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2863⟩,⟨⟨(R u7 Z697 7),(R Z4090 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2301 u61 61) u173 173),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z947 u115 115),Z1696,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z382 1),Z3962,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),Z1883,Z2778⟩,⟨⟨Z576,Z4034,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R Z2061 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z735,(R Z4110 u124 124),Z735,Z735⟩,Z1508,Z2334,Z3471⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3907,(R u6 Z259 6),(R u6 Z259 6)⟩,Z990,Z1727,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,(R u71 Z1144 71),(R u6 Z1921 6),Z2796⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,Z1377,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z804 1),Z4138,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,Z2363,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,(R Z4165 u124 124),Z872,Z872⟩,(R (R Z1586 u91 91) u127 127),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u7 Z296 7),Z3931,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,Z1799,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z480,(R Z4004 u115 115),Z480,Z480⟩,Z1202,(R u7 Z1973 7),Z2823⟩,⟨⟨(R u70 Z668 70),(R (R Z4076 u91 91) u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,(R u107 Z2258 107),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3756,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z900,(R u1 Z1647 1),(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1069 6),Z1846,Z2760⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4020,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1277,Z2011,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z704 7),(R (R Z4096 u32 32) u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2311,Z3415⟩⟩,⟨⟨⟨Z161,Z3895,Z161,Z161⟩,Z951,Z1704,Z2586⟩,⟨⟨(R u65 Z396 65),(R Z3968 u115 115),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1890,Z2782⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z3178⟩,⟨⟨(R u48 Z752 48),Z4116,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1512,Z2339,Z3489⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3911,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z998,Z1736,Z2686⟩,⟨⟨Z446,Z3984,Z446,Z446⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2805⟩,⟨⟨(R Z630 u69 69),Z4058,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1384,Z2161,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,(R Z2376 u112 112),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R u128 Z1622 128),(R u48 Z2450 48)⟩,⟨⟨(R u71 Z302 71),Z3935,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1043,Z1812,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u107 Z507 107),Z4008,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1220 57),(R u7 Z1978 7),Z2835⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),Z2277,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3811,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z907,(R u1 Z1655 1),Z2541⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3952,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1076 6),Z1850,Z2765⟩,⟨⟨Z558,(R Z4026 u115 115),Z558,Z558⟩,(R (R Z1291 u58 58) u154 154),Z2023,Z2892⟩,⟨⟨(R u71 Z720 71),(R Z4100 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2326 u125 125),Z3425⟩⟩,⟨⟨⟨Z187,Z3899,Z187,Z187⟩,Z965,Z1715,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3972,Z421,Z421⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2786⟩,⟨⟨(R Z602 u5 5),Z4044,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z787 u112 112),(R Z4120 u124 124),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1517,(R u48 Z2343 48),Z3501⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3915,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1002,Z1744,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z453,Z3988,Z453,Z453⟩,Z1163,(R u70 Z1944 70),Z2809⟩,⟨⟨(R u6 Z638 6),(R Z4062 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R (R Z2168 u105 105) u122 122),Z3317⟩,⟨⟨Z845,(R Z4153 u115 115),Z845,Z845⟩,Z1550,(R Z2381 u112 112),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,Z886,(R u128 Z1628 128),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3940,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1053 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z528,Z4012,Z528,Z528⟩,(R u57 Z1229 57),(R u71 Z1994 71),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u7 Z688 7),Z4086,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,Z2287,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,(R u65 Z1679 65),Z2560⟩,⟨⟨(R u1 Z373 1),Z3956,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),(R Z1874 u5 5),Z2770⟩,⟨⟨Z566,Z4030,Z566,Z566⟩,(R (R Z1295 u58 58) u154 154),Z2038,(R u128 Z2902 128)⟩,⟨⟨(R u71 Z727 71),Z4106,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),(R u48 Z2330 48),Z3445⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3903,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z976 u52 52) u148 148),Z1721,Z2610⟩,⟨⟨Z428,Z3976,Z428,Z428⟩,(R u7 Z1130 7),(R u6 Z1914 6),Z2791⟩,⟨⟨Z613,(R Z4048 u91 91),Z613,Z613⟩,(R (R Z1346 u59 59) u155 155),Z2135,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),(R Z4134 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,Z2354,Z3521⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3921,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1017,Z1752,Z2704⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,(R Z1187 u32 32),(R u70 Z1950 70),Z2813⟩,⟨⟨(R u6 Z647 6),(R Z4066 u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R u123 (R u107 Z2206 107) 123),Z3321⟩,⟨⟨Z854,(R (R Z4157 u115 115) u127 127),Z854,Z854⟩,(R Z1558 u32 32),(R u48 Z2386 48),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,(R Z4162 u124 124),Z866,Z866⟩,(R (R Z1583 u91 91) u127 127),(R Z2408 u43 43)⟩,⟨⟨(R u7 Z293 7),(R Z3928 u115 115),(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1028 u5 5),(R u107 Z1777 107),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,Z1196,(R u7 Z1965 7),Z2819⟩,⟨⟨(R u70 Z661 70),(R Z4073 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1426 u91 91) u124 124),(R u107 (R Z2218 u105 105) 107),Z3328⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,Z896,Z1634,(R u57 Z2497 57)⟩,⟨⟨Z315,Z3945,Z315,Z315⟩,(R u6 Z1063 6),Z1841,Z2757⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4017 u91 91),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1269,(R u71 Z2003 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z700 7),(R Z4091 u32 32),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R (R Z2302 u61 61) u173 173),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z948 u91 91) u115 115),Z1698,Z2579⟩,⟨⟨(R u1 Z383 1),Z3965,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1884,Z2779⟩,⟨⟨Z577,(R Z4035 u32 32),Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R Z2063 u112 112),(R u57 Z2928 57)⟩,⟨⟨Z739,Z4111,Z739,Z739⟩,Z1509,Z2335,Z3472⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,Z992,Z1730,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,(R u71 Z1148 71),(R u6 Z1923 6),Z2797⟩,⟨⟨Z625,Z4054,Z625,Z625⟩,Z1378,Z2154,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u1 Z806 1),(R Z4139 u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,Z2365,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R (R Z4166 u124 124) u127 127),Z873,Z873⟩,Z1614,(R u48 Z2437 48)⟩,⟨⟨(R u7 Z297 7),Z3932,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1037,Z1800,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z496 u43 43),Z4005,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1204,(R u7 Z1974 7),Z2824⟩,⟨⟨(R u70 Z670 70),(R Z4077 u32 32),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,Z2264,Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3767,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z902,(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3949 u91 91),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1071 6),Z1847,Z2761⟩,⟨⟨Z554,Z4021,Z554,Z554⟩,Z1280,(R u48 Z2016 48),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z706 7),(R Z4097 u32 32),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2317,Z3417⟩⟩,⟨⟨⟨Z162,Z3896,Z162,Z162⟩,Z952,Z1705,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3969,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1892,Z2783⟩,⟨⟨Z583,Z4041,Z583,Z583⟩,Z1327,(R u57 Z2081 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R Z760 u32 32),(R Z4117 u115 115),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1513,(R u48 Z2340 48),Z3491⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3912,(R u70 Z271 70),(R u70 Z271 70)⟩,Z999,Z1741,Z2689⟩,⟨⟨Z448,(R Z3985 u91 91),Z448,Z448⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2806⟩,⟨⟨(R Z631 u69 69),Z4059,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1385,(R (R Z2164 u105 105) u122 122),(R u128 (R (R (R Z3313 u112 112) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z824 65),(R Z4150 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,(R Z2377 u112 112),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,(R u128 Z1623 128),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z303 71),Z3936,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1045,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u107 Z513 107),(R Z4009 u124 124),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2836⟩,⟨⟨(R u70 Z679 70),Z4083,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1453 u61 61) u157 157),Z2278,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3813,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z911,(R u1 Z1656 1),Z2547⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3953 u32 32),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1077 6),Z1851,Z2766⟩,⟨⟨Z560,Z4027,Z560,Z560⟩,(R (R Z1292 u58 58) u154 154),(R u48 Z2025 48),(R u128 Z2896 128)⟩,⟨⟨(R u71 Z721 71),(R (R Z4101 u32 32) u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R (R Z2327 u105 105) u125 125),Z3427⟩⟩,⟨⟨⟨Z188,Z3900,Z188,Z188⟩,(R Z972 u148 148),Z1716,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z424,(R Z3973 u124 124),Z424,Z424⟩,(R u7 Z1126 7),(R Z1902 u69 69),Z2787⟩,⟨⟨Z609,(R Z4045 u124 124),Z609,Z609⟩,Z1339,Z2122,(R u128 Z3198 128)⟩,⟨⟨(R Z789 u112 112),Z4121,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1518,(R u48 Z2345 48),Z3505⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3916,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1003,Z1745,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z454,(R Z3989 u32 32),Z454,Z454⟩,Z1170,(R u70 Z1946 70),Z2810⟩,⟨⟨(R u6 Z641 6),(R Z4063 u91 91),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R Z2169 u122 122),Z3318⟩,⟨⟨Z846,(R Z4154 u115 115),Z846,Z846⟩,Z1552,Z2382,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3699,(R u65 Z31 65),(R u65 Z31 65)⟩,Z889,(R u128 Z1629 128),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3941,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1055 u69 69),Z1828,Z2753⟩,⟨⟨Z529,(R Z4013 u127 127),Z529,Z529⟩,(R u57 Z1231 57),(R u71 Z1997 71),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u7 Z691 7),(R Z4087 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R (R Z2297 u61 61) u173 173),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3820,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,(R (R Z1687 u105 105) u113 113),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z376 1),Z3957,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),(R Z1875 u5 5),Z2771⟩,⟨⟨Z569,(R Z4031 u127 127),Z569,Z569⟩,Z1307,Z2043,(R u128 Z2903 128)⟩,⟨⟨(R u71 Z729 71),(R Z4107 u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1503 u32 32),(R u48 Z2331 48),Z3446⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3904,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z977 u52 52) u148 148),Z1722,Z2613⟩,⟨⟨Z431,(R Z3977 u127 127),Z431,Z431⟩,(R Z1132 u151 151),(R u6 Z1915 6),Z2792⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨⟨(R u1 Z798 1),Z4135,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,Z2360,Z3524⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1019,(R Z1768 u43 43),Z2706⟩,⟨⟨Z463,Z3993,Z463,Z463⟩,(R Z1189 u32 32),(R u70 Z1951 70),Z2814⟩,⟨⟨(R u6 Z648 6),(R Z4068 u91 91),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1418,(R u123 (R u107 Z2213 107) 123),Z3322⟩,⟨⟨Z856,Z4158,Z856,Z856⟩,(R Z1559 u32 32),(R u48 Z2390 48),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z4163,Z868,Z868⟩,(R Z1584 u127 127),(R u107 Z2419 107)⟩,⟨⟨(R u7 Z294 7),Z3929,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1032,(R u107 Z1783 107),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z474,Z4002,Z474,Z474⟩,Z1198,(R u7 Z1967 7),Z2820⟩,⟨⟨(R u70 Z664 70),(R (R Z4074 u91 91) u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u107 Z2251 107),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3749,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z897,Z1640,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1065 6),Z1842,Z2758⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4018,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1274,(R u71 Z2004 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z701 7),(R Z4093 u32 32),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2304,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z949 u91 91) u115 115),Z1699,Z2580⟩,⟨⟨(R u1 Z386 1),Z3966,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1886,Z2780⟩,⟨⟨Z578,Z4036,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2070 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u48 Z743 48),(R Z4112 u127 127),(R u48 Z743 48),(R u48 Z743 48)⟩,Z1510,Z2336,Z3473⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3909 u91 91),(R u6 Z262 6),(R u6 Z262 6)⟩,Z993,Z1731,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z442,Z3982,Z442,Z442⟩,(R u71 Z1150 71),(R u6 Z1924 6),Z2802⟩,⟨⟨(R Z627 u69 69),Z4056,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,Z2156,(R u128 Z3305 128)⟩,⟨⟨(R u1 Z811 1),(R Z4147 u115 115),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2372,Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,(R Z4167 u127 127),Z875,Z875⟩,(R u128 Z1617 128),(R u48 Z2439 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3933 u124 124),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1039,Z1803,Z2736⟩,⟨⟨(R Z500 u43 43),Z4006,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1207,(R u7 Z1976 7),Z2829⟩,⟨⟨(R u70 Z673 70),Z4078,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,(R (R Z2275 u112 112) u124 124),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3773,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z903,(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3950 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1073 6),Z1848,Z2762⟩,⟨⟨Z555,Z4023,Z555,Z555⟩,Z1283,(R u48 Z2019 48),(R u128 Z2887 128)⟩,⟨⟨(R u71 Z714 71),(R Z4098 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R (R Z2323 u105 105) u125 125),Z3422⟩⟩,⟨⟨⟨Z163,Z3897,Z163,Z163⟩,Z954,Z1707,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3970,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1895,Z2784⟩,⟨⟨Z599,(R Z4042 u115 115),Z599,Z599⟩,Z1333,(R u57 Z2083 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z771,Z4118,Z771,Z771⟩,Z1514,(R u48 Z2341 48),Z3495⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3913 u32 32),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1000,Z1742,Z2692⟩,⟨⟨Z450,(R Z3986 u91 91),Z450,Z450⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z2807⟩,⟨⟨Z633,(R Z4060 u124 124),Z633,Z633⟩,Z1389,(R (R Z2166 u105 105) u122 122),(R u128 (R (R (R Z3315 u112 112) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z830 65),Z4151,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R Z2378 u112 112),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,(R u128 Z1626 128),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z308 71),(R Z3937 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1048,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2750 u125 125)⟩,⟨⟨(R Z521 u91 91),(R Z4010 u124 124),(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z682,(R Z4084 u115 115),Z682,Z682⟩,(R (R Z1454 u61 61) u157 157),Z2281,Z3378⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,Z913,(R u65 Z1670 65),Z2548⟩,⟨⟨Z368,(R Z3954 u32 32),Z368,Z368⟩,(R u70 Z1089 70),Z1852,Z2767⟩,⟨⟨Z563,Z4028,Z563,Z563⟩,(R (R Z1293 u58 58) u154 154),(R u48 Z2028 48),(R u128 Z2899 128)⟩,⟨⟨(R u71 Z723 71),Z4102,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R (R Z2328 u105 105) u125 125),Z3441⟩⟩,⟨⟨⟨Z189,Z3901,Z189,Z189⟩,(R (R Z973 u52 52) u148 148),Z1718,(R Z2593 u122 122)⟩,⟨⟨Z425,(R Z3974 u124 124),Z425,Z425⟩,(R u7 Z1127 7),Z1905,Z2788⟩,⟨⟨Z610,Z4046,Z610,Z610⟩,(R (R Z1344 u59 59) u155 155),Z2124,(R u128 Z3199 128)⟩,⟨⟨(R Z790 u112 112),(R Z4122 u127 127),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1519,Z2346,Z3517⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3917,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1004,Z1746,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z457,(R Z3990 u32 32),Z457,Z457⟩,Z1176,(R u70 Z1947 70),Z2811⟩,⟨⟨(R u6 Z642 6),(R (R Z4064 u32 32) u91 91),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,(R u123 (R u107 Z2202 107) 123),Z3319⟩,⟨⟨Z847,(R (R Z4155 u115 115) u124 124),Z847,Z847⟩,Z1553,(R u48 Z2384 48),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,(R u128 Z1631 128),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z312 71),Z3942,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1056 u69 69),Z1835,Z2754⟩,⟨⟨Z532,(R Z4014 u127 127),Z532,Z532⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2859⟩,⟨⟨(R u7 Z694 7),Z4088,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R (R Z2299 u61 61) u173 173),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,Z1693,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z377 1),Z3958,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),Z1880,Z2776⟩,⟨⟨Z574,Z4032,Z574,Z574⟩,Z1309,Z2049,Z2908⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),(R u48 Z2332 48),Z3469⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3905,(R u6 Z257 6),(R u6 Z257 6)⟩,Z981,Z1724,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z433,(R Z3978 u127 127),Z433,Z433⟩,(R u71 Z1139 71),(R u6 Z1918 6),Z2793⟩,⟨⟨Z618,(R Z4050 u32 32),Z618,Z618⟩,(R (R Z1348 u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z800 1),Z4136,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2361,Z3545⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3925,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1022,(R Z1772 u43 43),Z2707⟩,⟨⟨Z466,Z3994,Z466,Z466⟩,Z1190,Z1952,Z2815⟩,⟨⟨(R u6 Z650 6),(R Z4070 u91 91),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u91 91) u124 124),(R u107 Z2214 107),Z3323⟩,⟨⟨Z858,(R Z4159 u124 124),Z858,Z858⟩,Z1562,(R u48 Z2392 48),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z870,(R Z4164 u127 127),Z870,Z870⟩,(R (R Z1585 u91 91) u127 127),(R u107 Z2421 107)⟩,⟨⟨(R u7 Z295 7),Z3930,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,(R Z1795 u115 115),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z477,(R Z4003 u115 115),Z477,Z477⟩,Z1200,(R u7 Z1968 7),Z2821⟩,⟨⟨(R u70 Z667 70),(R Z4075 u91 91),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,(R u107 Z2253 107),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3750,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z898,(R u1 Z1644 1),(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1067 6),Z1845,Z2759⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4019 u32 32),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1275,Z2005,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z703 7),(R Z4095 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),Z2306,Z3413⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,(R (R Z950 u91 91) u115 115),Z1701,Z2583⟩,⟨⟨(R Z391 u137 137),(R Z3967 u115 115),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1113 7),Z1889,Z2781⟩,⟨⟨Z579,Z4037,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2072 57),Z3158⟩,⟨⟨(R u48 Z746 48),Z4114,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1511,Z2337,Z3488⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3910 u91 91),(R u6 Z263 6),(R u6 Z263 6)⟩,Z995,Z1733,Z2685⟩,⟨⟨Z443,Z3983,Z443,Z443⟩,(R u71 Z1152 71),(R u6 Z1925 6),Z2803⟩,⟨⟨(R Z628 u69 69),(R Z4057 u115 115),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,Z2158,(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128)⟩,⟨⟨(R Z814 u145 145),Z4148,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1534,Z2374,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R u128 Z1620 128),(R u48 Z2444 48)⟩,⟨⟨(R u71 Z301 71),(R Z3934 u124 124),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1041,Z1806,Z2742⟩,⟨⟨(R u107 Z504 107),Z4007,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1212,(R u7 Z1977 7),Z2830⟩,⟨⟨(R u70 Z676 70),Z4079,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),Z2276,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3810,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z905,(R u1 Z1653 1),Z2511⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3951,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1074 6),Z1849,Z2764⟩,⟨⟨Z556,Z4025,Z556,Z556⟩,Z1286,(R u48 Z2022 48),(R u128 Z2890 128)⟩,⟨⟨(R u71 Z717 71),(R (R Z4099 u32 32) u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R (R Z2325 u105 105) u125 125),Z3424⟩⟩,⟨⟨⟨Z164,Z3898,Z164,Z164⟩,Z963,Z1710,(R Z2590 u113 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3971,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2785⟩,⟨⟨(R Z601 u5 5),Z4043,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R Z2086 u43 43),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1516,(R u48 Z2342 48),Z3500⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3914 u32 32),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1001,Z1743,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z451,Z3987,Z451,Z451⟩,Z1158,(R u70 Z1941 70),Z2808⟩,⟨⟨(R u6 Z635 6),Z4061,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R (R Z2167 u105 105) u122 122),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4152 u127 127),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,(R Z2379 u112 112),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,Z1627,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),(R Z3938 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1051 u69 69),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z686,Z4085,Z686,Z686⟩,Z1456,Z2283,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3817,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z916,(R u65 Z1673 65),Z2551⟩,⟨⟨(R u1 Z370 1),Z3955,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1860,Z2768⟩,⟨⟨Z564,(R Z4029 u124 124),Z564,Z564⟩,(R (R Z1294 u58 58) u154 154),Z2034,(R u128 Z2900 128)⟩,⟨⟨(R u71 Z726 71),Z4104,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2329,Z3443⟩⟩,⟨⟨⟨Z190,Z3902,Z190,Z190⟩,(R (R Z975 u52 52) u148 148),Z1720,Z2607⟩,⟨⟨Z427,Z3975,Z427,Z427⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2790⟩,⟨⟨Z612,(R Z4047 u127 127),Z612,Z612⟩,(R (R Z1345 u59 59) u155 155),Z2126,(R u128 Z3200 128)⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,Z1520,Z2348,Z3519⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3918,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1009,Z1749,Z2700⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R Z1184 u32 32),(R u70 Z1949 70),Z2812⟩,⟨⟨(R u6 Z644 6),(R Z4065 u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,(R u123 (R u107 Z2204 107) 123),Z3320⟩,⟨⟨Z849,(R Z4156 u115 115),Z849,Z849⟩,(R Z1555 u32 32),(R u48 Z2385 48),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3703,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,(R u128 Z1632 128),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z313 71),Z3943,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1057,Z1837,Z2755⟩,⟨⟨Z533,Z4015,Z533,Z533⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2862⟩,⟨⟨(R u7 Z695 7),(R Z4089 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2300 u61 61) u173 173),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z925,Z1695,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),Z3961,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1881,Z2777⟩,⟨⟨Z575,(R Z4033 u91 91),Z575,Z575⟩,Z1312,(R Z2059 u112 112),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z732 71),Z4109,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1507 u32 32),(R u48 Z2333 48),Z3470⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3906,(R u6 Z258 6),(R u6 Z258 6)⟩,Z986,Z1725,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z434,Z3979,Z434,Z434⟩,(R u71 Z1142 71),(R u6 Z1920 6),Z2794⟩,⟨⟨Z619,Z4051,Z619,Z619⟩,Z1375,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z802 1),(R Z4137 u124 124),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,Z2362,Z3546⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3926,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1025 u5 5),Z1773,Z2713⟩,⟨⟨Z468,Z3997,Z468,Z468⟩,Z1191,Z1958,Z2817⟩,⟨⟨(R u6 Z651 6),(R (R Z4071 u91 91) u115 115),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1424 u91 91) u124 124),(R u123 (R u107 Z2215 107) 123),Z3326⟩,⟨⟨Z860,Z4160,Z860,Z860⟩,Z1563,Z2396,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
