import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1117028512710705334) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 3473789) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 864796144030826654) (lf 16980336845)) (node (node (lf 30238650343447) (lf 3211529) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825623061) (lf 1941709) (lf 66528037642281)) (node (node (lf 1008911880453079192) (lf 3490139) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1116998273120665752) (lf 52232641372183) (lf 62129856929871))) (node (node (node (lf 147339658756124) (lf 8389615723) (lf 147339658756124) (lf 147339658756124)) (node (lf 97318121808009) (lf 138548666662936) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744801) (lf 53332690034775)) (node (node (lf 100615985488019) (lf 3227925) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 13356277897) (lf 8634112179769926238370)) (node (node (lf 12684861589) (lf 3244349) (lf 12684861589) (lf 12684861589)) (lf 11437260579666835947542) (lf 16040730831) (lf 131407411765419)) (node (node (lf 15235080355) (lf 3539301) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 53332287348821) (lf 1080995317913796814))) (node (node (node (lf 3422724115) (lf 16980484285) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 105565330604086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 84628054252200188107194376) (lf 3211553) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11216124826914795126824) (lf 1917034) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 58829979623499) (lf 129757741858980)) (node (node (lf 12819112095) (lf 3227973) (lf 12819112095) (lf 12819112095)) (lf 4362543159) (lf 16174948559) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 3309935) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 123709622509721) (lf 141303419363565))) (node (node (node (lf 46731190509587) (lf 3162371) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 123710025179345)) (node (node (lf 50031738724379) (lf 3457321) (lf 50031738724379) (lf 50031738724379)) (lf 483379) (lf 5436448843) (lf 131407143297191)) (node (node (lf 53330676293661) (lf 3342673) (lf 53330676293661) (lf 53330676293661)) (lf 35737953443865) (lf 1744981) (lf 130307900350669)) (node (node (lf 56628540203047) (lf 3408249) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 12765696389844703002698) (lf 1007699)))) (node (node (node (node (lf 1335443) (lf 206716306915384) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 15101239453)) (node (node (lf 47830836371475) (lf 3195149) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (lf 14430036163) (lf 6913024035)) (node (node (lf 2214830107) (lf 3522869) (lf 2214830107) (lf 2214830107)) (lf 4094107685) (lf 6376005711) (lf 61030076801099)) (node (node (lf 3422855203) (lf 3342687) (lf 3422855203) (lf 3422855203)) (lf 33539064487963) (lf 12617969311018801217558) (lf 61030076833871))) (node (node (node (lf 13691617436) (lf 8255266875) (lf 13691617436) (lf 13691617436)) (node (lf 828759099802173604) (lf 105564391079976) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197728433) (lf 53332690001951)) (node (node (lf 819742003801809042) (lf 3227927) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 14564335813) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3211583) (lf 2214846491) (lf 2214846491)) (lf 101717107957927) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (lf 4362575931) (lf 53332287348761) (lf 1076488969238724782))) (node (node (node (lf 5570224147) (lf 141304224751809) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (lf 97322144410151951708749891) (lf 1008928926440472734)) (node (node (lf 119309428007063) (lf 3326241) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 138555109113976) (lf 106114751783081) (lf 106114751783081)) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (lf 35737953558569) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 125355869642914) (lf 3441009) (lf 125355869642914) (lf 125355869642914)) (lf 139100906021021) (lf 15101272277) (lf 141303419363505))) (node (node (node (lf 5704458261) (lf 3227907) (lf 5704458261) (lf 5704458261)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (lf 15369543875) (lf 141302345490593)) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691405347) (lf 7315529805) (lf 1108012517094375590)) (node (node (lf 10625756967207516225564) (lf 3473749) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288719513) (lf 48933972254741) (lf 139104396091621)) (node (node (lf 96218610196643) (lf 3506553) (lf 96218610196643) (lf 96218610196643)) (lf 11732417495893935505438) (lf 104576584825607806998102042) (lf 679987)))) (node (node (node (node (lf 1122313) (lf 136905775325369) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 116558433779736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568160) (lf 16980287645)) (node (node (lf 10256777031044749778962) (lf 3326221) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228243499) (lf 131955757547606) (lf 4228243499) (lf 4228243499)) (lf 15503909063) (lf 15772459235)) (node (node (lf 4093878293) (lf 3473719) (lf 4093878293) (lf 4093878293)) (lf 1387141674337452052) (lf 7449731147) (lf 109412288176133265261412394)) (node (node (lf 6644129827) (lf 3490145) (lf 6644129827) (lf 6644129827)) (lf 94905178115550791936065562) (lf 122610110881943) (lf 13503516619794991923246))) (node (node (node (lf 148439304618014) (lf 68727732019261) (lf 148439304618014) (lf 148439304618014)) (node (lf 828759099802157192) (lf 125355600674856) (lf 828759099802157192) (lf 828759099802157192)) (lf 9445602264933595480224) (lf 12913153249393488019486)) (node (node (lf 963870386419851410) (lf 3424537) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1450033) (lf 1867876) (lf 1450033) (lf 1450033)) (lf 972891882010476680) (lf 59930162274341)) (node (node (lf 2080595991) (lf 3375425) (lf 2080595991) (lf 2080595991)) (lf 101717107859607) (lf 1712209) (lf 62129722712165)) (node (node (lf 55528357404707) (lf 3441003) (lf 55528357404707) (lf 55528357404707)) (lf 8389107771) (lf 66526426865689) (lf 62129856913489))) (node (node (node (lf 12013707411) (lf 141303956250849) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 138550679928886) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 53332287299617)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 8191210140627843104918) (lf 3244363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136297) (lf 6107603027) (lf 110016382146554406048989228)) (node (node (lf 30239321546787) (lf 3359091) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401632412) (lf 136903762026649) (lf 141303419117745))) (node (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 138551351017536) (lf 11879686315) (lf 11879686315)) (lf 15369609413) (lf 17248821457)) (node (node (lf 102815008792731) (lf 3457325) (lf 102815008792731) (lf 102815008792731)) (lf 12550856883) (lf 13758980293) (lf 66527500755045)) (node (node (lf 123708011454623) (lf 3408215) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297241) (lf 1531270608053633044) (lf 139104396091565)) (node (node (lf 127005338443943) (lf 3195259) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 122060489179290) (lf 1859763)))) (node (node (node (node (lf 11275534473) (lf 1153058410315055288) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222823) (lf 126454038577176) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 1135030266031079580)) (node (node (lf 118207768879251) (lf 3260687) (lf 118207768879251) (lf 118207768879251)) (node (lf 91277957943850287122169894) (lf 128657491050586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023109831) (lf 15504007363)) (node (node (lf 12684861595) (lf 3391803) (lf 12684861595) (lf 12684861595)) (lf 1499191) (lf 100949364644900102929465414) (lf 131407546245291)) (node (node (lf 12013838499) (lf 3391845) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 1108007568621101206) (lf 132507192058063))) (node (node (node (lf 13825851550) (lf 1711436586065690684) (lf 13825851550) (lf 13825851550)) (node (lf 58827026554915) (lf 136350717116456) (lf 58827026554915) (lf 58827026554915)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 84626873552489231146975240) (lf 3244315) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737416605737) (lf 138553901154406) (lf 35737416605737) (lf 35737416605737)) (lf 118761216049288) (lf 13134568224772871192612)) (node (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (lf 9076626847213796245654) (lf 1513262256791076940) (lf 68726792478821)) (node (node (lf 6778331173) (lf 3309933) (lf 6778331173) (lf 6778331173)) (lf 68723839311917) (lf 136903762043093) (lf 13577312605488510992432))) (node (node (node (lf 801725406134829203) (lf 1157563659344281824) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053937981860438178) (lf 117660227125306) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 12986944728738332016672)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1080961229026328744) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 53328528793625) (lf 3408207) (lf 53328528793625) (lf 53328528793625)) (lf 8120705081) (lf 5839151171) (lf 139104396091627)) (node (node (lf 56628540153895) (lf 3506547) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 16711884953) (lf 9445818464107209818288))) (node (node (node (lf 116558702772373) (lf 3514795) (lf 116558702772373) (lf 116558702772373)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (lf 12550824083) (lf 1712333) (lf 66527500754985)) (node (node (lf 123708011454617) (lf 3539287) (lf 123708011454617) (lf 123708011454617)) (lf 136901614182553) (lf 14295802005) (lf 9298226494919463764140)) (node (node (lf 127005875364007) (lf 3375485) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 15101288605) (lf 16712130743))))) (node (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3506557) (lf 1384489) (lf 1384489)) (lf 860289795624386718) (lf 16980336797)) (node (node (lf 47830836387863) (lf 3227913) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 138552693194836) (lf 15906349229) (lf 15906349229)) (lf 1468220762757849154) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094058533) (lf 1695823) (lf 13282196226605860028456)) (node (node (lf 1008911880453062808) (lf 3162463) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1531963) (lf 12617996333166656897094) (lf 62129856929839))) (node (node (node (lf 1417373) (lf 8389615707) (lf 1417373) (lf 1417373)) (node (lf 101716168319113) (lf 1245208) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171377) (lf 53332690034767)) (node (node (lf 118208171532435) (lf 3277077) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 14564335815) (lf 1876069)) (node (node (lf 1286293) (lf 3277117) (lf 1286293) (lf 1286293)) (lf 11437233557518980268054) (lf 13893198023) (lf 129207851638955)) (node (node (lf 12013887651) (lf 3359079) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 66526426882133) (lf 1080995317913796782))) (node (node (node (lf 5570207763) (lf 140754468831420) (lf 5570207763) (lf 5570207763)) (node (lf 10994736881380318609451) (lf 116560447045686) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570617411) (lf 1008928926708973774)) (node (node (lf 84122774184073) (lf 3244321) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 136355548954736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 58829979639883) (lf 125909249589412)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (lf 3825655849) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 125905692565667) (lf 3342703) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 16711885015) (lf 132507192107217))) (node (node (node (lf 5704425491) (lf 3187075) (lf 5704425491) (lf 5704425491)) (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 1459212463857246274) (lf 123710025179297)) (node (node (lf 50029859659795) (lf 3506473) (lf 50029859659795) (lf 50029859659795)) (lf 417827) (lf 5167996997) (lf 1108016365720846534)) (node (node (lf 53330676293657) (lf 3375445) (lf 53330676293657) (lf 53330676293657)) (lf 66524816023593) (lf 48933972369477) (lf 130307900350637)) (node (node (lf 10846928735012546469922) (lf 3424633) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 34638576148527) (lf 12765570287405265141786) (lf 1007667)))) (node (node (node (node (lf 1597587) (lf 1693419987324829752) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 100065759117336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356162593) (lf 16980385997)) (node (node (lf 47832446984211) (lf 3244301) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 7181459523)) (node (node (lf 1946378261) (lf 3359031) (lf 1946378261) (lf 1946378261)) (lf 4094107669) (lf 7449747535) (lf 109412288176133265261609034)) (node (node (lf 6644080675) (lf 3375457) (lf 6644080675) (lf 6644080675)) (lf 67624059232299) (lf 12617996333166656798742) (lf 61030076833839))) (node (node (node (lf 385055) (lf 8255135803) (lf 385055) (lf 385055)) (node (lf 792726454291169416) (lf 116559507521576) (lf 792726454291169416) (lf 792726454291169416)) (lf 7121298999747529801888) (lf 52232909938767)) (node (node (lf 963857191877664914) (lf 3277079) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 14564237449) (lf 55531981545509)) (node (node (lf 2214846487) (lf 3277119) (lf 2214846487) (lf 2214846487)) (lf 101717107957911) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 2751766563) (lf 3506535) (lf 2751766563) (lf 2751766563)) (lf 68723839311931) (lf 66526426882073) (lf 1974385))) (node (node (node (lf 82814444134824463330082835) (lf 141304224686305) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 1004422578034032798)) (node (node (lf 101715094446217) (lf 3359011) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 2031736) (lf 132503030849705) (lf 132503030849705)) (lf 12175328519692063703115) (lf 57731273482311)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (lf 35737953558553) (lf 16175079633) (lf 68727060930605)) (node (node (lf 125355869667493) (lf 3457393) (lf 125355869667493) (lf 125355869667493)) (lf 139101174472877) (lf 136904298930389) (lf 141303419347153))) (node (node (node (lf 5704491029) (lf 3260675) (lf 5704491029) (lf 5704491029)) (node (lf 7315234853) (lf 117660629778496) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 15101272273)) (node (node (lf 10404368998033204142098) (lf 3244331) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405331) (lf 7315497029) (lf 1108016365720617126)) (node (node (lf 123705863954589) (lf 3490133) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184567) (lf 1531272257522516036) (lf 132507057823949)) (node (node (lf 100616656707747) (lf 3539321) (lf 100616656707747) (lf 100616656707747)) (lf 11732417495893667069982) (lf 14967070923) (lf 1666398938913718322)))) (node (node (node (node (lf 17716936713) (lf 141303956054201) (lf 17716936713) (lf 17716936713)) (node (lf 97318121824421) (lf 117657945423896) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238511067168) (lf 1135030266031145164)) (node (node (lf 10256777044239291965458) (lf 3162383) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 15369789635)) (node (node (lf 10478020867438799962132) (lf 3506487) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1387139474911428628) (lf 6375989319) (lf 109412288167125515646877738)) (node (node (lf 87650737709102135901454371) (lf 3514795) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559979) (lf 122609976533143) (lf 132507192090855))) (node (node (node (lf 1433759) (lf 208915598884972) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 12913148743045081579550)) (node (node (lf 1253401) (lf 3490073) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 128658296356966) (lf 35737416622121) (lf 35737416622121)) (lf 114362498449544) (lf 13134568226422340206660)) (node (node (lf 4228112411) (lf 3408193) (lf 4228112411) (lf 4228112411)) (lf 7010591510958326464662) (lf 53331750412365) (lf 68727060930667)) (node (node (lf 6778298403) (lf 3457387) (lf 6778298403) (lf 6778298403)) (lf 4362575917) (lf 66526963769369) (lf 62129722695761))) (node (node (node (lf 10403111059) (lf 141303956250817) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 1490998) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 1585320401457315920)) (node (node (lf 7969714099905612644488) (lf 3195173) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 1318945) (lf 3260747) (lf 1318945) (lf 1318945)) (lf 66524279136281) (lf 5704933443) (lf 110016824881924623630434348)) (node (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022429847708) (lf 16711950553) (lf 1153054011731837136))) (node (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 1572928) (lf 11611234469) (lf 11611234469)) (lf 15369674949) (lf 15101206689)) (node (node (lf 102814874558611) (lf 3440943) (lf 102814874558611) (lf 102814874558611)) (lf 12282388643) (lf 1679563) (lf 57731273498665)) (node (node (lf 106113677893785) (lf 3424599) (lf 106113677893785) (lf 106113677893785)) (lf 106115288604825) (lf 1531272257522401300) (lf 139104127590605)) (node (node (lf 127005875314855) (lf 3219847) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 15101288661) (lf 16510632114)))) (node (node (node (node (lf 368669) (lf 136905708208312) (lf 368669) (lf 368669)) (node (lf 97318121824393) (lf 128653061865496) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 1135026967093543068)) (node (node (lf 100615985504407) (lf 3293455) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 1785946) (lf 11879702699) (lf 11879702699)) (lf 1035945575865442498) (lf 15504007331)) (node (node (lf 1286299) (lf 3440955) (lf 1286299) (lf 1286299)) (lf 30239992635415) (lf 14027448523) (lf 130307900334251)) (node (node (lf 15235063971) (lf 3424613) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 1108004270018969750) (lf 132507192058031))) (node (node (node (lf 1204243) (lf 208915598770236) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 84628054252200188107210772) (lf 3277083) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446957) (lf 1884262) (lf 62126769446957) (lf 62126769446957)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 6375858207) (lf 3457347) (lf 6375858207) (lf 6375858207)) (lf 9076653869361651826838) (lf 1513271052884099148) (lf 59930565189709)) (node (node (lf 6778363941) (lf 3342701) (lf 6778363941) (lf 6778363941)) (lf 8389107757) (lf 119311441764505) (lf 13577312605488510795824))) (node (node (node (lf 1220629) (lf 1157563659344150720) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 1585320401054597152)) (node (node (lf 7969822190145161560200) (lf 3375401) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1080969475564880044) (lf 981897982156300482) (lf 131407143526599)) (node (node (lf 53330676293663) (lf 3178833) (lf 53330676293663) (lf 53330676293663)) (lf 3825541145) (lf 5839151123) (lf 132507057873101)) (node (node (lf 30239724199971) (lf 3539315) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244527) (lf 1794139) (lf 1153054011731607728))) (node (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 47834057990211) (lf 1859683)) (node (node (lf 120407194820755) (lf 3244337) (lf 120407194820755) (lf 120407194820755)) (lf 837769598262853778) (lf 15906513101) (lf 66528037642341)) (node (node (lf 864779649745649816) (lf 3359067) (lf 864779649745649816) (lf 864779649745649816)) (lf 864792845495894168) (lf 118761551593620) (lf 9298240007367613317292)) (node (node (lf 819750800968704162) (lf 3391869) (lf 819750800968704162) (lf 819750800968704162)) (lf 105015911309471) (lf 14698586317) (lf 16577781975))))) (node (node (node (node (node (lf 548899) (lf 206716307046488) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 3539325) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 15101239501)) (node (node (lf 47832447000599) (lf 3293449) (lf 47832447000599) (lf 47832447000599)) (node (lf 8707709976289488486564) (lf 1736788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1468229558850871362) (lf 7181492323)) (node (node (lf 981886983818403986) (lf 3473717) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094058517) (lf 5436465227) (lf 1925227)) (node (node (lf 1335331) (lf 3277151) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 103366625961301253300994070) (lf 62129856897103))) (node (node (node (lf 1679517) (lf 8389615675) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 100066832859176) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171361) (lf 53332690034719)) (node (node (lf 118209782145171) (lf 3162391) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 1835104) (lf 12819226795) (lf 12819226795)) (lf 14027382921) (lf 57731139264549)) (node (node (lf 1548445) (lf 3309885) (lf 1548445) (lf 1548445)) (lf 11437260579666835849238) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 15235113123) (lf 3408231) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 48934106603545) (lf 1080995317913600174))) (node (node (node (lf 1812127763) (lf 141304224751857) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380184383522) (lf 117659958689846) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 6644359235) (lf 1008928926708973726)) (node (node (lf 101715094462613) (lf 3277089) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 138554572243056) (lf 97318524526761) (lf 97318524526761)) (lf 58829979607107) (lf 1062975421309026468)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (lf 3825655833) (lf 15101206733) (lf 62129722662989)) (node (node (lf 125905692598437) (lf 3375473) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 14564384921) (lf 132507192107185))) (node (node (node (lf 1946361877) (lf 3195139) (lf 1946361877) (lf 1946361877)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 1459221259950268482) (lf 141302345490641)) (node (node (lf 50031738740763) (lf 3522857) (lf 50031738740763) (lf 50031738740763)) (lf 417811) (lf 7315497035) (lf 1108016365720846502)) (node (node (lf 10625612834976808796184) (lf 3391829) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 66524816023577) (lf 48933972369429) (lf 139104127639757)) (node (node (lf 10847144907794660253730) (lf 3449251) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 34638576148511) (lf 12765696389844703002650) (lf 811091)))) (node (node (node (node (lf 1597603) (lf 1693419987324829752) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 102264782405656) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738221944865) (lf 16980385949)) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (lf 14430101703) (lf 7181459491)) (node (node (lf 2214830101) (lf 3408183) (lf 2214830101) (lf 2214830101)) (lf 4093943829) (lf 5302214727) (lf 109412288176133265261609002)) (node (node (lf 2886000675) (lf 3408225) (lf 2886000675) (lf 2886000675)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 13503521126143666798638))) (node (node (node (lf 647199) (lf 13946297033705294348346) (lf 647199) (lf 647199)) (node (lf 828755251310133384) (lf 117659019165736) (lf 828755251310133384) (lf 828755251310133384)) (lf 9445602264933595545776) (lf 52232909938719)) (node (node (lf 963870386017198226) (lf 3375385) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 14564335753) (lf 59930430971941)) (node (node (lf 4228128799) (lf 3309887) (lf 4228128799) (lf 4228128799)) (lf 105015777091751) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 55528088969251) (lf 3309929) (lf 55528088969251) (lf 55528088969251)) (lf 4094124077) (lf 66526963769429) (lf 62129856946257))) (node (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 131953610063926) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 1843297)) (node (node (lf 119309428007061) (lf 3391779) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607919) (lf 2064508) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 57731273252903)) (node (node (lf 14966579351) (lf 3162443) (lf 14966579351) (lf 14966579351)) (lf 66524816023607) (lf 1080987069898670284) (lf 68726792429645)) (node (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 16711885013) (lf 141303419347121))) (node (node (node (lf 10182981046451145187346) (lf 3293443) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 17248821465)) (node (node (lf 10404369013426501156891) (lf 3260715) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3959840803) (lf 12249124497688531386436) (lf 9076870067985174806694)) (node (node (lf 106113677910169) (lf 3539285) (lf 106113677910169) (lf 106113677910169)) (lf 101717107875993) (lf 1531272257522515988) (lf 132507057823917)) (node (node (lf 127004935774371) (lf 3162491) (lf 127004935774371) (lf 127004935774371)) (lf 11732412989545260630046) (lf 14967070875) (lf 2023651)))) (node (node (node (node (lf 17717067785) (lf 140754200477912) (lf 17717067785) (lf 17717067785)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (lf 11806208974138999439392) (lf 1008926177527169180)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 10805813403) (lf 3522871) (lf 10805813403) (lf 10805813403)) (lf 1387141673934684180) (lf 7449731143) (lf 109412288176132714901618730)) (node (node (lf 11208532131) (lf 3539297) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 1108007568621101254) (lf 132507192090831))) (node (node (node (lf 1695903) (lf 1711436586065690684) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 9445602263833815416992) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 3522841) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (lf 118760544960648) (lf 13134568226422340206628)) (node (node (lf 6375596059) (lf 3440961) (lf 6375596059) (lf 6375596059)) (lf 9076653869361651925158) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 3020234789) (lf 3178861) (lf 3020234789) (lf 3020234789)) (lf 4362575901) (lf 123709622509781) (lf 62129722499121))) (node (node (node (lf 12013723795) (lf 141303956119745) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (lf 15235375299) (lf 1585320401457315872)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 53328528793629) (lf 3342667) (lf 53328528793629) (lf 53328528793629)) (lf 4362543145) (lf 5704933395) (lf 110016824868412175078228012)) (node (node (lf 30239724216359) (lf 3424627) (lf 30239724216359) (lf 30239724216359)) (lf 1135012671898615964) (lf 15101272217) (lf 1153054011731837104))) (node (node (node (lf 85772108734610) (lf 3449251) (lf 85772108734610) (lf 85772108734610)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 17248821409)) (node (node (lf 120407060603027) (lf 3457327) (lf 120407060603027) (lf 120407060603027)) (lf 12282388627) (lf 15906480331) (lf 66528037642343)) (node (node (lf 123705863938201) (lf 3473751) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184553) (lf 14564368581) (lf 139104127590573)) (node (node (lf 127005338427555) (lf 3309947) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 15101288653) (lf 16712130791)))) (node (node (node (node (lf 630813) (lf 1153058410315055288) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 131951596797976) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744825) (lf 1135030265628426396)) (node (node (lf 118208171548823) (lf 3326223) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 14027382981) (lf 15772442819)) (node (node (lf 10805813397) (lf 3522875) (lf 10805813397) (lf 10805813397)) (lf 34638307581975) (lf 14027448519) (lf 130307900137643)) (node (node (lf 11476983971) (lf 3457381) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 1108007568553853078) (lf 131407411994831))) (node (node (node (lf 1543675923) (lf 17249050861) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 1376296) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 123710025162911)) (node (node (lf 84628054252196339615170568) (lf 3490077) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446953) (lf 131957099724906) (lf 62126769446953) (lf 62126769446953)) (lf 50032947060803) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3490115) (lf 10805829787) (lf 10805829787)) (lf 9076653868811560468630) (lf 14027448525) (lf 59930565189677)) (node (node (lf 10773348923201055662114) (lf 3162479) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8389107741) (lf 15101272279) (lf 13577312605488242360368))) (node (node (node (lf 1677893651) (lf 1157563658807279808) (lf 1677893651) (lf 1677893651)) (node (lf 1053944578930204834) (lf 123157785346106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 15101321433)) (node (node (lf 1269787) (lf 3408169) (lf 1269787) (lf 1269787)) (lf 1466419) (lf 1053955576194228418) (lf 135805726941383)) (node (node (lf 35736342732825) (lf 3211601) (lf 35736342732825) (lf 35736342732825)) (lf 8120639529) (lf 6107586627) (lf 132507057873069)) (node (node (lf 56628003266595) (lf 3252619) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244511) (lf 52232909905947) (lf 1153054011597390000))) (node (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 56630151012419) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3309873) (lf 120409073901723) (lf 120409073901723)) (lf 4094107699) (lf 1679557) (lf 62129454227497)) (node (node (lf 1008894837821505688) (lf 3391835) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1116998273120780440) (lf 1761367) (lf 1957999)) (node (node (lf 1035923583082487970) (lf 3416479) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 864796144299327662) (lf 16980336853) (lf 16577781943))))) (node (node (node (node (node (lf 141841429446674) (lf 206716307046456) (lf 141841429446674) (lf 141841429446674)) (node (lf 31339370061863) (lf 3383707) (lf 31339370061863) (lf 31339370061863)) (lf 35738356260913) (lf 16980386005)) (node (node (lf 30238650327059) (lf 3178765) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (lf 13893165251) (lf 6913024067)) (node (node (lf 1286173) (lf 3506485) (lf 1286173) (lf 1286173)) (lf 3422855189) (lf 5436465223) (lf 59930565173323)) (node (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (lf 67624193466427) (lf 12617996333166656897046) (lf 62129856897071))) (node (node (node (lf 1679533) (lf 8255266907) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 53332690001999)) (node (node (lf 118209782210711) (lf 3211543) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 14564253833) (lf 59930162520133)) (node (node (lf 1302559) (lf 3162431) (lf 1302559) (lf 1302559)) (lf 105015777091763) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 8338730055520019054755) (lf 3424615) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 66526963769431) (lf 1080995317645164718))) (node (node (node (lf 3422740499) (lf 141304224751841) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 1008928926708908190)) (node (node (lf 101715094462601) (lf 3293473) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849709) (lf 1966192) (lf 132503030849709) (lf 132503030849709)) (lf 12175256455500821782594) (lf 129757741613220)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (lf 8120639543) (lf 16174948557) (lf 62129722662957)) (node (node (lf 94569275629730) (lf 3408241) (lf 94569275629730) (lf 94569275629730)) (lf 139100906021037) (lf 136903762043033) (lf 141303419363537))) (node (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 1523770) (lf 7315267629) (lf 7315267629)) (lf 14295802051) (lf 123710025113761)) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (lf 3959873587) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 10625756950164884652056) (lf 3424597) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288719529) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 10847144912193109418018) (lf 3473785) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 11732417495893935570974) (lf 12765696388194831515674) (lf 811059)))) (node (node (node (node (lf 13020446866) (lf 141303956299961) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678582280) (lf 105563317338136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568176) (lf 16980287693)) (node (node (lf 10256632915856673923090) (lf 3293453) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (lf 15503843527) (lf 15504023779)) (node (node (lf 4093911069) (lf 3424567) (lf 4093911069) (lf 4093911069)) (lf 1387141674337452068) (lf 6375989323) (lf 109411845445267746617638954)) (node (node (lf 3422871587) (lf 3440993) (lf 3422871587) (lf 3422871587)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 13503521126143398363182))) (node (node (node (lf 647215) (lf 2072701) (lf 647215) (lf 647215)) (node (lf 828759099802173576) (lf 123156577386536) (lf 828759099802173576) (lf 828759099802173576)) (lf 9445602264933595545760) (lf 12913153249393756454942)) (node (node (lf 963870386419859607) (lf 3408153) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118761216065732) (lf 57731139018789)) (node (node (lf 6375612447) (lf 3350935) (lf 6375612447) (lf 6375612447)) (lf 105015777091735) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 3020202019) (lf 3391851) (lf 3020202019) (lf 3020202019)) (lf 4094124061) (lf 53332287332377) (lf 62129856946225))) (node (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 136351656640566) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 53332689952801)) (node (node (lf 101715631349897) (lf 3457315) (lf 101715631349897) (lf 101715631349897)) (lf 106114751766697) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 14966841503) (lf 3195211) (lf 14966841503) (lf 14966841503)) (lf 31339772715033) (lf 5839167571) (lf 68726792429613)) (node (node (lf 25841275035683) (lf 3506545) (lf 25841275035683) (lf 25841275035683)) (lf 864795044787617948) (lf 14564368537) (lf 132507057660081))) (node (node (node (lf 86321931657363) (lf 3326211) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651620) (lf 136352327729216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295867589) (lf 15101272225)) (node (node (lf 87421711769747) (lf 3309867) (lf 87421711769747) (lf 87421711769747)) (lf 3959840787) (lf 14027432139) (lf 62129454243941)) (node (node (lf 123705863954585) (lf 3359063) (lf 123705863954585) (lf 123705863954585)) (lf 136901614297257) (lf 12544182333624451366932) (lf 139104396091597)) (node (node (lf 100617059377319) (lf 3187075) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 14698504347) (lf 2023603)))) (node (node (node (node (lf 11342651529) (lf 140754200477880) (lf 11342651529) (lf 11342651529)) (node (lf 92919941079177) (lf 125354526933016) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 1135030266031145116)) (node (node (lf 100615582834835) (lf 3244303) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 1753174) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 15772475619)) (node (node (lf 10537361557) (lf 3359035) (lf 10537361557) (lf 10537361557)) (lf 1387141674337337364) (lf 7449862223) (lf 131407546245323)) (node (node (lf 11476967587) (lf 3375461) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 999917878962077846) (lf 132507192090799))) (node (node (node (lf 1695919) (lf 208915598884924) (lf 1695919) (lf 1695919)) (node (lf 32438747488291) (lf 131952670539816) (lf 32438747488291) (lf 32438747488291)) (lf 1597507) (lf 123710025195727)) (node (node (lf 18143619751945) (lf 3162395) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446959) (lf 136354877866086) (lf 62126769446959) (lf 62126769446959)) (lf 118761216065672) (lf 13134550210374361710628)) (node (node (lf 4228112407) (lf 3522881) (lf 4228112407) (lf 4228112407)) (lf 9076653869361651925142) (lf 62128917192781) (lf 62129722712109)) (node (node (lf 55528357437477) (lf 3195245) (lf 55528357437477) (lf 55528357437477)) (lf 8389140541) (lf 14564384981) (lf 13577312605488510992464))) (node (node (node (lf 12013756563) (lf 141303419248833) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 1017924579749298371) (lf 1585320401457250336)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864788446912544936) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 35736342749209) (lf 3490125) (lf 35736342749209) (lf 35736342749209)) (lf 4362543129) (lf 6107619411) (lf 132507057873125)) (node (node (lf 56628003282983) (lf 3473779) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 136904298930329) (lf 1085498367919390896))) (node (node (node (lf 116558702747794) (lf 3482023) (lf 116558702747794) (lf 116558702747794)) (node (lf 15906218155) (lf 119860995244116) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839618) (lf 141302345375905)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (lf 12550824099) (lf 14027432133) (lf 62129454243881)) (node (node (lf 123708011454621) (lf 3490135) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184537) (lf 14564368533) (lf 9298240007368015970476)) (node (node (lf 127005875298467) (lf 3342715) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 16980386011) (lf 16712130775)))) (node (node (node (node (lf 630829) (lf 140754200232120) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 136349643374616) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 1826911)) (node (node (lf 118209782161559) (lf 3522835) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 14564253893) (lf 15772442787)) (node (node (lf 1319069) (lf 3178813) (lf 1319069) (lf 1319069)) (lf 11437260579666835947558) (lf 14966989007) (lf 131407411962059)) (node (node (lf 12013854883) (lf 3506533) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 1777753) (lf 131407411994799))) (node (node (node (lf 1812111379) (lf 17249050813) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 102266795671606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 84628054252200188107210760) (lf 3178785) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11215908654132681343016) (lf 138554169589866) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 58829040083011) (lf 129757741859012)) (node (node (lf 10805829783) (lf 3178821) (lf 10805829783) (lf 10805829783)) (lf 1515577) (lf 15101206735) (lf 68726792478797)) (node (node (lf 95119098552483) (lf 3285391) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 136904298930391) (lf 13577312604388730732592))) (node (node (node (lf 46730922074131) (lf 1157561459784024256) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 17248821471)) (node (node (lf 32437539397651) (lf 3424553) (lf 32437539397651) (lf 32437539397651)) (lf 450611) (lf 1679437) (lf 135805726941351)) (node (node (lf 53328528777241) (lf 3244369) (lf 53328528777241) (lf 53328528777241)) (lf 8120639513) (lf 6107586579) (lf 139104127639781)) (node (node (lf 56628540137507) (lf 3375481) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211759) (lf 50033349713947) (lf 1007715))) (node (node (node (lf 47830433718291) (lf 3178761) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 131955623329876) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 7181475939)) (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (lf 3825623077) (lf 15906480325) (lf 66527500738601)) (node (node (lf 1008911880453079196) (lf 3440987) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1116994424628641944) (lf 48934106488855) (lf 62129856929895)) (node (node (lf 1035927981531660455) (lf 3441021) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 864796144299327646) (lf 14698586269) (lf 16577650871))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302447f4cad8a9e15b2611cc230d6932ae59a86b495cb1fac572880a995307dc3744ca789ba17c249bcb95062d21ee43d8936994b0b9c1904ca38de22012650c31f040a103a64fc55910c532760428c9b87b20c8264cc1d90da9325e2a985551609325633f873b08c21aca649c845102d324605f8c8f9216281c4564c8d90520b9c3f54c8b8cfe1cc437d86b290cb27cc4324c8982c2225644a8030990f09a41318414990b0214191471585be0c82272c7150e1a13942634c8382b60f842094c8180ca0c425dbc069176d31fe1d4841098fb0d6463dc2e107520c3a443c887004131b61db835918da20da574cae913c531e62a78c7780d215b263ac35f10112e26172886296172e24359486390c62c2a639cae912cd31c64f48c6f971a15b2636c9ff18d721d44f1880898d320cc439c87313f5319e1db883698cb01a41884c638d662ba44cd4c61846a08f42f285e101c2039c62fc4c509822c1262ecb7f0d6925364f7894c98b71134278847698b3213462b860f1721315e421861117a52fa62a48be898ab01540544c5386ce31460f9822e97230f345c84c4f89f613dc35f4c4d83ea1ba2625c79b03ea1b92624c3670669311e3058bb1108618345c84c1d89323072622c501005218343bc4c418ff6125c62086e30b3a1e6c3cc8c43814e00e2620c00d092e1b8c374879b03f530fe27e8476987b1e6c3ed4c3b986630e63ba8b1c986f1a3c3614c3598661dc458e4c3390860f2c58e4c31952e16e45424c2f85be294a616c5990946167209fc13f029610c258ec603163930ae293851b0fb530a62ea8678981f123c3714901981e24025fec5bb0b352d063cd8b40921324245fe8806984f047c5e94c2586b22022611cb35100930863ee82a10fa5307e140802890e721cc4f08804983b1e643714c1b8e5e1afa60cc80d182f2e044f04c1584fe00a2609cb810ae5304643e896f0b05303e4fe88dc981b281c4cb497393ca25ca605cb1f0b053026503896e980f2d4c4cb492b913226fc4954c058d221fca601c69118031d5c3604bff914a27bc45f4bfd90f627aa4c1c9ef13052fee164842a913b2624438c03110e222725fcc5570c4217925fbc0ff0be125964b289fd13192fd616f831297e703fc1d24bf18ed600a2472c87b11c9237e4f288de97df2b9c41b4bed88e61afa5f5c76f0fb92fa63b587dc97a71dbc5e94ae795ce240a5f3cae712cd2f9633e86d097770fbc5dd4be383e61b925f0c4910dc52f7e5eb88ae97bb0aa401c4bdb90ea263a43cc96b106e21e45014bd997ae24ca48fc91f077d2f5e4fe890097ab18d42cc499993fa26625e9c77100512f4618f8aff11b522ce4c988b2979f1fdc5a74bcd9216281c4984bcb95be2f2643a89e2916f27bc45b4bc793c6279449a4bc5829e10025e1c2f1078a0e7a5e0c7430dde2d425dfc2d508652ef61b78bbb85e20cda5dcc9e713521b4a5dbc54f0add23861d5883690ef21dc4704bb58fd623fc50389d0976718fc26b85f097631dd40144baf86ea205a5d6c4970b392eae41b8ba993c22e9e4fe89fa974b1fdc2df8ba390aa20525d0c5b910352e7e43989a496b72d6c1064b9d8c8216725bac31f16ea242a5cdcb95061d2e6626c85f0972f21ec4844b93972625925cac901172721cc4f0880897230f2c0144b8f93c227f44808312971b21e44b54b8b909220625c4c56f133b26744e68968970f0c4c5c2c96b1707264c4834b8193fa25925bfcb2712092df6234800e96f71b445bccb5313bd2dde4f189e513912dd643e89df10112dce4248b7186d6205a48bc87d122d2dbe2488b5c96b72d6c4704b6d8ebe210a5b5c5cd10292da624085830a2e1b425b3c853102d2d963478b6389221ba24a4c9dd12912d8634287ea96bf155c31584810b052d762db859a96b721dc4f3880a96672ccc4804b598ff612442e1859a91db22ec4df88ec96af0b841d8830e96ab0b7c1a181d906261b5447f8b53940e268a5a8c67d0d692d3e2dc8598969b0a1c11f4b4b929a27bc49f4b498d861b0427f876d00512d1e2958b3c968b09543964b4383da1ba25a0c79900712cfe3fa87f2967b0ab401c4b3b86821bbc3ef82bd03b206e4369820b1346281c46d4b39848e0e8259bc6950fe52cd64cc8b3393fa2782598c08d01162cba4d4c9cd13512cbe0ef81e115db2bb40034b2d80b60c4a595c3f3073d2ca64f386b3164f21dc4ce4b25810a0c82591c1d9063d2c7e58f896e964321cc480831090cf219c0318865000d2c7e43e89629607001c0dd8b02963b18040144b1b87920f1c0144b1985ee2c5e17c800e962b1c9c396828309ea00a2589c2a9034d2c460e681a9034d225644a8b0f804222264338888961b1dfc3694b0b90c2001a584c69d09b21caa583c06300d62c160038b03804221844f7888696030c7c4ef8aff940e242a57ec6fb0d692bee3b3876500512be63f887ef15b92bde3a18af5876e20d2579c4910b292bc62438aef89a6115a576c03110ca27cc44a4aeb912a00c2574c83315cf21d44ff4ae593a2281c4ef4ae386da0362570c09f0b352b7e37a880695bb07cc3744adb8df6201a56cc34d10112b5e37a880495ab0d645204ad395a62ab455b86ef15852b4e5698aa70dea2aaa569c6f10df62ad2568ca8b0b4e2a72567cacf15a229d42d38a7895a316b42d18a88959f2a0454985a11541) (ReplayFast.packedGroup 6 0x247245ac939116913b64c984ec913f264c44f41139326044a49ec993130124ee4c98976889327342244299939a0a62137c9cd04dd064e4e68192905b27c441648f593da20b2479c9f7105923c64fa882c8fd7276c3f548cf93b21faa466c9d50fd5232e4e887ea917b275c3f5451992b21462276c95709d9112649d8448913f24f4224429991ea0a6244dc8f3053109be478826e8327233c0c94899919a064a448c8cb0325044e45e81128097227c0254031913600c2446c8990061008644880209117222c010486f911a0082003c86f000d21b6436800690d721ac003486990d2001a6a3c50100512d1634f8b4498c320a46304cdb8cfa351a02bc05719b5331e1af8cc6986b213461a4d5b8cfa356a6fac3791b4d0ffe17983fe9b370de46cd4def8ffa37ba6b7c7fd1add30363798c0c98971a6c6254c4d8d3631326f9c5a718492ebe3fa8bae96871a6c5a14da384e6368a1fec7f707f92dbe4248da8969b1fec5b7426184c22d326a4c4f11a91218600381bd10c227bc4684df184e20b6a6f7c2f11add37b634887610d8137ae0b18357082137a6092861d004e0f526f3c01701b1379626b872a984f309c21a4b6189321bb24e9c9fd13a62d826f1c759108537860b984349bbf14b428f87da9bbb1f5429087dc9bb7135c34b879d0e49376600b84b69baf0d1459249b3939a26ca4fdc9fb1011375600b80da9ba707140144c1d8ff630725f0c7fb17c1240e4f28902938b1afc4e286c09ba31fec3f949af93fa26ba6e7c46908ad27ee4fd89e09b9b05241cf4dcb8aae29d2613cc27108537263ad875d0051371e127839c9127224c0184dc584ee09626e1c3bd106d0a5e14b8295063d370603283bd062136fe58c80f9073d223e0108987111d36f62ab85829b771f9435940f981f2003a6dcc733106936de3ea84fb0fb536d60a184329b67110c3684db18cfa29ea495c92b00612196432800691130afc010888911f136be0108463111625064ee89409b5b0a2c144831e9b57094c1ce4da9878a210a6d3c5d9103d3696027811700ed368e0cb81c89b43005c0684d9f88f212da6cec19f033a0e726cdc0170bb203626ccc8231065365e19181a9039a08a24fdc9fd13f620d26cac1df0d121b4a6c9c7850f0e00c449583e8903b1fdc2e1881c9b2309541ce4d8f8912166a6c6c7f719a9362e3fb881a9b1311a435f4d87835208a2692c2f91a49361609e811502f9360e0b880fd02a127160e08b7c934727144d14d8189aa115a53bc55714ed35fe42b8d7d8a961f6a6bdc7b9106a2e9c4e34d7988e21afa6bbc3a5073a046458a4d758062224c43f4bf18eda2fc26b9c2bf0062224c47b494593de25126b8c6b50d761a042314d6f83e60cd25a7c6fd19690ffe0fb833c87fb052c0a78b4e86770ffc01983fc86670cec3f7833297c71ff45f14d6d93fe263c41b810f0ca932a634d87fd195135ae1fd8b4697371f8c5cd4d6996660c3a6b3c6110c1e00a26b2c60b0c1a00a2111c2230971358e31386591ac3141c2c14d5f804a009c1e74d5d8b4232ca6adc6f1100e2de436a4d598692355e1738d5587b20c7a6a9c9d30fd535460e086c09a9f1fdc2e18814947f0b8416f8a3e9a9706e46a58c0c9a9b052c2ce4cbb8cfa19fc5594c8d991a32ec65b489393de224a6a5cb7f061d352622684dc9a8f1b4460386b29a8b1fac65d8582937b27bc4de4d438062023c44c89bf11553506170830e9a7f15ac4ce86b69a7b208439c88329a77073436a4d39857a1efa69bc6ef0d6534d64198be70ad5259e4f289669a671f7c4194d3185e21fca4cdc9e5133522c64f288b09a5f1c8c2f84d2d85be319c1a08d2a9a4716dc6914d2b93fe243c190491592722452653c00b00a6329a694c7fb0016125c054859c9a4f0dcc2154d1993fa3462692c053073d348e3fd8af29a43160c3688d1f935225d268ec7f51029346e5d488069a3327ec4194d1788f2160a4e5c9cd139534564028b83982e15aa4b5c96b17060c42689c4590ad534464f0880a9a1f1cc46854d0d95fe258a685c67f0d6934261908b31063d225e44b80309a0f2dec40249e382c619544f1880c9a0b196c4c8c9931321340e41087331065340600580ff194d21d643a805b12060c4267fcba910750e6e26c8b09073617c267ec7430d6533ee2ab8cb699eb058c65b8cf50ca933e639786c099ef20941d8883691c320944704cf59812262a679cadb0e862ba264cc67d193133c641b81b919df28145cb830e938b281c4e24ced95d2201a5e5cbcb13fd33ae5d3898c99d3206c1b5885c99cf1dfc34286d099cb0b7c1874ce385e20e72670c72f108532c623c8cb099bf016c66e4bfd813e2ff25edc5b317b5337622c857a99b732f43f94c0d83722d42485cc0d121533662d6880499af12442e184b699ab170c40d4cd38b5a2b5a668c0690625333e0ec86d2973f07643f586d3173e274a487c9e5121d269e4f289a690fb1fac4e8887d11fe265c18985690d6d33362d8806919972e4c2b64cc9813e0da406c4cc78b6201a4638880a998b027c06c4cc388f23042660c9771326244a65fc0cd0192016265ec00900161a8265dc97113fa274a5edc36502c6202432a89e397b6278a605cc0b195932e660489de996f02142c3496f810a21f44b78586995f32bc1884cb5857a1ee2659c54f0ad532c63be86d0995f)) (q (ReplayFast.packedGroup 6 0x1b04421827f1acd32362ab840516e239245298e5715761a146468a230ba2393a72bc7f516d5307e23988150fda1b0c35f8c410ee6307a5b8c7f916e1389e34787f50dc500ee0228acd1c3a38cc1708acb154a28f454b8a9b06ba169c2ab880913c22f5c4ac867b007631f40d484730d8500ee2ab82e1147a0d7455285a7101227844ac89df1812160c22285870cf627a44c88a731c923914342868d15763164563803b0ffa294c0458e591c4d00ee55d84790dc61ba415587a50a06149c72b8e270076022c00781f714a5396629a86529caf11b422b4e218d1e1afa022c045156128b63fc8818808b0e0c7108045159a2a5c7198e5715360b842ab88cb13be2b2c51e835d1459395e552867f159628f472489e5166637ca022ce1d152e011454d4e5580da394643588a2808b01142cf8557154a16a451e82e11c66394453989e511fe232c33e8e539a3a2aea728ca231c9f0ddc40f493d8ff220641b58371141d01167198aa5008a2b342ab82e11c9e232c46788bd1a8a262c47f893b127a161c51e81b913ca39246b385e10caa1794630825f09861104260812b01c2039c587888b10d22bac0e781929c9f28f433f86830d020b841eb8e4913ca0d541d488ff17ae245c499838f071a103c07382b3057221a447582409c9b1fe42e88e4b86e2206271dc07b066d0e160738b04808b28f47198045159a0b842ab83851196233c4ac88cd1a8a262c47f893b127a243448d86530caa27942c385e50bc2141c2708153025629cc07080e708823924630838d074e0eb42178431110e0cfc1b582b11126218c5298297039e226a1c2c5570cf619fc3088e491582359c4f28afb11fe210c49c82750bc212ec395426f8ba238ea022c2e10aae38cc02288cb119e256445e898b11fe24ec49e89e50b0e29cc4f281b905c2155c2f285e10caa0e1418a8d41016a0cfc1a1826e808b2b3433f804517ae2794724cac11c8a29ca022c67f0d061a042ab8e3312e226342c18587026e194c2838ac11c8a29cc4f283db11fe2bac49c8865008a1792723c3d914e53916308860f15f6390e5c888429c73255c2f28e390bc139061ae82e10a9e20244f089df13d22e044ac8c091322160c71886529c7f0af44e64e3d88ca001c4a14e31888a141c2b6856b00c6139c7184e3b86ee2062710ce2114cd38e62c185871c6a04c44ac80e905c62ffe43488b884df03840728971131a194c32a815309c214140b28bff117e23042c2842f086625344498b0f08820e9c15884c904761cf41374e3786e2205a710ce331c4138d633e86831c5138ce4158a9a9c432a147108ab09c63119449f894510c61a242424e219536388451e4e2b85e607f2710ce21152e16845524e219c3a2a5c552855105c238ac4b8898d0b06161c32986550a0e04ac710834306aa0d6c5ff85e512fe259c71988cc97ff04ac07080e702ca2ffc0474e218a0e06e42a88e310d021a0c719896312da24e45cb85e50bc2350407080e709c23882719c6830d0219f465680631c4d38c60dc855105c2233446787eb12fe2e345cb85e50bc232b44f28d4101c2138403483ad1c5f0594716c86f118938ae2a882e117022f5c4ab89590ad632b44f285e50bc219f434086830cfe1184035806900c6039471485831812262c32986550a0a254e0b284c912a62312714c50d1c4f1214003894a9c4b0b845c08bd712b20c4c6a086810d0601ac03183ad10c6221c711c4610ad538861d68b049c3f155c2c34a2986b20d7451449e58752279270ecaa5152e188454d4e1b85ce0c7a70cc2490e51385e28f8529096d38561ec83ab081d2b4612a8d76945b20244038ad10dfe28bc2d38a2c9c2714dc29a88948b1702142c54e1195621bfc51e4e0f854e0aac0d34e0d84aa37243934e0b9b921c92704c5290a4a115a32bc1630cad381e6ff8e0595821ce45584e0395822b1c55d8e018efe1c2a6ffcac11562354e33f86b2957b354c55e8739155532665588a3d157632645294dfd8a5a1e9c322c0330c91190e32280350c8537ee4128a669bf31a743f949fd99820c8a4fbc9fd13ed37de0a680b09be31a643714aad8dfa1c045564d538e661d0c55449fd93fa2a242d58a149a971a74623c69f001d2d0e5a188329883048c2bd49ed8bf627b25e1c0a5066d2d0e411882514b5281e138872693fb169c2d98a1293ef2a8454985a9143d27d61d888250e8627bc573883493e71c944eb877a93a3065c4e849f18e02201a4f7c1b916ad27b62f585ff13ae00a24f2c2e106aa06e418749dd87b20d2420749db89b2115a4ecc5cd1035275e39282770e5927560b183610829274613981c6939b0b9c1ec834903b20c7c4dfcbcd081d26de0db8b5093271bcc6a549878d3231024c0c84f188d0ffe3fe83fe92fb0fbc5e1497b8fea2d0a497c29b1be100864978020800f24bc00348c9925e2322018c987006121b64c3886c918f261c4634885930e2212446c9bf111921be4df886e90d726fc4354953937e254a434c9dd10d123564ee88d49153277445448a193ba2282441c9dd110520b64f9882c92ef27cc4db494f93e6253a474c9f311d1234e4f988d291eb27bc47a492793de249a473c9ef11cd22964f788a4919b2794466495993fa354a44cc9fd1131255e4fe897c923327f448c48cb940e232a448ca07112124e6503897a809724e4025491d9272) (q (ReplayFast.packedGroup 6 0x20a45608a3d06ba16b440489e117ae11ec53989e518fa3b2e55881a91a771d7c3a9c6910d8111ee51e835d0b5a20244f08bd71cd63adc4f4899113ce21dc4cc89df016620a43ef82e118762ac470881b912121ad435b8313074e0e2c230845f00c6221c010888b10c626ec44188910ea6004c0e8821114a60ac43da83690cb6054c21a410985c228f423d8acb02120d541ad8a731d96288a084ca3d08f62b2c1708eef0212288c0348d3b14e63bc61d48ec09a7734ec77a8ef082133bbc51e847b15960b842ed8ecb14e60ea474f8a970b42153c71b8a5302123adc7358d41062206a40d580631dee3bfc4f28ab09dff19ec360875f15823be477ec6851df71fd455d4ef98bb2205277bc3a905c22334465891b126a258c1c78eb91ded04262d083a905c223fc4838bd715fe245c5c6893306420c7c1c78eb90822103c04581d102120ae477bcee901d53b2e05988191d963bd62a78a969ddf28f423d8acb05c23bbc2d085af152e288c69d8e4b1de729cc1ec8a529ddf28f423d8acb05c2353c54b854f1dde288c0348ef114e60ea47764ef19876180c6198ab115f606e456083130cfe2ed2777ca3d08f62b2c6a78a970a9e0b840598ecb14e60f645298e378ff238da776c96b19593b2e51e8c3b0c0630cc558872f15f606e47658ac10cfe3bae46589970d69392e3fb85c71c9534ee61d8603103230d46198ab114462b1c3978afb037201a437e8ac1062619fc62e4c1f964e1ad223dc2e10bb60d742d6880913c227ac5c08bd71232389443d8eb71cd62ac461d8a73075231f418881ab00c63ba423d8eb901d60e3a23dc35d0b5a20244f08bd705c238945588c3b14e60ea4188806900c631f40d58e6b1d6e277c60483d907b60f7469d8ed9152e189c2a785870b06023c23d8c1e9dd322e445d886908b621ba69dc35d0b5a20244f08bd705c238945588c3b14e60ea418880691446279c4d483d707b2294c04f87ff1dc2171455d859b0df211e42448ee70fe60cf433d8d3a9dcf0bcc17a800e9dcb17142cc4ee38c7e00e2770c5c50922166a76fc49900713b76146829504153b662d6880913c22e0476c4edb887e256276cc893112e221c22d8ed710d138965eb89990b5a0b840dc86ff0ace389276bc55500c6332a22dc55308b615aa650c9df13d62bfc43d8ca09dab1ffc7404ed38ad619ec768c4590d893b3e2d688089d9b170c68e48ed81d623b41204a8f8cfe2a3a40cc3770fee2062765c6fd0de630d450e8ab51d93176468e4ec78b8612e2762c7b90f6e0ad47094ec38aa61a2c4664ec180d237ac75fcbd906213af634f824d0e4d3aee2a785869d730ea40ad84109d6f0b841d78eb580d60c42759c143086130063478c009d631a443b186c49d5f1a3c3604ead8e8a14dc3db490983721bfc4848d409d5706e435d4ea980762b34753c5fd15093a8e57d8842807700ec5524ea18d0e1a245764e658f261b8a40cc5c7103100ee1708e65007638cc51e8acd150a2a6c2a88d4f15960d742d6880913c227a45c08bd712ae25644c88c770ada15ac74e867b00d6018c21f8ea10c4a3a8c5588ea718fa35041d38b6d15821a344358863118a221c0b284e70cb53a9e22c8ea583521b0a751c1b91c493a8621f85e10ca6138c2828887129a218c34684c89d3f1fdc2e388149d3b0d74735c2e11cd5159e18987e50ace1ada74dc8070dfe1be43808a7b14fa29fc3fd868f09222f843b4879b0dd21afc3608469032a003c0fd8e9985ea1fca74bc1ab036a325a5c3c069170e31da74ac459186d3a4e2a9855510c53a4604f80d498ef16bc63b4e8f8abe21a2746c9571d0e1f942f24e8b8ea600844dd4205840a386a570c7ff15c13a160dc8e869ccb399401d8e3315362b347428d4f15953a264ea89dd14460dc45294e8793322f5c35b8cdf06253a161708ab1147a06e42b08e1106ba201c4f0899917ae27941878e49075e0eb433f8e7f0d6a1adc39d8dae9d0716ec740c09f0b3139fe3458e7d8aba256273dc1650cb539de4d482e10d0a25642af855d1cea1b4c3c5889710d208f40d581929ceb075c0e98aec9ccb399401d8acb147a2b341ae82e11cee2aec37c880713c22f5c23985b71cea15ec539805b07520c4273cc893127d39de3478e729ceb183c6b38b910eea210a739cd23169a2f84296814d0c8d39c636186bf0502071a737c2bd081d39b604f83369cd70eb4734c1b5061d079e108820f030e079a733c945127d3996720803a9cc70af44ea4e418b7231863fb8814808b157c2ae80e515d900ee022803b159a1a8c70e8e3318c22b3c5658aa5147a2a5c7208a849cc30d744044cc399862022608cc1113bd330e66189de98c338747198aa5152e2a1454d85a10a9e0b8472f8ac118c21a146a28959119611e44b8898d12c6161c32986550ada15ac29880b508b212bc2ec8a2298c30b8454b8a850a9e2a942d08abb0fea205c6308a2300d232b44b18c091272232c2c185870bc21a2c346807f1c51318619f82e106e20ddc5298a7307b20ea46308967120615ac7308d4098c3246c4bf8c610719398622c81a9186d397e348875f10861afc27e8c8d824a185260fc86b115500ee022803b159a38747198a3d152e2a6c646859f183d32361708557191a29cc1d483551cae2aec72c8ac10d0a232c47f83111cbb173472dc47300b615ea72cc6910ebe) (ReplayFast.packedGroup 6 0x21a2650c85f080a2b1c5528a3d15962a1474d89df13c22f5c4f48991016e30242d68e4d07d6111654b82099c5a3aea05bc5ad1c9a0d7417080691ede0c4c1d48a73109a2b1c3808f51198d024e51e8acb06ba2b34170803b016e213453983a912122ac43b48f7713c227a44f58bd7116621ec63e84450c3e024c5118e5b172a294c1ec8ca0812729cc1d482e1147a2b2c1ae831118fa06ac55280b30b66058c6f589d500ba0e041eb83d907ba082452980bf00f6396c2be87ff01260cdc4538ee7086e219272dc5fd1c3911165528a3d15960d74566803b016e213453983a912122ac43b48f7713c22f5c2b08bdb144617f472d8e331536111454b4f77900e3a7637c8e8d9e7a2aea72dc5bb147a2b2c1ae8a730752242455882e11cb60c42222c3a906ba0b842d38df30aae27844ef88cb17ae255c6048c7d06223d242c181ab1e3e111472a4e7782c2195205bcacd016e2a942fe8e33153618947bb40b7959628f41ae8ac70e02201c4f08bd7159a158417080b7144639dc55881b912120c4c1d785fd1c662a6c2e78e8d1d0e039c34086831ca939de5118a3d06ba2b1c380880713c22f5c170803b107a173c239857b00b601c418981a90d8a2cb63498695001d02de51e8acb06ba2b1c380880713c22f5c74e89e91322279c43b8aa505c216cc6408b2d156206e418986550ca6056405b8e13056a0842596caa5147a2b1c565870106ba201c2d980b3003227a44c88acd1efe2cb40ac8654965b279c4f4899113c22f5c415847305c2359c32985310a6a3e0454b85b7165a12c456084911cee2aea7c0c9e91322194c29889df1812155c2c1847909653dfe5668f7d8bfa2a6a7bdc03d01213dde30f8acb147a0d745638701100e27841708f77156206e42fe8e1d0b6e348c7438f798cfa2aea7bbcaa51596187c51e835d158e1c0440389e117ae0b842fe8e1d1536188c7bb8ac11ace2cb623985b71d6215ec0d48b2c9eef28f41ae8701100e279c4f08e771a462aea7bac28b041d3a360dc85fd1d1a2a6a7b9c05b01ad345e2a78d169ee32e9c4864ae795ce33da7b7c35b18c93db657383109ed715642c14f6999ee33ac3294e9f86ae3a7a7b3c54f0b053d9604f85c701b13d8e2ec881a9ec311142424f5f8b862bca7aec7f513b13d6e23c84569eb31d5c35f4f579d9e3d565d48cf69ea71b144e8872a9ea33a5c29b86529d370d7473085ad1d362b3a5fec7ff17f938b632a86530256059429b8e2c9e9f0ea46f54f4d85e63d2e34f87f29e9303842f24f47829201627a2c165111a23127a1c1f90dd93d0608b804f00e93ce63ff809f1dc93cce0d583129de31d7c3624c8185c20ebc6404e9f85c23bc273dc2330e4d39361ae880916663ada1f5c35d07d5392e7098e7a927b1be40ec8b01100d06461d58163082100ee01d8191127933ee05a8654927b28f449e8a851c9a28f449e8a8519ee280c4c889ff12e6240c54d8aa505c20ec418889ef00b62ac47958acb1c963ccc5118e9f14a633ec2d48f3899f7390467d8a969d3f1fe45b88a7302c619542cf88149c97390470e49538b4e2a5a49eccf7140626444fc893913fe259c54d8aa505c20e0c6fd8e9f0aa20d0c1ae835506b623345298acb1446392c2f085e501c2039c07289530b3e24f24a9c4470caa194c0b28505117e254c34688629e7f2e9c67b49538ad6195432984e712a5392e7258e1c9e7b1a3c5f64f3b88e630da79bc09f0ffe0cda0c8c191147a2a1479b8e4d86860d741ad8a53159639345114f37832228f4170803b07623cac5658cf713fe240c18889ef1e6e2ac279cce41152d3cde02d8a851e6b17347924f338ba23c92798c137025a02fa797c13b0c4e2baa796c67d0de61ada795ca8505c20ec44848ab11e5333dc4ff890317920c444048f2780b6167c792c4730af53c8e2d98c749e43280c4c886549e3f00f42ad85869e3b0b4c3ee4a2d86d628b278dc8c502c93a0e23986c6972b1ffc74148c79a8239ac0d58b0487d72e5474e41918bb60b8401d83b1070637ec5528a3d19ee27fc4fc8a0312ce25cc48b89911d3e0d0c1ae835506b62b2c5398a2310322a5c2d0854f1aba32b478788cd087e01ac1f5838f071a064443488b901d618a4094865487d716841f5813b025a19521f5c5a1195a01ac6ae843f1e1e153c17083eb05220e4407588b9116e22a443488bf011e1a0c0b285891c62196a1f5c3eb125a231c01881651ac53a7e67b89ff1792240c4b382e107620e0c6fd8ecf1a820c444f78acb035201a45588a231d3e2a5c2a78d5d1e33233478bc4590cf61b0a78ac2e113fe27e448189171e220e3a789c06b06293a063fc85c71d013c461708eb70622018c0754f0f8aaa018c2b64f0d8a2a160a61ccc3910853c2e341868110c900ee552803b15993c2663b8f078aa615544324f059126225c434845b110d3c0e0ce82569d530fd401c447b8116218a084c8dd041500ee75482e1007604243f08829147a2b0423d8a2306b601a47818907171a31da781c31106260e9c0dc8b6d156111ee4148ac1147a1f843ef847b15963bbc53983551dde29cc05985d91a3a2aec77b8ab1037227943798905120e2c9c43b8b8d0d6e2c74230845f04be3c042b685a11d3e2a5a780c06b00c6221c44588631dff220c0e9801304193bde5b6875f0d221b0413f8b1c9ddf180c57d8c3288f7)))) (q (q (ReplayFast.packedGroup 6 0x21a2687c1b91a1d260630689809c4b18347124e958c7a18ec01c4e89964e22f2735c9cb0f6d39360dc820c97631dcc5d84e4b82f217046644e259d4635061e58d6499f7224c675c87f00253286108820d05120b0a5b2c53916b300844b04af385c20ebc78949ef88c21d1475549dd8d1e2f824cac0690add24c62de8af292131fd440d45058e9220ca222c74b1069102e4b38973132232b467d8eba87d709ac41a420586c2058c20940b787ee3aa2049c68903a61b4a01dc03b012628f405b8acb040a0d0c52987f906b6288c19f8f6287173b9c3f94205947a08145588ae713dd08165738a3d016e2b2c1d88aa505c22d5c4848a851ede33dc51189ff140a243c43d838b0b422a5c6c6837706e20814539438b99ee280c4c889ff121e0b841d88a3d1ede288c75b8b5703520e0c6fd838b0c3e0fac5ac8a731e22214c56343eb92ce0b8478c856a871728f45ab81ab19ee27fc4b38eb71cd60ec4170831100c63ba4502887b140626444b9890f1ede0e0c6fd8f6907d611140ad838b13f224e44ff89670566102c7828f150a0a15442f0444594e6214c5638f7f088924261d882e10622016c51e80b71e6a2b2a328cceb0cb50816529838b07b208121f5cf2119ed02de552835d1eae3caa049ca3d154a00ec5668093109221145398ac707520d5415e80b707d62ac40dc89e50dfa24145eb89cb10ee24cc108820b13ba275420a8e89081e00441498a531446054c0b0864f1eca1efc54b87450e8e2c3c79743eb954a28f44248a73108a2b1c15e83a907d62a9451e884914e6211456382bd06aa0ea4170831100b619442cf838b126a243c7928a850b423dbc54b8a230fee36341b88a5307b2273470d8abb039a2d92328ca3d109229cc1aa83a91a8206a4170831100b62a9405b861f108a2b1c3288a851ede288c4ca89351262243c5ac890912ce0b846a081a91052232c78b856a96b3153c54b87f70b8e3a042cc8a5300f6326a4caca3d057a0e2a328c5fd1c3a16e479240b7947a21245398845158e0af41aa83a9016e2ac40dc89e50dfa241447f8bd7139621dc60489330422082c4ee89d5082a3a242078011039a294c511815302c20f5c7b28333152e01ec4ca86510f7e004c3a287471373220c44549959d76161c54281cf8aae3df205bca3d109229cc4228ac7057a0ea41f580b7150a28f44248a73108a2b1c15e835507520b847b78a23039e16841c58a97126a3634487837114a60f6419089cd00f62d6455d41cf947a21245398355075235040d480b7150a211456381cf121334ec56041cf947a0d5475b83a905c20c446a081cf035606a40318e6b057a20a44848f771196263c342896715763a542b5490992620e2a0e7ca3d057a0ea474b85370ca6073c1c540b7947a21245398845158e0af41d483eb016e28f44248a7306aa0ea41708f2706210e2e1c58a3c816f28f44248a73108a2b1c15e83a9016e0fae5eb8933071727744ea8e8914a6288c3fc8f62816f158451e884914e6211456382bd06aa0ea441e85fd1c662a6c05b81611cee10540e7c87b132902de1aa8e6b057a0ea405b81cf131624c43298655081e14d429b815b07b622520e7cd4103520b84465867b0d8102de1aa83a91a8206ac1708311057a157c2ae88c710d614dc451865300da265443d89d481272b3451e8aa505c200ec565835d01262a1474d85ad13c2279c4ef89e907d639344cc8bd710ee264405b8ab11c2206e44848e2513ca0c4c1c587df14e601a403186b50d6e2134275845f158e222c437888310d2231400988910422073c3da8e4b1307194c097865a816f2b345528a3d1596024c74d89e117ae2e0454285ad13be0b8401d80b70c3e260c426876914e60ea463e8f6f0352288c3a98ac110523b4c3b481a9150a153c54b86c10fda1a4c34a800f01323b924c1cacd012602dc30f86a3154a28f45658e9b13d226444ef8aff13ce26a443b89cb13c226bc5eb8b81150a16b472683eb06ba0b8401d885f158e1014380883d13061f844148e33198e15ac5608b1d144611643488eb1035227445cd8727070e1df47c2888f13721d54762862902722a5c1908f3914a5260e2d68a3d158e1c041ae8ed10e0a32844c18f82994316b41ae83131942332c2b984eb1d2d3b463518a3d15821a447688983119615ac21f84590d8a2744393877d1f0a3e1e445894108c93e1629b84eb0f6d260e0348a230c3e1f942a785510aa62a5c78889830a6e3c047c24983952e288c30f865b025e059445f89830c66144c28b86d11f0b2aec3fd85c515e53c460d58e971d2614dc45f8f109da30c4c2b981a91da13e0e465856b0cf63e0622c86be9e23196c097816499430c4c0d4857308b215b43f28e9709c630dc70140b7954a28f45658e9b13d226444f0891917ae2e044ef803b016e21345398c7d03521da465088290ea62b02650ca8505c20d744268a7307520c4403185ad1c9a0fac63e81ab1dd206a43b486550ca6056c6508ed39da6232a650cc7d03560ea42d68e4d07d60d7417085511d2e3c44299838f07b63b6205bcaa5147a2b2c5428e9b13be27845c08bd713d2264405b8aff0b5a39341f5835d05c2217c5638ca11eff10145118e2d0caa194c0a985370b8a21bc4628165025a0c845298369013e035402d83131d2e15b27bbc6530a6e221c74988631ea31a2c4654e5b8d16) (q (ReplayFast.packedGroup 6 0x1b64560877d0eae1f4a25ec54f0b4a01a44b5856e81732b3472384590ff2294c16f87f515761fdc54b880f10220cfc33e820d06ea0de45398a23076e021467d81bb097a0c4448288ff164e2bfc60483230d5a2b1c48986b30d9a02e444f801110fe3eb428184cb02ba2a942a584b692272b34356833f0ff21fd43fb8a971c8e1164106837514e6294c1bc8a23010a0b7c1db88111576203c67d84bd062223fc57f8f8f17ae24cc0dd82030e9a326444fc33f0ff21fd43fb8a971c8e11641068203002a02e2356c7431a550576225849a81731fe4529833f0fea1fdc54b8e4708b208341ba8a7306f2288c04282df076e0c4447f8aff06420f847c7890313fe241c459880f10220574356872f0e861d345638b0f0172140c57546ad867e1fe43fa87f7152e391c22c820d06ea18be7dd8a72897b06ec0d98085076e19f416f806900ca017454284bd1406244c4d5883b1f1e0c843a686ad07c2222c587886915d6156423f86d10a22145c22489750b1912f6042867d12763c0441d89ff1402266c48786b306463e3c19086cd07c212f42658aa50be62a6c411858b8aae2332265c5a90c4e162a25ec93b010a132c4468b2f130a1564224858d0b1212f42d4862e89970084445888712aa21a47d6855908fe243444f89591042208c2654f01927619f439c874d0042222c443895510d2156423f858d113e143c7d684cb121a208c4ac4cfb952e02145668a73076e080c55d867d08b20b7c19f830f120a23fc4838bd7164e2bfc60488b312661ae435b83231f1e0c8439787430e9e1d3436681df07c22b1c64c801502ba2c3c4438aeb0a0602e402e88630ab21124287858c81732a5c19f80b9017a058c2d28aa5150a152c23387dd0936089425b415d80ca057405c4c99876e22044418b0f11f605741608414841b2aec33e86a314a60b7c51e81d903721bcc796899713422d4c57f88e519321b4c191820d09020a5c046808519f5391e3fc8a5305be1fd455d880f0fde1fb419f8e47159a3f1c1bc8377147a29cc0ec8fbf076e0c3c48288ff10ee26a457f831f07ae0f645338f01156219f44c986f30e5e1d0c10586d3158e0ac43be87d49e031b0c73881c313a20e741d2811982320f52723c7f914a60b7c3fa8abb0fee2a5c40788110fda0cfc7de8a3d03b23efc7808a671f961cbc7238fcf1562264c60683a9132e29cc57f8377064602145114fcf8eea2db461c87691ace2b0454d8e33158e2a14342855112b21bdc3bf89a50da5391e39781d905be0e9c187899311fe2ac457f8bb1063e0f347234fcb947a3efc55d8a5303b20b7c42186bf074e2ac418786f3120a21dc4d48fce9f833f0464c4f018fda3ef451e8fbf0fea2aec3fc8a5303b20b7c3fb8a97101e0cfc7e5884316de1afc1d383c7079229cc1bd8ab1061e35946b3802901661bcc4828907154a2a1426f8877171a16846ae820b195a117c15c8f009f973ef451e87f914a60b7c3fa8abb067e1cbc7e583a70792264c5d88ab09f973ef43f688110fea1fe43f7833f1f953ef63fc8a530fee2a5c40788110fde0cfc1ba83791f7a29ca7e5c72f14a62aec51e81d91f7e3f2c55886f3181a265c4d08b5311ca3f3e64c8fc104193f2e3618bb113a23f0e08d83a29f7f06a40dc8fca9f7b0b7c51180851f7a3f3c5338fd1115e243419083d71f7e2a142d28fc3017610241884fd194463ef45c08bd706220e9c4218fd1150a3f4e2d28c789fa315ec6b38f4104ee0e8a7e7c2df07b20ea47e6c32116432c844864fcb8d862ac27e3c81114463ef43fb8a970ff2294c04282df0fea2aec19f8acd1f8e23fc7e18aff150a0c8c190857b188207641eb8f41147a0dd47e48a7307b2299a7e4c7ef073e0e9413a83d49f8f1fe452982df0fda0cfc189831103520edc3618a7315620dd47e2c1b914793f0e2d2854f11fe241c60488b30b1202f47e0c479002212d27dfc57b1e82359c7dcc39f04ea0e92695c7f914a60b7c3fa8abb0dde19f4408833f1a563edc51e837506f229cc51183b71f721acc22c8fbd0622240c4ff8fba9f7b016c034857b15093eee1db883a9f732c9c500883a9f6f0b7c377867d181a264c0ec8997076e2d4c57f86d306460c7c09b8d929c7f0eac71f4d2b8ff2294c17388250fea2aec3fb8a97067e0ec44c98a3d06ea0de45398a2307b22bdc0428d2a851f1edc5bb8806831b0a3c0c6823e9f6b0af438087bc9f670edc1aa81b91f553ec617b800e9f5f2d3c4cc89c69f5b0c847c783e111253eae4cd89030d6a3ea63f3830e9f4f138c2314fa59d121aca7d1c12100513e8634182e311992c0e0d98b029ccb1a5c7324f9f87761d3c41a4f9d8d060b8c4ac4f9b87623e661888b850ad93e5e0a280a89f2b1a647c9c69b001d3e4609d8aea9f1f0c8414983229f1b017417283109f17214c5b84f89802e12d27c1cac115762c363428b0c9eff1bfc4034f778f261b927b4c9ff19ed3d9637c88069e5f2dfc7964f2b886219cc3ee4f278aa21792790c04d00e93c6616987d885870b0c1054f178b6201a463a8f1596660c42789c5a31d753c4637d8a308317062c0de4ee98b46153c2c38cb9101133e60d48cf884df21541374ee5916a25e2761c8551459219e761868d10cd3b4e4fc89390bc13b4648e8a049d230da47484ec5971a233a758c2b7081d31961ab8c649a1f1bf46874e9b8d1a) (ReplayFast.packedGroup 6 0x391283cc4f109b541de13d82da978f0d940b18bc6a0eb048c30a85790aee12c2839c27304ad41c608f817c9ad30d1c16f8d69100d3e462848f90a0df1a5c836c7fb0dd92c0e230845f160541ae34b87930dcd06b633e9065035a41a483549b78b12144c2c341ad96a226dc0d6506b9cea2bac1058267161d41a60eb8edd0da5419e0418587025e02ea712c84f1c4941960db81ad835a2c12831c54f0ade06e482f845f06260c5c3f382e51faa1ad4434826d111541861b383ef1bdd417e0d982e3062541761b38332a0b7021405d50598ba6205260bc5d31a392d5e60b856e95cf2b9c5ab50578d2e1e7c7df50558fbe1ad2829cf9f07762e6a828c6ff1019413e0a280aaa09b0ecc0dd8316a097155c3108582925724ac1f65049810618b475d5047857206dc105504587520b844c950438a6212ca820c1cd045940fe0b180baa07b1f8468a503b98f21fa463b50398aae18842c350379092205a81ac68910d140ce14f82daa0630da4817c09f177540b604f85c117a940ae15481fc9af70af41db8d7aa0532e9c4995027839a0cf2812c821106d408e46c81e2a03f0a4c80f5021831e061c187501f8512103a778c6911de14076175855512b1406e32d85090a751ed632d87b50829406641089d2a02f208c41b5015908a3472734c3b31cd1404e1d9830f04c6103a808c0630095403e12983a4a01b24cc5d38c66a017094c3965009855a1002803c2590745401616f834107c202341904eb5876a3ad25e3c809178e104263fc34107b231fa78bc3b71e2d31e61db80690b5e0c444838903171a27fc2b687e118cd25ae03485a512d631e2801c7ed1029400657f898a9fff214c40f4ffd9eda20d27fdc1fb0dc93fe649f887f002601a42314ff78e9a20ca7fac03f01d111161dd84449fe7202465cccb90b111abe46787eb12b22e345cb89e10ade0c4c357880a9fe30efc43789229fdf168c4044fed93d620227f5c3471ead3fa621d84c69f3715447cd4fe7811a161a7f2caff06453e6e0348f9a9fc7232c4ef4bb983b20d445dc89f0973f1dfc3428b9e9d730f7475c4fe186be3c5a7efc5510ad93f762d18cac9fb7104c087840e9fb3139c6594fd79faa10440868cac9fab04446564fd1856e0a5c3dc4fcf876227ea7e5c1ef07ea0cca7e3c1bb07660c3a7dfc2530e4d3ef65d386a710653c0637f8f009f5b1e4c5f046a797022564353856a9f070c4c35885729e030d740dc867f0d6a265c4d08b2711962e5c4f383130aca202a77bc6ff037232ae65588069d13053c0a483a09cbf1a043418862995f153c2d28069195e32da723c5a102c631e46ffc9650ca9351e3f787f106521ba2695c5270be1347e78781bb036634360358d0b88c2117c5824cfb919627e258fc5a10a9e32dc58f8c769933050c0bf4c578502351a60ac74f077220ea576c1bb1a1525d64a38484901f1d8c3b080288ef307643438323011621a2317c02500461de22bfc5891a3e1b52106c47f09022bb205cc7f515761fe452987f7152e203c3f6833f05be391c22c80b90afe288c1bc8a3d03b218bc542854f041a2ac4238897515821a144e68bb10ed22b1c37b8f83134a25644138a9b187220a41e48a66939b210c3608125182925d677b875f16da397c360827f1ac918be22c820d08e62ac22bfc0b91c8e1fd455d87f914a61fdc54b880f0fde0cfc2bf8a73010a116416f862f12ea2a142a785a500d212f42b7896312da2bfc45a8321081202ea4bacab10cfa11642fe8a9b0aae25d453389851086315c3978d67158e1d9c3778ac11bfe209c7444985878e359a4bac3d91c660c84408c9150fd518be22c8913010a0b7c2a785a500d212f42b783a70752258c4218a6715fe2ec408d832107ae0e7a2bfc7f7152e1fe452980850172391c22c82df0fea2aec407833f06ea28f40ec8323121a2e041068ab1187626042398a9b154a2a1408cc55118ed02e672384590ff2294c16f87f515761fdc54b833f159a02e45588119144602142bf8375147a07642398323150a24342a785a500d22e042b7457f9446116452982df067e25d208cc7ed01722ac42bf872f0d8206a456687f914a60b7c3fa8abb0fde0cfc1bc8377147a274453981d9076e0c3c47f8aff063e0f5c1ec8a67074a0e7413f81188aff02e45588acd0ff2294c16f87f515761fdc54b88110fde1fb419f857f158e18bc46e890d126626944e3898506f20ddc51e8a7303b21bdc1db82bd06460c7c7c189cd04161ee4107841500f6022c04683d707be299c0d481ab0efa1e1400881531aee1b046f68ad115d6034c13b8865005210dc4cac06f001d2616317890d01722ac45668e4708b21fe452982df0fea2aec3fb8a97067e288c042832303b228f41ba897594e60edc25e891388e62a12317c0b91562391c22c87f7152e2e043178a2308e62a1444fc54f0b4a2652317cba7159a0ddc31746ad876e2e9c41d457f81722ac472384590ff2294c16f87f515761fdc54b833f08e62a142a7857f14e60ddc1ba8a23147a02142d2806903b20c8c686856e8aff1fdc54b8e4701722ac42398a850a9e2b3422c87f914a60b7c3fa8abb101e1fb419f83b7097a288c1bc8a3d03b21ab40d4857f061d1ab636087571582208434288cd13fe20d22bfc54f120a23fc483890313522bfc5c689ff064615ac2bf85a110722a943ef88210a96))) (q (ReplayFast.packedGroup 6 0x1bfc5194fe38a9e3f8c7f751b1873a0e7c12780f7005146be37881bb16a209b418751ad8f32123c37351ab8cfa1bc43594cc586da33128d4c7590e51469e2ff85fb005146962dd857aa3470d6456f51a18b4620128cfc2e106b246767f18ade8e7319fc39c4e6d86da39b27c6c3571f19466e6b38776a3331fb462b519790a2353a814d02921a146563298e7716b1464e25984af0bb2006289bcafb0e4d42ce3fe83390dd242cc3724dcd823644da48fc599009a02a228ac14f1b99101e1a181d90de619f40dc86b7132e26845a98aff11ca2e5c87386d5063e0c8c834820b061e0c4c28a813704ca101c0888893123d46463f787f10dd237c48c7c2ab03f54636005800908ee009c0e4518b8c0a18240145189959a208c54d51878fbe32ae37d8caa84af1cac39282a704ad46160568150a3070d346844eef90923bba8c0c76922ff35e44e64c5788e61afc3618c4118ad45f61ba8ffe9e8f1fc40a68f46a2f71afc36384b90d2a005c0e351798a46114426d517789a2037e2fc802880c31fd4372404b961e219403080df009545d6052833ca2e707047075137828a44da8b8c0f7074545be156814f007145b62468594a2d7053c8a551698a6a1eda8b3c82b0aa225621dcc3b90576103a7e8c88711260b7c7e84ff582f219e209ac5e70bc204d47fa4ae58cfe2b928b2c2d30869458e051800ea2c3052c02c515f82ba08961128018a2bb0de46ea515b84e20b5a8acc1ef1891455e0ad8e12a2ab07b411651538b7e16528a8c1f90dc9453e2948bdca29b09fc1ce4b1389b2134407b80ff00522c4c007514b8c6e00e28a4c54b0ba63ffc1bb83750032451e25c84b7089630fa8a2c4f309b9450e2d086210ca5326e1a08c9aa283153c89fccfb106544f652f81b9144d44ee011861ca27301a4884513780a604020c8c34b07b2064289ac67d1a6d036e04c807701b544ce128839ca26344bc2f8811b09f21872897c51b09de1532896cc5b0be2046c27e861c9bff16bc0b18dff18ed44ae0f78334a07f01a41ab903e830305fc0c0811d2253005c06b512782420f52592c54f0b4235143f5848108fe24546844b2196422c92892c4b5096e13dc23b50b382962d1a855c1b9170d423e22c84b4a093005c1184fb7802e08ba718c2ab007132be186908e97871f947184b9f8e863eda576c6f7173d133634e84cc93c70b7c65747a38b66278a3d0c73d15d91bae17a8bc28dcf1bac37346178f4200dc3d146138c26009430b4e398aae38e269ac8211a693f3e4128fce97731be45dc44cd899a42ca7cdc2e11f353c5e1b28f169def0d7477b4caf868a32ba4f1c36513c5411633f90aa9e930d548224c7986ae31e2734c5a5209138d61aa8e6893df1bf44f74e2990563d22220c4411c51111e2238e349cff209c73f5105904a4412891c79b21313b863fd8ee0a2431fd47b14bc38ffe2f0a853c69f214d40b63ff902c9f970d9c7e54fa788763e9a781c2a31e0541ce0cb90729f2f014c7cb511f896a147425c511d981e00e2827c053209d446e1cf833d028a34940555119838e1b1288bc0bb116a25b288ac7f922270dc47b14b93972615aa888c3b719cb0d04672510f85ee1fca644c15b191144361ac83b71736319a885c00900e931ae2d68c6a881727fc2058a02a21320941d88ffca20f01a41a2831099df0edc6775105876220d2881c26904ca082a880c19f03f543fe2d39038a1fb095439350fb8fbe1aca6ddcb81133236ea87cc1eb066943de0048076994b0f64652428b8822105414582c09b7736ec2b549c385be0c8a3c8c9c30f21432e37d867f219543d62758ff09baf0b7c6eb50f3801601d2878c5d1121143be2308d14a1db099c1368414a1d713a432d50e99102004a873c67d0da540ee1ab903aa1cb0d8c7bf50e38e8e221a870c231045e06540e450df8402089a86ec3b705be0c4286dc7ff1a6143661b8881aa10f0adc8434e2b866e38ac19944bb8bc220cc25d872f0e49435e0348316a1ab0d9c6b74f0d8a2e3c32634c7430df631a2869c8331837116460d50d1904a0eac41a50cf8a12145c3db50cd8e0232d2865c73118454326229849a99b71cc466d50c7900a2cd435b50c581fe0e8a39cc7390d690336066807896b32d6429d4c638e86318a69ac7331a69430e2ec85cd00f143068148410a17f113c23b50bd8686264a85dcd9d03f542e602a87f29e670b8c79950b781b6036402680b08dd71fb437550b58ffa1fca0aec4b702ba12e2859c76108d61c942958456a1630b543ea50af8ff242b61b78816a1571cc4385508f90422e9c5c087e10ad63c3c035908f107542a619c902b066d429e12a872a938721c44e14b138d3e1c5c1408b131aed42963f7839f074a049413a8028a147006425950a18a0204940144e8f8aba3a3a84fc60d1aca2f4c84ec3c71085426e4cd89031f521ada84cc1f10dc9425e24586e8a12b348c5a6814d0151424e16a87dca123122c007503d97ae2e9c5c0835918ce0edc7dd8f0f0fc620845cd903d1d6a423e1358b0309d6423601089bb0ea1422e56d8b35191525962d0806b1cee2594656508985be0d0418f508785762252829c1bb20a53dae21c8f6a9e1301a40b1905f01823c24842c8810029420e49f8464a103049408d83a09f6f0d0c7db4d1f9a3e32b2735ce6b13cd41fe7f18804a0fb173c069507b9092) (q (ReplayFast.packedGroup 6 0x25bc5115311837228aa987c29d05094c360f782ae953f2a7c5488a7f149a2c7c50e4d9185ee3642985cb19073d4bd617b92f4a6132c641ce530780724c1607e83a4a607003c980c2f90fe54bfe58b8c04a5fb092c0d352fb956228f42038a5295db2b1c51e8a5305be2bb297cc1b91475396e72d8896a22f021488b4db9876e36e297bc24b00514bd612a83a4a5e7415c01c525da4ba00e2978c72525aa1e9a322c0370c8907e60fc8334a5d728f49758a72a5df2b3471fca6715762b1c51e8a731c7e294a797c1b91e5e2792976c54f0b4234fa975c7431e91271e4cc89c70f714ba65c08cb2a5cf37ec9724d5983b23562972c8370762319c52a52e39fca258a970c09b00714b7e029800ea5bb3bcc53352db94ce2b34539927721a13bd677a8a84a5b31e7c01c51bb86b229ca1c5c7fd07150e4641491ba84cf1ef413387b685234a5c5498a810b4a287a120c391071e0a4412040f581ea003a96bc08b04193c5678a8806a5ab1c94153872aa5a70d1c1af8a0a99fb2ac47bc8cfc976f2a545418bb714414b460df81a6a59f41f406b837302fd4b3601987a6a59733dc53152c981f6003a963c63922954b16936859a988f1ffc96287f3014a311a962c7ff0b354b0e5508a1f0b5e2a02960c5fd187d4afe2f98c3ea57b187c2f84bf797ee003a95dc2f10ff21fca803c3f905e2401a948c5f1029e4a4295cc7fb0b294ade17890b4a56b093c3954cfd95622b1c67e8acca513053c94452b38ff62a3e58c87f295172a3c54552b18fe21a7c94652afa4ce0e8a956d257049e1c9c39584d70f4d4aae853800ea5530fcc01c52a7829600e2952c255001d4a8e58e83c718714a863bf8d7aa53f1fe41c5529d8bd61c9429687a6927b0d4449e4c3b909230ea7b7ca3d1ede288a6ffcaa5150a29cc6ff8a22a53720dc566528b806a4a2a94ccd0314c1106e20d841d0cf14a5e54285b10b46284a94ad27710654a4e60c8cb2a52314b401c4de5849a00e434f8de4a51f052c0a3800f05ea0162946c059001d47c615691f08ddb07cc376528b806e100a944c035028e35242f84a2d909228b2943c84910314a161738fe2a507153c2d18d14a5030d34403527f89ae00e293ecacb24de201a930ca6715822a145638a3d15762a5c52982e124c1483e170920ea4f749dc8825279a4d6166a93bcac10e662b1a93ac2e107520e3a939ca8514ce29cc5118acb05c23c5a938c44d001d49be1a38a52a4db0134007526b814a003a934d10914c5499e07f800ea4cb07645864ad595aa293c1a08a6e95ab0d1c56a526394ce20a45604c8b95622b045638c8b159504060278100a4c3153c5764a6d876e29b292fcab114a628f455d8a731c0a0b7c1a183b71325496e1db89fa957b2af492d8aaea4bb09440d3525b957e1cc45625259a4922b32872ca3d21ca29ca92bc2ad054a1c9a3eccdfb15990f9642b87d8822f0f945424101822e040292ac03b14cd494e3ff859496af2d5c402411d81ae036408e8076a4a31a14369524f94b2153c52b524d973e2b1a203c2df080d32ee5638acd173f28f45588abb173e294a554c69b167d2a9e65d8aa90d0a2a9a925caa5150a168454b5247a48e2a5a924c8211581491e5528d5d15094916167828492a72a944a98acaa48719fc8635241a482490c50885a914f1490e2d085a5142949065448a750b5e284a91fc2df127948f63fd859a990b0764642523b8c8200e291cc5010e4948de01484d11c1548d60a58145074948ce0a2805301613fd642b8ff4a4631bc48738b79100d0f962d685a3154a18d454b43e387c60f94575522f8762299a916c1d724571e2c36942c383a60b0a914c7431845489e164922587ea10ca911c2d5045d488658e83cb0c0617dc4be83ef01fa10b4218836902f930a62a58c28a43f155c31085a70b0548762e49216a43723dc15f5157a2ae104a1c2c68f0dc903860708384a433124437352178d1e315a90acd0f0e623eba909c14905e20e9428a827504b1484617a803903f245d2907c3b1220a3b46768838ea41b22dc074520b86d20cca8b6c5b722d901d62bd8c4100e948260f78332a40f122c57c520581360cca901c497001d48061db8410a3ff0fe48fec3fb00712b763478adca3f7029c1fb833ca3f31d0c41951f786ce474a8fac3ef073d47ce85990d4a3e30a7c3ec516f8a5a45ba8f7c0a50b3947b63cf879d0071235646a888a84af136412b51eb83f247a676f859ca3cf224c8f2c87f0029478e117822d04f20b6a8f0c6e503f244728efc48d0b2d47763cb82cb0fad476e0cf8199045547663788347101504f6280884923b210c4216811f06ee00a413b83a1073a361409e82f90bee040a8ecc50104fa00a408d9081073e0a6c17b82d90eb209628ebc375085a10bc167811f005147561b48bba9973168c2a78cb92341474e0f987fd067147462d88c749a13243c46686871a112f662078bd9061d473e4298d4ea39b0dc41b780189b8f0f1c6e351cb8b9a47261b7881aa38f471c507834d1415471e1b2835314814716414882714b5470e3fa9036a383070436151bf8c123722102c2bd040946f64f2867d17694676342919ca3771a148cf51b987860f0401451b789822252588cb11063d427e425909ea36b0fbc19a51b3820600a40a383c704960e72519c7950f2e00e2518ca3314621be45534a338de2) (ReplayFast.packedGroup 6 0x50262ec8a67150a501e5668a73227b288c1708c789a5b299c01d836f159a29cc52992dd1bf634b2513cc7914452386513913d1a9e238274fca8514e64b7474f8a2291c32384927c36f24a944f640b87f90fee238653388e1157528be53388e1959a37ec5398ab114a63bd4470867d05ce33ea513cb71144e0cfc1ba8377154a353c5174a27944e0b54551ca791546187253cc50114f1289e40b87f7144d2a8e092811f086929e627c87dc945f28fca03803b249e44f45c38a0c944f2dc451f881f0bb2289c5518a7914ba28bc5448a15076250044b54a27947e501c01d924f144e44f45069401170d501e01d8a5694d7296453a8a8914d63a7c509405780ae002c96585f0a51710d4945814117b905f658e86030c020dbc6198b91059e4f1c21a83f702f95016762856aa807259c656540186860d6c50549bf937e4222975cac7159a299c9758ab0a1bf123424484dd1b9924be15482008493368c124892f21bd4b3601a92cc8ef714043bd53ff950a2a5c4b58a22a7fb1dfc56053fb832a003a025c2e70cfa153c45e87eb1f4a26a4230845f0da21b4c6ca848103c22cc40258aeaa7f3168c53f4c198b4630647ee4dcd9b9a17c29fbcb811fa54f762b68fcd80d64f72768c08b00c63f321d5c2e7104a0eac86883d91da14d863ba81c30d89295652e8a5714aa40fc50652cb8a4e137208ac11502fd23b62078411050e04a447641679182059a582c74916094a663428a94994f014c9f68ca684af44ec26c936104ad38063428e00a4f749ec94c92caa7eb135c4eb43d1962a09d41e853f38282052c06c523989a248e29f8c3671dce0cd29f7c2cf0855483e412920ea67f1a4499f53ed89e617c285ec2e7076242f29d1cdc9267d39ee1d58825174e2464868838d0e5e39ea54ac82927452a0e54185a315294cf62f6933c86371b5418d88caa7d70dcc2194d2f81fe34bc86253e98046469a9f3c099001d4f961708a66a7c726a44e5878721ce0a243dc53e18e8a221c82f831327bf3a4c358856e93071e1c3d6898315d54f2e12793cb1612003a9eec06316054f6e3a2938ca7b304ac0b353d78b5e0d5c4cc8b8117ae36ec5a88c771e1e2c0c9eac7e91d694f4633e93d0a7a7180c57d53d196a22c0c35953cf8b6616c453c53cda25e15342908724a797093c86253c98c022c6c42153c7963a20f4167842ca78b0534324422784fe09ec11342c58ece24bc16291370e56149c3d353c3a68a003c07f938317664f061f99356a77f1a7c12a82f7034e07340f586d314a649bc3be831f07ae35da9dec7430b5a3364914cc69245227843f08b81174e15b4186883a8d5b1ab44f053bba05a4ee62d18a96a76f0c1c35b5253a4a612249cc53978ffe4e5a9dac3470e294ece12a81a6a7631a7c0d34043808601b29d7c30f0fc6319a9d6c35f14454eae1728868a5fb0bdc97e4bf7a14e2fda9d4c2f707454e9e35b8b7f19c93ace0a78eb2a74b0a941cf53a385c2232a4cec99d181938666e487971c314e868dc83f10861159e4cc8bd70ace2562609cc1313c132f665e9300a73f2c742f585ed273b0f1c12792b50fe20e8a9cdc30716ad4e663ff8367272f43e4375800ea72b0b8452c5393a18a003a87cc2f321f140be3ff902ea7230bc41f7938fa37246c29c6c5730ad601ac64b4257801a1a7412b4673837e093414243e582e219cc51983e4a7170dcc0bc8434a7131a7426c89d6a70f13448535343824600a28b0c2f92686458401c538581ee17c29c1c0ff05f24d0c5d983a527031904129803895a31a7c17b8ad0a6ff429c6c884d123714df617c9342a68b1a7426c9344a0631ffc818537b80260842038c071001d297e01d8a5ea6f3141c368537793d226444f0899902c616cc875865b09ce46aa4edc69d13b54dd67ea8836a6e711843a686b2a6e3058432d536f8a1e3fa29b6c85702f230a29b5c94308c54da60dc8738a6cf2e9c69e5365814a12240075363838a2c727aac35d1eaa201a9b0c5f10236203a9afc6930d2a49aa9aec097001d4d6e34386d08ef31a243bc4f7583ae3dd29acd1b923e93ec68628fb0a6af0fc401c5355878209dc1ce51f585e247d29a9c0f707a94d461cb84d30be14c7e58e8691255a4c7a9a7c9d10e4d4cc617b83a5055e4cc2862c2f921894d3626c84570e4a14ac978534ba14e09540d384d70e4e0aac3d35347a68e27829a4cac1158e4d1e5d38d02a68b122422b534381fe3ee41cf85f1234e037c09284f30c392bc6578800ea673274499c81c6a683420430e4fbf8f2e3efa6d5d2571b55037e2fa80dea29b45340e3533f89ae1e54392520b87de482a98bc3f1262d47be3ff91ef16594cf67dc91a6912306ac17181d3112144ee013913aa61f2cb43f9523f9b3a4c3a51dcab914762b245388a5106c648fa99dc27f07a94ce613f83a0a66f319c5395335807203f42f8530fa61e07f2999cac11dea2bb28a9c7f722a54cc607e8038a65f1364007532d8d0a1b5298fd31f25694c762f8931d1f720be4938532ba4ce3ee298fc5ef263d4ca613a872aa64f46e41d04c33909230ca992c2a7054641b2987c2a3261d4c8e0ad8aea96730f1c59c4fb39f6627fa990d1a7263f4c7458b8fb8a63b0bdc12583a4a47718fc91d531b8a5a1e9298cc39d053610b298bc2cd08614c5616a836708553d0e3fe8f42a6270b3401c496f94a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa14007872321710cae3fb86910ebe1b043f980550656066417d504387523392592c25700963bbc02b9255164a09261bc85d910361fb4124875f26c61b02124c3790bb2206c3fc87ed002e37d477786010c062c7441f883d058a19cc9e682490972316c3954c398dee28f260dc479208529ae3fc85c30b324d942ca404b80961fe4889825714d6211c92a825714d6211c424804b0ff20dbc40d85c3164b299c54284ad952e288c5398c1b1549012e12b8b1d04be29ac41e88471092015c256804b24aa0de40e286c10fda3d8a025d25506f2494c5538a3f24c62ac454b8a851576299c5608a73154a4b745298ac727fa1bbc3988341164a18a402544ad94d6095c41e8b1d108e21249318c39095a437c0e29254a1bf1fdc36086930b8616642ca848d257d12b6533803b038a1b0433d84ac9873095c3008a6b108e21249318aa7095a1fdc61c859921be165261cd26304ae29ac4238aa71092170c2564a6b84ae17dc960926304ae18043018a6b18762ec44e6867b0fda20542e185d9095929aea0f805704ae29ac61c8d4f24c6498261ccb1d186609f4140860117220dd49e3928b045129ae55392631a9e12b651f9241150a4b74535854f1196258c2b680691445015e12b884500ae17dc61c84ad258342bc92a4c398d222072256c759108a210c58e82751612353c13d8ddd09361f543cb827f258212b46fa85d903fe205440f84b50fda1fbc06380cb0e56069c2f7928c895b21143ac8843163a28fc2fb8d4f04f609fc1d38a6700761f74a0c881f095a08c202bc2570bee095c422941d0ff2205452c8d4f00ad29664228c390ed22c7413f827b25b61b1a02bc257108a50743fc8817067e38dc85786010c062c745e98843074e09ec3ea8ddd0f52015c01982ad055602ac19e82dd0076295c52c896b1419507612b8845283a507e5338df50075507612b88451a9e095c51f8a67108a00ec3018b1d17a60b4442187d51bba0e9c13f87a9055608a4a0cc33f27fd44e61888a9511fd207630087691399095e12b87f7103a50642df881b0b3244e419580a5261d44e612b87f7283216fc2cc881d102a214440d8ba522721a443f9805505f60664a0dc6c125df1d8c06f5139867e44e41bc92eea2732b3451f8a8514ce288c93b9138a8335064a05941aa57f37346538d4909ba2cb495f541ba83244f41bc9254a833363412b513d950a29cc5668a67227a2a9295fc4f50d7d327e2ad8c9e84af2b3454b8a6704ae207495f8b711bf621547c582e1281e2a12a0bc41f045d504e67b8be71fa5503e55d9413280d4afe12b92bf281e2b32a0ac3752811503e54b8e4f281d2c8603483451641503e51f8a67150a294c51183b1068a25aa95fcacd14ce2a5c40e92bf281e095ca09c03b0d222a149258cf713fe259c9238fd3195a1164511805b0d7e203c0b9915d8bb24572a07cdfb147e2a5c55d8a85280f49dc560868522814bae429917d05aa4b6e25487dca57f299c12b803b1547214c16a83751545095e12b8acc8757175c95f425794ce29cc1d8881d04ae0eac54b92eb25b61a4476890d985c22a1425e8a229da31fe42eb90d887574bac12b881d280e299c5398abb07562a5a1dcc6c1035233921d5ca3f0bb62a142a7869107621c146fd8ac71c7e294c96e83411da20eac39786c1038a037a1d5c3410762441488483ab13fe27e4502806b119a245c43d868907720e32a06ce3f1446175c517540794ce4bac96dca9715762a142a792db15824a644fc52eb84ae05ec40e52bf86f2207a0bdc8510ba6152c40a881f0cf21fb40bd817501be2d245f882790fb9095e12b8acc98370ea417085a100d20d5c776425784ae2aea25ec06906ae12f460d9108a0e74b54839872aa49f0de440b425794ce00ec12b885d1bea493a12bc81d0076493c2ec8379002e37d440d87ed0ff24afc3ab8257267e1b0424d81c5096e1f1c3e887271e063eda95fca3f1bf64b944ff8ef515821a14466524f950a501c55248ed9c26196a1dcc3b911d943461bc8f6298532f3464e4b558de62d5240ec81d1599033e42885d3019e207a40ec81d257e2e945338ab115764afc40e87f70b7e166403d8c2925d62b1c3a18a5314e64344173924f13fd4afe5588a67257e2aea727c8550bae393a95fc81d281a21545b892bea81b2ac4a068a66a2bf19c48af540da81a2aea64ec2e706963272a06c81d0ba630a495f87f925d7206c1b792eaa57f2a5c33e8a851852153c4128a3f119a27fc8828743158d30a640e9149103a214461487f70b7e2052614c81d281a503c067c17b10a2152c61480cf22bf12e425b844b257d05ee428854b0cf2047c06f817b006a00cc8af94118fba1f6c3ae87a8a81f174c40e504183524102a06c81d10a250262e9881e9d530d041a28a0e9a5b176450c48e185ce20446ac481d91c2207455d8acd28162a94975836f06f228fc696481d95762b344708ea910ba20744709408a8170dd492a4ea995762b34470925514ce50249298a23150a2b1c55880690e860b848848ea9068a294a929c7f70b8e206a754c7f70b8616642ca9253014e1234754540994ce37ec5428ac715622a5c3a1867d05c24502927c90f193534b65428a27944e29ca470cabb11c22a92517c3791035238651787f7249e206c2cc807b11c2214c696524f8b8628be4708853281228bc3fc924f1035) (q (ReplayFast.packedGroup 6 0x1bbc2d08c071d5a1ef469087470a6a11fc5878887110223d445888dd12e2269483482111d762bac0418012916325647ce8b888f6b06e42a786ef0b42266c4b388df120627bc83193c7042201a4874450b950a3ebc2858cfd100612f41c185db116224d44c789c9098e0924101854f0dde1684511806906ae058c69b86270c521ed43c38aeb112621fc00a80c1115e253e4cc8b81278d1ed6313816306ae1bbc2d08ead129e1d1c77283b50f693b960b1835700d216845878881002a03049fb88ae929f0d5c37787b9056e253a69bc54f1bfd26c62d0903f1dca3aea263c6ef13924ff475689b10cfa153c2d08ac10e62131a458c2030b4234dc12488b1144534de4d3867d0dde16849fe86d108f2266c101867d158222c43988a231a6e005c2ec908e9f5f142c5634c079f5e3032033c1630b42437c7098067222e32b24a7c16300d24f5c32a88af207e030409c91e69163259c45889031e11131e3dc87b705760adc29a894f0c522594690888f004211fc4778955098e1c3c11f818d00021b4c60393d0929f14d43bf86ef0cfa16842a78aeb1c2623a44a7806b12ca4e7458592db12c61c3c5a9818d16194f7626c933499fb2b342858abb150a3bd49258a7315622b1c1db87430dde20ec4ff899b12ce33f49ee8bc0a84744ec3bd450b900612f4285940f908a18043018b1b17a6210a9f8c2f90a2a3ee489380588a172b343d58abb150a2a945398ab10cfa4fc43f18c7914464d945428aa50fc631e451183b724963bd454b83411dda4434a07898f13fe437c41d8c150a161d344438627112607841ef9089121a2f5c657830e8a17016c33e86530caa13a40a9919522ba142c2838a3d0de63482a07ca8524962a5c77689671206491ca06cfcd061d4fc65428aa51dea319c4ff8967119a40ec16f938594464d9688a8a52a5af135c9c293a2a583496477a8acd14a6381416f913ea54b00cc07e85f109e637a489d861d0746048c8b0920909ba003412c520989b24a9286cc08d25ad42b62e9881a9eb32e045d390d31ab927f63488f58869f294c51e8a23283a07641a7808513f925be4b78962942f176450b4b4f8e622d3a660ccb7198232725a7c6ef169e268c66744bd87722b2a201c36d24110ee69b284030772299c7b784bca0070dd440f4f6f90aa38fe2e98bb4897b17dc55d867d150a1f9c33d86370c723dbc2e98a9714e62b3455883a921b212f488a940d1c7e02e46fa80170cd242da7b7c6850cfa3dba256c4ad00713dbe01c8ab115821d5c25643b994ce100c2fb83b8976b377c40a4825902a207c3fc837a87734d942018acd0c7218dc1dc8a8510aa393ca0a882507620b8477a8bb51edd38ae2e9854b22fa00640ae43b9950a0ee454b4ddf8172207a610ca7318ca288a1dcc54f05c22b341d88825119627e447f910500721cbc2569277158e29cc3a18c651562288c88a86910772294a256c8510a963082201d36508062aec2568e2b14ce2a5c3ef84ad0cfa377c01d8a850fce3954801940f1599377e01d8db590a60dd416a8ddf0c92053c6da5003955e504c50b44ad895a299a715cc3b1dde2a9a201d36520062a5c5338a850c8a187ca1190ad05c2153c92093f11dde2124931895912e23aec03d8e2b2582100aa11ca850c8a187c0a7814d1c5642b672a803a9c570b842a7924127e23bbc424926312b225c4a0e87f906d642b4715542186ee17647ff541f9fa6288a9f8d3f1159950765118cb714a5400e5339365095b2a1401d84ad1cab176400b8e170c9205340a18d9a94b30d0467283110366395240ec84514b2400c40e524f908a493aa0ccf0f27a113ee27d854ca7e3153c94553e3859e071482453e188e200a26ecc5d50a9637621eec3dd24e92fae2a38beaa78f388c9b78b0f273b01ac2b6536f8e8e06ec5a8536580962b2a68fc5a31a3d46ce00b91b282fb17dc0be410580120412590c2df164121060a78840827b04f45b747678ece4e72932c6f724c94ac634e92b08bcf15442f3501185ca40428bac2f522e906b637981aca59f1d1c9f04f0986ae3c22104c5a10411458607f9160a367173c9674ec186ae3b020bec84902f926fe1a089be820b46cc082510d8b4244328afc66d22bd4c6637793e29b7320846dc529387e24c62909c5a325252f1e2d38bc6a3d71ffc8f548418066484a09ec84102792c4e38e8b129b9b1a246e6536387ee4fc292ec2f724b948463fe9210a45b1a1491645e79046179a81fc5af207d46460069190a2130b848844c9b85be326a808c555202138660118e1883f31ff40fc48918d122242498c7fb1261489e1b39226a6c31bc440551fb8ffe47ea8cdc501233545ce34a91729cdb1ffc73651758ffe45d25b1c7fb16c53cce1ae8f329c1b1a7c706533f880a3aa2972c69526c14b6e271936e95bb1ff456e51cb8ff2472a7f4c4e31fd141e62269078a1430a0c85052bf961e221c5758dcd10c54a2e170882519f633da824c373209149867c28464a22701ac7ee510d80d63bb286fc6291d8f056c32a4dcd8f0e07743694c5b8f0e407c3694b258f0a2baa195c6850de2388c8d78b69110e224c12bc78b03c24942112cc67195e4432111c757267d015e67d92e48097095c02b804b0bee2c943fb85f71dde170c2cc8595103620546e68489225e0cac62d8ec7239a031c1bd822504462c7441f883d0ce6) (ReplayFast.packedGroup 6 0x12f44d6869106ea2e243f782f705f2206c2cf8aa5001e3d6426c8b3112e2203c07b85f1023e187c6fb8d9b28390d3e2a78803097a019c4d686910fc62a942d08a53177a28f40ec8bf70fde0bdc17c800f09b22cc440780f70be2187c1a78c0b86ee3d8a5fbc69117ee095460591b923620e8c07b880f255a00a2605c761270d2fde4d68a53147a0d0c3f18691098e46e48d883d7063e24345c08d5d08b239c25dec803097a019c4d68a53154a1a445c482f705f2003c26c8b31101e03dc2f8811f0c3e37dc58f8d9b14452e263488067100612f45c4825503824d2c6f6880f237245c25c4c803097a019c4d68a53154a30ec26391b923620fcc1f880390402135c5c4861f0be203dc30e4b8986ea2c7c5118da7002e505a5c2c06718762b32598c4d9073637f439249ad8d221fe41f782f106d637e474c8335001e36749bf83c3101d268e7028acc9163492c456c54f181522160b18a22905b48e4014481d804a008c3bb476b8ed635e2366cabb14e62b345638ac114a628f493b93fd0dee49944d18cb4898f1a443b084d125aa4bc494e84cd17ed019e0338a96897f17bc1d0406795762a945398a85100612f42638067103a153c41688ad158e0edc25f82df0d9a27fc4b389031aba339422c81a913fa1b0c92c867b119912fe25f89ff12ce2212456c803097a131c033881d159920b63c3878527fa2b3434883b7105a259c4818d5d08b222147528ce4910b40ec9c2482d876e16844c789ff21be12fc7dd8aeb05be0d043a58749221a2c3a40ec81d158e207441693fc80cf019c539482d8ebe1a4435f8469263d019e0338aa48e073ee412c420f857a28f2033ca85041e27fc26380670e062b34366c3b71f7640943978ac10d221b32381c9ff26ca11ee5668a23076e31e4124c7e3106d019e124820f150a131c40184bd17121c0c51e86f7147a0af41a089c9131e24d465a87bd08f6288c0b186d921da019a23dc9c9057a1ef42988cb50e5e24d41a08c83016617643a98459163a11ec12f864f0db210541da8e1288f7272415e87bd0a6e07641a089651aba258c4b48b5315fe21dc4558d95138611ec0da4753a2f61afc363827f04e64b9434993928e0730e44e4893526ca28f45298a23040a32d415e89d50ff20bc41eb872f074e0e7c1ce904f13a22c7491f833c8db30f7c15b84128d9b0edc36086bf08b206a46ae8b8519c912fe5668a530ff20bc46338c0524910926416820f131e24d454284c7100612f41248a23097e058c1ab8069040616842a786a310063f4c4b1896d181222d46b1903f20ce030403d801510fe221444989ad0e060adc20983d714a61fe45de44bf82c60d5c03485a10a9e021482d89b1115a2bfc60486cd0b1111263fc831d85e24aec59b8693001d092654284c7041e27fc9b282df068222c44b68b9704922b341db8fbb061e319c39781a90ea64922124c4c7041e4d941a08a8505be22c44b68b971d6a153c2d0896318122bfc8028b5312d220b449a881d1a72189c86885d904921fb45608c2f0d0a116436686d90b12078418e8b3115d6404c22484bf161d1b363668581138534e62c1858708f201ec772482d950a131c2d0820f13fe20b469c896312da2d4c57f8c09172e22ac9b282df068240148688eb50fda39d456683b71f7633e46724e758a9e200c25e83830bb620741248ac715821a145868b6916620784597888d202222ec0764d39898e2a14458882c939f1fe41788334916343442ec87ed11622b3440e8d38916320bc458482d84061684511806906ae058ca0f896312da2d4c45a8b97115640fc060807f002a21fc431868905c61b4c0c38cd0841f29cc552882d041e1bdc51e8a85105a1eac2638e75139d3b961bc80170bb2366c7c484b7030211c401a854c9ceb259c86885d90fda34e661784591ab930be00b8f8909721474627854c939f3414542420f954a2a1441684c720c6423c5118d39041d22ae23f935a836b21fc4438013036a0842107c9a71dca024c15e83550a9e25cc2d0896711be1a8c2b58f0f185e273c431886b02b621fc4558013011e083c4db8e749a7316844b38f0f1a7228f2847c9671fa5418e5428d05222a131c542882d1a0a294c4d38d950a9e16844b386a30ad63c3c6568c2f139e016c0a9915c9a0b259ca0f49cf90c624fc71e92610a6e34144e74faf8116270a772d115144930be23f843f0da120b654284c7105a3b94263482d954a259c2a78d5d105a11647d7882f24b22b0434288cd222a30ba7d7c9fd158d3b965c48acc9a73269c049890f03b2401436b908907be083267ec0f707492e2640e8ac69163357422c90d10bb237d400b87ed10ba12e43e586be905b40ec51147b585be2332328c6511f75131e55884c714e51b3e0af8654898f131c54b450b802e17648a344c795762a947d78a8519fa200c25e850b0b4220bc1c185db147a0d5415e87b5126a263c4e484c70e0a1b3c313862911621e1c575882d17121d143a387ad1a6f4dc45874b89857a0d542d086ef0cfa153c6068d39132e267c32788cb171a10541828cac91630af41aa86ef180e1ef4397864f082a104c1d383d71b224f2c58e46cf86aa0af43da898f0372153c37785a112ca22c43c387850d9e30344f7936f0f5a2c3c99186588d9f265c4d08c0911ca160c367820a916325941aa82bd0f6a27240dc867d0a9e))) (q (ReplayFast.packedGroup 6 0x423e2138e80a0c7142c2e18d4b02fa15fc3fb8c0b1615033617c80ff00720164740812101993b8e28087769a97142c2bf8d4b1ec63b8c32085c302fa1fdc7628c0b1b1d3d8e2e187f70b2a166424684891d8a003c936938307e24582777cec5001d3b8e320863f26ae4e0a6a5cf6302fa15fc28587f710923bbc61d813d103232f41f983f10b863b8c6a54f638a1615fc74fc3751b1930e61a28cd096cf0dd45b3452f806a00cc07e933504b213cc993444f81ee4cbc2f8417d8afe0fbc0be813d05e20dac2858f370032273c37587f72576068400781fd1bf2113c22982a324b20e741d38aa5150a170c53584b10c3e14c456688371406264432985af144505f6285857f0fee0dac5dd80a707de1bac1788f371d3e341487c8039001e134c24985f101ee05f430e84f909fa140429789db0c2e214c8494aa38fee027c1b88aa31e6d2d5616581ef045d15fe2858b550afe30e4772c8451a9d30e689e8ca724a92d5661c857f0a16170c3fb881b281e3b941bd8b551ec6497c5664f63a81e170c3fb8b890c7e19047b18f87001e1a4c805c4691ce13e1e34a910e9ec70be407f80391e9737a4740d3a507452e262cc8595013212245968b8896ab142c2e187f70afe206c61c8ee506f6503c7408ec51e963d8c00782f901fe02643f9859b00b219ec23c805b157628f45298ab103722d527b1c69d09b248ec3cb900a9e9744b42cc934527cd30e628585c30fee15fc40d940f05e2436c8e68f4b187234bc65e848d0912003c8ff81a51bd20e7261cc2f10d261a5461c4f4b85e2142c3fb8ec51bf230e6535800f187248ea784c7dd0fa60a8416b4ee58afe142c5428aa50fee170c6538d4f239221147728acc9b1f003c0548d8e9dcb1d4c5294ec585ee3d2a74fc7f706de341491d4bbd8aa63e1c2b94b0b8b2a16645de848d16153a063fb89fd1ceb30142348b1898c32fc435f44f7896e12d427b854c8aff31842bf925498c331842bf850b194e34226fec565062137de46881bc9a132a9474f8a6698c315fc92a850b169f1fdc2e191c88aff142c2e1857e96173e5c513d1450be11d4e16f8a268aff15fc42e8c610a1515fe2bf850b0fee1d4c65e85c30afe1d4c553850b0fee2c2c6848d4b0c8202a42cd8479169e2a9c1018abb150a29cc5588aa5158e288c9fe86ef0da226944d58b8117ae22cc6f6c5af1e11352e2cc8bbd1f2e02a42f88035228934263a9857f1a1234e655d8a7315622b1c51e8ac127fa4852697c4b5089e4492684c50b0fee4722682c2f107f244aa585c57f0ea62a9c2858d0516162d3e5588abb14e62b1c5298a3d15824ff45a74d058a16329e1bc92528e2b0d0438a47538ea6170c2854c85838a1b1a61cc0ff161602941fc8059073e2fde09080788ea7142c3fb857f0ea61a4c34a800f01fe2fdc31f86410072205458e883f048e43125efcbdf207d2fde2ca8599194e148c2f847538a16170c5fb850b21b61fdc3a9837b10351d4e2858bf70fee1fcc17b82f9187218fc3018bb10c02153400784690ea530e63fb800f0b2a112c7384bf78a16170c5fb4c338c062c745d88c2f838a1b025fbc7f70fe60be417b90db103620540078379177a1904054859b089620f435f4bbd8b2a16642288f970be12e26887800e8aff15fc417885d1a9e142a5c2c2a1045d2cc614183d48aff142c2bf8acc96170bc474083711e6e18fc8ff457f8fee2c142bf8b050fe2352c07f883f17660e8c9c08d2e960b4f4c9e4457f8afe1fca551cbdd067115fe17b82f9001e20f49cf839a897f12fc95a450b80ce2a5a25ecf6d106d11167628c76869f3efc01c4067950a2a942a78445097a0d3c033850b156228f452981b906860b7c5c394211445142e61a8aa2897b3e2c0334445869e142c55384bd157a2aec5528a85159a49648a08445106627fc4cd8ab1158e0c1c37786b4897b2a945428067100612f44248c33163a09f4910834f0a9e2ac452982df0afe0cfc1ba8377135b28f48558a228aff21246198b1d04fa0f14216843507e6369c838450b869e019c7778aa5150a2b342a785a1100612f41c1857f15762ac49268ac714a60b7c33e86ef0e86142c5118069068a2c7c7e98b0b1dda189c314896908c20ef41dd9319112915fe552854f0b421fe41f782f106d62eec4e78df9271e01ec0e684df15762ac4563867d0dde1d0c2bf847f090226b451e8c0d132e267c5938b5318122e345008ebb273a3c3c41d862907764afa4d6cbbb07de43e400780971a4a288c1d38fd317ce20ea285ce552262142a222c5a1195a259c4ff9294869f019c1a78c3b100612f42228b05150a2a9455d8acd24b226b4a10854f05be2cc433d88cb12c6507a598c2df1eb2243451e8a2306863212582c06718762a8a4d6cf8b14a51116348822313fa1d5c7df86c125d627443b584692372431401c800f07e64dfa1a7cabb150a019c61d834f24b22b3493b940705be20cc9b28d0513fd0d3e5428abb00ce200c25e84c723721a443518b85069e11148d88d9105ba0be4552924b001e10dc26c8b310e5e203c8a0883301ee1a244ff8a030be2259c4c8861f1aba3c3c32984e71c7911165c4834f170a153c0338803097a26b41eb83f307e2492c5638a53147a00e416f834303b2140c18f8d09121a27fc5c089591066370c2228f0f0d0e1a245824b89869e2e142a780671006) (q (ReplayFast.packedGroup 6 0x271617b8aa90095207640e804b02f60ee49be800f0fea26fe2458b2c903b012c0bd83b9103a508c5fb481d87722fdc40780f721021c742f843b9827a21245d7417b809605ec1dc89bf26fa508c8968f95103a376c4e24af185ee2aa24e2c9c505ee2cfa4e2d13b001e480c22b84f30c3a42049928258937f012c1dc89bf0932170c95c49bf8c0226fc34b89c4937f18043fa84bf0fe6340417b920316590ee602583b90fe21a6434d800f01fe4df47dc8b1c8773207401b803502f6012c3fa848f223a14841dc937d137e00344bd8c3f232526fe8968af08773012c40e87f5006e00d41d581cd0836123c30183b902fe26fc4bd87f30be248cc16e82f91b362bc49208459150a2a5c5398a53144632cc99f808525c52e2690a8ab0903b012c40e937d1f2a20740bd804b0fea508c5c48bf7a21a4bca5c4cb2d1673122c5474b2d8dd21b8c15587a496171fd40f886e8903b012c412881c938b34047ca481d903a012c3fa92b70fe62c64245919083eb1b940fa819d260d2076025882500961fd43f984bf1632122c40e86e903e24cd225fc60116362c743018afb049e12fa4dfc36f1bdd209634b8f950c02340240ecb1d08a217bc3718b390f4920665638ab10d7b1cc4560467595f60e6a18ec6e91c621b8a0bdc04b0fea05ec42e88171df219d418e837a8ceb05ec025937d0d1e44ec6f486751dc6271233ad37d1b22185e00784ad891611a44ed441b8a4e148c37143b98c022c6c95b90ba87571b9429586e882f7012c34787f5163a445c2348a8e819f0f5c33a40b190a20eaa025c17d01621fdc31a85bf009617dc067885510323b0c7b18b0a819f05f4058919702fa02c431a804b0bee1fdc2df859922a6033c542848d091205ec30b8cbd001e0bdc3f981a5034248d401c83b907f202a465386cc87730bdc998839d074a09ec9a9417b80f63b14895800f24da294c9c182f901fe02648b08ea905be0f5c7408321074e24345eb8c20819f18d48a985bf0fee3e1c5c4848914d64bfc58540b190060ee40be85d3016205ec7ff94210a9638ac31b91490836033a0bdc17d016205ec1f888550ba650248b583f107e6106c29f803882f705f405885d31d862154801813d1a9605f405880cf8ba6215440a87ef0fda400c2fa91b9214a0e7407b89d100524d5436040b182fa174c05888510a9620543fc80cf089218e40a08678819f05f42e980b110a22054067817b0c6e18e4256876d01bd112680491470801033e06785f50bda42920f4c6850e1902c60f480b107ae05f42fb8449159a2aec5638a7314a628f41db82bd03b226fa224c17d0bee07a405883d7089219de5668675950a2a5c5398a5314460edc59044c79f623a02224c5d3002e0de49f98401006e11220f4c0b102fa174c1fd83f904a217dc26380390c6e07a469c44c782fa17dc2e982510ff219a492c8acd15762b1c5398a3d24ee4ff4263466985e23012263c6f71af507a63fc912a816307a40be80b10bee294c5428a9714e62b34511933f076e0b7c4b544498ba6005c1d5837902ba19dc85b40b183d202c41c1817d0bee32ec0be801722be0eaa0f4c0b102fa174c12881e91a720bc43fc82531bf20e9407f8eee83d3174c12882f10ff23b442fb90e9007218dc9be91e6816305f42e980b103d200644128449006e19c40ae444983d202c40be85f7098e11240ff8669007218dc9be86bc889317dc874844922964df2263c17d0bee131a0f4c0b102fa174c1288675006602bc0f482f901fe01645fb8e8083d32cb40198037103a003c0f481c124b92076234911701bd19d60be85d304a202c42fb84c70cd200e431b937d165a19d483b81c1103a33f43618d9d08e24bf401450779aa219d267ec81d166119d65be8af08cd317dc2e9863901fa4df4056815102d63f2433a8814898f131c83b8038898f18e488642518ff24722058c17d0bee02c4263825105f203fc8554251965a19a417b8251073a0e9467e80f716621b025f9c2f917e519a65be8e70898f44542fb866903fe488401c8ef90c6e1fb43f7937d0d7a17dc2638039236218dc26b913121424df49555221a22a07fc4238669007218dc9be86bd20ef135c2fc913301bd1af6596923f249a488423484710d7a41dc00752218d8639c44e89220a49b1afc360846913a24c2291fd23f0d861afc40e933aa47f11a42388b19001e33f43609077a5fa1dda67ec9d119fa4cea334c63901fa4df459680df263a445a058d11502fa174c00b83ab06f2211c83b8033216e19a49be80b1023941de8f182010382367483b8230a4430bdc1ce51e7a57602ac19e81a103f945c614081c8a2bb19ac6ef5147853e1f6a4f1ca85152e294c4f18a22a28b1d5c3488fbe863b1fe49be831c939f215476183ef06d6198c21989cf053a00e2899c691049e203c3954aed95da2b02883c2df220d44c626c80df21424ad2895c2f11bf23b1400780ff26fa17c426b91fea24b42841d151178d860a0435f510f85be0d0425e510da1da03f49be92f5001d43b6019803527b943a607e82f107f642ae7dc80dea12700d49525063a092288a285c4f90a9905f6285817d0afe502c6c64d8f80d20c526a5c383197505f628590630c8218fc2e18d4b02fa15fc3fb9093197a00e41f888151036109c1bb8d8f05ee44ca849c5c30fee36347c38c0b1b1e205417c80ff0072) (ReplayFast.packedGroup 6 0x2fca331d31b054e2fcc00744bf80961fd433b80b083eb02c43318639009607d425f86411b6a053c07e80330fea4aec458879325ea3fea458c04b097e07d43318033016218e432080fd029e36d495d88b10c3e29b417b8515074e278ea1089e294db00cc00782f90e0522c63fa800d03f6425a333cc4b0071185e3cd82cd187a36dc33393a083eb02c4331814f01fa07d497a804b0fea22c460282f90c2d22c605886630c8212fc0a780fd03ea4bd431c814d0c3e29b400782f900b214549c7805b024201e472a8c3f09f2464c23c8a8511622a5a536c1f509b202c43318639009612fc07e86410c3e122c22b84fd26b238ac4dfca85152e2a945298b1f144507d60588663029e012c4df8033006a1e943fa82f703e919be13882588cc7012c578804b0fea02c420d8675007227145f98665097e2fdc42a866f0862198c40a466f897e17d48dc44bf8162012c3fa84bf281e106c33782f7189600e431c8de90a2919be02587f5016212fc20d940f0cde1e4c73284cf246e03dc5368a9f212129b633a8cfd007119be02584bf281e02c433780330c7244ec6f482591d1119be3fa841b0cea19bc0078039138a2fca337c7f50836002c01c8bf70f36199442886610fb512fe0258af114da19bc0588d83029e12fc4dfc66f00961fd498089bf001d360e02580b10fea4c043fa85f717ed29b60258af10cde012c3fa8a6d0fe60be4007848b08d2276c5964bf78c92480c18e4a6d97ee19bc058804b0fea360c5368649063a19d49c1920294db360c5fb80b101fa053c54f800f1bd20e7c178804b0916012c5369190953f05340a793f094db190430f89db08b2395454f8acd1dc629b43f08dfe94db20cc41b874314d93b8e4ff8967248d360e5fb866f0162012c3fa8b2d1b0600cc32289c50cea2fcc9014d838cde02c401c864110823aa2381c703074933f63cf82530e5a2fcc9974bf780961fd433780b10c7219d418e8039138a2fcc848466585420a7437246618cc2199440a49c585460a9c37246778cba197c40a466f8162012c3fa841b8a5214b4371417b84b24312058c17b009602c434b868f0d3219bc42a8baf0cee012c61f841a8cdf012c05886970cde19de4128f948cdf05ec2fb804b01621a6c34c8035006e003c07f937d0be2100429385230fea1b9c19690ac8a5f2a5c5298dd7144502c64e280b0883714fc69c40b182f6012c05880370fea0eac20d85f101fe003c24a86e30a4214bc95d81fa8a5f1fd42e984b7043a206a227c3b714e50e5e542941f152d02c60bd804b0fea0e5c29780b1001a312c01c80cf81fa289a058c04b02f60e5c42880df0bea02c48dc82d3019e00e41f9813f1b0502c60bd804b072e14bc412800f01be033c99a84510161033e42887f5058e2fdc61e40b199fa012c3fa839702f614bc412844f0bee2144371831d0dd21e6c07e867705e2440440a80b10cde2b3405680cf02a119de33b839e99fb012c3fa839702f6037c428827b21421f745fbc66b102919de1eb83fb03f602c433b452f8f26037c267c24f0eba1c9a1cbc9c5072d113e9019152872f0e5c02587f5165a20948484397938a05ec2fb804b0fea17d406f83970cea4df45fb800f0ec6136401c879f13e50e5e02587f521da4c0a0bdc04b072e503c0bd869b0d2e3e5407f88250be244ec01b84cf1dc505ee02583970fea113c625817b006a14ba0bdc04b0fea0e5c22782f7281e33f40bd4aa98dc21f5a227c04b072e1fd4227879908361b8c2f8849524cd113e1cb940f02f6012c3fa867507e6052c1fd80fd089e4a9494485f105f2003c22886e323221ba45ce8aa91d532b04558867f25812aa63fa8c370d7e08543e08816889f503c96b804b0fea19d41f9844e872f012c1cb803715521a6434d8697001e03fc2f884f31d5244ec771c61d04b204948624ea9872e2aa4025869b0d32003c07f85f10a46149c897868f187e13cc34b8037006a05ec58d90c51b8a2dbc737c4010dce07cc8c94e2b86ee44826a5c4d70f3a2d12554caa905ee2cfc0254d0184960e8a554c17b072e012c3fa93010fe64d44007439780960e5c34b8aa9104b03fc9f68d00872f05ec41282f7072e012c3fa8cfd8cea0fcc9524cbb94e639bc51e482582f64f041cb817b00961fd433a844f165a03f484985f108a22c62227c0fd089d19d618e8bdd168e1b92227c5f11bd213cc26c861d001e048c17c84259d0245821cbc04b104a05ec0258af1072d0ee615687a4872f1fd498087f5001e1fcc1cb86030be219d42288b2c82f7012c0bd940f26fa10947ca8c1d15e2113c1dc442582f6503c9be804b0fea3e54212881d806a00dc297c79922391096a07937d00961fd440e8853089e0bdc625803901fa0e7c5b8881706ee10948c2444fa81e4df402587f5089e003c89d852f09160c7240ed40f00961fd41dc82f7189600e407e8fb9073e0f5609283d48773503c9be804b0fea113c00783b908a24cd42f8879b01ee1b9430e829d0a0213e43eb444fa6fa2fdc2278dc88773503c89d804b0fea1ba4371879b1c62096407e8de9074105ee025817b07724df455487f5103a32ec67e83ab001a30fc6ce81ed237213e469cc48f232533f6554804b001e44b465ec49515dd32ee01b913b0fea0eac65d8ee30d821afc0ca84fd04b24d0265dc79d15a2389c24a800e95533e54025481d903a)))) (q (q (ReplayFast.packedGroup 6 0x2aa601280270a8e07242388bf1155212ca950c7f108ad4a763788abaa1d30dcc00b90e9045d4a562808614a4bf05cc6ea51f9904647e292eca85159632e454b4a878aa2153c54342c983e20b24117524d8c42306a04ac09502da368291fc35f05ca01741894c1b8b4627844ef89e9170230244c88d5d243e194c22c8c1aa387148429686789a6734cc61151b18b9a466282dc47318813b0616b829b053e0e72684c55115352c865908598992723b4484804a9643027401c48ed86de0dd447680af25ba29cc5298a8506f2288c53383a91642324c54b48ed81722a141b78a5305be0de4511837514e60cfc54d85511a122a940668acd23120edc63293ff11fe23b44654d09950a154440688149927294c16f8a7314462a143fb80af14ce0ea463288ff15fe326c03d8bd51a1123b63fb836f14a60de41ba833f102a1f943ef82df150a288c0348a73101a2a944238acd076e12f2406c2df14e6288c542864d02c631e408c85af159a37fc5c3896d170221143128b9710f626345638eb50db2321c4764067958e29cc0b18abb14a60d2c0338acb0dea20344f488b320b6324c0348a84992720bc8d840678c9a15f42fe806697bf2f7c03d8a67238629cc1d482e1144619340258a8518422f5c4998c931d823422649c7f519253b06539835702c62b1c760841507ae0af419981f314792f7e53382e1238629cc1d48ea714e6288c5ef8c20a38717f48e1804aa46717f405752218c9a15f470e8cf4a4232c0c2b74deb8a5e288c48789351bd51bb63f787f10dd940361db82bd201a103a4b5c357076e25aa6e8c68f1ba1030e0618596a4033f541884f459dea3d1454b51e7825a04ac19051c986a620228e3d0870f7d46c62fe8acc940f1d7450387d4a32f0bac431518593c23fba832c8ef047d354e3998c9520ca354a8b5c5f901be45860e28b48a2bf1cfc3a0888a96f31b445bc9280a2af3f3478a48958a9e0d1c8ec89e113be26645c08bd7181246bc8898e23155a3d1444a515382da4faa8a5c4a30dcd45262cf8d1ca28f3b9c903848b232544c6173867f227d44be49d8588a25b1db43eb512b8d1e1b8a50ac4590ae528469e78a110b5a2852887cb8117ae50342b54fe78f0e3f9a821c1a9208543a682490e7832a080285dc74b21570eec41d50998cfe1bec83f4e9b91161a2c74d507d868e41f2788c88b110e21a4788808b1f1d424e7ed9156955b1204556509185761cdc3dc508f8f721edc7ec9086a0fb0b7c7f14fe783c2439a1c2c1f307093c464498863011626da556c6271ecd2aae34d81ed075528de5568ac3146e2aaa556caad1e2228e26e9cdd316913d163148fe686570b7c889832a9a8b20a433f8d44996f0af49bd41b18b42153c66986f513c2279c4ef89e91a2a2e044d48c0913223dac7378cad1e263d9c65b8f1f0caa0234240810d1e8a06c46e68e3c8363022c240847f011a2cbc66989e7135227845c086f50b42153c33e8e2303621e1c873506588be1bf48328738836311fc046808b257e08343a381b1184538662f58e18a0ef1f3414d87269fd3002c7f45071a0e210c2801ca31100d3fee00b907c9fd334bc01c4edf9dbe17c27d8c5cf1f113db600b822a9ec70db400b8b549ebf0b2c9864f4b802e057251bc6ff146d0df61be82289ddf07141144ee38d1e445a76fc52308a2289a6f3c3731bcd2e3e5c788068e23058c1a5905a8e1f1c3c3884b4b9f4e2d2c7f44e6f89ce194a735c48b08ad132e24084ca9cab1a4488b4db78d2a070c3604db599462cd48d54d8385a208c414087d69a5f03ec513470f8fbe1c3a693d1c710110856167842b042a0a1267ec7311cd6201265ec699197a00e2625c16d1a4d30a61db8f1496ff27945bf8d0e97ef122c2574bf383e21b9a5c2c16108212cde0bf90b6953f0bc499e49cf85e62cda458c3b7221d19de1db8fbb05be0d047b646638ba228ba30bc821254116464cd8bc082ff047c0bf458f8d22315a25fc0391c622e120c8cc29032111261908bcd2401105e3cf909883eb1fd47af417b83e60dbc8598d6e819b211c40a40b18f3e1cb2057c04b016207d434c869b0d2e02bc07e814f14d902be05780cd1f1612fc06680af281e012c0fa86970d361a643f880b102f618fc7ca803907f248420bdc6490c8a003c294851f0a5a03fc3738703227607cc16b900721421f5a066c04b015e07d434d80b10fea05ec20b885316ce205c40a8f95089218fc2c880cc8893192432281fb2359105e0bd80af281e012c0fa86970d361fc47ca80ff1e9619da151c68f0fea12442e18d2f0b36206c063801882f7012c05780b110a205ec30b92c682f7012c3fa80b1015e19844288637089205ec01c8bf3053630f20bdc04b1f2a07d2057c04b03ea1a5c34d86990fe2198c05783ef06d607e400780ff0e0502be331804b03ea1a5c34d86990fe202c43fa80af0c7e0a8c007858f1dbe03fc40a908f103502be0578663009607d434b869b0d321fc405887f50c92191400785290a5a03fc373870303f60dd45d79037082e44ec0bd40af83ea02c431b8663139e215431a804b0d361a643fa8e4f102e205405780cd001d19de20087028cc7012c05884bf0cc614a424886488cc7012c0fa868f0d2e1a6c34c87f101620a8c01b851f0a5a003c07f8703187e39ba151c2a317ba0ee437342a38cc600e4373800f0546) (q (ReplayFast.packedGroup 6 0x41e42594d7da67e41aa5e6c2cb05624cbc5298a73069a2b3401c8d7d14ce2f340e691ac9afb0b2c01c8ddb265e100401287930d2e2b44729872509aa003c07990a482d74cbc52987930d2e2b2c6be82d505a20b2c539834d02d600e460e8543152e4d4c3e9416b9afa0b443c99297265e294c56582d514e60d3434b816b20d61b943fd8a97267e1c949a9c72f0eb22b349a98bc913fe4d5e06f918910654d4e7f79351a3162a1294bc75b0a921f4a0b5d32f1afa0b5416582d10432086c6b28acb14a629cc0b58acd15b227845d392970e5e3eea94bcba7159a1e4c34b872522ee4624633416b8f2605ac3e7c54b0fa505ae2cf8dc90f9e05ac33c8e95029a462c09180d1252d2f3670a8bcd10e935f63c98d7ca697368c1155341a3720fcc218533fa2ee45e2998c1790baa379a997c7fd03e63dda994c72f0e862dbc5664f698ac2491c4b38f6892df3bd454b896f072d4c965d984d702361e7434b8ddb13ae4e8c57d877a9eef1a5c7bb4e0b8d2e382a1becf6d06f94c8e54b8aa512a640e2507c35f141d4c7e00b8ed5013e33140a18180a63b125c773530d8e0e1782985c46d00e92efe1b98bbea613169c32a48e991d221940738240a60f16ac40453038d221d7c8bf52ff89fa2732975c5bf01994b8e3068ea2a5b713e425c52c7802e12e2960c5b90922348c87ace1709ed3fc6189830f022209b47f84f758fbe1f8c5cd86b5218e0c4c088826d21e9274e41389d29ea71d7c3488f5299d7277c57f81d906a2279c4d486f90da61f9c191831f026e1a1c36b809310ee0214045820d10c633ac7ba52b184e208aa910c551170d35fe16a8d7ea37b0b848de518f8b9a4b028bad1b113b144de011824f226d378e4268de2a2e715643458958a24f174400b8df506f22cdc01a803302ba1f447db90e7a1ce08c286ed18924b2469c34b8793099d41662de84910b2d40a61a68ece9e9f1fec2c9814d0639375e8148e1499ff463c3744327865a0c9c48c8bd707ae31f41d482e103520e34188823300b64a3c34d81a699832b7424b81f30ff61a3c1d5838522ea003c17983ff22e6310a2d2ca53152e2a145118a7314ce16946604bab99fe336259ac855282926ee5d588068e734284092869d0e711d4685081250d3a1b1439cc4fd089a4ca401445e78dfe202c59a873880072e9c5c088230aa2405c419856b04da044427588870042250c4dd8003060a179c3a889588007000c0208fbd08c9179e5c0856b09d63c3c6eb88628a1f208c001803f0bce3c9c28784c89d7f08ec1c64e539cca1e4c8bc8724910b221432a4d258aae488266dc7f510a24162543c3a3073a051c8044a7794ee2a1c53a4c85a20a299a5aec655154929de5438a7690eb3bcc70d47679f72449c1cf46a192060b165398a5321ba2b32051c5b90fee3904423881b194e0dbc72980a308e639046b3883d1909028e2dc87f710360dbc19f8ca71c82211c42480a30af617f403a860f1ace016c7a080090016014496287f322f21a843b38a3f14e62a945118a5314ce058c1d48ebf18fd028e3fb85b910360dbc720833f258e028c5ae8479058a11645638ab115762b0437793fd19b50b163fb8b5d091a2f3c42385fd0c8e05241fe846f08ce21241628b1b26150b1651f8bcf02921fdc5638a73154a299c96e82c507523d3c95888751269028e2fe8ca70fee16e440d836f067e3904963861108de34943fb916d1f2e119c424802925b6028c02a803925c620fc740833aa5b73e5c03d884710921fdc007883f1a024b6a971c7f700f6211c42480551f724b6a692c07b108e21243fb814d0152191c01b883f0802349496dcac714e62a945298a6725ba326c5e68f4e9a030bdc68052c7908a390284ac0850b5240e2729d095169a348c05185fd0c8e385c296821d24310dfe511834505be0c64481899b147a0dec1bf81b9080a02e46688313150a016c9608ac70dfa394c4248acd0e8633747554e53a58e394a658c9db19624e222c5ca9b2312162a871c74521c54b5e5298abb03b2270a35ec1f316c50b162e684670fe63b9c16e8a6708e62ac422c8bb5019a206c4248845154a0cfc53992dd158e0ea47a789351266266c4818919061e27940d48a3d21a217f46f58d67107e184441e8e33071a08cc142821916c62aec16286bd22693d3e53983a91e9e32ec8688a229f5706e437e87431f551986481896706ae02cc542910718ca01a452987e905c20c5c3fc8a67035202bc54d8119154a174c96b8a3d003206e455883970ae2116425c86c30cc21a5453552d78ba60942963c1b91a1e2f047248acca583214c40a52bb8872120a8efc63b23bd4ab65eb89591f3a0c5c17292ab90c60ed444347519cbe1a2c3a84dd79f3a0b8c3a88c8f8d1a2562388cdd70b52323c38852a58fea205a911c69702f546369f193e0a2a72a1477a856e9a8b35145604d83845e08b416781c89af31a3c5f18add07ee2d1a629c9e115962aa69378808842b122c23484b2812b00a45d88d7880df005c1b982c905aa488c6299049007205b40378023050209cc13f81c5042a10d49f9814b109a173c2e280d100ee463404a86e10946360a04ac4b30f8e02547328ea8812b1fb43938ea880df005c16a8373244641240f68aa902da00a40e4806f27f6122c23484b3012a454c21a814b0242034204ac7cb1c4101be1b9806f0129) (ReplayFast.packedGroup 6 0x2ed267acabb156219f43978435067635341d182010fde205c8b88acb04523bdc51e44ab8456129c25592a099cb0b9c4088e1a97bf339455d8bdf156133961fd8a6697bf1cbc3e083f7159a29cc7a48a3d215e2b2c88286f12376346a5c5c9ff121e14ba5b0c9ff17922ac45658abb0de249f25a7c7270a4e1caa59bc79d16c113d6393872d09ea136a4d8c3b721ad20361b38bba8e230fe4807449b857a1bf41054181950a0ddc8ba411d86ee2e2a033cb6f023a2a1405191cb0b9a2ed4422884909363d740338017166e00d42854067823a2a142e6849b1eba2ed44248a73108a472c52980a3152e2dbc5528a230b52019c0c0449b823a2a148e58a530b9a2ed44248a7301462dbc1bc8a230bfa06065528a970b522a6c70e855719e904765b78aa50ac204741b7837906ea23b45298a2314e6170c0348a970e22021496e89b1015e387208ec56116de2a9408e804b015e44845ef411d8ac2363477a8b6f101a387408e8a73206e21243fc8df512dd04762b08405169e012c54d8d8d15762a5c5b78aa51ca620348688df50ff2211452982df0682047403d858712e225e44b989d3122a263c56083210caa1024672411d8bb2005c08e8d9b0016060401a849b09ed394e2b08e7a96df211c71f4b4f8ac24a9489088471bfd2be657c91d2948b204c476480d8b3e492c4768d8c8c271bbc9b74115954a2a1408a80af148a2dbc3098a731536288c2a88357101a2d3c5294613994e04560578b6f1c3a29dc6ff83792242394c0578613148a20fc4228b6f21a21fbc08a4ecb87460e740a38400822b0de400b85d90a1600d401b8401216e04541cf450b8a160572729c7f921a133961a08b810ada2f5c16f910f1d963392522cd4f1da629148578a46948b3b4c5428e5316de37d48578a0b1482391c5224ed39bea353c18c8e53137d39f64cc8b81283139ee54d85511bfd394e0578d4f1c392dbe55280af06ea2dbc6c68e1c96df2a1472985af016602bc309884916de14041e291d707de0dd46c6896e9ca7288c0578613109237d270ac5ff009537ce1cf9355023600a23b2c3c516de212409e876523ad368e8dc839e9afb0f141ce4c3985be30e2474c8e915d5356655d8a7314a628f46ac8a669aab28ac53d8a7d0cfa1bcc35a4d4d84aa4ea2661ced31b3130ae3438e7c897f478c01984be983711cc8e04c0f837e4ac49684bdd8916119c2574bcd943a16ac5484b758d32125c574d2b90c762aa691e8f4f257129fe50e85b114fd284650892c292671a3c18ec41b06391f46a0e8a968f9b0fcc1ce4671a40641b43388bdc8eb71b941d587a48e3b12442ce4671829e35321a9ca2314a62a5c5428353010a3ba2278c67f15610c968c489e1174e086e4198acc82d71a5c5658793265e05ac10d872f0eb22b341928dfb24de2ba4278432584360c940b5932f0f261a5c56586710e3a49bc278471d8f260b543ed85310eb646e43ac8acd0eba37243978aa5265e1a5c4f089df13d22e9c57f89911b322a6c07b87cd18561c7403783a117c20f5c29747cd959a366454d85f1234e187c08b86528ce3086c3ac8acd0e5e05ac9978a530f261a5c5658a73069a1ab4278cacb10122f844a9421b864a4cbc52987930d2e2b2c85887d30faa29cc158834d09e22b343e6821b0ce11f365398a5314ce4b741738e151cf624ca338c793064a1f54168802909e22b349978a53159642c4539834d05960ac43e9816b0d2e1c9428d803917c203c44a98ad913d621ec33887cd024a0e7a3e6c6970f261c9439387ef05f248243e6467187ae0edc20744f18f260c943ea82d10fa642c40b5932f0d2e2b2c39284ef00522f8433843258f261a5c19287590e4e1c942788f770dc607b4228800f0fa2009c9808f028fa30c943ac86970f261c942788f770dc61f440e6932f14a62b2c4268a73069a05ac014913714ce0b9c6aa8be1122a254c7f647d1804a180c8bc44f182d61fec4a98a97265e294c5658325109a29cc1a687590d2e1e4c3938aa50ce21f44511801709e20b4489b827314ce4b747b682e7039a2dd2278c953152e1d643928acb005248dc27884ef15363874259855719851f460b187590e4a13cc01482d1226e1f5c5338531193a400432d4671952e294c539834d004619c451180851ace2c745428e1d1dd119c60118a9714e62a9400b8df3152e2a946b38b1d150a2a6c70e8c1a864b05ac9978acb10b60c9439787571b921d7433887ef0ff6254c3e889e115511f4616a8acd17022e9c6cc8a9b234e20cc41d8dfb074e03dc1d18da320920e5a338c16b10b61e4c34b86e308f23ddc0e6816b265e294c5658c0f0ce10c9616a816b265e294c3c9869715961f5c3e881cd064a1b8c23c851d0ce301bc5f08a2313ee2a5c1a98085260e3fcc4ef87e91fc90c960b587d1039a0b543c987d70ce24cbc529869715961fbc3fd8725152e146c0378a2306a6021498389df15fe3024192832326460f5c1738a9b271e299a3e8c2d50f261f5c34b906b0e4e129424e822b13fa368a338c7930d2e1d6c3eb821b89de1c920b5cacb02d6212c10d932f14a6215c539834d159a1e4c34b86710e5e1d748c59357150a27fc5e48fef17c22a5a338c7930ce21f5a3e6c6971ca5086e42b884b0fa21f3416887930d2e086c01484f30e49086e16887930d2e00945e680350e4a35f410d933f22ee))) (q (ReplayFast.packedGroup 6 0x29d45448a131516111208ac1fb0ee2359c58e84a90eb2311442284a7102e20540d2924f022a0dbc5b385c314ee38742d241a3823642041cf81a304b106960fd81a5094e12a442288150ee2359c39785c3039717640e5425b83f612a442288150ee2359c3978e370b86072e51e8ab1157626741cb41a5839607ec3ac877121422f4c08d84a7108a205c30581a527c9072e0fd87590ee242845e9811b094e211440b860b034a2054091811f1ace2c742548c450ede170c53b81cb1c3a190c52f832d0662122c251849f0fb630f45a086db0dc2096c0a89147034e0286050800e8663351c33586e30dce37c47c9833100b119ae3e18b412326054485f83310dd10cb62cf832d0cd61f0c48a8479232642fc374491594ce351454b466ba2961f6a0d2c2f1073e0fec1d19007065a2d040d286e48c17129c422881503f61dc46b38b1d09521d646228ec90b86167c70e896e8aff4714530882b153112ae6848a84894f07ec3b88d67163a12a43ac8c4517a6046c850872f00ce1fdc53b8e1d0ff21fd43f782fb073e0f3e1eb84aa85f72a9c9318a3f0fd624544df94211ab107ee0fd884510860bec013860b0c02183c27c88450fee38743fc83a713c604941e742fb83f62114421812500522e4413d87dd22ba211417d86150b9a377a17dc7f50bfa15fa0fdcc4f108a210c0928817102a27340148b91163609ec3ee87d50cd6173425184a70afe1e6c37481fb0fe60ca40cf82fa83f7002474c806703f5313e4228843024a1fb440a89cd00522e4413d87dd0faa377433585cd2186128c253857f1cca2d043cd8f951e8e3fa24e6c845102e04940138a790c16183c27c8423079f3c2408a83ce895321143b484a9139a1fb440b8843024a09ec211802909fa13e4363821f1e1127363b4884522fd12a63b488450fba27343b488450fba1fb440a884314f2049401484a904fe1b1a4e6cc4f139907d62e1849103ea14b4554443582f2215c21a44298fae10a43e94cff8a0242846f942d985e210ac16c827107390b6617882d905360e721e5cd650796459266bc2cd244932361508038981f417c82692ab062d2c5e34b90b4944f33fc371491b8032177248bd2951085177e3fb8d8b102e16fc42e45dda1ea165228cc5c319ae12444ee852109ed131e2358028812f025c98744a7991a210a197c695038d0c9e2968648839f073c34880af09b6149c08a934e839f1a443959073022a27420a3c4f309fa3d4a052c4c71d02068c58b404d8afa3bd45b38a731de6386c1d4804d00a70de4878404d954a29cc2be8dea808b2ac43fe932f03e62b0433f8e7b1dce2d5419f836f06da0d9c5658a2314e6011419e807b064e3e5405280a1152e2d042d586e708f20134533926305c20ea40a3823d039e3bd2026c1f31cf63b9c3fe8045067a4cbc5aa833f06de0db451183271f2a02845a086e708f22b2c0528a970b56014c026869b00f61c0c7dc82cb039208ac25384a10af63bd47f943279dce1ff419e807b15961ba437284791682029c0a2814d152e16ac7f985570a3108f689788ce828f2b2c7698acc808b39ec7738b5506ce29cc1b78acb06da0cfc558932f158219fc0f987fd07ae0cbc51386e90dca0eac89186750efa35ac8b7814714ce498c17083a9064e246c0228c7d062230840d4805b150a4a3c02c81a704b6303c25384a100e9011623c8ac10cfe241447f89b3122e0e3c1c6823d046a08ec02285199dbe2a6a022c0450aba17742ef851901c213a4385491b87520b841eb88cd1196246c47f838d18fa0c4411981a900b6069c9474327867e0c9a513c3d71cf63b9c5aa836f15960d9c539836d14460cfc558932f158219fc0f9869b235a289c5a0803924320b2c1fc8a9714ce16ac1d48bc7154a152c61e87d710961cbc7e78acc944f2b0494783fb028e053c02d8a67144e0b841d48a9b062223fc54a85570aa22a5c6918a8496ab07cc6b791d3029642cc5a0869b03e61b9c8d6803905962d5411484a522e21f5a769c9a313f539ee3fe81f30d32425a729c36d2409386e2e58da790a22ed26cdc35f068a0d5c5658a5314e6214c8574d258b9a163a68dc6910d7e1b0483989d120f2149c39342f981722ac468d80b915621a442b0866306de0dd45118a5314e63b1460282f9001e11b498586bf0b9630c44078aa50bfe33d268dc6911d8a301473882f908da003a67aca9b0b52349261dd04d0626417c18b82e5076a342a5efc6f311163bfc6854b6186aa06e4379867d13322f5c60686b7209a0c4c275845f0fc61fa495649ab8fee07340ec8a5306e2027c19c8ee709122b82485c90b13022a92485c57d0ac230ec54d88490b4218844d583cd0796242c3f68094935721245b68ac118762a6c31085a10afa15442b0884900ce242c5b88a3d0fda1fd4529918115762b1c93289ab127650741bb8da69217302c5b8896e8f2f1fd41b788171036174c42e47958dde1e149bc87b68e3319f434181e489572ac455d8a53147a0d0c25541418eb2050456644ab85be30344858b2282831e4c3ac87570f2e1e5401c90a117be05040a387c50f821c643978cf50956299c19d8a5315762ac485e8a3d06ea2d8488244ab8eb21d5c3cb87190f261f043e287950072051c0a0871721422f7c67a833f15762ac439783f31a9a0e8c539820105ba0be48b8800f076e264c51e837d0956) (q (ReplayFast.packedGroup 6 0x86468e482594ce2a145119413152d1f2656586a19d9238ac42e44f789ee4bbc07f925489ef12b42278acb0fea434225fc4170f8512b63af8acd01fe299c39792ef1006113c348803b097e28447e792d306b21ff40f98a0f082e1f0c2569362897f113c40192ef00761d5c25f859f159e005c4ee84910f3a13da25fc44f10061d7c977803b0e5e1d5c42c880f0d223f3c19f834706b212fc0b986a114a512fe52087fd17c607cc00b83ab097d1a8634887fd1af207cc9138e530f85113e3af875725de03fc3b1844f234e2b1c55d872f0dea2b345338aa5150a0ec45d5444f904a012c56543958c6a24c20d8c54f0b4630447f740ff8ec603fc8d380ae81ff1d8c06f8acb104a1f243ab80ff101e1d843978691150a06c441d8ac7022e2a944ff8bab17921bd43808809157628f49379061237506c60d8926f01ee4d648dd41b181ee041c0d89359089d06c6350814f074e187c1ca8e8100722ecc0d843958bd6187c1ca81b10e5a0ab491d46a1874e187c1d08253247606c6567880913c2277c4f48b81181226445638aa514a62a5c7a283b703622c7c35048258ec6469a3e4c75f159903fe40780f701fe04946a6442590122b2a07fc80f01ee2e6458c87630ebe03fc00790a10246109207fc4d70be2046c07f8029099a003a3e3c5a30a9e2e0c7f747c588d22fda3e1c0390f3a44723d2c5bd23bd1dbe3f485ad0ad91bae1f783c510861404217842d023e09f401446e18dfe2b92350c5a71ece357498486531ed6059428388bf128a121233ac7ed0fe20ce40d090a88ce3043c984466b85be19f41a186f31d090d260ec83430de6393219dc3490675191668683168c5f0d5471a8901208d171e003936a8b272614253c6111d45128641e8f3c86df0b7c0dc8eea86770edc16f8cf085eb3b84321809981323e52157cbef061d09866778c66847b1fd41b885c71daa2b8424c823d029e09843f88aa2847b1bac11e42618b8e2b8424c8ed5029e2a8c5a382f305ea19c211ed2030b260ffa10ec14f0ce9028e051821c83db24fc4a188e71126218c01082610c4a157c71440ab815601342bf8057157a2a9c2b085db093e20cc4ff8a011336269c4e589b3158e2aec55881ed1c0508762dc87f71c82206c10cc37510b907b689a87951695015e2bf8acc809b02ac2e6804c80a32d04373404d81561fd42bf8909102a0dd40288057009a17cc42e404d8f361e64026407594e6268c57a4061847a17c4938807480af01443fa88150afe24241ba805710ba1f1c030821d0dc212da030c0ab00a21fd440a857f12120dd402b885d0f8e2f740fa87c91682014c37480610fe608f400780750942476a030c0ab00a21fd440a857f12120dd442e87c717ba2d041b78053159a053c0a4806115e229b2030d2dd17164b9a02bc5f301550146055890906de0dd42bf87f5102a014c02b8061009a190c37286e303da086424585f3001e20542bf8acd10ba014424e87d70e5e18bc5988dc5218a321496e8b8a80a3003c2bd80510fe503ee19d815080c3123c373821d096e14fc2a0885c809b3e5401c85f3094e013202bc0ab0fea2054484836f06ea0cfc029857f006e07c45f9921900c21fc47ca85f3159a217432282cb104a0cec02b82af09424d2a02bc57b00b63d043b392e70d4227fa026cf950d361fc433d857f0fea2054484837510ba0dbc566849f01f608f40a78703147e015c533804d152d02ae05586658bb2324a321c1f517c10ee63fa8b668157012c3fa80ab16ce05ee2bf80af1926174c89e40ab809615fc055817b0f2e3aa20bdc0ab02f607262df8c9282f715fc057913c8157012c0bd8e9f015505ee42a8bae815705ec1ba80ab0012012c2bf8ea903e608a489d81c882f70dd4025857f0772107c0bd87f11ade190a0bdc0ab009615fc0bd86439b1a3aa2253c641047905ee17a817a87732ebc025423d801600d469740ab809602ac1dc800d1f2a1fd490184a716161ba40f9823c877315fc055804b1f2a1fd424586e903e63aa2055c04b1f2a15fc3fa80af093e003c55581ed12f61b943d283b90066124405583ff157a2b045338ab11dea294c8988acc8aff019c2fb857e8c17166464c80d28b4b211c60b457f8bfa12a60579254894f125c6f8449f88324964919926288f70e8c7408258888b359c3ba909c88332b044138a9a83ff0aa40ff433186aa2bdc1db8fab13fd0cb65118a7308f60bee5f38c76853f2a945428a9b1446294c16f9220853b353c5228d8c84b707b45b1423da6361e9401a8d2883f7296c52b81191419072e26191b6817f22bc05f41a5952e155c54d413d9d1e222a08ac03500661ea202cc067095207ec3ac8771188a2c747728d67022a2f4c08d90a10ede1cbc4228059027a387453b81cb047a20540d282fa847b2a5c5538a7715362b04413823d153a29ec2228a16847b22f4593823d2622355211ec8cf171a22f45938fd3047a3034696423d8bb228220d2c7ef214a069476041cb85ba28fc760839f034b10640e5881e827b01643fc825a80b312a40fd87590ee2311458e8ee51c3a359c53b81150f8a2f4c091811b108a1fd49529015229204f416b829f053a0a6c33286e7210219ec3f886991f2611e42bf8059197e01ec0d293950b0625e445a803b14a9069611e81a4827b0cfc53b836b08320ddc09e8a3f15622a944d68a84834b) (ReplayFast.packedGroup 6 0x217476642a399e231343be87f525d6019c5f08c53054533c617a8c4c99df0a8c5f04c5380324b020bfc5d102fe01c40694c4d958e2afe9fe8aba8baf2ae4562877f157d1496178809f1e6e42a433a825523fe175c8b785250e592b663c9872694bb1a8c4018e110de205ac55d4933880a1a8c4028ca315b2439437d8abb14a6011456347738e6219fc1da835919562c0c2fb8aa50b5a3b5a1f5c3bb07d63ea2113c0b700724fbc0f7822688371be44e98d1084c71edc3df8263051a2222197c4730b9a12e425a851d065d08764e2915b0fad07ee23686c483eb1d1c57e419f8c4614cc32940a9892202a20a4c0270ee64462054c68f0ff61ba4513819d033e33a40a489310b3a3e5c054814b00760e94533414999d21a3c3fd86e9144e067c0ce8c4d13ba07d420d893324760874554863d0292167c2db803b18a62e041d281fb14b933a63fd8ee10b8a027449992b8999302bc533447b8d861b1c34a869317e21db41e1800f08f50cc65668a7315622b1c1988a3c997f43cc88592c499331a5c95946178e66185a592c7871649323e15692a68e131a6493545878aae330c384913e8107155c31680830b0d1b5636a82950da13216860883698f301c406b46718912119c7d843898b8a005c7b18cc902da3b5470b8038808f18844f089df13d22e9c6048991106e09b44ab85a70aae161c338930912b217940958047110e0e249064c7390ae0b54627c54b0fb9311e78c918a89331fec24c4c458a8200e261ec7d51bba1ea260bc8bb0269304e1748c8e98230db460840998ff648f42ca809d01320c72608c09f15f24c748e94bf785aa1f5a5f7c4591c11051616980288207040c0a2800882074b7c0a2810297cf168c56c44998b6a12642ca4bbf8eda2fb25d7c6530caa13a464449838f0a1eb469b8982974720144ef90c7119606cc7474b83a1660cd25bec8051752370a5aec06b068e304c4054b4b8b822b825a3c347077a26ea598c17910ae2efa585c3b7202d2bde7ee856b1e1e3432578c37122412b963fa8ce91a392b8e0d482ae955b0a5c3c845dd8fea170c766849110aa177400c837512112aae6c6851906ea0062551cd1d08e63cf43e584b8889f1a5c2274aa18b962e8a250c4a11cad06560ca81c6953b03bc911454d892218d495c432f88e613ec2a68bed0d8e009c1974a99a3622daa2dcc5b91b15102e310840b23f104762ec811c9527174440d4a8b9f662bd2544c1b3142e3e72540c7e121dd29de3f1806b240129d60f987fd01de0cf2537c517051a224a287c551104617942f0850f01d200b42644a6d86ce10b2530c2d50a961f743ac87690ee2311252fc1c51ac9296e31e809d20b1295e0fb80a094ab1d1c1d981bb1f522bf2526c35915b62ea457b4a49828600e2522cd7921a9000e5c080031fbd290603d903894730db42e2931e943f0b940318312942f1f843f287e90acd284e52486fb1499283e2db8c56941b1c3c38987830f02396a1f1c2e710d2219444b83e31d7d28262e08ed4912b168c44a494f8dde253a4f1d421224d112616f84488ef31f9c3bc47958cfa1e524e6c6fb277926fe7738c4693670d548064875863221d230bc6f70c2d26c637d8cfc92d70d5c4d84901a1ba1f62464c5a115590a8615090768ec703e453647118f26382a2efc6ef1fcd0e6e1cd8b1881e70bc438840efa40e3b9a007c0f3001d01de077800e80ab0154007404f809e003a005c00b00ed040e0058102815b002c05640098012040a054c0090151175e24685c50b2d12b600b8ae285b718b40468f1282eb086440781070ec61d7c3ab872f115e34942ef84ad159a23242eb83791c9e3b440ba801705b509865298a7305be0d0413042dba16e00cc16d90e723c523262e98b3504a22a145298a97144629cc16f896a895b23248c4885d215e2b3441989ff12e637d425648c98d4610148c48acd10662a5c5428e1d154a280c4c889ff12e6259c53b85a11966161c4d989011ed639bc095846502ca23244a149b3a31229dc5668833154a0bec54245df8ebe2b343af82191a4a177c457872f194e462441989ff12ce2a1454d8a2302322a922efc8af1a4a1d7c3ab8ba50b7e23b42ef499d96323012457c8af130b08643af91890e5e34944bdd11514462b3448a8a7310660edc4bcc66113fd245688a836b1b1a31cc1cb48af8ebe08648c4872f115e2b3455d8a3d14a60b7c1a188331ee22c8a480ca0313222d72457c3d7120224544578e4f24a922be48083d7122a22bc2e99254922b1d8434891b91b2225e448a87f2915f34941eb8901115e25e492a88551bbd25e63f7880f0ec21a448dc8d91073e39c40798b7c915f1d7c39786911036205421388af1b22301448ad00b163124063ab875f0432203c3978901158e24545669189157628f45298a7309562a1437b82df11620f846bd83df227e018c3c28ea0922b1d5c3af8ac7043246245668a3d14a629cc1a0900c920346c45b5860910b91f4685c80ac895b29dc70e92410fa108663b191a70431113e3fe8e991e9a003a10cc44f0ebe4bbc07f87d90e5e12b427b8219159229945508a81143e0ec41708c7900d2504c7fe8a6f15260d6c1a28a39149e22fe6bc8cc084331cbc3af80ff09ee0864457cacd108b299c5428a23147a0d6c034910884331d5c3af92ef089e086407f84f70b86209456642199212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fc487890315822b1c24f8a73076e1984511829d147a0af41aa9365222a105416282df200a04342548166853b09bc02b89ff14e62b341db8661144605942e981ed04de3bd4560805713fe127c12890d11dfa0a8a137c1ed152e05945668ac1158e1ccc02b89ff093e172c1378a73076e0a741288a5305be0d047fe805b0be63cd4278858a853b2b3456385cb04de0a74539426f90aa2ed20f6c1651582015c4ff89031336127c0f68ba5158e2b341378a230b7e1fdc3998a7306ae0bcc1288b6b058a016c2bd8f350cbe11645588d23226a2aea179ca73159a2b1c14eca3d0662185c90e8aba84df1fdc13790d105ea29cc51e8617157507b60b285bf0fee2b045638acd0e66015c4ff899b093e07b414e8ab1145e25ec60580a90d990a762df87f7158e343c5178a3c83db2b1c566873312ce38fc856897b053a21541bd416580ae27e4560849f02ca28f40f680a3239604a45298ab101560b7c33f81a5119507b60b28a3d00ae27fc4b381ed05390a8e3da8a52853b434414e839683db2a145608ac7159a1ccc24f87f90fee3bec5298a970d0a0b7c8a0416595822b1c02b89ff134e259c4cd849f0406343c558812902ca1fe43fb93331df505960948a85154a2b340b28a7310ba40ec77c8a2282cb2b1c39989151816294c1cb926515562aea094d1b115320bac605885c819707b47d340c7818e032a02bc05702ca2b3202bc12900ae181c542412980ae2a1406582a302520bae54c917510ba0dd400c832e8547015c0658a8502522a648d88c5310b904a602b8ac101961e5c56640cb950a0a8c17580cb00ce28f2065cac1157615fc09484a1034a080c2e88ac102520bcc5638a7306c2146455891b113b2032c79a44a195762b1c9438a7306c2128455885198e62301a250c4730b72032c8d2436194e6080c563832f17110bae54282a31576019c51e82eb00ce00645638a3d0dee2b04094832f15621cc44e38c0c85d70a8c55d857f15362a145608ac704060af453982eb0aae1734179ca2d0a310bae4248abb150a30c45168a5324ca26943358a9915610a8e5428ac102520a8c0338ac7147a29cc90a84a115610a8e4248e5680af2b04151805705d6031e2b084ab093e031c55d806705e62ac41b0884916e22bb21b0cac1158e1cc455d8a3d0252301c53942f380ce031c2b084ab05e62a5c70e890b0b0644546ff42f380ce28f455d8aa50ac22b1c3fb836114e60af42c19115144637fc63b861f12da29ac45a887b05e640fc4ea820500f60e9c1d483d714ce367419e45839576146624f8aec86c3127c5b98aec818f04a45638ac10ac212ac1b08ab10d1e1fd403385830f62176488a91210b0e277428c8491018e2cb429685968b0f1a3c3fa8561152e492c70e92551f0e39c4513845908f2161a3d8c4ab003237fc28c8e1c8b071fd4485811d0bba2a5a1b0c7f5154a019c51e8d0f242a267c5398b8d023a31dc51142eb958e340c566405795822b1c6818056854705945b78acc82cb2b045638733093e20ca094c129093e1df45638c4d05462b043c1878102ca0bac1b0858314e51e5e69e8ab08b4b17cc54d45858be6162a2c1ca970e6620bc3fa8db9076e0b7c1a089ff1ffa243c8028aeb095217cc2c5867b0d161a343728865039a3eba254cef5150a219c46643619ede04a2175c129189a1fd452982eb06d6215440b42eb82ca2b046268ac7093e29cc529882f1b720edc4ff879706624d942c18661144505960948c4d0b4a2b32094c2a3152e31343be8361105e04a4552816514a60bac1bfc85d1cae37d43a98a8485d71df46268361105e04a40b28a5324ee2b0455282a30fea1b2424f83751eba3bd492582eb153602bc605882482cb1e5c0f980ef21aa1b9c24780b682530d8493b8aa5158e3134151836116fe28f424f837f158220bc3c1878109523bd4539821b150a492c4ff89f9140634d44cd896712e624e44c88459195a04a405785850c52223446287b10a62196c0868165016621123d8c36b0fea464c69c848b016e3b9c0fc8335066e295c01c458586d61fd43298531232634e423c848b016e16147738e3a825334d43c087831536387466191431cde179432a84c50f6200fc085812919a912a641785cd15c90dfe563836116fe31343fa8a691582294c53984a91eba17342c18c5315620dfc4ff8d0294d30d845bf82a3189a127c54d8a53158229a472b8557105e1b2442e82eb1c5616a45114a698c42155c364883313fe25cc5348e2b24965072534c55714d216841754b7f880a0d844178c4d16fe217472b8d1d015e176489e4b7f86c2101441782a3189a069470e885d1cae34742ec8dfe86c3015c67882a3189a1fd45528acd1c3a2dcc5788a7314460d847238a8486c331343fa8b7314e6019c51e8af114460d8456382bd00322a9456082a3065e2ac468781b916fe268453388e510f60bc424d89d5040a07341d383d7223533c615181a5159a33c4563849f1582294c0338ab1147a19fc39886fd06dd33c662687f50efa1a3c713848b00ce33be54792548b0f3d9c97489708b07173490b42eb8c4236642c38cc313fe0bac17489730882160a66ac8931aa6420a549c3711525314e1bb8a92854731341518c5306ee1772151c2a318a731343fa8cd485470a8c6268c5319de390432f8d2299df31341518c530b7e1df44768cee98a7) (q (ReplayFast.packedGroup 6 0xd22084c20b14e605942e68ab100ea2aec51e86f303722b1c02b8331057a05fc4d08f2d08b208f453382050212294a102c7f91ace0f1c102423d819a00ea102c2f1049e37e469883a30d3e013c2bd417f947a2ac403a8abb02ca082c539805706622b1c15e83550de606e40668aa511ca2e5c43d849b042227940ec801114ce294c2c982f10ff237e46b3883f049e371c69883a307ae0fec34f92df040a05fc511420b82ca17340e88057041641ec566420b82ca17340e88057158e01d455d8a3d156206e43a18bc103aa2c9c54d8a01220a299c5cf85fb272107464298bb482cb01d402584ab019a2a9454d8a8515622aec33e8a3d0de606e40b28acd00b22b1c02b811d03a21f8c7199255135a48842ec823d14e6082c18c87f906e2149454b924b1c3a4bb44b28461053e30344c98e7d133e0ecc46e8b8d1e1e2f7a14fc2bd03721d1c8718b0f114a2204009821111ba236c4718b8118122644787903921be023a105ca3d057a1f8c55886f30372294c97d81d916761184105862f11ba238c4cc8b61132230342b48982847b016402b8ac700ea2ac4516876526520f3a08ec34306aa0d6c5298a7314461fe408e41d1947a0334558807502ca2b3402c8057158e012c2558a851576074411e93e505ca0b8c14f88dd065229cc1f7876486532a1433e86f303720af424d8211067634fc230845f0652218c4838ff918dd0cee5428aa50b3e492c2d789ab14450ca622f8c3b10c63fe214fc1b913322f5c6068f2d13de184c994845f1a1629cc0358c0e847b28f45588075150a012c25580cd02ca2b3402c8ac703a21fe402b8aa5135a0dc408e8a7309562a9454289ad147a074455d867d0de606e492a88cb0ace14944cb898b11b625c44d28a9724963874606861320d22da45d741d1957619f437981b914a609bc16f81d90ace0dbc46d820b134a1ebc667416580962a6c5428abb0de606e441782f302ca29cc0ea8ac703a2508419f836b053d075627891f883a32aec3798a85154a012c41782f302ca29cc2558a9b0cfa06e4a108fff1446167c2e1835b170e01a408c8d3f152e387417288ad12c625a44b6896708c2117c6b6848116a630245938877116a419c0d6416583720d541db8c6715160abc4ff874f05ca0b8c4818645213501d651e8ab10372033455286c9081629cc1aa81d100b22b341db8075150a0bcc19d82af18ce495452987e905ca0b8c4ff89f9015e0cb44b98939153608f454b924b1c3a059203ac40b14e6074402c8acd076e28f41aa8ab1037217340ea849f1582268c03a867f13fe266c48186b919be0c5a0eac7f503a239942458697019a33ba0e8c7f5019a015c34b81d11eba1fcc0ea803b14ce3b1458c848b144d07561c58329212d074602b86970c862a1420580cd158e28f45398355156206e45528a9724963bd421380b315e2294c16f9255015e2a6c70e896503aa259c46f89031e1e357424d8e3503a2342a0eaca7312ca0b7c51e82bd06aa06e449a898f190619548a185370a6a14641d98409212607545e8849a8a330b7c51e86fd14e60af41aa8eed1976443c1ef88dd112606d2213cac714e62a945118427015e299c1d48661126a398a213cef51c3a37fa205c7f5019a102c76684910b86214c42486a11235102e3fa8a3d156206e40668a970816508408e8c53158e015c5668a8524963bd417986fd0e0a1d0c41989ff13f2266c4b3893913de1ad49ce8f0f195a00ec92a8fa10d0202bc4348a9b1c3a22e44a8850e88172a5c3fa8a3d156206e40668aa514460d6c2d4840b231e2a1477a8b8718ee4f9416f8963015e294c6048a9b06d629045dd440b947a288c1ad87f5156206e40668057081641ec2bf8b73053d102e02b8ac7147a0d6c55880cd154a2b344fa8a67081617347ae8e57083a109c6c880570d2e1fd40668ae51672289a205c5a9150a02bc2058a9a89e316444ff44a9a56a469a179c2f31bf504260ec8343037219ac08444a194ce1f641d884bc84df09bc52940cd819a2aec2508e3f10a2211c42a8331947a29cc1aa8ac715622b341988743076e1f8c4c944a19c7e0334423885510a22b3453980570d2222bc5f686c1009606a48c48261222a288c1db897918cd03362e980cd09e23472066ccdb00ae1a5c2e987f5019a2b342508ec3066237ec1788b3e894328f466d85d30fea03345668a5309520b7c1a184a114ce2a8472785dd07624ffa278c85514e6336c02b86970ba61fd40668acd09e244544c28a231c422fb43608459150a06a44b58907171a190c44f8a9689e3174c3fa80cd159a215453983b712120cfc51e8cdb158e0af402b869714a612a416f8a6725ba375c67c8bd88953336c02b86970ba61fd40668acd14a638fc42a84a10d46242417c80af231209840d48e750d8512865398ac7159a28f4558833103721d0c37e87df18ba44421bdc7270e56149c26d43619c1e1e9a197c6e9033a289a154c39d150e3b2c15486e485eb47fc1ce42a38bb2369ca1085d914e601645da8341076e0a8c4fe8c0308e606a457382af14ce0bce057918885470edc1a0849f15820a7481282af13fe06a44b388cd0cf61a1436086c315761f0422c89dd248d0a7672e88b084df0b7c46541ed90061f2402541659ece031e22085e080af015c2bf8b6f018d015e0b28f6f04de07b454b81650c9a2b3402b8a0510f6) (ReplayFast.packedGroup 6 0xa8c2d68bed15090bee1db89ba85472b343a18ab10d221cbc5658aa505462a1415dca7323760edc6368ecf0fc22e6c4f081a91702344c36342a3959a1d0c558829f8e5e2fb214ec4851cce118a124c6251d8d08a629a87811361001e0038a6714e6217c5658ac7154a49548dd93e504522a1414e89e117ae31f40d48249094e39646af8ab10bfa2b2c5398aa5053a277c4f0895713d226445eb8c7d07520c440d981bb0df61c1402d89eb10f63ae44f389a912322a6c71982a3053e187c70e86231a462aec33e8c2b18b623a2151cacb154a167c2d989530af6288c39c8d670c22428400b827502520dec9f387ed0c150a7e54d86fb00b60a7c54b85b70af61ce46b390a10caa1e8c13a8153144604a49f38ffa853f30242ab921f1e3e232c22385e0853b2b7c4048adb1576167c90b8ab084932b040039263154a217c92a8acb23764f941148a8514ce29cc1d48ac704922ac437d8adb211619fc78a89e108b2256402d85fd0af616dc0d2424984061a8c2fe8a9b1e762b041d48abb157e1bd48d1839113c2279c2af855d17ae272c4d4909124a24084430423f91ae06f2114c20314ce29cc1d48acb158e3b3c7f089e113ce288c5eb89cb135231f41888063047e2ac41148abb0dea09249818ac1157e0e448488e931bed09265588187161a4c0c560422994ce29cc1d489e117ae0c4403181a913d621ec75c89df15fe279c4e585610d1e4c0c360926315821cbc14e82290d1a061c54a88751dea3044529422995fe0924114429d93d621ec5e482b7203e0f6c3c1823b113509264328f071ea108a6364820311b22bac0f285350f0221d43dd8a5305620db40f98228847f29cc5338acb1d9e27845eb8eb718fa26642d68ac70df629540d98b03012b2e049ed8dba800f2b2c563809515621bec0038ac1154a217c5828593150a16b42558d1519b227845c091bb0ada08fc3f1910f1f9a0e9c6709186847f217c0038ac1160a164c2558a85154a2b2c2d68095158e2ac437d8cd913c22e042b68249237629cc031823e8493164c0358a84847f2c142c984ab15621bec5428aa50b5a345454d8383100e27844cc8b8117ae255c7118ccb14aa2a240fa41138fd20b8c685856a812b001c560885f2605001e552885f070629cc5658ac70e0a001c55892a3088a2a6c20c8a85095646ec2d68ecf1dae332c4f089df00d62e044ab856b012a0c141d98e7f11961a340fa886b09c6305a04ac445150a2a942d692a3095629cc8dd8ecf13c22e042b5845913d621ec4d78bd7199601ac76b870508322a6c11f86f515761a3c61b8ee31c4202540d4872f2142046c18782dd022508fe2228a85154a16b495184ab14e646ec76789e1170215ac22c89eb10f6279c4e58957199601ac76b870508322a6c1c1823f1636428426f824903ea1a34171907e84931c148488e21157d08fe4d78bd7254611143828419153629cc5528843122e1cbc3ba811b02261fc416e8ea5061d044e382839f1d020e8c1eb82590466103c2088185056e0aec0ad81cb1419001e5398ac70cfe1cc437d870506b2201c8458cab13c2279c4f489eb17ae26bc4e5887b0226001c20c823f062217f47e68a84847f1dcc75340078df60d6440389df0cfe0e0c46580070abe1554099cea71535001e1ac908b0cfe1bec40389df119610f44f389cb13c226bc5eb8731195606cc0dd886d000e23bc4a1813304923ad423141339f0a138c11f4113836606ec33f873107061f8c16e82df05ca0c1c181811304923e1422e84e30f0621b48328712822719fc398838302c2104420a811307ae0adc06e8133074a0fb4119892d141a1c342888030849319fc447888b11de21a421d9045047f1c4c3c1823e83eb21bc44588bb10d210ec09a41b583721c041ae824903ea099472f81b48493223c4458925110632dc1df423da3124a6a105c7fd03f24b8419b410f821e044406041ed947a01d45338acb06ba2b9a0e8c0710af5073e67b8a668253003434f837a823b09fc7d14109a31202bc3ec40cd8a8a11c425c4075947a0424563807500ae07b4981884914e60af434881d10d8206a435f846908e2033409481cf023a299c9f28d1b07522f6402592dd15e2190c21341ed80ea042402b869103a21b040d486bf08d211c40668129147a2b344e881ed14460d6c5738a67015e0dea0f6c05702521a4435f846908e207b41bd41d1819a01d4084805702522a14552872f115e1d7c10c86a1159a12ac8c48a2305f620ca094c691025205963af8bec8213016456680cd154a28f40848a7303a23e2ca1091cf0b3e1734529940114462a5c54282df00d22c7c7768e1d07623322084c059159a01d40668a3d06aa0edc08482f318ce27fc3308a23222a4d9416f82a31dea12ac054804a821301645668aa508e627f424f8109053a294a084d17508e62a642e68059159a0edc88a91cd14462a8c25a857b0972016c29885410f962fb43638695219206a453583170c3e241c4c8865680eb033451e8ab100ea2aec37981650b9a082c539810900b22b340bf87f915260064124823d24a909265668ab1093e268c545423d8ff22a4c5398059159a0edc2e683550de606e411e84591e5a426c4d089ff172e0924187423d85e215ec25c8f410a821d9c102c0f323f905fe1db8ab1157619f451e86f30372294c88893a7120a116443b89a91f82))) (q (ReplayFast.packedGroup 6 0x2e044cc8a9b0956046481c8f0f0ad64e745118a9702261ac404f895924de38cc7ba403190e22624319401b95962b1c37d880513c226641038007154a2bf435980bd003614c429a8030825f1fec38e403188b206a456586fb100a27a445989e117022a940dc81b3147a00c422f91131f9a3c3c4328a97110200540978a23002e0562097c15f053d00c651e810708b21bec40289e9132222cc4f38aa5150a3df401885b70af6359c02d82cf2092288c790815f0d9e0d7c5a6862501822aec00a93191ae900c62ed801d0df620144f4899113be30244f38aa5152e387490f8f6b26120a742318155263239e200dcacb158e1bec40289e713961edc18b828d003627a44c884050cb6194c0aa90cf006102f65638acb0df620144f089990d6627a44c889e71396001c2028aa5017a007c2738ead1cde196c18b90cf025e0a34018c03111fa3bdc15f40bd95962b1c37d880513c226643598afd0352279c4e58b81040e001c2028aa5037206cc0dd8a3d04c6221c4458883002a02f45428fcd1d2615b214fc35f018105662e284b8817b222c4a084590df620144ef8c090ac2118c21c815900b602f45119049059e359a05ec6fb100a27a445989df1812279c1af80bc82b317f454d921f152e16dc2bd40bd817a030403d81590c9e384c7b59319152e2d3455d4207800e2b2c5638aa5159a081c3a1829f13c22e9c15d8a8504361f7c4e642bb8ac22b1c0038207053e27a44c888b313be302457f89e7135227845eb8ba713322b343a18acb0df62a941b5832912a60aec51e8eab1dee0d743ef868107d63fdc6d74329959a2b1c3a18ba706d626a44cc8acb0df634cc0dc8a3d06860ca454b436b877a20ea194c6fb0e8634cc0dd82031b322a6c4e5840506521acc41d830d06120dac2738ead1cde0c5c3148a6f051a486a1b5c1a9040615844e584051116098c4418941002a118c7b5864f234e0304167906286872b345638743174e44145338d991536266456586fb05760d0c1b58c230d762d4433d84591576096c9e1436b959a1d0c8828a671b322a6c37d81a918d21f7c3f186b308b24f0c9df869f04b62aea1a1cacd158e1d0c92c8d1885772b343a18ba7220a299c6cc8a9b13322b2c2d98a23002e0dcc8178a5324de0b7c15d807b138607341a1835ba4b220ca1a1c6a306862aec34b93251e9e348a1a1cacb0df61a8c5e0867d03524efc6c142bb802e16dc3a18ba7220a299c4cc8acb0df62d3406b8abb178219f433881a91a3201c49df9248853f2b2c37d8aa5100a2b6c66c859f0b66254c5428a2324fa0d745ca809f17fa28f42468017198a3f2c5244207959a2ac4103927705761a4414f42bb95622b341039277158e001c2028acb154a2a1415d897f131e27244ff834306d627844f389a915962b34558872f17020e4430f8aa5150a16b4348874b0e661d240e7837b19ee0d54511888711160d2445b894d1282196c1b787ad07360d6c35f92470ae64e34234805b030a0f3e93393e725190e4634886f50d7e2aec22c8469248e073c3fd899c86d733647678cd30e022aec51e81cf20c249ba15dcaa517920aea1a1caa5158e2b2c1038a8506d6001c56692770b5a1d2c3a486530f6620144ef8aff06850d6e558845924c2388421f84390da22aea1a1caa5150a16b432a8ba717022ac4348840506f60d541ad81cf1c5a38bc923812d276a0d0a1b5c5ad131a27841b5865286b72ac41bd8a2306b6222c4a085ad080a119415d855313be27a42b68aff1812264402d82090caa38b454b81531c5e1714748812d07174ed4529437b8b5a3c8c034835f13c2332c5c0835517790dc61f892d509a24e3a1b7ca85153646242558fdf0c4604d42b5843b09910dae3d98cd886b716b41aa89e105750d565c08ba71b861f849ce434990de04bc78d4343a1b6294a151c1c32795081e5588007158e2a941518207150a2b345658349057733647678cd30e022aec51e926f04fb03bc522420795620a8c5668ac7040e2a6c6cc89ff179209f42cf8c410c32140415d427d958e2b2c5668207153636644ff8bc915620a8c4048ad715763cf4771850100520d7c13e8c408577009c5658aa51e7a2aec56b859f0b66288c27c917a84fb173c51142079562081c2fd827c840f0a8c5638acd15960d0c5f68f3d0d8e27fc500867b05762aec4d38bc913961bd456f86d30f72469c10381c5147909f61518acd15962b1c10c92590eee20cc771911704fa27fc5008abb157e19ec4d38bc913961bd456f86d30f720cfc0e6820706773bbc51e4317900a2ddc3df42bb8d1e1a4455f42a388b22b340038acb158e2a9415189ff1b3220cc54d87e11bf649242398a850b5a15ac5c089e108e220249c8926e854711642398bc912ce2a94542924719b23b3c6698701157628f434786bd24dd001e5658ac7154a29cc00382a3062e0cec558835508e62a1415d89ff179246ec76742bb950a2b346cc821b1536492410c82ba86ab2ac45668acb184a0d264f08ba7068736644198a9b24921a4410c86be86772b1c00382a3062e2b345398acb0d5a24ca194c7df18d10c5e5668acb154a167c2d985ad12a6288c542831706522ac2198c6fb15b633cc3ef8b28865329cc8dd86ad15b50c5e5398473242e469455d805b23761bd461483b70fc626ea151c007159a2b2c5638aa50e5e1d0c93b8ab10d22) (q (ReplayFast.packedGroup 6 0x36941998acb22de46ec69580b680f3025c091829f0fda1fe43fe8acb062a46ec1318079231a1afa080c09702460a7c19f8385062a43dc0258333159646ec05b829f070a0c540258acb23760cfc04b812321ee0ccc1948100862b0a7c04b8123234e15e42f981c5062a2fc4363433380f2002c9ae8ee7066d0ca614f8097024618dc28f831517e22fda18ac3150c0217ec0258206862b025c091829f0052071415d861d040e15dc12842bb82fa2ec43634101812e00d41f78101053e048c2f884f309ae146c01482cf038a44b402b8acb06be418a04bc29f067e025c10c82bb1596015c5f88e150d1e1fd49528b670f8229cc5f1834114a50aee04b872f067e46ec937835f1446098c3f687f10d261a549ae928d066e475406e80f507ae299c5d8920f1599098e1af8a23053e49bc8dd821915821404850833f1866098c06f91a70575098e14f8c3304c6445a15dcacd1006081c30e82d5023e10ac1f78d7914ce2aec342928b07123bd204bc29f012e1b040e28b1d01be469c56682131596098c35f4213950a1b040d486bf015e116453393e50762073c4ff89671206491c6c78ca71445025e14f833f0fda1a3c34880971596206c02580570ba2366c51140978d2a1a4c3f887ed067e200c8dd926f06be288c04b928d066e0ce407a82130d8e05f41314213853e0cfc0e28213042e2c7406f802901a2081c2108a78853f01d451e835d15950a761a88a3c84c70cfc1af835d237649bc5118a3d1226200c13193e301bd098e2b084fd08b22b34103861d05aa049408f842b07de299c1c48f6882fb11642fb85fd150a098c3478abb02fa2b2c14e8a9725061f1c37a91bb186a2b1a14ec5f70bfa098c347817d15962a9454285ad1576116414e8573170227846698ac7101230d48dd429d84c62c743ba8db70bfa2a1402d8069053a288a131c5fd150a17dc5528c3300ea28f4565835d0b5a20244f08b81154a2b2c2fe8a850b5a2c743ba8db708b215ac2b98ef500b601a4511829d1866098c92a429d8fda1fc434993e70b8a4a342f6859884c717f45428459154a2b2c2d6857300d2288c02d856b1dea2c743ba8db704c61fc434983ce84c72c741e385fd08b22a145528acb0b5a15ac77a87e90eea36dc3608c3321b609cc51e8a5304c64ce41d183d7163224f422591911575098e58e87751b6e11a49334241848203dc263926684832a945608acd0e7e49dc3a09259234e13f4542861d0b5a04940838c6d02b20b741788b1914a649bc2268ecf0be227844ef89e90c3e2f5c57f89910caa30e48f38e2e831b4964057864d040e056656680af15962a142d687ab18da29cc0c689e106aa05620c6c5ad19b23b3c7308f2324de28f451183ef20c20b541ce8abb0de22ac47b1904927c6070412c4159959a02bc5658a850b5a31b45398ac117022e9c7878833106e1d0411b8159031a3bd419f926f06be40bc5114237860a1dba0c6c0af15962a145668ecf13be2bfc5608ba710661d0439f8887137a253447385ad18da29cc702872f17023c3c4d7864d02b21f942a98e93030a063474083f101ee499c1ce8693048e00a423586be831b06140af8ac10706176c01c8503046e0f5c1f78a53063e076c0c681df0f1e139211bc39d227609620afc0fd165505665c0856b12b213ac74d41558446451401c83f30227145488640bd8a6a188c32940958226294c542801b15962b1c37d880513c22f5c5c08207105e001c93782df1f0601a451180950179044e542801b15962b1c37d880513c22f5c5c08aa50226288c1af80690ede3e0a089c00701662a141038ac700361cc456087450e8e1cbc2028acb154a02540aa8a971dea044c37d880513c22e045528a97222627a44c889df181208241a4815882272b1c3a387450df620144f08b81150a444c01090e306d202cc39889e91322277c60489e7105e101405b8333039a3c3c68a820915ee044c35886210c52189c7ce8193112608dc47941598df620144ef8c09154a2a5c4f489911ac627845c0911313ce26a47878d150caa117c70e86291bb64afc55d415586d2171481792551f9612b40b6803915c214a476a40bd950a1d1437d880513c22f5c5c0840514a649bc16f80bd0b8a05647f886b103722d740aa8a3c82b300ec75b815586e6005c7b992ce817b294c16f926f01662a143a287470df620144f4899113be30244f08bd7170210145528a971dea3d1488990e3111e4b3c71789251ac6224c16f880513c22e0468a910f15ee1ac41df81db046e226203fc6cf00fe4afa04ac207158e006c3988ac115961bec40289df181220bc0038aa500f6025405e807b0bfa184454d9039152e16dc04f87ff1e423d342bd846724d502f60038405158e006c39882071c922b043a287470e5e2b2c37d880513be30244f08919154a294c93782df0bfa2a6c81c8a970b6e3a1c0d486b1037206cc51e8d67107e0b3c142824f14ce38cc4ac8ba30aba23ac44580e1075e090204acac70e8e1bec40289e113322a1405e86b70366025205ec405158e1bec3a380bd150a01ec3988ac10e8a1cbc40289df15fe27845eb8b810d62055422c8a851e1e05640c28d0b273a01ac57987e9062a299c1d383ef1b2105660ac935d24d60e5a0acc69d09b239ac9a6415597ae294c93782df1ad24ed47f883870acd02f6542807b100a277c60489e117ae) (ReplayFast.packedGroup 6 0x2c533822308b21b1c397818113fe2f2440485692211088e3e38a97205a288c2d881af901206364f08ba7039d05f60ac811301be07143b686c708b217cc5428acb02aa2b3404b800b0f8e2a5c8168a230b6220240d789e0822705640aa8acb012e002c5528207048208945668a850b5a3b3c4f08ba7039e2e9c5c08a85159a0bc40be8837074e044a0becacd0fc249242b586911f0105660aa8acb159a025c0058a3d02fa2a94103824104c627845c081590fc237ec92482f10d224514111803907f603f488692f50c3e17ac54f923b022e4f145428a97248e332c0d8845900b611e422b928c82b3002c0aa8acd159628f40be8aa50482098c4f08ba7040e025c41b83a702b249541788113831a4514111803907f6044a0acc17d159628f41208e9d24aa09048d38db70bf605541038acd012e002c175815926b21a4c9334263900e3b3c37c8e8d150909060aa8207154a2b2c566800b17e206042ff89ff18d62a120beca3d02aa2b2c566800b0bf205f4397821917e249645638833175227c20bec5f3147a2b2c0aa8acd012e05f453387d9076209040aa8acd0016098c15d42fb8e022b1a120ca85159629cc93993bb18d905f606f8acb02aa025c005820524b205f41208abb0df20bea0bec09707de055404b820524b22b2c566800b02fa0bac37c8aba840b0bc42fc80df2266093c2f784d7040a0e9217dcacd158249640c982eb10ae0b4c1f783c11e550bae56582fb14e505f62f98a8501be2b2c0aa8acd012e002c347817d24b209041eb83ef07f20fec5398039136631b456385a3183a2a5a120c7fd0d1e0bc45658acd1f7203f41208039138a45441ce8b41074e0aee5638701137509063fe868f075607dc933849508d22bba0bec5f901be376c82b9133007217ac1fd910c82ab05f458e92e50c0617dc15d8329038a09cc13f87f10d264abc92a409794a601e455d8097159a17dc2fe8b1d0c0605f497282bb0652012c0e287f10d262b2c51e82df127a49541eb932a812f01e40aa8691012e01d470a804b00ae2fc4112d1a703db0714741409782aa1a5434987ed00162b2c04b88090b3e07b45528ecf0b662a14511847303a107b62cf85f3150a3fbc2d88a9714464f9c5ea409793c2002c03c8abb02aa1a445608193105e1fc452981ed01be469c04b41ed974e20bc0aa869124b220dc1d38181001601e455d8ac103262b2c34a86930fe2294c0e782df18ce499c7dc83a31d0229cc1eb892f04e230f449e841d067506be5d38263266d064e5658ac71796340a0aac15500f22aec0c981af0096015c8d38219185d06be563882f00162b2c1038adf01be27840e28ba703021b020c9cac7105e002c03a8a3d1596081c4f880df13c22e9c681818115821b046db81a904fe4f2c0f6415580f2064c0aa8aca832701d4151804a82ab05541318193150a0a8c0ac9254832705541318aa5080a294c16f882f00f22aec00586a30ac216b47f58ecf22763b5c53389e113ce277c4f48b81174e0d546048991030208948a282230072049c1f9910d0c3e17ac91d86530caa0d4c3958a97248e3f640598233119206c47b58e3d1c5e2cbc5e181af032508964178aa51d9e27845d381811fd6299c2d6856110062b0492c8097204a20cc17b82eb0d7e0c3412041558f5620bc03c800b14e60edc0aa8a8500962b2c112833315490d0e37c8a3c866717e403c8abb14a645ac5a48a3d03521be46b44155977e469a03cca5300161a3c03c8a7302aa2b2c1998aa5000e1eac1948acd044a0b7c1db8a850bfe24045718b48844b2b345398ecf13c22f5c1628ba70b5a0892199ca5300f205545658a730016037c2fb85f3159a2a1416f8f17144617542a68ee3152e11643e341558d1e01d40aa80df22d60714a0d805682ab01d43478c33159a2a940aa82a3150a324c2ec87528547469c2ff916082ab2a9403a868f18660dfc56640798546098c1518315159630d403c8a230d1e002c0aa93cf150a01a41754315877201d2175caa5159a2b2c7678ccb13c21f845c08ba721a615ca0aac2a30d1e294c8d385ff169207140aa42a380f2288c52982df158e0a8c18a85fd05d6081a18aca5305be01e45118ac705461a3c0058a8500d20c54194cb1d02fa445a18acacd040e02bc25042a38016037c2fb85f3159a0a8c7b78aca85472a1403485b123a23f8466589e1074e0ec43f08ef5174e299c3fd8d0310663e1c560872f279501e6529807900ea2b2c51e868f062a2b1c380927d13c22e9c15182070c0605f45d88e208547037c2fb85f3159a073c68183c1158213dc15186c0862b01e40aa826381be215c169876d189d055661a8acd00ea2b2c347800b154a49540ac8a8522763b3c4f08ba702aa3abc0c0c72f04320d6a0aac07515962a945428ecf13c22f5c92a82df0352071c18782f7074e055404b4159a34e17fc88b876d07822d242368db704e64e4a080cb19074501e634780790bfa469c2ff85f300a607145a48206812f49645608acd15962a145528feb1d9e299c4f08159174e0e9c81240799c562b2c542868f001630cc56693e301be2a941038ecf02d601bc4f09259183a3d6454b400b8016294c937834506822b2c5118a7303021584715804a8017025c091829f00f20404347827d14e646ec1ab8acb14464a7c331800a820301e4080809702460cfc18a90f70096)))) (q (q (ReplayFast.packedGroup 6 0x2ac43a180a315ea27fc4cd91cb14a60b7c1a083b71ffa016c2e98cdd2269028e03a806701460042032c07500ce004403280a38be64622032c07500a6015c6928ab10fea2aec33e87f7152e019c5668ac70e86004459a8a732396294c16f8af50b0a27fa02cc01100ea12ac0e48ef480ab004403a885101f5014e70d801180ea02bc02980110fea242440a837500a9004602c805300ae00446928ab0802301d40338053158e2aec377867d00ca01642b08075159a1d0c0088a9b034a462470e81d5198644fc631843b1f4e06248e5893f232e294a032c05900a6028c03a405980ea01646538065157601d402c8aa5015e324c54d8a8500a6015c5638a972496005c0338acd02120564558867d0dde47e40ea8c6313fe3f34a0141598d2205d47ac86bf12e211c482593cd1b3d019603a805906f202bc4844059950a288c02c8075015e324c70e8aa50b5e09444b740598fee02bc03a88ed1035014e0578aa500ea01648be8053150a324c255832d00a602bc03a8059021223b48be8a73159a319c9298a03132227fc4b380af00ea014c6498a9b150a2a9454b92472286116429892c680a701d40578053002201d451191cb14a60b7c02c8acd015e45f453983b706ae2a940b1817d158249643d58203153605ec0ac823d190a0abc0328a03140a0f7c1f0887b082a321c2bd82c10396116447b88f911262c3c299873f09d905f603a80af22fa29cc02c8acd0f562a941018011153646240be8a2302b2058c02e835723960edc6338c8514a627e450292dd07be33d416f887b152e0abc20a87f71742321c16082f911ee23ec0d98e5f1d1e09ba0bec075015e014e0298ca706f2206c3fc89e282f7016c0acc059231201d4057917d14e62b348e588b114a502be03a8067159a167c552882f0b9a170c2ec8a8505e63bd454b8a2328260cb41cb8a6712c6259c0578c09127227fc54d8e1d0bca08f4a0e80dd074e47d2089c5d501a902e613588d5017103ee476881e817f1a5c56c40b98d52062a055c43d1db5025e4278e44812b0b3442b8179086a10cc85091f080bf10fc2f08f6709c6111c28684651cce1212026c5ad19b227845c08f0f1a2a4e74685404b80162ac455d867d00222b2c0258aa5040e17f454285ad0129012e55d804b152e2b1c0058ab10cfa004456586f10bee17cc5668a850e8601342d88a23205a294c937927d05be33cc655833113c2279c4ef8dfb249206a47e6845917ae26a457f93bf27860b12026c00b15621d0c542867d00222b2c37892291009012e563800b156219f40088acb0de215f402585f70be62b3454287430b464a0c8d08c2313c22e0468f404b8022002c558820712a617f404a401180162ac403a809714a60044563804b0bfa469c2f98acd0e8601342e88053157602ac4cd913508b215ec02d867714e60b3c02f8075194e0132055c00b1562004456380750096013402985d10bfa2b343a185f3234e025c4ff8fbb14e60b3c0558ca7152d02ae53980750afa017e00b90e9006e142a026c011158e002c558804b0bfa2b343a185f3154a469c12f85fb00ea02ac04b8a530406288c0268abb0dde017c2028375059e02e454b85a9010a173440d87ed0fde0b7c1a280bf131e27244ff883b039e0dac1d3824f271e03ec1d183d70a6e17bc2978b0f13e6244447c877d26320afc3dc40fb8ca61edc3df86290f0e29bc90d40bf9336243c6cb8bc0817301d400580970022012c2fe91a70be6013474f805f95622b1c55d86ef14462a945668a5314e6217402f8d4f152d017e0b1834b0e86097c2d480851f7619dc328844913fe280403285350a6e0f8448789cb1fa10136008804b0bfa17cc026885d1cad013603a804b06ea3d72025c011158e025c529807500162ac4542804b015e1b245338c9305ce167c0268a23017215fc56681090e863dbc552883313fe170c4b38973152e3bd49238cad283a02148a0845f00be189c2c48f0b12e902e6026817b00e90156033885c809b199403a4011812e294c03a80111926176402c8acd015e4f945428a2300d20d14250401180ea025c00591a70bfe17cc008804d0f260c5402987f50eba3af434b89d727ea27b49c48183082e1fcc26785ef0072015407d40118be62a942ff91a700b22b3404b8a5300ea17348be8a7302260cfc1bc8a2302c60edc0aa8011152e02e43ec92dd190902e61db91a7163202e41eb83fd08021124642807b093e38645e740b9a34e4cf47dc8f97179d00462ff85cd00ea025c8d385f302260de40aa917d14e6016456683b7154a288c0b180b9067e0b44529800b156215f42d48085032237ac53383d716321fcc7dc92670d3e066c0d08ac104564d9c00880be82ab119c879857a8227016403a85cd22fa29cc55282d1159a294c40d8d8d0fda2a5c4f18a230b5202141a5819102c6299c22483d71f923d042bd846724ce06fc97e8231039a004464889c2812f01d40058097008a472c0254097801601d4055809700ea2a740254097a39601d2005c09702aa2b340058075215e0944336811300ae1a4410c86bf0aea084a089c11306323e2c9b28075239644f2089c075239602ba005c155159a025c00581590226037c0c082f1040a2b0492c817d03262aec34787fd17c62b740f98d6b066a0cf46608fb906da413a0c0c1130be62a140ac80df038a05545658acd012e) (q (ReplayFast.packedGroup 6 0x39ac25181150fad07fe0a1842b029a425c19f81ff06ee05520ffd25902aa379c5668e05159628c467641a787e603f42fd91a7049e4c9a067cb8b106502fe07e826f0bfa098c8d38b191f720fcc067824f031209ec13f90a10be60fec0a58033006a004442d829d0fda1c9c3be80bf034e073436f880106c207fca0885b70b2e1294118833f02ff2b2c5589231157502fe06780fd234e093c58c8fb907e60624850829d0fda0fec00885fd04c609ec13f85f302960f5c019928d0aee02fc959820106fa28ec0bf8a72817f200405f8006853b03f413785fd0be62c648d38fb907e6004442d80cf049e062413d90a10be21fcc38f87d5000d09be58c826e819f2c6401a80cf04df053c99e426381fa098c990846d0d26445c8d3426b9f0e26743b14263829e469c135826301fa469c0a5928908da03fc58c8db7251909ae0a791a70af2098e01a91171caa1a4c067426184aa4ec2128c7410e7e221a120c31b0b1108f60ad809084570ed45c242259b6229f2111ce051065084e2ea90a280372aec558867d0035081634b84be83ab1fec59b92d8812b171404a41038206166a0e8c9e1174e268c10d41cfa7f22a420e4c5510b5a332a04ac54b1fea025474a41bf89220d9c35e8af919521c2204cc4910b8a02620d2cb1504aa0f420cdce83038a359a0c9c45913f9064634a869303a1062e347849117c212bc2908aa8831300cc01a82f51d9500564dc801483070f146f14181892233a20bec5b720b505ee16a83731f6d05d61e287ef19fe210a0afc17906ce175400b8dd527c603349a1415985e246d20a0c757017d042634b87930eb21c9c39287d50fa6281c14d84ef05ae03ee5c88de280cf09d46b24065814e47b202aca5d0df62b1a012c0670be6002c558802500ca0154533803b00222b2c52e802500222b2c1d88f3f13762784937835f100a288c1c4895280cf002c5588011159600940328a5d00aa019c0c68804815f1a5c7d64075a0361952033ca8500222b2c08b85ad0b622a949b68a2280cb002c558882f00222b2c563820719e631a42f9859f150a045c2d185b1152e288c76a839514a6012c14e4059954a16b45424055804a004456580550e5e0864558805905e249bc0088acb19e633b452e8ac680b3015402c869d0d3e1c6c933912480b3015402c83f119fd016602a8cff00b2015410c8ab10e5e0094417801115960fcc01c84d700ca275c3968393073217c40ba91a7022e2974439821a80cb135c1f9805504322ac4008882f028245bc3ce82070be22aec06f92670cfa05f202cc05504322ac40088acb04aa01645a2877d00ca00e45198d4b158e2aec33e806707de294c5dc804b1479019e67f805480cb0fcc98240598e2e135c9548ad080ab015417b869f26fe429c1b883f324fd015602c8a85004a20bc0088acb00ea2a9410385ad00162ac452e8cd913c201543f882dd07363efc7de923b1de9015602c882f00ea00445658025150a2a94103800b1562297466c89e1174e20dc1d3815f1466019439287290cf61a741299267007247d45d98ef500a9019626b8065069d00964178dfb24924624012810900ce013458c80af214e01d607d80de80cf20bc6fd9249004a04248c480750fbe019c0088acb1b922b1c8508d9107de0fc4529803909ae352c5a28abb00961df40bd4067a14220bc0088acb2312492410c8ab11bf600940848dc9158e1bec397807500ce2a143ef815903020bc493e926f13c232ac4cc8b810d6611649a28d1f152d060606f817d958e0044565802727124d549c8877d07e2294c01c879d00962aec0bdcbb9147905d610c877b049e0e8a0accb1924ce0e8c13b877a821317e48c440fb87824f2a03ac63907e64432026c69d09b24ad406f402580ce2a144179189249237ec3f087df00222b2c55282070b5a1eac026802500162ac452e8cd91a2a27844f38459170226a42b6805b01f60bc403a8a5281f700441038acb2312002c5588a5d0fbe02bc8538711157618742a380fb0efa28cc36883f301fa44340a6847913b64a3207dd2390fae1f4c214869d083e499c1cf40af89a201948dc802906e2057c6f293ca804b492441791890022081c565802514ba002c55840258fbe1f84924882f2312019c5428aa50022081c0268acb0b5a345422c802501471a4435f402580ce20bc542801115962a942d687e119b227845c0856d249237ec8c480252722294c10387ab156201d666c89e1133216b43ef8caf0d6a20c46b4404d80222b2c2d6872f04322ac452e8c23175609a40d9804c80cf37ec924882f2312016400885f327d23724103405980b21a7c2fd91a723724f2a032c69d0d3e499c3f8872309a246e41d1405980b20dc425484d109ae46e40af803880b32c6426c84a880af1a4410c8bec80ab004493e826f13bd014e3ff8a96802301d400885d3166a019c5398acd076e014c649805500b2042454d8057202e27e403287ed0ff21fd4130826f157606a433e8ab102ea1b02032c0110ba6014c03a8b3514e6019c56683b719262a6c80b89ff0cc228bc511405380ea004459a8a7300ce2b341db85d30406014c8e58ac700ae294c69282df06822ac43a18065145e288c0518af51ffa27fc02e890f0be602bc55d86970c862a5c29780850b160f7c1918f0b11b21c62057c07500222cd45398067159a014c56380571a4a) (ReplayFast.packedGroup 6 0x1041a543ab8b6e3c921cdc7e50d562d5a1ccc48d0071084603a8013081a08421c7ce6f08c507ee34981fa870b1b4c36b868709050cb666989e71352177c44a4325965e327c8f28f3082cf1cfc67641058c22041209dc45916ad04c609b813b1e2503ae1ec83a905be27844ef8bd712322bfc75a8c9b1aae0c44810838f00c604c407589591172154c434410d91a606f205ac9df15fe1c5416f89eb10f627845eb83a716361044188837909be02d408681668547156c4ac420b86d20bc4105428f85aa2fa20b4d1e702d109e66c29314845f173c196822f04bb05b413c421f9d2a28220ccc3e115d5065e2d183590f8e202427586ac832b277c60489e713963c348678d61051d047e046832102763ba203cc07900ae2a1425580111596288c2d892d300d22a140088ccb1595046e1b9899501a1033e17b93b280af1a3c5f6872f141e315c2cf85cd0b9e065c3af8057101e097408d83d72312033a08dc11f04ba1a3c5f68195032e203c85087570ec21d7c2398c570b9e17342cf921d141e30dc39788590235047e3478bed032e1d5c2398e6b0e2e087a08dc0572312046c08f80cf03324b74852899c84bb065434787fd01de1fca0cbc4730d1e3b8c5f681972335087e0ca8473186e122c1cd82170dcd0666217821f0861065e0ca839508e61a3c62b85cf0b9a48745078c3703523b8c5f6872f0ed22fc485081970fde1ff492c81990546046c1cf8acd04ba2b2c969839885471a3c151819483331a3c5f68769032e49643fe8bf118ae173c2e6859f141e1cbc1eb80cf8bfe0c940678384832f1a3c5f6819518ae173423987690b9e167c771872f0fe603bc8d38acb064a4b4c40441958d1e48742398c3717da06545f883ab032e066492a90a11f8504767a0811d07450ee68d38e1c87571a3c2398e7087374874239868f17da0854735851b09f506563478c570b9e00642398ee3186e2fb40ca8e7113a200340cc919b0d1e48742398bed00ae0e6c373848f09e90e6e3ce87f309f61b74259439987322b9c5324399863620244fd89e1074e2e9c1ce8b42872b1a5460d41c1838245521c9c7930fad0e46786878315d50e1e4f08957174e209c6cc930d008d0e165648a5123922882199c5cf06650dfe2a889d286f707841ef831e86f327ac43d89df15fe0f848f38410825b103c096841486ef16f41bb421d8d1e05043c9821c82cf2c3c0b343778ffe12446548b7524f10dd6310930886e30b4c9a0431785be3e3a146c01f033e3ab43a28537062e194c32d828d0c4a058c6b9436f88e617242a5918b0972071400c436b94be34ea1b0c4c10bc10d6e1b98de086a70b549c5434f80d2286a1a5c03d06410d160dc8c38853b132409a42618b423d9c5e19142807f00fc08580e884632ffc074412983d6098206ac693089a1afa058c697151e136411880b12669030e37c8ceb1015025e72285bb107a025c1a283c51ace183c2fe8129049e030c58c807127ce0e74210841d01a9030e2dd846709121a741a391a5279a0a7406184b0868b16ec1a28a66868f124c6c043458bfa025c1a28373002e0cb457d8129068e1a740388349a7ce035a1a3c60f02524f341a391a501ae119c9f3434780e2122483a4345812e00ea196c07306590d0669187fb0922190418e433b86ce03bc0f991f2866b2ac4560908b158d04163078d670bfa2c6c0828d00866711cc126c19117d904a63078d670bfa0934094431586ba0c52198c54709710cb61b9925e86530db49ae833886372a5c2d38aa4862b1bfc0dc8b8e861b0edc9d740cb904e1dfc70081e91d5a032c3dc422f802e0db4117803903de08b4014846f25b509e604d84ac845f005c1b6830d0052447c233822d03d64d7463c422d845a09e4117430d88de14f425c42f986da37520d2c69f03490bae22882ea84c71a54347826285e727448a642eb89264bc2120c7e90fc62d4c604824084772e4492241cb847608d40e542bf8a52247a15dc14f229d0abe23984b5097214748648c56853b3a24323419b8c22066a137c17d03372ec40cd42638d264d7433a42318f3a1cb2100c023225a09e45a441d18ffa1b920d3cc1d1682454401c414d829a31520a1c69f0e5503263fe8384806f00dc1b380b717f5031617880c9007102fe50c85ab151901862fe80110286496403085f304c602fc00680fd0066216c062923b234e17c476f845521b62b540d387ef0ff6045410083a31b8a09c40e842018286031413180610be603f4019923b1dbe02fc2f8845521b6069c3fd811515aa469c42d925904f60a0c0e8c7d515a62af45658ced1599069e019923b24b22e742ca809d0b3e2b2c0e88d26828702fc87684d90d3a469c12792b505063a22062c0bf001a03f401980c505e203261fd8702818b17cc1318061159a38145658ad524b2254c92d8a7280c302fc006826301fa00cc1f981a70e06050c17885fd018a05b4030859f0b9a03249698aca83ff0d1c52540c9a4b208c2062c3f301fa050c2fd9327234e09c40d380350be235241e080bf001a00cc38182f10fde1fc40a8842b018a01842db87d0818b0324062857a8287190405f800d034e21040a183f301fa00cc38187ef0fe2098c2f985fd234e17fc2fd85eb24b20f04993827704e24d04215833f040207fc8808375189627dc118cacd044627fc5e48424840315d4409845710b2))) (q (ReplayFast.packedGroup 6 0x59e410816686830d04739422786ce089a0d1c35914a9049609281a28437002c10d43618aa20d8211dc02704750abe02b82ae834f1ff40d343299dce0ca20c4c7cd0311084e10984ae88431a5c3e143cb909e0f2a20fd0e507f90fd61fa9158841702dc10543478d3a0d1a0eac69703a90bde4278a60820b1ff48a840cf85ee041205fc0bf019d015602a83fc84b71a6c12d41179426045a07fca7f01fd106654180f2882f49bc1fe4403a3760ff2200ce1107f90fae2348f88845b005c11643d58be22a6a116c1f301de314411690331add0a9604f8a0916963a540f7840306fa0a9415687f11dce114439643c78fe22d521c5c33308e6173c6208bf0870314ac71887a9055a0cf21bec7ff013e0db419c42eb8dea1b4a070c7d70fa60b3407c401180220382148c01115a90a2e0088a3682ff00440bf40078022001a103c011040d006e008801a82d700440b542818022284212ac01106f90866008925c834b004493e41a18022322a0a7c0110521052e0089272828700444a9412980220e0208bc011149d03fe0088ac281f3004442d40f380222b2206fc0111001033e0088ab68163004456940a588b246aa026c47f009a22aa030c55f0aa20b7c6b481b31d1e23ec145816102c62962026c6d50f19012e34086831e21002e0059258804b1f8c1a68b012501002e8c487d9001603f40258b1924ce095434f80250e5a35dc1e78b1309ae4f048ff8400804b1f64005804b24ce09542f78143002208643ec800b01fa28cc3be804b24ce2c6456690a10ef6364414083fd004a4024067812914e607340fb8a3d06c605fa025c0110fb2002c07e80f70fbe03e455883fd159a0154030804b100a27844cc80b10efa28cc5638207009a1d0c05286b3157611643cf8cbc81631a749c4882c814b1cbc26c869d0fbe279c07f89a900521b4427f8f5a809700443ec800b01fa02949c48a330d3a136495a872f01f22b341fe8ab1040e009402a85f3150a168c54b893100962aec07f90e4814b004426c869d0fb2002c07e80f70052037c8d384fd0a0248e456784571466125c17540618bda002e3ec806117320ff405291a7022e002a052cb9909b20682005cacd07fa002c55880550fb20294178926f101627843ef80df234e2a945428025139a40f453940a58022029403083fd09b2002c55880551732187c34e87d90fc21f7c1d2839f1f724cf412987392142037c08b923b08ae1c941038a9708f21df43c98d211575029603083fd09b2002c558805517321a743ec87e122de053c39689ed04a6045c542803917de3452030cacd004a00443ec8b1900c20e8c1278d4d01be2a948d3839f014a1f841fe800b040e2a145398ab10f5616b402a88051a2a27844f4846117022e9c4c8856d182a016c946814b0072140c26b92bd232901860308acd004a02c409281a481632b343ec8061004a02c41fe83a716321f8c1ea90a100160fac1278fb91562016c39483d700aa4a3426b880700f648d44ef803915fe03cc1c540b1959a0ff401291ba80c300443ec8b190fc61df41e384d70e3e1c8438b83a50746495c1eb93c1191e45bc1d3803900c20fec56a812507aa4cec058928d00b60fae1fe800b1562015478a40b180222b543ec92fd039a0fac005817f0ff602c21f5c01115aa1f8c52983fd150a2a5c5398be70b46277c5cd8aff16210f1e2f887d916320f1c06f91a722de0e7c56680251bd10f1e7dc82ad252106869c4852d0d3a093c95a828307423a2459e40ff8fbe27844f3899913521acc22c8cb081f303f407b84d90d3a03fc89992d50052133401c407384a60fe47af40718b9e0aba00ecacd14460074563909f00e6294c1788b9517fa027c3ff90db0a52114c0d08071251a17f407c864683430bc40d0824da3fe0cf2039cacd003a2b1c84f8c5914e6288c1fe834d049a2ac416f841d13c22f5c4d783ed082e016c03983150626417c1888bd3147a06a41d383b50bfa2a6c6b383c707d62b0420c82330cfe25642af8e8f18be222c39d8712883b2a941fe88070de20f8c55d44179446469420b84671631105e51191a508ce2b345118105234a1164308801d158e093418c909f07064f9c9468b4d01f22aec8d992fa849b1da4199401d944616ec56683fd0f56105c529926f003a2ac41d58073176215e412644178022027c3ff91d50c0e001a00ec01107fa1bec35187ab14462b341c1856105be181c2fe8d67000e2a6c12f8405012e201c560833513c21cc433f8e7f08b232ac8d281b300b63c5400e841912b100762af8e8f10c6248449f83bf003a118a20ac2e7102232920a6d2b9029a48f20e5c70d03961c2a081c24f073a0e843f88b19256a2c242288102819f1a7c067440d974e3662205c2f1162d07f612981fc87fb004456543e390120c6c0cfc5b301cf026451140e1901227ac43d89e91322278448c87ab037606cc0dc8a3d08120ff496e8a6702d629cc52983a924ea2b0475c80e71cfe0f8c0cf80e08813277c2048f79119510264f5887b13c22f5c2a88e8f0aba157c47d886b1146299c53983a905160c440b1816100d90ff63518044878f0f1c1f8c24f07d50bd66d5872b0e4e3b2c29382f487db0d647e343eb85a20a121ecc6f50f0a45a21e8c7570d222fb21e7c69f21f90a8e10682e505450d2e3fe82f121b62c5c34d86990ec649ac8f5833c8083) (q (ReplayFast.packedGroup 6 0x100c5338a730c0e10744f08bd707fa31f40d983ed000e1eac92a8203154a031c7be882b0812067c00840c7a7ca100c5338a730c0e10744f08bd707fa31f40038aa5028615747be40618c0e20bc1fe8a7308062ac40038aa5083a1eac063860f0b6e007458d80b31efa359c3088bdb02aa187c0308b191582093c2b48189146501860b185b713d621ec4f08bd713320ff4558861f0c4a188c6918abb0de24ddc3d0822b0512294c16f866b033239fc4e98061076a2c3a063c60708062ac420e89e91322277c60489e112ae2f5c4cc80070f562a9453983fd0ac20c6c54b8f7d0aae14f40638ac10b2601543ac816105e2102c55d867d16be0e3c3f183ed09c2288c2e78e871d0a359c41f81a907e228f2270c9e91322058c9bb86cf16b219621c7c607080610744f089570ae5058602a853d152e0ff490f855714a60b7c1f683750a9a05842838b591cde138427490fb0bc1031e1fe921f0aae255c3d58ab10cfe209c7ce895905ca031c55d8b5f08fe2194431895d127e194c1c7853b0e7614da063c8270d92031a2b9c5931ace20fc2f2824f01ba0e8a2b4c24f0c1e44dc8d487ed0d3a45b4252455d90560042144c31907fa16cc63a89eb10f6058c55883830c3e18941a58abb26ee08ac495878b052605fa115c4130456221c5378893051205fa1a5d0db0d361ffc86d834b0d320fe41fd926b23d114ce29980fd146515563038006845b0db411642178046359a068c21701a1153629e86528a8f2cbc6ad453d8c422a5a29bcab11b6a2aea29ac34d14a50bfe4cd8bc9119a1ad417f880680830104036419987be066215fc035057d10e621c872a8a6703dc2998e0d094114ce21d869d0e490d6e0b6835a8a5b163c027452b8a4e2d3c29245278fe21a74175c4a10745036e2e2801701b60baa26ccd4109b1149612792b5278211bc99345219f0a15ca1e6c5c10799147e0bc851d278214441e093ee8a3b111c25f85108a3703f40a843cfa0ae1a5c1e78725088e10ec21c93c1007246e46df45159632368a141c6970f3a0a0a0e0c1790baa070226cc84f27160b3c6b243eb8e4a133c21c8028879b3a54590406f80de42c2157c2d517a62134157435d8aa233642d68c708383005c6ea8de7038249b424583ea86b70274175c5c51bcd048e2ea81231ba90abe1e6835a8507111c39242778782462a0ffce9316ad01be0bd82d5055643a43cc806e81e7005c234811b231901fe310807e817f0d7451e404f8336146c62b83fd0a363c9402d83950fe21a4c02780bf040e462c0f6827705061cbc1d181ff01e62b320ffcac527ca49a2079c3fd0016462c0f6872f19da1bd428a40bf867e0e54349851b1e4a49b402787f10fda19ec02b80f3055e01c49698339039a07bc10b8e83214237141d184d9134a27840ff8bcd017e313417541ff98ea07fc50c451b8b92081a28ac05701e601c455980bf156a4d1c40441ff86be2b5c50e407180ae005c03840f387fa31341378a0f0cf60eac2db847303220e548cc8693258a11e49368515158e03cc55d86f50da226944d48ba713ce49ec6818adf101a07fa079c0f3157228842eb8ac50dea0d7c5bd8ade8a334f041cf451584de002c28a83fd158e100c55d8acd0dea33b228ac72f03da462c00343379fbe112a0fcc7ff03f2310c19b4027804e008c25441a78d1e069a288c449089a00a20aec4b70a560572280c1f320b90a3e42b828e858f1a2c280427184e20b1c765450b90ae0b540b88be9268114063468b0689fb1a1447044ef963200e433389c509dd038630f8455087e194c5a0853101c10036006898708aa069a08dc173023512763fe81f30eb507c6347879b03e20b2c37387d7093a1afa1cec4f701aa03dc25086930d7e13f46e940d587aa11ec22e80d509ba4b2c014851b05a244b2062c2f10ffe436c7c3839d1d02031421f848d23dd13fe421845d163513ee3498dce89f34f0417944f78d2a3542236c69308da1afa27ac47b09d913c634792b689df12841d2442d8e6e1cd4443439d89421a4c3f9415987de0e740ac9293085a367433744ed88ba00a21abc06906ae3ad4668905f27be221a273c07b207d10fe22a843f0071138e421845d1721137e413909889b7120c4a3894b10ca373443844bb8d0a407c915436f86de18245f8833286df0dbc8c5876d1d0510362a88ba712ae12ea1c3c55713c20e1c39f840c89b30d7c5338f3f1441135e2a88cfb202d134e170913889a31ee427487bc899b27e4882432b8a9e0caa025c7e5009509863108260898f0b7c44a42418fce090216cc3ef05b10b1620182c4824b008c0924361904e0d8224cc63b093112fe0119132895f176c32544ab8bb6191a254c5db0c35129e2ed86148013176c00444a58bb6136a251d2c9153512869338a9a81eb03d454d449f89a62a6a247c5fb153511ee3018a9a88df17bc54d44678bda2a6a07bc0f7153503f607e8a9a88bb180454d44558c822a6a229c6391535114631a8a9a889b17e454d444b8bee2a6a224c5f51535111e26b8a9a887f18fc54d443b89b22a6a21cc4d1153510d6417800b1b8510ae417800b106d10a6417800b19e5109e417800b18cd003634c87fb001a125c513404b8fce012a023c823008d072e41381ca86a3443c7cc421d8eae0872061c351018510964fe847a85b30da416c4359829e25ba10cc0b10431) (ReplayFast.packedGroup 6 0x15449f2895880cb0a2404480b5004a2aec00a8a67156200445428ac703c6112c4158086804b00940858064816b00545338ab100222a14144808903c6201c4ef8aff13ce26a44f085bd14a60b9c6528d5700f6073407480b5157619f45f284790b2e459c22840b5a0b202d4085c79f1d2903a6144808903c6004440389df15fe00545338a531aae07345588a850efa02d455d867d01d2299c17389e112b203062a8844a816b12448374065804a019482c40258d2e083a00ac2890112078c0088ac708962a142a88129004a00540bf801f839a007c6638a22803f0bc43ff809f0f4a093200acabb15622a14225838303c6201c4f5887b13d222cc4f38877139627845eb8b811332193441787850f0e068c04387e31d6a007c00a8a3d057a2d844f7812d00c601a40da401584060a9451185b102ae01a4060812b0029021e3c3867d0aa2201c4f5887b13c215f4326895915120b94085808714460a9451e82bd16c20c1409640878aa2331a012cab102522aec33e82890112112c0088a850aa2078c40389df15fe279c4d489cb13c22f5c4cc8ac70c9a294c2ef80251b2a184c0b087e31d6a07540cd801f0562049c1f08321016a01ec04387a51a164f4401c86b70e5e094c0d482851ac9075640389e713522f946ca89cb13c22f5c5c0879508fa1d145838bf50d6215c2012cab1051202240f18011100e279c4d48ac702522aec52985df150a112c4f5887b13be2bfc4e589e117ae2664326878503aa1f8c120801f07c2479c1bc80250642104c13281df010e1ebc68591aa84831f8c0088eb51509075640381618cfa15444f082df12b1042e3c2855113ce272c4f08957170226645928161003e219422f85e5021615c2094cab100222a14144808903c6201c4f38877139627845eb8b81158e124434b82a7147a06e424d81cd20da1df40ea8cb514b604a2107c4911e860cca0f1c5bd0162124434b8ae88113100c044419f8a0e14240d841298672288a08eca6707fa168c53992dd14a63f5c64e8b0f11824f6463f4089956202240088ac7023a29ca00fc89307b6007c094411d94ce0ff437d8a97150a168c40289e11dea4f941d4835081d320ac225408988060e0c1fe801115622b1c37d8a97150a168c40289eb10f6277c60489e71352272c4f08b8113323bd453982890e0a193404480e914a6047455d817f0cfa2da430981e3147a0af40eb819b04de067a0f1c3fd0df62a5c54285a3100a279c4e589e11332184c4ef8c09135219f477a8b6914a60e0c4f5887b17ae2e04326882f0406083c139819f150229dc587888711b223d40f1862d1cd2417c7748a2300b601ec2ea836d2251083e15b901f076a066a0cfc92b1fae0f6a08ec3fd00222b1c37d8a850b4620144f5887b13be30244f389cb13c22e04539864d08961ff4120812b023a067c281862b032a26dc0d8872f00f6141c82b8fb5007228f41fd8a74823b0ff4093811d040a083a074c011051229cc5638ab101122a5c77a838307fa004456386fb150a168c40289df1812279c4e589e112ae2e04539864d08960b6c0958241033e18ac0ca89b70362438c045850d116e03a42f1424180222a1488983fc81130e0c1fe86fb152e2a142d1880513d621ec4ef8c0913ce21dc4e589e11dea1c144178f0d0482294c14a8abb0f0e19f41fe86fb152e2a142d1880513be302477a8f0d13d621ec4f08bd7170226640d1827314ee2a041ed888711ea18b408e8ee90f5e02249e8427387fa2a5c54285a3100a27ac43d89df181227845c089991dea3f8c7ce8273276e454a14ac77d07fa1bec38286c90d2e112c5f18a3d057a04743c881b91db90476098811d082509066048aff17ae2e041fe86fb0b46193414a8abb0cfa1e1c12087e31502047c4498a770251090660483fd0b463f8c80e82e90482083416d844a852b1c14364844b05b61e441ef8295211103be34b87fd03e603bc5c143dd856e1b647ed93d8833713440cd43db95d6224c58790e308c244d21d2c4eb19650e3e0c781e28513004414483fd14e62b045428ac71562299c398867f0df64f9420183a9066a455c655435789222fcc199ce9512610a263268011051215f41fe8ac1150a2b1c55886fb0e6219fc2018ef7100e0cd451e89e708c20a9c4e589a9157e2aec3db86d10f2a0cca19cc7450e8e16c41ab87e9198d0a9e24885bd1262096c31e8e9516ea48f45f98b1925be49ac153900907490cce95d85391292257a179c67f15f90a26008881907fa2b045428ac715622a5c201867f0df60cd46558fcd183109ce22f85a305ca072c685889704df04c47eb422b8c3e345a094c95b0251067e84790870e8e066e5b287bc8253438c094412b8aa2388a094c539238d0476316812b1dd1032634780c919820ab424e40bb904e20244f5887b13be302457f89e117ae0b7c16d8c131cfe404c788401180220ff203ec691226e359a008c0110c0e01f40cd925480fb00442aa8769033e181c8dd844517da0ccc74187ed0fe21a4c34a807d063620244ef8aff1ace066c41f827302520bcc1d183d720564b7c19c852e80fb0eac307826f13a2047202ec05d00fa02ea0e5c2e32755067e02b801081cb20ac07283dc83130f6c758402b80561e0c0e54161913a18c2063c1b3218d018637d880913ce26a44f082df185641fc2af84db0a8d00460308ab127ca))))) (q (q (q (ReplayFast.packedGroup 6 0x540228401145228f4094880b13c22f5c07489e514cd04a62d18377152d04760dc88270aa219fc40586e113c20b8c172899917021e8435b80651a1504362a587cf013e1f7408a87a5191904261b18f6481cb3d8c10f40bb8f42221a032c5512739007e1fe80150022007c032841701ca112c0338a73150a294c55d8ab10aa20b7c33e909f14ce20ac8de8959147a278408140678eb2212c84f869116da019c6af80bb1ac9039600a80650eb21e4c34b872700cf212c03392e280cb007c2be801101d24b749318065089629cc5428a531582299c55d834d0aa20b9c27e868513a6232c3f58a3d19ca10544f088ff123a077c08186a3075231f40728c6509a60e347bd8235021a229a081c011150a005455893610b3e16c42a58a231bb2005c2448c3f09710196074926325ba007c00a884b0022112c5398a8514a62b04533855100ca2ac43b4808680cb0d3433f841519ca01ec0e6849120b218f4028401f802a212c0328759003e427c3488b6d1abe35942258275017709fc5a7872b0ea2129200fc01500ca105c3ac884b0c9a004400f80bb13c2277c4f58b8117ae2bfc43d80e925ba28fc5398a8515623bd454b8a5320261c5402a85a321de0472074d09f002902ee40490030b3e053c2a5801702ba1f4a00fc01500ca105c00880bb003e27845eb8a7302d62ac453389e51479007e4258809003e042205dc6970f26133c6b24065802a105c032909f00222a1454b8a5315822aec342802480cb005403280898ed2212c043c68f25fe3882032c015002229cc5428ab1152e294c560867f069a427c012d263250a299a00fc54b0b3e053c00b8dd90972122c61f401587fa009400a8011003e0194043808908962a145148ac70aa229cc55d8a3d14ce4f948d186f5057a0ea44158f15233e27844f3806b00c61a243438bd71232272c463886501ca2c9426840898b7a2dd47738dd0810f019400f8025002a00441b591bb24c603245638a73150a2b0455d8a6727ca0ea48ce8fe10aa2288c2288a0880cb007c012801525ba01940438a3f0112294c55d893d1479022600a836b00c9021e348875f0b7a277424887fb03161e7469d8b7501d211c4252907280cb007c01280150022498c0328a3f082e29cc5428ac714a62b0455d8a670d0a467456f855101d501962de84910d1e2ba200fc025002a007c3488065010e4b3404490db201102261b5844b0ebe16f40448d650c1a371c3f7810281131a4458d83c908e2052400492f4803f04a45148015004a16f404480bb05e237440088a85158e2b0455d855115be1bd44f389a9003e2c32094c015004a16f404480bb05e23744008810b150a2b1c55d8a230aa21bd4663410b85e239b41fc821e81771ffc22890db26be1662044c417011200445428ac714a62b0455d8adf05be27841bf844a811300942de801503162dd42388b191636124434787fb054e0cbc154402588060ff400a801114e62a1454b8fef13c22f5c0448a67004a34ec0d48c7a804b02245338011150a2a5c7f789df1812279c4d489cb0b463bd45638a73004a0c643268ac124c6042c6268abb0d0a1bd4586919d16d222ac84882ed05de02ec43282b7057a408a085c08900222a1454b80250d92498c5608a671fde27ac43d89e710ee27845eb8ac714e60c649f28fe322e60ea43468c65062230840c48063045a218c4328a3d10fe236438082bd0026079a044c011150a2a5c7f789df1812279c4d489cb13c22f5c2d18ac714e6009400a86a30c9a20bc22580890e0a019455d80870dea2d7c3be88ab06d628f415e90cd1f6a134429c895d12be25dc0e58e350ea902265428ef5152e112c7f789df1812279c4d489cb13c2168c563864d158213c46268abb0dea274c4558b0d16be424404480bb9fde27ac43d89df1812279c4e589e11702168c26887bd033614e47eb895b02620a4c4494089831e0c6415b82bd071e23641728864804b105c1fe8015002200940448a73150a2a5c5298fef13c22f5c05aca67208634ea044c015004a1c14351864d002220bc2258065157629cc5428ac7152e294c37a8adf0b460b7c4f089e713be2e045eb89cb15fe302475a811f06f62d7c449895b136a021c3be908f074a1d5429c8266810f1a4489b8d6480cb0054348875f1c4234ec238846916360dac58c89d105e90096539864d0022009493192dd15822a145638ef5152e294c53385a31fde0b9c4f089e713be27ac8ce88cb22e62e0460989cb15fe302443d8fd7194a355c64e811f01160194434886510c6230c46c842d07ba43340f2402580222b045428ac7152e294c7f789e113ce277c4d48c09004a2afc55d86850dea339c12b8d950896209c16d901d041900960088a85152e3fbc4ef8c0913c2255c5eb85a314a63bd45638ac107061b24225882705b6304c16f907d1d6a39fc0328087004a130c31589b70bd2022c118402587be00940cc40879fde27845eb82df1d6a209c60989df18120b6c4f5887b15fe279c4e589af12ae2e042d193b50176404c045873509820d847ec870f0c563c1414387ba80cb1e0c7868391004b225c432894901163d842c4401587fa29cc00a808905120d940128a29054a288a012c535002b29cc144808903c6004440389e7135216f400a8a85156202d43ff8025157601945f28479010e03a62288594810f278433e8a671056) (q (ReplayFast.packedGroup 6 0x2a945398319000e00148dd880913c2279c4ef89e917022f5c4d48c091322022446480f5036211fc0738a3d0df248b486f8aeb112e072c71a8b0f1cde1f1a073c76909ee039c4208649064e15043eb82d109e903d640489df181223244f08bd7170202244f389a90706187c31480e7147a1be4916892b112e220c07a87e31c6a3b6466381d30356004c5ad40f59fc60b8c17282a31db232e41d98bc71a8503a654b800509e2035693193e523763f8a018c007000a1da401887f11dce1afc23580c588f6374a018c007000a1da406a80310ffe273c3f9869326be47bc61680f509460e043eb82d109d902a600f883f018900c63ff8dd1034e3b9c22a80a71759009603a8005000e00545398aa514a60d3481489e117022f5c0548089004a00c493180eb14cd00c62be8abb14a640a44ef8aff069a0b7c1bd89e7135227845eb803101d228f437c92d7127a38d466783e10f12225c76c88a917b6000404840e9803e1da41ce843f08ce20fc740847b08ba1fc46e940319576294c30f80e7147a1be496b8ccf0272145c01840259576294c552902913be2bfc1a682df06f630244f389a90ed22a5c06f88c9004a007c0748ebb036211fc86c9183030a0f5c07687f30d26128441f839e81db1fc46c48b1881d32aec529861f01ce28f40ec86f925ae160499640e78ed20e72054ca7314a60d3400380050ed21a3c710845908f611743e38dd301522a5a047c2911d9d01d60088a84800b0ff40038015002229cc5428aa5156216b4002841f2052328c03a400580222a1400a8aa50b5a2ac4560867f14e6001c4f08b8117ae0014413855112b246ec04480bb05be1004378807594a6011455d400593d226444f0899900222a1400a8aa50b5a2ac4560867f14e6001c3d580751cee46ec0028abb0de232543d0888f161e23f404780bb0fc204b451e80e7144603a451c8a5281d328f44f5887b13ce26a42d687ab04ae0b046418aeb0f12341c6ca847908fa171400b8b07027612d2073c9e9116627845eb8b811bd902ee4cc80bb0f422e0433f8a8901d1023e54289e1133216b44f489911cee1bc405d88a5192a1e8444589df1812279c4d48bd7170219fc3d58ef5152e3ba40d888c908fe2d640e5865912b2056c0b18c89025a0cac511878b147a294c047801724620db48208a1e800b00540088a8514e62a9403a80050b5a27a44c88099110900163648015237600445428a73154a16b44f4899100ea39dc4f08bd717022ac456080071dea2a5c71181b101ce1f8c1f68887128a03b40028485033e194a076c9e117ae0fb45c08af681cf2664558867f1f3a256483e82e514a601142008129147901d64f5887b13d222cc4f389a913c22f5c5c0899900222a1400a8aa50b5a2ac4560867f14e6001c3d580e715761bc464a810d105246ec04487a10176223c09688fd147a37b45118075152e28e452982570582320c44987890a262de203ac9e113321bc42d68b8117ae022405d88b70f42325444589e7135227ac33f862900ea03b43c586d5246222ac2c081dd202221a203ac9e91322277c6048629119221c4644896100e9043655880e715761bc44f08bd7170226640088a85002a2a942d68ac10cfe29cc8dd8a8901121e8405d80e99d2625641728d0b0ade0c1c92140e793c226645588ac1002a2a940088a8514e6001c3d5810d01ce01142008a29147a03a4096c5ad13c22e043f08e230fc627a44c889e710ee2f5c044831503720084445806917362584441821081cf00445428015154a16b455889e1170204343f08e230fc627a44c889e710ee2f5c53980070f56294c1a6812d01120fb4010888b12c2220c07386ff062a06e403482111735039e4f488b313c22f5c5c08ded01cd04b65398a53069a00445428015154a16b455889e1170204343f08e230fc6277c6048aff17ae2a5c7a2862701120fb44438b0f1126066484481db15ed03a633f873d01d1043630f8ac114e6001c00a8011021a0114514812d06964952096c045147a10044f08bd7170226645428aa50b5a2ac433f8ef512b202247ce82e502531e840dc8d0b2485043630f89e9116600445428015154a29cc08687fb092202642ce84e7144504360088a8515622b0433f8a5320fa2a5a01fc9570ada00fc79340e9836e1ad205dcc950175001e00a800681134f549ce406788f6117458d8ea2803f13fc23d8bb0802b0ff400f8015002202240338ab114e62a1408685a30b6204a40748a9714462aec533844b054a154441591bd14790436044801500ce2ac402a840300222a145398705003e1eac417880b13c22e045eb80e914ce4f941d48eb713ca30841f68a3d008a0a9455d8a971cfa0e94745410380d23e34908893680cf019c2254089803e00544258011150a040c3b480890b4616c40948a97021a288a044c011150a005442581030ed2112c2a8909f14ce498c5608a73003e100c9f283a901122aec342841b1196134c51e88ff00b613dc63e8c2103520db4363854b0f9e11a42ea801706920572044c0150112040e5608011150a29cc00a8ab10cfe04b455d81310b462a5c84f926314ce100c9f283a9029227840818a3d1e5e158c8de414997ae37f44ac413180222a145608ab1025a2aec074926314ce1bc433f840327ca4d844f0899917ae25645448c950f423adc64b412d956200445428a73003e) (ReplayFast.packedGroup 6 0x6c33e816314ce20ac01f80bd00c1058e3978005080a20bc1c18ff10352359c127823a82af1d7c00284f508ba055a0b0c00512fa0bc40a480fd09ea11bc123824b0072128424384fa82bb34ec0e284f482b711cc778415580d2055461c41578d22149422384be82ab06a450a8ef0829b1a440b24149800a0fbc6be413b80f607349054139813e04e41ad8fcb073104e62e28ae0826300141f7897d05e2371c07b84ec8047001409885b7016e359c246802302aa26fa098c00506ce16dc9cb821702a904b6178800507de371c6b3410184b61fec38e82051f2e458c21d83d481ff00141e2847b08ba2bec014824f059e19cc29540f58ff61a5c64c87f3092e0532075c697068103060028981158e03040028ab10c0e2a142d885a314462a5c07590311c964f9400b8e25147a2b0493187311e0103ae0028e250182181c54285b1144603ac51e8a5305be2ac45638ac10e623c04413844a81d7136400240d5813203fa060c00513020302062c373038103060028e25018a181c002884f01d62a145588ac10cfe040455d80f526c2030406a40f5853e0d7c07a8a2282032ac45638ac10cfe1bec3038a8501d60314002884f0202202c06a81298aa20436228893082030a7c1af8c11144503d60bc9227043d03ae5588ac715821cc437d8607150a105c40589e113322e040d082f31f9a0cda068c005080a20bc0318a1f062209a41df40c5800a38940628607000a213c5538a85152e3bd45588abb1582034406a9361053e0d7c26c8a2281ab2b1c00289e113be266454a8d0f14ce28f41b386ea81a32ac45638ac10e62294c06891d8818b181c00280d5152e3bd47128ac715621bec3038a85000a213c560867f0e6203a4405833f0dd6299c9f29263152a3e944cb8963018903a633f89e113be266454a8d0f14ce418451e40d5800a389406a40079016277c60482db13c22e04032812b15fe255c5eb82df12b22a24340804b03760c3c1898a1f075a21a400388b912a218ac14e40e78aa2372a06acac7082e181c5428ac1152e2ac439886fb101603464f0899917020684062cd1f05e502d64c080048153155c37040a38aa22e042b6856b1e1e255c41380a308b607d2051c8270aa22e044ab8f0f0ada21a462f88b9026902464328075804a00fe31291e70ca900964538aeb01220c5a00acc2b206a2562008cb0706261a941cd4005800a0ff2003cb811e1e00fa002c0150022016400a91bb00ea009400380050eb20044417880913c22e0454285510ad6116405191bb101227845c08a85154a046451185510ad60724031806513d22644539824913ce26a443b8bd713321c143d58ab100aa04ac7e6845f18fa299c054803f0fbe1f8c61183ed1d1500fe5c085510ad6117c7ce8bff007d02a65428aa523760724031861f0a7a188c1a58a39157606b451e408fa49a2a5a03ac3fd082e001403a8025000e00540088a85154a01642a88ecf13c22e040c9856a80eb00940038005002a004441783fd082e1c143d58a73150a2a945588a5300b210742a881c900aa0b7c4f0806b00c60d4468a8b030766118474588871cbe308a012c005000e0054012807501124954348876b018901d61fe8a73002200140128075002a2a145528a53016a2ccc0474025804a0ff203ac45d000a001c3ac8533163635340548075178a094c293925680eb2c6c03a83a081531d642998b1b09ea0f54127843b020100965398007000a009404487050f560054008882f150a2a94558805914ce01540548cd9157627844cc8b8117ae46ec92a93e507da3ad41d483111842018c9e88e8b1c4628e477a40a9a65e00ea044c7590a6611741788b1b074601d6127847b0051009600a801100b20092018ca430b5a291a012c005000e00540088a73150a2a945588a53069a40a44f08025157619f40188a6705ce03ac1d487e106a100c633e902913d226444f08bd7170226641a680550e0a1eac417838305be02248d78075203a2a2483f803127a23c1c74584e90332194c289851716f101d64788a81111d00c61a682df2052277c57f831f03be2c8c190837b098e27844cc8bd7235e2e04044867d13d22644459901d20fe4f447838e8b21d6229c6f6823c804b0014003801502d6495400280070eb21e4c34b847b07d500161fe8015002201640128007000a1da40088031150a2b04054855114ce27844ef8b810ad611647109299157500c60548075157600940088a85002a2a942a88ac114e600c41788383000e00143b489e113ce27a44f58b8117ae274c4d4899110f615b42b5824900b6116411b82e301aa46ec311853d0232288c18c808901a20f5c4958e6d068612ea068c411081e054c06840d592ae209c2a885e1007e13140e588b881a314f431180d1147a0ae41598ed881a3027c1be836d01a21b1a03ac02500222a142a8800700ea001201fc551170200fa018c0150022016456080a913c22e040128011150a294c2a8803115760b7c4e940318aa2001c0188004815346ec40440258022005402c8025158101d63b48e2108b246ec5c94025804a1a1403a8007000a46ec40489e117022aec3f280318ed2344c710402580ea00140038015004a29cc06a80a914ce46ec9f29255006220241d4843f13c23f8416581ef17ae288c63e836d1b0d035603a8a9701aa01d401280e915762a5c0088ef5002a))) (q (ReplayFast.packedGroup 6 0x740128a3d24aa27c41e289e71352499455d868f003e388436080ed08d213d44e881c305d5007e41e801e804b0014012801d0046001a00ec0250166006c5608a53082e001c35180c1158e00ac00e8a3d13e2279c4d4926500ae2aea015c82705be2a9454280590aa20724404806313c2277c4f48b811cfe304c4ac8aff181226444328261017a01d2012c01b1582294c00380c1154a2b1c5118f2313ce26a40128a3d24ca01e455d402581822a945118f2313ce26a44e589e117ae2e042d9801b14a6001c3518ac704060074542910700d230e413480791576313437a8d950a4206f446888d71d264e74447401d8036013c003401b882e001c56380c1000a1d7c348801d147a49544f8815713c22e0400d8a8500b215442b584591de23d4c4e884f3169e129c9e090808037030400e8a3d000e495400d8a53000a025c03e831b152e1df402b80c31575007600d80070d221d7c20b80c1000a05345428059003a008e9f184f4803b20244f08b810aa23e042b5401b800e294c0608aa5144616cc79189e117022f5c0aa814d1509001e0608aa5158e001455886fb000e00740118a8500b233644f08999004a2b043988d0f003628f409c8ef501d100965638ab10df603045528023150a33644f0895717ae266402c801d000e0014202882f004a28f401d80bf24aa06e4098897d20623dd406e8bf9152d00965638ab101822a940118a8500b20014003801d06d202cc202813901de2a5c77a8abb0df633644ef8c09119227844cc86130cfa2e04711911313d226444f389a91e1e3454104845f0c524afa011c01d000e2b1c558800500462b0433f87311dee08bc51e40239efa2b1c55886fb0182001400e8097063620144f4899113be302454b8007154a43fc03d802324aa0f141f782f123aa05249058d910ffa07f2011c0c1154a173c256815306e900760038ab101822a945638005144616cc79189e1133200740118ac10e62343c00d8a3d01d206fc77a402381822a945118f2313c22e0400e8a8502322f5c1af85b3000e2ac4002813124aa4f941b3810101de006a00ec0c1154a288c79189e91322279c4e589e113320d7c2d98007158e2ac40028561003a2b0419a87311a1e432c00d81b301d21fa4012401d81822a940038ab1158e04b492a93e51efa288c79189e91322277c60489e71352272c4f08bd713320d7c2d986fb000a080c011828d152e155c041921f21fe11e403d801d157619f48d78b6908fe01fa00ed1f70dda14041fb91ec800f2b1c55886fb0182294c20b81a505be27844f389df13d226645c089cb15fe26440038ac1066a1cc4179803f003a2a1402c80610036444c04c8a96803b02cc5588ac113321cc417981b308b21bec3d0867f135e255c5eb82df154a20bc2b0806d0b3e050c2bd801d00b63df45338099062239fc1d78abb00560f64065406d81663df411489990e620bcc0d982df1cfe137c2ab855f012100fe558800715822b1c37d80c1034a27844cc873105e606cc6878417066a27a44598bd71702294c16f8aa5144616cc01f8a85220e01849ce810f1e0e4212030c999192a1e845eb80bb10de2c0c414892301a100fe5118ab1000e2b0456386fb018206944f089990e620bcc0d98417066a343c4f4899113ce272c52982df154a1584012cf7d0b661bec73f828d09be157c2e34007958e2ac437d80c1034a279c43b89e117ae266452982df082e20bc03080b3004a2a140038a3d007606e418a89ef061e287c03581b4800f03045588061004a0164542800701661c1456386fb034a27a44c889df18122bfc4f389a913c22f5c5c0899914a60b7c20b8aa5000a10141b980ff14ce3adc00b806d152e3bd47a2832d1c462aec16480d701b21cbc3a390e3050638bc01f80391ac6016c0b688931b4201ec7c740d993be2bfc4f389cb032a2ab43dc40d784060ac46d690e104be2222036c01714ce3adc1b982df158e2ac437d8aa50b8a026455d801b235e177c3a290e3161e00fc02d8dd501ae054c03d93b50caa3e4432d403f97ea417c35881fe804b3df4003c0b3158e1bec06081a513ce21dc4f08bd71702266452982df082e20bc0038a3d007606e418a830f0222009454280590256287c0da40258182294c16f8007147a0c5420b8ac70df606944f08bd703720c3c088803b0166277c6048999154a0014202882f0ac2025c18d8a970a7a3dd42ab8f1f20fe3e7403686811ca1001e3828ac70df603040d289e91322277c57f89e117ae2e044cc8a5305be105c5528005080a20bc06c8a8500b201942a8835d00c6345401f80bd1606009454b800710563dd2012c0b30afa0264012894f157503660028373018206944f4899113be3024552809706362a5c29e90ff00f6173c00b80d902a61952030cac715621bec0d289e117ae294c511806101d628f41a2813281d701840608aa5144616cc5638ab10df606944ef8c0915fe27845eb8b811332294c16f841701fe299c64080eb150a441c0348cd1075a417c1cd810100361acc07a845f08c22a5c77a8f451e2104060348f8281eb1a5c08084910ff6115418e40eb9efa01865118ac715621bec06081a513d226444ef8c0915fe279c4e589e117ae2e0420b8a53154a425408c8a97150a018451e92550b6e03d43358aba80c32a5c0608aa50b660b7c5638ab10df6080c14680eb1576) (q (ReplayFast.packedGroup 6 0x294c685810b1f8a1ada025c03b00be17542a5801b0056012c51880171bb23d2c25c8487187d017e8dd80bf00a74db46ec817b05762cc2025c00715762a5c33e85a326c200964f08a89004900ee00d8005159a2aec51186f106be16c4018c007100a278454480250fca1f9c7de4025800e20144f08ba71f3e26645be9373110e3a4c83f82e51a164e6c86340238096201200dc3fd150a006c04c93b900360264015802500a62ac400380230f56202402889e113be00c45d38aff18123e7c6e18a9714e6294c7fb90050075014e3fe87930d2e1b8c245844e804b006c012809927710096011802500550146404804b80062782015c0051599008e01191ba804b001c40489e1174e088a011c417001202fa00dc3fd150a006c0578ab10046006c00384171582288c529867f05be04a4015402386ee006e00d83fc803f0f0c00f401b950a2ac400d8023082e053c511816b147a294c01290508077012c83e403190ae1e4c34b8a070a210096599834480472a14003841715622b0477a8a2314a619fc16f802a8037006c1fe8a85000e0094997814f237620244f08bd7174e2e040118dc314e62ac477a8a23076e040a011c00500462aba012d1bb029e01140054023800a053c51092f914e22edc0348c3a8037006c1fe401d81fa3ee4288401b80364cbc00c87930d2e215c3fe854b103a1b8c7bb9297020a1f4c05b848b03ee10846e4847700ee02840b884b90cba054200dc14f001202fc005c005159a2ac451e8ac10372179a004c85705aa07cc19d83671afe00fc36d8050800f002c002c005016a0022002c3fd000e0074002801b1c4a002200dc3fd004a008c5588a3d00362b0416f8023017e209c0298a848037008c05f8a851582209c37f8009023a16c4511909f003500ae2d880690d5d006e004800502f200ac00d80530b4628fc9ca8369012900ae37f800502f2047400dca4306d20f2a003c00518b2001a004c3fd000a001c62c80070056001c0028c5900b2001c00d802300124954002884d00cd0026004841700460014202882f1562294c51e8401150a2b0416f81b920a219fc4f089df13322f5c50b8a95192a3fc435a401b954a006c073831b000a002420b8023080a20bc29e8ab1152e294c51e8401150a414416f81b913c2277c90983511832017c4cc8b8117ae30242308f6b1faa3c7c1c18ff120aa38e200dc031154a001c004841700461004057801a80632a9400387ab0012105c011882f1462018438280630b5a00c453d8a2b044a29f416f803b20063bdc98881d9080e0c544f38d6909d621dc88181111d15018e0048417000e2a940308705004628c43d5882f101627844cc8b8117ae2ac45298a3d150a2aec16f8065025630348d78e8a80c3008c518801b95622b0451e801b1509014e2a881b90dfe19fc43e811c80130ff400e800500123164015404f8d0a024c62f870a80570184002884d0ed200ac0128023009e014a030c005109a008c5b681471721014e05f8ac1147a4f945428abb00b2154420d404f8ed200144268086805736a40024009800a0074426802b00a6013c1e283ef12fa0bc40a49031004a361498b843105a609646ce91fb024a0022029c01d000a060c027c02324a900ae002801d109a00ac02983c507de25f4178814902ea013c1b4904f1b0a0cf498b8431033a0b4c12c405380a600ac1fe802324c60c6c5588a9715820a7c51e93e5015100ae1fe8005003a3164015818300bf039c18d802315622a5c552829f150a28f42008a6727ca18840dc9051242620ac60c89e113be01ac03189570ace1a9c6048e7d00bd00ae00e802301124952011c005003a008c3b4884d05aa2fac7214023803a001417b8023152e008c1fe831b0056007402980610aae00144268ab1154a294c560853d05be209c33f88cf12765074157806e80c30014426802318b21d64552853d00de0d62015c02b0039014e012801c805700141b382d5000a21340158beb172100ae002884d184d008e002801d109a008c3b49303016a014c0158060804700740028c59003a00144268023055e014e09c806e8047008c015801d0502014c030872f17a6041c1fe8ab1150a288c55d835f0de24d8473e89e080c3001416a884d17d62e448588c3d022a0ab48384053800a0b544268beb01f5013e00283c502b100fe0b883f7086500ae00e800505aa21342488beb172200ac5a087db17e63112015c13f1d6604ba012c005109a138c3b884f48047007417b8004803f4f04218401d800e0ff200dc5ad0239001e06080070036007492a8161003a006c060925505e205244e88ac7017e28f44f889e1170200141e28701000e2a9400f8a8500b2154408c8d15144611641b4826305b21b140b98bb0803f007400d80c124aa0bc40a489d104662b1c05f8a3d13e2279c4d489e1135e255c002897d01ba0fbc3808007154a056c560882709e22aec62681e9161a1cbc0e681fb019e4b7c5fc8053067900760038005003e008c06080070036007c0028ac7154a09f455d86f5003a01645428cd313c22e045eb89e7139626a40b093e514ce288c0ae835f00d233447f08ac1189a498c75b919d0a4209a45868887030e3a4a00fcac7000a03045528007003609f455d86f5003a2a142a88cd3198e288c00b8139011d00760a6804e8037001c0608ac7000a294c20b801b1582) (ReplayFast.packedGroup 6 0x310a003c007009d00560038014804f001c17f4005800a009a070c00501c103e600384d681eb001c20640ef800a12a2076c007182503ae0038cec8157001c05540e9800e4dd206ec00716f903660038b4681af001c61540d5800a086a068c0071375033e00282c48197001c8b940c7800e1412061c00720f903060038c6c817b001c25e40bb800e501205ac00709c902c6003919c815f001c09a40a9800e3f8a053c00713f502960028fc88143001c45e4097800e2332047c0071195021e003895880e7001c2f0405f800e17a2026c00501f1012e002861c809300141e94045800e20ca021c0071071002e558800500be081c0098abb000a002c378880713c22e9c0308acc80170014003805f00260044015808f0de219f440389e113322e9c04b8aa5086a021c443800b02862a5c02189a30d6a20d40d980448087223c4e0888b0de2201c4ef8c0913ce26a44f0867d0f561584382804b000e25645b4804d0395002e3788087100e27845d384351e7e299c33e8999012e277c57f89e7135221dc0058043009228f40508a5307de1ffc178807318922b040e6878b2461028614b81e102fd012633e81b920d1010e003867d0de2201c4f0895913322e9c04b8435010e223c4e0892d11de222c4a088871e7e15840218e07087a118a021c0070cfa1bc440389e112b215f44508a6713be2bfc4f389a917ae26643d585610e0a090c0218a3d00e6294c05083d727820c7c9da850303be01243c68db310d10286378840501420fa418f93b503be012474788690076123c21b851481431c144a4867d0f5600b43c686d10886120a039c3ef0ffe20340538a3300e5002e16f800b14a616cc04fd0311445021e003874d19d9002e16f8a5307de0b74378880713ce26a443b867d1116223c58781cb138210dc9cc8a3d001606e483484370ffe1bc440389e71352021c575847d1ab62f940e6877d067a2b4493540878e0a1ffc3d58127005a28cc3c68ad102fe49ac81340438fd20c5404f804280e70d9c039939700721a7426a8347010e1c9204fc1b911223cb491f843d10c5017e015805f08522b1a02fc02b00be023c378880713c2020e5d38061884e29ca02fc05f00c2020c0084097800e1d3c41a82690d6902465eb90191b8204f203ac5b50ffe0bc41fa807480bf00ac04786f100be201a047c0131575021e39780a4810746fc6394061810e00ac0098011200627845d38bd7147a06e4030900313c2266455d8a3d03722f045638f3f14ce215c041408990ae28cc3e987d50a864c4a043c02b0026381455390031dee27849b38a348107462c302875d05a6020c1f293411465020e2a58c46802700140098acd08522ac203fc69721b501f6003874919d901d674a85948027001403e8aa515622b1c566801302d60f8c02fcac126ce2782009c007000a01f45588ac7159a004c0088561147a100492a81b91efe27844cc8ba71f3e10d47fb888b128235c402f807480fb004400985a480ef0a0c979407581f21cbc70286970f261c9c50387d505360b5a035c6970f261c9c2a587cf0fae0a848ad405f8e5e01ac70240458606327c4ac4013956200140098acd158e05ac7028045000a2b3455283e317523662022c04514a60b7c0b58ac10cfe004403a805f152d01d60028007159a05ac7028557227d017e2e4854b17ba096c02f835680272ac40028007002215845668a3d080206e47bf89e113322e9c6e18f9f1fee222c4a08d71000a2b3451e8f7f13c22e9c5eb81b9002601861868a728027001c0028acd147a3dfc4f0899926d22b04563872f174e3fdc7cf8dc3161e220444788fd110e279c43b8bd7037210146508013015e018491f8a97154a397c023406190ae152c78e918a80bf2d348b18b40803f05dc00f401180220ff201bc0070aa2005200dc005040d0046002801b040e2a14558801b0022001c0158ac7149a29ca018c0bf06be017c51140118036004401b8031156100de00d80110162105c05f835f144617540bc813904ba4cc400b82f9152e01ec02d854f0b4608645ab847908b212c429f85450072089c0148121006d00c6058802b006216c42d18a2300c22a5a008c06f00222ac2037c417017e0d7c3fe833b03e61a6c34c83291445004600d801100de00ac21480d480df0014008801b083210a40e74011800e006c40489e1174e0044015803103c6088a008c007003620244f08bd7174e2e04037802b00623e7c08b86fb002241f4548406f803620244f0802b00623cfc14586fb20c2298a00dc01b07f9015613c91f4804b0d9c02a40118fce004200dca851562006c01291bb082e02fc03782810712492a037c0070036009419f91bb082e02fc02a835f00562a9455d8a2300da1bc433e83891dea41fa036c00706020bf443c876e80ab0f1c19d4025950a2ac400d80250b5a2a92012c007101227845eb8ba7170200ac41990531c0a0154008802480ab1f9c012c055000e009440440118fca1a0c008406b8f260f3a008c6811c460042033c0070aca33ec213401b80360ff2032c007077a01ac25e4063877a01ac7cc405f813e3f2c10f401b80362a12025c5590ab60084443894310c6118c063401b80362ac201dc0f71b9214ca00dc01b253a006c01d804b0056017c030cabb0cfa001c40389e113322e9c79f8a8926e63e7c6e18a67110e3a4c4ac82df05ca)))) (q (q (ReplayFast.packedGroup 6 0x152c10a8ee700760fdc347876b268246e4169802901e20e7a01dc00d01fe001400f800f0066053c00e8059005500e63478035968200ea00fc85702f20da466b801f006a0fdc04d803f085e044c16981210416012200fc7fd0d1e2d0401c81d12256150c0fb84950fa64d745f889950225003e0068005001e18f4498400f81fe2d044ee400587fa0014007800d01fe0dbc0158a73152e01345424005801e007400680ff003e2aec0158a73076e00ac1b78a850aa2034466686f9144628f42de816f013a005c00280cd2686034a00fc00f157600ac53983b7003a003407f836f150a15445858ccd01a203044ff8a230df2240c51e801f01ca2b0452980cf0d0a0b7c033401f8b7a152c3488757180628cc8ee87250fae00e42918221096d003e030801d001a03fc55d801f152e003c2858a3d0df2155c2a5836f150a168c9098cc71016116451189df04264db4604822a801f2aec54b855710ae0dbc0078a8515821a140358a23072e331c4b186f9011e28f416f828f05aa294c8dc83ef14d901ae1b78a850a962a5c9b68055095e14a451e82130df21164909401f80c2007400680ff00d6215c041801f0032025404291b9084629e200fc5bd06de152c42b84b7019a12340778039059a007a042c85726da05e498b8e94810716f41b78857051e0b546bf80ef02ee470c00f406b82e2215c2a5863d0b7a19e2030c00d01fe0dbc00e8abb0056299c9f28a8507622b9c07c81a90d0a300c560405b8056299c5428a971e7e461202cca6714463e6c542404b829600aa00ec01d07f900ee3fe91e0803b03fc01d800d0096016c02c80fd08a600d407f801d0a961124226851117e20f54030801900d6085426e406185a207141c98d490d8d016e00e805901fa114c01a854b0baa1f142268b1917e211242888fb907f6016c1c984dd07a9016e13d827080b32d04347854b0402144200ec10d00b601640b8845307e603f400e815116320bc4056405b90ae05e402c844906e2144202cc857168211345f887d30faa15240a2405590ae0a3c8dc8352809700340158a671e7e27840258a971fde1694542404b80760434006403b80760ff2022c47108d246e49ac80fb01ee4bdc250403b808a00cc00680ff15762a14015803b14e6012c54b804d8b460302025ca73001a03fc228804b121a278440491d10212167c5118a3d0a963ce42268dd9002e294c5f8848d019a00a416881c50fae09540e682ab1c6242241e680fd07ae0292025c08300550116019800d01fe2aec542802b07fa299c79f890d13c200ec0a58a731fde04242ea8a97147a114479c8017089a294c06680291aae071416881cd1ed900ee01d844d17e100ee42b8c4f05a61442019c00d06de03fa007c757011100361fe800d001e00ec02d804700550036552802b0f5600ec0068059101227840018a84801b03fc007804d00aa014401d868f00b620244f08ba7001a2a145608ef5199610ac022873f060a09b41638086801b1fec60e800d278213bc01984550095016e925809905010156026925480a305044e88c00809b03fc007868f0f5600ec026880913c2277c4f48b81174e2bfc6048991150a05ac67b842b008a0d541dd82371582299c397873f20c207c4529805b00a2015202dcef5152e3d1407680cb1e210156070804b983a4f0401c80fd07aa0494279804a809b492c0c08280807703fc02b800f87fa003c01d802b00b2011e0608a728077011c00780ff0d461eac2028abb150a00ac5528a3d24aa016476786f901ba27844f389e901d603445c088771352264413683a7046e00ec5608167203248b41288b0f1d263a5c47c82c2808f0ff400780ff0d462aec542802b154a01647ab8ecf1dae030453389e113be27a45398b81174e26bc1aa8aff13220354215826d074e08dc01d8ac10d0a09448af9019124e253474980370aa63bd40238a5303be0c7c4e1813707d200bc3c58239016900ee3d58705211a13a427586530ad6187c2a8803a808f0fbc8188054807700ec1ea843b088e2c6428c400f87fa003c0238abb005629cc51e83b70df20342023c00f01fe013418d8809157600ac5528a97147a495437c83d115821a140b3804700b6018406f404793c22e9c0238d9880c3040c3f6805b88e63e1c73887f10d26109425089d1038e0f041d1404d801e03fc92a84730b6e0eac02d8a0f233231047c38cbf0fe2123427c8424801f013418d880913c22e9c00780610055013607f800f009a11cc2db817d17e207b474180290662088453c400f801e00aa02dc5bb03223104630400f81fe003c02d820308e60e2c4fe80bd063620244f089df13d22bfc60488b315762a945118ac1152e294c2978685010a132c16f8323010e032c0ef855b064902f61ca838b0b6e283c0be83ab23321a4c5f88f21258a07b42cc82bf00524f04247826b0955016e51f805b063606ba02dc5b7245e016a007c0ff06ce02f41f782f10202003c18d8473072a202421281c507722a945608a97070e040c3f686931a0a1284381410397da1dac5f880f726b1003e348875713fa13dc23684751ba6003c9ac410185e20fbc1b387ff20624e5c68290f9180a11b46e28bf107864c546c283a0817b299c17083b11e51016e792805b017903fe00583fc80eb01d41f7804f09264e6207dc3ef19c5028660f80a0809f0bc43ff880d07ea) (q (ReplayFast.packedGroup 6 0x6549e0807b0e5e49dc03b84530a35003e0bc82d9089246e2004c0090002004c0038a23152e4c1c4f08f3f14ce418403c40098002004c0628004800f001c19f8417017e000400288bf03e6004424c80b703f21fc45b14007800e00040c08012800f001c0068a2300122a12006c00100ae004a003c001021a0012000c02b1576006c0008417000a02fc1af8007001a027c54b8557001e007c558400f8dea19f43a1802713fe010c17e830901410036000835f017e105c002801f000a006c00084170062001c54b855714ce4f94558867d0e86023c266400780020d7c05f8417000a288c0af80050b4a0042000cabb000e00941c1800b0d46006c00284050dea2b7c4f089e713be2e9c5eb895713522bfc85d800d00fa10d401488871116005c4a68a970aae22ac0e580150162021c016803500021de452940018002222c0e5886f1146223c46b8b0f125228940de801d001e022c0178bf4806b000444581cb10de228c44788d7161e24a41c186a3080a080c0de801d001e0c4c542803d005e01c4505402f80823e3c1f44017801a0014012800700362a5c0148adf13c22e9c21a86f500fa42ec4ef8aff161e2c9400b8a53147a023496b401780362b7c4f0800b002e0012014c4050c9a002c1c18adf13c22e9c21a86f500fa42ec4ef8c0913ce26a44e5895706320bc41f78a970aae2c3c443888b1252239c4a68029147a00bc4558093039621a40588245005a0f9c01a862b15d60ad40eb8298806b155c37a803316be12042d586d70b1a04ec511403395d60ad40cd402d8aae00b431680e30992017a017c77d27fa2c94348862d1aee03d4127935080532b7c4f08ba7086a42ec37a807d0016222c587855713ce26a45eb86a30406005c45581cb002a0004007801f82be288a00bc0030efa4ff459286910c5a03d400f8a84801b006c56f89df15fe001c0128383080a005c51e8a97001a294c96b82df19d602346c9893c801b001c54b8017147a006c56f89e1174e42ec4f389a917021bd4012800b0d46001417883ef001a2a1421a80c70b4600844a18029012622ac583846522a500a63be93fd0d2235dc1278510802f001400d800b004a001c54b820315be27845d390bb13ce26a45eb8b810dea1a8c0068a85018e168c00b88ab01d20076447888b11ae072c0548689160e06f41894017a7fa00741cb400d8b4a0012003cabb000a009401480070afa0e0c00d84050dea2b7c03e89e113ce277c5d389a915fe42ec21a800d147a4b5c52981d9161e0b7c18f8929128e04dc1f48d93005e0e12006cadf13c22e9c21a90bb13be2bfc4f389a917ae1bd403e800b0d46080c52982df01ae0034511801704ee00ca006c2df161e1bd4006800e8067158410186a3016600cc1eb8a53111e21bc16f88d711460c7c02081df037a2fd2019c17906e64fbc8c54029957600142288025000e0e0c00d864d080a1bd456f89e113ce277c4f48ba713522bfc45990bb005228f452992d703b20b7c49e80d900f604dc6c98ccf01261b5c3438479018e008c2cb88871182167c2e0886302d20174511402980362b7c4f08ba72176277c57f89e713522f5c37a8005004a001c00586a30406294c16f80d9005200742d28a23150a30e40638023111e003411f402980064d22003c007157500262a88ccc800f009481880050016006c37a8adf13c2279c5d389a921760024014843500fa28f451180070ffe19a2003c9af0006313493b8ac10126001c17280908053001400d802500122b7c4f08ba721762f5c81885a5147a288c5428069018e10d479988871d263332011d0bb018e10d4587400995be27845d390bb13ce26a45c086f50ffe40c41f782f100164e6462483f500ea013c21b81cd1d2a2a142498b0d018e10d42ca859f1116072c00480230a3a0d3a012c01b1576063456f402386ce0fbc9cb804f0d26127c2498a1508ad007e2e4852c803b0dcc28f401786e605e400b401b80062b1a00bc12301b5003e447888b11ae06f491f8868801b077c6ca832301022c92004ced7006d001600d8003800a100c1fe80050006105c05f827d0049000e1fe8003000a0d7c05f91bb00a6288a001c3fd000a0d7c5118005082e00248dd800d07160c6c001802b15762a945428ef5158201b43428097011e27fc4b1842b061615b2001c0bf02f607ac16a9049002e4f8c1c5831b0f561a443ab802b15762a945428a971dea003c00e80030a7a25c44c68ebb1ece153403d84790a6203cc259400f952e00ac0f58f0314ce003c79f928b004614f44b886cb1ecd007602289fc801f10e4839802908764d7408d400d800a02fc1af91bb082e00441178a2280130ff400293ad000a105c8dd8389017d001600e800f00660024002802b07fa29cc54b8a8514a62c2c5d48be6800b002400280ff00f20074007803301ce00245298a85152e007c1c180ff000a1b24006805500a22b0401a861f26d900d601582df07fa168c031803512e2387c6de808b08f2152c1098459196602ec4b1868d12721104039403585be255c0438035174e03b485580a2806b1c1c03940098066003c0048035029e00ac02383fc806b007c004800501fe003401c87fd0d1e152c2ea821d0f8a00d404d83fb07fe1d8a01cc68f17c62b741b68d6b1bdd007e00780330033016c1fe400981fe00340028857003e00e40b880090032) (ReplayFast.packedGroup 3 0x1fc0644007800229ca002c3fd00060004015840315762b1c53986f5076e0342000c3fd005600040378007000a288c54b930713c22e040068396800b0014004800700062b1c54b8a3d0aae27c43808f5513c201f45c08ba712ae42ec21a802110de255445d800d150a168c7ef90171a061f1c057830501561324315850e800b00140bc800900062b1c51e87011eaa299c0078a5300062b1c0048a3d13e2278438080d905be2e9c85d89df15fe279c4e58f5514ce001c54b8001002600143268057150a008c08f801115d60a5c0194011800e2a5c54285a31dea000c5638009147a27c44ef8c090e0200140008503136e))) (q (ReplayFast.packedGroup 2 0x28f2004c00f001a00240028007000246ec0058039029e0302007c00d0012003a008c007076e00048dd80d0801f00048dd8018801300048dd800b001a003c00d87010022002451e4011947a00140008c110095003e00280012376002c347880713c23cfc86d8a66801b00048dd800b00ae0012004c0050006) (q (ReplayFast.packedGroup 1 0x1456380110e020edc5428a9714a6168c7f7819701860b7c05389e100ca2f5c05c9110800b002400091bb001600140c080788013000c008800905f6) (ReplayFast.packedGroup 0 0xff401580012376000c0038009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h63 h64 h90 h100 h105 h110 h116 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3050 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u67 67),Z3877,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1585 u127 127),(R u110 Z2363 110)⟩,⟨⟨Z480,Z3352,Z480,Z480⟩,⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1272 26),(R u110 (R u70 Z1951 70) 110),Z2665⟩,⟨⟨(R Z790 u72 72),Z3739,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1427 u90 90),Z2188,Z2809⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z3110 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z989,Z4030,Z989,Z989⟩,Z1623,Z2383⟩,⟨⟨Z512,Z3415,Z512,Z512⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1829 100),Z2537⟩,⟨⟨(R u70 Z676 70),Z3601,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1345 u59 59),(R u71 Z1994 71),Z2742⟩,⟨⟨(R u65 Z834 65),Z3783,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),Z2224,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u110 Z3204 110),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z4064,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z553,Z3470,Z553,Z553⟩,⟨(R Z1186 u8 8),(R (R Z4161 u63 63) u127 127),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1860,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3635,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1376 26),(R u100 Z2043 100),Z2762⟩,⟨⟨Z875,Z3824,Z875,Z875⟩,Z1509,Z2256,Z2887⟩⟩,⟨⟨⟨Z428,Z3317,Z428,Z428⟩,⟨(R u6 Z1060 6),Z4085,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2466⟩,⟨⟨Z590,Z3512,Z590,Z590⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1909 6),Z2639⟩,⟨⟨Z755,Z3696,Z755,Z755⟩,Z1392,Z2117,Z2785⟩,⟨⟨Z916,Z3859,Z916,Z916⟩,Z1540,(R Z2297 u46 46),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4015,Z963,Z963⟩,Z1590,(R u110 Z2368 110)⟩,⟨⟨Z487,Z3373,Z487,Z487⟩,⟨(R u7 Z1116 7),Z4124,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1774 100),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3570,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1280 26),(R u7 Z1967 7),Z2712⟩,⟨⟨(R u1 Z800 1),Z3757,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1434,(R Z2194 u59 59),Z2818⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z3123 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z999 u116 116),Z4035,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1628,Z2389⟩,⟨⟨(R Z521 u67 67),Z3425,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1836 100),Z2548⟩,⟨⟨(R u7 Z688 7),Z3608,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1350,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z845,Z3789,Z845,Z845⟩,(R u26 Z1482 26),Z2230,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3303,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4070,Z1034,Z1034⟩,Z1661,(R Z2433 u127 127)⟩,⟨⟨Z563,Z3475,Z563,Z563⟩,⟨Z1194,Z4165,Z1194,Z1194⟩,(R Z1875 u5 5),Z2594⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1380,Z2051,Z2767⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3828,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1517,(R u100 Z2260 100),Z2894⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3321,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u6 Z1074 6),Z4091,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1722 100),Z2471⟩,⟨⟨(R Z601 u5 5),Z3519,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1231 57),(R u6 Z1921 6),(R Z2644 u116 116)⟩,⟨⟨(R Z763 u8 8),Z3712,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1407,Z2132,Z2790⟩,⟨⟨Z925,Z3863,Z925,Z925⟩,(R Z1558 u63 63),Z2302,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3088,Z141,Z141⟩,⟨Z977,Z4021,Z977,Z977⟩,(R Z1610 u64 64),(R u110 Z2374 110)⟩,⟨⟨(R Z496 u3 3),Z3380,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1124 7),Z4128,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1780 100),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z650 6),Z3577,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u26 Z1292 26) u58 58),(R u7 Z1974 7),Z2724⟩,⟨⟨(R u1 Z811 1),Z3762,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1453,Z2203,(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3167,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1003 u116 116),Z4041,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1637,(R Z2407 u63 63)⟩,⟨⟨(R Z526 u67 67),Z3434,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1163,(R (R Z4152 u63 63) u127 127),Z1163,Z1163⟩,(R u100 Z1847 100),Z2560⟩,⟨⟨(R u7 Z697 7),Z3614,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1356,Z2011,Z2754⟩,⟨⟨Z852,Z3805,Z852,Z852⟩,(R u26 Z1488 26),Z2239,Z2865⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3307,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z4075,Z1041,Z1041⟩,(R u65 Z1679 65),Z2453⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,Z1202,Z1886,(R Z2615 u59 59)⟩,⟨⟨Z735,Z3665,Z735,Z735⟩,Z1384,(R u57 Z2070 57),Z2776⟩,⟨⟨Z900,Z3833,Z900,Z900⟩,Z1531,Z2265,Z2905⟩⟩,⟨⟨⟨Z451,Z3328,Z451,Z451⟩,⟨(R u70 Z1086 70),Z4100,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1731 100),(R u110 Z2475 110)⟩,⟨⟨Z609,Z3531,Z609,Z609⟩,(R u121 Z1255 121),(R u70 Z1938 70),Z2649⟩,⟨⟨Z775,Z3718,Z775,Z775⟩,Z1411,(R (R Z2142 u46 46) u58 58),Z2794⟩,⟨⟨Z931,Z3867,Z931,Z931⟩,Z1562,(R (R Z2328 u105 105) u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z3101 u122 122),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4026,Z982,Z982⟩,Z1618,(R u110 Z2379 110)⟩,⟨⟨Z504,Z3386,Z504,Z504⟩,⟨Z1132,Z4135,Z1132,Z1132⟩,Z1789,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z667 70),Z3591,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1322,Z1979,Z2730⟩,⟨⟨(R u65 Z826 65),Z3776,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R Z2219 u105 105),Z2838⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3183 u46 46) u58 58),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1017,Z4045,Z1017,Z1017⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨Z548,Z3445,Z548,Z548⟩,⟨Z1174,Z4156,Z1174,Z1174⟩,(R (R u100 Z1851 100) u116 116),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3620,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1372,(R (R Z2033 u8 8) u36 36),Z2758⟩,⟨⟨(R u26 Z860 26),Z3816,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1496,Z2252,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R Z417 u105 105),(R Z3311 u127 127),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1053 u69 69),Z4080,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,(R Z2460 u64 64)⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,(R Z1212 u72 72),Z1895,(R Z2620 u59 59)⟩,⟨⟨Z746,Z3682,Z746,Z746⟩,(R u26 Z1388 26),(R u57 Z2078 57),Z2781⟩,⟨⟨Z907,Z3840,Z907,Z907⟩,Z1535,(R u100 Z2269 100),Z2909⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3337,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2486⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,(R u121 Z1261 121),(R u110 (R u70 Z1946 70) 110),Z2656⟩,⟨⟨Z784,Z3724,Z784,Z784⟩,Z1421,(R u110 Z2161 110),Z2804⟩,⟨⟨Z942,Z3873,Z942,Z942⟩,Z1571,(R u110 Z2359 110),(R u121 Z3029 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3878,Z951,Z951⟩,(R Z1586 u127 127),(R u110 Z2365 110)⟩,⟨⟨Z481,Z3353,Z481,Z481⟩,⟨(R u70 Z1103 70),Z4121,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1768 u3 3) u36 36),(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1274 26),Z1958,(R Z2673 u36 36)⟩,⟨⟨(R Z791 u72 72),Z3750,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1428,(R Z2191 u59 59),Z2810⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3111 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z991,(R (R Z4031 u63 63) u127 127),Z991,Z991⟩,Z1624,Z2384⟩,⟨⟨Z513,Z3417,Z513,Z513⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1830 100),Z2541⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3602,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1346 u59 59),(R u71 Z1997 71),Z2745⟩,⟨⟨(R u65 Z835 65),Z3784,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),Z2226,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3206 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1028 u5 5),Z4066,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1655 1),(R Z2429 u127 127)⟩,⟨⟨Z555,Z3471,Z555,Z555⟩,⟨(R Z1187 u8 8),Z4162,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1866,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1377 26),Z2045,Z2764⟩,⟨⟨Z878,Z3825,Z878,Z878⟩,Z1510,(R u100 Z2257 100),Z2888⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3318,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1715 u2 2) u36 36),Z2468⟩,⟨⟨Z593,Z3514,Z593,Z593⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1912 6),(R Z2641 u116 116)⟩,⟨⟨Z758,Z3707,Z758,Z758⟩,Z1393,Z2119,Z2786⟩,⟨⟨(R Z919 u3 3),Z3860,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1545,(R Z2298 u46 46),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3076 u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z4017,Z973,Z973⟩,Z1595,(R u110 Z2369 110)⟩,⟨⟨Z490,Z3375,Z490,Z490⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1775 100),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3572,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1281 26),(R u7 Z1968 7),Z2721⟩,⟨⟨(R u1 Z802 1),Z3758,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1437,(R Z2195 u59 59),Z2819⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3124 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1000 u116 116),Z4037,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1634,Z2393⟩,⟨⟨(R Z522 u67 67),Z3427,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1840 100),Z2551⟩,⟨⟨(R u7 Z691 7),Z3610,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1351,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨(R u26 Z847 26),Z3791,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1485,Z2233,Z2859⟩⟩,⟨⟨⟨Z391,Z3304,Z391,Z391⟩,⟨Z1035,Z4072,Z1035,Z1035⟩,(R u65 Z1670 65),(R Z2434 u127 127)⟩,⟨⟨Z567,Z3477,Z567,Z567⟩,⟨Z1196,(R (R Z4166 u63 63) u127 127),Z1196,Z1196⟩,(R Z1876 u5 5),Z2597⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1381,(R u100 Z2054 100),Z2768⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3829,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1522,Z2261,Z2899⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3323,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u6 Z1076 6),Z4092,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R u110 Z2472 110)⟩,⟨⟨(R Z602 u5 5),Z3521,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1232 57),(R u6 Z1924 6),(R Z2645 u116 116)⟩,⟨⟨Z769,Z3713,Z769,Z769⟩,Z1408,(R (R Z2138 u46 46) u58 58),Z2791⟩,⟨⟨Z926,Z3864,Z926,Z926⟩,(R Z1559 u63 63),(R u110 Z2304 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3097,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z978,Z4022,Z978,Z978⟩,(R Z1612 u64 64),(R u110 Z2376 110)⟩,⟨⟨(R Z500 u3 3),Z3382,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,(R u121 Z2522 121)⟩,⟨⟨(R Z656 u46 46),Z3578,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R u26 Z1293 26) u58 58),(R u7 Z1976 7),Z2725⟩,⟨⟨Z814,Z3763,Z814,Z814⟩,Z1456,Z2214,Z2833⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1638,(R Z2408 u63 63)⟩,⟨⟨Z527,Z3437,Z527,Z527⟩,⟨Z1168,Z4153,Z1168,Z1168⟩,(R (R u100 Z1848 100) u116 116),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3615,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1369,Z2013,Z2755⟩,⟨⟨(R u26 Z854 26),Z3806,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u26 Z1492 26),Z2242,Z2871⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3308,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,(R (R Z4076 u63 63) u127 127),Z1045,Z1045⟩,(R u65 Z1682 65),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z575,Z3489,Z575,Z575⟩,Z1204,Z1889,(R Z2616 u59 59)⟩,⟨⟨Z739,Z3666,Z739,Z739⟩,Z1385,(R u57 Z2072 57),Z2777⟩,⟨⟨Z902,Z3835,Z902,Z902⟩,(R Z1532 u90 90),(R u100 Z2266 100),(R Z2906 u116 116)⟩⟩,⟨⟨⟨Z460,Z3331,Z460,Z460⟩,⟨(R u70 Z1089 70),(R (R Z4101 u63 63) u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1733 100),(R u110 Z2476 110)⟩,⟨⟨Z612,Z3539,Z612,Z612⟩,(R u121 Z1257 121),(R u110 (R u70 Z1940 70) 110),Z2651⟩,⟨⟨Z777,Z3719,Z777,Z777⟩,Z1418,(R (R Z2143 u46 46) u58 58),Z2796⟩,⟨⟨Z933,Z3868,Z933,Z933⟩,Z1563,(R u110 Z2356 110),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3102 u116 116) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z983,Z4027,Z983,Z983⟩,Z1619,(R u110 Z2380 110)⟩,⟨⟨Z506,Z3388,Z506,Z506⟩,⟨(R u71 Z1139 71),(R (R Z4139 u63 63) u127 127),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1798 u67 67),(R u121 Z2529 121)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3593,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1336,(R u71 Z1988 71),Z2733⟩,⟨⟨(R u65 Z828 65),Z3778,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,(R Z2220 u105 105),Z2839⟩⟩,⟨⟨⟨Z368,(R (R (R Z3184 u46 46) u58 58) u64 64),Z368,Z368⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨Z550,Z3446,Z550,Z550⟩,⟨Z1178,(R (R Z4157 u63 63) u127 127),Z1178,Z1178⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3627,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1373,(R (R Z2034 u8 8) u36 36),Z2759⟩,⟨⟨(R u26 Z863 26),Z3817,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u26 Z1499 26),Z2253,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z421,(R Z3313 u127 127),Z421,Z421⟩,⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z579,Z3508,Z579,Z579⟩,(R Z1213 u72 72),(R Z1900 u69 69),Z2632⟩,⟨⟨Z749,Z3689,Z749,Z749⟩,(R u26 Z1389 26),(R u57 Z2080 57),Z2782⟩,⟨⟨Z909,Z3841,Z909,Z909⟩,Z1536,Z2276,(R Z2910 u116 116)⟩⟩,⟨⟨⟨Z474,Z3339,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1757,Z2488⟩,⟨⟨Z619,Z3547,Z619,Z619⟩,(R Z1263 u90 90),(R u70 Z1947 70),Z2658⟩,⟨⟨(R Z786 u72 72),Z3733,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1422 u90 90),(R (R Z2167 u105 105) u122 122),Z2805⟩,⟨⟨(R Z945 u67 67),Z3874,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1572,(R u110 Z2360 110),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z3879,Z952,Z952⟩,Z1587,(R u110 Z2366 110)⟩,⟨⟨Z484,Z3357,Z484,Z484⟩,⟨Z1105,(R (R Z4122 u63 63) u127 127),Z1105,Z1105⟩,(R (R Z1769 u3 3) u36 36),(R u57 Z2499 57)⟩,⟨⟨(R Z631 u69 69),Z3568,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1275 26),(R u7 Z1962 7),Z2700⟩,⟨⟨Z792,Z3754,Z792,Z792⟩,Z1431,Z2192,Z2812⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3112 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4033,Z994,Z994⟩,Z1625,Z2386⟩,⟨⟨Z516,Z3422,Z516,Z516⟩,⟨(R u71 Z1150 71),(R (R Z4146 u63 63) u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1832 100),Z2545⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3603,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1347 u59 59),(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3786,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),Z2227,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3301,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1029 u5 5),Z4067,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u1 Z1656 1),(R Z2431 u127 127)⟩,⟨⟨Z556,Z3472,Z556,Z556⟩,⟨Z1190,Z4163,Z1190,Z1190⟩,Z1869,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1378 26),(R u100 Z2048 100),Z2765⟩,⟨⟨Z884,Z3826,Z884,Z884⟩,Z1511,(R u100 Z2258 100),Z2889⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3319,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1716 u2 2) u36 36),Z2469⟩,⟨⟨Z596,Z3515,Z596,Z596⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1915 6),(R Z2642 u116 116)⟩,⟨⟨(R Z760 u8 8),Z3708,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1394,Z2121,Z2787⟩,⟨⟨(R Z921 u3 3),Z3861,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1546,(R Z2299 u46 46),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3078 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z4018,Z975,Z975⟩,Z1601,(R u110 Z2371 110)⟩,⟨⟨Z493,Z3376,Z493,Z493⟩,⟨(R u7 Z1120 7),Z4126,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1777 100),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z644 6),Z3574,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1286 26),(R u7 Z1971 7),Z2722⟩,⟨⟨(R u1 Z804 1),Z3759,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1450,(R Z2196 u59 59),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3129 u63 63),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1001 u116 116),Z4038,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1635,Z2395⟩,⟨⟨(R Z524 u67 67),Z3432,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1843 100),Z2554⟩,⟨⟨(R u7 Z694 7),Z3611,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1353,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z849,Z3799,Z849,Z849⟩,(R u26 Z1486 26),Z2235,Z2862⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4073,Z1037,Z1037⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨Z569,Z3479,Z569,Z569⟩,⟨Z1198,(R (R Z4167 u63 63) u127 127),Z1198,Z1198⟩,Z1879,Z2604⟩,⟨⟨(R u71 Z730 71),Z3661,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1382,(R Z2061 u72 72),Z2770⟩,⟨⟨Z898,Z3830,Z898,Z898⟩,Z1523,(R u100 Z2263 100),Z2900⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3325,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R u110 Z2473 110)⟩,⟨⟨(R Z604 u5 5),Z3522,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1234 57),(R Z1926 u46 46),Z2646⟩,⟨⟨Z771,Z3715,Z771,Z771⟩,Z1409,(R (R Z2140 u46 46) u58 58),Z2792⟩,⟨⟨Z928,Z3865,Z928,Z928⟩,(R Z1560 u63 63),(R u110 Z2306 110),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R Z3099 u116 116) u122 122),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z979,Z4024,Z979,Z979⟩,(R Z1613 u64 64),(R u110 Z2377 110)⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u7 Z1129 7),Z4130,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z661 70),Z3579,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u26 Z1294 26) u58 58),(R u7 Z1977 7),Z2726⟩,⟨⟨(R u65 Z821 65),Z3764,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R Z2217 u105 105),Z2835⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3180 u58 58) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1639,Z2409⟩,⟨⟨Z528,Z3439,Z528,Z528⟩,⟨Z1170,Z4154,Z1170,Z1170⟩,(R (R u100 Z1849 100) u116 116),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3616,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1370,Z2019,Z2756⟩,⟨⟨(R u26 Z856 26),Z3810,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1493 26),Z2250,Z2875⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3309,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z4077,Z1048,Z1048⟩,(R u65 Z1685 65),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,Z1207,Z1890,(R Z2618 u59 59)⟩,⟨⟨Z743,Z3670,Z743,Z743⟩,(R u26 Z1386 26),(R u57 Z2074 57),Z2778⟩,⟨⟨Z903,Z3837,Z903,Z903⟩,(R Z1533 u90 90),(R u100 Z2267 100),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3333,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R u110 Z2477 110)⟩,⟨⟨Z613,Z3540,Z613,Z613⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2652⟩,⟨⟨Z778,Z3721,Z778,Z778⟩,Z1419,(R u110 Z2154 110),Z2797⟩,⟨⟨Z937,Z3871,Z937,Z937⟩,Z1565,(R u110 Z2357 110),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R Z3103 u116 116),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z4028,Z985,Z985⟩,Z1620,(R u110 Z2381 110)⟩,⟨⟨Z507,Z3390,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1826 100),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3596,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1339,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u65 Z830 65),Z3780,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R Z2222 u105 105),Z2844⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u110 Z3198 110),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,(R (R Z4047 u63 63) u127 127),Z1022,Z1022⟩,(R u1 Z1649 1),Z2415⟩,⟨⟨Z551,Z3456,Z551,Z551⟩,⟨Z1181,Z4158,Z1181,Z1181⟩,Z1857,Z2586⟩,⟨⟨(R u71 Z714 71),Z3629,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1374,(R u100 Z2038 100),Z2760⟩,⟨⟨(R Z868 u2 2),Z3818,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u26 Z1500 26),(R u100 Z2254 100),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u26 Z424 26),(R Z3314 u127 127),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R Z1055 u69 69),Z4082,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,(R u110 Z2462 110)⟩,⟨⟨Z580,Z3509,Z580,Z580⟩,Z1216,(R Z1901 u69 69),Z2637⟩,⟨⟨Z751,Z3690,Z751,Z751⟩,(R u26 Z1390 26),(R u57 Z2081 57),Z2783⟩,⟨⟨Z911,Z3854,Z911,Z911⟩,Z1537,Z2289,(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z477,Z3341,Z477,Z477⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1758,(R u57 Z2490 57)⟩,⟨⟨Z622,Z3550,Z622,Z622⟩,(R u26 Z1270 26),(R u110 (R u70 Z1949 70) 110),Z2660⟩,⟨⟨(R Z787 u72 72),Z3735,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1424 u90 90),Z2170,Z2806⟩,⟨⟨(R Z947 u67 67),Z3875,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1582 u127 127),(R u110 Z2361 110),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z956,Z3881,Z956,Z956⟩,Z1589,(R u110 Z2367 110)⟩,⟨⟨Z486,Z3372,Z486,Z486⟩,⟨(R u7 Z1113 7),Z4123,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1773 100),(R u57 Z2502 57)⟩,⟨⟨Z633,Z3569,Z633,Z633⟩,(R u26 Z1277 26),(R u7 Z1965 7),Z2706⟩,⟨⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1432,(R Z2193 u59 59),Z2813⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3122 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4034,Z998,Z998⟩,Z1626,Z2387⟩,⟨⟨Z519,Z3424,Z519,Z519⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1834 100),Z2547⟩,⟨⟨Z686,Z3606,Z686,Z686⟩,Z1349,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨Z840,Z3787,Z840,Z840⟩,Z1481,Z2229,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3302,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4069,Z1032,Z1032⟩,(R u1 Z1659 1),(R Z2432 u127 127)⟩,⟨⟨Z561,Z3473,Z561,Z561⟩,⟨Z1193,(R (R Z4164 u63 63) u127 127),Z1193,Z1193⟩,(R Z1874 u5 5),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u26 Z1379 26),(R u100 Z2049 100),Z2766⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3827,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1516,Z2259,Z2893⟩⟩,⟨⟨⟨Z434,Z3320,Z434,Z434⟩,⟨(R u6 Z1073 6),(R (R Z4089 u63 63) u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1721 100),Z2470⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,(R u57 Z1229 57),(R u6 Z1918 6),(R Z2643 u116 116)⟩,⟨⟨(R Z761 u8 8),Z3710,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1406,Z2126,Z2788⟩,⟨⟨(R Z924 u3 3),Z3862,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1557 u63 63),(R Z2301 u46 46),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3085,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z976,Z4019,Z976,Z976⟩,(R Z1609 u64 64),(R u110 Z2372 110)⟩,⟨⟨(R Z495 u3 3),Z3378,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1122 7),Z4127,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1778 100),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z647 6),Z3575,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u26 Z1291 26) u58 58),(R u7 Z1973 7),Z2723⟩,⟨⟨(R u1 Z806 1),Z3760,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1451,Z2201,(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3158,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1002 u116 116),Z4040,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1636,(R Z2406 u63 63)⟩,⟨⟨(R Z525 u67 67),Z3433,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R (R u100 Z1846 100) u116 116),Z2557⟩,⟨⟨(R u7 Z695 7),Z3613,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1354,Z2005,Z2753⟩,⟨⟨(R u26 Z850 26),Z3803,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u26 Z1487 26),Z2236,Z2863⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4074,Z1039,Z1039⟩,(R u65 Z1676 65),Z2444⟩,⟨⟨Z570,Z3483,Z570,Z570⟩,Z1200,Z1880,Z2613⟩,⟨⟨(R u71 Z732 71),Z3663,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1383,(R u57 Z2067 57),Z2771⟩,⟨⟨Z899,Z3831,Z899,Z899⟩,(R Z1528 u90 90),(R u100 Z2264 100),Z2901⟩⟩,⟨⟨⟨Z448,Z3327,Z448,Z448⟩,⟨Z1079,Z4099,Z1079,Z1079⟩,(R u100 Z1730 100),(R u110 Z2474 110)⟩,⟨⟨Z607,Z3524,Z607,Z607⟩,(R u57 Z1235 57),(R u70 Z1935 70),Z2648⟩,⟨⟨Z772,Z3716,Z772,Z772⟩,Z1410,(R Z2141 u58 58),Z2793⟩,⟨⟨Z929,Z3866,Z929,Z929⟩,Z1561,(R u110 Z2311 110),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R Z3100 u116 116) u122 122),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z980,Z4025,Z980,Z980⟩,Z1617,(R u110 Z2378 110)⟩,⟨⟨Z503,Z3385,Z503,Z503⟩,⟨(R u7 Z1130 7),(R (R Z4131 u63 63) u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z664 70),Z3589,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u26 Z1295 26) u58 58),(R u7 Z1978 7),Z2729⟩,⟨⟨(R u65 Z824 65),Z3775,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R Z2218 u105 105),Z2836⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1015,Z4044,Z1015,Z1015⟩,Z1640,Z2410⟩,⟨⟨Z538,Z3441,Z538,Z538⟩,⟨Z1172,Z4155,Z1172,Z1172⟩,(R (R u100 Z1850 100) u116 116),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3619,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1371,Z2025,Z2757⟩,⟨⟨Z858,Z3811,Z858,Z858⟩,(R u26 Z1494 26),(R u100 Z2251 100),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3310,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1687 u105 105),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,(R Z1210 u72 72),Z1892,(R Z2619 u59 59)⟩,⟨⟨Z745,Z3677,Z745,Z745⟩,(R u26 Z1387 26),(R u57 Z2076 57),Z2780⟩,⟨⟨Z905,Z3839,Z905,Z905⟩,Z1534,Z2268,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3335,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u70 Z1093 70),Z4114,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1744 u66 66),Z2481⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,(R u121 Z1260 121),(R u70 Z1944 70),Z2654⟩,⟨⟨Z781,Z3722,Z781,Z781⟩,Z1420,(R u110 Z2156 110),Z2803⟩,⟨⟨Z939,Z3872,Z939,Z939⟩,Z1566,(R u110 Z2358 110),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z3104 u116 116) u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4029,Z988,Z988⟩,Z1622,Z2382⟩,⟨⟨Z510,Z3410,Z510,Z510⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1827 100),(R u121 Z2532 121)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3598,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1344 u59 59),(R u71 Z1993 71),Z2738⟩,⟨⟨(R u65 Z832 65),Z3782,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),Z2223,Z2845⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u110 Z3200 110),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z4063,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨Z552,Z3469,Z552,Z552⟩,⟨(R Z1184 u8 8),Z4160,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1858,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3632,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1375,(R u100 Z2042 100),Z2761⟩,⟨⟨Z872,Z3823,Z872,Z872⟩,Z1505,Z2255,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z425,(R Z3315 u127 127),Z425,Z425⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,Z1701,(R u110 Z2464 110)⟩,⟨⟨Z586,Z3510,Z586,Z586⟩,(R u57 (R u26 Z1220 26) 57),Z1905,Z2638⟩,⟨⟨Z752,Z3691,Z752,Z752⟩,(R u26 Z1391 26),(R u57 Z2083 57),Z2784⟩,⟨⟨Z913,Z3858,Z913,Z913⟩,Z1539,Z2294,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z478,Z3351,Z478,Z478⟩,⟨(R u70 Z1100 70),Z4119,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,(R u57 Z2493 57)⟩,⟨⟨Z625,Z3563,Z625,Z625⟩,(R u26 Z1271 26),(R u70 Z1950 70),Z2662⟩,⟨⟨(R Z789 u72 72),Z3737,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1425 u90 90),Z2179,Z2807⟩,⟨⟨(R Z949 u67 67),Z3876,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1583 u127 127),(R u110 Z2362 110),(R u121 Z3041 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
