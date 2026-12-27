import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 810733705035423890) (lf 3408153) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 135805324288167)) (node (node (lf 2214830101) (lf 3375433) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 14497259716) (lf 59930565189709)) (node (node (lf 12013854883) (lf 3424627) (lf 12013854883) (lf 12013854883)) (lf 11732696719070832476190) (lf 8389353557) (lf 15906709713))) (node (node (node (lf 368669) (lf 141304359002337) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 2064508) (lf 129205167038635) (lf 129205167038635)) (lf 1035945575865450695) (lf 7181459491)) (node (node (lf 13745439023113) (lf 3309863) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 139653681234026) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 66527500754985)) (node (node (lf 2080595991) (lf 3424597) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 1108007568621101254) (lf 139104127639725)) (node (node (lf 95119098552483) (lf 3416479) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 53332690034767) (lf 679987))) (node (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 123158724870216) (lf 7315267629) (lf 7315267629)) (lf 114912455598217) (lf 59930430971973)) (node (node (lf 119307280490633) (lf 3195187) (lf 119307280490633) (lf 119307280490633)) (lf 11363464596172608782372) (lf 16040845519) (lf 128108608430249)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 123709622493385) (lf 69826438291503)) (node (node (lf 56627600613411) (lf 109961363914776) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 105785658228184424664121374) (lf 25233924152))) (node (node (node (lf 46732801122323) (lf 3326221) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 6107603027) (lf 13355938164705535475786)) (node (node (lf 123156108116120) (lf 3506535) (lf 123156108116120) (lf 123156108116120)) (lf 139100906021021) (lf 6107586635) (lf 140203773485263)) (node (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (lf 117111747322053) (lf 140202699579551) (lf 1121531562716496056)))) (node (node (node (node (lf 1335443) (lf 141304358756543) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118210990497987) (lf 1153045214564843680)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 135805189808295)) (node (node (lf 10805813403) (lf 3490121) (lf 10805813403) (lf 10805813403)) (lf 136351858458792) (lf 14295793812) (lf 68726792429645)) (node (node (lf 8338730055520019054755) (lf 3252619) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139650796044462) (lf 8389402709) (lf 17248886993))) (node (node (node (lf 1679517) (lf 17249050873) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 12101532526851584983048) (lf 15369789635)) (node (node (lf 10330320810210796666888) (lf 3195179) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840787) (lf 6375989319) (lf 57731139051561)) (node (node (lf 6375596055) (lf 3408215) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 9076798002144061472918) (lf 16980484301)) (node (node (lf 125905692565667) (lf 3539325) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 69825498701911) (lf 1859763))) (node (node (node (lf 3422740499) (lf 3482023) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 136352864600136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107668971721) (lf 13134568226422340206660)) (node (node (lf 7969714099905612644488) (lf 3473717) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608667668) (lf 53331750395977) (lf 136904835899593)) (node (node (lf 53328528793625) (lf 3260771) (lf 53328528793625) (lf 53328528793625)) (lf 4094074925) (lf 119311307448473) (lf 16040943847)) (node (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 123710025195679) (lf 141303956299993))) (node (node (node (lf 10182836931263069331474) (lf 3260687) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 1062975421309026468)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 5839151171) (lf 13355938164155175485482)) (node (node (lf 3422855203) (lf 3457387) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913260) (lf 12765570287405265141786) (lf 9372022478413690945710)) (node (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 954875284611965122) (lf 9371954918371161129118) (lf 208915598770236)))) (node (node (node (node (lf 1122313) (lf 140203773386943) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1736788) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703017) (lf 138553766936676) (lf 3288703017) (lf 3288703017)) (lf 15906480331) (lf 9076843046387410583718)) (node (node (lf 12684894365) (lf 3293515) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 1540282755446358038) (lf 15906726117)) (node (node (lf 29140078338083) (lf 3449251) (lf 29140078338083) (lf 29140078338083)) (lf 4228358177) (lf 8389304397) (lf 1153052362330144976))) (node (node (node (lf 647199) (lf 1157564759124410592) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 126456320278586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502125765) (lf 15504007331)) (node (node (lf 10330428900450345582600) (lf 3326251) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148170899) (lf 14027448519) (lf 136904835916005)) (node (node (lf 12819112095) (lf 3539287) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 136903762043093) (lf 9298226494919463764140)) (node (node (lf 125906229469349) (lf 3441023) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 52232909938767) (lf 16712130775))) (node (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 119860995244116) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 13134568226422339960868)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996995749) (lf 14027448521) (lf 16712016041)) (node (node (lf 6509830169) (lf 3424613) (lf 6509830169) (lf 6509830169)) (lf 8389107741) (lf 136904298930329) (lf 17114718439)) (node (node (lf 95668787273890) (lf 136349643374616) (lf 95668787273890) (lf 95668787273890)) (lf 11953868503918762827842) (lf 140202833862863) (lf 136905775325369))) (node (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 61029808365639)) (node (node (lf 120409073868947) (lf 3490115) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 102157552558725185994768402) (lf 129207851638955)) (node (node (lf 3422904355) (lf 3309933) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 122060489179290) (lf 16040960177)) (node (node (lf 101716705222823) (lf 139649252048936) (lf 101716705222823) (lf 101716705222823)) (lf 1026937276964864197) (lf 6510338129) (lf 16980476092)))) (node (node (node (node (lf 110512261243017) (lf 1153061708313116862) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 1867876) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 7181492323)) (node (node (lf 86871620378770) (lf 3178789) (lf 86871620378770) (lf 86871620378770)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 1062963875027697860) (lf 66527500755045)) (node (node (lf 2214846491) (lf 3342673) (lf 2214846491) (lf 2214846491)) (lf 11584834534455803985946) (lf 122610110881991) (lf 139104127639781)) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969646010416) (lf 12839492371139302883356) (lf 1153052362061512880))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 139650460008506) (lf 3020251173) (lf 3020251173)) (lf 114912455614601) (lf 1876069)) (node (node (lf 119307280507017) (lf 3244337) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 14966972619) (lf 15638257865)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 123709622509721) (lf 61030076833839)) (node (node (lf 1026919682362613922) (lf 92369177608216) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15235342531) (lf 69825364451359) (lf 1144050661371723990))) (node (node (node (lf 12013756563) (lf 3195149) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 125909316706469)) (node (node (lf 50031738707987) (lf 3162431) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 15101206733) (lf 1925227)) (node (node (lf 123705863938201) (lf 3359079) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 9150593986187843141784) (lf 17114718383)) (node (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 122610245099679) (lf 136904835801273))) (node (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (lf 1053962173398212802) (lf 13208364209916567142438)) (node (node (lf 2214830107) (lf 3342661) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 46734814781461) (lf 1062978719843958954)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 6510305357) (lf 17248936145)) (node (node (lf 128105521160357) (lf 116560312827956) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 123710025179345) (lf 210015244632158))))) (node (node (node (node (node (lf 548883) (lf 141304358953183) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12027664488512367419458) (lf 1153045214564909264)) (node (node (lf 954848893111279762) (lf 3424537) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 128108608413863)) (node (node (lf 270365) (lf 3408201) (lf 270365) (lf 270365)) (lf 136901614280857) (lf 118761551593620) (lf 59930565189677)) (node (node (lf 15235080355) (lf 3473779) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 8389353549) (lf 15906709681))) (node (node (node (lf 630829) (lf 17249067257) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 2080894) (lf 102816082649251) (lf 102816082649251)) (lf 1035945575865442498) (lf 106993846205060452603936802)) (node (node (lf 18143619768329) (lf 3408169) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 57731273269289)) (node (node (lf 4228112411) (lf 3473749) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 999917878962077846) (lf 16980484325)) (node (node (lf 99517145063587) (lf 3441021) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 69825498701915) (lf 203416228479026))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 125357748158536) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 59930430971941)) (node (node (lf 119309428007061) (lf 3375413) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 16712016101)) (node (node (lf 1318945) (lf 3473761) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 136904298930389) (lf 13503516619794991923246)) (node (node (lf 56628003282983) (lf 116558433779736) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 123710025195735) (lf 206716307046456))) (node (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 123159664394326) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 5704933443) (lf 13355938164705535475754)) (node (node (lf 1335331) (lf 3178857) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 6107586587) (lf 140203773485231)) (node (node (lf 89464347826477860678582308) (lf 119858042454056) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840344261) (lf 9371954918371161194702) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 140204310388959) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 9445746397715736690848)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 893005) (lf 9076870068535266394310)) (node (node (lf 10537361557) (lf 3539273) (lf 10537361557) (lf 10537361557)) (lf 136351858458776) (lf 1761367) (lf 68726792429613)) (node (node (lf 1351717) (lf 3375481) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 6510256157) (lf 17248886961))) (node (node (node (lf 1679533) (lf 141304224751841) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532530700077023240) (lf 15369789603)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11289668610479358230546) (lf 7449731143) (lf 66527500509225)) (node (node (lf 6375858207) (lf 3424599) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 1108007568553853078) (lf 16980484269)) (node (node (lf 125906229436579) (lf 3359103) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 53332690001951) (lf 16510632114))) (node (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447603) (lf 1513254010252525640) (lf 136904835899561)) (node (node (lf 6509830175) (lf 3309923) (lf 6509830175) (lf 6509830175)) (lf 4094074909) (lf 136903762026649) (lf 17114718443)) (node (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 55530505183301) (lf 123710025162959) (lf 141303956299961))) (node (node (node (lf 10182981046451145187346) (lf 3293455) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3154468903) (lf 136353804124246) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 5839151123) (lf 130307900137643)) (node (node (lf 6644080675) (lf 3539307) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913244) (lf 122610245001371) (lf 16040960233)) (node (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 1026932878649893058) (lf 9371954918370892693662) (lf 17181941996)))) (node (node (node (node (lf 40134926082057) (lf 1153061708850118878) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 1753174) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 1369121227842879528) (lf 139653278580836) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14027432133) (lf 9076870068535266164902)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 1540278906820018198) (lf 16980484331)) (node (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (lf 4228325409) (lf 8389304349) (lf 1153052362330144944))) (node (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 128655343566906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147973) (lf 15772442819)) (node (node (lf 88520954929301) (lf 3457325) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 14966989007) (lf 128108608659657)) (node (node (lf 14966595743) (lf 3391835) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 119311441764505) (lf 1957999)) (node (node (lf 125906229502117) (lf 3473791) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 69825364451415) (lf 17114783975))) (node (node (node (lf 12013707411) (lf 3211529) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 128108474425541)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (lf 103915996995733) (lf 15101206735) (lf 15638012073)) (node (node (lf 10625756950164884652056) (lf 3457381) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570810925) (lf 136903761928345) (lf 16040911055)) (node (node (lf 126455112851618) (lf 138548666662936) (lf 126455112851618) (lf 126455112851618)) (lf 11953940565911115702338) (lf 140202833862815) (lf 141303956185305))) (node (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 13208364209916567371846)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 1744981) (lf 1071986469458690250)) (node (node (lf 6644129827) (lf 3342701) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 14698496154) (lf 17248936169)) (node (node (lf 101716168335497) (lf 1474612) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 6510338081) (lf 140754468831420)))) (node (node (node (node (lf 11275534473) (lf 1148553160883421374) (lf 11275534473) (lf 11275534473)) (node (lf 129204361732267) (lf 1884262) (lf 129204361732267) (lf 129204361732267)) (lf 963883583378350274) (lf 6913024067)) (node (node (lf 117658348617879) (lf 3227941) (lf 117658348617879) (lf 117658348617879)) (node (lf 11879686313) (lf 139653412798566) (lf 11879686313) (lf 11879686313)) (lf 1695823) (lf 57731273498697)) (node (node (lf 2214846487) (lf 3277139) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 135804653084887) (lf 130307900350669)) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969646010400) (lf 12839492374437837766684) (lf 1153051262549885104))) (node (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (lf 128107668906183) (lf 57731139264549)) (node (node (lf 119309428007063) (lf 3260721) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 16040714443) (lf 15638257833)) (node (node (lf 12819095703) (lf 3342685) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 136903762043081) (lf 69826438324303)) (node (node (lf 1026919682631049378) (lf 98966247473176) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15235375299) (lf 69825364418639) (lf 2039929))) (node (node (node (lf 801725406134829203) (lf 3244301) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 15101206729) (lf 61030211084331)) (node (node (lf 88521290514584) (lf 3408231) (lf 88521290514584) (lf 88521290514584)) (lf 103916399665309) (lf 9150593986187708924056) (lf 140203773485287)) (node (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 140202699612367) (lf 1153058410315186392))) (node (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 138553095848026) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 5704818709) (lf 1071985919098699946)) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 8389402715) (lf 17248936113)) (node (node (lf 128104447385737) (lf 117659824472116) (lf 128104447385737) (lf 128104447385737)) (lf 56630151028807) (lf 141302345490649) (lf 210015244632126))))) (node (node (node (node (node (lf 548899) (lf 141304358953151) (lf 548899) (lf 548899)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027736546106405347394) (lf 1013431976446263456)) (node (node (lf 954862087519248530) (lf 3490073) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (lf 663629) (lf 135805726941383)) (node (node (lf 237589) (lf 3424585) (lf 237589) (lf 237589)) (lf 136901614182553) (lf 14497259668) (lf 68726792478797)) (node (node (lf 12013887651) (lf 3506547) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 8389353501) (lf 17248919761))) (node (node (node (lf 147339658756124) (lf 141304358969569) (lf 147339658756124) (lf 147339658756124)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 15504023779)) (node (node (lf 18143619751945) (lf 3457321) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 139654620758136) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 66527500738633)) (node (node (lf 6375596059) (lf 3490133) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 1108007568621101206) (lf 15906676941)) (node (node (lf 125905424130211) (lf 3473789) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 53332690034719) (lf 2023651))) (node (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 126457259802696) (lf 7315234853) (lf 7315234853)) (lf 119310502109321) (lf 57731139018789)) (node (node (lf 101715631349897) (lf 3391797) (lf 101715631349897) (lf 101715631349897)) (lf 11363446580124630417428) (lf 1712209) (lf 15638241481)) (node (node (lf 2214846493) (lf 3490145) (lf 2214846493) (lf 2214846493)) (lf 68723570860085) (lf 123709622493337) (lf 13503584176538449985582)) (node (node (lf 1324083581899038754) (lf 117657945423896) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 55530505150531) (lf 123710025195727) (lf 206716307046456))) (node (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 102814874558611) (lf 3473729) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 5704933395) (lf 13355938164705535279146)) (node (node (lf 2617548835) (lf 3359083) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 52232909905947) (lf 140203773452495)) (node (node (lf 89464347826477860678582280) (lf 123156577386536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377215173) (lf 8265145767599913156766) (lf 2072701)))) (node (node (node (node (lf 1597603) (lf 140204310388927) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1523770) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 1153045214162190496)) (node (node (lf 1252017190694215698) (lf 3277083) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 9076870068535266394278)) (node (node (lf 12684861595) (lf 3162443) (lf 12684861595) (lf 12684861595)) (lf 136351858360472) (lf 52232641470535) (lf 13429720636300764741676)) (node (node (lf 29139809902627) (lf 3408249) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196232862) (lf 8389402701) (lf 15638077617))) (node (node (node (lf 13691617436) (lf 17249050849) (lf 13691617436) (lf 13691617436)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532530700077006856) (lf 15772475619)) (node (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550840499) (lf 7449862223) (lf 13282196222757367775272)) (node (node (lf 10805829787) (lf 3473751) (lf 10805829787) (lf 10805829787)) (lf 7010609527555859234970) (lf 123709622509781) (lf 139104127590605)) (node (node (lf 99517413531813) (lf 3383707) (lf 99517413531813) (lf 99517413531813)) (lf 6644359235) (lf 69825498701903) (lf 17114800375))) (node (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 13134550210374361710628)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740197) (lf 1513262256791076940) (lf 128108474212521)) (node (node (lf 2214830105) (lf 3375461) (lf 2214830105) (lf 2214830105)) (lf 8389107765) (lf 136904298930377) (lf 16040943823)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 140202833862871) (lf 136905775456473))) (node (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 138552827412566) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 1892455)) (node (node (lf 120407194820755) (lf 3391811) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 6107586627) (lf 131407411962059)) (node (node (lf 2886000675) (lf 3178861) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 14899962058) (lf 17248936173)) (node (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276696404162) (lf 9371950412022486253726) (lf 140754468831420)))) (node (node (node (node (lf 145138219417609) (lf 1153061708850118846) (lf 145138219417609) (lf 145138219417609)) (node (lf 10994520702001000833058) (lf 1785946) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 118208171548823) (lf 3424547) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 128658296356966) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 846764701413228692) (lf 3178833) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455804051498) (lf 1540282755446259734) (lf 15906726093)) (node (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 12839366270349736509468) (lf 1071986469257216176))) (node (node (node (lf 148439304618014) (lf 3187075) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 110514274869385) (lf 15772442787)) (node (node (lf 101715094462613) (lf 3178801) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 16040730831) (lf 128108608659625)) (node (node (lf 10671579287) (lf 3178845) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 123709622509769) (lf 69826438324327)) (node (node (lf 810742502202319010) (lf 3506559) (lf 810742502202319010) (lf 810742502202319010)) (lf 15235326147) (lf 52232909938719) (lf 17114783959))) (node (node (node (lf 10403111059) (lf 3227913) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 128108474425509)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 123705863954589) (lf 3506533) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810909) (lf 9150593986187843240136) (lf 16040911023)) (node (node (lf 126455515512999) (lf 139648178307096) (lf 126455515512999) (lf 126455515512999)) (lf 112713432342723) (lf 122610245099727) (lf 141303956185273))) (node (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 13208364209916567371814)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 5704933445) (lf 1071986469458690218)) (node (node (lf 87650737709102135901454371) (lf 3162479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 122060489179290) (lf 16040927441)) (node (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 6510223393) (lf 2089087)))) (node (node (node (node (lf 13423018121) (lf 141304359002361) (lf 13423018121) (lf 13423018121)) (node (lf 102815948431523) (lf 1917034) (lf 102815948431523) (lf 102815948431523)) (lf 1035941177416278210) (lf 6913024035)) (node (node (lf 117658348609682) (lf 3309861) (lf 117658348609682) (lf 117658348609682)) (node (lf 97318457409704) (lf 136355146301546) (lf 97318457409704) (lf 97318457409704)) (lf 5436465223) (lf 57731273498665)) (node (node (lf 4228128799) (lf 3375445) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 122609976533143) (lf 130307900350637)) (node (node (lf 10773132750418941878306) (lf 3375485) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1441185969377509408) (lf 1826911) (lf 811091))) (node (node (node (lf 13825851550) (lf 3260675) (lf 13825851550) (lf 13825851550)) (node (lf 3288703013) (lf 117661166649416) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 59930162520101)) (node (node (lf 119307817394325) (lf 3309873) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 14966972615) (lf 136904835915977)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 119311441666201) (lf 69826438324271)) (node (node (lf 1026919682631073957) (lf 1245208) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1017924579749298371) (lf 69825364418591) (lf 25233924200))) (node (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 138552693194836) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 1008921229322191048) (lf 59930565173291)) (node (node (lf 123156108132508) (lf 3424615) (lf 123156108132508) (lf 123156108132508)) (lf 139100906021045) (lf 1794139) (lf 131407411994831)) (node (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 140202699612319) (lf 1153058410315186360))) (node (node (node (lf 117110136316053) (lf 3277079) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 128108608643239)) (node (node (lf 4093878299) (lf 3227975) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 1531270608053633044) (lf 1941613)) (node (node (lf 15235063971) (lf 3359091) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 6510305309) (lf 16040730801)) (node (node (lf 101716705222793) (lf 119858847760436) (lf 101716705222793) (lf 101716705222793)) (lf 56630687899719) (lf 141302345490641) (lf 210015244501054))))) (node (node (node (node (node (lf 141841429446674) (lf 141304358887647) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 113812943986883) (lf 1153045214564909216)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (lf 630853) (lf 131407143297191)) (node (node (lf 499741) (lf 3457353) (lf 499741) (lf 499741)) (lf 101716906541208) (lf 118761551593620) (lf 68726792478765)) (node (node (lf 15235113123) (lf 3539315) (lf 15235113123) (lf 15235113123)) (lf 105015844126878) (lf 6510256205) (lf 17248919729))) (node (node (node (lf 1417373) (lf 17249067233) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (lf 12101532530700077023300) (lf 15772459235)) (node (node (lf 84626873552489231146975240) (lf 3162411) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840803) (lf 139654889193596) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 66527500738601)) (node (node (lf 4228112407) (lf 3359063) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 1108004270018969750) (lf 15906676909)) (node (node (lf 99517413499043) (lf 3506557) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 53332690001999) (lf 2023603))) (node (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 128656283091016) (lf 7315365933) (lf 7315365933)) (lf 128106595131529) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 53331750412361) (lf 15638241449)) (node (node (lf 2214846489) (lf 3514795) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 136903762026697) (lf 13503584176538181550126)) (node (node (lf 1324114368627269666) (lf 119856968712216) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 55531042021443) (lf 140202833862875) (lf 141303956300009))) (node (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 120407060603027) (lf 3506497) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 6107619411) (lf 13355929156955920744490)) (node (node (lf 2885984291) (lf 3391851) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 52232909840411) (lf 140203773452463)) (node (node (lf 89464347826477860678565896) (lf 125355600674856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377247941) (lf 9371954918371161194654) (lf 8389500989)))) (node (node (node (node (lf 13020446866) (lf 140204310257855) (lf 13020446866) (lf 13020446866)) (node (lf 58827831877675) (lf 1638472) (lf 58827831877675) (lf 58827831877675)) (lf 127007486189767) (lf 1859683)) (node (node (lf 1252047977422446610) (lf 3178785) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 3288719401) (lf 136354743648356) (lf 3288719401) (lf 3288719401)) (lf 13758980293) (lf 8781695141208057757862)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1540282755446358086) (lf 13429788191944845393964)) (node (node (lf 55528088969251) (lf 3424633) (lf 55528088969251) (lf 55528088969251)) (lf 139650795946142) (lf 8389402653) (lf 17248690353))) (node (node (node (lf 385055) (lf 17249018081) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455614661) (lf 15504007363)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12148170915) (lf 14027448523) (lf 15638257893)) (node (node (lf 10805829783) (lf 3490135) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 119311441764553) (lf 139104127590573)) (node (node (lf 125905692598437) (lf 3408255) (lf 125905692598437) (lf 125905692598437)) (lf 97322144410151951708749891) (lf 69825498701855) (lf 16712130791))) (node (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3359035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973740181) (lf 14027448525) (lf 16712016073)) (node (node (lf 6509830173) (lf 3391845) (lf 6509830173) (lf 6509830173)) (lf 8389107757) (lf 123709622395033) (lf 16040943791)) (node (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 123710025162911) (lf 136905775456441))) (node (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 61029942616163)) (node (node (lf 120409073901723) (lf 3457347) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 6107586579) (lf 131407411765419)) (node (node (lf 3422871587) (lf 3195245) (lf 3422871587) (lf 3422871587)) (lf 1135011022027194524) (lf 14899962010) (lf 16040960209)) (node (node (lf 128104447402149) (lf 138549740404776) (lf 128104447402149) (lf 128104447402149)) (lf 1026937276964839618) (lf 1843297) (lf 17181941948)))) (node (node (node (node (lf 145140366901257) (lf 1153061708849987774) (lf 145140366901257) (lf 145140366901257)) (node (lf 10994736874783114616866) (lf 1835104) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 118208171532435) (lf 3457315) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 15906480325) (lf 1908841)) (node (node (lf 1302559) (lf 3211601) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 12617996332616565440534) (lf 15906726061)) (node (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 12839492374438240419868) (lf 1153052362329948336))) (node (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 138550948364346) (lf 3288703019) (lf 3288703019)) (lf 119311039013063) (lf 8634112179769926238370)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (lf 837768498751226002) (lf 13893198023) (lf 16712016103)) (node (node (lf 12819095707) (lf 3195229) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 136904298930391) (lf 61030076833871)) (node (node (lf 1026915284316102818) (lf 3539327) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13624729795) (lf 69825364451407) (lf 16577781975))) (node (node (node (lf 12013723795) (lf 3178765) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 130307497681093)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 14027432137) (lf 9150634525732254580904)) (node (node (lf 123705863954585) (lf 3539301) (lf 123705863954585) (lf 123705863954585)) (lf 95509714816837451367415836) (lf 9150562459341049888920) (lf 17114718415)) (node (node (lf 126455515504802) (lf 98967321215016) (lf 126455515504802) (lf 126455515504802)) (lf 117111478853827) (lf 140202699612375) (lf 141303956054201))) (node (node (node (lf 117110136283283) (lf 3293461) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 1053962173398221003) (lf 13208337187768711561254)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 5704933397) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 6510305365) (lf 16040927409)) (node (node (lf 101716705222821) (lf 109963242962996) (lf 101716705222821) (lf 101716705222821)) (lf 56629748359235) (lf 1585320401457250336) (lf 69826438225983)))) (node (node (node (node (lf 13423149193) (lf 17249067261) (lf 13423149193) (lf 13423149193)) (node (lf 129204227498147) (lf 2031736) (lf 129204227498147) (lf 129204227498147)) (lf 1035945575462789314) (lf 7181459523)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 138554169589866) (lf 1466419) (lf 1466419)) (lf 6376005711) (lf 66527500755017)) (node (node (lf 6375612447) (lf 3391829) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 135804653068439) (lf 139104127639757)) (node (node (lf 10773348923201055662114) (lf 3391869) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1441184869865881632) (lf 53332690034775) (lf 811059))) (node (node (node (lf 1204243) (lf 3293443) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 55531981545509)) (node (node (lf 101715094446217) (lf 3162419) (lf 101715094446217) (lf 101715094446217)) (lf 33538661720085) (lf 16040714439) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 136903762043033) (lf 69826438291535)) (node (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 105784551419033653416149022) (lf 206716307046456))) (node (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 139652204838996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 87421711769747) (lf 3375425) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 5839167571) (lf 61030076801067)) (node (node (lf 123156108132504) (lf 3457383) (lf 123156108132504) (lf 123156108132504)) (lf 139100906021037) (lf 6376087579) (lf 131407411994799)) (node (node (lf 57727649128487) (lf 116559507521576) (lf 57727649128487) (lf 57727649128487)) (lf 125908377182403) (lf 140202699579599) (lf 1153058410315055288))) (node (node (node (lf 117110136348821) (lf 3375385) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 135805726957799)) (node (node (lf 237595) (lf 3342663) (lf 237595) (lf 237595)) (lf 101716973658265) (lf 119311307415701) (lf 68726792478821)) (node (node (lf 11476983971) (lf 3391859) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 6107603021) (lf 17248919785)) (node (node (lf 128105521225897) (lf 123157382692916) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 123710025113761) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ae49489a112fd32a60cc82c8994b0bf46524ca7980a262a652c6ab0f85212e425892e99471ccc3394ca18d4a30ac5994c9f86021f7264ec1490bed326e4c687c2993330ac3254c979602192a55bc7a3156e1f0a64ac2fb0f81324e42282c891d318dc3d5484d909a23a2648c7350ce5323e2d487f895732ae44a84c8d8d321ef2645c7350ce932261e58648990f0f0c1fa8428990b13a44194c838b3a15b2640c82d0fd531fe41687f298fb1bfc3f44c7b8b1631e627184e515a131de3098701079e192263ac6b710521f72639c8290fd5211e42389b10ff52b6e0a68063015520de4cd883691632b6c01a48439162116c421891289031ba4371848108b531c637f8ac2909f213c4c587bc98df018c16148a580ca2292636c2ef05420cec1604c6b8d821a2a42bc857004931a617a87c098cf1a941e6864898cb0f34615864898c709bc10a483592461922419c835106531861fe850e98bf268c4c7c847131e1f0262ec0650585316e01a874310d624f44bc4c5988b211545684c5796ce192a486c99912190dae1d9848f07dd0da61b5802706d131563088613152e1d2454e4bdb89b22f6a629c4950926198a628c755189f073c3464c4d962211ca60cc4191831312e3db800d082e31263458c478d221d540e84c4594fe14dc5324c439886290429b8a3c988714ec2a68a6298831d543cc4c3f8c4a199a61ec2f11877004c0584c39986e291435489e8986f1a6c34e89dc986b153c3054c33881e1a2a618c4db0c1930be35c868c985b0bbc3e04c2b96021ef2614c4db089d309e14c8798984b1e6c611c27d0f2130864c687bc983f26c460ecbb30f79306e4bd890698331d4c3454c178d761a3260ac91f1319212e3df884b1329304e18187de9823213c493850e981f2d7c4ce4c0d8e962c52605c84f13562f42604c5a917a2301e5a4850e925726444954c05935a249a601cb351299236e434897711b530063888bff8f4a2ff60d886c70cc92b2e1b2836315952fee1fe867297f3189c3d54bf783621b1c31387110cc92f1624f8bc497eb24fc436c035108621b25f9c345062d2fc64ac89ad12012fbe3d486f497db05440584beb8f4213f25f4c3b108392f9e39f87f897cb03c419b4be38e4a00b25f0cb5f12992f7e4918b3297bb0f943314bdb8e4a1e6a566c72915992f6655c88c697af2ae44904bd58c2219ca5e9c6110ced2f462d487fc979f177c5e6c76510252f2e208868a96e320545b8881697930a1401e4bc7918a23825e2c4a10ff123164d088c497871a7c3e14bc18da21f725dfc903129f26844a74bbd932a22164a3888497771ec45954bb98d9e1f6a5dbc7350cf52ed61f085009767211c4c748879332221a5d8c98f1322238a5d7c6d516d12eb609f838e97571ff425687fa97530ab41984ba7806a03744328889933622225d2c7c117472d843fe4ba18a1e12ac3fc4b9f909e26ac3fe4b9d86ba0cc25cdc6c30fb52e661f3802c914b137c27e4849909222925cbc7a3172b230c4d6897c97271754237857497230f6c280472f8e5e00b25bdc7b516f52e3e3a88814971b26345c5c9a1133d2e265af88c2970f14c43f04b858a621f7a5bcc7b10a6e2de25c1c6b70fb52e063688b6896ff168c3fe4b7d8a6a136c3054b7b8a5a2de62e68524908b211446248cd909a23325bbc53716712dd61b087f096e71d444094b718bc22dbe3ac803c908b21145b6c98d0f8124964258924924713f44a9897b12452dae49289471195247e4d0891e96d30c043f04b6795ea23225b2c1b104052d8e3fd8b6193162d7e4d689aa96bb19cc5adcb3513152d661fd867296af241c4bd899296ab1fec5a9c9ab109e2d464c587c0913f262444f4b4f86760c525a6c315119f213c4674b4188222d02484c84b12112d2e200850f095a19ca5a4c92b132226c25a3c4110d2123f64c488fc968b18643d14b4389ce16c4200850e968314bc2934b3f909e2cf64c587c296771f0c57fcaff11892ce641787da915b25dc4564b3785420d141604b35935a2562599c3cd0c992cc6308864a965f1eb441285510fbd2cb627087a2965714c42924b298cce199424b872700592c9e3338665092e0fa2592c4bf162d2c8e3b384bf00792c8611486fa963f1d2437d4b1d8f5e1eaa58dc6130dfe1b8258cc6130dfe2b0c370899d12cb26b44b24b17851200f258ac7ad1046204a589c6130dd12c4624887ea961f0c942b74b0d870a2c2e1c1803c9613207c40b4b078c561eaa582c81f16071d5c4094b01929e2bfe4d0898c92bf25ec4af4abd957a001a57ec2c1031619a257dc7b5070a178440d4af9903e205257bc0f10add2bd6424895295e71c4c3794af18bba2bbe2ed803c959f001c0cd8ace95db0d843904aeb8dea1bec12e8ae9892200b2573c81f0fd92b9638986f495c71c4c3f84ae18e961bd256fc81f0fd52b76234802c95b7219456cc025107320e442c4ad7839a0a2a419c833000d2b5631984710df12b4e0338ad1800e2b3e01288331332215a564cac910c52b36395802c95971ca40164ac993322452390c7210e3e00b2563c46f158b176c2b64ac3869a1fa2560c4110a412afe23583bc957b00d441b899b10c92aee43280349573211c4d14ab792fa26b44c54ab5876a0ecc3794ab383961a42558c07d0a0d2abe0d88666955b0be44ec4aab85de27ca554c10b0059) (q (ReplayFast.packedGroup 6 0x364e38a871700593646110832e90c7218c01a4d8f84a208b26c6c7b50b9a205a667c3fd199d0f4e215842d07420f4a6c5c7e906aa0d4c2c680249b1316bc3fe4d8780c60d541614d85820a0b0a42fc025127a217a6c1c5b31b03139c28744958f2612543cc4d7f8f5a1f726bec61114a9236e46d8034906f20dc0034839804a20e445b4bef97de0cba6bdc02507a2216c47bc98911ed35e602e82c291eb266c47a4d778daa154c3f14d7580a2042c0424d7382f206ea6b8c18102fe0cba6b7c0190aa6033a4cfc9a1133e1fa26b6c5530fc135ae39a87f89593132c56480349ad3168c67e4d6784520cba6b2c4090a4d358e36a87e09ac31ec43f04d5f881214826aec5d71035356e2738a509ab326c43fc4d5787c6198a6aac337065e04345754be38e4e2f8a6a9c7f10efe1fba6a8c7ef1a9f15bc2b6825d16570434588802c871704ec09f8b2a87130e2c01b83889a9b1a7c1fe87bd194e14524aec5bd0ff9211e423895c9a97106c25884bf0f293526141822c9a8f00a401583669a631a643df8b5b0ced34b617182df0226020a68fc33f146533fe24a84dc96e31b4464f42118f6234b44118b711046254c3d88d2d042233fc3ac827b19ce17346988d1f0f2e27cc6a2cacd1a870d943f74d4192fe1e8a67fc7b11a5a33fc01e4d3f8d86286269dc1a50cc934861e68a0e99ff208c3d885e1102604ec5958c0d1a5a2c3469f8d3b12a633fc292852b0a7e0fcc20e83b90f560a7c3f586fd0e461dac3ee8301143234a461c8d211422283c4de83cd002619245dfcbbf0851348661c8d209a7f1ec469688230bae205c4098759007a34f609b856e9a771ec469688230ea234245c186b7102a178428c8bc90d2508463d88d2d1046084469ccc431a6f1d6469ac383102934b62ef8b049a3b0a643ac8798972b17842ef803c8423208c4a982110fdd254e3d8853b177108463d888231a5a1d5c3ac89530a162b7c12e87230e521dac3ee87db05d214fc29b82110bae15bc596c10d0059254e1508d1c84231eec3f282110e961d4419c8953151629cc4e58a8d00ca18645968b950585254e3a8895314ea15dc5404d3384aa0d9a696c8230f62339c40a85cd0bbe178469687db0a760e1c13d8d318f261e6439484dc9a5b208c3d8881519ce17842eb86970d6e1b0c36786d11a3e0ce41c3827b0f2e1bf43898d231a5634b4697c2a1141934b650c8d291a420bac5b38a5719662912690cd2913ba278c69089de9a5714c42824d21879a2cb43248af51305347e3c087ea9a3b2834621c03d161a178440b4953903e2b7c3b587dd05d21f6c37e87510e9634a419c8c430d360f34324895312f6232416180651379310e56f875918862b340868d210aee28fa108c7510eae1d6468e821114222b7c6918d2b0ed6347c3ed853114252d9e0cc8b67198134ae68f8a6b007a1414284852f0bc22fa440b813b0a55347e3d687b514d533fe67f852a8ee3002c00682b684231d443a58d1f1a521d643ab87330ee2296452b803d15be045c37e8acd01ee0d840868a270542348452884e704211dc63a8874b0ee234a630886131529349608685728ee32b7c69187710a1108463d1898312fe25ec4d0896912521b843718b4308aa083c10847718e661d443a5875715be349469187710e521dac37e8d1d077e2b341b08d2d1a5234ac2824211842222c2431c99910c534ae1df82b91a5e260c4bd89530c92193c34e818b1a6229241f587ad1a5534c62a38549088a27b4185820a9a5f34c42a38d2f146934c65128d2f85421e8a696c2b9152e1eb43ed854707d634ae005800d076a0ada5b3cb670581349669187290dfa139c28483bf159a349c282810d0ae6349453a8d2987fa1a6c6014d27876611d2692ca790a8e28fa601c67318061922691c1131599347e68e87590e961d445478a8b151a29543d6861915be1dac56687db06c2043429885470a8628bc5328a4314fe0a841fe8d1f1956139c5398d2195e215ba655c7a31956143a68fc59d0b3e15bc5394d1d903e208c5514975933225d2493c035011a21a44bb887c909f213c4934d1b85420b0268cc81d0f5a204a68bc7ad10461f6a68ac7490d1524864c889209a271d6c409495193222542441c9911105344668889b2997f184434e8cbe920b26444824d0b8a5e342a688c95f0ce5343e37883369a1b01640794d0b8f6e2b02684c81f16e5341e1fe8d058a1e19cc59fc95f1259256659f89589a072d843fc4d0193561ff267fc41d001600341dc82b7856e1eaa67ecc1f0ff12e0e3d78b8299f732dc3fc4cf983961a32483c97b120e10a267bc7330ff533d61568bf899e70fcc2874cf18f6a1482677c2b10f5533b63628bdc99d718940d886b50ccd33a61bb87fa99cf1ed44094ce593420834468831499c70cec15082c299c3184c3254b738f662dca66fc6b50cc5219e433803499bb0ff42894b5d96ba1ef266dc6af0cc533663d9881293572cfc4d54945928e251266bc6fd0cc9335640586f299a71a7c3de4cd18d2e1ef25c2c7b11709333e30c8672999b0dc440a4ca387e6328a665c05d1989332603b82e4998f0c2403e830c998b0efc2834cc3995a1eaa660c199166132fe0cc864c997b14fc6094cbb8dfa192265cc065058932de4d88cb593222572659c19905822d9c5994cb18c5a1bca657c7230cc932b6004800b0c6d) (ReplayFast.packedGroup 6 0x2a84705c7130fd5381e54489e51c1e27fa701c6b715011af670183710d7a385470c8e2d1c0e277c5288a4f13f2296c27382a105e61f044c688f10c2238d466c8a569c0f381c53589e114c227ec53182f30332138470b4e0789be382c70384df0aee38ee4f18a7903320bcc70bc7c11c2e2632705c9e5150a27fc17982a10f82263447886111c1633645404e199c3238b67168a549c3338644ef8a51149e27e452e84e7054234647128e358c22184c52b875b14b1386650984df1c32278c4fe8a7b0542346471a8e249c6f230c4be4e358c22184c53a875b14ed38662bb84df150e27944ff8d1905423894705c6110c26386235ecdfb1c2a1af470987fd13622ecc71a8e370aee277c7058a5a9c730a844784e3793c629e4705ce0b0f8138d64f28a851c1636d235ecdfb0d7a297c52a89df1c1e27e235ecdfb0d7a38ce530857714c51af635e8a7d14e6388e4f18e0f13f91af635e857714fd1af635e857713fd1af635e87fd0aee2a2235ec4df135e15dc54389e503321af2701ce031c4638c63d688169c47388c70a4e0d9c1a036a717c83b1115092638182489c4738246fd8e2314be295470789de9c47388c716ca7f0aee29ca713c8ef136a373a711ce231c4e15dc4f24e2b935e373a714c8f1135d389e6fd85771c1e2a2235ec2a1129e2314478861115021ebc71382e90fba1a5c35e8a41079a194437e87ea9c4f346c19c87ee9c4b1e8c466897c800f128c202800711fd388e6fd8a7d1c1e278a70bc2a1118a23c41628d1b0c2a185c0338061068220cc2c388569c07287c7018a0d1c2e29544ef8a51149e27e417984e705421f0440b898d0f6623c43088a569c2f27cc1508e1709c215dc4f28a7f05e6205c3e087b3131a2a04710c61111e1385e53989e31c2e1a9c6104e1f93fa167c4fd4e1d931a386e6fe87c09c332a043ad8a829c2f29cc53084df102e23c43d9861114e9380e6fd8e131c0627b45478a351c1e281a701ce031c2b28b451385771455380e7098dfb1c05384e5448e1194be15dc53e4e0f86ee25f45c487fc9c1b222455d4e0b85e638264fc89ff1c0f15dc4fe4e0589ce1442701cdfd1c031f046ffc98b16be373a6fec9d905e627ca4bec33b12f937ee6fd8dfd14e216cc5314dfd8b4616a45304dfb951229bc2cf8a7c9bf3086c37b4df7950a15ec53c4df5896612f42274df3867e0e626f8c2291aa937be21e84430f2937b64ec82fd137937ae1d985729bd3287437f8a189bcf2a242bd8a7c9bcb2f8c01683e70cd1378e1418287031137860e786949bbf08a46c986f49bbb364c3794ddb8d8a198a6ecc03b0972375e37d896f0455375609e809a9ba712f42114c8b8c32322a6e8ca0d1b9f0ddc3fe4dc99b92373655086ff1525372e09c80f29b932a846e08a929b8f34a46e2c6ff0c91370e19f8c7c9b83184c3244dbf806e17aa2f3c635055e1eaa2f1c5e70072178a6dec7730efe1bca6ddc6330f5536e609e809c9b6f18bc3454d41855e1eac0be82de98970b8417382af036d2d9e4ec82f7137926b653f857b14e5268650c898913e524f649e87e9068a27fc2bd89fc9337092c37a498780120ac44c34999805203ca4c8c669129305e44a4498983322cda4c3c077130b0b8c1708259036d260e238846907d614024c0c5470d7a1f824bec2a105d60664160497b8c4e0f7c4bbc471077925be37982510df5252e0a882f7073d252612681b4928f2ad431383e708e61bca49eca2d0af628aa49bc197166124ce34e8b6691bb18bc625402591ba0092003c8dd000d00d649e8034907f24f441f4911927a244243bc93d10ed188e4bb862290bb25dc42e484192ee210241ec977107922ee4bb88ba9077262441d489b9312226a43dc98910f521ce4c4887290ab262442a42ab93360aaa497c99b12dd246e4cd8936921f266c48748a9933622a2438c99b10e121a64cc886891b3266446c48a79332229a43cc99910f123064c888c090c3264443048f19342350244ac9a1112923ae4d0893291a3268446848bf935a22fa46ac8eb11a921ae4a3886a91df251c49743af92f60eba124c97b049105d64bd81748f47261c3d148ed930a1e8a460c9810f4522fe4be87a29167260c3d146239292188a44bc94b0c4513c648d84f0875f23bc1d7489591da0eba435c8f1075d0aae46082aa90d322fc1554249916609220bac89702e9218644a8174806b21ac01a485d90d200d2012c8610049216e42d80249083217401240079082001a41fc83f000d20f641e8006907720ec0034b218c6a2c82659c6a91965300e3088c029b6b1f045424cc380b2330a698c6111a6136663138d9895b70bb456d4bb78c322eda6bbc3051aed2e3e3d98b8e9adf0c146b74b9d855a2e72660c69d198131463188c50963f18b458f4d73849a35ca1c5c7b107152d063db8b409a4f123c6934db382a20bb41cd4db180560dba5a2c46f0ad925fe4d0897f168936be26084b30f3136b63c984b50f3536ae23784c292d325ec4b44da9882214d42254da7933e1f020f6c1ed0899369662f8c7c9b4700640684c198f6e30625e5c7b7179536865a98c8e9b3f1bac2b94d8b8582231e4c888c692cf1edc3d548659342259a42cc58f0e7600d4432899b10b2362c38387050049367610c828a9b370f8c3354d998e361bcc2478662933f267c4c64d9782720cc26cac4e7149d))) (q (q (ReplayFast.packedGroup 6 0x16862d085a51b9d2e6e3d8853f173539361be87fb0e7a393263cc18d032a31e22d0c5a114b639662bb8a788b4326c42d085a314a2396453986c30f62220c3ed853f0a76271c51f80650be630f272cc9b1118e25f22d0c5a114a2383c5398e591c9b393453b4e598f6226c4463892105422e6c29f89c705e2019416282c3031606340ca83430b0e215c7018e3f09fa29d41df86b1187d380e27184e51065168670787b1136e21341bb833b1b66168429f85771385168669f87da82eb0c4c0ba8e59150e27945388a7f13fe168471a8a848b430a844f28a890a621ec43ef883f0b422a0c1bb897d0676383c46188cf16be0c5c18a87fb0aca08343998713117e183c37a45a18d2e0ba429882a113ca066430985a1135e2a241bb87fb0e6a380a72cce5913e539a6277883a9ccf0ddc17c8d009cb3288c0ba8e5913b13996387802512e5396650c85a51c1d37fe10b88ad10e920fe29887b10fb516864a788c50c9a332c1624175862620fc6ff859d0b422a2454389e514e22a144ff8e4d05e616dc2dc8a8302ea342c7338a8082eb2a141798a410d561efc4c68993118a05d472c8a808b4337fc2d085a58b4628522d0cdff0b3a20fc1898aa513e22a9c53e8a0b1c9a0bcc2d085a5154239946858a9b1ccf1a843df898d02ea264a732c9f105e6293435587c1131a264c46281751cb22a6a731c61f1cc313b4478417592be0a8430c88f109de13b472f86750e72219c41d8213031a05d272fc1c303822af26ffcdff1cb62a9a72ec33b0585396e39187ea8293052443188f29cb31abc70a4e338a66140270ac6250e4619940c58c6c9a07340c3df4dff907e0c4c70a8a0913de2a8c1798e3315321a846ff87be9c6718943578dcf13622ecc3df86ab1cb2292a70ace331c29394e4d88bb31c3538ce7198dcf136226dc4638cb51766213470d89ed06ee0cec72982eb0732078468d4e5386760ddc4f68e4d05d62a741cc8d1b03b6322a719ce5306ee1ff44d889b7118e2ecc4268e330c4a30b419d89ed05d61c8c68d818b0cc938ce19d8a9713d238cc1778c6d03c20e6272ccd0b16822f2c260813d0bd1395e333866304b606d272acc5309b9394e34b83770ffa26c45d986af1c672a5c4f482f30f7d0d061a08e13832a0b020e3c1e703ca05940e3483f862614c43d88b9a86e7243442b431386260dcc41f8e0994ba29ec2bb8a86907f384c41f8dfb1c1238564eb8a071b9e26c45d982f90f8138266fd883f1c2a382450b4e159c2a278a704cdcf13622ecc70487c105e615dc4ef4e098aee296a608cc11131520fe511883f1c66293a41fc6c31c12285450b82a11c9a37ec273883f1c7e2872713c791098a109a41fcdfb1c4e20fc3d7862509ce143c1f98c0b0d220a1c0e8862502ee32ba728c1d1001a05dc593483f8aee295a1b9c313107e0dcc5104e4f97a236cc720c84d136d0dce6fd8e41151227c45378a7d14160a84273833b05d60dcc54d8e4d1542186465588bf07fa230c52682c30a8e0f9402e850686e7139c15086c305d60cec3d787db0a96151c4ea8a4d02a2004c7268aa106e6220c46388c1015e30f468d861f0c4202240318195106615e442b437382a20cec47189411b66252c2fb837306ea0a442be8579098e22c2726c7190fd539064f98dfb054239044f28a7114c6139c1bb833b05d61ff44d888c71182346c307818b1c971c8c724c6c30cc939066fd8a13054213cc72089e306ee0bac19d8bd11c8f26c44d789b7118e23444268e4585860c5c6d9839b01f2010c08c8e4381ba01ac439888a9c830a84273837706762f444d889af136e24ac46088d1109a143c2888315062e36cc1d6817301ae036441e887d011938fe30c873511e226bc3fc4e19897e106a605c6250d621ebc345483f862637ec41f8a09154627bc35e8aa6907f20fc50589ff140e302c4fd483f8c7237ec1508e19154a27c45378a7d05e6139c3e0898d131623144788c050c1e143c28883ad067631b4161818b031a010441f8caf1c7e2a8444b871907fa19a41f28a4c9c7f18643578a9a9c3337ec70c8a6b0d7a278270ccdfb1c3227b46e78e2593622ecc6164e199bf638646e789b1176638fc7128e2d14f138fe7168a849c4b26dc4268e2b11a2231415084f306ee0bac19d8db305860c5c18a8d1b0732035406c8167032a0a3c035886f114e20cc30f82169c471abc3454e19854238644f689e309ce23c470e4e19854238ac47884e71c2b1af453c4e0789621372189c31314311af66ff8e2c8627178c18786bd1bf6381c70c8dfb062638526b4c64b15761c0456c43139bf6388c50589d713fe281c4fe86a709ce38943de8d69131a262c47588f1180a2d7c15382a90a1e14443fe84ab024e0df418988670ad20ea441d4e3d86fe0df44584e2d85e61f02711ce231bf638b455289f11c6b25f457f8c2c9c5b383c4f68c0b9bfa1f041bb8c0b1315388e6fd8a891c1e2792703cdfb1c0e385653789e11c1e27ea703ce071c4629f2703ce151c0d38665048e1913dd09260cb833d0522083c1244e159c2a27ca712c6131c16281270ac4e7054238544f88e2511e238aa712c2a109e6184430a861713d21ebc1bb833b17a226c44d789b7118e234442683171b66035406c89b91066152c43787df00d60ba41614e158542139c7128e151c33383c5534e178d6e1f7270ac6131c1e) (ReplayFast.packedGroup 6 0x3b5c1634ed985ea1ef411d8edb00d60b1c0b38ed89db7000402182c71db3190c0cf4b8585d216a44f08dfd170a27b21d3c2a1068a163c1d387fd136226bc4638b8b11a2346c1618317062a08e40b380430b1a216c42f8841113622bc446819f01ba31f40178216874f163c15083450b5e16b41d389a3133a231c4678b5f05860c5c18a87fb008639c21d3c5a913c216b42d7859d0b1e0a841a287e90b1a17c41d387c113da1ec42988d2b107e1404290805d0d2e0efc1f98433058627744648c1b084d0e9e150898d131623144688b5f1a360c543fd8245074d3b561758ed49daf12e40c585eb031200dc0ea4ed58b1e3b52769c58f1da53b562ae82a1068a3b544d1899d118e233c5af82c3062e1ff402185af01ba222c4398ed100d53b562ae8ed385420d143f4858d169a3b3c3fe89b1135e26d444188c711a22514161831715b221040218eb5122e21d40188121023201ac2fb80af0026132a768c5ad0b5e0a841a28ecf1346267446388cf16be0b0c18b83150ff6017c7384ecf8b5a16bc15083450fd216345a68ad910be2aec4b88ecf0ff626c44d788c711a23ad418b4ecf85420d1439e826f062a1c3446988c713112d361508b4c9d9b0a841a2898d131623144688b5f0b1e0c5c3fe858d0b5e3ad2046c5150a1e012c0464ecb8d9e283a764c04109d61442763c735152d3b1626385f69d871b7410b4ec188d2137275fc3e50cd53af61f285009d77346c1a0818d15a13ae627580470a213ade1ef85009d6b0a841a082c31082010c758c88d01b913c6000800509e13ab64228e6c9b6b05d46da8589151136d60ba83770b1227946da8ead05d60a841a28eb10ffa26c44d788c7125623441618989062e019427b8a7f024227242888b9b14c53ac61508345024a16f418b8a6311a6231c161898900ca29fc5cd89c89d5b36d44f2855d1d620bac15083451d663ab43fd4eb385420d1439e874104de2a0c54083150c5a1adc46988d5118e26a468d89890fd2062c66b8a7e9d6327942ae82eb05420d147578bab1d5b26c44d788c711a2391c1a083170b223ab444388569d5f0a841a2885d10c6223475787e90b22164c42b8b4d868208ec5a688c29d5f0a844d1899d118e233c75683169b6b27941508345150a0bcc59d8a7f1b6a26344c58b8b11a22d7c3f483150ff61bf436d820d0e663a9437a8a829d5b0a8472382c300c20372755c95f11652e862dd8ba09d5312ac2874c078b76301c5f3417582ea27ca753c7af0d293a8e3098a049c971ae45e54d518c2e185441b46bd8b523a220bac175061e35445448a8713ca392c5298d251a9e2a142ce86bc9c972a244f282a10aba0ddc19d82eb1d4603e44be82c31a3629fc032818b13922e6c53184df1d4e1fec4d888c10c1e392a753c6c3195e3a9631286271502232e39a8a8281f30bac19d83770542230c46588c5119e2d7c49288e1062e0c543fd87fd07360e64092826f095a03e41488863157621b44478857111224fc0a980dd0b7e0194275848709f93a8e4f28a8505d60cec59d8e5b14fd35466a88a209d43138c27288369d3f189c3324e9d8c4a302c20b8b269ceb05fc11542bf857e31b26a8cd5102ea39d45114e9b86762f1a63cc4df14dd225e134827303c50e9e13788b0857f1f044c58b5f0ffa16b42d787fb131a231472388d1123e06540c681990542161c7378c7910be2aec478873d0e8209bc44b83a7062a0afc27e4e9984de0c7274bce6f15753a565d988d29ceb27641758e749d270c5c069856e9ceb39d44ec4e87879a194273ace75115b22b41bf8e86915b15744564e918c2629a2456c9b1135e23444db884d118e391c150837706760e6468d82c3062e0c541478291031a018406e888b111a22b410b883b09c6187c4604e8f85da26e25e3c0651b662f1c1614e8d8c6a3a2e10f86f49d13137c2884e87936e2134742c33b1c9b052c1cd48bb8086037444688bb0525391e150834300ce0b0a6a8c1751aa2391c55389ef154615747264e7f8c4a1c4473f4e83802610b2740c6251cff1abc3324e4d85e629741bb8e4517a21fec3fe8a6d095a16742d78e770f7e1a843558a991a16292a723c30f1c8e27c452f8aa505e61fbc3f58d4f0672097459d8a930e3239341b34e7d8c261c043714d698c261cf46b44e7b8f8239de4c68997118a23444268e6b85420ddc19d8e6a9c8f391c73b4b3b83321a9c59d8d1a9cf306643284e7793da394c73acd4f1ce716746e74d5182ea35445104e45936e21344d788d11362231c1508377067639126a8c30f1aa2349452f4d519aa2277c723ce470b3a353a738c26f174d39ae1618317073236cc1cd804301f20a3c035887310cd353e3f78d4f0fd5391e150855d06ee0cec1758e470ff9390e0218e429aa30c3c692c7ef0fd609746a88d250e321cb40168e4d821a044c2b985091c7712e46934e1186260c5a692c7ef0fd609746a88d25022600b4588857300a2372a692c25d0a0a14242a3849707d600b41d98d2482eb05d44f945a18e7a1fea0bac175142d0c4e46a89b682eb05d47088175062627642d082f31cd6168c2d785ad14a229ec71d8a730f8226344c588c516be393455d8e6d1cdf162c2c38ad89cdb0bcc1a0c2a1068138ee17987c1131a23144a787bb054206643538e3b09f30b143ce84f90c9939ae35e89d88b43168452e857714f5)) (q (ReplayFast.packedGroup 6 0x85a790c0ff1da9335e0c58cd69e3f234c4d883150db61fea62ec887008d035606c80d500d52fd61768c5c8b7f2fd42df4f1d876e12dc20d4b6b96d613f278dc3fd14753c662e785cb00793c5e57a88b28e5f1cb439743c98792109a78ac02512312f2e3128bca958314d45604f1387fa3c46339879d0a1d3c3e0d4802c9e1b1ebc35b87e09e170bdc7714f098b1e163442b4f07878620da782c26904e60792781c2450fd13bfe38387e89dbf18740e086749daf1404766c3b31d6b123c1f54e8b8f4a3a2a311c62313e53ace2bf85089d5f0ddc1d34ead86ee2f42723c3fd084d391642a885a9c870544035462381f2288a1fac3f51dcd0d061f28174857f017428441758a5e140207cc2a102ea0afc72189e510522a1c1a2837705d60d0452986230ffa2eac3fd8eb31c8a03e44d1899d1352231c467884d1c8e0c5c1cd8125169b3ab40a940f986ee188c3fd82eb068a1fa42c086fd01f225f459b8a7f03161b0c766462385d60d1415089b1135e26dc46388d1109a391c18b839b0b02164408c8eb486830bac1bb834509e60d04311855d1dae37ea1a0c4f305d60ddc1a282a10ffa383c4d889af14fe231c5c582c3166e0d045a6805d031606342ae8ede9c8b0d1415082f11c8a230c4678317024a16047574ec382e63b0a76bc2a10abe34ac18b805d1dad394e46382c29c8727647298e431da716245084e4585e231725eccbd90585390e7298345054213cc72285a30b5e0ddc77f82eb0b1e3b4c4d1899d118e233c1618e43062d3bfe2d184f305e23b4c17889a9109a2e6a688c73f07f634445f34e4589e60ddc2bd8e450ff93bee1f285069dcf13a42874e6b8f5e286a4a0c2ed1281358629f8d609cb3137c28749818f5e2602729ca21057e20a40ba4e259a5615fc2b74e15896e11d26ffcee70ad90afe0ba82bf0fca20c243bc7110cc50afe15f89b1118e2ecc43b8a8713ca2a1417987bf0d2e1a9c3508a7f1c2a2a0243bc2bf1ca627b41758876915b252437c487790ee0afc7298a5b1cb20afc43b8e5314b622b44f64877857e13cc6ff85a310ee3bea6ffc2bf1c4a21dc4f68aa314f23bfc7818a9705d613cc4db884d135e23444d88cb5118e0a841a0837706763a147358317062a0e6468d82c30066035406c818d03c2076c0358c8b1bfd3c0e4f689b1118e0cec1758e0f1a362a3c0c58caf8d5e18946574f01953a184c5474eff936e213477ec3771c5b0cec6d94877857e26c45d98e2518d213cc71689e3136e21344d788d11362231c1508dfd06ee0cec6368317062a0e64161823d01aa0364131829300d621dc45e4e2d9c5a0afa712c55d09e60afc7128efb93da39161758e449c5b26c45d98e2c857f0afc50b4ef98c6a1eaa15fc2bf1b9d3bde00984289ddb04e402d4ee7827215ca756c85d11253a6624285f69cef1aac0098ee68aff042c0288080857f287c2bf82be9b0b0a846c2457f8afe2762738c72b0fe115fe1798e2d0b5a16bc2798e76857f0afc5428dcf14a627941508e7114e216dc2dc8eed1d5a38b44c6857f0abe234456c8ee915763a643fd4bcb8d662f2a738c9e505e6294c2ae8eed1c5a263446288d106ee1fec5d5833b05420b0c18b831500c204947384ef58e321fc26c2c3431b093bce2458ad89cf70cec18b42bf9b9e27642d685af1cf6287c1bb82f31c5a263446282be9de30bd46348065131a231472e4c6f85420d0c637494185423a6a441c88312813bbe10686f49cf7296c1798e7a9ddb0bcc3e08aff1c8d3ab61798eac9dd70d1c3f4823b06293ba61bf837d15753b9e5e284ab08553b9638589369dc70ddc5cd417582ea27ca770c07502293b4618a831905520372767c48d09b92e6e19f83a782a20e6a0baca23074e05d476782eb074e05d45cd8ecf93ca15ec4f14b9b874e0a840ba8345173629c41bb8ed11186233c7674ed186ee3b4476e8a5305420d1468d8341058626240c5818d00ba29fc76f899d16be1ff4361883f1bf53b7e53882a1068a0c3c49e86fd0916161442d8d2b1bf6298c3fe84e7136226bc46088d10c1e0c5c33280d90d6220ec30d8a809dbb16045384ed194e22a141a282a10f8226344c588d11d9f2d7c18b855f0ff93b36752866497370e9c0ba83770b1e15ec76687c114f22e6c46188cd16be26a476787fc973715ec2c78edb09e626245398b9b138e3b443fe89af17163b4a5cdc57b1dba26745af8bd11736298276ec57b09e63b4a76dc57b0b122942023c121008e03721d3c3a714453b66093811d015d36d6308869d0c990e9e6da855d02ea0e9c4f2837705d6188e15083450c462a145a689a3133a231c4678b5f05860c5c3fd87fd175603ec0218eb3024a2e9a5a6c2a1068a1fa42458b4d1daa03fc08283171daf0b0c4c7c8c711a5188e15083450c46263c4ce88cf16be0c5c09287fc931f0a841a287e909162d344c78ed511a603fc18b4ed58b2a37ae42089388c47317c1a28b3b05421fa44c788d30c4604145c2c8450585188e24582a1068a165449a893b1272221c012834104761c1c46188cd0636265c06e87bf0002000c02686a10c4622fa1d3cdb50aba0a840ba834506ee3b544ef83a705d22e143fe89b1135e231c5d98b8b11a2163c3f48317062a1634069820d0476216c439889b1db227b4747854b0fbe141428087a50f4e1ebc3d88deb00ba01c42b78573001e) (ReplayFast.packedGroup 6 0x156278acf150995428e4af89b3191d428626f8d06a13f0ce4164509d876a0fba84dc0f10ae542660eb8204a12f0ed41f55095876a4112849c4e71c523ff2848c6fd1fe9423e55d908d869e2b62349c7a50d25422e06780d1009e0272844c07d0a09421e2278f6908a1421601a88a10389420e1569081867e283262bc6a90332315c4be507f86ba0ab419750258f66409275acab51d6941f64db884d073141ee11486f8a0e70b8c16f811320e541e615682df20ef0d641ad802ca0eb0abc31582e305be19943338113092e41ce12e802ca0e316a43fc850f09561012837c2b320db0ad4007506b8d7e2da27c5cb35180a3c4428785150e7e1e7427484eb1f153c4659a8c051e2141a618083030035419e29885009cd313b47344f43855a3df26d4c7b708222d047258db701263d0a294c4db0d721edc20885351b5241a4833906b07de0dac24b906d20de00f42e78605025e14a2837c7530b96130a836c7550d2609e43ca506b8d72104429a90670f6e2d04685813d0b9600f4628800f009e1412834c6b9082214d426d9067089e1edc3128bcb18321a443aa803d0b9e14a404a80970036072c00750678f6e36dc29087551e3138362b4812301fe3832832c7ef0fd60d84566506389c22ada6a1cd430e4141864a888c71eaa193282fc4db0a82180a82ec6bb20b707343464c898e12322282cca1b1cd6385a82bc62912d718ac00748d58c261c0c10786e7063223544b550558be63f52829c2af20a30ac4007504f8ff62eac08e82691575375e158862d0f4e0abc00782ad1bae0edc34586950d760742826c02512e61c32825c63d1ea93e167c2856ea093044c0404ee787423b9a823c8f10b1e0e942c685891af5411624b83eaa08716cc3fc50418a92020281fc48f08e53e5e17d8f96a07b0434079503b849a08aa81cc62d0f661a5281bc8210fd52b3e1e783c7159d40d60ad8608a06318b43a4868e90d72d2c1ff845f10d5078e3089031205e225c0f1503389b61ae4226502f966224dc81741e39cbe2aec0f1824115b1225e0e188970ce940c60cb902f831e2b42816c4df09fa066481583c7058a0b243cf82a5020e192c41d824710b540ae0c982a30589305660a84fca053137c491c0651245409e316875f1f4540963ad8814a047004c7418fed08514086385901f869e1fa280ec76f0c11248e35483cd12462daa80dc34903360b2280cc3fd202f139c2cf850ea02b176429248db91b60e02809c69d07fa0f3477b50038026400a499c33b054224ca808c5b90ff9403e1bb900a80c70d5403182c8a01b16ec5f34b6b83322dac3cf8b32a0171cd43fd500987861854326500782a202aa802c7330de9400e1fb8428a003150c41287de9fff0dec4584ffd8b661ff27fdc6a70f793fe62b684c10de5047608e811f0ff93fde40d8773102d3fd662f8ac29fe72e2c4704ff1854a23c2132c27104c93fbe0b781650581099613283989fdb12742664f91879a3e446334feb86ba0b927f4c7b50f553f9e4178b829c270d247094fe587060cba7f1c349058208f611e83989fc314cc2834e459c8a00527efc89b033d3f7625486729fb70a241c74fd9844e0e0c19b4fd7869a0e627eac7c11fa72ec41cd43f98b760fe42874fd1905a1fba7e7c8b505253f36097809c9f971afc3f04fc98ffa2eac2df45a78b4e3b127e3c7df0fb61b441834fc58fbe1f6c365830696d706643548b6a97b32f643f44fc39d422aea7e0c75504fe1a327dfc73b10c53ef638484871cf13eee6538512924b1b1c335464591da1e8c4788925119a263427e82c50c8a1f0a46bc84111ad3ee62538fb78746116a7dac5dd0ad93ece45f898a9f6314cc04c4e8586ea3a127d7c37f1b113eb641088129f57041c7d4c10307353e9e2e388169f4b066c1a482c09f47089c37a4fa18b3a37427cfc4fb05893e763a48e4a9f371d4c3464c978d4e066464b87be9f3304fc09c83329f2f05441cd88e31766325244cce03113206727cac6150c2e20ca5b5c3cd16660b143ce8b6a9f270c143ef4f918f3a13f25dcc54d17713e3e06880cd025e05727c6c03b070d3e2e33b8f898116397a7c3c3cf078e2b427c2c4b90ae53e0e09b83869f03031c7bfc13302b9338629685048e3b066c670471b8e3a1c6c0164f7d80fa0b827bdc029004e1cc27bcc18b06720b9259fcb3f0ced2fc65f8842a9eef1b3c2284f7587fe100455e4f7386c60d940164f7186be0d8401684970fd53dbe24b802c9edb03a42b94f6b93461fa27b4c3b108453d9e149839e9ecb1ccc3c94f638f4e0cc419b824f06dd3d861a682c29ebf0cc4127833684d709ac0b682149ebb2ea419a82811b1d3d6e0d886649eb30d3417581991eaf2544463864b1eab1e7c1604f538a0a15fc4c185729ea304cc0ad4f179e2e19227a7c61705462302567c193159d34563168d149e9b0d4c38587e89e97185c15188f09e932b647a04f47826a02627a2c62f1e8718c40074f41895204ac55d4f3f80be0a941614f3d869a0bb4463895105920b04031805f0f3e0a8c325864d0e121c2c1e18ad09e77197432f84989baf1ea46eb4f398d4e1efa79bc3e102e93cd62db8be696770bcc59d4f338e921a32798c4e9106d3cbe29384bd17d13cb61df85009e570f9c66d4f298b6e1fe2793c04f01013c9611c83149e4701946348aff95fe0b0a11cc1670472)))) (q (q (ReplayFast.packedGroup 6 0x694593521b8a664222722c14f02a2391290cc07d1fc1485e049852aa42b189435a868ca3cb10448f252138dfa1bd46f44da98d7236a2908c81f2389483e2e68d0898671894619520d81de00f257cc75915f1482e45e90eca413064c41952078bf614027d6c5d11f59305e3a88c16a40b11c43795203882e003a900c34d073547fe0a88a88a3fb1ad434851fb8c6247cc34a51f9882e1a528fbc27b0f2d2c5e260813f162d47d63b587eaa3e71d4c3aa803ca3e31e643c88257053947be44d885aa3db11c48bd51eb883200f27f6c11102b510b62148fed085947a63b0881aa3cf00b41f38500977b290c5258c7d148d02b617e80130f8a2ef405651e58d821a3a8f1c4b1083547862a28504a3bf007c2aa80cc881b1034291516d8b9245b28eec74f23b70a643ca4181830205ec10251d9855e003a8ebc4df1955475637b86f3030e08aa7dfc73d1f7d0f2624283c89d3b1cd430c8e9c9f77137c7dd87bca3a70d7446b82e100f22b327ebc78b0efe097a7b7cd2b20ce044c7b74add8ade15b40748adc9de70d3447189a313623f5c1cd8ac30482413c0818ef2a3a31ec429885209b230d7c6c851cf904236328e6c2fb13793d463068f510c05472e2a386cf1a2d47260d28666a38f1cd467d8c8aa38b1fbc56587ea972f25f43088b969c331a3470c8690844b089401e51c38ece20528e0c7890c0d46fe449815298671acc61951bd8fe246ee1b091b986be00b28dbc81f20c946d616f8cc705c946ce4169064a3631fec5d58c5aa16f091c85b423d848608f28d7c21d065d46b63a691ab8e9e00f28d4d1a90c6618d400751a98de61be4141874d0079469e03890faa34b46944f386a11515469634c86a713d1468e26f8fb39f661f028d0c69903362cc412382c0a33f1ae43a9840f0d1d467630886990c91466e38986f6a333068c00750ad8c2642b28cbc259037546561768f3ea327177401e5191906e2b641518e12a31f125c284518d83623d6c333849720e5462e4178952a3132d4c7fe4ff39dc63fcc860489190e222428c3c629001d461639086f4a03b1db480e5183809e02626cbc13f1b2d05261e981490bed46061fd84c7085545fe3d387a90d2236dc14381d0a2fb1414284854107d545ee37c86f3050608aa8bbc6f322ee1bda406c7a5101a1bca8bcc74b1bba1bdc40a91778c6a45d6140822a9a87350c3f5517384b600b27e5c7af1f953bb63d4813d1dd945c625b83b708e545be006846d045945b6234802d22d7038c2b751698f5e1afc3464b478d822d1a8b3c767103544ce09a91328f0b181c3c28604a2cb1844633516381664586087815aa2bf1a941e68426a2bb184c63e86ff0e7a192c64481070486210456c8939157616bc2dc8594a2b703a419a51598da6113a8abc7351409449e3699126a2ab01d402d51538c262ada04bc097001d454637e84c50f21453e0fe801aa29b12bc76740918122003a8a5c24b053945266748c0f2181451e0e58206a28b14dc2905139879a44e28a1c259065d05c60b88216a283215c45382148a2f16f43fe81270a2d44fe1fe8735180544f68608c0f1b9d37163098dc4a2770f341fe91398d36300a89bca2f0332276a4d0c9a113b144d617589d8a2670154079513194ae3b762c48a809db73b6c76e8a52920b2414213512f84460cba896c36b0ad9401e03282ed200d44ae089836ea253177c3b08812a24f00641044f23850e00f26e3c2f51e4503e615c80f897971ac45e5471d8db2371a349c7030e391a3e349868e96d71aa45b540f98fea03e274ec69f1a0d325e1798c9697972f2c74e493385d624ca709c2eb1c253cae3928f2a926f1a7449b40078752001a6ecc4c11bb1324630c8c909dcb1a747724bcf8f6a2f3a82ec75520b937863188de0a0f718d483d50018f5a400281cc75b207143563d68a229d8708ec7614e7584fe39d284ac4b721a9195e32b9094a07705e481d4f4780aa3d1a619cc33007944964978abaa2470acc3d5512185820b2488fc2a500d544760bb8690a237252419751198012020288bc5ad17cd445621385f118c1444e17f82e2a223014c3d54ab388362aca887c3450fd1443619f8da6a2172634884cb8b1585441e3d987aa933f267c3df5105931a2e2c86051038d5e1a32880c17703a143fe35887af0fc12f061828bc0a1fb05e40db48d786ba1fc21abc8d706ad43ee2a48504a1f3017417350f784521bd287ac07d05c943ce4cf87bca1e30d347ac8f6aa1df05441a690ed87360e7c1338292985f1ecc3a88c2ea1d71d043fd827121c143a60058080a1cf137c45f4f0d8a963c32872c8c50591438e1208247073d08fe11f82929d8b16b476250e18c2219d286fc6ff0c2631f432590dd8672062c16f50db82ee06da86cc7b10f55435e105820902ee06ea86ac3b70839434e5a987f8a1a3139c2d98c60a19f002407950cd8ffa432e0938510927f0ff47c589008b8321b449f85c0a193019416450c7811616f42884ea9895a3aa25d0cc0516be2e82862c1ab05c9430e1bc87410ff5430619f87e8a17f0d3c1cc50bd83162cc285dc4710ad942e63fe87f910ae0de41bd8fbe97d70bd4791806517d50ee61dc841ca16f09041cc50b590421fba859c7bd16021932858c713190142be0788334a15b1bfc325406990e601a2855c345058542a64628355214f041416450a580e2) (q (ReplayFast.packedGroup 6 0x2a84309927ca5074b7c300928306d64b0c96086cf0da20fb41f8803d076a00ac2b9856d09820ca43e3829d0f2d4a0e97a836b25860dc41df8697225a4bb401e4ec796021c72300d2df06d64b0c3ea837105120e0c140827b0ae615b4078832101d20ca400787f10c0137161778a1e8c030ed496083bf0c020f54016825f03161b3c35c86d31d8d18062ce86970f2e1f1c41885c30bf6180409a8dc505d24b1435d8d29252e4a0c065805d142216749308a93154e29bc6e684df10694b16174801f21162d9a6e2d2c9258a1ff44d88bb30f7e37123e3c7c70f554b7e96f92f2a5eb0dac96192f0a5e70dac961838d06d64bc6562803ca5df0ff48eb52ed8b3a171494a87fd13622ecc3de92eb94b64ba655192e78b122a12972d03d0fe14b7e1b592df0ad94b8e02892bca5bf09ec14492c10f2e4b5e4048388a5a7149c2f552c59b922a9a4ccc3ed07e2002c4cc52c1887e124c1f8525389261e5a680c02900560db23ead25325ba00f496b8d01258a1f52680c62b0cbe4b4a3ead2d724a64b7401e8383246a0c843f88d270ada1674159827b05120dc41df8d0124d61f5434b86d125814b561a68a00a583288451187fd143226c44a8929c8fab00343ea92798d9e1e5c24983ea8fab1f543e38d409a034b5c91a83210fe2494c693856d25ba00f41c183711a021a5c51083bf0b3a49e45115283a5062e8c5535283a39a4b3c964898b173e3722680c6b925ae494c96092dd007a18c49698383246a0c843f88d270ada09ec144800d077e0fac01584930f2e4b542fd818b0b3a0dc434b86bb037a2f86282807d17c22a8c6808aa697c32f849418ba397464b3a5f0ca8f154a2a743fe8be121594b5e92992c125ba00f4140828925ae18ac1f283e70dea349c2b6803d25be0e22970c51908354b7e13d82891012171c26e8796a5bb04fc69e52d7a58a4b5a96dc9510c994b667208f0aa5472694860527f9a5249fc3fe92a313614b5e01b92c100124b5c2218505257a48d296bc037001a00241f5802901e648d296ac27b051249d2962c63525954b06929800d25824b14315865f25a600f4077813f0ae2349c23492a6a5a70acc14292d184460622966c38500794b169609253001a0efc1b583ed0ada1ae4367813f007a0e0c96692c4a59f47343df52cd8fe20c842b952c58da61a5c1b8907b252e16741598ec7031615cc19092830ffa26c45d9928d0f7e0ba416f5283954e2a4c9418ffb13e14b0696286c525814b2e14482810de94b0600683ef06d600a49605297a52e2a92763cd290b3a1a5c763864d129a2bd45af89930ffa27c47fd8aa49d8f3b1c54952c9929a2bd45af89930ffa1efc55252c784f60a244048796a58b00341f48029091e4b0696092c3827e04dc2b852c1801203cc2b952bf80760e3295ec10b01e54aee5538a9f238e2a62929d253257300ec01c8386a56f110c2824bf385422fca60acc150f794ad606680cf021e0212959c6190ce94ac65408a31140638b44e652af89be284a956ca590c32295a955ca2909be289a954c44308661482953c6c507d14a9692d8a54a50b176c2b8525380760acc7c2832b24a618ac32f86c70d5e49a2929c00d24a61b3c1f5848f25094a8651192a11a524a8e4a88cb50c9a4a6a950c9b10ff94a7e4a88cb525364a76694928ea5372a345328a8b14864a661fe8c90a51f193438e8a05033227aa6e2ca9d151e37145514d019bda3402929d253251e49c294bca9d151e2a5c551900b17c21c7294acaa5154e1ef4941cb011b913b1e6949283252642cc7638a9ca5272a3439a8a8aa51f3e140748039001a176c5628461096e12bc1f58443088e1b4c678928f2523209c301528f805a05742828cc7211615fc0d39078a51b37f43e2528b807649da943d267154d494e943925324e149963de8a96a4a71b142ed875724ca494a944ca9d238e2a5a93ed27d14154a1e1b59285958a49c2941c7fb136225445d9864d0f7a2a3a940d131153149ce9398aa6a4ff42cc549527b952e27a493d8a8aa4fb2a944f88a9324f7066485952798ffa26c44a88bb30f7a2a7438e8a8ea4ef0a7493ac8310f2d49ce55289f11526373464b8a0aa4e300ec01c838ea4df2a9c53685a9150d497e92f8a64a4db2a042d48a66a4d718c458e526983aa0622694cd29151a186454552679512162452f52658cbe18ac159803b001a1eac2b6856f0f6e118419583e903121b340ea526394d616a45425261983e1ff2340c6810311497e2d48a7ea4bb1ee43d5525b8b1229fa92cc2df05ca0bfc04152578c2642ca92ac57106421fc2929c65f0c560acc00683e9091e124c2b884c30656107c3418188979b1ecc5e6525186c200b2927c49307d149363db8526a49703a40898334a493176401e5247805a11a46ee5245855a1bd438a8d9322b741dc8ad5243850a0e3a09ac13500aa0272920ca990b0229d291fc3fd09be109c48488ec92b31a644ac90e0a47b0ad419b4bc385ea2f0a91dc6250a4e149425e83b8a473070c91bc7390ce93fae1568feaa46b3e14919cd270ae548c682982e4970b142402e8b84a45f1e5c3c8827704961b1c14e522d8f4a37746c98eb4a28f068c8a34c3589b630d2915c6c7231948a62a08ebca44f0aa445f52258eb6206a911d0530f5548863d482e2a3fb18940e591fca43f189434586950d6a074290ec6250d6a) (ReplayFast.packedGroup 6 0xdac37b8573041a034c74a931f950a162452d4e9596ce1f044c688d11a5e3a549be931ea71b4e1c9c5c505271301dc007538787de0dac0158d010ae606dc9c2d2e305c94e0e01483ef0a0a4dfe03a800ea6e70e3433e93730e961a5c76683eb07da4d6c36b86f30dee15cc7da85c70bae1ea410680d325c614142ac8d0125da287c3de898d11a24dfa9c0ca6d15323184525537f9a5e28349bec31b26f70cfc510537990663c22697cd2f13e54dce35c862d204a3b346de535594d22a0c9a68bd0a25b06644ec467da6da44b49b9844326ee0fbc015836b0ae600a46e5800904621ae465680590cfa1b4c1c681d324ba04e42ea803d0fd61dcc9aa5377a46a14149bac13925c54dce9b6912d0b3a19f434b8ecd07d60fb42b980290fe2372c6a380510a0a4dcc35d8cc30a361ee29b9c98705d2288c6e8931513614dc64c6898b129e2d7c38e92f50ff14dbe4c6894f26c94db61df869726d7287c9b3d3670f794da66e289f2a6cf26344a7936514413f3606889871f9a03329b2ca19143a37a46e05363946a2a3c54e8a4913da2a8c50386130dfe315a9b0ca2f146644dc309864ca6bf0ddc517535d86ee28c29adcecd0ad94d665068dd106ee49b45098bd120162a0a9a7c377146d4d361bb8a32a6070664504467d95be4d34221843f25220e3433e52918b8e4a4233ec67d0d2e44b42ee930314420efc9a7512da25a4d5e2b6909d0072349a31bc637030e00f40c18759102a4d563c5828a9d2b28bc5478a0105420cfc3de8e9506354d3e9a9934f25494d4e52c93518b122a0a9a7c6ff0e3a2bd44c992a30f7a28d29a6c38d0cfa3b341f586d70052124c2b98ac51f6a15b4079803d0eb20a643cb880319854d2e5488a4b15322a8c53683fd239a34c233ec6b90f661d4476683eb102a206c014802b0ae61e2c2ee85db01e63434004803d04620a2c33e87aaa69328dc5438a091c5a274a9a3c6cf07e14cf699e91d0a66b0ab499a52c38d864b0a9a2c28104f6097a9a1c7b70a412bbe1c18aeea683130c01e533f8d8e1b4c1f5533d8baa00f299dc7b7267341bc3d54e919d22299299bcf470a454cd615981b8a6674bc419a4dab8bb61d846d55331931a253c94e8a18a65f175c678527d855a49f2996c8050f554cae6478a28a6531ee4828c7ab0bce4142993c62314714c9652e84df14d94c8e52c8a5f2016295a95fc039257d4c865208e4715014c7e89b90b2a63b016c007531b918a268298acbb30f7e287a8fbc28923ed4b0e36783ea962f183c34a8d288fab1bfc9518af50e3918066938574871b1f54300838d162e194c32f92cb25860f7c96e931526334c2c007531595ba15bc11083210dea4b1e3bb825ea5872c5c36292c3027e0e343008b170ca64b2c9839314a5874a9c58b527da0ee0b9258bd2c325ba0e3498c927d261618043ea8b1707ae003a58bcecd162e4c4a93ed3190b3a4b0c1c686010faa0dc41df828907060a0496592c72626183c3d480f108d23b3419a91a720ee1b3c34b86d3143e4b3c4c58b5f0ffa49f298cc7d50c020e3457b9317a176003a961c38d0c021f541b592c3213615b49639315a626130401e53138dee0cac2b952c785122ad4007438d871a1f5496e86010ca64b2c96392cb22ed4b1e6ec803ca2ef2d1401e4eb5a60e4c4c1f4438d9d6a4b741c6860125ba3ad4563803ca13b15b42b78ecd25c64ada75ac7d50c02427496e82891bf23ad4221843f0a0a4b8c2b792c7071142761b592c31bf200f42b68dd9098242740159176a62700ac8bd4df9851237e48bb531187be4c3691a92f181e2003a408ccb7201518063ea86010cbe204498692f0a61f2bdc96b856ca5e34bc47c6838ea61b00ec140827b1a4e426c2b9800f064203a41ee92a0a61700f425c909aa5e30e0c57883831f1a2bdc96b92f099930ac46645283948e27ac54a8a692506273a78fd00b14620a841a28f1f221d4c2629585210a7e3d1a74ec4df1d394c1e24783b307d14a9e2b6848f07664a9a408c81107114b6e51a8a0705420c5a950c25f00594a5e4a089d2a5070ff477b50d9954a2a745248a6b152e402c1fe8be1996e3242408cbe110223e342ed85c725be20248fb83869f1b00e469392c29cf70a8473d4e298c3238a48054be18ade15b409b8f8d1a4d180630092830faa48d407892d70ada167419087f1065203a419592dd06e20efc983838f1fb6490c01d827b001e0ec41eb83db076a00b412f90d90bd62f84753818b0d2e4a8293fd2db13612f860c5859d0d2e49fc2ce869726021aec5f0527fa4fe4a5a5f0c18b17c206e286cc5c325be436493a530787064bc296bc3b3001d4a0e30092dd250648d43f592e30a0a110c76692d70ad944de89b89f4a2af455c5015305951e2a745518a49227f29ac54b86ff227d4bfe5498aa714de29346e68a9b25fb0ff460152838c024b74941838d051209ec97e803b25fe4c04981d23525c61412980c5f90bf61e5a97fd2df0bd61e5c4188d2b25c648d296cd2d91b9d4bf601d92fb9a4e15b297cc3b108354bde54f92f58e6a2a62979d2df0f2e1f4c4185283a46a04dc94185db102220242e392df23ee00f2976c2ff05c14b7e21f849309b94a0e3009235026e4b8c2b6848f07664adc1f552558f161b4c0dc836904bd180696f836b250649543f588090c024b0c1c752c994d61cd485052c59526))) (q (q (ReplayFast.packedGroup 6 0x4fae363931a9c23384467453c58d8a1a5c98393c5144544563de898b180a264c60d8a6f18f20ff488a53e98a361eaa9f3cc810eed4ca60c2822f0eee1b1c3f587f10ca620b46de848f26514f9672f86768eef08bc0c286970eee1abc50f8a1b1446287439a87bd27c7262c5af93e199d22832931cb5f1436287439a87f924c6285a9e2cc8327894f7e2e1856ca01f2a048078a2ca7bb28cc54f8a8313d63c2c4e753db824e2aea5adc73516b62fea9ecc37714494f5e2a29088a7ab040c1cf53d3a79e49943de8a9d27a3292452d8a6b0e6a186485053cf93162d7c3fc93cd0e6a4a029e6d353153d4f2e3fe934d0e6a4d729e4c4851d054f1e02e82e480ab015400753c58f7a4f0e4c58b5f27831fe49d9ca1b27371cd450e52a1946e28b42c48a26a4c716a450951aba4c62a9275acc8f145931e663c8a5e8eef1ddc0c286531d6a3fe4117865f23551dde0c286531d6a3fe41f3822f0cbe4ef496f86c70d5e00dc0ea93bd1bfe1b1434b8831277e1ccc3bb86ef254215bc2ce85d927654a8607692a1001e0da41578188a3574e6c96f91ab10624efa9cdcff923563fe422386f5007a003c9cd8277043614149808de501ce15ba9dfd22f0de94ece9d9932b136224ac65a8bb30f7a292454b8f1314d54ece55289f10f7a0be49d9898aa65733a49958a2ca77b17242b786ed025a1dcc9ddc7750c113ad60c286c50ca64c1c75a86f30df21d346ff8224a5431bb407186ef25414ee603d91e09ff311bc7fc53b7844a06229daca2d0b5228a29d9cd03153629bc52683fd1e214ec68f0830ca74f11bc2e2856c845f2b7c11752a78ade15cc2ed8d26a3b30c6c18a812301b908be7da822e842f0c6c18b826d042d3ed62ee80391f6a15bc2478d270e961bb2117c38d045e171c119c2330ad93aee01e80e7271e00b2119c5c7104e4e9c3a58818845f4a9c1178ac725be061432f86530e961bd41198ebb0ade200c9174ebb8e96111c9d793b11bc908ce11781850ca61d2c9538ac7088e0f94363865f071a1a5c3d58ff71aba1674007803f056200f49c78a211bca03dc50f928d1bfa26344c588c5180a08cc5094e47a3222aea119ca0f13b2283450b89f307ea163419f8eba845f061495383e50d8e007c91a92e30a0a197c329838d045e175c2ed855925be08cc3d38803101604d43cb8e471bca0a5c01e4e47821a042417285f18612031a119c6c7003e4b8c3d58d0d00b2042409a80c723b20c22117c3e50d8e1abc91a80d30cbe194c1df86970ada4e1c69393a70f4e1ed401d849b03aa08bc6f280f3001200fc1198fd70672287c3de898d1326262c4688c1b12be30142f8879d0f42284c2748a0f13b2283450d831707fa19dc1ba8e5e8be3284c7238a170be24aa65078c611435391e5078e4714354a9e95485c7254e06129d4ca57149e318451d52a9830a4aa456393a8a7634e3c01e53af81ce003a9d6ca63275716245274cd599aa15b29d4c6530d8a1d2c2238eb4845f349c01d802701ce08bc0c492d6a74f349c96985db10314aa695481850cbe1a5c36286af260e0fa42b993730052343468093a585ca28849a98a1f1a5e1ef44c6913112fe4e8e9578a10a553175c3da856d25524c1a8f7d1ef03394e860828c14a73f00f46f0800e95ff2bfc3df539d861a26129cdd39908d2111c37a821b27254e6637982830df14e5e17a89bca72b06840c4538f8ec6086c37a538d81da003a912c7b324494e1e40d92d30ad94e0e0d682dea6ef170c29041f985c207e41725357a6ee4d5a969c4bb1a4d19f612782e4830b19f40c28adf25a64cfc369848f26b615cc6ff87f10b3a034c19c91ad0dee08345118a0d06270ddc6e7831306314b4e33e8cb10866110c0c28adf1c161fc43b9882d25a60f84994cf732637188c50652d387de0dac014802b0ada15cc6ff86f323aa372c02a87a500764b4a979c345063541462938e95809e003a223c635044a1bd20c2c1850cfa111c99f86d3005200ac24783ed26b615cc9b98dff1b9600248d686f70456141401d829926024bca663cdff08d200dc376856f027a172402d8e9524ed1bb607180ed271d111e0c2867d19621ae4219844708861a5c98d93830e6637fc1b586ed0a0a331c828859d0b9217649949396a0a315bc0858051226604b429180cf0f7241440405383a63619f465886b9087e110c0c2938307c24e342825383806e0fbc1b5802b0ada172493b531b8cfa46b433e8cb10d720614219844708860e3498d83e10a0a4dcc23793950c6a1bc49c1803d03a600b414b828aa63728841f7836b005215b42b993730de6167468691330c1e1e9431a8527270e288c1848d2f1ba203344d889af16ce230498d92aaa72f188c51a8a39272337f4681538d877e1a5c9c685c92722188c51a8a2f13b644dc5188dfd0f7e2c046da53958dea08949c9821b00794e4e9bf802ca72301fc03b938f9d2a00b29b9c56d26ea15ca658cecd0dae1d246584185a6e61b4c21f84430cfa1d2c0c287a50de61bd4234836b0a0a4e34401879704ee452a9c6c56f1552014474ace8d001d06169b98443071a19f43a588151d2a1ea46de86f506d60614282925580a6003a74ac38d0cfa3fdc2ee874b102a4dcc3698443087e4a445108433265e111c34b87ab0c1e18d49c18f7f271a0c248458e9507c2141401692e324aa1bc42b94e95877e) (ReplayFast.packedGroup 6 0x1a5c36b927327fe0cbc6b88949043a061c968802d0b8a0f84a02d40327e24f3c8cc87bd263d4ffe69492730b3a0efc19c93fb27fe2a74a048aa2a7d31a040c2930d056603441c683bf0d2e504c10e832f06720d7c9f453ffa51a26344a78d2927f64a3c8cc864ca7d32864510940914393ed698680d1030a0e3495380ef1f6a1b4c7668ac5007a1d6411181c905320a2a7dac185261a034434081ff071a1b5c21f8fb515be4a9c07482b315e21d64111832f06de0a5c145879703064ffa7dac18505660e349c394130f4a08748a18fb4a5132a745519409151d0346340818503fe0efc34b86530cbe4c3400482b30d8e1b1400f8fb5280a46cc3f8833906be0d846f294131efe4c1c04285731bfe0c9c0c481bf2816167415985eb06124fa40688a2325124a344c68993123e257c50d8c8b140a29645f589cea80b1a04329865f261a1b1c7da818505661eaca0b8e3b1bfe50143dc541f8b8a49d2a02c2b327be175496f883128094f4e2ce85d50b8a4f4c943541b81d20dba7dac18505661eac7da94170bb6171c40192df2809505e159856d2826349c10e803b24d1504e2b6856f091e5046074802ca61b4c340c24cb1a136003a340c6810d5e32c2a06c0ef066d32c635c86bb19611a060c281ff0d5e1ae435d8ecd07d648d484d802b037a003c1598631281a1fc43d583270d015036357869703fe1aec1df8a1d2802287a798cabb09d63cc2a00c7bd131a253c50c93dda4ae370437f9198a6070acc31892d1039e00f2945c21d03114a0e0cc82eb0e6a41846ac527983de0a2a8ccd30313dd444e39a8d068cff4aa450943e984520cda0ffc3e9030a0ab40ff867f2226110c27f87d90f9a0fac17187ab005605f436881b6a22707fc35b83e90a0a01dc844818503fe19fc3678ecd26b615cc8cc9113001d46663d885d5083a3d1c293511383fe0efc0c283e911ae19fc8899089071a1b3c9ad859d1d9a466483d86d107d600ac6ff82ad0d2e17ac01d84c1144649e40c3832f06722864509893f2812288249fca47152a273c4f5893f250549e636882ad0f8e0a7493c51999bfe141403b82ad0f5a176c3d5800f0f5a41ec31b511387d207fc2a1850500fe4f5c0c2867f0d9e0fac249882f1ea119fe15686530cbe0f9c3d587cf20f107fe0c288d707d20efc945844309fe504476683eb26b6426c015849327ba07fc0078dff11ae0ab431893e90f56441c2ac867f0bd600ec93b81a3222507fe15686d72802466436b859d0d2e0b8c88982e903fe15642eb9275252a1ccc6818a1ea7bb0fa49458443030a13fca08935b07d6124c7668dff11ae0ab41df869727ae4f7435d8cb1273a18c4a06818b143e504c5489257153d504e9b787bca7bb0e341f481852516110c27f9411055a14b4766909b26b617142ce8dff11ae0efc34b86d727ba1ee43d5800f034641ec01e8183030e0b8c94a829905d2287c14587331a05504632f940787ce49f2945c18511ae0fa41c6850500fe01dca0394110d5e505c76683eb26b637fc01584931e8a1aec15687ab220e4cec33f928b0bd550461f4850500ee003c0c283e9071a235c844850500fe01dca0394112826123c2b683e1003a1b5c6ff8493055a068ca0d907b158a1754260941f05be07fc93a541f8d2e2d6c19c941d943e50668e694159bd2369aa09c2ad2825504615686530cbe0f9c6f290772821501e1f4850500ee01fc8448185071a5054a0c86b91d9a0fac9ad8dff0926003c2e294070f163d42a0cc505282a01dc84494191d9a1b5c00e935b1bfe1714007941b855a068c01e822303920a6419782d904015066282807700fe505e15683e12825505603b807f055a0f9ca09d077005a5046197821d001d4fa69f4856ca81f0b9406182de96b72a8c5538a9914da2a7c52587bd0c322d6aa06c5c50bf65012a05c03b03a94f762e3856c87d30fa41f686cf27b9501e1568631007a073c111828b0cfe1eaa9eec3e9030a0e349ee8697280d502638e8ab918f94fee54789e725264feaa03d09b001e235c83d83bf26d5501601e92d11bc609e43cb5403a7e242cc97553ff90061eaa9f8d2a515214fb687588b087d31b0c32f8e8107d14b46968803c99074e6401e43e98cbe194c0c2838d27ba426c46b82ad0d2e1b1436383e90056124c9f893ff2806320c2b685d527da1da46f1800ea7db20c491792770f2e4fb40074c83a50e320c9e95403a136500683d800ea7ff0614156838d27ba4fc432993df24b94fee17c8d02a7e33ed436283e90926197c329818521361eac2b6880b0bb6200c0078797245e00f49f6c27903114f9e3a59246a7bb0ab4247836b20ee197c1978ba924fa03c4554821d25ad06160c286b727f606149f693e727e21b3c9618ecd005200ac9fe85310f9a15b42b98dff1b9617ac0048cc300761d349ff4dbf807636fa9acd3dd26b14ffe11586f6a7fb4dcc28253dd944226c44db8951109a4f7438e8a18a7f706149f685430a0a4f9c3678ecd26e54fe69b992351a4e4fde01c92e2a7e30e349f88184a7eb2a2c4f4897d14054fce55c8648a7e31eb44118ff727df20542ee85db16dd4fb60c293e70d9e0fb29f3c6c303094eb69d68a6ca78b3b7454c532985ca0b7c18180829f4f15cc6ff8d0c8eef1eb44128fa6845f0cfc1a689f4830b06143578a1f045e4ca40c287770fe24f9c9e283e71ee6)) (q (ReplayFast.packedGroup 6 0x27460748f7f0672007c0058085007a17542aa8135143a03245b391c7151e292452d89ed14d6281c81489d0a38f1ef44c6891f1432495c8dc89f303322fac4dc51b993f206644ef4fb581a20ecc2b980e9052a2e7c34083f10d7210fa5cfc7f107b646e221fc0d1076615cc07482950d02235c3f283b5030a37fc2ce83bf0d2e34a421f847b07aa0f6c36b81d925760ce45cf803d04c246cc7da8a9d154a2a5c5478a4914b6281c5428735238e1fe44d8895116661a4c2c5819310b6227c0e24fb58b3a3ed45115115a586291a5cfcd290b3a126c2ea85c5173e2a745528a9714924b2452d4b9f973e293454d911515114aee3f88294a513340c8d7c735143510fe06883b30ae603a421f82948d030f7421fd1b90fe10a5606883b30ae603a41da81850d02175c2e38dff0bb600f496f843f0762002c1c683bf0d2e1d647bf82950d721aec3d9869504fe04d48d791070aaa4fc400f829f055a02140648b6725122a8c54e8a4914b627b45038613069a32ca944d401279946be35d8b8f076615cc07483b507b600b474e8325220d3a7674e8fd6852b10fc2ce83b5077e1a5c69482952806062c8d783d525122a8c5368a5d0f7a137c4c58c0527014a269f8931f1d8f1ef4763884ea35f1d640168219052e1e5c8d7825e852b10fc3ac83b507ae0f6c36b802d052a1e5c93991af90060c943d5443f87ba00b410c865f0eb20a5c3cb825f10060c9421f512fa0ee0cba74ed335065d1a0606883b3076a06146ff85730d023a74357936c9d3b1e2c3b980e90b3a0e341df8697235e0ce419392c72512502c897907707aa0f6c41893d30b8600f4427828b1d3a06fca0492baa25f1a5c1df83390b3a44ba963c78b0ee6003434b83d907be1b1c9e99295807a494e0e9828aa35f0e341df8697235e494c94a82ad065e08348d78d29077e1a5c9638aa3153a2a5c547871d0dfe1cd44a689650dc54b1e156832f235e16741df8697258e0f541ed88310b86213c9828e9d9516290c5328e9d14a94c169b887bca58f00b410c803d0b8a20c2929d1af0f161dcc3c4838d077e1a5c92986d3283e00f4939802d07b64a542ce88310b864c1442792c719fa455c39a834d15314bd69498cfca58f33f49639292909f291c42792c2a58f502497a52c394b22a54534927b89be3182939c21924f2097a929d1af1a52167400683bf0d2e1b5c0dc927307aa0f5c0168fd7043200f42e29404a35f1a5c32f83d907be0f749e9802d007a08647eb468181a20ecc1da81850ae637fc1df86970d024daa641c277190544fe25984c10f2d44bea0592891f6b4da47b8d3b31a05320e10c828324a600b2340c0e90b3a1a5c32f83d907be1abc36383dd005a4f4c01e8219052e097c83b8325087e1a0496f87970e66288c9c88a1e8d03170c3dc46539362186465a8bfa830b37fc7fc8c8281a3034434080d118e6061221fc6530f5507fe3d688231a6d061621f818503fe03447b88e3b0ae603a46d892c29ee310fc068818503fe0e343f88f71261e504c15991ae9ee338ec84d8dff1ee2176c00782b3225e00f27b8ce3b1bfe16741df86970d861b3c36886b719620acc1978223007a1754663ca211436288c94f89b1161f4e6c3fc443f81a210fc340c56d091e4b0a21fc38d030a3dc406886c3030a1b3c7668cb081a30e340c280d1161e3dc4963913f071a06140688b0f1ee23ed434086d7087e331a7b8d07b0ad60fa2663ccc71962343e3d4856b1a1d331e7b8848f237649ec7b8856b20da0cdc11082270dde00b4089800f198e4c2a89fc0d1030a0e346b3913ea58f4cfc2478cb09acf0acc6b3513f961e03440c2838d227d49ee5f7800ea27f44fc2b5906d06613ed658780d1030a0e347da913f0ad646a68378330a27f426c6ff91a89f6b194c58780d1030a0e347b8848f0ad60fa47b8856b20da0cdc7da8221027a003c016811300b53ed67b8856b066e089c98c4f718ae60c9c37c43e985660fa25f7c5dd056a03c47ec930a961f15b4247933f1ee203440c28add044215bc077856d08de0e34587832f17de4cd49634b0f95ee2c3c12c800f0c6a37c46f1803c9ee306140688add0442194c37a865f258e03440c2856d08de15bc0778add0442194c37a8f230cbe2bdc587928b001d03463408fb5261a058c068818503fe0e341df869727d2167471d85731bfe44fc3f2927b03b21b4c99f847b0fe23dc419c832723661dcc3c59283007a126c2ea8a23173e2a7454b90d906f20dec84291c6973f34a43de898d1326262c4cb894f12be2d7c5cf884d253642cc32482450ff244968ab827527f61cd4387837b22494fee54082ef06f6218c45888b5258b053c876528383920a2a93dd13f27d21a047da80d103fe1a5c3f8859d077e0ce4962927b140e2a744f68a8f25062a5a93dcd2927224fec8ab90b324f6066439a89eaa27f06149f48e3b1bfe16743408fb5261a0acc0b180d1071a0efc34b93ff0da650841978223007a17542e2929516b644fc3de9423282d44fe54e8a49227e2a3aa11cd290f7a26344c9894f12be4a6c3f38648a8434ffc99f802b03fe06149f48e3b283615caa0bc98d1326262c5c5895f180a1fa494d86ff0e162a545348a47150635341fa8c611e12012c419540b95262a84a048aa6a7ff3ed406881ff030a4fa471d857301d237fc2ce8681261a0acc694838d077e) (ReplayFast.packedGroup 6 0x104c944928d13162d7c1b89295a7661fea944c1b504a6252492e80ef2529104e23584c307e6104c9e78a9524da4a229e7cc9114394f2683b8330a63f15bc2b680e908ca00b2932c4530ad9112630484490c0d49764a4931f0369052693281490c4e1b1c06893cf055a4f242ec925ca79f189c76c8ff913222b5437c856b007a04fc1f4906d066d4f263138ed926b33fe401e534789be3372932c1490c4e3b647fc8fb4a2871ccc7464fb5807a3e8e077856e9db31d3c7d14c3da28606d20e3d0950a55052651193470b3a1b1436380d10d2e052461e8fb50b3a49949ac89e9148a299c9e9859d0f7a262c5af87fd132a2214279855d0bde4f5c28489cd00ba0bf40098ed9038e02c2932c59d279e17142e4935915322a5452b8a6724ca00f426f898d131609845d08b8b16be30142c887fd1d12049c2c988b1203f1c1c80f4c3d82924d1c2ce86c50d8e1a5c61e8fb5952e292454e8a6b0e6a33ec6674c3d81a21a5c2ce8fb516b61ef49ac898d131627a45228a951406299c5c58b5f0ff21ff413a8c3d27a22a0261ec59d0f7a262c5af87fd05e6265444284f30aba17bc28085090a8a01744e68013187a3b640e353598f7a264c4c5895f16be30143fc87fd17ce1cd45238a6913d60fd41fe8d4d279231827dacfb50f7a26344c58b8b16be30149ac87f90ffa445454c8a571406299c13a873b1d121644093859311623bfe1a98efea6b32d7c60287f90e6a44520a4d3470b3a1b1436380d10d2e170c2ea85d902920ab49f285010a12146c03b9358a7cb1a5c9a3859d0b864f920a4ca1f27ca052454c89e9148a2a545018a81007a0bcc13087c31a0626344c58b8b16be21643fe81270a021424299805d015a27320a4d3e50c7213cc3de89931316265460d8b5f110a25143fc87fd17ce09d48ab8735153e291c4f58a830b1a1404284853300ba273c0098c3d0bea05229f2d2eb279f4f3c3de53d38a02142403e85588ca71cd43298c8ea7a30dec42c53c9824e1e7427593e48b7706cc93e41c780260bf454a87bd13162d7c4c98c1b109205340e38fbf126a16541cac4872791071e3fd87f906f20e542dd8867113e071a9e5c3f71cbd4e96235800ea70b11ac01e4d499a9248ba9a3c6c50d8e034434b8af70ada15bc22980e9270a4d1c82b8668a70b0c3c5118a1f1bfa4a349b5898d1326286c432895f1ee21fdc0958a1d0c32283c6488c8b0dd21b841fd827102da08ec10a8035115d4dae6fe928d13162ecc5af936aa6e32ea419a828104594db61de800ea5934b2450e536b8ff6455c9b5900b1de62a629b5cef3153d4d6682b87aaa68f06cc0d5802d267b1194007533584b20dba98fc25906654c6654b8c9115394c3601e80ef0ae932fe54b89ed151e32fc50353058eb2206297fc34d140d4b963d8852aa5bf0ddc51145f1803e17c2964c7bd0e6a2d8a963d077055a4ca2961d27d055a0934897529f8c222fea924c74b1569439e19f8a38852b1b0c9a340d181a20a541d9856ca053152c8444fa78a8647023e6cd290f99372e2ea924893a317142e4803c93333b4c50b47cd92a232d4324929a8f8f1f1c6e08a048f8f370473c89ea871b291c4f58a69140a296481489ce852b0a5463980d107660ed40c287c713320a5436786d10d6e1b0c2ce800d00160efc34b838d07e200a40158d011f4e372c0db92a7250e4ca41ea8623136225449b0438d871a03441d98295076a06144cc87c70d6e1b4436183bf0d2e439c2a585310fa61f349f7935913a1439e14a80d107660ed40c287c70d864d5a6cec623146d1f1e14a8c730f8e26646acca11198f2884641c589142d1f1e06883b30ae603a41ed802d076a0a546ff8cc7030a266436886c307620e341df8c830f8e288a663c5db03fe00f2641c7b1267a1eac14b8219064a4cd412f47c78fea1adc36886cf0d86167434b85eb25860ab483b87c7065e092c89f4999852a20bc3f580d107660ed42e485c5007a4e6414a8c830766172436786c3198e26642b94cc78d86150c9ab4c8381a217242e2803d052a20bc1d9857301d2320c1c68777076a4e6435b86c30b861b44367859d001a0efc34b8cc70bfe35641f8802b02b636741568303130a01745088a1309be13f448e8c05255136761b7832f1a520a7c5108a19251e284450990e71299356641783bf07b600b414b87970e66056c9eb8a2125fe4a7c6ac4cc7876615cc07487770d6e170c2e485c5007a20bc36886cf0d8616741da83bf0d2e3674960860d0f9a1eac1568cc6a587288494f92bb93624f026cec82f0d6e1b44006854307b6183401681d30f1a1dd46ce429581a20ecc14a856ca4a71bfc89e51c7a07a4e128e1c61327e631f28e0d1c10c09197e12f8fd70f1a182214ac0d10766002c14a865f0ae637fc9724fb5953a4f4454b46818f66470a32fc6810b8e176c06883b31bfe00f42eb800d076a061414a800b0ae6372c0138231207a4dcc1c6865f077e1a5c7da8a3515462a7454786ff25462bd46e04fb5877e1a5c9b3465f8eb2003434b865f07be1abc3638fb5102a1e2c9294fb58f4e4e92340c0d1052a0ecc1da81850d024db24e8ca39154e0cfca0546818d2e1abc2ce8a23143e10fe60f83d5a7961fe214ac295236e03447da83d5076615cc07482950d022e7c46b83b5030a37fc1df8697087e1aec3f883252366274401d89670bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x325c0cc82f30dfa1efc068898d118a35a452c81e383320bcc3df898d129e19341e38c970912264c4af8849112e265c426898b16be231433a873f03c60dec38041e385e6218c4b6870f0042468415281e28e0342dc387896d12e2218c42f811d06960e6a33ac19905e61efc4c6894f0c9a0f1c4c9895f1092225c17987bf1326257c76f86730cea262c5af898d1a061fec254812b1e82397c7508ff080cf05244218d290dae1a5c38089e914062a2c64b819905e61bf438187bf01a226344628d6914ae280c4f482f30f7e26344628a8b03324fd40338a309ad314243f8805d213d019e3df898b16be2634462894f26d61ceca0287fd06f635a4033940b86960b22a02c73b0f7e265c426898b16be26344a787f7280a3eac6b45405823a16bc1cd8a81067231fa9b5c7bf13162d7c68187fb02560de49b591b324d9500e096810902b54dae2ce855d0a164dac2d68a81105a136c29a8602a6d73a5c2df47018e6a210c0a486d70d2e4e442ce87011a9e15bc3bf80d10a0214242a4857e8e034a344c9895f1916262c5af900b04e21cd49c88c910952263443288c5129e37f4694855d14321c044eb89f91e823b7c1bb8c771152243c75088f105570aac001845b0dc21ba4381826a8e0309c409584a90d261c044ef8863006a31dc42b88a100ce40ac0e247018d2609c42548377192e066438048f58f7e262c5af899312be340c33987fb1e820e8447a83d0a08f253c5c58693251e42b463e8487020e0aec8238ed48e033d0432687011152243c1d0826b08b62c4a932c86524ca2c6a421c1490d2e15744214ba3940631c45454843a51a262c5af899312be26344328b8b129e4dac6948a1917460ddc50e8a1b14424a3c87590ad0fee1bfc6458c9118fa0e84243824302ca2c6c37184a9108608529f5c52d0a014c56518873514654b2603b8508829305245114ef58b9215ba32ec9691365052632e865b0e46052498a92c90c4e19a40d981ab22f63bd42348f72a593287c32e872302921a5c5068a1b06ee4b2298ac65d19021c8c0a493ea99031c8c64050058a922ac24d5c61b0ce510ee295843b0a4919765118a1f0cb640144d587110c4e19a40d9865d03561b1c34b9314a80333bc007531593b20be4506837726294ffe03f8508a62b45ec234802d08e24c544d887fd0b3a43669d7856ea00b436450f448390da246424148d391a626c418a87fb041a401286cc65d13561c44363865b0d2e43629f9c34505420c5296dc34d15fd4366946898b16be28343138ce90e66264437a4483885210ac24184cc935726ac511414d829a22c24d5c9ab0cba1b14363865b0d2e287c3de898d1326262c4af8b5f141a276450d8a1d0e6a3244645900b141e333c1fd83f706fe284c72f82a912fe1394022804b142202b490c89bc8cb7196c06849ab8cba1b1c36286970aba26ac54d8aa514724c9c5538aa113e2282c15083450bde0bcc57f87bf131a2e2c462897f221e39b427b8d851e3f122c76a49ab93563c7c54b8a9d140e28d41bb8623068a436480585c3135e15bc46880d325b53c7e946898d13162ecc5c58b5f141a27cc78f8a1c93572a645518a37153e27bc504837705e626ac8054f1f86ee3c7a9f7cd9f06694fa63758334a213146c280465d8292197438886c70e4a2f8c34b932d221249f483c93e580f20c32884c59d0dfa287c6fe87bf17462634553910914154cb6074856e8a3f1e947fb86c50a3e1a5c99653d19a9a3a2452b532d8b8e175c2ce93d31a92287a985c4cf14954a16630913f89be284228fc62b0c5244fc58685db0a3d44fe3d28ff70bb618a43d4905701e23d7c198836f00523fae23a909a9a931ef4940898b180a28446a48f719cb24eb26a4cfeb275a0ff4267ca3b0b122902209c14901a219a420981ab099e0e0c1c28d491e774c2c57b4d49958a00f2267c0d10cd2104c0d581b3055a1b140a484cf20ee35243c484991e761eac401856e9e7741dc23081ab01e203bc1938f3a9a9305247b883371a9212342b94f7181e203bc1938ac51e771b1c0e9803d0eb2003c14584650f1a3cea267c2ad26e203c40748ac5005a003c3d58465077a1ed4210441381a219a436381491292104c0da82b3099e3dc499a80e9265a0cda7b8c1b512923dc41c18321161a0a749428757095e1e5a7b8c2b3066e201e0749334899f0acc7b884ce88271b1c4a4814904a609640d490af03a62b14586925d082644fc09c8807274b0a2c01e4ac5a74a2b1289fc94924ba0cbc20981390f4e44fc95acd3700792c0e2ed8b029fd7292c1fe8a6c9ee34cb419746558eb21d5c01e44cf85660cd419780e907062c34016829d0eae133c3cb4413865e1e9c7fb414981a2052420986270cd2235c3f586270d8e1dcc4a486f48827288c50f84130caa1ea40a486c71ee20d747f582df0c5618a4007806f06193dc620986c70d2e2c1c2ce8ba39bfa3dc2583caf720ad147e57b800e8827288c50f86c701a2052433488d7129246cc362801f0d2e104c00482b3035205dc3f587f10f121dcc3c58361005a1264230928906e20c842b7813f0b3a17ac583851b0a3e0c2428092b517454a26159833705164832209c6c70292034433488d71bfa252434b81b504b242bc209859d1ee142be15a90ae882703440a4866923661b1c34b81b504b21fbc3c48773001e4a344c9895f1bfa) (q (ReplayFast.packedGroup 6 0x2d7c4f389cb05fa29fc54894371dc628bca128371285a1ff21d5c1490dae019c0cb943707561c4c70580d10fe250bc284882d022600b41af931a8757052436b8067032e50dc34b83ab1cce1bf43bf87811b264e4495b88fb13d22a648788a0291f7052436b92b70d2e184447d928d160232eaa02c9f5192e276a95bd3ff00fe4ada9c8c5410c1a429e08785049ccf0eac0a486d700ce065ca1b869701a2399c4f48a99214e280c0cc82f30f7e2634462834d057e0b22853c0d10d2e40144e682fd0f7e262c5af87fd06e250949ae4e6780ce065c9b580d10756052436b94370d2e23ee21288fb13de2794a0289b9200a4a346fe939113ae26345d9873f0e823bcc5c594291c9b0dec8108d6891f723ec9468dfd272226344c5873f0e822d7c3fe837b15762884462894f28523b9456c8e4d06a227fc0cc90a691f7109480287bd13162d7c3fe837111f650947338a2d137e501664682fb131a262c4ca8d030b1e16345c58b5f128a1cfc3a0902128095096156907728494dae068814926d61b5a1d5c1490dae019c0cb94370756286aa1bc71508d250d626b943387c212621d5c067032e167434b83ab0e2e15bc5548c2b0c2232ec28443ab82921b5c03381970b3a50cc34b83ab13de27946468d9d931a264c4c58b8b2852257c5af902121d6508a1d5c697183e1a5c3de80d102921b5c03381970b3a50cc1d58d9d06ee28326cec2f917661fec39994350c46367477989f4a86b167495ec56f21764b2428486ed257923d683b82ad06e250921d5c2f90d2e264c4af8d670c2226344a7898b02921b5c03381970b3a50cc2798425285a0dc43fb812b0ce612a443388fd075622fc14f942520ee2884772942911ea508c6da819913fd50b6033859d0ff61ccc57b942d15b950ce2a0856f20be47049d390bb0efe1dcc084812d01a2056c22382418a06078e038800e832f286c0cb814900ce1b5c12081e3143149468dd8ae296eb188c51741e38e26034492884250d2e42c40f189df0f7a262c4ca8b5f128a27943fc8be70e82161c2c5942f280a188c11a89db16ea00b20f1c71301a21a5c0f1449d893a19ca0f1c1e314214946389943083c7184438987e50db2078c928943188d2135c24c5251a85e27ca6c8d4251b224942a17cf730fe109060a48a190482276293bcbe71c7a1ff27fdc58f1c7919d602882e4848309040cb814900ce1b5c34b8ffb131a264c4c58b8b12be2d7c6b3867514ba294c810942917ce1ff41bd8d688ceb20c47fd82f91a0619d4399802b0e2a11a426b92770f2e225e13b86f684830be412046758c2226344a7898b16be1b643fe88971dca19d2120c14900ce1b5c0cb8240a84b0cc419780e90805090650886970c221efc4c6894f09b639f436c94251dca19d412054258d2e1efc26d8e7d112f264c4af8d670c2226344c58b5f0db22f9c3fe81db0ceb23ec0f18a0883b750a47f841978292019c36b867503b6286c4ec869705f21efc508869721621c4c2128897131a253c49b86111326265c42688490fca1b640f190b7032e50944ff4897a162225aa12c37711ae28b244bc697112e285a0edc1db143539f638a80d12855076e4ec86970f7a076c33a81491cfa1b5a4bbc63312ed225e4c9895f1ace16b444b4e7d8d2e264c4c6894f132e21344c58b5f10921094a128a5d1cfa2a1aa12c98d129e3b94a1486971326257c6b38a17284716b42d78d699c9a2aea0edc6970f7a052436b867500ce508c15c81db1441359e0e1874121c123ee1b8934f055a41dc1978d67066208840db8aa905c909064cb884d131a253c12043cf94ba0f3c421c48b0c91076e508898d2852262c5af86971326257c875894f1dca17bc2ae9427175635a4a12811d05f226344c9895f132e21340ed4403844200b20edc94f1dca1a5c30884250b260e741cd8ad910ae0cfc47d88431c0623c44348003080619dc0ed87e70c9550b61108e8d15aa003aa15c715282d3ea64cb884d06a23ea2a14c94f0e12121c8ce54238d2e184436c94231412078c52e54238d2e508c2ae85ef131a253c77294271bfa2ecc77989f2a84f18444c6894f0946262c5af899312be43ac3fb812b0ce612a4a12cd690b7d508e4c58b5f0d2e264c4af90eb131a253c5d98611084a27e48dc82f31f7a193447a87f71de5508609b803ca83f0de43fd541788d2126285fc291217d50160128ad912322aec265811d0bed4dae2a0850099771a5c1df8cbb01a139362c78ad886af2b641ab8e4d1575427e12690fc9fe3164c7ff406780ce287273ec2f90b5e16b40cb87fb0e823a5c120d0b7126d065e17c85af0b5a0de444b8867126e065c120824710aa079c4a580169ad316f455d859315b1225e2d78e96908700140e084030ced128e1e787090c91019e0338a1a855712947db406780ce052436b86970cea0aac4ec43738ff226bc4328b8b13622544856871d18fa2c6c2438243020e128c1b98fb68e0326344c9898b129e2e2c4af8b5f215a1c7463e8c9121d6402c1218487020e3d22155cd29084a0be4155450d929e2e2c86f42ab8e6a0ae42ae87bf12b2340c4c689931316257c5af8c91201604ac25488650382070c39a8f4110ce22a447e8ce9075623c41558023042a39f21d5c4a90a1a0eac20142ab921e22a4155467582922862033c1491a521a5c42187e500ce2a3454a8a0513d6) (ReplayFast.packedGroup 6 0x3244667900b04e212a409585890b7d214e615943c8e03052407e8d2900ce1b4c34b855d10a649643de898d1326262c380894f12be2d7c54c8a9f1496297451b943d191632448058ca1079a31dc38191648e0334a40ec898d132650ac4a7891f1716306c9de942b0e020ae44c68b8b129e50ac69481d90bde4fb48568c7d0486509a9f6c5ef131a253ca158d29148e328463382452889496607e81491a52019c36981d90d2e33444c68993131649644a7895f16be2a6454f8a4b14ba50f46458c91201632841e68c770e064fb292cc98d1326253c48f8b8b183650ac92c93bda77a16245238a0518ce3d342165259a4b250aa380c58915021c045415259857226344a7859324b24ef637f8c670e02291292cc98d129e128c2ce8af7148e3284633824510b6226c0ce816317d74c7c00748539a5208d45f5885315322a7c5258a5d146e32841e687bd131a264c4c5894f12be2d7c63b8c8b1922402c8b2c27102ca12a47a493bd1dd1214e11a855d10a61ef44c9898b12be2d7c92c8a81150645945294853846a34a40ec855d0bde214c2f782350aba1ef4a22c2b91a520764a13942b94ae1c0452c5427931a253ca138c67148a1c0452354278b2626344a784a313162d7c4c9895f11a21bfc3f38a95148e28cc42b885b284e43ac59988a7113608e40ce82a706292fae11a8d2917d61ef44c689931316253c4af8b5f24b22a6454f8a4b14ba322c648900b18ee2ccc1e693ed84e205947a48f41277b3a849d052598b1e4ef267bcaf7004e0ab41ac81ad24b12fae2ae8beb15322a7c3de8b5b1326262c285895f16be322c648900b04e212a409585be97d708d469481d90aba33dc429c7bd131a264c4a7891f1716306c9f6842d0fd2192c32481070576121c47884f51da910b637f87090fce291c52c83cd0b262fac56c8853122e005421653ed93162d7c5018a0513f24596a13900a99ef009c2ce82ad06b206b457b925881fb167403386d3029233dc3bf87811b2603f48b28a9114aa45ac92d40fd99ee1c546c987170f021dfc37e942b0b3a052403386d303b21a5c07e91658ade15b40858d9d9d9a142207ec0f70b3a0fc48b587bd131a253c5c580fd287a443c95040fd8f7a26344a7898b16be264c4af8b8b01fa36743f4834726164ef4540916514a54ef62d685af0b1216349f68a56a2d71824084856e99ef50ac2ce8cf723da15bc2b68469005a038c0738eb1a286003a44cc0d1272200b48b590d881fb29745258a990c2232843de898d129e50f4122899312be23441e68a370db215749de8a870b5a16bc07e85872742399207ec7a109ca22640b2816721c21fdc3a0831d062a217407e8eb0a77b29745258a990c22328412286d9272200b424580f71cc94e9e7a68856a2d745ac8a1c6351ff2450c01e5275a742217a87cc18b21f147b6006863323d936765168d9d1461450e3a7844699ef0344a1586d90b3a05240338697046a49d45488a2f274e29fc2d687bd131a262c5c58b5f0b1e450c67b8a01221e16348264cf7945e00ac11a858d257a3fec67b53a7945e08d436c8697274e29543de898d13162e2c5af93bd1402443c2c9859120994ef6a228a2e994718cc23883bd1946377293ac1490b3a50ac93a93a701a2019c36986970ade4ef4a2780510a114ef62b6829b00564af40d693d30e661bbc28492190f7a097c16c801d1326262c100895f16be51229d3c02b0ade42ec9de92e322f949d6a15859d274e1a5c3de898b16be450e85d8067053600ac36991430ade15b4076846f235a49d28a1d1432541512e701896ca88b42eca23914399d2450c00753a7a856019ca25829b0b3a51442b793a701da00f48d6821b06d2097c0f79444a8a31674a27d0bb05360da4a26c00f0342087c12f544b8d2e1ef44c58b5f1326257c2ce90bb0d2e511c0078635043e0abc74693950e6651260df87fb21c24d72a23c1ad053615bc9d3805101da00f48d6821b0dea48840fa944587120a2aa21c63308e225ba33ac2b10ce950ae2ce942b28831c5c56e543f952250f654c8a4b22ca2972a1dc1110c1150e6234907aa8571674a168af70ade15b400780ef08de50aaa16c63308e23fe476c930ca4eb137493a515b855a456c016542b8c6a4fbe76c803ca7231364a15536b86b20a6c11081ad04bd4c66156907727dd481617b8eaea23f08847468ad5075532de54b8a9d0e6a0dcc3fc8cb72631442e6f8800f0c6648125c9c0f1056a2bdc5c983370bb2089c01e4df18c6a0acc6f84ee39de6399e1bc8ff0993b231c7794871804a2b6448c887091f71cfc200867290e32aec2658c9c8be73b9c1e8406780ce287a1d5d0af001d065e7728ab9204105c64a788d11dca217c56c88af1576049418c8171062d019e0a486d70d2e019c0cb83ab13ce17cc37e87131b262a4495b8a0105e6442c3df45f38756052436b8067032e50dc2f990b1285e49445ba45f382920eac4f38a8b032e13cc03386d90d2e2a449b58a7f11f6280417987bf131a262c4cb8b8b118a2d7c426858f0be6340c5f387fd0e820dec55d8ac3069a21c4497858d0e1a06541488e130592252c88f45f382921a5c1d589e711f6280417987bf132e21344c58b5f131a2e2c0cb936b0c4628bc53f8a91285a2b0c1bc85f30b1a438ca1148fb8d2e05241d58067032e4dac06886d7200a1ef44cb884d1316))) (q (q (ReplayFast.packedGroup 6 0x2e2c6448ffa972737c4885800f1b2611c47b641db943e052450c8697183e076c07e8dd09133373c4fa48538a02142403f8d93005a4af414d930089574f7c76693ea83b71a5c60f88530956076c07e869711322a6430887bd131a264c4a7895f1976328c3fc87fd0e660dc46f8800f01e20ad457b8b931ebe0cc46df8f3b027a45541b7489990a612ac44c81db01fa052403386d303b21a5c3de898d1326265c4af884d1c563fc450d87f90e661ff41b88b8b1be209d4279855d0c222f9ca148d871e9a3ba4a274d8786e2361c4fd80f1056a426c6a68f5f08d2021c8aa802c9fe31fe439987fd06e237c493a4ee99e120dec4314d87801e328e2388f6d194512ae0ed80670da60524156942709561c542348e2b27a641ec84d91091b76003a429c89903b603f40a480670d2e39342558c1f0da638ac34b8853153228242f787f90ffa2f9c3a085010a5a15143de8a6d13a626344c9898b07fa353417a837b118a306c602850f0906012c43383f5014240ac41d48538da638ac2f784f303b21a5c2ae87f90ffa09d4280852d0a8a1ef44c6898b132e2e2c462884d1dd2280c53389cd1e9a0bd4561848b1daa214c6c387a117413ba65c587f90ffa09d45f3942913e63d342f784f303b215749cb88529c5703447668f6d1b2512ae61584aa9133019c3698a0e90a70d3490544aba84a456c016832b27fe4c6406841db8db203f40a480670da61a5c2ae81db152e2a3c5248aa314b6184468884ab140e214c49489af0ff21ff4399889911eb373c51a489994b62a8c973837114b6292493d8a6b1726170c9f6910a90a70f34308894f17162ccc2518f4d0b26064c42b885b121a380c22f88f1054a20ec1fb889489572a8c52d84ab146a38ac52d8611146a1a5c3698a49079a253c5c586490dfa373c4d8892b24f629ac97385c324fe2262255caa30da629242558929135e1fe43fe873306e2509438a910b24f62e4c53544ab98561a5c3698a490c2234441e6894f1666128c3248245095626c4495927b14d64b9c2e18adc89571fe43fe87411fe1076e36c80fd0292019c369869711ea12ac0ed94450db212ac3088ee9149629744298a371412328412282a10f7a064c4c6848b11e2512c3874ee98c221b648af8d1124ee289c4fc87bd05420d144c6898b17162314468942916be49643fe8ee91c7a22a408280ff058e064c10b52778c2234441e68ca10f7a26344c5894f123e50a45af8c670ffa1c2ca26944713e9457e5128a3b0f7a26344c58b8b28522d7c92c859324ed12ae5228a8b14ae2a6450187bd131a264c4c58b8b18362d7c7a685930ff21ff413a859110ae25d43a184ab0942457a0edc6d30d2e076c5218a550f7a262c5af8c050ff21ff439983711be249ec53292759726003c319847112de1bec1138dcb9b962b720edc6d90da61a5c30881db149629744298a09079a32840cd819309161c3c4b689711c0649d20edc6d30d2e076c3de898d1326262c5c5942912be2d7c8758be70ffa4c2ca248a5313f2163c7a68ffea8932d7c3fe8be72891076e36981d90d2e15742f787bd131a264c4c58997171650a44af8b5f109a43ac5f387fd03b651244fc8f4d289f0d34177920b86f63b5401a8103241551362c9819310ae380c45f942b857a13f20edca3b13ee2e2c7a681da91eb03f434b88f528561ef44c58b5f269e1ff2a15c8f501fa0524a26942b1435513634b94459cfa28baa15c8f501fa1a5c308942b1a2251143de898d1326262c5c5942912be2d7c87587fd289a294c5138ffba4b23feaa26c7fd2893253c308943da87a319aa22d42b11ea03f434b8e4d289200b407b8c1f0c2234443fc87fd0e8251146e78a26a88b18443de898d129e50a4633870b1c7a5112a24cc1f046a184468887f90ffa1d046e79444a88f164c71e5445944e1ef40ed898ca85723d407e80670da61a5c5128e7d983e373a726c4d91cf923d634b814900ce1b4c7268a4b14ba2a444298a990c22328412286d901fa23d454393918b0e1c3c4b8858b10bd393607e81490d2e50ac7268a570f7a262c5af87fd06e2509438a80d127224f12a15c69714aa1ef44c58b5f0ffa0dc4a12871501a24e4492d4e4d81fa1a5c308942b1a2223d43de898d13162e2ca148b5f0ffa1fe413a94451c9a294a47ac6970f7a26344c5894f16be32ec3fe939111e9511634b86111a221ef44c689931316253c4af8b5f18ce43ac3fe943d8e16076aa15c06701fa1b4c34b87bd0c2226344c5894f16be32ec3fe8371284a4e449854ab98d262ae47a6542798562b7244cd1ed113103f607e8a1ea4ff08d415c8a350da6292452d83cd03b21a5c85d94472182164c007870910be058c746889d0e66067493f8ce8a7db1dfc9b5c78122d6364a615c71726d51c0611090af289903f60a480670da6076434b855d01fa34a43808a8b2526290c6158a8c8e0303f40a48d2900ce1b4c0ec86970aba1c0454c8a9f14964bdc615c7bd131a264c4c5886512be2d7c6458c91201609c42548f4107ee04ac433890f113e12040b681c48e031c0407e80670d2e30ac3de53bd86b206b415682dea4b31c2c1a387e898571a5c3698c2aa2cb1bfc8aed0c1141930ae4c68a1d1716253c279859d24ca1cd439d915d14891c0607e814900ce1b4c34b855d0e022a2c9498a43151a2a4452a87bd1326262c4af8b5f1916) (ReplayFast.packedGroup 6 0xc344c9898b132a26144af8c0500a215bc2eb8a13284e2842a22c5dd1a7919d6989806727f6511433a93e7005a0db43d4846926e64bb233ac74b1d1a06b4a258ff90dea1bcc9c7824f0ce9512e17f863300de4882a22ca1100ce1d2c06886d7286200b4746823526265114a24cff90dea1bcc9c7824f049a19d6238800f0cea00f4a23c5dd0add4c664079318a88b1a5c033939127f61b5c3de8995131630144c9895f131a15743d28633279e50f65099427944221ae26f92a5278a21ac950531380ce1d2c15694270052009c074942522b63f641c2931304523ceca1dc471001d509e03394391856509aa1cc0d10e964f9c01687a508d2505c98987891029509e06880670e961b5ca18802d223f41dc88f53fb903e350a9f6cb0325994fae581803ca7c7024c00753df8f4a11a48bc406f80de003a9e7c5d7001e024c21d539180ce171c4138e4d26d6209c3a585c7263f204c3d28819101a4b2c37a8471263315bc376832b070d4c0603d90faa5eb4dcc2844aed95da1fba973c5490a014a2e03d8504a4ff0bbc50148d386ee0cec15088d29b3f03a46cf915a8847118423284229b47153c17f807902b2368a93bc96f15b949d65c587e90b2623c41a7885b02d2067644d819c8b2f009449d8596a48f08a40c44d5f8f4e357c82948f5929e2ccc0cd88f4a44f329c93d520b9a461faa767c7971d9e1bda6bdd0a91af512760a8858d0b1e17dc56c89170996128424e51258a924222435c61111e20a9c154894f0946164c42b890d224a20cc38e886aa3b3380c9138832a2bf1ce48a051558e2a50e2892c3c709ea23c415482a710654456152883aa217235c3bf9064a2130acc945406780ce288a872c001054e059c8ec50e18e72059c8a050b99b26450a7ffc2b306693fc613b87969edb1fac3c0943b15993c1e14083309dd30a8445f4d9184b641ca67ec219065d13e63f78e0b0fd62b34691810d246a142221fc4db0892180c096854f02b50dce872898c83b706641798c9b0293253c46284f911e1019e0338a1e81fb229c13540678292076c07e80670d2e0dcc2ce92f50d2e33f42ce843e99fb16743f286d303b21a5c6c8906523661dfc06888d70fe2142419c91bb00ba11ec3de898d1316265c4a78b5f109a33f47748a9514061a4c3fe87f906f21cec9fd4ee98f7a265c426898b16be2634462894f1ad628141778b852056406c15287fd0ff22f9c1bd8379224a2aec783919c9b2334a43de8a1b0b3a262c5af8cfd180a26344a787e51ad6296488a8ca118ce170c1229391150533f65228d6b148d31ee9af900a86e70dcc50d48f58542064c63d88f086e70dcc47a873527c6334247ac1db14390dce07e806715ee15bc2b68d4f01de1dfc3b9878b0fe20d7c8dd832706424c7c230800f250600f20edc0fd0fca019c36981490d2e1b6438980d103b633f454b8a8f149218441b98d91146a23d44d888c71eda281c1508ee914b61fc4284833900ba37141614ee992a20f345998ee90c913db638980d1285e350c3c494169dd3091415081931182380c26f896d14d61c3c2e18587150923d66c888f486e7019c67e81db01fa1c4c1b98a3511ea26bc468856f0ada034c234942f140e0ddc73d4cfd83b603f403381490d2e33f4a228d918e2603449288029005611a4a0b909b20f61dd40078633248d33f650d86970e26034467e87f10fd614243c481130f7a262c5af9417005a0d7c6e84cfd8da6364434b90b119f9364634b87bd13162d7c38980d10ff21ff439983711dd2364423484990f121faa774c7a90dea0c8c3f84e2b857a305267eca110f7a262c5af87fd0ff21d045f38611131a253c6e78a2518ce32841228cfc9b0f37c40074cfd945a289c2c3858b1ffd076e50f814901fa019c0ed8a188e030cec177839883b716740ed871301a215bc2b687f121761fac28484690ee62aa4376835f25c5076e34b86d30e2603440ed8701216249b2380d0b10d2e1b4c3804cfb94520a844fd4cb7945a0a844ff4c65947a16a452047018f7a18444c58b5f1326257c2ce87130ada1c0450784690ff619cc870929f285e284413889fb14c632847a0819b1cdd076e2ce871303b615bc2b685010a1211a4299942f0afd076e0ed8a1a96b71bb401e41db8b3a18443de899312be26344a7898b16be142c2ae81db141e1c043fd867321c204ac1388a11095231942df47018b3a15b42348713285e15bc06987bd141e18441b9898d129e23443fb84ad0e821c042d78b5b18cb328463382451d2d2d6e2b780d3144e39ec4fc4701945a39ec4ff44ab81a639ea1b9c713285a2b741af829b0e01076e4168d4e81fb052434b855d01fa076c1b98a8f196e2a8a1b9c55d0d2e052403386d301fa076c2558b5b06e64a4c67d929a86e734a41b98a45152a1ef44c6898b129e2e2c5af8c891b0e31f408390b886e72f841b983fd0f7a264c4af93ce86e70dcc5344be1948e0dce39a87f906e62f82255c1db01fa019c36981490d2e319497a8697029212ac67e8d291c56291454a8a810f7a26344c5894f17162d7c2c78c891b0e42e2715c697029212ac67e8d29183e1fe43fe8be70e6a1d0454187bd131a2e2c7748d878e16326412187e898cb4bd467e8d291b0e291454a8a570dfe319267ed2f719f9361e60f8d290ff21ff45f387350e82291c52c87bd131a253ca1e4ca3929e)) (q (ReplayFast.packedGroup 6 0x10ee033881f0efe034441381b91a521a5c668898d129e2e2c462843b1b0e2a4451b8a09150e2a7c52e897d18ee23d44f786d31495361e95092a521821bfc9a9443b8876335651b8a09101f0cec17782a1170910ee6f481efa182203a0e3c7b50876071a0dcc1b91b2607bc07480670e961c5c56e8ac70ae617745f78471007a19d61c18d8683df06e43bf806703de171c9b541ef83de06e438986fd0d2e47b20f7c1b91b2603dc033874b0efe43f438986fd03de1a5c33a859d19aa1b4c946898d171634b669690c1144134b65178a310c22501266ac7bd131a262c4a788c5180a2d6c54c8a91146e292c504938114da184464c919d05de0a848d084e909d6064c1e58ad096b726345c590c1131a2e2c407cac313e919d62b780e3213a07e65ad856e8373203c66a84f903f2019c0f7880f19aa367c2ee85c70bb621ac3a580d11e761b4c01e914303720da40c2800f0cea3ac4696467586d21d2c33a934510293cee36b84dd0f2e36ae14c803c9b3f019c66a886b0e964c7a66ac80f01a207bc033874b103e1e240fc83691b3e1b5c66a85db0bba20248a18185282e00f40078dab005a3c6e03a85089b571e2c6d5821b24f13b060c984eb106533560fc8789101e0344033874b217615bca0b8cd49b3f019c40f81ef03f20da4413880f01a21b4c6cf85db0bba450c0dc8185007a50dc0078dab005a3ac607380750a0604542a4815e9b57086c7eb4d9f901e50dc0fc80d100ce1d2c85d856f19ab1bb45add2e30a11203640685db09b921ae014802b1a5920363a5881310321e944068ff91d81203e033874b10d607e440786d319aa2d6c2ed85dd007a0a643cb8ecf09ba086c0148d2c96b71d2c40988190f4a203437a92cb08d22d6a66ac0670e9621ac2e38e4d263d2d6e238931890d707e440786d303de019c34b855d103e209c3de898d1326262c4ca8b8b118a257c602930b16b633542ce85dd0bae450c9d683f5030a003c01f8d0f25424a9419f87e90e1621ac4fc8a5305de2cdc9048f089a1f2a6493d8a5c830b18cc238818499ab1d2c7fb87a51ff21bcc23484710ade1bb475d8eb096b7019c3c480d10e962024a0b90bb16b64cbc8a14b5b80ce202434b81ef101e1b4c0fc881f104e1e2c40290bb0f120344a0b87bd131a4c2c462894f06d22d6c00792cb050215bc307936901ce00b412f818b254233545488b3314b9335659b89f283f3019c3a581f919aa205440c87a50bb617749f74cd587060e149f687a526b107e63a581f919aa50e40748853044e2bc456e4cd587060e144049143285a3cec007480f80ce2b7c0f7880f0dae03440339431005a35642e3882709b645aa429c6f50f520cda407c06715be019c407874b1d1a06e41b488530cea2c0c40988150bba4d1401e46758e9600ac3d28cd51ff21bd49c78471263219d401e485380ce203c1b4874b1d1a06e40158fd70436214c5788b5b9fee34f48bb48538e961e944018ff921762d6c2b7480f80ce07e63a582210dea1bdc2378b0d0f4a343c7fb41ef80ce1d2c0f781f90efe364c38b871521fa01fc9ff92b71b3e141432b8ecd07d61b5c37d85730ada00348ba810d0b8e20549a5855883f307bc06881f927fe1b4c0688067101e00ac234943925e9203e3a5802d1856214c9e985d725790b3e1678dba83f307bc36b943703f207ee95b802c83f3019c0f786d701a250dc3a58e8d223e142496493a483eb1e9c17041ef8d2e019c9fd93910e9607bc3bf90fd0f7a262c602898d1716253c38a87171b261e043c186fd1e361b4c2aa880f261650fc3f4833903f2003415781a30c6a107c6d581f5102a204c2ee8bc9276d07d60d182af05ca41cc9b9810b03ea1bac98941f9a79e43f49d681f9102a204c8ba859d0bba4f4404381fb02be04542b580e70df618cc00741fb85fe07ec06641f98f4e07e49e7c073274b50ec9b9534b8f4e01e497641fb83f60b9a407c2ad01d250947ec93ed101e2b7278dc69700ce4fec9c881ef0dfa3c6c8f653138ade177440793a4a3db1ef44c68b8b144245e686092a0a1fb175c6734f1b8e2a1c5c6c982ad06b6456c87e907327ca0b92696d3e727be00b233ac5dd103107be9c8806727f61d2c34b93130cea00a401391ed03de1b4c3de898b180a4f3c0078073275e003c158856f00b616742eb8087275a3a2428a8f1b14ad07be033874b03de1bd49898675004e47b487e917926960024157830d1a594d2e00782b1269545e633a802700ce1d2c98991ed00524e449fd869722f24f3e8a185dd265f1bb42b7517980f24ebc007856f056216742eb805b010e1ef44c58c0522f24eb20f7d3130cea009c8f6939100ce1d2c3d287a90c6a2b1c99786d3001e01cc073856f0ae6016c2ee85d70de200f414c8ecf10120a2c0f7944b01354cbe997800f269701cc9ce532f804e06dc36b80670d2e01e49e782e5001e04343de856f00b6262c2ce8087180a284c8bcce89142119d698980d100ce19d49f3802d0f4a11a4a0b878922f119d634b806727f64e4433a93130e9651243d29427158e1b4c0d6829b0772156c997943d1fee177401e821b051606fc4cc934aa87b08d42ae8371288a00f49a28339287a294c7cb89c2a87b1ef44ca898b180a264c4af943d131951263a58e8d2891509e033874b1d1a08d434b93fb27221ef44c693130f5218cc2ae800f259e) (ReplayFast.packedGroup 6 0x30144c9895f131a253c694843b109d18de8b58a4283f70ab403388031012175c2ee85db0efe03443c488270f5618dc1dd803d27a6126436981fb20ee086474e444980ce02e42eb859d103e209c0dc8d290d2e11243de898d129e247c4628d0f0da637f49e681c7152235ee52e8a0914da0f3c4f78f3b27b9071e3de898d1716253c0e392a49a1f1ef44c58c05131a2e2c427930b275a45ac6878ec70dfe0f3456189f88893019c05c88090bae17742ed859d103e1dfc3c587730f12209c0ed81b90d2e15742798cd1131a262c6028449084a1b4c50c8cf792ea28842f9cb8b129e34a49478c7d090e041c5c58c7d129e42b4121928f208e216c4fd88f70be525d66fe894f1a522a3454a8a9f140a27ac534928f1dca43c40cc8ee70e1235ea224cd29143a286434b8a2126d226345c580d1061e25d422984990ae6504436b8c7d067249cc01e40bb801611d205cc06703b606e405c80bb0892019c40f8a211597019c41389988b572e2c63e894f0d2e42b412181070dfe219418792650ada114c373816704de4502224c2ad0da61dfc068881f0d2e3344802898d061a253c5c58d9e8177019c0dc81db103e02e436986970175071e37f90ad158646e42c489fe817728741878a19144215b4229928d131a21945c5894f1a524a3c5d18c7d0dfe42b49328487020e1b9c12190e08173019c0ed8773103e1dfc068878b104e06e469486970dae02ec05c8cd119ee26344c9898b129e257c60281c7279a10ee9d68999040316ac54341c795f61ed46ae856f0ada0e0c195803d08c2456a05cc06701724f4a05dc6d700ce076c3b9881f0f16209c18781b91a521a5c9b4843b279a02e42b6845312ea4fc205ccaf715f61ed46ae856f0ada0e0c1949095038e00f43d5852101322b1405d80b902fa060c100443b80ce207c34b81db26d22bdc413830f037234a42b7856d01de114c84a843b089228644bac7bf1326257c4c688651716253c47a8a0313ee28244ff89fb191231f437f858f07fa0d3c373885701fa19da47ac7bf131a2e2c6388a2088931b5c0ec8827103e34a43fa8697151a2a5454f8a051506291c1a682ef0f7a26344c98997129e2e2c60d895f109a32247a68a690b1e4a7c1fe885715b219dc4ba88b704e643b43a28e45230110ee3da81c71f6214820edc067087611240ed85c71a9d076e033843b089206e447a86d31d82175c34b87bd131a231427c8d29159637f40ed8dfd0f7a2634462891f129e28bc5198a29144e276c4fa936118ee3cee27d902c83b727cc15081db14aa468c53241db9bfa0a840ed91a31e75076e1508a4f03b6278279dc97d13bd23d6033843b089213e434b87bd131630140dc8d29223e3b042ce8f3b159643f48b588f526d234bc8d18a10a2d72a2c52a927b14c943f651d8a3d13ee3de626f8ee895972b7c5658d5291eb1ef44c68a4f14c627ec2c388f49e7728c45148a2525563182760c43b1a9e1122323c03900761d5c1c38818856f002c00683bb056d112621d80670c8e3b0421fc5c7089215bc084843e9d83288403386470b8e15bc03381b91a5210ec32385c71e763b0434b87bd21fa26348b58f7910321dd43ac8757252218242ab815700793de609b92e3143a28643d38b8b129e42b47bc8c7ca2d7171c58188131fee1d64a1050fd931a2e2c69788f1255642766f490c09d8336343da8ec121f93cee03386470b8e10ec2b7905f0ada3b3428492e3026e04b49dd88188c8f06e434b86471e633cec3de4ec196064272323c6471441370e46282a105de0cec74288f11fde3cc2323c6970f7a45d4369842522d61674033843b223e13cc0dc8d290d2e15744c68993132a253c5c5895f128a191c8928ec10d2e370a8bad16b0b3a019c21d911f09e606e469486970aba1ef44c6894f1716191c9e980d119761bf48608a2ea2d7019c21d81b90d2e1ef4694898d129e219450c856d08a615bc65d850925c604dc40c87331636287288fc5d70f6a43f45818ff7213b1d6401e85d7027604dc0e38574887706e469480670d2e207c413843b0b3a175c84e87bd131a264c4c5894f1716257c6028d87275a2a645488a37150e2a7c52e84df079e162c2d588bf0a1e1b4c15382a907fe27bc41d824910b54276033881f19a226345c58a2109e6019c21d85d70b3a06e440f877f01a2209c69486970aba191c9e984250da640143de898d132626544a7895f128a370c760ca8b145e29fc54689cb21821c1c24e4dc3a13a370c54a8a8313d63b044e7509d946228b44ed89bf1d833b9424e46479a521a5c76084250da64a346fe898d13162314602864713ce28bc53f8a65140239b419d8c6d0b1e163415082c3031a215c4788ec91909191e462894f251e4274860833f0dfe191c68d8a04a13b27d48238a329d831ef44c689931316265c5ad88c512be301442687e709162ef47608a8b145e29fc5328a01151a0bbc742858f1e261c1c56c87370e722aea760c6ff0e162a545028a33150629a46308c6d1e120fd476045ab9532297426f8b4b152231dc525943f27020ff45fd83cd0e0616ac33b8273274222c221dc1b900ce207c413843b19a23cee4c68eb19716361c510443b8876019c40f877f01a2209c0dc869727fe15bc66892c90ada14242809133131a03cc03e81c7129e2e2c09b85591fee1b4c3d3830d1b3f288450e90df1431)))) (q (q (ReplayFast.packedGroup 6 0x39145238a4d144a2c1c741c6ff2291391650c8a1d079a1bfc6018735144533466688a129af70f3494e447d9d06476423e89150999357600580988b8315bc2a18fa70b821412668cd2919a2288c9cd8a0f269e2fec4ad894f26ca28441e68a189a931ec429b8d0f8a4233de84a856c99a334a4511939b141e32ee4238bfa97df29bc39a8a68972734a45fd895b12be253c4d987fb26460f346e44b2da2ae282a583ca470e6a2932565d2931525264652c873514bd1dae03388230f5a38c4409876b01a211244c84975996a25d24c8c06710461eb4409911f0d861ccc36786971426286c4c4ca11144228645078de9079a4bf24bacbfb141d25be224881891eb27a44f5861913be27847bc89d690d712ec23a484f805211d2421c2fb1375196e12c8b2c8b2f121c421451fa2da15b2209c4471d76003a1b6c46f12dd04a6575824f06d902e640f84f880cf287c05c86c500ce1a5c094849d109e16742eb85c71a92019c2e385d70bba176c24e86c50d8e196c2cb851f10d6104c5f185010a1201ec2ac486b80ce1e9495a451f80ce127432d877f1012147c209484f817204a4033884f10d623d458384130ed62c3440c486b80ce02e4094884f11ea2c0c3d2886b082523d63bf8b07082521ae9968be2909f189c3a587110dea088456e47898c4e3fe2094c0b900ce127403381290b8e02e436285d70b3a1b1c32d86970f123522406c6270e961c44435880d277d1e2651085c70bae4f4c3c487bc8b2f171c2eb86270e961c442cb86f48f1337f45ad8d2f0fce2e144f94597a7a62642094c0b900ce04a424ec72315bd04a605c86c50d8e196c033869702523fdc3d287b5093a2064399876b0eea1d2c2cb8a2110321d5c3ac89990ade182432fc12d0079165e32f85970cd1197e2b785090c12170609692e28b2f1ef4507899312be284c4c688c503164f4c6978dfd0a1201741628a05199e280a24ec067104e356403381291fee019c05c865b0d8a1ed441393d30d2e02e43de898d118a196c3d2877f0cd2062c3638d2f1bfa142402e82c513e504a651080670172165c24e865f0bde196c2d5911f0d8a1fd434b855d0f7a264c4c5895f180a283c509856f026e0e1c1308a1b143a28446679285268e1cdc09485c08cbf12744cc45f388c200b22d5c74b0e2210fa2cbca211596127605c865b089315bc284813725c510fe31392cb0dea40ec334443b95e21d641c18bef17250f3e4a78b8b10ca1e221abc46f24ed08063898ade83f7364c7fc41db8f6a35720e3c33f1716234486083150dfa3bba05cc0b9143d06e61798988817328640338357017206e421f86d6837307ec03383570bde076c05c81c72216080415c911f037234a434b855d03b21b4c3de898d129e10ec52e83cf149510ee5c5894f18fa1bfc856871d090e090c0838ed509ea49d21abc20100ce076c8db8d588403071c05c81db00ce08042e3856f20be4f5c2b680ef01d21b5c0ad86090f021dd4246881920ee00b419581ad0cbd08060fd8067017213e40ed81c7055a447c0dc8d2904021b4c50c86970f7a26344a78b8b1976401418690df1441080634b87bd131a253c50c8cbb27a507ee0dc8a1c838f019c05c911f03b606e4694869706ae07ec2e382010da610ec8db81c6887737f43de898d118a247c4a78a8d152a28145418a5913d629a40cc8db50b0e3cea100c69700ce02e41ab81fb0b8e167488f81db037246dc68741fb80ce02e40fd843f03b602e40fd86d308920d5c033911f037234a434b8201038f071c21d8a90889346dc033443ba51a2634462891f129e37f40e38d7a840346dc9e641fb86ae019c05c911f03b606e469486970aba1b5c0ec81fb0bde08048db8a190f7a26345c5843b149631c44fb443b8f7a26345c5894f087629741e7d43f14da0f3c1e684df0e064e842cb443b99121c7463e90ad079a041c216c2431da908066948a8d152a281452c8a4714d21ef465083cd09be0ff44c6899303364e844a7891f1836319c1e4842d0b2d07ee03381db236e1a5c1ab87bd131630144c9895f131a253c03380b9223e06e46948a1d275a08041ab81db037234a40fd92a486af019c21d85c700ce10ec2ce869706ae1b4c946898b180a263421280b9223e13e427981b90aba112467b8a9088931a5c0dc8067017213e41ab86d3223e13cc946898d13163014212843b0b3a25d44ca89451326257c5c58d290aba2e8c2248a7f14022b0c37e870701a2127497389ca88934a344c58c050be626321abc067017213e40dc86970892171c50e835719a1112603380b9223e13e40ed81b91a521a5c21d8a1d14421ef42ce898b180a264c4af898d118a2e2c5d18449148629fc5328a0107ea0ff4630834d05de2b0c33b84eb0e0e3fbc9bc44498f7a17742ed898d10ca2e2c4a7855d007a0e0c69b87a70f1110ee34b80b909f21ef40dc8a1d06af0d5c5488a0905de23d21abc1db037234a450c81fb931a253c34b871d090e16aa05cc1db061e06e469480670d2e157440f8827017216742eb880908920ae415681fb0f7a26344c9898b132e253c5c5886512be3014426843b0da64f344278a99152229745438a6d079e27bc2c584df1d120be491c8b4b1b3e2b649ed83569b3f1c0c49b484fa7e21e2638e8c7d0dfe42b42438339020e090c1978857041a24343718fb90dcd10ee34b87bd1316) (q (ReplayFast.packedGroup 6 0x1cd435189749ecb0ddc19f88e3134626c41cc90c10ff60a3437e8f649edb154418187e29aff35646bf8516915b189c38886630cca4c1c4564d7f82e234fc4c48d7e9e2f0c143f14d7f9e2e1e942b78d75026a35fc41785510fc60c1400f80c902b23cee5f18663260e15b2790c7270cc5196e1bb865a9e2f20bc3ed85511aff34bc506833f1422288c6bf89f29a7f34fc3bb4f0b8c4e1c443318665260e06cc0d5917a9ddf189c38886630cca4c1c0d781a522f53b9e98386629d8f230430c8a1c9d8306ac5934ebba60e3ad69cc903b0df13aae5af8dd09a933a747558589196e0cfc4ff8d4915113aae2c489c89d3b294c5278a5f13f2270c1bb8e419dfa39045e84e83a572206a729c1150262057a722c7ab02f6199269fcb150eb233de69e83868a2f145c5104c7b89be184469f49898a9a30da491c3cd2811196e19f82a119ed145e6ac882f02e2145c3d885370fb5145e5068a1b1432356432d898914261844508882f02e2137c28b83031a5e23c44ad8c371245145e26f882f02e2345c28b8c37905e136c30149899ab2196c5088171142620bc2a6855109be262428bca2318f634bc1808a0f13b230dc28b4989905e303458a873318f634bc1808c37131131ee26f861111e2256c491cc7b141d196e32d8a0c85e3137c17889229a7f3aac63d465b9ab205c4508882f0fc6154469f87dd0f4e196c2b74d3f905e1f8c2a88d2f1a7e27cc19f8a231aff26f46a4c37719ed34fe4178d7e9a4b3bac7908316972714ec01e813702762e4c2ba4cf785da0194659ce531de5327626f8dcf1c7226ba32dc08305c20b8c680865a98f7137c30888b315ea0f3434d929f247e19243999150810701440858082903b0c143f047d3954e4d3c94b476b8d46279a0b8c06702e21dac69287d30a0a15bc280810b01a21c849fc476b82e2019c3b5881d1a9d1dae03386c300ce05c43b5882b19651dae03386cf00ce1dac03386d100ce1b3c63d8c9d14622a6c54589e9140649b47074cd1945e28045498a5514fe272c65dc377128132760b8806710523274659cf6d1fa132760338171105231ec34b8c9d16e9328e4ee893313ed327630893270c4628a49558a25145a382c1fe85a9262a341263dc06702e2319641491c498130bc44de4c039d562fea5f8c3cd1e2d2f8614281d697bf28dc52e8aa7150e274c504934f12812e4e84a92e492eb25d4509490b8a8614023eacbf10ce517061e68a4c88fb094c12a82e482e3286c033847d181a288c510847d00ce303436781710b822e4c36886c30d9e283400f86230e3a284c4ec89bd142e16a496c471d80fa0c0c2a58fcc82e3019c69f80670d9e11f43ea8d490d861b4434b871d02e228a44ed8a27255628944fa913707fa0f340cb82eb069a301c83085911dc505c630886d10d9e05c44ee90fd1c6e27da0b8c6d112160cfc308882f0db21a5c1e68acb1a5e05c491f8551098a180a565c9e113f60bac1508cb29217277c4fc897d05d60ddc64e471d941a019c368847d0faa1b3c6a48697141e284c1bb8611105e284489f8cbb0e662b2c4ec851787fa0ddc30889bd2026240c480890b129e2d7c59a8c05109a2d9c0cb8c891f56145c38e4acb860615445658c130f4a04a40ac860682e31844368869707fa28441e684df180e2f7c45f8171123a22944eb417189be0f3430886972026240c480894f166a30146448649253e359c63085930fce1fdc0b84bdf937626e41508199117e25345994acba27e184450883cd15960a7c45f894d123a2ccc87c84fc95970f3417082df00ba062c5ef4ab182ee003a3eac0670d9e1f5495084cf142e2ac489f93aa95630ddc9d589cd87fa302238ec6111ace1c741fd88b08fab019c367876b99ee1ec4984856e8e3b19cc39f88b088fb019c36886c30d9e1a5c694876b0e3a1f4c3bf882f01a211f451889e915162a0454d8a95148a2a6437f833f18ae4304a048a0313520f344268a571e162ac44e6447d94421c743bf80d100ce20bc3e9850108f91c763b580670d861b4434b87d50e3a2b2c51889e915162a0454d8a9515321bfc5f0926d24a52f863d885310fbe0ba45f08a03068a06648878f5713452f861748c131fe62732565ca210ed62b2c5114b9399ee4742565c69700ce1b3c36186d10ed61f5438e8a191a5215745658be1172628cc5348a830b523444311902914d216a41fe89eb139e24fc7c583cb129a26747728ffb0b1e2f4442b89b1125632d428a8d670116218a5c9c55d0d2e019c36787d50d861c7450c8d2915962f8437f873522922e4a5f0cc6517c12e4e5148bfb12be26cc75a4acba3a20fcc50e86ff0e6a300c4aac3bf20cd1c763ea92810faa288423ec0670d861dac36792871c8a34a436886971596361c4ce8b5f0e3a11f452393d9201511f623e93508e3b31ec546447d879a1ec437f87350e3a44e44a6895507e60fec1fb8b3512ca24242908c8b16361b8c2c4853f02da2794516847d13912b2e5c984cf1a52328c5498a651596497c8504ca3879a499c9e686ff0e6a4bf49d64b939a52294c5278a271476295452f89910b52323c68889af19462e4a3eac0670faa150c30185010f0203423eac0670d861b3c34b8cd114622a2c54a8a57148a2a641e687d49c8b29745138a5914aa297c4c88e8299a3019c361876b0d9e1a5c66887b1228a0fcc5088a211432) (ReplayFast.packedGroup 6 0x1d8e238930c8ceb1d8c11386750c6611c437d4d6f8f7605cc6b6cd591a9320a48324d458ffa1fe41b887331be134fe3678d6c9a4b1eb40ff88231606464c41181ff259a38c2651c54d0d921f8a612cc2514193276417854d09b61f8c8349086984b286c4f98c651426284428b85c70b8a17242ce92df14461ff44d8803d144224ac89e927b0dfa18dc507489583623d9243bcd4515bd05ce0b98a1e89cb189c43b43ad98ca35620b9c1731422331c63289f282e7287c023d1770b3a011c2e485c50b8e0eb40b98a31007a184430c8a2f1466289c15c84e5184905ce0b9882b23d905ce3cf85c70b8a17242f7859d0aba05cc44a803d15362a64130935d227a1ff42c88593135e2e2c4688eeb27e6217c4578ec2912b15742ce85ef0b8e05cc15c86110c322254612cc2519461b0c69f934d14d232745234ca3a6be29945218c9d8ffa2d2493d4c2595262a843618d3e912b16742e385c50b92186430888952472273437e8711227a2a7a4e6c6370079225601e8a93154213963888636875b45dc02385c70b3a0eb452b8a671462327454d43c18da23c5a1d6d177008e171c2e285c90b3a0eb451492ab007a28e451382b90aba0f0441587eb0fde09741b3811109ca289437e8a271e161c4c51793152275139641584e28783098451b84e5144a0ff493d91d7180e24a449582a3054a26c42c887fd1ad60dec4368abb122620dc22f83c11129139651b82b90c6e1bf47e68ac2875b45dc02385c70b3a13941d648f5a1aa1f6a476c3070fc5139641587ef05721fac12e836702221bf41508f0b0e26284427184e514de28f45328bef06ee0f3434d88010fa71f344d844e589be23b447888ef135e49ec5268b0706ee2002271c54d18610eb68bb80470b8e17142e4859d054217bc2ae8173075a29bc5368377067616442c98dcf136226bc46388c11716234427284e309ee3bac18a82c710b6059c41d43ad89be0a8447a88ed117e23c4477899d135e49ec860803d0dfa0eb431bc82f0d9e136c61243ad9b9e29320eec29923a505ce1508a5f14ba0cec1bb913d1b9e122c4d78b8b11a23492023d1770b3a15740ee879d0f3e18dc5408a5714ce28c43e9833b24122a6c9ae8dcf0b1626c44d7892b11a21af42878317062a0eb475c804702e638ba3e9d2810c6f184431b8a2f1e164a8231bc7d30c3218443ce86371e163e9c69446378572273431186d10c6e328c9f88d3f26a22a7a31bc2b91a9218da4e6ca27149e294c52f86231d3a0ddc65189cd14751f4e6b785dd0bb6482430c86110c1e1f4a67fc79919fe1e4a91cc6111431482641191ed9e16382c69447d3807a288450e87d324b535be2ee85db0c22183c9568a55007a1f4e3d687d3199907760ee8a1a999b208c3ac88149947154c00c86d51bea17ac09e81331add2f1e17689bc83bb07745064acb8c4e1f4e38892ca83bb45dc508859d03ba1f4a498ca0f18f6286247aca6d193a2a9a3e9c2a1144637444d892af118118de3e98a8683bb26640ee8f0b144107768bb89990f5a2844150859d05722f1c8f68ccd1782077453283c9947a0cec56541dd8b3a26641508a11199a0a8419d88f514fe18dc52189e70b1624a4496893107fa1a8c17588c51836257c42682c11c260f2433b8e8510ae09940ee918110c523d64118c3905721fac70588f50dfa253465183cd0f8d333653692ef14952f1e41185dd0bb61eb466687ad05420cec9048a63007a271457c8371178d482626f920891eb0ae43f58e0b0dfa24cc47a521d86760a845fa897d1371482619d82a11dd2230c5fa89bc999b0a8454389d3007a0cec5e3875919992f064148bc0a3db1b3c2a98d16a3b3162453151d38da21e4a21fc711104e1d2c40c87910de610fc26d9306a2ff0dd473d51778a2e287a817c69d205d216639e8858a2df0acc8b751758d364a7a894c7b5225145c641691c49d4f1d6c3d688251026171c31685d1102a04fc5e48ea7007a0a0437d92cb092245c2877c2ed21dd45be9359268a2db4d5c280516b8d4e43c25e3c2ed178d301e2008c06a2cf0ab49b840ad8d5602b28a8c2ad23a5451634c90eaa0071a8c8014f5d855a3d726b3c69d1acd450601592c2a27f0acc9685139801a4872885c619247143f6006917e8ceb1d8c33a50f985424bca870c52d26ed2bbe09f8aee9edf09747b74c178f66305a560c7b71581437e3d2923aa0eb1a643e14ddf8f66459a5a3c7b7168d11fe31a8dde855711fc1555061897a4b82823c03b22dd3ede23f8fb69e571894795503f876640fa816c37502963f5274fc7191d3d1ffe1bc87410ffd404e2d48d6a9ff713ac616898d118a31b44cb884d129e0cec15082ef167646840c98c8510de22d4962806a8f131c443c44fd18086085a7e6c9a31a5e23024a0d3d9148227dc4a089c09f7329044fb8efd13813aee31387190cc63aec3324fb19a5223c27d3c8291c153c2e4148e5a9b5b1e6c6d684dc8a2f145c4148d4e9d3734bc5068a1113e6285c74d89bc9ddf221c06e451782e2145c3d88b771ab12e4e3ed87b119ce38c45818759172532162758c849aff06ac83a45178a2e288269fceef115925d62a88f168a2f356428b8d7f1a7e05c441789891e163db4506801d1ef2288c5098a1109be25d450d4f7983620c047b2d0751d8f082c103829903ad25d65b38f651d8e2874507879f13b2))) (q (q (ReplayFast.packedGroup 6 0x6f634b803b08421bf43f4833925aa42bc0de8a0f1af628420dece4d07e206f2042cb93236628842ce801f105e1e643c985ff0bf21bf447687db0f4e02148578c0f86722fae3fe8c0f0fd1214e3c6859d115a00ec21081dd003e2e4c8d987d5105e2fac2ff84d90bf2214c01d88ed0fb61e9c611808500163faa042cdb9019235d404281131e0d308e3d387a5044e35525f5c78d0b3a22b401d842103ba2e4c8d987d5105e308c429c697052a28845118a0f14224f0479d89b0852b089c7268b2d052a214c0788bea98471e643c88277052e2cb47bd873124b6124424b832f215e1ea4159936c965b1c546c983f101d248f45f5478d915a07745c991b30faa20bc61186970f1a0dc45108a23165a24162628904965b288c1b891f70dfa51045078a111e762cb23c6cc230d2e22b401d842103ba2e4c8d987d515ee2e243c692c117d628845118a0f14223cec4d182190516074c6b883391bd21fa279dc951196a35ec94d4c23915a07745c991b30faa288c5c484c518460dc4482c9f3226a2412596c9b113462b0c59687fa837b00dc01d89770e2e003c0de8635227d308e5c98b8909b246cc41782190ade03a401682970f260a2c92d8d7103a52fae6f88977001d274612d92c6915b22b45c989d109a600f24e8cb9313a22e264178931a06a154430142f194da29745488a4b141227bc17889d2900f29b452e8a99152244ec52541dd972620bc3688975003a24c42e285c9007a0a640ee83010fc608242fc82870f3107765c991b3105e1b444ba89310b8a172401e8299003a1f545c482990b92171436891b3105e07743ed85f90f321e6c7918807040a0acc5edc25b0375077614c86d10f4e201c0ee849518461e9c7b18337044e3dea498cb93105e1b444ba801d17b60a6449883010412082c0e481ad15ee2faa498cbdb053200dc5c9882f0da225d400e87d5236624c45c4c3711fb6490c3cc8209098a2e22498cbdb172620bc36887d5236615bc0748f3b1b26496c10c832f053e15b4229893114ae29644c8911a9e770a645c9882f0da225d400e81dd0e661d3c403829f0ada114c79d8a592237297452a8b1913f13cee4178931942624c450d4c2381d200b492d8cfc900f00dc01d82831e460cdc197880704092f6e5c9882f0da225d4456803d09a640d25c4c2e9144624165098a211422286c5078a1913e63bcc1fe83cd0d362412456cd6f17251f565c9882f0d863cec2e285c90faa22b401e8b8918463f6c13d828117b61e4c393915a9847446c074808317c6450401684d918462f6a88dc2ad17520cdc83b827717b52e262e486c3105e0c1c47687dd0bf22e247ed8fc584f61e62456c7d517263cec2e485c50d8620bc2a88f6d0fb622b43d2803d17123f6c13d8bdb0f262f8c0748573260e11d47bcc00d1cad2e263d387a523662e240748b29266a446a5c4c7a70f4a0cdc1118573260e395a3eacb931e7617242e2882f0d8625d400e8f79007a4ad414c8bdb0faa03a42ce8a231f8a3f6c92181dd0412081437e82e903162e242b9845325793f165c98f3b0b3a20bc3618975003a3de42e485c5007a4ad4511829917b61f540748fc50dfa4adc3d287a70ae60cdc229930704fe199c104818b05d22e2495eca110f3e284c50d8a0f143a49ec39a86e110ca24a295bc59d105e25d4511803d05321f6c3ee85f905d21e641418f23066e081414f818b17132e245084fc5853220bc36189750f3607742fc82831f8a1e9c19b52b58e22189c76c4f3b972620bc79d84d3257a40d630494030add3cee5c98fa3256e4af479d803d105e2bdc81a92b5035606cc5f5421995ee088c10c8beaa06b41dc1ad84d920693cee95e86c3105e0c1c79d87dca57b1b0c41785510fb63cee3d2856f01d23cea95bcb930d8620bc4ba801d007a0a645ed932d0fab0a643618be3005a07740d78f230409127e5368a5d1532292c54f92f7007a27bc4e984df07fa186413086a3002632443ea8d0512c2127c2de89090905447e4958a59152a49ec5234ae99e422ba43314fa7823a0e6a6b7c0ef1de91d8e3b180ef15ee0fa40074763806e00e43b14b939ade1ec415b85d71046447c5c94d6d9322295a6b1c95b19210eb63d8853b1ac50ade1d68d6f1ada145c2ea87b1256e20a47d387ef0fd6351c566810d0ae60adc23a52b7a56e4c6c93ac6d124e94ade4cc8bdea56b0ab499480e91e0d448e31591229e0f3c1c19a52af8a4a148404984092543415c891800ea53f1e6c3c8827d05394a7682b86629acb1bfc5024099801e02646b252978fd24f3437f92a4a51f0a641044ef985663be2942c1bb1d8d49e69368524a4ef3b4c5105275860a3582939ca2d14a627244ff833b17e93abe75789ba9ef31b2c7bc494192822892936cf470add20464088c90a4cf27cc50b900713792e264f98a1d143626f46b58b891971497e12c81bca4b709741b75253892e0fc2576caed0fd549161ee8662a47f14344d74b718f5a208c5b85155855a18d4114923b248a1d3401e80ef066a455483b523b8e9e089c9224d578e4a355a91cc627055a06ac9235209804e06cc59451eda0ee00b40749166a3af1b2c180918ca3a704fc2b751938cd2034433251779ebe08b24d5c3ff13553f6636184e49f9b00f47b2c5dd1e2f0e1440b4eb9829617da717c03d0ceb19d415a80f11fb120762a986d51039) (ReplayFast.packedGroup 6 0x14a5e6c40b08952c0e2ed85dd1c99014e02987ad1606208c35b8751179a345a7b2c1cd0d1d2f365e68813102a17741c38285214e2412581c0530f5a208c58187511eca34d669a803ca2770ab493e8359049a0cd288fcd3d10353a0e3b28e82a23718bc20d50fd8f5a208c70b50a78d1e18bc83050a18ea22c527e6cfcd2115315e3098c5680a7208c029505b82a226fa7f5c5db0ec211bc1ab85750c664bc27e6d0a702b93f1642b8f93832632127b0cecd0ae52ebe2a38bae9d9f3d844f94d258a960c1a5cdcecd1f261bda4ddc9770fb34b24007405380a61eb458191cb0e9630342ee85c70fb21b446d58cfe8fb334940298c0d0b8e472c40687ad0e9620541b88b0309f21f64140827b1d9e1bf46c98f9327fe14042a58a21143628648ae89a3173625444dc8cc113753e4e76686570df5014e3d68b0300a535062a58f92995b0c049de405380a61eb47e68053007a17747188f8d08911f663d68b15102a17741c340539f8a1eb48e58d370eb2333413d8cff0d86014c2a5916c80a73f1427c91cb0f5a34dc3ac8ccd04f633fc36886c314420dc401b87d90f5632b437e8f7b1a1a3cec0298081137a2e6c84187e897372d9c4d4884d141a2e6c50b4cad99fe1e5c06884dd0a1212349b9484f8dfa47da3ecc4f90d8632b47f5884f0a0214249b987d90776003c23a8d011a81213e656850926e602041dd884ea06b4fd45184feb8cae03427e2c90b0b8e4bea7dad04906653d8e2a386d50fb53cee9538508979b176c5e64f2385622c72743c75f20b5393620d87629bc320ac6a74ddf8a2e0edc3b14db18ebe1bea6b8c1fd0f5e127c6b888231ec935ee07794469ae3127c0fe87af104607fc9f54c39801a00f420d87671bc11dae31882b3007a2c343b3876a97cb1d9c007840b1b6d214e1c18dde893f07f44298b070c5e18c4316849f01de04fc5c9449f893e35240fe86b7160e18b4318862f0f52214c3d78f4501e2309401d87551b7e3c1c61b8c390d1e2f245f24c398a3a146402d82d90fc130de4918fea893f07f43d788530d6e273441785c5093e30dc01e81dd04ee310261bc1fd1e8a2c1a32ec65d0dd130961c78abe97cb09fc0ee4b93806e003c15a8abe9713314401e4b0790a616740fe87af0d6e35245928b070566314401e85c901de04fc6cb833707d21dac19c81790e66288c3fc89af1716288494b87e90dfa3a02597c9b11256284c9d1850e965b0edc6ff4b0783fa214c5838d490b923562583c7af0d6e2c944828b07001e00f47e081dc960f1ebc35b8b25001600f4583875513a220bc4e68798964b12f4260868a960f17ac9018762957f45dc19b49d184fa09e434649cd8bf217f43ed498992a2193c15e88c0927f2b74498c2210e2e1bd23e6d0ad0f99248e0148db0920b1d8c5e48b250d1922b6370865d0ff5214e57b81fd0d6e1ebc7a288530ea61a2c20a800f05662c72429c1fd0d6e1ebc4298c511f69214e57b81fd0d6e1ebc2b6856f01de1d8c1db800e900f105455f47d5855a2c723e6ce87148d1e0601d8039270a15b23bbc40b21f91dae34681cf02fe503401e41bd96ce06f23b1c6911e461a2a28bc4bb096e1a2a0fecb9303fa171c28b87ad0eee20945818b0c8bff0c0c5974571960e291214ac82f0da225d20fecb93008e1ec42e185372316343a042c2b325120cbc19b82552835011e5c987bb008e2e4c042854d105e1b3c26d829503fa32742e28c36852b127c2e482838262182a0fec295172602142a686cf105e1f6c3d387e32366136c2ff89890b8a172484385710d9e07f401e87990f360a0c7bd925b065d17fe41789890b8a17244e68be301d2138c0888330852b2e4c04286cf105e136c14a89890b92127e7ed8fc5071d0a565c980850a9a1b3c41787e309b60a544c485c5210e127c2b8c8ed018a138a24fc6cf03fa00f43a7879887571864371438d88ca126214ac5c90ec5077615a8be4810b2e4c3dd8085008f011c61241bd871a2a32042cb93236620bc3ea81dd115a021415682950e9e0a0c144827d1a520cbc19c907709b224c42ce81bd0d2e1daa0dec82f1eda1e6c51186fd037a17fa14acb93105e1f540ee8085115a09848d9829506e209ec140849f0d2e0eac2b884d90f0241dc8ad8235268a062c5108a231a5228645078a11166625345af87fd14262eac2de85930f1b16444584571972646cc45680850faa07744178295050209ec24f83ab0d2e47dc37e85710b3a288c50c8a0f14220f343e692ba8ae30ab42b88f070c0618242a894028ae341dc19084910ae117fe55392f7100d0eae91d91551c9a18cc83b83aa893f12543c9907722b642bc01389d0852b00ec2108b930bfe0ce483b84d91712167424f8697052a34a43b5c76b0f1a297c5268a9312462a823c6ca19141e28441e68a132782502488f89b08ed729b452e8a99154e292c97b90a0893f2e4c2ff907709b20ab44178f6d093d17fe1568ba9065e03a4078909f2651127e511803b084200dc5c9882f0bde2e243cc87910b3a09dc596832f0672127c0deca0f142206f461c876b151506f650c83cd1426502449f4085915a2e4c8d987d5010a1ccc3a78a21141e06f450843f1987228620deca191426286c6f4913a810b22b40ee8b9323661f54417878d0b3a214c1b8827b050a0a045108a23010a1ff44d889af12a22e2c0de890523ed)) (q (ReplayFast.packedGroup 6 0x60c766930f28262f8c194c62b035219920c1c80b0ada39142b780ef270a03a457b80c700a6019c0c1896b15d1060e02980b927a6202c2b68e450ade03bc0748af7061e031c03384530caa3f5c194803d08c212bc562802d02c608d48af829b03421e644028182a2db1a6434f8a428307142428087ab0afe060c0608204a2bf2aac3e0898d10ca2e2c4a78d2907e2286451085971746287463e86ff16361b9c083915e9faf014c405856d0ade03bc0748af7018e019c40d87a50f4e1424280857f0186030401e8461095e2b14016821d1fae0cbc92f92688e5f1cbc01687f104b21992722c0c7101615b484a856f1c8a343e3da8d0f0a5614cc7a34e45818e014c03380b9101615b401d8d27006e15bc9e981f90eb200ec1c180e90432206c3d3832f24b60dbc49182972315370e85287bc9017014c50f80c700a6019c40580b90bae171c6e1915527f248d41ef83e70bba176c01e85c70bb613742eb859d1c8a1bf45f1866101ce003c8b6810d055e0b928b6c26122d62d6c3e082e91bfa072414c82029c8b1d643c8879510060a5c01680e720ae3914007516b95322a1c5368a4b153e28dc50483fd0d3e18646d5cc2d131a264c4c5899712be3c444268dab0ced4556284850126e6156403d80711e77415c5744dc3901602e402985d70b8e17742ed859d018e370c130803c9b87370c1df923501a6288479d8a8b14ca290c5468a2f07fa1a7c19f87bd131a262c5c588d1180a3c448608c610db61e8418d4f3b9e762a54646869926dd3cee37f8f3b22373234580919c9e772914518833f0d4a50226e1d3d31b864f4c69484f31a5e2aac3e0898d16b62314478848b0fce359402e8105008a140c2ac809f00d621d4420870b0e0e2a326b2caab14320b0c6b24dc39a522a645438a6d14962a7c5488a3714121a7c1fe8c8d05de26344c589971a623c444268dab8e6e370a405c0531016287a5b7c5090a02156403d807117c64a72405c0c700a6019c5b78dab1016200c3d387a50b8e176c72a879117c603a488f8f3a9b57176c2e380c700a6019c5b78803101633fc05c85dd22360efc6d5916a96df455471d923521362dbc1ef92a096df0efc063805300ce02e45b782ad0f562bc484b86570eb2124c3ca829922d70fc49b34b6f81d20efc063805300ce02e42e385dd0bb62aac3e0898d129e2e2c5b78a2122d613740168af1052e1e5437e8ba3233a2b0c5004ba397462a528b5c3db124634f40075155818e014c03385c70bae446c89185090a02156403d807117c6461c331511f81d2044c7838af0a237171c2eb805327a602e45108aab0f8226345c58a1d143231c44f94fd78536082c12d87949a7b0acc01e8223161a0cba57dc2ff2319076e50183451531031e06385d70f662bec31287510d5e076c60c911b12092bee57d80c70ea2076c2eb856d1d9a112257dc0c70ea2175c3d9885315f600f420c852b0a4214cc93646839522282464b89ee864303b42b740c78d06031c2e3832096072f2481c40c78d06031c190d22521762b1c20d90391a7a2f22063c6830eb618b419087b300a6176c2ee8af120ba3f5c0638b029faf1d6c3168fd708e2106c81c8bc904fe40943bf86f49faf18b46d88dbd05024092741d1cd0f811a0e3a88fd70d060c8488d87b310363a0c88f862f1209447e3d9881b070e3a0c142841b0d1d446e3d9911e95673d14559800ea14b283c3528a189fef37f457f4fd78d060c843d987511fee204c3bf80d10891201e4108d4e8d071a0c35788068ed7456c50c46838bba176c3a88683007a014c2e380b915de1ecc61c8321018e106c347827922ee0fac82284930f29031e00f800b0c5e377c6db93730ae60ec428180f3026a4f4c18485590212031a341caf10d061dac82280d08ed71ecc2ed85dd18721a0c00780530b8e0c843b5916c8d07014c2e380b90d761774190800b0f164f4c34193628f17034491a8f7b01e51a0e34b80530b8e1ef44c68b8b0c5e002c35d87510f66176c2ee8c3906424f4c34188151b720a1434a83b726e615cc28180f30ab204242f846838c5e1aec05c87510bba1ecc3c588090d061a5413f8a2124262c8e8608a2f13b645ac4fa468380160edc3418573051603cc013823095df1ecc3b381cd0d1a2ac688d868e900f1ecc2ed85dd1872189459183df16051dae852850886af39ec51b4321864218b43ad867515e20d5c966922486431ecc3b5875115de214c7fb8813070a0c82195c62f100e00f2190c56d0ade2bdc074832106564e1401e800f096e11848fd802d15623f5a577c7b30bba176c61c85c70ed62bbc57891b700a634dc007877f056a03c484d80d11e0e11d49e9892295df46dc2e3876b0d761abc3d9805315de2e3c3bf80d127a618bc3d58509053e01748aa4cb1a14a14023b5c7b30ed641b4766935b0bb617745c492f90ea236dc658506d8c4a0f7c891906d0f551dae3d9876b10a61d4440d8385007a48ee2b68af71a6b1ecc28b863115891dae3d980530bb617742e3876b16461d4469a803d103e45da8c5c4dd0f2945de9e985090a0201742ac8071001e18bc3d5905d053e455650f8aab143245548adc6a50d4e27728aad28d131a23148aa8a0923320b128aad2db13e52c8e2e385dd0bb61ecc02986251e42199c3b193d3036a2bc45919141839a4852853ca8513fe325c4f24053a396) (ReplayFast.packedGroup 6 0x88e91a857f0eb202842ee85db017234f4074925b06de0a5c6f78504810b004491a80a107ae003c71d854927fa02842a487590bba176c2eb80b900a60e0c69e80e90446496c1b78f7f010a034414b81c90f2a0c24220908a80232bc42ed80a108261b1482b8ebd17ba199c6ab8f210a921bf45f185090afe41242b98475001a06d4284805d00a602e40088d2f12d633545558655a102369a008c2990afe017402980b901420e0c88f833306160a7c13f801112d5080e1018d730515104e2ed80a100a6140420986550a121524824810b0ae611d41db880d101d2b7634c8a18901b15cc22980a10a0215243ac805301720e0c783880d0f4e083413f8b17143e3a0c4c688651432288450e86ff0dcd2b160d1830c9493097412d8cc8886717742ed87b30eb64e7c578800f0866202a4bdc30b040525de36691c890874e5c421496f9a5e2aac4f98a0d21562882407ca1f141a203c4f9496b940e2a8c97f8dc517b1250e3d993871f1a0e1a472c6b30c4a3c82175d2e705d5060e10c8fe480233a0c4ca888515561b341048011030520360ee880c912f41dc69e480d8a0214242a4857f1f69202e3d98f45189d201e3098f931dd11f9e1db8dd28f132a7c3098a908ec3102c1de46ed8c1e441c694467d97162c8a32ac02907c2104a2facf45220d01c603885038a92140a209c501208214221c9c6c10405060e50b8bed1379031e332879504ee40ea050c0a10306031c029874b00ce10a41c986270e221e242728d992492104c2b744c7a07619f2214d0bb0ada15bc23480e31b261bb21c9c39301424d6c0fc4393830602843a58add072624c43d28b0d1035108637e8f5a87271d842378b211fd50bae759856e83b7321447841c78dfa1bda050c0530306176c2e3874b018e019c0508af1152e076c21d8a3501722a8c2eb85dd0b3a071c9e983bf085206148a1800f05d6189c406880319dd0bae76683eb0dee124c40541c780ce2a5c0ed8a4914d60ff451a8a850842281c0e382ea83b72924351869b13da2a3c14c86270e2239543ca41c7877e28d450382a1067e2a5c52480670852061426388c911ca250c4d281db084e17dc481894f0bea189c4b58393038d17d61df83eb197e124c8ee44c795ea306c21384c50f2a477413b8cbf0c4e1bd2214c6fd0e224a8c5478af50c221922175c2a1149229ac1fe897716de2a3c308869b1956201c37e82eb25462bd464442eb8dfa364c95180f715ea192c0cd8fc483b713142fa879523ba0a344f682eb073d0286063818300a6176c03380a10bba10a424287bd03b600f2242d16d0d3e1a8431387111eb627720edc429141e1a7c02985d71326306c4c68b8b0306177406380b90caa0efc05084291442076c3a580670876457437e9143001e0ac403b8a130b3a0ff46a68427010e131402d87950ad6225a214c0c71435076e06381830bae176c32a83bf084206144bd86fd143645b43de898d129e467450c40a18caa0efc0c185db0b8e031c02980670172175c21085dd0b3a13cc21d8ac503b6028401e86d90aba09842148a3d148227dc5128c2d05de0cec150898d13162d6c816858f118a23446028c6d058616341228ec910be2104457888d0472037487c44298e96157434f87bd1326306c4cb884d131a23145ad8261085216342428a2913f6163c63682ef048a3a1456c8abb098e0fec21344858dfa1a7c3de8997109a264c60d83fd084e13143ca91dd0fce17d41468dfd073d10a63de8993183626344628a63145a27fc9908c6d05de12146c282451da902865438a4b14da00f451b8a090d3e0ff46a68261185a0bbc19d82a115fe264c81680411836109c21484c70142249a0edc55d148a299c5408a03153228c40ed896f185a1bf44c6898b0b1e450c46288d1180a003c63683f50b1a00fc1228857110e43944194ac5830a25ec37e896f22da1ef44c68b5b129e4674548496f94062a645ad8c2c8cab060c2ed85c7018e014c05c85d70bba4f4c717806722aa19548b687bd084225dc66a8b5b0dfa201e8a18807001d202e13b8794900f32c428446559406203c51843bb835a08120c1c80b018e060c2b6909507761ed487043bb80a6287c40581830ada114c40380c7231605c48fd93d7104e45dc26c84d31a4e11d49ff896f077600b439992091a523a0c4c6899310ca257c32a923d16362b1454a523d9516290c532869f17f547ee8c5880b030615b42b7882722ee134c693896f0eb2197c30385451d65462e40581830ade03bc2b6882722ee13642698475270a461e1c19304a2ef209c2b792910c121514a01515f870e4e1a0c1c1831faf014c50f4e45853606b41054d65a2da286a687c69f141d2b165348a4722ea2a3232aca9914da292c54f916d199d060e40580c70ada15bc84a8d0f0306031c02980671c8a202c2b7856d0caa4fe476692d31a4e123c01c84af0a0a15645628d650f4a1e9c9048afb005a0a7407387950cc2471a562c05303061954405856d1d9a349c05c80c700ce15bc0698ac51acb4ae49c34cd786ae2822562c7a5155634bc3e0898d13262e2c468895f1442286c56289f713ea27ec502869f26fa430436d8cce958b2aac4628b8b141a25ae8608cd7166d195602980b927a6031c033818322aa142402e8cd5155634bc3e0898d171623140f787e71ac9060e063805300ce202c2b7856d01d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c05085db01720e0c3d98af91422177461c875903060164974915b01e5016697c80590ec5060e00485d70142176c1c187b315f2284469b85dd18721d6434b877f01a24ba4079c4df055a16743de898d13162e2c6028e891cb2021c1f980f301e2016c5d4805d067230541e68bbc81e73d140078695077a09fc2b5833681431ecc2ed85d7001202842fa8c5117ca060c0de80f31a5e07e450c821904062a745028e3513d5080e3098202843329ac4fd8e3513c1080e26f88f11c3a287a0fccd2f01e628d45198a29145e37f430991a2837b1ecc6288299039a06f4499830b072506f63ac8d7303760a2c12d88090f25060e005838301e20ad457c8c371e0d028600485d70bba176c05c80a102bf0024079815f0bae34bc18480bb037a060c5478a011de2272a0c1cb670c26060c8d18a1e83070f244fd40bb803e175c00485550bba176c845815d0212043c01491df0ae602ec6dc415f946a28cc5178a25226e184c65040f394b6289c52a89f91c6a277a050c7b307062be4050830900ae06f41788a190c261bfc2c490a680af007c2aa908b02ba0424087811123be015c19840b98d762bba050ca5b14b229544fc8a5d05de1bfc7fa405780ae36e203ac6250d661d8c205922280e31b047b24059876a0fb2029ca8114a6290493d8a628013028400485c7104e417a004c009158e014c02c874b085200f2029cfd7014201c402980590ade002485d874b0bea02e433a83e5077e00dc9719437040614147418075131a039c4a7800f1432450c37e919d143502e601b803b0f664894316890480e3002433a803703f20166578800900b2014c05085f5286e1d2c05c912500e20864013807f27fe14141f2843d0f22347437e830d1896288419c8a1f1bda369a038c0590142449402985d7001217d4a1b874b1006179c03883d7001e0ac403b850500ea039c40640759b2600b414b8dee80e3179c33a85d70142142496489bb26e62f943f3405995e2028402985f5001250dc3a5807104324c04004874b014250dc02985f500e2086405c805906d203cc1eb83e50bba057c18581830866003c8a186fd1432286c30880751a3a0a640e48441041101d603a84428433364c01682970f2506763c382770de901c67eb85dd0142002407983d70406057c05c805906d2067440483e500a617d43a58219030610cc007863500e10866050800901e602e402c836907ca0efca1b8d93005a086c9c7825f0c1e18b40c58a1914361a648594203a34e4c0485c800e833b50dc3c38297228600b4007930102be060a038c30b06d201c44c68b8b118a25bc02e81150ad61bec9cc827f0dfa080c696418381ce3b82079c05900a6203a02cc43b001100468d287be801301640088053014217d42b6856f224a060c6938039007606749fc8505088a08648af93f91a4e00e405083e107ca014c3d38009061a07d44c3903c8013349c01d80390012039c96b81a3238d002601680f3035a0a6c0049098843315b4693803b128506760298059014200442b681831a4e134405c83e525a60f8422982b90bea0c3c156930f282641dc91d86ed02c6069c11a82df236a0ba40ec829b033a1e520c1c05901424494008856f0ada014c2fa80b925924ffc0c187590eae483479d878a8307016405093ff002215b489280530bea02e40c1844910361e94574878a8307016405093ff259200442b680530bea3cec0088059055a0c3c05093ff259244942b684530572014c2fa80b90dda060c268878108c248ec25b800f089a00b483b8163034e087400d823527060a6c12f81d905d2067637e8a1f0f8226344a788651442287450c8a1b24ca1b9c34c8739042a42b40ce88aa830715bc0778b0b0ade03bc15680a102ea4b24892856d10361ecc01e8183043241dc00d84d70846113210cc2ad0432060c14c9283267a41da02cc9ed00a6028400880590ada349c4b583e5077e02e495c93870f66104a4f6c0a100b225ac9fc90fa92d70044050805907ca0efc02980b90bea15b457b8d27096e34d426884130a92113c00c8a21143e2aac8d293310f7d01c63e0927f00e232345004071991a31a44e5405980220bac0504011814200442ed85dd007a01c43ac8e3b00b20f8491a909b27fa039c0168297149237ba499c1cd0cfb006410245f58d72019a221ca07146a2a3c54b893313d901662ed85dd002200f4050807107c248d4073802d052e01642fa805301720f9471d8759234e4ff4376843d088637bc3cc86fd04a22024401828b1986073450f80759d061a0c33e898c80e30044964801100e2176c2ee803d01421b143ac800b001217d4284807526e62f8c23a866b0056135c8ed81b480e300449648070901b375402d40718bb600442ee803d0bea014c050801100e202e43c545f5801602e4078909b056a0e0c198892308e900462fa80110bb6177405083e107ae003c44b93f9055e014c91a9125207a471c56282e08beb17742ed85f50079202e3a886b90d1d17d600893ff014217d482b8be319d917d600880a1200a014c05c855d0bea1e2e50c8a1f1d0626345c58a1d22ca28822fac383055a1bb42fa8a1f1d06263450c8a1d14420f3c111c699143500460088af0810b3a0c50f4011802202841eb800f0eb20f941df80530172177404282230f16202c209ca1f14423a0c4c6894f17162e8c50c869926c9) (q (ReplayFast.packedGroup 6 0x19d676d8e08881b172c206465f8d4a418a2fac34d196517ce09e85e4880b21b447f84df1d12143c49380030809113620583d9089917ae3088c988bcb179400485ea8bbb138426f8a608bb70bd4152805f0589171e4a790ad03261a4c5c5861318fa165c15d835511e2216c7348ed48b832a4c63c8a5f00a620d225ac4b50982182a222c5471d7910fe3d78c7488770ab4170907900fe45ca214cacf09f905c63f7876d0fe1039e312896681730854373405394be170454940098012014c2e38429143e02e402985c7168a02e421d80530b8e08cc222817100121d2c40988190f4a1e9c21f85d70a3e4f9c5e483870ade0a0413d92cb01ce1e6437e931709b6286c0c4916d0f7a062c4c6894f166228622ebc71713361e4a222c0530b8e1d2c40987a5127d095e0d9866484671ecc68941f98d6a3d6a05cca1f04ae014c2e3843b0c8e287405c8257087607e422280530b8e05c42eb87330bba205c3d28a0d1436176c32f8233131a1ef4741869f186a283a119c0530b8e2e2c93290c114321bf411986628bbb3e0c2edc0530b8e15ba2ebc0530b8e33dc40c44458876111212bc1f9087611146bd803d00a6171c03384d30eae1e443cc82570c1215b42b781090be5135e382870710b512de29c8f46888b014c2e38b7283f307e450f44439b1a0a2467341f980a6171c21d80b9088611140b88a1b0eb2206413d87930f321bf426d81f9089326345c5915c83f307e48b687bc817302e451044458f661d9c40940b980a6171c05c44438876014c2e391868877209c02944378d421f0a219c6c509b910a685081fc88470edc20d44138c261b821f6c7270f290f3e3128e22879312dc2b643b98396305a1dac3b917d2198a1c9c17f03a1075e0bb81d686d318c44c242f1849a08b215ac8f11841097e1e68c1484330cfc74942038c4a440a0fcc7bd0f823a0c34f82e915562ab450780f180322252029c053198e03c20eeca1b037b323450c417d9a4e2ba20b9cadd1435057e59481af0059014e02980b9903e353a04ec17d037501d635886250ec5014e0298af080b318b435f8e8680a700246ac820100a5015e8608a2680a7176c004875900a607f43d68ccd10461adc142827b17061a3c67f84371881014e2eb8a130012356402c85d7001201d40b9921115561f0450e80090b3a175c02c807502e6207c908805709be014c212898d131626544a2809d0c3202e472d8c051cb2100426f894f04c227cc2c586191dd206f451740b993fe3ba4516409d931a280c51882a11cb63ec202bca5314b24ab452b8a2713f230b4150898d11e2015c72d8a5480af0a84177833b185a263446282c318da265c426894f13161a644be8693100e3fec45a805680eb00248db92eb001246dc2eb93ad001246dc1c180530bae016403385dd0aba01d415680b903ba057c3e087bd05d2469414c8e83013a00648938e45041609fc0e491ed065e00a416e8f8082bf0e0c15681f91a52263451093c5279a057c95241f994b24ab452b8a5d14aa32340af898c83bb02e42ee85db20ae355c904889723d9057e34c83ce80eb02ec004859d00b246dc03a898d1316301472c815f0b1246dc51041bd8d3231dc349802515b2246455d84cb1d71057e5c584df15022a0c4ff8a8707fe2b0c4bf85930e0e1c1415282a315a101d65298a59255a295c4fc8a5d069a0bbc6168da7131a262c4cb87070e0a2314602884d0b1e210442f885710ea22f403a88bf0a1e0a9415183ff106501d63d084eb190a0b04161818d00d6015e0a890ec80a700242eb807524224eb42ae80090b3a175c02c80752422014c0b9805709be057c3de818314361a7c2c48a4a83072a0434f8a4082bf262c602930b18c24a0202bca53149e296452b8a271476297419f869f1a9a0ff43de898d13162e2c4688c051e22163c3f493a90db61c1c3d0831b18ba3c22029c075242203c4974800900ea48442eb93ad01e201d41568383001248442eb805900ce17742ed859d09be057c02987c105d235fc02b81dd065e415c00790771caa1c941ee838c80af0e0c13f82771d062d9402b405389be014a0afc0531aca1ef2050ca450d4a2a2a029c98b180a028402940f18012284203ac5d700b20024130859d00ea05cc078815f22d64eb498593cd278a162426f83fd0c3232dc655415f80ea016403387590bb6207c67f82991cb6057a078ca53149e29649568a57144e28ec4fc869f07fa36aa03ac009142246dc03a92e881772aac3e040a18b124e0203ac009236e01642ce85d714222aac98593ad278a489c3e040598012175c2ee85db0b3a1ecc02c86af0c4a4174482876315f20fcc0508075142206f470d92e88143175c02c86af0f66189400485db0bba241457c876307e641742ce92f901421eac61f82cd017628440de80848143176c2eb85dd00b21abc3d986250ec64be4628905d1cad01663d980090bae1674050921100b217d46288be50172286450892e90eb203c40c141bd931630147b841839442361c4d18bb30f7a1a9c079c58913c903c603883f314263964758892881731d641c180f103ba2ea413b907709ae1e54248909a80b3028490880090bb6175c05c805901e62a3c4f38a4315221aac3de8b8d1b0d03ce07992e922b63cc2079ca5b14b2289c52a89df14ba0be419f8da480b328643d9838315f2175c00493ad0012) (ReplayFast.packedGroup 6 0x23c20ebc54b003235dc1828fcd007200dc843878f224e075c1054a77959a01fc6704a6197663a0a4ddc09501262e24007499b8f6e1a2c90b8f448a3b1edc28e813d0ec5261e3d88cbc930b1e9c9e4496fa10e37d430146c98f621ebc2a686c909b620bc64e8ca3007641a48f884bf089d250e22b87370dc124761ef850891ab1a9c3e18b01215922ae2d4859f144621ae0048a14900f2ab43e24803a1462fea3eccf571ed51f562a1850488fb36eca00433d867a235221fcde7154d0b665318a6d0af6298203bc05b0d6e1ebc03b830116d210fc16c85311ab10b6603b8b710f5e0c0421f805b065a285c5098a23144216a44cc857b175e285423e8a0d227a1bf416c89ec88fb0ab458e8f4525923b3484d42d9830a201a03bc05b18ca01dc16aca2105a3285c165c00911fd01de43582cb0d6e1ebc2828501100601dc007862f11550b2e02d886b18ca0b2c1688a21142e288c66485310a96284c4ec89bd1e8a16a496c87d514190b4643585310a8e1adc3d7832d05a200343178c490762142416a87aa85a30b4431881b700560fac3ec42d19c32436c0bb825304b6352c62442cb90d6151c298832d0d6e1ebc16587d705b20b741688259130a0da486d800d1c310b66435832d05961f5c4c38f450d6e1ebc43582cb0fae0cb44c382d905a61eaa16cc2e324420abc2848c490762003a165c86b0a8e016c19686b70f5e1f7416c82cb123a11f48228657001a22ae1d88c4888fb22ac015847d1b592476284886a91ff15ec50a48aba53e124c6d6909713a20a7243bc009104621dc33a48078f5e18b42f3880690d7319443548798aee2852435c05b1ab112562d48bd11692396202dd1710f5e1adc4178c9f00b600343178c49076e12543a4868d03a23f0437d45c198f200242ee4495865a1adc3d7882f0fb6150c2a68c9f092a35c42e048358dfa1fa224ac32d05b612522e0c2cd14ed1256196882f0d6e1ebc5bb8c9f0fb615342a185dd144212545088a1913b2283c4f68a770d520f3441a833921064f1a24ac05b0f5e1adc417862f11561f7216dca190c262872166d0811441016e35b87af105e1f6c2a68c9f16ee125402d82cd0c624472166c7af0d6e0cb44178c9f16ee1f6c2a6849500b617043a887dd05b60b3416b909f1a2a150c0db802b08fa096c435879b22e227342b6881b11fe28449bd8a370b0228aa40dc335065e04dc7ed480986e20cbc52445c18d161a3c31881d121b609e412d8792892b106c8f1803b1035016e35b87af105e1f6c2a1854d193e2ddc7b6832d1a2a200c624860f0f5245c44048d710bba2b1424a87330ea61d544a18abf184a0dc409d800f00b60174508887912de24745af87fb149a27c454989bb0d52170243cc99b10f1250e04194031286407409c85ec892b1a3c0e88279050a09fc24a912e958b1adc3a881ff03a21a3a404d1710f5e1adc4178c9f100631243d4860f1a2a1f6c2a1854d16ee0cb447f833905ca01749bd8a2f144a289c4ed8a3714664aac37f880891ff0cb43d786b7105e327c3ed854d0a86345453b45dd91fe17745274a779422286450e89d9141e28844f686a9079a470a524d2df141927b66f48a2093773734553499b94e629ec37f8a7692df160427e896b94960f34548487994c223fc5398a5113c629dc43c8a3e92870b9493e835909b24a7a43cc61310130f34354883490070abc935432d8d6e1ebc3128803001a06ac740832d079e1db43ed88090a9a150c59348098f5e0cb41e787510d6e200c6bf862503563a043b687db0e461ccc39286fd06060abc33391d7142e49dc27f8a2305ca49f49f08339135e26dc5c5884d10110cb61f98879105e0cb243cc6250d6e200c0d58667055e475c3d78c51001a1f6c2188b27107e478c20d881b8ea647c2196c80303563a0439186fd0d6e35fc18182e90c4a2ca415787af18a2003441187d70eda080c0bf832d179601fc695432d865a203e03f850490131fa440d432d8c4a1ebc5938c331446285c4048b0701c237ec1968371165e1ff2404c80f14423fcc4de480390f220a44049277100621e247fc5dd1ab5202640486250d6e482479583df27fe00b2473c4e7142921e631288090f5e1adc64f88790fba0ec461f88ab859a2c7244bca15110728442c08a2090f3189462383ce9037274c4f79205146d203e5138589146d203601d829c90131894403cf23001d0cb61ad832c900720bc50b47e7869a2f620aecf5f22560cc2096c111025a0572040c0810b3a38942d2c5a5142d02ae3f389a8810314c4401805d0a09013e29885050a6202ac2ce91d11776013c2808081076200a41f540ab8dda288405588c713461bb440481d913e628647a68ac3137a285c384858f107243ba055c6ed0a621ec43f082e900ba202451189f303b2142c40382c305922864152819b141e26f450b81511b6643b41bd8379116a21e4431808f1d8a220c055480993e6288c473894511be2d7c4708b8b14321ff45108a0f137a285c7a6837b06f205442c7858d1d8a22c2403c34d1441200e697880311c6231c4f98e5d1419200e6e889b1118e200c9a79348900734bc76747e7909a1e1a3c5d1bb23511e1e50b89f3137a3bf450647678a6214043b387818a621ec47978bba8ecf14c43938039027a2fa48e84727a3061412376c6d1105220fa34ac54316710fee1fb83fb1579))) (q (q (ReplayFast.packedGroup 6 0x3c2c50c49fd808e1adc50d8f0b0bba286402388e709f21b444ec89f3144616948d98ad11419239e27c88e709c22852473ca1109f2239c4ab89878a9620a43d889870fbe17742ce8bbb016a1412473c0470d9e1adc27c88e713731d9c509495791ce284a2eecf0b1432255c10880470da235242ee49579e16286450980470d6e286c6a4804709f21b444f989d9141a28542738ad0928327f44f18a2a8bbb177450648cd94162a4c51c89f115a22a6a415ca65145227ec4f08ad114cd1f4652189f7144a27745688a4489f3011c35b882909f207f23e3c7ef241614122eec9f313b2383c5114553942a0b6e2bb8a16856f00e401b8768808f0b6c41491c5008e1f743ed8553105620a402387db0fba0b6c63991c520ca1c4c37e8f0b056e0c1c2a8853f0b8217745058a93154228e45268c5713e117766978f0b10522dc46dc8dc50ea2382215bc82b1052011c3ee82e90fb60b6c63987ef0672471483287130dfa3c2c3fa8af5056e14dc622853f0bba33444dc86a90f8e27e452c8c57144d1f1e1e687c712ae233442687d11b6648744df45dd928228ea15bcaf51052011c3f791c505b631cc3898f0b10561fd43ed8acd021a419439486fd178215445ba8d2f18f60adc5f888bf13ee289471b89dc856f0adc2ee4c7b9b9a184c07c8a3297e323c44d787d314221aa45f84bc19052011c3ee91c505b60c1a57ac7f51052419452448b38c5e377a415c2db1052471402387dd1a4a1f6a3e9c9e517a227823e8c9ff1d5e27d23d1c9eb13ba4a644f0404785b631cc56688290fde044469191c520ca1c4c37e8f0b0f5a1ebc3d88a49008e13e428285470a8614241f88a23077e1f4c6d540479a5e1ebc69487ad14921ec40238a130bba23043d188b31362233457a9035144636ac27183f1141e28643258c7b23710b6e63987131052419416d87ad238a34bc785872b0fde348c3e887af1a521ec402385dd118226c45248bc1105637525e0cc730e2620a483282db0f5a47146978f0b0e561fbc69187d10f5e34a43d880470bba1e8c46683391bcd21e65e389f28fa31ebc28285470a121f442a5801d208a003494242db905231cc3f78d23238a41943948f0b05b63d8c70b42db905241948e28bc10fba0ba443c8a4905b63a6a613ceed1e890ade15b85730ade12e423a862f0ee10b6e16d88290fb614dc2a185dd1bc217240fe85c5139a47cc613803c85b731cc41487ef20ca1c4c3ed8bc1238a34bc19c8f0b1c36150c6f388c305b622fa6f3cd2f1bce284270dc82920ca21e452487dd05d22f043ed91c51c36151c74d4e1b9052419443c8a490fba0ba45e091c51c363a6a70ec7871445386e63988290fde41948e28d230e523c2c70b4e099a52386a43cc829178247148328c73159a1fbc0888d230e521c4c7858e0910f2472c70b4e1b9436285c5098a0f07fa22ac6554e178a12411484b87709c13382480e8b149c13174c4e68d1c96132be42e98b0890f31fd410885c1001220a45b88f0b1b7237143a88d2910f228426f3c9bd17ea27ca43ccd2f0f46233443c92729bab36ac5114dcd9d4628026e2c815027e204a6dcc03d0bca1d6458a45538aa60c1a65dca390542282a4dcc9d713b626e465d89de988b14ec2858a8313fe27945208c4518ae28b26d5c7ad0f6237ec4008a1d0e6a39aa488ca670b6629d213cc28704f21e4a10ac4a5042a22bc48880350b720aaa6abc6c51aad36961ef86689b1b1874478816f0ced35ee2d98dce92eb27ec70f85a90012282a415c82b12e935de006862b1d810f761ee802c9ae718ac0da4cdb8c4a336a6adc29d0f2901ce039800e98a7314c94f4d4f8d56201a69ec42f249d174e2e885d2898313042f24d358f5a20943ed4d2d8c4e1c4472445d38ba600f2689c3051e191806300850099ef00343188e1899df150c41788f499bb1c4431386630cca3ad44a4903f09761bd266acf9b0d22386497c8f78999b1dd43b9860d0266180a664c7af1c2d0f1641b83c515b1331e15683348df71bd437d849108e5330e1a690c8997f1ec420c8b2523a104de19a832f026e0e3a65ec54323ce141475b937e996737445114cb184523ffa1bec74106fa1fea30dc61b1cc125de1f28976963b068458e93948897102c1eb844a8ebf00f40e782250ebe0a2a651c62f082e172e9a185cb193f493428e93429733199433181b31731327612d81b68ec72c943b14c5d8d6a317263cc13d211531d63d382de8ab714ac29284110ab53176312918c989f00a47b9934a988f038c2b94c398b02297a61bc71509b21e4261acd73040930ce2a88fe69853296c2c08a78982f182430384db0aad2fb63168f3292f718b46ee467d8cfa25ea5f2c07f00592f665a98dd09797351c1f54af18a9e00645784afb85fe006436681b115f635fc44a8c3f05620f640074bbd8d4a1ef25d1c7a70fbd2e5e3fc82750ff92e3656889f296e7288c8218a1294e7288c1668a4920fa4f824f1c9e312fa29ca5b8d2b9102a130440b4b6f8a02141424b8aa8888717342214b698026120a5b2c54118512d6e34f884b19b92d1635a86250d212cf60c98e6911e12cbe77486a51679117627385b31c1a143c1d4845c96470bbc7794b1d84960812585c7210fe12bc626d915895df1aec8184ad185422e5a40ec6cf103a1ebc0eb4acf80564a7a563c54d0d9e30a2562c4e90c3e) (ReplayFast.packedGroup 6 0x240c49485131686022c241404b925632d4287851517a6012c7c44bf1934640844d88f0912ba218a5c0c5a91362163c806895d172e22c2040c5310f62011c93a8b810da221e45bb808097bf152c3f04149832605247a54bdb8da63472256c4ad04d2218a580c6a5177a2c046e04bcd8b26164442b8e6717833efc3fd4bbba8524514458495d86f625725c9c2a500c20b120a4c79d0f4205225c6c7b31a121aec3a88b8f16e237142e685d30d0e2f2468e862f0d1e136c8f143c59aa2192c324819307892dd631786311d291c6e38d8b98968f00b419481e2967f037c98e4b2d8a8a141475b81e2842318441084b078fca45e257bc7e51b0d207614a881c95eb0ae47fb497b83b2353a4a1c2ed198509f630c8942833b09f40ce451f81d62e4a07ac5c90a3d03963a4897a801f039400740df81be003a075c0eb001d01b6036800e80a30144007403f807e003a005c00b01e9271e4e189c70b02274a568c07b1df529ee53d8a870b3e29b2559d06f17f12ac60888109196129ce3d68c4294573c5c01e49fd8222043c17249878b66284a491d24114ad24466bf807305c124161178da69197137c60887c090ef1bf423886eb20de0cdc19a8371181d218626f8ba08fcf0f645e6440d8a6a103227ac79d09ea19223ebc6a722a51de68fe921e806300bc01887428127024c7a246919de60d346c5468d960e32fc99d8417193d1a1e09f89048c031404282923507c22aa220ac415150114fe36880ab0a8620bc3f180ab060a0c04466441591962a22190c14f0bed0a2e3d88531170107ce6b58c910b3a0fcc8e841bb80ee02ac68980ed0a8e00742a185310d7e1ebc02381f319ee0a2c3eb81bb003a081414c8cf7053608b4190438da3e61a3a190c01d040a0a6c190802d071a1a3470c8691165a47ca1c6cf45212e3c6a190c01d040a0a641908491231e15fc2b9432192460a3400483210f5218bc09b838d0e661a3c8f18790871b21e453943218d1a38643be83db071906ee0fb8bdb037600ac6d6428b8d7e1ebc14541f381da02ac68981bf0a86151c2988047001207cc43c8a21144627b450e89bd142e27cc50c8a0f14260604309873d0e760544561834d134626a45f588c7125621341bd919507ea16341cf8fbf10ce163c42b883b033608dc1518860851708241038cf7053606ea0f9c0470012150c2988a2113da27cc0c083211585060650b88ab142503b605580ed03021d543a98910830303b405586bf0f5e21dc3a991f30302261c0f987e70d2107ce14581f2864326745af87f9144507ce0e581f3064215d496b850083e703bc29f418181da1afc3d787db1f961de40c081f30d0e113a0c0c6bf015603b43d787db0ef2112c3bd91f30d2210543d58321001e140421a8180882b02ac07691f3051704e491a850081db02ac7e588770d7e1ebc6898415051627f401e89110d1a1a2c0e581f10816003c0768a2b0b921802515c00f0012011c5108a2b085e1e5437e8f7b24b6363c85781ef1352213470e4a2b801e444428349fd881e1a3c0f9898989a2113a488c91100790a2e20a80ab0d7e21dc68980090076073403891e522d23d144c48dbf05322bdc1c48501051610d461a49898faa242c2bf9232882b1afc0558987082a00ec0e68ab122d1261e43b8d130d7e002402785c31c49105605586bf0f5e3f2c0238877144210547a285011d9a426c9fe49119e8a18c43d480ed064204fc6138abf27f2140220ac2e90d1a1a2c0e581f1082a00e43f3d2f90a01105601e8b25082a003c6a58af70dfa4114697850700ba1f9c4f948cd8faa242c2bf9234815702ac14a80471ab114fe01c83211e8a1dc4559449f8a7e025480a40ab8012127c0fe88cd12221afc3d7804716ee4a1c5ef80ab1b0d24464668009093e011c48889f31492288c5108a111a5e2f1c4c380651bd21f9a4c3c9cf1382272c4e28ef30bea184c37f83cd09be2622488c047119a239c0fe8009093e24442a68fe692831a340f88798922333445ef8d87134626745af93550c26244474e8a269223476426f88c10b1232da473c0091445233603b81fc85631ea415782b090ef1ebc835482b882e36da414c11304b20b741b34285850a07522efc5cd19cd14ee4178fc68a4f107425886028813177c3ab8ce68133003400587b10a7610242908527027a02623e8c5a31ad51c760e58b4685630ac49018c488bbb04fc5b885e489f3188c4ed421187fa2cfc630404791ce011c36786d1003e1adc785887713fa35244c3871d0fa23c2c50c89fd008e1b4478586cf003e21dc4c3871d0bba167435b8d490422239c27c8a13105245d43998d19119a16cc50a482993fa011c3688f0b0d9e007c43b89870e3a352427c895b118a25044fe80470da23c2c367801f10ee261c38e85dd0b3a1adc6a488e7105216cc46691f51629084641580470d6e295c6a486cf148a3c2c43b86d1003e261c38e89110421261e4c38876922320ac02386b714ae21dc27c86cf0da2007c785871d1222177243bcc6510ed27f64158a1090ef352441584f9008e1b3c35b8877148a295c3b385dd122208461088a9a90ef28ac47380470da227645c68a0c905713cc4fe8ad11a9208448b888768423084447380470d6e1b4434b8f0b0bba34bc2ce8b15181a1ccc69488bf1056230c601903495a33b2c02349fd93fa45c427c85529457)) (q (ReplayFast.packedGroup 6 0x214a1b4c7a90c6218bc9c483688f7725745a490c68eb318bc3189388828f0dec0a392008d5b1d2437a45ff91a20cfc2b1831a8b4b0f1c326453f80e64c720e4c03b039244fa293c3531e063d52250c5b910c63efc794441d8afe05721e2c3df20a50eb61d682e2800301ac0008fd0875b247482943338c56303a141c6310f5509b62e98a2a849329844d841e584a20cca076c7ad01da2ce40f280ed104a34d41248e3105121d5c3ba8283007909260f287590ba5079641287ad0492011c51083a31422010450c882501da07940238a210012284c2ff89bd04da283c3d687df0602276400989571a6a1a5c6898a0d0bde3a9c50d88130c220ff42ce8cab0a1e341415482a7125224b44a78c1b1912321c21588370942245c26643a3801209f62c08a148493173440941e583ca286c0768d350da2286413688250f5a03b43ef82e904920794689830704fa00243d688251a26285407687df09c2139c50985cd16f233c432380b517d2141c508427d8c22011c5108a0d117e230c4d0426d81da1b3c69a42498f5a20946898d2e83cb03b47f3414d981227ca03accd5029a00ec01b81cf1c9a01d41d88e56829b394466a40ed8a8600240238896815f2854053c5811421010650c8a1d0c26193c6f480ed008202bc18389d9014e285c03b8a1b029a283c8e5854714460eac0f2414d942e05340f281ff8596288a0f2c9af12b607cc8098a12829b285c309894f075a1924644857b142606041e1858f142a40bc00484eb2226288a053c9d90036310c50d8543105e0ba430989bd0fca09b43678a0f00260e8c0f283ad1102256c4d781f3144600240ff8b7b0b9a28545068647059a021c8e8852721821074a048507134a35741e5805d12d2092408b80a704fa05321d6c94f12aa19220f2c1c3051e07941d588a28747004c50d85ef0c26284c1d18a23001228541d5895b184d0eae4a78f2d0c910e8e1fe881106f2363a136cc431436150c4178613107e345c5098a230e6a065c8a483a312b6257c4a78865136642b432486e1075635ac805818f04da08521d1c7351922333c1f98ac7141d02be02082e901da193c4de8a1d143213cc6f481d90da20c044f980af142e20bc621853f0a8633bc41f8a1b142a345c39a85c7135e2dca057c34d0c26054455c8ac3134626944d48951118e3d5c4b4884d0c9246540c98db321da0e7c45a88b704ce229c41983c5074631bc05c404181da286450e86130c9e37a402086d1015e286c0588a17075a14c42a385a514250eb63f08d170f4e1ec45118a13202626bc5c5850d158627ca058c82f0a861f8a057cde90c9e286407686ad008326f45b389d921e2010403b89f28083286c50e83ad141e004c87889f30f76284c3d885310fbe208c4178a23142e3fcc0a88a0d055a1434440890312b626bc05780b12302322c6488d8900824f2a3ddca1b141e287430983fd0b4a285c417854320022e8c511850d1ac516965078a1b143a15ec50a8de111cd0eb636791cb0a8e260451187e10fc6286c87887a70f6220bc39a89f31426285c91f8c8e81db286407683ad13b21aa434e8a0f1302286a1d6c0ed0d2e28746f485a52396151c4c083ad14461f8c50d8a13105e1cd450b9149191e28344d7857b171628545618601195a27ca2d2c0ed1432283c34d9059143620bc2d240ed9432193c40e80ed141e1a6c50d86ad988616960dd845791fe285a076c64f1432207418089f31bd2472c2a38a23158626745af80ed12a62e0c9e0859d20be0602076cde9060227cc56189a9109a26745af8425069a26f450e882f0f96285c6d980ed202635ac509859d24f21692076c37906f6076450e8a190f76286c35680ed12c628547df886308ae2c6240ec30713b21a7403b8a1a8c9f37a42a58a19143a184c7078d3f103a0ba4182830313b227cc1a68ac30332268c4a888c70c9e332c164481d8d9e3c346b08a1b103a1a744ec4d3f8d9e472c5118de7105e285c7048d3f1ac21e9c40e8a1313b243c44f9850d1cd626bc8094e09860a0c0c7044de78a960f043f18d1d13b20c0c50d869d1bcd383e50c8de9141e383c182830313b227cc35490f09c1f283c50c8a1d0c2637a47868a1b0d36385c411882f1446285c39a8803142649d47074e179432283c7868a1b0d36152c6f483c11c1f40a4704c9d91bcf43c44f94de18e6a200a3cdc6cf09b615343cd87e3229e25ba6efc4e70b6a022c2884d8986f63622139c67704e619ca539c37b1f4d07fe41181ff081229ca6eac0291b5713647a84527a3a20ec4293428b81a2242a027c6d1051649d40274d8f87fa3244408896112be0dec6c5c909136640345b44d87918e24ac16087a118c1353e78a85f69a931c1c6b5900b1e923242692c4e7156d34762a58b829a33209c689cd370ba6204a268c4d100790f2625e83c896c31f045b0904299ef47cc5e4868e99a30c1c87e47639692323a049c7b7249a148404a80930ec526ee20b84190f6e26ea661d1f30f2932fe2de90cc993f174c40c4c7b8d7213443c84279840609e48804c738f822d845bf4c65808a390a5f3cbe70e7e3f7262bc3cd0d4a1e748598c670336064c701848b10ad019e35a80668b7316e41bd87fc989318fc7cf4c458bce4e22621c5431fcd06d60bb81b4986b16bc75c4c27a216300a608c54316731b0c59c4c0f8c524e22601c3fd09ce) (ReplayFast.packedGroup 6 0x11402f823b1dd60c6c091856301ba222c439806b05ea287a02fc04509ee0414245884110ea0e52000c8c505420d1416381051a36000427b804500be0e56176806a80bf2e2c1a2910f091605ac46882a110de21d444388411e9a08ec7758a9306360dfc2b180dc800323141508345058e2e2c082910f0916346c34388f100020bd402f8a8f1f2a4e9a000c2a11716443c6f486d9118a0d1416380011431076e2c0806a80032e2c1a28105221e122c46882a11e9a3d2c420885f111a21d44578001042e16045c58593221e234415084f700c223c406e812327e62fcc0ed8ec2837308e49f9416b91ea06e45c58345221e122c46888c505420bbc63688f105863614293904b02d6216c826861f0dba0c6c021883a83732e2c1a2910f091606e42f780090d0e234446282a1127630a41778c6d0586361412284f7072924ee0dc882709e624ec2e6852d16f6181c097916319c124ee0dc85ef00121a1c49d8b8b221e122c46888c505de31b46c28245072b3b541ca885a927729e42738a6a91eb1a1c50f48b78b02295244ec62715c1190e1d884c28bff0f9428443958ac639a40b390f8837300245c581b9135a443c24586fd118a0a841ca857b0b0a190c59b818b048a216c8268e81150225fc2ff82131cd1190e004868705de37da1cac0090d0e37dc177800903722e2c538858f068a443c24588c5166e091442b888710b621cc42f889d05420b0c0c586871bee1f9433a89ad09e61bf446882b921ca3a040cf904d14ea0764350897f251a01144c98b8500d6306c1f28395147d06e6004868711a223145c58345054223d453c8a710372163c8878f4d18fa122c2c48ad910be216c45b88af10e60bbc63682c30c8600043df8bb121dd23d600486871716443c7a6848b1bee161442d88c5068a0a841778c6d20962cf2343c68703ae0e944688b8b221e1bf46f487ad01da208c8e58c0d0e9620541b8813f27e6083437b8b9b0972419c6dc41d78d2a075c47a8c3914f923d634a87e501da19d21d2c3a50d2b0024343c1d714450e961d28a14887f2c9434343a583ae0e9421f80ed09f315ec50b443f8fca29f421f854318710e960eb88c517160d143f282a1074a1b0c47a87e105d2443c59b82c30dfa062c02e86650c4a14140fe882f0ce90e960eb90d484330ae40a68e8e83b700bc06e41d791a22e2c1508ac306ee1bf49f98bf3041a0e9431c8de912761ab40eb8a5703fa18444aa8a5083af0a845c58ac30dfa23441bb93f3041a0e9431c8de9127623144be8bf301fe122c77587f505720c3c0ed855d03ae3b542f784f883af0ddc4688b8b15860e9431c8de903b60a8410c859d17e6034c7c285730aba1bf49f9820d0d5a03fc2458eeb118a0d1415c830f0da2075c0408dcf136e213434a85430a96179495881170c2223c442b804d1ddd1a563f0850505d235e20ebc6d10b3a18e41bb834505420ae43d287b10dea234c6e78733235a32d44db85c9109a1a54282898300ba075c4b14695861e151c2a58fb9142645d495841db85422e2c56186fd11a20ddc9f9820d074a18e46f486ad17e623141a2869503b61e9437a86f90e9a40fc28085090a9601744b1cbc705851a5631c88c505420ae418789e312c640d20edc30f0da2020434a86d10fea1f946fd82d9074a2e2c468837717e603fc561848b27e60a8477588c5068a25bc1748b372096215c0b381da92df373c4db884d05720c3c5ef8786927723141a282a109e616245fa8581127607f4356c62d0d5924ee46287e513c629c414a89c6874b2e2c468837717e603fc561848b0dfa0a8477588c5068a1f941d28b370586217c0c589710e1a1b646f48e81127613cc27b81fd1c52248a49dcb8b15860a8446883771dd6122c5f980ff118a0e9442f89710e1a2cdc9f986dd113a059c0cf81d9004a24ec4b4cb8b11a20ddc5f980ff1586122c15080f911e217bc2b18594874b44d45c58ac30dfa25a417682a1118a0d1418786d1137a0a545088a19142e152c2bd8a15074a14124b4c2ed0fca13cc89a89bd052a35624b1c61112ab158c47843a580ba0b1c0c591930cd6189c9fc439592fe0e5441d83a520050e561ca885a92a70f646ed492d97360902494d30f1c7615ca2adc7b70ab5225e3138897232524766ff85e50ad9240e30b82a7117d23b63d4829f15f9239e0898c4708e24c72464c7051a91228e12c81130059225e0d281af21b200b226ac4d50ff1211e6b3874106f2211a26ac98714290f8e26a83e308a1220681d803b207d20fe04b8b3e8eef1ddc8294825a24a07f23c0c7090e16216c1a68f3f1fde20ea390c5050a0201ec3908b9e8d9318b499d40b5a0ce34ac05a87808c6f43fc19683068a9b0ff446488c512be09cc60144bb8d462efc6da43ef8dea1be425d8472818b365c01e40bf8d9e20bc26d8825017e00ac24b929e817f209405f86c90a9a1b3c41787e309b6138c30180c502ae05646fa8ac7007a0ec431b8be307dd209641784db0a9a1b3c3f186c91eee031430640bf8d921534367882f0fc6136c4128507017e3dda412c82f0d9e20fc62186c90a9a1f8c26d8825158e02fc8f04853807600dc2f648259ed200ec25f91f08d93136c41786cf0a9a006c56384510762375436483ef188620fc4b746c9905e1b3c2a68b390d9223b2044c08b01122af2408c03b25f11f2e01d80370bca)))) (q (q (ReplayFast.packedGroup 6 0x1822058cd7d14ad01164e38045142e23fc06280450f62247426a80b101ea01048d687a70dde4b740cf940d1419067e26a80b103f6010407a86ef08e21ec45098a190e6639ac0228a170f5a288c64789b1196a45d45079437136a25144d78b8b0c2206043d787a70f4a000492c858f13e64e2403f8825005a26f40d38189037e19ec20081511d32353a07ac19f0162135402087ad008a1e9437a86f308d211c407a802d1d1a08840fd8a0d14464e240f189f30d0e23843c340f589aa02c402087a5033e1bcc23886f5018a39ac50c86110f5a288c02287b1142603dc0d28a0d01ea1c2438588570352058c64281fb00fe27cc69788c111a507ee28485050a8e3b320d4c02704564ebc6df856e834b1e9c3d2893f045217cc9bf893a833f031405884d500821eb451180450f62060437e8d93123a03d450680e910ed03d63d68a23008a1ec40c0913c818b135405880410f4a1d340628ff903f60db423787150ae615b455480e916de14246ec8547001a4112062c04508ad02c60228a170f4a02c450e8711018a3fe447f40c5816228743888fd909aa111450786c3008a285c3d88a131cd61eb451187a70f4a395407a80c523ae1f8c091807f253e1f2428240f5942a251c86887330ec5031626a80b1143a3f641ef83e70e2234b43d680450f621e9448e80c50c46252450686f5235a4b740d440c58f4e225c0d781a50be615ac016937f263902c60228a170f62284c26a8445141e39ac1fe87ad144606043d387a50c321cd48098803136226bc351892b196a2e2c43289d920320fd433d858d23ae28544f986950b1e3bfc42f8025115e244c13586e90902114c24d891c808b13543d68a230f62284c73587a70a8620bc058804501ea11145f18711005e283c50e88cd07fa141430c8a1512ae044c08785b30f0a1834655885309a6031469740f5808a02c441784d50a861eb43d887a70082364c38b85010a0a01ec089810f0f0a183427184d30ede41147a985ed173600344298d970455011641787b10f5e01143ba879a808b084405889f3105e13543d88a131cd61eb451187a5141e0ff410c86630cca01141df83e707be25244ec86a301ea287439a8ccf12b625841d28909141a389c3d2866307ce0f7c07a8665105e150c3d687b10f5e1e9c15b819f23ce1414925810f0969067e3d687a704b2206a07ac7a507de1bd48d6819f065203d210cca0f042220bc26a87a50082086410e8c370bae00b210ece6b14321a6c26a80410f62284c1fe80b113e61eb45118733235a2f544ad895f000226cc10e8a0c8433150c3d687b10f4e1e9401480270a0214141f58ecd0226042c087800d030a2ad48bd8331096a04fc3034211816227cc2f784d50f62284c73587ad14461a5c36886c30d9e0a2c50c8041141e28544ab821104324ee440042198f5e182c8d642118b660ff430889d9033208644de80130a9a12ec1088cab1f16018c1e583c3054a25343c0902e816313542a187ad14461ec45098e6b0f4a203c3f18a19008218446c980b10d2e1b3c1458a0f142a255c2d98d070e662006916890a816313542a1880f0f4a1f8c0208d93143220bc9eb89bd0bde1eb451187b1142639ac3d780b106021e6c6d5881d13b2283c016884707fa175c39991ad17aa045c4b0895f1b151f8e3618be317311f3e0fe827c8eeb0a5405f44d58f5e07f4057421d942613546478d6f142d06a64ec87b1142639ac3f287330f5a288c3d78445141e1a8c0d48a170302323c40189b10f3a24ac33f41a98f4e1e942a1890b0a0a3adc1f3815d00a22aa410e81a91bc645ba25ac4b50bda181a305c551003e20bc3d8804701da1ccc15b81570eea182c3e786070f72154400f815714461e9c2ce85c9027e04f409c80c902ba292440089b1118e32d45098a0f19ba40d48ba8a188c17055c4178551019e182c3f1477582ae20bc2a883031eda033c305c775027a182a515cbe522f9278e0fe93d71216150c6ea83ea938f011c51049ad8e962b924d4cb5f1965269651a8a291196289a4d0c62f0c62025a488d0531221260e03f8acc92eb307c5bf46c18d8225c6208853d012525be40a8ce725962e52333c6670cd61ea4315862917c601cc172496995d608a409449638c5618a412049558d72310413d8b8e92774ebc98e40eb92ea27fa070c229044203ac0708467005923d633383b1164d226e3d9826c911714241f383df1ee648c2136c8271a3234dc3ab826c8dbb0ccc284463d80022db227bc00f00590e562a291e100f6479a163c98d20e9095e1f98fba84770f5c28042178e221ab20edce9f0e32198c75a848f285d06e637a87930bae09dc14e419fa71a3bd2091c62704ad03fe00082f3193503763168f9c80bf15045da404d976a00b2022c665034a06bc65e402fa7722f8a000c16b14462e2c887848b0002091446882a106ee4fcc5f9816701fe217c420885712e224e402288f10ac6380c01781d912d10116122863d0dba1c32017c0011716443c12283450916217c457885b1136210444688d10542067c63e8217009a037401781230371000646282a1068a0b1c68d88d11716443c2458105000218e4022805f10824134446887511ea0bd447886dd062a0c6c091804303b6037202fc8c518da0a844688b8b1dd605ac34383771549011646282a1068a0b1c5c58105221e346c34388d109ee) (q (ReplayFast.packedGroup 6 0x18cc6268df88717104440542798d5e3a043a887b304f10d461a893d4852b067c91040b5816a271a145c00119350a1e63482f5131a26546d38da1215225141a9873d0e761634438421980ce01ec6c99437228646b4016944303c507f603c819f165102fe34c90b7047a17aa04cc0b500b6284404c80bf0ece060205fc0b5017e283402d8a110572011450b857b0a0a140450a857f04323d8204cc0b5144602640c080bf141a0d3415c87e50a0a14041eb906f083a0dc450b89bd1c9e284a04cc7e5016a288c1a682b9010207f451187e5008a1b54040809920de07cc1b8927107160a1c30092790b3a2fac37e8de9035e3afa143c5e90e4e14920fec09920de01142228ef903e62f84938838b007a46b414c822703fa1b5402291971ede08143ca84390882414428341fda6663c1c2a680550a4907ce20e8504817f288c1878687135e374205aca1b052a02fc0fe8543008a20bc3ef82b903ae02d40fe81f30572150c0eb828b142a011441787df05d20a5414380bf07e203b45118a1913b2283c50989570c22065c8788847033216cc68887090b0a215c431827d06f626c434889511e9e0a9480488328517150c022882f0fb60a2c9dc8d9283e707f42a1804503e620bc3a641f3878203b451182871bd22b0c4ce8b5f134632d44a881fd017e0fc42118cc113d607cc3d14423951a07cc94d43c1850e37a456189a315160a544f48f59017e0fc214ac1fd0a860ae414a81d6850f0eec0fe4285869a268c4d887e904fa16140d4427d8b723cd443141fd80b628420eaca0500ca273a03ac5170845016e03a84f31906016c3e740ab8dea452c3cb407583aa13cc641804500ea20bc0558fc70a6e160450a81fd0c5a1adc66487491a2a0c1c4a089cd2176478a055cc8309e630cc3e7407593e6320c055855100ea37a40ea882f18660f041f88a1921e22762055c07509e6320c0228581142a07f405583070d6e20bc3ee41d7808a14ea03ac27d1906075427981fd03ae1ac40228b770c4a1ac4022807483af320c2798d71141a07f40ea80ed144620bc66482850e66075c67442858c4a1ac40229215181607ac47a41d7935e075c4f941d59906011440641d383a6075414282871be1154e0048552903b010c07d80da90372fe49e04161821e0582406c82f177120062dc8b97157517865e28ac88727003c98e427f84fe0e4a28cc8230d6e1d445c18801162a10242f0851919ed20064118b8e876718a41d98662855f0abc86247f386e20c523f1c06115a5048e38b812286e70dcc3df47c987ca258c67647c586ee424a3d8c40f13111ebe1a682c91eaa0174662864c8f5b0d3c8718da68f531ae43a8895523e11e6e6118c9e8f0f18d44b447818b5a16bc2c68d688eeb0d342d48d8717011c6e368871a8ec720bc2a180450e9b1b443ed471b808a0c145ef4705929230f22d3c34d02a2163c2c689a3133a269c463892b16be251479f83f5172e36242d38e468ddf08cc21f90248d9700ec01b85e48d2b055c04880c88cf712b442b451d9c96342c5a086b90ea6147232eca7718fd182e39487f28baf23f4433456b947e167c520454d9f3217a228fc07f09c72b343f844d580761d5c6ad44bb8362249225ac6270e350a0e15782828937024498e4491a68a33f222bc3df20dd1006317876087d31ca4a1a43ad80fa0bfc0d883ac87974a7c6d6880d09b9061e1f381868777011460843a5804e0fb41298b2886db405c3a883f3079d0876414866884231b1475f42079132282a0fdc07b022907960a882fb1fa61f120cfc6290c5601ba0c3c7250cd5061683b8f06827b1a5c1dd876a80cf00dc077813d001a061403382ad23a62afa033c185027a003407780671bfe15bc4948465056e46ec7384067830a04f400680ef00ce24a428040679f46019c2a58dff030a04f401c8d270a120adc01390e880cf019c0c2c13d08e237fa033c067144237a450f93691fea27ca09ec0ef027a15ba0bfc1810ff904f60bf906f027e04f40c28dfe82ff41bc0778fa3027e0cdc28f818702fe01143d5417fa0de00e47d1813f1bfe11d401480ef066e147c0bc818702fe083491a8d970bb2002428485010f56067c39981e52232152420d87b903f61a3a0f2c33900ce03bc5ce807d283a28820cfc00901de48d42848dff08a60ce409f859d00ce08440cf8b9d00fa5064510419f801203bc91a85010a1201742ec8dff08a60ce42ce80672232030c2a480c10f72067c0fd8206833f067c108876b1a0607945054211954a2a74780865d0ff107ee35d80ef246a0ce4033819f13e6142402e8a19143e44b464941e5954a2a4c4f881991925019e077803903f6019c837821d066e1e942b78dff027a061423a851f092205e48c9418581de0cc47af846907d2239c016406780ce1c440c2406787be18a4006821103f603bc01b8abf055a019c15b856e80cf3c8403381e4856f003401b822d1bfe14247cc8465237644aa108c0ef006e011489182110ade37fc09f82190a1208742328471005a08b40898f98843b448c559851e84330f7c559923484230114077821107be41bc5598f8d1ebd0846022912301de07ec7af87a9055a3c8436581e5a4ba19a412e81e483f703bc8e941bf812e4c720d4c7070e0a215a0d2ca8514d646ac2cf800914f1067e6fe8a1e81eb4f8c29240c58f4e2ffc0d88be313fa) (ReplayFast.packedGroup 6 0x27640208a1f0a82283c02c869f00cd016602389d900b2019e50d86bb104e019a02cc9bd0082287c29682fb1426002450a8059144240dc4108aed0e32350c6978a190c22349202cc52d1426150450783fd0cda26f40208a1f008e0bec0048957142a4b3c5ad898d1326262c043808b171623144af8c051b1a4aa45a1859d00962864313805913e60d340008ac3141a1bf404080990cd2062c15f8c928133189c27f83e707be0fbc1108229072600b2040c45711d9016602389d90e96209c6008812809718445e982732109011e0208a1f03b2011c50c86270e961c4437a8ced04fe283c3558077143601643da8a1307fa012c4de85590026209c6528993183610ac262922e809701643da8a13008e28643a581d90c4e1c4437a827f00ee286c0208a1f19da283c3558009142a151450b804b203101660238a190e96076431387110dea09fc03b8a1b0082287c6768a0f0d56002402c8a1312ae02040c08c61009723bc4ca804a8103209c40985f9245d01660048059142901de3d9820280cf18b43d986ee80b7344c16640478012285402380598a5a285c02287b50e96207c576912907822052023c1d9001228540208a1f008e15242a08ded1e722634462804f2422207c57689f312fa2832027c045142d011e00489571426010450f86a703b2285402389bd0a8a285c0c0804b1316301480b867f07e618b481c827f135a0112025c041100e287a023ca0f1426010450f86a70012285404f8ca50ab2264c4c585ef104e306c4af8c051bbe011c2ce85b10466286c30883fd04e62da2023c8270012255c509867f0a1e1ecc812889b04660fcc09f8b71160501060208047144501162bd8a208083271c02d830300b202d402280410096150c41787df1772075c02787d5059e278a027c0450096016450d805b105e2ee405a89bd06061d9c509804f13b228644238197142a255c2c18585180e1eec458404b80b60c0c02c8a1b0082286402789d9016a26f40228a170096283c2a386cf0fc20c1c0cb884700ce28341568dbb008a311428240678f024b62025ca1700b60c0c02c8a1b1432013c4ec80b5137a10944dc80130d3a18441fe88ab10063e2c6888741129a21fc4808ee5190e3bdc02583bf13623c245e88863023a049c15f80a880b70c0c02c8a1b009e276405a89bd008e288c2228a0f0d46016c50983fd00ce285c0c08f8b12023bdc1df8fd90ca62872033c3bb0605016e1818059016a11143b34047808e288407682d080b3034450b8059009e011c510807700b628440408623141a019c47f4081809e02d46684059809e02d402280470d6e47cc510805b1422310c04080410c5a2fb468a827f00ee0c1c5c389810302284c5078075038e0162040c0471442016c5088c430d6e013c022832d0c4a11147958c0b0406381c1d281b51d021bf40238a2100b6284402780b50c6e14c45098c4303021114507832d00b3011c02789d9016a05344f98a2100b628446218a17137a0c1c56190fd0b4e288a027c0b5137a011404c81ff142e013c509804700ee28844f9805b142215ec50a80090102019c8f9805903761114605906d22820f24195841a80b31afc02280590c5a345499c83b1065502065118a0d14923902027c099009e1464511404f8fea07fc50b80990d7e011c510805b142214c4040804f0c4a1a3447f404f808e288402d8a1103fe026402780dd008107fe04c80d1938e016c6218a1081330c0c04c8763142d026618180b5008a03445d7854713e6011c04c8a2081a3011c0688a131436283c1fe80b5003a26f42f7818106060114510857b0b1a163c50a800914461b440ff8301112a286402086110d36179c68888031d8e1d040c58bf112a224ac32585150e16022c45841ff941e286c5108009144602d44de815113e621e41a68e4f149207fc50c821911c6268c5c090e3158508660229123118e24ac95487a105820b0c0c5805d1a5a4c4428441ff869a393c1bd83790c221a6c6888abb17e22b640cd8f3c81a30c0c05a86ed0ece0c0c2988a21016a01145d789f30133102404c40b581a202d44f940d1a0520c0a05ac1ff0da207fc361913513b20ae40ff8697016a0c0c2a580451432011c0cc8a2121e21bf4385870913da208c41786b70d9e288c50b8a1b01a2283a0ffc3030a96011410c87e0816b0c0c2a580450fb63b2c4e383030a9601143ed86c3016a285c0ff8a190606152c02287db0d2e304c4f98d4113b243c4384870b0dfa0c143278199143602d450b87df05d21fd4068c7750c46284c5068ef90af62854068842315aa0902182cd1d060502d6181854b008a304c4f987db0d6e02d2181ca1100b6271a10cc0450a961f6c21c882f0a964a2c2828501008e288410c8eb717c60f9c5a3421980120c141818a190c9e107410c931a8873011c510805b1422152c50a80450fb620bc27c441d808e288402d8a110a9601143ed882f142e23fc0238a2100b628442a58d17144601145ef82e9060627cc1a687db141e1c6c4ec86a903321f64384870b0dfa18e4020882f142e107450d87750c46284c506849f1df246b42118ad51259108e11382211b9510765f6827f0d59102602d91cb14210e0e2a487c8863f0e141c1803d0eae1c4c2048b0509720c7c37b44098e261e9437a831f863e1fb21f8c7b5081234e21e0c0090e261d2c6e2896f007a))) (q (q (ReplayFast.packedGroup 6 0x31e313874b0e221bcc22a8009018e1b14262c66511021392063c6270e961c443798455229a031c34b874b0c4e1c44379847708c6453422b8455245e207c26287bd131630140048a1505b2139c9c0857b1502318452044c58012285427c8a7a893f002433a44778e221d2c31387b512de207c16a44638f660f3c357807488af010450f44558e222272222c7110705104e6f48412888334a4008898d10ca1b8c4f58a8d192e281221dc6f501c21bca21cc06d263910ae413879b04d90bc606b831882f305e417840fd81fa2eda211cab50a01034631a80d0883b41dc21d44138af61fa41a689fe831b063441b414b82960dec1cd440986660fba0ffc1ff0a09100e1778fa486430c842cb885687df142444583e70cc250ba1e4cdf1055a355438882870de603845d443c18a5e141215fc34d05de1f046d3858f0b1a262c5d9870716be3bcc56c8d8906f20afa1ddc73307731c4431386f519da1bcc8a6922e874318d487b41e19eea0a940f0408d9f1602321cbc6990c220bbc8d080bf03360a943fb90b3106e0e845ea434b89960c842cc408f86962b6c8ca808e8727401c737808f069246521b6c7ad10c61e042c78e9910ad0d1e1bb904f072e222456c82371da10cd61bb8b5320aa373a196c33f20aa2e92195c3330cb2501a18fc3e70db90c1e3ce863f18290c1603e92ec860718c41dc43018fe20ce45c242eb8c523692167c74b103e1c4c573831f102a46ec1b087a51622377215fc2bf0b5a2aea165c7b70d150afe4c6898b17162d7c42c87f8856f1c1c1a38da68567407c5e64287a0ee0f9c33482dd0a1109be34f83d284770b9417081b12761022e11d808a8483136c41387a8843306643d7420f84764e2a0ffc72103c507be14c86fd03db1e4c2fe879483c313ac47841d788060fba0ddc4db0d8a1e42070c2270442038401e8463208e13da0bbc70915b104965c8938a823318445f38bba81f706c414a8afa81e30bfc36680f080870cec15088e311c2231c46882c3062a39ec1378125008603ec5d3410186760a8417789b1135e26dc4638bb311a2213463682c30f7e0c5473d839b1fc60e640f0810104c6046445d414d8c3a20ea085c7c113162e843c640d18566491a05ac4110a5502a6359862517ba1c4406880a907ca33ac35986251d7a15242a3922911ca2f7437e872317c605340bb87a70376075c0858331016a2882085c10b0bfd02d61188a1f108602d20ebc6b30c4a2f7439181770f6648a43d380d117c605341f28ceb01520d0447286fd05d617fc2ce8dbf26fe08b419582b7144220240eb81ee83771acc3128bdd02ee1ecc3d38be31e56034405483e519d63af42a488e5187e17fc9bf840b0ec206ec67b8477027e0baa0ddd2bf208e06ea0ebc99d038f2d7c3fe8a2282ef1acc3128bdd01a22f8c054817708164dfc2ff417781a21acc1f28c3f0c4a2f741e78b450ede07b20a6c1130bfd034635986251d7a15242a3922906820f9461f818b17ba1bf421287231e561c440a681ab02f205dc0bd8c2f01a206ee284857f11460cd20dac59d05d637ea068c623264e4ed4068414d8d6618945ee8be307ca4ffc72b40eda3e6080a068ca35147227d451b8a33145226fc1438a2c816b37dc3e08da7131a0ce45c5832f127902a6315897681331d243ca408b8a0214141f0939280b700641028933039600f4027c1e30d2901160048a15008e013c2a485410a5e285c02d898b008a26f40208a1f18d202d202dca1d0012255c168808b1441013e0048a15008e28743fa8041143e283c02785ef0a8a14b44de8a1312ae209c02d87330152233c6028ddf0116034404c82610e72174c66c8a1a813330147548b35006a25e43a3869f07fa026433b40d1942600244ab8ea90e66183c3cf86130c42187c30c86df1432286c35787b311361a2c50683f30a26022413a82cd0629022e045849d117e184c50c40b5a42227ca04cc8bf02de42146528b5716d1016e027854500b63014054405b809e00242968545008e287450a8099016a016c07b858514422b3481b40b58152002450a845512ca02d42c18a20816b40dc24e86fd0826286204cc00912ae284c5078a150082287c0548b3512ca233c04c8a1b0f661d4444d8a0d041e02d451090b501162c2419c87f2816b083c38383470dc61b943cf8613063628642b38cf3079d016e027854500b602a64c580858082021202dc8411272013c2f784f300b61f942cd405b8082287c0238a1d141e013c2968a13166a026450d8545137a0bec02d40998d3e333a02dca21104e010450f87b30ea22e3c44d805b102604fc1c38da70bf2213a02cc6810ba5013e020804f0ab226f450b80590596288202cc7b50082287c40f921107e227cc5068c69132e21347168371102e2be45ca404f808e287429981810012255c5098a17141e28540208a1f009e262c60290170cfe0fcc3d9805913b21aec3a883cf0d16286430786a5013101665078009142a010450f86ab00b2286430980998af60ad4510808ba42246dc69740598f66002450a898b180a0db2027ca0f0082287c027897b13b1013e0208a1f0116283a023c041143e011c4ec804f0a8a15242998a17141e060402c88ef132a022e5de8c2d14320eb44f94059801228544ab8a13202e19fc1f987b30d763452027c05900122854100804e80cf414c23e4059808e) (ReplayFast.packedGroup 6 0x1ad43128755039a0a643478795098a198a246c6c70bfd0ece30c86c70bfe18042ce85c51ad60a644d788650c121fc42b691bb08a60ecc24686e920de1e541068289066d18262ad87f10c5249148dd46018d8e17fc2b3855b076615aa2ffc62b1a7517f631483df0cc517c636385f08bf3399c80545f183622ff4195866a8bdb0b8416f808302f117ae03e8fe906563f82078c4af01e206822f4c55b066d178e5af8ba1018d0bae17593888bb3114c2b545d58ff61cf42ea4179998e3c1c0bc45d59b122eac55d44819576243c3098b13090200141d48c91176e1a7484245d18d7225c22e4c7b70f5618bc14180550acd17162ab854b0079170e2b593750ad916c671d8d2727ee159a247ce3b091e3b349698567285e37bc0868d3289ab15245da44b18c624cea1bac6cb0acd0bc636d82f11f7d084e3b282128633209c64f423790420162109c3cf096207e4357920909a9051653682811196297202cc7b300b2205a04dc75b0f6620847d6809b2049047e1ba80d706320c5c1cc839b046e084c3d082a9028a047c62c856884cb186413292368a2b186439b8b58870714545f183828b57024401e41a1955a115a076cbc901d9016e578840f0032136c225829b00b6096c0d0879503c61a548f945a7839a0e3212fc6a504bd167e0ac86048aeb1e7c624443b874210ea158c7a7056115ce8a087788a331edc28c455d8aba17b2005c55d001511ce2ae847288f3157423c456f8aba178a2b6c573142915ae2b68a148acf15bc50a4563a71a28522add2f1142915669d78a1488d711ac50a40e381c62852074c0e9142903be0778a1488cb119450a45578bb228522aac5c9142915462e28a148a9b170c50a446f88de28522a5c5d5142911862308a1488e311c450a446988d2285229ec53d255d151e4138b8c85db1f9494b414785da051a2a1c82d0f8d14ee3418280809b1504026415f8d8e057a17ec2fd187514de015913a8a631ae43d841db8c4e076a28cc62f23f1072601b81c88a2f1d4c63d43698c4a0da228ac54915a1143e35987e6889b1acc22644858d2e1212283c62d1d0d03ee17f80fa80ef1d4403b44f78c621c72265c7b710550c260048a2283f318940fc418383060c22262c3b11a7910e62ba8a1485974f8c21c423b8c5a0b2a020c041047512be0209368834b01040d2449f80824e7223bc0410ab511b602089a488c7010478044558082305a222c0410cf910ae02085f0880f01049e943c9808246d2186c04118a90c2e020830c8613010454242d980820c2a16ac04106110b3e020883085030104551423380821562100c04114d507ce020855683af010452d41bb8082281a0b5c0410f71056e0208a968267010454740e180821b5a063cd89172e218a023c3ff008e26aa057ca810af62a62004c20100120b5203ac0750d150216860857b145901b66468a1a808f09cc3a24009818e288422b806d104e02145c78a1b14321a64610874b010a10ac506806d104e20543d28c9f00122e2c0b590c113e602bc909804727ae203c10d8dab0059031e4138e0a810b0214063889b1435031e042874b104e4ae450d809b801218b4119813f0ba62f2414090391b620edc37d40858082287c0368add0e96209c2ef8a130e9601b4413837101362c3470580850012285407080c70a82220a063c0410146002450a84e709b6209c30686031ea204cc7f685d3021e2f6c8fb830d0dfa286483a898d018e253c85e82e681c3136c413854f0c1a180c0ac85d31b2647da05bc6d30032153c84340858bbe002450a80e10082021404f8a19143e0b344ab8a0d141e284c308916d0f863f541fe8d25132e02dc5ad8d31023e0aa442685b104ca249a070c041001228540429369144202f62c093d71421021604280a38082473450f4085808202f45098a19143e0b3450689bd141e0214308916d1faa0ff44c9898b016e34945ad811f014634c460d895f120616c4154804b190e397a05ec0410f42139c5358a6d145245b48e687c3067e26344688563062d02de4c58a0f180a3184509409b80821d2c41385df00da00e42e884d30c8e204c3d386030c12026c05b815b0aae4584014850922fa3b3432140b78e96209c2e888130f4e1e943238159016e02f423f8d931bba10ec236931c813700e42a7809b02b6500c8b08ab1263a11b420384c2818f26346978e21143101b603688270c4e1d2c38886f308aa002491784d3207e031c565803d070a16aa063c04100da209c3a5871108aa48bc26986270de6002426c84730bbe06ec231842b1032382c2ce85f9098a108c34b86c7143e1fd42e08009155a1f0c4c58c05141e284c630892280db031c22a82270e961c4431386f300da0e1401e846d095e48bc402933880db010406381f308aa1d2c38883a10c4e1bcc070847700da139433486c50d8e007c92e8ba905ae0d6c16e8f8f07921552036c0c703e611543a587110742189c37980e108ae0024924903f091e41bc0eb84b923d226140369225263a2aac3e080871316301406381f3059e115c23b8009142a19d416c844509ce38142cf856b16b62a020f9c0c7059e002433a8041093e1e9c22a874b0e22031c1d086270de60384167847719da0ee42ac88050a020cc40f9848f20ed127e020874b0e22031c3138477093e33b42ac84231565127e06382cf093d131638886270989)) (q (ReplayFast.packedGroup 6 0x12bc3e0898b0c0e2b3427184990a0a14241198ecd0dae2e7c2b5812d01de156c830859d09822d7c09a842b2782195e35d865c8933044430384e323760d7c19c8acd20ca05c402e8657013e126476686d7173e15ac07781e30b3a1b2c01e84c1097a12bc28886970d161daa24cc6570a02030c060809f00ba12bc0c085110d2e1dac86b878f0ef6126478e846503c61a2e6b2865d83961a3a288c7c1131630145af898d118a28749308d03172e1cec4f982c30f420a94509837b124e144232bc2330afe1b5c280460781d21b5c284850100f608ca2a1ca0113ee27ec4fa86a50b6639f2231ca2303760804506846305421f1224fc5b314523a4419d83771dd2159435a448f93f616cc1034113822604341b1c5091d9a15b2088c363216a40dc4108acd0222123c2a08c30891f115c1b191b302e2127481b90b51a461ca450c86fd0a1245f41df86570ee2446c3d98a1a88133b3484b86f887833b5c2b5408b8a0a15fc1e0811306be446404543c1961632c4013808a874f15fc36b4363905a46cc1d3836308ad0e9e296854286c729240b884af0f82262c5af8a230ffa167430782d39ffa284a118c113021a1b5c2844171a42205c210eca8906ee28b20b8c1711ee608c422b921b074e0d8c1ae86bf149208741e0871f08d215ac2b686cb027246b48ea421d82e20d74524823108ae486c1d386bf078205c47b9823108ae01f410e835d0d7e0b4c2848729091e0fa62b5859d0f8226a44c543a7a7ae08c21b2d3b507a90c4e4c6898b132e23445af884d07320e6c18991ff13a90c4e3fe87fb1756047413485bf02a2053c1a389be85a7147c2048504846348440b88f7306ba115c35f823122e20b4c79b83e90cba11a2169d17102e20d7422b82d314462924741898b16be2dfc50b42d3a2e208c40b88f730e3e0d74524821d06ca0ce422b86bf08d2170c358856b0ada1424282859d0272034c24982330d86433c2e2820d093e477434b87c1132e213450b86e30626416c1cd423182e20d745248f730672115c35f917104623cdc3e0898b132e2d7c4268a1705a63e5c4ea42d397a20e9c4e24231a2e205c41ae8a49043a0ce422b86bf04621a2c16986dd0b610b4e0f286ce84631afc22b817106ba3dcc10e91710c0e1ca41c4847b06ca0d8c19c851f0dbe1edc36d823105a6142424786d707b61ac42b58563093e17148f9829915ad0b4e16986d48dbf35943e08997109a262c5af898d11a2292450b86df0dc707944ea46dfa7821fec2d7931507320e6c0a783468db71edc141460784661f044c58b5f0c0e147a2d8ca4d0d4a2a4a28fc5b10a0905c6571921102e10f065118b53082906de1b8907f149105c60b89125036d05c628f81b7078205c21f7d0430ff2168c5314171836e147c1f781711aa6141428483d70862414c17282e10616068c0f5868f02d623a236bc56d1c76159a281c503201e2a0a2d8c5c30b6214021c2c38500151b563ac87aa8d171b74544465d8f82262c5af86079492105451141b795c648440db45038b460f52235c46b0c0d06de8b881b6882b2dfc7fe8a62836f0fbc22b87f10dfa06dc5498a4d15422c041df8502836f19741f787f10fde2b3403f86db0eda1dfc39586fd08ae1afc20381b7077e3b3436b87c10daa262c5af84150d160f5236dc2330a09197632e86da8dbb285c5248c72882b29245bf841527c11b6e22b83ef0d7e1fbc3f886fd0a062b34394877f0eda0efc76683eb09961b5c36d86d514921f044c58b5f07aa2dfc34546d58daa077a36dca9322362a6a36ac5a30da91b5e53f911b15011b565a993c08a07260c284431f80fa140a10ecf7306ba1cb41f3831f043a1422368c1250059102623485c2836f01f48448509208a00341d88db70f4e313c0db940e87df1c8ca1783ef08121fc4014802b05ba3792367c9c912ea2752361d1ad2335140e1f085028d7f115c05193d724360ba436191250d7e1b349088a228d9b370c4c58a13142e28345af8eac8d870d747a146bf81460eb40d046698256432a1b9c6630cd21a5c0c583728d6f00b428281130fe11ad667d8317145110061eb84008c1f1fac3f7825d0ad62cac2b3447f88de15aa239c00d08fe2c840148472861b183c18686f488b71b9c371873b08b51ace23486f88d6315b42b581391a191aa607486a308fe156a351c4710c661bca34ec63119f11a3620c868c8d37189466f46918c4a1a0c773856a81eb14e478c82f70f6e03d2346c4b3133519fe316875d0cfd1a2e2ce856a8d0f1bcc498846900591a0e2fe85ff0c8d194632486510c2e090c8f740938f6e024c4dd85248d03038c2b3467f88de1bca33ec625183119d6016865981d2159a329c0750ad5193e23786078aa215aa2ebd1e700f6338217bc539194507ee07481fa84d711a42b540cf819e31e430341df81d215b20b6c4e720862e5c65f90711d52175a019c0330c3212a42528c91176e1ba4135816d067e0ddc0e282f703be0e62323c55b0acd0a2613d828903d9190e1bc85be8bf326c42fc463f972e128225fc62f082e0ef2227c44f097e421a31bd30715d1188607483dd87ba156a125c24b052e04da30fc3b71c2910be2ce8566879f1fc4414850884270b8417281b1061507460fc86250f661abc74080770ea2198c0d581d1079e084c4e88795085e39522f4d06f007a2e247e085e88c03) (ReplayFast.packedGroup 6 0x1e94314862b1316191c5af859d1036288a06ac171022212bc0458caf0316031c06b80d501d6211463640eb895e28e451685a317b1035e04587231e5646f206ac6af0e4617f46578f2b0c4a02a43f8872f04b208c408686b70d5a1d242b390611cea1a3a063c17113e5030e06b917e8117115c50c808b0012030c0b88d2f018e0444257808b13e6285c06a87c1131a2314201886b09da13bc2798997109a283419d8c6d12fa0b0c0c98e69107a22e443a90ed01cb053c63240d59a523eca063c0c7018605c40458d2f0f6612bc4f9881f171e1d443f78bcf1b8a0ce46a38bc9071614641f58b84818f022c08880c30f66207c5c785dd1a11030e8db808a811f064c859408b9446115c0b88111011e022c06180c701ca03ac25784f3022626c44d789b7118e2ecc468884d0f7e325409982a106ee0cec6368e7b0e020b0c18a816701b2098c06a886f114e20cc7318238826728bc4df8f390d32276c3608a30822705c4088808f0116030c06380e51ba103ae2578b53040d0396257859d0b46342c65b8a7f145a27fc10e8a810d3218443df898d11a223c42b28e7a818f031c04780c30a5e14140458fa11362231c5d98171095e1efc02e808f02ea0f5c045852f0a3e32540728ce3145e26fc79c869903c6276c27b8a3081cb280434c80dd1405031e04780c302ea0f5c29785050116147c79b81710ace034c97180511552038c31a821f09c634bc524918506721ccc7088a0c818705c408884af0116023c21287c1131a262c5af8c05018e123c20a83ef26be087413a87f711d6373c2dc8a29202e139c7548f4b01ca030c0b640c782e2044425787c1131a022c4c58b5f11a202746e840a188e2100204ec59d01d64ed42b383770955022e511845702e212bc5a9809d0182168c04780a10a5e05c45bf87f906e21ccc08980c70115044e79b93c10a3a2d046d4862f1e8e1e2a050c09d0222028450b40e580060ea470640a1822205c425787c113162d7c20a83ef04ea1fdc602898d11d60c3c047842513e6286450984e71b0619a47a58ba1006a25e405086d901861d0a050cb0f143a139c0b680030141030e30881e081431164706409d811e05c405080c7013a14bc0ba83a70a090276088808f0142027406180c0818f152426a8505237601ec27140c382e212bc3e08995128a262c5af808f084a1fe450e873b09e61f940638915126a0d2c23d8e992376050c0a884e303f626f2050c71301421fc2060c111142d028626091ba813b05c42ce856701d2138c8dd83e10369023e511845702e20444047809d095e2f6425785a3196e29fc51689ff043a058419d87bf131a262c4cb88d116be213418b8701073603642b2904f1aa238e204ec4571432023c52481710182030c2ce809d13ee28940808dce813b05c404780c101861674257809d1a5e155c5de898b16be081c8d687130d461fc45e58300813b147c6e885330491023e511845702260444389808f018205c425780e50a660274099869722da02843a484cb0d91058653f86a5148104ce6818733074207fa072c171022212bc0898713011e1f044c58b5f01ca1fe46a287330fe246ec23d8467007e285c25789f31432283c4de87c1132e21344ca894513162d7c2be86a502a23b14063880110ae35440cd90e31931044e0898456825b1edc9a18525082e12c49f1411381ca05c4088808f142e12bc3e0898b16be26344a78a1d13e6286450786a50af21a4c31f842a81cb0444047809d8b46285a047ca23018205c406185570b8a02740478456813b089c361871308d246f2047c171095e0304061854b0aae16743e0898b16be023c28285090a363b3436b81df09c62b341af8325173e1eac2ad809d26064f02047c111018205c4061859d095e1f044c58b5f142e27cc0478e3300f6138c8dd83db03c612c49e0408f82e2030c2ce85c504c2142c50c8a1d141e05c425787c113162d7c3fc873b0c2626544428945131a23144a784f30fca1a9434986a51b12031c43389bd126a0c8443d84c9011e1662061c3c10ace15ac299857f1b39030651180c101ca05c408880c30e26044c0dd8201026628340d282a106760ddc6e79093135e33941864113818203940888171095e1f044c58b5f14921052061c0e502e2030423184af0f82262c5af8543131a234424f8dd0818303040968a228183039408881711c161c4c3f88d4702260d9c699824f04b2102428485010b8608cc23880c10186078c31a8aeb0ee6082c98d412d88ae0444072851f046605c425787c113162d7c09685091d9a3e842b5412d82e20444257851f09fe01ec5668dd101d64ed4150830081cb04440b8812d0e261fc48dd836108ae13042b78a23095e1f044c58b5f098210541f783710e6637c4233906f02c2141428482331d9a124c5cd80e5044e0c9c20f931d098616aa0b0cdf103c60582233c63308ce1bca0b0c23302c215fc8748f270a020504766849317360394113841f26811306234856d09331aa407791ac825b115c5118111025a1264282850904660efc04f811102e212bc3e0898b16be10541f787f7131a253c4f98a1d1432184c50786a50c9a370437e87f10672130415e8d251425130650c85110d4a283a24cc05d022205c409684af0f82262c5af841507de1fdc4c688c513e6286450b8a1d203618fc2bc842b8afa215a096c1710222))))) (q (q (q (ReplayFast.packedGroup 6 0x5b405f8a1701e212bc3e0898b16be4f042d785ad132e21344c9895f109226344628007043a048439189f314361cd486193e110ce0ecc42a89d90d42324476f8e970692384c0ca8291054a079c4a583fb002d03c605f800701e2262c5af819081e31f0474180f11436334c5074191817e001c3918a1b0e6a235c9f0412183024f044d8892b17661f0474180f114264e8c95440bf843a001c391816d195e1abc3128cdb03160efc0ff80bf095e1f044c6898b16be301409080e70f6e19f40bd8d270ad616742ab85c5087e37448f991410c124972090c8c5123e12bc6c481810ff22e5c50989f30e761af44528b93124d02fe39186af03f202fc0b681a10f82262c5af818111ae374205fc2b101cd02d63db8202800f001c22b406d929e0644349891f0c26052470188f1054a3e1c27e82bd24ad001e511800700d308742bb81fe800f001c0368068810f0f1c8594069a7860772003ca19043a07fc036800700d22ef474185d1141d01a650e858b13162d7c4c6894f000e142c30987f9172e37446c4873b0416217455d89f310fa01a44de85d1141e1a9462b8ca104be0af415a4069932a22144c688c50725001e3368089010e32545de87c10f7a3a0c17484af05de287450993a30c2645445248a0d1ba212544d889b5124224ac46089450b0e0aa4153858b000e02d445687030c82216c03484fc816b1af439d873d080a30d4090833d1e29021e50e8995128a162c4c6898b180a2d7c4a786130ff22e5c6c48a130e764e8c35e88f10b0e01240f2892718ce05442f085f680db01b42d181fe80db021c0ff808900da12bc5088a190f82265c426898b16be264c4af898d016a286c4f9869903f502d63e08997109a46bc05f8a9480db021c0ff85af0b5a4ecc0368a1d06f2286c0db8a19191a08344c6899310ca257c240406d94322d8c03640879432081c0ff85af0b5a16740b68089016a084410e8a1d095e1f044c58b5f0ff60de443184af0f822654442898d129e27cc2c580870ba2283c352819198ee0642043d267010e11da10ec0891421084610593e113622ecc3e08e8303421b046e140b5840e07fc2d785ad0b3a02243fb80b5095e284450e87c113162d7c3fb85af0e7a3efc2ea88b50c261f044cb884d131a253c10886a50d4e04cc0a88a0f0ba226f205aca1d011228443998fbf10a202d417d82f90342028c00a86bb12e2266c6e18a0f07e6264c35283cd120d02d639e8abb0c26022450887330f6e1f044c68997129e213410886970d4a132c50790530b9202d2108ce6f0e0608f4325420b8db6235c1ae8acd01d23d72103c16d030107fe0b68a1683f718445ae88c5129e05243fd90c31e820e5c2c585871e9102fe3a0873f0b5e1fdc05f8e9683cb16a438185e310ad078e150833b1e4a31b20e2c065232a10a464941b5854a3e1ca15864c834b0be421b419394ca1a6453341918d26215a0c1c3cd204505b622b90b1144605b40c18191236629240448a11143a286c2708619201626c446091711a5d0646416854d0c1d060e8d9816d0322060c657917103161f044c688c513e631b45064191832202248b884af1a5e14a450c8a11143a283c309865e83231edc41691710a9a03042b381930c3e06449a141939a8e182a0c8c4b70a5505b6858816c830745c4257416d990205b20bac987278105c652c861314a905be07785550acd05b65119171095e1f044c5898d11a246cc5af8dd102da1674416860e82db127c4f9414f8a9a14820a5c15321c504ce1ce823f0735044e0b781c4822310440388f19158103e61e38abc81cb253c48f88f128562cca06bc555007903562ac8566818f17bc7e440c18a9a15aa04ec98d143241d450d408b8f662c343b28d128113115c0448adf0e46022a044c08b0e46030404483e5079e0842044c0c1018e022c39180d502e2044425784f3011202745448a4d14724c9c65d8a9b0d3e0cec0ec86c70bfe334c57f85fd007e26344c98997118a234430d895f109a31b4061818b1d3e2a844bf82650a2a219c01a8873107622f407281911ecd02760b884af16a205c4088808b013a168c755409d895e32dc5168183067603e43df86c7131a262c4628b5f0582140c0c58e9e81130304063808b0e4603540b88111095e18e43f883391a8e035c3e0898d1326265c04488c511a2257c4268a4d14724c9c65d8a9b0d3e31b474281d90d8e0c040c58e9f04621b5c550802d01a6099428a82350636219c0b38fde811305c408880d5018e030404587230fe20ce406b80891a8e262c4cb8b5f109a02742ce85570b8a0f548d686270dea086c35b85331c3902766a383390ace15ac0869095005a44cc295852304b21e94299815f16522924311869703ca26fa044c4af0f8226344c9898b132e2314468895f16be3014426809d0296373c5188a2514521ffc34f8d4d07fa318478983f50f3a13ac39f8677124e3fbc04440d782e2030404587230fe2351c0638111095e2a2465b8a2d043a0c0407c81010ff60f7c99f8dcf1d4a1cbc2ce810d0acd03065118171011612bc06b80c10f82262c5af87230b461ff43fc813306e21ccc31387f11a8a1bd449891bb06c20c8c08941338266030406b87d1143904ce06a8a1a822737946cc86c70e0903ae151911481af031c045872301aa05c425787f1067246ec1f383010a120a7c02e83730f82) (q (ReplayFast.packedGroup 6 0x1e42032c457142212bc003806527e2019409089f30176022c2c481608177001c3e0898d118a253c525896b150e1a942c5814918ae097c2c380e50f3e185420187e281171f044c688c517163d3405d879f011504862578a11000e01949f8800700ca1f044c68b8b024221ac00484131441048603287c1131a23145c589f3038a04847a681b5011602ec34c8edc8243001c3e0898b16be2a9c54c8a872186362409041c58f8226345c589f3047a2b0c6f487c1131a03745c58f4d1766262c0e28a22817702ec3e041b5800e1f044c6879f0f4206d434c93c48117185c30a859101150196032845684c33244645900b04e23dd20dac94f123e2e2c0a488f11e9a164c0da40258d321ef44c98c1b131a0ad47a582a50049064607b85851b26049e2a68190804b009442b8919106613341e183f7084d005634c87bd1326257c4c58b5f228a2f9c4c68b8b1e9a306c1fe804b09d213ac5e987a1024e2eec43184831cbe023c42882f50029049e2de9261024e3532032c0651421018e27484eb00c5023e1aa810515fd018e012885711f220cc1e8808e80971a643de899312be262c5af914517ce26345c58f4d180a231415a8f4b197e0a947ba8bbb0a26012c493819905e6018a032c065074608f212cc0e91b261262032c0651431091e2a6853509b6088e30294030acd0196032822300ca27cc11e82ef048e0bbc03287bf131a264c4c58bb31716257c5af8f4d14361844a148be71dc5091e54d861120ea02ee4c681490f7a26345c58f4d129e164c25188571c060ad41528f871c5642ca032c45700ca02ec43589f30012226c3a8882705de08fc1238a3b14aa05c451386a5054234942ef8a4e848f019405d823f13e60bbc44d800910d613841d1800715221e2451b8b2f149508fe413854f09b62554096c5d30c0502ee50889f305de019411f85d1017603d43b587c3131a091c00085390b0215340968a0c848f001c462894f1522292c4b58149048d03d63db87490d76141c34e80f4848f001c4f7919916d639e459990091eaa122c12387e2847f286411e89f305de288c3e0898d17163d345d981c51315089e3e0898b180a2d7c65f810a838b284c2c888611dc502ee05d82ef038908762a68524838b08f405d81bd9bd23fd205dca0b017626344a7823f13f605b40038a09140a28044c6898b17162d7c6028861197e40845e6406d8d4a28ea032c457142228640e2806d13e608f403289bc811311c425f40658c5a1edc03284af0f8226345c588c51e9a164c81587ab053e32e4044821d1c06164442b406d943227cc0e284af047a37a43e08da7131a0d4c1aa894f123e16042c8854d10ae2b0411381bd13821a94036423f800e282411f858113ee093e2a68ac0847f001c5008a091bd2373463341c588ae284450c89f3095e08f44de87c1131a164c462891f27460712113c7c1131a231448f80652056380c27e8575044d08f60038a20838b0d340e242399bd22b0a11bc8611799089e10e859305460a947c3421d80ca1912108c6631ae619aa105c73b1a05081e8d28d29156d080e3cc807109a107fe2a0845083f70f7c75941e58c3e077a0f1c5c503a9076e3ac896683ab11fc2b380ef007906f65468a4703aa3e420dbca2f144e319c51241a18ad6159c84a933683371e9c837840b18d505b64fc84df13f505362708d9480d32dd4282400780d2127400340db8d3e28ea04ec0db0ad1026e30d814d11e1022e3f182c5011318ec1834069811201a45088553000d01a622b80070012022c034800713e60bbc410886b011234a404d85cd239e110c04e8d2f070e04c450884e111e226343e18b7d1ac90276003816d0137022c6948069000e27cc17787f5011217048d98d2f11e20272045c007241e001c435819b09c2026c04580691a5e08dc95c87b313e60bbc41087511a12151c6e2859d04822f243b587c3131a262c4788c051d2233cc58b419b800e022c0348d2f0fea02240cd920f0b81066e0448a55000e026c52c808b00d227cc17787d70a8e277a045c821011608da0b6c81f07e102fe156830b0bd9021e7a38e950a6e459a034d211000f01a422b8089000e1c4c043819b017e05b450686230d8e17fc75d86270cc60f646ab815f0ab2159c2ce8a23095e380205ac749016902fe31387131a86076c05f8dbc810f021c22b419b800e1c4c2609251000d064624c85668243184434c87c113162d7c4c9895f131a253c5f3819110ce3a5c075819b0b4903c619c8f06810f288c00386d902da03c40908087149212bc50b87c113162d7c4c688d1118a4f846c48bab14361d0455d8a0d1152078c4f941918c221a643e0898b16be263488b81491f860ad2043c007024202240b680f1095e1f044c58b5f131a285c6c48a110322286c1bc89f3222e219c55d8a190d3218440a48ea11d2e23c40cd808701d5064638987fb0ffa1ccc2ce86a30742191a090c16d01e212bc3e08997109a262c5af898d11a2001c38986d90cda1d2431686f5041a04845248d2f27c206446c491b104d2283438089f2832328b45a789fe8243001c38987490c5a1bcc23486a30932409c1d0906f23760cc45d6864681e303c40038121143606f44c58b5f1ba2001c389859d04d650ba090c71311ad03c600387130e9218b457980bf88d250ba003c00708ad005e16d8a10800f01a450e8a230112) (ReplayFast.packedGroup 6 0xa02158c00714110a4e00389d28523001c52e4219800e2a6210ac007150d079e0038aa6838b001c52541c1800e29b20dec00706dd0666003873082ef001c548411d800e27ba057c007146d019638581768063001c548857b14fd00865c58ac30916000447588c51316265c5d98b5f180a2134591900d12ba430c55d8863121e246c497888f0e1a008487182450b2a054c2ed845c802b28640038031002a04744358065015d06462bd8a8080cb0474004869913e621ac00a806509e61efc4c6823d0af6171c541411d8062286c00a8a23000e1a643df898b16be264c4af898d1716253c308811d141227fc0318d890267163c08c411d847a047434c87bf131a231407f81990389047634c87bf131a2e2c308894f00c6262c5af899312be2ecc08c837b1645011e4788b4b008e03aa050c71509810056018801513e6028434c8009104e08f46f4811d07e208bc4cf411d801227cc43582c70c221a644a78b8b1662047447884e718e229a208ec2bb0fd102860038a99001206f200ac23d002a028451181d901ff1a643df898b16be264c4af90eb131a50a4308894f1716018c4cb884d01fe04741bd8fa9107204ca07fc6990c222f9c87581e7023102860188a1a80c71c2c3f482430c95012e34c87bf13162d7c4c9895f131a1614012cb8b24b21a643088be728522eec71e9010802b27cc0508031234a17bc03284f3002226344c5894f171623146028f4d002a2a6c4f8861103323ef41a687af0582071429685410f423b545378a4d1686009200ac0a113e603fc0188011131a2e2c7a691a5132e21344c58b5f1326257c00080651436005402589db03220d345398118809714b40e04015a85218445f390eb17163d342f784f3042a06640e085452152046400a814713890056308801500c6012a10acb8b1e9a27844ae8bbb03cf218c7e78350838323144a78218836b1efc4c58b5f04fa161442b41278f420aa465f8f7510da2aec6c18913106e117c1d740ff814200c42f7806509e6049c07f40b990ae316445380b8824f37a469491a50022325c4c685c713d503fe6f48031234a282c5018a0513ae455c3df89591a0611044c6898b038607044a78b8b10ca2d7c8ce89370fd22c6c3fd831104290286003803115321844553919913de28248d285ef00ca13cc008853b131a264c4c58997129e2314424895f16be213407f80070db22a644f791991b6a12243088be721d61bf450485ef09e6028451b81b512ba16e40938a6c836b21b44b9870f06920a44871901b00d602940f340a1814239b473240ff800e2a644a78db509122a7c6cf81b480b70a845a74031847a016c07f803080b700c411e80091136016a07fcc5f10d6002420940a186862cea018c0311445016e6f489048063001c07f803113e6019435d823d00b60b3c05081bd0c5a1d2484880bb81761e42104ca4903371f045d98b228143098c3e0898d131600045af81ef037a18b43a4819b01421bf46c98da703be03a419c93e8814302843a4862d0a2e1a1c21d83a10ace4dfc2f9931c83df4ed46e8405b8d7601944f981ef02de47cc02d81bd0c5a0ac404e8d9303be11bc03a8f1d007a33dc611405b80ca05bc8f986bb00b6150426d82230aa200f40e6829900e2310416c8209086a481a0f7c6bb00ca27cc1178293282a1d245248d2f058a16742aa855117d607bc01e42c58ad63b345c2409d8a5a0272149c6bb00b6150426d8a49044616742aa855117d600f437e91dd1bd106761bc85a08047001c51b934f05420cec0808ce91b9e2eac021870114e60e6c13484ad116a0a4c01080231fc6263c1a340ff800e00c44f9819d15224b546d38007152203fc16780aa81ff001c5488de90dfa279c04582b10ed603fc517419d800e00c44f9819d059e08f47fa80ab8dfa37a431687490dea1bcc0dc86b9229a3fc405542bd816647020cec9f3047a3fd403285ef09e61bf46f4870b0e120ac4697808b0ed6023c76a408b8c5a1d2437a86b909b6022c3ca819d22950ac63a4867f0d46409c1d080d70c8d098e35d851d1a1610445a089a10b4e1712018ca190062288a11cc57b151100c63e0823d04c627cc4c6898b006213e205dd14d0de500c65c58065006214b411c809d8d76328c3db87491a2a141c34e91eb1e32025c2924031800223ac5c58065013a1a945078ac30dfe00c204ec5ef000223ac5c5866d00ca13cc2e38031007f283c05d8a1280631aec7a6858516be136c2a0844b158619b46f4870910be21044bc888d130e1fe45cb8dd114263514018874309ce00fc253809c854f30145af84e70b66410c5d08cbf172e316a0a4c6bb0a82136c22584f702920442034c51d168214bc034426384c62862035c021032a0a4470982c9073e0a940a9889100d504866028b5f09ce04843348ffc84c7288c4f982631fea08f212fc5b904bd098e4f9823d04c609d635389d884c71c2438587bf131a262c5d988c511d600045af858515b2215c443834d1de616e41bc8abb0b6e340c25389d9033232a4160881d0f4215a20dac7bf131a23140da425f9f7e507c25041b5838a06d20ffc6b909b607fa0e2c105281506d66f5859a80b7150426d86bb0032016c22883e1277200b20a4cb41012e47ca090cb5f01763efc82140e5820e192c2cb842c817730145af84e71ffa410c65f83f904ea316a045c4db0d72))) (q (q (ReplayFast.packedGroup 6 0xb42cf81df020b154423a41018a9e136c3578af10032103c228803d039a180414c8661088903b635786250f6e306408088dd02de1abc31280ed0bd10406357862518321edc82e816f0079008e01180fd857a079a011c02313e5010e1bb82b113f216443e08da71316265c7d4884d008642dc8264043980a2d7c15882b713f627e40b6859110c2164c65f810b1c7a1682011c0330cda003c07e8145038202bc1678023067604046e78ce912ba0a845d580430e020e6c14784ad209e46c4447810505261f044c688c5158a346c79f818c820b17bc04f8fab02a501ee7958545005e14147408b2d00f63c3a07ec00f006600543578625049e03f41048293015e008c0e2833b054207643558dc715ea0a44081c05d19c103f63db85390b9626ec10e40338066115a047c8650bb21b82019ca2313e6023c0078015057e03f40198219152a295c533834d0b221f046d3898b17661c1c4308e67164500ce019829103820c4416087c1180e18644c9898b2346257c5af82a3054a430c4ae82611eea00d43508bb71142044a019c5ef0c72040c3e0834d131a264c4c5899717662e2c462886512be2d7c42685931586430c539848b020a1cd477f8d6b1192135c0d485f910be2104350889f114e22f4449803302a643b2082ca69209a0b2c43087ad013e2d32081c5ef149e29643e0834d131a264c4c58997171623144af8b5f109a2b0c77f900d2186257424580351daa22f40828103058643b415182a50d42098207eca1b047a003c15f815d061e023c50887c10a1617bc07e42cb939e4134122894281fb26345c58593132e21344c58b5f1326257c43293c1069a2b0c8618a731f9216fc50e87f7094a12a430c8eff035203f437442bf801e00540ae87110c4e3b640eac64f007a15540ea40b789b602da108c2110f4505760ae8a22857b282c145c63d14710576047800f0bde05740dd815b03ae2834138c281000226bc47083450b26196c1bb8ce914e60e6c5d58741169907ee117814513f2280c4fa89fb02da0ddc3e08fa91b4e262c4cb8b5f109a0df485b822682bb023c00a8639047a08bc0ae89f9140627d41bb87c11f52262c4cb8da70b222d7c42681bfa16e402c826415d847a051631e8a0c811f115c0078015245213cc2f7815d1536079c5058a4d069a1a7c3df898d1326262c4cb8b8b0002257c602884d158628e42458145037e29bc55082650a2a1c1c76a808f1f521e8433488da82bb003c00a815d028a1f044c58b5f037e05ac9e091230b3a2cb42b381fb0c8d092635082118d3e2772010c021131907865338c8b14d106fe0a2816f0c4e1c448d6816b0d464ce20a2d2290a5a33842a681a1028a15ac08785d7212a0ca415e8522834314b42a681a0833700bc2468b2c82bb29244f9819b0479043e5f1810f0f090516296854d165a0682078ca4d14721a7c145400f88ae285c11e857b001d02ee3a481b8801f08f45118015001e02ec04082cb13e502ee05d8ed3047902ee00a800f0c4a3cac0af80bb03ce282c184834d1b4e1f0437e898d0d3600040a28a38817708f400a800f1e5618940af80a901e21f044c58b5f017604fc30340bb8f82262c5af898d017600040f740f1802a3cac312815f0d5e1edc60c905d0b8a1a0401e408d8b06215a040c217129239fa007c457001e0c5450b8015001e18e40408589047902063e08997109a262c5af898d118a2e2c4fc829114ae2b0c2c79117069a0afc8618d890b1a218c826886f0f5a09140a89120801f115c511800f0c4613cc00a8639141a05743e0898d1326262c5c5895f16be020454089ff042a298c4f290c312ba008435086190e6a324476f81e081032d7c09f80f11b120924040911721861a8442e887d037e08446028a4714d20ff42d4808c837f0f9436281be8493280c15f8a94837f445c861886312da06fc108d013057e27ea0dfc639140a2b0c2c686fd0e1a08d4108413f857604fa0aeca17001e188c50680150f820aec4c58b5f027e0d0411e898b16be4f0450e8a0f143626345c5858d13162d7c4c9895f0c321cd4805869f0ce627cc959858f1dfe09c47a4413f87721ccc3a787f90b3a168c0ea408193d6404c4f0400f802a0aec0078081141627fc4fd8da10e660ee48ab4081801e1f044c688c51716005436381bf03ce2a24000834d158628e42bd86fd0d0617fc2fe80810ab615b425c85e50be604fc0ae931c837f08f400787c113162d7c4c682bb002a00040df816b142e0924165c2bf14390926363871117f217f483741bfa6560eec1b240f184320bbc6b582c0801f003c4f940bb93fe0ac44fa822f0669003e11e8a23002a0aec10480f1142e0d041f383df0176003c5f1857b0289003e1a083e707be02ec83786c70bfe36b414d802d028a003c2d182cb04924f0205dd06f0d8e189c38880bb02be17fc8d6800f26fe06fa078c6c709ca38cc741898b16be285c9e0859d0b4603c418dc65917c503c62ff85fd0cd641bc0c580f0828b03a436b40f18ab61424341805d0b8a03c46494015802a115a003c00702890c5e0038786862b001c943415d800e0572188c00726490b3600382cc861b001c6ac4307800e0d5a180c00719ad0bd600393cc8253001c09442f3800e4cd2177c00724dd0b6e00392f6859f001c9a742c7800e3402162c0071ef50b060038a9e8577001c1674281800e) (ReplayFast.packedGroup 6 0x8e4bf898d1a1e1f0a010c001131a2f0a003c0070071003e1678ffd0381001e0108015000e1abc312866d0046003c79580a90066011c16a802f007e03dc5f18b29005a0bcc02785fd049a00dc8378136809f47cc0548f2b0d5e18945f18b29005a17f41948253074a41bc6a584d319ee1c12017c0a9003e00ba023c015000e02a479580210c4a19b4011800f02be03dc0cd803f9446115c741898d13162e2c5af89f3047a00fc77f803584be0232017c02f1e561abc2a2908b02b22f8c0168329165900ce52480210046288c01985b304020704514863d13f500be2a280a90d5e007c01783950bfa0ca40274033838e262c3e08456804300540078007004601c435787b70c4a14b465180210b9e14940978097006605ec3d540338f0a3a02010c0e70d5e1edc33e8b890a5a328c92a8ce0800f115c011800f0bde005431c8033000e011c03580350b02016c0108a5e80d7282c50189f7020227ea023c10b03cd00d631c806b153629bc526834d09ce1a7c1fe8cd31b4e26344c9898b132e160c2c28b8b118a257c602884d168631842da807510ce2aec01a886315b225e40d48527008d01d61a6826504e6149c826406b869a01ac5338a450f82369c4c58585054e04840d4406b89e617bc31c8021869a1f046d3898d1326262c4cb8bb300d6160c2c288c518362d7c4268f35218609f414288f3122a215c01084cd048a438c51e82c9014a09ba035c98d1316265c5c58b5f109a161456185b9218609f42c1888f0296215a003c0330046003c00a922900f648a40038c3903cd001e914814d00d608640e082910b664624603800721a60de41bd83ff0ce2219c07591a280d748a402d8581245217bc31c8a4f0f822d8439a80208067288c019803980e2008a019c9f31436003c296801500ea008c31c8033049208f43df898d13162ecc5c588c516be16141a68ac32186160c1428505209a276402e8195059100ce00780330a5a01d42e78039047a0054363834d1b4e1bf475b8505091a0ed474a85228067288c4f98a1b013601d40198023001e005411e82490bde1efc4c689931316231460d8b5f0b0a3cd4061858113be01ac51d834d218616e45b48583232a2aec1fb9190818709243df898b16be2ecc06190c3050a2872061c52d0e2246b406183a119c2479c211937e8187189c8d689308137286c03a8023001e08f42f780150c72026c06187c1131a264c4c589971716231460d8b5f109a3cd42c089c31476051c1a68ac321861a7c2c18863036a23cc48a87ad048a133416480a507a5030e04d80150a5a0d343638da70dfa3adc28285010bfe460c9bf83e721be057a04dc0150336029a03ac015001e01d4011406b93be0d3435081a5131a262c4cb8583118a2d7c42690c30b7201ac0da4075a45201c6053823c80c32da400981c31e0a19e202dc58114ad00ce22b80fd0066045c0118a0d00ea0ac410c82cf054201840e2869f0f7e26344c588c511a2186c5af8c6d00b60c1c1be8f3502ce036455e406180ea0ac4506833b05420b3c10c80330046003c00a9229052213846e380c300e20a4c2e7853507320e6c0ab809500c21a8408e8019071203246ba814080eb2834011800f002a18e40a28a0306ee01d44fb869f013501d600a922900e9030e0e08377231100ce011800f0bde00cc14081bb1446056c50682a1000226bc138837703ae3ff42fa810304010206518869f1449018627082a10f7e2bfc4c6898b00c238e430d8b5f0c3a20dc8274033804600cc04080ed1416280c4fb80c313f503b607680f1021708640e081c502031a7c42590d081e318f45188a29144a030e8688ca719a502060198023002a18e40408a0b0562280c4fa89f70d3e0ddc04dc7bf131a262c4cb8fa90b062e2c5af884d037e4302040c03301da00cc0118081043202bc16781c505421a7c3df898d131623445af830101863cd41be8dcf0aca036404d88668103008c040822f0046003c670805d1a5e292416188c316be233c6e8855f17e62832076ca9b01e2079a040c63d008716045134033801e005431c92290066020450582b113ea08bc02140818066003c00a9229004602040fd81c1059e4622040c28b03cd00ce00780152452008c019807b856201d62c089f88067288c00a800f0a6a008c5068033054248a436284db04320b3c148833b09c201c4380839b051a050c302859d1c7e0b0438891ad03d901c647188df176623045af87bf0cde33a2019c00f141a08bc00089af1ce614d426d8605028600044708a490735008e22b80150066003c011816f00f601c400e91f301da1abc3128101007a042c16c81050102044c0b680e903be08c403a87a71e0d044e2b3856b01d205f2082c1cd251d0406357862509a6154408985671e5603a41d2802c80e3136c8f986af0c4a01c400d844d1aae02041d2802d01d2077c082856680e302a48f98101007a1804038871117c61c940f24101a33e154423581cb0c8d01ee0b7807b02020574085d1f30c4a1abc01e810b01da044c0b680e903be01d478e87a70d1e33dc13f833682db1abc3128be303da0a244e8829704ee1e9c0de832e82bb1abc2a8811282a7095412541138c4a159c2b580e90c6d042e07686af021600f40e68601071a2f8c78e81de82171544357831b0d2104068f9807b0d5e189426d854f0a1e04046ab83a50102)) (q (ReplayFast.packedGroup 6 0x136c35c85410896414c080801b061607fc5b2836907c203e43ca86850f5503e600084db0d721504225905301f2000426d86b90a82112c0548a2a82034f5c00040fd8002136c35c85410896414c407804727ae140402681a70616088c1f083c920e6155412a8cc281f3095412983c881e700042a0880f1b26022a078c007013605240758b5316e61ccc02fc00109b61ae42a0844b20a602a402386310396195c02f8501145610d458e40eda3e6476c01e40eb8002136c35c85410896414c9eb82230a0a203c02385550eb2013c02681cb23e6062414d825103d9036626d86b90a82112c02380010c5a414c05481cb0346017c0c4821f145503562c08a5f144e35ec52740cf8f8226344c58b8b21822d7c5138a29145e257481082368193150426d905f1ea218340aa855c818f000451989db145e1a9c286409b813621ac011809b001221ac00380a91bd2030e62f8084814b1f044c68b8b160e1bf44c58b5f014a265c4268a490576001c57b87490f260a346f9409b861a001c054809b0f8226344c58b8b16be029484e809b0f82262c5af8a4902fe0c22057c7c113162d7c052898d17160aec00380ab218102960f78a38813701a40034027904e136c2a78bdb0259001e11e8007004e343c50d4007800e002443580270f8626344c9899711a223ac4af884d1436283450e8a0f0a2a0cfc13282b70b06161408f88b0808b0ff45a18044812f285c5099019141d016e9158000804f009c02d9229000e0186053886a80b70b4400340459bbe0182013c007001237a402d8045001237a4013406ba20a1efa02dc7c3000e00246f48448808b1a648868a30804f44345174013808a3cb49b24007847a288c50d8007141a1f041bb898d1316265c0358b8b16be21348608f35004e0df485b848b1161001e5118a1b1492016c009816b000e023c3998b5327c1023e00087110c4e0206351922280272924009805b96a22d7c02d40138026292400386270e222d4c03dc54d0a1617bc9f08dd117561ccc3a086a30dea1bcc2df846908de045c01e822504360354016407590ba46fc3d6406581e6277a009c9991446000403293d7000e48a40d087c113162d7c279801317ee292494a405ba0162872009c7c1132e21344c68b8b0bde001c31c8025002628c49ae89e9218201ac85f8f1e80271f044c58b5f1326306c009837700b5004e2f789db137e2894514895d2186004c1fe900d09050196511800700ca292403a869700f60d041f284e50f82262c5af900b26a901ee00080650d3e12142b88b5480eb019452482bb000e18e43df898b16be1fec39983b900b64c52032ca3126ba0cb454040258492291435589e8801f020c2b34007804a001c10c80af03ce05dc0e086110d321efc4c689931316253c5af8c051b9e33a4007859d05de1ccc16d804b05220c448d1890300b1012e000856b08e211a4515917d0e2e31147459388800f288c0038a8b0f824d7c0258a2e80b71efc025c98d1316265c0358b8b16be2134860900b216e122c8264007800e28c49ae833f0f823f546d3898b132e01ac0328b5f109a413c1cc40078d321efc4c58b5f0c22264c4af9145131a253c5c58063132e21340128a0d0096001c02d895d023201ae1bb8fa880b7298c19f837714e6031a02cc6990c22257c47d82a9197e165c1be826101f2049a023c0010a82083a012ca191446286c11e8a0d1492009434c8a11067e1efc4c6898b132e3ea42c88b8b16be213492c8dcf19d229cc33d8398804b08f45118047234a1efc4c6894f13162d7c012806b00b2016a035c00127c21ccc6e8859d234a14b44078501077e4d942b5826b1d9a11c4515820f1abe0c5c0d383c880b746944c6894f13162d7c4c9895f1462276c5179429228a3b940da4047808e08f2027c001035a068c36840479446011c02780599436012c50c404783b2011a027c025000214b428093d70a9a15ac1238ecc804b08f40128a0d14464694008898d13162d7c4c9895f1432286c5c59259000e285a012c1d9008e0164012804e80b3286434c8a9b067e0cd4540404f80020cfc524850b0f7e26345c5921b2182122c18940258f7e26344c9898b0af616144af8b5f15022a240128a7e808f28c451c80ff145d00fe15c800080731534135867480671674047402786fe4042011c57b0b02294a010d22903410056464808e800312bc00040078b1e3ebc08c400188ae00cc0008007002a189435788270ea2007e3d98059087e204a000c23d000e21ac0538033000e21ac4f98039002a48a400080090bde287400f826d0f4a1f044c68b8b15861bf4010802314350086363848d0bfa198c33283e7035e00b49bf80450a09007e0108a1a800300cc00a92290072001c41389f3001221ac3fa8001061e09b43d28395046a00ac013815f143a151400f82d50f8226344c58997171630144268585011a23641a68ac309ae2cb40678163028639a41cd839f142619a41338380800300cc00a8039000e27cc004886b045e48a40cd87c11b4e26344c9898b0002257c6028585146228cc5128a2913b602040d483fd1686360488585b510c500e611e80070066209c1f8814513e500ce11e82d1000d00be5f18d9b0059008e30c82490f86264c4c588491836257c6028a1309ce2d2c95485b5137a283c4ec83fd00c10086697802309ce28f451480211389) (ReplayFast.packedGroup 6 0x3c33680430f7a26344c58b8b0b0a16045278a3b14aa048492c808c801f000400382e9155a028c5248a23047a003c05280b100b21b1c5fb81b1052a3d6c5578b29143a07f4173805b0dfa043419c829f17d61b5c0a685b31c52299a02cc1dd141a286c5098a19274628444c6899313161844481894f11e22d7c6028058816300049eb80a2814b0004003823d144629240518aad05d206046e89261135e1a5c5c5807b01622c1c0d88295084101ee000800701462ab41d691250d99003e0008007047a028c55682e901a614e403d86c703620a547ad81fd05ce2ca437e833902b2003c5f5407b800e034c051823d020214e40ee8a0d143628444c6898b171616045af90c1213a153467486fd00f61ccc32785670f4a0294899852481a70c34067c0070076028a063cbb31b85030e17c89de816b1bcc37a81b908d211bc219922e816344c434c92a480cf0274610403ba436000200fc55101ad003605880e4800f08f4003800d0076019c3a886af0c4a02d4413801e816b00ec061886a80cf000437e81f903a2209c13c403b80ce029c32a800d0076019c00386fd19b64c1c1f4406b8576314c1e54067800201ac00680070d5e032c795802d00fe019c62f8001010a1fa419c8509078a0102033c001000e003479586af019600b403f80f700d600ec37e81f90bfa414c0738a490f8226344c588d116be02d40208a2300ce283419c8b730e0e0bc404640b585760f2a035c001000e003401d86af019601ac795802d00fe14241ef87c1131a2e2c07881ab055e3a0419c8834815f137c11340a994761aac4ef408193e21aac526406b8d5e032c3a482171cfe139473a903b016a2044347400d801a37a401d808100d6003401d87bf013a2632035c00d1bd200ec040806b001a1efc009c98d129e004a035c00d007601ac5b6809d9bd2253c5c587e91a3e0cfc5178613036d01ae0068de900760204035800d1bd21efc4c6898b0b0a2e2c5af87e91a3e430451c809b84be0d3c046408b800213cc3098dc101ca0efc2f7840680d700346f4803b00d60206886808080d713cc0068de90f7e26344c5894f17162d7c3f48d1f00d628bc04586130bde0392035c00d1bd201aa045ca39145e28b49f08dd12042163439e942280a7014c6e44089a54a1a942674081944a1a94517400d801a0204004830914922d445af82d281030204053800c8103001c004800d0db200ec3368a4901021dac3df898b132e2d7c4268a2327c22eac2dc8c5b04d20b341cc408180021edc00487490c5a1aec04e8c1917da1a7426582bb19fe414c9c481f103d20b8a033c0070cda015e1538a12809700046c987b70e9218b435d905d18321a742658dd7007a01cc41f400f8b3a1e12006c00110d600ec045876b0f7e263402580071716015c03380890dfa1fa41c48a4906721c5c46886d9001a288c185808118961674007400d8002364c32792530c5a056403c811501a6026c0068471193a2c7c1de856b05ca08341f9859d053e0c74236409b9b26038c01e8749083615640e7875f0f061a3a044c00701161d24316867f0dea427c044856710d600ec045876b0f7e262c5af809a8113000435190530de611a437a80a5005a04a410f805105c9019e00080070076012c3a4862d0f6e019c92980892445019e0008067000d029635180e3088e156202bc86b057602ac583404b8076022c3b587bf13162d7c003874910d6015c057804b01371674659408b8002001c3a4886b0c5a00ec35d83090116026c05287c113162d7c6e8859d0ca6026437e8d931b4e0ce42b3934b021207cc3c240998e9218b433f86f30d463c7432b8aef039a026401e409b8d761d2431687b70476132c82e869d23d6171404cc5630acd022e00087490116364c38b807f0a1241145cd83b11cea2bba045c00100ae1d2431686f30dea1a8c78e90530cae2bbc9c481cd098e39d2040c03b0f86262c5068b5f1326306c003866d0ffa340c5cb8a0f13b226f41bf8e7718b5019e316808080af00043db87490c5a179c0338519099611c435d827f163d00ee003809b09b600ec3a8882704822554088823f0ba60c6482f83870262115201dc0990002001c35c80570eee02a404d808b00760c2c3e0898d13162d7c06780c701ce0352063cb8b1bd2430406340cf8002001c054803b0f82262c5af80570616006c04d808b09b61ae412780cf144618946ab80cb089a35fc6e8802d0ab210ba01dc0070136015c04580a90d72174401d80cf0197000431292088077000404d854f000e174402b808b0152136c35c80cf0c4a355c66d8e810a1e00b40d580f100020564037860500760a743ca91f30122037c06582d7022900ee01d80370ab903c62ac86d6819f37a46d38d1f019e439a076c00109b6153c07d82ff0032391422884970331015e02b80998dfa195202bc0010152001c0fc80991bd21f046d3898d1a3e2e2c076858100ad03b600380a90136093c0678a2281bb000426d86b90a9e0bfc00c8af1228e14c420580ed00de1a5204cc0a90136136c00386b901ba0c243e0898b16be37442ce809916be035204cc09905361d24316867f0de603b42348681005902a6000809b09b6001c35c80a90a82112c82980f101e603e4162810300360c2c0ff83e11b220662081c0010206096c12e90f48207000418f802c81f30004003809b01e2)))) (q (q (ReplayFast.packedGroup 6 0x486c93183bb07dd00e60008019000e0ab4006805b00721894357920900763a0466d806b03560404983804b0dae077c1ee403b80021c445f1835b01d201e41578f5c8073000400c8007055a003402d809f007200ec2f781010f7a262c5af816b0122287403a900b1435024667a8000811f299c04784df197d01d63de898d1326257c5c5898b06f6023c10882f900e9023e5af8a6714ae2a5426f8ba1056501d61bd83790f7a265c426899312be262c047859300ea28f45f78a691a0614542df408f9476293c4c892ad17f500ee0008039001a001c3de898b02d633d493140398002001c00c82ad001a016c55687bf13162d7c01d808f0ff61ccc94a8627126200e2047c5ef155a1efc4c58b5f1326257c285800706e2286c0478a1d2782283c28a812b0c85023e00082ad04b23d7c01c403b80760c3202dc00105fe06c414a805a80df000438886271db2048c6ad405593be1a8452b4019803201bc006401994460004003800d00aa0244055816b09b6153c2f780fb155a1b141c1809f055a1f044c5899714222d7c426859301321fec3fe87330b3a023c2cf801917c618a431587950ab6054c14e827b04ee0cda055c6250096006204cc37906f6284c03ac86100ea02ba048c00109b6153c362854d0b3e14f43d28d57241200b202ac007001a0154037c383014d019e4f286a11501015600082bb01f60ab402a87110c4e009c12c8953016a01bc24d91ac80ab000415680190c5218ac0cf855b263a02449f183751849006600086c51aae482483b802d01d201e41579166801b08f451180b7001a006403380a714321dac55687bf131a253c003804b1bd217bc5c587e9012602643e6818b0156153429c87b70182053c2b3816f0a4a0edc20c930300a9006600c80a70002019c2a79088816f040403340b3a34a16042c189df14aa030c52b80b1832e211c0da401980ce0034511801901321744055caad0f8226344c58b8b129e17bc003804b1bd2369c0558275143102ae6f4809314324084052cb5f143a284c04ec86112ba2f3204cd1a5155a1f044c6894f13162d7c4c9895f17162ecc003804b143234a4508859700c6286c50e8be70bf102564ef86a714a9019e27c89990002001c00680670ed60aec15687bd131a253c5c5921b080e025476680ab0ada1fa412c808b9432022c50e40958002038403e82bb2436101c0b58ecd0f5615ac2b69097231e04e42f284b3159d01c68d28c8300e101ee0038027001d01c63de898d13162d7c4c9895f13be29545298a571b12065c0994019a24a0002006c23d0032003405e8000803313e4006c23d00e2006451190a5001901b60368a54801b0004003804b1bd24f5c2f781d9001a43cc3de898d1316253c5af8c0500f6024c04a8a8d148629944ae834f09be0fe45e64095807e164487981071a421942049ca5502e2039203dc6bb0a9a14e4049400d8002001c0258de927ae17bc17f81d9001a153429c90f3067203042b39095029e148c63a81f5016606b455484d90c09012e00082ad04b215b40ea8469030900660008007055a01c49eb82ff00321b4c03d854f09b6368c5788e4508a200b41d8836b012a030405b8dd30096191c09a81a3019a0b7c02e8339144600046f486d30032153c26d8451077e01ec9eb809d0132064c26f84fd17ae1fa204ec07b1a521b4c00c854f09b611441df8af107e61ef44c6894f0c922a2c9498b5c812b000436982ff003239146d1802d00f600e412c804b016d003601f8de921e61ef44c68b8b020e264c4af894f1a524a6c00685911932018c63384f523de291c522816912fd01c603380951331009e0008259004d003e00087bd13162d7c0038259055a003c6638f0717520dc45d6838f0ff610e409d873300e1025600082ff000e0ab47be833920ee02846f48085a14a43ca038c6f108e21bac04a868680cf00048928998804f08a4658863520ee1c54359400f80021ef44c68b8b000e0ce483b80a105d9001e003800f0145005e1758000801f001c5568001002e0eb4007807110d5005e0038aad002e429411e800f0012019c0008017047a37a49eb823d001e21ac04280c71345005e000800f004e4494007801710d5026652b869914a9023600090f321ba3262025c55108c210e2021c52d23cd003e000800705d2003c55680a31492288c11e86bb0096010c62e81f919d606c43d390530dfa2f8c1d881fd05ce05642b9833917d6167480e40438002001c0078a491446012c0468aad014608f435d810100f60ba485280430f7a49844c6859d1716027404c862d0dfa364c3f4807906721d240fa8652811b00040038aad014601ec35d823d05d214e417b80f50202414c62e809d135e37442ce809280f7000435d8da301ba364c076404b8002001c11e8a2314922ab400782bb0162012c0c0807b0d9a37440fc89af0dfa2e2c583404b800202c40038aad0d7608f405182e90f6e033c0258c5d03f233ac0d88d7f20a61bf41d881fd05ce023429583390b3a2faa025c04b0e660292025c0010f6e1aec265869d20a601bc02582c725d9012e35d80d30f321e4414d804b0331034e34684dc816300040038aad0d7608f405182e90d82449407d8019030204148a38e451ba208ac4d78b8b160e2bdc37e86ac814b1fec4d880891839025629f8000811b1edc04a89bb27c601668f98db68087) (q (ReplayFast.packedGroup 6 0x15c008803e80af0764007800304c600fe6f4800d259e26344a78b8b0146287450c8dc10c26121c01f400f801e029c1848007009601ea022c7490a82011c2988472808318b4003800d0d7202ec18580a0801f00c400380bd0006003c36c866d001a0c249678057131500c6003805b006100ce4a7808a805303bc35c919f071a4c0c205855a80231edc05e8019028204d4317855b06c5003e31687b7023e04ba001c003001237a4007800d000e34a405e830b011a2862001c00f0052010401480111a5237a4007800d000e02f418784f31bda28643e18da7193226344c9898b0b06161419c834f0316253c432895f16be215c42d80c70c9223dc02e803313e22a6c4ea8aa1031e442c73480b9040e000c02480ad07a100ce03e825f152900a600380111a5237a4007800d017a37b43e1898d13162d7c0148d291bd22a2c5498a8d252600cc6b5402986160232008c00f00220104003804b005101060598c388053004418a8011001e01c2008c0070db20034007801b1bda00444c6899313162e2c4248c1b12be2d7c60280290062025c02085ef0616160c022806301431c5407b4045808a430c0da902114ca43445214045801a27c44ea8a6f008a293203ec5b90231018e2a084db024e0e848d68ccd089d0106007800d1bda00444c6898b16be264c4af894f0af616145318a7f13ca2a244ae8ee5023100c605e80a104b2035c01880fa8053001c00780bd008214b40828d9303a6338428080290c6a03441148ed9015604da020c0070082003c0068ded0af6160c5408a7f13ca02c45444031a13e0372014c125024e00b41108408801f00a4007800d000e00c4051886b004634a40ec826d0f6a1f0c4c6898b129e2e2c4328de9028622da018c009001d009e2e080311525003e0078d291bd200a40ec800d259e26344a78b8b0fd22864013810709ea16440318031993200c415a400f805207640078581004f00344e18a5f14aa03b452b400f800e00a40258027001e288a014c07d10d603fc01481d9001a039469492cf131a262c4a78b8b10ca28640a1c5850b06192c03180f502d2059c45f84e70ac21b9c53440e5801201f607f802903b201f469484f3001a4b3c4c689931316253c5c5895f0fd2041c50c859700c6192c07a816502d222fc0a185ef01ca139c0f08a6e82870034967898d129e2e2c0518d29142e163450c803f8fd2041c279800d00c600fc325814510b603d411988f7000a10941e8407d8db203fc0ec800d00b6028c967807d131503fe07f80138012003400992ce81ff00a400680ff1a52050c50c80a3028a15ec2968a16828b1efc1d5898c828734a4285802909e6076400692cf131a28645c587e9020e253c32580630b2e03d442084f102d223c207fc02903b200340038041259e028c4c6898b129e2e2c5af85830b0a1fa407f8a8b15263cd42dc90c3211d03fe2c285830af600fc1df85010a5a064407f8a88805337a4004802881db0bec07f4029801a028c0144077801a028a014c0771bd21b640ec87bf131600a403ec09700fa288a04bca67054e2a6a014c0771436001c6f480ed03b201f404b80291bd21bf42bd8a890a5a013409285011d9a41ea04bc02d00fe338411c407d81fe286203bcde900b7001c00680bd009603b4050825901ae00b4198807f1ca5010605e80a104b2035c78381e2807302f40948040806305a407a4019817a1eaa006c23d001a00c4006886b014e00e400380bd0032016c006807d012e01dc3e58f2b2202037a04bc00d10d6064400c8383000e02f402d800d155a00e43e0898b180a025c43540878b020152000c087000105060ed8000817f02fc000403f807e194209ec179000104ee2f88000827312ec00041358db60002099c213000104c69c58000825f11f4000412d97ee0002095c32b000104a61438000824b04940004127841e0002020c041000103160628000824704f400041218eb2000208fc2830001045e1578000822b244400041138cce0002088c123000104361998000821712d4000407380e60002084d38900010416407800082072e6400041019aee000207dccc7000103e60fc800081ef107400040f5807e47ba079d239000103c6286800081db30ac00040e3880e0002070d1670001037e93e800081bb0f2400040d7a0ee000206ad0790001034e01f8868819f2ea4000407f80fe000203ec07d0001033616f8000818f0b9400040c385c2000205ec2ad000102de1ac8000816b0d6c00040ab85ba000204fc1b3000102160d3800080f306ac0004075835a0002035c1b1000100ee0d1800080730004006886b000e006415685eb014d006611e800d003200c60808060803308f4006886b0046000400680091bd2001c43582ad00322ab46d3833921ea062c2bd803113ca235454140198002001c1569125060a0ce4042400d847a288c0008019000e0ab4006805b00721a5c01280cb00d6027c6bb80a70076336c02586210dad01ae000800d000e0ab402d8019007200943128697019601ac27c803a8073001c006803900ea01e4053809f80020ab403e8f2b20ee010203cc4f9007101d60008039000e0ab4006805b00ea2ab43df898b16be029c03c816b02ea026600082ad0c4e074c91c847c80f3000429c807d2432175c1f385ba80eb000401c8007055a003402d82bb155a1efc4c58b5f014e) (ReplayFast.packedGroup 6 0x5407780e9004217bc76a847b005a0a6c09181cb0079008600280070062005407791f30002000c34b800d017a0aec11983c10d96179425e8daf026e197414d822c80330034051800500061a5c00380bd01d60aec6d38339002a03bc8f980190a0a030c0638509087a07dc3cc4019800a001c090807f0032008403a803b005a156c23284008043001400380ef23e6000c34b80bd019a00a434481f10405005605e8f07019e2eb42b340058006003400380bd000a0054435802104321a8434f811d038a007c03582910056031c04185771e0e08542e9826d104e136c0624021802a21ac0018021010e00840018015004a21ac00292290af6019a010c01510d616040038005003e284200ac23d002a000c01380550b020082017c0030d2e0034003862702221c446ab895301ae00b418581148043009c00a8007000601540128005017a1624033804b001e00bc0638117027a03a42ad8be3004100be26d800d0036000c34b800701ae02dc015872507c601e4010929f0bf6191a007c00d000e020c00780ab0055009e00a8033004e160400180db14ad009e0028007017a01ac01580c7004e00340518033025a005400186970b02297c6b68b61149e14d4017862b0bfe072478c810e805f001403580030d2e00ac08983d909b6001c05e80c7025a01cc74a8be3005e103414d84910ed20fb2019c005002a000c34b802700660404035800d000e02f401b80c70106003a01bc007025a01ac001869701ae02d43928b29027218a42ad86d68067001400a8007025a01ac0018697001a02f401580c70226020c36b402b80061a5c00380b7016a00ba013c015133100863148952802b00140018697000e007c01283e50a1201fc0868be30205002e0038581009500160b98003847a00140308015000e0014001801f0016035c392802104da1e9409440218006001c06b83e7004e0084019400b800e000c002800d061600ac43580bd0266037403f8079001604f41c28050801721ac05e832f066208b40288037001500ce001800701ae0f9c6ab80e2804f001c0028003017a3fa40958021821a142200ac009000b08f403b8a23000a000c00a80210006001c05e80e70f7e262c5af8a1d033a284c4ae8a110b2621840134021801a001c05e86af003e005e79580cb0616035c016807f018500565118003000a001c00a82170d5e04b43a4827f09ca01bc262868e802b000c3df800513162d7c31280070d5e1c4400b810b00fe00e2002c005002a008451187bf131a13cc4c58c0516be2e2c0478a1d0f7e262c5af819d0b26264c4af861920162f9c1bd802680430054001800702d6024200ac0050006008400a8a22804f218c55d81a91b4e164484640158f7e262c5af8581278216742c98a1d033a286c4c58b5f1326257c4c686190e6a0052010c0070b021c443138ed903c5001601080051426288c0b587bf13162d7c0018007278216742d98019224618a43234021800600340038a11003e0084185802b0066009c11c40338a5a0414021402b8056027c06a4021800600340108a23004f285c50d800d0f7e26544cb884d128a262c5af89bd2186445c0a88d8906d9007e03586c70276061c5f1801180fe037a002c003000e04b40028a1100061c4409687bf13162d7c00381d301e6004400b8a22802314b408280110a09005e003813f142d004600b809f008500160b58098800708f4008800510d6000c00380139136008a008c0130009003e05e8f07003e159a000c007001a1edc008813500322d0479b862f01ae0002002c00f1bd200cc3de90f313162d7c08380050b0616041a78a5f14b2097c42b4005801e37a4006803321e61ef44c68107129e262c5af8993183621940028ded004e17bc0498591069e2b6442b8917114e243403d804900a601f4006806300e237047db82ab0415012603d800f1bd2003400180330f7a26344a790f3004e17bc0498591020e001c1878005069e215c6f6801b00ae27c45498a6f154237242e087d7215a0efc0b480d32066012412b407d951a0274532407b801e37a4006800300661ef44c6894f21e6009c2f780930b22041c002834f10ae229c56c8917132a22144c58b5f1326306c432824f0182014c22980711396279c5468a43204613ec05682fd02360e445e04071801a001c18787cd00c6184c3738b1b02ce318a031c9cf13d6060c523402780662662002c00f1bd2000c01990f30f7a26344a788651316001c0ec80050bde024c013805300ba0d3c052405d8d761edc2a680c102de22cc8f9869d0c8d009e007800300661ef44c68de921e6253c43281d9000a17bc0498591020e093c1a7805715262a84309802680af37a487987bd069e00fe052898a800b041c6f482f5062a4a9485686130486165c42b80f5121a00140b3845a8067001c05e800f001a00cc6f687bf131a0c2c50c80f1143900ce0078de9000619b40068033007e015c00e804f0f7a262c87985850b060d3c42b8a2300b72d7c12f82a714d1013e35d87b70a5a328c0828131009e072c34e8c51040a3c643bd877d0c05015e0068007017a4b3c4c68b8b008e1fa401d81cb0c620ce4063910900fe013201fc033001e37a43de90f313162d7c2bd85851506026c54440338006003c6f48007007e03ac00887bd21e600cc4c6403d8ab60734235803c807f000c0ec800f000e))) (q (q (ReplayFast.packedGroup 4 0x2d7c84f8a1910121a9c3e9400f8012000c00780950016019435392a4801f0024001876b000a003400d80070062011415d804080130024002862500061a5c0358b29000e03e439280df003e003404180b5025a032c007913901c1003e0038009000a03e4035872501be007c4cc8a110b02003a004c0050006001c008886b1136008c004857b02c1002600380050022003400480a31bd21ecc18180bd0f5604846d38339024e142406180c7086207ac40540118022005400c8de9001a028c7418da7131616042c2834f16be297c01a8a58803300540088a110aee002c50b4015800a00440018007003a37a400a806d00320bec6d38089069e01742d88019007e325200ac01d1bd2003400880a31d06369c4c58339002a28441a780a51445005600280030d2e001c3db84f70822005407780590ab5007600880070096266200cc003001a272c35289c080230064002866d000600342c2857b0b06004400e8161009e00846f480a31d06369c4c5834f10ae016c2d84021801a001433680030db20c24741898b054e28643528a3c802315ec00280030d2e003400380690042285c2a084db008e017c22586310076072c3a98479221203243b69433002200b2010c00501b2285a00cc00d000e001401880a31bd213cc0018019003a369c19c8107069e) (ReplayFast.packedGroup 3 0x1c1c0578a12802f003c4cc4015801e002405480028023004400080050c4a355c00380d7001e002400680be80230004004802e801f0004004800500061a5c0068007017a005a000c009000a001c000886b11360052000c00900061dac002800d1446003c6f48001012a37b42c48da70f8200444c581070b02093c5af8275069e2994546819d015d0046008800280030024001876b001a006c0028697000e02f418580010a82136c0ff844b07c2035c06a80c300fe0424042804c800300040048015800615ec008ca7f0d4e2792000c009001a37b40078de90006288c3b58005000e02f400080fd1b4e1f0419c898b01ba)) (q (ReplayFast.packedGroup 1 0x140038001002621aa000c01100060024040800d1bda00540028001002e002c3e0898b16be26345c5800f000e02f407380bf067228742c987e9033a) (ReplayFast.packedGroup 0 0x22b823d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h27 h32 h44 h46 h58 h59 h61 h64 h91 h105 h120 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3237 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1763,Z2471⟩,⟨⟨(R Z468 u66 66),Z3433,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),Z4141,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),Z2629⟩,⟨⟨(R u6 Z644 6),Z3652,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2759⟩,⟨⟨(R u65 Z832 65),Z3837,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1560 u27 27),(R u46 Z2335 46),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3293,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,(R (R Z4075 u27 27) u91 91),Z1039,Z1039⟩,(R Z1797 u67 67),(R u57 Z2506 57)⟩,⟨⟨Z529,Z3505,Z529,Z529⟩,⟨(R u57 Z1223 57),Z4161,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1968 7),Z2656⟩,⟨⟨(R u7 Z697 7),Z3710,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R Z2217 u105 105),Z2788⟩,⟨⟨Z872,Z3875,Z872,Z872⟩,(R u1 Z1644 1),Z2384,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4105,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1838,Z2553⟩,⟨⟨Z568,Z3555,Z568,Z568⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2683⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,Z1486,Z2260,Z2824⟩,⟨⟨Z902,Z4020,Z902,Z902⟩,Z1695,Z2406,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z431,Z3380,Z431,Z431⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,Z1880,Z2586⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,(R Z1318 u122 122),(R u57 Z2070 57),(R Z2721 u61 61)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3791,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1517,(R u46 Z2281 46),Z2846⟩,⟨⟨Z964,Z4038,Z964,Z964⟩,Z1730,Z2427,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,Z1774,(R Z2485 u110 110)⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4146,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2640⟩,⟨⟨(R u70 Z661 70),Z3658,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2770⟩,⟨⟨Z840,Z3854,Z840,Z840⟩,(R (R Z1582 u91 91) u96 96),(R u46 Z2341 46),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z3301 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,(R Z1823 u44 44),(R u121 Z2522 121)⟩,⟨⟨(R Z549 u44 44),Z3519,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1235 57),(R u7 Z1976 7),Z2663⟩,⟨⟨(R u7 Z704 7),Z3718,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2221,(R u120 Z2793 120)⟩,⟨⟨Z878,Z3879,Z878,Z878⟩,(R u1 Z1653 1),Z2388,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3335,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z4110,Z1079,Z1079⟩,Z1842,(R Z2562 u58 58)⟩,⟨⟨Z575,Z3568,Z575,Z575⟩,(R Z1295 u58 58),Z2022,Z2687⟩,⟨⟨Z746,Z3771,Z746,Z746⟩,(R u32 Z1492 32),Z2264,(R u120 Z2833 120)⟩,⟨⟨Z925,Z4024,Z925,Z925⟩,Z1704,Z2412,Z3084⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3386,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R Z2592 u122 122)⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,Z1375,(R u57 Z2078 57),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3806,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1529 u96 96),(R Z2302 u61 61),Z2858⟩,⟨⟨Z978,Z4042,Z978,Z978⟩,(R Z1741 u66 66),Z2432,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3257,Z141,Z141⟩,⟨Z1019,(R (R Z4066 u27 27) u91 91),Z1019,Z1019⟩,Z1780,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,⟨(R u32 Z1174 32),Z4151,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1941 70),Z2644⟩,⟨⟨(R u70 Z673 70),Z3668,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R (R Z2193 u44 44) u59 59),(R u120 Z2780 120)⟩,⟨⟨Z850,Z3861,Z850,Z850⟩,(R u32 Z1590 32),(R u46 Z2346 46),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3313 u96 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4084,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1827,(R u121 Z2529 121)⟩,⟨⟨(R Z553 u44 44),Z3525,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1252 121),(R u71 Z1991 71),Z2675⟩,⟨⟨(R u71 Z720 71),Z3724,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),Z2252,Z2804⟩,⟨⟨Z886,Z3883,Z886,Z886⟩,(R u65 Z1670 65),Z2393,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4114,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,(R Z2567 u58 58)⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,Z1300,(R u120 Z2043 120),(R u120 Z2691 120)⟩,⟨⟨(R u32 Z758 32),Z3778,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1497 32),Z2268,(R u120 Z2837 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4029,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1715 u2 2),Z2416,Z3088⟩⟩,⟨⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4132,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2606⟩,⟨⟨Z625,Z3629,Z625,Z625⟩,Z1389,Z2086,Z2745⟩,⟨⟨(R u1 Z809 1),Z3816,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,(R (R Z2326 u110 110) u125 125),(R u120 Z2889 120)⟩,⟨⟨Z982,Z4047,Z982,Z982⟩,(R Z1745 u66 66),(R u46 Z2437 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3261 u125 125),Z187,Z187⟩,⟨Z1032,(R (R Z4070 u27 27) u91 91),Z1032,Z1032⟩,Z1789,(R u57 Z2499 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3488,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u120 Z1196 120),Z4156,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1952 u110 110),Z2649⟩,⟨⟨(R u7 Z688 7),Z3696,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1452 u61 61),Z2201,Z2784⟩,⟨⟨Z860,Z3866,Z860,Z860⟩,(R (R u32 Z1609 32) u64 64),(R u46 Z2354 46),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4089,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1832,Z2541⟩,⟨⟨Z562,Z3547,Z562,Z562⟩,Z1269,(R u71 Z1999 71),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2256,Z2819⟩,⟨⟨(R Z895 u66 66),Z4015,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1682 65),Z2398,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3373,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2577⟩,⟨⟨Z599,Z3606,Z599,Z599⟩,Z1307,(R u120 Z2051 120),Z2700⟩,⟨⟨Z778,Z3784,Z778,Z778⟩,Z1512,Z2274,(R u120 Z2841 120)⟩,⟨⟨Z951,(R (R Z4033 u27 27) u91 91),Z951,Z951⟩,Z1722,Z2421,Z3098⟩⟩,⟨⟨⟨Z459,Z3422,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4137,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1904 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3641,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1393 32),Z2126,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),(R u46 Z2331 46),(R u120 Z2893 120)⟩,⟨⟨Z992,Z4052,Z992,Z992⟩,Z1751,Z2466,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3243,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,Z4057,Z999,Z999⟩,(R Z1768 u3 3),(R Z2482 u110 110)⟩,⟨⟨(R Z469 u66 66),Z3434,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),Z4142,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2630⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3653,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1417,(R (R Z2165 u105 105) u110 110),Z2760⟩,⟨⟨(R u65 Z834 65),Z3839,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1575,(R u46 Z2337 46),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z3295 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,(R (R Z4076 u27 27) u91 91),Z1041,Z1041⟩,(R Z1798 u67 67),Z2511⟩,⟨⟨Z532,Z3509,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),Z2657⟩,⟨⟨(R u7 Z700 7),Z3712,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,(R Z2218 u105 105),(R u120 Z2790 120)⟩,⟨⟨Z873,Z3876,Z873,Z873⟩,(R u1 Z1647 1),Z2385,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4106,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,Z2554⟩,⟨⟨Z569,Z3563,Z569,Z569⟩,(R Z1292 u58 58),Z2005,(R u120 Z2684 120)⟩,⟨⟨Z739,Z3761,Z739,Z739⟩,Z1487,Z2261,(R Z2829 u56 56)⟩,⟨⟨Z905,Z4021,Z905,Z905⟩,Z1696,Z2409,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z433,Z3382,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4124,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,(R Z2588 u122 122)⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,(R Z1319 u122 122),(R u57 Z2072 57),(R Z2722 u61 61)⟩,⟨⟨Z792,Z3793,Z792,Z792⟩,Z1525,(R u46 Z2283 46),Z2847⟩,⟨⟨Z973,Z4039,Z973,Z973⟩,Z1731,Z2429,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,Z1775,Z2486⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R u46 (R u6 Z1925 6) 46),Z2641⟩,⟨⟨(R u70 Z664 70),Z3660,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1424 u91 91) u96 96),Z2170,Z2771⟩,⟨⟨Z845,Z3858,Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),(R u46 Z2342 46),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3302,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1824 u44 44),(R u121 Z2523 121)⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1237 u27 27),(R u7 Z1977 7),Z2667⟩,⟨⟨(R u7 Z706 7),Z3719,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R Z2222 u105 105),(R u120 Z2794 120)⟩,⟨⟨Z880,Z3880,Z880,Z880⟩,(R u1 Z1655 1),Z2389,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3337,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,(R Z2563 u58 58)⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,Z1296,(R (R Z2034 u8 8) u56 56),Z2688⟩,⟨⟨(R u32 Z749 32),Z3773,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1493 32),Z2265,(R u120 Z2834 120)⟩,⟨⟨Z928,Z4025,Z928,Z928⟩,Z1705,Z2413,Z3085⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3388,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1122 7),Z4129,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,(R u32 Z1386 32),(R u57 Z2080 57),Z2736⟩,⟨⟨(R u1 Z802 1),Z3809,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u96 96),Z2317,(R u120 Z2886 120)⟩,⟨⟨Z979,Z4043,Z979,Z979⟩,(R Z1742 u66 66),Z2433,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3258 u125 125),Z161,Z161⟩,⟨Z1022,(R (R Z4067 u27 27) u91 91),Z1022,Z1022⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨(R (R Z1186 u8 8) u56 56),Z4152,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,(R u70 Z1944 70),Z2645⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R (R Z2194 u44 44) u59 59),(R u120 Z2781 120)⟩,⟨⟨Z854,Z3862,Z854,Z854⟩,(R u32 Z1593 32),(R u46 Z2348 46),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),Z4085,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1828,(R u121 Z2531 121)⟩,⟨⟨Z554,Z3531,Z554,Z554⟩,(R u121 Z1260 121),(R u71 Z1993 71),Z2676⟩,⟨⟨(R u71 Z721 71),Z3735,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2253,Z2806⟩,⟨⟨Z889,Z3884,Z889,Z889⟩,(R u65 Z1673 65),Z2394,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3352,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2570⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,Z1301,(R u120 Z2045 120),(R u120 Z2692 120)⟩,⟨⟨(R Z761 u8 8),Z3780,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1499,Z2269,(R u120 Z2838 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4030,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1718 u2 2),Z2418,Z3095⟩⟩,⟨⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4133,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,Z2117,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3817,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),(R (R (R Z2327 u105 105) u110 110) u125 125),(R u120 Z2890 120)⟩,⟨⟨Z985,(R (R Z4048 u27 27) u91 91),Z985,Z985⟩,Z1746,(R u46 Z2439 46),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z3263 u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1034,(R (R Z4071 u27 27) u91 91),Z1034,Z1034⟩,(R Z1794 u67 67),(R u57 Z2502 57)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3491,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u120 Z1202 120),Z4157,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1958,Z2650⟩,⟨⟨(R u7 Z691 7),Z3703,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),Z2202,Z2785⟩,⟨⟨Z863,Z3868,Z863,Z863⟩,(R (R u32 Z1610 32) u64 64),(R u46 Z2355 46),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4102,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1833,Z2545⟩,⟨⟨Z563,Z3548,Z563,Z563⟩,Z1274,(R u71 Z2000 71),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z729 71),Z3749,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1482 32),Z2257,Z2820⟩,⟨⟨(R Z896 u66 66),Z4016,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1685 65),Z2399,Z3052⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3375,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,(R u120 Z2054 120),Z2704⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3786,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1513,Z2275,Z2843⟩,⟨⟨Z952,Z4034,Z952,Z952⟩,Z1724,Z2422,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z460,Z3425,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4138,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1394 32),(R u46 Z2135 46),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3830,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1544 32),(R u46 Z2332 46),(R u120 Z2894 120)⟩,⟨⟨Z993,Z4053,Z993,Z993⟩,Z1752,Z2467,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3244,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,(R Z1769 u3 3),(R Z2483 u110 110)⟩,⟨⟨(R Z472 u66 66),Z3437,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),Z4144,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u46 (R u6 Z1920 6) 46),Z2637⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3654,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1421,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2761⟩,⟨⟨(R u65 Z835 65),Z3840,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,(R u46 Z2339 46),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3296,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,Z1799,(R u121 Z2516 121)⟩,⟨⟨Z538,Z3512,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4166,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),Z2661⟩,⟨⟨(R u7 Z701 7),Z3713,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R Z2219 u105 105),(R u120 Z2791 120)⟩,⟨⟨Z875,Z3877,Z875,Z875⟩,(R u1 Z1649 1),Z2386,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3331,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4107,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1840,Z2557⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,(R Z1293 u58 58),Z2011,(R u120 Z2685 120)⟩,⟨⟨(R u32 Z742 32),Z3762,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1488,Z2262,(R Z2830 u56 56)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4022,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1699,Z2410,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4125,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R Z2589 u122 122)⟩,⟨⟨Z612,Z3617,Z612,Z612⟩,(R Z1320 u122 122),(R u57 Z2074 57),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3801,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2289,Z2849⟩,⟨⟨Z976,Z4040,Z976,Z976⟩,Z1733,Z2430,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3255,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,(R (R Z4063 u27 27) u91 91),Z1004,Z1004⟩,Z1777,(R Z2487 u110 110)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3446,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R u70 Z1935 70),Z2642⟩,⟨⟨(R u70 Z667 70),Z3661,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1426 u91 91) u96 96),Z2181,(R Z2776 u56 56)⟩,⟨⟨Z847,Z3859,Z847,Z847⟩,(R Z1584 u96 96),(R u46 Z2343 46),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u120 Z3304 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1825 u44 44),(R u121 Z2525 121)⟩,⟨⟨(R Z551 u44 44),Z3522,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1249 121),(R u7 Z1978 7),(R Z2672 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3721,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1475,Z2250,Z2796⟩,⟨⟨Z882,Z3881,Z882,Z882⟩,(R u1 Z1656 1),Z2390,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,(R Z2565 u58 58)⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,Z1297,(R (R Z2035 u8 8) u56 56),Z2689⟩,⟨⟨(R u32 Z751 32),Z3775,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1494 32),Z2266,(R u120 Z2835 120)⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1707,Z2414,Z3086⟩⟩,⟨⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4130,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,Z2594⟩,⟨⟨Z619,Z3623,Z619,Z619⟩,(R u32 Z1387 32),(R u57 Z2081 57),Z2738⟩,⟨⟨(R u1 Z804 1),Z3810,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u120 Z2887 120)⟩,⟨⟨Z980,Z4045,Z980,Z980⟩,(R Z1743 u66 66),Z2434,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z3259 u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1025 u5 5),(R (R Z4068 u27 27) u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z507,Z3481,Z507,Z507⟩,⟨Z1190,Z4153,Z1190,Z1190⟩,(R u70 Z1947 70),Z2646⟩,⟨⟨(R Z682 u110 110),Z3689,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1450 u61 61),(R (R Z2195 u44 44) u59 59),(R u120 Z2782 120)⟩,⟨⟨Z856,Z3863,Z856,Z856⟩,(R u32 Z1595 32),(R u46 Z2351 46),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3318,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1057,Z4087,Z1057,Z1057⟩,Z1829,(R u121 Z2532 121)⟩,⟨⟨Z556,Z3545,Z556,Z556⟩,(R u121 Z1261 121),(R u71 Z1994 71),Z2677⟩,⟨⟨(R u71 Z723 71),Z3742,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),Z2254,Z2817⟩,⟨⟨(R Z892 u66 66),Z3885,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1676 65),Z2395,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3353,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2571⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,Z1303,Z2048,Z2693⟩,⟨⟨Z769,Z3782,Z769,Z769⟩,Z1500,Z2270,(R u120 Z2839 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4031,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1720,Z2419,Z3096⟩⟩,⟨⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4134,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u46 Z2122 46),(R Z2748 u125 125)⟩,⟨⟨Z814,Z3818,Z814,Z814⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125),(R u120 Z2891 120)⟩,⟨⟨Z986,Z4049,Z986,Z986⟩,Z1748,(R u46 Z2450 46),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3291,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1035,(R (R Z4072 u27 27) u91 91),Z1035,Z1035⟩,(R Z1795 u67 67),(R u57 Z2503 57)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3495,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R (R Z1210 u72 72) u96 96),Z4159,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u7 Z1965 7),Z2651⟩,⟨⟨(R u7 Z694 7),Z3707,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),Z2214,Z2786⟩,⟨⟨(R Z866 u2 2),Z3873,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R u32 Z1612 32) u64 64),Z2382,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3323,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1069 6),Z4103,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2548⟩,⟨⟨Z566,Z3550,Z566,Z566⟩,Z1277,(R u71 Z2002 71),Z2681⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1483 32),Z2258,Z2821⟩,⟨⟨(R Z897 u66 66),(R (R Z4017 u27 27) u91 91),(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1687 u105 105),Z2401,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z421,Z3376,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4121,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R Z2059 u72 72),Z2707⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3787,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1514,Z2276,Z2844⟩,⟨⟨Z954,Z4036,Z954,Z954⟩,Z1725,Z2424,(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z463,Z3427,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4139,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),Z2624⟩,⟨⟨(R u6 Z641 6),Z3645,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R (R Z2141 u44 44) u58 58),Z2753⟩,⟨⟨(R u65 Z828 65),Z3833,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,(R u46 Z2333 46),(R u120 Z2895 120)⟩,⟨⟨Z994,Z4054,Z994,Z994⟩,Z1754,Z2469,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3245,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,Z1773,(R Z2484 u110 110)⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4145,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u46 (R u6 Z1923 6) 46),Z2639⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3656,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2167 u105 105) u122 122),Z2762⟩,⟨⟨(R u65 Z837 65),Z3841,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1581 u91 91) u96 96),(R u46 Z2340 46),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3298 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4079,Z1045,Z1045⟩,(R Z1820 u44 44),(R u121 Z2519 121)⟩,⟨⟨Z548,Z3517,Z548,Z548⟩,⟨(R u57 Z1234 57),Z4167,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),Z2662⟩,⟨⟨(R u7 Z703 7),Z3716,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R Z2220 u105 105),(R u120 Z2792 120)⟩,⟨⟨Z876,Z3878,Z876,Z876⟩,(R u1 Z1650 1),Z2387,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3333,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4108,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1841,Z2560⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,(R Z1294 u58 58),Z2016,(R u120 Z2686 120)⟩,⟨⟨(R u32 Z745 32),Z3763,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1490,Z2263,(R Z2831 u56 56)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4023,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1701,Z2411,Z3083⟩⟩,⟨⟨⟨Z440,Z3385,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,(R Z2591 u122 122)⟩,⟨⟨Z613,Z3618,Z613,Z613⟩,(R Z1321 u122 122),(R u57 Z2076 57),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3803,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),Z2291,Z2850⟩,⟨⟨Z977,Z4041,Z977,Z977⟩,Z1736,Z2431,(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3256,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1013,(R (R Z4065 u27 27) u91 91),Z1013,Z1013⟩,Z1778,Z2488⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3469,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u32 Z1168 32),Z4150,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1938 70),Z2643⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2191 u44 44) u59 59),(R Z2777 u56 56)⟩,⟨⟨Z849,Z3860,Z849,Z849⟩,(R (R Z1585 u91 91) u96 96),(R u46 Z2345 46),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3307 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1826,(R u121 Z2528 121)⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1251 121),(R u71 Z1988 71),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z717 71),Z3722,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2251,Z2797⟩,⟨⟨Z884,Z3882,Z884,Z884⟩,Z1661,Z2392,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,(R Z2566 u58 58)⟩,⟨⟨Z578,Z3589,Z578,Z578⟩,Z1298,(R u120 Z2040 120),(R u120 Z2690 120)⟩,⟨⟨(R u32 Z755 32),Z3776,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1496 32),Z2267,(R u120 Z2836 120)⟩,⟨⟨Z937,Z4027,Z937,Z937⟩,Z1710,Z2415,Z3087⟩⟩,⟨⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4131,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2595⟩,⟨⟨Z622,Z3627,Z622,Z622⟩,(R u32 Z1388 32),(R u57 Z2083 57),Z2742⟩,⟨⟨(R u1 Z806 1),Z3811,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1533 u96 96),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u120 Z2888 120)⟩,⟨⟨Z981,Z4046,Z981,Z981⟩,(R Z1744 u66 66),Z2435,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z3260 u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1027 u5 5),(R (R Z4069 u27 27) u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨Z513,Z3483,Z513,Z513⟩,⟨(R u120 Z1193 120),Z4155,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1950 70),Z2647⟩,⟨⟨Z686,Z3690,Z686,Z686⟩,(R Z1451 u61 61),(R Z2196 u59 59),(R u120 Z2783 120)⟩,⟨⟨Z858,Z3864,Z858,Z858⟩,(R u32 Z1601 32),(R u46 Z2353 46),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4088,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1830,Z2537⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,(R Z1263 u91 91),(R u71 Z1997 71),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z726 71),Z3743,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),Z2255,Z2818⟩,⟨⟨(R Z894 u66 66),Z3886,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1679 65),Z2396,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3372,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2573⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,Z1306,(R u120 Z2049 120),Z2697⟩,⟨⟨Z772,Z3783,Z772,Z772⟩,Z1506,Z2273,(R u120 Z2840 120)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4032,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1721,Z2420,Z3097⟩⟩,⟨⟨⟨Z457,Z3418,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1902 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,(R u32 Z1392 32),(R u46 Z2124 46),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),(R u46 Z2330 46),(R u120 Z2892 120)⟩,⟨⟨Z988,Z4051,Z988,Z988⟩,Z1749,(R (R Z2460 u44 44) u64 64),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 Z3292 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1037,(R (R Z4074 u27 27) u91 91),Z1037,Z1037⟩,(R Z1796 u67 67),(R u57 Z2505 57)⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨Z1216,Z4160,Z1216,Z1216⟩,(R u7 Z1967 7),Z2655⟩,⟨⟨(R u7 Z695 7),Z3708,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2215,Z2787⟩,⟨⟨(R Z868 u2 2),Z3874,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R u32 Z1613 32) u64 64),Z2383,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z368,Z3325,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2551⟩,⟨⟨Z567,Z3553,Z567,Z567⟩,Z1286,(R u71 Z2003 71),Z2682⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1485 32),Z2259,Z2823⟩,⟨⟨Z898,Z4018,Z898,Z898⟩,Z1693,Z2404,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z424,Z3378,Z424,Z424⟩,⟨Z1105,Z4122,Z1105,Z1105⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨Z607,Z3614,Z607,Z607⟩,(R Z1317 u122 122),(R u57 Z2067 57),Z2713⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3789,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1516,(R u46 Z2280 46),Z2845⟩,⟨⟨Z958,Z4037,Z958,Z958⟩,Z1727,Z2425,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z466,Z3432,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4140,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),Z2625⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3651,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1415,Z2158,Z2758⟩,⟨⟨(R u65 Z830 65),Z3835,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R u46 Z2334 46),(R u120 Z2896 120)⟩,⟨⟨Z995,Z4055,Z995,Z995⟩,Z1760,Z2470,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
