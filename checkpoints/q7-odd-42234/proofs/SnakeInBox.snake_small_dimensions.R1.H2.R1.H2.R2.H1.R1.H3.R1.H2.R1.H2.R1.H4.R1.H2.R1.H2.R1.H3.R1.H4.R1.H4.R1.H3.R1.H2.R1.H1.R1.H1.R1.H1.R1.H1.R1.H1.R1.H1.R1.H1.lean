import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9298240007367613317292) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 3539287) (lf 127005875314855) (lf 127005875314855)) (lf 1548349) (lf 51132995510293)) (node (node (lf 117108525670547) (lf 2015410) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064422562) (lf 3408255) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1515681) (lf 122610379350219)) (node (node (lf 50031738740763) (lf 3162371) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 10805829785) (lf 3178801) (lf 10805829785) (lf 10805829785)) (node (lf 9076653869361651925158) (lf 139653412798566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755205) (lf 136904835670185))) (node (node (node (lf 13423149193) (lf 69826438291503) (lf 13423149193) (lf 13423149193)) (node (lf 26940786647049) (lf 3391845) (lf 26940786647049) (lf 26940786647049)) (lf 139100906021045) (lf 52232641470535)) (node (node (lf 47832447000599) (lf 25233924152) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 68725718556749)) (node (node (lf 981886983952629915) (lf 3227913) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (lf 1477224663142154248) (lf 129757943210180)) (node (node (lf 11476983971) (lf 3211577) (lf 11476983971) (lf 11476983971)) (lf 11511025036863824265240) (lf 6376005711) (lf 13355929156955920744490))) (node (node (node (lf 1204243) (lf 140203773485231) (lf 1204243) (lf 1204243)) (node (lf 97318121808009) (lf 3342701) (lf 97318121808009) (lf 97318121808009)) (lf 69823216705567) (lf 135804653068439)) (node (node (lf 118209782210711) (lf 208915598770236) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 1135028616763637916)) (node (node (lf 14832345243) (lf 3227925) (lf 14832345243) (lf 14832345243)) (node (lf 103916265447589) (lf 125358687682646) (lf 103916265447589) (lf 103916265447589)) (lf 128107668971721) (lf 131407277777063)) (node (node (lf 95119098552483) (lf 3178821) (lf 95119098552483) (lf 95119098552483)) (lf 136901614280873) (lf 14966972615) (lf 68726792478821))) (node (node (node (lf 1220629) (lf 132507192107217) (lf 1220629) (lf 1220629)) (node (lf 10994520702001000833058) (lf 3375481) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866551) (lf 1117012018962530504)) (node (node (lf 88520954929289) (lf 17114783935) (lf 88520954929289) (lf 88520954929289)) (node (lf 1369155862660481064) (lf 102266795671606) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 6375596055) (lf 3359011) (lf 6375596055) (lf 6375596055)) (node (lf 11437260579666835849238) (lf 1884262) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 30239321546787) (lf 3178833) (lf 30239321546787) (lf 30239321546787)) (lf 11584825526706189451290) (lf 131955422773448) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 62129856929839) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 3195229) (lf 127005875364007) (lf 127005875364007)) (lf 68723570860077) (lf 12544200348022960848916)) (node (node (lf 117110136316053) (lf 16712130743) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 122060556427466)) (node (node (lf 87421711769747) (lf 3227907) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 128655343566906) (lf 3959840803) (lf 3959840803)) (lf 1035941177416278210) (lf 59930162520101)) (node (node (lf 2617548835) (lf 3375413) (lf 2617548835) (lf 2617548835)) (node (lf 9076653868811560468630) (lf 139653681234026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13758980293) (lf 9150634525732254580904))) (node (node (node (lf 147339658756124) (lf 140203907735787) (lf 147339658756124) (lf 147339658756124)) (node (lf 10920724719606218145800) (lf 3539301) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12685058205) (lf 1540282755446358086)) (node (node (lf 10256632915856673923090) (lf 16712130745) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 46734412128323) (lf 12839492372788972978204)) (node (node (lf 1946378261) (lf 3244301) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286629) (lf 117661971955796) (lf 33538930286629) (lf 33538930286629)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 1351717) (lf 3440955) (lf 1351717) (lf 1351717)) (lf 101717107974297) (lf 7449731147) (lf 130307900137643))) (node (node (node (lf 5570207763) (lf 9372026984762366017710) (lf 5570207763) (lf 5570207763)) (node (lf 128104447385737) (lf 3342703) (lf 128104447385737) (lf 128104447385737)) (lf 11732696719070832476190) (lf 1108004270018969750)) (node (node (lf 963870386419859607) (lf 16980484317) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 69825364451415)) (node (node (lf 12684861589) (lf 3277079) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163571348) (lf 136353804124246) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560226109437932765320) (lf 135805726941383)) (node (node (lf 125905692565667) (lf 3211591) (lf 125905692565667) (lf 125905692565667)) (lf 16711622809) (lf 1712209) (lf 68726792478765))) (node (node (node (lf 46732801122323) (lf 16175177961) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361732267) (lf 3473785) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 1117012018828214424)) (node (node (lf 88520954912905) (lf 140204310388959) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879702697) (lf 119858981978166) (lf 11879702697) (lf 11879702697)) (lf 56630687948871) (lf 1004422578034032798)) (node (node (lf 12819112095) (lf 3309861) (lf 12819112095) (lf 12819112095)) (node (lf 135802505339063) (lf 2064508) (lf 135802505339063) (lf 135802505339063)) (lf 129207314800843) (lf 136904835915977)) (node (node (lf 56628540153895) (lf 3227987) (lf 56628540153895) (lf 56628540153895)) (lf 103916399648939) (lf 5704933443) (lf 139104127639757)))) (node (node (node (node (lf 1122313) (lf 69826572574799) (lf 1122313) (lf 1122313)) (node (lf 1035927981531660455) (lf 3211615) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11658617006051033448476) (lf 119311307415701)) (node (node (lf 954862087250813074) (lf 16577781975) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094009381) (lf 109961363914776) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 120960977551514)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (lf 1646665) (lf 1603340847750594596)) (node (node (lf 2886000675) (lf 3506485) (lf 2886000675) (lf 2886000675)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (lf 14832771277) (lf 61030211084363))) (node (node (node (lf 13691617436) (lf 132507192058063) (lf 13691617436) (lf 13691617436)) (node (lf 92919941079177) (lf 3457383) (lf 92919941079177) (lf 92919941079177)) (lf 139100905971885) (lf 12617996332616565440534)) (node (node (lf 100615582834835) (lf 16712016089) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 6241394717) (lf 3162383) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 126458065109076) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128107668906183) (lf 56631493189671)) (node (node (lf 55528894275619) (lf 3244349) (lf 55528894275619) (lf 55528894275619)) (lf 16711622839) (lf 100949364644900102929465414) (lf 1071986469458493610))) (node (node (node (lf 5570256915) (lf 9372022478413690945710) (lf 5570256915) (lf 5570256915)) (node (lf 8560081976655523119240) (lf 3457393) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325179) (lf 119311441764505)) (node (node (lf 10330428900450345598996) (lf 2089087) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452263) (lf 1474612) (lf 16040452263) (lf 16040452263)) (lf 1026932878649893058) (lf 69825364418639)) (node (node (lf 1302559) (lf 3162395) (lf 1302559) (lf 1302559)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 1108016365787996358)) (node (node (lf 125906229469349) (lf 3408201) (lf 125906229469349) (lf 125906229469349)) (lf 34638710399027) (lf 1513254010252525640) (lf 68727060930637))) (node (node (node (lf 46732801187861) (lf 16175145169) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082649251) (lf 3375485) (lf 102816082649251) (lf 102816082649251)) (lf 1564857) (lf 51133398278219)) (node (node (lf 6789122479188201341064) (lf 17114833145) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 12027736550504854511682) (lf 6913040483)) (node (node (lf 14966579355) (lf 3408169) (lf 14966579355) (lf 14966579355)) (node (lf 105015642841255) (lf 131956697071716) (lf 105015642841255) (lf 105015642841255)) (lf 1053962173398221003) (lf 132506789388489)) (node (node (lf 10846928735012546469922) (lf 3473749) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911276699) (lf 5839151123) (lf 132507057823917)))) (node (node (node (node (lf 145140367032329) (lf 61030076833839) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833174565) (lf 3514795) (lf 31338833174565) (lf 31338833174565)) (lf 12685107357) (lf 120960776315028)) (node (node (lf 30238247673875) (lf 2039929) (lf 30238247673875) (lf 30238247673875)) (node (lf 11611234469) (lf 1245208) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 68725718605909)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388627) (lf 1638472) (lf 12282388627) (lf 12282388627)) (lf 44535120437257) (lf 130307766132933)) (node (node (lf 87650737709102135901454371) (lf 3424567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 31339638497305) (lf 15906611405) (lf 61030076801067))) (node (node (node (lf 1433759) (lf 140203773485287) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 3457387) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148527) (lf 119311441649815)) (node (node (lf 118209782161559) (lf 1121531562716496056) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 11953940561512800755778) (lf 139103053717661)) (node (node (lf 85837127663781805736280084) (lf 3293455) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973740181) (lf 138552693194836) (lf 101716973740181) (lf 101716973740181)) (lf 128107132035269) (lf 1612349146650951718)) (node (node (lf 55528894341157) (lf 3350935) (lf 55528894341157) (lf 55528894341157)) (lf 12416622761) (lf 16040730831) (lf 62129722712165))) (node (node (node (lf 10403111059) (lf 1657386792662171696) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 3424627) (lf 1400875) (lf 1400875)) (lf 17114325167) (lf 136903762026697)) (node (node (lf 88520954929301) (lf 210015244501054) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 131953475846196) (lf 62125695688745) (lf 62125695688745)) (lf 1630279) (lf 122610245099727)) (node (node (lf 2080595991) (lf 3391773) (lf 2080595991) (lf 2080595991)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (lf 113813212455107) (lf 1108016365720617126)) (node (node (lf 1026919682362613922) (lf 3162443) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 34638576115755) (lf 132505178595529) (lf 110016382146554406048989228))) (node (node (node (lf 86321931657363) (lf 811059) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 3473789) (lf 837765199746654370) (lf 837765199746654370)) (lf 12685025441) (lf 12765570287955625000986)) (node (node (lf 7969822190145161576584) (lf 2072825) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (lf 118211393167559) (lf 7181492323)) (node (node (lf 8191210140627843104918) (lf 3162411) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 135802505322663) (lf 128658296356966) (lf 135802505322663) (lf 135802505322663)) (lf 7315497035) (lf 128108474212521)) (node (node (lf 100616656707747) (lf 3408215) (lf 100616656707747) (lf 100616656707747)) (lf 855787295844221082) (lf 1744981) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 3359067) (lf 100617059360931) (lf 100617059360931)) (lf 33539064504365) (lf 1531274456545771588)) (node (node (lf 117110136283283) (lf 17114800375) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417261) (lf 3441023) (lf 1417261) (lf 1417261)) (lf 1450145) (lf 122610379350171)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 1523770) (lf 3959873587) (lf 3959873587)) (lf 127008023044291) (lf 106993846205060452603936802)) (node (node (lf 10805813401) (lf 3211569) (lf 10805813401) (lf 10805813401)) (node (lf 9076653869361651925142) (lf 131957099724906) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315497029) (lf 9150666052579048063176))) (node (node (node (lf 368669) (lf 110620845065368920025317422) (lf 368669) (lf 368669)) (node (lf 10920724719606218145828) (lf 3424613) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139100906021037) (lf 52232641470487)) (node (node (lf 47830836371475) (lf 25233924152) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (lf 42336097181763) (lf 68725718556701)) (node (node (lf 981886983818403986) (lf 3293449) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538661834789) (lf 136352864600136) (lf 33538661834789) (lf 33538661834789)) (lf 1477224663142137864) (lf 129757943210148)) (node (node (lf 12013854883) (lf 3227961) (lf 12013854883) (lf 12013854883)) (lf 11511308765289750265880) (lf 7449747535) (lf 13355938164155175485482))) (node (node (node (lf 1543675923) (lf 140203773452495) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 3162479) (lf 128104984289445) (lf 128104984289445)) (lf 69823216672815) (lf 1108007568621101254)) (node (node (lf 819742003801809042) (lf 208915598639164) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 1135028616360984732)) (node (node (lf 10805813397) (lf 3277077) (lf 10805813397) (lf 10805813397)) (node (lf 101716973625493) (lf 126458199326806) (lf 101716973625493) (lf 101716973625493)) (lf 128107668906121) (lf 135805324288199)) (node (node (lf 99517145063587) (lf 3195205) (lf 99517145063587) (lf 99517145063587)) (lf 136901614280857) (lf 16040714439) (lf 59930565189709))) (node (node (node (lf 29138736029715) (lf 16175194345) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994736874783114616866) (lf 3408249) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 977398781112287384)) (node (node (lf 119307817394327) (lf 17114718431) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 109963377180726) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 6375858207) (lf 3178789) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579116744491030) (lf 1917034) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 56627600613411) (lf 3293521) (lf 56627600613411) (lf 56627600613411)) (lf 11584834533905444192282) (lf 131955422757064) (lf 139104127639781)))) (node (node (node (node (lf 1597587) (lf 69826572574823) (lf 1597587) (lf 1597587)) (node (lf 819750800968704162) (lf 3277149) (lf 819750800968704162) (lf 819750800968704162)) (lf 68723570860061) (lf 1531274456545656852)) (node (node (lf 117110136348821) (lf 17114783975) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 999920078253801626)) (node (node (lf 102815008792731) (lf 3260675) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (lf 1035945575462789314) (lf 55531981545509)) (node (node (lf 2885984291) (lf 3391797) (lf 2885984291) (lf 2885984291)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 9150666052579047833768))) (node (node (node (lf 1417373) (lf 132507192090831) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218129416) (lf 3359079) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 16980091061) (lf 1540282755446358038)) (node (node (lf 10256777031044749778962) (lf 136905775456473) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 12839492372788570325020)) (node (node (lf 4093878299) (lf 3260685) (lf 4093878299) (lf 4093878299)) (node (lf 33538661720085) (lf 119860995244116) (lf 33538661720085) (lf 33538661720085)) (lf 110514274869385) (lf 1892455)) (node (node (lf 24741763391523) (lf 3522875) (lf 24741763391523) (lf 24741763391523)) (lf 136901614297269) (lf 6375989319) (lf 131407411765419))) (node (node (node (lf 1812127763) (lf 8855513644349823500462) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289417) (lf 3375473) (lf 128104984289417) (lf 128104984289417)) (lf 12819325111) (lf 1108007568553853078)) (node (node (lf 963870386419851410) (lf 16980484285) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 52232909938719)) (node (node (lf 14832345237) (lf 3408153) (lf 14832345237) (lf 14832345237)) (node (lf 828761849185206420) (lf 138552827412566) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262138234951729288) (lf 135805726941351)) (node (node (lf 125906229436579) (lf 3227975) (lf 125906229436579) (lf 125906229436579)) (lf 136901614182553) (lf 62127843434573) (lf 68727060930661))) (node (node (node (lf 29139004497941) (lf 16175177937) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 3506553) (lf 102815948431523) (lf 102815948431523)) (lf 9371806279240076607646) (lf 1794139)) (node (node (lf 119307817394325) (lf 140204310388927) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 1490998) (lf 132503030849705) (lf 132503030849705)) (lf 12027664488512367419458) (lf 1144036915530088606)) (node (node (lf 14966595743) (lf 3227943) (lf 14966595743) (lf 14966595743)) (node (lf 101717107859607) (lf 2080894) (lf 101717107859607) (lf 101717107859607)) (lf 129207314768067) (lf 136904835915945)) (node (node (lf 56628003266595) (lf 3375445) (lf 56628003266595) (lf 56628003266595)) (lf 103916399648923) (lf 5704933395) (lf 139104127639725)))) (node (node (node (node (lf 40134926082057) (lf 69826572574767) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652258) (lf 3277151) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11658900734477227884572) (lf 121510330671253)) (node (node (lf 954862087519248530) (lf 16577781943) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 122060489179290)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (lf 44535120453701) (lf 1603336999258325028)) (node (node (lf 3422871587) (lf 3522869) (lf 3422871587) (lf 3422871587)) (node (lf 31339772715033) (lf 139654620758136) (lf 31339772715033) (lf 31339772715033)) (lf 15906513101) (lf 61030211084331))) (node (node (node (lf 385055) (lf 132507192058031) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 3359083) (lf 128104447402149) (lf 128104447402149)) (lf 139100905971869) (lf 122610110881991)) (node (node (lf 118207768879251) (lf 16712016057) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 117659019165736) (lf 7449485359) (lf 7449485359)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 4093878293) (lf 3211535) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 128657088397396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119310502125705) (lf 1612349146651181126)) (node (node (lf 29140078370853) (lf 3277117) (lf 29140078370853) (lf 29140078370853)) (lf 101717107875993) (lf 14027448523) (lf 129758144315562))) (node (node (node (lf 10134659219) (lf 1974385) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 3482023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819292335) (lf 136903762043081)) (node (node (lf 10330428896601853558792) (lf 69826438225983) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 1026937276696404162) (lf 69825364418591)) (node (node (lf 2214846487) (lf 3195163) (lf 2214846487) (lf 2214846487)) (node (lf 34638441930791) (lf 126458467762266) (lf 34638441930791) (lf 34638441930791)) (lf 50033081278531) (lf 1108016365787996326)) (node (node (lf 125906229502117) (lf 3424585) (lf 125906229502117) (lf 125906229502117)) (lf 34638710399019) (lf 1513271052884099148) (lf 68727060930605))) (node (node (node (lf 10182836931263069331474) (lf 16175145137) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129204361715875) (lf 3391869) (lf 129204361715875) (lf 129204361715875)) (lf 1564849) (lf 51133398278171)) (node (node (lf 7969714099905612644488) (lf 2089213) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16174686381) (lf 131953610063926) (lf 16174686381) (lf 16174686381)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 12819095703) (lf 3424553) (lf 12819095703) (lf 12819095703)) (node (lf 105015642841239) (lf 136354743648356) (lf 105015642841239) (lf 105015642841239)) (lf 1679437) (lf 132506789388457)) (node (node (lf 10847144907794660253730) (lf 3490133) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105015911211163) (lf 6107586627) (lf 139104127590605)))) (node (node (node (node (lf 110512261243017) (lf 69826438324303) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 3195235) (lf 22542605918217) (lf 22542605918217)) (lf 16980091067) (lf 118761551593620)) (node (node (lf 47830433718291) (lf 3080313) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 51133398294557)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824099) (lf 125357748158536) (lf 12550824099) (lf 12550824099)) (lf 1477224663142154308) (lf 130307766132901)) (node (node (lf 11208532131) (lf 3473719) (lf 11208532131) (lf 11208532131)) (lf 66524279119913) (lf 8707854109071898132676) (lf 13355938164705535475786))) (node (node (node (lf 1695903) (lf 131407411994831) (lf 1695903) (lf 1695903)) (node (lf 101716168335497) (lf 3178861) (lf 101716168335497) (lf 101716168335497)) (lf 34638576148511) (lf 135804250415255)) (node (node (lf 100615985488019) (lf 2072701) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 1135028616763703500)) (node (node (lf 10805813403) (lf 3326223) (lf 10805813403) (lf 10805813403)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (lf 128107668906181) (lf 13208364209366475784230)) (node (node (lf 10773132750418941878306) (lf 3547567) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12416622745) (lf 13893198023) (lf 68727060930667))) (node (node (node (lf 12013723795) (lf 1657386792661942320) (lf 12013723795) (lf 12013723795)) (node (lf 58827831877675) (lf 3473779) (lf 58827831877675) (lf 58827831877675)) (lf 17114325151) (lf 119311307448473)) (node (node (lf 84122774184073) (lf 1720444884026638398) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 136351522422836) (lf 62125695672361) (lf 62125695672361)) (lf 43435608825923) (lf 140202699612375)) (node (node (lf 4228112411) (lf 3178785) (lf 4228112411) (lf 4228112411)) (node (lf 11437260579666835947558) (lf 138553095848026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 1026919682631049378) (lf 3195211) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11584834534455804051498) (lf 132505178579145) (lf 110016824881924623630434348))) (node (node (node (lf 99516071190675) (lf 679987) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 3539325) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1548465) (lf 12765570287955624935450)) (node (node (lf 7969822190145161560200) (lf 2072817) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691421747) (lf 109963645616186) (lf 3691421747) (lf 3691421747)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 158331889238044) (lf 3195179) (lf 158331889238044) (lf 158331889238044)) (node (lf 135802505322647) (lf 131956831289446) (lf 135802505322647) (lf 135802505322647)) (lf 5436448837) (lf 136905372803273)) (node (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (lf 855787295844155546) (lf 51132995625029) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 548899) (lf 62129856929895) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 3391835) (lf 127005338427555) (lf 127005338427555)) (lf 33539064504349) (lf 1531274456545771540)) (node (node (lf 99516339658901) (lf 16712130791) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251173) (lf 3473791) (lf 3020251173) (lf 3020251173)) (lf 855787295642878112) (lf 121510733373595)) (node (node (lf 10404224882845128286226) (lf 3195139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (lf 127008023109831) (lf 1876069)) (node (node (lf 88521290514584) (lf 3309873) (lf 88521290514584) (lf 88521290514584)) (node (lf 9076626847213796245654) (lf 136355146301546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315628109) (lf 9150666052579048063144))) (node (node (node (lf 630813) (lf 110621361574202983892762670) (lf 630813) (lf 630813)) (node (lf 10920688686960707141640) (lf 3457381) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 139100906021021) (lf 47834326425623)) (node (node (lf 47832446984211) (lf 16712130793) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 12839492372788973043788)) (node (node (lf 981886983952621714) (lf 3178765) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 12013887651) (lf 3359035) (lf 12013887651) (lf 12013887651)) (lf 12416639157) (lf 5302214727) (lf 131407546245323))) (node (node (node (lf 1812111379) (lf 140203773452463) (lf 1812111379) (lf 1812111379)) (node (lf 101716168319113) (lf 3285391) (lf 101716168319113) (lf 101716168319113)) (lf 69823216672799) (lf 999917878962077846)) (node (node (lf 963857191877664914) (lf 1711436585126035516) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 1826911)) (node (node (lf 12684894365) (lf 3211543) (lf 12684894365) (lf 12684894365)) (node (lf 103915996881045) (lf 128657222615126) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443769540) (lf 135805324288167)) (node (node (lf 125905424130211) (lf 3227973) (lf 125905424130211) (lf 125905424130211)) (lf 12416524441) (lf 16040845519) (lf 59930565189677))) (node (node (node (lf 46730922074131) (lf 132507192074417) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736881380318609451) (lf 3424633) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866527) (lf 1117012018962530456)) (node (node (lf 119307280507017) (lf 17114718399) (lf 119307280507017) (lf 119307280507017)) (node (lf 11879702701) (lf 116560447045686) (lf 11879702701) (lf 11879702701)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 10805829787) (lf 3195173) (lf 10805829787) (lf 10805829787)) (node (lf 101717107957927) (lf 1966192) (lf 101717107957927) (lf 101717107957927)) (lf 120410416439491) (lf 132506789404873)) (node (node (lf 30239724216359) (lf 3342673) (lf 30239724216359) (lf 30239724216359)) (lf 105016045559987) (lf 5839167571) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 62129856897103) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 3342685) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 68723570810925) (lf 121510599237829)) (node (node (lf 810733705035423890) (lf 17114783959) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094042157) (lf 100065759117336) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 122060556427418)) (node (node (lf 120407194837147) (lf 3293443) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282405043) (lf 136351925076026) (lf 12282405043) (lf 12282405043)) (lf 1035945575865450695) (lf 59930162274341)) (node (node (lf 3422855203) (lf 3424565) (lf 3422855203) (lf 3422855203)) (node (lf 31339772813353) (lf 138554572243056) (lf 31339772813353) (lf 31339772813353)) (lf 15906480331) (lf 9150666052578913616040))) (node (node (node (lf 1679517) (lf 132507192090799) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 3408231) (lf 97318121824421) (lf 97318121824421)) (lf 16980091053) (lf 1540278906820018198)) (node (node (lf 10256777044239291965458) (lf 136905775456441) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 6241361947) (lf 3293453) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608782372) (lf 1736788) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119311039013063) (lf 61029808365639)) (node (node (lf 29139809902627) (lf 3178813) (lf 29139809902627) (lf 29139809902627)) (lf 12416639145) (lf 7449731143) (lf 130857723322570))) (node (node (node (lf 3422740499) (lf 9372026984762365821102) (lf 3422740499) (lf 3422740499)) (node (lf 6789194545579406164104) (lf 3408241) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 119311441764553)) (node (node (lf 1253401) (lf 16980353213) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 14832607389) (lf 3490073) (lf 14832607389) (lf 14832607389)) (node (lf 846776247694688404) (lf 139652339056726) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 99517413531813) (lf 3342663) (lf 99517413531813) (lf 99517413531813)) (lf 9150418326558640242840) (lf 62127843434569) (lf 62129722662989))) (node (node (node (lf 46731190542357) (lf 16175177905) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 3187075) (lf 129204227498147) (lf 129204227498147)) (lf 12819341497) (lf 52233044189259)) (node (node (lf 119307280490633) (lf 140203773386943) (lf 119307280490633) (lf 119307280490633)) (node (lf 16174686383) (lf 125356540198966) (lf 16174686383) (lf 16174686383)) (lf 12027736546106405347394) (lf 1144036915530023070)) (node (node (lf 10671579287) (lf 3309863) (lf 10671579287) (lf 10671579287)) (node (lf 135802102669479) (lf 126459138850916) (lf 135802102669479) (lf 135802102669479)) (lf 981897982156300482) (lf 128108608430249)) (node (node (lf 56628540137507) (lf 3391829) (lf 56628540137507) (lf 56628540137507)) (lf 103916399583387) (lf 6107619411) (lf 139104396091621)))) (node (node (node (node (lf 145138219417609) (lf 69826438324327) (lf 145138219417609) (lf 145138219417609)) (node (lf 1384489) (lf 3318163) (lf 1384489) (lf 1384489)) (lf 12685107381) (lf 120960776315076)) (node (node (lf 954862087519273109) (lf 16577650871) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7315365933) (lf 117657945423896) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 1810525)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550856883) (lf 117661166649416) (lf 12550856883) (lf 12550856883)) (lf 40136939708425) (lf 13134568224772871192612)) (node (node (lf 6644097059) (lf 3359031) (lf 6644097059) (lf 6644097059)) (node (lf 66524279136297) (lf 139654889193596) (lf 66524279136297) (lf 66524279136297)) (lf 14832738501) (lf 59930565173323))) (node (node (node (lf 647215) (lf 140203907735759) (lf 647215) (lf 647215)) (node (lf 101716705222823) (lf 3391851) (lf 101716705222823) (lf 101716705222823)) (lf 9298010295745849426076) (lf 135804653084887)) (node (node (lf 100615985504407) (lf 16711884985) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 6241361941) (lf 3244303) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 131955623329876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128106595147913) (lf 1612349146651181094)) (node (node (lf 55528357437477) (lf 3277119) (lf 55528357437477) (lf 55528357437477)) (lf 136901614297257) (lf 14027448519) (lf 130857655943338))) (node (node (node (lf 10403094675) (lf 62129856716849) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 3359091) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12819292319) (lf 119311441666201)) (node (node (lf 10330428900450345598984) (lf 210015244632158) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964839618) (lf 12913148743045081579550)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (node (lf 34638307680279) (lf 128657491050586) (lf 34638307680279) (lf 34638307680279)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 810742502202319010) (lf 3457353) (lf 810742502202319010) (lf 810742502202319010)) (lf 34638710399003) (lf 114912858317001) (lf 68726792429645))) (node (node (node (lf 10182981046451145187346) (lf 8892402629997261095088) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129205167055019) (lf 3416479) (lf 129205167055019) (lf 129205167055019)) (lf 1564833) (lf 52232909905995)) (node (node (lf 7969822190145161576596) (lf 2089209) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16174686377) (lf 136351656640566) (lf 16174686377) (lf 16174686377)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 14966579351) (lf 3457321) (lf 14966579351) (lf 14966579351)) (node (lf 100617327796375) (lf 138553766936676) (lf 100617327796375) (lf 100617327796375)) (lf 5167996997) (lf 136904835899593)) (node (node (lf 10847144912193109418018) (lf 3539285) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 102816351084699) (lf 6107586579) (lf 139104127590573)))) (node (node (node (node (lf 11275534473) (lf 69826438324271) (lf 11275534473) (lf 11275534473)) (node (lf 31339370061863) (lf 3342691) (lf 31339370061863) (lf 31339370061863)) (lf 103916399665325) (lf 120960574849172)) (node (node (lf 30238650343447) (lf 25233924152) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 68725718605901)) (node (node (lf 837756402579759250) (lf 3178761) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824083) (lf 126457259802696) (lf 12550824083) (lf 12550824083)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 11476967587) (lf 3506487) (lf 11476967587) (lf 11476967587)) (lf 66524279119897) (lf 1695823) (lf 13355938164705535475754))) (node (node (node (lf 1695919) (lf 131407411994799) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 3244397) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705591) (lf 135804653068487)) (node (node (lf 118208171532435) (lf 68726792364093) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 117111478853827) (lf 995415378645057692)) (node (node (lf 10537361557) (lf 3178773) (lf 10537361557) (lf 10537361557)) (node (lf 103915996995733) (lf 119861129461846) (lf 103915996995733) (lf 103915996995733)) (lf 119310502109321) (lf 135805726957799)) (node (node (lf 10773348923201055662114) (lf 3359043) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 16711622837) (lf 14966972619) (lf 62129722712141))) (node (node (node (lf 12013756563) (lf 1657386792527724592) (lf 12013756563) (lf 12013756563)) (node (lf 58827831894059) (lf 3506547) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 101715094462613) (lf 17114783983) (lf 101715094462613) (lf 101715094462613)) (node (lf 1369121227842879528) (lf 138550545711156) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 6375596059) (lf 3211553) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835947542) (lf 139652607492186) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 1026919682631073957) (lf 3342667) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11584834534455804051482) (lf 114912791199944) (lf 132507057873125))) (node (node (node (lf 117108257235091) (lf 203416228479026) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 3359103) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1548449) (lf 12765561280206010400794)) (node (node (lf 1269787) (lf 2040049) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 158331889238040) (lf 3244331) (lf 158331889238040) (lf 158331889238040)) (node (lf 135801968320663) (lf 136354877866086) (lf 135801968320663) (lf 135801968320663)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 100617059377319) (lf 3473751) (lf 100617059377319) (lf 100617059377319)) (lf 846779546229620890) (lf 51132995624981) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 141841429446674) (lf 69826572574827) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875298467) (lf 3490139) (lf 127005875298467) (lf 127005875298467)) (lf 68723570860085) (lf 1531270608053633044)) (node (node (lf 117108525703317) (lf 16712130775) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009387) (lf 3506559) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 122610245001371)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 126456320278586) (lf 3691405331) (lf 3691405331)) (lf 963883583378350274) (lf 59930162520133)) (node (node (lf 1335331) (lf 3326257) (lf 1335331) (lf 1335331)) (node (lf 9076653869361651826838) (lf 138554169589866) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027432139) (lf 8855486620552901755048))) (node (node (node (lf 630829) (lf 132507192090855) (lf 630829) (lf 630829)) (node (lf 10920724715757726105608) (lf 3506533) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12685058221) (lf 52232641372183)) (node (node (lf 47832447049751) (lf 16712130777) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 55530236715075) (lf 12839352759550854397980)) (node (node (lf 1286173) (lf 3195149) (lf 1286173) (lf 1286173)) (node (lf 29140480991253) (lf 139651399532616) (lf 29140480991253) (lf 29140480991253)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 801734203301724323) (lf 3391803) (lf 801734203301724323) (lf 801734203301724323)) (lf 101717107974313) (lf 6375989323) (lf 131407546245291))) (node (node (node (lf 3422724115) (lf 9372026984762366017742) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160357) (lf 3309935) (lf 128105521160357) (lf 128105521160357)) (lf 11732412989545260630046) (lf 1108007568621101206)) (node (node (lf 963870386017198226) (lf 1711436585126035516) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 14832378013) (lf 3227927) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163571364) (lf 131955757547606) (lf 846777897163571364) (lf 846777897163571364)) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 99517413499043) (lf 3342661) (lf 99517413499043) (lf 99517413499043)) (lf 16711622825) (lf 8781650092566125297862) (lf 68726792478797))) (node (node (node (lf 29139004465171) (lf 16175194289) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 1117012018962432152)) (node (node (lf 119309428007063) (lf 17114587327) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883331) (lf 1144036915530088654)) (node (node (lf 10805829783) (lf 3227941) (lf 10805829783) (lf 10805829783)) (node (lf 101717107957911) (lf 2031736) (lf 101717107957911) (lf 101717107957911)) (lf 129206509461699) (lf 132506789404841)) (node (node (lf 56628003282983) (lf 3162451) (lf 56628003282983) (lf 56628003282983)) (lf 105016045559963) (lf 6107603027) (lf 130307900350637)))) (node (node (node (node (lf 13020446866) (lf 62129856897071) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981128999074) (lf 3162463) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 68723570810909) (lf 121510599237781)) (node (node (lf 954848893111279762) (lf 17114783927) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (lf 1035945575865442498) (lf 1603340847750594628)) (node (node (lf 6644080675) (lf 3473717) (lf 6644080675) (lf 6644080675)) (node (lf 31339772813337) (lf 139654083887216) (lf 31339772813337) (lf 31339772813337)) (lf 14027432133) (lf 1925227))) (node (node (node (lf 1679533) (lf 140203907735783) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 3424615) (lf 101716168335525) (lf 101716168335525)) (lf 16980091037) (lf 1540282755446259734)) (node (node (lf 87421443301523) (lf 136905775325369) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 4093911069) (lf 3326221) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 125358553464916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107132035271) (lf 61029808365607)) (node (node (lf 55528088969251) (lf 3195197) (lf 55528088969251) (lf 55528088969251)) (lf 12416639129) (lf 7449862223) (lf 130857723322538))) (node (node (node (lf 5570224147) (lf 9372026984762097385646) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123428) (lf 3441009) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 136903762043093)) (node (node (lf 13745439023113) (lf 139104060407996) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 954875284611965122) (lf 69825364451359)) (node (node (lf 8117414157133615939732) (lf 3522841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163456660) (lf 1785946) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 135805189808295)) (node (node (lf 125905692598437) (lf 3375433) (lf 125905692598437) (lf 125905692598437)) (lf 1531963) (lf 62127843418185) (lf 62129722662957))) (node (node (node (lf 46732801155093) (lf 132507057660081) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167038635) (lf 3219847) (lf 129205167038635) (lf 129205167038635)) (lf 1564861) (lf 52233044189211)) (node (node (lf 119309428007061) (lf 1148553160883421374) (lf 119309428007061) (lf 119309428007061)) (node (lf 11879686313) (lf 126456051843126) (lf 11879686313) (lf 11879686313)) (lf 12027736550504854519879) (lf 1144036915261587614)) (node (node (lf 12819095707) (lf 3375401) (lf 12819095707) (lf 12819095707)) (node (lf 135802102669463) (lf 128658162139236) (lf 135802102669463) (lf 135802102669463)) (lf 1053955576194228418) (lf 136905372803301)) (node (node (lf 56628540203047) (lf 3424597) (lf 56628540203047) (lf 56628540203047)) (lf 105015911276715) (lf 5839151171) (lf 132507057823949)))) (node (node (node (node (lf 145140366901257) (lf 61030076833871) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786663461) (lf 3342687) (lf 26940786663461) (lf 26940786663461)) (lf 12685107373) (lf 990910679573102740)) (node (node (lf 1237015) (lf 9372063017957162926262) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 119856968712216) (lf 11879686315) (lf 11879686315)) (lf 97322144410151951708749891) (lf 51133398294605)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388643) (lf 119860189937736) (lf 12282388643) (lf 12282388643)) (lf 44535120453641) (lf 1603340847750348836)) (node (node (lf 6644129827) (lf 3408183) (lf 6644129827) (lf 6644129827)) (lf 66524279136281) (lf 15906480325) (lf 59930565173291))) (node (node (node (lf 148439304618014) (lf 140203907735727) (lf 148439304618014) (lf 148439304618014)) (node (lf 97318121824393) (lf 3441003) (lf 97318121824393) (lf 97318121824393)) (lf 1564735) (lf 122610110881943)) (node (node (lf 118208171548823) (lf 136904835801273) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 1376296) (lf 4228243499) (lf 4228243499)) (lf 11953868503918762827842) (lf 139103053717709)) (node (node (lf 6241624093) (lf 3260687) (lf 6241624093) (lf 6241624093)) (node (lf 101716973740197) (lf 136353669906516) (lf 101716973740197) (lf 101716973740197)) (lf 119311039013061) (lf 1612345298024710182)) (node (node (lf 55528894308389) (lf 3309887) (lf 55528894308389) (lf 55528894308389)) (lf 136901614297241) (lf 14966989007) (lf 1941613))) (node (node (node (lf 12013707411) (lf 1657386792662171728) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034107016) (lf 3391859) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17114325175) (lf 136903762043033)) (node (node (lf 10330428900450345582600) (lf 210015244632126) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 1026937276964864197) (lf 12913288357382577569822)) (node (node (lf 6375612447) (lf 3277083) (lf 6375612447) (lf 6375612447)) (node (lf 30239992635415) (lf 131956025983066) (lf 30239992635415) (lf 30239992635415)) (lf 12175328513094859710530) (lf 1108013067185733798)) (node (node (lf 1026915284316102818) (lf 3490121) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 33539064487979) (lf 132505178595533) (lf 68726792429613))) (node (node (node (lf 10182981059645553156114) (lf 811091) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 129205167022243) (lf 3441021) (lf 129205167022243) (lf 129205167022243)) (lf 1548473) (lf 12765570287955625001034)) (node (node (lf 7969822186296669536392) (lf 2089201) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080961229026328744) (lf 138550679928886) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 127007083520195) (lf 6778806307)) (node (node (lf 14966841503) (lf 3522857) (lf 14966841503) (lf 14966841503)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 96218610196643) (lf 3359063) (lf 96218610196643) (lf 96218610196643)) (lf 855787295844221098) (lf 102157552558725185994768402) (lf 9298240007368016167116)))) (node (node (node (node (lf 13423018121) (lf 69826438291535) (lf 13423018121) (lf 13423018121)) (node (lf 31339370061861) (lf 3375461) (lf 31339370061861) (lf 31339370061861)) (lf 103916399665309) (lf 1761367)) (node (node (lf 47830836387863) (lf 25233924152) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 111063963566275) (lf 68725718605853)) (node (node (lf 981871590655615122) (lf 3211529) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 6863008549520194945170) (lf 128656283091016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1477220814650114056) (lf 130307497435301)) (node (node (lf 12013838499) (lf 3522871) (lf 12013838499) (lf 12013838499)) (lf 66524279021593) (lf 5436465223) (lf 13355938164705535279146))) (node (node (node (lf 13825851550) (lf 140203773485263) (lf 13825851550) (lf 13825851550)) (node (lf 128104447402121) (lf 3309933) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705583) (lf 122609976533143)) (node (node (lf 118209782145171) (lf 208915598770268) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449600047) (lf 131952670539816) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 1135028616763703452)) (node (node (lf 12684861595) (lf 3195157) (lf 12684861595) (lf 12684861595)) (node (lf 99517816152213) (lf 1753174) (lf 99517816152213) (lf 99517816152213)) (lf 128106595131529) (lf 131407277777095)) (node (node (lf 10773348927599370608674) (lf 3391811) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 101716973658265) (lf 16040714443) (lf 62129722712109))) (node (node (node (lf 801725406134829203) (lf 16175194349) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 58827831861283) (lf 3252619) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309471) (lf 136903761928345)) (node (node (lf 119307280507029) (lf 17114783967) (lf 119307280507029) (lf 119307280507029)) (node (lf 1369155862660497452) (lf 139650057355316) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 4228112407) (lf 3277089) (lf 4228112407) (lf 4228112407)) (node (lf 11437233557518980268054) (lf 1867876) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410282221763) (lf 128108608659657)) (node (node (lf 1368103) (lf 3457359) (lf 1368103) (lf 1368103)) (lf 11584834534455803985946) (lf 131955422773452) (lf 132507057873101))) (node (node (node (lf 99516339626131) (lf 2023603) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944578930204834) (lf 3383707) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1515697) (lf 12765570287405265141786)) (node (node (lf 50031738724379) (lf 139654890193136) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 117660227125306) (lf 3557187619) (lf 3557187619)) (lf 118211393151171) (lf 7181459523)) (node (node (lf 10805829789) (lf 3309867) (lf 10805829789) (lf 10805829789)) (node (lf 7010591510958326464662) (lf 138553901154406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315529805) (lf 132506789159081)) (node (node (lf 127005338443943) (lf 3490135) (lf 127005338443943) (lf 127005338443943)) (lf 855786745484361882) (lf 46734814781461) (lf 9298226494919463764140))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f865f080369b4b02843164da381420d7a6d0c2fb06b9367e3d1879d0af215526cec06b065d330e0378cc29b37183c1a64d998eda1d426cbc6c50d19249649280289b2b0e4444f4d939186364665c889e94cb2ebc5324d8f8bca363603786049b1712cc3874d89873a227a481c4a10a91240648189009b0f13943144d8594d6245c3024d8380de0cba6c0c037104624e450a8a4693b329b44ec4d7f8936162426a436b83360dac1a54d7d918629c448d8a7d177d35ee02d80c29af30eb46bbc20104a932762178c9c9aeb164c2c787209ae720cc6b8c2050ea535be1d683809a8314146a04d6d8b2a133a6b4c8910a0635a43a8864b106620c46b5c0c1007d35a600685030ea21d5c419820a9acf2c646b2c653167d358e2ca84d49ac30e646afc01301ad35765a6864f16752fc635a8bf09ab710ac1a44d2f89f61d424c5cd2f1315356632886489aaf1d943a94d559842226a6a9c2ef04ad35460e18d4f83ee094a6a6c19b068d352e0fc838493db181c4f689111a93298c44d4d47979a23626a2ccdf1135350e42f875093ab294c4ea49158a3e275448a8a691135350641887509a7f1edc3904d3d83be1d6269dcc9714c534e60ef87529a6f077c1c24d35917e34ce6448a709a63195c45c4d2f94ea25c2696ca7f143d34ae635862893f7299c4fd4d2997f618a24fbca7f13ed349e62d8a1e9a4b00dc22389b5926e29144da4d2383be1ce24d7ca6f135d348637c8d1f89ca1cca673c5a119cd283e5368a0e9a3b0ba42424d1b861e10541a34d1987720bd4242493b942e243e01b890f1275345e20383dc9a2b046c3494d1390f6181a688c4990a11343e40f88d49a1b1b143254d0b85f60cc2684c11b07fd25de3f78030923324644bb497394ce25ca683c8d91a0b322450f4d0389961c82680c88f08ae32a267fcbad131933f65d689ee99f7202c67cc6f10e6533de2728cf58de21cda679c6f110161cd2665c44b199533c6100875299df0c5423083f899db13f43a84ceb91ae2f365e68a7c9297338c4a54ce9859e00fa5facbf514f9339e2d188d499cb26b42094ce394ea262a510ca7514413386535894d94322532625c88718951cee40a873a99bf244c532495194da254266ec8d90b5e235a499c037020e24cc4a9ca6f12a5336e18a841b07f133663e58c5699af156424f4cd5862a223c1c1847707f1334e31485ad11a9334640888d4999f246c53e88d8999b10841fc4ccb862a0e0a664c3450e4d331e5348c150e6933162668030998717943034cc191120c341d5838292eb24544ba4cbf8db215a43494cbd8982185265dc7f5006132e65318cb794ea29ca65ac64f117132ce0cd8cb188de0d1a4b7c995123625ba657c451178532b64888a2c99571b143234ca9861a0e941c14c6f98de089a4b7c96f044d329e36e864a98e731cc4ca4ca598c20cb2651c56b0d25264e48c8992994327b44888c9f94c6227a64ec42d0061326e645889e93e722845318a7513160cc248bc91713e528963038a2514a627c264cc9f3143226424e8c9d1192f29d44f64c95878222e2649cc03131d32461dc81d1049d323e4058c8d9146235c645ca61191329fc53e4c87914632163998c8398b62982640cc21114131fe5328a67149d31f636d864a98f7138c3994c798de21c4a63bc9d514a629a24b5ca5f12d531d61ed89a592362692639c91b14c2228a638c4fd18c531be637897493af245c4eb4c6f922a31b653488a298d727ec5338a8298d313f43ab49cb94be272a633c5ed0d8e13a43144c6589b21cca631c64d0c9131864508c1f983e262a62fc30d11120eac1c24c5d85fa101c1964c5b94fe28aa62cc4b30e25315e378871098ab0534360858b0b321eca629c4cd0c2231461a68c4f8852313621380309897193c3234c498e4a1c8c2cb87f10061311e39287230b2e133a622c5c31861310e4228c418b8600fa61fc2770f6930f637987b90f3930ee0fd876b0ead30e641387b4986f22144404c358de61f043cd4c3394e228ce53f8a3298630b4c01f4c2f8de61e8a616c58d053a00c2615c80516c130a62c68690984f18ac54c80a115d530961f5868c9847099c1fd4c219442307e53a8a62983b029c0528bb498372a6460cc06f15a1305e4cd8c1594a628c2609c0610c0930460d48726981f223423286e511dd3036030833098170fe40bb868c9813046c3464c07889e0fe2602ca690e1e300e48a8a24980302841ae4bff8966180a5fec1e906b52fee5fa89f697f323744404bf7911622025fac91b13d52fce39387210eee07525ebc00703722f5a5f8c6b300612fbe2128bc897db0c6c5f5c31d001d2fa63d787b505522f9e2c6803097cb21045f1c83f007d2f8649989278052241e483892697bf201439a49019202001a5eec56b0f652f6e0388bd9800e2f5e014890114da24925eac8a106b62f4e5308bd194fe26525e7c9f7179b246c530889a97971cdc5b04bc98fd61fa40184bc78ad22f1636f868897870c3c20a83f8978321fc5d04bbf887a235a5dec4fd0c852eee2598b18977313cc5dbc565093d2ed60f681ef1767001c01b890514de24ca5d8c933006d2ebe45f8bad922629da5d5c49b0f592ea62a6854b0b1e177a5d3c3b301f12e960fd8756974702e43244ba184021d5a5cfc4c50c352e760e1834a9737022430d4b9983a21c925cbc13d0061) (ReplayFast.packedGroup 6 0x33327bac8931cc937ee3ba8dfa9e2f0a6478b4f73877a346a775c3b91dd531c64488c709d4b16247524f718eee22e27b7c1c3039a09ea7b6c3151d9d3dae00d80f89ed315a43d94f678baa151a7b2c5050eb13d8e2b487ac9ec3144c42b4f5f83be2f527aec35b1be2235a7adc5690d113d662b4883b0f593d5e2b485c69473294c51c4f55846215227a9c44311ad3d4600d80fa9e9f073c12b4d4191223502676c89119d93d363d48690931b299c4c64f4b912222027a4c1cf0e453d1e5318a3594ea28d27a2c22d0ea53d0e25f849e9e831f943d685890e4129ce44f8a7314c53cfe0b883f89e7b17b45944f3b8fbe1f840184f3984de0fda498c931006d3cde2ae87ac9e6b0a7413d4f33881e230a798c2bf057a0d6a797c06b081e0cba796c135065d3cae0ce83f69e53170c2dd87ac925b00a450a892c9e4f1b242f686289e4b21dc3874f239a8a293a790c7bb11813c7e250851a9e3b0c3c4404e859d0a0d7a52bc6f1165d24164828006920f0b740148907130528c65348a531462298c53a8a570de21ccc43e8493892613aa4e2ca5f13893c6e15882af06b5270e53789c29e33015409e80929e2f06740ed4f15803603c2789c5a310b93c460d181a107ed29f653e88589e1f006c32f80f89e1b02845494f0b98d6377a539ca7514e62302784c16701953c1e14c83f69e0b20e44774f0383da1bf439a49b5901a203c01b89b508913c062c687fc9dff205446a4efd84de0fea77dc27707ed3be677284849def13d43244ef5861e0fda779c781117137ee4438dfa9de3221c45c4eef97da12fc3904eed84ea00fa775c1d11a3539de18e8e769dd313d43214ee78db623ba76fc8871dbd3b960b2813b03093b8e641889a9dc31a547204ed99db21cca710c85903520b5c1264a2b9c4228aa76fc7811bf53b762b3849e9db717b45954ed990ee18b276bc859118232dc5264ed589921c82769c1df012e0dfa4bbc3ff07ee04fc5f447f98fe225da3fbc7f7005e1fe2768c7110e2e1bd425b4ecf84020e02766c303087a0f72765c20707110e1e016802b0ff50dfe1c3887f06fd33c64498cf09d93139444d8de10c5d3b1e22286d311b13b1643c8e8711ad3b0e28385b50b8621d222fc45f18893b06166827a9d7f1ae435b80309d7b167c3144ebb88ee11bc1c04eb9913a320c39b4eb786960d1c0a4808e9d6b115405a83829d67295c43e4eb189662c5a757c1c50e4527464e8851e97ff179c5ff4ead85fa0bec5704eab8c9e1862754c1730c953a9e37886f316f124c653689309d4b126c2b74d278e66349c3874de790fa379c3144ea388a223ba521ca6d14853a8601b80a9126e29144a44e9f85fa0cb274ec2fb18012ebe3e088be94471c3c5d78a229d1b3a343994e9b861a0d2274cc7cb1d3127be53389ee9d3312cc74bc6031d2b2ebc4f74e9390ae24445264e9194ce288a743ce8715093a3e3e58cfb1d1b388c45f49d394ce274a5dec64d17793a2e37c88151be93a260418348933f26ec4cf4e87982a1cca742c0970c95371e00580591b8d3a0e44c88fe9d03017408e4e7f9122002c28180c30c9539f63e588be9cf70c544404e79878a121273bc05907f139d65f68880977b22445de4e7389ca39c6314873313fb30544fe4e6f99162352736c31f110139ae3e58e4c9cd307ec3a94e678026089a732c30d1101398e6f088a29cc3067c3934a5194a6294272fc8a5110134ee44d8d3b0c05397644686429cb70c4c4404e5983a21d843924e578f72372272ac80b09ca394e69588d49ca31d84390435986b21ce2727c35d183a0d6a49ac935006d3936532889a9c9713943164e499c82391e65c889a9c8b1d6c3904e43872e228a720c7bb117d38fe005811b1b8d38f6619879c9c6f1a545324911922238da71dc56b17ba0fd43494e3992221edc71bca73117d38d644686469c67025c3174e318bda377a717c7b70e4538b647187ac9c57101c4614e298802230a713c89d0f962992712c6f11b61388e62d8a7094fb29f4710ca7f1495387e42787ac9c3b0c3c1fc4e1b811203ea70ccd331185385e69988d49c2b299444e4e13901638465e688d49c1f0edc07c4e0d900a1be43994e0b862a0fda6edc4d91bb538260308e029c0f020c1a64e0581723562701c4a10c3534b60db8c56932b34b44ca4e018942151a517c80b11a9244e51789131506235210bc21710b137fe3db870e9bfb13f43b486530a9937ee32988b89bf301bc1984df78de237d60f48734995b07a443e8735195a295a6f9c35b1be32a0c4ccca67133137be5418ded94ce28ba6f5c0b9075e03e26c2c06f13ff3614450499d93fe28644ce4de981de039c02f4de793f229d452b4de5913e34ec6e94d299a52374a6f1c39f114137864fb8a609bbf02843154ddd8bca180a6edc8030e65376640388d49baf1abc3444dd59aaa31626e9c5e50c0937466aa87109b9f228c61087109b9b081c3ac491b900e235453e891b1b97287c3884dc98de61c426e3c56f0d2531f64468c7c9b8b318419a4a259b1612cc5124dc3902a1cca5d6cbad144537061d5830d068d36fe27287369b7b205439a4dbb89621c3a6dcc5ef120136de36286888437086c0694db58f6e233a6d9c7c1118136c60f487369b5f17a42f58bd89b5b22845e9835c9b571bcc3e184b50e1d36a63798da78f721c3a482ca6f1209)) (q (ReplayFast.packedGroup 6 0x1a42fe8925125224244b0895112f21bfc083826307c112a649884a9176142d64428758a1672b644058ad4a1631d9467644a9924a12a448250af85120f82856c6f70dea2412855cb61215320545b150a796ca42964038b62a14717a42f58904a143405c2818c46a13f068413c500588824012655c99715020d7446c8097195542762f28b4c9b9725846e5509b912602e484a5099912a424c32590978db200fa84ac65509fa1922849c505007d42464038b84a11f243c49a89cd128e02a403484ed0966181a846c0fd0d19422e259860310ee3162159c2b3057a088a844c48f13cd421e15c83e2a10b17ac03489fe895317a42548602a107337c4d4500386ba3cc480180aaa103225481c507f89661c5a83ecb71100e2dba83dc26d0f5d41e62f2862aa0ef0bf42028071065d41d60098228a0e71e742bc87a2a0e3254c4bd826307c20114083506f83be088a836c7dd20cd41ae3f38726a0d3004c29150678eb61c8a832c1b718c23a7a831c1b70e2d418615c8932a0bf16f4752505d8df6416e37e8bb2a0b31b3c36690370e02241482c8bb0a01b179c44f8a6314c2325c4ef8c890c0619e433b88d911aa04042ba85a92019416621f881d11ad415e1cd85e705fa06dc44e8a63192e338c4f3904b06621bd437b807100d2240449290558d2e3ff2829c8270ea141464038bbea09f1d743b7904d96c2202c5b2504b8736409e17e90268bff0cc443b85ff0e2541264058bbea08f06b40d98daea08b1924323850309fe1bb401c820ca08717a42f58900a08317d4484503f891213c25d1c895174540f60db8a2119c61c4c7048330a077194481cc0b90c8d40de37f90358be6279a819c1e703c62eca818c8151cdf39bc44e502f977a31c467685c502ea1bb2816c39b113d40ae3928721054e0752814c0b90705409e20181b3065940964ec8924a047181c19884a103521c92635cc6b11a939ce37c8e72a0430e345fe501f887a0d7280ec6f9102a279c80dca8111a940662e18506a02f1d744428750a02b1bfc1315013898a127a808c5b50bb9403e220900d887e2f82805c10317b140264a08928a00f0bf44f35005887e3a82801c9471269400618b820c9fff279c5404ffd896a180a7fdc5ed0c553fe67fc839507362b1a7fccaa907222aaa7fbcb6b169e1b2459f4ff586060d6a7f9c2690f613fc630d84990c913fbe3718fed8dca00fa7f5c5b70b8215327f4c27712ed14de29b853b10e93f9e0458fe588520d227f1cfab16993f86050862e9fbf3f7c555839f15193f7e1cb839515113f7624d86909fb72bc43e08aec9fb30e7c009822a9faf05ac0c24fd58ff200c47e9c4cd0e4d3f4616682d1034d3f3e10287589f9b09dc79d87ae9f973cec3d64fc9807a16f47e3c7b5143209e27e2c7650ea13f0e2e085bd093d3f060ba80c89f7f16dc2f04fbd8b82143a6dec6f91b793ece7d98fbb97121f045bb4fb99f562bcc6ec8af09f6f20143cd4fb582e204727d9cb891f5a2dda7d8cea71f5f1f043874fad8de61c3a7cdcf9b17061f045b84f9794da3e5a7d5c43d11b138965bb8ac51702389457c4fa98dce1714376803902ea213c39f86489f4f171442786eb80721bba373c6eb00761b9a7d2c86310d21eb27d1c17501893e860ba80ca985730ac5b14f9f862222027cec349069e0c440eb4f9b8f761f2c5b74f99823a1a427cbc4c50ad618743d68a190d221f945cb4f95859200fa7c5cf8b160528263d685bd14113e4e7c786c10c293e46262800e9f1f186c0a5861494db1ab45364f8d817e0e0a7c5c8c11f13101c5684f8785ee0a8c14b87ae9f0b126c2608c3a94cf00241898a669f0738ac45f87cb15a53e063a987590a621e327bfc4070f9629d4765ccff11813ace016811c99b7279c39b86258c4a0d7a61dc7ad14322002504ca090f5e29fe3938a15833a285253ac1b718b929be30d86190b2a29b634086b1143200c2533c08314bf0d2c1a482a503ad297632c8a5b8ed222e252cc31714ab0c640074a53898a29162b5849e943b196450dc775117128663d6829d0f69285614c81d494132eac266856d0f59281e0da8c56940b224c7654a038896336a4dcc885187500a64dc8028930f26e44c34037942a00da003ca15000d278e50a89e292472854491492b948a24aa486ca451219242e522890a926f297c49b490994be24224d1ca5f1345259e52f8966928f297c4a3494194be2502490ca5f12411c0e537870293d329bc50449db94de276a4bdca6f12f525965378964927f29bc49f45f794da17da4bcca6d12f126f653389bc93cf29d4759449794ea125a09cca750271277e53a8a04934f29d44d3496194fe2582497ca7f125d066653f8198937729fc50149ab937626aa4a7c9bb129d26fe50c8a068b63294c2d8487d94ba21f24deca5910f9258652a887c92b3296c43e470394361c0a49cca1d0e0517de4f385f6926f27a42fb45b193be16c224bc9bf092d24be4de8496833325840cc413992b204e201bc939006d24ae49b8036805324bc0144929925200a2486c92b0051001e48680069217242c00349099212001a4dac80b1369349e3788d269efb227c5b34f7b80ba22027bcc39d1b093ae63788eb886d70c5c1b54f77900a348266ac46119a91cee37c873a9d970c5c7654f0f87963c3a7b6c8931ed93b3e4498ece9d6b0ebc75a4ccd861e) (ReplayFast.packedGroup 6 0x2cfc2f6870313cd399e33c85770cfd1c0e220843f126a272c4a3910321d218ac26c8495200a1d4427680010a221c0c382878c91972d9c55b8ce320962d8447d8b6507360bf41e780cd1b3a232c4939115169e399c30f8bbd1632004c2e78521207e41a2733cb6707362cfc2f686290c56279c24a90af09da06b40ca8e66a22f0bf467189df066601d400181030aae19fa7c3c8930d5e442488a888106320c5c7c3800ea22b224c35788810d120c6418b8a6f8ad6003a465c89311f629bc373888106320c5c465800e94df224c357888106320c5c007856b1f2e1ed450c869104f2421c1048f8114dd443e26c80130a3d3e1e7e4856b0dde28260b8869091973f2428186ed0ea21d6401c817502d60d947c38c63090a1e344658a08a1f7194487d510180264402883c2090eb142be04d89050bde279c24a8628a11f080c1c05087827a01540465057827a18724c7c2fd08060b6c813898f131229444d290af10b1411e64e88cea01b07a444e8bd31fe93cb635786150c321a343448061027a015408e849b0b120cbc01d84010ade348e5e488ce8c030bf479640a985fa2da455b8b67165a0e6c3008fab11b2235421b8441087e23ec5b28dd9113a20444058b6314c629848818ce313ee412c83b89270ae63274054806f066206dc6918b5f0d2a444a054cab719c6412c1cd9077124e2bac5b082fd15320ebc0549109169e1a5c80640a9926a251c64b8b3f0bca18a431589e7092a02a484780010e05180655b839b165a0bf4300806f220e43348168a6314d2338c528832f066210040db8b5f11f62d9469186952226233c5b187b7100e235c42b85a12221348e0db8b5f205a29a45288a63192e0e6c4ff8dd30c16411c59f85830af612bc42b8b191006202c8308b608c032cb455b82fd0c022d3c36686cf20ae2d7c88390cd205a348c53186970cde269c49391031762421c46b50618ebe33b282cc43d21022baa691c5e7156e0e6c17e902d210a298c64b8ce313be279c301905909422d8c3f187270352285474f87b30f5e1544401867d07aa235a300ca99156e0e6c59682fd0cd6441c866902d1a46298c53486951442338c4d38a51221e235c66e9061080223ec5b2880716c6444c5af81b7066201a42fe860113ce1c5c37b86f50b0a2f62830c2fd065e0f741ed806902ba4182887c6950d8a10f457588fb16ca44443688b3f0d121a3478c910ea223440c888857d124d348e3358a990d8a2adc1cd8b2d05fa441c866902d210a298c5348a61134e30545e889f711f62d9469188d719ba200c403881316c644540ae86d302c20f8c59f835d04b22bac3da87af221e232478c868ca22b269c64b84a9176224ac4a98a13020e1b541f185e5032e279a691c66b153210dc21e88d315d60ebc88a86d10b562cfc05c910906fe348c5b05115887e10f42208c972206401425489351256249c00289cb14261b542f2862d13ce180c37e84af09d9444e3f188ce9e5b1014796511191a6440c42b8585124d443e44a80b90c8e192c32a849d0b76008428480b9075e03c423a9108a21b1f8c3934d9d85fa10146ce510b802a1482884c89301720e0c1bf8a050632082400790990a06329a883c39b113e307c83b50cd87364332882c40911820a241ed5103888210fc5d8510199ce16b42904a078fae281a80fc303203d43fe32d90d6a1fb161c2ee50fb912a02e41bf8383062e0c64822d045001d43e65a78b671b22101c17e8e2b113e298c53089a719120f7433788d898eb2d9c6308b671b22101c74f81ad05fa0cbc8138b6720ca2d3c21f8441079e3e2c71585850d3e249c4968bb112fe28fc3668c9f18ea435481b87d9102239ba63ac9a718e943de05c8895070543d68128556a1e705640258106a1a3057c0aa80d49c5f056c8684c75808a01241f089e7056e437a499c2fd080e43ac5b38c7514ee29c44c689a519120cbc1ee88d711b2337409480451c5e05744994c7585fa101c71588c10b0a31d4505812d026a0f74878c32f131a26a24c5c5cf0a41252e17e84071c5623042c2898b141604c409a8f2f1296035a505c6a7121a282a4c5c1b3204e0a3c4c5822aa1d7364420382fd1c56230487590ef826a43b6630832ea1d716143538a0d219a00a263ac2fd18e9402680480749ab319446ac50e98c5e18a402780a8a1cf2eb446050e5808617c431550e3902a2df2870c1b30665356644a80b90706356418b83190c2a126400750df8f2e098a86ec4cb0e51436e44a903aa1b3186459b50d78996185286ace9f204e06b45ec50d3898a1852868c2fd204e0cbc4868045219f255c08350cd98c2412a717c2fd080e204c41082b916ca2d841ed8763135226ac4c68a7b1d3e29d446081a91c5e2d7a3ccc2fd14ee29c44c689bd134a0f741ed81970f32098c01181b3020e432e0348332a1870bf4203892b1262255c8618e2b11821a84351892518eb409c1448c751311430e17e8a7714e226344d290c307b9432655b82fd080e2d9c1cd8f7d14c6298465b89a7191223041ed88d70f6e1e4c12c88030f5e2d8a863c79904c543160388332a073222432b9038a1870bf483b832f00d2041a860c3330c0a06b485150bf8bd601a430250bd982a2562669c6d119a542ee2d68628a1731b446958d0ea16f0e6c17e840714c6298465b8ce3134e38ac460904b1d3e41dc1978585035a))) (q (q (ReplayFast.packedGroup 6 0x253453d8e2b11821a8435187d312522434807894712be1b440bd8b3f1bf602b458c417d965a02a421e8aeb111210fc220843711f22da42038ab705fa05f46c18a99043229dc5388c8911aa200c408880b220624d45b08947043e2cfc6b080b92212195c010838306fe281407b80572089087e4fd8b2d1b0617944de821f16be172e0db90cb2159087e80a901684330bf42038ab7165a05f46c18a99087a2bac444843f088238ac46086990d421a8c3e987bb0f9624a48078b5f128e204446a8a8315022a144fd89a714a2086428e8021163217342e5885b167e087c05c86570666018407b45cb89c243a228ec65f14350866496897f080e0bf4717417d880e26244c98c8914f6235471588c110221a8435187d3201d019e05488f9087a2bac1d88889087e2d945b48407156e0bf40be86c511a6172c7158a7714f229c4748898d13a637b452889a50a3a2a6432e905911723fdc59f903f0cd61b44881806704322d7c0db87cb139d08664bd82fd143a1d7458c8b6109ca1ccc39c86fb0dfa1be410c890504c60ccc02283e080cf40fc21e8aeb1112110420382fd1efe0cbc62e8b5f035a28743ae8b1916c21e6427287330e72019c37d90328a3b234c21e8aeb1112101c17e83991e5e3dfc197902716be018450e8b190026147480785cf0fa2215a28ec6d10b56168459f851d0c9e380a3ccc43f0882440c80784f120e1172e469843d15d6222420382fd0d2a172c54c865d0c32018426d88c11dae29dc4c6832f043e0cca26dc7cb09b62d7a2e5c8d3087a2bac44483991efe2d7c50e8b190b961b34337869f0d3a440c4c789268b97004c1cc88d30bf20bf44a58a7714f226345288f2f204e282c88885cb0b0a215a0bec0a90bf223e421e8aeb076222245b28b69080e2adc3cc8a8315022a144c68cb71c56230434a87d10fa61f2c5af8a1d163205f454c865d09b7186430a888100fa0c5c7c8417d887e110420382fd073228247978c5d065e440c5058929035a018c2e6890909b605f23ccc43d15d6222421b8407156e0bf446a87991532197445c904f16be06dc3e588c114ee3a444c689cf9c12418a3cccab7111223544058b6114ba2c64401839900263dfc5af904f202e1d4c45c84d9040e193c8158b3f0942126428f800f139e0c644fb8e3307050ae617e8a71134a0f6c15c83dd14ee263401b892b176225fc4ab87990bd6428c08381ad218942be39187270eea133a67fccff1c55360e1cc8d82a05b33fc1974e2f98ba38bc8164e099c120cca743c81f09c63a1c68750658996186a825c5ef0c5124be0008045125e098a81fc2db0fa62162816c3e1035a098a80ac4d921d14036327875d1de13cb62f689e69c1f0f2452dc88514b538162f286289ac31da46764a5b8cbe296a63ac0b90cae383a630c7ad11921a22518c88514b928261cc8d9d204e249a4c5c5b50bbd24be17e840321c1232e32c90d68f7b282434440a981522d9a381c7dd0e4102a60548ab707361ef43358703165a3df48648441087e42da3decc7521f11c0e2fc839b0cd643aa054c0a91506337c55b902d16cd1a963938a150f6516c650a87228aa70c6444044a3912a38120bec927124a2ec448088110aa616c209ccb850de62dca054c2fd01522da455b8b6707361c0c36284a3153204e47fb90db0ca22bac82c8a311122191c04b8dac82732a643628ab707362da417e83cf027219446308f2c82731b145b486af0d1a03f455b839b05fa2cfc36986d1219a40b45318a61134e2f4409c8aeb087a2efc798835d06b60f8c5d880a50c4607844bd8905202a279a09cca99079e0bf43628b69073640b45318ce31e5a196c58c8a6113ee29a460a813916c213944c5843711a63b6439c83af1da504e63628b6915320e6c17e83cf219a40b45318a6914c2338c5288f2d0cb62c6409c88d7222a412c5b1413999c61b4436986c516d21abc34680fd0d121544335839b0bf20bf421f88d3220624ac4f4895f11f605f45b2911516c613c43528927080a04e4196806100ce06b430e8905094217bc37f84dd125d13c62e787bd10ad128e3628b670736232c5a78ff70d9a1b3c2788aeb087a2efc2518a31a01a2d82251cb6707360bf44488bbd1632004c6c490cd14c629a45308ce313aa2f446ce8f3106ba0d6c5d8809701320784493864b120a1364251851e89e31b144658b4f0d921b3c3668b6709e22d841cd889d1462262e647898a9463298c6718d9d14d6253444a8351019a1b1417e843f11a624d449589471396257c0bd80ad163228c43268b5f0c8e435c26580bf0d72023430d40ad8026358406a8063015913c65b3839b05fa1cac5de8b19002636248668a6314d2338c4ea8d9d207e2d8c81b84f111ae412e403898b91f62d92278c43f220624d449389cb11f613c44c58b64a07f22544408319062e003c281864b01820dd43ac9005907620f401f48cb819a2d9c1cd82fd0d5e1a2434690870c321874250849b1b12298c5348a61144227545e888cb16be132c58c86670026147c26c8f8715d610f41ae835b012e07a4325889116c13e1e44a864b017e003c6dac3171101232e1cd906520c610046da470396ce2adc1cd82fd079e3eac46c88d515d610dc220843f100623ec5b28dd91022202c44e8b63220624d45b08a6314d229844e5889312ea27544fb88cb15320ebc7c390fb169e) (ReplayFast.packedGroup 6 0x236a8d4c1370266374a8d3c6550c8d46961f482789ca71b4472951a383fe468617482d4a33f101c5395177a2ee1a328cec1fd08a60dfa8cdc4431e62235a8ccc2750f5d465e357861c8e0f32dc38388bea32b209c8584707992e279c3838602a3271b0c3445191836e373a8c7c17702e20fea8c6c2f504ad462e82189630375462637a86f71201461e4058ed6a30b21dc3034ecb9d960cba4c5c54b1316153a8c1c7690a0d460647a85caa2ff12d42568bd8a2fb25845384d8d8bca377c5fd8d8ca2f71be4738517990763f1a8bbc5bd0d2145d60dc8dc8a2e71f9c3f28030a2e307a437d835f014a24228b7c3c322db02241a4516b805a00ac3ff516989ce13a45d95167886210cc018516582261a428b1c4990a1d45860508aa6a2bf28b439a515d82820ff28adc3f905360ffa8acc2fb0de234b40f48a1f18b62f4439a835f06b6057c4da4c7f90ae31fc44e5157856a06441304f359c3a0ff41658f34a2ab074439150c38de6430c72b51538e22454643c832ca29f11841fb514da1861c3a8a5c1d122931f9c3f283470696451e0a4803097af06c45eb5139881a3a3e3eb88c094971bdc17f89e6842f1f2c378880b042e235c46a81632272292c3998d271d1e28b46f68581144232dc5278c571182215c09b8291124a339c4984a4b9016085c46b913911aa1bc43e58a4b149e29347488cb718ae1c3c45f88c1228b160409b8291227945061d583809497202c10b88d50b56292c46b913902c61bc43e58857126227848a0870f180629e445f91438afa17428a0c5ab0af6174210bc80b0de21f2c5418a81150a3a446f68cb714a2315c3878cf3042e22fc460885905221604157913f826e241a7b0c98305b9292e40586f10f96292c46a8a83150a3a445288f610e1d44ee443864f0c85292e89d880b0de21f2c5278a4d14963a4465b8c8918ae1c3c45f88c111ae0a442588137227244f6493912ca277202c37887cb10ae21642e785130e1e287c6018c8914f2235c45f88c1227244b409b828d124d44e640587cb05760ac46798a2b9456216289bcbd112c20d741ad86fb013244d604e8bb49933101c34c832f19321812899c3bb1a3544c644686e3108623ba897c16d018544b62d5912b82c62ec2894c35d05760d7a26ec5ef09ba18b2893c201076a094a892c06306020cba891c6190c3605346624c4d9fce3132890c7790036152a5efc6f917bd447e38d871d0b3544762638218a2371b346875119904e1d4a88bc5ef1209445632485c11a2144462668e44a2131b3446a50fb8bce19e287cc0530119307e0378d89183e0cba878c18b050a098a729c81109c2394a276c4ed0c5943ae72388c0831f063c0de4e638bca398c31550e993522a0c1ed879311ad438654189fb20f129ee53889bb0ced26ae4d58a7aa1bf326c7d5487d922e21f249dc5290932134236ac93b0da9433624e85bb0a0d40ee6f689fb2075395e0db8e56a19723546ec880b16f143266d490c59a0a3762861cc0312b1430621f90b79026235a65dc7f31975054e0a9817aa11f42b44f35071923a005a82cc6f913cd412e2e8802913c9411617e84052189284e4958bb114261b542f38927095e1a5c301503b89ca40e639988770c51409e20588c2a02b0c5c8474f91881238ce3e988c0842f33cc3e5821718ad38be14988c09c13226c56d4e038452089c14582de9b071f244604a5d8caa4202504c1e91fe9273e37e81e30e69172e2e58ad0932318544c7c49b0b1213424a5c68d1267421c30e492f8ebe340a3ccca59110119be272851a8b97019c5b545b18bce180a26dc4dd20950ae626582198c9a18520cbc6510c3102b6158822881531abc30c4067815223f405488f916d2101c55b82fd16ca019c0568b2d032e236466e88d71026086454c83c909b629dc538898d134a0f740ae8bb1057219ac2f38ff7137a195c2e58b5f209e3bc226dc80716c6200c20388c10f6e1f2c5af87af209e16c210cc40705fa0e646c189891326269453d83dd1c56057434c90c2832f2cb420382fd15062a044c68cb7134e38ac46083dd07b6441434c86a10d461edc3dd87cb04b22d3c486892d16c62d7c4ab897f17ba1ecc2b190af03520ccc03485fd020e26f4019817d832e437a056c40705fa02b4362817d07160e641c68a9915d6197410c8889207622e459f86d309b629dc5388e91131a269464483dd07b6235c4098807209e2ec45af897b036e1f2c49790ad0e21136e2038e2b11821a5426d421f823a1a320bec0ad0bf2101c17e8f7f12662d7c3358ff7110e193c0be8e2b14e232dc6448cab11ae2bac82783b11de105f617e86950cde3aac1ee806121e102b62fc840705fa23645418a81131a32dc4d38e2b118244141ee83db0f6e1f443dd87cb025a282c494892d00522d7c49281030ce625044bf89dd137a065c1318901006a1bec5b0875d0e4606a462e8399222d019e05488f916ca2da455b843d15d60ec40338b2d02fa1b1446980ad1532087c53b8a7914a208644a5898d0f322cfa4a5c65720b11e665968799220627bc21e8aeb1112101c17e85e5137a172c5af851d207e2cb42f2910305fa2c64860860300e212bc80747998d421a8c81f900e84331b1410c421f8d8a10f457584071c56230435086a30fa6403c10cd0390da22cfa056c43d0882101c17e83991b063dfc4c8899316be)) (q (ReplayFast.packedGroup 6 0x4729c4c88d11014e1e46f8688a70b0e5c70a5383880e3b2a9c0c06f071e0cba9bfc4c50c394df6044937b877e0d2a9bcc6951c992e962838ba4a6ef101c460537583a24dce1dc8346a6e30a441468222a6df0e6c8cf536d8346082a9b5c75d110a22e29b4c5e51d314d9e24e8fc6a6cb0e340db906319263a7a9b1c19d03ad4d8621088ce98cb31942a3535f8cb618629aec2770f5d3c9664b8a211e494d6e0fc8380a6b30efc32d80891ea1454e5108ce322a5261e4c382dca6af0c345fb5355801a13529a9c2fb06bd31ce639835e83131bdc0c4871094932924412535188ae35ba982c6f32609355e445882f1aad4d3e41088d705764d0a9a6c28d06593a3e2048e8ea697391c4615349835237429a3ca630de22884387496f92de0d7a9a2c00b01193c967928602a11706a484553438de21cd29a0c30d22814cfe3e086f31b661c4499ec40103520d1a99dc19b03ad4ce63e78924a66f22ac30a533584ae09540cd81daa6671274284503ba0762a0a998c6c51cdd4cbe17d832ea65b225473d532b8bda1b246c34f85898a3e1276cc4e51db14ca6004811ca64f2364992c15f0c554c8e7198be0a643179469d531f8d46230a98ec6a1095e180a800c38320020dfa98dc7210e4e091c3c5531990263d4a98bc90f142e1b5a98ac7d311820a3442c5313875a3b3a85dc5af2175334e4fb8c8919a54c460e5834ca61f208446b4d3f95062a044f78cb71a7e180a67eccfd23e94c362d085af10ad4c2e0d48c56a61315ac3444ba18ec22e82983c8931cf54c163dc8dd0a6070d2c0298eb69a270e7460f806f1a254c0644d8c210e254bfe7718f76a5fb046c1fe52fb8f821c4297cc69d117d4bde05f864a8f2319dc3c888d4a5eb01f43334a238f96288a74bc7bb1d2d4bce34c88bea5e337b439952ef917e200c70b52ed82361a42975c9e7132e3002974cf1104154b9e02d8880a5cb1a544ff52e3878a03e2970c4a10e414b7e0ef8756a5bb03ec07c8053019534fe2508d3f117d4b6e4498880a5b3022430c52d78a9a458c2a752d58fca130c3d685c3093d4b4e22592d1027a2f0a968c3a506914a5e3b09296a59f10bc5e452cd88423bd2965c7b90f35189643d8624a5932b845888e8b16114b1e1c2920b07054b160a58d6d2587002c04752c184ee1eca95bc34b068e052495b52bf861e0d1c95ec41d083e00c295dc31125730d2c1a387230e4a05242cb92b7855200c2524c90f14914ad613a83f705a61eba85bc2b1216d4ace3b58c94a56322fc46187d10816249281cc87f07f20ffc0a6829b00612a1e62d89f7207126fe4df8a86a55f0b4c235803b10994ab63dc8d8aa5571b7408b868ca553193c30a50418b32053401845f38be64102953c13b023d4a962f391b6a547187438f834ca5431d9c94fc1ff0ea536ee3ea8dbaa53b13dc3ab529b86220c4c0075299862621fc188800f061a0c3c7e3858d093612743a887590416396494bc76710014a560148a410fb14a4e44e8c211b5134f621e8bbf06b6200c69e529182920232947c80515ad4a365a18a0915fd4a2e29d8d6ca5130bec4b0528795a22bac9318b66a50b05340a083faa2b30e348ac52838b2e1342940c8051ce549fe47986eca4fb021c333527b8d92235293cc6f324ef46d444d52758cb60232939c65b01e5469614d91a4a4e304fc08e526f85020aaa936c14b0d7a184c3078546a4d72f345df5269853209e2933c299069949960a38184a4c70e4417d8ca4a2571684895526191161d6292fc349069a0f040eb525d91221d625ebc4b5095a2f5a92dc8270ea9496631685ab0c55495e0f382b30e69088611080d2a4ab06d40d78bd89edb0eb42258f6ca4a706c417f8330a4a3115c927c3ad06fd493605080d099ff33fc62e524b907a4662924c16d0189491e3648dd8a48b1d9c67852438dba191a920c69f118548fe36788d8a47b03041c4523b881e01ac19a523991a2172a91bc6d11a1d47ae8f5820ca46b02e433451eb85a247aa919c5e724631a6469d522f890a21cc47f52278bda489a916c455018948ae40a88d6a45323cc2e54d37812e34da913c6c90c55489667385d2a447200c3d75221923a005290fc6c911b1449e3b59126a43b17944f3521b8df6486637e8908a42f1a2490ac5c50f59484e41f86df11dd05560bd815502ae2362908c86311dd483e1d7920d8172332a905c2cf0419482618089e6a40f058c69252058d2a22fa901c3070bd6279a900c59f0ba547fe2528bd8a30b12cc8c28d8aa3fb028483c51fb88420d328fcc4ad0c0547de34c88c2a3eb179c34c8604a3e7118c1fb51f184ea0ffa8f7c967037947b62d58732a3d70b243d751e984ea1ed28f3c27508c60ffa8f2c0a706b9478e36884e10c51478640388d6a3bf3c2407d51dd8ed622e28edc8d919ba1b528ecc9052259475e4038c3ca3ab082c3ac51d3903624c233fc5a90cfd4746222835d02c223628e7c581117d473602281049c67103471951cb888a472604e835ca38f12c42be851aa38b227c6f0cde10c59470e3db8e149367104c48689b2a3831a8445f446d869611b41a651bf8b52122e2458554882324344d98410a37b1b8434451bb88f609328dccc1518d946de44e91b592c22982663c1e9072a331c44e51b388a246c620d83f6a35f10541fb4cad900a1be465651ad858e0bda8d5c8110da2) (q (ReplayFast.packedGroup 6 0x548e174824ca9c300fc27f94e0a913210ca44552188d2547e05a837eaa3b140c007551b8182539291ed23d286e5394a8cd50f001d48f6234923caa2f48e43ab55158ec21d5aa89c8630eb1544622a84532125543e2818758aa1b0eb4a67550b88960fe2a84d3bd262530c62e281771861541e22a950588a600faa81c831106600faa80c967125153fe2b59448a9fb0c341d38ecea9f7081c01f88431ec953e618683a7299d53de10490930c9553d634a908ca9e7052c04752018a3e480429154f1907e23baa77c30d074e4f1275bceb7011e00ac0eb4ce1873e004c4518ce101a531be1cf801318dd53b63a982091a5d53ae14f82f6a9d316d428354e783960d2aa72c843108a00fa88fc34b0692297c88f8c4ea9c7074c95b8726a9c33fbc32554df89f21912a6ec0210cc203daa6dc46111dd5366188800ea9af17946f3517b96de2dc45a88b2f16da2d045bb85e7101645eaa6ac2c305ed474e40e91d2a9a70ebc6654e73902a39ca6f0c5e51bc2226aa68c0850691533e10088930709533634c867ca99721cc43482aaa9933aac95481490b2e00c2a63c68d0d12044ca62c5630061530e4cc89bd0df6393aa60c4231e7135be3c08659076a22e2649c2011126115c9288d6f016a2f046218cf094eb324c53a54bf838a1c92489c815122636f2a5ec1c3068d40663a990190ead52ee5418a81146a26f4a5cc3d70f3952de139803ea96b1be48db54b3840e07e43c554b187fa05bc08f54af8832105c01854ad8ebe34baa55c8cf29531094a53c4230061529646b8cdd1b01528e54089a71d99528608f803102de108ca4fc26b07ed52761f99446a9370e2c1a58ff8a93320aca4bc82d007d52563d687b3059a524e415803ea92301f49af548f852a1042a46c5e5236d2f560f48bd4a9171d94418948989f61d52a43cb5b243e2e52a42c6b10d5a00c2a41c6510c3552061a5947f8386003aa3ec089028e1862a3dc3a928d14bee37992faa8f30ecc8145477854e0d32a3ac6df0dc200faa39cebf0ff951c62cb85990c3951be0e891550e4a165c95b546d98b62f446d8887906bd51ae57581e916c151a6626916ca8cf0aa4153834ea8cb02141dd8f9ca8c71da42a485450cbe0072a30cbc90f5d517e321864b0caa030aa2ec03117e2157c34453bd91260e143ab93bd0ea5516e2df94598d2631f4344945782824f62a2ac89b15e9495e02980c29e7f118c1fb82cd11dd33960bb8f3e92330e340f486f1036e1c4c50f8a2918b62f4448c899326861cdc1ad835f24ae088c19683310b5a057c146813312623392a29c87f28a31d5c3a8944f85a2082aa26c8db1bde4d0aa25c6ad0d2151263d987ad059a09e2475c8eb0f59511e1658278a88b0a5449354438996435c39087251f1e1664a20c2a70061477644291dc8c5f27f4317543f8b7612742b6543d801a159c13d543b821a1a32a1cc8850ed61d4a634c76d18d150de05f83889fa307147e854358636003aa19c00b018950c642288eea7b305b49ec542f8de2362aa16c7bb15ad50ae0bb9422a8531d6c3a954278966146aa12c75f0ea5508e0b7868ca843044c1fe541f89f2190aa0ec81515ad4ee63bf93b8a8370e5c563541983d207b40dd44b18b9e12c428d51cd8cfa19dc0ae91cca82f1bcc8db541588b6116401f51b58bca0c0c8da5413817a003aa08c17300bd503e1e58f50a1fb16cc87e540d8f561a4aa05c43d06060d8aa04ca2310ee3a62a03c0af001d501670b88bea807172c5645401842e2b629ffc1fd1add274600989d0a7fb194c99953fb83f6094a9fcc2090ea54fde70b8baea7eb066c8d081dca7e70a941fb53f189ca349e40a8d26a7df32244dd88d911aa19dc15f85a91b014fb610483b107013ebe3798faea7d72b241818ac6a7d3162c2b753e7a2fa22fa9f2cb0b160a2ab4583915915c14f8e58281b715594f863498689028204729efc49d0a1d4f7601586c2a7b72c2c3e58b04a7b3016408e53d78de21c3a947cad9251e2b529eacb2d0d322d3a9e9d3cf0d261a240a093d18b221b0a9e7c5b30b0e177a9e6cd7f0d261a249e5c1410b2a1b0a9e4c0b70c8d4f1e85e8e0ca78b07f41c053c385a6212a9e0c50f277f152c2a6858f09a94ef60b98c44a777006c12b53b98036095291cc2d1007d34f61818d3ca2b31f2c8ac517586424b52850c215247132662f38c98983f0e7460f40678642019a7d8c75d21413e363c78fb09d3b0e3c74e48498f8a45d2423c3191f191afe423803d10911aee35d802d0d7d4b5610a85ca99330bf464c406791a2019a2acc55925a946461cd9190a143418485052cb8de64b2a888c7ef22213f262e28fc89b871be46e152ad8de64ab2950c8332541425644890949f1b22547c65261907249828cec3ad2339453e18a914e82fb0a240be509f8592427a999c5bb266546960d291a4a4d30674934512f80b244ba9dbc54b0b6a153a697cd2f007d492602c9248a76b2b041008b7ca767223c44053b1912a22029d7c889076e14729d6c0612757132c30e53a9911e39929d3c3a508ae0e029d2c30320b14e8e21e8ff4a74300240e58eb6a73f0c6c440539d80c60cc29cdcea50d113c8e7918856a73328541fb5397867e22029cac88f062a11841c05393861a225405c83a907094e4644a80b9075e40029c7c00901194e361868eb726060024963538b8016) (ReplayFast.packedGroup 6 0x233aae1cd7f0d21507eaf995e8a12300f418d909122ee0fcca0f871d0ee61d6cae1541fa12223f4a0f55f79d4e57daafccb6f16822db458d84e51b8557de3898f8d15ae06dc55e55f39a8e57b2a0fd17707ce233ca0f85bd2582128422895e90d8a10dc46c8a831d22337caf955f59ff22272af9c8cf09424b0444d95f1970a2dcc7d78b90ab170eec8b6541fa122562c8bb83e708a20fcc00686890ab616ec2b484d10a761d943bf941eab6f1f048c8541f801a1344467831b0942507cadb55ed970a2dcc5be8b91245634147c655e997262e5444d8c211f65507e753803d0076002421b941f0c8a186444a80c3042202240d395db035257a45c28b7316fa1c4c682922aabd33a9c7fc889d14c629845108c890e26578eacd88d6a1c73a9caf4959b2602438c5c2559b96de20545b6558ba1220034ac5877b0ede134aac5d0912bc61d6caf6958b0db256daac5d0912bc61dc4acd88632b1557be44d8b7cabdb1dc436f88352b36562aaf1d091001a35fc26987652bc557ae4898b7cabbb577456f55e991ae2a0c7488cdf2bcf1c4caf2c89b16e5576eaed8b94abc71a2436c86df2b6d57869808b74abbf2e4c9808b76abbb2e4c5628b77036e4c021bcc881034e0de444b55db97262b145bb8fbb23222b7aaecc34d2266023aaebc1e91225574eae98b68abab0f04a5e55d39d4e3e6c6938b6b21962a0c7488ded0e1e2dbc5a08b6d1eee2c6aae6c3c1068d349e7cd8b8f16f62e0c5b88b472b9a349a848c31b1cbe424248ccb7516fe2b0c57b8add05f624628accb6516d24564ae8cb61042e2d7a8accac516ee2e0456f915915f1573e5c78b7b12262e0aae6cb7b09ca2c82ae4c211034d3a9e7538b6f0df22db2ae1c1a704220de444055a3972a2e1c4898b7ea1230c6c848871d2b4645dc26584cd07e60f9c0898881034e00c43a282ab05de1e2aad1d0910e3a114418d95a30db216f4ae488812b861a42ae4c31b11021a443a283f3034d568e848871d08a2566cad1875f2b91572e5b28b67113629846448b6b1856235aae4c31b11021a34ae1c89707e60de40d355a3ab361c74228831b001a133cac5858925821a3c35f83f30e82069aacdc71d063600f4006932d11021a2434688910ab60fcc26781a70ef20842848c45122ee0fcc1f39091001a156c2688113006215a4467831b0942566c3b695a52b462e345c88b8716ea2b7456187b92b55568e7cd95bd086e568c0d381a92b8656e2adecb83157e2dc45c58ad92b571bcc8c8559b8f0a070417782aaa123566c8bb83e7119e044c1f98451063610dc25092c10d121b14ad584c70062568421b86c51f364244ade55c794c629845108c8921963eca848cf9b0d8a10dc84881a92b863ecc38b8d4716e5424615582d72b863ecc46c8a83150a337c528889b21222162ad2c1c72b4957163a281a6ab7b2e3c5c18b710de62364682870eab571e0c3c681fb034e06a4ad595bd2b56570c7cd95b8ab87287c6018c8914d2226c5c291e11725566e228800d094213546bf84d3005e566aae0c41b119d56fe5c695bd972256ee5c3930516e956e638b8b5eab374b0434486910db20fcc1f3959b2b6f0c6c440844b112d56d644b8880ab6356c4ad9c70f16bd56c66018a692b4f226c5b3559f868e0d341df808eab371b1418d84370eda569c0d481dd26c256acacf95ab2b3a3e6cacd95b110ee17945a48dd1168156c630380612b5f0d24ad6c38b2b2d56ae5c18b71171656a63799300ab4f0c6cad2c1a72b471d1444055a1971a567e5ca8b8721922dd2acecb2f16762ccc8648b34ab3727ac4f88c891806566646c8fb2ab2f2d7c5b1929316cd56565a08b471b522d12ac9cd7f0d1156464708880ab1f0bec5ea558d85f632b2ac5c71d0636003426785890b1e1a3c2e383f30a161d1c0d355898b1e133aac3c30f210d56164488648a26f044c0a483fca0bb44dc4b0844320b9560e0f48da2ab030a545f0557f8dba00faabec119007d55ee2cc87acaaf3158c7e55577a57a5082abac17302da0ffaab9c16d00b2032aab8c6b11d5555be3dc86f3229955b65bf869916a510d6016802f086955ae07d8f71004146e68dc9342aad31dc46815567887210ec5d8556583a20ee41a7481983ce206439a53c78df24f1aab1c7cb1ba1558617a876704a947ee18791faaabf45dc7528690aabb4a6c1a6555b8c3a018487655599bba180c2f38b3caaaf12ec2a495558b0e127aa68c031189e53429fdc1c327f5554e2ca8c4eaaa30c2c4b0554fa5362202aa6c1fb2a29552e3a887590ec2082aaa4c0bd0c95551e3b081c5188d551618983112a39550e32892d8aa831944a9e80890c32165475f91672a7f07341a7553d8112520a805c7610ea503fe07f900aaa7735fc2a455198166017aa7dc07b00bd48f60b8831507fe339414d827a9fdb53ec37188e711c63fb437286e32a76082491e83172a3148f61048389247a18fc7e7553b863200fc1049436a9f753ec97b953b08ce11a4849553ba5ee0c64477874d286d53eea7d88ef2a362814a8e864aa9f7119c23488e529f6424c00794e12a730ddc3ac49ab880e4ddc4d583dcaa6f0c5c007553581720ebc1bf5533880e3c82a0fc64d283d54c60fe8388aa5f06c4480552d88ce11a401f552b8c363e3c046552983fa0dfaa93c61d01be18525e0c76d09ee2f02a92c3b32a41))))) (q (q (q (ReplayFast.packedGroup 6 0x369c2e5887710f22c24582956f16155a4e6bf8f992d25447e6bf8f992ce210dc250969508d6570c759967f0d125a3c1d8877b0ed21e045b4962f061a447ab4acd7f2d272f1401f56918b962bf2a6bc4e529ad5a3e362968dabd25a2e46c8a832d13337cad35591abe65642b43d271119d5a167538da7ad0623645418e9119be226c5b98b851b4e2e2ab41cb931aaa58dab37c13f27b158de5bb8b891b522e3aac8c0391afe087c3488eb30d121b1421b84a12cde239c22995910ed21e04b2a559180723acc29f86c5058a0b3c21b84a108e256443c296372d0306a4126559180723acc3b684a12b42114cb3f82cf05a60de421b875910fe297cb3388d915062a047488cdf196e57d4ac88adaaccf2e4cb338adeacff0154940567d860659ee2f28cacacdf00e4759853f0a7600f41bc84370942239c3b2877f0ef63a9caf6845308e211d423786ef2cf6192443f966f2bb6172cadb8ac8acf70164897928101f556ce7538b6b11b22a0c74896791f3656cab3ccb75170e369c5c656779f362302b3ac217171559ce7d98b949d67134c26b800b1d6559c629c858f09ad59be7538437094211c41a381a92c9e4c04b26566d83524c021bcc5290932134a10fc379043e50acb2b56639d221c3ab30c1c7055542465418cdf2be90de610f9091285600fc16582d32cc21c7426587af2cc63a94aaf868906f203f409f88cf116233a401f82cb034e21fc169800d2cd23f3c18b831105f20b1421b88e70dde1b14328963d003e1dcc126838b2cda2e445ca8b7f191e2e32b36cb672cd7226c5318a61134e322446c8b111a2e2b7ab34c6330a0d58765928b8716fe2d2c97f8b8ca10758745858b8b15b2226c8418d16acc35904b30566796ee2e245c78af92ccb0e4494956638012598ab30c03921220024b30853b2cc71864940955eacc300e4006800909a200b408e955eaca73e6cb298b749a0f341cadc565991822c142038ad2a123087c00690912cb21c74b2e9661007e04640bb868f1d4a158c13b84cf0f5e1d7c3b8884eacc30c6c167965f84e2069ab2ec4632cb7119401f5659a122087c6bf868902ee595e226803eacab3a9cb1c964d11b22a0c748870f1f36594e5c387b91719236e7538a6314c2288464487132b36236ab28c8cf07ce1a42b27cb77171256a45c9564d95722db45b78aed2c9748acb1fcdef1d1558e65628b9517022e245c78af91f6607a450f8c5b17bd424610f90912c721c743af87790eea58fc7529641007e05dcb209423007d59262e595f51619591e82688d6ac8b202c5b05643961a2bf460f8a8eac830b4c16587aeac7f10dc34486c502ee00fc67482cb034e0be4188831708b258f6b1d88d91506337cafa8ac121422c32b1dcac517262b7c1cd8ac517022e4c5ea8af8ac73003426a8d7f005a0de2b1bcea72bda4c04b1b55edabda2e4ab1bd0e316ed58d650f8c03191229a446c889d1725424600684cf005a16241bcc3791f3305dc0b7868e86f300247cc421fa122087c1bc853b007600248bb92810c3156de0338b0f155a2c14adb8b08ac6758acb17c5cb16222c145838217161558960e38030a50304f408e43798076424401e928108d60c5c10f80092c4a1c74266960b2c4e58bc36c85bd0b8a1eb4b18917706f20474015827cac631ddcb16562f9eb600ec01e846b2c4e0c5c0049177110204744448895005609f41bc562d8b962c0ab15c5cb161d58a62e58b0cac4f0c5c96d562580764244006800909a200b408e91769b7f2d345c08dbf164d4a0610f90910076002436f8bc70d1245dc2ad85bb0b7e03f408e813d027e233c94096238a761862b0fcb752c3e2e32b10c2fd1a2d587e6d48b86ab233e6c9bb8aad20c62c129b2c40726c94a0600684a109a21c7430c928111ee585c45884370f16564417c8311034611cc238824d002258645b4961dab4e298c53489a7182a586c68b8afb15fe2c1c7bb8b08ac372b545678ad71eee2b2ab0ccb8b16f62c845a3891589ca2452b0bc88b0eb2068c44055fd9102069c4478210a50331f49c48651062e35ea10fd091007a00ec0068437094257f438e92810ab616ec2b485bd215e133c29d853f0ebe1de43b8821f2b95585644a8642843f397410f56118df21cd210fc00908ae032c108821f05f20c443468f1908e203dcb0888772c2658545998b3716622ac45728805198d58562f28b3eac272cd42f28b46ac232d9c44d8a63192e279cb078c1b0c0d583e59986f91661087e00481a704fa00ac10f560d97222e345c38ac315ee2dfc40296058df2331ab00d46b156d57ee59a8ad919862a82940d5fd0e3a424401e803b001a00242508bc508d60c5cb0095fb215e0ec4016802f023a1a3c36286d90b8a1eb413e81a703be23e43ba87770ede573cb0283470b962bec57f8b071612581c940560596d210dc200843529ce0184ae78b6b11b22a0c54089ef196e58143038f210bca2d12b02cb3312262cc2afdd0912bfa00ec01e8bc508d6580421b95fb2c0a17143d695caac17313cb04c3a5068d581e57f85e515f9581601d80090d1e047409f88cf11fd1a2e0068009112a1a2c08e802d099e580e29d85290c85580618b871d007a00347ac875f040e133c0d3802f04f957ee01d90912bfa003400487712bf6133aaffc89b170957f6848803b1afe002400684d52bf700b47cc55f388de) (ReplayFast.packedGroup 6 0x3e6497686892e0e5c3eb84970d8b8a00fab85c77b0ed2213ab84c7b107e61a42b83c2d31756003a0acc15917c15c161b49641043e508cb81c1772e033f2401f542386d25904a118f5b9eb600fa759d6e11d66133ab7fc4bd001d5bf6344868d131e59fcb1156fbac820da2b3acb7317262e44b3a8b7cadf32bb41cb8a9a9d6700bca2443e785a61eb21b4c21f1d660da41f396f3898a5bbeaaf96ed8236003a1f3ceb306d210dc1f3876f0eba1ddc228959316d6591cb62ca832d7337b4b66563dab8642466f7922a87cf087c759871d06d258f4b5c843708a2112c47086c52be63e6c00784c30d220fcc1f3811307e2576401882ab05de2d9c8488b6aac7b00f416582c51d4a4bb4348800f07ce044c26196c4abe700fc2de92ec91c330247cd868886d357cc759871d043e23841b484c5099a58f400796f12c6158f67598369099a1314470871d043e10dcb1e96ef001e5bc4b7686c52dca5bcc46c8a81196e226ca99cb0d170a2e445c5953315b55bce5c996ad11395bb6759871d06d2133410f84c511c25ae4b1e96ef08d6003c01e8ea5058a0b2c34781112dda00c2b77c4cd09965ae438e8437189a5bbcb7996a72ded5bce21b876126dd5bbe26584372dde5bccb7bd6c12d675accb7acb89164e2e3c5c092ff16995bce44a96a0addf224cb50536fac524dbc2e5889b16122c3c585969d900e5b429b7cb11172a2b1456f96bd26dd58f67598369099a1314470871d043e10dc3b9875b2dde003cb4e86c52c7a5bc66278e078626381ab4ed6b92d3a11aab77c8e11d661d6c3b98369099a132cb5c871d086e5bbc3628c4d2d4a23645418cdf2d4e10dc44d96c0989b0c341d28c4d068d5bbe10f845305023acc1b484cd0e3a1a24aaf8f9b022200c417996ed88de0aaa874d22b160e0bf420390e926ed5b9e3c983da86d32384759871d06d25b9c3bb962d2d7211ac01e8ea5077a11bcb3556eb970e2bdc5bf8e8b158532b6656967d159d32b675680671612581c5708b07155a32b4585567d95b22b245638ad7159a2aa4b3e8ad493570bf44d556e98c96190c32b912eadcf2384b5c836908d600f475284372dc61a22b72ca6314c232dc64488d92d9f2c44b678b94adc71b14b45d68b16d55b6636287612c5257d453085cb191223645885091a1222362b1ed63d0b963ab45644e738bca39cab35c34f2cfe1a42964c0e5049932c658392c915590da647096b91d661c7421b8cb11112224c44a83692db259acb70869101fa59fcb5186c52d82226c5318a61134e322446c8b11172a588456f56d98d125b84b35c7712b9532c64708eb30e3a59acb1883b1061a32c2b35c8e11d661c74b71966b2b961d84b16566b9d661c7447096d92d725a9cb7187710ee61d6cb7086c5086e220417c869101fa172cb60966b161d5b8e18683a51961572e21b95caadc3162424d84ceadbf2e545bf8b91171a2b74552839d191d5b765868b8517162b6c17e87bb13555b6e583880b16155b6610f96a0adaf4f6434756d5ac160e942c496a32cfe1a3ab69c89b2c515b465318a61196e322446b8b112d9f2e245c7953315bd238610f88e0ad9311c41a748e188b22384b64528d95ce4a3455956cd96ca2d845b196cb95d6570c55b56c9ad725a84b63c6df007d5b161558030ad8701fc02f56c197262e145918b4916fa48ac2728def1b855afe58487bb16155af65c487bb171d5aeeb038aff1bbe2a3ab5cc03b1d4a3e627ffc6f91ffe48aab5bcad12d57019c58156a58b962c42b50c8810d1a1a2402e8f9a9d67087c21b8eb32abe046c1f383f1119e3e6c34484511cbe507e362941eaca310dca0fc4a12d193e6e24d800e9d6757cc759942b043e5944a0f8f9b08d65a74a158f9b08d600f437788ff2d4a3aaaac8d51d2b093e6e7cd86c5285610dc25096a72b2214ec308968d07625a843b595d2ad43594c5b588d915063a44adc81a92d425a8e186834aad43172c9f1d3e315913e6e229942b086e1284b518ea72d425ad41d896ab0a762da47cd8b6b2c8e2a0c7488ded0e1e57e2b55c8892d56186424d898f001e1e0418c8053258d5ad6af695e92d672f34b2356a1ad4214ec3278782ad475acc3b496a2ad672c0c34484a10936263c007876d2d62299c2e556b187160e942e59692ad575aac347541da83a2b52b57cb73170a2e4459193f196922df43e093f0ad5b2be41c88adead5759fc30c56a9874a297aac8d42b2d4a1862a0fd6511d6610dc250941f2b215a9e2299096a83f1b14b5388fd283d5a9e36287632d195a96b3f955ead47263c34456a1912a191c321803f017e13fc007569f8a525a62b4ec03d27355a6e7cd919f15b22b4c9498ad6abcb0ee41a4834b080206a47cd967714ee3a4466f87172bc95a6624c8506ad2f172c5848b05161e2c345568ac90f8256aab4acb87102a2dfab28c8e72ca15a4e5848b05161a4a4c5855685877e0d22b28ceb32b23557c0b7967f0d12162424d962309a13ace7598d7f2ca25642b1ac1d9055557765bb8b890de65772af8c76b110a4752ac9c8891cf5564675995912b2635fc34883f11cbd564eb49843709425a3cac955c383d22f7aac8c44d1d65447eb1a967311b22a0c66f889d2be13ace6bf8f99043e1284ac8911f2d2611acae18eb32cfe1a2436288fb08e255bc47c8da7886e369c3b69684aadf0c346ad4da7886e)) (q (ReplayFast.packedGroup 6 0x58c2b4ec6af0c1a184c35884cb0e3a1a5421b969d0f165af45b3972b0a125cb4b59572b80765caab5ed71516ce5af484096b2ad7b5af45b35715874e5a8ab4ec6af0c261c742ca84370ec25c5423685cb2c922c245878b0b2d3a2c42236d6f129b211b2b8ac7610d5e10dc7ba936eae03572c10f94230c260dc438e8595086e1dcc3ad876f191a5bc4236836906225412646c5cb16122c1c5868aad16222b2440a839b1919572e10f94230c1a1ac41b884cb1b4e5c0447b97152b96397447a9715043e5214357861306e2132c38e85950d2a10dc250878b08b25c5c5b3889b14c629a4b9f8cb7182a0044b99961b2c3238ac7208b08ae7f0bbc5318a6914c232dc60a8bd12e66230c575840105560a040d0824d07160f14b0d8ead1c560d74b9ecaff01422a3ab0dd61b15b15cce5c38b2516962dfc7bb8b8cae2f313cab25715843e52141b8871d1116220422c847308de0aac0d282808cdf2c643378b60ab97142c99993891d021a4aa11c3710e3a087c2ca8d6d251642bc294875f0ef21dc4a1195caae1758a4b84c5cb2dbf2bf4b038d3aadb711b41bd94d8ac170c34b0556d1834e003ab5ed6df1136298cb688cb7251e22fc71596db2d79508e4799422994332846ee54238b2a42bc72e9422ae03223c3cc567d87525a8ab28c8e50b8d508e2ca8695086e12843618b67029605040a684572c1a226c5318a61192e32dc5e888c328460d3418883132a0b3e6c34954239ff24a346ee967d080e2bf21bdc31308d90dc61b8821f28461a041f381772a0a52141bd81771ed2239c7e486eeaa0b358c0069700a8470dec1b8821f0b2a24ec25097150a725c5c35886130d5e521425e94232e665414b2887810ed23a6c01d803902e605bcb85907b001e017c1899632aca31abca428695086e3a6c01d803902e605bcb28800f00be0c4cb84876d2c595c26b84889b2e772dcc5be86f111b55c265b48a611912298c65b88bf2c8e4f6c7c18b8eaca341ec427876d0e7a3e7cb165505aca223fc3c0876911125414169970b1ed215a452c83b124161a4c9ec8384aa0b3d5ca825651807600e4b28831720f65c244404f6984da3da401f5733a90a1dec3b2877f2e665ce644b9735aa9e58b2b99d733105a20ac22a803ead530c34b5457339eae41eca82965182e605bc007831900bd508e10f83712e2a14e42ca893b08b611645f1cbe32845574e7cf800eab5b017c00754239eae00fa504c99919be22745868ac116fa282457a437b843e165449d9423111a1b6c321853b06f5508e1b8821f284605dc34086d907ce00faa11c371043e165449d837b0a76585432281731d375904235437b8b2a135c4c786b10c1a5ca21b8c21f0b2a24ec34a843709420dec30986af28463a6c36281772ca25ccc377803d0b8a11ac47e83b1111211bc1b884bd0f021da452c83492b590dc6250888106e21d64ae95733aca23a6c0bb821f28460deca4286af0c26165434a843709421b64674803f05a65ccc2299735097a1e043b495ad25360ef4b9bcc4f06915cd6443893b09a24974440800b001a1e1c18f83c7039a313c1a7573391fa594674d86c52846087c1bd86af2ca15cc649d950324b93a6ea11821f06f6521435786130b2a1a5421b84a11d365cc425e87810ed256b41de8c4f14ce5ad61a796b1838e003aad6c5cb16122c1458787c12bc53a6ead6821f0b2a0deca1186af0c2610dc25097312e665ad4581876d0b96313cb9a96b11d355cce1bd9731097a508c10f86af2b5a184c3bf96972e665cd66d3846aae6716546278a5925a15cc610f97158b2a263cb8a84d0ae5f08043ac55ad843e00f475297152b5959b6af18b68ab5b087c1bd803d1d4a16543589423290a1abc34a84a109a256b43bd87810ed20b14165846f08e20aacb1981c714ce003aad6c2cb0072114cb368ea70eca1db4581869316ca172c08e95ad14cd59b6af484372c9e1d943bf95ed2c9a11bcb3694caae5b5ca4b0a86451d4a05ccb95c03d08d55ca632293d90d25508e4739422ae4f35547d657258eb23a9aa11c21f28465c8e005849b2e25508e1bd821f0d5e165425084d10a521164a1188f50d2a115c47b964f1d4e210c3b695e6ac9f236c6a48f99aca63e62af3c88b2c2e4752a11c03f1b4f00ec0b78ea50d25236e5b98b9114462e2a1bdc21f0b2a12846bf83791ac6135c005853b0a7e0da4a11869311f2239c0bb86c50d6a002c46d846b193a23ec6d3830d074a0d2423a8881011e0dec07c48db97e21b1416982cf02ee00f4377925d1d4e0b141658437193a0aac0d4964f11b623645418e912bcd5c8644a93b106e61922b8fcb2f2e3b4c845b9571b944e300c48b8a692e33226c59b8ddd1691508e10f859509ae358c6bf8695086e1284a1197192d1e1dec3b48b692ca6578ab8cc21f2e2f35fc6b1971580165c4e1b48692abc73a9caf1570596722d2c9908b90abc722fc53b8a711d223224b39870f2bc5508e005836911ce1a4a7ccca21196e22fcb3c4369828205bc08e421f843e0da4b828f992c82508c262942b2e0e57ceaf9800eae131cf4427542386d23e64b209705043e508c0bb95f32e125c3e25f800eae13508c0bb970506d25904b70970eadff202c67556fba57a0d327cccf9928565c14a1196fb2be60da410f96ff131e30c4b845711a6125c1e604800e9f335c141b4821f1afe) (ReplayFast.packedGroup 6 0x5d5644d8a63196e5c7e45f8b68ae1b126c3d9964117560fcc34981772e1911b610f859509ae14ecb3888eb07ca126424d82c50d2a12846d3846d2e3e1afcace844d007e1b642e3571f88c600fc36f9650ab3b5c6cb8f8b2f166a36a4599446daeb211b4baa86c52b3a5c7eb8d95952e3e4c845c28da917155d5634983f12ea911b623696c6aeb3118c01f86df1086171abaac44d007e171cb8ec73d1101236e5b98b850de6236ab63c8910c85507e597971d1681438e3878c03144229e45268859171a2ebc5c14f6988c65b1a475c3e509360b1410f8f69290a5d4c1f28f69097a087ca4286af0932126c16284370942369c47597550f120bc422590e3283e225caefc69307e22202871d485082e113421b8ea7212e1a4c1f982ab0352438caef575795da0e445695755843e3da435784a1058a0f9424d8499290a12f46d388eb001a10dc3b39307089a105c179803f041620c43ac941f10fe1a4c2e383f30b920aac0d481d916ce562c44d8a6913aa5d54ad48b5eaeab2af458f9069153d23ae43888eaaea709bc3d94f6991f63da49e65751967632845a654938b8e00fa7b4c2c507ca126c24c967111d612840bb8f692c82524c5d54f69886e5a3a475c46308ca00fc36f88350b8d0f9610f859511d61abc1f28f6911fe56be3b9877f09a13da610f88eb0d5e0f9430982c50b2a1a5421b8f69089a113c22595af0e3a132cb7d878b2ea25d4c5b395f514c22d9464490a5a14a235aba9cb89171e2e4c7248b94ab5f0b14225821f11d6521420b844f089a3da435786130d2a12843c295af2ea33d6401f55afac9e2d94ad781391ff2565aad7c30f2b5d369e0bb8da6ac97224473a4f69843e23ac1f294850c260b142ca84371ed21c743ad96fb0896105c17982ab04de58ecac78b8515822df4b258af4ab1f3fe4afa8a611912235ca0e958f24562d82ac7cb79157a563c578563b95f22b7c17d963a9ed3087c47586af07ca521430982c50b2a10dc25084d10eca1134227844b082e0bcc7b4830f2df60a640e3974fadda0ff27b4c3cf12325d3c1378f692c695d3e75395ed2bb657d4b268a632bef2884afb574da25e1912ba5c31b03b15d265c28b2316fa2e2c5a48b911c82388c7bb574796962b7457b8e9d15495d1636f883f1ead5d0e753964eae271b6c72e56fb861e5bea475c21f25160b146b18d6d0e3a14a43af87790ee20f944755703ac8209bc3d787b30ad2213a475c8eb2e065904ba0844b2e2615a43d983f30d255c4eb20884f0f5e0fbc44088970c8a05cc01f5703886e112cb1e95f52def29a460a96ccac7b2e4c5c28ac116fa2e2cb1e8af4adb72bc43dd8af291d7165423892be87cb1144162437387de0f9415543718db60dca162c21f0b2a0dc438e82c52c8223acb8196f70eee42bc30996db2c595c0e006970311cd5bde10f88eb058a5904b7b971302ee29b42e290970ddd5bde10f88eb058a0dc4b208d6d0ebe1dc4b7b97418d021eb4b90c5c5109d4a2e306928aae2723ac16283712c821c7410f96f70c261abcb6d962d0ee623fab7bc71d0b2a1a542508d6d251614a43af877911da11ac0b986452e16225caa748ed8d2a5854b05970a91d70b1410f88eb0d0223b43d656d9961a38ac56d56a7868e0d3c189808e91d7087c16296412d4e1ac422d969d110223ac2b49414ad3b3a04b4e56d39116553ab53c2c5043e59042ca845b11e61b0cb51c1412d3b1a4ca11c569007d4dbe1ca8bd491cf002c2b5971286e735b494585291cb90b161b8871d043e1654a118373098a239c162936f02ee1bbcb9588891cca58c29b7c1770db200fc9b78bf108a65d0a9b7c7770d86052c0a6962d191b0ef41a742c591ce0dc41b984c5097e0034a118177043e1c742ca84a12d460b146468bf10dde00f41408c9d08e60aaa646c4372dee002c21b877326de5a74646536f82ee4dbab4ec695061a572cb4e42c586e2508c0bb821f0e3a1b6401f82cb058a5a9c5f888cd05555b265308c8911b22daab53d42311ce5a8c1b886c5086e5b2464687732d4d5b2610f837106e613142ca86c3029a052c38e96c8ad47239c1b88373098a126410f94230d2a12843b0846d2e1605dc7ba936fae561bba236c17711221b64674803f05a61d621b9d42302ee087c1b8871d2da6132c309860d11ce11b43ae83730dde58c4b9583ab2d450dce0bb88870db22204284864906e635ec1e484752ad511b6473936f043e5b4c357861306e2132ca1186c50e3a165421b846d0f165c5cb53cb672dca226a236c4370ee611b4646536f91ce087cb6986af06e2508c0bb84370eb61d84b5386ef26de3dd4b9556a786e2239ca118177086e2244aa796a72db1239e4739422ad7f5c64b5f88beada7508c0bb821f06e21c742ca8695094235b494590af0a521de43b888e72da62fc4ba097432e425c2aba1c46b193a5cb6239972cae83459cb05847308d65cb616582aaada71b1421b972d2dca5b4ab9fcb390bca2d2ab96c6c32e474a6cae55423843e5c8ca1157199c562b647208ad6ae0327bc66f9718ad7b0d341a383a9011d21f659b8b0d170a2d245be8adb0bca377437c82fd10f95a76b60969d011e0ea41a38e471c525ace59c932116955a76b51834d071622745318a61196e32247148b8716fe48ac5ca55cb829605341a6542386e21c7410f94230c26572cb80969d2db6))) (q (q (ReplayFast.packedGroup 6 0x5d0a8d0d27307ca56bc36f853b2cd251d42688783108a07fc017888b1f9e09fc8d05273aca61284269876d1d4e56c246dc86509421e3429d88db24e6593c34a8613290a4a342e5962b160a2c2458586f314454a363c29597001e299c1c5928cab2f0c44ad281c72b2d593e1f2955f2b6e1862af3c5bf1d49565e14d834ca51b565c5b252738f0a12846b184d51afe00b401786890d225e143de86c51f6a3a0400492db03ae57a4a98949b223d236e432878d0a5214fc29d8785043e1284b89888b251a56bc34a8613290a236c4408a5924e6211442194751d4a1a4c02e800f06223fe4b49969b16ea2e349498b86a4e7222c46d964f1102296443b88ef2c2e5c94af386c5001e0b24161831300b63fe40ec95f52d260aac5318a6108fa288465b89f724e65654b8c8aa50c56028457b55af87ca557c30c86e12cfd4a363c2888b1ac613546bf802d0d221ef47408880941328245414865a51a128447b88650b2a358ca4284d12b5e1d94431978b20f6003cb78966185321eba432c8f7251a1284bc987bd0ac635fc4c795af0a761d94bd288650f565e2c30c808b0106313c0189661001d5e9694697930f7a263c3b2853b0ac656bc6bf88f709421864bc5808b01065dfabc5c5cb161a2c1455693e315922c1c1cd978aaf274a34bc995af0efe00b401785892dc65e8e3488fb500125122bd0c40707c15e4e9469499251a5e0c29d9793098e5e6c3d7579f8c925e76029800eaf371864bc285692f2a5e24bccc269007d5e5e21e8bd4af2b52dc3d757939afe1eb2bc8c31300bd5e3e08681172eff5dfc018578d83d246e2bc5c89d184231e2bc4c0312f0f020400757858d1256dc3485783931e1e2441387acaf031a345cb80552eff41ec00753ebacfe0d32756cead27d55dee1c0800f040600faaf6c43d15c902a6aaf80a92b6f05c4b3f528d91f64a32a98cb0d16e62e145c88af50f823eac6828faca23f447c44e976d14c651ee5109760a8d308241c4528da51a1b1447b821f094254c429d853f0a521d943bf947b18da56dc26395e92bda5decb24889d071651a453394d8ab6f12843628c6d1ac613546bf95e9005a1a44af6977b1f6a4f6444e8055071603daa3dc6c52efe131cbc095b72f0a2964a3d9696ab6f56dc58683a50b9556de75395b72f055e16bc28a592d2e299c0078fa306fe066c1a5861301163ed4aaf57858db21b7444a8847007e40540075783871622745308c8911aa0e94a0e5781894257a2bbfcd6309aa35fc348802d1f6a4f640b880092ee61bbc01e820d06fe5df61d29696aee7225432455318d8a12844c784d109a657a4016944b1f6a4f640b8805d2ee61d9cbbc86d9007e5df444a9530aee75dfcbb996970776299abbfc7891126396cb4b4c6d98da57b4bbd8fdf11395df6af6889b2ef7298c5308a2119125da4bb088d8aef35abc44d8a6314c2288464488d52b365a54bbbcf8d16c55dd621e8af4aee757a4bb98b0d15822bd4551843d0726447abb9c89b1fbe298c88f8a212ee35d84bb6cb0f087a2bdabb0d75f087a5d82946c8f72dc61d943bf96e30a7e14ec25093cd2eda0f9434a86132ede57b4bb89697251a0eec784c0fb14ce3c2407b528dabda3a9c946577189421a54bb784c70a5214ecb01864510fe025cbb8838b1fbe51a47fc5771913a298c5348a61144230545e88cb12dd6407cbaf576f96ee2e245ca9673175a2ebabb6d6e3279a131c52c9697189e0e941f2861306915d96636976b2eca287c6018c8917a226945348a7911362c345608af515460e4cbb1576b961e2e4457b8b4b154a0c0c21e889b1fbe2f4c6005765aeca2dcc7d78b84aecb226c7ef8a6314c232dc4d38c8917a25d92636cb9315f259cc5538c03072e31b2946cfdf1136298c5348a61144230546448bd119625bacbaf8303087a3eac80f89e70c464a32bb4cb0f16fe2e1c57b9767902a2efabb2d75f2ec65d86bb08b04aebf5d7c5765763860610f47668bbf23a2441466e840b1e622f82bb0cfaf16115d7e5788fdb1f595d76041800eaeb71a241f28d7eae1b2c1458493e30de61c4ab71c98f09a259b62ca8688abdb2c3457a843d2bd9578e0db8adcabbf1abc6b143e58d125bf41b9c03b1d490b1608e88df1ef5087e10f8595058a0f94b71849b2e1a369c1b984c50ede1d743bb95932bbe578c01588f90d855946b28880b100e2de2b28cb7b102a2e0aaf1c4370062044c3498b6b0d8a5b1446c4373858a5b8cb868da70932126c00683e5043e1a5421b84a12bc61abc1b996532bbe113401f966d2b262214af888810b8a59421b9c2c507ca5b8c10f95e3290a184c006877d082e0dcc1f981d92e970ef41a44373843e578ca4282c507ca0bcc1b98e5eac730fcc1b955e3858a5b8cb868da709360f9410f85950942135c3bd87810ed2577c34a84372b2623e4b1c96531d4e578c7cc8a2d2dd5577e7b488832bbd345668a800eadc70f941628bed1cbd5a2e84b913aaca30fc4349446d8e1e2dbc5b88fb716d90fce187974a87cb0b1410f8595086e0f9424d84992e1a369c236871d097e5a2c5f884232e5a00fcbad85e32ca211cc15583f32dc61a4ab28cf692ca15d6e47d968b87ca11b426282c52e1a369c24d821f0b2a10dc36181130d261b147b4968a91d71a4c0a086c288db0b141f2970d043e1a5425088eb08da1abcbacd65311b6) (ReplayFast.packedGroup 6 0x3e4446088c307c20f6c2c2843b121a433a8d0cbc72f7d09f61f282c5099613342fc871d043e557cb3f861911ee468443f888b111e22343c58667019a4dec7568b67113629a460a961b15d60e441e29387113629a460a97330942298c65b878b0e3a087c752803d04fa00c408e828305de002402082130502093415580110802586453988c321da1f4409a900884fb1c7409f813b04fa54de11c8484a34359fc44091a11d02017436d86df027e04ec333969f2a6e55ccbe6878b04970f14078824b09095f3647195deaf971eec8cf57c994d230546d857c389ca36c2be0cae31b0e2bbabdec3031bcd57ee5b18bdf16c10b161f282c52bf6237c5e397bd09921a3446e97a9af2a5ea4badc111001d57ee1f282c5178e5ef426487790a7e14ecbad9603094219ac44082f914b25f0436288e32f2a1eb43d7800f0d0e09640208057007e0c4c02d979300625f0cafd97c797222ce45a58add154a1794be2c06f13d957eeafd8b66af87060c07955fb824e57d47fc8a6314c2325c65b89a713ee5f0c0a7818327b63e24afd57c3824e10040a280f327b657ee1f083db14e6230c0ad81070b0a2cfc4ab95fb1f222432be0cbc7043e5efe4778841007d5ef6b7097bbaf6200fabadc77110525e5475942c587ca5d6c10f82c516ce226c5348c152f7621fc8d086df1d4a1a44740805d005a133c3bc800f062e5b32bddc3e5058a2d9c44d8a69182a5d6c440888f2f761de4b66427d9d4a00f4015811104fa069c7cd57bbadc24e1abadc75f11165b8426788810d2200b474042c587ca1dc4b7084cf0d121a4401682c4ae77237c44056038db6223434496032dc1590eb218ac8ad7754040dd569b93da04d469d56838606279aaefc03f10cb3f3c00743e587ca577c432803b0f7a3a94b33c563208d59660529168a9472d3459d8af923fa2a9a9edd6bb15c12196a5183e52bbe21949ed87832cb2131c8235659abbe35fcb9d8688a7b7528c1f295df10ca087c7ac965927b61e34b7e853b0a525a6c93386eea9470f94aef975b0d8a219410f84a129461e0c3c2853b0a5202a426a8d7f005a00bc348811d27b2002413f82c52cce3a9c7bd88972d06493cb2888d503be2a0c6f68cdf0e6a57bab33c6bf01fa4f6475386c50db25dcc01f88cf080211ec21582d52cce077cb2897bf11aa2a0c5408ded134e1cd47668b06a9470f94aef975b0d8a219410f84a12f765ef4467964f2abe100409f853b01fa3a043c6842b2626599cbdf8b0329463ee2bdfcaed15e2432457957bdaf760f94aef84d30eda233c215962caf7723cc1f257b987720d2abdbc11d296e171434757b586fe56d2bd9d7b10ac65e543d782692f115ec63d682cd0f655ebe1c8839d15195eae5828bbf15d90f9643283e511fd5e8e640880b15e63eac5854c81960e3eac5774be384d25eac00743e590ca0f9464093db0f062f8c29485392e8a5cec37097a3290a1a0401f97ad90823fcabd1c86507ca32049ed87830a7614a429c974517c61b84b9d84c70c325e8cbd4d7a900615eae0fb81a6af535e4c01f57a795da2b4c1c8832eaf47020401f88412f035e54007573b9ac613546bf802d005e5e8a5f1c86517c623faaf0c1c1034d4b8e34485690c325bf4bc08d958072213a5f1c86507ca32049ed8783279a131c29c85290a7e14ec10f84a12e264b8c34a86b10c265214b9d95e110fe223cbc98be302a25ea440197ab2f4e2dd45a58b7f15ee2b743788d9507224c0453491b9035206c460a81df03de1ccc8b48041001e09b40d357a7ae76226c5318cb72f4d5eae0e68c50af535cec3d7907b05360a6414b8213069a09341c5889d14c632dc5b497a7af4a3e0c7358b04af4b2c2c7158ad8af272104b4ec2690f5d592608b800eabc30bbc47788412e762204aa7977f2d3a003c52c805b00ba084c0bc8481049a06a444d8a63144232dcb2495e116ea1bc45bf5649ac922c147c18b70ac934c0438b86f12c915dfe17781a50382068c155847704995c963e59376a5c70f943468c8127b621943c1853b279a131c29f86192dfa5e0446e92e2ac931f2c5bd52e382da0594aa792e3210d4f6e3b68f592cb2263c26896e30f5a512c41e8171007d32061f28865043e12843c687850a525964b248613290a3204933d3db2dc932063c28c812b2e003c1898e5b0e7a1ebc14d9266adcb222c782564987ca21943c687850a7614a4b2c84c7094259249ed8c810c32553c041808b0e7a5dfa9edcf590dc2238c9308f950f5d3206b1585cb2c522c1455693e315924f6c38b839b190159261f2868d10ca1e343c2853b2cb2131c10f84a10c325bf4bc0805502da003c39e8839140a3e7cb24962b0b96298c9ed8b0527c6288438b569b9eb22244b6386dd007e40143d7875904d2427ab2ccf591ac613546bf802f0f661ef4a5b9448ab63594cad8547b975a4dda946d6531136298c5108cb72c3e1c3cb2c5273908a07fc3ac51a191de579c34448dbaca612845b3889b14c628845af8fad16c50f96432821f0942236c93991a109424a341f2955f2c9e1b140b8853b0c2213443c1802d1d024b6ca3d95e8abcb07341a355c795da085c579547bab4254c4af2947b113556be6829760a8f7298ca3d96e4ab4b0d24123834ca51b468425084d31afe1db434486c52b422d9c44d95c716c9468625091a124e71a542ca84d10eda)) (q (ReplayFast.packedGroup 6 0x23c02986450db21b74340803f2f62228cbf697ccab2f582cbf796de9e0b23cc1b8cf0507ca0dc4125875f1ada184c3b085950e3a5fca782cb67043e092c1b883e50ebe35b4782875b290a184c2ca86950e3a565cbf8c89b14c632dc5b497192f4a39245844f0591163c1441c8a6cab2f5bc4acb800e86e30dc4125859507ca1c74bf887710ee635b430997f2a9b35bc4a6c8c50afeb22543cc57f3aed258b2bf8c37111fd5fbebb480612fdb226c5318a61192e32243058b3b16622cd48248ae4aed34a6c6284c8796322cfc5b08b63156e2b4437c8c8686e32d9c47b824b07ca0dc426586130b2a5da43c557eb911a5c4c77397e78b861422bb4c6952e2e5c8e44d8a63196e5bd65b496039bd2230a1b8c5950d2a1c7425086c306e2580c5c88b37169237744f78a772e465b62b01c6952dbe226cb598a63196e38acb918ad0941302d401f468b998e2b82125c3e504961a2c467960314121d6c3b0904708561624b1496a50b965f54be98aad1592201c1cd8db71cdd28265b3824b2c060f9434588cf1412133464e4a0994125b84267802d11f610ac23b847d2dea594444d8a61191236dc46a56f588022c4459d8adf2dea0bf460f86912f0a1a243de8aa727b24dec07a97398c6a2202b01d6030d16233c823842d0b1251243d687b3034a5c72b50c8930f31580e1f2824b0d16233c50496030ee63acc2669046ac07233c50488fb0f15525e81987369413132464e468b84960f9438e94972e72580c3b8875b0ee61a2c5048b6b2d425efab60d6eb1bde5da2b50d6c12d422d82b60c5cb2f9a57d2b50d6c116d640c440a84cd2a863f7c44d8e6f14d21b1460a96a11b86314c62884d924ae1912b60d7cf2d82226c5348c1516c240c4b008dbcafb7028480f4a098d160f94b0187730eb61dc4a4b824b16d62824bdfcb0d170a2b045be8af5102a3a2c640cdef177d28265b58a090d8a5f6a504d7bf160e2bbc55d8c81087a0e5450457bfa062590e40a8e10a0632c2455e964315e136fe5888b8917022b1457c909d060607a437c8dbf12b11a2e12583e52c061dccb16824b07ca525cb9c97bf043e1c74b0187710eb61dcc34584cd2c151a2e34586c52fce172cb528b0d16122ab45838ac9073640c2bf3c3a520530c3444a902927191a2e267802d2dc22254345868f27b23a0432583890a1200f410657bf84960f94b0187730e3a5f9c26697be990f0e6c2728c86afd30e0406e8388990720546418d1eafcf092c1f296030eb61dc4a4b96e116d636dc739d7e52bde226c5c28b23166e39cc5a457e594c23224bf1d0ab11a941a62e0850898ef31dc83457e18f762162befcc4f26e55a8643f83112d415f763629735979a3ee67dc973516115f6eb708688aeeb4f64346563d961a5dd4b1e57d980c20342bebcb091b7a2c1abeacb0b00ce2b62be9cb0900ce2b5abe8c059001d50b6a168ad8af9f2e045628af903d25f1abe6cc8319615f1e5c98b891702226c37c8a691b7f30546df5739a92e5ce28ded65104fa226c5348a61182a32245df8b0915f62c1c8de8b0aaf3705d4bcd57b382da192ab60cb0d2eea5b02bd1d6f517255e6e0b6868ea13b427459d5799af462352b9cc03b1d4a1ef2b9acdd91615525e12583e50e3a580c3b997b3099a485cb9c94970f5e5e54bcc868d242e1bbca4b87af2f3618d4b9a4937926e24d2b9cd7c707ca5ecc266824b2c061d6c3b988632f1e1a3436e9738af335d6cbcc8fd4af8f0f94bd984cd0496580c3b9871d2f7f582cb1657b790c65e3abd9c3e52c061dc4b708fa4af2f04ec7405763810e186290bc569242d5b46134966f85ca0aaab21c303072a5e5a943d4b7250d48562b49214ac330c341d38346ac07092c47f539b96065d8c5754eb3adc2133c75987ad0f665ec401680092f6e00ec427537b827e3a02964c68d2cde1912943c7af24725b42125c8f3049546f67bb8afea3431a3434886df1d49433e1ed815b020d3e565b08d1f1631330e5a18ddf153929565a28ddf153d0a3e42d828f10ad24565968b3f15a2330c54c426387c20f7415b826291d30434018424b84961b8448a91bd0d1a1624bc788dd04961b843468117001e061c08691bd0b1200c410f83e511d22454bc787ab02da059407e96e50f1e1c7438288812a9e0be452c8a5509961e2c10a82f9030e0a0c17782ab08022d9c44d8a63134e2c0c1f083dd056e098c4be8967037a4a1a52ac58900620a0c34680fd09425b84b0180930a7614fc3bc80f32f8e2d9cafa8ff914c632dc4d38a551bd32b442038b0294ab590c1f083dd14e6230c15b82630b0a25fc49686a316592456370803b273523a6370803b237a1a342c48ea510525e3a162c03f02225e4c018427d95c62bcc5778af125fe2b9a125c3e5058a132c266871d04fa2f1c47b891510fe222c446878b049600fc42097932f660ba43d780310c323e540888a548497087c1f282c5099609f447b8915111e2234445878b178e032c125868d11d25e02125d67f023a186409f813b0496199a52ac6671bd24b2402f491591ee0b1413e8bc707ca132c266871d043e1284335888105f2468436d88e32d3e5e543d687af24ce1a1c12c878b14aa003c0208057007e3e5430c97930582199c01883c5024e060c126814f00221004b0c90cf17222dfc5a589151649433e5b3889b14c632dc4d38aeb1606) (q (ReplayFast.packedGroup 6 0x4684089831b0b12565ac0ad6ef0495602682f95c4b00b00fcbc1c11907fd5c763b287672f055a3621188cea29b0c74440486590ca092c10f914d06365c747f4514d8496087c8a695c50b121a1cb46887f2ffb0fe41ff829b083200c2b46cbeb11015716976800ea29b5c1c125486584960f94bfe98090eca1d9c4c784d12abe4bb401781dd001e0c6c43288cf11020fb4ae24865affa092cc0487652dc6263c3de83e50ece4bb4432800f09a200bc0ee831b300a1b642ce81870d8a15cc25095e92d1a4e7c449911715ae2bc45c39811088a110c207840d17c1445ec098b4915b62bd45c88b7305f6111422187c10de645345d885f1222d604e44d8a6314422d7cad4d5a91f5a1f04af15811970a2dbc56b8abd15e206dc93148658eca263c976888b178a20bc36d969f10ca51d2c07d5c111fd60366ec880714f9602e2e085c50eb16026bfe824b2b631284ad8580786366012ad8d5c12b616016b2f8205007d5ff6125871d2ffa557c266811b022600c4c01d43511021d14007980184d6069abfec75f04961d6cb7092ed0d125ff43628b6b16ce226c5308c8916c637645b257fda86a2fdabfdc2fb15e6395c5554e3d8f7638f479057f984660b52af1d5e31585430e17d90c2ab572dd45618add2b562e1aad8d5b116bd5fbe51a879cadab2d9c5b18b3f16ca2d8497f8b18ab2f00c4783c417293d28a61358030929f09dc1ff43e58496087c18783e5129e16543099485257a3c1cb7d494f929e092c1878e5e929f092c1f2894f0a761844514898f061e320c3338faf861e1054ac54a298e3a1334b7d494f84964d841f2821f0942186496c80610116020cb6a97ef2ff25b8c7eb97fb0ece5e0c3b3830f17ee592c9838415245e0e2c069cfaf15822e445918b7316922e1457a8aa300261bcc3e080a10e1e034c4a78a289f5f226c5318a211f5e2b0c5a58b2515ee565c5524fafaebe5ff47d797ff95362c6c55c959716815ff658f8b45153e565c55e57fb84964d84b6a830f2e715fe618797f8afdf0c3c3ad973997ee23fab6ac24b07ca087c96c86190116020cb6a97390b12512c77284c70f125fbc20a8d18ae730c3cb9c56d5afde0c3c38e84cd1faa4af4b6a57ef861e5fbc3c197f9898e5ce2bf7c30f099a5ce695e80312dab4b8c1fb5597814233821f2c24b061e087c1f285951ac64af438e83f71c3a0d3408d959699075ce4344477b869a03bc1a344d397222e545bf8b4b170e2c9444d86f919050f96125821f0ef64bb4b6a84d5005a134c0078415061e0fdc0ce83e4a4cf32dcb3b44d3adaa134c12593612fde1d9493388feab6356c4bf9c6f316c5499eb6a84d32fde1d94125936106f2087c93388daafdf5b5412584d3043e1decbf9877f2fdd5fde7c68bad1b655fbe97684d5005e00b4bf795d8afeb2d7c9808b66afe75b5426a802d0496087c3bd92ed0f0a003c0e192ed2bb15fbe18781d7033a46babf6d34f17c15b56125871d1ee61c74125821f0ef64bb4b6a875f2fd9597eb2f803eadab1c74125821f0ef64bb4b6a87712fdb133c01695d9861e1054aec56d58496087c3bd92ed2daa3bac3c5579fa582003ab86c7ad2f62213a13ec27d15e95b5638e830f09924af4b7d83f71c3a565e5cb92e384d6003a3bdc30f0b1235fc95e871d07ee3874b7d811b172e09ac7cd424b849623e4656824b0ef64b8c3b49596ab733ee499eca8315023a4465b9677267a56e2971c24b11fa4b8a375c03d0dd54b8e125877b195a4b8cacb56b581b21212ae8cb6b16d257446935597931e565c268563daf0a1862971ccad2c7a092c3c096330ef6131c1258781195a0ef46278a6725c6184cb5a9484a5c71dec29d86192d221dec263824b0a7618640458031010614a4656963d25c65b544438f9f2f3d5b560078fa720f559ce7dc97d315063a44b868fad00ce2b4a9b2c20907013c165bb8b11172a2e3c5628adf26ca2be23bdccad2c7a092c269877b0f021da4b19824b195a134c3b487810ef613546b1963d043e1284017802d1afe40a41de8b6b06e259cc782564d95da10f4b2656738802387cb2996c12ca2230453b8a711d2237b4644975f177e32c2814c3bd1afe12846608889061a4504bcd81df26765b5481483470d8a3e9c20087ad16d2573cb3b8a7714e23a4464490cb2ce5388e7118e409be73ab4581806715b22b545548a8b158e07a44058393087a37cc5df4cad849658f46569630af9b2aa46fa8ac6aed30f2407c5691af0a557c75290af807659fa656ccad099a092c38e83bd189e3ace94d83469c3f5ec490b8e1e995b092c3ba875d0ede1c74b1e90af1ada3acc6564dbf887a2baa656c02d0eea5b846b687770eba1dbc1b88cad0eea5b841b8871d077a5e141a54cad9102221c4448cad1b7d565e2ca9596ac7b23d412553e5a7ca2b229b2c7cb26c9565ebc288b10c314a2e5d6870e9e0b5e141a4468b949a21621f2c34d068e0f0c04743718d221ef4740424b87ca1c74125928b06e21abc6b685290ebe1de43b88f050d1658a45c58b9316fa202c3578b3715822c345f885950d2a1284218960b15ea58f40f4843d06062efcb688a832e8227bc4cc8363012e37743228b488d171abc34a84a12b2e5c2cb5297d52d22172c5568b07101634ec43b97f50d15565e35a8bf10d5e165434a84a10862582cacb929b2ed20d1c030838b0776) (ReplayFast.packedGroup 6 0xfac1f982ab058e0b0c85a57bb9f5a418c55e577d8e3a130cbbcd4af065600c2bb8c3151cbd5c1e47e80d2a9af2c6c5978b4129ae2db2b43cc4f06da0d341a3810d0776023a069c3e50936034c34453eb85ea0eb4242436da4e24faa069c3e50936002c069836d0d221ef4b435531880259da613d5311136298c5308a2119125dc446c48db894257a4362977886db034c1f2849b043e0fb41b6970709361ef436f803f0db6003400586911f6a00ac13f813b24e21b14bbe88db0932003400584bf098a1e2c5b3889b14c22f444fb8c26aefb238ca4d4c27911621143ac888103be0b0c10482f9063e12141dd838b167e5df42f28c26aefb2b946d18a92ae0f23dc1b6c8ff0942087c1f280d309361ef41f68691001649c47da813b06da31b288fc893220d31b6362922f14ea1d943bf978b074a0eec6364a75a45e0e2cb8387672bd2447c5868b91170a2dcc56095310f820e947d68a7515b5447eaf4838b2efa447ab83c78905ea12141c583ad2bd2447ca98436d86da23faa4dc2e9090a08f416a436d898a12fc006800b09361a447da802b04fe04ec3de92710eb6526c01f83658ee61d6c176848510c60b54107836d06ca2202b47cacd036e2ac29c3cb8516e62e2c3dc9386a94f233c26094a681a7034c20d88cf01a70f9424d83ed0d22044c3de80d30dbe1b6c01f968f2e0e236abd1c78d2eef222c939570791ee034ab6ac0a126a556a6ad494caad1f126438e84bf098600c4133968f2daa2fdc445884507d61d6416182aaad1f099c38e82e70556237caeec3eb1101034e06988feabb74af41fb55a987e60fda9c3cb8516e62e2c8628fac9e0f105c195c2672cdd034e1f2849b07da1ef4348832b01a6105424d869107d610043b3875b0f7a1284aee93071102604444886ef16be1674783968e81a70cac3b387650eb6044c006800b043e445c18783f701a600bc26081d72bb1034e18784a10062135c14c8267068e00fc98396fb07161b64030808901a5445e2508b671136298c5108b5f2b522d8a195c113222e4e1c20a84a10802576ca5784bb098256c4195565f83fa0b529c3c4c3295d445e10f84a1222e4e1caf4830f07ee096488b8ea70942597c5c88b8516fa2dcc7c687c1102a287c519879cacbf1b14af9d7e511354e1e88b887310c6087c25093870efe56c401f95c90062130419595e8a83b17946c3432b8d8a2cb4377932d16ce3a9caf9832b2eae2b441c883291baa2b8a195cea7113a39bc531959b283a288464b87130e1e0cacb4a88bd0c1557ce85595f307222bc457b97f715d957ce5698add2fee2b5aae4c2672ff20aaaad8c4a12cbd4e1e88b8ea70d8a56c2943c1b71581445e38e84bf098a130ca4d8031007e099ca654f07b026445c3798adb03625fd21f6c7bd242e5eea1f2c3e504963c1c94395c90d121a34470981b184a3a941f68c37054a00f4af996e30f024e1aaf9c777270d572612583e5250e3c1c82f869107d6397aae2cea72bb6594446a949f95062a047488cb72cee59e29c3d5932b914a1e78383e50496087c94388e130360c6ca4f5287b01246ce18d8e5e9e0f092c78391b318121a2434694c7184a04641528569250e003a8d9cf07043e092c8d995c504961624a574f078496087c77d8f072e0d3f561fa87b29e0f087c1258efb2be65712716c7b310cb0fd444043e587ca092c10f8f0723663f54432938707ca3c1c90b97771c5a5c32bbbc3e5043e092c78391b32be54e1e9c3821f04960f947838fd523674b04343894e9fab3f542c491b2a70f0f94125821f270e3bee18d8efaa70f3c1c1f2824b043e4e1caf9c68717d60fe2a4acbed07f14e1e3de9494a3673f543438beb07fe46cc1378175001e00c40a4805ea3673f5434383ff04ea57ca7eac69107da1eca4a7c31b129d3c1e12583e5298e09bc604821f1e0e50d41fb4f0787ca092c20b94c687cb46cc47d83e4990707dc16a43e584964e1c82f87bd236621947ea98150636320c10f84a107ca1dfc78383f704e200fcb2fc6d927e357a4269965f170a2c8c9f88b72acbf226c5318a6914423054bbb95f89e0f46cc1f28c830efe3f54125938720be1a443de8865302a087c250840107da0bd4783965f0db200fc0fb886305a9597eaed84d31136298c5348cb7182a2304af5d5f90f822d8aaedcb7717125fdc5ca43e59faa320c1f293870d8a219475395b1abb652cebf295a6a70f092cc0a831b043e52ca8d9c24b190656c284bd65111a93f5647b824b23420464c0a831b1906087cbd186df007e09c48d988da9e0f2e145c897f716e5320e432871d302a425c3b993870ee2092c18d888107ca087cbd1905f0d221ef4783811320be3f54362831b2936597c0ef8f1119062e14af58b92a9371b1436c8e739ce62daa641cf190d8a008418d83ed034e077c641932d1ce65f1a641c4010d8a0c6c44b949b1906190423e847701f2605c855d0ab1cdd605e56f8af916762a9c17d8c1eaf470c6ca59cf0730354e1e125831b1102237c18d868930363a94135803d2bf9425e125981510ca087c9c3831b11021c74c0b87793032606c362905f0d221ef40898031099a425cb2f86d91ce65e8a84bd4b303ee425c44b581b8d121a342c481130061606618d8f06b02f0c6c3c584c93032417cc0b8690b0330c6c34698178226565a9c3c24b302a0c6c440821f270e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c34186810d8a165410f84a106ca308c36d86d90dba22cc64687750f021da401f970d123223e43618b6b0056052c0a693c52c660eac7ce4919923229d45f8491992321b0a646c8b318461b7436c86db05ce034c2ca821f09ae1c7401f88f90d86052c0a68919191a58c248cc14d028e4a1416091169167034c341821f290a22cc25e89189167034c35794850d6218341738c230db6221c1b286830d02165434a821f09423e6449d84d1303a1924005800d11025ec4739876b18da22cc9f882e518da1b14bb78d070802313c18f91071006172cbe988d5160a1bcca4f4cff957e2e345b88b0b15b22a840db839919fd341eb2986c5090a0aac7eb81a90172341cbb688bf175a5d82739cb6b1d4e1b147394f9981a6521417388870d06087c44084c52b5e092a317cd2109ca18ba611cc2311ea0b9a611cc2311f20b9a611c36505ce034c3628595043e308c3758f9909aa135c361800d0f021da40158fa72e8209ec942933c9f331bac0698595184624ec1b282e7290a42ac0068f99110a1dac90a98152be25fdc939ce652c594856069948521560b9c10f8bdd242a0a6c14b86ef02d6445e45984849f33034ca428c2306ca1b1434a8fa71f322da45b58b632ca24fdc5af50ab81a61a0c10f89189f33034c3408bab0f6209bc1254e73a12e3e645404c2386ca0b9c06986810d8a165410f875d0eee1dd47d386eb0f5a308c26798132679308e0698683043e1314a428919a052092a1b2c8fd05cf56e417386db043e034c341836517e2535cabf8a751232126436285950942308c7398891215639cc362889b14c629845108c892c6e3ee446a8803220d39ce3628e73113642ae9c38b929ce7298c5308a211912425cb1b4c2389321c74611876118da58b48b3966e98db0b34164925c9847308c5b34c2781d21212611c89b14c2322484b8b6a85cf034c173869509422d9c5969321167d29d62118c22923323ec1b248db861a5af21b2c2e72b72034c34a84a106ca14fc36d88fe8a7f2d9cb598b651136298c65b8e4116c50d96069859505ce1b0c0a68147029656e4a6b849900161a0c3628695043e128446d86db0dba0d9426b976f0a7614fc3b2877f18da1a541e790391c3a0fe432483150186246407d838b14ea2e145be8b73102a4fda53ad5f51cde298cafb959a86cb236cadc94d72afe034c2ca82e70d8605340a3802b001a1a0c10f87730eb629d413f836494eb1b6c36283fb265a0b04242838b14ea2e145c98af516fa575c5604a758d8a42ac5b548db81a6165417395b929ae1b1434a88f709422dacb8288db09ae2d7cb8d87651f1a5f94aff48db897e1d6c73942e7ab72535c24c80d30d2a128426284bd0d5e0b9c3c1878d0d8a56841b3d77728e90b9e88b80d30d5e5214358860d29ae12f426295b909321b142ca821f0942236cb8986dd2afe0b9c1b38a7506eb225473243678d8a128453a88952ee602e4440836706ea007c7eb97312f16093415293ea94eb309caf448dbab72034c357911729ae1ac42ca821f11ee12f42628499001a1b1425088db0ece5a5c6278a7502d63f5c377958b007a171443f830d23a9445e06986af29ae131425e95b909321a0c2ca8695043e128481c91170f061e3436295a124e651d2ad0d6532bd256847269386a22f087c0698683290a165488b957f2a27099c9f8d4af07f5445e47b94d7043e034c341948522b60c542ca90390d5e12f426295b909320034250911700724fc43b387890416544a88bc6ef01a61abc10f8683290a456c18794d7097a1314adc95b10ece445aadcd4d701a61a042508bab242a5ec4401957f007e56e4ae2562faea22e4aae2c6e10d8a1a545b588d52e022a0aadcc0d30d025ec490a803f0dc21abc47f80d30d023e92ad9c8d51725535e069821f29ae092aad7cf0517d5535e2ca8683207239d2814cf0517d6456a782c31b04d60ffa1f2d7c91135034e1f2800b0936034c8148f050d114fb63c3962d198257c29a0c65d25b140a646786910f7a397c1f592709e0b034c47a96632e0e1b141f2849b07da034c24c800d0016087c2509341007a00e4b2786ef110e535c782853b0f021da43248b6b278a02e4b19830d076240a4015808f14bd4f16b2a93ed2d813c1644384a109ae00b41b88f050ed64f145b58b692b664fb6ad790969e0b221c3c38b6b16d2594c9f68f05077a56e2a6bc49b0e3a130cb1883bd189e59aa782d6532ce63c129a0c6c509426054b27957f30422da499e87810ed62dac7539651212e349cae28b0316c656cc54083d107a628d461e94d6a67b60845b4800d00166024444933d0ed208349a0962ea67b12845b4965309ae2dacb16802d005e0c341d581d72d7a4cf420088c114ee3a445b18dd91f5a2dc2abfc6d92afd608600687770eba0834c049631303f22249a0564f898a593ac0ec6dd2d1560562e2884cac9f22c4b2753c5876a4f12c09c77730255fde24c800d0942131425e95932fed598e06988f507ca126c34881130f7a5c1c36283ed01a61284c0a803d2efa1bbcb29981d0ed62dac7538b6521962a0cb318b5eb03b221cbbe9653094222041878b6b16ca2d7cbdd8a1f1912605e6ec8b62b02b1b14250803f0b8a1b64c0987810eee1dacae85813ab26602624c800d2be25fe65b596c5212d5fdeaf895d0af775eec7d68ad6afeb099c3c388851102) (ReplayFast.packedGroup 6 0x4844a1880d30b2a1a5419580f304965164005800d007e0a04349810d02da00c423f84bd11021e341779251063e073462782aa88ff128429f432b843e0a841b280932dca222c47795e710861cfc908943101a61a5425080f304965164262853e81e700fc08c869281270a8406980f30d5e165423f84d70eda1d9429d80930496126435a836509361a4c9ec800b023a14e40b28bf10d2a087c250959d2e162eac5ee91670e7a0a5c14c88ed065511fe06980f30d5e0a84049824b09321ad41b2849b0d264f64005811d0a72059401c803b001a2fc42ca8695043e128438e875b0ec25c2c7ba91672d0e21fcaa5884d17ba0a5c195c48507162d9c43e962e8127034c07986af17e20a841b285950d2a1284049893b1afe135cba9853b0eca5b1cace409381a603cc5f8842305061abc35a82a106ca165434a84a10e3a1d6c3af8761260e178cb7084cf0d26002c24c977d2bb2046401f80930b3a171c401873d11020be41fa82ab08fe0cacab994dd16ce57d45318c9712290cae30f864b012e2d9c5b595f51ff2298c5308bd11912325c46a88d702c62cb43058b1915d62b448948071142503ce150836501a6087c814832b049603ccb8e88fe81e7165449d849b0d2605049ec800b023a14e40b280fd0d2a1284475860d0c2612f4af497590ece0084b4b80f3189e48bc1c583a516ce2d7c44e97652ed6298c3ea891091d7128426b87652b390cae0698365043e23aca428d0711d6034c81494850d2a128419597532eb10cae47583650d26046415080d30b2a40a449d821f290a184c7cc87650ece5b8c00681d9295e0cac01f8831220d23ae81488eaa4df594c726502986ca034c10f9029290a13141258d0701a640a415084c50496521438e83650d26046cc01502985421d7c971487dadbe22745308c8917a234f4573932115c914e64488ca6854349bc47c926f11e60a8429c8d7f01a6165426a836524de1a4c35a800b09ae14ec49d8695094240a4b94811d007621f4b86959c90fb0a8429c8d7f01a6165426a836524de1a4c00586b52052047401c893b09ae14ecb948bf10d2a3e9426b877f09aa00342508ea705025c6c43e9167299606a4389941e90fb5c2443e5029854214e46bf80d30b2a0d94937869317e259c449d821f08465d4c08c90290f0a1afc2e3803f05c65722814c2a10a7235fc069859506ca49bc349811917e2108c26b96711276087c3bf8863205256a2937c2a10a7223ae1b293cc8a7323ac47c8538995b221c32545398a7223cc47545398a7232b400580d311d61ad424d83650d26047401c803b17e212fc006871d0b2a49ba9c3d1672d7949be47d8c9d0f165c34177926e91d714e4656849b05420d94069859511d545665598b43168a2b9c0f496108a730a841b280d30b2a14e48ac87752dc223c447551598a7223cc29c915905420d940698595043e12849c3853b0a525c4c9e286c302264a1481c940d11dd4f1634a853ea70f0a84971c36501a61654b7088eaa42b2cb455b8b632cf62baa29cd1590e3a0a841b280d30b2a087c90a8bf10d6a5de49e285290a7212fc61186bf270e12fc71f92e2a78b5b8426785e32ea6126435f86930b8e55f290ac36501a6165410f92150062044c0a683f906360c74a8253878b8e341e3428d06a5c700fc08c8f05001d485615080d30b2a4f728acc71d05420d9406985950ee25b8426784990d26050408c803122b2108c43888632052532a8acc2a101a616543b896e106ca23aa7cecab103d22b9248cd6110e72139458f42a1923223d41504d27839a0d2a150c91906ca034c2ca92e3127644ec90a86af0d621a5425082a10496002c24d84bd0d26047401d970d1d4e2da46938a2316bd0a8648c836501a61654971893b2276485435794850c26087c25083cf1f323e7435f95d11a0e14e425e878102361a1408c800f0b8e0c6c135803f22b20fdc10182a105a93e76a428f9d04de2f72971c91901a64854a4286b106ca165410f871d0eea13142f1824b1846341c08d868502324cf4bbc92e2a67b221c9cf800ea5c71afc2859492a42b23f448c4f99adf60c3c14c95da9ce71bc468f491981a652141b28595043e24647398783097a092c683811b001e0c6c7cc510790e2171a48cc91901a61abca42860d06ca165434a821f09961314bf5824b1ce6441c5b48d072e92046c44d8a63196e003c18d826b1c520fda883d48504de5d4c34293f09ce723dc48cc0d30d5e1a5410f84a1123239cc3c184bd04963e74ba150ab83ee57827cecc23290939ce069948506ca087c262824b30325bb46834c2398465d4a48cc0d3290a1ac430683650b2a087c48c8e731276190c43f8f9d09361a4cb948119295e0fdc43888632053099ca494f9d92320d94069860d0b2a39cc49d864310fe521410f824b2072046c0078f9984d652bc1fb4e739232034ca42860d06ca165410f871d099613141258e730d26046c007826b14e939ce34293332072190a683c6931e0a456c18e8f9a9233034c35789190d2a1284683849b097a3e94bb784d32d5e226c5318a69196e3054af588be9a0f034ca428595043e092ca578bed07f20fdc08d92e2991b52bc1378efb03b229d248cc0d3290a165410f871d098a092c48c8a7498471a148144a7585e652bc1554919898a52142ca826b1cea5bb481c48b38eba1da426b436585ce)) (q (ReplayFast.packedGroup 6 0x403a353c89b0ee21dcc5348c150d4e2aec55e8aaf102a34841ba8ab28d4f1dc43b9885316c243a45308c8914d230544ea8a63134e32dc382866b2ba22c7c1ba8b4509ca48dc47686d31da6230c460858512322084469890f13ca283452092250fb2146c01191050d4e21e418584a5292d246658f83a512313b4e58f8a6912ea0c34200840908160e941a381a903a6246441080371762261449382df0ae63f64a688a9e923329844fb8c8914d2305446b89191db210dc76955d18cd6205437c8dc31b7a48ac40c88d50b561104ae8862109ce41641859032aba3110436a50e994d2305457d8b0716122054690837515fd3e76bdf8f9d113540c6556839515c13e765318a6914c230546448bd1196243a47ce8aef06060e5421e835b14c23224a3590e89f3b40c474588151b8636f49158ae31a42138c26f844115ce40cc18590590bd601240278f9d19c254f454654038e320a82874cabb157a5d9c5554aa9978a1dcc3b896a52c5658a4a01889b1552172c5308c8914d230545318cb719be2bec5838aad16125f5c1cd881521d2370c7378d2109b216ac26f86c502c62bfc81988950602192c82c8097017201246708a8e955357d45348a61182a322465895d115ae2b545638e8b15515746ae89175157557468188815177e45d455555c595762b548ba8b06ab7352bc48855b187fa56be97e9434ab43594446b550b882e4d8614e83f6984716643444bc591fe21a41a04911862a542a41bd4850d191afe41b82ed05a910964888bc487e30fc42b286928683024c1a086bf0e4e4d84ad0950518462fc488984250062158c976979e98470a94b818c23222556863b98863142a1eba9c8c5510f451afe1a080930e4e1afc0e793908d7f0d0404987272b421e2c35f81c927232fc4ae046bf8e4e4d8435f8a1503aa0a9497e8bb9272256a62279656ab4323ec1a0558f99122d849158b62a5fb0c7497e5361a6c2074c5f8539183aa0a9414f8a1507ee0cac18a8119272154162b5849f0f5a170cb8654dda58209dc0d385690f5e0b4442754d79a6a235aa59d4850c39527e27a849ea83f1a3434481130abe00c2a06c1f7007d0d061a088fea7e72e1c7068b8ca7db1a542a88688a7bb046c604915b07f21a4ca42814d0b161b0a9e2d48524eb187493a8614a723083c16a803e97732ee400752e381261c9a53fccb71e410d9620b8f1130010cae50a832b03a90d06971836523321dcc0498a7f061e1c9c0e5820d272205dc0ba86dd19ca0d04bda53998776534253fd199126e29fc5ee87b30d0e00fc0bb894f17d60ffa971c365233224dc3b98093007e04649cc830f0e4e074c0e5868d0d262204a4285630ad640e4361800f02e64b8a9ccc937233200fc3938119142a2f743d993990ac6531c50a939903aa00c418d814d07f94e6615281c917d60ff29c8d199126e00fa971c14b00bd48d694286c2a33320b48cc4d83a7e60752643d3330c9524de2b4882b0f590d961b28b6a91db226c5348a61182a32244fb88d511b2343c40a8b1f168a2af426d84e51d9248d46c3447f881a360a1b2c3650d8a52ca1b2c7710ee6024c23f88ed17262e5444d8a63196e24dcbe797c703be0d9430a861d0cce03bca93844b06fd0d9618a8695290a230c2008365110124de5c08ac517121be45c9889b14d2305440c8a6117a2298c59385f90cd6187c9968af903d236c427184df126e54f45538c1118dd24de5c08ac515f207a45c9839515be58ec17d935320b2057c027893691db11fc3b88773012623b4643922fa45e494630a861d0112199a91ac15f10ee17c4a4b4763861e002408d8c0901061d8c35681d32df548bea42921183a61c9a476cb670ee62d8499688eca1c7456ca4250299262260416f447f8ee21dcc23f90e3242240a4be75211882a0c3c22583a525a62f0c1fb8d1b069248bc08d81d30396023c06c827b220f0b241bf50e396d6321e5b08c8716cd39c640a8e70990f2d8c40a8c8688ff1dcc23f837516d640a65b388ed16c1341e2af800e91db23b444d447f88fe2daa0d6c1ad05fe078c0cc447f96ce1dc43b9809308fe1a249998d07112a585491a864a9a0f226c5348c150ee621f2488c565001d21f64758b608a73159401f447f913629a460a8a63196e1a5443e8a1312222da4461840108960c541fc83f702361a1429c82711e224e441c48669012e11fc321453984f60b2400783892a6a127c04b847f89b211fc6e18538942700bc9ee491196c257d4476ca69182a23ae55b8b631d162baa43ec87f112a1c9cafa8a1514c629a465b8c152dd6230c20083f7086e563a3b1c6930b164af439ece1d07fa0b2c13d45398a722b5223fcb1f157a2ccc56b847f153d14e655d8b1d16622a7423fc06f19c10d9643f88970e4e112c0e9939886570a941fd421f96fa370c5c240d3877a297a049c09311ea0a84049876901a6165445986b10eba263c1b2869306564f64268800b023a059401c803b001a24eca42821f08fe2f7414d8297222d11fe3b1876b0ed21d7442693ec86570a84049888501a61654459875d0ed222044c783650d26134400686af290a184c49d876b0ec61a5410f84a11c5a564cbfa8f9907e60fac1fa96532be20aac40182d7049622fc5c38b750de6438a125ca771d225eec5af4093812623cc10f82a106ca024cb72888b11de579c3a088430e7e) (ReplayFast.packedGroup 6 0x4d3c65b8c9711a6058c39985ab2c6757c436a562f8ac6166aaffc583117d4c7e207931e9bff12846ff82a0a6c70a649b155f7a0f252342f2815f009a18a41aa803722d226dc184844687b30f645b155f18da62ec481289268c4f07a431350258d4646a446141e3800a078c2758736896b12d43ea870e8c4f1cdc1b0862702c21b521eccb6102b21e2440a95eb07b257c4708448b91aa2a0451a8cb715063a449fb92fb1f1a36cc61a8581052204dc2d29025091557c647d8ac3113645165318a6914c2288465b8c1519124bec7c68baf1b66370c9a7914524550f66b218d491d4e144444d8a6914c230546448dbd07b2370a99fcd49185f288465b933e87b348ac40a81630b5628d40f481e7006e24d44db89cb088e124c1ec89e6892716ac310849287b30c2c1ec9033092230baaf5c15916bd41de6e185ab1b7a22745318a611442338c64488491b5648ac0b182bb227a00dc5d8907700e226dc929844721460bec4f355e982c61b52aedc1b725f5576655c8df515d952ee51a8cb7175e4fb461a4a7f950252ec53f55d789ea003aae8d3772c35538ea838382a59300bca714d97960e2054584415982b22daa1a0c0830c3906ae6cb92c882b3500c0ac81ab0fc61c9c1a095d1038a073ca248bf12ccd5746a01815903561f8c39383412c5a10ac964c1d317e2444a6cbc2a50fc6072c8b38563289106ae5b381ab02b2365c18683a508560d1c38d922383a62fc44674d978356488c1a0815925922f34b2895a1212e10dc3628d970f6e23243448551113651565318a3516c61e6c37c8b609b2f500c6cb88cf085e51541198726a8ab5dd492752c9868258b20d5cb6724460d040ac940303564b24a2a8cbb0fe61ad4b8b813d2fba1a32a2ac1d10e4d4b260d5922306820564a0192c90f6e32ec38d86b508665154b288bc5113a322c91b5455871632947ef5237aca23ee45df86c515de2bc437c945514c628d491b8688a5934b24a59c42b119d4b269088bf0a37b326c7dc41aba4460d040ac940303561de496487b719761fcc3fa86b5193a2f34b288fb92b421b1421b9497237a187409e8836a37b59448de889b14d21a343448a5102764ccc42c82d7090a0f14334974ca92f2c2c5df8af2a593056491183410356500c6cb88cf08fa10bc23b97dd119e1a343bc940327b24b2430a861d210e19448de52c98ef2500c78c91bd0d124ccc964866901e209243934d9797e2073c39341abaca257d45e28a61191206aa1a0c159068232ec35a811324461f8c6cb8b66a46f15443cd4d97979a365c84b522594722a12911c8fb02b145d66a28a36a2e31a8c3508924a29315aca82930921d31a4c0a09172a0e732dc51a88ed1e4140c632d8b9a9fcb07448a587269f3b02c40074ed98e364522769c71b0fca45cc6278ca5810a0d3a608c6fb0e652f5698685ab149e37b46e14bc5960e2ab4584960515c125be32585310c8d24666718cb726ee31743db8c108d4f298c65b8cdf080e4ddc3db86a686b313941ac8ed889bb2e5c30e415982b223fa1b7c837290a24ca0accbc528061dcc3b881590fba0dbc5c08b9316222b1459384dd0e4e06a40e981cb2892158c2b580312536003c559811100fe2cec440805f012e24641ba8b4d09ca378248cc09717262e0457c8897060607a41ca80b312de004c55344dd972a1dcc5c987dd28062b1456f8b11080e0bf4393839b035232921b7c1590fba1dc43b98bc52806137439381a903a6072ca2485630ad600c448c8ac116462c340078313022201fc440805f06de025c5be8af5112e0c0c0f480b31546004c1c9896e9233500c26e81590fba1c9c0e98bc503961dc43b9891903a6072c3ee94490ac600c42b5800f00fe04441868e6500be0dbe1b78fe49353396c0074919a89215ac2b1891907163f7c007831329a12466a248563006215ac0d489a912312ace04594b29553044434649a9a892158c018856b113a29845e8975b001e0c4c03f805f012e407c575491995f62c1c556800f15c240c4189811100fe07a444e888100be29a444b89750166089c0098a8e8333243c4f281988d4f26a454183db11ae096491144dd978a1dccb16415782c2055a269c40705fa0f6a1efc6fd22e10f461cd839f151502b60f380ac83572efc5559175158d055e0ab80d48333147c290857b0ba505665548bc50ee21dcc42984d317022e4c5888b9517122b14593819906ea5f1c5a681e71136298c5348a6114d632dc4d38975182a27dc4a68d21102e06ac1e888c3118216143e4879307b60f7c43d812d02b2392a1e8cb4d09ca0c34200840908160e941a383490352074c03083d109ba2a9c8b68b3b213a37840b08d8689bb027c67043d1976200dc49389850ae60b7ca688fd9154d06ae65b8b4d03ce077c58884370356230c46085850f920f4404b815f06fe2ec41c583a9124e2a9c09a81311abd0f46272862d09ba3b242f88163206506ae21b81df169a0c3420083d120b20e9484e85ef0be20dfc1a4916d2066014c0a880c483332e045c486f9164e2b145c997cf15f2187c181839503d22f5444e843b0872298c5348a6120b225d460a8bd12c2236c41af881709be013cab38037126a24144c2894704be06640d580ab05be41d2269caa9178a1dc43b986a72d820dd426946a795522f143b8877328063e743538b6691db102420583d320e6))) (q (q (ReplayFast.packedGroup 6 0x226c5318a6914c228d460a8c891b7a370c91582bb0b5644b426f8163126a25ec4ed896b1b3e06440f8843d06a6455c3e4828714e529d60dd81591d4e01343bf82150cd629d45bf8b87164a5a5444d8a6314d229845108a35182a32246de8dc324560aec2d5912d09be058c49a897b13b625ac6cf819103e210f48ab87c5050a1c4253ac1bb14ea226a438c8710b353f2e01781cd061e5f7a6aacd55285d29d65b0914516c51376a0f800e837721a40dd4247a6ee2c0a0ddd5eb1f96024c362824703762da2123d485106e1a242b184dc8377226c53a8fcb29fe1b14026877f042a298c65b82472c061a5458194c503751a9e89c89248377298c65b866b16c22cb40dd82fd227258ec35342479f9629d4362804d048e598ca62c68d0d120444a6256638efe0c8453194ff042a06ea8c5c9372cc600fa0ddca2116c22c64596800f0de2473c25981871b1631643eb81bb231625a4ad2d69b1259091e0268a751f96298c65b94ff0d8a1a54b4b88c306261004ad285630062052c12395caab4b0c4c34980552b49091e1238348a9ff0034a7f569794ea298c65b8695118601343bf8321117e5a5c20587d5052a2c64596800f096624940c390431a755a5e3ea8a63192e2bec57e84b30c1604cca475663905a5e527e5d66316d1376e2b5849f1bb63f2ab31c6c514ea5a7404996630d1a5a5c02a861cad2f1a34984802b005e5edc08e566394ea5a7402686952cc6226c5318cb72c05598e34a81cd1136298c65b8e291c0e1a5417896632d2d5a7653a86c5009a226c5308c8914264c24b57800f0d1a045ca4c969d1eb55abe136907b10062c0c5df8aeb14b207e4af056979c5259ce51e800e9e4b410c51d4a3d838209b415545eb96fe2c9459c8add0de212cc6ea889b1a7606c45318a690bd617a44849043192e3c944ea8a3d123a182c3ed806f2ce55a1e00a8522ad0315ac50c56638ad63e9253ac86914e956c63db88bf0d2a531aa17cb7f164a50bc59c54118ac64b0253ac04d28221b14223826f005e56c40e08a74ab631b14223826f2d0e003c20b92fca82301343629663298e1b14b4395b104ee09d4a0896810d8550460a581130d2615a400793dd863a4f74a08803eab631b14b4395b10d86158c68ad2c11a2956c6089814d2b615a1e2b58937233203cab40c5631a2959eeb408dd4aaef0c3cabb8030acc7284c178930904de00bca579662ace700542bf8522acc70aac97e81c1001d590e20e82f104de122e0e682aa843f2df45c28815091623546f7821eac7304648ad8836ac47046c18e93dd197e0ffc36e8eec9fd30c6c7f45579863a4f72904c81f09d21cca606c20d06fd01360268b668f13113c01f4447a90a531a026c04d2bd50f662b5949e809b23ec434804c82bb5214559808b2c4501365b08ab702b21e241ec804d088e05740499209181a226a646c895241d30362e5844714c629846718c8911aa2364401843715a22c0c0db839b295e57c464682f9181a1872904c89b16d2298464488d91a1e298c51091cf140e10dcb0a8b031f56403c5758127074a31340188a670532071c904539ba90a09bc3d7415d82b21e241ec804d088e05745b044478fbe158c2ed84c70d5a166a0aec869156e2f3444d80930de205643c483d9009a14443358a6914c230540f3957902ba234c4e787331bea16ac0b18037126a26dc4e584470926258436a830b22d10576b1688d7100629a460a81e714c629845e886c520624a0434a948505062da446b880319ba269c65b91cf11862a641cf86c51606102c4938bb102a21b4c0ae8b3f27361934b3155798d8a52bcabc880311ae10dcaf895f79c762fb2abcd4af0d8a57dc64694c705e609bc83d9634991b52bca429579191a0bccb1c52818d1a4c241a0861d2f1e4a02afbc6c5257a0c3cabc8c092c86531aabcd48504de55e43d8404d96c223ec02655798d0a0ff2313d167119d01360ac8b5f156e013459641e39a1e403c46c404d9136189c1ec8a611912235440195790c4e0564afb839b07b21e245b48a611912236421b8d0f14d230540f386f114c627dc2888ad103c658542f290790c522c0c4f3815f009a0c248b4566f960659ae205900eabef189c737880307b257dcabcc02d2af157de0ac87890a22189c378889d14c227dc7378821103e322446c95f707b22da40f1ca611912236421b8a63144232dc8e78a0703c62b44b0a9667960658ce80790278d46409ab0ad2bd061e57c61fc83f70226593a313c8fb0c4e2d82159c2b311ae0ac415d82228c4f2adc44d95eb0de205641ec878914c628846ff8627072a0e7c5968b6914d230540f38a631442281c53191cf14c2322465b8c970d8a19acb1d961519ba57c459f561595d6297454c46278c4e2da297bc09701a1189e5968a631442281c8e78a69182a079c3788a6117a2322465b8c970d8a1444335963b11ae337431388032be258cc5758b3f03c6054456896672c2a150497b5667874a0c3444a84f909ea541c423977aa5ef0e9418688951eae4bdca838a452ef5598e44a96150c8e13e427a80bf2f01079e0f38821268559562c2870eac9f09bc018564384de41ec904cbdd001d473e65b8a210faa473c9eb41e38de2298c51084b5140e29a460a8cb7036e4c7c3898927124a24a425689c903c6410c9048908ac771bc45318a21096a29846448a69182a) (ReplayFast.packedGroup 6 0x14ec32a889b14d2294460a8cf303be38843db9349193a1accb175349913629a460a8cf303be298c3789349119d38864058e212cdd4d261e28bf10fd60bbc51e824d1e2e2f74596800f167e2b4497e85e5200e2c0a632c159009a1e0caf58c65193a4b3c35985630126166c2ea970c98cb5a740ac804d0f0a1e0c00d8c650f6e4d22632cc65119e57aa632d69d02b201343c287832bd60f1400d8f4d0d662fc43f582ef1136298c5348a21182a33cc63281df279e177c12685b91e2e1ec2b53ca6314d2288460a8cfb18ca13649e785df0b6e1a4cb769728ad3b01345b256878cb61852b37c6f11ba14d2644d880b14c629a45108a51182a215c2e48c658de2202c6ff8c64a46f16fc4274f4dabd60564026878526922df45c586f1101648dc21583b92ce6233c7a68b85070e5a7468d9619068e2c3457a83712d5e2efa7a6c3b92d2a10ac46787b7077206a40e18711143e322421588cf0fd62f243f496871e9a55bc5868bbf15e948de9a48b7d009a2e2c40595eb02b21e0c3c283bf003610acb3796a7119e2e143db83872d3a44ccb0c8347161a0dc491b96af8aa22a0451a92caad3b1edc5be86f1035207343888031143e16346448db7212d4d26af58159009a1e0c3c2842b07725a7475396512d5e59cc46787b7070e4d2444d8d1b068e298c1b88a350aa21e6c5b156af9d4e10ac1dc801b2d4e233c1c39349226658641a3834f06260dc41888089001e4f3c6bf858d093a1fec2a382ef147603ac10982cf09095a9e1dc842b0d662fc40e682ef1476582c1a3831104260b2446482aaad3b57ac2158159009a1e141dc87832cde59cc46787b72d3a06a4b4a569d9136298c510969798ae2d82b4ac42b068e0d3c1889686a6931edc9a456878856233c3f48bc90fd63d3403f957794de5e127a6c1131e9a55dab39c3b908561abc5f886b5039a5a9ab37c3b90856006cb3788cf2cce2f2418680850306053c07d8f150caa55cab37c42b0d662fc446481cd05de28ecb68960b147a084ab33c8cf2d0a02145e45663886e4b32b21c1cd006158ee50c8446a28b046c18e9144ac67519ca4255f39bbe2be29adccb7118222fc14881370b02282c65b88c1117e0a44351841126b62492af5c04d11fd0c9e1938712aa4754f4a9184bd253556c6a428614ab4b085c5b25523aa7a50bcaa9958a83ef07dca914a0d805228343544da187223682aa8c277034d05160a1814506913ba643f8ee92535532e59a8217167153165a38217169550be32d92d8a84f410caa88900a737136467a404d809a2daa9adc4ad0bf6279c185830912014a0613581c72995483618d9800a3d30c6c1fe4f2585960fe2743c2fd12c1376e13383f69aab17945724acba7b2192a2ffca2119c617fc4f34a438012023a51dc3b9039a093248fc91f2d0d21c619389ec809b23ec0264823912a0eb4150c1e3108e003a10fcb0305fa2b420ddc5ab0da901360ac866b037601341508b73043e2e42150c04d037657ca026c04d16cd078e18b935a809b05645af8bcd054250bc0f1878f037601343bf88711136298c5348c1510462d845348c1514c6288446c84370de237fc9288a431475208e5b088d9086e343c4118a3baeda2d2c2728ec919ea025c0ef924e90e30a840dd81e3009a226c5318a69182a21c45b08a631442236421b88d510061e3c3788dff14762da4521cd0f1606290c5684a3baa86187404597851e76158c9408c4f1fae3462438d4850fc2024c5b094850fc22354401907b0d62236421b86f11a1e376c411976d001e0eb44234823a90a0a0c34a8cb7239e59bc46142a1979a0a823edc89524190a860f181bb02b201343bf88d511b2200c21b87db054221c43bf82f51046185433383c5295e1214075861c90e3235440188d9086e1f6c7f49623001e15ac98491e92afd208e3ef856310e11f6ea4287e1273517ae2728fe085430a844c791651e7516b6a5795f083c72d9c3c781bb02b201343bf821510a653142d68a3b16be1e3c2d686f103c62c9459c8d55161e2b746ea829305fa226c0d885eb14c616144f38f250fb5078e378878f03c63a1c4118afd159a226c521c2fd080e298c5308cb719c6269c8e78c891c563a3c46c9103201e25ec09a812d066606c413148238de23a1c2598dd51136298c5308a21192e32dc8e78c891b1623643eb95eb2c662b220f1cafb16262b2c44d8a6314c232dc8e78c891d1e4c7c0f145ad963a2db45988b7f15aa226c5318a6914c2288464b8cb713aa322489c931f11aa236415f8a3f124a290c41185ad0b46509a51fcdbb10ee4c7251dc77f14762c6c5ba8b2f1136298c5308cb7191227dc46a88d9100610dc7f4941d1682588c007856b14321eb43da82752afe56c251dc78f0efe085442986f12c762c9459c8d5515ba12cc6ea81b9036217ac2c287db147628fc82195a4ac771dfc44d8a6314c22c6459691cf196e325c51086f1096637546c5829315a257ae98f81b1124a410c4b09519864e181aa62cb6902b22d7c5b094c503761bc4a178e871136298c5308c89165a23648e78cb714421bc46c587d72ccd53160ac8b5f16c20134a178b2d0de20c3c6ea81a9082a4dcaa17c04d0efe2c628abc02f039a5f7a8a2c07d2a3106ee0dd8b669b3f1f84b214a7584de4bf4b3941bb82b201343bf82150cd606ec7538a7516da566c58d8b6f16ea)) (q (ReplayFast.packedGroup 6 0x2da2643d62f16f509ce24991d92e6e4d6c773877904e62f16b7b889a8a832f145838b0b100a2c22139c49326b64764b9b85411dce1de4643889b14c63d5c65b9403282a23bc43f82730d2a2c0c344868d2612158ca4d80392cfe5ea43db871b26ee3144568549ba9b645cc086803e84e722fc46187b708021eb43d794db0e4e158c2b5826904e600e450a97a90062003c03f834900be0eec0644f57807600f42b487ad22e65a8c5e34c87990e13e49e98f56a8ab2d9458c8b3f16c23ddc5b14ee79dce476444d943b14c632dc3c5935b28064c6aa1dc69516ca2d845b186890f7620142a89454a63722fc3db872703a25afa902c6952c053b9e9ad849323b23b9ca0a935b2806150444d8a63196e4c6c01c94db0f6e4814a1d9172a637500c8ec878b09263b9c643850d148a00fc98d86890d1a158cbd491730f5204ec09f949aa6371e2c17494032af61b0c0a38141029a526c24286930f524c6a7f2c3b91fc9321e64384929dcf00f42b497430f6a1eb413c81a50fca00342f197452712142a2a0d35b09264764b9b94031dce226c5318cb70a822f5c8418a528a8329a460a877928061504b664fb78df23edab17cb471706586e57996bd157d294e34a97492909150684190d70d1a15042988a52a1071ac4a4291732cc241aa773c4932e9a321c9ad91d92e6e500c3c585e10a1a226c5318cb71dce1a54a4281cf2e613b9e44d8a6914c227dc60a8a6324a21a345eb8ead01fa0544529827d2c36420c1c88919160e2c2c57d8aff136a0d62529c10d22e6294cb17978e990f22346438ee6ae9b4d6ca01803b17ae521434a91d91c8e5d0cba4c8bf0f6e1c9c0e996beae8715a450c55eba2e657aab9bc88f08ae23bab98c8bf0f6e1c9ab94c569187505a60b4817301f14d6e5b491d91136298c65b8a210cd62d845818b6516be1bc43e58cd926ee4d6c9eb571d8772070c1a7571b87725cda8abd157172d5c4e3788b5ea43b0c0c90e570bac265a0c579557b8ac655eab84c2ef09094d0e9a18b5eadfb5bf45eb570788b600fa643c459190e00fab82cb0f16722d2c57b85e506062582addd5bb17195c0e59c8b4b1b1e2b7293ecf8f24fa1872b80c4652af2003ab75cc0f007d5b7e17e955aad83074ca429250ad7b1be466d569d8b161a4ab1dc68d0c3a05bcb3f4bd797ae1a32af5d64129b71ebc93487269f1b288465b8a351f194bc69788a76a5fb15a4b1d5281883a4a028ecc8f7092524de79d8936a37f223477351b596662d1444d8b09236a2bc266dca6117a229a460a8a63072a07a41818cdaa1c70becaad4f8d975e3e346d987c125f61604200813705220fdc492825913b21e748df87a0a0ef1a0c8714f4d976a1cda1abc73706ae2582710c88f29b536de29c856e990f1b6c0b9816f0d2622344b78c8698cb118c7f4800e97af59fc30e43ed8ad60fb2559c02b156505760ae803094eb21fc1a446bf88b21afa2cfc3bf0b3e03da4c3c87f010a5a122cfc249069d150e059800e892700945b542b5810e4d7a0acc7cd124a494c19890430e1a181a026d7850c3900960ac8b5f16ce2d840ac804d0f0a1e0c28895eb1e9a319415a84930f6e2f5cb288a7516ca226cb28821514d2150c5288c150046009442c885719f633cc157859f0ba2261c4f24bd782b201343c185112bd63d3415a87b71792049c568969d1136150e4058a6314d228845288c1518ae4f5c42b8cfb037215ec2cf904a89271a543578bf10fd63a9c5b0965109262b4215ad5eb009a024c2a182b516ca226cb288a6314d228d45288b630f724b2c42b85510b92166c8234a7595b236dc56b42b5809a150cb28815918ca3d34af587830a221e1434a86af056a2dec7108b78856b59445b28ad1056a2cb2249cb2d14ea0ad644d8a6314d229845108c9719c628d460a8c8919f633cc2498a9f0f7236a461e8eff245642fc0c484ad056a476253acaa117060e746c48a691cde305483b4493873a01bc7bc92532146432c4e484928a872d842a195eb009a411c2b18e1e8a8731947a695eb0d2a1abc2a1889b14c62cb464b8ad1167e363c54c49c3a79e177c2dc87ac8a8757ac5f886b30d5e1a54378809318ca3d340ac804d0f061e1430f83d9193a0bbc97e8543113629846448bd7101629d446a889b14d2305467981df14c2322456889c3035209341d6880b2d4f2c0ca11cbbf15d5270e44d8a69182a33ec2d5880b19e61bc45318a611912325c288966f26021f3424484eb139227344e184b7217e24140f588d702c6243a53ac2ef14e92f5e44d8a63192e2b6459a90bf17ad4bf602692fd0db21a04b8652fdabd61acc64e8159009a1e145f882ef147a1e0c04983d90d6a1abc34a86f118ca3d34007804117ae4bf444d96a70a6a092432297292da202f4a1156b395920e7454752fd84de4bf25ebcad915422cd41ce8d8900de3de4531887b192e338c2ff860b03522f5c1558d9d04de2c2a985c7b9212e244cc068a8303be0b5c748930b04995abe16481a1042531966328b66a037401c80d53499bde33ea632cc6516c138867108db79136298c5308a3519124b2c6ec85511b6d38863598bf1193a0bbc44d930514c606a451a82ab04b230f2632cc652d3a056402687850f060f1400d889b14d2294460a8cf303be38843dc8b6298cb5a740ac804d0f0a1e0caf583c500363d3463285410cb6) (q (ReplayFast.packedGroup 6 0x1a84c04540f8cbe503ac16c4e70e7560267199377124a25444bc9808b057072c623582983a2455462387e721d1609eb709825af6249a43d9582387861472c10ce8714e160760a38178b03322040cf8722b0270f2c28e580d8d1a1a4c2c5856f2f565d22c04c99906063b344de83db21e605f40f7940ab00723d4bfbc8fd12df2da45af896f16c140b67568ad915e62a84bd28407071e01bc81654cba9962cbabfac2a500615f5602a813d011d5f3e1e588b8af7f0be443d8c1306915eee7bd97ab80165d943495703817e4b1a62fc2a728ce5c0c1a3421baca2317a069c21b11f2034ab81c057011d034e0698b60ab4b0e341cc8a8c81a7086c47a821b2b4a034cb1856e981261852b5cd45706fd3d864828f60ac7f12cc59055b1910e1a3434493332dd13dfe1c68f7ea9b75f545c75455859e084a8a4cb8d10162e528a0cb7110162dda6cac03b1b2942f664488ac9df35c0c552462f8b322002069c21b11ea086c1de80d3280618bc10d8ef910fe22ac96495b09df3034c31794030436450410d862f01a63e7cbdf940315661dd4be78ef9217a1ddc5b2948503a64524041800f26b61c9c28687b7202615445b18fb72d7228da8a4c1d328ce1c9a77cd40322e64524c0040d3afea086c06987810c5e5efc77c97cf1d4e2d7c5b18b6928aa594458c97bb298951565c78b27169a0a6cbdd4ef984360f043c097bf1df2263cb7180930d121304400861328cd3be610d87812f9e0f045598ef91a4e003c1888f9f2baa22ac30a86ad189d349e1a083130106349ca424ef9948a4d6c28640d3843623d40694a2b9c0e003a069c21b114a034a456d7ab16ed034e317821b2f7e1e1c32c80d30fee024c30d80830c2a1ab4818801d1566594c7538c4f1f3e003c9ad85df0a8e136424e86931dca0da488b82d716ca0a6c5158732853759444028b8881a75efc3c3821b01a6024c26384bd10020aa41538e07001e0c447cf88ad256d034ebdf80d304361e1c32c90310c2a186c00e86ad290a020c77c887f115a51541a392b70536270ca8287b30a8e15a42875455854e071ca82800e9df3186c0418615290a3e7c007888111ce15aca828339067a1a4c1518ef8a28322c430a50bdaf92086a848c30d111200e422a820d228131363569485039a3132839c21b11065fda317d7f529b6086cad287772f7e18bc640cb6b160659445758c812d99317e5c18abf15e658fca4b462f86ea2da4a6d821b2b4a1ddc3ba97bf0c5e2d8c37c8b19217a2c0a317cb6b16ca2d8c62f8097163218bc5814c5f98be33040ef843721222f7a317c6f92ca22cfca2a862f145a30543689073150a48aaa6dc21b2b4a500cbdf94db110e600a9d0c3112741536ead297bf3012452610d97c90eee1dd4010940310fe22b4455914925923b6439381cb289215a42b194db006200e4007814500fe044496e80c900bd6026a019803a292553ac00c7272a0a072c4d454db909e536abfbc8b12f695fd647a821aafd75e7452f496f92de2d92beec4b3164d25be10b8b6a81a71e1c10d88870ca6190c27a8ee912de3e7cbce80d2ab4b2da4ad2821b2faf23d45b555a5af7e56945af4f0981120f0c32e8f08af9f221c32797b4af93222473257c78336003a85ecab7167e2cb457584e50bca42f2bdad7b50c8d5efe47e821aaf77347ca5d8a2caf6f002c06155edabda2bf2bdac6432666515abcfd59b16ed5e2e1c68adaa17b0c0c85e8db0a8af1a24a2b8692aefb02841c9835eaef7073c15557759bda1ce2bb9c3bb06915dae4cc8c00aecf4c24b24868c8437086c5b3453f96f6584c5c1853f15b15d962df856e99933324467576183a25c52ba4c00d1cd959563578bd6ac0f2d0c4028b46a9eb2bf4b038604a8b70e1c467543b911e119c477535b8076002c2b2811d0d254c6e889868d054a481609f80308437086c4798492a36b1604b2a4f63839a5862773c3a90189345e17e8cb7134e5afca7a8d16990f170c2df849f001d2fe601d80391095294e5838b0b15f62bfc97f8b088a8320fc7b1453f8df23a1a139c5c328b5086e902827326b64764249931b0f1614445fc93c310960b44529821b1136298429f8b7f161e2ce45c38b4b2c1a179437c888f1d0e258456e82f9074a0e0229fc89b14c628d465b87051dce14fc46188bf2d7e160c14a93a90a82321c2058e41125227145bc91b50df612e210dca5323b209cc9028bf9109600e498d878b10064d6ca018493111a25bc04b8dc711020be444d8a6314d229ac671943b182a25345bf8b3915862e1cb06961106ea02e456e83d1154a37e4037821aa87732dc51a943b1dcf1a545b28b6116c61a243dd8ee6a8775d24a1d88bf001e1edc27a872728be0dd40ea4dc780b2371c349858b0d19294e13991d9240a2fe4425803914a64d6a5fcc273092616fc01d8bf8a87722fc3db872703965afa5fcc6930d1205047408bf894a7500c5eb889b14c632dc5298b68a63748149ad940323b2226c5b48a63196e50ec98d57599136298c65b931aaea3284c346574d91022964b98d3092d47284c874520596d2124c9ad940304e6237441f8841007e5a8c440954f1136298c65b962f0e4e067c0078117240a1a32b51d0e90fce41acb30c29917b958be3db91730f4a22fc08686950d1d526e0e89730a1d315ac98490e929fd3d5e0e7906a9dcf15447db427384e6) (ReplayFast.packedGroup 6 0x2dac5b18b691ffe43845754fff8f761be42f282fb1ffe40744de93e7088a110c3688a770d421a8c99150e19132564c7a04f29a1c23bfa71dc8f5165a2d845b588991e823454a578f292be20c7477d8fa716ca003c405856b1c761edc8b981130d221a4c34a86c528093ca65b588991e82113422784371e521794ac9964715a22bac55b803f15060bec1c6859d29853ca65b588991e82448418e831b1e52003c362856b1c761a4ca08c11322e544865b588991e82448413b81c528225084a6e512191f222647a08f290d8a3454a5795f1089e113401f856931013ca65b2880b11323d04ac98aeb078e1ddc2f288f911aa2a0c4fd941d1bbe2c6454c865f00363c3c890898327a61c7c2a68f2922c514761e4851ca8231f94a085421a2e652bca1058818d121a4c08986c29f4f23e45b44e3b8ad638ec7d387acb0ff10648b9587d98121372c3dc307121134a62f28d28b0f301ec057805ea997532c5984c29900218bc61457418ad6387ca8297b12e824f32c3bc7ef1da961d6016802b0ff961ce18781cb2aa161c601581d3189161be95e803102261cf2c36d5c3151161ae1e198669a2b1f942b197b12e1a387cba085591a2961a63bb83c128dd619e18792bd257e0d240e980850061619639380930e45618e34283fab0c331949099853007d617e8ad827aa243006c890854f0b6a35d42ef4c1189ce304200bc91d124a005c0d9822ab0bb02949a9585b8f6e1eec5b18c650a826166c2a803eb0af1dbc381585588ca614a8f3d65d30a600fc632cc65063a046c8f358538232253cc28c0390dc2613cb8057cf8cbe1e04be7584f8ad603ca632c84104ea3194c26c56b0f69612e509862eb08f236446a843710063fa2a62d4c51681571eae38af6acb3029cb2c54cba9962ceac19c77722a93d067a08b66a03707443bc982e9e832d8480d984715a223f4be48b0311ea23e437c896f167e2cb412e8fa7077a1b145b58aeb16c63eac54189fb283a2c643ba98331e82608c627887f068e074c9cc584796c22b4458197c9308d612647c896eb08f2cfc47a825d11fa1b1459685e516d62d9440588d5150660d44de4e29992e32dc71489e6b07b0744981501ba0362d9aa94c3b32a51406ec1e901b16c22c0c59f887711ea1be447e83210b962cb47d386eb0d8a61247878b6b308e2d92c24cb6b16c660cc444855311020c5c5378fc6b08f395458c501b96c260f459f8b03165a23d447e86c50bca2d9480d8b6ab08b363c55355f3abe62a9a787c65f00361e047f586ef02ea05ac78758438016003418f58418b26177ac1fc2ef039e4eeac1ec25d16cd406e405901ab05301c430256918f9e06e462b4a7f8f7629fa958cf9125613fb64488feca70f0c349c342c5822e0b12a50c00929414fd69fa81daaa830024b4840a98d5e02a291ec177247951962149464a99b0efcaa054c98bce533214dc853053550de82094c89b9b224c6e652d3863250da20fc41f25a505663e78158a7bb046c9ee5703874a60a2162c54105895286a508122a7eb3c5c9fa50b989d242e2b48c3192e051cf6187873c86cb0c6c1b240a9815260eaa7bc89529ed48f601c923caad71474ab5546d83d251b2a32c02b28c93cd61878f34a1430c8485041eb8dfa07aa7ccc02f1f31551e3099690a8b30034aa348198df22062a29c00d28a54e0e36d9458a1330bf49c142098412426215ac6b1056931964208c6494770bbc51d429b8e560a6a9b2c89326c906b637e81acaf430bf4bd048e791ce4c227b4c1771ed1575618895d4a9c32234a7054c9855253229a8c88f26a151ce2cc9472a8f32254a3c5431911650c2a1bc895286d31a64488c68a5a70c34969583b8d5e1852ab7c3a52add59a62e096689743224c5d054e78622539a6b7c8891add50f601e943ca58b184c962537b87d64deabcbc1652f2d4a9e0b292a6a0830aa482053bb878a4eeac1cc7e30e4507ae40781eb0e6960de4068bb0b0630114131425d91f20972c13c7e30e42609c39141ab8fc606ac39153fd910e191c9fe8cac9987330c57757318b1a1fea698c8871a61086e5c7821b16f53c367868b2884bb09748bec8f5078e0ef4b164f019be2407a640c7211e02127a12ed73111ea45f4c0180d304ba0dd4640582983a2586476bc47b04ad320647e8ef10cae37ec00f8c811c7b4aec0e8898384ae094c174821284bb2da447e88f52e622dacb288b2d15a22c0c5b0821f16ca2d8c20387bb0df23c8471e90a11dae29dc12f825d04b60b744de90a313055cc68be88873006034c6fd97311102311c0cf800f00ba016c65f8509195945f65b48b3f22fa5f24c144e299c525efac14cb0316c2034cc01917d077a23f459697d716ca60cc2f292bb1016508c5418a811bda32dc7c88aeb060641644de8b630df61bf4c14851d2e6260c400786a30d4201045ec582981a62c64c1484e52c021ce26dcc5f11b714aee0e592bab0672c0c5b08b651016508cc19983586062baac19ca8313f626642f289bd15d62a6421e80a10c5a1cc41b1583190fe230c2008a75068e01ec0e5800eb05f51bcc04c725097e4a6aba6c5950e4145f65b48b3f15a22c0cc01980911fa2224596974d16c22d942f2840705fa2d8c37c917d1e4160265b48b03167e2d8447e88f50cd62dac59685e515d62d94568880b087a235c54089a7196e2a0c2038d7d0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44168884cb14722143b581ff0ead545ea8b95deb14313dca29589f900e2ccac02d0a716d508163a9820503426012bc1c885216a577c0d097829c771acca548bf10d6a2f241378e3ab13b22e42998254b1371d5c91c8750b13313dc25f8a44b12f16fc2dd8750b0a71d4c2e18756b09f57145525361861e4af49b087fcb0031be43ce57758abe166aba0c1e91eb956bead78f24acaf200ca6b4ef391123bca684c31d1a1159365a08b1b16da2bb4be18ab892ef21fc13a8976a07340e434644dd981209c413384dcac4709bc8b987b2ab8f007c12b4be7ab622f9c3904d559aaa2b9aa62d4c516854e0617d9380ab8b2a745508217153556c639282a70e41568e57c95c715dd55dea0681192af2253c007540d807200ecc27540183a60d32939c3cb1ee1219e47a825c8e7b00ec607846530a62fe231bcf832f49097647e98490e7a18dc47e886704ba1b6436294008c6f23f431b4a6fac9a2c1231bd84910ce29bc39e825d0dba1b64362888711f22dac31b97f91f720f1c7b887771506195c4c6801f28222cb493981a904a650344c152739d5a62545688aeb16062a6420393808c6f1cf4433825d0dba1b6444392730762221c7b8863729b7467401f4a6f8e7a219c12e86d90d8a23e453788fd12de500632988871bf614743ba83b1077a0f1ca6d95c52d4a172c00e880b2f322ab45708ba9150607a426c977494df23f447c8a6f12dd40565c787cb16ed3b4e56a8adf15ba50045694a6f91fa1cf4443888114de219c80a962d077a3e7c1898ed3280660048b9871b08520d3c0a595769da71cf4433825d14de221c44090152c5a3b4c1898f9f077a1b6445c8633001e15ac522970d09861c7c627834f258a5e12769c3bd110e34c4a018ed33001405647c82f910ce0974362873d110e0f1c7b887770cae007ca08957f05d2095412b81df05920b440d487af0f6e40546f488c114ee29c44c68c892f322cec5538adf2a0b01bc199501596fe2e5456e8af7154a4524bb6838f1eb929be47c873d10ce097436e86d9110e0ec453788fd007e114c4239015001e22042b5974130960dc499ec02d00562002537c3b10e7a219c12e86dd0db2221c4408553062e29bca01803f001e114c2b58a450c7e4cf2537ca6f0e7a221c44083171cca0ec4433825d117240ac31b96e12afe114c99ec37f059238b616887b494df1cf444383b110ce09747b88637233a55fa433c73d14de1b7436c886711f2564c47e8e2d12dd3bde5bf8ac315ee07a4ad14e2d8ca6221c6fd939f0a3a3bdc18e811b007e11dc7924a6f8e7a219c3298a6f110e190c32384f909ea371c99e486794de219cac98e2d0d8a23f4bfc4ec58cae190a716c8fd11f21cf4ac995b1142629bc433896f1a2a221c9cf8881061e0754391940317e534562cc87fc94df23f439e88f914de38b468a86dd0ca6564c443939f1dee14744b74e2d8ca6221c321864709f213d49cf800f2f3a588c22693dc94df23f45374d158dba1b64b2b962294df23e44b7873d2b2623e4443939f1c5a3454440831d14de1b7436c96570e7a564c47c8887273e38b468a8881063a29bc36e86d9295e00fc13a800f07f615ac3418ec494df1cf453795b090cf23e44338eeb2fed219e39e88f9078e564c4438edf2a0a1b6436e88fd10ce25bc7b88777273e195c31b8633003e260c0e79897001e0c7408d803f1e4a017c20c8094b12b2b7457b82fb3129625eabf844d2afe320417484c304aa52bc01882c902260feac4acadd15ee2a94c44c38f1bf1219e47e88f912de1cf4443939f078e3b7cac98f710eee219c32b8d15003e52bc4c181cf0062044cabf844d04ea0feaa82c8f92b265414bfb873d078e3b7cad888f9110e3dc43bb939f0cae007cc44844d08e6624e1098254b1131cf4443939f142655e4c3180c327fa192c349800f0226126436185990e41618e01d8039023203cc13d858b27e1541639e88f92b260f1c76f95b11426221c9cf98893126007ca82877d30c5541639e93cd2b2656c4c259505001e588c08d844f089a32fc01f58938e7a221c9cf88f9078e564c4408dfb11fa0c74ad88d1514df1b0c0898a6f0d25622639e8887273e23e41e395930cae62347b8864731124f34059800f2b62612ca824f6f910e02e41db8f6f21ed6246175988f83fa0952c46c77d2841622e25f902a9e4b3c941fe5889a79a191c1ec8542b10f1f0456b4ef7801e030c77b58859182620e5b187c116bd62061758254b0c7076c4c15857938e12e2716c88730ae1f74b7091991c5a55fc34954dd8ff21c82433c8870efa508400f98570fba2204b70919906361eb4109886704a9530e1e18d30a8430f2c69854118eee0f0471e52ad96be2d9458c92ad16c53bce1da8ef2a7d31a4c9f4868ca7cf233c2cd94a8a64716ec34952158abe52a20eec2a503b9448632193330d1143861548c289a9702e46a54fff8b2e135a7b7cce907093b1670f94110d2138eec3197528e7b1cf459f49139ede4d8a39ec8fd11ea612447e88f511f222647a08e3b1dd63dcc0e581d3077a0c3c20a83491ffe1cf408d8b6930de2d845b28b6b18562d8c55b90e1001e1eeca358aeb242a121c2af84c312260c1c1828909093e1b4c5ea893509b2110c7624fff882a0c3c68a95f100622e5c227844d029600fc2b486909c7723f447a8b61165a23e471d8ad116ca) (ReplayFast.packedGroup 6 0xcc2c6fc6e10dbe222c47a95b10e4a626cb6081d528ea310cc60c1ff20154deec6f845111161b7c370820511ea1b84445861d0c2a199c07780eb00fa51d4007922511026304348937b0909637e22894850d5a1a0c9f8826728e963767488cdf0e2257d40db8adab1b7515c2b793e9005a4f62c6cc6df0dc256bac6bc057063d63560ff8754b1a70c7483b58d1861e5bec20e829907f9633e477816f27d21a4cc66c49d0ea1632e1c79098ae03002c18e811b2e02032460498c78c1e017aa34c46728d162de18b8c36ac6b0a04b1a5163a2c62ea2c57d6e30c1a4c22c53c65d24e56146c288c65007e627e36f883f25f9614601d9850ae93002cba4578384d20b8c16a563380fa186a5cdc65d25b202241e196330cba0f0c5cd809311715dc64c787b4ad1f4a441fd51a1a3421872b1fc313186d584e41e929eab5f141cc4d5509988e40ac0ea802f099d4fde10083b52a114896c4b849d313522ce43388b301253b1644285031d8a39fa75bceb714bd46ce2b593e0a3071edc3909652a1c320f43da4f458d261a240a0935a9e1f23d404a4e7d801a00fc28388451f9d296e1e18a5a840b0c6c01f965d108a081272fc1ff20553636422800f09ee1d426b9c463286134a642185010ea130a691287a289af0b24684409591fa02521f8c039001e0c74c2f424b9ae600fa04ac3f1049605dc08c90e1129e219c47c80950eba1da472f831d001e15ac26b87bd0e7e08de509862f0f5902561f8824b2b2605dc08c90e1129e2f0c0b581750dba219c442809511020c74007856b0f7a626411b84990e4a1c84815917320820f1c94284850f4e3d1211bc8f9110a1d5ca29849f078e130c7b894af0d86198c242814b046e03c204ac3f104961b7487088f900761b1404a8c2909b2141c24e87bd0d2a284c31787ad100639f2614c3f1049602540bb811921c2253c43388f90d8a22143a8880309ae003c18e8d0919ca1eac20087bd0d2a2da42d6ce1916d5135e2b5849f09ae1ef204ac3f104961b740bb811921c2253c43388f9178605d43628d8d001e0c7402f8ce50b5a456c03081490802158c61480950f7a1eb478786951ac61644401946309b2460c70c8b3b1a522d328c1cb391a522d2a70cce1911a939f65b58b6911aa2a0c54089fb196e56bc73e8b5e89af165426b4d8da1c215ac1f8824b10ce05dc47c87bd142618bc3d688030d2a04645e186dd0d8a13dc24f84a10b2a56e47078b2d16ca460c5a68adf15f23634553518391aa2a0c54089ef196e377477c8e7d168143861f8824b02ee1b7443390e1007200ec4268885001a0c6cbc191830409438643383f1049605dc47c816b007243843b5875d0ed262bc8c79117052e09ea870c3f104961b74433803902ee0464c2f8bed063a23e401d86c5110a629427b849d0f7a2cb434a8a131a2a629cb298b6b16d22d8c5af93f7316e201cb09424b849623e41f8886723661d74870963f2d1e00fab1fc86707e2092c47c91b30eba438401f88f90eba43843b5888530165dc410551b3910a6314c4d86ef216b140cb25424b91f2631c8d988673162631c3ae87f70126594c3b4876b07e21b144428b6b16d242d45f6800f0236632c36c803f1e4a1004c428a71049632245b188d51bb241f4b1f989eb1971bbc37598af3016244410550b580162edc01f90b52a3a1bba85ac44d216a127cc64c6870abe4fc2c63c867315a219c44283f1318a62cc01f98bf1a12630a6aacae71aaa18a2c62c5c10b8a1d42ad7cb472c2618a2459c59711654386925883d04ea1ed4343856b21c256ba85ac2c9059a42d2c61c6ef2a3a626ac2fd85f07fd630616382c30ea562fe16482cd0ea53a765a68adf15f23a74553589fb13e2cd2c22cb3b308a2d32c5ec26f0fc21ebabc1c31b001a002401c844f109a5e0a83ed07d16ed62ee007856b187538fe08d8e3f181162e63a68874ad1f15a4b4758b7917e29dc4f78bbb0c055a3e41d8c3e87e35a3c1f84dcd8b7e16ec6e643f384d60ff21f8c3f3316e219c44283f0ad3b140424f43f1a29a22041f8800e9c7f5a7471f58b7ab520fcac59d89b19d231143a958ab9e4a4f72974c2d310990fce47e83f2a46b1a2434681193136127400743f390ce23e4abc888507e64ba491a98ab31660c6cc5b8e5f30a562de0068d6311f23c440fd94af0b2262bcc5ac4fb28c562ce433800f279a2ede2808bb6a46b00f450988850eba614cc598d150e461c840cd859504f648d2c59c83b1fd2405c280800ea5d34ba4b47c31b298f30dc43352e9a5d2219c47c957907e6284c68a98a72ca61a540079863007e62c4b47876b0ed22da45af94c7117d5a3eb298885314a13dc5b18b6916be2ebcb478b18b1630c3c61b568f94ee3a440ed98b104964bec259968eb1630f1c0ff82e9049d629e442875d0e461c84c5284990b2a2fb400794af1e554ba61f9886711f24ba4c2598a6a5d323e4c53917302264a143d4869287e7219c60483f33152003c9748688b15f2da45af965308021054c4294c784962c642598b2ca5d300f444285bf312e156c2dd8dcd0ed652bc97490b487e7219c344868d0232531c01f83f317da30da1f9c4dd11f22214a0f849d082e6294c5183f70eba0fcc3fb8f06a98f302498494c7082e3bec00758ad863630dac55cf591c76612ac54c03d007614e434458a7aaee492c01f58a58eae)) (q (ReplayFast.packedGroup 6 0x56c4a2b860d0c8d3efe054820511ce210c4228d2911161b6c7cb86af11ea521434a98e50e7e4e0c32586852a3660340e987270f6e544a7cbc8810d121a34af398ed00ba2f5ca8e97b29a53222c44086db273e0c74187951d001e192c26280f30abe00fc05b8beb06de1d847df48e79116081444080a90db646fc4738d290d624754a18876108b6424c3a84d29a37e1b6c344868d31be58ec0b7803f31ca639a102c8f704092e965ba8add23222b0a1b3c11727d1081610286af11ea55f2102c367040a02a436d888b0d121a344c78bd7255605b465386470a06003c3289765005e2204188836e86cf081405483670db646fcb1a8ba51a525b8cb1d96550d2a4f9ca424ba58db658d4a18803e840b02a41b386db111623d46b9963931d2239c4218e3f040a1a54a4286ad0d5e2d9c5d284650232456c78294af27e20be4a8e82970c961d5c04b816703be12141c5889f14c22f441af8af315ee39245784ba59086222c6168c432a2d0816445868d246a046410248e78db6222c751436791ea5b7405486db11161a24346898f06ce239c39f97b32df9239e36d98d286cf1b6c346888b1ae6046401f88431d4502a60548ba51f2e39f405483671f2e5b94473883911162f1cb1d850731ca1d427cbc0a917ee20e444586df0dc229b4ae48f970a0e577cc7280570c392e960548367174a5b948cbc8e72dc65b94b1d8e7d90725b94a42974328625c1a5d2c8f711161b7c3708e7d015220e4536947506ce23d48cb8507174a002c2b598bb0d2200b47da519791165e8cc4d4ba58a0e12648cb983a815323dc479888b31b2220499180a906ce50c4c6786890d261ac4a42805d1d0256c401d84c52d3229645d2936d0ead633ec4b8ea50e4261d45f35755aca65d52b1ac88b0076633a9f3c88b11de10dc47a87f72862116c237847108e600fc9f39635312e4f82b1ac00914ce58d29f3d8970fee1a4c9f080fd0012349c14082ab03524f9cadd98ef9c8e5afa5d2cba5001d54861778485045e0aaa991c0a906ce222c47a98d90eb61d8444098e52a421a5435886af23aa210c991830d2a265fc45c28b8b0f762e42991d48511024c8c3db87272d820724c06805d063d4c8e5b386af0d2a5d528ead431111623bc22b91d526da00fc74093230eb15486c6c98e511162204054836711ea1a24346805d2c762f5c30e861511de1d04c76800f0cce4dec0779520b1db00340cf97650b1a1c9ac72c7190125637e344803d00723a945eb58d991ee63628eac88b007605bc23493e90d26003424e91d4b1b323d4b6e98d8aafb1a54abe543188b250c2c6ecb8d170e4b2c5ba58d39116634ac6cc0a90d12263c2a888f506ce222c47995a71006634eb1d88eeab4f594cad3922f94c628d45b1879b0de62d7a054c8f711ea02a4ae4922f2dbb1a54357957cad3f222c422929eab93222c36f86e11cfa637c26298d89eff2dcc5c88ac1161a2bd47bf8adaa45f02a437086df06ce222cc6c989b244a126402640a9a8ea23d405486950d5e0d9cabe876111161b7c3708e7d108a22049178507001e447c1898b672bea298c65b96bf16d148beabe84c516ce55f45b4889b14c632dc45f96bf0f6e48baabed6532a275d545b340a98dbe1b84054803ea34316344674f238f723c8a054c84511161b7c3708e7d06ce23d405488812a26141c8d095deaa2713149bd861d223e1274bc240a986ce02a447a86df0f1a1fdcbbb80930a0e127402653e7adba2e42054c84511161b7c3708e7d06ce23d40548881232e5ddc88f878d26f6003c8d0c05700ba46829bdc00b098a494418f5197acd2126424e9785232d0d9e1b3883918ca51d497e965b2dc9485604198d0985b2edc01f442588c6634c007436791ee4dec44583671ae630b49cf876111020c7421294850d5a3a8c421800f1f7f2204187939f098a00fc232811906564fc46ebc29d0e4d10964458881063a35cc34684252af930b61b3937b185a024c4c78dd70fed30b69bd88f50f1a0d9c6b9888b185a3a8c421957d27d130b61b38d7311ea002c0068bb701e600fc2af84650232617c41b830f295e0bbcc724367a8ea222c1b38881061e0c7447a930726f61d8437086df1cfa3efc4228463001e544c262861d0c2a018433380ef010e03ac90a8ecb03aa1c9c6168b669d97105c1728484985b1edc76586870abe30b49f84ecb861e57d47fc82f914c632dc2fc866b093e1a443a383f505aa0b94018857316ca2d8c5b48ad11d9638cc724840f1415485665d88cf242a4f9a1b3c6df26f623d43c695c92d3e0d9aae4d47511ea222c37086df1cfa118ca8995c9001e046c8d092f5a5ea1852ae4c8f508c6544c9bd878d108a3efcbbb849d0d22044c47987f70b3652bc17495c90061544ea4286ad0d06544a9bdc88b26f663acc6e98e8b1d7131473a58e99ae65b8c4c78d2901e563769bd888b0dbe1b84b4c989aa8a72e145b98b911582638c3798baf31ba29da694c88b1a514dee9bd94532c7335cc7108461062a210cb1c803eb1cf222cc4b4beba73e1c84ad8888128e6507c5f55453a6f635cc4458ea310861144a29957d1785514e9bd888b1d46210c6b994532afa1a32a29c45126f623d44458ea3108638fc6b994850d5a105c01f811927e24fa4349915b052e1274a2998e59cf2199ca954e79830239e2c71cb8516e61f045c858e1abc6) (ReplayFast.packedGroup 6 0x178cba24e4d950e08142238e4d08a2105c77d98509c9b1abc3f5968c99ef2a1c10280a918ca3cfc67b8e4d0d2a5214bc987b71136298c65b803901a63d34b8f4f4f917e2dfa726ca87040a21046328039007a4c24344868d17ae158c72697a89e7f08144208459237d33de58c88f31e7e226c5348c1514c632dc5b48b65040a210422c8c651e9e1a54a4282e52f2609a43f382d51f06077c57f8cf716093d3e102884118ca00e401e8a8726121a2434685632f521edc7c54f4d8d5e595498496e3099a4c6cc1c4f3f81522a1c1028c6501a621045bd8ad5160e226c5318cb711e65cdc5bf8f7715de4ddc93187b70f9606a43918b6c950f23d45b388f70dc21b7c01f8a87163139362cb928322e61c7c04594d8950f1b1436d88f5184a08144798b6910822a1c44d8a63196e39349288695290a1a0445f82690f6e1ec2726c4a1167e3b242d180971a022baa543c6e10dbe00fc58c86c50db63094102873d11e62da444d8a63196e11644208b031c9a2a1c34a90830c6d39362508f85167e226c5348a6113ee30542728ec91b0e168c04b887715d61cdc44781df14b20e22543c20501521b6c36f850d148a23d439e889b11e62da45318cb710821b847c587b72f2a2a1a612c0a916c12a1e00792f50c39168e44d8a6113ee29a460a89d509ca3b2426d8d870a362a1c02780a710ee168c7a6473d98ca51d2102c8f5040a2d9a13ec9651761081610280a9184a1a54a4286af04fa223439e97b501a61834ad888f72ea938e6b78800e94a70bbc7a7473d91ea3094357827d111a1ab4a4286b10d2a0814054845111ee46fcabc873d16d249bc9cf800f098a321cad8803f0f16226c0e78a631c725de213eca53184a1abc13e80a9040a034ca42869511ee587472687b72ca634a60e9872285e30bc40e6825694a723dc61286af015209f434a8a532c3a391cb8c427d91ea309435786ad290a02a43358451082e23dc79f9361061e3ebc5e18f9907ee492430982991a025f7c3c5889b0e52298c5348ea7182a5934b0e827d1f1a34a279fc8f50152081461294850d5a23dc35784512af2105c34a961d24fa223cb9b8315229e56e479f884b04d61a142e1800f202649ba93ec27d2c3a2b441c8889f14c6499e65b8b631c822d92612c8f71849448601080f09cc307243914c25984a02a4102868926661a34730888d2242192c328816d007e44bc2df97369cc33094102868d01fa1a2405488f511e6499c93e9547131e579c2c497370c3255cc3338e61189e5c5cac583bb00425e5c0784e6194a6398413e527d81520814344868d184a23cc93380d30aa223d4928927d17ae04345f3527d94a6594c44d95a714c629a49478cb7182a4ddcb99526788a2302408981190a72003c18d803f0ab6565a91accbb0062233c1528722984b02a4102868926661a3401e80391d4a1164612888d2242192c32891bf225e48e41668bd71c7f0c5475d914e984b0814344803d1d4a00e45eb82050d1200f475288f524a2116447b868d015238fc08984dd246a187430a8be7210e1e2c07780eb05d23b2c242941f184a003c7e88c82a46b081447b8689007a3a9447a9251015223cc44d8a69182a5ccc5318cb70d1a38fc22c80390c3a185484380ef01d63b2ca0f800f2a6228aa102c8f704094756044834ea32f223c6da4f89a68e226a7bdc88f07113c1679294749a532de45a28b1f2f862af2515c31b007e09c4212d65d07ed081647a86db01521b7c2868d29040a1a54a4286ad0d5e1a048098b67084a2da4515887f111e09f478295471ef6313ca004f7b95a25afc1c88d909e0b56c4bac878a94572d9cc778f9f189e074c5154425840a1a0ca4286df084a5974782442581521b6c36f850d1a52081434090130dc2109401f420591be0812730cb6506063e24615919686cb0efca3742059a5208141b2955f098a02a4a0188f31ef639828cbd19711362da45318a6914c232dc4d38c1513ee3c841ee8b4506b22c7a8cbcb7915aa2dfc7dfc3912f953e267c48b689eef2b542038b7e9cc33ed4007987530310d9646f82051a521874bc286df06ca00342b788810b1a39821b2cd290c3a1b6c47a86150cce01f40439527040a5e14054800f28ea22045f3937b0f16119ca9442059a521b7c102905f098a1334aaf92ed022600c400781c92cba0d92102c8df28ea4e7c36d88f501521b7c28684630c3a1854333807d040a003a694c8f52dba34a437086db015223d47df84a12abe3ddc46f91969eef3a9c7bb51979ef649c4a2d8fb49f7f34a447a80a90db64944479965316ce226c5298a6314d232dc60a95d12e6534a647a96dd11be34a27b4d26714c534a67b488e311ea02a475386db1a5212847df8f77aca62d9c44d8a6314d2288460a95950e1e2db45b88b1b1eee2dba7dfcd292abe044c82f92ed094223d40548881286a529c1fa947509821edc3fd82a305aa077c5b38f979d4e226c5318a69144230543878b6d16e22f7c5b74d29a8ea23d436d80a90dbe14341028e7491cf3fe45398ba4840b127c343855f27e2099c93e8030815302a410288e70db634a473e96e511162f1c346963b02de6394c594d29840a02a436d96e5232e239e41c86db1ae64bf4b75420581521b6c445820511ce20bc3ad91bf1a8258d4c5948e7840a02a436d888b11ce210c4228d291f2e52143578fbf319e))) (q (q (ReplayFast.packedGroup 6 0x28d45e88fb70f461eec5a58add154a2bdc58797af07a6300266acf77160d12c6265861d21ae196c843869124ea12c401598750ade340c393800d0ef2075218ec15d0152132c30e90d70cb6421c34894750db623cc6fb8a1711ea01842318d09063a014c792840119aa18de31b8ad71c9a2bc231bc63715b22bcc726d7af21c518de6a48cb719c618dc79097af265e2bda684c4cb1a120b0413882670c3a435c32d908724ea12c4948800f028656e42428c810ef20f326fbc88b0ebe633a6d1c75f0e4a50940cd8da29ae32a74c368a8c9a1334246b84da38ebe509472f94ac8587189c1c387fb1d020b0a0aec8f516ce238c0ae4d718c2a187432d90872d1d3096b298c2499ef223c23394ef2d5130965108cb7117e587a543c66f2ba505760ae8a118d5e142a36bc88b1ae1142e34a975485c7222c50842219ff2227c5318cb7117e56aa0aec6e10dbe00fc11086db015223d4285942f02ba0c4c1a080830dae1284263955f0c32044402c85270a7600c41618d012ca60b8c44d8a6314d2288460a870f16de2dc45b6971b100a5762171d6530eaa077c0ff8fdf113e5a4c6288a6314c206a45108bd10e2a56545768a9b0606368a161c62722ce51da0aec0a90a1650bc36d8fa31a02088447988f52ca61b6c054850b0dc2057425084bd2a8e557c007861924e20c44293834d0dae0d24b0b81a903860e2c6e8889f2d262db45a08aed19b62ae20aec8f30fee23d436d80a90a1650bc11086e10c2a18745599785030a4f3c0ae8a170b92237cae9855f110200c419e833f06720b8cb96848482bb02a447a888b142222047c08311067a0cfc16182c9001e3634155855f02b9285e24e8fbc94231db494f4a0f87163fe422c838291cf2e1c3798b7486d30da45bf466f89ee127a285c2210a1619bc250955f00ba23cc94686d797ee3a9a337c0a90082002c36f85110c3a5e1402b856f0ae623cc5fb8ea7276617e4756965311364a345318cb713ce123425b89c11f1656ec5ba952f15b9142e11086e10152142c25084bd2a8e557c00786191f6a49c429383872c2e233c30bcea72519142e36f80a90962177c11086db11ea185430e865b2f0a3e8c2b7849d001a142c2e4973b233a0c7a2e4c785003a1522285c88b223e39b2258c02d098e49d2110c6e10dbe00fc37086df08c612c41878221257a28ac1fb826730dd088636d80a9285e0c3c47996530a16118c370866b005a131c0c283410c3a3e8c0308bf71d4e226c5318a6914d629444a68bc31a02105434383f70b36096416085c9090a0e2c1dc861717062d145b78a9f15e22e1c55e956310ba02841104617946a185c7c6879d16e220145b64617971a2dfc5ba88051e4512c646f84b10c2e453405486df0dc252bc515800f097a3a9c479965308c649d4089889b0d224fc4531855104b228d43d08b628c2f185c054463795ae2b647908adc8c2f131c017802d229a4f122d1c47708fa4b72258c8f308c61b8436f80a911ea222c31b85a30ade52bc25845a3aca600bc26393f5300e003c18e811b1a123c9416482c1080211dc75d85a30c2e2b5c56986f311cd185e7fc82c92ca63e0430b806121da21e44734637897a13dc3ac849f059263222d1c76d049d142e47987f689634bb4515800e815323d40548b6686d32dec56a8b072e4a2db2102d07b007a15a47e340a991ee02a20d5c1d320d502a65438205015233dc1b4863701a606ac44697b51f3e19442d1889b14d23054258850b00764a3c9d48695290a1834109866f100656c444d8a69182a007c36b8b7115e61bc451d8df5157d1b5e7358b5e8cdf116c8df44b1840a2a1c05480d3111a3e7c25897b50ca2007c285803b251e4ea4a42860d15ee084ca0a8a3b2b6246fc5618b75100637da2d1c205150e02a4069888d1f3e12c4bda8b7b16fe142c01d928f0d2a52143068e6b2b622db2285c205150e02a44468f9f2f6a00fc5e38cbf107e15a47a29213001e1ac4356860d0c1e3a0484184712e36299a258c6af2ece3d320d5c36911ea2a1c31b80a901a633dc28581ab007e4ea40a888d1184a2c6433584b10b461284b6087248b472bac5b28b030606226c5318cb71f2229a44ea89a7167e19bc2d185a10b9e1b5c5088a17141e249c48792b1081604b421c83dc89632d9444d8a6913aa298c65b85f916063e4459f8b5f09ca1f2c73584b11182102c50541ab91ea081454383690c6e02a40698b690d5e06ac98496e324a118de1b48a87040a111c187802f083a1144af8436999ee081472688f324fa0da441f803f1136298c65b863716d14a3e984868d0a1205b463e4637840a20fc054888d150e5ed432880d3160618dcb17928e8c6f62bc4a586950c6d4a3e44687210e464e2468884c5033e55240074cff9a221c821b4d27d015239344468a872f6a194400f88f301a633dc1029737237e116c2398471007e226c5e38cbf14c61a54358860d06d232dcaf580090426095467f8b691f064f9293ece4d11e602a4543927d184a2da458c880301a617e4335928ea5eb2cfc7398b5ea51f226c5348c1514c6338c65b8b3f1f162d9410f8ad12c0639cc3db88bd0fa21f4c5af8723141606a409a8332a4fb393428588f3150e33dc102803f16d2226c5318cb716062b4479fd3771c561edc34a87ad26121a342b1978e8a172a1c10280a9178e15a47a286ad0a16) (ReplayFast.packedGroup 6 0xb0ea3a82210dc20b0a19ccadb161a2e4457a98cb15450b8e2b5866e8587057441c888b015223d430a861d17ee368cbc280570ad6003c17181a31f01088639e815c83bb03a42a3415d91ea2d9c0548339099605740ee822106e6131c16184a106f61a54508437b9d4e594c34485511136298c5108a3508d90dce4458e650152132c26382c32862222c3fb80932a8e12f41b986b10c1a13749e786852bce3a9456a8ad711de52247cd854d06f614ae118820a89bb222c34984dd022e574a26ec69301524f8401f8e8100125224b8d820a86e71a24c738ea4867b0c4c1a442c3aa8e1abc346868906e60b0a19cc22103ba0574479833d27520ce219ecab301520cf40698be72b625214344433d911637dc7cf866f13510ce60ee88f30442594c19c833d0d2a1ab426e887f111a226c5318cb7117e2e1cadd863703525f7a26ec339067a1ab434a88f303ba0884559815d09ba200c5fc97bb27c2154453244dd91de116422d8f9f007e4d6c4d4433d91ea23ccb2981dd01520884818815d0d121a341a08bd7043218742a893cf0076137443f889b14c632dc51a833d2cee100429593df0b9114ae1dc9157068e070c683433d970e2e347db8b7e867323cc3fb81dd044202a4818815d111650c45de83390d2a5214356833d1006210c01f842708b614ac2a8868515aa28acbd5828114c6031c44f81791fbe120c245452b8d26045c543433da862222c477845b08e230b47cf800f1a4e299a19cc88b11e6594c0ee8221015240c40ae86890d1a58ec30e85511dca23bc440880306720cf424282d71136298c5348a3514a2637442c8b8329762dc2110c1dd015223d43b184a1099608845c28b8b16e61bcc3dc88f3251654ca110c0a90ec6132c25081dd02ba23cc30b869504423a9c295888f2e6e154c5fc95e727c114ae6128a63113a594c507975725165afa110c0a90ec612f40ee815d28620884b9b8843007e4fa4c6d8da7022e2814007422181520574479943111161d8c30b94850d2a132c3fb8093097a08846198843007e4fa408b800f110207ecbbf852b0ead30ce0548763099623cc0ae943111161fdc04996351a5d185e0ee88f301521d8c26584a10c2e057434487631d4a16ec05488f32bce132c3fb809311161d425f5c1cf049d2ee63af95b08ec723d43b18b6695af16ec24e93e88ec707743b186af0d2a5fc256ac00d0ade5d942dd961694cb3524515d653196e28d445f98dc8443594c110476382ba14e611a80a889bb2fe40b788ee883b0f147b54235ad0e252a0eec15d03ba08d43b18beb09ba0c3ca42841d15aa1094726803e89bb057411a81dd0152132c5f58763061e1a24346861d02321374017841d084a39346db44dd972e1634c3e831d83961c9a11ac1dd02ba02a411a84bd098e0c74a42861331a25bec08d96b0863b02a426392bd061e238418e981a846b077411a94850d5a14e426e811b242914e6187841d063b09ac18e44dd83ba0c3c11a9485083a109456a80a9177200fa212c4631bb508d647987f711ea05740ee8425015240c418786890d1a0d049e78119145600bc20e84dd0a72003c2b7826b038e16ec95f82ab0b9208d4af044dd89ba47ca515c68d02321a2430e8b970ab661f420a8a2a884b0c3c5fb41dd82ba02a447a81dd09962b5c34a94850d5e2fac66a8425170a2e2c5c88b7d15ea390453b8ded2b8630cc56044258152077426584250c3601840ae8ad71a1229943db96db285a0e4417d8d718e4e06a44f94a6582ba077405484cb15ae3424a4286952b621de453295f4884b05740ee8beb0152132c56b86af290a1ac447a865b1cbe39346eb8d710f6e21fc68187270ef2285415284249cbf02a4326865b00125c02726c03d0152132c5dc95b1039209ac18d87792bf9375e054815d03ba132c56b93791a1135c67518bf910964f0c0c295b10ef20f347654d0997d61abca4280a909962e1c5c68b7f0df220146198ac3198e2bdc66ac88f1cf530ce3bc95b097d702a4265888b0ebe2faa0eec8f503ba2d9a56bc68d1812044c93a4ad588ca04648ad4a11913630945314a0f970e2e345ba8add2cca2bda0eeca1103b912c63cd8c332ced07760ae868d02261a2460480a924ea1284470981b1d4a579c135831b007a16ecb0b88f32ca60774af081df1f2d077618d95fd03ba0c7622883f682bb23d45b380a902ba132c36d831d0d2a521435784b1141e074c9d495b10e4e1de43af87b71136298c65b88bf0c6e2e1a507c683290a0c3c20e8f0489630c7435786952fe20c7434186ad290a02a40ae84cb08a24fc414c8dd6863b02a40ae84cb0db61b1486b861d0cb60c7455983411f4623cc25897850aa237dc6808be70ef2226c7ef8a6117a2283c5a28b0916f22a7c5788abd0606560a507c89b14c227dc5e88a69182a298c51a8cb71fbe18dc5078b7b168e586c5854a0f9ae21eec7908fb716862c1c6618aef10ee21ec60083d30f4118de5a58b7f15ee2b0cb5e8b0e89630c74187973a863b057405484cb0c3a018486b865b0db61b7c84386910aa223cc6fb9475063a12c402b80530c6e2b5c5c38b09153e0bf4203839d2ab518de22c8637111e46741c48a0f03be227c5348c1515aa2b645858e4d2dbd2b565ef8b7f15aa2c1c3dd90988c6f18dc66a8e4d0df23422726cb8d15b2101c5854d099d5a226c4028a6314c2)) (q (ReplayFast.packedGroup 6 0x132c2638057011a08840e08313010623cc11d80d305860ad4102803b022e1a34c3c805f0c1a02f48b18ad50039081601f8f5b107e0814a4242b58152047426584c700ae07040ae808d11e60ad4161c33910010706054811d011a088402b84c7097a057416181c1001e137431b41c1823a015c04682c302ba070401f42c382ba02a425e84c711e60704265803918ca210400797950622200415482a706da0d34309868c811b015c054811d098e132c0ae86db0dbe1b8404680090626020c01f884119ee0b0ca488fc100be1a1c08880311fe60ce615482a71c0d0b0ea42868114ce3fca046c0a9023a12f402b800f11be3e7a02bc2c311ea047402b8221094202a426588f302ba023411d861706d220fc19c803e86d30b0c479805702ba0da47ad8a2b29090da647a811d094202a4265805704420574046823b0c2e0ce608b868d058b1a54b9142c391ea047425080a9099623cc02b822102ba023411d8617098e226c5318cb706d20ad43db8f8916bd0ad61629793106d08ee6328338844302a426384cb02ba222c73e96e510722f1ca158ce9316624ec3ac4057811a154c08e84a10152132c0ae86df011a1b8401f8c6511e623d436d82b500ae185c44d8a63196e0da4420800908b22d7c7c482210f6e521434097ac84431284265889b14c632dc1b48a210cd63e243788dff04425ebc56c87cb15b9088625084cb1f121bc498082930352226c531822119c617e456881b704760ba416181df141e16143008a0a8587131c25e978304a25e2429e423b95861f2c55f422196162c3c11d8b0480af1b7c370803f108202a44458bf714da015c1108618856b02a40ae86df011a1b8401f884114da5242110c5270a761d42046c15d044202340e0d89f0ec5023647a80a9023a132c11082c3098e12f4250815d11e60decc2a800f232e18dc0158617056a02340e042b582ba02a408e84bd06f6003c8cb88f330aa088416188f50cb626a415a461797162dcc5c887cb0c2d0706263863701a6132c250889b14c629a45108cb7182a0da436b88032686077cb7a96010d2a070429ec53d0c3107060e082ef04a118de4748836856b034c26584c70942196c15a91630062006c39e95f514c629a45108cb7182a0da436b88030c6e01849af869514221bc4be68713036e4f8caf18f83157d18deafa8a6319c63ab45f1863715a52f8eafa8a69182a298c5108ff91d5a1bc4be6871321da4f8c20395e28daf41ec3db93d715a62c1479f8b7486f71b5c47988f5015204742658221098e12f40ae800f007e465ca5b88410a720dec3d78be910fe00c40c282a3054e069c5f18ce9079a121236bc22102ba1b5c446803f108214e236bc0a9023a131c15a80310cb623d426588f304420b0c25e84a102ba479c0699163001e006c01f91970e7a5e4cafa8ff90f6e298c5108cb706d24f5c5698b05233e2dd2161c0a9098e12f4265815d111639f4b728839178e50acc59893b2bbd088647a815d023a128405484cb097a088447982c30dc21b7ca3a8841001e5e548cb87b70c2e226c5318a21196e0da49eb8ad3160a2dd4bab919e8c2f2b6c5868b7317222df4a3d93d685871b7c8f3423b8f963e22110c6e10dbe222c41c95df28ea003c29486d6823b057405488f504420474a4286ad0d5e39f416190310476002c18980830c36193430b80d32b62299c56a8bf9107e08125fcc5df0a1e172256ac083150f0c4cb8d4a67a08251da30bcc65313e4f7211dc2c302ba02a411d888d07b2574a11dc0a9058640c40ae8221023a39f435786ad290a1a5447a861701a61d8cad885df14ce200c54385450c1e08ea543c4d9150e2e2c5b98b9116fa1f2c3788e8c950f226c5318a69196e3054543423bab6229142a485c9001e0734188826d069608ec0d34a87950e2b545ebd7130e652b565b68b7b0f963d3a543cb7519f22dfa533d4850d625a04007850f0622071c136854517d2366a30bc6af02ba319430b4553911e154a161c8f502ba088408e86af05860ce434a972316cd28ae0ae9743007d285e50b889b16e62e445be96d90de24bc250bca6314d232dc60a83690e661bc4508cb71160a3e0c5ba4a0f9136298c5308cb717a2283cbd28f8315922bfc5478ae12d665b52507cb4b154a2b7457b839d2da926a644693c88ec700ec2b493e08e7b3dfc5c54637960a2dd420397a68c2f057419cd89f30b10b0e0ae8e7d0d5a5214054803d0072319442085df01a65cdc84182c30672002c29c887f111a2864064850f0d0a631c2a2453988b223ba19cc15d007a00e463282c304d2210405488f5236654ac007864d2f2a143c15185c908b2320a161c0d30152196c30d85450a9e01f406d91b31c6a143a08ec22102ba4c24344868d0ac60b0c55983410062047419c963b001e5b9426ec311038e09b4bef95fc867305742289614823b00e4632811c858714e4110c22102ba51d44208a6c8443088436d815d01520b0c19c942f15660d0430e97850ad6158c9e78a17006206ac37086df02ba02a447a85c9007e003c1348311215511b60fe935086f700b40158c3b100215acbc04339a8ea237c19c43738ef252fa19cc15d1082088430e97850ad6018405486150cb623d447986e10dbe220402b800f2f2a465c3db83391136298c65b8f8b16d10b8ebd7941b15150b0e0ae80a911160b8c16183412ba5) (q (ReplayFast.packedGroup 6 0x210c536853d0152119459f8b630bca3dd43dd8b03043e2b4493c8407233e2d7c60f839b1532237c55b446594ce00fa21dc8f716ca23cc29e8a6d08ca2b5c47b888b056a015c59f8b0315d62d8c2f2830324f22d7c21d8395156e1d8472c9155319e61d42cb919288771eec18185e5113e52345398a6314c21bfc380840b081232dc5e889f71c821a84201843b23c92b5e47b8ad596062bac5b18ad11f7e2d92232ca6d056a222c47980a91d46210c56a8415061e119401f4ad591ee02a415a8aeb007e2b445b281190722616c3468aa99c6e227a274c39109d129b64798b6894cf115c445831502321194c2f82071d75100e494892512121cf4052912884b72404484892512aa096c2018a2b820e0f82508c07b2ec1119608c846507f10da675383691a91283e14c827a935307441df83468daf2d8437c86d691d3046423288ef20721acc34648df91162e8410088452a4a310a422c20120151efe3df82db10b11cf64988901014a4962370c30324f11b5e59f8b03243a2baa2d0c4b31baa27b40d4806123f514fe0fd98528a7312cc4f644e985f6523226bcb2d17762d7a054c05701521b5c43340a981522d9a231c86b23150f5e00584d681530ad4054884107ae14e44468b3e815323dc15a803d08c60f5c4798b3f111a00e4a18853901a6200c9e19239058e13a4a9a92d327c2154475280a90a7e594c917889a815300f4c6d80a9001d14fe02b93d3111a0dec32186690a9200741d68beb190113a65b2805708c623cc15a943116060f5c59f888d0a72200c1568b2d16c2226c5318a69196e294460a8b6915d62d8c7c88f211c825f84ae1840b0b41118e47b846307ae00e401e8b3f111a46fc91c82cd1c7e13a415a88f300ae35cc63282ad165a2da45b28aeb16c630ac37c8cc7156e14fc7758ad1072222745318a69196e2944720931f1c665f842d0c6a1120d14fe5b48b5f29763522274c2b51ae62d8226bc4f528bd0f5e5b388f70cd6015c15a88f30dae1b8459683d701a62d8429f8841287614e45b48b6510fe0ab446885e5113629844fb8a6317a229a460a8a51196e2c0c5758f910606135c4f386fb0dfa13a439e839507220e5c55b8ad106ca2a62274c80d0b4213a492c885b0e7202940f48f608e7b0c0c727843b262d14fe02b82b511e61b5c370861f165a2d8439e880316d22114585853f113521162f2889b14c62d8c402ca35196e1be43dd90591e4252e4581473d96c250ec6a485e516062d8c9d28aea89bb2e1c37c84dc87af23dc29e85e50dae0ad437088f31136298c5b083d7108250ec5818b5f15d61bc4b4143d79136298c65b8b61146a179475389e716d259dc5b28b6316062d7c40283d718791b8647b88f30dae3194231853d0dbf179444d8a6316c228d465b8b6916ca616c5b18c2b0dbe600482c840104b20be41fb46df96d22d94c2d88c08db731240e780308daf0ad4a18453f97062dec37c8039007a015c5318a612e1614fc447943b08ce0c3491c86371b8e0e2231bc30d07023b9c1c44617a79e54ea2a9c6f31bcd139e3d7946111922aa21bdc49d27c10ad636f86e1007e23d415a436d8ed6584a15ac6db167e0ad42a9853d18ca1b6c02b837b1e821b1447b88f318ca2d845b48b0316ca226c5318a61196e338c4fb8e0520f213642738097015234048ce836d1f16580c5688ab70fa222f4351839b21a9154e36d8b3f0a7a0ad463286db00ae0dec7a082ad0d8a2d845758b030606135c44d44e191ee2d9226bc5e514c629844f389f70dfa3814b2c907886f72d9c36d8b3f0a7a0ad442086c506f6447c26c8bcf1c090dee44d853d0bca0ad444588f31082319437086df0d8a298c5308cb713ee381483c84d9012e498416487af0f6a1edc2b586872bbe2da45758f8b1bbe0c4ca7d8a9886db179444d8a6113ee0104872800f13da128452243398fc64b8cc1c42b591ea2d9c36d8b3f11ee0ad422c86c50a7a2d945b1889b14c629a45308c1513ee41e470285e506710da6b858b0a856b1b6c59f8b670a7a0ad41b6889b108a23dc44586e10dbe1b6c362805714c6298464b8cb713ee41e4702809709b20b0cc4d85e511e6222c22c875f2ca60decb3b91a916ca2d8c581836916bd0dee47395ab195213721b6c53d11e623dc02b86c506da226a15acb67113614f402b88f3108a23dc44586db08b21b1453089f71c0a13647e7836d056a363426b8754856b1b1453089f71c0a1364161875f0fee594c049837b056a56f21bdcfcf061e2f0c08d837a86db2d8c53089f720f23814534897514c632dc64b8a2109b21794422888b055a2d941028b1916d20db4724931d09c23c8488f8759156e1a8c57581df072a029c9b88be08a7b015c59644dd91365c14530437b801e1d6424f82c90d0e0ffa1b6c7612d3d0da644d8a631442222c37993051b5236ac4f384ad05f20c2c181925528d22aaa19cc09716c257ec37c84e909ce279c0ef8c1d05f23dec57542c38eda635215aca6113ee298c5108b3f047617943b681ff0c5213643aa423b96c62d7c5688e57156d08865b08b2d1632507459f4205a55a2cb2101cb2d1ba62cfa02bc8f700ad07064458d2e82bb3ab45318a61196e2f441ae8af7158e38ac570411d8bb221d208bcad70d2502f63b291d88153223c2338203062e0e22046c3b30036624202fc2eb2cbd015e0ae80a9023a) (ReplayFast.packedGroup 6 0x46d4191840f13ce24a42f98a0a98c31d7c3904c43877a3f9a619c77518571964a214c11b14e0084604c08b07861974a3e80fa97f31a243de98c297c7179c5ae4bd78166547492e4bcf861e0d2495f808b28812f1e43f972e8347068c43f98530ea620f43d287bd007d239647188e502f12eeeb3094fe804b015c01298e52552219a5bdcd4515062dec5628b810df20a6c6634b7baca22efc583960515592b5606d8644951f0ee480d463380ae1b6444886333149299637f89e6942f2d9c5b280570d8a226c5308c89302e2daa48dc05716d520a65c497351709201659d97dd16ed1d8e98286f312362e4a2ddc841287514f63b091548a172a3c9c08ac888cb073c624443985b224c21ecd30d1d7a215a162c7d123810ad669c835a84e712742834237812e0d8a02bc8f500ae2d9a0aec11927d102a63f8887480af0f6415a8439058a09cc8df8457056a0b1421c83d904e623cc02b80a9197e2f1c3b18111100902a60ae82b508720b141ec827311ee46fc237847100ae23cc01d888d046e31f432180a901a6142c32a912f24ae35ec34686951426345423283491136298c64b8cb719c65afc532450b91e60ad421c82c507b209cc47b80a91606034c11b93830aca22343218c7d02ba46fc2398471086e2b5407280b301be003ca738ad10a16071412b450bac1a57d468b8a62815310e415a888d046e31f404b83d911e60574162827311ee46fc21b80a92a963e7caa68b0315a257d45318a611a2e2f446d08af6846f0f64479815d056a10e4162827311ee46fc239847508e210dc01d80a909b213e42dd850520e62c0c56a93e10d26515c004967f042603c40108c9115a2226c5318a691a2e30549f98b6082bb0ad421c82c507b209cc47b88f300ae05742b48237178d057621c83d911ee23ccb29850b270615440ae889b14c628d45b08b631f6e2d920aec2c508720f6415a827311ee142c9c18565111a190c63e8097237e11bc238843711e600ec29e8655225e495c6bd868d0d2a0d2444d8a6302ba32dcbd796bf15b9172659c8b351cd62cba29ec88d0c8631f402b866901664974007875103f61e32285c8f3058a0ad42dd850b0d110f6621c83d9058a10e444682b50a7a015c47982c50872223415a8451237e55e489888350b7e1a243498f1d0d2a044c56886c30ae61654643818708ca226c5318cb716c217245c68b8315e61be446182fb13ce4c7c2068dae8b9310e416282b511e611448df85bf0d121a5444d8a63196e2da4c2d88be88cb2ce45998e49166910ee3ad875087b3223473d42c58872223405482b5007e10ec479985508ca034c16284690182340463e864707b2172456a84f50a4e29641c18389075a12041068179033604348b9872887b3030463e84d908d246fc4148803142e465c34a93092556003a162c2b5087210ec054888d007e23ccc2a83d92a924e0c653856b02da003c3468f9f05892996552989515ba06a403787290942182a1ecc439056a02a4446803f087623ccc2a846507b2116c8df85c915aa034c27a954f1136298c65b8a650d2a5bd2532c4f525561a343de800f02da04342b187a50c8e00c429381c90e511726c2a888d00ae02dc39e8c7d251e5a8c28443d9887210ec02b88f3056a4f34054888d007e6154232845b11ee299456a83d9237e200c9e9889b14c632dc5968b7b09b255249c18ca70b92003c2b1816d0d1a1a54361814d02965c745818bbb1f062da25ddd02d17192dee44d8b6114d230545eb4ad5911a015c33497b494cb61544468057016e1cf463e928f0a12210e509862f29fd1cf605b91a688cb0ad40548843087710e415a80a9007e1cf48df843b08c914ae642889a887710e47f68439056a015c054888d007e1cf447988f727a646fc21d8a6515aa4e0c65386432bce02dc0b698db0cd21a34006875f142634543ab85490a561ca256ac43b0872223447988f70a06553c56a8b6894cb10ec15a84390152223401f873d11e6015c47b91bf1006212c27e9383194e15440b6868d0d2a2992425c89b14c62884102473d82e605bc08b8c7c887723cc21d446591ee212a21dc2b50152596c02b803f02324fa4346800d1426618a21ccb67056a10ec2328439107e02a439e4ad7996e3e2a39ec5692e861ed43b1800904f110e602b88f308ca10ec05482b50872223c596873d16d129b61d780b5030203d48008f150cc11cf601f889b14c632dc73296031f16087c5688695117a4c2460f8a591d6a2a6221ccb3f00ae10ec23288f316d20ad40548843165a2d8447b85e516062bac01f8b650606054444d8a6314d2298465b89e7182a2f444fb86fb0dfa299c21c880f0e79299e7c89171256110e61818f03182236e439e890103de10e4052836291d31bc4735970a90875c1cb7245418342082a29ec83f1d451196228843b0a7a21fc232883f0a822f1c820957b2be1119623282b5087655dc054803e900b55ec361453d88ca618421d4465887602a415a8465107e597401f940d0232253c0078e3b1811119605482b511d200fc2b48c6088772d9c479843b0a7a2cfc2328b611136015c15a88f7165a179422b888f11de200c5318b6916c620145b2453d887614f402b86d68dbf4eec0cd82128daf2cb45b186d71a91137626e8b7e8a7b2cfc232c4e100ae23cc21d8b2d08a2214c36f443b91ee2d9421d82b52e6e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a297c0590112186cb8d8595285d02be02c80af26b202240c0861b285e032c2ca8a86815f11e42e487810a1e1dfc3bc8059078a006c05792dd019603641898d5b0e95143e02b8492815f17243c087792ae61dfc23c8059078a006c01d8039015e05cc0c081751ea2018404280e3005e23a426c85290a5e143c24e859b0b3200345968bad01e6333435d4bad8d2a034c35d89030c0a27ac64b88f31912298c7fb9449167b3ee444d8b928b3705cc07195732f36166c3a587b7085623cc6668bc9090a3fdc75382d70486567c41482f9165a240c4f38de7149a2d1cb03885891d305cc07187810efe1de4474979d0976151c2c885930b0e5e6ca59874a91d305cc07187810ef21dfc31d88e90a8e4f3c2c8979b0e9523a631d800d1afe358cbcd8b3d080223a259ec1c30622567a481c5e70bca2cf23a5cb6716ca2da45af93d51cd518ee0e183110856567a2e4c47900b20f1400d863b007602dc05a81811c7a4d642e4800d2781172602c83c50c7606047a8808526b202dc23c80b5003638f401d92d702da05ccbce85c91306152c19f81cd068a136424e80311a3216442c9979b07f260944678ea70e9623d47fb95a329961d3c2f297bd16051d2e5b493d524de2d9a31dc47900b20f1400d89031ea2324431d803f09f213cc3a580090162084c24182548c7701646488479078a006c17493bb04aa070c0fe863b0166575a481c47900b20f1400d808900f6021406c89032f3a17242a584f309ea00fc06582e9311d240e00681c32576353c01f874b09f24efa2e4d79d0976313c01882ef19ed11e602c83c500361db468b8479007e13ec648854d00f616e46788ced019511e63b683c500364fec02c80af02e606040078f5109ee02142a6854b0b1e038e6279709006101661e2801b08f21db49fd80590076038c6838c4e80b3006c1e284790eda345c2e480df06fa195432d865f007e13ec02c8c4f12062eb41a749038eda345c01f84fb120635e4065800b0626356c26a85490bb223fa02cc4790eda006c02c8a6c9a2f07fc17482549a0f02bc00784f72aad038e06f84790eda0df41e2801b27f6038c1a78ca7007e02bc0b9800f090a13dc5d6c22d0ead29b627d85378baa152202cc0df08f2240c2e4876d078a006c9fd865b0cbe12ec2cb8595001e0c4c63e80591ab60d246bf840114da23fca81853694db0bd434888e89207240cb8b45c988f21db406f83c50b92341c1a7490389923962474cd2f120618de44d8b908b93197c23c876d01be0df41e2801b27f6196c0d481d10c6e10ac47482e9045a1722474c0570eda09540ff88e908b605d447b96e52b7e240e9ea8b5f16ca39ac5b348e9a9ca070231bc4790eda324c06f837d078a006c9fd80e30caa329c2e4822d090a116c68b45c9a91200fc057929d001d11e6071865501be0f1423c8bad069e29d42e484511c3a121473b957302da08b431b45c988f20f1432f80df0cb61954071801b19f22eb447988f7069e29d402b8d39090a090c1748b6927aa2d9c44d8b030b92298c01f8a6d16c223a45af45c980ae226c2e4926f14c653c464b85b70b82240caac4d3988b6115c68bc33d01952eb623c805700360f1406f8cf90cb6197c200842b1a2e06a447b8d2f113657bc5c58b3716b22e445b98cd9175a47da68bc01b078a037c32a97151a2e0c4c1a54d2f94c632dc5b48d27a7aa230a68bc0cb1a2e0c441a54d178072084c8dd4d0788f64eea23cc01b078a037c67c8d1708f20d3c215896e99f35d843bc8e3c88f30f1406f86551a2e0744683896f189e356cab78313019605cc73c824308f233e268bc0e3078a006c17a877f27724eec0cd8cf71a0e313a684d49910e9341e0e181d101be341c0078d17097634244b74d178386341c007865501be006c215956f019605cc73c824308f2555a684c01b0efe176c23c85489a0f074406f83c500360c4c0588d5b12de1dfc2ed8479038607442a484bb0b2e003c1898d5b12de0bd443a825505a2084a67cc6552ae6070c0e681d10cbe037c071865b078a006c6278031194e33dc0a782f50d2a185c67c85490942135400580cb0076213c47f959d11921eb267cc6550bbe00ec67c8a87019533e6186971a99ef329c12a848506ee084a653c03d00720ba412a8ce9090932461e2801b1ea215342a581830b1e3216627953f006111e61e2801b08f202cc27c84f5016e003c6a8803e88f30df41e2801b08f209549dd819b190a18ec75a80b103fa00fc279874a8c77084c01e80390c753216189830d042600e4065447989b2025c1e282f505d211ec241834f2aca5c74a079359035211e4189830d061e3e84007849d09e6515c4278ff71f8e20a48bd836917262cdc5be8f2916910da6982836888f30bd41e28d5b06ca59d43a78de12996562c23c93588e9f53145a6474b801e032c0e181f904a50df61e2801b14ea0df423d825486fb0f1443f834b03865c6c6ad946f003608b4642940f1ea20df444581ff0e961d3caab800f18fa00fc2ea88ff0a92165c29b437d878a21fc1a581c306f932161e28be988fa29d231dc50f09bb002c065437d878a29d42138415213e10a443f8d5b0036503c9ac80f11ea218ec1be88970426015c1688be911ee2d9c26e93d524dd320e0b9846a98fb02bc0c08f1498cb0e74180939c975f288497d81b1109232dc3798baf1b66) (ReplayFast.packedGroup 6 0x14be25d803f09e614da1b2c0af0caa016468086d7007a0b44167847911dd07de057865b0cbe0f1400d81f709b20d9467c86e905ea4ee40ef8b67113629a460a8b5f19ea2d821b2c0af03ee149c298865b0cbe0f1400d807b01d61e045cc836503860d1400784f3007e0df412a82f50e96015c47f437d845a2eb410943658cbe196c47493ba83ef0f1400d81f70ef20d920fbc0af06fa01ec6838c2303ee00f432d865f00b20f1400d852f11d2095436b93bb033634042d188fe86fb341c61181f7007a02bc32d865f00b20f1400d8cf91e2a14bc474837d0dae11d46544d0780b20f1404281831e29308e1e2801b18461de471e8cf7861a51ba611c05900360f140c080f1007202bc32d865f0a5e23a49dd86d7068a2eb622a8e7891d30bd4374c74b0dbf015c4b746d7878a006c36f825483ef02bc32a865b0cbe01641e2801b03ee01ec01f8cf9190a0ba48ce86d70a5f1dfc29746d7807e11e412a8ce924720b2436b85db10ea165c2a446d78e96185c02b95792cea1b5c61187b083ef02bc32f86e903ee143c01f878180b2006c1e280f105d2329c1a293ba83ef02bc32d865f11d2006c1e281f7015e196c32f80590b461d2ca6d8e3c8b470f1400d82f10b4600c2374c01b078a07dc057865b0cbe03ac67c8c850dd21d2c3bf85a28dd3195423c865b0cbe006c28785a30c2e003c25d86890b2215222d1c01b0bb615241bcc4bb001d02be02c83c5003603dc67b841d011201ec0c080af06f2168c0fb86e9175a34e43c0805704ba143c6834d398b46016420e818100360f143b68d17007d1e063c08d07a5ae152c5d4858f05e200c25d6c05900360f1407b807b06f210740c085a303ee1ba4057808919ee003c27b849d175a341c3c0c78111d1341e02c841d00360f1407b807b19ee022405783790b4606040fb86e9001e13dc24e8bad007e467496b89831c7a073401885db0e96309647a896e975b015c12e850f0d124f4496b46e9abae19122d1c37900b2537c374837900360f1402c80f7011233dc2d1805704ba143c5d682ef006217542ad966d0a9d2eb6374805900360f1407b808900ae0974287807b19ee09549dd819b001e0734279955700611ba667b801b0eda13ec2a685d5006217260e682ef2775168e01e8059083a06041e2801b0b921e0477985a309065754c4945c9815e016400d83c501ee01ec04488e90b921d2c1b2ce3d061a0d922e4c3c500360bd42ec8255277615340cd84f3001d0de6057805900360f1407b808906f23fac3bc877f0eda1e04297c50f0e950de602c841d0302006c1e280f700f611e40fb95d700360f1402c841d030207dc67b83790a5d07de0e181f7007d14be00d83c500b203dc249c07b001d0de623c800d007e4674ac28649111a221c37684931306555cb2140af80b210740c0801b078a03dc03d808919ee10ac31d800f06f217240578031039a0bbc9dd93870eda1e04297850f24fd172627a84f308f31ba402b86ee86f3006c1e2805901ee01ec0448cf70c76003c20e818106f213dc279803f233a166c47d84788b37015c12e945d092607344c1447980b2107423a8059083a006c1e280f700f6022467b863b001e0604279803f233a13d427b88f311f2225c9cb801b078a016407b807b011233dc31d800f09ea10740c084f3007e0ba421588f911e63fdc9538ccd09ee467424e84d92776567c126877905f2077c16882c90f6a20a4ae7917b165a240c93c93c716f90de600d83c500b203dc03d808919ee18ec007842b0c8a02bc01881cd147644cc177960b27761db410982c901a61dfc155801b042600f4c208e0100c24eec3c08b2d120627b45b340af8976152c2a3877f0baa61042c888ce80b30f1400d805908f217243bc87810a1e02bca9180b319ee0de4215863b001e13d46128ee91ab60d1c06c81cd048600c424284bb0b362eb42a34c2580b211e42e487810a1e02bca918cf706f202cc31d800f09ea23cc05b80b900361bb4297c03d0b6e084c2a38a3b097600c21bcc52f06f2166e05780b7016611e42e487810a1e016467b811f01720f1400d859b184a0ba4167824d1476070c018800f09761584a4f4c25807e11ac27c8415061e0ff413782770062003c25d8f668b37116401f84f91a710de629780590b921e0423c80af0ef2548c05b80b30a1e1dfc1e2801b0fee341c007859b038612841bc81f7007e34e475396751136298c5108c2527aa59e269cc6e31cb9341e02c8cf7015e02e4a9184790b921e0428787790036003427a8bad0a8e12ec6278031039a28ecb96821299ef0f140428c9183063d425d6d671093e161c2d985708a5f02bc05b80b300b20f1400d852f0b3613d42a3955500b20f145438f5103063212543c3c5010a0364071459ba536003c0e181f7007e13e42a385d5189e0d1a297c0af016e02e40598479078a006c29780d90306166c01f8c850976003c0e181f68b3700f42cd800d0976084c51d80308b374a6ca40452f815e548c2e4877906f21e0405c80b701661dfc02c83c500363d4404280e309765e740e181f7007e23fc44686e328bd02be2e48059078a006c05780b1061a14bc2cd808501b22a1c215863b11b65e740e682430062121425d950709e63d9a543c0af061a14bc23c85c90f02143c474c77f0ef21d2a2cdc0af061a14bc23c85c90f02143c3bf87792ade)) (q (ReplayFast.packedGroup 6 0x7a475c4937997e15a436c8689028220ec7ac8a19126e2f243174e6d9d8e17b4364921f244e3d047368bb09f0313ec7e242c3858600fa7bfc29705ed3deebc295870d213dde1d490f69ed70c0c42b88590b9a3c6cab391c917611e465308c8914c6277c3c84f67801654aa7b0c19b041534ae3648d2b243d3d46a42942e982f3a2c60b8eb6865b06c40009253065a04cc8044489920a428c24486069e9f427c3da4f4d912221145208201174231140b983850a062962026d48500993d0646a82bf11b13cfe3bc8d029ce31b247384f2995f249ec5734f238b2e185278ac3ab06913c160458bc89de7185430c8597172d3b9e187842129624b3276dcfeb17513b5658d87b9163d3b2e35087c7117d26ce198832d02660a544d94eb7872a07a49d14ea39a1e207c2d587389d1b32a42e546a5805e07521adc7e30d4903fe07f826286b329845e881e9072a29a460a873510f20d7c1ad815f0df61ce44e789f712ea0d6405080a522d2240483880ac9c97222ca8a4c1d98ce17b46c384e51c961b2c60e4e7d8ece496a635d2270d9231aa73dc5ed0d92395273bc7b727ad39b60528355211d397e015826f28c129962f78a649c9f1854340849e9c9b4014c264e498c3616547554c1d814a307439c8737101e416a71fcd9b0b622d6a71dc0b70166092c0074e37912218fc0ba989a9c6b0c341de981f1952081c6e34e2daaa6186a6f3d4eb0909354618683111af654746a84b2b91f2379a58bc88707821dac45c8edf11fa193c58b8b5711f22caa715c76b061a4fda595cb2b09662d6c45694089ac313f46fe8d610b726292703c885202e513c3ab4e01a12a42c405b950294832e8428182010ec22244c29884525a6003c18b8a051fa235aa435c87f077251ba3ecc87f01164a8a3cac595069a572c30986bc8f03181459d4325898a18748208726808f32dc64b85e723ee22fc30182950266160c492890d0052250c4e38a410f2a011c03983250f0221ac4f340478006011c38384b88f2b325c2f386030b06277c25984a50fb21e040398047008a279c3ca94c88f03325c3018583217e1e044804dff80060114a6490fb0b4e155a6fbceab0c3613343604de7910e19746048b9b2a7a4b642ca86c09bb700ac3604dd78bce36da6e3ca5f00a63ada6dbcb2d09ae180a6d7cb3f0bca2cb26d5c6c91c09363684e8057120736344818b289b533f6c57b4da79f762e526d1cb5116b61f045aa4da1a3ea181c6cdcb2509662dd26c6c9031db5231646c8a83150227ec65b8629118a2d2a6b1c31302125b0a6aecb9522922352271c1e909c6203439c4d5182ea190a63ec6490c8605d463e4d4fa952525269ccb0b160a33ec58343f386360fca688d5e50061341e3278887222a312a67cc03b02ea344489d4c7da4ae030c30c800b0d6e134263ac8870c3654ac029800b189641a43244c238cba58ca5d6c7cd26712cf663a847521ed29b60e98030945f066c80c4983840231a2474c5f90cba45846ae44df89be138c5d948db96ca2d845178b6a915b4f545b4486ba3121bfc3ec478194960bfc3ec877b8e02279a3b1c76b27ed1ba683e88ac8cbf127430bd8970add172684f8e2c8b4705d423c455396764274303453b9a8e2ddc5a6909d0aa62e2229bc25504a60bbc0ed437d99e22e8422a8c4486f313dc25f854886cb00c465d8ed483ef298c5408b3c815f006c1e28d1700b20bd4ab093bb03f600fc0c080af03ee00ac1538299054a54840b4844f08b623ec32d86550d8610dca158b6b1fee23645408cb716d24f54b0141f78036016417a83c52ac24eec0fd80af0062076c0fb97c709ee12fc2a4886b18c107de1e2807918f902be016802f0bb6076c26487f93172152202cc3c50036016468381f70eda345c9fd8365006202bc17a956127760de401f818101e201ec2d184f72f8d0de62ed8a6d1062165c43a40af80b20f14057807b1e2a11f41e280af00f60cf2057cd0706ca00c40fb83c500361db49fd8379015e13dc00740af83ee0f1400d876d27f6003c057801b03ee1db432d8e590c2e19ba1b4c4bb0a910d960fb876d0b9107de68380af0caa196c32f8059078a006c0fb842b11f60d943bc853b0a620da4642803100f603ac0e68a3b0c76038cb0c945486d310ac1e283691ab65c74189800f093e162c8d043698a1e10ac1e280eb06fa0ba48ce8485059e0b4c165844d08b209347fb81a928c20da21bec07b0c76003c075850f08560f1429b821306fa23cc37386e91a360934091847302f11ba628788f31fee00ec42781a90486121422783691792166e2b087ac86d320a42cd889b06d229845b691412179166e5c58b7d16e64c2c5c9437d80f618ec1be800e8a6f236c121848508aa0df666b803e86cb07dc2158d07015e195432d865f00b20f1400d836505de0ba4018837d00f618ec007852f0a6e1dec11688f32b6a11541bf4537861a0cfc4c1437d885601641e2801b1ab63c54b8e8313030214da1b2c1f711f610ac68380af0caa196c32f8059078a006c12a93bb03be06a40e881cd038600c41be956f1ab63c5453a86d706260c3c0c08365001e0b4416486eb2aae1364a30859b1fee1ba48bd87b72b9e1d8c41446e99fee233c2c587b52b9e20a48bd87b90ec50df668393bb039a00c40e183c5003609540fb842b015e01ec07597c7194e0df42974537801e) (ReplayFast.packedGroup 6 0x2b2c666834703865642666c891062254743244acb912210ac1dc80c302e6059c24282431aa20d1a3a2c8911cc91bae37594f929fa55bc029922c8dd723cc47c81a703ee10ac1dc87450dd633347fb834f069208cc1878f0b1596226c5308c8913ee235446c93db100610f43ac84d91aa93336bea8ccc8dd71d140fb88c911f623cc47c842b034e0ee4375834f2faa1a34b4a8a168dd71d8415381c30466139e46486eb0d125cc42b587a90f4a139c00746eb8dd6285c440980b062600fc007856b0f791d1647988f903ee1db400f8761119223ec21581a7077221fc3a28a750e860d1c51d97d503863334348868d0b1a35fcb9886eb0b7a3f040188a451a8907de46488fb11e623e421581a7077207dc43f8893112229d443583472faa0a9c0e18ccd0d221a342c697310dd616f47e080310ad6351601f8d63001d33365b38ff71596226c5308c8913ee236421b8ccd1b7e4f6a374c397154107de47d88f303ee1ba47cf8881061a0c4c94d951d314a00ecc628e7e949f192c32384fd0cd11ba64408bc911921ba40a1807f2c2623ec47988f908560ee43db8311061e0c34007951d06821d444018c5f090a0b5cb448a4f1506351442c94969a8b21645c74c5f82ee3aa2374d613179210ac1dc834f06925c741878313001e54741a0875702fe08b47e241f7919223cc47c842b034e0ee40fb8bc92c261ba41a783492e3a55bc1878313001e0d040bf814f02de04342428ff71e1608b4565875310063842374c1a711f207dcb098bc911e623241dc813d00fe050c4408311061e0c3419f800f018e5a543738ff71e162b2c1a08179086e351a1a0c03f244a45e20fbc1f711f623cc47c842b034e0ee41a0971700c251bc72c830f061a0c4c94d86e9097e5a64c5246e98076625cc62850127c2127c7fb89031e16128456586e91f712b2e5538af9169a2cec1cb80a11cc51ba654189ef0c0e2cb21a0c38718be1fea0fbc5970b1a07dc440969d253507de0d388f90fe61fa42c9858d0b2e199447988c911f607dc2a284f72a9d07de78288f90772007c68b803f11020be418787bd1fee240c7858d4503ee2a0c4f388290de61ba20d3c3b91596350c2cb858d0b320d040d3842b068e070c007866f093e547447c92509aa7201c5c54d2b8bda34aa0d3cacb1a86165c2cc83411cb216341dc87b71aa6100420a8fbd03f6070c1a5937d034e3f3c3fb87a728722fdcbc28881112622447364fcf8ece0bd41274fbd9aa610542008acb1a86165c72c85990b1a0ee4007866f093e3ef4280951d01120d1400f8f051dae3f3c3b3918c9f9f1edc5fb97851cd93b5e1dc876b1dad3c16a8394fc9cdb3c2c44d8a6314c232dc64489f711822e345ba8af716b62d2c5ca976d235639b26a9cacb07720d241a380830386003c5658c371596350c2cb83b922da163433785990c2a0d2404183470386127ca8e86669a870ee47f38c4f1a212b2e1dc831106262b2c0078fcf1e0a350c262859722d63214044833f1aa5350e7828acb1f9e0c4c188800f077239643fb82f51a8616342cc866f0c3a022419f95c69a873c145658fcf1cb21fdc8b5887f06260c4400783b9190a00c404482f1003e13dc6a14f0595963f3c43f83130622003c1dc88fb11f23c1472c83871fae1fec64282a70112402a7ebc58d0b3219bc7eb500b8ff60bbc12b824f003e07fc27b866f0ea2625c42680570ae13c161dc84c50b2e0e1c3fd8c85054e02246a94acb861a0c3c43f83b90ece1db43b58761159612842cb893b20163c141c38c852a8e022430888f318fa3fdc785889b1f7f298c5308a2119123ee4b1b4f059e0a3efa805c76d0ec2165c26887670fee4a5c7c28fbf0e82022400f8a3a95971dac3b68acb0b1a16647eb50098ec21d9c3fb83b90e8e1cfc12682e925313f5e1898311001e127ca8e925095971d843b5876d0ece0c4c186830f062221fc1dc8c4f1fae1fdc1c387fb001e32141778089003e28ec3a3849f11e640242b88a172ce64944565868ca01300ecb95818509093f5e627876b0eda1d9c189831107723efc0458089179200c400f82ef147607fc3a3800f093e159c01f88ff08b65b947eb84849e172e4c5518b5915ea2c345a486c90bda3c2c7d54ff394c6298465b8c89117e521c5a54fcf9f7e0cfc188887f01162f2404480830772003c6a98fcf00620bbc12b801f09ee19bc7edc7a50ea1354e2cb84bd0062007c6a94fcf90fe584c017858d2532127c337874d003e094a7dfcfbf1f7a21fcb098fcf28e23f427dec3b906925c6c8208fbc9fa30ee4a3397172e36200441392989f9f3efc1dc94670fc62f2496787e91d7e356c1a78a752e3a2f3c189800f24d2187425e84992ee21d5c41d822d247205fc7e2c14f02de12127dfc3b928ce3f147df8fcf11e62f2496787e91d7e55bc1a7814f179e090c242816f08d53f163b087670772519c41e81ff1f8a519c96787e91d7e29d43ac893b0c393efe3b387611f7e0ee401f883b1f9e2f2496784751ab604ecb8e8e1d0626003c2b38fc69f9f1d843b383b928ce3f163178fbd10013efe1dc946702fe2f24642862f1f7b165c30e4fbb805a459c4c34e7d83be39f27dac8270fbe21d42c387ac9f4704343484f97811618720acc13702b13e3644982010ece44625fdcd8d169a61145fd95f29f072cec34c8b5c9eb32cdc34c8b58997f))) (q (q (ReplayFast.packedGroup 6 0x16b637d903486e7132c1b9453b82ce053a273c4f708b712f42a2433dab0a38dcb6342e98e461c840e98cc4850b1d7c11c4249854e075a11cd8c5313505a63b0946e81d75474282803f082a113c08a8e1c80f701ec442876b01d65754080816903ef1634a1f8fda82d301ec07595d507721dac44288b9034e05a42cb81f70626003c24f866f0a06198a0fbc7e5005e00b4aea925f2c7e023a0b4c07b01d65754080888506da037c0d383b91fa205a41a3914b054e20020b4c061115a1edc189808f0056200472c84a1165a182c4f78a77169e4bcc5b44101910a1dac47a836d01be069c04a963f001e0d042b587bd0b3253cc7e840eb80f6037c0d387b70852313c820841522e616340b488850ed611bca7e841508020ee445c88f5115a03ac329801f1dae06a45af8b19165a2c5c25985e70c0627c4601907e81d722b47fb8b691206230453b8a7113f632249ed80eb09b21d4440181f71c3257ca075c6291fc6355203dc0df034e1edc075807b0802313c82084150b1a0404442876b284223d423794fd02d2240c7fb88ad0472200c3a884d916d62314bb688c114ee29c44fd8c8916063eac6aa4239915a2da47fb85ac83ef2d3470c8b4a82d30dc461b410180f6313c2c68415208210040d3805901be03ac8b987b702020dc43db816903ee0924bc2823884932e445ba8d9b0e86226c43b8c0483ef1edc0b4806104722e445928b751136298c51081f684731edc0b488c114ee3a4466f889b16e62c8c0fbd07f03525ee2080c415189e15cc2008059064208540b481f71136298c5348a21196e269c52888c1171a2c945ba8b5b1b362c3c6c5907f0bce5a6c43c86f50dee5aec142828b07b60f8442c885d0202040c15f85cd176507de5c88b590bce18ea0b4cb3721d62ce203dc3b903ee01ec0b4800f062252f20b4c16903ee01840d3805901be03ac8b98fff0f6e140c24e8239054e0cfc3178249110222143da82e90f7a5e1413a8c2c85d306a429d8903067a2cb2124c749110108e60b48501093a140c0fb80df01d645cc02c81a707721edc2cf82e9100620e441e873f0e9a00fc129824f01da0bbc64a862f0f7a3fdc4818239049223545418a8119be32dc45f889b1eb10ba61dc859f02d207dc22d8753068e1274280800d01be0ee418787b514323f1c165900905d2309a22dc169093a00340ff9373061e3f1a19ec63b113627b45318c9723ea1d2a0b4c1f700f6069c02c80df01d645cc7ff83b902d220ec273859f0eb207ec76e800e82d307dc03d81a700b2037c07591731ffe0ee419e84e70b3e1d443ac876b03fe05a401f845b11fd1d2e7588b508e872e4459c8d9b13d9167e43f834689cf0a9c0e18801001e163424f433d83ee01ec0d3805901be03ac8b98fff07721e9419e887f093e51fc1a3433d893e553a121c44f07ed07de1dc834f14ea07dc0c08243200a1baa121c1f703020ee406f80eb190a16348b994670c5e5c740d38243007a20ec2e092991eb6497c3a54243ae3a0ee453a803f0b3e20f40ff836d21c209d447f80572dca048423c951d17ae5e420fbc3b901be03ac642858d069e45cca33862f14ea069c02c8fff0f6e0cf41748243045a09043a9875730a603c407d880310721e9c782803f2f3618e40b9816d07f62dac4568ff703ee235469a976c867b0ee419e84e68dd71d4411987588c772e2c5b98f591d322c8a2cfc2cb21c200fa273c3b9090a5c7402c84e706910b2ea2382cb0f1114ee5c88b2516ea2ce444d8c2120fd139e0078437061e0dc424f94472a3a1ed4401883903ed09265c98b5d167620149184239972238445ca41f796d622b47fb88d529ae2cb454189ef1c7d03ae016802b08520214ab2880081bf0ee421581f711f6037c3f48bc90fd6060c7dd808527320d3cb8e956f061e0c4c00788f31192053c0758485293a05bc23581250ad64382075c2e9048609041a0816d01e1037e1dc81f700b223e421581a711e6232406f9467069e55941a48a752e3a55bcb9883871ffe0c4c94d849f01d65474124866123be167a06fc8c911e60ee40fb805911f210ac0d3808500f618ec7ba80df19763ffc11f80eb10fe0d1c153973104723cd42738a170d11139e773811f0072244a11cd785047103ae11f800f11020c3c075849d16ce0dc444d8ff70dd508fe448951d01d71d4464398a481bf069c0fb8059010a32ec7ff807b0c76003c46488f3077223e421580df047e2244a8e849f0b1a038c54380eb0c9108fe0d381f700b2021465d8fff00f618ec00783b9085608fc1a38881054e1d0cb98849e847f07dc02c81a7010a32ec7ff88f311f201ec31d800f1eea0c3c11f803b007a30b411c423f867e069c21588f903ee0ee447988c9010a32ec03d863b01be05a411f803f05d21214074824c847f10ac0fb81a711f20ee447988c9010a32ec03d863b01be05a4187887f00b23dd40c0970909ce08e67fb8ccd16cd05a60ff82391cf200fa06fc07b001e3dd40428059077210dc23a80df1a360d1c957972b10fe3514330853b0eb208fc0b48ce88a770be426c849d16ce0dc47fb853a9a8b547492e8c5f19d1037e02c83b904920cfc06f80f91e96198206fc3b901be05cc7a592dc999b1bac44d4acb8ea6614c4264745954e0e5c57c46eb94c23efc6448fb9100907de47c81a703ee1db433486eb11221d1472d842b0772) (ReplayFast.packedGroup 6 0x5dd2345c05705de11eca428acb045a0d1c1a7929b20e63dea29bcd7708e653f20edc0950a7e185c32c801f0c9e1dac44283c70a6e0804442876b012a185c32786590a7e007c1e3853703f6077c47e821511f2015c34582570352076c1418b9d17122a9c56f8b77172a2be4474838f25f626549a94b9d91f2594c5b4865916322d945b18b5f100e4bec50f8c03144232245198a79149a235c8eb9677117e5f8427882b7227d1a2e04a88f911fa0b5c5b48ad100ae23e4b2985f9300a2d945b18b5f175e1a2a29bcbfb0a6d26e6a818754811f1dac1da808e8c2f0f1c8ee436786ce1a4c7cd952a8a7f19741e591dc86f7195c05b9242812b014c4338cc510ce014c70788fd10ce22143b5805711f202544dc820117f6185c29f985331860dea4dccb6b16d22d7cbf989b886f71dac44282010a7e1d5c1bd901893732bac5968b3f0bca60145818b6516c618ce53f8bbe8c2f00e401d884d16d62da45af8cf115d62d8c3798b3f16ca2c0c4038b2d177e179453f405391fa014a11fc76b076a3b7cc5b801f011f449c6bb829f03b5014e047805310ce015c04a88f9047e14fe3b5831927ed0d9e005803b06cd023e02b8867011e14fc006876b110a547483498a30eae0804800453f91f2015c047886700a61dac44280950a7e13dc3318b6920d637a483e453f8eae080411fd07d1bd22da2047c8670ed6221402b800f0a7e07ec4dc8753109a0b1c04783c73139023e02b88670ed6221429f81fb0ea62134163801f078e0952029c8670ed6221402b88fd20e20f04029808f318a18ccc5286630a6613dc9fd800e811f014c047823f0d25023e43388fd0ed6221402b861720e600b40478b9c847f014c43388fd0ed62214bea8b9d20e6015c43380532faa2e74006907111fa1dac47c93cd0cde08fc3314b9da5362e74007507380ae157c30b405380ae2dac433907300120c4c83f925f00a653e402b809515d62c0c47c88fd0782420c76f8b65214a2da45af8b630de6201c6d78a7ea14b10f4852509d9506423ec028bbea107420c54190a7177d420e7488204a0ff23e402b886711fa0254200846f29fa41f65b5965316d223045388c89300a5a9a83dc695040541ce1e0802f039a41cc1898c4f2b9941ce015802f011e32127ffc3111ffd30b6616800ea0e32214959506b876a477282dc7bd08f12e761e08b9c8c2f416cc668616a0d3140c3a8505b8b7e2134bb28039244940e61fe8f2504f540d61678210a06302b489e502db09e2a9a80dcaeb156e2d8cac68b64a0172d7c5b187b916c93ea6321864902ea3ea437690098b7a1eb2543c777284250441e08a86a0034004426803b1cfd40067f798149fff0c34189951d28a13f8ebcf95d89fb700fc05a845520013f5e5a985e716613f4e55a85e7156131f6321864918fa05d492b861a9fa357b459d4851807600e4428450b95c2142c57e4fc582824a141fc81a504f502ee05d800e97c72f8c59d4fc1a242198a7dfcb430d922d4a7dec30f084247ec1fe8055027a3b9a104c891061a4e4c05c8eb504113eee3b898769f6311ec43a4f65957a1f0455c4f5b898a1c9a41ec599208220f27a2c65517451e5618a82f705820fda0c9c6fd13ce064c39b43398fc6443419c8794999b0c446664ca5877e329276bc3932e81267605083931bbe267480f4ebb814231aa080c3bd11ea0254a61801f1d62074429e8e591a2e04046238fb12dc260547a2884c9bfb3b6c3214ba98ca61dd46fe84fd20c216e45d44eb1801a60aa754c17708f139b604283a906911e563ca88ce9c7f3c343164e1180fe003a292c5252b1136febea83489b1313645d04d63812e31aa6aec5c508f1355643f98689aa329b41a34cfd910e3c72666c30f06263e6ca244cc58ed6508264ac5c102ea00fa643c3b32a3d2fee006901881ab4e7c03bd8eb2055010e06a80d7008601da3a0c00d00125f1c3a087228f9f2fec56f41599b12298c6718c9700de0e743e78c8713da344c43d8158990f01bc1ce92530e1a319419a813722fd29ee53d88be895724142558926984f0c3c1fe4c218f5e16fc3d94c1390763d92602c7af0f6a16342b64bd7875a332a5a8c45d23e12cf632e83c3011203da591c4371a9d2c5e5908b251636085c58e4a879dbe007a489c80b24f523163588866907b0fe4a85814100611e2617d98888a2b35745bf427d93f60882112ccfd25e506fe18692b8816722c40594145828a0612059c75d110e144410a80211bda23d45b5904f077a02cc575830d167a06fc0ef838507023aeca8383470692072c38e979d09fe3f0c32141bf8eba0ef44439541061a2d845b5904f2bf61ce476c84d9037e072c38e9091001e127c52286430ace1bb20dfd38d1fa6582a059cb6116d637b44e783210e0a144410a8021133225cc0f484e31bea21dc43c822505b20b6c0598a9900260e4c11391cb04fa06fa059c8f916d626644f78b2b10ce22b45968c13110e0ef4ab580f70306060423a80970166047ca058bc3160508965b08b6b1bda07a439c84d91bea21e443b888711f2144410a8021133225cc4f7878907262a645958867115a2cb441e81a9044a1454301483da2662c0ca0580970c911e260f4899912e608a45fe8223002610f40d48a9922662c0a3a6c5e723ea180c98e806d00ca47fa3a5c27723d11d0e410843f11ad18ee5758fab1605)) (q (ReplayFast.packedGroup 6 0x22b47fb8903079652bc06784851e320bdc16093f087973f44b52962b1a7e5e62123c4e3086e23d403f81a30fc61f743db8775115e0f2c28e88872d4a091cb1543cb80fe10dc3ba88af09c623d40d187e30fba1edc3c08653079522be3f294af1df622bc38d47818eea138c21b88f500fe068c3f187dd0f6e1e0444388af07970f2cb5248af90fe45cc3f294af1df60fe4815810f2e1d1e063ba8a1b08ee172c5818efb0e372204c458bec8797091c1e544e398661f748b988f500fe068c09387e30f6e2da45b58ad1156e2d945a78b6115d62c644058443088a1c6c34e8781124e2ec488d8def09c51e0616d840d230d1c6e22188bf1d26501453c85cf2256294481f89268ddf0bec1c697408a2b3fbc32142cba5ce031a13eccc32f8218ac6c380a115210976420883f11ca00fa067c14f2ae603c203fc8f5019e0c3c3f2986b257a1f8c0d187e722e61f743db8c43077a3dcc9d083490e3e01fc5cb800f07fa0fe445687a905963c74443849f1fee13cc13e8a77150622fc28a40cf8fc6068c8b987e50fba1edc12e80cf01162dac62183bd189e5c5c1868a1d069e304438f861d1f1e1a543278ff7079634d4bcc40cf8fc62da43f28c4f077a22bc18682f904ba1f8c0d187dd0f6e033c3bb871b069e01844568780819f313c1de88b9115a22fc53b8b6b048e2a1c32b8aeb0dde01841a781a915322adca35899912e60e4c11380cf06bd22be3f181a30fce1f943ee87b730d20ef46279399069222b403097c907961e0645f8a7713de1bbc5f187808ddf22b445f8a771bda27bc5968aeb0c0a47d443b8fd31fae2d5c4058df487972e545878b7f15862a94bb68af70606452476b431faada2cc212ed17310fe0974820814b2e95097643f81a30fce45cc3f287e30fba1edc4548ed9256e1c7c7cb887f1aaa2224443890327323fdc456825d117e091c53b8b4d13f657ca12ecb95161e2bdc5a58ac3133a2a92123c8ad1fee240c12397991a7e3f42123d647115a34d20d1c7e722e6015c08d805b1b62068c12e88c51566022c123871f0c3221fc457834a834736c402d811b00ae1f9c8b987dd034622143ae82471cb60f2c03d83bd26d64aec0078f750ad662648748bf90cc600847d086ef02d6052c07842479bd2553a0d1c0810ad643a4281957f022331b487040819122553a02dc7e300b636245b4405b95ae016c3f3811b1bd25a84a42805722e622143ae88cb11020f2c0d1831f0222020441b86192ae2091c3774d8995ae016c3f3811b1bd25a843db8aeb16062b445b38391233d016e6e58b670f6e1f8c08d8ad700b614ce5818ad116d2087c54c8b2d26ee101c0378a77213226341c58399071e54149b58ab715d606a47a68ba1224e14cc331405b80ae046c02d962c879715a441d8f4f30a5016e6e58ad70fc62b4402d8b68848f45cc0868fa30d1a1e94b34901680b7015c5b587b70fc6046c3ee82470fca1f9c94b917316ce2cb449b888507965f3ca2c8b3f1102060c6c486c521d2311c80c800f046201e402d80f09b1329c46448a7713f618ec6c48e049b97015c3f187dd1d052b5e02b87e30fba3a0c3ee8b6515ae372a726d76d2e8d372e4338b66854322541504ad780ae1f8c3ee811b0fce45cc3db94851bd223fc5b0805716d62da456b8b02935710f44d54ad79016372c56b8a809b9723545df86c50d1a04445758dcb001d29f686082d914f9388e95d8e11069137a62b584c50099372e4448db4823736c408d8f0e9b63015c3f187dd11fd046e08d917302261f9ca42869122ee15ac3d48bed07fe0ff489b888102ee448c31a8478823745cc089811b30fe1d2a08dd1730226328c5f687e70fc65c4408d800f2082052cc55411bae2215a43498141023600c42ac800e9a8b17946694c2d8776619a041c14b1d7e1abc04182991dcd17ee43b88bf0bf61c3a1efc39514d229841ac8c1517a227dca368db1014e21dc43c83df21763cc449a40b1816a02c46164c2389b2130424f4c098ec2037c8aa4b3d834e14f2595c3c91a610c4e04386b10c31032e04483c30cba00846048e1b167a059c6118b2b01963c2418984cd22da5fd41a54c23967a0f0c32e8e1b02ce308ca9e80ca988b0224b3e4a05931e3e1494187ac92e30bec378838d2079079e0f48971132e28b4540822323a2079c7519028908f066c10743b785f606dc6e5437b8cae0f2444288b926d623e418c837b228a62b4b25951d1d8a5a2c7278c6d012639343fb4319910a0edc32b908117460c644238a048633195c5d18505210205dc7b78c45062e0c646a24d77b166614cc628d769b83544422a8757047235de1bb94f699e310a42424a05aa3a18fc5024cc582ee62ca49bc8870cae49cc433837b0d1624dc1b6803e91d7015c5b588b900ae3dc466288eb2b2658c2475c86731ca185434a876f11f22d945b08b6916c6388c4754cc590ce22e4c728615290a1dbc7b8891b084e074c6e08d1b01a61b14b628fb8973b1a2c3c34995a90a185430c955f098e2e5a36fcb6121522daa345c8f903b61b7a2f0c64f110e0f1c45c41db812a23e4442876b0a7e185c32c801f03b623f41e093fb2ca61fdc68b868b04ae06a40e694850bc210041a2861d09422da45af88e9a1ce1c5a2f0c5e106263a222f0c1cd290a015c00790730bc2187424c8689302a1baa2f0d485011618440188bb70bc2) (q (ReplayFast.packedGroup 6 0x1d3204fc5ed0d96027c3154f4d89263e7407b445b89ea116a15ec737057a1cca4b8c3a922d9079e17d81b712e2079a799c07d01ed37ae32a801b011a37ac0c090811fd600fa784c69f1e653b7e34a8d929db3179c7bc4e3b8bda46da6d4c1191785369e2f384b32461368e449953899d3540c67487549967007cab04ca98d32011a3bdc3050ef52b4e0e18fce91db2244ac28643016e08e2104c5030a0a224471d411daa0621d2058d6530f6e0e2c76c8b691eca2b4c78498e3072a36a418688ed11263ad4a81811d0b7632a49b283811dbe025c01f82071f3a14043a888f71136369c53089f7244e368c04980b0823b2da47b28f0931c60e546d48ad311da224ca8396531db20c3475a950307161edc237847508e645b41048cb30eca0472659cf4d1dbe1794010866101f6018426b89ec84132da476c8ad307163d9478498e3072a36a4186846f22da3d3423a88ed1126541c75a9393017208241038da30bce4254a7b802101e2018424989ed09423f0a476cad316d23d9478498e3072a36a41868ed9071623b42dd93931966482a476d65311ee2da476f8f0931c63a9c56983211b4e226c5318a6914c2325c51a8c15191227dc7b98f4d0bca35147a78f97117a46a49908f6f0b062dbc5b6979f291e23b49154f97996e62127b9cb691e12638c6d3838b1db22b4c7b283951b520c34622916d035210047b94f77898e186a7b9c0891d4e226c5318a69196e30544618695285e1874afc84a126013dbe3e087d7173a2de27a7c6d3264d3b7e5a287c116812b4e5b48f652ca63b7c5694f4d96661f045974edf87363b7a78cc30d29c53b9ea8385ba9db33b9c76c8f65073e638c784c8fd2ca52b4ec438ad29dcf594c5618aa5073e3b7e47e98e29db32a7c3e08a9a9daf0bcc0184ec586060e54a0b4e89882a0c3c20f83a50896332c1c08d0f07f60b240d08a0f1a35343e687816d0011343ebe8816d023d0c7e4428867110e220c5c08b7f063e59447df9404837324945d681b90e2d207e687881f23d9247e9de83808957009c2c2857d0956418c48f4e71896621dc9808d8b036e06e40d89043123a24942c2857f0c16148c03780149cdb1d842874cb9913632e498f4e5b87220bec8e84e4f8ece0bd4715d0fd10e90c8e3788a21196e279c66c83231181387e1da8f4c9bfb068cb508bbb0e45185e442865309fa37f430b801c975337ec5d483c70039032e29f8a5b0195386e1d58a31061a14fc32e916f004211f470d4e0582e603126f7d0050f61372e32e93449b635a84984856b318a416a6c4c19b03a9334652c87628da31b446684bf59b1e2fd44894d8783521e226a5c0bf1a0d34d6683861a9a636094c324cc38cba22e2398c8790e620d7a615c1b10bfe292a60cc6af208d30462b0944897fb1a8c5fcc06d13fd2f0610380ba974f227c5318cb70d4257fc6504b9da39e5fb25bdc76106fa4c4a023cc97008e47d25a8c30100d20cc22ffc87710f617fa56bc96d03e512ae85687110e1e06c42554a918c9a510a543c5970ff9284605d81092b592396869807c91973edc33688be8a27144c30148c590a62dea258c78f096109f630f827c868300341a048af8df239c2454c0571c3d229694d97ea8f9f2e74287407b91fa01ea0e0c83903811e5618b8d4a87e304541f84781861a39b2377c31516a116ee1868f76824720e43d6410f97822962007c10f001d0426084800e822b045400740bf817e003a03cc079001d01f603e800e80bb0174007405580aa003a020c041001d002e0058122823f002c08f412580160492063c00b018d0026004811e8187002406140c580120312234c319047f38ac1d88f4d047d119e18688951eee02e49c9846908ce53847f794f71f3e0834508800e89c713e432a86448797179c34b84af1a750bde1dc8cf0848f1f8c5b4413b807a00e423c85ba81ab006c5d3407f8f6e1f743f181a301aa01fc45688f516d222fc7fb878080ff1f8c5b480910f6e1f8c0d1807f01aa22b43bb9421117e29dc4f78b2d15322d3c60c91f481ab02443bb85e1012203540d187dd11ea2d945a78b6116322cfc73d8b6a81ab1ddc61540918fba1f948b988f5012201fc3f3962d0762112cadc94af02761e5424240cf80c247d2048c09111ea1f8c03f87dd019e2e5456e8b7f15ee2b0c8a486ee819f23d43f187dd0122068c03f87b70b962dac06780d511b22a0c4cc8ad116c22bac55b82fb204103560d191731fee221c3278f8f0e32035458140cf915a2adca6b88bf216629dc4cc8aeb05f60e345fe8b60812323d43f181a300fe1f9c8b987e50fba1edc21b84e3048e033c1e586bb115a58b4a578efb05ee40aca8496e1001612640488b6b0f9e12140a788b5115244bc32488811fee2da41fa92ef0f691f3e2f188ad0f6e04ec0bf93f104ea1e9c01f85c70d8a5c7c3c0ca711912236a1e5c0cf09c610dc47a807f03461f9c8b987e50fc61f7438c962d295e1edc45682f7222e04ec0bf83f927e22fb413a87a9007e127c27f8b651fee1f3c5b4964528090bde45682f7235a0b0401e803907ee1ed43768d7b0aa24ff44818b651fee1f3c5b48a7b280a202c5a940cf8fba10dc47a807f0fce45cc3f28183019e58b41e494af090a0bdc16088a511620fec5cb956a819f0f248b98183048e008427184370fc6068c47a807f0fce1f943ee8d310d76) (ReplayFast.packedGroup 6 0x149e04885270ed261222bac6790f9622fc5388c8914ee27bc46a88d91e8220440ad8bb113b618242ba84ad0aad18265118609008a42b2314c88512dd149e04888f912de370c61b43ab985e2d8a18fc8d516d502465b5877511f2024418f871b077a37ec95d8d391206149c4568ff7212e2a0c54089fb196e18a4444830d21223a249639433012e5e7431583ab169518a67fb88ad120618a484b8a83150227ec65b8b651c822954578462995862e3459c8b87154a2d6c5a58b7f15ee1b248fe89fd2b85149e38d83bd1bf634e44818775257623e40488b6b214e4dac5e088ad1fee381c46a84d90a4e2a0c540918313f632dc31488bf169534e638d83bd1bf623e4048831f16d6219c7878b0317822cfc5758ab715320c0c21e909d07265daa664c43d29ad2f063ba8dc3077a4ae40e98cc918c22f042c987fc8e37400447c8091063e00745b5871b1ac238d445690a71fee34e446a471b91f2024418f8b6b1aaa2ce471a8b5b16fe37ec2f383b10e35355647c88ad01222dac6aa8dfb07622cb45688b4f0bce332a6aacff7212e34e69338a808e372b0c5c68add170e563457b40918122400438d80918eea0ef495d8d5501221c8c39081d3099212fc6668c4f1a7200c26aac775077a4aec6e1936b1bde381c27b85271aaa31826f7c7751b860ef495c81d326d633246308bc10a5a610441d901699931dd41de92bb099212fc62780311c22332238dcdef110a1dd42e58b03273e1c6a6f7c775012237ba749cd3325e538d65ad8b8d16962e1c9238a8313de22b477c4d61910e1dd46b04b5596aa1a645994dfd8992153a6f7c7230e42285426484bf0ad9370e18698a12535368e2c885469ae7186430a80871792529a6b3c08920e535563f29173189e34e6708974a9a2b193c443913b0c9205d47eb4cf1a56a213a2b6c7af0f6616fc2b6431f99e20c7c2fc8e0f10ce2d3a678cc3316590c7e2fc85e716d62d9432993af16c633c45b487bb0d3239045388c89248e1474443831f159e3ca437c928899e32d8c5b293af304635545b485f90f761a64720831f14ee37b4b654ccba0362d82661c03d2d312f061d8888528c662d427b950714b24d941c08383178200fa656c03d007211e46b94c998792330a522cccb249224421dbc5ed076d22ce5a78ab716c62d7c5758ad10bda430a1dbc6f3076d194e47a980485370a6c5c0453394d2298460a8c891c4a2efc69c451395d6423c5b543ab9606230c200974b2e3106fe3ae872080bb193c5b281bf0f961eec5af8b6307562d3c4338f0f00ba37f21d5cab70cae2a643278b2d07562b4460d95930732326458143ab8c9e2cb42f38b65037e1eec5b187cb16be1f443e987b716d608fc32b8653110e0c341d593a12b262c0c289853316c24b1c9c680bf03a622c43908d3f0986446c46b8031024e403a299d59307560c34443875d25721c840e996e11b82607c660909f018237ba289c3ab16ca2dac44388031016413c5b090690ea202fc2828f18837f2d9455b8b6b0c9e187c6b3823f0cae194c45f8a77131a06fc405980516c214cc2898b4e8a672adc54c8533165906fe327823f117e29dc4c68b650c3e359c55b865715322cb432981bf0a262d3c43385339e1e2c0c841821f15a2306c2038399065d144e45f8a7713de2cb42f382250c0636dc0308c1b094233240598721085245ca0dfcb650c9e08fc45f8a7914a2187c6b3885905ae3a4c53b8ded13de3a4432b8b6b165a22ec3298b63040a06fc5a785e7044a144c60d8dc3061a3d2c5b041bf8762195c327888710ce3c3c3ae85331ffe4aec6e081bf116633040e98d15018202fc3908145098633c436148b38762221c459803b01823c62459c30d0762219c0a288b32a0e4d9401f48b3861a0ec47878887007a1b642828cad260653ac4598da30b7e1a3cbea93d908523322459c3b11e1e38d4678875d319e5b5a11fc64f0ca6195c47e8b65047e2d8c3dd8b6b100e22cc9ea8f0f1606014c2e5864f1eea219a459c05327aa3c3c5818b6b16322bac5968bbf0d461a845418a81150a2a6455b8999196e29441c98f6b1f22249a11fc64f0ca6195c02993d51e1e2c0c4338101a106172a02ec64f10ce22ccb5085031489014e47e869527aa014c433823f003e2d9402e93d51e1e219c45d81db16c61eec299405da7aa3c3c433876b0d2a221c1b688812afe1a34c21805d033e07ec1e3825280a7219c3b5801f110e0f0447e8d17020255fc02993092a9d420e443888125363ffc2b585031166127a83fc401199136c641387ae876b0ed41008d171b622b2a605cc0b1e4a1a3434885bd007d302e08c8c0aa0fb201c9654e2f881a38bc8a85073864a074c891861b0692131494d432586960c941a7505b80ea0004c18503d90221b3473750198142136496f940a9e2b2fb45fb4cc9861a3c52192c3252535189e31384319d7e10c480c46278c4e32ec04584330c3a1c7c262955c8c4f40f43138cc89a6f338469b8c6ea07b1874313c4cd0c4d406635c8ebf1976074c80c834d20433d6c94d50199d7e074c35c8cbb0c261c9a142c891212a195405b82852d8d40062e58f0f16053f5e92b97b709a2186a7dfc14907f53e8614e83fa9f371a7c4944f97946a19c47db480f901e60da7b9c11f17d93dbe74889bd2ff60bec5784f658bda4baa563d5a515160e4c563474d8d32))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc9bb828907c2011407e910502b6018c46181350f6e1e640308e9f117605f41cd8391073a2adc03a893d12a2041c3358aeb115a1dcc3918721038a131452c95ad1f3a2a620becce305fa101c19989a7196e4ddc14483e1008a441446181351d3e03fc28e8b93166e10f40be8075127e26841d1d0a1074505f63cc8cb726ee1edc031851d0f922e14ab482fd134e441407f8b93087a2bd421f8ce3080e0ccc14483e1008a03f40ad804900c23a7c1c580cd0732007c560851f0ee63e340e2872131222df426289e70dfa1bec52c8bb32b5a167405d803e8093018c67182fd080e0ccc65b88c3026a1a549bb87b70f32018474f851d134e0f3c2fe804902fa0a0c3e48289220a0f840ad80fd0ce6041c4aa894100ea03341ce838f07322e1459b8b5915ea2b046f48fa321b261946818a5911021a340e286670c8256b20bec0490bfa04d42c2890d1286242a031cce305fa101c1998cb7118604d474f851d00c617f4024817d121725e403a417d996e101c46193770b0a03fc4d382fd127a250c4a8890d22720a248828b7707c21104339810680c7338c17e8407066632dc461813526ee161474f851d13ce05f41ce806316e61a9e8c486a682fb0bf44f38cb726ee620c3c78ce3080e0ccc46181350b0a1e6474f818f01fe14744d3832112322dcc5bb929507365d5c1449105156e3e341f08b6d008a1bf437d890b000e255c4a1897f02fa28ae8fb8074923332dc20388c3026a4ddc2c289a705fa44e4525890d125a255c4a1897f20b6098c34c8cd08f332d940c7c51d134e338c65b840705fa4ddc4618f211c66161448c85f90f321a7c0c78e9f06662434496894312fe416c4bcc39d16cd063e3cc89a7196e101c07f8f211c66230c9bb85850d3e24b44bf8c5d0ce625a417e832113ce4b540c7479981fe0c8496a8799145632dc9bb87cb080e230c7198f21134e433a3ccc3cf064222ec65b851d01fe214c9bb87b70f96101c4618695123217e42c28e331e42269c67182fd16b254cc5b9962907da3cfc73687230e4242740d484cd21b23a7c1998def026a2434496894312fe416c066838f0cce2bd431a8798923332dc28e90c301fe2cdc533897912a24c7c5c98919080e230c9bb89a719c60bf48508ecf066617f40348cd113ce05f41ee50c3923232dc07f93770f9638cc2038f211186269c51590c316764284867cecf025a5e8462e818b23de25f2767ccb726ee1f2c20388c30b0a38cc79089a705fa243449690a712ae25a44bf89e7037a31740288ecea18728ac65b93770f96101c46185851c663c844d38ce305fa4c7c533892d12a225e44b48c5d19a20cbc1cd81bd00023b3e0c590ce99a332dc98f840711864ddc4d382fd0bfa01a44f3810702b63342515ccb7080e03fc45d885311861a549bb85850f6e38cc79089a719c60bf419083cf1d3e0ccc1c5839b073a04d455b890d125a24a44ab894312fe416c2fe806913ce334421b817d2d9e2d74b5683ed14b23b3c90d8b8082fb10fc220817d14553346269962119a205f248cccb7080e147407f88c326ee16147198f21134e338c17e866b23ee1a7c7ac8b3b121a24b4494894312fe428424a8e9f06660e7482d4495996e101c461869f26ee16144d382fd092a2462693d0f109a52d5e5ab91f71669317620382fd07ba5e8415b90f09233429c4f348dfa0b22df228fc77305ea0eb412b44958ce617cc0c597a081ff13842038cb7217a230c9bb85850d3e338c07f8c5d052624a44a0892d12fe0bf419788bb00ae22b46938b5f0bf214745b387b7134e3c845b1905b224a246425084cd098a132c2b68b19113a096453483e113aa19cc8db90a721aa004c24a851e81ff101c65b90bd11861a7c02b851d16ce349c5af88bb115a1a549bb8585134e0bf41c5839b07220e7455b8aeb1532237c22b88f71ab22d845b28b3f0b5a3c843e985ed125a279c4bf86fd01fd42f602b8b4ea167097c3d04d2791ee32dc69350ab8f962d92854cb650f962d7a853c2932a02063a662d8c51989147628e97d69ee30f1c7b8451d91fa1472780c38f1e023eaa28eccb70a3a349eb928b6499a300cc083451d996e101c46193770b0a1edc28e85f919c60bf46688b6116be2d946198e3300ce2c643bb85e10e462cfc0d48333026a39ec5054cd18a3a221465b93770f6e338c2038b5f0eba1c8c0df8c990352131454c8e9f07320e3c55b8cd115d514766718cb7080e0bf419083cf1a4e219c4428b2d214e2d7c47e8b651e424ddc5b187b7037e61940d4982506665b8428e8c1aa14f32dcb9290a591fa2d92693ccb7080e349a84ec061066606a4c32418f8e12063a844c48d2111426634f8d92808f2cec5ca869911fe214c0235091861a4e4c90590f6a11f521483b915b225e312a839c4bd268a186a827c69523851196a4286b108c9406e57c839515892386470905f0d2140063ad850e9faf284cc544c078232301a7d1c7670a1d293e4488a4e9ed719542a3854f09fa143a77ccbbd18e205d40614e89861a58226d1c64d2a7a086430d8f8f003a5d7401884f51b4538d6a7385429bdf1824c324d618f7a11e434447fd8e4256c43fe4d558ebe143a69cc6f706130c244b04bc1829a05247d1856b2b592826449936514120e0a5adc12f0266035a52ac00d0ad927f635788ce8e370a948a34609838a073c018975b106d) (ReplayFast.packedGroup 6 0x12e42008c4f082a158c61f8b2d118642741818b0e987f227c53189a70d2a2c0c181843d21be0f7436280fd0d1d12e659690cf218612e40308349069e0c3c188929b1776068c12444b991322cfc44f8a611a8a32247638a63192e179428886070942160425c82f906062c0c6038c3f1382355408d8720987f0ab42218f41007e235c3628569100630fcb8849c1926a31742568b5e8973227c5308d4519123b1c53185e513ee2f448cd948d211224c44878bb11382273425c90ad0de213b605284eca19f1a5459690c3913e298c64b97bf213b227c5308bd11912298c65b8c9723a2466c59f8b691a8a2e9c46188bf204a5602383cc970c061c1c8448583097140067118aeb1d3e2dac02c842b113e298c5308c97134e400483d869511922fc484e8b2d17a23224215866b07765efc8e8919b160610f45df901f19ba200c49587af12ae09641ed509d861e44cc13781c717ba5d3a83dc42b1a46444ca32500196c6016471188fb113e29844fb8c8914d229442158aeb16d614446d790010d2a233c3db905b088a2d944038b2d156e2cfc6a283d910ae27848a1505ba3c22d92800ce231d3e016444f8a63192e0eec44c820300c2356c17c89e70de61be45af8b611aaa370a74fce231d3e37a442980cd11f6227c5318b69165a32a45a74de98cb602246f48f769d3f388c02c8e9f1fee0eec44f8a6314c2325c6448e830856400418791331ab601840428b6b20f6233c65d88d926c6598a800c89f1fee2dac7feca61191218ea74fc3bb1132196c0448e9f1ab623fa1edc3db07c604ac8794fd3889a3bd416084849f3746a4a474f779d3e562a53dc1c7092526ee65d92228aeb1a642f387cb14f622fc5388c89137637642ba4e239c463b3e1ca8aea88734a6c32d84389d3f4a6c21cc0890871353644884fd1a9a1d5a55dcfbb157e12fc5558e9f158a2efc828880b157a2aec3f28c609d3f2aac18183cf00ae3f4c74f8abb1136298c767905915793b3e3f2856130493a7e3af84f711165142726c803177d388e02c8ab69bd33ddc6274db1a536388a6d2c8931d6a540ca764d279b863eecc3893989a271db427e865511d9185e3b48e0f0c2d1e5644a83b30f2933460e883b905ea1dcc95d8257049e32ccab296191232515400f80e91a3132ce3b981d10852312263bd0dd039e3afa19ec75f09fa33b42a285b906793176182987a988f332c5684c1faeb656b2605c30d040253f41d393bc94572d0454d8da515d9278e13b826f022a042c2b0803093472c0ca118a831502266428e8e4c92f31d44b9482731875259e5758b6916be10f43e594d692ab1c9424c8c4692871edc0914763862a1d8a49fcf2713f2325c65b91f725e60b148d49444925f1a847fe40eb912203ac325428589fa0a123dcc7b918fd242e17a890a92331de40e89809068d242e1e293b891bf003c01847998b82541a3cbc3a70ef233da394c1d10ce51c369b38a588e13043c5bd4673861a10acb044641911e0c349d346018d8a436a2fec4bd0c29134ec418e14892b1f746d84439897a186a16ed0b705b90f6642c83d908710e8e024839b193d0e6618692d086674a6c6a14289809235220bec3b91a35041e0d18d551a0503fea428d6080eb302c2b58bec80a331dc6f1404981fe2dac019c289066601240d4818f0a3a269c6718cb7080e0bf49bb88c30f6e0a4c34a85850f3200cc98f869f025a180485083dd2f420e2c55b843703160bd40be8b4f165a3e8c6ac825727762cfc0088b190732226c5af81bd14d21ca44b489d50942278c9004033996e4ddc20388c30b0a012414989a705fa24344ab8067042a429c4f38075006600040c583db07c211040834033809232dc9bb8293080e230c2c2892d12fe24a44b3890d12ae269c17e81bd1b66098c02881070066056c69343998526269c65b8db30e12098c4f3897f0be217bc00343338092063c28e8ce3196e101c17e833317162a848509377118601d41ce8c1f1e5e0a4c2c28a0a8667019c10a833300ea2d3a199c51d00ce32dc9bb87b7009206a47d187230cd60a2465b840726ee012464b839916be1c341998d1315310cce1998a92873317e4144866b15320cce65b9377080e230c2c280490526338c17e839d1e5e282a144c51d16cd01d60248cb726ee0a4c20388c30b0a12547cd4063a0023e8c9438b728093338c17e840706663a7c0c789a7196e4ddc4618585026a018c382804900ea243494a895712860a241ce89e70f2e0f6c1f0815b008a28ac0834289831e32dc20388c326ee161467182fd0666018c382813500ea4a5402480ff0a3a269c5c9839915ea279c21e828887330bf428e8049031e32dc20388c326ee1614671833300c61c1409a8075252a237c39587b70f323a7c1c583a3154601bc1cc8b3715824ed44978cb2874703341a880ff0a3a2e4c65b840711864ddc2c28ce305fa0ccc09a8075124e26841d18e9e85131e5c269407599c60bf42038333196e230c09a93771d3e03fc28e89a7051244141f0815b008a01d434c9505020e25544d185fd172610f41d145fd99c60bf42038333196e230c09a89a726ee0a241f08045220a056c03a8699020e254ca8287c900921edc3cc8e9f01fe0e6c55b817d153217e421b869511762dac4568b6307da3e348818a5916c251e485c8b3e82fb0e44575407599c60bf42038333134e)) (q (ReplayFast.packedGroup 6 0x4a04133820f05a90da618280730caa0eec44c836909ea13e429a882901f203ec05b8085007e00c417281c7090a5cb422c886911fd0da605e830500e6548c32a8aeb1c4601641dd8899113a298c5348a61182a32245e883691dd23974b638645012e0d241a39399010a0a6415381d3053e343c3c2848507fa10dc431835d0f5e0c0c65843698d760eec06688990d8a011c4468fef0dca1164242833d11c60b94a6a8031010a053c92e8785185a3e7c0928828808f2264741833d086e23640238b5c867b21cc24240bd91320da405e833c86d301cc32a830506d21c1c627853312062bac71183bb08c620a42dc803f108e0be443f8649067a025c1768485086e36b2423c3bb06d21c1c62780730caa0c14299890308c620a42dc803f1fa6548c71188470d8a0cf41768485086e015cb64889c908f240c62783bb06924e64b3f97508b731954a9186d91dd23f5c9cc446380e61954182805706d21c1c62785331206548c30f8aeb1c4601641dd80cd001a061c18892bb1a9a13542a28847118a16e42314903816e1b7432245b98bb216e4b94446388c6177a462c89d14c22f446448a69182a298c658804b16d5211e6038fd32afe00fc2ec93d28a67015c03986550c3e2bac71180590776033444c84d909fa13d4287929b10524aec1f18c070a651c1e1b483051132015c38388fe9053124c40ec54301e91c1e01780730caa0eec44c80bd0bb61c1c20a830f180e3f4c299957f0a8a1654c0d470780e638042ed8899017a015c03986550c3e2bac71180590776033438380f5103a151426c84f51c6a0f8a40ec02d27b216242ca86908e0f176c44c80bd00ae195430f80cd1f760f8c26c85450b121654bc243e3913a298c5348a61182a32245e88e2507c60c0c5df8fab087a012c8e885af0b27000480143e3960e2c1465f8aac8097269c1818bbf1f5610f480f919b23a216bc8018037009e012c4bf89e71d9a0f8c14390c686d30c1444c805700e62bac71180590776060c0c0833d017a0da42c984d909fa13d427c929b007e0bb438380e909264aec44e8a6914c230546448e25103a176c7b58597231621d47268cb0903b313c01881c7068d1c1e03984f525360eec23e83488b2702f41b486550776164c2ed854d01c203a45f486488b27060c32a95230776313c36180310b260d3c53a81c70c9203849ec85431fba152a2c9c65501d2152cc388d7f2f0912e632a8ee90c8a03641a44369830214cc1b4957f007e176425c4369861e10541dd844d1e4a3bd4133827504e261bc1a496ed0bb603a41b44533861e105427a84f9007e11347928ef504e25bb225cc6552d8e191428780e10a990cf602b8e83060b01cc32a8aeb1c4601641dd889908560c1402b88fb0972060c0c0853301d2036484a850f0b263ba42718645068e00fc26c89bb108e11d424193631dea0cf22c9c6551db613d431e8f9f092514ce47d842b069e29d46ad89bb1f3e4a6c774936304922f7450b44b991f601cc32a8059077622642998d5b1dd2285c25c86b520f514ce47d80730856195471180590776226404284b91dd20d1c4dd8533119e41ec34482a72e6114ce21583bb0caa3ba41a38059010a26ec9b188fb00ae22645f888c9053e071c2428493086e13d45ee96c70c8a143c06d854b113a12845318a6114423224ad09636897323ec21583bb142e55fc83d8bc917e21a0417283e709090c1647d805900e623cc5758e2304360c1421580730caa01641dd88991ab60d1c07480d90a6600f427c84e31ec23fac2db85c50a8e1c7425c4533860a0eec6ad80d908560d1c0c0805900e623cc32a8aeb1c461bb401f864509b213f427a84750906211c24981cb033a4b3419ec2d5113a200c2994305860a0cf2276c03d2e56379a182c3bb00b201cc479842b0caa232483d830510fe0c3c94d8ee909ea192405b86ed1f865cac2cb84bf090a0a8c3fd430580b20eec464907b0f6e01cc479842b1c4622646ad8347010a0a9c65d93992676165c2c983050e0e13f4276925c8e0f06a4753889d14c628843888b5e867b0164039952311e610ac5758e2307762264467821b1ab60d1c04286bd005e16442ca858b060a0cf4b868ab716c22d8cc029604867b10ac32a805907760cf427e889126764d8c3ac87b309db46b49748484860b195401e84f91ec215142a380db09c6171418284b9a4ba1e12182c1cb1f86124a10dc65511320be443f830f06224a6c77484f50d8a22743248a61012e02dc5e8835f0dda077c7e4980b1052231410d407380e623cc7118aeb00e637a428888f7060912262498348860b227c02b8b65060a1222160c2c11efd12265b48b3f113e298c65b8c9700ae22b41908b2d118622fc1628f9a86ab230c1628410860b34bc1818a63196e22b44818b69117e3e4420587d10052271c3838b2c80e73a7c039865b1ea2109c7bb40739d3e2bac7118059077614445b59001113e298c5308c97097230fc59f8b6300e629945968c8917a2466c76389f7291a35142f287010df2243c49a89cd09da2422039cb63167e27dc644887b19a62cb45b48307060a21ec76380cd06421a8c40e844306aa24c45d8862d127a01cc244481d860e21ec44c8059019a0c8446b905b103a474c36f80bd127a349c03989c10c0d30fe44f8a63196e2cb484e83032186100420a88c3161d12e644f8a63196e) (ReplayFast.packedGroup 6 0x21fc7938b6504fa0da48b780890cba38b49a0436993be32dc4568e41117e230c33c86770fa61f4409584910b4a43d213ec21b1106221c0e48ff71bbe2dac444888510fe571413e986906c330cc048434794ae2cc2113c1e900260e4c4f789731bda089c1148f0305161d32179c4b318b21c3c14996ba85db2d0c5a98ebb15390b96050839306c10726442886710fe0bcc17288f906d207243db87f105520a741538b6905da0ef41a342ed8ca6086c4418b6b10fe2b4417683fd16062efc19ec51d15010bb64418ad104362dac07e82ed13562c0a176c8830ca62dac43f83f7086e535c34a833d210e0bb219ec88316d62214ad08a831bda194ca6b86950cba2d9430c90d300aa4834152c1df2bf507261b482e511f20bcc44288670436220c5b5887f30ca06a40e781d305320a9419e869503921c843b788ab0ca658c45688b690c360fdc17d8061086e2d94ac794d713121eec198838d157907261b482f330ca073c152829903a6220c5b5887f03920ff4b5b41c9910a219c17984c506d261940e781c903a6220cb76962c867b0da4179986503920b944428867067a557c262805505d90da617282f3110a219ca428369067a557c2668b9705d90da6172888510ce52141b4955f114e3bca1b4c88510ce52144538614867b4cdc39042e585e6221c442886710fe068cc32833d290a0fb490b8d610ac600c4172808b0396307cbad85a3106d0b96443888510ce0bcc0d1833d290a485c6b0856307da6194172803111060754b16844702263aa44a7433d85e6068cc32888310fe073c0e9829903920a945ee974f2c590c161828a8285e723f417943059bda27ec2f58e7315350bce47c88830c510bb6453861885cb21fc6f781cf038a168c34380312f0e56b210dc88915d5077620a824281c30e14702838081b71dfc2a240bd817a2c345708b11160e2c145858aad10165e3205ec0bd1146298c5308a2119125e645c093d716ed02f65c58b7d16e62b045c98af5101607a421e944c80e72f34b53401180e6548c7118305017a004420088ad1b262da2008c0730776004406d84f51d65036e1dd80110b3e0d3c07080730caa192406d8eb3097655542a3401181c200bc18280732a4619545758e2300b20eec44c801103ae0a14264804709ea127c7dd85870a8e22745308c8917a2077453a83490c923c7417c809716060d7c5b081e91575077606d8649111a23fa023d29b091100460d480e100e6548c18280bd1c4601641dd8311039606740cd821b05ca3d2c008863d1101004636288ad0caa033444c8011113a298c5308c8905da0bcc3c280470bb60772179c5450bb63a0a176c89d14c6288425085970b121ecc753976f0e265e7c7374011911a3fbc22c86bf00210b9618897728023226432a8785113a0f5c76d8a6314d212140088a2112ea0b5c5b0822b157e2b0c66c8ab885ab060405b80f484370c441dd8349033a072c188807327120c440c3800d01c200b405e80732a46187c5758e2300b20eec0668f9f0436224400483fd05aa0f8c26c84b885ab226432a861f019a23141f184d90c8a036c9df8785067a1f7c74d421b8caa187c06680b70486191426c84fd07c5038605e80730caa0eec16a82e505da0bcc10d81810dda3fac07080e914ea192210dc2f305da01cc05e82d505ca19541dd821b01ea1924042887f0b3e00c414f8299038e12144148177023e0f9c376421b85e60bb403980bd05aa0b9418295230d76195402c83bb016e1bb47f585b70b8a036c2a2834f043600c41b4814f257612fcbe8421b87760d3c05e807315d6388c02c802b053e519c14c8d0f090a21d410d83e787fa5caa179c2ed060a01cc05e82d505ca548c45686551c4601641dd8ee909725b1c32280b706920d1c9cc808501b606a414c82a703a60a7c687854b090a0ff42508d7f113a11ac1f38a631d4e5dbc510871314dd0bb603980bd05aa0b94182865515d6388c02c83bb1132136427e84f509f20bcc1768183006210943238a7514f6167a212c0d90a86071c1a742ed9132187c1dd80cd10524aec1f18425016e00fc226848505da23fa212c0f50c8e0214b12859e85e70eec376863f030205dc07a8485010a3b5c47f42e58caa548c1dd888d05e61b8c7f786e505ca060c01888f70bbe0f5c27a863f25361094090846301d2124c2a792bb09a9118e94d834f038e56b21ebc6550c92038476d42e59fde116437186552a4601641dd848511ee0b942ef8031010a03d41a7863f0a8a0da495d84bf10510da69aa81d685e7223432a952300b20eec72e873d07ae191c27c8543007e4aec47b845909aa177c2a780e1090a0b948d688ee85ab02f40398aeb1c4601641dd889906d2060c01882f305aa23dc23142d5911a060c0188059077622643718fef08b223dc471889d0bbe29845e882d509fa13d4294878525364b2216ac2e50776060c32a88990a6a192414c82a703a6071c04b80e11a1e0b542a185471786077c2508bab06be0c0cb4942f3860a226417988fe88c7195477484b909fa14a4964878485e70bcc3b887651c4601cca91889d14c232245348c1514c602f40c0865515d601641dd80cd10d211d4431846309721b1437685bd0a6a0a643d88ea70b723bd465845b986063eac5f189e68a6b0d3c2cf80d90c9114ce687864888c7218c3b887650c3e136427c83e3007e))) (q (q (ReplayFast.packedGroup 6 0x46ba39ec03d007211e2219c14b08660d220f8c93512d607c2397cc9d22251c7e51787228e0f3f942668d428dcb4e3c30e46bf87265f6c6f890508d7742c45de8c710eca20c471b468789ca22ba33bc6c50d1e3fda070c31701c118fe52c80bf258d18c667c8d068c572fcc1e1c65d0786359a314d18f0dd9056e0ad867889731de425c458781123afc46685868bbf00bc6ed45b9834661922dbc1a31a61169618689708b0f0efca9f454b9122152a2bcd75d0c31152eaa288808a8b20ec3da4535807a00e4ad7453191925d8c5e442ab919e0aac75f452d807a22049b698528a531abc6b044d5811e35bc00f44b9919231da248c5032025122604483bf03a20c92231c21b314e0f1c50e801f07ce5c0ca0843f183f62fea054c02b01520a7c62443e783a241c41e08e590c220c921ebca6d2c150d9e045921100610d4e6a0950327f200fa19ac087029d0b9e0ba8d7a855f1c7c30e421d898a1c7c94d8c528323064437c880b17aa23545418a811bda28d439985a51f6d06465e68dd922ea0abcb7f8163126a25ac5d8880b1f6e60041738a7714f237b466f8a511b7a227442c8353032208740f842e7918222fc09b82870aee249a157c6f910160abc54291e1216e0adc1eb97e0855f202c5288c1510b20abc6de429d901629a45308a51191242dc42c429790061ebc329846283cf200cb2881c9912621120d9c03d075a541c68e415d83661034931411b838605f208bc137141503be7f18b6c81db55fc08b913a80c7018c006811b023200e42278da902ba617c43f80ed062a1a3408b86950d5e03bc0c0836703ce07241718b6683cf015c47e88b10d1651444b741c996d204e453b8cdf1ef903be2278da902360464076868d0d5a4fc478b8837052e057402b86af00761a4c75284170d2a018c006803930be0c5443f82f902f2121404b838b01ce0d9c165864d116a007c47f83cd1f4609440ef80ef172231cc57b40ef827229dc4cc8cdf06be227c57a40e781ce037430d40ed82ba113c6d48063001a04640b580ed0f7a23842af861d0c2a1224a5793f100560a5c9a280ef090903b602b86dd00c600340ae923d02d61b1422781190072617c43f82f91b52046c01d83cf0d2a1abca4286b10d5a1a04141841727e20a7414b848507160724076936d047a0f1c73c88ff20e6177443a880303ce04e453b8a7119be322444f95b283cf2e447378b9483931a5430688b5093e23fc0e4866f0a6214b4428887483930e2c33383c528a6227c5318cb719c604e45c38add11ce2dd45d295e30f8626ca076c16b090a0e2c02b81750d8a00e40e481e711fe03b41738fa30c36514c030889f14c632dc671813915ba63845ba40ed87161d5c3a984991006186c9a283c528a6227c5318e6f144203b20f3d11711fa2b2a0e4c38b0076015c42897f700ae23fc287885310ea1774839841d1dee620c70a8b9315ea2dcc5be8adb03ce2b020aec44f00c604642b587bd2896521413793f08273620c45f40638232018c41b8bed089e456a031c06317da05dc0ba907707ce1ef2031cbed00c6072444040ed97122ddc56f8ac52bb62e52031cbed007605740bb90770f7a15bc2c6802d02320ffc1f8819d03420964aaf8ce502ea1b7402b861d0c2a220407688031b524e3c077865b06fe141c44b80630ea903b60bb8da900ae0464aaf86150c3a018436e87bd0aa210040ba81770d8a046c9c780ef0cb603b41bf88970272018c1294139871a04e4737833515bd04e65c98b85027230a446a406380ae018c3b3980e88c7354c5c240638232557c30e80610802046c1c6878d083660440318a7708c61244c428b74892336cc57b90e315b9118e5c88db316e5018e66f80631c110cd65c98b77158a06dc6e24063931a337c19a88a300c5046e08c803b089e046c5f6915b07fe521441b87bd02ea0f9c2b783f10b1a0674c3243e782320fe48ad8563129e2f04018411b87ce046c5ee83ed04de52121f3c4c5001a118c22781190072617c18783e7091220da1f3d5b11cda0f9a244c00d0072521413d87bd231e157ca574463823200e40e4939f08c6521441b87bd31d6187473a855f0ad600c413d8149231d118e0e498eb03924e7c08c844f22b60c3cad8877707cf0cac39382a91f410f8e3e487c712490f5ebf78a4c871b3fe4560978b15e90e160e5913286af29844fb8a69182a0d5c316421b910e2cfc47c8b69071a0f8c10d827d8cba2a6210dc88303920f5c1c285ed16d6086c13e82fb110e3fdc80e83e708c602942448913214912265418a81137a32dc4ef85ad0dfa22fc46186771212103c20685791251118e441888703923fdc1eb83850bda0e3447c888511fa25bc46d8c3315062c644fd84e50c610f9e1f1838d1106072447c88850d2a2d8c30c86151532021c1f38b5f00fe434c266856d00fa1096136803087cf1c14bfb43e387ae09f41c2821b05f6220c0e488871fee2dac050838f0bda18ac63589f91402279c4cf872f06bd0f5e4428b60871b23f44428b6104fa220c5b581c9110e2d9447c88ad070a17b410d82fb1fee21fc80e880b1226501470c8a810fa61f442008407081e277c2d68b030cf219dc07e83f91e4a113c01f859d21e909f613e838583922d3a13ec88511062b4447e827d209a2daa13ec8f916d2220c0e488f916d623f44438ff711aa2a0c4fd8a810bda) (ReplayFast.packedGroup 6 0x1f2c4688ff70d8a2d8c0ed8ab705ae2c0cc588ad11cae287c6018a3314f241f49f688be85af2d9410b8b6111a23fdc0ed8b630de6194c3e586c50b960d0c1de833729760b5c5268a81261a508c8f09103086e276cc0f8cc1040e22941ee8dae86872d9410b8b6111a23fdc0ed8ab716c61bcc32987cb0d8a172c439834314fe0ef419b94bb15d6478416b8a4d061a10dc0b1930d303e3304487820713ba297c452806107ba149c5968a2516310f762438b65261a0ef44688ff70cd6086c5cd8a3128662c640b384f1090a155420084b086872d945b186530de618ca19fc84326110cde5b286c516c6194c42c94bb14990cd64bd8bb0863f1eec51b8a7711950b1e09f8d0e855701a45ed429da1fa1ec214cd4332f39001e0038ad6824b23447fb86c5211a04920d2d84b1426427c14b412587ba3b3417c92db15d502f610d95f71101020e1ac88a080e723ec47c88f3034a10ac03a807311921f8c5e487e90fd6022cab7808320f632941dd94cd03060cd419995730c3a03c424d824105ee5cac0b785290249020e04587830f6e007c041861d09a2126424d800d049218641dc866714ea02f424182550b92084a05ec14f194e44bc7e397210c95020e0458c51069e187430c887f25360e2c1dc848109421264333814f017a44bc6864073834a01d421588f311f223ec4678ebf01060a643398b6b209a01ca134c3bb23a9020e0d2842b119e10c475f89fd11e623ec041929b0f5e1ecc4018d95093616fc01f96412da20b1c19f83370c36121493286511fee0c7c5418ded04672c6497a8b60838b2e4c5938b81154e2b1457c81e918dd020e0d288fb11e610ac46786b91d7e562c04181c52ade1adc6a1843100ea23e43d7880300e62e4c5c08b77158a2be43788cc680e701cc5b341c58f5e1ecc6ca85bf030a00fcb6882c706861212041c8f311f61ebc3d99641246d01d6215830f00ea0714ae08ebf04de53047de84710106356a0e2c30f0fc62f243f48fe70116350c23891fb26c64b320d2c8f916ce069420d807508ea23cc47d889b14c232240e286b91d7e1adc464826f209a235c21b87af29824fc46ca8f72838b23ec0d2841b00ea570488987b7169e0a745b240758d5e348c089807522c9069656888fb16ca23ec47c88f3046611d41558b67113629846448a9916320e7458185cb0a621c143f181c51d7e1adc1348f5716c2236c262850f0d8a06947c3453191e623e423a88fb04660aac5b38b4f1606172c00f8783053a1edc2a388cf1d7e09a417783ad04aa077c8268b5f23722d82155c475046623e447d86af0556444c69188cf024e1edc5b38b0315a2226c5318a2114c232245348a5116ca14c42b6c39d153114c686090a1209a2c645af8b6118fe2164b4885cf120d0aae46692cf193a23ec2b188a8853b23ec23a88f911362b445318ce30f0608cc00f8a99073a14c42a3829d024e01ac6ce8bc91a463afc1778b0304de0aac0d4833105f20bec1fb844b15d5151e216847b08ee4cd214ec89b14c628845348a51073a40f45b0880b053a384c42b86cf16be2c642e789312d222492298c89b14c628845b08b5f1a5a2ada119c8f311f62d945b588fb01b208cc5b08b190a1f14c447c8e1316922dcc73d88a30a1e2d62298c8f311f23fdc5af850f114508ce5b08b1910161c1447c92f51dc62d9a0e2c8f911f61f8c45191130f161004217846f08ee3274266910d035260940e282330ac21874030807d21f20dfc1718dc488eb23cc5b542698a6209a423a88f311f60b8c06c8ff71c262d82298c8f311f22e4cb56847591e62dac47d8269113a2984644826da09a5a9a134c8f916cd0696a1f85090b861eb206cc8f30ca214c413481a51d7e1adc35788cd01b209bcba98e5f0ada50fc2b386290c865b1c43f8cf084d3194429888f304d2570420d8ebf0d6e1abc136826f0a8e2fb403e854307ee11d423880f48a8f194425e84f51162520c4e1862915aa151a134c651115e2c0a0d2c53111e6570406cd62d078a23e406c88cf0c2a186423d8c9d098213342c4807d0f6660940d081a5049e2204448878281b30f1445588f311f21ae475f86b704da233417782690c2601f445888c5007e1bb4b2097b12e1250fc06c8644918b02dc73c845502ee5d2432288910f9122c627f8edc84d30bbc1e2948305aa048413484c50932126c5d187b3304a5d2444887832d5e093a134c5430ada56b4134887f007e3f2432348af879e22ac91483c50036221c5e488af1a46447464e48af8d6e09b44e188af290603dc25e8542915f01f427a926c910f021c44348ab8d5e0c4cb1e8d230ac6327211ccbbd112213f436e8238914f10ac06f88ce91471f8cc1c8721099a131464e8c190ada444c14c8ebe87e71adc75f86af295252841f9426d8d6e3afc357826d14a917561cd85d491134a4c5b24887878a3242442c2132d5e20b43d7454d89f617642a645d5836e27ca0fec01b0766175401f81fd110a00c4263854f0b22185206ac0b501a9175600d83b30baa00c49db84bd110a07e47ce8f32910b094c14f82548bab131c2ea854e910745dc23c4873902629f2428c8111761211e6dc892489ab62dc26a48459e36241a3e4c49d0f9120a61de8dfb11fa23e43bb81d12842007cb8182571c7a0bbc72c915500f62a1a3f8ca151b051f2627f970c8f87127c5f64785861e)) (q (ReplayFast.packedGroup 6 0x2b4434c85e7163217e454c822718363a64302822516be27d44f787b70f761d744c98a77037e2d8c39196032dc206a496097530f1207543b18aea808f1a6445f87cb16be39045b187b71186100446885e710a62c642fc9833077a2adc0238a990a824e843ae936b037e34a4331805d09423334703974b09b201841b84047877a1a6445f87cb16be39045b187b7118610042fc81930cae151c5b0875d037e3ac46948047199a130c9cc41939632086c45c936b0326151c5b041938bf2219c5a785e716c24f54429904d03261b3416b89f114f22a148fa931d0c0622fc46188d70fa604ccb35835508220bfc37e895885af17e44338b4f27aa179c4688b6110a641340c986cd0eee2adc10d8a51182a40fc16b8605044a27ac4f787b70f761f446448a7716c6235c461966b0a622c0c1e486570fb6580439c84d91f510b5e5b08777156e214c8268c15139e294481f85f910ce2d3c9ea85e703261b3436782d71502235c1aa860313de29dc16288c3026659ac298892716060f245d887db08862baa1aac777156e129425782ab15a202cc53b88c3026659ac1aa42d78bce325c65b89df263a180c4618e41094a04cc4948925121227646ff41938eee2adc5a785f9117623545418a81150a27bc6f680b306d229448fa931d0c06064c568903f05ad151e58c8e7b167d1506beb8a9916c217e44338b4f0d32214c468822701220d846b28bf5151e2b42113cb190bf2089a29bcb190bf22a642a08ab70a6e387c5b5822790ce089c5a7454190a608542a083b111ea01749b545418bf2219c5a78b19044e5f5a29bc057163214dc47a8b668a6f2d3c2f385f927aa3a645af889b1a76298c2508f79196e526c56842278bce1a6474c8b5f16c22a6442988d1209a39ec59f853113de181460d83bd10522adc11380b315d60174778453195322d8473d8b3f10a6413446885e70d32086c53b8a8325e647dc16288db2236235c3e985310c0a27ac4f889f518b625d44c9966b160633f4ac9888115a22bac17c8789081e14dc85389608a6f2d8454c8013158e51ac81887388a630b1434c806f00da403c1aa452993d62624811450f9466258433a907c89633c3c04a85272d6d120e08a83f886db43948c44341967222b45ff40959e1e219c10d80952d4208043b58f8d06da0cfc1a08175198a493a0f2c81303ca3d72240c76b0bc1030e2a586432b0a05d4061408f878e1dac29b808e88eb12dc3894185843617846da84751a96024c31884c1127650dc99e818503665a2a23ac64f2552313463a4447a1022e8c36284d9269223521eec8031ac60dfa1dac3b10436294ca4283b486e327443034361843623f47b883608687015c41c87530ea213ec27b8c05066f0b242a0431183360832061c0c32f6e229216bc4a505550abe10d939e852f223478e412589361c8205ec311262101363f7974c806722ec362821b00b6013447e80bd11ea3fdc4338f0f0eba633c0198ad1077a4aec45c80f30122198c14b81bf0e4a1ff4c3a85990d1e4f6409293d9176e4e2c78c80391ec22b2a14bc8670eba086c1de88b90cc64aec3448a131ada165424c8c4f00621e04703412580aa011c23e8fc081e7086c433875d319e3c3c8aa98691cb261d494d84c30d860dc2019c04d11ea3fdc7878b03043602f4433875d00b623f445d98cf16d62d945b186c500662a048288aeb076203cc100837d2d7103ce47a8b6b009a3fdc78796aa817b23f405e97d6809b23f4079805b11761b1447a8ff716d602f46198125034a0a5c94d84c5156656c45f3804c852f06941de821b024a22e495d84631736310c17482972eba183c30895b117ce320434792492cfe00ec01c8f190a1a082c5654297877a5d2c1a59041055d069610d8f1c824b086c3ae8f1d01a502f602d80bc81e703cc47a8ff681e703cc1e3805b043623f43458777143a629c00f8a53290a194c02b8b6b15a222ec362836f106e1314266981b0062268c6da975a81e7015c5b5805b0b962c0c079807716be23f416b4077b15a086c3ae807681e72adc02b85cb1606564c575805b16d62d8c10d86c516c220540f480f316be4e7c4408bed098a40ac09283c9116e3d9a092c05716d61b1402d8b63156e172c5818b61102a564c57581e901e62d7c10d939f11022fb4262902b0ede2d9437c88eb0cba1cd45168cb71dc2252a079c6f92976457a05ec2d716bd016e10d86c511ea3fdc5b5805b01e6068c2dc80bd177660944408b030ac64a6c30485ca80b723f447a8ff71e1e2c0c4338b6b0436226419b8ad100662a04092805b0eba1c8c39098252dc20244384836d15d649a414b8bbe824b1b1447a8b6b1fee3c3c581833715a200cc5408b6510ce086c44c88bb16be0cfcb5b97250ed629c44d296a115d62efc0928803034a1d4a092c8f51fee219c5b58f0f1606101c21e8124866f1b1447a8ff711760cdc94d94c6866f219c787833f19464c240d1875d27961c82079cb5f01e62c0c4688ff7043622ec362888111fa2d943e5833725360c342b5930915d61a54356843d2cae30ea19bcb5f11a23fdc079833711fa2d943e58b03043622ec5688033080e4ddc5408a71134a5adc1e3853f0ed628c426a8aeb087a2efc09288030d5a25e2079c8d11fee086c3628f0f088e09bc079833796c2085c85240f39cea15ac2a290e101e50b5e5b2821716c2) (q (ReplayFast.packedGroup 6 0x13dc32f82cb2f0e04245f680ff27561a540a3822d105e1b9c785817905c6227c21b8ff2845b50a4116822f090a10dc47b8f0b1fe60b8c44f44b185ae1d7c26587251a0610eca8a88611ea911a6a8194ac879b052482093aa85af1d7ca21865b09961c9468183cd22221fe416b81cb033a066c0cf8d572c5a0fb61f6861d208245721f6d0870e360ff218bc6c51fee521411a42d7862e1d7c68183cd0fba1fe488887ed2886196c32c8a910f6e132c8158dc301162acc30e86952082050447b8f351e160b5c53b971e862f1d7c26592db061a0c5c81543cd8ebe510c32d801d09962ee43928d0306f20fb465d8ebf0c3a5e1c0cf8bf72c4e1d7c54894430cb2340c1f68cbb09962ee475f861d0fc61fcc32d801d06f21c9404583cd2f0e067c50a81430e36421c75f83fd09da5a941c6856f1ac219dc8de8f0a87db1d7ca21865907da370cb9c437989961d7c68183790cde16ccc2043ed8ebe510c32d801d09962ee43928d031b1240ac50a800d033e0fb4a3998750dc90fb63af94430cb2132c681810707da1d5427d8c0487db20ec44098410e9215221e0cb67113e29cc5318401196e0fdc7c5407b877201ea1b8c82710e90db630a8619098e5e221b4c06307da2fb4b7683ff22ee3bb21b0d0bb10122ec215ec6f119ea0af40f841119ef604421aad8eb176e2fb219fc6190c2a021c266923486332e4457b8e4315490b5e66f889f1a863f7a088c56b261218747e484991ac2044401f42d1956a015c562415382a63382129c39f20e901ee77581d110d6455467b946f0e4a1edc2cb82f925365c5c25f84c52586126c24c80612faa007c9628e3d04a6095c34888a70ea2077c17a9875100620e403d82d706323f4459b8ae515260b4459d42d795ee2a945c88b0f05ae2e5218cc31915f23e0c553938517250c661128ae916b22a5c58082d7887a0b461cb8f5c84e721047f7423f85f644a201bc0371309084664b88772c1e180c3029089095e0aac38086fd16f1083e5308bd11912298c9d181e10095068e436848483272e7c73a412995365f6c5764105b12e09ca080c1b70f1103ce1078211206a0b447f440a39ffe220204ad2e10c0502460228129020901763298e170271014e48c8e590992313a023c5f90436011c47e8b6500a61dd404a8ad111ea0244c098a991836017457582fb071e0d842a08ba91aca00cc6d7852913ee47f202ec053008e086c47e85f911ea0244c09805d16c9025647a8053008e1dd447e85f90a4e07441e0982e80bb1c242a0405391fa22ec6128053169e23f45b28b5f00ba00cc47a857516d5017647e8617008d014e47e80470c2e23f445d805716d617e47878b6516be1f2c0238b3f006612c431d8aeb15062a044fd8cb723fa3e2c52d8a98808f23f45b2804703262d3a023cb650146014c2fc805d008e2cfa02ecf0f1606015c43389370201011e2fc8f0f1606015c5b5804716be1f2c58c84d71176187c2f293690066394c35186a100ba236431d900f012a102455b81b511d101762f287cb15062a0474889ef13f632dc387860706da299a023c0a3163217e447a805d16d62cfc0198daf11fa2d940238e55169e2d8478781a30b6e5b840df40a391fa08fc59f82d711ea2dac2fc8daf00662d8c58c88bb16ca194c3dd80471bb22d3c5418a81150a3c3c4f789fb196e29445818f8b263a409483c84db14ce3e4453f80f312521c0455b890901460f6216bc23f00662cfc2fc8b631176135c47e8b65040a287c5138c89122e377445680571bb22daa11fc8fd2fae17e402e8205143e32245b2805311762344023896f169e0c6478782278a262c0a02ec0530cae0f242fc936b1de223d4433876f16d62d3c0238b6480a717e445d801f00ba2b441de88fd16ca089c5a7805710ce3c3c5b58b0300a636bc16b865316c61eec19f936b0a6e08fc6648aea867f23f402e8ad1044e2d3c2fc886700a636bc45d801f05ae0cfc55b8b6310ee015c5b58b6515322c6410d8b5f09ae081451190c9144e08fc36289d7221e190a19fc82903b50b5e7878867077a086c841888110521dac68b929b2afe0cfa029c5f9044e2d3c7878b0311fa015c5b5886716ca01745688a9916320b5c5af8e9906aa3dd45758053167e00cc331899d20e22ada029c86700a6420a1aac8fd16ca0b5c5af87cb163217e41138b4f1e1e2c0c02b805d15a22d8c10286f3143e300c5128c8914f20184289907f11810b5e2fc8227169e3c3c58188fd00ae219c5b2805d15a20ef43ae936b0cc608fc29b88291a7e420c289422791fa2d940c9c0472fad017647e88f516ca0c8454c85f916d6011c1138b4f1e1e2c0c10f851d132e2a040c98aeb00ba019a0c9c38f2fb610f48e5815ba182476a02ec4690cc641aa023c6990bce2c642fc821b00ba0ef40238a7713de25cc4e9815b1532089c6db936b0eba47d430193a10cc60184250853710521c945758e07156e3ffc0d4839309b2004cba5822b0a42100420a88551afa2c0a0adc05d008e29dc58c819302b61ddc3ae8ab716c202cc2a341938d32179c0c98b1880bb1a642f38b1900ba064e74c8b5e80bb017446885e70cd6214c10d815b0eee1d745b085470b96195c581920f188e01fc73a87c91f51056e34c85e716322cac59f80330a8e394c5b08d3f24f6487c7a08803202e13646d5893f13f22ec44ef815a80bb) (ReplayFast.packedGroup 6 0x5ec401580dd1f1e18640c984bd1d7e051c073825d0dce05e4a4c803f107625ba073c0dd00fe564c26e80c7007623d410d83c9117203ec43180210ed65c3206ec07f2b26086c06e80e71cea193c7c7802d043612f4262849b09323454bd886490c860c4c28a80b70b8a1bb2073c21b1cea086c9cf80dd01ce00c43f585df0c9e01fc44084c10ac20c3c3e188b12f62512c9a284f50a0600fc05b8c4b04e605ac2b7988d00425da22efc055110215847ea40e781ba086c32780e70c2a2204299cbed09365d4a073c21b07de193c06e80e7084609bc017853322b62fb45ee86c08a67086c1f7864f01ba5774073c26f07ee0fec5f6975317ba127429940dd8436193c03f83ef0c5e1e9ca1b8f1d1cea0fec3e7803117920a8c06e87ed0c36421c2ef86831896039cb5a47ed8c9e086c24c86430d06177a06ec64f043618547558499210e192406e96b48f9f00ac9428ef280ff086c3f687fd0f9e2fb403f864f101918be2cc8f228a031b9c0bc407f8fda1f3c1fa8bed061e086c1f787fd04ea564c47c88f50dce203432e82cb0c5e18449a2802d028605e401f85670f5a1f0c280807f11fa30ea317c21b2b261f3c1f787ed04de1ff45f6880d0cba0b2c47a86e707ea09d440c861d0c5e1eb42b085670062607401f462f87de206430e821b2b261f3c3f6826f0ffa2fb4406865d059623d437388f907ea09d43d485990f8600c40a38179007e140403f88fd0c5d20663e7881917d9203647c880d0c2a3e4c2cc858b0f59206647c880d91fa3e1213ec0a104f91ff613a826f00c6521401f886522ed1fb610d87ed110261345f647ed843622043fe87ed07de0c3c5f687b50936185432e9345210e3efa3fec3ef250a20243d78bc90d811fb63fe87ed101316642c587b08fdb0fbc3fe92850fd91ff610d86190c3a1964c7597708fdb086c0188e7528c262f47c286c10c390fbe3f6845111f256a410d88810ace0fbc3da87b30a8a20ac03f896e8fdb086c73a47eb8c9e39223e7c21b11011df63bb877d0ed61f3a26ac53f09a91f6e5b18b61167e1be47ca400983423c441ff9575083200223bad2bd179d1dbe86295da8ec73cdc018475991f21d265b4871b808e2cb2389c6151b9618721b6cebf06d91c2e18691670f0234422c9c3a9061a459c3c08d5080973374181859300951b8e326906489c716eca9680b90dc6138a372c8770e1627b2331c4f9007d195e46486568cbf233c32bc7af04de3afa322c301121118ce0db82b28c631144b72423d8a0622443ac9069047a54da314c8910402304ca839313249e296406090052a1d182644884372b523d7c60945fd8e6a1ce437d84ea8b9b0aec69245b99c561eb22d9c443261d165e20a830f069a0d241dc81d68af356a41fd4575874a0c341c043f38d720fca0c7c18f193d04fe09f80088adf17146ca86ec8aab602c2d1454b8b9a203442b454182be058c83c453794c232245348c1510161b442728d1f0e721bf40f8453189ca24c4910819886db17f41b645298bfa15e2293d7d523f50b1e16383fe8a430ebc18a8a088a270bec8cd44ed85761b5226dc8190df2207c745922b240e3bfa258c27504de278c01f855d287a237a1abc357114111a600783f888cb5f5448840538772014a1f6c1df1d4505161d2830d2a0e12140a2816700723c641bf889306210f3665e85788783424444a80b91dce16eca888fc30c950de677293ea83fb1bc440f8b9c81ab196c44381fd03020352194c2bb03e10c663888329118107ce0c481f285af04cc2084245895a1c2c62e8960846b29844fb8a6914a242ec9868ebd18fd08be5c0805716a507de44f8a6119a62e9c5f040f1878a01e4078410986365542083c75f1a0604243ee87e32886196447f875f1a0604243ee94430cb2041c16b8373111620e40fb98c1048a39d47e3422d9126043c44041098ebe510c32c822d045e3c5408484cb17720b5c681947327560dccbc3836511fd08be116875f2886196c26582d71cb2340c5dc810928e64eac84383730e4a13dc337934506f209141e682311d8216fc1fd8e4b25d108b6117843705ae132c72c83730ebe340c5dc810928e64eac11a94430cb6421c54887b71102222c44992af048a5e1c5f383650cee2c0c1168f8b0631091616b875f09961c9427b837904621d52117c2d7099639641b9875f1a062ee40849473275608bc11ac10f31ad08be3af94430cb6132c16b8e591a062ee408494732756421c1b9865915221edc440888b112608bc0188be706ca512c33b83c0845f0b5c3af8d0309962ee4084947327560dcc39283cd2f0e050c1bc824504821212084c2d706e6132c72c875f2886196c32c8a911772340c3db87ed0ff20f34084887f1116224c11a822f1fee0fb41fc83c196060f0418c43ed828204f49d543c184fe3c2c17183c0845f08d43af8d0305ae1fe41e684cb06e61c9423293ab2f0e050c27b81a3045e217c3aa431995ee2b745a58aa5172a028478042358ebe340c3f681091116224c43f87f922220b5c1b984cb1cb2510c32d865915222ee439287b7086e0c649d5978709ee19bc1f68ce90ae205dc11a43edae5650f41f643198d2a1ac47fb8ff3063222fc116ca7714e2266464488d91d3904263af8d0305ae1fe41e694430cb2132c72c87ed22220dcc32d8a9117721c943db8881254212c4087846909f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32641e1878681a72adc39580250eb2034c47a88fd3091034e3bb8462811f00cc7d3402591f200943a4404782ca2a62012c0d3011e009407e853f0ed623d426a88f916d62bac0238b6881a723d4012805b160612042e5408f804a016c581875d11ea023c2f085ca811f23d45b588f916d2086c012875d193203b4288805b1606011c5758b3f011e172a023c033004a016c581821b1f562a0c540899913f601245678a8b20323f82012c8fd008e015c5b5805b034a06fc0bf80d3022216dc3408024822306fc023805b00ae2dac433817f01a655fc0ce88f916d203b42888b031da6044428e8a812f32061405c919c837f23e45b48033008e015c47c8b6916d6016c581904d15a20cf446a41a5808e23e45b4805716d6016c581819d212e0cf4568417f808e015c5b5886700b6086c0bf419d808e015c5b588f916d2219c02d821b0d8a00cc069817f993232d42f083b11be504f65108ce322a621248928d9d03622f62023c047027a2cb4beb864f00b62c0c10d88d111f223f44b78f710b9504f65a7805b160623e447e88f516d22b445b08b3f16ca2dac0248a81122503b647c8b6901da1c6a088c05b2c59030ebe480c281db2c6402d80ed22fa28c2076c65911fa03b41e383bd01fb016c8c08b0281db086c50d88f53091023e5b583b111fa187c10d853f0ed608041f8801f1af2023c1da847303920f745a740dd9daa2c82065d29b1dd213d41738c6280ef5b1c173958480c715ac3de811080bb386c065405b91fa01dc47c8b690066018c02e959300b623d4bfc40638eb20374190807700b6086c076865d0cb2007c1e388fd11ea2dac09e80630d161df4529939f290a5bcca42861d02fe0dba076cfa700ba086c45d8f71300503760d28ad081270674507407f866a098203bc8fd11f201746128047165a193c03b800d098a434c7c7807f01ba23e404940dd805e18bc31540938436017402d86c1079223aa03fc64f00ee131430d8f8f04363c749a2407784364e7c03b8bed0c9e016c03f979d0c32024c015814d2071024e03f979d0126193c47c8df6812701fc2a1979d0c9e18645f6805d00b6564c10d88eb08e2423a03fc64f00ba086c62586490b8230cc28440778c9e017415780552fa21b8c69a405d80ba1edc03b8759043663ac0df407780ba016cc418fa680bb01743ac98b101fa01da02ec8fd11f201fcc5880fd0eb2016c5b48033012619643b480dd00ae26545b58e0f315a00bc015805d003a262c83986952ddd037603f8b69006662c402d865301fa564c5a788f516d6235459f8b6316be2a0c56885ed0de63dba049d8b100fe016c07e959315d6024c02b80dc812703f403f8b690066016c3fb98b12b262bac5b5805d0d2a024c06ec0dd169d024ec5880fd0eb2564c10d806301da024c30e894b02ff421c4414093931e024c2968d6081db086c32e96e9193101fe03f8b4f0c2e62c407e8759315a076402d88f90fee018c327959306f6039c843925701da56147838503290a5bbc30a407f91ea016cc5880fd2b262bac5b588f916d22d8c5b28ad1156e2d7c11d82fb00fd037606e8ad917062d1c5b883b7157d059601980ff9c622cfa07ec76b0eb214fc02d821b11f20f1c47e88f5196a28c48ee8b6b003e03f4c678a53027a30dc1aa80fe827b016c3298b4f167e564c1398aea81fb1d6410d876b078e32d4ac988f516d6016c47e865323ba2bac0ed8b4f04e62cfa073c64f0fd6186c26884991a2903764598b3e808f011c7d3407f8ede1bcc2878a1e80b71d6410d8e7501ce0fbc10d888107ea016c3d9849b00fe4a1482b407f81ce086c44083f500b61ecc24d85610aa2097418780fd0e262d3c06e807f10061a5436088f116d63fdc33d89bf11a9016e1f780e7043622041fa813d250a2f242cc87b701ba01fc4018b690d2a016c3609405123504f610d8881061e039c0b2861d0c2a04f46e5416581ce086c44083eb061e4e7c06e807f07de1304262817f00620a8c13e8619268a326488b816505da047a13ec21b1102039c1f583ef0cba3b9413e42ed9aba5c4213ec8b5090905fe03f80e70056042ca4c88f91001039e10d807f07de39d4440830f01ce1e9c1fd82a920822fbc0bf84c1098a217c400417f8c3a18540a48dca81cf086c1f78e751102039c0bf82ed0c3618740a3827c85db1304299803084fb196410d825d169e2da406e805b110201fc401860d0d8215843e184d90b86143441c8b6b11aa2a0c4fd8f27167d05fe10d83ef00fe39d412e80e711020c3c9a2865d02fe09f413782750f5600c426087c311ea170c10d8c9910c61cfc427427d87f61ecc62a849b0c2909763fe8bdc82ff35cc0a3c8cd1dfa3afa073c21b07de01fc73a939f01ba564c07381490296021c0a183fb06d2233c16582750f56051c25e84c504ba2da402d880315d62dac3738179293200fc41d88d505da1d3c1828b16828f086c1f7807f110203743e18f8f0b861964286803f10721402073c21b07de01fc73a80e709361eac942861c81cf086c03f8e75110203743d983e901ce19640a3812317ca20fc286849f0c1a05fc0a7414784360374ac983ef00fe39d4073865d05961ecc3fe8b4f11020fa4bd88aeb0dce051c467814f0c3a13140bf8b6b1006526401f883b0e9e09ce13e8c6a828f18340a387c302f23102073c21b07de01fc73a87b30ffa) (ReplayFast.packedGroup 6 0x24c1fd8115001e540cad78031087616d4054468b83d25df203fc2b700fd1a2626287208d0f1d847a446678a5a199a342d7d50cc910c632684cb04320c747c784311b4600bc2ef43ff8abe0ffa341cf5b2eb91a062ed8dfc8cd70e947f383d7099a1854ab48375047519a6843861d0c32132c996823a8ccf14540184665984e3c9404942438072024c12146618a26142401f465d86aa56dc2b44659a0be3a9485785648ca717cc494464f968e2d143dd8b4a8c934ea456841eb89d627244e6890503d6243a31fc6f9102e31ea31bca610df627dc62d8c1c8c570d841ec45bb873a2c0c0248aa48aff224c103891e85c321642bf885a859f4e4c16785ba820721dc08142dd85ba0b821d4c00d07510cb617f832c8c2f140c3e443df89ca0f7a309c5e71b41032e32680ca829b00ac0a64079a6ba01e20c8c7bb032117ae448950e8bc300acb1145df8cd61b022dbc66b0dd915c633586bc801719ac005411f8cd6047a2b7c66b0ae1048633581208ad719ac37345698d222d3a2b2c68d169d158eb248b4e8abf5bb45a7455baeb62d3a2a6c565169d14fe3568b4e8a671ac45a7452d8d6a2d3a292c685169d04360868b4e8227044c5a7411982322d3a290c6af169d14762af8b4e8a2b1acc5a745138dba2d3a287c569169d142636c8b4e8a03156c5a744d58ad62d3a268c563169d12ae448800d0a065142081c87902050f062c084aa84b70bf412d43a987520f02258c3910a25079622181e48937003438f4083872a020a21cc6991bfd0b9e94d82e6819710e406543418cd60d02241c4092cd508e611c902e890317b434344778eca3692231c3af1fb511864498d7688bb224c6e0414d829a3f1222dc7730db5114e1cf8d5e87eb225431f434391160d0a1a9c89306a50fce52c8a1087e30ea484843ef8efe37aa057c76d015d038e1dc80e287d7114c9ff43e987521c2a1f3d5070a410f763b2854c83bb0c3c0ee43c98c9a116a1e3c3a51e310f0e4468514877b20c47c043b78ef260fa1d9c3b919090df63b0837c811b1dfc046431387660c4a1dac27709610ec635b911c86370c6c1f9438d8fce34a21c0c89120d10dee47b8b6a86df126429243698d8a025c7fd4357aa064912189c0b906250d563448b4e867b1a3c5a74335983e2d3a189c8950402533c1bf8a590a06543c618864a860b1a4c5a742edaad2132c32d8f8f0ff1018e2a1806285cf00c47088c512e36075a166c381074a0eb42e54025804a0e320e2c02503890b260128a4e858f009492842af804a54ca151c0250cc109f6012866484e700945c24271804a2bd2130c0251715097601288fe84a300945c8423b804a199a10dc02516910836012866883b700947be41d9804a2a8a0dfc025112d0696012878a833b00945be4185804a1e0a0bfc0250f1905b612883c5003d05968ce84531d190416082875082b719440438ff0827f186430e864d250504462598d3a82071bd437b840281fb040c85640e789ca0d5a069ca63144208ea004c461062a223c004838901ce3c448a782c901a62fdc10640d38012034a02bc05711a2363407e889f14c632dc4618b571e422d5207ec02501f9039e00480e681fb2e145c58f591d2e2cda073c88f062a118423b838281a7223c5eb400988c20c5402b8009058e0fda004c00908c20c5402b80d3059a3884996873c81a7617c13d802b1a1d0026230831500ae034c138800881a755d4073400984b20c549c48b6901a6388418a805708c200249ca838b01da227c5318a61196e28d44fb8b3f1006025c02b8b4f1ff62d8c07e866d0f461e7c37c87bb16c220bc5b240fd918639042008b6519de20d40b6803e81db00945b340d3862a015c2308009272a05d47f780d281cf0fdc09f83fe81a70ebc06240b397da120a047c0250c6d01e63d784b10f59018e03c95ac80bf424caa5405d84ea117402f405b8c061814036917e808f196ca21403380c2021c65d88cf0c2635c2012d7d701a62bac3ac88f916d2018c5a7802500b600cc02e80b3011e2c0c21e88d9150627ec0234063804a1d6402d803300ba02cc47e8b0300ae2dac5b28a99167e018c5b180e7156e1afc7ba8aea81cf018c0198759004a0f9c0ed406380ae1d645b5802500b600cc47e8b6511f22c0c0698063186e1a54a42929b2d0215ac40185b712cd018e3ac802500b600cc02e821b186e3e7c031929a81a75f2401240c3880206a4744403380662d82059c03316c200943ac864f077a086c02e900d20e2030a047d7d70eb21b140478c4b012e016c5818025043600cc5b0805d016623f432790712f922bac55b8a990726407c4cc8a8313362944076851101ce495c0a8843d06062d945af88f916d21f2c30f8873195632dc74788bf261a056c34e869f17c102ce0128759077a4034047403391fa0094076851100b62c0c39580d3042a03f43c388f916d25f5c088803316ca02cc541904906ea2baa088c8fd16ca23f4076851101a6085439580fd0f0e009408897d7101623540598a8282232cfcbeb88f916d21cac47e904d0c3e03b4019903b11a903f610d80250eb223e45b483bd196a00cc47a872b16d623f402d80fd15065f24bcc40fd81da044410d80250eb223e45b483bd196a00cc07e89fb0bd65f245754111843600943ac83bd196a2cfa07eca9901a6085439588fd0eb2009407685110436)) (q (ReplayFast.packedGroup 6 0x7ae44f8a69182a298c17d85ad24ee17d40f587aa901b13543ac480191aa200c32f470d9b6a1c3444047fda16a5b1a3fdd7312b811186211856506aa194423047f789a215a438dc71b023252623f6c23b210e1ef430a47eb82261ef430e8615010e08ea3d3c11319751c663d3827529251aae4c787b2884726441aa433f8c2a0cfc26687192955052630c90870d560524211938f06d91aae691874b00560db233cc5ed24f61b247a786790d7a399c4f486aa88c3421c23047e980fe30f2370cb5f16062bac3708b628fcf2ddc57c8b11169a2e2418185ed24f106360c696ba8f9f2dc45858b8315422bcc5a383030de63d9232cc6590c3115166e685448f93326c3e1d27b167d1ef62b4905f0ac9196632e86590c291a46348856f007616f473f47ab976a3ae23d2c4a1058d1e7690f8b3e8f372d7c7c48b608f33048c41c81048a7744bc29d8d7a87072254186838329de030401f81e30f1b0f34bae86110c72335a3c5c23b0c3103860fc80e082430484ad6478782c64c923c1ce510d0e133475f90468efb1c9c0d48dc48eef2d8c4448b5e8edf1fec0188ebf0c320524467476b805e00b46918bc9083612e23b4c89b01d91d7686d8d590f32128a3acc4bd0cdd162629088cf1a461fa408982510b7a1354ad48d4e88c3263c30e413f8a4210dc468813f11b21b141aa856502de59fc30e86190b12263c11d8c9d2226233cad08ea50e321184b95413f8a425704ad4844d08e204fc11d86190c5e1dd484385650b7a15a209fc5210cc20d542b285010a9a044c3ba869319764e3c09f4559801a00f42ac827a8e9f1d7c27e9450824b2f9c092802d0f4a15ba309c6991d2a184a127c24d049e1dfc00f4749a53652f4bae473589a21eca383c1d120421c1a399c34926fe4a6a0b8c56906aa05c4740473180f22f0a38fc41504c2492cad4803f0232387238dc1130e163f342af47179c9e1eb2389cbb5126a502c4a380aa8e1713543d646b58ee61ad237fc2f50ece0dc644890531f6a40441b8438f83020e3a376c4d12e191b9e61086dc8973098426894490ad20d540b884b88dbb09bcba995a90a4a4fc22d3c171021a05bc1aa97090b4d1b6e28795a88db309d442087ae89bf3c0c0f786fb121107be78187350e6607bc26f46d7a632235489588d68d830bbc20b826f2ef51afe925935d0f5a143c26a84d12b5200fca5780b28d7b204c42846b58d123abc03e881c84c320ec130411d8b4e1eb2057c0af0076047232dc7ad317a169e26880308af31c3c38b86f705225aea2b3c89111da082432342a780361dfc99a82a704ad12e601f94b721c10c665108cb7063110be3d485670af1107626a856887231fe40c1841903450e3e05b865508390aa60c08e79016e0aa49028178846f22442829853318a077c11b864a86e7143c1aa431f81da2bac1c88ad0856f044c2b242af8cc20a6e268835484e710bc1b242718d2a0d52130c50f0f5904763bf82f5007a176408e86d684a3044c2b441d98cb6359a0cec321020e063c076821b033a172c44f8a6914c230546448b6304ba1edc5b5965111ae425c5b08b6502c62c0c37c8bdf2b82207c15d85211a4a49ec1a89158833b063c076810709962d8c5b0821b03b2067210dc39b156d076640a829a833b227419085cb16d629846448a69182a298c51a86f91dfe5684c00879b03b2058c15b85a705061cd469281ed00fd063e076819d06e6063c25c93ab1e7e32ecbc38487024e132c3bc872503521edcad88b9900c2041c35988bb11e62b446e2889f14c629846718a3519120cc443c82fd05fe0c0448489b108260a1c0ec8b8905361e720ecc317212d0676023877909962e64076856d15a1063e0ce818f04b906763bc84cb1731063e85e81070d66011c5688251071e06740ec818f0bda2d145a3864f113a298c7cb8e1483b3041c5b0418f833a0e3c08386b315a2011c12881d915d633540c786b52969063e5c1818f1611076617d94b5168a2a7c44e80a114c246dc8e28bd10e61067608386b315a2011c12890bd04e6067413081d904361be42f682af19aa09c417d80a120b226f44fc831f1ff50abe08386b3043617b40ce82730df20aba1c7c1070d662b440238251217a1af42f686bf04e606740ec86f9071e2bac66a82af9606608415746bf95a20e74bd78a9d153e2a8466a86f90f762c0cc1093768d7b086c1ce8a94808f1de402346b585fa2c0a128d0bd04a22d2c5c38b7f154a17b41ce94b505f60bf457b8cd5161d1ace3bc8a9085370a6c5c746b1ab520fe2357cba10ec25a6439046ad912a4d946b583828d27157c2b243098612509a348c503093d0d4e3ad8352872708049274055823e0152114c013072608a2346c6ff0d191a3e3ad89b88d1b1c0415545359ec21d521ffcfbb30e25342195c89128a2626c06083c683ab2fb4393849f0a9a1494ad4832a833f1c8c3908a150b2a23342b8802b028207540cf83fc84972fb401f824b317e0ffa24dc4ab1ad2144c1a940f1897e0d940c180f088d3224c1008aca86df2fb4234416d85ea05b47e742eb8ec220cc0ff82eb0eaa21d41b7872088774d4c3c480aa822b2fb43ad845b1d5e11a2054c10722221d6c34480a9295e419c08a844f089a3d844dc84731d8504563ad868917da419c795868917da1fc41fc800f05d102a6a5790670eb6112c44985350936) (ReplayFast.packedGroup 6 0x2b4460d860b02b2461217fcb2d15a22a642f384d72f8907ce448964b1102140c03b40c783e6031c0f5cbcd044d031e0f5852103e6031c17f82fd863e3ab4177cb6516be2bac0528b0283d707cc06381eb05de1ba45e682fc85ff10ac17788a71a4606fc045954f097a187217ec2ef0f861e7440188d32f321db406f88a70f5a1ae435b93cf07660ccc30784e685df0ec46a1823d90fe032a0f5c1f3063e227c5308c89047207ac11342398cea227a0f5c1f3063e227c5308c8916ca031c288861f0c9a0ec464e823d1d7e1ae446482ef20e628f402082392f3240f43678b0321822d7c5758ad116c22ec485681ea84731db411c423d876232743268d23119e086401587b709420db477c879a83e7106c0f983b900ea3f2c0be811b061e356c75f87fb03521994121975d1fce229cae0811f2ca23a9c3db83551ba21b145768a9b072e39ba0f9c0c7063e07cc11e85212b820e1c17f8bed16ca227c5308c8905f90bfe25e93450c3908f618f889f14c2322411e82b7b00a1f0a11ec31f113e29846448a6914a2298c51a83cf0c9a0ec43b7828316c62d941e88ad083e7106c0f985210b120adc69141f3863e227c5308c89018e051c3e1879d100610dc826841b1fd2195c691814923620fe41da8759001d052643f8bed09ee36620a3c64d02923afc35c907317da592ca608b6116ca10dc64740c7842a0bfc039872b0e8e0c7c44f8a611912031c448888105f2051cba48b6503e604fc290807308c215ac28996690cc2401463691a283e70c7c44f8a6117a232245318ce314422bac18f903d2632474449a893112d62d7c54c8b0315a236749d18bad03e5051e17f80730e8e031c448831f113e2984644841b1cea140c63e823d1192183440088b10d8a56a4325912f028d08f617f80730e8e031c448841b11020c7c44f8a6b129a29845e88c8914c62884ae08d230f6e0ca45b28aeb207a224473a850305f24c6430491d112562ec44af853b1cde200c2f5823d03be050c1af861d09422d7c38c809915311c66856870e8a77049c362864b153205ec04b97d90a750ca620d858908c1031e18f889f14c2322411d80c70652178e290856b8c2a05e630c898f0cb9031e11d841b0f461f0c3ce856b100610dc72f86570cbe3bcc30a86191a4618bc94183fb131e050c2f18499018e05e438c47a3883614842c484228e8f0bfc039801f08560ee403a88a70a423afc35c86b705de28ecaf281cd076621fc12b860f0e8e31f444d867594c23224194c7c30f3a234c31d42ff85fe0c7c44f8a6119122d94113889f14c232245348a5114c628d451083cf06523afc568828316c60f465af900b260a06c436c432996c6478421b8b5f083657043db83871f5a128430e9087268a525217fcb6511362984644822714c232241dc842b1f9605f408d830f1d7e199412185972eba3f9cae0811f05fb1f3c5b142b587a22ada156d65116662cc4b078acd1136384c17e8a6314d2298436686cf24ee28d460a8c890cea2f7c86087a304be07c2129cb0b15922c245838afd0df2384c2f3889b24ee1b343678a6914c20bfc60a8c8917be0ca4ad042378576094a003c43d0bce1cac5318a6119c640dc3bd8bd127460ad411b882f109a06a41568006914b181c0dc806923110cbe45d806916a20cbc1488412848b49dc5d88931126a42b40dc824516a120ce1a886c91e9e487c7a084371a4a4c4c03346238bce3cf2052c89f14c232248608bd123a210f486f8bbf203e476c35e80a50c4620ca44cc0a5244d225e86f8d3d0d8a201e86683548f9f37648f086c5086e0d54a8597308dd31ba444b889b14c232243e78fb90d922d123e7c80711311ba657986e90f9d22668288f28912f2c445848ae115fe5cf44038c6a8f9f2e3c5798b0b087a1f3a444cb2d16c2179ca5a423f920a25145d880ab047d1d2e2d6921913cd149e7988a48893b0aac3728330884310843a581c30a4d02064458839024614f43d7833724c2509424e80812199221e5b18aeb16c24e9458142eb892a0bac9344867904e219a441c8630aca14b4018487390f647e462e486d99122f4443040918bce325c048486b8a2a233a433c89128511f1643382cf0cc106d637987c5036902464ef8605012243ea0dac1b50e21219e44a93930172077c9cd864a90cb298c5308c8917a2407c0258097019a0b22431c51505350f0603483c0909f29846448a6914a2298c51a884f16c512be25784a5107d1a6e2f3869b305121868cd94a490af1b2486f48558b02283241fc3091249043e449876d0402043c48f42e185c220fa003cb51000d21462f288d71e9e13a42e6484f98561b62421ca21192e279ca8c8c58883b107452c443b8ec2609a0cac7050f1e1284252910d127206a40008195087521060db906e907f412c42d48378bce4152291c4b30222148cb4d85cf0d5120d636980a71cc504765e4811c906742b493b42d38ec2072452082d308d120be4488761046e2554c5248298bce1b34807869b17f120767a3889c8fd30adc65d40dd8e22375406e46d99bb24784403930d02c61fa202fc6d9111620e440b8c0f26ba3fb402f4819b1d6394240bc8390f5e048c4458799219a1d849308a15066e3d6cb50477d9cbe3afc3be4813898a2fb49c4477d8fc6233c20094a9099a1874030877c8c8b0bfc32247aba6562cfa2fac1b12601))) (q (q (ReplayFast.packedGroup 6 0x27dc36880df16c21bc467d8e130c42401a06fc89301be14843b596a125b636d464e84d5083a0d54bcb85a71f9211e206fc5ed0f863c9c419880309b22f1a06ec315191a034c59f889b0d9217b45308e13191227dc669883316c1031e0638b5e81a7112c5018315298246c413a83b501bd031e063889b14c6034c06e40df8232044c01f8bc900621eb42e2886281bb0ad454c8ad1165a2adc03781b70baa17fc43c81591ef1034e00b80c7075a085444d8a61191229a460a8a6306a22a645688b2d073a30ac194810f16c241343788c8f2372384c40f82bb02c607c2063cb5f018e03745b18a99300a402c5818ad101a6087c1ce889d0eee1ee45318a61211215ec644813d07a6478206ec0c7002e0d4454c8b0315a2087c2e5839d214222745318ce31b3a037c06e8b6081bf22745308c89218229a460a8a6314425a443788c8f19e6207c807844103e21f340c440dd875a2c0c54c85f9117618a4087823b0bc62cfc1ce889d14c6338c6ce8a6113ee32244ef87c91e5a19e404f80fd0d79031e00b844b062a46c412c8a03210e031c069cb63153260145688c3d073a2072063c3151406112c20d8efb29823afc9838d230c3a01cc25e800e802f005c5b2404b86061bc43a19277240617a4389401796be031c06980110096212c02580c701a610ac00b826903522d8c80582271a0a3722051c8910145012e06380d30022005c0668aeb16062c640258395156e037444d8b2d14c232241028bbf114e200c34a80df0bce044206ec0730b0e229a025caeb16060c0c02540d3802e031c066831f1d5a012e44e8a6314c232245e88aeb1606034c8e8843d177e187c02540d38c762cfc36482ee802f2d9400b8b5e80eb19443fe4017802e031c03a80d300220eec18791331f5e356c0d48061260a2c7c59981011ba9034e06995f480eb005c06383c500ea004418791331f5e226c6ad81a9165a298c030930514422c7c06e810190ee14e203ac017079e0c7c44e8a6314d229845108a3514a232245b1980520162b444248c3d1b92062c36c4017802e2d7a013c23f126226b41974017818e040400b831f1136009c53140178202031c44e8a611912298c67183cf019a22ec5758ab7004e2b4417d81b7002e20446738c7f0f9a26ca013cc971442004483d807522662c6434a908b1659005e44e8a6119124c645e88a6912ea29445318a2111760bec72d81b70baa24c49318133135a104c1468bad004e08ac42e90630a32005a080c41b018e0ccc080831f002201d4187811c8203040457541b98cc20f42080c41b018e04040088075061e0ccc08ecb19165a599c2f386950221040644e8a6119124c645e880c715a20bec72d8101167e1b445d8833314c227dc5318899215a3cb2080cad101b222745318b2d185629845e88c891cb64c6445d810111aa0ccc44e8a6117a2322472d82fb2632298c6718c9714421b3441b869b0bce0912080ca6913aa298c5108215019a204482686bd1262344c4f490a3123a2c6426b801502225a6c0dc86970a4503ae08e889c818f2d9457580c71fbe227453080eb2c5a2f446448a9916060814bed93a3177e2cfc0ef8803112217acaa740eb96ca2d7c0638fdf113a29846448a6914a2298c51a8a2101d60f3c55b8b63201637240da81af0db103ae0638fdf03d603ac44d8a6314c2325c644810108c21b3c36686c916be2d945758b2d167e4c642f3893513960bf421b8c8f16c2182443c887318ba168433684ad09de125a17ec41b1df60ec20acc15923210406063810101d707ac0f986c901d62cfa0f5c1eb05fa113c230c41b061e09442968515006209bca608c2708e236fa227c1eb018e040644d8a6319c62d7c5758b2d15322b440808ab685fb07ac44d8a611912611c46c843705fa0ec61878bc329825f542cb41eb83d607ce290825083d701d406395f514c227dc07580fe830b027c69240ff95d603fc54c40eb80ea031c7ef814702fe01cc255964a818f031c07581ea823b2984644822681d72d9407580c70762061444d8a61191207cc08e420595d62c0c8248b6083e71b245758b03167e41245df820516c103ae0638ffd1135031e1d883b90856031c1878d1b03e6356c0e197d517863c9421b844f24ae0ccc6a386c50d922d945758a99167e0e5c0758c8f16c10ec618f889f14c232241d882270762031c18f889f079e2cb45318a2116be2d945b1900b15a2212442743b1818e0c7c1d88ead05fa0bba210c4d506090bf618f889f14c6338c17e8b2c840b200c10243b1818e2cb41d8833287a30dcc2b28119007d0ec618f889f14c6338c17ec5e7063e2d7c5758a9915a2306c17d8df90dca46da102c76d19d90616063889b14c628840c2820483e710ac1878d1b0d0a356a0c2c89b14c2322417e818503e62d9408ecb032846200c4058b6101bf0ee421580df114e1c2c296929b2bca04720f9c2fd0856031c44d81f30d2a229c46787b7070f135c3cd41f394c6325c6eb8b2c830b0bf41dc80c711362984644820d003e0c3c2108d5b2faa2f0c21b8473030a037c0f9879d0e3d06160c2945504a90bfe4fb8c891f564f6a17ec0c705fe0ccc17e436d8c3e298464490df177e10f43628864866709442968515179200c413786e684a3106c4678d2304a2135428787a917da56a48d843299136298c64b8a2116be2d9454c8b1909ae) (ReplayFast.packedGroup 6 0x36542e2938b0609072664e842d08f61cd4268909f304a093209fc0170fc601b409f82b50b96056209fc01700d61f8c03b806d11362984644819d0d2a04fc82687c2833b2a645688ed9165904fe9968895075a1f8c8898c9d085a11bc15081e3182101de0e486290e1220ec357406d802e189c036806b002e01dc290819d0cb204fc15a81f12ca24cc42908565210e187426284cb14b24ec411d41f1827e0ad400b806b00ee0674290806d2d42227c2628a610c3a322484385650d8a3764be9413f802e01ac03b819d179a04fa0cec5210cd2280a09fc07700da005c0c7813f00d6007c06383ad0a421964865823b0d8a0a842b284c51265051e5b18a9915a22c645b0839d1142323c97f8e6f14d2058c60a95fb0c7e13b2063c3ad0ec2345c234407780da01ac00b8a99300a2b441ce87c900ee019c9968b0280ef601454c8ad1073a1f245b18351042a0eb4169889f16c2298c534903d1cde1be46478a35182a058c21b95fb1c1a0a8415d81f109b2404c692825f272101b603580170fc6071c3138073142a01b439a85210e5d01ce3f1910d1eb6132c52c92db00e501b600b8627038e0ad4568814700ce1f2458188030ef901ae5b28017018e3f7c035889f14d2298460a8c8900ee01b40ce842b16c6089c6ec91e1061e1b1421b83f904925f54ae08f990ccd067611382b7061e3d2cb66406d80ee10ac03580c71fbe227c5308c89002e1f8c889806d08c2199c0e9833925361c2c40196a680db005c03b842b22261a543f1806b018e3f7c44f8a61191229a460a897514c6325c5758a99156e2cb498c85e7207a34ec4ff84a100ca01b488681a9033a318458c83cb1fb231bc25282db03c22f620cecaeb28d62d848268223191e3c0c16d8445095101de0ce806b018e3f7c44f8a61191229a460a801711765b34122822711223d2c5f6939f0a061d3c1068076833b01ac06385cb1fbe227c5318ce3002e1f8c0ce81f30cce1454581822b8dba143c2f041f3a2260944200850a833b005c3f1806b018e172c7ef815995322b445968b0300de179c97295c080d7005c31380c71fbe005c0f9806b033a227c6458158833b0674568415980d607cc11d82b70a421fb430c406b80d607cc063965115a22bac55b8ccb16c221dc663406b83e6031c7ef80171122227c5308c8900d614840ac8fb90d8a15941aa9087225e187432585051d4905660ac86c5302d01ae0638fdf002e041c44f8a6b129a29845e88c8914d229440f98ad1207a3f7c5758b631532601455b8b1905f6396c98c87bf002613c45d8892700d62d6c87641f3818e08acafa8a6113ee172c5758a99167e2c0c050922703e508ae0638fdf028f005c45187e315a2019c44e8b0314c2106c3be88cf1912051c4018ebf11aa235c0d2826f0d8a10dc44890050e7e5ecc1fd40c7802e031c6048eeb1136043e5308c890409031e45d810f018e08ac122424991921fa2122c31f113e298c6718c9715d62a64c028ad1167e245459687c900de4e043c48dd323520a4442a422b818e043c18f8017031e08ec44f8a6914c230546448227045659443ed422b802e063c3c187f519761fcca398ef30fd6434c591879c83d709cc88941c78fc63cfc3c1807283171edc65d8859024e0ac4483828b269906262388bea82b3106c2b287a7119d043e063861f063e2bac5b1980515a20bec0878b61113a39bc37c8c8f296a29a45308163088630546448f03103e24d42f986d4821f2b4457582fb1532031c5b1831f002e1d840878b2d113e306c5318a61192e338c6448df9044e37640d486c50e461c94250860b0c0e1a542f387e8821f224400b80c7300a0c7c44f8a61191239bc11386c531d61e0c7a587f311922fb434887e881bf06a468540c7863e2b4457582fb1532005c3f1889d14c629a45308c9719c630546448bd12632396c063820516c2413436083332b823c0c81e85ad0d2a3afc49a8b2d217e2422063c7e30ec21e0cc1c8d871659005e5b28b5f002e031c33980df03524c145b140df818e043c06f8b5e821f005c339956f061a10ac3c085a51792348c087936302b2071c3d9858b273105669b1849303ae00bc3d9857109a904f6167831127250476a838a08821f10ac00b87811a462f24339956f1ec60fa40e1889b0a2a162c2498a610b363224a248803191a1f0a06fc017018e19cc21580df021e19cc0d4956f00c210ac54c8b61209a2adc378839f1b9e227464791b90f6e298c530843703be233c64b8c890aea1a5444a82030f861482087c3a5061a043ca83814526ca53aa087d3631842151412440df802e031cab786730386037c2158f6303522d841ba8b3f2cde384c3db86c50d92233c44185212fa9040622591b081bf53f4a7c862908aa0a62063c0df018e005c5af8b63300a402c56886f323222adc0808b03043e043c1898b61088e194432a8386821f2cfc982889b24f206c453085ef0be2322448286d12206235a080c44b062a3db48d88b6104b2226c7a3980081bf037c5af40fd81723d141c7919d0cc5037e063801715a2037458185cb01be0ebc44d8a6314d2298460a8c8901fa2d8482686f119e6235c80381df086e54d46d740fd913629a44ea8a63192e288459680cd0626043c6d78b1909ae401c29c81112d360f0445240df95a2037458185cb075e036459f889b14c629a45308c151912)) (q (ReplayFast.packedGroup 6 0x325c5758b2d156e179c1ca860500c20d241878b030c761b2410740238c4e10ac88987e326ea30240e88eeb2536329488696e109862eacb8685711b2a17147408304800f2d945e6806d00d6019c0198007002e01cc5b191e1086e008c384810116c2087c37c889b14c629a44f38c15004e36ba036c067000e005c03696b680472c640398b63300a00cc596889b14d229442788c1513aa298c4d38ce3192e37648f08163086e2b44033800700d6033400b8215004642fc03a8b03043e009c6d78b3f040649dc53280710e02096a03acc8d1eda1f6a011c4f123c23764568870511761a5406c8b03043e430403a8023080a411409683e104be06f44b48965124644b4895910a80eb2834354828f13d244aa039c06706a2001c03580170fc601d40398b03042a01dc06290c116c2413458c889b1c26235c53484370882305429b8b3f0daa0fb4a9a406796ca031c033831f000e005c5758b63300a2b4455b96b705f639bc0f2889d14c629a45308a5113aa30546448bd12d9a396c8f080d3086e570433380dd0ebe3bbc73087f10e45037600b96b7000e034cae08695156e1efc64b8ad105f600cc5968b1909e203746d78b3f04061dec53282aa81bb187c7a588910daa2fb49cf8ce70b56140c28d84a103a9031e033831f000e01ac00b8b63018e0edc33381db14c2322411380d9ab82034e6ec86c50491031e5688aeb05f600cc5968067300a2d8c10a831f000e005c58c889d14c629a45308ce314a230546448bd109e2089c8f091d10316570434a8667210a0a0c3438b61042207ba033cb65002e001c03a831f006601ac03396b680eb1f8c12886670a2a08aa033c067076e1de40f540678666609c44f8761021d00ce0358017000e148487f803300ce58b400b800700661484035818f00ce1964328807503ce031c44d8a69182a1f6a063c37d018e03941c94075800e005c019806b00ce0c7c07540678a42570419f8cbb0ca21faa019c521038e444c64e84cd09a20d6a003cb6500d6001c2e58067006660145688b03043632343e44033863e019c01980070b9601ac0668aeb16c660145688b2d156e0bec3e485e7113a079481e8e6f0c3e298c53086cf192e338c3bd903717a224c411f89ad0d360cba033c00700ce01ce2e5806b15a203745814067863e005c3f18033000e172c5758ad1156e2c0c17d81e5113a40f4ae08a6314d229840cf8c1519122f448e88931126a243c49589ad1396255c03385110ebe2d84b00904d06b217f2033c2fb165a179c4f3801700ce2c62003c06b002e01cc00381e716c6226c5348a61182a32248f087c3086e009e18982a52a69001e18f8073042a00cc03580cd002e2bac5b1980515a22cb417d87c90bce222430f88911a261d8444e8a6314c2001c64b8ce3206e1dec6448bd1207a1a6c98c91d1004d01ce00b87e300e601dc03580c515a2037403a40c5876e1de400d8eaf0e4203c425f8f9c80eb2d842a38e13112a02e4362919d0c961c3430b97e680e70c7c00b87e3006601ac5968073076e1de400d8eaf0e4209cc07884a1097e444c2a1869519422cfa039cad115d60bec0198b2d063e005c58c889d14c62984952903d19122f4498c91d1176224d44878953135e019c21d820480cf251c64b869b19c6179c17d87e3079e570419786950e96024430186c9032900ce5b2806b0066019c039980515a2031410d8c9a80e7005c035806700661f8c0398a150f5e200c06940678066036418f806b300a2b4403387c92bea39bc5818a690d8a305403a96cc81b300cc03580170fc60364afa8a6119121f0c3ce880311a61ebc50a910d099a327432f863a806701ac00b81c70066079c069c0c51506337c3b440c591aa18043e14033802e071c18f80eb08360c7c00b81c7031e01ac0668aeb16c660145688b190f920bec30f8651113a40f47378033067e186c5318a6914c21b14367831b098a40dc60a8bd100ea010411f8b610dfa07ba035c06b16c901b6080810a80d701ac00b806d018a1ca4ab78673074a5f540e581d301a6199c7ba83750ad215942de85a30e7a541c60640d380d601b4062956f2faa280c00b867303a6072c03083a50e520c340698b63153260145968ab71606179c1cf8de313fe39bc5348a610d2e294464487bf10524782069c42b0fc6444ca2484330b1615c2062c06b002e03142e580d3027e2c0c080ca03062a0404089811919765704333852504ce09ac01f855f09e63d0a09fc0d3018a172c03580171606042e50183150202044c50a8cbb0e464c1c0d240d3818a172c581806b062a040412c806d018a0ad444f8a611912298c51a85cb01a62d8cc02819d02b2376433687b70f3d0316069806d00d6005c0f3810b027e1c240628b6315322b445968b61043e2c0c1ce86f91c26323ca468441087e06ec295413f8216005c03580d303ce007c06381468217005c03580d3042a01b41a8813f0e12031412982ad0bce2d8c54c8ad116c2087c1ce94b4818b1de41d6841b0896280c18a81011dca06ccb84827b06ca00340fc810b05420314927413f83ce0d4400f80c7113629a45308b6315a22cb45b08c15191237648f085e70df2446cb0886cf1d0e1732069c06d00d6005c09f80d32c5a034c3f183ad00ee07243bc9839039e07ae33381ea83931f8c00f81c92226199c29685151eae5b8426787ad2e1a) (q (ReplayFast.packedGroup 6 0x19842878304836300145b041ab9162128473b8baa833f189475c40c78de222745318cb7227228843e58e270646336446091b5036204dc3298116802b005406e887b018d005610b889d14c6473c65b9139002906763eb88c105221c420c7c89d14c232245348c1514c606142059098830b32dc74786f1103e473c5ce900f247d036667190591e5e194a00ac6f1002a03640634149830a487a002cb5f000a2b4485e88d10e5601a42fc818f10a622745318a6914c2288465b8ce314a22f4407887cb00fe38cc78488c1175e24a44928401138a3e2c5b1863108a220e477d819d042a3db40a48aea833b222c55b81b72322418c76891890942144463280411f8605fc54c875307020f9c656820a8333222c930977703be3fbc742418f89c200160028007031d052617d81018202211442c4101925a291c79889071e262092057c6d710b501fe3e8869d1c29008e3648e30800b2dac5af819d000a2b440788b6500d21d9c17a807f0d76063403485f9113a38545318695196e2ebc7c5802316c501fe44f8a63196e01240cc88c1080222fc34a913914c22f446448a6913aa28d4510818b0e5601a42fc8aeb167e045c2588e5b0aee160403f8b19175e05648e38b6310ee136473e819e80ff062c57582fb16061d9c03480af15323004050843700fe0d7c5b181df104e040479d8efb101a1d4c3aa814902265e1c3498977192a56b203fc6f3186a1c543d0881b036201fa0cfc89d14c6288453089f717a232247a78cd3294a2ec4692985d0e3106765af819d16c9008e08081b90fbe3cec2268275004506762e5800515a201a42fc80f10332227c5318cb7118222fc89c8a21033a418c55b419d8b02045a0ccc7b73106209c35f8b028167004c5ad400596be2dac44f80f115a200145b282f503161d9c5318cb722723c245308bd119121cac03485f90166224435d818d117e23047c5869d08022bac5d7892705f612c472d8b631762182441396131fd216741c08072831b1edc1b89882816729845318baf167e27dc64485ed0d9249ec6698f4f1e823602039c0b3007d00160028b5e808b27dc64485ed031a1e1c90f400596d62b44034807301e21cac2fc8ab71c2a1a7c44e8a6314421a7465b913912522714496898512da24944938a6117a23224534897513be338c0db9191000a0acc43b91891cb6342c5d880450d9a19fc737407395a21cac03485f9113a06645348a6112ea32245e880f100e62adc3eb889d14c632dc78487d5125a261416f8929138a25b449387c114c22f446448a6912ea338c51081b7000a088c9318e5b03c222f45d885f30d9a4fba0ccc35115a21cac03485f9113a298c5348a61144232dc6718975191203c478487d70faa24b4494896d130a271455b8005836e0acc16f822303ea001419686f71fb211d20cac43d23a22182021c0130085063e429825c831b32240a391d324f5062e11680fa82b304dc38891b50522282a021ca6b129a29846448927125225744a081550085051e4fb8c890bda487c93d8f4f23c60afc6c0406980d203b209fc76d192501a6596806916bd04462f3874a80d301a407880eb217a1a646a48cb7215622fa087c289160503be531806f80de32a2075c00704b901a603480ec81a70de448840af845a03bc0574069965a2d7c069831f01d62b4410d80f101f60e74034889b14c60124085ca99191a2c0a07dc06b003e08041ab8455190d03ae5af88f701e22dac075831f15a2086c116839d15322d841f786f11b5e031c59f40eb965a034e5af8ad1113e298c64b8cb719c603c489c80eb01f6034c44f40eb913e298c43c887b01d503ee43b86f701f5040641386be81f71bd4497849c81e3001c5b440ef85ea0f1415340eb9442325c65b8c2b13ce44e498f830122fe0c9c3034015913629a460a8a6119124d3c40f8a63196e44e44ea84e5018e17bc2f88cf510f603ac5ce8931033240cc06e891d073a0052075c6d31a8e057c76440e5a2d20af206cc5ef0be2036206ec40f21de364a06cc029124a271c48084b70be9031e44d8a69182a2984644934f103e298c65b913913ee338c93b8a4b1e9e0bec1809169173a18b415e8ea1036e0e6c91d408f82263cec38d4069811e01a4378889b1972298c5348a21192e27540638a4b0bca39c458a406996862c742f284b3113632e4088853914c61a840348cb70d4e210a047c0072e7e2c946cd8b7f0de2210c531808e81a7298c61580c79136298c65b9139144232e425a8925208649dc180917f10e24c02036c06d113503168688d4680ef4c049eb8293031901d644f8a6113ee32247a781f680e712c43198aaa80e3227c036cca914c501ae17a87671af1019e55b8aeb16c62c0c5b58c1716c1015675380ee80672cfc5b18b6116d6120458c400791f6001a013caed2b3649aa011c11327e1001e07688f3000e2daa00bc3bb0306021407d4007802e01ac003842b00461ca4ab786730b26072c0e987f30926130c1d4889b14c23224013886b1136298464482b6804f1fcc889859b0cce200c3e14023802e01ac0038023113629846448b65004e0eec5b1822701b21454c334027877610ac1138385061e44ccc3386651ab6090c0168054804701ac0038011077610ac06680172226189c34a80231136298c64b80270cce06ac0e984a1069e01843058b2c804f226c5308c8914c6) (ReplayFast.packedGroup 6 0x41c58c80fb15d6227c17d8a6314c201246448bd113ee2c0c2588e5b010e2cfc0a385ed19a62264532877b1765021e88894af0eb622446a080d90ade56a4248822310be0452038cb6b01e22b44116800f0eb601c4596889f14c6298465b804919122f444fb931f1606021c0c481bb16c62cfc6d7847f1e9e07dc258930715d5021e078889f14c601245818b2d196e4c7c5308bd119121d6c0438f6d16c60534575847f167e36bc258807480e32dac007822d00e2172c0c480a9160501c61168107222203c4568875b05ea116c07d8071024e14cc5758b63113e298c5308cb7009232245e8847f1606396c08987eb0aca1b141214223a222116c3ad8891070239a41b7414d91224a84330814c837722446a0849b2b52092c01c8513029902a608381bb01521fe429987ea83771d6c24d964a8313125450a906c829b3504ad4803f02320c142b2814d0b1606c2043c8270fba1afc175906c80e31d6c4138086801f03b45b580710b96003c1168853165a2d8456880f116062adc44e8a6314d2298465b8c1519122f4498f81090fba06240398aeb2c0216cc72d815d1d46088c4988925174e2cfa0c4c6990bce3de4654417b89b62a22038c0ed16d6003c116885303120f3c5968071113e298c5348a61196e305464489f716c22b440788b3f1b5e4c7c5d38d4502c605ec57580730dbe2d8c37c847f20b22144494982d0c8901ce3ee807282f7227c53089f719123d3c5318cb7263e338c2d984e91c5e07da0b1cc970d32363c6544073889601ca085c6c5033501ce039808f100656e446a84d1037501c664d8189001e2cb40388b630dbe03c45688b612fc6235c0b1889f14c629a45358cb7182a253498f8ecb08fe2434492895f02f6042c57582fb0b66416489e904303da1cea085c3cf112a32345eb810b18364bda038cb2d01e22b445b0822d10a61f7444f8a6119122f441148aeb05f616cc72d82230d32179c038911b210a4172111c61f011e476c21b8073105a19840dc8223033501ce047894f0f5e1eb432d870b04ea143c20c807284531f74360844b047e07bc4118c210ab252ba111c3050b1652ba0f7c44b191a034a0cdc08f060a13542878bed0d610626568825301e10106807922a801f03b45b5800f0b96010444f8b0314c227dc6448a69182a06245b08b19167e2adc08487ab07be01745754189845a003c2e5889f14c232245348c1509961dc4381810996c22d8c26d8ab680832b445b5800f0b9603c4581804116c22d8c55b80ab913a29a45308c151912136a020c22d0312187c42987dd265a03cc5b08b1915d62adcb00889d05f605745348a6126de25d460a8c8917a2110c2228ea306be40a44958223045225240d480ab02123d6c02041898ee22a4206cc7730fba22043448bec801f2b4400780f0810f1f742dc400f845a066c129800f037e63ac12e400f84b208b40cd8253001e0974266808716d6227c5318cb7098a133412981890f6e1fe445f8a73081a097c0f7869d16c22a645b18aeb00020c1c06c425f8226097a0c4cbed295e0bd43b98eaf008207bc2af83fd1e4a0fe4b57818904f507be5308c8914d230545b086df2fc62d8c58c8aeb0d9e1be40f7425f8a661ef2043c3c50ca2116c0438183032e413c35a425d845a1dcc0cd889f14c6338c65b822d0e421c943db81a9117e1a5430e80611a162baa007c2f50ee61f743818eaf0d1213344428bed295e116c007806307f2007c238825484b32dac116819b04b2227c5318ce3037e1dcc265870304ba1b7c3e4425d89961dcc681872511021fe40d482f90a664eb419842598ee62a420cdc22d0ee6094c99682590336132c44f8725039e0c5cbf28b6a8337096c12c932d08960eb417a8773003e08ec12a98910a3e066c049825d099a1314a57845b001e0fea12ec7731f1e537212dc31508960eb43b983911d5e1a247ce807d2b5a1c8400784cd08b509663b987dd0e063abc34484cd08b6003cadc4253913a298c128c04916050936c5e87628493112c7054245a3a63d4c49842439122236446a84371006474c1c08e69124a2fb42af85732ff908fe18a889517ae0fac6b5422d802a03b2003c0070c2508ae00385de844f001c2dd421f800e193a004c0070011084600383408163001c058420f800e2812105c0072059081600395a28407001c8c141f5800e25ba0f9c007086907c6003916a83d7001c61d41e7800e2e1a0f2c00715ed07860038aa483ab001c5c641d3800e2dfa0e4c0071729071e0038b24836f001c5a541b1800e1b0a0d6c0070ffd06ae0038b7482a3001c56140c78db615a200ac01516bd017602e808f2b7100560028b61000e2da400a8ad100d217e40638b64802b23dc003825d01e206c45688b6b002a01a202ec53f0fbe1fda00ac89d14d230545308c89269e298c8e780490de2288465b819d17a2338c2fc8baf16062d8c00a81c701ba279c0fe892d124a054472d897f29322bac132810b089606b455b83ad00ba0a840d5803e835b06dc0d68c7918ca123448041c7913a298c0248b030de2288465b819d14c232245348c1512ea0bec57581c7081e3c246c9808f0d2a1bbc0dc41c785f62bac44a80491606112c17c934f239e214c0fe8929125a054432289852932121c16f8fe9017e2f5c1c48841156d00563788015167d06ee36283048367023c1fc8f252b52))))) (q (q (q (ReplayFast.packedGroup 6 0x1be45f80298d322cb2007c00900362b4400a800f04363db40f9400f913e298c0248b03062a2fda004c01b15a242f400a800f00120c7c037889f14c6298464b8cb713be01244fb8f09006a38cc5758b03167e2c6417d85ed1e5a01fc014892513ba2544046807d165a47d434c8d3b0122473434684a50d8e155a03ec72b167e42f444f8a6314c227dc03f808d124a249c2f68bd114d2294400288d100fa2adc05383d9046a0d8429340a78f6e1eec40b8b6280fb42f42f6888b11a21cac10a88190f6e3c5408084870ef6100a037c01500120c7c002801b11162b4485e889f14c6325c65b8ce313be012478480351c662bac58182fb00fa01fc596892523ea179c952869912a2473434688bf0aa2250c5b14009802a006c4458ad108ae3fb4004821b04020e4ca9294e50aaa5cda004c01500363fb44458ad1217a227c5318a61009227dc5818b3f0012534c1b48630801f006c56890bd11a2003c00a8511014e0c7c0028705020e0a146c6889f14c6325c65b806f1e1238cc5758b3f165a0b1427486990c0600a42479856814f006c5688015027e086c002875f2136227c5318049160632b400483e700760702037c06f1669013671d86371141000e44e8a61191216cc49889e113022ec44ed893514d2305478185f300fe294453189df0322013416e869f10b6364c2e8812b09be19f40018556811b1b2c0538ffa810f2ec416c82e080bb179c0dd404d90164c6402e40258da6110446c401581e20094007804d05c600545688b6116ca2bac55b96011532227417d83a302ba4dbc5318a6914c2037465b8c1517a20d7c04e8099136a37d478186fb121224a43e888bf0afa31fa00ac025009a0b8c00a8705001e085400d90bd15a22d845b28aeb1532227403f82fb14c629a453085ad01ba32dc6718c1517a238cc4968929124e25a403881bd18ca2422038c1ed1e060d7c04e880e809b2b44012856d00362b4444e8a63009233545814047911e2f5c9248cee806b003c5b2402581e2011c007804d004a006c46890bd15a22d845b28aeb156e580444e807f02ba0bec9b783a314c629a453080dd0b5a29444ba8c1517a224b4014835f136e27340af89b508920d6439c80351e3602b4275851710b50136023801b15a2335458183a3156d011e078801b15a242f4026831f002a003c0388b6116ca2bac44e807f05f6298c5348a6101ba16b465b8ce3182a27dc7198929010e2cb40468b3f008e307458c408d911a01f2043c699210a044203ec651273e021c34a8e150f6e01f2043c8e5032d01f60c98e7500c2037c7ad407180fa2b4202ec927120e02ba026c01b15a2335403e401b81d6003e076800f00360c7c0c5821b15a1006e47b80ed15a2003c1ce8a99009a006c02e8069967e2d8458c8b630dbe139437c852a80bb003c1c5831f0436017400d804d00d20a8c038807d821e03c2038c7dd0ee60bd422585b9293202d40c08c8701f208c4391401b96d603c4007821b063e023448581f900ba0edc026807104f6006c034877310a601f418a844b165a021c0378a810dbe1f0a043c3f730be52bc08c852f0abd01f60268b6104a22a0459f8b0316c636bc59690b9080e1be49158e8714e24c7c23f80fb201d01c65b580f1043601a45b0821b0ee60d44429810f079e2cb4038806f13f22a0488d87c30f3a2cfc41085411a4901c6077870280d3096c176806900e207241448b1080e303c4038889a80d30bb412d877305ea1f7438186890e46021c2668f9d00fa073c22d919d04f20fcca4c829d02c90176007821b073a013418f806900ba035454c405d96d6226c5348c1514c603c402e95f931063a9c18c405d8f1e226c5308a6310a601241138b0716862c740a3805c844f226c53089f716060174111c7ab163103563bf80d483ef102c920404d81da2b44007804d0ad905963ee8d0882b713d427c950710450136568800f063e225464680b902ca056c06681f710a6086c02680f100c701b4596404d8f2a0bd43b980b9112a1984325804d2a0e170c27f85b514b221d43fc855b00c501361f7889501721984325933305ea1dcc41184ff06aa00fc67f804d055107de568800f00d2056c2b641f3844e35220adc00f063e22541c580b921b632343ae84a30b82541c87b8a5902b605943308463007e08ac17a81f31cf1059618f919d02ca086c564414b8ee2193437184cb0572052c2a785db0455003e47b800e83b72de45a28af1163e2af41ef88a083771a646c24189820e1d6c34490670a0e14d20b1cf2924f62efc57f414d9d262352037cc9700de47d2092c75b100e1d5208ac1ff310103ee35087c7118d03be26484bf295e56e412481131452157a055cab101562cca054cb1f19c22a7a043c7731d5d01c65318a69009230545838afb15fe365c6908b08801f03b4007822d10a62b440788b6b00e2021c2e58b0303122d8c0548b2d01de076c59f816314c503be44f8b2d0bce03c434c8a6314c232dc6448bd125e63c241f1879101de1b145758353191a030416440a9845a003c5b58071010e172c0c48b6301e22b443ad872b10a6041c58c889f14c6298465b8f0908fe03640228b3f015235042488381098a0492077c4b11cb6474c884893081b30f8c97c89248153224473a8b02810f03c45688853010e2cb434c85e7113e03bc4ff408781e22b44116872b10a6) (ReplayFast.packedGroup 6 0x2c14053c19d08210066078801916d5017e05380ee80570014174872703a2069200cc0eb00322c0c02f802b113e298464489f70f3a1f0c21e88d315d6037c0028cd10186088206fc005113e298464487c30f3a234c53189df061a0e947f383d70ae6133406e82c70d2a364c1ea867b0b52120a06ec005061a0e947f387f92ad1019e00284cd098a1c7471c402b800a017c01581bf113a2984644801919a22c0ca11880316c2205403381db0fba1c2caa74067800a017c01581bf003233443b8801100ce0b2c06e402b800a0e9400c8cd100be03bc0618021054601a43ee81012742037c015842928920e6426a8e1081bf001406f83d68203001400b800507ae1fe41d280df09a20c74a7385950cb903ee00283a52576005c3fc83d70e42130c7a640c38ee203e413e801d0d02001407c801d0ee20e9462783d72c1636c425f854f276e030c39040f9800a0e943b8830d07fd03be00283a5061a3f9c3fc83d7099a14fcab482c681bb00143ee838d0e063eec39184bf199a03740e58e110669033e0678b2c81bf00bc8b984d128910376002987100610036002802d112a0c341678ee7027a0fc475a86610a021c9c00693291ada0cf2054c0a91579030e437814480bf017c44e4027800a132c15c80270dc5017e5308c890186017c13640d7800a0ae42cc84308187001400c8a6117a22c0c668805f15d658049d140af800a0ee40e88325011645cc38340a7800a029418683a51fce1fe41eb853f0cd500de7018ea3006d029600283bb0ca2359a013d04f06cd00660788b5f00a2006401380a517022d345888af90de20c0c44e948d14c6298466d8b3b144232dc4d389e717a22b140ce85f10bda17bc0cf81ed1b7224244b1897d2832315c97d8cd90f6e620c3ea8b8f014e249420088c3025a098a052c019004e029406b80c2814b02bc00c802701ae2c1c5778b43166220d4181843d113e52340528a610de621b206bc0af113a29846448a69182a4d3c5318a210de232dc0ce8c97004e0052061cb0715de215c5a140af804e006411c80ae816b227c5e997da815f00645818027037e02ba00ccb5f16c200645b5409b8f96336406188c08123001429f84d10cba60941a540199606009c00c889d14c6325c65b8a210de206745348c1514c232249a78015967e2cb46d78014803322745318a21031e473c5308c890de232dc0ce8a69182a0244c4187b714d625344ea8005031e1bc440f934f239e085c1d28b3f004a2e7449a890f081624844f28d930ba61a5409a813101aa006458c82c709ca3c7a00cc0050a2250bc54c80d101ae025c04d801906fe085405a40d5886e541c46c86c506e502d60ef91eb1d72061c8b44027804e03c2032c43d060632245e88fab23363374032407580a247dc16b91f4804f2d7c5b58b61113e29845e88c8914d23054013861f0de24d3c40f8b0300ea2bac31d830300cb474436a405b8bce1a648fa8d3900ca016a048c89d14c628843788cb7033a298470a88c127ae102c08b84ad124a17ec184402781e22d7c5b580b5113a298c530802716062d8465b8e8f144222548e786f10122063c40186df209a2cb406a87b71e764f5c2fd8127095a20fa06ac005074a2254186870b07ea1eb43d7850f0342541c16640b596d607d45af802716062d84002889d05ea29a460a8895061a0fac048818f10061b7c3e28661165a02d4321864b041a030401f85d9018b143c2e340b5800a1bc41d384d902b61cdc00f8b1903be59ea013c05f01e2009c5818b6b113a29845e88b61011b2adc75b8aea804f2c0c0138b5f16d601d60c78b60804f00141dc821500be187c44e8a6314c2000405a887f1a8600bc29f84d1011a0a6c2b497b10c6a3bca000ccb731063a9c09c8001004e2dda000c051196e2304204840b144217e403a870f0e2246d417c90892d7624944b080010bed02d65b580af96be17e4057840b11020be45b0889d14c632dc7478a6117a232245348c1503fa474457540af913a298c65b8e8f134e364c460858515d6282c0968ecc815b001404495430a6614fc1d940a7800a0ee4053887f0b3e350c2689824814f00141dc82f511023e7c94d888509aa6094134824e8123001444e8a6119120c348dc88d703be10dc166408d8a7e0aba02fc89500bd01f6002813d1889017e73280048083017c0028cb7074e22541868d4307d615cc29f86610536620c753807511822db45bb8b6f0816102440f804080eb0eac002405f800a0e9c44a830d160a350c1f58c2f0a7e198414d8b0880bb00143268895061a0fac0ad86610c850146190800480932d8c3dd8b64806b115c989401b882e3ce2002c00501d9003e220923e8013227c535894d14d225d45318cb7001e004c0048b5b118604c409a84528013298464486d10026002400d892714c2322453489750d7a2ec446b90b7046d006e44f8a6b129a1b4c0624015a04a01d2007c7d305b623041488fd880131f442e78e150b020142002c0f1002a006c85e8ad10012003c18f808d113e298c65b80491e12001401a8e3315d62c0c54c82fb00ba01f4596400580362b44007831f00120054046889f14c6012465b8005217a2c0c54c805d165a017c78a87b71026124453988bf0b1a100434a8691126610ba02fc88b217a3c549cf805f103213147ad86a50d21023618f8005217a041c54c805d1659)) (q (ReplayFast.packedGroup 6 0xa54596806d00b62d7a06ac00511ee214c3c780e70fbe3cec627808b073203545b540e78032014c37f8827013d035606a889c8197014434f869d156e2a645b58b191d1e010a04fc00511223dd43d7954f066e17aa02bd0bd00ae03aa043d0bd01d5015e85e878f00a6006402b80e7026a22845318a61196e322404387b71e76027c065812700a622845318c9714d6253453089f717a232dc51088c102762c445bb8b3b164e2b145538b4d15f2102451f8d8b002647f40ab81028277228442980d594c22f4464480190e562bac05d8b02813f00143ef8c4f1e761edc85e830d074a2dac45f8695069203540a181a2810f001402b80530032039c09a88a114c6325c4138853217a1e3c3d687af0e16021c26893632536313c04f834d00c25f5409f88a114c22f446448a63192e0064395813b0d8a159434a94f501762b946f28ae6827f20142a9413b80a6228453089f727b6322453489d500321cac17f88d91cde3d045718aab151a11048808d80826b001402b805300320ee47c6876705ea0dec7da8c4f113e298c65b81170f6e3cec3f088bf026a007cab093fb213e30e426a82e6826b001434a8053113e29845e88c890032261c57588971605045e413871681cf001441380e101ce3cec045853328ca1e2a073c00501ce1ebc38593632536314404584252eb903860028827034e1c5a02bc0570031032ea32800481770c0c0ca409f800a313c1dd834f092602142124087800a0e9418680bb04c2047202bc0051122209c087954f0bd60e0426a8767066e30e2029c0050196006404380e1020e1d7c029809700220d0c85e889f14c629a45308c97196e29444fb81170c46015c53988bf0d3e1a6434e8afd166a2a4c5948b331562102404f80d9124e18aa02bc005217a188c44587b70406087cb6d87230942072c02b9451117a13643018e3e822f0014029875f020e222c85e84fd20c21d3c3ab81170e81032e04380e1019642f48548098825b620c04c40cb800a006404380e1025a004485e80cb015f227453089f717a2298c65b8b0316ca3e4403f90a91c2a1a7c57580ff15322cfc4938303015d032e002888b01962fda096d3570009045e3db8098821f3dd400240e7805e14fc25c40bb800a0e94186889304c2541c1e3857526ca1ab49248207007e02ec0ba842081c3021c07540d78a12297205ad871000902be3639567180102768e981628133045c44f408791ee001400c80870132004404e8b0315322cfc5b580b515d50276002808700320264008889f14c22f4400c8b6b16062bac80f8a99013a0db204cc005061a02640578b7b018502be0028071013209f43b2830d074a15fc44980a5003a0f746e383c6814b302c002409b81760f1a04cc0050eca0c341d2857f09fa260c0028d410655021e0028019010e004435d8b0315322cfc04c80b516d5026600c8aeb010f00140838765010e10046278a730bb61edcc4188271f61021e00280710eca0c341d2857f1126041c6058e89077a075c14f814480e300141868476809b00141d380e0804f3da444e401981e2021c0878019217a009c44e8a6314c2325c65b804d16c22d945818a9916322cb47c886990bce2ff469d84af0dfa1d32026c087004e043c44e8a6117a229a45288a63196e01c400c90bd16c22d945818a9916323e4403f809715d60c0c2d6804d167e223404d8e150a961a7c493956706ba026409a409b800a2d943db87bb16c602bc44081a50d124a6a013c005010e043c00c90bd004e227c5318c97196e277c0378b6116ca2c0c54c8b2d1f22299c3e887bb0bce2ff48fb91f513b224a4200806108720e64c1a874a804f01c40438019217a227c5318a6117a22d845818a99012e2bac1818027025a2cfc057868b156d009e35980d7004d01c6043810f003242f444e8a6314d229845108cb7182a2f44581809516c22d945af8a9915d601fc7c886f11c4e0c0c34f8961124e24a403885f2812b00145b08b6501362d7a043c0f101ce057c0878019217a021c0d2889d14c6325c65b80a500de1edc59686990bce0252098c06d16690296087808701ce006485e80a51606025c575830316c22d9458c804d167d025e9d48004810f00141dd80e702be043c00c90bd11a214440088d010262025c44f8a6314d2298465b8a5113ee04ec6c68b0316c22d945968ab7167e0b147c88699204e37847318e2918ce249c39686cb010d04ee0ec800481cf043c00c90bd113a298c65b818b000a0064087815f113a298c65b90bd02760eec0c380e70c82063c680413b800a42f4008830d111e19046808eb5027e063c03787b7310604ec5f2846320125cda0c7c00501120dacb54415f800a22745318cb7003242f40af81d1091201bc3db87270942006485e8165a4662cb20afc005021e057c44e8a63196e0efc00c90bd02ca039c0c3818ba15201ba073cb5f16322d843788b3f01ce2baa0c3c00501121944aa1953d05aa1a5409c8be5041d0596002889d14c632dc1df90bd061a223c22b8d011d6a11b40f18f9d007e059403798831f9253c20b2c005061a350c2d284c108023b7ca93415f80b200120aec211038d04fe2718004826b0c0c7fa913506b9037606e80c28263119c00240f9800a03e4008412d967e17b4443412b8f6e01ba073c5ed01cd045e5318cb700dd044620588c6821f23dc00c40df80a2) (ReplayFast.packedGroup 6 0x126404829a807300141868cd102b603f401c804915322cb45af889b14c6298464b8cb71d1e016a029c005112a35ac1e34049800a19346a185db098e036a01cc00501fa056c3bf8cd1061a22541f5805d0cc2192c060803f0b3a176401c8049100616fc0298a7104e204e2029c61f1912316c5b08b5f16d65f8c9a795e911ad0126002803905ea21d42e381f10b1a15341d98a432f3900e641580c4804f001417a838b00221dfc3a280271a86176c263862f079221d410c861b10061a543a484011afa2baa013c23d0009006600283b902d1003e07880510072009c00c800f010e42f404c87b70c920124040800480730014029800f00322cf444e8a6314d632dc4a6803900ce1edc70a88c10d2a1a7c34e8ab716062c64204890d12be028c30e821d0c31019e002803900a6003c00c8b3d113a29ac4a68a63196e01ec04f8e1511821a5434f869d156e2c0c58c8401081224344af80a3017a019c30e40a3800a01840448a9902a6114a04fc00500a2021c0298027001e006459e86490092048c41c87af013e0cdc8669260810f009c075407b804e003c34480eb00325b4c0024039810e009e47b889d14c632dc01c802700de006400780270eb600e43db872109420592013c89d0072009c03d8e14813710dc46c94a280f71a540078053003229845e88c8916d62c0c0878aeb2746407c5df8fab03be200c362816106da0492013c89d14c22f446448a63134e00e400c8053001e009c581807b1b26102c0878b6315d62daca1183e3087a407c181879312a20f6a03dc7b70d2a2dac5b188bd00f62bac21e8bbf06065b9a03dc0050eb61c84b708eb1112601ec051809b07325f5419e98c508f205d41e3409b800a224c3ad8721189e35d42618fb11062026ca8140a3800a0e941868d4108ba1ab203dc005074a0c3403580210eb603ec08e8d41054501ae002875b0a7a01ec0e88cb3194a1fe201cc8f7000a22745308c890032014c0079111189e1d6c05a8031011600e43db8e150d2a18743ec84c52a9d00e6002804d2222313c3ad80b50062022c05e8399167a1a2494d9399000a1d6c344929b1e9602d48888031011608ec30c81412b5a032401d80390312200c0b18b6a809b00148888c4f0eb602d4018808b017a2cf4299861d0e66186426283bb2536156c11d95ad1a8218e419540278eb602d4413849520da1c0c84f926910ce330c3aa400f804e003c85e804d0259009e03580530146003c85e804d31060064013889d1c2a100409b8a630d3a288465b8b6516062adc5b18b5f015e3e446e48929035e17cc370406b80a6028c026806b000a620c70a8695058e12843bb406b80a20854051800f217a0134c418019004e227470a8401026e298c34a869d196e28d40358b6516062d8c5af8f91260a1bcc37096bb0ce242ca051c8f7001d027634f8110801f003c075406b800a0c34a868f051d120e646a181c30f19013e00286950f4a3eb2007c04d00a6003c26998830132620c44e8a63196e23045108b5f16322d8c3798d8b02b1003e02980a5009e214c026988300321cac44e8e1514c6298434f869d144232dc6448bd1014623042008409015e249403587e7001e027405d406b800a1a542fc954314c632dc02980cb16bd019600288910ece0ee432880890ace0b54c6285b6809f214c027806b00a60134c4188a114c628845308bd1191232dc2fc801914e638540518401026e102434a80af01be01945bb8b89169a2be41688fb325f63b142c081af108d019602698831c2a006439580bb00ca035409440df800a0224a32958b0c3a263c0b840af800a224c2d280ae80d7364400283b9009e0134c418053003204e44608695080201ac044958b04d229d430e929b131e1ef424c817106aa1bac0868d5c814b001400c876707720134c41889d1c2a298c5308695144232dc6448bd10146230420080a500d60224ac58a750c3a4a6c25084992ebe34f47d9404f9b22001400c88910c3e17e4429804d3106014c09c88c10d2a100409b954300d622745318a21014602bc0328b77164e0b445c48aa715f23ecc97d86f3060612842c084a713ce187492a8061009e3382032c04d310622745308bd11912006439580bb01aa019457640d5913a298c51086f302b102ee05d8af0815f001418683a51d120e640d48061015e4bec58d8ab91a6e2a6a057c005061a2c7c54f8d371579028ec418139118204dc5848b050de646d406f406b800a014c00f804d00320ee43b382f500d6558412b81df0352227c5318a6114422f440518b7725f62e22051c04d01464e8c57892fb15d9028e58492fb1609015e57d8afd1b4e2c12026c0570032014c06a889d14c632dc051804d02fe02bc081888b02561e62057c00501aa014c026817f01460064081888b10721e64082820f03d61664163404d81aa22745318cb700ae062c00280a3003203540298057034e0134081888b1072048c3d780af219a5ddc3758bf7234a09a2026c005034e224c1868f0507d6350c41d802f0aba1ec49348279188a0132051c005003204d406a805302fe028a09ac005003218a4448889d14c22f4408193892a9e0be4281819915d5040e06a80ea81cf2c4c59d81471651035606a8053003223dc42980570f1e1cac44e8a61167e2c640a38b6a81ab03544298057113a02645318a611606325c65b80291186))) (q (q (ReplayFast.packedGroup 6 0x4035804b00a6003c1c58025001a0a8c03380f13106017401f85990b1a0334032929b092601ecab980450ad101ee00280f508fa5a1203bc2310ea5017602e8b76807f00f417a80010ece21d42c8803b0096393c007838b00ca009400680530546019c017827f005a01ac0789883019a00fc0c08069000e03d4ab985a30017011419e400781e2620c030807700de002c0038a710cee3f446674077800a03c4007838b02e22d8c99f8b5e80d30014249940701e900fe3b3803f08f207fc8d189b9086e53a49c58677067a2364699806e807b0014000806b004a003402580f1001e0e2c02982a300ce620c0328767189e00f40f881ad076606c40e682f100c205b42cf80e903fe1d440d1846b020a136421b817702de0cf40038b291a561f9a01ec005189e0bd443a85dd007a5cac1408d190306122c0184067800a0bd43b381171f6a3cec62780850306261c17b80f52c26320a029c005004a0034000806b009603c4007838b00ca0bd43b381a701c2014c43a88032a060014c41806700d22ddc5c487e72e4e14fc3d24069800a620c03b84c1058e1a5429f8069027101de00280892536501cac595ad0802158c46080699a66058a033c005310606040448c4f076639e421b816f029e1a5429994d70fcd014e002808900a60ecc2ee81832e560bda029c0050b22163c163404b800a00940078011004d003600780250072003c012804b00020e2c17a8767001a007c08a8257000a014c7a5833b1af605cc0b38d1880a700143b388911e964a6c19d8d410a0600fc3258c5f02d6346201dc8310bae21d2006c005001e00940258067000201acb7c874505ea1d9c44884fd232a1aecc41800d00764a6c9508ced1a82626c4018c5f00a60b240b382f71a32038c20084bb310a19bc53c8551147230d45b140538d8a0534330403b800a003c00684fd00ce01ac1c5806505ea1d9c448803b077a014c0b9941302ce0bdc63480e32586555c11897b8807700ec164406783ca0e5c0f0403b8d8a465427e8767310600ec0298513029a200c8584053aa060b0a01dd195310600ec41885d90a120e0443a822503e20184090404b8002012c029837a80bb2e24402972680a700143b3806700d60bd402980591122017494d92a10a060e0401f905318be192c4018e790d8a144c20088d515062a044f78cb7310a05740d54067912202dc10495030ea10176007838b00ca01740784065800a07ec569405d800a01ac17a80590ece06340298891001e0e2c02e9503007e0e04b0981ff09263f3c1a481cd08de09fc8d1405d9122017428183810c96200c3628513029a2cb202ec005092656b42b180579c8e01ba029c7671a81012e03280ac808b0004395885300ae226c5318a61196e07dc6548b2916262cbc07380451d1e0362012c10f00030004078400d95ca0e5c5494001801a000401240498072003a012c00f2036226c5308b6117a202345814001800a00340008853042a33440108b6b000a004444d8a61191229a460a89d5019a2d845af8aeb0c762cfc58c8233269e3b1c2d785308043009c007400d80020034010802501ba2dac44d8a6113ee088c5b040259136298c5348a61182a322465b8b5f00922c0a010cb6b000a00041a8800d19a208545b08b5f16062cfc378889b0bda1b2493b8a6914c2351c85c8d3906163054220843f01c900365b5800d001e014c000800d004a03bc06182a3004204040344025801a003c029800d0002226c5318a6113ee32245348c15196e00946d78b2d16c22d7c5818b3f1e9e409c74781fc804b001465b800f0b4a31142008c4f26c623043db8735016100360028001001e0e2c6688b6116be2dac5818b3f1136298c5348a61196e30546448e8f004a07f48138b2d001a00141868d430a7e012c11d8179058d012e002830d1a8614fc17a84c70c3a01741a2824f03f2012cbae405d800a0c346a1853f098e18743a4804b8a3a1972006c00500b20c342d28c451a86100421381c30a7e230416387b73106263ca244001801e003400080399d9e2ada000c005001a214c0078cd1004e033400880011136298c65b806d165a0014007838b0082194496c80892a7a1a5416a898f027222fca4c8a190f6e3332013caeb072e2a62000c00500a200046688215001a2c0c30f80cd0022226c5318a6914c2288465b8c1519122f445b08b2d16be135c5b58b1915d618ec378881f239e409c025807705e610f40b081ed06c500060028cd1042a0034581861f001e0e2c056889b0e8a298c5308c89004e007c000803910fe3e7c02e880328450176002929b09aa0bd47e387ad143217244348254807300147f38d431e760242013c64d004d0036429800f0072003444d8a6300a6033403e805b99522cb2006c039001e0034029cab7073e2a62006c0050072225403e82cf272602e4773813d07e2035c33081df0342192c44d84d92666170c5348c150f6a016cb0587ef001900e60028b0319a2226c5318a6914c232dc60a8c8900722d7c024c1f716c206145b54041800a19446a192d90b2a54f201cc00519a2003c5818039113629846448a69182a298c186889507d6014c17a838b0cc20104024820d0c86191c27f82a1017e0ddc0e1824e80930014186889507d61984029939301721e540ef864b09b213fc2e184932b5a156c1d9802f213e012402dcea71795) (ReplayFast.packedGroup 6 0xd412493630101002e00086150c32010479d800b1f9a09dc03e94988017027404c803104de1aaa001c00300162cb401090bc8017000c596800b1d4e620c00083cf113643ac5318a21196e28d409c86a30d420192005c00300162cb444d8a61191227dc010802701d5008644d8a63196e1a6401088be804f00040088035011e066c488803f0d8a026a005c003165a002c03880eb000200b4008802680e33a9cc418001079e227470a8a630d461a845108cb7146a2304032c067033a0a1c5b68b7716de566cc00402d806a07ba005c001265a000c5968011005a002c34c80271c29002e00080470022003c0dc800b1551011e2268275011900b60018b2d005a00862f3869900020f3c44d934b1a76298c14a8583004100b6000800f2151000e00080850352000c00fc89b14c62884b4b8b5e8007620c00f87cb0006226c53089f700e22d0485e85ed0002004401c8035005a0244039807b08a20194023808d014628ac1da8c2280e3214c0fa4003803e1f2c5b687d310a6620c3db8215002200049968071040a002c80a9141191e1114056903d0005007e270801e80e30254000406580e2025a00fcb65003e620c00080650f6e004401c8035005a02440398085012e028c04f84c10ac2166c24f81bf08be034a024cee50091007ec4187b7003d02be367844511b1007e0008065002200e401a802d05ea0244039809701464cb48cc84c10ac2127c10984f5003e3e9412a40ad807200d4016809100e601c404b853f01461bb495a83d109823f0a053c88b0049014600080391e95010e0288042800b1c7c00240a58e620012051c7490009027e9cb8004813b0f3400240998a52001204bc5970009025614b80048123046c002408d8f0a0012045c3990009022605e8004810f368c002408582fa0012040ce89000901f60ee800480f732bc0024077834e0012039cd43000901c67e5800480df1f64002406b8eea0012034d8730009019e028841080cb367c0024063858e001202ed55d0009016e028948e80b33bac00240539c3a0012025cd1b0009012668c8004808b0e9400240418116001201fcbc3000900f61a6800480730c3c0024035882a0012016c3b90009009678e8004802f014437988bf026e00041e791b5014d00460028001061e10541dd801130ce0e144d48349005a124c00b90bd11ee32bc228811f0f0a06041608484802f03c4075800500023ebc066885300c600140088001082a0c3c4d480f90776619c1a483850926130c3f78e451f5e1474440849f09b200940df863d06aa1a540028001037e003c18784150692018444d8a6314d2298464b8c151912005c3028877006a08bc57c83e5158900d65308c8914d2305400083cf021100ae5308c8914d2305400083cf164e2abc58e84db163d0096002838507760c3c20a834930ce00bc24984c30a3a127c64682490ab2143200bc001079e2ac459d8b3109b62ccc039800f037d0046078800500023ebc5968011019a005c85e8001079e226c02b813114c61f443e98021992e32dc03a401781d600460788005000223dc7d780cd002e00140288001005600844298faf082a03341e7801100e2226c5318a21196e016c488808f016204e4753802521d500ae0788005000223dc7d78059019a005e00b889a804303c4002800111ee3ebc06680211142005e5318cb71442214c00083cf0056016c00b402b80a204e4c428b5f163204dc5b186f3033a36ec2084021800a000401083bb082a0c3c008844b083e01c4015801b1df63cec0eb83490b3e47acbf4402b80a222745318a21196e00041e7988302723a9c539802596be46d409b80a6804300140008faf019a016447b80f1165a0854429802100da005a010c051113e298c65b8a21310a620c09c8b5f0d461a8426b8578802f00140008415011e2f0c5b584370216351a007c005082a0c3c0d940078d060012000c0070002003c04b8038800f03c40028001217a001c01480171136298c64b8cb7118610040679564802f03c40128007000242f48548056800f001400380170912008200bc00f000e009c002800111ee085402c801701e2226c5318cb71442000485e8b0316ca2d7c00280510f9639ac875809d0d2a1a7416384a10af1005e00280890002003c1c586512a8654f402085952536313c1d9849904d2060c00b83c304821164242402591ee0002003c0050002003c1c5830d1a020094003983d0055001e0028001004a23dc007838b08ae0c3401a8fe71a8600acbb08797000e183c1c1823a805703c40008005061a00d447b889b14c6288465b8094804b0144000800f06a2085485e80cd0742268447b80251136298c65b8b0301e204c4014806f1f22230c3e8840b124d0096002830d006a122444d8a63144232dc04a80f0801b2ac41cf8a9280030004075400b840a0e5c1054007899a18bc0154001800200940244001801e00940138025001a0004035804b01e20bd4007838b00a60a8c033988300ba001c401950319d610dc73c84011c8e6212003c00100d6012c029800f0716009400682a300ce03c4c41805d019a019401e802d007e16342cc8045030201a400380f52ae605d40054045800a00f4000806b0096014c007838b004a0034151806701e2620c02e803f0b3216343b3802d008a137400380f501ee01ec23e887f00ee0d3a022c005007a)) (q (ReplayFast.packedGroup 5 0xc02c8007001a002c00d80dd0065006e02f801a80172274001800100b2001c006800b0006000402c889d14d2305443e8b6a8017000402c800b0022007401a803900be0204022808b112a2adc0a581a900c234dc015400780422cb400180070002016400d80138002011c01a8011010201142258911062249241bf400780061f74ab48011113a000402c803510a629846448a69182a25d4007932d156e03cc034800715d62c64a358b610b6602bc0098036800f07140d48f5b000e0172010c0111531006e0df8024801729846448a69182a004400083cf154e2a740bd8a9e800703c4000800b014e000a00bc001006a004444980451489002e075800b310643ac44d8a63196e28845b1801716bd002e005889b14c227dc6448001165a008400780268017000c005801b310600041e7889b21d6298c5108cb7027204dc011800b0006006c008802f1136298c65b81390d2a29846448a21003a000401a8039005a00ec21b95a9089a00f411d8063084612843629598807b1d94a4583dd0bb213ec7b085490c2200f201dc0010006006c01680111136298c65b81390d2a620c5108035007200fc0469363066e00f4030803b00c61284020975f009e5ffa020c011153e2d1457880a1015100ee08c8765291626e4c0384f70abd00be028800280471a7455b8b5f16c606d4033401b800200d400880390ece01cc17a8077007656a402483f88017000401a8003104e62f400587df1e7601ac020809708e23bea005d8bd014a4d74ad4809700820932001c003003600040058cd500462f1200fcfdf2dee227200dc0030022226c5318cb70046000400590bd00720f3c01a807b08a200b477d801b1fbe025c5cb857321523854460801f0d3e0a44033402391ee002a006c01100020f3c0068b3b01562cc2005c0010016000c008802d1fbe22845348c1500aa22845318a21196e3a9cc418001079e3854875819d236a04dc033400b81d6002c0178043002200041e7889b004229a45308a9316762cbc1a38b311652305464489f724124d3c0118148808700040478011005e000c01a819b122200fc3628fdf086e22746a38a6115d62b145c08aa7169a2f440f482e4805f0004005800f00422cb2005c0030016000401681bf005d00c600880ff167e1b245b5402f804a0002005c003002200040168fdf079e003c0188e151b261edc5af87d500b6049c021864d005e002a021c0111fbe227455b8001079e38545af87d500b629ac4a68a9901662c62018c001001e00440168fdf113a298c51085f90d2a1a7434f800b0c9a2c645af8ab716d62a645b08a07008500be115802f0b1616549608086805b) (q (ReplayFast.packedGroup 4 0x254786400f8022000c0008059000a002c0078cd5003d003e22880391102003c46e80a4801f00e401a888122e620f4037400b91ee001600280f0801300440008059001a3f7a002c00500060044000805900124c1c7ef400980020e2c008803500b2012c7ef844b265a244412480132492441c0494005801e0012003c00b166900165b58007000200e47a5801700120064002889d14c232245348a5114c632dc64b8b6515d64c64c0293150029006600380030eb602d4004800100723d2c00b8019006a0014008889d14d6253453089f7191229a44ba8a63196e325c5758b3f16c62a6455b8b2d1b5e3b1c0508d45174e4094316824507c6249426c895b118205549b8924d03be01843aa868f01123b0403e4009800e000400180391e960064083804d00222c645b28b3f1532002455b400f801e001a002c007000a003e028889d14c227dc00b8030800b000400180050f6e1f948b98e15001e044c34a80c6801f52bc01c805307ee044cb274007800e03aa006c001006a0044232808a800f001c001800100b222745308c8914d230541e7810916d5001e0038001006a214c005808f001e009448881be801722745318cb7192e00041e786990bce47dc0368e150b622ff42c1805a800f000c0008059113a29844fb8007001a002c00d80310002) (ReplayFast.packedGroup 2 0x3b4002800100722fdc003800b03aa003c0e98001000a000c03d8059001200340a888a103ca29a460a95c303ce091c03c80951006020c0db40078006003c004889d14d625345318cb7192e001485e800b000e01fc000800d00220f3c02b80290fa6364c02d8075025e04cc5498ae501a2))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h105 h112 h113 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4094 u32 32) u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z3724,Z933,Z933⟩,Z1481,Z2135⟩,⟨⟨Z454,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),Z454,Z454⟩,⟨(R Z1056 u69 69),Z3882,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 (R u96 Z1632 96) 128),Z2304⟩,⟨⟨Z596,Z3317,Z596,Z596⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨(R u96 Z771 96),Z3545,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1370,Z4157,Z1370,Z1370⟩,(R u6 Z1923 6),Z2693⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2824,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z963,Z3776,Z963,Z963⟩,Z1514,Z2181⟩,⟨⟨Z484,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z484,Z484⟩,⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2346⟩,⟨⟨(R Z630 u69 69),Z3353,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1269,Z4109,Z1269,Z1269⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3582,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1396 u32 32),(R u7 Z1967 7),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z368,Z2847,Z368,Z368⟩,⟨Z989,Z3817,Z989,Z989⟩,Z1550,Z2215⟩,⟨⟨Z519,(R (R (R Z3180 u58 58) u61 61) u64 64),Z519,Z519⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,(R Z2379 u112 112)⟩,⟨⟨(R u70 Z668 70),Z3415,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1306,Z4125,Z1306,Z1306⟩,Z1842,Z2627⟩,⟨⟨Z872,Z3632,Z872,Z872⟩,Z1416,(R u71 Z2002 71),Z2758⟩⟩,⟨⟨⟨Z421,Z2888,Z421,Z421⟩,⟨(R Z1025 u5 5),Z3858,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1573,(R Z2270 u112 112)⟩,⟨⟨Z558,(R u128 Z3244 128),Z558,Z558⟩,⟨(R (R Z1189 u8 8) u32 32),Z4063,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,Z1751,Z2424⟩,⟨⟨(R u7 Z704 7),Z3477,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1347 u59 59),(R (R Z4141 u48 48) u112 112),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1884,Z2677⟩,⟨⟨Z900,Z3689,Z900,Z900⟩,(R Z1453 u61 61),(R (R Z2062 u72 72) u112 112),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3743,Z942,Z942⟩,Z1490,(R Z2142 u58 58)⟩,⟨⟨Z463,(R u121 Z3029 121),Z463,Z463⟩,⟨(R u6 Z1067 6),Z4015,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z607,Z3321,Z607,Z607⟩,⟨(R u57 Z1234 57),Z4085,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1795 u67 67),Z2548⟩,⟨⟨(R u1 Z795 1),Z3563,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1374,Z4161,Z1374,Z1374⟩,(R u70 Z1938 70),Z2697⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2834,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z976 u52 52),Z3783,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1519 96),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R Z495 u3 3),(R u128 Z3085 128),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1698,(R Z2353 u48 48)⟩,⟨⟨(R u6 Z638 6),Z3375,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1280,Z4113,Z1280,Z1280⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨Z845,Z3593,Z845,Z845⟩,Z1404,(R u7 Z1974 7),Z2736⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2854,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z993,Z3825,Z993,Z993⟩,(R Z1558 u32 32),(R Z2220 u105 105)⟩,⟨⟨(R Z525 u67 67),(R u128 Z3198 128),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2394⟩,⟨⟨(R u70 Z676 70),Z3427,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1318 u122 122),Z4129,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1848,Z2637⟩,⟨⟨Z878,Z3644,Z878,Z878⟩,(R u96 Z1420 96),Z2011,Z2762⟩⟩,⟨⟨⟨Z431,(R u128 Z2896 128),Z431,Z431⟩,⟨Z1034,Z3862,Z1034,Z1034⟩,Z1579,(R Z2275 u112 112)⟩,⟨⟨Z564,Z3254,Z564,Z564⟩,⟨(R u96 Z1194 96),Z4068,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1763,(R Z2430 u112 112)⟩,⟨⟨(R u71 Z720 71),Z3495,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1355,(R (R Z4145 u48 48) u112 112),Z1355,Z1355⟩,Z1892,Z2681⟩,⟨⟨Z907,Z3701,Z907,Z907⟩,Z1459,(R u57 Z2072 57),Z2787⟩⟩⟩,⟨⟨⟨⟨Z141,Z2814,Z141,Z141⟩,⟨(R Z949 u67 67),Z3752,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1502 u32 32),Z2158⟩,⟨⟨(R Z471 u66 66),(R u121 Z3039 121),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1074 6),Z4020,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z613,Z3331,Z613,Z613⟩,⟨(R u121 Z1251 121),Z4089,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1799,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z804 1),Z3569,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1379,Z4165,Z1379,Z1379⟩,(R u70 Z1946 70),Z2703⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2838,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z980,Z3789,Z980,Z980⟩,Z1525,(R Z2196 u59 59)⟩,⟨⟨Z503,(R u128 Z3095 128),Z503,Z503⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1705,Z2362⟩,⟨⟨(R u6 Z648 6),Z3382,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z4117,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1833,Z2610⟩,⟨⟨Z854,Z3601,Z854,Z854⟩,(R u96 Z1408 96),Z1979,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2858,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1000,Z3829,Z1000,Z1000⟩,(R u96 Z1564 96),Z2253⟩,⟨⟨(R Z550 u44 44),Z3211,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1155 71),(R (R Z4055 u48 48) u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1742 u66 66),Z2399⟩,⟨⟨Z686,Z3441,Z686,Z686⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,Z1852,(R Z2641 u113 113)⟩,⟨⟨Z886,Z3653,Z886,Z886⟩,Z1429,(R (R Z2033 u8 8) u48 48),Z2767⟩⟩,⟨⟨⟨Z440,(R u128 Z2902 128),Z440,Z440⟩,⟨Z1041,Z3873,Z1041,Z1041⟩,(R u128 (R u96 Z1620 96) 128),Z2281⟩,⟨⟨Z574,(R u128 Z3291 128),Z574,Z574⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,(R Z1772 u3 3),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z727 71),Z3509,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1359,Z4149,Z1359,Z1359⟩,(R Z1902 u69 69),Z2685⟩,⟨⟨(R Z919 u3 3),Z3712,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1466,(R u57 Z2080 57),Z2792⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2819,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z953,Z3763,Z953,Z953⟩,(R u96 Z1510 96),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z477,Z3052,Z477,Z477⟩,⟨(R u70 Z1089 70),(R (R Z4024 u48 48) u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2335⟩,⟨⟨Z622,Z3339,Z622,Z622⟩,⟨(R u121 Z1258 121),(R (R Z4105 u48 48) u112 112),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1812,Z2579⟩,⟨⟨Z814,Z3575,Z814,Z814⟩,Z1389,(R u70 Z1951 70),Z2713⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2843,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z3806,Z984,Z984⟩,Z1545,Z2205⟩,⟨⟨Z510,(R Z3102 u122 122),Z510,Z510⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1716 u2 2),Z2374⟩,⟨⟨Z656,Z3388,Z656,Z656⟩,⟨Z1298,Z4121,Z1298,Z1298⟩,Z1837,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z863,Z3613,Z863,Z863⟩,(R u96 Z1412 96),(R u71 Z1994 71),Z2754⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z2881 u52 52) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z3837,Z1004,Z1004⟩,(R u96 Z1569 96),Z2263⟩,⟨⟨Z554,(R (R (R Z3234 u59 59) u61 61) u64 64),Z554,Z554⟩,⟨Z1170,Z4059,Z1170,Z1170⟩,Z1746,Z2419⟩,⟨⟨(R u7 Z697 7),Z3452,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1339,Z4137,Z1339,Z1339⟩,Z1879,(R Z2646 u113 113)⟩,⟨⟨(R Z895 u66 66),Z3661,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1439,Z2043,Z2776⟩⟩,⟨⟨⟨Z448,(R u57 Z2927 57),Z448,Z448⟩,⟨(R Z1051 u69 69),Z3877,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1627 96),(R Z2299 u61 61)⟩,⟨⟨Z578,(R u128 (R u96 Z3303 96) 128),Z578,Z578⟩,⟨Z1216,Z4076,Z1216,Z1216⟩,Z1777,(R u57 Z2499 57)⟩,⟨⟨Z735,Z3517,Z735,Z735⟩,⟨Z1366,Z4153,Z1366,Z1366⟩,(R u6 Z1915 6),Z2689⟩,⟨⟨Z926,Z3718,Z926,Z926⟩,(R Z1477 u125 125),Z2117,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z3733,Z935,Z935⟩,Z1486,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z457,(R u121 Z3026 121),Z457,Z457⟩,⟨Z1057,Z3883,Z1057,Z1057⟩,(R u128 (R u96 Z1633 96) 128),Z2306⟩,⟨⟨Z599,Z3318,Z599,Z599⟩,⟨(R u57 Z1229 57),(R (R Z4082 u48 48) u112 112),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1786,Z2511⟩,⟨⟨(R u96 Z777 96),Z3546,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1371,Z4158,Z1371,Z1371⟩,(R u6 Z1924 6),Z2694⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2829,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u52 52),Z3778,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1516,Z2183⟩,⟨⟨Z487,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z487,Z487⟩,⟨(R u70 Z1099 70),Z4029,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1694,Z2348⟩,⟨⟨(R Z631 u69 69),Z3357,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1274,Z4110,Z1274,Z1274⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z832 65),Z3583,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1400 u32 32),(R u7 Z1968 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2849,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z990,Z3818,Z990,Z990⟩,Z1552,(R Z2217 u105 105)⟩,⟨⟨(R Z521 u67 67),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,(R Z2381 u112 112)⟩,⟨⟨(R u70 Z670 70),Z3417,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1309,Z4126,Z1309,Z1309⟩,Z1845,Z2628⟩,⟨⟨Z873,Z3633,Z873,Z873⟩,Z1417,(R u71 Z2003 71),Z2759⟩⟩,⟨⟨⟨Z424,(R u128 Z2890 128),Z424,Z424⟩,⟨(R Z1027 u5 5),Z3859,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,(R Z2271 u112 112)⟩,⟨⟨Z560,(R u128 Z3245 128),Z560,Z560⟩,⟨Z1190,Z4065,Z1190,Z1190⟩,Z1752,Z2425⟩,⟨⟨(R u7 Z706 7),Z3488,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1348 u59 59),(R (R Z4142 u48 48) u112 112),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1886,Z2678⟩,⟨⟨Z902,Z3694,Z902,Z902⟩,(R Z1454 u61 61),(R (R Z2063 u72 72) u112 112),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u67 67),Z3746,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1491,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z466,(R u121 Z3036 121),Z466,Z466⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),(R Z2324 u105 105)⟩,⟨⟨Z609,Z3323,Z609,Z609⟩,⟨(R u57 Z1235 57),Z4086,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1796 u67 67),Z2551⟩,⟨⟨(R u1 Z798 1),Z3564,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,(R u70 Z1940 70),Z2698⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2835,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u52 52),Z3784,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1520 96),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R Z496 u3 3),Z3086,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,Z1699,(R Z2355 u48 48)⟩,⟨⟨(R u6 Z641 6),Z3376,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1286,Z4114,Z1286,Z1286⟩,Z1829,Z2594⟩,⟨⟨Z846,Z3596,Z846,Z846⟩,Z1405,(R u7 Z1976 7),Z2742⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2855,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z996,Z3826,Z996,Z996⟩,(R u96 Z1561 96),(R Z2222 u105 105)⟩,⟨⟨(R Z526 u67 67),(R u128 Z3199 128),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1150 71),Z4051,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2395⟩,⟨⟨(R u70 Z677 70),Z3433,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1319 u122 122),Z4130,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1849,Z2638⟩,⟨⟨Z880,Z3645,Z880,Z880⟩,Z1421,Z2014,Z2764⟩⟩,⟨⟨⟨Z433,(R u128 Z2899 128),Z433,Z433⟩,⟨Z1035,Z3863,Z1035,Z1035⟩,Z1586,Z2276⟩,⟨⟨Z566,Z3255,Z566,Z566⟩,⟨Z1196,(R (R Z4069 u48 48) u112 112),Z1196,Z1196⟩,(R Z1768 u3 3),(R Z2431 u112 112)⟩,⟨⟨(R u71 Z721 71),Z3501,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1356,(R (R Z4146 u48 48) u112 112),Z1356,Z1356⟩,Z1895,Z2682⟩,⟨⟨Z911,Z3707,Z911,Z911⟩,Z1460,(R u57 Z2074 57),Z2788⟩⟩⟩,⟨⟨⟨⟨Z161,Z2815,Z161,Z161⟩,⟨(R Z950 u67 67),Z3754,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1505 u32 32),Z2161⟩,⟨⟨(R Z472 u66 66),(R u121 Z3040 121),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1076 6),Z4021,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z616,Z3333,Z616,Z616⟩,⟨(R u121 Z1252 121),Z4102,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1800,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z806 1),Z3570,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1383,Z4166,Z1383,Z1383⟩,(R u70 Z1947 70),Z2704⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2839,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3801,Z981,Z981⟩,Z1526,Z2201⟩,⟨⟨Z504,(R u128 Z3096 128),Z504,Z504⟩,⟨(R u7 Z1120 7),Z4038,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1707,Z2363⟩,⟨⟨(R u6 Z650 6),Z3384,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z4118,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1834,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z856,Z3602,Z856,Z856⟩,Z1409,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2859,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1001,Z3830,Z1001,Z1001⟩,(R u96 Z1565 96),Z2257⟩,⟨⟨(R Z551 u44 44),Z3231,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1743 u66 66),Z2401⟩,⟨⟨(R u7 Z691 7),Z3443,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1327,Z4134,Z1327,Z1327⟩,Z1863,(R Z2642 u113 113)⟩,⟨⟨Z889,Z3654,Z889,Z889⟩,Z1430,(R (R Z2035 u8 8) u48 48),Z2768⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u128 Z2903 128),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1043,Z3874,Z1043,Z1043⟩,(R u128 (R u96 Z1622 96) 128),Z2283⟩,⟨⟨Z575,(R u128 (R u96 Z3294 96) 128),Z575,Z575⟩,⟨(R u96 Z1204 96),Z4073,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z729 71),Z3510,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1360,Z4150,Z1360,Z1360⟩,Z1905,Z2686⟩,⟨⟨(R Z921 u3 3),Z3713,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1468,(R u57 Z2081 57),Z2796⟩⟩⟩,⟨⟨⟨⟨Z187,Z2820,Z187,Z187⟩,⟨Z954,Z3767,Z954,Z954⟩,(R u96 Z1511 96),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z478,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z478,Z478⟩,⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2336⟩,⟨⟨Z625,Z3341,Z625,Z625⟩,⟨(R u121 Z1260 121),Z4106,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1820 u44 44) u52 52),Z2580⟩,⟨⟨(R u65 Z821 65),Z3577,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1390,Z1952,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2844,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z985,Z3810,Z985,Z985⟩,Z1546,Z2206⟩,⟨⟨Z512,Z3158,Z512,Z512⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,(R Z2376 u112 112)⟩,⟨⟨(R u70 Z661 70),Z3390,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1300,Z4122,Z1300,Z1300⟩,Z1839,(R Z2620 u59 59)⟩,⟨⟨(R Z866 u2 2),Z3620,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u96 Z1413 96),(R u71 Z1997 71),Z2755⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z2884 u52 52) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1013,Z3839,Z1013,Z1013⟩,(R u96 Z1570 96),Z2264⟩,⟨⟨Z555,(R (R Z3236 u59 59) u64 64),Z555,Z555⟩,⟨Z1176,Z4060,Z1176,Z1176⟩,Z1747,Z2420⟩,⟨⟨(R u7 Z700 7),Z3469,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1344 u59 59),Z4138,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1880,Z2674⟩,⟨⟨(R Z896 u66 66),Z3663,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1450 u61 61),Z2049,Z2777⟩⟩,⟨⟨⟨Z450,(R u57 Z2928 57),Z450,Z450⟩,⟨(R Z1053 u69 69),Z3879,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 (R u96 Z1628 96) 128),(R Z2300 u61 61)⟩,⟨⟨Z579,(R u128 (R u96 Z3305 96) 128),Z579,Z579⟩,⟨(R u57 Z1220 57),Z4078,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z3519,(R (R (R Z763 u8 8) u32 32) u48 48),(R (R (R Z763 u8 8) u32 32) u48 48)⟩,⟨Z1367,Z4154,Z1367,Z1367⟩,(R u6 Z1918 6),Z2690⟩,⟨⟨Z928,Z3719,Z928,Z928⟩,(R Z1478 u125 125),Z2122,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2807,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z3735,Z937,Z937⟩,Z1487,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z459,(R u121 Z3027 121),Z459,Z459⟩,⟨(R u6 Z1063 6),Z3884,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1634 96),Z2311⟩,⟨⟨(R Z601 u5 5),Z3319,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),Z4083,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1789,Z2541⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3550,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,⟨Z1372,Z4159,Z1372,Z1372⟩,(R u6 Z1925 6),Z2695⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2832,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z974 u52 52),Z3780,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1517,Z2185⟩,⟨⟨Z490,(R u128 Z3083 128),Z490,Z490⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,(R Z2350 u48 48)⟩,⟨⟨(R Z632 u69 69),Z3372,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z835 65),Z3589,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1402 96),(R u7 Z1971 7),Z2729⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2850,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z991,Z3823,Z991,Z991⟩,Z1553,(R Z2218 u105 105)⟩,⟨⟨(R Z522 u67 67),(R (R Z3182 u61 61) u64 64),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2382⟩,⟨⟨(R u70 Z673 70),Z3424,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1312,Z4127,Z1312,Z1312⟩,Z1846,Z2629⟩,⟨⟨Z875,Z3635,Z875,Z875⟩,(R u96 Z1418 96),(R u71 Z2004 71),Z2760⟩⟩,⟨⟨⟨Z425,Z2892,Z425,Z425⟩,⟨(R Z1028 u5 5),Z3860,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1576,(R Z2272 u112 112)⟩,⟨⟨Z562,(R u128 Z3246 128),Z562,Z562⟩,⟨(R u96 Z1191 96),Z4066,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1754,Z2427⟩,⟨⟨(R u71 Z714 71),Z3489,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1350,(R (R Z4143 u48 48) u112 112),Z1350,Z1350⟩,Z1889,Z2679⟩,⟨⟨Z903,Z3696,Z903,Z903⟩,Z1455,(R u57 Z2067 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2812,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z3749,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1499,Z2154⟩,⟨⟨(R Z468 u66 66),(R u121 Z3037 121),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1071 6),Z4017,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z610,Z3325,Z610,Z610⟩,⟨(R u121 Z1246 121),Z4087,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1797 u67 67),Z2560⟩,⟨⟨(R u1 Z800 1),Z3566,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1377,Z4163,Z1377,Z1377⟩,(R u70 Z1941 70),Z2699⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2836,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3786,Z978,Z978⟩,(R u96 Z1522 96),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R Z500 u3 3),Z3087,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1701,Z2360⟩,⟨⟨(R u6 Z642 6),Z3378,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1291 u58 58),(R (R Z4115 u48 48) u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1830,Z2606⟩,⟨⟨Z847,Z3598,Z847,Z847⟩,(R u96 Z1406 96),(R u7 Z1977 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2856,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z998,Z3827,Z998,Z998⟩,(R u96 Z1562 96),Z2251⟩,⟨⟨Z527,(R u128 Z3200 128),Z527,Z527⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2396⟩,⟨⟨(R u70 Z679 70),Z3437,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1320 u122 122),Z4131,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1850,Z2639⟩,⟨⟨Z882,Z3651,Z882,Z882⟩,Z1425,Z2017,Z2765⟩⟩,⟨⟨⟨Z434,(R u128 Z2900 128),Z434,Z434⟩,⟨Z1037,Z3866,Z1037,Z1037⟩,(R u96 Z1614 96),Z2278⟩,⟨⟨Z568,Z3257,Z568,Z568⟩,⟨(R u96 Z1198 96),Z4070,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1769 u3 3),(R Z2432 u112 112)⟩,⟨⟨(R u71 Z723 71),Z3505,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1357,Z4147,Z1357,Z1357⟩,(R Z1900 u69 69),Z2683⟩,⟨⟨Z913,Z3708,Z913,Z913⟩,Z1462,(R u57 Z2076 57),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2817,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z951,Z3756,Z951,Z951⟩,(R u96 Z1508 96),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R Z473 u66 66),(R u121 Z3041 121),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u6 Z1077 6),Z4022,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),Z2329⟩,⟨⟨Z618,Z3335,Z618,Z618⟩,⟨(R u121 Z1255 121),Z4103,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1803,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z808 1),Z3572,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1384,Z4167,Z1384,Z1384⟩,(R u70 Z1949 70),Z2706⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2840,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z982,Z3803,Z982,Z982⟩,Z1532,Z2202⟩,⟨⟨Z506,(R u128 Z3097 128),Z506,Z506⟩,⟨(R u7 Z1122 7),Z4039,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,Z2365⟩,⟨⟨(R u6 Z651 6),Z3385,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z4119,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1835,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z858,Z3610,Z858,Z858⟩,Z1410,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2869,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1002,Z3833,Z1002,Z1002⟩,(R u96 Z1566 96),Z2258⟩,⟨⟨(R Z552 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1158,Z4057,Z1158,Z1158⟩,(R Z1744 u66 66),(R Z2404 u48 48)⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1334,Z4135,Z1334,Z1334⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨(R Z892 u66 66),Z3656,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1431,Z2038,Z2770⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2908,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1045,Z3875,Z1045,Z1045⟩,(R u128 (R u96 Z1623 96) 128),Z2287⟩,⟨⟨Z576,(R u128 (R u96 Z3297 96) 128),Z576,Z576⟩,⟨(R u96 Z1207 96),Z4074,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z730 71),Z3512,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1362,Z4151,Z1362,Z1362⟩,(R u6 Z1912 6),Z2687⟩,⟨⟨(R Z924 u3 3),Z3715,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1471,(R u57 Z2083 57),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2821,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z956,Z3774,Z956,Z956⟩,Z1512,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z480,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z480,Z480⟩,⟨(R u70 Z1093 70),Z4026,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2337⟩,⟨⟨(R Z627 u69 69),Z3351,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1261 121),Z4107,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1822 u52 52),Z2583⟩,⟨⟨(R u65 Z824 65),Z3578,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1391,Z1958,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2845,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z3813,Z986,Z986⟩,Z1547,Z2213⟩,⟨⟨Z513,Z3178,Z513,Z513⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1721,(R Z2377 u112 112)⟩,⟨⟨(R u70 Z664 70),Z3412,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1301,Z4123,Z1301,Z1301⟩,Z1840,Z2625⟩,⟨⟨(R Z868 u2 2),Z3621,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u96 Z1414 96),(R u71 Z1999 71),Z2756⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z2885 u52 52) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1019,Z3840,Z1019,Z1019⟩,Z1571,Z2265⟩,⟨⟨Z556,(R u128 Z3242 128),Z556,Z556⟩,⟨(R (R Z1184 u8 8) u32 32),Z4061,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1748,Z2421⟩,⟨⟨(R u7 Z701 7),Z3470,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1345 u59 59),Z4139,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1881,Z2675⟩,⟨⟨(R Z897 u66 66),Z3670,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1451 u61 61),(R (R Z2059 u72 72) u112 112),Z2780⟩⟩,⟨⟨⟨Z451,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z451,Z451⟩,⟨(R Z1054 u69 69),Z3880,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 (R u96 Z1629 96) 128),(R Z2301 u61 61)⟩,⟨⟨Z580,(R u128 (R u96 Z3308 96) 128),Z580,Z580⟩,⟨(R u57 Z1223 57),Z4079,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨(R (R (R Z764 u8 8) u32 32) u48 48),Z3521,(R (R (R Z764 u8 8) u32 32) u48 48),(R (R (R Z764 u8 8) u32 32) u48 48)⟩,⟨Z1368,Z4155,Z1368,Z1368⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨Z929,Z3721,Z929,Z929⟩,(R Z1479 u125 125),Z2124,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2808,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z939,Z3739,Z939,Z939⟩,Z1488,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z460,(R u121 Z3028 121),Z460,Z460⟩,⟨(R u6 Z1065 6),Z3885,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2317⟩,⟨⟨(R Z602 u5 5),Z3320,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z4084,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1794 u67 67),Z2547⟩,⟨⟨Z792,Z3551,Z792,Z792⟩,⟨Z1373,Z4160,Z1373,Z1373⟩,(R u70 Z1935 70),Z2696⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2833,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z975 u52 52),Z3782,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1518 96),Z2188⟩,⟨⟨Z493,(R u128 Z3084 128),Z493,Z493⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1696,(R Z2351 u48 48)⟩,⟨⟨Z633,Z3373,Z633,Z633⟩,⟨Z1277,Z4112,Z1277,Z1277⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z840 u113 113),Z3591,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1403,(R u7 Z1973 7),Z2730⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2853,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z992,Z3824,Z992,Z992⟩,(R Z1555 u32 32),(R Z2219 u105 105)⟩,⟨⟨(R Z524 u67 67),(R (R Z3183 u58 58) u61 61),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2393⟩,⟨⟨(R u70 Z674 70),Z3425,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1317 u122 122),Z4128,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1847,Z2630⟩,⟨⟨Z876,Z3641,Z876,Z876⟩,(R u96 Z1419 96),Z2005,Z2761⟩⟩,⟨⟨⟨Z427,(R u128 Z2894 128),Z427,Z427⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,Z1578,(R Z2274 u112 112)⟩,⟨⟨Z563,(R u128 Z3247 128),Z563,Z563⟩,⟨Z1193,Z4067,Z1193,Z1193⟩,Z1760,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z717 71),Z3491,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1351,(R (R Z4144 u48 48) u112 112),Z1351,Z1351⟩,Z1890,Z2680⟩,⟨⟨Z905,Z3697,Z905,Z905⟩,Z1457,(R u57 Z2070 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2813,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z948 u67 67),Z3750,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1500,Z2156⟩,⟨⟨(R Z469 u66 66),(R u121 Z3038 121),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),(R Z2326 u125 125)⟩,⟨⟨Z612,Z3328,Z612,Z612⟩,⟨(R u121 Z1249 121),Z4088,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1798 u67 67),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z802 1),Z3568,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1378,Z4164,Z1378,Z1378⟩,(R u70 Z1944 70),Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2837,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3787,Z979,Z979⟩,(R u96 Z1523 96),(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z501,Z3088,Z501,Z501⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1704,Z2361⟩,⟨⟨(R u6 Z647 6),Z3380,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z4116,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1831,Z2607⟩,⟨⟨Z849,Z3599,Z849,Z849⟩,(R u96 Z1407 96),(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2857,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z999,Z3828,Z999,Z999⟩,(R u96 Z1563 96),Z2252⟩,⟨⟨Z529,(R (R Z3209 u122 122) u125 125),Z529,Z529⟩,⟨(R u71 Z1153 71),Z4053,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1741 u66 66),Z2398⟩,⟨⟨Z682,Z3439,Z682,Z682⟩,⟨(R Z1321 u122 122),(R (R Z4132 u48 48) u112 112),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1851,Z2640⟩,⟨⟨Z884,Z3652,Z884,Z884⟩,Z1428,Z2023,Z2766⟩⟩,⟨⟨⟨Z437,Z2901,Z437,Z437⟩,⟨Z1039,Z3868,Z1039,Z1039⟩,(R u128 (R u96 Z1617 96) 128),Z2280⟩,⟨⟨Z569,(R Z3263 u125 125),Z569,Z569⟩,⟨(R u96 Z1200 96),Z4071,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1771 u3 3),(R Z2433 u112 112)⟩,⟨⟨(R u71 Z726 71),Z3508,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1358,Z4148,Z1358,Z1358⟩,(R Z1901 u69 69),Z2684⟩,⟨⟨Z916,Z3710,Z916,Z916⟩,Z1465,(R u57 Z2078 57),Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2818,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z952,Z3757,Z952,Z952⟩,(R u96 Z1509 96),(R Z2165 u105 105)⟩,⟨⟨Z474,Z3050,Z474,Z474⟩,⟨(R u70 Z1086 70),Z4023,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1661,Z2334⟩,⟨⟨Z619,Z3337,Z619,Z619⟩,⟨(R u121 Z1257 121),Z4104,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1806,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z811 1),Z3574,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1385,(R u70 Z1950 70),Z2707⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2841,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z983,Z3805,Z983,Z983⟩,Z1534,Z2203⟩,⟨⟨Z507,Z3098,Z507,Z507⟩,⟨(R u7 Z1124 7),(R (R Z4040 u48 48) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1715 u2 2),Z2372⟩,⟨⟨(R u6 Z653 6),Z3386,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1297,Z4120,Z1297,Z1297⟩,Z1836,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z860,Z3611,Z860,Z860⟩,Z1411,(R u71 Z1993 71),Z2753⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z2880 u52 52) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1003,Z3835,Z1003,Z1003⟩,(R u96 Z1567 96),Z2259⟩,⟨⟨(R Z553 u44 44),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,(R Z1745 u66 66),(R Z2406 u48 48)⟩,⟨⟨(R u7 Z695 7),Z3446,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1336,Z4136,Z1336,Z1336⟩,(R Z1875 u5 5),(R Z2644 u113 113)⟩,⟨⟨(R Z894 u66 66),Z3658,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1433,Z2040,Z2771⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u57 Z2926 57),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1048,Z3876,Z1048,Z1048⟩,(R u128 (R u96 Z1626 96) 128),(R Z2297 u61 61)⟩,⟨⟨Z577,(R u128 (R u96 Z3299 96) 128),Z577,Z577⟩,⟨(R Z1212 u72 72),Z4075,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1775,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z732 71),Z3515,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1365,Z4152,Z1365,Z1365⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨Z925,Z3716,Z925,Z925⟩,(R Z1476 u125 125),Z2086,Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2823,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z962,Z3775,Z962,Z962⟩,Z1513,Z2170⟩,⟨⟨Z481,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z481,Z481⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u105 105) u113 113),Z2339⟩,⟨⟨(R Z628 u69 69),Z3352,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1263,Z4108,Z1263,Z1263⟩,(R (R Z1823 u44 44) u52 52),Z2586⟩,⟨⟨(R u65 Z826 65),Z3579,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1395,(R u7 Z1965 7),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2846,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z987,Z3816,Z987,Z987⟩,Z1549,Z2214⟩,⟨⟨Z516,(R (R (R Z3179 u58 58) u61 61) u64 64),Z516,Z516⟩,⟨(R u7 Z1130 7),Z4044,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,(R Z2378 u112 112)⟩,⟨⟨(R u70 Z667 70),Z3413,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1303,(R (R Z4124 u48 48) u112 112),Z1303,Z1303⟩,Z1841,Z2626⟩,⟨⟨(R Z870 u2 2),Z3623,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1415,(R u71 Z2000 71),Z2757⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u128 Z2887 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1022,Z3854,Z1022,Z1022⟩,Z1572,Z2269⟩,⟨⟨Z557,(R u128 Z3243 128),Z557,Z557⟩,⟨(R (R Z1187 u8 8) u32 32),Z4062,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1749,Z2422⟩,⟨⟨(R u7 Z703 7),Z3472,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1346 u59 59),(R (R Z4140 u48 48) u112 112),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1883,Z2676⟩,⟨⟨Z898,Z3684,Z898,Z898⟩,(R Z1452 u61 61),(R (R Z2061 u72 72) u112 112),Z2782⟩⟩,⟨⟨⟨Z453,(R u121 Z2938 121),Z453,Z453⟩,⟨(R Z1055 u69 69),Z3881,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 (R u96 Z1631 96) 128),(R Z2302 u61 61)⟩,⟨⟨Z590,(R u128 (R Z3311 u112 112) 128),Z590,Z590⟩,⟨(R u57 Z1225 57),Z4080,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1783,(R u57 Z2505 57)⟩,⟨⟨(R u96 Z768 96),Z3524,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1369,Z4156,Z1369,Z1369⟩,(R u6 Z1921 6),Z2692⟩,⟨⟨Z931,Z3722,Z931,Z931⟩,(R Z1480 u125 125),Z2126,Z2804⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
