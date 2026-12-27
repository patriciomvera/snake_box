import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438291535) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 3490135) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356162593) (lf 999917878962077846)) (node (node (lf 99516071190675) (lf 141303956054201) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 3359103) (lf 7449600047) (lf 7449600047)) (lf 112163609419970) (lf 105181121517887267174711324)) (node (node (lf 102815008776339) (lf 3326211) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 2080894) (lf 103916265447603) (lf 103916265447603)) (lf 58829979607107) (lf 843875)) (node (node (lf 123708011454621) (lf 3244337) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026797) (lf 128658296356966) (lf 35738222026797) (lf 35738222026797)) (lf 132505178595529) (lf 66528037642281))) (node (node (node (lf 13423149193) (lf 131407411994799) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123400) (lf 3539297) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 119311307448473)) (node (node (lf 47830836371475) (lf 2089087) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416605737) (lf 123155503644696) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 69825364418639)) (node (node (lf 6241361941) (lf 3326221) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542169) (lf 119859653066816) (lf 35737953542169) (lf 35737953542169)) (lf 1679437) (lf 7047241765)) (node (node (lf 11208532131) (lf 3277117) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 5839151171) (lf 1117020816129196200))) (node (node (node (lf 1204243) (lf 13577312605488242360368) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 3342701) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 52232909905947)) (node (node (lf 18143619751945) (lf 141304359002353) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 126455112319016) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 140202699612319)) (node (node (lf 6375596059) (lf 3326231) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 138551887888456) (lf 106115288604825) (lf 106115288604825)) (lf 5436465223) (lf 13208364209916567142438)) (node (node (lf 3557138469) (lf 3227973) (lf 3557138469) (lf 3557138469)) (lf 7084401006900703232156) (lf 51132995624981) (lf 129207784521898))) (node (node (node (lf 14161207443) (lf 811091) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 3375481) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 68725987057755)) (node (node (lf 7969714099905612644488) (lf 141303956250817) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (lf 128107132035269) (lf 12986944728738600452128)) (node (node (lf 35736342749209) (lf 3211559) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834533905444192282) (lf 136353804124246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14966972615) (lf 8121032807)) (node (node (lf 96218610196643) (lf 3342667) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 1761367) (lf 1024077)))) (node (node (node (node (lf 1335443) (lf 110621361574202983892762670) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 3490139) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568160) (lf 136903762043093)) (node (node (lf 117110136283283) (lf 140754200232120) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 3473791) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 69825498701915)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 117660227125306) (lf 99517816152213) (lf 99517816152213)) (lf 120410416455883) (lf 7181492323)) (node (node (lf 1008911880453079196) (lf 3375413) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 33539064504349) (lf 139653412798566) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353741) (lf 132506789404873))) (node (node (node (lf 147339658756124) (lf 140203773452463) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831877675) (lf 3457381) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 136904298930329)) (node (node (lf 118207768879251) (lf 210015244501054) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215908654132681343016) (lf 136349643374616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 12684861595) (lf 3260687) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119897) (lf 131954281152576) (lf 66524279119897) (lf 66524279119897)) (lf 5436448837) (lf 860229)) (node (node (lf 12013854883) (lf 3309887) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 102157552558725185994768402) (lf 7449960491))) (node (node (node (lf 5570207763) (lf 141303419363537) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 3342703) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033746499) (lf 12765561280206010400794)) (node (node (lf 10330428900450345598984) (lf 141304358969569) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1080969475564880044) (lf 138549740404776) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12101532530700077023300) (lf 8265145767599913156766)) (node (node (lf 10805829787) (lf 3162395) (lf 10805829787) (lf 10805829787)) (node (lf 864792845361676440) (lf 123159530176596) (lf 864792845361676440) (lf 864792845361676440)) (lf 6375989323) (lf 131407277777095)) (node (node (lf 99517413499043) (lf 3227975) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 1531274456545771540) (lf 7584178253))) (node (node (node (lf 1220629) (lf 1859795) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 3473785) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 7969822190145161560200) (lf 9482770506747171700928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 1523770) (lf 1482805) (lf 1482805)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 53328528777241) (lf 3408169) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648923) (lf 126458467762266) (lf 103916399648923) (lf 103916399648923)) (lf 1712209) (lf 62129454243913)) (node (node (lf 95668787273890) (lf 3162451) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117023) (lf 1540282755446358038) (lf 62129856929895)))) (node (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 3318163) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421873) (lf 123709622509721)) (node (node (lf 117110136348821) (lf 8389369917) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 98966247473176) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 53332690001951)) (node (node (lf 2214830107) (lf 3178761) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 128655343566906) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 7181459491)) (node (node (lf 2617548835) (lf 3506485) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977645) (lf 139653681234026) (lf 35738221977645) (lf 35738221977645)) (lf 1080987069898670284) (lf 128108608430249))) (node (node (node (lf 13691617436) (lf 9372026984762365821102) (lf 13691617436) (lf 13691617436)) (node (lf 10994736881380318609451) (lf 3424615) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197630113) (lf 9150593986187843240088)) (node (node (lf 117657945956498) (lf 141304358756543) (lf 117657945956498) (lf 117657945956498)) (node (lf 97318524526761) (lf 1376296) (lf 97318524526761) (lf 97318524526761)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 846764701413228692) (lf 3195157) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 66524279021593) (lf 116561655005256) (lf 66524279021593) (lf 66524279021593)) (lf 630853) (lf 1892455)) (node (node (lf 8338730055520019054755) (lf 3440961) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 14295916691) (lf 61030076801067))) (node (node (node (lf 3422773267) (lf 132506789224625) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 3482023) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 120410684874907)) (node (node (lf 119307280507029) (lf 141304358772929) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 9371950412022486253726)) (node (node (lf 10671579287) (lf 3178785) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 98967590576290) (lf 3424585) (lf 98967590576290) (lf 98967590576290)) (lf 35738356244511) (lf 119311307530389) (lf 876589))) (node (node (node (lf 46732801122323) (lf 2039929) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 3219847) (lf 3288719399) (lf 3288719399)) (lf 46734412161093) (lf 68725987057749)) (node (node (lf 50031738707987) (lf 9482761497348356702400) (lf 50031738707987) (lf 50031738707987)) (node (lf 29140480991253) (lf 1753174) (lf 29140480991253) (lf 29140480991253)) (lf 7969930299079227113608) (lf 123709622460577)) (node (node (lf 10625756967207516225564) (lf 3162411) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (lf 62128917192781) (lf 57731273269289)) (node (node (lf 1384489) (lf 3424597) (lf 1384489) (lf 1384489)) (lf 1144019871287689390) (lf 119311441748167) (lf 62129856897103)))) (node (node (node (node (lf 145140367032329) (lf 140203907735759) (lf 145140367032329) (lf 145140367032329)) (node (lf 6789194545579406164104) (lf 3440993) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 123709622493385)) (node (node (lf 954862087519273109) (lf 17181941948) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8781505959783715651750) (lf 109961363914776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027664488512367419458) (lf 69825364451415)) (node (node (lf 2214830101) (lf 3195149) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 139650460008506) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 15772442819)) (node (node (lf 3422871587) (lf 3391803) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311901) (lf 138555109113976) (lf 68723839311901) (lf 68723839311901)) (lf 6107603027) (lf 136904835670185))) (node (node (node (lf 1433759) (lf 7584211049) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 3178861) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 1794139)) (node (node (lf 18143619768341) (lf 140754602934462) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 116559507521576) (lf 132503030849705) (lf 132503030849705)) (lf 1035945575462789314) (lf 122610245099727)) (node (node (lf 4228128799) (lf 3162391) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 126457259802696) (lf 136902151184565) (lf 136902151184565)) (lf 14027432133) (lf 13208364209916567371846)) (node (node (lf 3557072931) (lf 3547567) (lf 3557072931) (lf 3557072931)) (lf 139101174472877) (lf 14698569923) (lf 129207851638955))) (node (node (node (lf 12013707411) (lf 1085498367650955440) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 3473779) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 120410617757850)) (node (node (lf 119307817394325) (lf 141304224686305) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840787) (lf 119858847760436) (lf 3959840787) (lf 3959840787)) (lf 114912455614601) (lf 53332689952801)) (node (node (lf 14966579351) (lf 3457315) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 123159664394326) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 56628003282983) (lf 3162443) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 118761551708308) (lf 925773))) (node (node (node (lf 46732801187861) (lf 206716307046456) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 3441021) (lf 4228243499) (lf 4228243499)) (lf 112713432342723) (lf 68725718556749)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 1917034) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443753096) (lf 1153045214564843680)) (node (node (lf 123705863954585) (lf 3309867) (lf 123705863954585) (lf 123705863954585)) (node (lf 846779546229620890) (lf 131956428636256) (lf 846779546229620890) (lf 846779546229620890)) (lf 12396716473473078771788) (lf 8121032777)) (node (node (lf 89462576903014139050622984) (lf 3359063) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 999917878962176198) (lf 69826438324327))))) (node (node (node (node (node (lf 548883) (lf 69826438291503) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 3359067) (lf 97318121824421) (lf 97318121824421)) (lf 35738222010401) (lf 999917328870719638)) (node (node (lf 117108257235091) (lf 136904835801273) (lf 117108257235091) (lf 117108257235091)) (node (lf 91277957943850287122169894) (lf 3383707) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 116561655931074) (lf 1826911)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740181) (lf 105565599039546) (lf 101716973740181) (lf 101716973740181)) (lf 12175256455500821782594) (lf 876643)) (node (node (lf 123708011454617) (lf 3309873) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026781) (lf 131956831289446) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353743) (lf 62129453998121))) (node (node (node (lf 368669) (lf 140203773485263) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 3375461) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 136903762026649)) (node (node (lf 1252017190694215698) (lf 69826438225983) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62125695672361) (lf 126454038577176) (lf 62125695672361) (lf 62125695672361)) (lf 118210990497987) (lf 69825364418591)) (node (node (lf 6241624093) (lf 3162383) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023605) (lf 123158187999296) (lf 66524816023605) (lf 66524816023605)) (lf 5436448843) (lf 811077)) (node (node (lf 11476967587) (lf 3309885) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 5839151123) (lf 1117024664621220008))) (node (node (node (lf 1543675923) (lf 141303419363561) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 3162479) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 12765570287955625001034)) (node (node (lf 10330320810210796666888) (lf 141304359002337) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607913) (lf 128654135607336) (lf 132504104607913) (lf 132504104607913)) (lf 57729796874311) (lf 140202699579599)) (node (node (lf 4228112407) (lf 3375385) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 139651399532616) (lf 136902151184553) (lf 136902151184553)) (lf 6376005711) (lf 13208364209366475784230)) (node (node (lf 10773132750418941878306) (lf 3342661) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298023808194401697964) (lf 46734814781461) (lf 1071985919098699946))) (node (node (node (lf 12013756563) (lf 811059) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 3408249) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 53332555816989)) (node (node (lf 7969822190145161576596) (lf 141303956119745) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 136351522422836) (lf 12550824099) (lf 12550824099)) (lf 114912455598217) (lf 1585320401457250336)) (node (node (lf 53328528793625) (lf 3227943) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559979) (lf 138552827412566) (lf 105016045559979) (lf 105016045559979)) (lf 16040714439) (lf 7047274569)) (node (node (lf 127004935774371) (lf 3178833) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 52232641470535) (lf 1024045)))) (node (node (node (node (lf 1597587) (lf 132507192090855) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 3178845) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779502624) (lf 119311441764505)) (node (node (lf 99516339658901) (lf 136904768684216) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 3506559) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 53332690034719)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 129206509478091) (lf 6913024067)) (node (node (lf 1008911880453079192) (lf 3391797) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723570860085) (lf 131957099724906) (lf 68723570860085) (lf 68723570860085)) (lf 132506252353737) (lf 132506789404841))) (node (node (node (lf 1417373) (lf 9372026984762366017742) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 3506533) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728433) (lf 136903761928345)) (node (node (lf 118208171548823) (lf 1720444884026638398) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795126824) (lf 138548666662936) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 10805813397) (lf 3293455) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (lf 6241787981) (lf 7046996005)) (node (node (lf 15235080355) (lf 3350935) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 14430150867) (lf 7181459531))) (node (node (node (lf 1812127763) (lf 141303419363505) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 3375473) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570617411) (lf 12765570287405265141786)) (node (node (lf 10330428900450345582600) (lf 141304358969537) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1080969475564880040) (lf 139649252048936) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 12101532526851584983048) (lf 9371954918371161194654)) (node (node (lf 10805829783) (lf 3195163) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120764072) (lf 126458065109076) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 7449731147) (lf 131407277777063)) (node (node (lf 99517413531813) (lf 3342663) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 1531270608053633044) (lf 7584178221))) (node (node (node (lf 29138736029715) (lf 1859763) (lf 29138736029715) (lf 29138736029715)) (node (lf 846773498580123812) (lf 3506553) (lf 846773498580123812) (lf 846773498580123812)) (lf 4899512387) (lf 68725718605901)) (node (node (lf 1269787) (lf 9482770506747171569856) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 1572928) (lf 31339638579237) (lf 31339638579237)) (lf 128107668971721) (lf 141302345490641)) (node (node (lf 53330676293661) (lf 3424553) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399583387) (lf 128657491050586) (lf 103916399583387) (lf 103916399583387)) (lf 53331750412361) (lf 62129454243881)) (node (node (lf 126455112851618) (lf 3277139) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866543) (lf 1540278906820018198) (lf 69826572574827)))) (node (node (node (node (lf 40134926082057) (lf 140203907735783) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 3342687) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421857) (lf 136903762043081)) (node (node (lf 810733705035423890) (lf 208915598639164) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226791) (lf 1245208) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 1946378261) (lf 3211529) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 131953878499386) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 15772475619)) (node (node (lf 2885984291) (lf 3522869) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977629) (lf 136355548954736) (lf 35738221977629) (lf 35738221977629)) (lf 1080987069898670280) (lf 136905372803273))) (node (node (node (lf 385055) (lf 9372026984762097385646) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 3457383) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 9150562459341049888920)) (node (node (lf 117658348617879) (lf 140203773386943) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751783085) (lf 102265856147496) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 1302559) (lf 3227925) (lf 1302559) (lf 1302559)) (node (lf 11511308769138242289688) (lf 117661166649416) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 761933) (lf 57731273482311)) (node (node (lf 1351717) (lf 3473729) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 14698602707) (lf 13355938164155175485482))) (node (node (node (lf 5570256915) (lf 141303419117745) (lf 5570256915) (lf 5570256915)) (node (lf 368683) (lf 3359091) (lf 368683) (lf 368683)) (lf 13356277955) (lf 122060489244874)) (node (node (lf 119307817394327) (lf 141304224751857) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187619) (lf 109963242962996) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 1843297)) (node (node (lf 12819095707) (lf 3211553) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 138552693194836) (lf 34638710399003) (lf 34638710399003)) (lf 14027448523) (lf 1071984270166999238)) (node (node (lf 98967590600869) (lf 3457353) (lf 98967590600869) (lf 98967590600869)) (lf 69823350956091) (lf 119311307415701) (lf 8389484621))) (node (node (node (lf 29139004497941) (lf 25233924200) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 3375485) (lf 4228259887) (lf 4228259887)) (lf 5704851525) (lf 53332555767837)) (node (node (lf 10404224882845128286226) (lf 3162371) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286613) (lf 1785946) (lf 33538930286613) (lf 33538930286613)) (lf 8560226109437932765320) (lf 1153045214564909264)) (node (node (lf 106113677910173) (lf 3195179) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844221098) (lf 139652607492186) (lf 855787295844221098) (lf 855787295844221098)) (lf 62128917192777) (lf 8121098345)) (node (node (lf 26940786663461) (lf 3473749) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689374) (lf 122610110881991) (lf 62129856897071)))) (node (node (node (node (lf 110512261243017) (lf 140203907735727) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 3473761) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 136904298930389)) (node (node (lf 1237015) (lf 17181941948) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 116558433779736) (lf 1450033) (lf 1450033)) (lf 12027736546106405347394) (lf 52232909938719)) (node (node (lf 4093911069) (lf 3244301) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 109964048269376) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 3422904355) (lf 3440955) (lf 3422904355) (lf 3422904355)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 5704933443) (lf 1117024664621465800))) (node (node (node (lf 1695903) (lf 7584211025) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 3195245) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 52233044189267)) (node (node (lf 13745439023113) (lf 1153061708313116862) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 117659019165736) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575865450695) (lf 140202699612375)) (node (node (lf 6375612447) (lf 3211543) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 128656283091016) (lf 101716973658265) (lf 101716973658265)) (lf 114362968260804) (lf 13208364209916567371814)) (node (node (lf 29140078370853) (lf 3391811) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 14698569875) (lf 130857656139978))) (node (node (node (lf 14161191059) (lf 1153054011731607728) (lf 14161191059) (lf 14161191059)) (node (lf 368677) (lf 3506547) (lf 368677) (lf 368677)) (lf 13624729795) (lf 999919527894007962)) (node (node (lf 119307280490633) (lf 141304224686273) (lf 119307280490633) (lf 119307280490633)) (node (lf 11289668610479358230546) (lf 123157382692916) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 128107668906183) (lf 53332555735073)) (node (node (lf 14966841503) (lf 3178789) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051482) (lf 126458199326806) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 13893198023) (lf 1071983720075411622)) (node (node (lf 56628003266595) (lf 3195211) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705567) (lf 972894631594852500) (lf 925741))) (node (node (node (lf 10182836931263069331474) (lf 206716307046456) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449468971) (lf 3473789) (lf 7449468971) (lf 7449468971)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 102814874558611) (lf 3227907) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 1966192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1663051) (lf 9445746397715736690848)) (node (node (lf 123708011454623) (lf 3457327) (lf 123708011454623) (lf 123708011454623)) (node (lf 855786745484361882) (lf 136354475212896) (lf 855786745484361882) (lf 855786745484361882)) (lf 114912858317001) (lf 8121032745)) (node (node (lf 89464347826477860678582308) (lf 3408215) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260921) (lf 8191327264458147414166) (lf 61030076833839))))) (node (node (node (node (node (lf 548899) (lf 110620845065368920025317422) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 3391835) (lf 101716168335525) (lf 101716168335525)) (lf 35738221944865) (lf 123709622509781)) (node (node (lf 99516339626131) (lf 140754200363224) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 3408255) (lf 11879702699) (lf 11879702699)) (lf 116561924366530) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995749) (lf 109963645616186) (lf 103915996995749) (lf 103915996995749)) (lf 12175328513094859710530) (lf 811075)) (node (node (lf 864779649745649816) (lf 3162419) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311931) (lf 136354877866086) (lf 68723839311931) (lf 68723839311931)) (lf 123709085556937) (lf 66527500509225))) (node (node (node (lf 630813) (lf 140203773485231) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 3391845) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 136904298930377)) (node (node (lf 1252047977422446610) (lf 210015244632158) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 62126769446957) (lf 128653061865496) (lf 62126769446957) (lf 62126769446957)) (lf 127007083520195) (lf 105784551419033653416149022)) (node (node (lf 10805813403) (lf 3211535) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 126456722931776) (lf 31339638497305) (lf 31339638497305)) (lf 5167996997) (lf 811045)) (node (node (lf 15235063971) (lf 3162431) (lf 15235063971) (lf 15235063971)) (lf 106115557187741) (lf 6107586627) (lf 1925227))) (node (node (node (lf 1812111379) (lf 132507192074449) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 3285391) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 12765570287955625000986)) (node (node (lf 10330428900450345598996) (lf 141304359002305) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864788446912544936) (lf 131952670539816) (lf 864788446912544936) (lf 864788446912544936)) (lf 44535120453641) (lf 140202699579551)) (node (node (lf 6375596055) (lf 3424537) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184537) (lf 117661971955796) (lf 136902151184537) (lf 136902151184537)) (lf 7449747535) (lf 131407277777123)) (node (node (lf 95119098552483) (lf 3162439) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 51132995510293) (lf 925803))) (node (node (node (lf 14161240211) (lf 679987) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 3424633) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 51133398294605)) (node (node (lf 7969822186296669536392) (lf 141303419248833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 138550545711156) (lf 12550824083) (lf 12550824083)) (lf 128107668906181) (lf 1585320401323032608)) (node (node (lf 53330676293663) (lf 3309863) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559963) (lf 139652339056726) (lf 105016045559963) (lf 105016045559963)) (lf 16040845519) (lf 7047274537)) (node (node (lf 127005338443943) (lf 3211601) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 52232641372183) (lf 13429788193594112835628)))) (node (node (node (node (lf 1597603) (lf 140203907735787) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 3277149) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 123709622509769)) (node (node (lf 117108525703317) (lf 1153058409375531192) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 3539327) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 53332690001999)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 6913024035)) (node (node (lf 1008911880453062808) (lf 3424565) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723570860077) (lf 136355146301546) (lf 68723570860077) (lf 68723570860077)) (lf 1008921229322191048) (lf 136904835915977))) (node (node (node (lf 1679517) (lf 9372026984762366017710) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 3359079) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728417) (lf 9150593986187843240136)) (node (node (lf 118208171532435) (lf 141304358887647) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124835161333678124) (lf 139648178307096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 12684894365) (lf 3326223) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (lf 663629) (lf 565285)) (node (node (lf 12013887651) (lf 3375425) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 14698586323) (lf 7181459499))) (node (node (node (lf 3422740499) (lf 141303419314385) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 3441009) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 122610245066907)) (node (node (lf 88520954929301) (lf 141304358904033) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564863656) (lf 1474612) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 12101532530700077023240) (lf 9371954918371161129118)) (node (node (lf 12819112095) (lf 3244315) (lf 12819112095) (lf 12819112095)) (node (lf 1116998273120764056) (lf 128657088397396) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 94569275629730) (lf 3375433) (lf 94569275629730) (lf 94569275629730)) (lf 1564735) (lf 12544200348022960848916) (lf 1024107))) (node (node (node (lf 46730922074131) (lf 1728691) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 3539321) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 68725718605853)) (node (node (lf 50031738724379) (lf 9482770506746634698944) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834789) (lf 1638472) (lf 33538661834789) (lf 33538661834789)) (lf 128107132035209) (lf 123710025113761)) (node (node (lf 53330676293657) (lf 3457321) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (lf 62128917192783) (lf 66527500755017)) (node (node (lf 126455515512999) (lf 3375445) (lf 126455515512999) (lf 126455515512999)) (lf 140200551866527) (lf 1540282755446259734) (lf 62129856929839)))) (node (node (node (node (lf 145138219417609) (lf 132507192058063) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160357) (lf 3375457) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744829) (lf 119311441666201)) (node (node (lf 954848893111279762) (lf 2097405) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452263) (lf 102264782405656) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 69825498701855)) (node (node (lf 4093878299) (lf 3227913) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 136351925076026) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 15504007363)) (node (node (lf 6644080675) (lf 3277113) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311925) (lf 138554572243056) (lf 68723839311925) (lf 68723839311925)) (lf 1728595) (lf 136905372803241))) (node (node (node (lf 647199) (lf 9372022478413690945710) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 3506535) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 9150593986187843141784)) (node (node (lf 117658348609682) (lf 140754603065566) (lf 117658348609682) (lf 117658348609682)) (node (lf 132503030849709) (lf 105564391079976) (lf 132503030849709) (lf 132503030849709)) (lf 963883583378350274) (lf 140202833862863)) (node (node (lf 2214846491) (lf 3277077) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703145) (lf 119860189937736) (lf 106115288703145) (lf 106115288703145)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 29139809902627) (lf 3506497) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 14430134467) (lf 131407411962059))) (node (node (node (lf 10134659219) (lf 1153054011731804368) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 3391859) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 122060489244826)) (node (node (lf 101715094462601) (lf 141304224751841) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 116560312827956) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 53332690051153)) (node (node (lf 14966579355) (lf 3277089) (lf 14966579355) (lf 14966579355)) (node (lf 33539064487963) (lf 139652204838996) (lf 33539064487963) (lf 33539064487963)) (lf 14027448519) (lf 1071984270166999206)) (node (node (lf 1368103) (lf 3490121) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 118761551708356) (lf 8389484589))) (node (node (node (lf 46731190542357) (lf 206716307046456) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 3391869) (lf 7449485359) (lf 7449485359)) (lf 5704884293) (lf 68725987057741)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661720085) (lf 1835104) (lf 33538661720085) (lf 33538661720085)) (lf 8560262138234951729288) (lf 1013431976446263456)) (node (node (lf 123705863954589) (lf 3244331) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844221082) (lf 126458870415456) (lf 855787295844221082) (lf 855787295844221082)) (lf 12396644407632502292552) (lf 7584161865)) (node (node (lf 31338833174565) (lf 3490133) (lf 31338833174565) (lf 31338833174565)) (lf 1144019871287591070) (lf 122610110881943) (lf 69826572574799)))) (node (node (node (node (lf 11275534473) (lf 140203773485287) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 3490145) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 123709622493337)) (node (node (lf 47830433718291) (lf 2072764) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 117657945423896) (lf 35737416622121) (lf 35737416622121)) (lf 12027736550504854519879) (lf 69825364451407)) (node (node (lf 6241394717) (lf 3260685) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 1053968771877191842)) (node (node (lf 6644129827) (lf 3522875) (lf 6644129827) (lf 6644129827)) (node (lf 95507501207548606221221916) (lf 139654889193596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704933395) (lf 1117024664621465768))) (node (node (node (lf 1695919) (lf 7584210993) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 3244397) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 52233044189259)) (node (node (lf 31337759301653) (lf 140203706269886) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 119858042454056) (lf 106114751766697) (lf 106114751766697)) (lf 1035945575865442498) (lf 122610245099679)) (node (node (lf 2080595991) (lf 3227927) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 131954818023496) (lf 136901614280873) (lf 136901614280873)) (lf 1695823) (lf 108202919607636519910162470)) (node (node (lf 3020234789) (lf 3457347) (lf 3020234789) (lf 3020234789)) (lf 139100905971885) (lf 1744981) (lf 130857656139946))) (node (node (node (lf 10403111059) (lf 9445818464106941382832) (lf 10403111059) (lf 10403111059)) (node (lf 499757) (lf 3539315) (lf 499757) (lf 499757)) (lf 14161600707) (lf 53332555817045)) (node (node (lf 119309428007061) (lf 141304224555201) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (lf 128106595147913) (lf 1585320401457348688)) (node (node (lf 8191210140627843104918) (lf 3227941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 128657222615126) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14966972619) (lf 1908841)) (node (node (lf 1324083581899038754) (lf 3244363) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732417495893935505438) (lf 117112082825364) (lf 8389533773))) (node (node (node (lf 10182981046451145187346) (lf 141303956185305) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228243495) (lf 3506557) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 105180088500219139439820828)) (node (node (lf 120407060603027) (lf 3260675) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 2031736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979623499) (lf 1153045214162190496)) (node (node (lf 106113677893785) (lf 3178801) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 132505178595533) (lf 7047028777)) (node (node (lf 89464347826474012186542088) (lf 3424599) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260897) (lf 999917878962176150) (lf 69826438324303))))) (node (node (node (node (node (lf 141841429446674) (lf 110621361578709332567638062) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402149) (lf 3440987) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568176) (lf 119311441764553)) (node (node (lf 117108525670547) (lf 140754200363192) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 3441023) (lf 11879702695) (lf 11879702695)) (lf 116561924391109) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 116560715481146) (lf 103915996995733) (lf 103915996995733)) (lf 12175328519692063703115) (lf 811043)) (node (node (lf 1008894837821505688) (lf 3195187) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (lf 132505178579145) (lf 136905372803303))) (node (node (node (lf 630829) (lf 140203773452495) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 3424613) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728441) (lf 123709622395033)) (node (node (lf 87421443301523) (lf 210015244632126) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 131951596797976) (lf 62126769446953) (lf 62126769446953)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 10537361557) (lf 3244303) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 128655746220096) (lf 66524279119913) (lf 66524279119913)) (lf 630859) (lf 6644342821)) (node (node (lf 11476983971) (lf 3277119) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 6107586579) (lf 7449960523))) (node (node (node (lf 3422724115) (lf 132507192074417) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 3309935) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 12765570287955624935450)) (node (node (lf 10330428896601853558792) (lf 141304358969585) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1080961229026328744) (lf 136350717116456) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 57729796874309) (lf 9371954918371161194702)) (node (node (lf 6375858207) (lf 3490073) (lf 6375858207) (lf 6375858207)) (node (lf 136901614182553) (lf 119860995244116) (lf 136901614182553) (lf 136901614182553)) (lf 5302214727) (lf 128108608643239)) (node (node (lf 99517145063587) (lf 3211591) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 1531274456545771588) (lf 8389533803))) (node (node (node (lf 7748434236364146507923) (lf 203416228479026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 3449251) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 68725718605909)) (node (node (lf 7969822190145161576584) (lf 9482770506747171700960) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 837768498751226002) (lf 139650057355316) (lf 837768498751226002) (lf 837768498751226002)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 35736342732825) (lf 3375401) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (lf 8781650092566125297862) (lf 66528037642343)) (node (node (lf 127005338427555) (lf 3342673) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 1540282755446358086) (lf 1957999)))) (node (node (node (node (lf 13020446866) (lf 132507192090831) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160359) (lf 3342685) (lf 128105521160359) (lf 128105521160359)) (lf 11806208974138999439392) (lf 136904298930391)) (node (node (lf 117110136316053) (lf 2072701) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 92369177608216) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 126456320278586) (lf 101716973625493) (lf 101716973625493)) (lf 129206375243971) (lf 7181459523)) (node (node (lf 1335331) (lf 3473717) (lf 1335331) (lf 1335331)) (node (lf 68723570860061) (lf 138554169589866) (lf 68723570860061) (lf 68723570860061)) (lf 1080978823360118984) (lf 136904835915945))) (node (node (node (lf 1679533) (lf 8855513644349823500462) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 3408231) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115288670369) (lf 8265118743802991411352)) (node (node (lf 86871620378770) (lf 141304358887615) (lf 86871620378770) (lf 86871620378770)) (node (lf 11216124835161333661736) (lf 98967321215016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 12684861589) (lf 3178773) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023577) (lf 139650862661696) (lf 66524816023577) (lf 66524816023577)) (lf 6241755205) (lf 1603338648525766692)) (node (node (lf 15235113123) (lf 3408193) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 14295916739) (lf 61030076801099))) (node (node (node (lf 5570224147) (lf 141303419314353) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 3457393) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 122610245001371)) (node (node (lf 101715094462613) (lf 141304358904001) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (lf 12101532530700077006856) (lf 9371954918370892693662)) (node (node (lf 14966595743) (lf 3277083) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120665752) (lf 131955623329876) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7449731143) (lf 127008828350631)) (node (node (lf 98967322140834) (lf 3408201) (lf 98967322140834) (lf 98967322140834)) (lf 35738356244527) (lf 1531274456545656852) (lf 876621))) (node (node (node (lf 46731190509587) (lf 15168323762) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 3187075) (lf 3288719403) (lf 3288719403)) (lf 5704818755) (lf 53332555767885)) (node (node (lf 50031738740763) (lf 9482770504547611443392) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 1736788) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443769540) (lf 141302345490593)) (node (node (lf 10625612834976808796184) (lf 3506473) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 53331750395977) (lf 66527500754985)) (node (node (lf 126455515504802) (lf 3391829) (lf 126455515504802) (lf 126455515504802)) (lf 864796144299262110) (lf 12617996332616565440534) (lf 69826572574823)))) (node (node (node (node (lf 145140366901257) (lf 132507192058031) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521225897) (lf 3408225) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 136903762043033)) (node (node (lf 954862087519248530) (lf 17181941948) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040583343) (lf 105563317338136) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 6241361947) (lf 3178765) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 138550948364346) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 15504007331)) (node (node (lf 2886000675) (lf 3359035) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311917) (lf 139654083887216) (lf 68723839311917) (lf 68723839311917)) (lf 5839167571) (lf 132506789159081))) (node (node (node (lf 148439304618014) (lf 1974385) (lf 148439304618014) (lf 148439304618014)) (node (lf 102815948431523) (lf 3391851) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 9150593986187708924056)) (node (node (lf 1253401) (lf 140754603065534) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 109962437656616) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177416278210) (lf 140202833862815)) (node (node (lf 2214846487) (lf 3326229) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 123158724870216) (lf 106115288703129) (lf 106115288703129)) (lf 13758980293) (lf 61029808136231)) (node (node (lf 2751766563) (lf 3522881) (lf 2751766563) (lf 2751766563)) (lf 139101174472885) (lf 14430134419) (lf 131407411765419))) (node (node (node (lf 10403094675) (lf 1153054011731804336) (lf 10403094675) (lf 10403094675)) (node (lf 401453) (lf 3424627) (lf 401453) (lf 401453)) (lf 14161584323) (lf 122060489179290)) (node (node (lf 88520954912905) (lf 141304224751809) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 117659824472116) (lf 3959840803) (lf 3959840803)) (lf 128107132035271) (lf 53332690051105)) (node (node (lf 12819095703) (lf 3359011) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115755) (lf 119861129461846) (lf 34638576115755) (lf 34638576115755)) (lf 14966989007) (lf 1044962122311188646)) (node (node (lf 56627600613411) (lf 3539273) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 972894631594852500) (lf 1024113))) (node (node (node (lf 46732801155093) (lf 25233924152) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 3416479) (lf 3154468903) (lf 3154468903)) (lf 11953868503918762827842) (lf 68725987057693)) (node (node (lf 102815008792731) (lf 3195139) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 1884262) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443769480) (lf 1153045214564909216)) (node (node (lf 106113677910169) (lf 3260715) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844155546) (lf 128657893703776) (lf 855787295844155546) (lf 855787295844155546)) (lf 12396716465226540220488) (lf 7584161833)) (node (node (lf 57727649128485) (lf 3539285) (lf 57727649128485) (lf 57727649128485)) (lf 1144019321196232862) (lf 122609976533143) (lf 69826572574767)))) (node (node (node (node (lf 13423018121) (lf 131407411994831) (lf 13423018121) (lf 13423018121)) (node (lf 8560118005452542083208) (lf 3514795) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 136903762026697)) (node (node (lf 47830836387863) (lf 17181941948) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 119856968712216) (lf 62126769446959) (lf 62126769446959)) (lf 12027736550504854511682) (lf 69825364451359)) (node (node (lf 4093878293) (lf 3293453) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542185) (lf 117660629778496) (lf 35737953542185) (lf 35737953542185)) (lf 1053962173398212802) (lf 860259)) (node (node (lf 87650737709102135901454371) (lf 3178813) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714830349899919622172) (lf 6107619411) (lf 1080992019110232232))) (node (node (node (lf 13825851550) (lf 7583965233) (lf 13825851550) (lf 13825851550)) (node (lf 129204361715875) (lf 3309933) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 51133398278171)) (node (node (lf 18143619768329) (lf 141304359002361) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 123156577386536) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 140202699612367)) (node (node (lf 4228112411) (lf 3277079) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 136352864600136) (lf 136901614280857) (lf 136901614280857)) (lf 5436465227) (lf 13208337187768711561254)) (node (node (lf 3557105701) (lf 3195205) (lf 3557105701) (lf 3557105701)) (lf 139100905971869) (lf 51132995625029) (lf 130857655943338))) (node (node (node (lf 12013723795) (lf 1153054011328954544) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 3252619) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 53332555817037)) (node (node (lf 6789122479188201341064) (lf 141303956250849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 128654940913716) (lf 12148170915) (lf 12148170915)) (lf 119311039013061) (lf 1585320401457348640)) (node (node (lf 1318945) (lf 3309861) (lf 1318945) (lf 1318945)) (node (lf 11584825526706189451290) (lf 131955757547606) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040714443) (lf 7584161895)) (node (node (lf 1324114368627269666) (lf 3260747) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11732696719620923834398) (lf 118761551593620) (lf 8389533741))) (node (node (node (lf 10182981059645553156114) (lf 141303956185273) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449468967) (lf 3539325) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 105181121531399715726917660)) (node (node (lf 120409073885339) (lf 3293443) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 2064508) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 1859683)) (node (node (lf 123705863938201) (lf 3211569) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 139653010145376) (lf 35738222026805) (lf 35738222026805)) (lf 123709085573321) (lf 66528037642313)) (node (node (lf 89464347826477860678582280) (lf 3473751) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356228129) (lf 972895731106496662) (lf 69826438324271))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29aa6e6ca7d1b9732742e44dc9872a224a6e3c07705f1338e2d98ce29b8b00dc402892b1422291a114c2290456191432180ed01e2140427e8bd693b329bc4ec43c588aa14dc24243c3878a00ac1e14dc391b622526e0c7010e062e144058b8c9b7f017c0574ca1877632826dec8171b77079c3aa4d7f896635fa6dcc00d096236de3a98757102e07a26d6cdad0eea1ddc55b4db5902e21726d9c75f16b536c61928daf8026032a6d6cb3d0efa2b126d5cda916721df45604da98ec61d9455b4da78bfa13543014da59032160442e4da38682060c0734da18c4e1bea6cfc3b70629367625487529b37209c01f4cc58c1633126ccc81310a9365e35786f2986f205c61b4d958f121d526c9c2c30869364619188769b1f309c4394d8d90be0a2c42a4905920a285c36f4d8b94c621ca6c4c1c71b0f078410f4d85950e360e68388729b0329444e94d7f902a1d4a6bec6850dbd35ee6478a629af327d4485c875121629aa6bbc33f111135d619f88869ae732145394d71901a30c26b7c39518f935b63478d311ad731b42f34d6994ce27f26b3cc130bcd359654189f89ac7241c36e4d61806e0f744948a45134d357e38487671abb124c39c4d5b927229bc4a84d1b8a86346a6acc33519dd32de19a8cb69aaf0b741d0831294270cd41618432925b284c481c037120624b26aac38b06b5354e2b986e29aa328b454189cc9a9f21ac3de4d158b663452691cd230b9d35364f78a77142d352e43285ca9a93114c25b4d47900222926a2c3ad1139350e083837a92d7299c4b54d41977e224a69fcc99189934f634988aa977f2efc4c64d3b977e27c269cc7ef1a6f1c0439c4d358e021cfa699c7010fde1d7c39d4d318d1e22a2697c6c31a5b209c45a4d2b89561d4a694c8a51a4f321450a4d25852600fa691c9f10dca241e4838a18980b30145404d218f0e221268fc98b135d347634986e31a3715144524d19867222224c5ca771315345e3b688789a2b1a9c2fe4d138b161e5c42f4d11939e289653b8a24928f287c4a34d0f976a1fbc6444d0d9a0621d2685c79311091d0e3fc87429a1311fc2ea4d07920e2992682c97d129329bc4a44d0394ca299c4d84d01907a103267fc799191933f60ad83f499f722a42a888a699f300dc07a8925129729c44a54cf799e2262267ac5e70a9e2292679c7f5114933c64878a81115133be161843a99db20642c1885a99d7236444a4ce98b2e172a4b6c38511252426484896c99cf230c44a4ce59026215a671c6b90a2e196a670c3a7112d337e23e85d499bb1e3c66dc343110d336640988b699af334c43b4cd590f2334e4498cd194c629d653b8a74999f241453a8892999b183c4718884999718244454cc98d0622a2663c339110d33162d585fe99870f945e54cc18d1222a265fc5ab0c0a32f635885fc99771af43014cb9875a225a65bc2c3087932d62d686549967329c17b4cb186fe0d62657c8d7112d264e4868992995b183c62b4cab87622272654c81b007d329665289ee994f262c652c9051947298c43b4ca1877200c264fc87914c629dc4c582fa993b242c4fa4c9b91ae222264cc5cb145328a452889f2992f0bec64ac9f51927287c4c84c91939e323e53b89ee991b0cf44454c8b982e263a644c8a7190f2984642ca831501320e39c8c81989e298263fc6bb0c0531f6330889298f7124439c4c798c36221263bca81121e298443b496394be258a63ac359132f243c4cb4c73918a2252638c4ab18b5275648589d498df125c2f385510e7131b64fe8a67150d31ae19c8c6991c2221a633c4ab0ead319649389c994be2722631c70910cd318624984ca98bf167c34b84970bcd3176244873898b716ac30385fe98b321e4612cc251315315e46f888498ab23141db889698a7253c4bbca4512ed3146168838b05ed313e5418a2c989b11cc3974c4b919231263148888988f0c64622c3b518870ecc0184c418b5618242fe4c3f8ac630ca61ec8290ac600fa61dc2430f8530e60f1878f0ead30de40a803e986b202c3e14c33852e00fa618c8c7116930be38187b2985b21b41b4865498570fb41f5803e9853206446088b4984f2894612ca7714c528ce5288a329847300432d4c2180d2172260fc3ed0d8a22f260ec18d02b9304648b8c109837041c32a4c1987c60dd260bc9091451305623985c6982730144fc4c118fb600a2607c6c1181b1afc01f4c0b8e2621ba604c8f7000d301e03885c8980b243c4f64c03921e27e42f34bd5800e07045ea4c018b762ffe2dc800e97fb0ec45fdc3af00612fe61718bf785ca003a5fac6150bfd2fce288803097e320945f7c823007d2fb64928beb80522fa647c891897cf079414c4be5852a00fa5f1c7c516ed23ce479800697c31c6428c87c097bf1c645eec71b001d2f6e0388bd980f22f5e0038bd5805223cc537891697a32f444914bd393b22f4653789e2979f0ebc44e4bcd8a2e1afc3294bcb85ba0e841ba4bc9895617e25e3c473166d2f1628984649787001c01b88f714e224925e0c925006d2efe4838a78977b294c5418a609777116422a87ba977316d42db800e976f078c3ab4bb58ece21d25d9c77310e92ec60e38316975f023c2ed4bad95f62bdc5d5c76710e52ea61918aea974f2bac5d2c32d15612e8e575832315992e865d08b850ebe2e4a5d0c7610ee62e0a5cfc1270061) (ReplayFast.packedGroup 6 0x248c01b4fb38a161eea7d8c6771f5f0e6c4494fad8d2a22a27d5c07307360be27d4c12105f13e9e5fc810106e93e962ad87ba923f00a4508891e9f471a647d0c59f0bcd3e7e4368374820304040074f9d8cc22d1a7cdc6f110bd3e660a7843a9f2f29d44fd4f9588b61eea7c9c7c716a53e46161879710ad3e3e48988f791ee001a7c6c2a917d300a45f4897e9a9f353c1b949c194be27027c5c24106e53e2603482f8937f29c44df4f878f3218ac4464f858f32221a7c1c057024e025a7c0c1a303a13dfe00d80de9efb06a40d383729ef7006c31580e69ef306cc0ea821a9eef18ac4454f758fce22f27b9c7cd16993dc62c286f49edf34542fe85b702153db62c3885e9ed71fe44524f698aee2f465e880369ecf1a247324f6584860dca7b1c4a30bfd3d8625185f89ebf1aec45e4f5d8b6621ba7a9c4891ea53d6e0a48125030d3d660bd810502b93d5e3e28b4c9eab119c7a9c56909e13d4616188569e9f1e644454f4d969e1f5c5a94f4b8a2a11927a4c59f168d3d1e472858b10b93d162c388589e872a1c4524f418e261ef279fc28d0f7939560328e549e7b00dc491897c938b29bc4e24f3b8fae2d3a79cc8a71e6f0f4c57543f382ae056c62043f187e600e41f84f358eda124c4398e2f0bd93b0e53c8a190cee3b0c4494f338d4622a2798c8631d82229a797c4b50aaa158c42c4f2d8cba3cae3448a649e531a3437185410bcd3c9e016802f07813c963b0887519021cfa791c317062604bc04a4f2196220e145934f1f8f2a386a78eca5510cd3c6e26086dc9e33221c78bc33d15993c562398aec9923171c64884ca9a2334442654f1382a61952788c5f31e1f34943ac4f0d9dde3c2e40d8f0987d622da783c2b910362172782c59918293c0e3098d0a9e031b1401f4eff91720fa401f4efd84ce0f0277dc3ef1df30a2442b4ef78512216a77ac2d115d13bce2d586090bb13bc61f3803e9ddf00fc61586c511713bb60ab86029dd7195432b84610a393ba638087031701248e53789229dcf115428e49ef90ce27bc2f34ee5917a22d41f288f0948729bc5214de3806e028c4948a45127d27e66f189f89dc70b4417b4ee18b8e28a43974edf8ebe11cc2648c910b8d3b7605c8e189db722fc45a4ed9918e221276bc2430f813b5640588589da734ec2e349f194ce27c2768c5190f753b3e40e88b4944f299c513494594ce2512760cec115113b3646588889d9723846904ec991c23462763c7b90cb5394e38087651ca5274653389d09ceb181c73a4e2589123892762c8430f753b0e08d86de990738243808c829d8328cc39c4ebf8f720dea75ec06302113aee00584b1015e180a712ce250f753ae61a084329d6f0f342064eb58ae63ace0b686e49d63230440988b49d5f124c756c5e70e723aae51989fe9d53321c4524ea79d3222a2752c2e710dd3a8e3af8d391c8e22a2750ce4711493a7e0f187549d3b25b4668887493a729444e984ca9d371f9c4534e99990e21d274bca891082293e5288a4e9d2b124c749c57309913a463bf8e8f90e63a366bd85c69d170b844374c938b5617e24fac9f519260be2744c3d3114d3a1e53188789d0b29dc112899906b13a0e6b588a49d030dfc16882f8924f249c01b4e7f892617aa73ecc8310e539ee66888729cf3236c42d4d279a4e1b7a73bc16d0dbe241c43d4a1d943e287273ac5ab179139ce43685190cb60dc45f04d6390d61eea4fec5731ac627f2738c38b11252a066b28a1494972a045418a4a9cdf20cc3dd4e6d85ba0dd2735c08f01d139a66b988929ccf1fbc3b38e659b0a2292731c6df1cc3224c72fca75142d39763f487090e71396e1e688b69cb3022418c43fd87fa1b7a72bc34b011e0d3a72ace3d10dd394e0df872e98cb319401b4e518efe392448388729c9f12ac3c6861309ed3936309888a9c9701dc17d4e498ae61b72723ca871463299c5184c8b837e0bdc6458c4c9c8b2a2c64e85c69c8701dc652cca50b91390638987ba9c7f0cbc43b4c038912300a71ec00900161c724f7c9fb14ee2952482c90513dd38ee2cb8493182711cc2f38c130b8d38e622f845909e52996197816d10ee1b7c483c90714c938de1be88929acf359c70c4e35837e0bfa719c2a703fd243e4fc890f142a1b7a718c16d0dbd38b61988e2c9c5f35945304e2d8f0a21e2485c90b140138ae2cb85c69c531a1436e4e27834a21ba712c7e70e71388e3f588a49c4316ec0844e1f8fce22d26c7c7791b1e313270ec37d1139386e19e88869c33165c2e44e1782c61b8a5dec867177a21e270ac3d31981384e4608894936f2a34204890d921a26da708c4931c1f1fe439c4e0d8d1e2292705c16d00260cac0654e098ec221ca703c4930e7d38163ae88729c071fe439d4e018ef621ca6ffc46b0916132a6fec5a111e537ee46c889e9bf3236c44f4df788ce17726fac6731be7166c2ce8bd69be31e1c46988869bdf0df41894ded917e22526f5c7e710b137a60b3807301893026003896111ef29c447b48f991f211bc6044de782d62fb65f680369bcb1ecc2938502945b28b46f1c90f14c221ca6f0c07305f133a603b8ce89bbf0c8c168837f05ed37763c88752922f245c0144ddb8d061be26ecc3950646335a6ebccd110ed37562cb8dd380ee17226e8c32910ed23d616a88f391ea23ca6e7c4930bcd372e43980771b96)) (q (ReplayFast.packedGroup 6 0x157477350f9a1e60d6a87bc665208143d64058752a1e7267454650f196ea1fbc5bc50ef8ce619bc5f550ed864e429e16890a6a1d70bec2e1c8610b861cba874c65f17d5439e32e859905a20c9403b8dd313da27dc4dc89930c8a0d4c17c4cf7864a325e03b8c971ba5001e6e986450c8603b407880ef089e33dc381870711ee001c4a989e102de1b8429190e58a7e1412871c59b0b3a23ca870c66f2161414e30b9052a1bf0d1454950dd8b32197460a50db8b322bba86cc077151d435e2d388faa1ab0f4c1968ea6a1a71cbc5e0853117d5434603485d8a19f1f940148a40a19b110424f50cb8c122212864c16d0191431e3c990c58f8a2e5a861c68915e5430638790bf8b4a27aa85ec16f0dc942ee0ec81d7178542e61bf82f8a16f182c2ea4ea99d5221d285ac65f216142ce4398afca16315bc36e50af9cea31c4695856502b21b32856cac7211a2e4a855c2a7080d42a6650889ea14f0e1c0dd82f6a14b08040ff819103bd428e1538a10a1432bcc84fc68915e942765c585731675426e28289d9122d42666a685c6a12f287436e47ab8f56190a694c7ef1a52392284ac077212719742e450919a623f64847c90d15194236153831f080d422e1a2888ca1130be41ad8fd9081204440228135210f03d403e89331299421654288a4a107158c25a50818ad21f9c42a507f8b3e2bca83ec5550b1941ee5e087cf17d541e61ed83d917d941de1938876a0eb29146128d90a0e702e436f507191fa24d2837c787110d41b60788bd6a0d70c7417c506989f61f02833c8a9160141963119052a0c724cc48d5061912a2bfa82fc78d1109417649e80a2a0b71c043818b0f103a2c4282cc68515e5415e4c48a44a0ab0b444f55053868a2222828c7c5172940ce81980f2a08b1c043839044a09f0f646f1504d93d62a126adc13701da03c40b78d5b0145412e0b7904992022552823c16f0a0a277c4aa50458a8e126c00389caa08719bc820c4750b8d40fe47d89dca07b2b643428ad6a0772d1c3428b44a073197470c503792a205ba81ac5990cba1b7436f8d1b123a25540b78111023219142e489f1140d33de1e98cf7148940ce4a58bc0a0631b742b48854a05f167c2f4502d8dbe34743378beca05740ac1968323155d40ae55a832715a140a65438d0710ee409e5588327159929161bf8a44a04b40948138b670d322d62813c6890d1e2d5a812cb7f16ca1a145b95023846a1efa810cb7b0cc22dba780c6c31e01407e2ab856109ed40765bd8b9315521b7c36e816902c6406e2b8856d17d9406626f84e510b10ed604883b50629405e5588331152540563e68af8a027055408550118662004c1004187829e061a807c291052a06c2806c1e70eb5402e3e68b8ca013090c3de50078aba1eea802c7890ea5400e3bd8e76a00315842ae84649fff05640594ffd8aae164a7fdc5610979380e3848e029ff32ba47fbcf3711513fd657d8e2315f13fce0aa81089fe31f345c84fef8fae1f345c54fed8d8e1594366803902b220cc3a485fe9fd715944198fe980721b3a7f3c71b0d970b7c43746c78d9600ec3634fe58b5e1c644374fe382b202d27f0c7150ea53c7616f886f034a0c4a75dc31506360b7c0e64db995620cac5494d39851a00fa541ca5d159929de17085b110dd29c612f87bc94b700241708a5a94df1d543ad84db0f45299e016810894bf1e0443a4a5d837e314252dc08914b30c5c18a82690399295e2d685190a2212042ea4a538c3e29463c6888a948b0b4418f8a3b837e0bda50fc51908c928460b6832b081d282638a8db8940b237444a4a038b6a3aea4d5c75f1a7100a64d58028800f26ac00349419356250249bc9ab126d00de508803691ff284447f491d948a2472480ca45120123f652288fc93bf29144ef48fb94be23ea4aeca5f12b924f652f893c9267297c499491594be245216dca7105b528065388a3a93b729c44ed497394e225ca498ca711261255e5378956925329bc49449a594de26924b8ca6f12e124e65378938930b299c4c249eb94ee3c72495ca77125527a653b8a04933329dc4cc497b950625ea490ca83124126e65418a02933b26e44ce49bd943e28224ddca1f14011146528845085072944141419f94a2067a433ca5d10cd261e52d8866930b295c433497b94a6219a4acca5910cd16a64f585a892af27a42d44451937a1142495c9bb08a10b6e4c382da9253261416d428392f60a0a0cfc959033d24864ab819e806f24ac01b491d925200da014c9210051246e48d80289203247401440079202001a47fc8ff000d23f647e800691f723ec0034c3b8e3630ea645c77d191539560318e549e4b1c047924de9864237a26afc7e91abd1d0e38487429f0f0d1c7c34f7b868e3dea6dec7171b7930d63898c3498731c5c61c4f8184c23e027efc8d719c13f7619c8d569dcf14dc7734fdb838e072c1234fd982da0c842044fd7805e0f2a7eac01b01cd3f4e28b86529fa315ec2784fcf89661d6a631c6f90de6060c3194a5594ee29546314fcd8a2e1eea7e5c5650aae21727e4c8570ab2217a7e3c5170e26207c3dd4fc588a61d5a7e1cd0710ed3f0600d80e89f7f0bdc4c6ca67131928de53b8a36924b049421b49199f621ff401b892514e224643ea87d300513ef60aa83749f77167c5a24fb980d603127dbc23b06e53ed609088929247) (ReplayFast.packedGroup 6 0x253209ec13d18eb0b441c59108929b18e4168838b18ea29e4539898d132e321417c835b1152011434a80f5129a24cc8ca807c98eb18e409ec2d1071639c433a8c7522ea22a45438a85151625144c68999143a3b8c17c835b06b22fac48b8901036a01148be89e512e224d40198035027a04d403e822f0f8e1b8c06480130aed466648b89011236252449a804b00fa03d417e813d036a17b42f4844b11f544267d88a7914e626344cb9108a32f3ec45df8faaa32b1a4c34a82d1071645d453c8a73131a265c64282f906b60d64453806b19f145d6349869505a20e2c738867518ea2fac5e09175114e2a1c542898d133245f41ad4c7585a231d2831d06300f9464e5a88327232321dc168838b14c6298453a898b133232147388fb106b622a433a869522f944be8978ab0a2cb29f450e86dea16319d48584fb987a60f641ed82d10716459443b8a6314c229ac53a898b133232144a38e711f623b8c17c867504b601ac7dc8901122e22944a78971123203d41af81b9045d45961c5887714c629845358a751316321450e8e711f623b8c33a825b231944be3879061225e459457783251e6e4194549518f8086168c2f4518d97d645dc5e0518b8ff22e128b2d0610e1e4594897518983760bf28b9c56b0dc544be8969173225d46161ec83db05a20e2c3499184a30f18243118a9ca2ef1a4c8948d1b0cea412c371514d8f5a08ba897c639133629e4543912f1322251c8bb8e710cea0e2c7d886391f7222943f383d907b624648a6853d1a8e1fd45778af915f62bdc38987871a421eec42a861f0a2216328a6c3d907b646245e04fb987b20f6c16886930d1e1b5c48e8bc1129e24fc5f5825306be03d48a68fb8a2ef29e473886751f62266c1e983d907b6461c8bb91899ce219d47d887e317d5461e1ec83db05a20e2c341869317822bbc5f5825306be03ac65a512f94f2460a896d12f14f2341c896518597822fac3e99106a25f45cc31c912f23072a1c4cd8e710cea3ec41ec83db05a20e2c77190a722fa06d45f5891f06be2f044bc8693045e2464452518187a60f641ed91808097168c02585e8a30321dc531898b214e2fac5e0869322ed45fe0ef81faa2fb0b4485382f9120201148bdc94f01e916a600080050b5145de5438a1912a645dc5e05179994e43b28bbcd1b02de1b8a387c70f160145be09c86de8e1f4184387916f15e945d6168838b04f60d644cd9173931a29723d8c2d114f229cc4c68985132e0d6c1ac819d0f6208bc01181bb01ea01c417e4c75a14e094c63a8988a2e30c9c62c516f8ce239c45398c8511521a4c34a88a707160b444cb835904f60d6c53c898d13e218e4603891d1782253c07a807905fa17240c9914ea2db01e417e516b85a2443417c807101e9413e17e85c9036a453a603c59d180d1c3e830870f209e2bd24acca3312b133d63508cf4a2d3153c2f351678d4235ac6a3504f95623cdc23683250ce239c41c58a9314e6321453e8a1d225229e46b4898d05a206fc17e807122ce1a3c2cb904f0bd1459e8298af08e1f2ac41ec83db0c72459c5bd832710ee0c9c168838b14c6298453a898b133239c48768ee3221a0be429981b500e2170448b891b11f625ec4a489710e1e03d4117835ea2cf11b48b2c32715f9458e36f88a50dba057c2a284370876248c13389510792043c0b7446d8ce239c453e8a1d14e6321453c898d13e20f641ed82d107163b8c88690a705f206d4038846d22531a4c894446d924611b45e05161a0361b728afcae10fde2b728aecadf0fd62b82037c923178243bc8a78ca50b8e11d4237891700de23da8adc7891a5545664918bc121de45648a78ca4a2b301d4036846d922e11b447b515793b62f028aac7070e0a23da8a9c68f222545468778dd3229f166c2ce88f6a29b012c0524db19322251c64e898f1b02305c03b801308e644ec6d886db099d452e0d38244a09f0f6c8275149837e377a8a3c37f223145162cb8b64a28727d470c51418c2a12ac2ff513f88e6172a895c71318cd40b6895816f205907e6168887714c6262c17d807700e2429c8868a6b143a29846428a691212266445388a90d2a1a4c89f913112462f04488895112fa245c4a590ef02de03d437283610ade15c40cb8017055a07e289fc27504f609fc0fc836103f603d43c2894d122a005a89ec0eb0ca944ee239877d0b8e2184626513984ea09fc0fd513784f62fb2898c87714c6323c8985135888e27aa899c89b0caa0df4075835aa263248c4938bc1122e43bc23688fb0b3a01c4652446d8b3611b42e3512f932629b4896c87715f944ae4a88953124643bc894cd1b0db9449e309905ea24b32147fc51238fde2c92890c0f518a608ba88fcb270fd62ca288ec70316b9446e30984f892ef25344a78977045e23ec2cd870f1309446603b8fd91a3e0be288bc00f222b1c6c11c87bca227165c2f4511186fe0594204510f8b2e2612886c2d10712442e03c82f8a2130be4089835aa20f252c4b9822f06be011407a51058026133a87eca6314da262c4cc890d21f9434e0df87011006434a83dc7ff20f5440e0b786e0a1fb0b441e9837f21f944063e28b9298b306fc3bd8c591dc54226546890d150a2664543898d05a20f4c1bf9088a1ff044c67cc27b19f143f617c835b080e3f64204804502220a7403e8933124d421e0229086a1f7))) (q (q (ReplayFast.packedGroup 6 0x22a24a8c951123a33e44aa91bc837706ec57e438985a20dfc7ec835b133226ba0ddcaff07120ca443b8a63131629a452789990d1e1a2434181bb05a21c3c8668abd157640b465a860701d62adc67b86930d2a0f641e988a3006e2ad44c188db158a15cc3bf884104ae0aa2866c389065221dc531898b1bc229a46c0868f0d261a543448683037616f4387917921d2229c8a4902521fa2c8446d8b6d0f021fbc3fb901b16d2249c73a89c9166a004c26690cd099d45264cc868305a232d40758cf6a1d345e4194887714c6262c5348d810d121c3c57983291bc20b4481683d30d1e1a4c8748b1f23622fac29082a2a1d30f6434986950c0e390c3c091b120362fac298910515d940d657588db15f540b62d685d900d23ea670e82f8871306ec57f83890d122bcc558832720ee298c4c58cf9133245e43418cb501d61a4c168914919ed390e57d88db1e6d33e61688fa887131a243878af315fe16b43418cb50ca603ac558832720ee298c4c58a6b143a26648bc86930d2a16f416890fd071233de70e835a87131a4c34a83d9123a255457582d111b62bec8da838905f201a441cc5dd0a6e0a8e650889c837706ec57a41f985a20be41ad835900e2050467c41bb85a21c3c0dd81f9115222941ed83d907a620e45648abd158e2ae455a85990cba236c5628e230fea46c44ed82a30652390a41cc8a907a60f641ed88a510720c9467b8b5316a22d1c58e8dd111b645e45318a6b169e262c50e87f51bc246c45f5901b0cbe1b7267bc8a921ce47045b7483991520f4c452883916a62d445a38b1d064e236c5a787810fea21d48d88a6314d6262c50e90ed12a2198c874495191520f641ed88a50fea24744aa83d305a246f48d1838905f120e645488390cba19cc3378b6f064e41dc6839180907322a41e983d907b6229416891b917322dbc59588db1726388c3fa91b1088f276c151c599206a286450b89f1130a27a42e38643088e149428241f98d121a543498abd16e22d1c5b791c122f241dc8db81f914d60f641e991b1143a247459090ef12aa236c0b78b6d20361b920ddc70f12a233dc55888a907a60f641ed88a5205a0c940dd8b5316a22c746e8917911b6298c5a7898b0fea378485e8bc083770c9445483d307b20f6c452863905a219cc8e08b991656236c5c98e230fea1fbc5c68bc1124e2e144a590ef12c61c4c1c381bb0546429c4c789891212265c8dd835f01ea20e4000917ea3771f9c8dd502d91520f4c1ec83db114a0b448168b5316a22c7419388db169e1e043fa8875123a298c53589551316287487691bd1f530e247d451bd82de406c371502d8ce62bf445483d307b20f6c8bc902c99ef33dc5585161a1de2f028a4d1b1217b14cc5f54cf799ee2bba80ec973045d33de31c8afd0d2645e487791b103f1254631c870f12a22bf45588aef19ee46e24a8cab112a22bbc8e08afc92a32bbc31c8afd236e25440fcd07714c6262c8a481f892a30c9c83b8a6b143a341c349869507b20f4c79b8aff11b6248c8c08afb12a215c485e4cf791520f4c1ec83db064a33dc5a98b51163a37448bc88db14c629ac5a7898b143a37848b04cf7864a22a41e983d907b6229416891bd17322cac46d8b930fea46c44a5901d070e06ec8538cf7131216748a78997044e0d7c01180f4a03b0c9403b80b7203a28644f8898d22a2470e0da82faa37b37448de8a6b143a44a26f0c2d1071237828a3c2d1228d470603b832505a23744531898b037e0bea8dfc945143146f603b832505a237448bc8a63191e262c17d81b522b146ee11287bca37322a41e983d907b645e48db902da0ee29ac50e902c83f30c9c0df81f8a36f0c9c43b8c25221945e61939178a36b406c85e51b3871a094c1ac51b187b60f645e051af8ad6123c26651ad87a6411a8d5c33110ed1c3e3878acca353021c09851a791520f641ed88930dba44a41c6852d17d9466e1ac835d05b203d28bac5350b19411e1c287af82da1022387cb0115621c3c83087af208e2bd28b1ca751ce1411e8d08af28f5f2bd48ba8325063e0c9c18e870f20c21ebc8cd8af30cc239c453e8a1d14e632141ec83db079a223c1a891631e6d1ebe1ec83db079a0d444478f9d1ce229e45398a7d1372321450e8af30d1222943d7916316391ebe34489f107b60b442cc89850c8619142a587af089e03b42e386df0dba14a48234f9d8ce23e728bacab122ea2bd28c1c38b18b22dea8bac70f20c2460c63a91a114ba26244c98c8514fe45d44545183a306264c53f8e71234b1984579518387a60f641ed82d107163b8c85382f9036a2bcc33086891ce229cc53e89b9190a28748c18e7114fa28745398c85234744a436f90379246046481b5183a32e01ac2914fc38b56176a291c68922521b745e08beb11ee148c2d286429baf2dbc6eb8ca71f86460a8d0c6610d1239c46b988a8a33f2d2c3f78b4e88db11b45a38b51233319848becdd71ce11c3e3878b00a25f1c043b2872e941b04fc8be470f8e1e2bd233ec67d12022832884cca705f11c3e3879061225e4424558513785a2298c530898b133232147718359114e096c89b510985a20e2c5779109063a0c9c192919b11522a1c542898d1ad226641ad835914ea18e4168838b1ce23ec433a825315fa4664444519d836200e40f65199a332461a8cdc68f15fa461c444510998ea) (ReplayFast.packedGroup 6 0x47465928e75163d473e5c9832716520dfc62c4bc98c1a2f22856cb2b06fe42b28e6c73910c2179a8e3c787111546f619591ac8fbb1f7c8da87dd122d46d633b91a3871e224a8d0ca191d8642c448b4edd9ad227c476e9112a32f09d413f81fea32b0cac8c9c16d0819464638681d70e75461e2ea918588aa45f629b8480a2ef1f6c5f5427b84f62b328b6d1651ce1453624984c8a20f245448d508982da01f2827d193099140762cc85c68917122c8e44dd782d6048436f4bbf80d21772506c7c517211ec62d586070ba91c3e30585d88a4716b42ec427b800e2c020cec19d229906ee4c682f8800f001c57a413d99f6229c0da814104f62f043f5901c800f2ac4003838b03760b44387813d0a46468457786711ce229cc4cb8c8506b622a467d88a702820b44539899706b209ec1ad8a79131a00dc48e8bc112f2253c3d8859d229e03d40da916c92ab2efc73845239e6e23842918a0d1c862bbc57d82d1071639c453c898d13e21a4c8d8904f0fbe39c41ed80790d260f6448e895514fa28741e991b498eb2efc17c4a0d85a20c948cb8689071628347388a7914e626344cb8c5105f2429c8c24a0d85a20c948cb86930cea19c48e38b4e8a47148c5068a7d143a29cc6428a79131a0f4c1ec83db18ea375c8d18e438ce22bba63aca0d14fa28745398c85114a0b441c58a79131a265c63a8e43211201e40df82fca1130f4c1ec83db22ee421e67b86de9c8722941e983d907b62d3c71187f5236224744b989551c86464441d86e098eb19dc33a867120f21fd45a74a0d87a60f641ed8e711f6219d43388b4f0fbe41e448087f512aa22945458a1d2379148e1ec83db07160b441929197141a29e45398a7d131a265c4dc8c85143a314417c90a7114a06d403b806b169e388c3fa91b120f2441c3358522941b0b44192919707b20e2c73886750ce219845a787c70fbe41e448f87f512f222945438a85131a26646288a0d230d04f6003838b05a216f48be90890d121a5479b9195239a31d409e8a7914e626344cb82f9210e0d6a8e6c31f15d5472e2d585ad204946561688325232e1a248ca50898b7a3cdc8d0908911513b0640084911d82351a8e4c5a10bcd46160da9184a38f1f7c83c51998cc239c28bec1bb0e1e45f400351939aca27328c8c02305a2046408882fd230f0d7c0da822ea2fb23848b5c7d715f5451e3f18916a26f0c848a3438981ca039c0958188800f2ac40dd870f0712001c57f51218c2e222a873c34514a141a60ea8d3292ef1224223c5970bcd08a63c68d2a800f0b4446b88d312ee08a400383d306fe0c7c1538407136226bc4d6898d1332321417c8ee3214e0d6c45488a719f6044c0da81410d121fdc3f591071781001e1688b1d16421a242cc865d088e2a1c5428a8b13e226144f48a1d000d111e32e868905a222a44528e2307b60f6487387f5088e2f02114c2d1169e2db459491370d12166432e83d306fe2a144f5899913d21bfc1ac82290c8608948348b8a92ef18e48908a87150a2a344cc890d12ee46245754a518c562942226c44d093525de4c682d1169e2ca41e9837f063e444420382f91dc60d6c1ac90a7053a01140da897722d5448631c82d115f63fdc34a8aeb07a60dfc18f82a7114e101c3fb87eb136226bc4c68999214e0be4771835b06b2011408981b522413ee63098bc887133ee41c48afea18726e450a43898b7a06ec38788d711a60e248618a87150a2a344c6890d22fa461c8c4c3d3211b0dfc846518791ae2baa8c1c701130945f64cc82d116da2ca41e9837f063e102420382f91dc60d6c1ac90a702d60a7402281b500fa24bc4b888f3218208ba861d17d07a6430c454517d8e1e06ec46b835116421a247fc513796da3854594501b87a622a21c4c70f0376235c1c48a8d121a46e45754389864a234c46b8f3705a222a44538cfb0d121a545908b6d06fe46e41c487f7136224744c6894f1bc20be403580f49f732bfc7dc8639037616f438788d720364224453501b8e1e06ec46b86390b7a0d443f3901b226e42268448aeaa26f16b44548d310d06461c3298cb50bb2175429b8455205a02340418b9f021200ec00791151dcd44b67f98658a0371c3c0dd88d715d618e42de9089071222a4075868319693ee60dd870f15fe235c79b4dd785a20e1c8c4494d9de640b465a446da036194a0ddcafd037611b455f8327230511b68138c77037611b44a691991579253631c8fb9115233ec34a887718ea0e2c5318a751ce219d489b446d8376375c4a6846d2342464a6ebc67122f911b6896846c929b06ec8e38689129a375c8c8494da25a31d42de912d1299471e454912d2332375a814c67300f238620ddc1bb20522bf28a4c663229147163818b8ca3831f145c650498dbe1b7409b816f0ae241228dcc3d3236f0dfc7ec5089863e42228c0c5731c92047437141bb83762bd28bfc71b10dd45e61128358a29303b432241bb95fa06ec57f51038026132a87ec7fd20f543a68168658837706ec558501b82aa1962721d01b220533de0b7891d12a92546371852b0dbd06ee0dd88a90e1e33dc72183270f0221d45318a6b131628748768950a19b13ec3dd4cf78e1e33dc1938dd114c6262c6f08a6b143a45e445288a90fea0f641ed901b236242f436e502d824e015c0494951914a1fd445483d307b20f6c4a84cf79c86)) (q (ReplayFast.packedGroup 6 0x47261528beca2a311048e4401980ee05b499c9321019645444898018a6af1a6445253558a6e146a93fc26324fd4d4e13382c8a4cf0cbc9335351825204229a7c26104894d362398e8ea69704ac21c53498e261d6a9a3c31506320cf40e653458d460f5c45553438d1e1b725eac47508de2f52955c27d25554d06380933d267e42ec5e081fb04ae2faa99fc1d922721cea99ec1bd036e2f5a99dc5970b9606fc99c846f05f60bfc16a928511f6097448d533983720b4c17d5337a50a097448b53238f264c8a6bdcd7b0b954cd62cb933380ee3262998c79511194cbe3ca8c5692ab2554628532d8e26208493b532b903a22da994c8c1116d4c9e009910525ba132a992c6991c4532663be8473193247a2991c62511094c861c881c105fd4c7e249931d8b3e1a142f3531b8d7a17f298cc09f0d36444a150c2a1037a07ea98bc765092611cc881530180264c0298ac69f115101ce1cd807305fd4c4e3508d46a623199c74751e9837e47a44318c4ca61f1fe4453530d8ad20a6c42c530b88d61c1439753098ad213ca983c58310a94c160b680c4a6071f9c3de5301891a132a97fc671255221946e952fd87aa4bee1eb8beca5f31a6445452f7918222e297ac59f0d0a17a2979c6711c554bc646b8886a5df194c2b287baa5db208c35f88bca5d704e409d88a8a5d322f442188b8a5cf29d44d752e585aa27aa971c17b0de94b7e13e92dea5c306640c882f6a5bf09c420352dd8a8215e296dc6e50a8615da96cc46917ad20fe41f840ea5af0eb418c52d58cce224a969c8d31a414b462cc86670b914b3e46f8d20a59b0a9c965c573108109561c882f704aa101a964c6711ce14b1e40688f09f87182c7e152c58ce23722961c78b0ea9441e8838014a583153439c52bf84821f0a95ec29707e94aee12083eb06f54ae61ca8406a2170e4c88552b790ee340e6818408a56b1a8424785e6a5671fac45352b1829602d2957c78f11154ab64548cfb0d494aae47b921aa5530e5403b867105f2263453c8dc8a54f1e541a44db180ee36c2952c8e10f2622328f4c1bf0efa47a2951d14f17814a860f48754a53f07a43ad529d8ffa248a94dc04501e54a6671785ea8e57261c43389eb193a264c53185cb05f61cac43c52978b5a177294ac689115219141e680eb06e9364e46d8d92a52738dc1ba4c958b3232528b7c69122dd268648089a107394a463608652992b01dc64a528f92f62982946c3e5074e0dca945c3a106e544461e89110a5130f6c7d64d3d8fea34f2943d2850812047408c8e18a50b048c08f8e18a507387420352818372453a93fc36704893a0e3508e82a4fb079415b8298a4f71aac45c489991ba226293cc1c107220bda93bc2410f7949d62e282faa4e7202c8ad5271991e27ac39185c6a4df0bec39685cea4db060c21d526b82b605541bb52698136057c06f526782da10244d88d071c7d34664718d1892b7438c4ad81c2a4cb1c1438388f29b6306fc6d882faa3d311cc62682fb10c247a24fac9f50b9d498e1a38888a4c31f8c382870717ad497e37c887d0de939762498e5ca4bb05b44828dd4a4b700f41f752598eaa1d6c92bc78d0969495639f9253813e42ea928c079249f11d42378bd6a49b25ec539524b82be1b7a924c8d71129491e2ae8658a48b054c1f7524381be49060a78188a47f1a3c7fc50a78c0a429a91ec33f2477023c18a4eab9d561cfa6a8cd51099948e624a8497178548de1de83bf006148d61d88030a12b166484a523388a612f2918c37504c60dea13bc1490de908b613b8197045948be1538781108148b643182f694af16b4291902d14ae1962915c14f030914962928476a4531c1c169898497ab06e45ea50f58e2643d2913c70705a627aa912cbeb243532561c5866705f232542e45223866e355a910c151015d487e38a921d8e2e003a90dc54d028e2f0290cc06b05aa0be2621c3b51885485e3bd8874a42b11fc3d851718c4e186454d4c5998b20e2c8b852138d3a351a8b8d17115f948464058754a41f160c6cb520d8bfe15846a44c59827a09ec62c8aff11be2252900c69d1149316609e827b15fa4804193837d18b1482e2c486fca4131664322520780aa024a902c5890061480e160885aa40337ec57f51ff84a20d628fec0771ba2309661282f884a3064c128822e9d071fd42478e82a3f71dcc43951f98efe21ca8fbc1170cf947d63e38b8c827b45ac09e51f381e203b403e413d827a2ac28f2cc9d130d47560c186f69b8f0c846e34a5f8b2e2ae209eca5f05a209ec8ea91e523e22e5459683d306fe0c7c09e51f191aa22528f7c4d308a612028f5c7c516b944fe2cb892d80ee44fa352c92d0d4947568f591d4a3db116c2ad84b4a3ab2bec575831f23a947ae52f827b23cb479457f51e9992a172a8f3c493166147964718894a3c71f1457c51e1914a388c3f78b8094bf297c55851d38d661abc01f413d827a474a8efc3d923b71fdc45351cf94c232147fa50a78b56176252fd1db215a473c8538f3714bd07f610081fd04e20ab28edd1db15fd477635386f6a3b7281413d51d98aea475e01489e6a3ab0f4c8e9908f1151297e4c9898b14da26bc52f50ad864e0c7c59550a7a39e3cdc8538a6d121a474c5754a5f94be42b2853ca5f148a2caa09ec9b1135e26b44c68999190a429c771835b027a0d628e9c37f2155) (ReplayFast.packedGroup 6 0x38ec2cb8a87150a2a2c4f88d6914ea28747158e190bce224c9a18475023e125ca6fc7e323ad53761a38fc0a9b72154a6cc55322e9535e053800ea9ab05ec01f54d38b1e1bcaa68c27b159d533e42b94cd84be0b12a65c6ed10b5532602880f29dbb3b7436f54c783c6087aa62c60f0bf1530e3eb8ae4a983158469254bf833608ba2f7c6a31152050c2f754bd8d5200faa5dcd73203552e664289b91152229432182810a963712a5bc517296b146425a54b38b16189437954b18f9a2b7aa57c7d7165152b60df8ab295072a0c55854ab863e2ac2a54c15707dd529e3eb8b12a94b01740844e938eea11cc74954a38ec61d7c59e54a19f3a2d243338b66a93f27442644bd98b3606e45ec549d847a0dcaa4dc5530a6a1642a4cc3c50ca5525e05585fca92b05b44828dd2a60b01dc1909304a92704bc1e55491851e1ef2a47c6c3291b208c45a548b904a22da827c5970ebe124c2398573209e373aa44c4bd290f13d427b8539090952161448220a907119c27a54818fae2d7aa3fc01b044551f600d8220a8f7411454e53f78f9a1f5c5ae880d16bd31661748c58827b07c409e4db1864a36c291fc3f9247d47f619491fca5532284954400785d2001a801c32d200520b62d593f6905720ac01e882c98b307c462c413d914204f28f4c77d23d136c63be8db0a5530ba409e40079142001a6afc76d1abd32561688c949cef0cbc73b504586424aa2227c44f20894e262b29006a0231e148084e0f8e12383a72ec7691cb94d2640b9388a01b1c5c8064ed78e363b5a292c81d2691094e2218524833b094c0ce514b851a452aa0fc55b283d49fe0d6927ea69f068c9a7522180ba4882a3ccb810f8e2e0aa3bc46709dd51d63eb8b82a0a341445c74d9d9b3a00faa39c81d0f7944068808b8ca8e319c466a546f96a62e748a98b62a8db28045e051cd8d1e124c26491cd139951ae171886e9bcf05946f354698b5621baa33c6890cc21b72a32cc8f1c55518e03582fa9c471a3c71154618012024a8b0c7f322c133ce3498cf2a8bf1a4c6a3545d811e516e19d8316a8b30cd418954579de601546205455835207a2a29c8e1211551460d181cc98bb3174278544f8c421762a26c0690635512e047831898ff16cc63f54498012025aa23c33b0c42023c7e04f8f802a01c47c754458812103c13982aaa88720344678a4987ca22da404ca491011302660481dc9b2b204c6ca5441874e2272a1fc803287b229c13e9428a8771f8c8d054398016024aa1bce47115550d63be8013065605b415385730dc628644b589d104021cb488254338c46471aa18c4751d1d50be12b825d081d50b6299852d0dc945ce3499172a857244c00b54298e021ceaa13c1d303614bfe19092fea84b06840e65423865a485aa10c223044206840e8541f88b612daa0ec8d31129506e8778912a8330474204541784fe2f02a0ac59f0d32373aa09c107196950460048108a81f22a4a06c1430bd1502e2cb8e8ea8130e64a03c67b1125501633c84710b8d472614f91c8a80743343215401892649544e653ff87ea069c1bd53fd8b7221ba9fdc09f0d4617a28b4c55122d133d66b28c8519e9306e2dd8c1aa7f334ec96853f790da16dc04a8318a7eb1fac74453f38a32194a9f8c7d917ad4fbe8bb8bc0907f20fc3714d4b865247f403b8d4aa127166484953ed88be12da9f5c45f09794fa61db889ca7cf095c203483d907a4a0a9f2c87327c7309c3974d5f945a357a9f0c10706f14f7e499807aa7bb0e2c17c409981ba02627dac98b14ea0e6c7da82fe8f4f190c3d388a4a7b7020c31a51d7a3ae15da9ecc9e50aed4f5e5198a891c193abe2cb8eaea7ab0df417f53d3a5ce10229e8c16d1a4d4f3e22c8484a79b041c32c53cb9c8e229a9e4c45909014f1e2cf904d25f1470e16991c2a78b321467953c381ce03a402a80b4a783023c2ec53bf83c608729dec72f10c60bea9ddc4f7246613e29dcc03712ca07729dbc38515d14ed61d682dd06e545f65dd917ca7670b7418993b187520eac0184a49920629229d7c68f114a179c2a7849aa75b0fac41288bca75709041b982970f794ea60ad803ea74f041401f51db84e6476a9d2c78f191949566278d65239a179c2f6880110c216842d19254a39b313c6b291cca7470cf419f801ca7430074279539f8672437c6ea8acca73316ac9cc539d8b761af49cdc1030ca94e6630485d4a1af169486b539785ba48ea9cac4ab18e2456c7f09393815248729c8c9e90c864824454854b027e01140898281123a249c5e0894f11f6455407982d713d54e3e344887314c629845358f671d1e27a46428a1d08ea11cc90488a922521b7409f82811ed140ce3258643027e045c819538d944e2634916872ea717162c30c86f2a7131e2c9c3c1e50ea905ce4709387086e05cc018538791c20b0421a5385a1621b7436f856b02362fb29c1c7c715f54e062528756a6ff2314697937926fb00fc362937b87d222e29bcc8c526ef20a49bac3e7116d4dce4658cdca6e339d46388159015d4dbe46d82c310bd4db616f936b85c2003a9b4c8a719f64bac13a8bc0a6cf162c47286fca6cb1c9491652478b5a491c65a536380f24d846a68e1893bf14144ef894e8ae315c43379342a6c305ac9afc6730dbd4d760978092a6b72b4c5708ad70ed2124c75687e915bd4d6618b805b1e45)))) (q (q (q (ReplayFast.packedGroup 6 0x2d843478b7aacfb59749238365113a596ab3dcd85115159e638b886eacbb595c1e28ed72cba59de35496512ceb227444a83a711dd59ce76b865906ca59c644e9650acdf0c4c18c833b012959b638193e4acd72d343e28b4eacd347ac5af56678f8a2a92b2bc6bf2cce595ab2ed65d2ccf5994284957eaccb195cb31c365113959862d6886eacbf1d340d85657acae597435f85ad0ca6157c45a565d878a596e76b9650acb3298c85956578d7e003445796532cab194c2d68485090614e42698566aca7145cb28cfef20a1593e5c9964d8fae2e62b25c6bd007d592601896478a221eeaa7fd3b129fd59160a8805d0169590e5c3866716d159062498597099227544c354ef91ca53bab17c7612c5e50a29f9c5b927e5345e1948d16ac7f058c36f814501911fee0ec87fb0e75482e472920aac7b14e437e563b85861e2c1104bd9989a301c2e78bd90b8d4b5e16e92d6a18f0f1424287bb0a722e4486384f6ac7316b49238ee70cb144262ee8069221158de8be87baac6b38ac2e3859916ad58ce23c84f30a6a11921fec031188a0ff2a63c1c7298d58c611c87c0ac5f320443c4da18b163682b16c2d912f558ae6498af0ac53207445e5627a6da21bab12c06901d1588e4358316ac4316cc25984b1007e4e74365d21f0d96003ab0fd5710c164f02b0ec1cb0635586e055803ea20f05ac0b69106ac33244c00a56178f8a2bea7e1c08f1f85585657d96138fae2bfab08c7c715fd583e0548602a0db03b4836560d8f8e2be2855c32d2155571625595c4ac170a4c0f456098f7a4052b03c7cd15fd58161e284f2ac073c0473a53958f124e52b00d01515fd3b4e2398ed2abff2524079532990364ca2a7dc60729f557f64c19444abf705b41ca87d7288957e60dc88f2abef1ba42ea55f59ee62d4aaf9c7c715c957c615b8218aaa7209caa952c390264b0aaf7c7c716c557b6abe8b5eabd712c400755e9872a1022af3c4b10eb528365068b96abcb1ba4373885a986715940ad8c32abc7208440f803e92bb257448d55e19026233c45d55df8a325472aeec4b3007d576e02180a4abb323c445c4d0d8f023434ac555d7a27a0d6aac6c385208e56344d752dd89964b7426755d5803a13daae9c7d7170d5746110821f04ca0b22ae7c8231179573638a800eab973c8c04a802b039957265a087cd1675571e13282c6ab8b1e443ac5595ab2a2d8aae1c5550969570630e85d8ab7f33444b65595ab2a2d72adec827105200faaddc0210c5a0392adccf010b6a180aadbc4a70c015436356950cab6b2044ad9c2b910b156c62cb89eeab5f1efc3dd81af04894a763ff929cab5b0fa445b52998b2e4a6443943fd81160c521fdc68f0ce256b444983fb10ee29845358c85143a0ff469843fb8d1e0fec2018d271a6156b6338868f14f229cc53e8d07190a287443b8d3107fe1b7aad5c6670c910b2e01e80312b520b2c13555a9909e09aa95cd2b90ca9569e2d68cb52573194c07f8bf2a17b0e544d88a79150e4ae42048dc904ae4da408e90bcab4b16ec0074d759aea35dc315879eab47101c68f82f6ab432384781559f8c12324aacec3af1f6d566e5499599865e2baa915c6fd24561bcaacbc61f0f263b6284cc65d08e6426471455958f8e2d7aac9c26304910e361b0835d05ae0b641c7838d17ad56463c692f09d431fe47508e02ab1f2d7c3f78b5aab1b29d463e558b854e4652ac4c1c70625420e3aa90830ead08fe11f803eab0f22d445b815b0d6a3bc2ac2c829116d560e42686f6ab031a0c2b088a50eb61fe45ad43a5874a0e8c018557f97fa2272abec7d716c555ee43487bcaaf31f345b155778626395c18c55758f9a2d72ab9c869104e22f42b0875aaae316ac578556f892627baab6c8a719f637129f3c25d27cd55ae11b8372aad30c7418b9026aacf203c408803eaacb020ca2755638ec21dec56055618ef62b22aafcb7b0cba2dbaaaec25d1341556e2cb9559a51e21daaabc1c104ba0bdaaaac789102a554e2548758aaa33fdc580554f90da16bc2d8954d862e552e0e3800eaa930c8c5da554784d20742aa2c3212431550e360803eaa831a0c45c553f8bee3ffa2dbc5b7015d54f646f8f02aa7731dc97c55398b2e172436f918f023202e40b7807b1262254aa9bc6dd1bae475aa9ac78d09e613bc315801caa6717e43018615015d54c61d883af06ca00c42888656aa5f16cc329552d95ee2bf45d58afaaa5754a42fe85ab0b6e0252a94c055015d3ef60ad8fbcaa4f21ac3ab8fe12a4b0a540f44cbd8c1e32f2a91c00b0012121401781d0aa4317642ee86190901547e4558e47285150de3f794371a6554763e087bb05220912a8dc0b102b9545e3dd95170f7d546640687bb0f7e22dca8bc71b2a2b0a3c122551394662a243f78e0ca6630d0c4709330aa23156c22d851aaa1f003428a8246aa1b144401880f90ca9319e3c88c66aa170b8c0075509905222f29c7c7611ece19742cc87ef271d52960a894a4aa0f03340958184aa0b1a545e0550382b63c4aa80c77908e61322a7fc0ff06f153f611d87bca9f7129c2fc54c3a9862b82a7cc7f915bd53de3cb947ca9eb23947a854f3a9ce2b82a78c8f3182153be0c186faa9db006c318529b8c92190c0a0929aa9d7021c03354e9903222d2a73c7c515bd53960ea9428a9c70fa477854e1815a003a9a1c6710d1e) (ReplayFast.packedGroup 6 0x1a0c07f82e305120a3c14b83cd08ce0d8cb3c8f1d0eba5aa43ca96509e3b59e40068f1d2df65a343cf847f00625bf60e4826aadf71e4c42d853909013c7643f8f1c86c75b64896963906ca22742d682cb1dce194cb7a803f07d60f343ae8362adf32a1c68396a0adb30b2c89696f52db200fab7bc5f309695bd60ad815319695bce3cb9650ad87462cb6156f1830200c2b77c61b0d9d5bae84791bcadd31f345c056d9adb25b7638d96d2adb300e489685ad001a0024b1c8109201600b4b32d6c70901509e11e81b0a7c70fb401f512da25a0b8c165800d079a119c24283c5090600b40178ed709ca13a4269966502b600fc692823d07d65b749f187990f2659446a296e9284d4f8e0ad803f07d60f8411e8d251dae0b8c004875d2db2351404b96e9036206cc0e982150f2e5bac05a80e527c62bf4b76d59b10e94f8e77493e2add716cc353865911de0d9444f56e990d222741b28658adb33b5c34183cd0eba5a74b6c87972cf62832b6cc75d079a3b5cb4e868305c65b640d981b110d219641b2969b11522a1c68396a110ea0c7418956dd847a1a0c171875d0f121e3438b81b103665b0c4548a871a0e21cc88056c3972259b45cd56659dae0b8c1e6875d2cca195c329810506de21a401f8d25052e0fac0d8900d03665b743c9969b1dd21cbcb748a23171e5b0c5c356e98e5e288c64296e70fae4c3c5c556e7ad162e0ab72cabb28462c7ab67cacb28462cba896c00d00125b3c4348485078a00b48968652adc322a445396730fde59f2b6bcb15160e47f454a56d3852e5242b67c2cb2da6138426984e5001a119c24283c52da200b4b67802f001200fc08482970cae1eecb6b86590b66403436796e10f32074c68c83f0adc75b7c5ce56e1adc2227444a88d911ba1e740e38f26adc306ccb6ec75d2db95b7e3eb8b96adbb3ba49f2969cadb7239442d56d99dd21a0c3ae872f1446305c6428a6911522b2c597942317355b5e00481090cae00fc14482971162216cb6ac8952ca15b4e0068482ad9f5b3cb68c15b02a6195ab67c009007e3494084828f0cb221b40d856cd807600f41fb56cb800e2c5c3e68b10a017049c08442cb80760b2c01e900b07ed5b2613d8b16ad8732149874e0796ca2e247038b42a017402c2d682cb0076002435f8653248e142408481272d865b1e27285d8ad8b0b446aa56c3801a1202b60cb4d1f262d3a6bdcd7b10e55afe07280e70256025ab5ec7090e755aee5ba8b0f164a2b748db8aa2ad732c4c5948ae116f244dc55356b795de5ad62cb8af0ad672d3c2cb8b5ead632d343848b4aad5f1f1c5bb56ad969e2b846748aa6ad5716cc2fc56a79612165c58350c789ca134c2fc500b859600f401d800d001212141e2802d02120fdc708c6bf0cad0d8e341900a85970d8c9238365113a16b4863800d079a119c3ae82cb0f261e1c240802f0a6e14e476b96990ca61a0c70881b32d365a9c774969e9c2316b432986b90f0e15943418ed70f2a491c1b2889d05c60f343ae8e111fba5aa657f969b2d4a5a9e54388a8ad4b289cb514e118f0e3ba43ca8793007a0f343ae82c510b621fc189969b11522a1c5138a312d462d045b18b8f1c222e1ab51cee90e5e1f3456f968f837e2b0a165c363248e0d9444e90c7079a1d74b4782cb0d06157476b900aad43409c43a54fb8836105c42d5193866e48ea165d0c706c6491c1b2889d2d1e03fc1b785ad001a119c3ae86530a12145c2af8553090200c427287890f2e464c37988e5059606cc0e4969d20563ba49f18874a32700c4006848129f6227417183cd0bb2464c1608e2704d5464e475885b05360994b4d969d23265a74815968114c2341c64296a1171e4c3c5c356a18f9a2c9c85e8adea327023c9d9831d232621eab4ecb8d2d2f1f345cc519394c229b4642890d23264c3cb3e88a8a3272c9c5bb91931549462e77496a127ca462c5c6568fa48e03fc2d6803b001a1afcb4c85090ab6154c24084e509d21e5c2fc968f2d232334379568f80620f940c485d91cae4f0c81681c927650d8e863800d06c61e4c2415681a05621eab2acb9b173a2d54b408b7e86c7431c171803d001a1d7424283c5090600bc29c8ed70f121e5cb4888692d32595435485650c9a0d8c0e981a31a8a0de41d0965286c71a0c01e83cd06c65a3ab4ad69515cd595600690c7078a5a643ae846709061e243cb969110d23b5c77483cd0cae59541b787e72d3a06ccb4b96a1914e2a1cb4fca270e5d5a76171803d2d0d5a6e7f88b9cad331afc40c9654ad233b5c32c865306ca1a0c35f9690ad2f4f945cd5693970a5a4c560569597362b2cb49c1bf27c95a461e6968f913a402e57f8ff111522a1c68388732015594e16288eb10b5431e863924706ca2274b29855d2cb55a3619e9588aca7431c2d6924706ca2274b298652ad132e745b1868f16f959f65ba868f16b559ce5cb8b5f0d1e2de2b2ed08f2b15595e5c1849316790d8e17183632d0d431eb2e965705c600341e6875d090a0f14241802f0a723b5c27284e909a61e343cc882b2cfa1a0cb3988691fde41446a2889d03a60d8c0d881d5218e5a24a1b968b8f8a2e02b44cb8317161fe4a8f50c7a18e120ab43c1ed03615a0eb418b64ad0b165443751f5a3ea2e4ab41cb7f25e62d52b40c6711d1d59f676b882b0acd5976b2e924706ca59f428b9670acff)) (q (ReplayFast.packedGroup 6 0x51c624283c52e7d3c863e68b8d1e422d34a388b76af4f0b2c3a3918509025cfe016865925225cfabd2cb41170e2e645b184932b363c923a3c7891026461424088b7117a00b40178659109e1b0435f81091d7a002401f824b05321d1c43757a391261f3479057a1962e2df45968ae5236e2aaabcfd79f0fde1fac5c0579f97061fe45c5579d8d52159abc3c2dd2f0d5e6e3c98480af330a3c144826aad5b5ab45af566bacd659a4a059100981b0fac606579783664f3abcac23b0f815e4e0d98afd1dd24f92bc8c567007d5e3e3cb8480af1b2d743478b76ae63056cb98578b8e265e0abc4d2210c015e1e17181ceaf0b21ac38d974eaf072fe44375781ae5a0de2b55c6bb2d55104e16e8412aeff145c419577d9dae003abbdc36f0cb55de657c97778ff22bdabbac237001d5dce16e886eaee33834584576f962a39c45714cd399a621ca9b5c86f1fce4daabb6cb530b2e2d8a4facb1515c60e2c4fa576b85a247924facb51162a2b1c5548ae300ee0c9416889f4aed30b448fe4e5d971e2d045b18b871cba2e52bb3c29711695d9659b914d16e95d8e75e865a88372c1cb538e8e8833106420d86faaec306c4007575f960e2d549548ad4aebb35e47154d0d865e3432badcc6127c95d66a538b16aeaf21ccb27575584f62ba253bca77001d5d4e7f3800eaea30e2c1c28ad0ae9f019c007574da05636e4595574b93162a0aba4cd0710ea2bf2ba3cc4506293bde14b8ef6ae8b1f5c5be574391c2480aba0c6ff0eb63ba2b9fce5502115ce64398a6314ea224c5be8b2d24ce2aaab98c03b02a63b9c32d570d9456305c64e8a6910e62d447158b6098671e4cb2848e996a62d8ca058b9888435cecb95800e88274ec418c42cbae1a5bd4209973911d25cac21082cb186611ec0074c33a30a30ca474d7390d065c34b7a85ad0826108416583cd08ce00f414b83e107d60a3cb6997312e661bfc43581070a2246141bc84e509a61384ab293b10bb254a40438c5b00621b3c1d7922b11d25cf63c9961491d31d74474879715fa5bb45308c8511525a52b9dcc1b001d5ce6165842108265cde60d9388ae1b5c342094c3398665ccab9ac7930f1a20cab99c7bb0f7e21a41b78658ae630a5c5dd800eae375964007969f8b763f4c01f565982a6003c2dd8654a7134fcc007441388260b2c21093892dea0fdc165842127125bd420985ad179a00fa8bec5ad0ca619548c291f52d8d104e165842127125bd42d68467007a0a5c14782892da65cbc5dd917d0dfe1c4c288800f09ca13a426984e12aca17648fa808900aa021c65a8c5b00621a0cb2c86cf2d3e1e640e7826b082648ac46a971a8827238c20956dd962a2e6c5958ae320360b440ddc1bb150d3a9e7538bb596322e245cb8ae7176a0b44612569f85120a4c14b83cd0eba0fc4b6d96dd0f3a08640d9969f150e419ab2cc08905120a3c3ae83e711622254b8d81b3039e1e649e7c72f144a59629c4c3c52da25cbc01f8c010ca64e242b293cf005e545ab97c2972046545ab96c107001d5b0e60d96c30ca55cae01f855d279b16ec9e6572997222d0c5cb8b891abe2d9272cc2e11cb15c6659d8ac317022d74b8c8aa4ae4f180c2fc86172441473e8e78872a2bb45745735725961e1fbc5895721962a2e6c9548ae2ae37022404383c304d600c2b8cc4932205391e5cd8b8d167e2d845c2930f0926391c707571385a20dfc1ad570984f62c62459cb27261e2c92210c2cb084216b445997092c715bfe475885b0f355b0e22a800e91671084b7a85ad11662274b1c889523ea105429184e5230a5bfc32948b391665942630d4ad159d22ce45984212dea31841fb829705125c6caf29720a9f353e456e4c61ae3222cc21096f5079a119c3ae83f7007a0a5c14982892e365c4c36794fb10b62384b9284e50ba617cc3058c61003e21ac3ad87a1043206ccb615725adea5c82b91c055001d5c862d6971f8bb247d4b1c571d8112003ab75d6eb20355c6e21085ad007a5b2e7738652a317114c25a4c6189ca0f34233875d2e26216ca7d887d082a0c54b65878b2d3a21cc5348a611b023214b4d88a9114e462c0d982190022007c305967d0ff22cec6308b5cae3322cc1f85717971e1fe45c35665ae26216c43e88ea91671084b1c81532cca1afc45988b10d565c4c01f828910b65942b8ac33b06295c4e27085390b195996210963902a647d42d686530a6e1154b325711909e1e5c46781cf078609aab87cb910e065a5294fc78f253d1086210970d878a0b2c60086592e13041c1b69709001d2ea65d48afcae131164437442185961084b84570b96221f145895709878a5b441fb83c5007e5c1e35f96fb9802194a210c4212df65c1c44a441388261bf2b83c41511395bee1e282cb1802194c21096fb07e15c169a8889cae0704a4a52570182522272b7dc8b1112910861e282cb1802196432984212ca15b7620d96dca3eb015c8054a67a3ea2e62210c03914ce13a42728c0105120a5c01e912d06c6216c45896ff2db653ec21086cf2df617fab65d69b04f65b2c56756fb80ba5bec91056ff91620fc2b7dd00b01d15b7620c86fcadb31f5cb3956a98bfe1b3a533c483090e002c533512d89c214e42434f1d805a00bc1e3436389a6114c24142cb859644b4b7a803f2dba5b64165912d2dea00fc1f5963906ca22742d68ee70ca6) (ReplayFast.packedGroup 6 0x5fee3388b74aff30cd418b57f7821208fc2b28656afeb1eec14887c0afe700fc38988212f5a1ef411a97c70bb15fc61948a92afdf1aacbd586530caa139427083c50dea05248be57ed95ee1fbc57d57e5846a5f9400757eb890a0f14016802f0cb211b4a528ff3001217fc7f586cf2fd31efc01e8244afcf0924b0a57e583c206c2bf1c03f2fc32094befd7ad001d5f760e281b0afb700e4419974aafb300e441957d7904a08d43de57d58206003abe9d64f2b365f4cb178b86afa758bca3a57d18f223f1c38991852f561eec32c882102aa00fa69cd6290e263f1c99586c1115a149469c87bcaf971c4c7e385f90d7a00fcaf187bd0eb608d48a557b78e263f1c24283c5005e1f04236823f2a395ebe32b86f502920422bd4c82903ca1d6ab54c8bd108e194ab32c1cb0625324e3538c92acab2ea4a794215862a085418c54bd85be59e2879d7a92c725ef42ec48478abe3b9a3a3c6ad2979092612487471c26309c423978f0f2e14dcbd5865908da22746e1868301d60df4ab387bf044a2c045748e579e6e3fdc879835c984f21a42d68895078a3b12423c2492eb6134c27287471c26225444e884311b2211c23f92372ea9211e24283c5005a00bc329865908da56bc7f9805d007a5aa23a3c2490596119c3ae874710d2165443685ad0b6616ec2428483078a00bc3c487970f761f04762951d101a211c40781a3047e309c35697ae984f1f9c61396551cae599421d81771e45599618e87e715fa3aa49e7caf10d1e2bd272bcf1d06320c4c034831d1cae2c546bd8b069caf5edc79c47479cae1d1c12484670eba4f3c2368511078a4614bc784e50f12599442387b72f8a309cb7e85d8af8b05ec9b356fd8122022462280312dfa003ab32c249279e11b48c2878909ca1444bc783c50e8e119c3ae974b196a176435697c5184f09ec58a8ab318c22b3c5878327184d4f3e72b87470492119c3ae96652f1e1e5c161802d005e14dc24197ab0cb25e4c0758ff30bb20024ab395e52a3a1efc37f82252296091401e86cf0c16007c9e781b304320cd457e96cf10e6298c4cc8aff15d20d7c1c58accaf930e2c1af56658492559c124975b09c2134c2728e570e8e599423f917d0bb25e4c28b97ad2f821b3c47293672de3480cb7857c1ae4617fabd6c71b047e1ef2b32c485078a00b401786530cb21eec3df8ff300ba1c6c12285ff007a0aecb6d86ceac631c6cb184e578e8e092472b978f0f2e00b4017853709065eac32c979308da3fcc00495670f7e09142ec803d05725794b32574b81f2040c88b4e578e8e0924bad84e909ca1d74ba597ad0fce11b41e287b50bb2395cbe086830d5a4dacbe857c18caa049c02b94a50292039c9b58092af5b5d2c124975b0f12138427287472f5a11fcbe585d8af5b00e424283c5005e194c3569652ae970924ab382492eb61e243a384d309d21394165974b08fe1764bc985172f921c6c3dc97ad007e07ac01882b505315d2e57f8485078a00b432986592f261eec3418ebd294a1bfc38d85ff2f822c041a596cf1ff203945438a852e9a2614ba596a6afa309ec58a8b192f9f40ac75457cd965e2c7c7068b22af97119c3ae94710d5a5f1413d8b1515663184587902b184f21d4613912eaf931ef411f97c7046a00fabe3d29100615f160488089222f445c01857938ca65ef432c575ba30a1e844fac80b1c811d1e124880d05962f343a384e113ea233c45d885b0d825c4615d803ea8e319545cf8057222d27d63a384e50596092440688b713ea21ac76287bd078a06b42ec8059001d27d6165824925d21b0440688b70e8e1e5c27284e128e22bfc26996ab09d21d7443786ff0e365eb492097c506964f0c4fa847f0bb200c48fa97110f7219624fac467078a1efc32c822501d65d6c5bd8b510ce227d2badd74d10ee298c4cc96cf2f265d6abe2d7c12f875c742ec57c1890a0f140178f1d0cb207348fa8318af5b00b424285d92523021c0074747859609243a3880d0eba461424084832f561e843dd87bf0cb24a4401786ab0d7621ac11280eb23ea54642ec88cf0c6a3c74b8a8afd10e6298c4cc97acaf772d8c5c38dcf16815eb6b678ae92f270d7cba88afead9f3bd456647478f121c4c99591851d890926233875d0e8e5eb4434859510da16b42d985bb090a120c1e2802d005e14843c487971dd258046e1889511b2092432b86832d9e3fe45438d0721655b3e58c8b9b16fe2e245658b5516ca5b3c9f28e8f14c629844f586731aca0b64bdd933c8493042401c800f049207b4bc981b0af7306fc55857adaf5a5ee427297bf090a0f1432c802d1fe61e2471e806310dd5efeb1c85232f7b05548fa57bb892a179abdcd6012f5a1a0c3a3875d230a12042418659005a22746e18ff31e4e5ee43c58e54af73296c18e8b011ff25edeba48a86af6b55d45b157b38f9a2e1abd8cba915994ac60748a5b25620392bd7c4e509c21bcabd6c6532f520f1268ac6051a295eae8c28652af4f2c5c1e98b2c9e432c441e98b268e8f0b2c3ae874710da16b42d985bb25d2121424186c10d56384c01684e509d21e5c607881b116e233c78e818915fe3c8418e93c32e9a025418a571f837e2b923a3d7a709ca0b2c3a356918576216aa38c6ab2d211d1e3a392e90d825c7ca3857a98ca645f401d8ee6ae7f1c740d7803f0356206c45b884f0531))) (q (q (ReplayFast.packedGroup 6 0x1e648f5886f2f266224b1151eb90d25cd4bff4ff3ace61a3c8f54e27afd606ecbd7988b2c2a1e5471397549fd300f47f44e278f264614bcd802d30e61e542d68ff306725fdc2e983171c4e29627f9c02f230a3c74bfb85d311063aea72ac6530cb211b47f58ff30d9e0024bf48e54afef16b4bc985d8afd706ecbd7861b0a4616b4bf587932fed5fae0dd97af0c36148c2d697eb2fef4614bc957ebb11606ec3cc97eb03765ebc30d8523011216b4ba99650ae6b1e343c997f51cde1eeca8e87c10b765cd401d97f6af5f5ebc0dd84830f321e4cc4597ebadc62bfcc1594a6af5f06ec241878d0f321e4c27484e5090a00b41b183c531165ebcbfe88690ca61964bf58e551fe55ff6017802d078a5ff419c9873311e6204189588faca20ce473797f50f8216cc2dd934f31223c8abfec02f005a3c74c40988eaf5f06ec241878d0f321e4c2728485005e00b41e2912d31160b2cbfe8f1d2f5e623c0d281ccaffb139468c57af878a1214017802d1e3a0b34c4781cd0346068400487c12ffa5ebc41586a9053200fa846cafb156242345755895acae2d7ac49c03b23e939bebfa92ef1cdd624619c8d77085a4f0cc1880e6b11f61ccc3a83190b765e4ac45d88b1bda06eac45c1bb0596622ac46cac1164a291456e588bac2a231c97488b70d821afc6545889834a2962c43c5d9310b3f9cb8e58838b2e3b82ba2d74516f162060e681a30f825942c3fd7fb169561f6b6b8b62b0f72bfcc3cd80115dd61de5ca867116f15feebfd8b86b0eb0c64189833f012961ce436865908da3af293dc8c924f561c6056803ea97752ec4b64d7392da35cc744586f896e1802c36c7ef1d1156feadf8872b0d72c74a058b1eb0d3224cba88acf1b922c0ac33cb8716c62e545be8e951681603eba8980f159d61965308c8530c73ce45745861a036448c452585fa1761cfac2ece8915a1616e57c98598ff23992c2bc5b30d4e194a8decb11171e2ddc5938ac3237a2a92c2ac8510875614e35486f2b0a31fe46408d5cb09f2c141e98b1ab09b18749e0584b823a103ac24cb8f16ba2ddc9798b4cb08f22a479087f9306d61166229458b06b2bd4c1a88a4a5532c4c9548ae0b0870174007584196023cdc574583f990a60f6bbc88a4b0771fe457c4cbb8b6632eac1ccb17161a19c45835837961e0f4c592583182b260c29e7d3cf1fe960d63478af0acff59fc5cd583382a2180ab94d729173560c60a88656afdb583457f5145a28a2d52be6d7ed11495dc6be68e892ee22c32c17c6ad196a5d2c0a48843108a1be2c16c821007d60ae9548accb053182c9108602b04f00c404695c0a5df145c97742b3846a0acc1355825847e5d82c11cb0d0d1e2c22c10cae706462cba891d12316510f2613383c8ae071a9c2d986552e061802bedd81f0d5a5f6c32a581f8a2e1aa432957618f7a2f94bb0580db01a2bf2c0ec6550cb21afc773581b917a211c32b5819afce00fa5d6cbad14d236048a68afab02f095c420581586be0d6c13c822eb02703e4018581196125b5c738580f872a2c0ac06caed15f62bdc57c8d5f15e1602e40688baa29b2bb457a8af10ae64532492c129124960261a580deb00b2bb46e78af6a29b2bb48a68af6b00319c457a57f396962d146e78b30afcf21b48078c00a69704bc9a557b781fa003ab6ec0771af55b5e5ac86711689416e412803e9d4f5fd401f4249886a10e41a08f5a83770924bf381bb10d216b42dd8895113a1214241912d078a0df401684e509d23a9c01d80392ffa60043dd905b11de20cc1db8427085a1e4404b80e92d9e09ecb6b8acea0b73a9cbf381bb10d216b41e298010f8216ec00782250f7644b4242802d09061394bfe818f0a4222741be83630b66165412482cb08ce1d743608d3918e6195c3ce8f2701d607c41748afd20b65fbc43197b6a0b72c345838b1320b6106c33996dcafdf21cc531899906bd5ede577947115f65b769f287db12bb25740e154719af60484747528fa51e21ca753c1bb0b5a1214017802d078a16ec43498010f761f04bfb951c84ef00fc806800e83775f9c12481bb007611b47738511230a227465084e509c2225475388ef0d5a09dc32a4ea7afce06ec23683c5230a1394291806900763b9c288889d06fa13a491b875d0d821954a38814902a240b43da8acd01ce21bc18e82cf184b2bf45dacc2510e906eebf382490eba6004bdb97ef300a227444a917d140a0df437486830d52148c0349793025e14448c28031246e13a4133826904c65fcc3ce96dd0f7a5b3c5da8b1517362b8c7fb8ba903752ed65ef95652b3660247538bb51e6e5c92b6ec7e717ca086418e96dd30133aa45da58078e365c8abf9d7e7300a6004bdb917d112a1ba429197930a221aa4bf95805af6e5fbcbf3875d090a120c1e2802d09ca13a432986592f2652943418895140a1bbc0708afd2fa22984b7657d1990a5546aa88ae8af6f6004bf382490eba5edc3cd84e509d2134cc02889d08fe148c44a917d06fa0a8c91b812f0d0623bc1e088ad04c61ef457e8bdf2aca5f42c02c485078a00b432986592f26529434197eb113a31cc1be818901c22bf4be8c87314d629b44868a1d2b362bec57a8aeb15265f2e0b6883eaf6f600412482cb1f8e5edcbe887a322fa139426997cb1a721b3ac01c34f14b1600612497ffac2e2be2bfec6ad2f5d) (ReplayFast.packedGroup 6 0xb8c00483632a960b2c233875d0f36139427484d32d5630cc35f86ab007e08f41b9837d2ca20ebc9468031031211fc04b8f57ac8a53ccb2a80e115fa21d45318c8f2d5a3d5c6a5966698670b8c619970d8ca6195429b80ff00615a3e0dd8c272d8643eca13436383760b2c1b18fc7265a5a3c17182432d2b00fcb49c10506f55a3e1b181bb0e26309cb3bc00f2c730b9443755818d5a00faa13d3cd001d0d8e61381bb06c61e248c293cd284d0d8e61381bb06c658e408394279fe6003a807c5610aca1d6a7f9c71728d530ce11b8373075e59421b1cc270376552c2428483078a0d8c0178791279a11b432981d31866003cb3b8e1185c61c5ca138d3983ce00fa619c6bf1a7221ac6194d39801e1c5ca13874b04ed30cea85886e984f06ec2d685bb078a5df42d684852a96309c241879309d2139401683c51a7216ec2d981bb08ce38446198fdf112a21fc46a900f30625afc7f9500f812e06240748ff396022be4bcf8af51fe6229454389f10f8a5ab2619c5ad184e30cc2414e11984e16b424187931bda594269cc78d0905309e2dd85b30b5a16540dd954b0596119c3ae8485090644b41e28363005a00bc29084e509d234e48078895113a0df41d38e111c26309c3cb8ceb10863ba40e9800f031e5a3c4398a611aca560408286570d062bbc57b8af127ca51c46bd85e70bd2096c021849517ad56062d685b32d1e16ec04b81892b015a3e7749695158e2b8c5c28b8d2cfe3d0e0df90ad0ff24e347a155819dd216ccb4a887314c23214ac08adb15ae53e470655818b5a16cc4398a691466298c6478a611dd221b42ca88692d265a3c2b3864d06f6069cac0809b01c22bbc9f28af119d206fc547568f9dd221b4434942703aa4f94701968e9c2306ec2d683c50b765df469c879d0376403c2d68363078a44b42dd954b0596003c708967510565ebcbce97eb007e3e041099573840e0a62708c4672a9621b42dd85b31a7206ec807800f1dd222741d385ad090a00b404b848309ca0f1443482cb0eba339c70897fd03120dec32688bd0fce55ccbcb81b0aae71e743ae81d5041e3f0457e8ee910e6298c5348c8f14665ab439d968aa01f16b41e285bb03765df416581bb1a7255cc2d68485005e552c241879703a616cc272802d06c60f1489684670eba5694b8697af201d5c36774970d2cb65a8c5158c9d0f9a6122b2dd71f1591403e436886930360f2c4729853201d55ce2d6965a9a7316b4242802f06c60f1489684830376552c3c4879103a6620444e8d392ae659d2b9acfc72cbf4cb401f5573af5e16ec434800f2e6a1aa4b2f4d398b5a1214017954b09061e440e98363078a16ec0dd82cb1a7255cc00758818b5a120c3c4965b878a16ecb2d81ba98c723946315873b0ee2d3ab2fd87310da21a432b856706d6597ac39c86d10d21d2c2b281b106d6195aab9c86d10d25ff4c398f7d2ae6509ac39c86d10d238441bd81b10c9a1d2c45e581baf5e21b443483751efa1934a1386f310865e72bf5c86d10d2606aac0c683190a35942f48b5d2b022d92bbad80515e15d6e0348d7aae33090c1bd554bafd616b40dd82dd2a965c6427285d31106461418b886f279a0694007571983765fac2d682dd0bb20224b8c9679001d5c66bf585ad0bb202249e081bb0596622c8c297ab0cb25d6cb8c800eaeb71ae425b973fa44217fab8cd54b08ce06ecbf58d450b5a4f0416585d931165eac34191852e7e3b5cb2887950eba5a6ca00caf12c0e2cec5c08aa515865004b8c573f8b5a11b42ec808905ba1afc437800f1a8a3b5cb9f9650aa9706ec6a297eb0b5a5dd427285d3230a1204bd593cd0a725d6caa5800f0b5a0b74b3c582b838e516abfcc2dd0742464aaa5c2dd0f425df4aa587a10d061d7418b97f928b60c7410b86350d765bfcb4d87e71d525a72badd7eb0b5a5dd427281bb0ba65eac2408539005e461423693cd1a8a0b74233875d309a1aa4c1598810f165d6cc3981cd14b20c641d0834eb0e71c5cc3981b32d3a4054b368b8eb1131f345935881b12e1e8ac15c2cb2fd616b40dd977509ca174c16e9185279a5eac354868308da35143ae879b0f4260ac437800f038e3b5c01f81ab035e0c5cb4d82b9063a2bf414c98518fce3aa2bbac1bb1a8a5fac2d682cb0bb202440449775310261443c5975b2c016146bf585ad0bb2024416581bb011262048c2800f1dae5ffabbad7eb0b5a1764044800f03765fac2d682cb1a8a4f042ec809101125dd429b865308fe007c3d0846d3112623c76b96990d721d7480a9850aeeb0b74bba588985ba6222c4bc00f31230b7438b81c703c6509ac47c2dd038e00fc11e81e105720dcc1868218b1170224048988185ba6202c44c79b310311fcbbad3b100625dd41b9585197322e745c38b63171e2d04439870930a161ce35486e9201d60ae35592e8b03700fc0f09426b03319c45a657fd820a1b04c0d57eb83760f149e6800f1a8a3b5cb00500f807e509c807828710b55c3639793e52e1a2d445cc867116f55fa6a1f8becacb7596c00757af820a1ab432b4e1186d608f4c0d8e112a85509ea13803eae6b606413b51eb901a5922713c7bb2fea20ca0ddc1bb3116389c44a889d11aa235c8f58f2709021e64baa51eb8376389c44a887d113a48dc29b97f71c4e06ec44e83bf246e14dcc3983bd112a234c43f988b0906)) (q (ReplayFast.packedGroup 6 0x3baac63c89d0a2248da2fdc5b30d4e18342fd4baf8c422ebac62c70b0e712ebe2d68baeb187180c26d85fcb183341c1c5899ab17f146474558bd8b5a62f2745cc011d1562f604885dcb16f03f432a4e8b9d16003a8ddc90313ce62da4cdc99b150e0d648dd88a6b1770e2c1688358b1730c9c1988a90b16f132c26685290af162d60b38becb16716b4c2658b18fde2bdac57d79f114d6026c048b40b15b373cc55c59715dd62a628e93cc9f2f3e5c6e45809966219c459b572bae56306ab83d8092e0d629e6e48aea8a271afca74436d86da144c32d58a59032216ac51c2e50b7621bac50c3e3313f0f8401f578d80760fd2678cc8519e259f4987978ca7c30b949f0589b8b72626ac4ed6d32751626e28c84650f76158c71358999dae090c0d885170f7a0a54419589789461192c4ac5b9311f195432980ff0a1a00c2c45c29b10822beac40c6f909d61bda1fec33707f9614e1e687e7191161263f39114b08f21b41bd5277902249daa77c61129dd60eea0f8602b04b145c40787ba984f0f8461358218faa2f5ac0dc5d50bba023c31a58199006248a490c1b505a6075c49058098a26003abfec513007d5fae7368379051e091abced20300615e6e13483caaf2f160c01f579186722962bc7cc4504d55e1e2dc803f020a196abbeca2714315d865a5940b16b5394e5c28ac71ca62b8ab8fcf37160156fe010980891d31fe4644441b91d2106cadf986aae1b5c345ae57198a32003ab87cadf1b922c9ab86cb8d28162d32b82c4b92f215bbe3808d5cad8720345dd56bf83c25f72b56c2c1074a09aa243c793090d5aa65308c851fea28325f1cbe316f15a96148828d0eb55a660b28bc0ad1f1f345bb556baad62b92b2ac61b0595592e44e865908da21bc1b49350ab071ae4b25556b96822d4c5648b7d1b622aaaaa5d81916ed527616e83a106724cd61b9828508694bbe59d8ac316ba2b7c5a693351549309e15d84388597560c37a41ab835611542dc800b184e0b2c32c846d2e09431659387c516513d966c298471149309e16581ab08b211542dc8659184e2272753cad5037e2ae25fdc89d08fa2fea415c82b16753a5ebd487a2984f0da44374bf7af0e0dca415cb4d17022d74274c5971b9d0d8e119957304d50b2e0d5845508b206ecb0042378aae159442d41bb8b7211b49778ea6835708dc61381bb06c62fdc0d586532e1a14dc1d7979b2ca106ae5fb8363046e309c0dd954b05961d7434190fb279a196423680ff06d20dac7b28fdf075e225445f887d10fe234c46a886f0dfe003cb3c81ab105613a435c803f05320a6c16687992c2e2e445bb909d17165e7c74b88a489d30ebc01884670eba02d48628483012e13a40728b012f3e229454389f123c65ab2862c47f293a2bdc862979f114a2a1c5188e0f0f8a6252a4ecb8117222cec5ae8b7717165e7ca898d5c9ecb06ec613836321f611b411b8f650d7e00fcb289401918e3c2a7b2c3632ca20d8c0dd954b184e08dc5fb90fb0cb203fc23693cd0d06119c3ae87930f2a1e1cbcd84832d3600bc1e588e11eca1ae483294009ecb238483280930bb23bccb774bf786c608dc61381bb2a960b2c44e8bf72d865c34171956a97ef43ec9e6846d17ee1afc00782e3293a00fa5fbd6510d06119c3ae87950f0e2bfc57b969b2d4a2a1c5eed83b11490d8e61381bb06c62f7460d86530caa4ae4616810504d2145c007871b30492f7616581bb2caa509c16581bb2caa309c75f967686c706ec1658f432e760b2c0dd8f4317ee509a11bc237184e06ec16583632caa5a3c7b28bdcad1f0b2c0dd823706c65954a138237059606ec1b18bf72cab3b5c3278c089ecb509c75fc86b0c9e3afa7a1c2e31ec92fde3278bf706e92f7672385371c8e193c6048bf706f608ec1208031025e003c5ee972a9d432fe41ba4e478cb230ce1b587c098130b8cb8c4bdd82b2019a29ec6c105ca041c95d972a86c708dc61381bb0596306c32986552572145c11d83630476041460d8c2d04d22f74bb044e1901a22f21b1d50b06e508de619883706c61384b47818f1dd2309c0dd954b0596119c3ae82370d0643ec32c846d2c02223c7a181f10f2e5e3c290889d1b8622541be836b19d6210c4278f57007e14f435c8c092caa2e345958b851c8e0f541eb93b91d415956774887314c229b46428cf1121a4f9412d88a528db53e4140928d0ff22c9c3f283d728d94a365ba8b2506460f5c4918bed12fa05aca224c0997362cbcc108c089eaf078414c4c0990ea29b44868a611aca29a45198b4317121a0c5b28e071e6a122c6e792df009e30227a1d601037608dc1b184e12a961d7444e868308ce0df41d3970f1eae2b8c5c68ac71e862e127abd68114c6289477497cf29f21cbc0df8ac10ff22b0a11bc1bb2d1e0b8c61382cb2e1a08dc1b983af2c0130ceb28889d0376309c165954b06c65a3c2708c3321f6196407f879b08da59441d7803108fe0e9c1b5837d09d21394415879d08ce59d400480970eba1aa4353803f03c2591414c82172d7e06147ab44e1ad1e309c0dd82cb303a041494684e10f2e4614b4c803f103608f40f082b90531138694681bb184e5a3c1b1954b05961e8427096551c26607407f82e3181e206c11e83732d220f2c15a8299035621bab48c81b119e5a42b2acc2705965aa2946c1bb184e607407f81052d1e) (ReplayFast.packedGroup 6 0xfe43ae870110ea162cc8687a5106e63ac3f18a1131b163ae3ae88750b16643441b913987f229a451999070e02298c5308c850f4a351c454892914236404c6b8ae4925329d43f098ec804708b43d0892900462bda12bcdc31649008e558875d04ae008c43a4257865a370c575402380462bba013ca6b143a05b4a1640238eba29a451999070e02298c5128a6b128e24246478ceb097e20dcc758023004e06f412b912f040211bc508990f0d261a549a089230b3a244400b806d0b921b5c4f5804d01892846531870114d228cc536890d1212323c44787a531ae4f9c508913915b563ae67598eab21f370c591513987a63514586492992522bda139d139114e09cc13e81fab21b06acc7f58fd8fc22faa494cab10eba21cc49487a1106e1d74c7e832d06622bbc57f8a691466641c3f18a630fc229ac50e8a61190a29d425f8af50d261a543388923231a224c4f1811b321715dc37258fd906e2bfc53187e30fc21d745348a33320e29ac50e8a75097e63f45a499098d261a545e0892317d6278c33b85771126046c37258fd8fc663ae3ae84bf31d62bd250fc719143d63ae5348a33320e1c045318c8f0d1e1a4c34a98eb31fa249a83dc6930d2a2f045f586770732224a494c75d10e61e8411681ab20f60ba44948afeb20f07644019428b2030f34bd382dd27620dcc7a18375047607345cf8318b1b329b448693e69253162cc7f8aef14c61f845308c850eba29a4519943f0fc629d464786d30d0618e4c8188a719f61f9cc74990125d6480c494832d15d524a6341920314c629a45198a6d121a24a4c6c8b1ea407162c472920300620604c4058e7847600c2c6cd8d915d524a63f1875d0e0229d464784bf281210245f58917070a271cc7390e313d624a402388910b91641611d911531bb2f84007541994da24345318a7507325064449507b8eba1c045348a3314c62894484898b0f4a20dcc828ae516a6596c193907b31ae4cfc3978801165a14c423798d931ba1a8c5b159058eba2bbc5308c850c721b4c53187e3320633ec3f08a69146650fc53a8c8f097e63a49728ad731b240acc8252e58e02298c51287e10fc629a45198a75037e501c3978beb122e246c23789c731ce438c97288fab20b341cc6c8aeb217a2b32c81c70114c61f845308c8514d228cca1f8a75191e228c0a387390a9a6406c7486a4b1ff144429d54078736501ac7ec9c931cd63ee0148beb13ce2f042bb92eb0dc563e62d698f78c321752c7acbeb0aee19dc0b586e0b1e70984a2858f1a226556c2cb8143009a179c01b923913520b5c1ee58ef8ce23b0c8d3955d112563b6a0492fa845b08b457c4a11865a1a5434988a307aa4644c758927037a095c12e89150402284400b58e98d462f04c748beab1d71a5403758e98cf64a1444958e7800a075c24c873e845b08b457b58e5a1de0b6e0b586e4845b0b6c3d0875d045a2ac28e1c7f910ea58bc5318a6914c228cc6428e0f261e15341ea8147006e249c4b289c903ba4f540cc89ea845b61646c582e91dd212fc31c887314d229845198c851c06383c98781470a9a28dc0eb81d90ff2486c49391c313923a249ea822d13d5470e0a3854d146e076401b8927135227241ee93d5238627aa116c7cf04594f562a685e3089612628e1c2d906ae42ec2248c2e845b276c4b9822ca1db23946d0c1831b410b6e77488370eba580444782db17022b7c56181bf064e21d40d58a63144a262c39793d50a622d3423798d7164e236c8e190ed19c22c428e1c3270fca28e451f891f00f2470c47a82fab1af06fc193887514c62894397846f0a6229a45198909267e29b44868a61190a262c83d880131ba0f5cc6b58dd864e248c51c87e50046555c16a9340b1af4f9c3f28a39147e248c48f92eb0726102283dc1bf064e21d45318a250e5e11bc5348a3312124cfc193887514d228cc8c887390e7629846428a631d52229c2a68147243642ec8a792e485b758043d0875d05b62b0456e81bf064e1f443e788750356298c4c593d51696370c56e8ac1064e06fc83d53d5a52e227403493d4a0f72c9443a8a61190a298c4c598dd0ffa635c45483d720f601e41c982feb1af1ff43ff887514da24345308c8514c6262c64786391146639483d928731ad6396975869508122dd41be8dfab1bb2c9443a8a61190a298c4c58c8f1d52229c0a383d531ba638e675967cb1c30524c6fc1250309637634186390bc2635c3498b7511b2636e2c5860d0de5635e3528bed00de0b4c88542dbac02370c16d47b39c1e1534701887514c629844c58c850fa21f3c987814704fa489401b910d13520f7216dc7f90f421d74be7868305b616b432a81ab0baa140e94b862120590b6eb408a691466380c5308c85261e09f43fc97cf1c1e15345318a37131628948158ee90c72635c5578ad115aa486c8c883d30f9e25cc4ed914f13d608b616d80030a061ecc3e8822cb1af09f40a3854d0fa2635c55c8923006e1f3c48b896500f24ce40ee58d78fa209f42a68c59037e635a4dfc87514c232145348a331d521ce4453921b088226fc23b58d991ca162c30686a70de5434e40090d2b1af486c39787cf12e6276c220822d0a0630bac6ac4a3001d634ea3c8b86b1a30cb41978a8eb19f2c3c3fc8b10b19b022494b58cb9d122c72c2ed85d159d42ae57d8ab121562baac64c03b0d5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52fac80c23b222a2f8482e58fba012003c768c7191da15deebbd87beb1eb041c1728c1b19c60decc78c6bd31db090401f50098e364022c4bca79217a5f3e1ea98ecadf3263485e4e1780522fac4f38e16ad93200424b87389c2f2f042bb8e16ad8f15dc36e402380462bf2a5fcbc10aee0594370505da7c2003a4d4c9990fc6247c5f58979178205041ae94bf06b508b638c8519312d008e3d0822d0046434c4d4889503562274c6c929711b204bc01883af2ea92ebe2d698bd01225b1a4d4caf70eba20dc3d0822d0046434c4d481ab2d922ebc82e8ac9157e63c413d8ab32df2229445487e7079a5f3ac78c4bf1c1229a45308a6b1a0e3b0c3f08a33190a2874a1f8d4731f60934c5e8030a0bb20dc3d0802313525b2482e58d7802e0802be7d0d3074a64447a1886b05ca4356b8c87baa0bb1d7425f88730eba29a4519990715fe2bd43f187e114c232146a38a6b143a341c76198fa975f12fc82e8ac9157e2ad4c6b8a8f175e5a0481597cf155e298c6838801100642f453a87e107ae1f8c7d88beca0bb12fc86a968120565f3c5318a6114d620044018a75190a2874c788b2315a22cb47d887e120b963c645483d71782248c4f18aff131629d43f087e317d663d41cc8adb112606fc09082fea1ab12fc5d7887314c6298453a8c851a8e22a41e6990132261f843f190d5164645c458150d5a1aa2c3454a98d79c120cbc5328a6114d63aa433b8675190a2874400880320b95b260d598f90f4126a63d0822d0046434c4d48af6a1a71444655c58708fe14ea4d4c1ab0f4208b40118683195626a455f868f1576181c739c5ad0ba926fe5318a6914c229d43f08a33190a1f8ca1f907a93531d746c2875d10e606ac38087a1045a008c3418cab097e1d7431c8a6314d2298453a8a33320e26fc1fc8e7321a6228c8c8873915fe1f8c3f0854d028e00dc49389a913920f749ea917112f61a9416c9238a1a7298c5128a75114e635c13d96c9159e2c343f18fb10d2a434ac6bc8a70fce63c2739c683074a635c3f388a7079a64447398bf8937f1d745348a33320e298c5358a1d14ea1e8411680230d0632ac25f8837137e2cb459187e30fc264224dfc1ab0f4208b40118683195626fcc8283d315d164161968d07114e1f9cc78827b2d9242f456758f18d06402e65a93f3319a4a5cba5900aa8274ec416e83cd322126fe196875d14d228ccc83870114c6289453a8a610f4208b40118683195616f425f9413079a228c0a387390a9a249c4e493d512f60b3cc8893b115fe1f8c3f089bf20f644bc0df8adaa82708b40118683114e1f9ca0958d78d06504ea0999052b4d32ae2d68619196a4e2c165981f27e6210c4728125029206ac0c297ad1423175c0dec083001d008e57b8023045a1e8450881ab2f3a12fc41b875d19d606f455c887314c229ac6428a1d157e22946a3880331d619bc33998d931f609ec1268ab3195600c20decceb03561d74577979d097e635c4398a61190a2294401887314c629ac512898b143a351c41b990f31d619bc33998d931f606f412e912f0b8a63c4854c8db215163c681582ff15a163ae36f86dd25d6248c4f1852d0aed635e380888f0f4a20dcc6b979d2b3b63645665235b222567491a58d9a46e2272508ca11156141763f198fa9423417401187a1097e20dc3ae8a1116a62d244398a6914c229ac68387e11466321450e8ec30fc6641c6a398faa5cb351c83c88a8a2e346d483c4a118eba21cc11687a103565e740119171064e284482e822d0f421d7457f8a61190a22a41e68d4714d228ccc83870114c629ac50e8d6514ea341c25f87e131de2c8c56d92e531d6165c88985e7161a27ac0a1804d05ae48e2c28c3a50482353a8b8c7a1035608b48b8979d8a22161c29d565380ae0c628b8c75d0f4212fc011905d142245c4380887514c2359475488031002321445498f1045a2bfc972ca61190a22a41e68a6314d6287453a8d070fc21f8c97298ef15b663aca11cb0d240741e48d1c67b234545c6380887514c235945318ea91006200464288a931e229ac50e8a751a0e2cb459187e125ca63ba508d05d004608b43d084bf106e1d74a118a6914c229ac5198c85143a641c5088b5316921f8c3f08d4711520f5c5e0892313c663d2508c3f911d6508c19688371d5228443f3802f0a22161cb29885b22730a143df505d8e02008c11687a10eba162cc869139063a0cb4198917124061a9c35686a920b945c658e8a9b22e2060c9b3505da0ba3614472858b114a22a43f383cd2f3a0604b88843aa0bb21cc58f803f14c629842cb8cf504da32146b2911313d622a40a1905ca40738145308c850b16643445287e724062baa82ec927009a417289cc22d0f42162cc868023097e1d74c2886a70d5a1aa489c98d915dd63ae62282dd31d62f2ac8ac81105760f84a658438b1b321d45348a33320e1c045308d65190a3aa46a388a90fce0f34c788b1f007e239415d94cb08722d8c9728c4515ad44e641b8aef10ea28461fc870114c232143d288a922721f8c50858518eba08b43d0858b321a008cc6c9915163a614490159158eba21d45348a33320e1c045308d65190a162cc868ea91a8e22a43f39203165a6454c788b1eb22b298464288a9079a351c3ae858b321a12fc2f092e51ff22b44c89d3b105ba64461ba98eb86e603fcc7358d995de) (ReplayFast.packedGroup 6 0x2d045a98b170e02363c4398a6104b6070c17482d1037228f44bd90e30a6628e43f241c396a62d045c387011b1e21cc531825b14d228cc4cc8c8f08e62c5c3d288370c72070c5be86930d2a18cc8219471219d18ce432859d12b606440c994291146200c1b08359123a04548bd41c396a62d045c387011b1e096c3d288370c721b4cc879923006214cc08790ce82ff16b465a86530a222e7c94b41758eba21cc10b820f2bbe1a0c011879703e21d745318a6914c229d45198c8502ea05fc3199839137e29846428a691466298c53a800f0e36257c09981c30d2646d43388675169650fc49191468387298c31c8b751692070c16887e332066302319c89304ba5e3a0bfd5df03561a0cc87803102fe043c3698a61190a29a45198a630d061d74319800f12be03e432a85950b662fcc168982f92f63f0e3808af697e729d46478add15aa2b5c3f0943f0d421f8cc74463394c232145348a330c722c1c587800f0fc61f84a1f895f122e640c0998cfb124505d610782170d06008c0ba8633137f16ec32a865301fa2fca319c75d0f2e0ba43198a632bbe1a0c0f881c30d1e3f0c338987d001e2d2c2d9895f137e19543298b1d02a605242888c4514253f0e5318a750eba1e5caef889306fa003c0e382df2fba257c07c86550b660c4c19a97e892bf1c6cc128fc2838728945ba8b371692003c38087e108e6063c62687e30386256c4af981fa8e2247a319ca6314ea60e43198892a89b06cca2655df801a1c64aef57dd85be071cb37545ba1c63a3a319c7e114c6323c5828b07161a2c3c23989bf0b9e047caae417583561a0cc87803102ea05fe2dd98b682eb1a0c9f981ab321e00c43cb97dd001e05d442188450de61be40bf863282eb1c6cc1282df038e1e5cbd68175059618cc045945aafd325b4c35991b08e62c72beed3f30b66615cc0f950d2dfb003c7e1c03f10225eb2712c8e5196d0ace38c85191c4a1192107c683042e083c15981ab00461e5c3ae8cb51f865bf402b9296adfb32d49f982bf005600bc0d58109001e5d2c0a98149325a210c1e1843b06824d7494b4fc38b5a194c9f982bf005e402c0e5981b0fce1edc94b8fc310e609ac186801f14d22984b7e821914663214c95578f91261f84b7f86930d2a0bd4738838f2fd22b72b7fcb0d1ce22b6a17acacf05ea2c3a159c5ad005e32d49f9982f23ea5482107c2170d06083c57f875d00461e5c4398a61190a298c53a93f300560accb7f800f0b76195432994a50206507cab3969f046a1ef437f96cf12f6180cb5b56ff857e64b41be8e7bb0f2224a159d3f300460afc017879703960acc2dd86550ca6040c28b95672d3e163411a978f2dfd0ace1599839001e4454c9687e707663ce2159ce373261083e10b868300461d741078e7b0565083e12687a50f2e07c441b875d170e2d045a98b170e02363c4398a61190a083c51e8ae50a660b440dc87e512f616fe8718a38841f2c5c9f9991f165a083c7449849001d0ace10b80230eba21ccbee86d3057e00ac12686830f2e1d7431c8a6314c228944cc992f326616ec32a8653303e03aca528103007e507cab382350f7a1bfc301991d2d9e25ecb5382b306fa0d6c57b990315dd0ace15981b30e5e16fc577591d878609ac103991cb2671a0c9f982bf32662394007871b222a6094422881129aa1be2c99c3c3326364b4007592fa7e60afc015986911260df4c96800f0b761954329981f294a040ca0f803f2ace08d415987bd2d9e06cc37f897b0c065a9c7388ad31b1e2b52c96c1c5047209aabeec6830eba647cbee8872b23f072c15f802b005e0cd44728c45323e649c159831b2d3e0252beeca61190a29a4519868327e61d74107800f0e3608e416f91152fba1f9cc95c1d5114e50a4c1b420f83960afc2dd8655303e015c081803f2ace08d43de9623041e64761f88298947b2e1c5a08b5315ca1c042398d8f10e63a3c0dc8a6314d216742cd88fb21c6323c6c08a3d1222173c3f28077323964a600a84ceb24f0d040c1843cb24b003c9b6808128b5648e5c38b4116a62c5c38084731b1e21cca058e8f14c629a443289991466256c0c881932852228c2a8880306c205043525921961e25b4592591f91ca05ec65b591b960a25b458d565385c2594ac8bc5111dad085e34194e5042e16b460d8cb50ca6003c0828517323d0bd67d897e8842f1d7401187970d06085c4398a63144a323c53a8a6914660bd45308c8529ca4ae4c8b82432b49645e43688690f7a1f043f38651114e614e1e6837aa9ff170c28887c0a9cb1c6428c982524ee5e1a2e1c2dd29fe00c217ad90927e6306ca728b3916962e1cbfd8add08e6171c44985cf05ea170aa72c23b001e1c6c17191152fba1f9ca72421795ee06acc87868300461d74c8b8217323600c49f98c1b257203fc4348873001e090c60498530f79646ec87868304760afc5f0991b1836003c38d81c505c644540d887e703aa5ec4b17591f8e3649dc01f591b874a646ac8ec0150a5a133ac8dc26b27c2071400742178356643cc8493b10062085c0c08cb6b21f1624c7f4217b21e084c10b93b2b2130ea415f9908b22f1a0c421991727e6306c95c88690f7a6466121800eb22f1a0c11d911517c25ceac87c2dd32264ec4c84803101fe4fcc1bc8243051e59641fa59098476072c13559058dba2fac2a094bf93ca)) (q (ReplayFast.packedGroup 6 0x1e940d5917b15fe351c5318a7511521f84901917115d1480e586920315b545ee2f085ad2c3e4a5c04897930a22402c6228187142528e615981750766008c3ae887315ee2bfc9af88a50fce1e946a381ab0b7e2b349018ae892532b3c80d8ad08b7f16b42ea9297012200c480582bf2bc90ace3ae8d85147216fc1d9817500461d744948b870e0221cc5348a3303560acc8bd54238b1a3bda8bdc5ad114a22a43f383cd2012003c08382e5183663d491883751fd25caca11815929d60f2a159c5ad056524a651c85bf1be60ecc0ba802303e21d7445288a90fce0f344398a6314d229b46838a33121a06aca1e942315ee22943f388a914ea402414085bd106e18e43808d470fc245ec3f18928a84716b43cb82c3284639cc31a8341074a10cc06c9296925324a48d0892307ae050c79a8b1e92532c8c1918928a2f70f342d6917b15ae041c17293cd1e6a48c4288809b29d600c2a1ec8a50fce22a41e6900931ea003c38c851927e64afcac154238a22196429d87bf06d62134124517b8b5a0acc00745bf8766008c16e85bf0a223b5c9e68fe5001d28e66f983b302ea008c3ae935f0b7e36140d5935f0eba45ec5c38ae50da620dc45288a91a8e1f9c40183cd1ce6181430e8a3910e62d8c5558b2d14c629a453084931e6a0ca41eb898b1b0235942f391bb009e249c24580bb267223ea8bdc1ab26be1b4c2de81f1106e1d7431c88a511521f9c1e682811ce6181430e887314c629845368a751316243451c917b15ba2d6c5518b250fc60ca46e485330cfa24a47d5886519e945ee53a88a511520a046a387e1159a1f8c36985bd03e220dc31c97f112522baa2dfd9090b7d37ce011879715d928f61d2991094730b0c47283a508721bc4b784929872a50f22dfc031035662f21d9c3b315f912362398701144a29d462687e10fc6501c0dc891712362764871850713d60b5447d848d12550ece3d2817500461e5c0f888370eba0ecc51c89290f4a28e43808df316822d4c58b8ae51b1e096c1688873037228f4531853313d616fc3f24df38e021e946f98ec122f62c1c56a887324070b441c58a6314c229d44c589990fc2321473887e3115246c483c89730242045c17e81b9302945ee3808ec108e6363c4398a6314c2323c53a87e1190a22a43f1917b24062b3a6f9cb0516622b4c4398a6314c229d43f08c850fc6501c9724a3996722d2c5c38add10e6298c5348a6114ea360464287e3280e229445482810fc2245c52188050a9e1514a8049298f4a1e5c0f888370eba1c044948b4116a62b942398d8f038206e451e85330fca28e451f90e3303d24a63cb88370eba508c4398a6314d229845358d071466321450e943f1a8e37cc5778c851152351c3f08a75191e1c042398d8f04b624a48bd98ef15b5508e3cb875d26be21cc5318a6914c228cc642943f1a8e22944548aed0fce508c577543d9b920f5c33e8037023a57f2a11c3cd0fc229d4647870108e6363c12d892922f62b4416183a511ca5b6c6a784390b060904a6a517ba80e06e448b90e312f6451e17885ca87671e940ba80230f2e20dc3ae914707662e1c5a08b53162e1c047608d8f10e6096c5308a6b190a287445483cd2f4e46c48bd8a0116fa43843f243b3a28e05d401187970eba0ecc59c8b4b161e21cc5318a6114d629d46428a1d0fc6229445483cd050260dc1ed917b2ff62dd49c28892a2f74d7ca0943b3a28e0ba40ba875d0e0245ec76083b310e6298c5348a6114d6341c53a87e11466321450e943f1152508c5a48b0722e31f8c8b8542391521f8453a87e3125263bca1143b3a2f6451c0ba80230eba4d7c1d98031021e36143808ec1114a22a440183cd28261f843f1907928790ece6c2824d0e023b0445288a910060f341d9943d20362c744398a6314ea1f84901543d960e2c0c439892914c50ece15f83b2a2f7451c174817500461e5c3ae8b0522f64d7c6c2901b11522c6c1e6941385860cd44728c4508694d7e2c4990ca2f72cc44399809166e298c5308a6b1a0e52ec3f08a75190a2874c7743b3866a0ecc4728434a28f1d740118797228e2d045a9887314d628745308c85170e1c046c7825b0f4a05d441b8ec1114a504c4018b7d21c21f9451c8a3f1246247c975935ea28f008cc8481750f2e1d748a38b39169611cc4398a61190a229445487e7079a4024c89802d2c9206ac38c990f001e5fecc7a9760a28f05d4011914722f62bbaa09c75d10e6298464281ab1152643ca09517b8eba1c0476082dd05d2363c43981b314c629a45308a6b1a0e29d43f08a33190a28740d5943f11521f8c1e68929322663bcc878b23074251628a3c02302ea1e5c3ae8873106e1d745348a6114d628cc6428a1d035650fc6a388a9079a644cc878df3b01263ac59b417582ea2bf25ecc4730e021a4c34a87e10ce237cc3f18a79144e27c45ec4df38e021f8ca0389171246200c5f98a2f150a50f25f9c473144a323c5ec49bf8b9e171c03c8df292b71a4c34a91b522e2245cc0c88a6842f4f84c98417582ea3ba4011879703e21d7431c8217170e2e3c5a0971710e618ce5318a6914c228dc5198c851c06383c987827d0a9a486c2468147124e276c4b18de5032e077210bc1752029083e1d481cb05ba0c4a0e1c0fd02ff257c0074175841e06ac10b87a50d06008c3cb81f1106e1d740bf8175170e) (ReplayFast.packedGroup 6 0x19faaf2c8a713d609f40cc93b8aba7008c8b55501848606c2a75d5d317055356095812d06293d867b0936ca8db2a5454b986d154d51660e585b3045a4db4c9280090e3658c488a97e52efd4bee54a8a9712da2aaa96bc5850de54a36024807ca503216c8ba87bea2e318849e05133922e43ae871962d11e5433e3f396daa15307340d281a329fd3d9648b8beb124627940b2990a9eaf0b5447d4e79ac62003a011c0231601388600082d703260d641af83d101e9381612093e09beb0b8c1bc4d8584ae1cba678c28510b528fe147837494730b444bd4a0185762044a6549318caa5eac31948e98ca6388432b47e58a1214ea319d02d252d0d9e1d283e108710d96512898b21d627aa0c8c009012905d619a81cb0431030671e963880472bf4060817500460644341875d06ca370c7b243658d06223c3cb81f1106e1d741b28dc319d606ac6a2889d252e0df45fe80690a4221cc5308a6d190a24341b38b8115ba2c943e888a9114a0f543fe928c86cf21cc536890d14c23214531898b1ed62c9c56f8323264222a44528d4728d90d967748873106e2bdc3418a61190a0d945358a1d1aca298c4478f6b169a20ac6c786a704b62ddc6a290e106ce2b7a1b2cb391ed62cea0c8c19115ed095e16881b917e637d44f5419181821d740118ee903e2064412b863910e61fe45308c850c663daa12bc0c115f10646011879701822cec0c881751b86613c4748e0483232bdc0ba875d00461e5c0608c1b0322095c3f285ad196a194c44a81051086213c44e83af17fa0dac1b2988f0a12003c7ab803e8fcb6164774888f106e2d346c7887314c629ac50e825b1a8a2b7c6758b7721c20d9e3f28bf3147e19cc48f42578eba616459d419182ea1d7401187970182306c77481f10c7206442d68cb50ca633ac07f91850baa4a5c6a2809310e6182c5348a61042e33c451988a32dde18cc5ae41918f2e07c441b875d0c720644675887306ce223c5bb8b4d1b1e096c12b86730cde433a0c8cb3b19d621cc5348a6114661f44642819084af29a45198a61190a064412b83671699095e5348a631b02323c2398d8f0b9e3a3c0d9806910ca4b5c12b83678ff218ca12bcc8f08e6173c5bb8adf17e601dc899856f122664a20c8cb3b166e2cc49878e0f1c061a3c34986950f9e09f44818923122e272c24c93d508de51c2060cafd018205d401181910eba24c41b38b0f1b0a095a498c75d035624c46e1889d112a4a5c426812f10e6298464298ff00620ebc7fc49318f2e0d9c3ae81ab19d64bec4398a61190a24c4583901b21522c72498d8d910e6298464288a50fce1e94a2c8fe91262145cad787bf04c62272498c87314c2321445288030fce351c454870114c6223c41b91710b1a04cc5e0893114024a0451c984f058639e2a2cc6b90d7a45c21b3c75d10e6298464281ab114a22a43f383cd06ce48d497dc5110a76213444a436790d61ef41b3889ca4070ebc11d979510d60de20c8c0c102ea008c3ae819110e629846429203161e095e80d825683231d743cb819119d64bea901c8951086480a97dc87314c235946428a630e02229445487e724064bec43485950b661eec6e1889d2fe627ac288984f246e13a42398d8f15ae50f61788d7aa5f721cc5308c85114a1f9c90193f30f4a195432985110a2e6364ba58aef22e316344398a61190a22a445288030fce351c5358a1d0e02298c447883722e246c44988a01250228e45765281966e2b6c1598473226545c6582803f1b1e0ae412d8e7922e1480e9f98c1b22f740240075171961a2c1c58190e126c24bea060c0c115f944ce51289eb25021cba060c1750182008a6f9c0eb2e2529061bf8323080d030634180c1032306ac2d68cb50ca622749f98895252e14444218b9f2e960ebc8fa40c18eba1e5c0d5819131c61c04675875d10e6298c3cb80c110d2165444a889d13d6210c76287bd0a22098cc6c803107620acc34783b396120b4456b42b3961a0b4456d421796661a3c59b40c190e61c045308c8514d228cc34187a5111e20dc32980c115da1444453873928525bbcc6c8aef04fa2b5c5ac8d8f243607044988a010765064634185b3032232d432985d5252e144430598d92059064657b85b30e0221cc5348a3314c232142f0863919d62bb406088a70e7250a40a3827d15de153435284731b1e064412d8bc1229e43bc74740c18d06194c28885170b1a636432a80eb27e621cc5768701042e298c4cc87a5111e20dc3f388a30aa2200cba582b30d2a37cc6c7825b123a240c5e090ef126a29040604df38caa03ac5838ad505a25c4c89988db163928e63808d8f04b60ece87780c085672c3456d803f2e260ae473c8b2281831c044398a6914c629ac50e8d81191e11cc6c78e8f0b9e1f942ce914f004a15bca1681b9099e030403d4217a9ca4ae41d782bf0476085a0bac2b302ea5a7217ac11d288905d615981750eba0bd4b74875d30b50bd6b8b8e6485672bf43ae8d85056637cc1d987a502ea008c3cb875d114a22a41408a3922f621cc5318a6914c229ac53a8d811aca287417a8b87161e2d6c5ba901b251246d43f190b117da46342a791af1a3a02fc2f642f58b5a1d740d5981b15fe351c5348a3314c629d445487e1240645c458487e31e6a050c17a517b94720acc0ba83b300461d744398af71ff222a41e688a50fce))) (q (q (ReplayFast.packedGroup 6 0x5bb41a7974914d229845358a59136224245198d6500ae195435d8af12cce2bbaa36c02325d222dc7af8ffb109a51b2a9bc6c12cb10f1eb1880231c2654dca9c91eb00620f1c434886b0a225e4cb8a5539901a44540e59733304a1ef43dd97d704c654e2b99c33b0e324f54b11553795de008c40681ab0f425e740189115049a58c4a9b9653b04a1ef43dd97d704c60984a9cc519001e16ecb29803f0d821952a9bc75d0046478470987a110e629b44868a6b143a29846b28a69146624245318a75191e12fc17488370dfe21a443587192556003c0408a59063a2bc42cb966715fe0f34c0092e91c326484a2c916f0d0631bc3f091132a6e54e2b33cc8f143a29d457f980108361cb47b2c597324251645758c6f0fc225b49438f65267e2acab18c023101a0b74b18802d005603fcc8985c325760fb4b9982432e565c62b18c0232c726424b18563983562034018851131fe5ccc42688b6ac6306ac011880d0f425e74018962da7626402afecf0b116e144c9f155e5b2362d02ae9c513007d55262889518a8db18c42785459964625b458653d58102003a955c6bb001e02a4c6151e1804620343559159919a22d2824c08d289d39563ec891726720bec871872d0b95372e824911298bb08ecbc798dc93371f644df402380462c023d9d793252d1b56432910a8bf716b494b967505461444bc9402380462bf212cc5972109008e62e94592ba6008c3ce81f10f361d740d582591dd25b9c25f85fb29e61ecc36a9297205a32d4439868314c232148f046d59c121f145348a331a66293c5318a61190a262c6478aa516ee2d34194899b00ee4ce4bcf91e1315e33cc36a869504fa605c8ac47b3af3e12fc55387b306521ec4b398ea88bf712fcc7c94f30f6622741be85fb074e1f145528b4d2ed22c422fdc7b31caa1ecc5318a6914c2323c4c58a33190a26ac69985fb06524b8490c8dcb1a9611bc8f092ab315d395643a954906522a5a3d9d79f2c5a2d3c1fc87b2933721cc5318a6914c2262c5198c851356266cb3347b3954e2e2c1948dd114d23aa451987b29b972c74afe8b4c93370ca403b8dcb2672453c8f089c727a917ee54b8aa5064657f212cc1ab18ba5164ae980230f361d744cd8add15460ca443a8a6314da243412c8b5b0bf651b4016802f0a223952a36c2a328d917ee4c58c8f2c7263e45a58ce90b2e55fc58782d120aa1c9c72542598eba008c3cd95d318ba266ca2c8add15460ca443a8a63131629846428b8303561ec45a58077267217ec5ba82592cea2c3a12cc32905a24a248ef8de119e647f47258259226151b65ba8b2511de46e444f8bfd161d17ee50285fa933706acae980230f365cfc4cd802d005e1444b1c8e55b1fe15ec71388692cea39524cdc75d00461e6c3ce81f12ba6516462e81ab2e7e0a8c4cd96392c61266eb18870131f221cc5318a6914c2341c4cc8a33190a22741be8bfd28da266c3f78d3330ba5e545818b092d4e4d14b6495e4af2b0b44bca499b93362b82b9fc1ab18ba574c011879b0b665f6c151851131fe196426b84eb2e7d5f6e011879b2ba63174b1885fb835616cc11696390d4e1834bed865531be1bd426b85faaf2b47f4c65578f84764f82b78d59b2c5d44f614681a703dd421682a908498bb31748f1978e98bb008c3cd95d318ba44f427584e5113a63fc650513d80461e743cd95d318ba44f4b7883a719420ee41dd8511035614ec26b857b1c4e21a472a8659294a17fabc7c02315f55c0e2d9822d23bb02a4007513d8682006c46e81830c4e62048ee86ad27853176011913d2202008c62e978ea38718842ea4c5d8eba008c3ce81f10f3612fca2c913d1dd2470cb4580230f36189cb78875d0f3a07c425f9459227a3ba48e1979f0036574c3e28b2715be55245348a611466321462e8e890b0a2ff458851c3af3e2e0c5948ae117160c8c8e1513da8b2574c011879b227a2e145c98ae316565bc4b1886270fde1c040d5963931f22ff45a88b1505a23a245438a31130a26ac2cb84892e062d82a27c5ad289d44f6011913d2f1f23bc44a95d2aeff09a41338218a27b008c3cd913d2de20df4a2c95d30eba18e40d5963917fa63e4bbf8b2515ba2d2cc1b8b0f06460b4443a8bb514c6298403c898b1332321474488a919f607e2bbfc8730fde619289ed6f128b2574c011879b0eba2ca4570832310ea298c5308d07133232140d5963113372ca41be963917fa2c4c4cd83d305a261841ad88690d0644f262ec75d0e021fbc0d58c5cade32274ae956e9964a0c8c56e499b87a60dfc168899aa8b3574c9f480230f3651645c995d323822254b7488eea8b3574c9f495d3004658c4ae9945900461e6c25f879d03e21d74b78887314c23214bbf8ee92f3e58b444e83ad114e1f14790577f80461e6cb7495d2aec300b4c6c56f1913a06ac91b85850036189c278853b0a12143425e56e98356227491b96398b0a63faa2cd5d300461e6c3ce94592ba6008cb18c8ef112958b6bcf8b8316522a9c5c5832f2387470c75454598b661d7435386552c5a5164b188ee8ac5b62ccc7c84d30bf748842fd5459b0ae12fc0f883c528b258b48f19631b18e615ab16cb8316522a9c71f832f14c23214c638b8b2bfb470c7b55459affe16cc30686a71ec21954c2b8511246e51645cf9714abe30784af855d3aba62bfa33fc029141e) (ReplayFast.packedGroup 6 0xf3445d55f9864e2972aefce132c0d56a6a38867eaae7002c28e554baa962e3aaa4cb3116662b4c2cb8a388167008c70980b2aa732d2c5a296ef1661546601d803d10320fbc45d52e9a75a21ca8f0c5b30d76478428992e9103600fc5d7c6bb02ae054c5d7865aa75b298c8f5ca751de22bfa7b2c5c50e5d3bc6bd187cd2a9502ce059960099db0dfc19182d122112ebec61983a8b7f060437c441b868210ea059c0b32a72008c40680b3119e3bc420d85ad035647ac5e684210d5616fc01f969109d617522dfc023119e20343d095190586216a210c5ad039f19548fa85dc816716fc44a8421004602cc20d85bf175e1b0435586bf23d620340d58ced0f2e00fc4af81cf078606ec2d6800f2a924eb47b2554987862034bcc88b699db1e842c6885b057200fa5d7c02328a216fe20d81ab0166008c40688c1109a10841e18baf0f4216fc35f86c11162257c0dd98ff007e003c6768031010e4a5a676c84f19da08d4ab945bf8842213420d85ad0356008c40693f30caa63fc2df4d0581ea34141554baf8046230405984210786233420d81ab0f2e2ebc35f86c112be073c0dd803f21a616b40078ced00624eb607e80870bae04c4310818a99db08d4ad44baf8836434c21085ad0356008c40693f30caa16feba591f5252d138640695a7275a08ec3df84e10a2e4f8a210c41b0b5a008c5d792b90a7a06ec5e686c12df9106e011880d08361e5c21085bf119e0b0c42d91eb19da5466a2886bf0b1947ae016802f1ec933b640688cf0d5633b4a7188ba8b7f008c40685bf0842106c3cb91eb28a21afc360803f0572216c940858d046a5522a28c80d116947ae011880d0b7e1aac45a45bf8842106c3cb80b300461d7446088cd10e6298c5308d0714ea262c6b2946d0b7e4ba434186c10d76257c103848b0376003c02091eb30d260e43f1980115aa2c745a4832318a257e48d051eb970e13a45a941bb8e3214640dd45bf8eba02cc20d8797004623344398a63131629d4647842111820f0c42681ab101a22c4c7f93f30b7e257c38d911500765d2c0a6815723d612dc32a81312f625b3c63f859500d2081ca288b5315aa2c1cba882f88b7f008c458875d0166106c3cb84211182233442793f3109a06acc7f887314c629d4a36898b144a0f0ca8c800f007a3004b69828f096e195437f97b101fa52940188c7f04d606cc2df98391d8e31345a94ec798a22b322dfcaff2fd22ba2210c023101a57f440685bf084258e407f962d0482303c974442187d60fb4458895f29ca1082611c869020e3b1c9f0441b8046106c61155698dba5bfaa9cd4430045308e0118e1301661d74b408a6314ea308c011880d2ad222d43559538aad31d7401180b318462334b408a6314ea54e657f987930d1308e059953900462034b1c80ff2bbe308c35f95690046577c61186c10d7e203445898ed2c5b1ef4435837aabbf257c1f68c08aad330ac45b4c2380464ba46158517184554e60118e1300462ebc4069115039e0f0ca9c8513116a22dc3609799007d54e60118baf0786203488a81cf2b5208d46079519a7e65c6c9744baf804616fe406823b0f7a1efc28b8c2b1d7e4ba2059c0b303562ebcc5e8797035616b401185bf005e1444b1c87b28b7f16b44068031321216fcc0d86bb20152ebe05987a121a654645d78030aa33008c05987a10356434c406962d21a616b440685dd179a633480597930d821464b7e546d96826024c8d51e78dbe51628f0c6bb11693d96aa480309de30fa436088ba8167008c059841b901a233c289841a943f16e450f441b919e0f1ead68ef1116d02ce8f080231c2620343ae9631078e00b401595df0166609420d8797096e21cc5318a6114da29d46b2890d23ce18dcb558f6500120b7c0e3895f0d825d2c32a85951e464ba418e83cd28da2d4c5a48b1d160e411c54d546d90e6298c53a8207191e5144034831906fa594aa28ce190b9611ccc044f65801e02147b251e78056577c709808b1eca0b7cc154f65af6e003c60082e10caa019c34186bb0136081c88985ed23ce2d2a103c20716c5106e011880d01661ef4b1883c70056577ca28841b1eca002416f834f1e453d9600782e12a71106e3d084bf078e00ac011880d01661ef4a2896312bbe00b48f08e13106e1d74045946d05be257c360974b0caa16ccab492e9079a2bbc57f987915fe21d45318a75040e29b44868a6b143a29846b28a6914662424647841b32421cb438087e31ec951b604597b71802003c32a82e10d061aec033809b10e62bfc5318a6114ea3594a368207b0fa2c7c4b68b08816758c41e3802b2bbe4784011880d10d221ac38d8bcd2a321e5c007808501fa195432c80670d821aec3dc803f05724a044588299040e5ccc0595519aa32003ca9cc0853005546601581cd0f42008c3ae808b25560c64007812910e619540338a610d06026c6b28af128db444c57743c7ac6206ac01183c700621444c7f884d2a310f1e3ae80231c2647841e3887314c629d440691152a7221a438c946d179a1e5c0e582bf27da18dcb55966725d21b0401f8235053209ac0ea837d1cf65e92b33c3cd2a6e00fcbcc837d2ca62d2458e92671535594eb9c980115fd54e640691152ca551b63d084bf003a008c4069115049a1d7470991e110e6298cb1881ab106e1bfc434886b0e3251b41e6800f202e)) (q (ReplayFast.packedGroup 6 0x225492488d515f6547e5748af515d62ac4578875d0fb61f643808b0115de1fbc79b8e890d1e165ca8f8ead150e2a2c0eb84951ad2261450e9153009a4d845eb5791864a2a4ab2ac9591ab94aa69548b96aa930a4c0f7544d972a1fbc5ce535380765f6298bcb1716a62e745be8aab165a2b94bd39136a5630ce476650c78b5a186c2ea4d519aa21ce2166c473168508b63cf85b300de184c2fc84a3094e3d84c6190c71fce21bc329822d03d65c8c3da87b92f220fc414c82cd22c309941338318a0af165c23996ef145e1f6c3ec9352946b2df45b185970e022e545a08473092615cc82798671dbe1a3434889cf139a28946278c4d2dde096c8b0448d95fe12348b549a9914257b47a687d730ee2cf4b398e3a891b2bdc03796011ae22c0457f960100de35c43c9848d2caa28d44d487950f262ba4010827b18862bc45588a9315d62bd434796ea9887023c19f8623256128d630497b293532ba403788e12c021234b2a8d710f2a09ec19c906514b616b49f98cb522fa194c0078f5b02a6144416f8c43086d123603787932c0228d4bf487950eba1c04246931713522c245598b072d4e2c145818acf18c2124c23987e3063e0e547709167271a19e4c4b49a98e021e543c989a9156e2c6caa4905715a526a63ca944d2ea21c0446f87a50eba11ccb7c96cf1352590431498498ad21bcab7ccabb163e2b5c18f82d11915513655c8ad5163a291418f83d32df14c5e574806f0f2a580451a87932fd212343ae8aed15e2237c57798ab155e2ac460ac4931e6e2a4c98b89cf139a275c5758c8f190a313c6b2890d1b721f8c3f092870bde3052557c6291aed1236380806f0f265fa49af87a50f2a00843ae8639155e2c245598b072d4e2c1424991671eca2b3c24689cf13f64c5c2f58a950136437c0c1862901cd3d9619c8c451ad92abe380806f0f265fa49af87a50f2a1d74a268aaf156e2cc4aa48ad3144629cc4c482d1071606fc7388f6505f92abeb67985515e226a638087950eba124c57784730b2e459cc24897b135227b46748aaeb0ab237c3c9879500420d140c1862901ce1bec9e1815730a961661928c8a9353165c239875d262e273c4e68c8f189e35943f08e2b2dde641c6e7867b1122228c4d4584995222a3c16881bf12f6288c626544d86723114576944d15e160ae0c1862901ce4f0c0ab8436a89b62ac3808aef1adb11cc69f82cf12f6288c4f68c4d289a172a69fc473062a0c4c03481b31a7d2fce0d0800e97b3124c6b64a3580de1e4c5ec8a3516122c1c5828b0d3072607a51ac79315da2bd451a985b0f2a2bd43ae98490f2a2bd48da87e30eba2fcc3f0985914bd28d657a8a2f146a28cc53a8a1d15121f84c3c982ab0b729e46b4985b15e161265429848b0b71a3cc565849a36a1f8c3f0984894bf297c55d5859b0922a1c6b48c150d2a62b45785849a5122ac460ac701320e61242488bec97e7323c577987918292f6603787932ec104e63f187010fc211cc5ec8bf3189a3b847608a17145e2a1451388650dbe641c4548ec31b6204e467b57618b665d842d99857ae4e1952c24c73910022fb2c15d1b50fc6256c8d3582582da032ac0fc68f1c7560662d6861b301306ac2ea5353991e4d4c71556a388e65a8abf7c99315062ba2b40c00b015d59562d68cb50c365954b4085d8a6a74d4c2e557e98c1e5ece2d985f92ec3507c32954f9a9f22b9aba5d7b3170135e66bc8e18ae7f5a3c5be5353824219fa9a8c58918892ebe9f997d50ca901be0378afc91d32ddc0b68aa480df02cc03797fe8a07556c58f44ed865e2a42037c0b30f3a5cfc0118ce72e7e008c6398023175e20943f380b30f365cfc3ae850310d2165443685b90b5a16cc2dd887314c629a45308c8f1332293c5198d6526a22ba44748133001e063c0e397612cde06acc6c837d077a4d4c28898ff0cae1f042b484ed01d608948a5821915ea0c74bf7886306ba2bec5778aeb302e0f3c5788af718de01ba474c89d31b20efc28888e8a6a3140c2d685b32f625b3cc044503975e02cc3cd973f0caa194c3da851110de06ac44e98d9059e018c9a8974b2f6260242818e72845b630cc38822c98a7314c07a422d845a003a8bccaef159a374c5494bafae7e008c63980232e7e5fa43ae8baf10d222f48bc9647ac8e63628bcc5b310e6298c4cc83cd10d25b3cbd89819113a1ef41be9178b0031c0456e4bafae7e600401180b30f365fa4b6797b1175e60265778af730122bc2c0ccb0f160e2c24c04c7012ab52ebe5d78ae8a557017432a4bafa18e08b4c618f5f175e52a41e6803d15ea2bbc5668aeb226e2a4cbd692aab003631c32957f396520dfc57057e98b5a19548be93f32e66194a417c03b007220ba92dc03b24b55f96468937aaa1b543432957db894654cabd2d81115ad5e76b69803eaf2b208c7e6578f829a055c07357699126529c3eb838516515d2e2d9865502a2630aba4c335038e0c6ab9fd73f15fd5d1e19a9746ae7f02cc8b55739857a10cab99c5112e9545f68be8420ae37206c1f388baadfb307c01f56ab96965fecc905691a2122b32b40c14923e9599e1f383e929d200fab29ccb5252e054c8fa5639981e206c29e98faac632304a2851338e0219c44498a79144e1f84539899713e211cc62685c70b9e1f8c432859b06b60d640898193226502ce0598afcabfb) (ReplayFast.packedGroup 6 0x638e1a38f76b1bf2de458996b316be2ca459e83d317b14c262449308b19700bcc6c58c7913a04a41e058c19e722a2c50e8af50d1e62de36f8a9302da2baa6d9cb5b1b663612934cb1305a249a276fcb551dbe2e5a4cec3d31d122674a89514d96520f4c8a658ad96ca2ab45738b2f16fe0a945cb4edf96ca2e245bf91451dbe2d0ac55c85f1f921632c47d41d0459620e6f6822caa27544c56b52e7929203d28d6c96d25ce46b26aac8b51172144c40d8d54a08b2d545978ae7173a2c645bf9045155962065918dc7154137f62d18dfc9b971f7c338868f236a372aa6ec62b29b961c63149143868e2232152c37f05a2165c0b68077064244dc6e3914307a20f3c4c489911316359450e89af1e52103c5e082a521dd61b6bfa934f0f8161ae586983916122c64c34868f30cf449453956b98ce25ae2a8fcb49168a2c745aa8ad515360f4ca59d1b9211e34c2845d25b11793336098814d031508b61168afe92b3165c38089589917238c314908a845b08b48b54c15891215a4277422d845a01bc46f951f063a2bbc60a94b306720d0c1a28ccd2d9e420464596a7159e2acc54a83251609322e380964116662b5c6458abaa1032d6c56e8ac115464ccc59c4c15845a237c0378c150c1e221260acae915ee08b4a8f986715e21c0457788df00de165c60a833f2d9e27ac517986b210130562cb88df00de3b6460a986b91be162c3795867845a547c577806f15e2237c31286290b2e619460acb012c825b3c19e8aed156236a460a58659ae25802999c597064b0c94999585bb0b22aeac1dc07707160b442cb897b13da2624674872d05f93e6e161822104460684aa38f9b0879595e1618221044606840f7829505262174378843aac831c042cb89eb145e42068408aec92b32564840551f845a01bc46f8886a3ef46cc8fb835aa95b232c443422d845a2bfa51acb87172a1d7c30b862b146908b6116916a98d31f5cb59422d845a231c45c851329c62bfc11688c7117201bc443831d079a35c4634833f15ea3bc453f890d15d2443e5759047152531a611688c71172144c618881b00de3b646aa8d711dd231a47784d558b66184c01f815302ae60ec32d4c69ad9e314e53c89851ee6165caba499da21e2a1a4adcb9d16c65a2412c422d95fe45ac57b8af515fe31a42d9899d045a35544ad867118a62b324adc95b16a9355618e833f15de2ba4580867115d625b453f890d235a2a4a634c22d106e547c57a8aff1c8652b24cecc6915e9256e5838b1d15aa0b441e9865501d635544cc899d0fc21f8c5428a7f12b6406aa8fd87f2cad325e82a8a8498d308b46348b87171261fcc1b992114e632146988c9716b531a66348c9780de222c309976098d32bfcc3c822d106e52b2116c06f11c208b4634831d06860d14a688af52d9e325c442951f0c2655ac3388db0992f547c57f8671192d420638084730ec65bbc840964098d301bc634581f80ae049c04a5809868e222a899c76322653086167886518420c52bafd2390bcd52b6baf8ae8a08b0b448224c53863a18e4c048c53162e2c0cc34839514f227c44c692ff152a0d1cb6794ad05ed314ec04831d04f60d1c3808c52b0132c1ca8f8347301151ee69d92fe9d8f61a453c89850b2e51ec58f4c5396023cdc6298aab165a44dc5724c539e6e5b3cc34975114f229cc4c68985190a265c2ce930f2512229c1ac835b159a3b1c4018251221a314ac04cb5316aa2a6c58e8ad530d24b9c8dc575f96025d7c57f8af115d64d0c91f57d98e0211ccc36575f96a62d545a28b1d2d731a3ca5d5657961e2e1c5c4967d29762c92a9ccb0115da607c5784c8b8716322a6d8cda91b61325eb67951f04f65a9c5678c61192e2a52a8fc27b160d12367c180de845b31ac037c06f091a08b42d6889510fa6022a89cb09168a2d6458f913715393b7e24985731dbd53c615391cd837e568a8a6d6b9169d08b6246806f1bda01bc24691f100de4534c32822d2ea94536116848d00de1d748e687990f2a2bdcb67926924924532934cb83169e1c04b2b51cd845a123403798670f264734a6892492a3d4736c358b82a0af27c44e88d69143a172c93484ce9b0b1c043f797d929e2415ca9c95130fb61f642398573239a2c247448a87150a289c6c2553995ae616c5695057966e415c5ac5513960a2ccc10b8258a9e32d145a495132a71534613d8b0ea5fb1c04baf924929a209ecb848b092d4e2acc6308b0d16061fbc3478ead092a125c70e82a7063e53c4339866f25f953c6153831f0d1e1c04c41936308ea4bf6a7895a30fb64bf2a78c2d505a653c2bafc8372ebd595e5af96732cae56c2c36d1e50b8d36c6380827b29a22c1c5598b0518c22c3454a84731b622194770586b845a123403798670f262c4c5708ac52d661c04168897b131229149248b28b0cf01bc246941d0f3d08b6246806f0eba08b43cc986730ba2bda934d1530dc601a40089268845b08b457b585db0ba225492488d5229b2c043f7914d16122c1444d8b0ca29b1fbc79c8a87146254e457689d108e64532c33c06f30cb1e64bb0585da83a2beac2dc68f209d5fa6c7f98d8afb31fbc58d8b1f1646226ea8996ee845b01bc246941d0f3e08b457d92491136547c2d998c30c26194c2fc845b0ab64b5e28e802d294a195244dc8d50c4a226c96b9236845b01bc246941d045a)))) (q (q (q (ReplayFast.packedGroup 6 0x45b46c68c971601363646f87930b1636328b6cb1b20362d0a899c2b9310141ae1688b1d16aa2d4c1bf94bb07a6406c2998a85133247da12ccfc304b13f2e470834305863f2c367815b1f31096612c8af692b749245c34259b2021a0c174825929e241ac4ad8b6516be1fbc4528a8514ea5e949248b6292b72ba4577906b29e21a0c924859712b644cc5bc98fb16fd256ea26895aa0d71b0435f94f120d62c4c01f88cb07ce22dc412924916221f1c58b506ba9e21afc36096c111961a0c835916d007e0f9c45b8825249256528b6d249119645b45bc8b7d007e0f9c45b88252d5d45b62cb8345119644cca7194ad1d9a22dc3ae862b0fce3ab42498b40a29b0f9ca45506b8d821afc341924905a2232c8a68b5916c661f401f8a9d07160f9c03b8e7122da22dc53c815f05162634835843aad83232c01f83e7116e209492496c0a9e353c457456b5868a18ac95254f19b862bbc578914d95ea2bfc899c5972499446635f86c11b6700fc1f38c53918e206c45b425995d2640488c8aef18a61a0c1748639226609ec12c8f7b229a2d7c6d98b64a29b165c64b8b7f172e413c5a14f7b8c56006c3cc901f0d9e05640a78f7a992f325cc30425985d262b48a687ef04b144cec80911915de314c34186bf0d8244cc5788aeb15fe22fc57d96b505a200fc55894f1079a1f1445b882515f15ad67c38af5209e2bb2899d11915de2bc45758afb15260a9457a511995d26404577868322320b445808ff9150e5ad44c25119b202314c57791191d8e44cab7ccb3306fe5be2899c68318a60b445778e1316c62d042cb956ea233231c36086bf22662bac168837f30222d6401f8a9d26520f3488c58118b2e0dfc1688a391312371c549513385a22df45968aab007e0dfc88c881b1cb53b1e3c9862b1db1314e62994a715de2bc42cb924d15e9314e44782e918a62c24583983930d61a0c35f86c1118e00fc40d88b7051238ec582879310ad314e34182d118a63b1c8998597130a49345438b2320362dfa899c88f30fa2d94a5d8b1e9d8f0b443418639163a2d545a28b492976406c1e985330cee2a1c5428985133216542d196c5236603ac48b86591292157407a81330d9d314e62986bf0d822bbc463880d116e3b1c1e682e92ea2641c2cb981116b22c7c53c9133131a2ccc5228f8714bd641e168897b249a2624591803f148a0a2455f98818f2a215a763c2d1111e0ba4c40859730fa3b1c5ac588185d25d44168897b249a2624c404c5385a2314c7785903885e217ac80c22d15f963fe03c86730b9163ee3f79084b1df410c3ed8beb21de63b603c85c8a72316649c854f186fe53c248cc7ff123143ce2d690f2addf1d8cb7757858e325e12ad5c5992b555e7640e8713265634bc45a86c52f39627640e88c9116a1c4c35a989d116d4d063b293409cab1f6c72a4019864200620fcc55103f153c618f94f0abf70c84afd50f3a1e617527cdc8e51f355dc64509770a133165c84c511986424462c75d17115994f1635093c498b3228462c5167892e459ac2ad85519154cd61f09334afd70b74bf557bfaf7e39caa65c2432af51bbe37794cab1d31d84a1f53638ce64d8a980c771260104f6174813c83b71c340ed4a018dde2802a4ec3e12939638e3b29906ad5b00bcb56565982b65962bc2c8692f091fee38487faaa4f0034a934e298cba38a2a97c6bb2a5d48fe1a8923e9ec321b47b058df8b5645c2c60c82522f55f9635b97e482eb0af40ba453d8a7a306a490c70d12415f2616897c8992718146494c0d82b63032b46c2df2d1955962d89564b11f1d8443c561f8bc2587ac41c5ad0cb15c6e467971aafcf21a4bf356f78ac25bdaa87c03d2a1d4d5622a9354a49b0b44338924d1ce151fe1a0947eb0bb0f440b292b6aebf059436c975eb09f1a44b70c1650dbd076e3f981db0e75547e3f992df0e75544e3f88bc0aa0b0f5440188aaa4d30114c0a5057ad9e2612281c50316553e3e3f787db0ae61d7c453825715122a2c5688a91149e28740b688410dca1b8c8b9829f21de541212bc7ef0e021f643ed875f114e2a1c5428a2704ae31324ced84f166e2c6c5699137153108b6c47822d00de47c44ce97610b6647c430985fd1116194ca4d83c5223603546c2d2210ca92676c41822d2492623c447863931d226746c28f8f2a262c3c5a58b7516b660dcb3e8b3924d215cc2cb96e10eea11cc19f8a8720ae2a2aa89d88f045a620cc74899d24923e3c97ecaed0ed26172934d88f045a4924c4198e9133a547c7c7d8df17053616a8980b724d236cc6c28b0f16962dd456e98372cfa2ce42cb813d2dc215cc2398775150e27c44e88d692452172c267848b1f1d3616a518d84a4d349a4570499d80de2674c75822d097e63a4c419249311e4bf4574951f95ee4f66b8f8aef15e21fbc79c8a8d121a2a2c50e8a8731822bac57a8d690b2e1a3c8a985710ce6179c24a8a9302da4fec04e8701130a0b5c91c88fb053e246c12e840aa5fb2de45898b83169e5acc5af8b29154e59cc380816d20362a1c54589f11ad2261450e90430bce0b5c16c86e31e52125447b93d8933b620c116988f00de2674c7192a929a21d7c97e499db1d2620c1169249311e544a12cc2d1133a2c8c58f868f04b1544eb678ae92e3e547cb709513150e2a342cb8985121a1c04b5d58eb867e3ddac74d8831601) (ReplayFast.packedGroup 6 0x5fac1868066a09f4ec401880ff2fd5381e3b492ca848f48c4123483f913a0df441f48f98ae6472442048f5892a6312455c68f160120ee4f891788db31b041f688b885b72b3416d8aea82d305a436f440194322934420829f08021a543498bc131ca4722200ca87149a286420086e285b72bc416d8af68ae3059437144019156100442042db95ea23e4577954329e2505c16d868f0fde4d8c82786d90ae10b6e70384bf05b51b66558831f054e4cea16dcacb063e0a9c99d89b11432293447a868d0d221b643f98bc10fb21f6c41d90ef05b62faa36cc2a7063e1d7c42086d91c3a103a47ac31f054e4cec50c936311ea1fcc3f887d90fb620ec5f596990dc523d69b1831f054e4cec52681bf0e02165c3af87d910823ab43ed856d092a2fac48b891311ea25a44fd8a2f267e08048898bc1013e005a47ac9eb244e23d299dc1bf0b2e1d7c4f8896b131a1f6499d98ef040201dca15541795de23e4aa195752b625654703c7010b2e1d7c5a1904f1d261a3434889cf139a323c62798ef1c0e505cb7755b193a22bb4749c4931d2555d657788f92a8655d458095958d1e1fbc9b18570aaeb12fc9ec81f12a722a4a47cc8f915f5550e6f694f0aa7327c44a2898d003153c647c9614a97f00fca45c3ed25f94ff68fb8c2b25fa00fc952d2a505ca041c95d53d98c561e64c0452fd80721b040828c1b1812003c972c5192f0d4a96412824131821c6428c87c2a3ef1afc8b6d2ed0a2e208c88ccc3b18025dea2b8c7010b2e1d7c756849714322a1c2b89505268a4fba47cd41d11f1433e1728fbd2462524c03348f9959a2bfc5788aef219e2c042cb883722322dd4592987f1b9229e453989f12452321467a92f3180e34c423983d511f1446688c8af4a2cb22943f39008a2332bac34786710b2e372453c8a7314fa27c46b49229190a287460395050dba5d7c36f510f8e324ff27bbc7931eed433e438895b1fd7500446385132a863faa47cc68f0ce2165c6e48a7914fa27c450e904325e623e4a5f5085820a1952826c51932313fae46394011ecb4f8c45c4dcb9b96373692496149b97492411686ad0d520ce44718dcb007e3734ba54dcb95de08b435492490672238c3568dcb16c600fcaba8dcd85762044500843d188a4d7c42b4dcb845a1aa46e586ad0d06373271bcc45087937363808597007e2bb415d87631eca3abc2c490ce9b1b36345744dcb8f26237c312858b111a4e8c9dd4d8d95ee47c4578961515de08b435586a90d5a1a0cb8f8b0111522a1c01f8d6909d236345764c698446087c14381ee92b72bf44ad8c6915ee372c9248aff22d6492457f8aef1c6e37343c98af51ef719c4a9c4dcd9b9a08b471b86cf0aca155c76ec8e110a9373657788e124920ce4116815b02b2053c21b843b06fa2bc457f82c3045a1a0c2cb8edd2d6a2bd4010867101be224c0348dcc9dbb2bd4338889314f229f44f88d69143a386488986df01722a4a71bd2492c2a44641164dcb87f208b43418acf15ae2b6c71b8ae11ef62b9c3f788a5150e2a145458a75143a49246b48ad515ca372c3388edc9ef708b45678e3715c21afc36088cb29c600fc45b882515be4924af94e37a23209ec3ca8fca98d32bdc3808af715d22bc47bd895b045a2bbc6349085209a38dc7f58afb23c6443c19f964710d61c6c38c9143a7aa29627bdc22d18d2421471b8afb25fa3dec887d3d9160141362cb868315ce5b3c8268928a10b37b471b4f85867a3e1271bcc692c2930866478a7513d638dc61050578ce2165c4b68a7914fa27c46b48985143a4bcc70c915105b20b5c9b086df11e605b4497807a9df705b48b24c69845a31a4a0e868315fe2bac5809879297531a6a0e822d0d821afc4638c6915fe405440688b707de325e144828f250131a64638ec70f26221c18e8c69101a3bec45b4c6995fe3bc453f803f121a314c1e6910f15e9256e57e82599f860962234c1830c524f0a12cd90104b21aac35486ad0d0611a45a58b5b161e2e242cb9055150a325c4ad8b4b16b6165c58782d1130e327482b906b18d22a8c89f8b38a0af2c3c1c58b8905a225ec5399055150a2e0c8428893280e1f7c45485330fea41e264bd01b164925663ca914288d3640412c86ab0d521ab4341895916125a9c58c803f08d22c1c58482e9192e2c1424996cf2b61325eb538c6916261fbc4528a871dea2612234cb19160e18e48f88b0304da2c5c64b8b05092613a4ad8916713f635a416982d5191e2a1ca0288a91ed60f5c4818bc113c223dc28384691255325e1748d8d16261fbc4529057150d256612c91f1320209644ac8afe98d341ac3c9916c92b31ab435486ab0d062bbc4ac82d118d225ec4f58a73150a39c4a0387e30cf21f5c9728b9692b3325c577906b12b145b6312858b266200749dd506b9916060c1a286292d6a41aa4acc38b05a225643ca879322da2a7455d9859166545b6168859713de60ec2498a9892b30e2c16882e912b200fc54e8d8d1666007c7cd985a92b3238c168859712b225ec4f58a73150a39c4a0387e30cf245b49728b42a2db238c312858b26ce640c952506b8f2a00849e14f9b86863e6c9984c9785a21b4c31c906b192e2d9458f8b6329760f4c1bf86790cf6406c5438a85131a26144cc859d0b3617048d9835905fa246c0c988fa992f165c168898713d626ec54284e9007e)) (q (ReplayFast.packedGroup 6 0x39eec7a82e5020e00fc1e6828f06f222a41be8a8514ea39ea702c00f015e3d8a231c67120d1117e702973a812b2c0400c8795283a0b6c2d992ff05ba0cf412b886f2856030479181cb038e413c38e802d08c6117c04a831506fa2bfca5186832a8753c4c1f8a72a9e3224c3e6954aa94716ccb93865aa857007c2d982dd10de3f9c887942aa93b1d8c626547b8ce21b742b495b5007d50de16e910f0b663f9c4378f85001d50ae00798f5020e3e1467186bd1a4a00fca0dc2b904414bfe97f8018a7fb1f34b8752ff95de0b6c3ca8257283a2bd457f917f8ce241a457550e185c645fa834ca93159a51ec6e44f8db1122cb279bcf37150d36162d98d850bf934fe2d985f90bfa507c69f4f3793e22bfc5778a9325fe2b320f9caff1b922b3200ccb0100322bd4834801d05b64ff411686bd0d721a0c2d98ff92eaa2a1c5448a8b151a289c4e88a4f143a243457d90e10fde2bbc5748f370fae50dc7518aff091207cc57686130bfe448405795291b7e002452c887f112907ce3af87d90e0215cc7038e4908e63134c0b84cf0dc609c433981f3220e3e32890c4f709ea14e42c850e196ea2c94c1b8ac12b162a8a834cb0105b6185c00c93fd045a1a0cbaa833f11162bec7fc8a8714622bdc8f185b31fce16cca1589aa933b0cfc89044018ce22bfa00cd3fd045a1a0c16d85b30032184c67f96cf08022bec5808ff9150e25144c68a311f1e2bbc4ce89ab091217fc04d939e9f1f2c345a48b2315422b6c1bf8dc688031e6412bc3472241006600c96e300320b6c9fe822d0d06100400f96511e9a5d1447685b32f9a2a1c5428a2713e228c453a946d04ae3f9c19e8889110e17cca75875d08e61c0462681ab0366287c00782e106260c5c78e812f00d200c42e7977f20d261da200c8ed03e202dc30b83471aee2234ba2875d08025b8a00ccaf52ffe4ff4116868321c2006400f8ffd05b616cc7c78fe7112a0cf443e8c690366506c5c48b55165e2e5c5568b430e02528c0b68573189a5df4371541b95ee528c71e9125144538f6380872f08ce5fa200cd0e105b64ff411686bd0d0616cca0d8019091217fc0578dbf1c7a3d72a0dcaf527fa43841168ffd1f1e52746464f8f96022bbc12bcafb04ae2676a0d8b2484af267412b8b02933b2ba44ce83d31f1d43869fe822d1ffa1a0c16d834722425ffc3ae80b703e24384a4ec1ab2fd150ae24485ff0152003c0d58a1ea1c32c0457a840188022c0c58e8b251652095e58d8ad11e6e095a200caef15ee2bec3f7942b1fee2a1c5448a8b13a2293c50e840115a611cc2b990e1099e605c88386e288031fbc2008aeca8571fbc5828acf08031c04200541bb06e2a8c56e9137161d006650681f12f3e60f454389f1128a2634518941b191a00645a589ab169d0066bcf8ee9285612fca4e89ab16522de45708019154d52765ba8b251546006456e542badce528c39c541b9dd21d7439c96e6a82f13d422c9486a7fb2f7cbff53e1913a14ec5fe539f959a2bac57a93051525492e7248aeca3cb592c7bdc89d0a1a2ff2702c5b30bf217f422d8d3fa442196a611c24127c24ec428887be97bf2bbc16d8bdf111e5d143388c230e321c6c00796df1836041c67186830d7a34fc01f837d1c0934fe73497cc98470b6c2d9941728d616ccb3b4bdf85b62bfc69f886b17be041c7bd8ce306f263c461150df8c263f6e3cc88849ef72ff428893cc9a7f16cc63a886e880311cc2b987d90fb6100451389f113a2313426781b9002a506c4df4c7585c60b940dd800e85b70b6c5784c5d98ea224a602d1e51ba50b6e16d887112b64ff47bd82dd1fba0e8460283e5215263cc1b94c059ef60b6c19c887112b60b741d0831500d24ff46e188e118ba2d2c5ba8b89170e61fcb3e8e19180a323c1e68a17249610da62ecaef15ea165c7bd82db067221c44ad82dd07420c5403493fd11c252747ee8dc318ba3f6c1bc8373303e0f34b5a90df1a7e30145a14fdb9fb663ca62ec3a11fba3afc66d8c5d0399437e5a08d3f8e021d8c69f4f7ba7fa21c44ad8feb15ee2bbc57a93fd05b6370c57f88ab19b6238441b8f7b0f262b345808887063a165c8b387010ce2437c9cf8ab1268601dc4f689f3191e27c46988d67189e25ec4848a171d861f848b7849505aa4d0266dc8e10f2a336a9fecdcd05b53016338868f1152301470c53b3868a18ba99dc9f11ba90b6e16d8af093531b6401f42db85b650744d49600a153231c78f4d75b12a003a16dc9a92ca221c44ad8d4505b526a6438895b05b626a475f8feb1ae93afe16e871b048649dc3de880f007e04141bc9917276135d616d887112b60b7499d8d751f0a3fa4438895b05b60b7499d8d752e563e140ad8ebf27993e160838869184650ac32d4d678b2e359a6bad10f001d26a64d4887127fa256a4d4c87112b60b6c16e90a910d21c6438d8d452e8a23b40078f4d020e26a46ba8aff146a19c47c293b3184639b47f48fbd07e94ece08382dd27620c3428880671ffe196a7c2c8692c464ecc03485111c32196c4f686831dbf3214be68b00946b63cc0e6826927c126a67a69745067a3e14444862f146a19c476f89a928e942a6438895b05b60b7499d989910e2256c16d933b038e0724854533b90e2256c99d82daa85714449d854178b721464737533b85ba21bc88795a4a5970b7460d81071ffe) (ReplayFast.packedGroup 6 0x446c6ba8bdf0e8e20d47cf85890b06372c01f4f9f85ba237c89983f51f3d44ce46f904d05ba3e7e97f885a97bf0b6c88d8747106a2f7c7cf884507ea41360a6925e9f3f2f7c16d8747106a0fd40a6925f22360b6c3a38bdf07ea16246e5c10518365ebcc648655209a55ea5efc2db22361d1c41a88df17be21147988d8c97bf0b6c88d8747106a237c5ef8dcb10a236325efcd75020a2f7c162826704be0dda6e5c2db2f2e0b6c46f885a9b1b3e7c31486f297bf35d488d82db0e8e306c41a88df020a2f7c1a480b102ba2224378885a97bf0b6c3148179059520d66ba911b05b6237c6c68dcb07ea00ec0829133106a2f7c75f9658a2670b7442a85892762533c1bc4dcb85b6446c46f8d8d05ba35d48994d8d9aea446c16d88df1b1a372aa15c26706f14cce5b18b5316822b9456493331555363688d8d8d05b544ce89992ff858a097c1338372a267215c7988fc9007d3cc601d8d55106935d688d82db1aea1aa4356803f05721e5446f88850dce217a6bac2db2236237c3ca9871003e3cc415c9133067a088411181e10396306c6ba5133a2363cc401c82db11be4bfc88d8f3105b633ac15c82db11be1e54c38801f22662044a1582cf2bea237c578964115ed50de11998470ca950ae01c803d05222f941bd8373043a03fcbcd4f3185b6446c46f879530e23cc41fa803f0b063e7a798d11b0f2a0b6c46f803b020a3cc441a885527fb1624c6453a395e22bfc5778aeb15ee2bb456690bd092611cc3b1949e9e630b6c88d93a317be0b6c88d88df0f2a221c79882bf04220824a868c1b2f5e5964434886d209a06c2798c2db079a237c42b87e71602237c5788aef15ee2bb4b2084930ec63cc29d1c1050076237c3ca987118363554058883502ba22143788854a62f0a2442e52ffa57a44ca7cfc6f931c2061432a812d1f3d08ce60d823d046635d26e5c349110d363646f86291109096612c8d8d1b962b328fbcd6923ed4bf614592e5850a1ef2234c34508d14afe471834530554a0631492630f3e22128fbcb4d170213a459d51e7803e088a8f0c7d7154d446e16d9053a3e258527c2d1f12ca13cde97584089aab2f7c0828c1b1812003a5efc03900764b9216dc2db00321aec5ef88c723c235544424d8587ca22e25efc2db00321aec1168ded17be0b6c00c86bb045a37b46c28db1807e4a94b284d858076307c1f692fd105d2f7e8fb9650812b0aec42b4019812a00646c28dc32c01025616d801924920254ad09614812b006492482db012a08b435e86b90b6636144708cdb20a636c419c8fe7007e3cdc43582e117be003a79bd10f14b2204415d800f010a061c940828f087536c6a68827b307236c26c2cdcd003102661728107007e019c51f812f013102566c280952c012f7e28c97f4812b006416d85b317be025479b8f85208b43840074f858d7a1ae4c4f98f4812b0b6c2d9809521c253940074d859fbe0062060c1ef04410256c7a810707c60f84671803e80330254116868300320b6c060941d1b0a41143c9802116022bb47c28617067e446a8a1d6ab170d446e7fc8a8b143a2a1453a8a8713e22bfc57a8aef0ce2479c239815f2c4a173a822c99d16023e165778ff9151628745428a7515d62bfc57a8da98ce24bec0b691e69b0b0064060941d05b6025411686bd0d721a0c2d98795191a04e419e861316023fe46c291eb15093616577801f1ff22a1453a946d150e289c7f38c690366361457a8ff915162874a3d4d85970e1c04a4e40c185b60254116868300325074060975502731e5412b40c1a08a4c5c57a8ff9150a29d47219868812b006409c879305b6184c2d9941d1116025416e93a3067e21bca0b84a7094603546c280c115fe1c7434186bd007e06946d4837d2a863fc26d4c2dd30ea03fc51f40d58b660b7443790e1001e041c7c286bd2a7e00fc033830d147d025609c801905b6184c3c9888b283a02541a48da915fe2bd47f880d50d0660f45428a751ec72bbc73dc67127f903563098793111616cca4c85fd0bf2035425384a32236161c28e8652947f28fc1bc4da985b604e430980190f26222c04a8349283a16cc8708da90d061ae435e8f37001e2c0473d8afe9e6f1c6428c958310224afa667c37d199d36a62d994992e0617f209ccb010032507409c8da915fe3cdc341983d151628747b19888a0d3217c42a828b05893d8e57a8aef0ce2308e36f816d152504e616d81390b660b7400c90e1221e50dc35c86bd001e00fcab38c229b530b6c04a81390032507419f960105ba16cc870910f228504e65808019283a04e457a8aff22fe2bba09ccaeb15de2bd400c941d02722bfc3388da90d0660f45428a7503e536a604a8019283a0b6c57f8617004216cc2fc85fd283e02ac32d80ff1f060624074831d1ec504e604a80191b522bbca0e8af520d22bac6dc8138a0d32d4c555956b15ca2b245a08865064936a600c82db1e6e1ae435e86170b66438401f824124ee2f849f6800f015217fa09cc6711ec62c9458d8ab515a236a40df81389ec719c45768ab1159a07cc6d58473037e0e549c68a789e6f5d8416d4095812a2c0222fd539150d025622f82db00321e5404a8613191a095c78188d31b0a2bd43418f3715de118cc444f37970e2cb479b8bdc88bf0b6c00c8795012a184c2d9825721c23c0c4698aff08be1a0c35c86bd1c0a))) (q (q (ReplayFast.packedGroup 6 0x30ce1b6823303a65074171822d0f0e10941f1810507960f346198379034e1d543f3969b15ea229c5428a751ec62bfa619ceeb0e9700b47eb43cb86da074c116880b20110db611681d30f0e30041b6881505b61d4c32d84af2e590db60e98233045a1e1c842842483a708b46a181d306da0f2c1168651aca2145c40f8c3a86db08cc1b681d286df00f4bc6436d9802628c437836d001d074e32883cb2ca208b46c6878d0f1e0dbc171800d0012090c64585b3186604141bc94cb0e9606c413494ff03a5322e116908519153636119836f079608b421290852ca208b4212810507c60b8c1e6824306f21f0428893b129961f9c58088a7187f2a1453a8aeb15fe61e40f9436f8796594460082330caa041c1b798dc884b315c6928c3f0ea90f2e11997ff2a622272119c22d04661e1c60d83cb0b66487c6bf8ff31b190f2e1198c1b045a1e1c90f83cb007600f440a824d1b3a1d4c2578555001e0b8c0f18edd0f0e4bfc79743cb983608b43c383cb11c236341718dbd007e04141ba8887068a1094a8d4eaf8576205c42b43cba83a306c11687871b1a00341718dbd185a00fc405810524620dd41bd81a3034e1d5c25a83cb183b00b477543cb8796372c19f80b11839372e7bb8f229b1b306c1168787001e16e46bac6530caa04145fb8c56846708b41198fdf1b1a35d25e2c4af178935d66ba823319bb3f7cb28487d91ae3372119c22d046616cc60d8655243e21bc17195eb2e4d08ce1168d43046608b401e803b10fa1e346ce881f2ffd36367e3965090fb08cc6e5887d045a08cc6c696509b9700f401d85b92ffa194a43ec233090621f4ae1855b27c121f660d800f045a30e443e83ad226521f6119848310fa157c6e5487d846600ec60d822d1b1a003c05a8eaf187200843ad8f7d0762062404b889510fa0384b0b880e9d5f08b4119848305b61d4c6e5c55927c1363660d881f27e645ea119c2332ca235d61168d552cbd322ec169008986712d4c168276846708cc328cd430459117e25295268467117c1168c1b186619443c68c8b10da16e40078c2d106208ccbf38373075e4ed40e94c2d8eaa079c0d396948ca308b46198c1b0b2630b443685b9096a120c0078c4b106250dc32893e098971d6c13b81a72d25203e5938db925dd117e1168d43045a312c25f878f03e2306c6198c8b0b72003c0f18755106200e41459891101e2bec5758aef15ea2bc45808acd15f22a4c22f8e22991721bc329865519162fe2619cc2d10da48d4288889d1866195a616c86f185a2272625c22d1896350e60d921e989708b43c78c1b189616e432986551917116c0828c578eae2f943a94c4b896a30e40074bf788b6003a16dc55f0ab61d4a126c7550ac61d5a116c2db049a1aac11688c924f60fb41f595d3223520d619f8c4a901f1e641a3947c8fcb237c3ca9870849b0b6c126911b0d4e183ca9e97b28ddb47845554487829a1bea126c2db049a189488d879318ad11a695e931707e909661728d42849b0b6c438825905b6446c126846905ba3f741d08339062a1bb400f981f06f263cc3ca84868ddb322c95f8795004111a6126911b05b633ac46f86ed07c60f842e1802115fe11a401f874715de2fdc40787e510692fde6d58b011aea2fdc57c48358b061aa442e841d0df11bb688d82db19d6093441a803920d6170c9998aef0dda1f9c4088dab1aeb3ba457690812d46288c6278d5d15e11bb688d824d106a0b6c2e188df0dd92fde3fc90808ddb0aecb6d8589074a0d9c0c086ed006208cc5fb4835a2360b6c675883515fe1d1c798803f101e40525fbcbf72d5920d688d82db049a170c010883508d21d1c60d80b11eb200fc3f2c58311be5d0c0d586f903021f940184469b0aa1ab4234483585b6237c6458747183602c47ac9307007d170e46f87951f3661c400f448791be0d0cb2b9330849b446c16d8ceb11be20d401c8dcb05ba09344088291052e0a2c7748373276216246c68683090e1d74757448791be217a126c2db2236237c6ba8dcb106a09b46758487079a0a2414788570eba3fc482e85892762170c126979903662bfc5808ee915da2bbc6268a231456305c6428c9d14f622a457888b319f6165c3519409280a2fb282ed11b05b633ac41a8dcb1aea237c77b84869fe349dc75f935f0e324ec482e4487807a12ec16d9133276216249d18683225a1d742438ee91d5f3abc7f88af1307a1f348fb8a869d5f2d8c5a98b87173a2d04b8b8eaea25b0b6c89993b10b1244b2899c2dd1cda0dcc07f810731e661d2896c2db11be21526e5c83522360b6c6758dcb102258026e5c8351aea446c16d8ceb11be44b46e54f9f91be215a6e5cdcb0d0620d401e84bb1aea446c16d8ceb11be44cc3738f9f110944ce6e58683106a00f425d8d7522360b6c67588df10aa3e7e3ae848715fe2c045768aef307a51ec543448784824d7c243962d020e3e7a6e5c8351aea446c16d8ceb11be372c896c3cd16023bdc2b491329b97372c41a803d0976446c16d8ceb18364e8c8968f9f2c0151ee51396a2a74700e446f8d8c9b9720d488d82db11be3be46e5513395d62b34a5593a29b970b6c6e5858911be50dc07f904d80620ad442b4f9fa012287c0074dcb8072237c42e82891b192f7e1438856906b446c16d88df0e8e20d45ef88451b960fd46c64dcb908a41347984bdf85b6) (ReplayFast.packedGroup 6 0x3c2401f88cf11823e362d6981b252e175403486350106003c38a886f26920b3cb4e8ba31f1a433c88dc7790ef62ada867d6a114c6262c8678ae52cb60bea867d4b1072a2ed2840c58d10b133864628ce0a0d739cc28986ab0c6a594435f86c1082e1aac2d685dd01063ff400787150dce4f8282ed2d70ca530ce35f86c118653fc68c593cd2b9a315a7f5c8132ca13fa60f287589fb705ac2044f099e1200fa7ebc45b1fc13f2e25a87529f3f209c8454f9b8e2a12d27c2c8c720dd3dd64098c309edb05b454a4f63a46644827acc5ad2f553cc62d686bf1046145c7e6865b0e325cb2791c3cd1ee90b9e005800d05ce3f92775d25b07de3494a424edd8356222a289c513118e22fcb0a4eaf96521f5c5964e69a30a19626e5c61f19fd36d654086e28a27144c6d9c8952c29312e8c287be9353287cc66800e8a273fac4d48d710d56565c40688b70a26312c64b8db2935326a428996d49b1b188c93149a99b1a26a46c685ad007e1b0445c97312ca536ce61888b70d820fba6c6cd8d2daa565c785881b18a60a2442b85ad10b606ac2c685dd0a6a5e4a6d8d88d161d36362d690c70d565b2a6a1c61f1fb533762d6981d252d322e35f8d2c9897232c6258c8b229a00fc35f948c99172254b288c4b1196144c6d94c4b91961b049bd4c3f90424e1a619c4b518ad30b646a88848dcf0b6c22d8c568db3572c52c41a390421f0a04cc22d0132068c36083ed0db258a445f88c72ca1068e04c81a3118e5004ae94651801a00fc25a8829201917d619f8a50882f1c5c171803f185620a461641a38132068c35f822d082e22fc01f846987d6561220bc09903461afc6d8436d9052003c2528fe08347026411681d306da068c01f43cba9aa06221b6c22d1836487c60d822d0132074c01f822d1802003ca4c8bc483a70faca8441a3904e3b6c3284099845a068c0e987150e2e1c4c04c810502b61932123c2c510b1026611683cb0f0e074c38b88690346105c12388e119b631ac4438885068a487c1b686b90bea02621b6c6cf1fd218bc0f49554848f105c1e5941d045a1e1c0e987130e2e1c5443588690346487c0838247007a205c7f48a3f084611a43ac8d2506d911a62fb85f300ce0c3444544238e9662a220bc22d07961e1c0d188df082e3abc3a34417845a068c1e58787049a237c3548469082e00fc12c82851b69105e116921f03a50f2e11681d30e265ffa123c3f5048d0db6146825883a7068c11681d306da1e1c47083cb0d5a1af420b886d1a42221c7de834508460e947b6862e882f068c1e586ad045a0db43c381d30d7a3f2c0ad81050072105c4058c092541105e11681d306da0f2c01c81a30d5a1af4082815b0f0e3f2c20b946b0c9b00e400782e5048d105e4708787001a07a43ab84a51a424ecc44343cb845a068c1b68787047a0f2c6de803e8797074c116836d0f0e23840d1823d18ae0f2c36784b1084a105c326800e879708f4757958086db068c1e5810502b60db46048c0103460f2c0e9815b020a0db460486e7001e0b9451e851108d92ffe73488a48dcf0db428c846d079708b4b9a836d99ba074e0d18683045a074c3c3941d047a0db41718dbd007e1ab4082815b1f7a3024616837d0fce5a6c64588a486db08b40d181d30f0e08f4a0e8c012ee60f2c40594fd2c9203fc1b686e721a920c657896b70bcd0db6212836d007d0f2e11681d318025dcca0e81a307960414373800f1b1a08b40d181d3079650743c38c012ee61ab434187530fce5a6c61f88a487971e1c11e84250796003c01f864d846609621e5c787047a002c01f8c33102e0a2c7cf423d8ac215943a941d3834608b40e998a30796003417196791eba193411e803902b630244188c2d24ae312a1e5d8a317fe350c1e54d8d88b611b26a1d8a3001e628c8f243cb83a6068c11683cb10da16e42d9864d1a8608f401c815b06f630240d3883124b108f601f823d06f6109414b878d096a40326a1cc01079708b47f9822d2ee6074c0d183cb2ca24cb401f81050dce003c28c87bb03561d2450f4c338d9e57ac62b43cb8796074c0d1822d2ca230cc3678c57084a63d4af54c33aca25dcc0d181050dce003c60ec51908d91b9e0ac815b219d105e36795dd18ad091e123837a879708b40e981a30d5a1094ac0965106db208412087c304b25c62145c28b050e1d52126c6e70dd62212119c28d05221d520e9c1a3045a00f480785610aca1d4c3c781d328aa21ba0e9c03d007621b4600864d27fd068e1168d43034608b40e982330f0e237c40a9306846708b40e98233103e3f320e9c1a3045a074c3c388df049a0db400682e31b7a00fc08286550b66221431293fd096a1d5c0d3837b029a1be21b6c22d03a61e1c6008c1b1ae9093646f8787101643d4a7e92b9312a16cc4428625096908ce7c281a283a7414c0d1c22d1a8608b40e9878704660db4004800d05c636f40d1803b102a35fc1268d9d0ea6078c0d081a72b8600841fa80b51fba238442e841d082e10444468379091a18ba0d1c3cb045a074c3c3836d1b7a0b8c006941d04660f3421283e3020a42142d98c331dba12d46e581a327620ea42c382c5183a1d4442c4c1d86fa1d543f38d8c83470b8c004837903463074c3a4dcb80120cf40e38dca9dbb0b8c3c387530eae1f9c0d3837906fa3636b4d88a719172a1453a94f115fd)) (q (ReplayFast.packedGroup 6 0x21cc01f852b15da1db428986bb14d236042d684170d82067c7f587b308ce02ec29584cb101a02cc4af800f05c20224578868309263cd4264809b0ad2019c42c864f227114ae0cf8af6899706ec20b40bb8f66119c20b86bf0d563fac0cf85130166384c35d86c10d0616f47e681bb0e9202ec01f87a50c7209b42658b1b16662cdc5698b051b220c8c1bf82d114c62984683985d1d8629d44c589991aca57946ef82f90cea096c8c7891f120225e44a7825101ea5f22265c80d0c722bac3b6887314d23604536890d14d62874531898b14ea09b426590b10a562c2456b91b51bbe0c8c12d911117d62f042b58491099114ae3b6887314da24345348d8114c629d424984c90ad261a442c95b511221b6c14d902b081d132e4398a691b02298c4c58a7516b22c3456d96ff2eca377c191852b19f2096c33e40bb96fa2d045968b63007e2c5c572876d09263cd41368d9106460dfc1688bb514d261740218d810992132c2b580bb1bc51d2631c8b2516722d6c5ba8add170e2c3c3a48d9114c629845358d071d86257c4c589991aca28740078ddf091642c4020825b122e252471088f2943f287c4af8ff1001d3ff614288589fe316b47f892969fd7144c57e8bad8f661aec355819f175a2bda3d9c5130d761aac2d687b30c6a17523d9c417033e1aec35f84bb143e1b047e687b30a22416c7f547b38b5a1eca5d6c467175a2bb27f5d2970106023488b4bad8eda2eb27e6d2a5181d3e6e30e91d49f1b1d9c3b68b3c9b37144c57e4d7590e621dc3b096e89a2b341c61e4c93857e072c1114c3d90e630ce3b08af68a3b15a46f5441786c6067c2d684170ca6507c32a851d30525eca28ec5130a39306e0b291c8981b00fc04ac81b119e025220bc363082d1d2656e838b170d0f2621b83c9087514760cf980c882f144c0cf86bb30190a1e5318a6d14ea243497d986916fa2c5c59691b715c9067e0cf8287082e1aecb1487130b5a2f3432a965302a606ac2124417903a1c4c35d81d31f9a5bf2143c28706c7384cb004287aca2067c35d85ad0caa0a1c3299185084205449ce8cbb0962003c90f8f5d05be1472143c19f06c60a1c35d85ad0e92209c60d921f0caa35d408284168e931aec0e985ad183e41aa1b1c6bb0b5a345465a8c9302a212cc2588c3d20ba30ac7af4287833e1aec2d686530caa46141b182870e9260cc8be42878d760a1a1b1c5ad0d761954329851303a6306c08297fd1b35067e2d6819f06c61aac65a8bcd27e658a40a984b50baf34942924363833e0d8c2d685d72f56594cb1445d7833e207438983630a261afc3608c0f181a1d349a48e970bae30ca74bc81d0e263a5c28c84b51e7f3cfc2924e978e26068c762828f2655303635f86c10ca2067c389881d181e144c60684b500164352606ce9718ad067e0cf83630b5a30346738653230a594c45c88cd2ca13c26acd88769b5b22f47cf8dad0e2a1092752d02b194536b645e83ef1f3e0a4c25a875899bb2f144394c0d8a26067c1b185ad0ca64614c0d851d2ca63fac45e4bc58ef22bb2507c2bd08660814135451d8b5a194c8c28655112a231494b8421318e015c01d802f0a3a003438a8ea4909f29d4bd18afe8dcf20a4a848371916a0f9c4784287aca622f20cfc19f0d821afc4098371007e1d3428986ab1c26089c32883630bae12d43ac82871f1a120429c88588baf00842d6800b0e2a1b9c7f097930cb2114c2eb81092c8a606c1a58635024a037a3a6c8cf26ed0dc660781ab0d7e1b043288371001e144c3558363178a43ca1b8c1ab0a261aac0cf871500161e2c40986bf0d8219441b185ad30360dc49bb88b71fc60a4c3ad845b2f2619642eb81090c6a0494adf43718e2a384c40986c10b5a213c45883710eb60a34b048afe86e3002c22d874d0cb20a64084802b0495089e41481e50eaa3e6c3ac419f981e594428986ab06c65efc31a888f0d7e303438a84b50dfe0dc436086510d0616f431c8829001e4de43ac8041010607540f2929719ba0084b22848101fa148492080df063a4404b858dad10f629a45308a6b1aca2874b348af515f62bb4724848b23021a045058a0f11e600a416b822704b6067a606c3710d821afc1b185ad1866315c37384530f650dc635f86c1007e1afc36086510d560d8c28983710e2a06ac879800f178b4f6c94b437186c6144cbdf8e970b5a5bdc229845b0f650d8e1b18713103a4a946078fcd27c658a21b1c36306e23ac4b0047458e2a2f1401f43718d821afc32886ab1e120d8c1b8803f1c26144c2d68f0b001e233c1728107279a06ac51f851d30361d2a1b8c3631c261aac784878b1026144c6068c0f19b2213c0d585ad30361c5443782cf06e2193c22d875b051a0ddcb4e837d204e2be488487cd15c90dc638a84650cb21d341b8829886c73c241b181d30b5a32d43298c1b020a5ff43a296509b371d146cd8ee48e8b542c43787452cc622f21b1cf0903561b0435f803f0a261b0435f86510d5616b41b1800f020e33747f8d3db0ba90d8e28986ab0b5a0facac28f090f4620a47fe87152f52116c32c80ff27c223c429d83a5056e0d8c0184f098b5a3c24bd58f090d7e1b0487d84171fe141ae01f8653183641aa867c2bf10b13c2678481d30b5a19543298c1b020a00fc835c2db0e2e5c1a75cc1771d713c2628986bf0d821aac20b906b1026) (q (ReplayFast.packedGroup 6 0x63e405d4063affe16b408481a900c64e6cb4f40638176021c23f80632ffe0424c6c83708353144c05d808702121394031847f08f65ffcc6c82b109ce1f9c0d4800f182e1c6c16f8239039206c4b4381d5308a5174be941a9810e042415897ff035200fa273c08702120ac4bff80bb08f611fc0d4803f001e445460b42b1affe02ec23d81a904ef00e4bf0410980c602ec043847f2ffe16b435d86bf0d82287c1708089007e2094ab28fff00ce193c07e90230061018e031827702125ffcb4f8277021216b49cd40638a26018c13b82b12ffd139605d847f2ffe16b4b148713103a2f34b7a8bac80c709dc08480090176021cbff85130b5a19546398baf0a7a55948be806300ae302c29184e709c92f3e3bd8ac4975b349421291ef0eb509deb0a97ff0d7e0424360803f104a4a943418009010e02ec2898c732aca09dc57e96cf17422e8cb768a63131622740d5837d09ca2eb427382f900d2148a5d6ca6d121a29ac50e8ae115b62a44be58ad089cb2e841a68afd174622741be954718d22b345e78ae884ef02ec2d687131816016429184d109ca1d4a084d7ff143e04240d4c5ad1fa5042628980bb010e287c13b847f08f65ffc08481a92916003c60b802b2c9e2eb40498c24975b16b4bff80bb010e06a4084948b143e09dc2898621292e2eb2612c47f182e01bc5d085ad10e6298c534898b146653ac88a87e72852075457f8ced184a139c2ec4ceda02e2a0ca534c25838a087410f82bd0699305ec098cb4975b01bc5d084670c423d8c00d964f2d42298c51294eb0e022b3439781bf2cb61f5c56241a98176021c23d97e32ffd042628980bb010e287c13b8ba108fe11ecbff85ad0caa31cc084810501f2003c03780310e362274b67837d04ce09a443781a9175a0d3410d974d159a2ba457e8bcf90e6298c4c597b91dc52eb62d68ba1289e63ac0348ba9184904262d68a1f0caa021c05d847f2e0200c45e7810884ef02ec23f847b2ffe16b4b148713103a2f34b7a842523de09da50fc0bb2ffe021c36086bf20b611ecbef47b38d821afc40e8277181e003c26987b287bf21cc5348a3307be34dca3a43df9a6e2e1a1b8c513056320940c3c3711179021e04397ff0176144c2d68bcd27e6194c32a8511030e45c4c5e98cd00620ac49d39653001e58a438d82df039208e4b4381b1308a075480587e715fa5bc457b42b180724a940844187810e14ac05d4087982e1aecbff80bb0b5a33b40439171317a633494b97930a321444a4d879d00621b0435f97ff0176144c1ef803f001e08d438d82df2d7d021e60797ff104a1aec6768c170b5a4a5cbc9879d2936144428c80bb0baa18842898bad0d821afc1ef97df010e061c01882352c9e0ac4b678a1f07ce0a64507837d2d223886bf88acc99db303c60b8cec9b775b3c5d18acd15d24f7457f4cedaffe207438980bb0a2616b42ea929718165e4c02c8519001e1d240d48a6e982f3f34bff4badaffe144c2d692971f9a5e4c28898d918e629ee57e8a1f95d22b346768aea93670b8418a493186823f52295c5ad238614aa3d9d21f1b751e7622d8ffa8a5f14bc29486dc8e931e440f2836d0e2e1d5236dcb1714722b922c7c703171d10862528464882f3c9c44e43df8f3a4e820cfc427085a4f0a081caf51526609457540bb8a262bf405d8417033e040c4069158820716b420b80bb27e632d41ef8103001e3f9c05d819f0b5a105c5e686530a22163c65a83df02921bd430e893087bf02ec2d683df084113869f98bac833f067c2708417101a02ec45e85ad2f56594a270c417017613821efc417254a0f7ca5f419f833e1ecc20b80bb0b5a3f9c2d68baf0db518ce081865a87bf208c28b8c3b1e61067e1ef819f01765ecc3058f590a5716b4319865487bf287c1fc87b3136602ec3a485ad114229ec60b87e7007e04cc2958f8d10e6298c5348a75133238847728b3d166e2b4c58287dd134a195407596c52f9209e41ef4ee58fce3e344398a6914661f5cb778b5e9ca75bbc5ac4e2194662d04b778b62982f29ec50f80bb0e9200fc1f488bc981b37f44f54bad8ca65ccc32a4a7b882e16b45e64a1f8f6626cc05d8417033e144c4788a1f104629ec5d688b927e6055c25b8cba975b067c05d87b31366105c57b8f8d0f4a16b431c887314c629d44c58999175a2cf45a08b1b166e2b4c58287dd0fbe0dfc6ef91b505a225244b886551c4203acc0a4bad833e287c57b8f8d10e629a451987e7175a5bbc9fb4bad8f6626cc57f4a7b8e92105c5f78a1f8f6626cc28988f1017622d24d9c0bb082e16b463986530db62ebc38d889d06fa461443782cf17465a423d9c749082e1ecc41194be8f67105c05d95a7179e144c77247498176105c95280390db716b4210d7ab084102ee05d819f0a261b6c60787491726025605980948e93144c36d80bb18e6593236dc0bb0a26067c36086bf175a02cc60644bb90ca0d6a05dc513082e1afc3558feb101a067c05980bb181e58e47098b990d761b042d684bb303606ec265d18509021efc29c8ffc89772e1436d8b3f16c2124c5bd84bb0996287a36dc763167d132e2338b1515c62cac1c28b3f016606ec36d89b314f65dbc26584c9139e289423384811ca614e4ada46db982e360426485692b6a394a265cb2b0ad21b6c42c95b505362b1c856840e81771afc360852b0ec2) (ReplayFast.packedGroup 6 0x444c22386df0172125c09b9036856331cc03341b580c62d345a78c731f25049603393790e9a5942083c2b510e5019e03197ff1036019c1168c53118e1e1c77c40678d762bc403386bb00c6041c4ad8683044e049457781b51879078657a8aff20ae2ba20dac2e914c629845358d07056229d46b28a1d2286444c0da8b77164e2c445c7870120ad06d624a8497191e29d42cb826d0e1227ac02681b515fe19c497986df112614bc0f08ec31c3213a609b80b919ed07863389361309e13a20dacb23161a2df4a2c82d7281219e4c10412580c6089c03386bb020e256cbff88370d0606d42cb812514c6298453a914303c22ddc5888adf25922e3a0f0c7090db60784270c67130d1089e70997fe83c32b6c51c8b0c820f5ffc709969d2ffe384c35d97b500c65ffc70983eb044e12fc35d8067016620dc360868309c20b74083850310ee21cc18e956305723c2405a801b29ee324c111828d03c2413c1b9802d0622490a281d5f504da29845358d65143a111c57f87cd16ee2c9caa593610fc21f8cc8244e9872e2fb2270c12500c61a0cbff883700ce384c0da8227097e09b45318a6114d6323c6b28a1d088e444c57a84e10ce24bcc36e86df0a5e15042bb813717a11386bff836d9c262bfa0dacb49169a5ac458e8b4b15aa2d4c1ca83231b22298c5308a6d1a0e1f543e9898b1aca24347618901123e245c49a8983036a25ec2f382d505a6125447941b590ca168c6fe82f705f206d403e816d28890b963849056844f5ffc70980670d7609b4341826b044e2dec5b08b2b170a2cfc5cc867109d227ec6b48a751432224cc2783972709089e03197ff1c26019c35d826d0d06089c5ad8b59163e2cccc3e8b630eda21cc5318a6b14ea287444986df072e05949c2422784d6018cbff8e130d76019c3418597044e30f212cc7791671089e5308d6510561f34bdd4125974621da033c0630d765ffc34181251c26019c2728dbd06da041cafa82e9044e2e345bd8b6116562e6458a870320ad089e174881b04b2089a158ca6314c229d46b28447040d089e1138489200a1bfc57f8ef114f2341c439877b157e2ad4b729057156509660bf8489044f5ed422391eb13f5041e40d83eb020e096473682851e8a4ec2033d7ff1c26018c35f86bb044e019cb4e911b25d1019e03186bb0d7e5ffc11383eb265257d40338b8d1676552c88d84732e19019ebff83eb26521aecabc80630d76049435f97ff044e0fac99495f50d82194440d82b105ca5a5c88d806685cb462c05d8c568563018c35d81250d7e5ffc1f593292bea1b04328881b0eba06acb4e80678b2e0b74600868310e629846b29113088e026c24482b1020e019c0348d7b08e65722158cc01243e003c3ad8465051a193c1bd4125affe1afc35d8063024a13946de836d05620b9427096cf15d2140c5958b27163e40ac381955a8a07144c2818b8d15be41d456145038e06140a289cb6115ae41d455d45038b2e27ac7528afc85cb206c15c81e502fe0b9410e842389b22162172c81b1f020a6445888568563002c1f5810705ca4ca42118a3e824b018c35d97ff0d821afc3288c01044e0ac403184e10a261aecb67834b024a203cba687030a0614f4aad8afc8a7b5be456b412580421aec031862d0d821afc9e18189024a04ac01695bb0cb255cc7f14513962a2c445828c610e06363a270cb51163a2c1c56a907515710ac61f5932906960ac440787cd26650ac6010862d27860624092812b025a56ec1588374844f1e2c11344df8eee2ac21e1c8bf15fd0ad63b98afa8563017c7f1426b80c62bba11ac26d15f6539c4398a611aca298c64787c5169a2ddc5ae8b812052165c22391130fb6125c8218495122e2fb4050922711e5070e5308d65106105fe3c88fe8817711642414087969238645ac40638176018c04386ab119a4e2a07ec7131b39021e2d68087179a05fc07e8063101a138401f417f817605fc03185ad01fa195404393f3101a4a9401c91f521a616b42ec81c30a79073e01c803d2c521c4c212417f810e4a9401c85ad039e03f628980bb00c6139404380fd181e018c46780bb21a620342d682bb07ce413442e934b252e137c2ec40fd981e16b40bf80bb22e2144c35d808700c61394869880d1fce08d423d800f05c202242ec853d01fa0ac211ac5ad1fce4a9435d80bb0bba63344d4979306da1e720bfcc0f1b361b0405d8063010e29ec23d817f0316384c60b83c3056a08d461287b3001e1c6c67642358176018c0438a7b1c26305c1e1846721a600c411a97d704d61bfc38981b315ee1d849f2417faaca05fa15ad0d3056a257c018800f2092062c6124a7b982e144c2d68a7a99db0f0c6ba8a63131636ec03481310c9e5fd2612c0fd2351305e0319639010d2ebeab18874975b160442a4a1fa73600fa29ec031056a4062273c1e500360872272c78901650dc6815887685633ffc033427790261e243ac41a99e122bf2084c8cf057602cc42b408786c6018e03186ab017632d430c808700ae148a043d7ff0b5a018c35593f32ea65ffc03186ab196a02ec2d68bcd27e609dc30c8087007e003cb7a81492c521bd427180630d56339c2d697ff179a522c05d8619196a052437b88d107861bd42b485132c9e2e840a8950d0ca614449f99521205a2e8c0738875069629a452791150fce622cc96408780c6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2860338063014208b4a84818700c60284116882900ce3b6c61896508167002cbed40a195fa019c0e98109104a02cc0508af10b663d7c0c3806f051200e401e895f2e5e21649c491752556369a0c3c7132da502ce0338109104a02cc0c341098166074c03381cf2e36042411941e794ea2ba457f81e715d50a3e1c295d684672bdc70480632759042603180670142074c0598af1039e206c7af82932e3600f42d9810920ba31fc2558bc525d1073eb2880b38d82019c01e81d301665ffc639882504662e840e78f5f079a09ac031828f27121aecb97949b0a220f1436d806700de2bd457586e731b22e8a373c87314d6251c2d986e70c2a2a4c89b959c8dcf17f427c809b015200448648a928db7018c9f697b30c6e02a463f428f904a0a3a360c1d315d11afe1e2949b09d253b427746bb904a5b4c45e428f807200f4bd6423380ce02ccbff88252a121c4ca4840b39d6202ca0e9c0a107d6074c40d8f5f15e1074e57d81d3254a5fb20e9c06703a602cc95297fe839f2bc4050cafd039e019c11980a104d60a3cb8d8af715fe1d8457a8aeb10e6298c338869194ea0dc64b68ae8851f0284b0a423380ce0fac119881b117908d64398a63191e4cda119c0a1254a073c119837131a508ce05081cf254a09ac1198235254a2be211ac87314c629d4c698c8f0b2e0d44b088b9530ee29544498e19250a0bbc3e9955c8467028403383eb07f257620e7c0630142178401c80672a121b9c0e9882907ce0a4c14481cf275a08ccb4e41cfaa120a4c01e8713039e365474b423390e621dc784875d063a36b4a7b8ba6814308cc03380b30142070e6398aea8167206c059828e81432bec13680630bc208cc135823500ce01bc4ad8ba12ffe209457a81c315ee165c4398a63191e29b44868a691b020fe401c80a10d221a3457490431d262bb445e83cd0a260c74196959b1562006c77540a184da018c2f0823304d6256c0338af50b2e21cc5308d6514c6323c5358a1d144a01bc2f485e726c2125424b980520864fbc0b2809f01421b8c54985691c7a06cc99e8ab10676006c6c38c688a27144c5e041c390e6298c536890d14c235944c58af715ea070c34686c08387165c1fc85e703862ba211ac23515f9193e3e488f8846b09ac1f592a50b2e08cc031826d17423ba44398a6314d229846478a331aca1aec14893b5046a193c63786bf0b2e2ddc5c58adf0d2263bc5e046bf9dd221cc5348a3314c6323c2cb8a611aca193c63786bf15f61b06348859710e6298c6478bc131de2b3235fc7c516f1193e5c087cf0c9d1aee1f5865180ce22f2327cb8116ea2b74348868d0fa240a45f642358bc208d2147c8c11df20a3a2ddc1a503a113a6a4d9604851f206c46088ba84674de4575882900ce542414981d3021209ac1478eb115ea08cc2748b931e82470229ec59714c629b4647890d2086144a274c68d0d22165c1e6937904da13a42dd8afb15d22f043b9887314c629b4647890d2086144c5d182e11816478a289d2870a0747245f58381080d13a601e85e11052165c1e6826d0072487c00784250ca21d743a4887314c629b4647890d15d242ac5e09043250a0f0e1c08bea82131c54084875a846709ac033950905263ac457e8afb0ee621cc5308d65088e122429291e2821316e422d8652812b0a9cc6b4067981e1aec578823300c61a0c03392a5012a08b40848c532656232c13594a715d62bec031822d024a2bd4338896d14f229f44f88d69143a4bcc72486dd08ce2bb42b489772a6908ce033809500c608b408483c326550496389878f187d0426031822d0e26209436086bf0d760a4c14784250a4a1f0c3c694b4812b1aec578826b00ce02540928c73104a1a0c57a810907f209b457f952d03c319c45318a6114d6341c6478d65143a3b0c70c844722261b7436f854109d1025657e86bb15e2019c3898825012a21cc3ae81b584661ef204ac09504d5049603186bb024a06d43418067254a256c5778af115d62ba457b8503079621cc43b8733064607821e5c3cb14c5140e22389fb079729d415843718ece2bea158caff03cf61e44b641b59c26019c092826b03ce21ac38c871b1742003c57580630d76019c952895b10e629846b28a6b143a29b44868a63131606d457880630d061aec1368067254a256c57480410d82165c8898af501364d841b88af7092e601457d82b1063a0cb4acd83cb156202047bf42b185623874c2e437195ee070e24b81c283cf04945d0826b024a079a158cbc11bc629940b6866f21de47241c0840e83cf2bac0da86bb15e2018c34186bb04da019c952895b10e629846b28ae914da2434531898b104a2bd457b84972c8e070e88996cf17462b341bf91fd05f244448c78de2836b018c34186bb00ce4a944ad81c310e5049657e80670e26209409288730eba30fc119875506e21f0c0f398be824b09ac35d8af1012b019c5308d650e262094341844709123cfa033c06300ce025411688cb26ed025603386bb00c604940da895b19c2025453341b5824a019c04a86bb036a2d740338b5f18e657ba0dac12500ce0254092806300ce0fe41368683036a0ac42818b79171661cc5ca8b830e122e842cb887314c629a45308a6b1a0e323c5198d65143a3b0c70c8c6f222613a436f450387f258445bb8b812a962eac5318a6114d6323c6b28a1d1c32) (ReplayFast.packedGroup 6 0xb345c54bcd90d6367c5e34ba381a603441a0801b05861e5ca7b947f03422c4462282cd0b0e38e4007871d1056559c42c42cd838e185431080d10c4e18ac04d8ba3001e0b3423c8bcd178d0b360e38ba3001e1854068834100360edc6cf886d016a055c75c8213059a58ca5e6c01b0f2e161c16684f29747185431080d10c4e18ac04d834100360b846cf8bc70f2e161c1668ba2978f2e84af68f4d2e8a593c2cb887314c235942f496d928dd2e8e0e384f308ce0f1423c800f05c201846cf8ba305862164110829503dd2e8e5d095ed1e9a5d14b279651281639bc5c6d4a10cba2dc25c5c6152c8a072c06880d3188a04c40184b1181822b0e01e8039056e0884692843294f70d0400d8fc109ee13d40be853914e33114b0e8030859b0d0400d82cd0152129c25180ab001e362401f42cd8682006c166822128fe0684533c1ef007a00e453342cd8912026c1a082c3056e29ec21584312e9253747e08ba114e2189c43682e11fc6003c22d84a10ca620cc8128d632c2e0b3253dc09b0682006c70d8a7105c20b7c63480b5060a055c0bb843694e30b0c1a08d9f1742593caf692991e9a464c214944694cf12f400580b491e3528457f48ad903e5942415c0a70f6b05dc7bf479d86520b54a31474d94c629845358c8f1aca2874715931d0dba119c98447498b5e16c40074733858a0a1414483728d7f0edc65746bbac3617f2355d7731fe65732346cbd50b95194645688af02b914f60318b0088372bec20d87732381106e03186830f8a0b365c891cf17190ac61668b5480c7106c29e82b100c61aaca288afa8c6729c442b42b18562584a29ec063119a2bec03188c32c25106e80a841a8a272ad41988a9688370ac457f4371905222d2158cce700c50286ba88ace80df05dc20d40678a7a07a2031c06f00ce018c1168371103a22d446596290132028492282b100c601bc04c80a100ce08b41b89629103a22d446583ef27e61c4c289878d0eaa14f4a9b451380c601bc033822d06e220749f987130142144c25a85250ea64a7c29ec1a70f790dc6031806f045a0dc40338f752ca1144e0318099045a322c4658f9e87bf1e3c70d43cb88b612d21b8c06300de019c1168edb103a1aea11ac9bb0bd501be57e806f046a16cc5e69601046a01bc03380a106e2338c976916d18e649121b8c067046a30a4bff423580de0f2c2d9863300ce028401f853d046a0fa41b88f5f0fce2e841ef84890a2508d6319806f0b66019c050803f07963c4c11a463380de16cc050803f2a0614f41e580672c622e84031806f1ebe31cc050803f0ca254bc65d8519013602ac31996ed14d6251c9cf8aee8ca314f41e580672c622e840378f5f0fce122432846338b664dac7f387b50c66003a328cc8315ed14f603380a100de0f2c2d9803f2a0658a21e5c06f00ce02842d9803f0796144e65d81510ca90f2e033806f014200fc2898f5f07961f9c2448af71dd21d8473e43cb80ce01bc050803f0a260f2c41595e12ca1144e2d98f128797019c97b97fe856316cc32a406f95fa1d340378bcd10d25e5211ac8bd258e22e2037c06300de1ccc11a82b129c608d4031806f00ce1d3439982b106e245ac0378afe86e3233cc0542b195ee2bac574879d056108d6031806f0e661d3405080672c522074389803f116a0fa49f994a9029a23c4577823521ea1d5425a8aeb06e22ba41e588771e120c745d281e3079f4f547bf4371974621dc5318a7515fe2bd4338826b86e22baa11ac713103a1e243c584b50f7a14940ffc1a703d101be033874d0e6601bc4118c73211501be5788c730e9a019cb1881ff103a2e84050873304d621cc5308d6514d228cc03787e715d62bd457b8ae9007e1b9cb7794290e022bb40ea8739091208d41e7827103b22ac4289831d0e92566a289ca6d121a4a0a11ac0670e9a165c9f98af510e6298c647904302662bec536890d1782249c4918963046a14f419685128a7b018c55881dd0d7e063c0078c010c65144e153840f0fb605ac5f541ff8e9a019c32893f304d614f425e873300ce01bc2cb874d18e602841f796d102660f34b188063174221cc5318a6914c229b464789091b0235944868aeb15ea2bdc57d8ae90dce3a4c8218aed0d7e13a45d28ab10022144c15381d903fd14f63a6871304d6165c033865118e6028439983ef27e60f34b188aeb15ea2bec3b9887314c629845368c8f1aca2434821853d0eaa1d4c24484470d1a299c5d18ba503c63a2a533c133250e4724941453d84d61d3403396310e6619441e68c7301420fbc9f98afb0ee621cc536890d15d22bd4575813314ce12d429e87911749299e033874d18e6028439983ef27e60f342928a670e9a019c63996311c3a42aa533c1e32cb114f63b9887314c6323c536890d250e165c8218a611aca122425a84470bd61e443468ab10a7a4724686893b081a028c36b804319491cce3a680a100ce1ccc4118c2b1aaa00fa399c06701421ccc45e803f0a2e44624d4d47f034207ba4bbc7030ee64a3a4adc813119e22d2415c8bd1172204c478480f9c122dd23d9c71714b11e766688e088e9b089cb00474980365742373c4970dcd1cce1f688bc8dcf1a3422346db88e635ea360c6c1179e2e4a360c7770ee62b1a35dceb12ffd08ce3e28b3a83a7061c5c981cf8ef22cf20c3c7730eea2cfa084cbc71691)) (q (ReplayFast.packedGroup 6 0x1d743cb87910f32008c278846702e90b365318a6b191e287453386df29422d4a0bad64f1e9a35ec2cc80d396e21f5c5b640cd80ba24c40bb801b068203940408da301660544c6a801b06820174498817702a2368c06680d282a3071caf8803e81a7006c1a0805d27aa0392066c0b30b6a17fa059c6c900c61b3a053c30910dd017602e80a731be02a405580d101660b3400784a30b6a54cc02e80d302a21e6401180a731be034405980a9059a003c2518c55076e02ac00d80cd007e1b3415b88dd324d033601e855703de13c40ba8479006102ce0668459014e02ac05480d302a21e64011805d01a2042c1a0801b082a134c3ee82b7052608640ba81c70062003c23c850f094602cc23247dd807e0fdc25383a105ba0de411d82430062003c23c8fd089a702ac05483410b6a003c0e395f124460fda20ac3e7007e129c36183fd291e3d842da84152b12003a22cd6f302a10ff636185f881a30d04045817d1f8102ce05385b5094602ac06981510f32008c02e801b10d6116405984f10aae00fc69283e702ea1b342c283fc819b054405380ab01521e5c02e83410036134c3ee84a30b6a13c4066853508ca1c64b2840cd80ba0d040668fc102fa29c2066c3410116033406847dda6da003c0e395f1007e129c278857b188a0c4a269c0a7015602a406983410036134c066817d0fba00fc5388479001e071caf847dd807a1f74006847903de22be0ba80308fbb4db4aa644d3814e637c0a884670f32034c05580230f2e1d7402e834100363f04034808b01a211e4b91818f038e57c401f84d31e9a593c45788e72e8a10dc43983a11af65d646c18a6110c216642cd8a7916e22db487587dc915f1abc7b844d38d86573cb2840a78682029c04784bdaa9e45c2053c0d302a21e6401187970eba017404d83410036029c9e180b502be060c06682e11b3e0f16ba283c5168a2d445a389f925e90f16ba283c516de2d84aaf8685121e4bd21e2c87314c235945e7957d10e629ac50e8a611aca298c647929925ea12245b894a125e63d54372402380c6008a053c15101a601741a0801b0076029c0bb8fc101160f1426984d7097a116c0ab853b01a10f160ab80d100d21e643cb875d01360f14b91847909e215a42c2853530624fa445743c582ae03440ac87990f2e1d7404d82cd1ee20f142788569293660c4457d745115e21cc5318a61191e35945338b4525ea2d1a533c41d171a1722457cb5116de2d84242d2f5150238a21e2c2cd01360f14c1897dd06fa22ba20ec5990b2e2d5a166c1c705be0edcb37415181a6017400d841d007602ac0bb944702a20034a44415180ba0d0420e81771f82022c05580d3003600ec0a881572e460b3463484f506120c449f5845b14260dd4c369670883b034c02e809b0682006c2428fc114f6060c0be8cff14ce00fc253901f0ac6155405a84f900120b846cf8c6903de072c1108031058610c420e847f11762f1a533c05d14f6034c1a0801b056e51fc11081c714ce02a4c6a448581a601741a0801b011e020404580cd083e5c8c16684f5094602d220fc00d038e361c01f80b5094e521a166d72308f2311401882bd1621034e02e834100361e445e880d3007e12a453d84f7011e02042ac94171a5602d2069c7910682006ca63805d014e055c0bb800f1f82129404584f709ea14e4068cc452e7200c202ec341003618ac31386210c2a0b343c894c701a200ec5d1837d076e311402e8bcc81a3006c1a082cd0f222f4420f80d101a6185431086270c5600fc2548b8b188a121418d82030eae21acba34485988a1e445e8803f095202d400582e11b3e121421e84f30b02239a5c5c2cd0f22006c02e8b8a97a3079415b8220979b026c053800f243e1294b1984f30b72161c4574ba381a20b343c883410036531c069831b158600fc0538157001e487c21984a504061d5a5c5c4a900c315ec279405d81a20b3420f87910682006ca6380d30c2a1884313862b08f2003c170882b00c201746cf8315078a1e441be83a1171608840f283f70876239c61b90189717026c1618659115d107e16687910c2a188406886270c56026c1a08063083e0c6ca3f837d076e0b0c457cba317162e548fd8b98883f185416687910682006ca6386210c4e22bc1be83b7188a2f3415b8203083d2f360318791013608840f28bcd07d20564af0962920a22e2e5c58a791ad21f5c5e7cb6d16f24bd45af4bcd80c600fcade84a90af603f4279846710b24144a508b8b1e9a29e44f89634915f0b343c880d10682006ca6380d30c2a2b0c20f820317a210ca20fd553007e029c007921f27010b3616683410c56189c06886210c2a034c00d8bcd181e23145e7831b00c6107c219821322d61d365c38b9916a62d8c5be8b711c121974342874c883f303c4628bcf0636072cba488b1115e0f9c1f4841f007e5914588813109d6136c01885670a165942607c43717a30fa44d980b4979f233c65b4bcd859a018c1a080d30c2a1884313862b01360df41db8bcf179a0b0c4678da529ee35641f48d24979b2e845e64bcf80c61d743cb8bcdaeae2e8e5318a6114ea35945c58b6316fa4bd45b84b8ba942224a166c34101a2185431086270c56026c5d182cd06360df41db8ba11e9a5d14b27887314c6298453a8d6528de19c444942cd8682026c315862701a2188430a8ba3179a) (ReplayFast.packedGroup 6 0xf8c1f488db11ca188430a80df012e016ca9180610ea213548674061ad9e056c1e684f30ad2212480290f50dfe5a6c50f902511522a1c5428a8b130a29d450e841d16a65284ab4405d8036006416183412c7651fc0f181d080330d0400d805d086203343c88bd1298e05d40188019058658eca3f8061007e05dc06f8081018212945f940618b0e205442c4019803218849f4817500ba033400d83410f222f44313806105c20204415803f1efe12a427480d90442067c1d0914b02a2006c066879106822f440308081105600fc9f488ac833f0d04030808113650366214831480c303341a0801b0f22531c03084a5001d01862188175006203341a0801b0f22531c5e8805d001e01843da801901b210c40ba8031003603343c886210c4e13a49f4834117a218ac38a80610eae067c1888203086610f41f488e6833f4fa40ba80cd0682006c3c894c71aae5474b284175819a1e440cf40d190d621b423240cda7d2006431586150c42189c02e8341019a01a47bf815f05260b841e280d1058653dc0ba831481a30334034834100ba006431586270c42185400d8f7f02be0f1406881b317420c6c5c38b9916a62df43a688730e02018c53593e52d1228742e286de86370d040668069003218ac5d0862700ba3dfc0af86210c2a0c6c0318f4d2c9e5d14439867114d62874b6c86de86370d040668069003218ac5d0862700ba188430a8f7f02be5d14b27887314d6287418d429380ba0d0406680691efe057c00c86210c5618543138293078b1d743cb80232e8a593c4398a6b143a0c6c5a98b6316e219746be431ba9421b7c579868529010a4e02e8341019a01a47bf8177086229c400d80d1038e0a4c11082b7001e018623c8061007d0a4e02e8341019a01a47bf8177086229c400d800f08f20a4c692806189420182149c0190c56189c02e8341019a01a47bf817701a2080c0ba8293086229c421a82cd11ce0a547a242938032185431382cd007a0a5414980b3117905d6066806901a2080c02e83411efe10b4166829510ae5852068c05d06823dfc18d842928fd033602e801b068203340af80df01020064310862b0c2a189c068848902ea2e847a6964f2bda5d142cb887314c6323c20085c882eb10c41a082c30f2e53dc060947f001a2fca068c0cd02be0064310862b0c2a189c00d80d100c611640ba82c317425d143a683c51f3a2d445b7841516c111663ae87972e8a0f145a88b6f16c2557c20ac6851acd0f164398a6314c2323c6b28a67168a4c745a3417582ea0b32068c6150c42189c3158341078a075406882c329ed03465d08f4d2c9e57b4ba2859710e6298c5308c8f1aca172436b8446819b006430a86210c4e18ac1a080cd0912136c26a80d1058653dc0ea83c5119e3c1c16643c5878a2d8420a8b5a878b0f145a88b9916f659fc3388d66878b0f145a584158ec238246408d34878b165c1e28459101e165c22c84d3082a27ea269c4471c121a3c5c4445994c6105664785c90ec261fa1e2c87314c629a46478a330b9234d4c3f40d181a22e840318f4d2c9e57b4ba288730b2e298c5308c8f1aca172422386712d1103362188415019a00f400c86150c42189c315801b078910c602e8341011605f47bf4415803600e400c86150c42189c31583c5878a0b341e2829b058603445d080631e9a593caf6974510e6165ca758a6314d235ec6478a4f08ce172427998730ce215a4a268840859b0d0400d89a90441033600c86150c42189c315834100360334040803f14e20adc16683c58f2e008c06842cd807e08845f2828d1e8a13a40a8c7bf2ca1033600c862b019a0544011803f02eb017400d834101be0adc561831128fd054600c86150c42189c31581510f2e03420a8c01b0682054400c86150c42189c31580d101830d0400d8c93018200c2066c01b0682054400c86150c42189c31580d914e20334068879701810346ba28ba102ea21cc53182cd191e299c81d40cd8c4e185405986210c56006c01180c109d25bea060c01b0b0e13cc23c800e803301741a0801b01ca368c068893100d2023c040815f02ee4fa406680c102a2105421884d3078a018c00c802308b1134e060805d126205dc00d83410f222f4401f43c5878a11669dd84f5224214e46498030878b1e5c3cc83c48863017400d834101ca0204066893102ee03040a8841527d2057c04780691b46003c22e845b0ca610c43cc845888630174498801b0682039404080d127d20334060817702a2105400784a5277631a40e580310b0e585220ad8d50c010306066805d2b6e10c406693e900360d0402e80e50102023c03480d11b46030403180190046105426982bd006215ec28484f908ce194cb278ba11e9a16546bd44d38862017400d8da30682039404780630032008c04080d1044251fc0d0800f0396300425094172c6600c2218c0d100361e4425484f70af600c40cfc1cb057a51fa060c03d00ba24c40bb83410036134c3cc8f87033e10c4b4680c089a74fa402e893102be006c1a080e50102023c0348da308b20f1420ac34100360b0c2c0822128fe13dc0d084a1001d0f16ba28ba102ea10541e244598eba1e5c1e2974502ea10564398a6314c20b346478d6514ce2d145a385e5263905d65a88b6f16c2557c5338685120903369f4805d00360d04072808f00d2033480f85610aae))) (q (q (ReplayFast.packedGroup 6 0xb7c2ee8db708a6003a180c9ad0c3e1d443c38c6b110e0c3418089b30a1127e62298db6936726cc0179161315514263c389ad0c3e18243a8941d0bba4a5c2d7850921ea5cfc8d28afe936741a429c98ab27920a2c16249ad8ea226a40318e1311e126a6a0e81e6920b27c4250cf150b8d079e3c381e7133a00743a88c6b109224144788aff09422cbc5aa8aad16e605b42cc877d12da2c64b4d8713101624e6bb987bd04862ee23becb5514f229f44f88a1d0b8e1b9415885691c9d12863a888f10f0e267463584a1152e2ad458e8b210b321df487a98888efb12242558b1b00261df42398c9089431e1c4ce8a930ea223c40b68aef21422bcc2cc86df142e27a432184a12c0124163c38c6b0ea2079c4ce8099120a24e24a6c71326d524e65758db9080124164248e4315fd234e5a481090b8d019e389880b265a019c3aa44a18e26202c86641e78ea22bd4578878718d6079c04c8751204a12844698aeb083a24e45778aff15262bcc2fa890515da34c4706847321320a041eb854525e6248c4f8943a92731e1c5ce8b55155a17d415892f32d3627b460190f4920b2a2c50e8a871ad227c43a888f1083a1e1c19f85f5004217a42f386df013612240af90f501be01a43a786c92be9234e0f3809909421d44478878718d61074812884915d622b6578816d0dbe28546428a1714ea28644f88aef16022bfc67a90430fc65f3c69844a191a632e20f3d41d0f0e31ac3a896b7094217d4577884903ce2ab454a8a97153a5ae455548498ea22bd20f3d84110922c0469881e7150921265b196d716ca2c7c5848db9235912863a8878718d6212419f8df109422dfc5ce8b550ce220aa250c8ad15ea61043478d31150e35a425085e6915b2d8cb6b8b4516663b4c10348498ea21e1c635862f25a6095c8e3831d10922d8cb6b8a9d16ca2c7c8d68b0890932124250c48909412126577984115fe19c4415868f1a6231b4223482b85622cbc58c96831a7625b23a8cceb0f0e237c70d8751001a1c54b00880b105520ce8a28063083920ae3aa81e90516215a407caeb276e2bfa3a8c78711be32b444286250a121d423eec37906e6054c95e47b5879a0dccc204509896a570c284475199d61e1c250d0f52c011076250841d16891d3e5b8874d8f9a2daa364d2d10b9617962398b408b8b16248344509902a2152250c41d1e91116654e8b591c622c7a20acb2d0cce2c72200caf515d62c0457f8a93235a2ba2164c03903d1095e44288df15e907ce3ca8c8c83a30cf4b468189ae3a0c520a4c6b10de50316918949306e902b609681490311020e0418683129a4282041c6090b56434404140938c1216ac2ec86090b5602b4341959f188201542ea809308a600b424040ad80b22bfc056898d14f20164304888b06860744304888b068607c45668aeb0fc637245498af50fc219dc5f495fa815b1824445834315d60164304888b063a0d0c865806903a22c0456688ed106e07c42f080ad05f20bfc16a81c115da2a4c57a816d1fb251141eb83d512fa24e449180a522e646fc06241d1959a2c044da8a1d135a32144d78a7511522bfc5768a9315ea2bac0f987e307ae0f540b68fb10cea45cc5f640ad872a2bfa041d6cf010626c44c68acd15d642e457440839ff22a1c4c680832f4e5e82041d6cf159a0be41ca838b160501660418257094222fc304888b11aa1164056801f191a235c20085ab27323bcc8c284d303a2081422984b3090200b4017809328ae01643668039059208743a7886e840b16ac2ff84150bf1074610281d109024f247e241d1805a00bc049800903a111669cc808304ae182464683c5094222fc46a88d7080211ec23f85c518b6310424484a70bca1b341f981550a121b3c22c4509878a316c25388bf1882235424485e50d9a00e4419815507e611fca88847b11ae1b2403485090d9f2ff4750450998821a0c1e28c5b09121422364d7850f75179634183c508fe235c45f86090b56148c26986bd00d240b487d86c90a132c047fc8a8714621794b8f8af70a123a8c57045e5962626ac58745098bca3fe4543898d2d9e5c7c57b85091d462ca2364cc7517fa644451f83f48b8b020c12b8609191a1714779945726ba227222ccb012f3e1164c3145c58c1216ac20ac15908291166546890d082f2bd45668a9315d646e457443c58c1211641e24083894210042e2961f11ae16ac36493991de60234041803108fa003cbff90e1082d1b2645f88d50c1216ac36785ff0bf202a405597ff0d921b5e0d58e728d9300ac80986cd0aba480c36446cf805e47bc9cc46c985ce39e22e2c5c5273117965568aa3154e2a54b8f8ea28b8b1e3c3cc845988b211e22bdd6650061142619090b889a743a429144798c1216ac23c44a18c1216ac6a190cb1b1a1e3c1e2845908f3483462044598c1216ac20a8431807605646a4959e882b54a42ec44018f2a234c86543c58b561752056d37118e239d402a80ad0a461b3480f8565041a571218dc7d918210a764708d0a82d3198c0b442938d5e56da130c98b13d6489c17f82d511e60e4c48b419f8912520a0bad23d011e48dc0a8c47f0bbd03662038409053a62d2066c1590165030648189cb0b2e444c2f38de30006126a030cb512abe10742e4405d80360d045e88019058658eca3f803f02ee0174015826104d2283c21e978f02ae) (ReplayFast.packedGroup 6 0x3c13583a92595081e4248081067a223c45081e7067e02243c38c6b15d62a4c0b686df142a32143e688a51ff22be43f382dd0e2640240e8cfe514ed029e3c38c6b0112020419e888f1142079c05382070ea207441828dbd0e2e003416e88a12ee616ac8e59083034e0eac01d84b50ea61f9c3ee837d17fd0eae0d382dd07ea3df41bd83ab021507462d881d087871c4cbb9430581020cf444788a103ce003c2d786ab014d09ae51a8e58840f16b40e8d7730e264052053c081067a223c45081e7067e0c743a8878718d6029c2d68af5040e0744574420781121e1c63597a321ea1c4c4058f951299074653f890d15262284c20904715d5029e040878718d60cfc18e80890ea22bd40538a97153e2a5434494ba814f029c3448b21235a2c2a053d86704d5020604487510f0e31ac8e38f851be20744040820715ea029c8128305133a184c00f8aef07861a2454f8b210a122c2a1e1cb2f16e62ab458c859902da1df44b640a79f0a37c425780a72d3637c43658afe87070e0c1e146cb895e029c3c38c6b3112081c3658ae8814f16cc3c380a68d971e1c3a88089238e07440408af50d261a54257899d0c262bbc31c896d07a60e1453c8a7313e232144cb8509153211cc2e385cf1d1221942ce85f586b643fc1ac45098f0e02244b68a7f121a29f450e8a73190a0e141e9875115ea05b4372840b0ad20a6c6f58e88895f2bc43a88f85010222ac57a42c98b32234a103c08103a237c47c291c70ea2026481285f50592081c5be4305973a1a245b842c9ad361a243a740819be207443c391c701121d4463582c901022d2458e8b53168a267454d816d0dbe285c53a896d1ee617d45834081859237c40e88787238e3e14044875118d60c140408b2316fe2d6410394bb1619081e3a891c70bea5a3a040c78718d61d4404491c71f0a37c40e882c9060a02045978b65133a184c55682b102da1b7c50c8a1713e229d42e3896d0b322c6404c8b7281031e1c63587510112471c7c28df103a20b2418282e90a1227b464789f1190a285c53c8ec30dbe1b74449852d04ba0204103899d1b52469c4d040818f0e31ac3a88089238e3e146f881d105920c144f88a7911260df416e8315010226742fa87cd095d17d63c390f50e2617c4bb944af91d22c9a040cc8f142e1164abc808116ba487c25745098f0e31ac3a88089238e3e146f881d105920c1428486cb05ba0264b1a8a6708e601a459983150bea0df473084588d972c7ca5d8b088a131e1c63587510112471c7c28df103a20b24182899d0c261b2c2e7850900d22a1453a889306fa0c5416e82df05c25e8caf590f48d971b2c16e809908e62c6c54c8b3502da4b4436f8069142e333c18a46cb88e62c6c54c8efb28d914262e385991ff20264579430596fa2cb45ce8b63133a184c55585e502da1b7c50c8a1513e232142e3901b0b322c5c04c8b70859337c40e887871f0a022463585e1059217d41828b2d16a62e74bb685e51c5627b46428d651372406c2238b170912026487a8b710f4e2e3a182c2c90bea17846f881d10f0e3e14044875118d60c145aa82b1106620ac715809913da2dcc4dc864309f627d4b4d43058ea202240e882c915ea02dc398830514f229cc53e89f11ad2321450e91291c1a34c41408aef22de111c9798f1b01810c163c38c6b011207446f882c90bea0c14bd190f509121424af294bb163a111c23985d1a8ca27ea284c5e1160a2c1cb538c12860b1e1c04481d111260df416482dd062a01a4040921f095e0c147b944afa1ea202c8048bf70f750c1670c8d6713da122464284ae85931d4457a878718d62bac0448f851be207442f096b7115a2a4a0e8c75115ea471c3048f8503a222ac57841d19be23e1457f8b010f0e31ac0449433059262dc044878718d6285c50a8a75190a3fe416e87cd11262be41be8fe503a10b268e3860928661e1c7c280890ea231ac52d82c916022bd45798af1204a167c57583051ad2179c24484af1516287461144af914a1f9c90f8752860b286461142c9a38e1e1c6f88f8501121d44635830505921f9c40584af0e2a598416e98411602229c4278a84895f16b452d86ca859316b452d86cb0b5a182400687151fc21d5422984af317a0b24059966105ba5d8a182ca5b238e18245298787060a3f5c90e82db1f950c165299185238e50cc3c38df11f0a1d4463587e7101614241828069252d142652d8508860b0c1458045098b5a1aaa182c6092ee22a1c5468945121a46f43e68aab15922df45968e0b16810c065ac8b630cc22d5a02aca5900aa1b62053d0f509622532044c089067a37c43a88af515fe61e43308af30b5a58040dd894c81131d44a0e808915fe029c57a4257986221541f685570165029e03191a48113507457f89ad014e095c330878715e616b42ec85d506020224007871513f10c062d694bc84af1e1c12b40a78f0e31ac3a889ad283a0c040538aff15ea2c0457586611cb218243118af115622a4c579921f0d1e16b4b75977315d1029e4d686090c3e1e1c182800d0e2a16bc6db8453014e1772182c30510d21c5c0e6802f09025c742ee4305a10650940d082651e5e36da180c9ad0c3e18243c3830111021424188830504d229643d99425001a420a284c9ad0602220452d921f0f0e26b4180888114b6142418385d110dd142618b962310da)) (q (ReplayFast.packedGroup 6 0xa241634461801a1184a8e4dfd8d6e00fa6fac56102b200fa11ac235130d01fe00687172105010e06480cb008601fa6f8c84510861bf40a786f29bd74c8417d933905fe0b541c9924e84c30c7c0df87650e0228944c5872f26420bec298846f10ca0982640cdd114c6262c647807706521dcc3ed8deb1af6352c4328c809bd701dc19493390e5a1e7417f8123249d29de16e837891031ef42af87c09057207c7e740d590560b7406a88810e2621bc2d58bb91afa090cc0f8df10629035616e803d048228fc1b98297244229dc18c83152af6438443780d5039a1c64304802f2046026428d40d5807a0b74870886f0bfe073438c80d5005e146c8114a7785ba28fc02b981f0b563f94822488185ba2204189831531e60dcc1bc81531bd600fa440c82b05ba37c4c79824306322ee44378719001e5c8c02b8375110200fc0ad8a77179d220601d83f50d86523c44085fc9be30dcc1bc8da902a6488401f86c31046523c44085fd0c0221a42ad87c29bd7015c093981f0216182435c952a90570b747ee83a1067263cc18a83731a160de41f0803f00ae049cc0f9221021616ac30485ff1f8e20aa6ded0590bcd0c3618685d893bb0a9c3bb81fa8ebf046c67b42ed8e0211bc23a8a310b3234cc3f789ab130a22940cc8a8513d2482432180510a8e23ec4ee87c50a090bae0cc875f0e02199433487db1236493c4b1872f12ba0bb40cc895d05d6547c0ee4dbb967a1f5c5a04db7944e27c44c28c4d1b5b0bc42e64da986f20dcc0a983f49b371fbc9ab49df8a7e277a6cccae115222b6c5688eb515a536261d283749b0f166496885c7280a01d403692d89afb090c6fa4d7590060f6445345bf91ca16fa6b5c70b217d13be252847b09dd358e35992e29abb1c5425885f90d5e35562ff874f0bf134fe04885d89a7b00fc0f4900e98af08f462b4d1390da4d62686c159278506c60f181b09a170f8c1b94187830e21ca109c213087933be43587150e2e4f546cf4ced95e6338e32e8af499c3180c2fe84ab0c6d2f3e0ad8eec8af7235c66341cf8b3e2f3a0c3c187039d0ed619a83b5188a15ea667c5df0bba16ac31a42b185625a0a65dc80b0e26216429a87ba997303e432c4caf8cce58d2648c66716a9322e2c4885499071e2c7a84439874a0f8c21c4c818246395263fc629259d31865a8866716dd314e25597a92c05310646e8ca1086d30a63898815119e401c7674c2589524012611c7132421305e54e8abb16660c945a24c138f1607a2608c773169d303e04880309807233435888ba97ef31dc7fc48ad8c4e006c4564bf38f1236625e7c6991ad64be220fc4a3083d2f360dc800126720bdc08f9062978f2cbc0318b20974726e45394ba18ef221ca5c6c8a5050222a25c5c34119dd2dae01f86b529192d5e580935715e12c46464888495872bec3af8af6957b2c845228abc9503496c45b8565117129ee19c8c9a94ef17f430993ec94e311cc54c4a5b8b6a17f2526c8bf160128d630484ab0f1a39d450fd01f2241283e64289b9252927e632e8e491a9a3c124ebc52f0b8d274600991ba9367218c16982d511f642ec49388030e75242e3b6890b1cfd26b60dc90d713d525362cf86992066179c2248504928b0c8c85e48e98fce1efa469d129210d22b62c5879709ed22ae16187971e8d226e16188e51a25213e0179068853b187c14e484990922222040c33d01012126445879511d920ae2b084a71a7d1e9e30684ab0c01115e2559487282e115c7f0875717920a548e9441f8c2a006c19d80ab0152107c007477d96aa19c45ce47698ea621a4b07921e8e9f17dc0ac8c568e9b4e4445247378ae61ddca1a910513ae27444868a4d2b16228c966473387a634f494491df27dd1b66a9287568d9745048ad80ab186d1aaeab885d8841f0cd410745b18376509a2a4ca75191e166496a85c704ba047c2988917120224d42a4807b05de49944f54549808e49c2284c003008a56ac90484d58a921412257c68f0d0a0f0e58083ab80c62bca08ac16b022a103a182d09715150a2e57b8b010fde1a24452426b91964534a47937c84af0a9c3b48573002605b43728a19143625ac4e88a4f1c66133439b8e06840f1fbc3b4889a83cf4f5c6ae40a78c36148a044c75115ea029c04486831eea2c02044c0a7111e020419e80890f0e31ac103825704d6079c5978b650b5605b436f8a1714ea25b43e68b1907862e42135c20700c6231c1358b572f3a1d32135c78718d61d440448081067e081c12b826b1026231c19e885710aa15a436e8a1713d20c142cc83ab1ae21c4c995823d05164ea21d5c88f1ee6432cbda430591260df4321864509f603ac72097a305ba0de412f873284d7231c0318a7914fa27c450e86df08b205b478190cb16422c6c7828b1c84af029c040833f01121e1c5568a9d04ae018c4638a79153e3c0c86589f115323c1454d4207814e020419f80890f0e081c55688c71026095c53e8a1d2061095e040833f014e2ab440987871db2231c447808918d61f3497d8aa505ba35c487a8c0b10aa135422e96f6840f1e1c6358aeb0bc2029c04487510f0e05b436f8a1714ea25b45808ae9118e204c12b88b6814f223c040833d01121d443c38c6b1142079c0538849040e228419f833d063a1cc434191cb0d121a3c73a91d116ae2a748d68b0905ba5dccb3c87130e2a) (ReplayFast.packedGroup 6 0x298c5308a6b14ea359450e889304ba27a42cf85e91fc61b7c4f58645026e013448b83552bfd3ebe3368fae977b167c5de5133919a3c2c6fe88b4a25b0aac20651199026307a88bd1570a0944562cc847326213c3e61b8f0e9f2f167c3308f970bcd444646798a4a203199c2a450ff976e17fa054cbb70bfe17e405580a918ad2ede4348bb7177143ce3139366a1d31a8ca0750df91ca311421b843503020b0401850d58f122eb2524c8cf10262922869c605096617e2868c6dd0dbe14b46f35089809242226a3cd4710024b02866c4730ef221849f281bf038206e48718911122e14cc29685cf099e01dc00a4171a5d605c2668c87319a2501a864c80118f542fe3c582c31ea2216447294d8a173321c97c50b18d3e0f5c45450ad830623945c55099872a4b5284bc72724e9423e70c85c7180e4942845c489263916de30991270956238c2db801d06864aba616c6291859421e30d92cea1071a0c73a505f8c3e417a2b8c6950ae11dd63ba88f90fee4112831c165208934ae3c685b31a55349e3448d2720c51fee3fd907e921f1a14487931ea0ff124c2cf89cf13f617ac62f809f2375013e6b48a310bce17b469a804f24a541d63f1868f150e4684799892283e71a3c53c8a871f624c4c7998b8d17d9020e304941d027207cc66d87951f8232b4041506b91924a023a2c6231115099e3118745068e227473985232fee3df41e081ab04ce088c00d9184a0c71a246e9505d83720d949134cff8a6650c2284c55104ea248a27ac50f0081115e3098cff003a449c727878d095613d42db84570dd616aca6242f3823e100c179955c806b166432286430a1203cc01a85048f4f1acc05587a68cf719ec03a8ca49d1b19e42988e8ca0a3200c828505b8fc263a45f64f3387ae3cca82cc7f720a30f54453416fa5d605ba827c69525d61b7a826c11f0b9d1526647854925a1412616a807105f50d96430886506c9411e6fe88b8a08b248c18d503d82f61be2260c4c10b8d40ee45f88b6a0271d244374a8f8e022a3a06cc32b01b107e688681f894cf16f45334fe18fae4d0a265c81109953e3e031989a830f21c40c34d5d85663e3a5d8c5b52025134e2d684d281fb207407e464d820219324d4cbb92f811d162d68fe085bf0b7c5d845b98b6a3572086c081135103ee2dc8744812f2074720400f81f6003a032c065001d017e02f800e80b7016c007405780ae003a020c041001d002e00580968217002c08540b1801602c2004c009021940de004810a815f00240575031801202c205ac0090169095e1958256a0572a6c54f92d5155540a620a8b20a04718042ff86c50d863bb280fc65d2dc111c62cc866508e23a3a5b8cb7116fa1a145b14dd3914a6184b924d3b9a76374a809cf010bf1403e6dc8aea96d7232480583ed07d62daa805c8c9117222dc4128dfca00f2d4c5a38b0715362c74ac68b489fff1a645784ffda5f22bc27fdc68916d13fceb218b4a9fd310f47f484368efb1df45bf4ff1987e3672498c09b12613fb62cb8cf49d1b165c74688769fd7060c31386f49b3b00fc40f8d9c85271834149441b8956185420d85f89fa3178436986851fa259ca7f4c2892b8d078653081e1190a2e327f1c11b02461b7a7f0c08d0bb13f460318b6c9887008462185ab1fa13f7601c8da89fb3494417f4bd78c8a190c089844317ad3f5e019803510093f561f284369fa71e348a08d2b015302a490f4fd18c2e4f026a0cd4105ed3efe85e83951f7d3e4e0ad84249cb308b472c8f931f8e049401f4fcb80b23f2a7e7c16b0dc53f3630481f29f971824865888b068623b27e2cc370eb13f065498acd06422baa7dccaf5095e2bc27cfc623068e4aba72cc5b30c2e02ac98d4d2b9cb234aa7cacf732c0121763aa820910b93e4e7b9965085c30b7c1704bb1867a2ec27c6c4b11fc13e1e1038af09efb04bc134831107813dcea0e97fe86e322e4696837127c53d7e9ec92809eb31ac445a4f55917e5e7261cc9e9280517c65dc8c390be24aba4fcc68913f13d26a5093f91b913d1666d827a9e835e445584867afde219a79fc17b0d661bda798c8df1df53cbe96a8aee9e2b15643794e439c863c4e0a686f69c871bdc72181849e0f12dc2aa86f29df7221495388889cbf1b0ca744d99943229e4c348efa94e317242e3807714e102864788ad915aa366457280a11cbe4b526e9cb1d1ba62a5a77dcb95165a2aac5be8eb516813bb65dc823f2af53bae41d8a789dcb17e42ff81591fda401c3664e058b6a00340058613094617e42ff81591c093b4e6a68eb4949b293486f4c6783c6319a170c2e12bd61b62270cb2d163a13845914eab84f62aca547c4931d56373a496c92d151d3ae62de8e969d4b5f645694ea3878a2bc2750d07f15e13a5e5668ab115de2a4c1928aec982f305c56b4e93882e2c02745c8b702b622d273fc03f0166206c6184e7996320b445734e6f82b622da730cb5b0d322da251dcacd14762ac25efc29517bd3966309878d09563ee42b28d549cab232c5244e43805a534a71ec18311ca10f2483d1f9120e354a386c70d13d6066439f4a7194e22a6a36cc6d90ea538e68479194860b0c1480d4a1f95ae40f4347806315cd16de50f91210bf2180401d85b69c671a246944e0d82b602ca705c3392b210216042800e9bfb1ad46fe4e078aca02ca163c437087a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c97344179116176418e8f88860329d46e4899907a662ec112916b202a32f4b6283f90602262c16882e906a22af48b68db0860345ac1a8879501060c0446f8c78860345ac3ca8a751b9222844479025060229d46e4899907a65b1408b853331760b448d9898b0716105c18e8c5126ca245c0c98c0c882f406c546890d07f20ba41a88745082d1f961fc898b14ea0e2c16885bd2592371c96a87e5045a32f63898cbc8fcb262c53a838b111e2af45b387e5205545be998879506860b0c311861f23cd45b638091358c7e27aa882c7e522d541fe2229134a0e719b466a506b857623940c18ef70875411e4398a63191e301c74798ff249d40ee7f2971c86cf0d9c01f4c19820a30622b6c56d0d0e1b727c7c7190a3210847c74a3d87c25fd42888a3ca03f11b40598652a0171a2c80f4fd98932151c2a6864293471c1c16b897a9337323c4cd439f9202246c4a788fb08864a6a04ac91f1236268c48a8095073d32e6600812f19721464ba74f658236047c0654f5f84d204bc0184f5d8c563052789cf1311493c66c71880307aa4f2a78acb6d0d122de2789cfff15e506d641081b4982b38ac23386dd182a111a788c1bf063e0e546e48d4114f21f8c16a82d3131a3f649c6445f88be4db2186c5ab061a0352723d2ff10b109c613887e10fc6246c48f8983055a0e5490c92e111f520be2d785d90baa02345fd44558e26188c2d6889d105e39cc723845517f1331688089fa890f1c4c2d5978321c212c4acf8cc502b2121a067d3991de6033c23c40c982da0cac0644edb81aa4052688c493131e262c519827f20fd1dc63b88d11225d10e60bd84388abf1ef43e0855f0a35292e52588409d9b237c99146d1807a00e43684ebf813e02745e145d18ba2111a6fbcedb1f2640ea4eac32b00261e0c0b68573128e2754065910500d237da756c5611db539763a984b30bfa22f40ab84249c87375445f8edb20763a2c6978f109bab22fc4424d3990d22ee43a98755096634e26a4c339295931b67998c6d27f534f638a87172e3934661eb81612bd108ce1198b3c99930dfcad148278c3634623f4c7e915f116d64138ebf079a3324b9b42e18c1e16d4a6285ff0d665a02068c27b0e263d749b682e10a3212c40d580d0997b202c3de4caf88de1cba653c0852e9d2f1e1db8b6b9fd20c4a588c4bf030d23268588923253a4802062d02d018922ee342868f178d219e03e800124d120d62828642905f598404c48298fea1a7475448278b5a644c75f85110cb206ecb9647fb994e0bfa384c68520e64bd22bccdfd1ec915169d880d4890f4cb469e44698cda246a069c7f32a2501960698065119211a4414882722da37f4789803e88d3034c03288c9162211a445c82970a8a20644228487007d1516464806511122c443fd80d320d61e7c1a18f151c8511a66fe80d3104a206cbff44198cce2bba069c8c91eb2034a192d681096d034e8f88aff202a232403280d323e22bfc0318af1106a2a4c3fd8aed11120cf455880131d422c443ae846915d21b4cc4e879f15ee22d441b870109261a0c4f785e71d5a0b6416b89ff1b021f846ff84cd11ee15144f2857881a7106457b87fb119201944448b110832034c1a1879f283a0c94805960081a71fec464806516221c2420c846900c620bc3ca8f5f10ce1a0c35888bb23e257b42cf80d291771c04576956f15e1219e45d925b1c8520be3fd88c900ca222418e8b110e121064234879f069220bc03188c908d22bcc03288890b2a16642cf8af10d6232f42fc9519019e35242ed8aee905f1c043cf941d10ce2bfa3fdcce700ca5cf4588470991925b3c234c8b7116a0fac6fe441991922254c4e8065259e5942192c3e707d200fc6fe80650b0610647664065a3e211a4c4e80650ea25942032c629152611a43848f85063a1e1ca0e806515d22284307861b1066189431488c900c62bbc5768acd064a3c62384c469313a5ffa234c60f15e2183c30d862500c611a4a0e8709191e2bb45778af315fe11cc6574709a83a228441989fb300a1a0cc32446995f623243eb906080cb01941b8d1f115fd019603283ed07d600fc4648dfd116a206457d8b6b2c190196307861b0c4a18a44648063201611a43fd8371116e411c45c882f1bfa0a4438482dd06f60dcc094810b206e019438e886e8e13228441988b90d0660144ff8a330e12225472e4709914220ccc0289fb191e2bbc03194790e122a4c6ea866715e51fee8b787fb201658326c3c6671b0d45be57f88c911291c2656f870926b545b6464916c8ff72bec8058af90ff62bdc4648cd88ff711a4307861b0c4a18a446486d30ff5261e54f8077168d1fee384941d15d2228441980630ff645bc4c3831d11063c6657f8a9315e62bbc5588c951e3145beb6790a91561261e39889871376601434188bb0fce221c3ae87952caa2ada3fdc063283a2bfc5768a9315e62bbc3b886670ff6323c2399634a08f2324a009046a2db561482344698c1e2bc21b8c8c906e211a46fe4a4b94964d5a3fdc013145e1fea34dc59f0d36027c2f44fad87ae3eb28b0c3990cee335213fc73f04fe1ce279bc3d71e6d45669e988929ddf231ca008e5f1ddd455e01685892455024e3ca8fcd0272024a8a2c98d1ad20bdc4328dcea28763a4a2f91430d2a416c491867713c6642a8a1cec323ae1b8a8a0c6850cc2) (ReplayFast.packedGroup 6 0x4d9a019c149160229d41c583010092224c4c58033175233e2024c06b14ea0e2c449853304b6012402980f51202265449a8301016e0fe44c582d118b21c9419982f913d6170494640f586021f5c5c9899913160e2c44782d105d20d440878677022e33e45bd835b063a23940c183cd0791014e1fc8999131629d41c582d1112645ac0198677022e33e41ad83cd033900ce53a838b112614cc035825b13320b44480894f0e4a27ac0ca80330002064c1ac835f07b603d2019c06b14ea096c1c588930a66247c4bc8901129e266416887cd302a014c07a8033027e2232024c2fd189201240ca8a750716223c44988f10b7a262c54f832924321f341e840498c72312453a838b05fa224c0358c8f202a1e94024872d08d219c46a58aa088d3262c1c58a9b065248641e8404994ea40543d2863918920e2c449853300d6096c4cc898b05a216f4bf882f919f2240448f8725126a25e44f5886700920f4653a838b112614cc035825b1332262c16883291f56240448f867d129e25e46e881b9302a298407a8c8525110bf61808afd131629d41c588932fe233e4168806b14ea0e2c44985330e4a27ac12d86d313160be42e0867d032b01ac53a825b0716224c299819508d109e6c218602833b0ba48138af515d642b4bf8406b93160b441c582fd14ea224c0908ee3060201ac2e08049033a01f41948afc833b29d41c588930a6624d43f1890080d7262c168838b05fa29d444981210a6627ac0ce806b24c1067616890150f4a262c1c582fd14ea0e2c44981210a66266416887e3244e240448f894f126a25e443398150cce29d4a03838b1126266416885c100e227ac07a813f31765b14270819c832b29d41c5889313320b445a38710829326644c58a750716223c168806302920654449853318921eb462882f919f2096c480891f129e25e431290290fbe1f1c13c804507a23cbc07a43d180660f44446c25131751f7e5b692d5169d18964c58a750c4a05240ca8c490f5a0e2c4498cf90a66314412d891b0da616f433e87df111a2ca23efca75071605240ca8893131631243d68cf90a66314412d891f12f226643e387df04f30e2c168835b2f9209e412847df94ea05240ca898b0c4a31243d68c5104b60e2c4498cf905a214cc2de86d30cfa18fc4f58149032a262c62487ad0e4a31423d6c323295d1c4639289ea8e1723448a6870a8d6f234440e9586832b0c0457e862511a2052453a838b0d6e1c443d68dfd14aa3b3c0ca8afa8e172344ac397e517dd06560318af30716262c53a87df112633e44cc82d10a66240449a82f9123e25e496a88672432246c6288b4713d6065447d870b15ed29560a48fee8f5b05247f7862511a24532388c8d105d20c7481387111bfa0f9c15b843b03065fc2388c8d100c65fc45798f9b1e5d1ade9c18149981a312435b81490716262c168832326ca27aa35bc14914ea0e2c44985330c4a2334031899905a22c844f586ff14aa1c4459387bd044a1adcafe83588d6f0b441c589990c4a233453a814906022cac52a88930a66018c59089eb0e222c9c541888f20521ad435b97ad26aa1d2455e47118e221f543d64a55901a204c5938a551649052653a838b1126189446680631332223c1688c6120522c842cf863f163e0d6c3588605197e0f340a486f71806160c0a58ca898c329d41c588930a6618943698063060226644c582d118f231841918ddf05f233e412d85c11b6131e631288cd0b7a31e43588605197e1bdc0a59507214d31e631286d300c60c0463c8a750716224c299899913160c8c6ef8cf904b636c633e8b47123531e65b7859f16c131261808afc981b405431289ad919a2034ac347ad933243043d689ac968f18fc86b81932f91189631283aa957b2ea48844a838f7e089472d8358935b41b41af488d93160e2c16883231bbe4d944d64301910e29d480a888d00ca266414784170fae0c0220bc065118e565c6b8880d116e0f340ad98bb044a1efc625855d273239fa147c88d051e29d41c5841716e64b545aa4417911a29d44478065082d22360318887851e2c0211ec23d1f2518968b184cb8cc22bd2180cb7923322db2147d16b051e2bac265830111be186c4c582e9266241947a08a8289972bd453a838b18fa2bcc80a838b22d60c044c582d106a216b40dd862505fa01a42ee8ef30bb206ac30f8481230a132cbd5802d005e407cc41846d0aca50441228c4a8c4b0c0414781b3037e2bac8b78ab089c300cc07a430194ea0c0457792c915e90c062708301045a1f5c4c5862511c6221c3c38afa8c4b0c741a1834515791386180822d051e262c53a8c8f0716223c16882e906a2138458e87d716521e1c46f8625111a0c7417c8a5d00ee2ad48828a968c4b1894307862916362c7c89f8a96957b0e2c16882f918a20ba452e90d91d4d1f961a28c4886030c04579441791e239c2180caef14ea0e2c96a428f933229d416883d31b9262ecb62822522d640543f28cbd051e2d2c1168701226a2d1a147c2d114ea37244cc83d3317608948b590150fca262c52296c5022e14cc8d988a105d20d441808639051e19f43698eaa851f0f4c4cc8a75202a0c0416885ad051e1a0cb6280eb1b92491c31c98bb044a45ac65e81170a6646cc1fc898b07160ba41a887950106406c546890d082e186c31180b32d7604cc38089eb122e)) (q (ReplayFast.packedGroup 6 0x1f02606c1c7032930269d88a3e88db558c43941af835e16b46048f7b08d93026b0081af0b5a30725f7c86b094a40120d7c105035e32d2326cfb9115106be0d78bf90b5a056c0ac8bef08d906be2d68bf9210a056c082837b0c9a06bc4374bef820a0dd49188511181232e401847d5afe232ca3e9c7d50fa6245a5e3cb7b16c259fc342806316dd2dae8138afc964347742fe4a09943a30524b3c2390061106e50c841a92bb143c3dd48bb87263f6a3b8c7011695096e626825b12b9174659188bb163d099e57492492e3e50745668e9304ce4232235cafb15861c043f78d9b150e28c44c292290fb623d416a93f084e31a642498701156206fc7a08a93002634443b88a8f24aa01cc235896704e20802223d1670d32199c4548f6b171a42c448189e11412359c22385d113f61d36237874c94131a6433384950fc2141432187e3137a29f4be749258742342a473cba51d39234e42d8ef7058923466079520913f08b4c5990c70c36455c240489982aa381a438c7910e263fc23c0c7150e2e53823afd0a111491d1e1f083768d97233c72f8bee89cb185436584ab14124e4c2ff445f919e018c19b83a105ba330c1f2845f124a05dc085903727aa0c5222fc3a11fa9106e5c68ec311a50b1e31082c6876f43a46b042c791a2464a0cfc5ad15e505463bd8ab081af0fe41638af501ae188430a8aef076e2bc47dc819f15e6018c580845f03c2227457f40d798320b1c20d8019066e0fe40a8919301ae067c579845f14c629a45308a6b1a0e28cc6428a1d09ca370c57a8063160229d46478aef016e2bfcc3d889322520c5403485c90b9e5adc298825d106e12fc80a838b15ee638c8a192eb0ebd1396031833710e222744738b6a833f106c8c98aef0b320b1c57a865d08360cdc05b845f14c6323c88085c915fe01a46cf40d782a20fe42728aff01ae40d444f40d788360cdc60c84e515fe367c03482c715ea05448c98aef0f0221cc5318c8f01ae424c57940d79832106c0a8878110e629a45198a63144a0cdc2728aff062606cc6cf80d702ee018c58088990e8e2bdc4d5819f225d1d1e00c83370e8d226600c833710e2008c3a3ccef31e61f1457c8b210f7913960bb815f058e2bd420d815123262bbc05b987908be298c5358a1d0dbe3ee48b586df0dca150c2b48a75191e12fc438883722022bcc03184e516021a54449942d04ba15dc4f189e512462fac136811f007e173c253947688bf380460c4151988a0edc0478150876f30641db8aff058e0df4c3d889314f2341c70042c7858e239457d841b0c4e2f1cb0942c78c4e060c163936715f50b1e41b845f066e189c0c18019058e31142c286fc858f3fa416384372f32056c01f85570df9117e20d86270306006419b86fb1b4216146228b6a8837306421f8aef0032312416e8ae9059e106c22f8af530f221cc6068a6314c229ac2cc96b714ea321450e8af30c2a3d848da80630d06469c580445f8836306421f8aef0032312419b80b708be162c4728da120d61d1c57985c1a202362a22fd16b083710fc5778aff076e106c44c8af4887f4db443686210b81106e60c8aff0032312416e8ae926da0b3c436886b10e216f462a8b0110e629846428d6525123144398845f094a1e2457d8cf323be240c4e5843f251e1664b5b8af30c2a3d8420d85192fea560a21fcb010da610fc25f88610e064ebc57c8af10c2a3b940d58f8e98a321cc5308c85251229a4519936d087e0b3c25f8af71aea517c48189cb0e024a3c2cb859d0932617a624c75d0ede117c57b4c1980322ac2606c67110e649c453148d1a6da21b42e0c08f0b811ac646886b10ded2f1e0c18019066e23749b38bc69807060c8794befae3600fa5d4cdef25a92d1e2558791176e2f22054c791095618540544b219f8e60b255ec78d21ce16da548c80d078d2a0e45a88b72da63c021e3d48f078d29561d082dd1b0a4cd47804a3d8c8a0d4c4544a1f970e3fccc904995943e2b6a080c2430476040407b850f00611076478841d22f1261e215888d8442088c0f195469063536c3dd445d9f7220c2114cf130132618a050c45d0f1e20741a38f8515f604949b987130eaa078c0508f9f0452019452880630e2620743a984890fae23c45b18b7116a617942e8445d8f1e1c4c40e822915fe018c579845d00ca1e3c40e93730e261d5409281e30142018c7508fb915d62bd4330816d0dbe285c4f486430c2f13ec04b445d80ca1e3c40e93730e261d4c2448755024a078c050822900c62a5c54e8aa1153e2aac342845d1f2e2a4222ec08122d508a63a98ead1bed0286389881d0ea601940318e431f1a08a45dc8f012bba58a47ba8e5d183e0f341f9861715d211749b588f11f822bfc16797510142366462e900713e229c42cc898690cf19e482047df986e56cc01f4579919a44cc78588190af10d06161834129ed003e00780308f5b1de443c4725b09a1c46a2e81c70e91189623d85d48b8311ec2ed445d90de2ee422e8fa509690aa68ed82a88b631db443944e180660c9c74344698066362a1e8d36d07690f268c881d71a6a153c24c438b8e2649ca199d2db0dbd0bf619b8e3c832b0cd46ab406b832a01ac38c871b2e5a21ac3dc8511074a0de20cacc75147a01ac2888517074a306401f4149857a00c207acd09006101ae76b85b080a7119c2ef40498c32) (ReplayFast.packedGroup 6 0xfc07b815d06ea02c402f4ae78d1216643388a87150a02f44f88a750b924b543f0955d00ee440255ec671150a2a2c50e8aeb133b1b7c0b6910088c7629c566440195ea0a3c0338463133a2bd4147806708c645ac3098ec9201e2c042de822d15e61a24447867115262bac200816d1cc60df476d499d95ea45acad0917e88c745ac3c996b5133a2bdc3388acd15622bac3b28f10883b0e545754067a2d61e3414785bd021a09ec574806720290a3e4478abd2c2a118c57a8b010b7a0a3c04c8af30d122c2c1748799111e0b0c47096b510ae1f9c4528a8713e2107255ecb0b27b22b62231caf50b7a0a3c04c8af3161619c43098463150e2a144f88a75212a372455e933115d52af69ec91e088c7118c57a8b010b7a0a3c04c8af30d122c2cbe68613266204e457344638b7a0a3c04c8af30b322c2c1748af50ce2223c0548abd0716118c66d8d3b1cf50a3e5858af51602223c2de8ae9051e2a1459a8b670d122bcc1168f950e2634aa5b3c61316022d9c9988ff896cf2c0455e97cc966b2bd458592c914f227c42de828f142e27ec17487990ce23ee4b5b91791eba2bc2585c5bd161608b48b5810d15992c2e5858cdb22d52c2e3cc888f159a386c4768af516022bcc3cc85bd021a32343098aeb15ee16645788fe1088d2b9e575846385d2118a56cc2e922fe2bd240cc0a1103128262de8f4915e504ae095818c925b24b455b474d897e1d345049357171a43a48b480c0957b2af447691268e9b27ec6b48c8f150e38ac3a685c894132a1c5048a8a833711d43328e2a817b2a144f48a8713e219a42e481130c8902e648b89f118da02748e48bc124ca1fdc1ea89850336493c2e580bd0172103254fd0b1171a2f0251acb5311e23c12516cd1b1ed127de932872e932728d473a8e4f0f1a093247dd4bd2e3922e623b872e904b187c7a7482380ee3b844fb89931bd52066389881d0d8b1d542fdc7bd03ff0a340ff4479918e1e1c4098d2108f230c472f86c50be63c3a23cc8c719b110c6b2884791046209401f8431273111e623c965087db31d45bc43d9a392103a10bc8b9116a0fb440c8c50827b599c45c406f87d201ba011d3e9004501ae4018bec8047370c502802318e64924b3a402380d6085c44a8c73249236845028dc300460f6409e8adb22be3d9c56c413d9b86492444a8a0518e6368410b806b00460f644398a6314c229ac4c58c85143a04f459e8b79154e2e0c78a8b1316da3304a2f832902d242d4168955720f104f6502889518e649246d0806b1b86085c01183d907f204f42fd827b003e1e6c3afc75f113917ee58685fb161d0f6600f8b7b17262cfc5c28b6f0d1215cc3f788a51512293c420829b113a0ee4213879b28425c82011c217003e008c44e413d96ce2cd45b48b6f15b22a7c58585730fde345c194813d1d5229a45308d0f0d2a1a4c5278c8507b2248cc0b884112fa0aa2011c89518e6492450280232eaa1d7e1dc842b084e50822fdc7ef1ecd01ae10b801f18e6370c5cb806b28821d7a035d24918e622545028023113a01ac1dc842b084e5084b8442179b4231cc50292491b86362c57d821717362dfc5a18b8916ca21cc5348a611b02359474a931f08ce17ec5b942179b1602dc9248da1140a0fe410b8b75170a2ce4b3e8b5b10e639444838a61023a32149e28e650fee4bac67b42179b42281492488fb167e085c73348fb8fde281492488fb1ca628b45bd48fb8fde4924502820716c221cc5308c8530691d7e6398da1249228145cd8b7f16862dcc58c8e7915ce2e248fc8a6314c2262c6b58d65263e2d946c58aad065237843af865f17122e6c3809557251e246c44e85a711f60df40dc82f68ebf366c6cc8da11b3e1d7a6d0d2491b86074a6cfcc73140a38845768d8b204a399c7288b749b3731cc580475f98e62c045028dc31b3221d45308c852f9a1d7c87887ef1ff536669248a0516f62cfc5b78e331709362e30585ab1b1622742ea85d9194211f429b81bd0f8206b443744ad895a3d2a6c5c7190e3606f42ec4c579cea12ac35e8c569aaf006c9df405380d2014a52ac32714a9352e43485d89a231e5c2c384f89a171d242ec4d0387a64f1a64fc1af10e12976254858109ed29563bd81bf193d22661ca82ff245a01a4029872e88730ce446580651986361452a88991ca9105e18f81bf14ba25544c48f9d132e105a093d6db0b06162421c803e82170b7418a831331e629dc7ee981f024e40dc08593d499f346b434986950cea19dc5f64cefa012404a0f9c3950d1e45140f94bbb8fea2f0239bc4730e6d28264f88d69141111e69cc8ef308f258dc5dd9806997f0d1c3a2473382da11cc2b98eb51a46285403a8c850fb21cca11ececf047a4caa65cc5730e9f36d46e7450985ba4a2a141c03d007202ca0cdc19903360a0a0bcc17929ae0382195c509122d032e8ad8e7518e21e2440a874e819305b419580c92bb6032a65ac7890b16215221fc15b298110c6218847882eb187c21f81748d9b49ac3664cb382d60594327470f8b561c3a654c03d1032091a630cc6115e931e646b834898eb3f445af4c6195d62bec5498ab11f7250d45764c598692332a628c0b3007e5d9c45c44bd811e0cec25e44218e2a1082388c86d0e2131263a481e300fd24a64948ae6983b02340984c198c42177a60ac16d065e340c43d4c0f8e36))) (q (q (ReplayFast.packedGroup 6 0x16640f68ae915da268c3f18d871525035610b805f0ea216f41168af311be2abc78f888f25aa0df406a880e80d7085c02f875100ca16f41168af311be2abc78f888f160229e454392d5202a0df412e80d515d2610450f9863071e33ec3f0806a86ab085c02f875100ca16f41168b0105ca0d545438b8d0452200c730444780ce10e410b805f11be3c7c12690148873085c02f875100ca237c44285bd045a07b458087e7108a052c11482e5150d052e21c803b0d661bec0a58a5b30dd10e66cb803e80cf00e40338325aace4052033c21700be237c03383391d920aec42d828f8de2162471b4067807200f410b805f0ea2237c55781ed051e183c21c8bb900ce1a0ca6283250bf9019e02f8065042e2c0403397731ff1019e2de822d15e6199c2cc8217150a27a4322977300ce2ba221cc039007a003405784b70bfe3bb480a428f851e107602f821711be16f43a8822d00ca1b441368355080261221aac05f00ca085c3a881ed11be3c7c6d585bd045a2bcc3338b0105ca29e454392d5045209743f0835508e658d44f98d8115d61324a0490b10a9e2fb2200c05f00ca085c3a881ed11be3c7c6d585bd045a2bcc580888305ca29e454392d506fa16641aa8fc31ad90d562cc8b391636111c59942e595e6199c2cc81ed12090a3e02f88df202a4b9442b424d8f7a533442d4237807e160c35794ee842f017c10b88e30fca45ac10b81ed00be170c11b8af30b323ae211bc1ed0b7a017c10b88e3045a026496787870c1e4054389880b184643d4319914b296e30d210bc1ed0b7a017c80a916b11be08dc77d860f042e2bcc11687130f0e41bc40590f50692217412693f32b8508de02f916b11be2b340f685bd0c5231fc4ac822d1b562bdc57987010b32199c20e889315da29e42398db6842f2b34549866715d6426453c933b15e107b602f8ecd22d504f60f581ed052a402209cd07100f5038e0af80e280bf45ac09e805f118e42a411b87931e06352409c82dd042e0a3c7de93b10752161c8344139827a017c46382371e063ee43c98d4905d204e457a8ae905ca35c440688c7150239bc73f42e595f22bdc57882e515d50a3e46382170f2639fc7038bac846f4054147805f027a231c6b8880d116e056c73f8d710aae1574463880d116e42a43dd87bf046e1c6c12f95150872234a147c05f118e40546b8880d291e3c0464b88b6827b45ac02f813d02720a3c20083551dde3bd2200c8c70dfe3ba44068a8286ab017c0318af30b322bd43388c05130a25ec53c89ed1b923c1480a826b152e3b1c58d428f827a04e402f806315e6166457a867115ba1f5c57088c71dde3c0cb678ea4827b1f5c578828f027a2bec09c8fb915ea19c41aa8e3b15ed0d5657696b515d50a3e09e8afb016e04e402f806315e62bd4578835515ba3b1c1478ad286ab2bd409c8fb900be018c57985990ce237241ca8a091f2e29e45398a7d1cc627c44dc8a1d02ca4bcc32186451c523c6c29785471f8615dc92689e3129202c2147ccc5263d04f65668a9302723ee402f806315e6166457a867100ee42544f689f1189e35944dc8a7915ee19146e48aeb119604f47a08c9515d239546c287e71c0e04cc5788d670dce012c558849521761d94a14413d80be018c5798a9315ea425433889f114f2372457583431196166409c8af70e021f5c6028afb1dea0b0c09e8e5507ca3e64703413982e604e402f4173911e1e1cb0a413990324052088c59914f229cc53e89f1137228742e486451c624d84022807a82171a2464289b911522e34a2f8645027e358207bc80b202902c6022811301e5017e02f8af5160219c407b8af30b321a240588aed15ee0434380876313da27c47618ec10fc21f8c64289b917d622a45c68645027e2f02058c0b100be042c8b5410d9e0a2bb2085c8e10f0e405466d880b184621545ef94d903d2069c3df40f78b7a08b407b810d22d503de05885bd22d602647a28ae88163017c5768af50ce22c0402f810b15e603dc53e8a1d14e6265c53c89f10b7a0264c208ae9016211cc89498632512171c2e788650b3a2bac1c285f4821702c458086710b321a245768f0513da323c4f889b9142e29e432286df112604d412e8b8d270902c63388a8514ea03dc0588af281ef16f4449822d0132603c0869768816316f43388b01150a29d44498a8713e21a2478287d716362cf41ca94bb15a62ba4086888f0b7a19c45808a8514ea1a2431c889306fa2a2c50e8a8713e23c146dd8b1b16720e547188fe115a62a6459981390215019e5428a7511262a1c1a883552306648202fcaf5160219c42de8067045a2bcc344840100be02c47fb94bb163e3f8459240b195ea019c8b58837160216f41168af30d12166425f867115d202c453c8a7314fa32144dc8a1d114a22a45c686430c8a2bdc2a5813f0e022f044c2894b00a203cc0128111145a1b82058c05f00ce45ac2de822d15e64b5407b80b082170cfc08540f7883a2b3419f8f76816316f4033822d15e62bd458092d506fa405402f868915b22af456688a922ca0b741e687b506ea08ecc0f934680bf16f4033822d08021b1c57a828f22d61e4c5808af30d1219c41fc8c6b11c25ad413d8ae915ce229445487e7079a215c16082bb01624b541be885500be161c2c0842f02e600fa058c5bd0b323baa02fd0151e8621542c385810062) (ReplayFast.packedGroup 6 0x2bb40df822919da2bcc2cc8afb0eee02dc575862b054e044c133839107260b6c17d837d20925ffc92782ef0fb21cbc3828bda85df2bcc5808aef00560dc48508ced15fe507457d8af5144628ac64289b9193a0a2c9048e2b01d62bc46be8bb91fa50b6e82482d305de493c2e68a292779099e5668ab115de00ac57f941d037e412458097ff0b322bec1b88af514760bfc16982670516459439887130f1a1b643a684ab15e1099e3bb81bf0b322a1c542938d13d21f643ed8bd684532bbc0158371000e4284676834715620d1419f8acd063a2bfc4c48c850451044e5758acd15d26104b678cc8800f2bbc015834706e20cfc0038acc80a7188c442805315fe044c16d88df22d5044e0298aff022645aa029cc2d04ce0d1c311941d1baa2c04bff8afb00a61f9c3f78af70e261b12029c623283a0cfc5668347156237545798afb0eee06fc18e889d06fa10045ab8a87131a4e3402982fe8803188c1be941d15f60d1c5588777067e2b340df8dd5160230b41a28aeb063a1c3c9cc806908ce0bfc9c6898f13622a1c484918908022ba216dc623110a0d1403185ad0bb2099c57f88ed00c60d1c19f901505b65d52133c6230b5a17640318347067e0c747b9889d06fa06ec0de90e12d9e099c68f8a3a883b2c04575941d15f62ac41538acd111e0dc42de841d19da026457498412d9e0dfc8e6441d8b7a2ac457584bf283a2bec447837115ea392450c8a2113e224348c48ae901320434579400780c60264580800715d108a65798af51142507457d828b131e24244c88a1d15d6262c4d7918915d208a439880b708022bbc2cc8e4915da18ac3e289dd0e9a2be40ea912b15e11006575941d15f62bcc57a88a1051607c43e289dd15f2075438984870eaa1f9c7894229a83a2bec57a878d2495044ea0e8aff00562bbc2008ab10c462bcca298745110a3b64575831d067e237c5808acd15ea4284330846314f229cc4c68c85137206fc1ca8d4112aa0bfc43282d30c8a190c5ff81130a9608a2208c5ad048208ecac192b888031e5465f43e780562bbcacb916a8797286453c8a871d861b7444991a70a5a55721aace5f1e1909de2558276863f6344289430b8b0616244729413188a32dc0a681811a4a22ba180c39930950b9630881830d61033e067837085c30f9c1f4803f0822444216dc1af12be559c76881bc853313f4332864284cb29ac50e8a61190a413a114cdc914e626e445483d7171a0e5454f89271296435c32280b118ba0b540794083960208a4575802b010621a44368aef202616b48e58af304ca2ba40628a8514ea0a3e6b78af4818b4594c1e4083845200ac5778083018a0f147dc40c5845200ac575839515de0ba457a8a9302da398c33085d90baa2bcc8168e68810708a45808aeb01063ee41328ae9072a0ba444785d90baa11ec5fc80c5079a2bd4549909115e1020e44782290f3222144768b0105d2020c80a8e0517f21e6444288ed21c20a3caa4836f07e600fcab382b904820a643cc9547043a216426c84e31352176a14cd781147e1b34c2185fc851f16ac06285d884cb2c041a88301150a3fe2114caeb019f2bdc8b58ecd01aa186c46f888905d23cc4067822882970e546e48aed156206fc0a5422981aa45ac30d822915e6237c444831d042e3b346d5806516020e545588aed15e23a8438087e31e3206fc34c8ec10fc2052c6e4866d122e248c0f583d7150e3efc513922905aa4c2c47942298c36237cc0c8884842f03540f6c61b265e45aa0f5d0b12426248a0a5c31f0e0229e45398a27131a28c4642930b05ee351c85889b281ab00ac57740af95be01dc552406b8d321c046278d6513724954c7196c927f6190c24a911680cf0b6c1e5405f8e2e1c549ea87b2805745ac02f821711be2abc3a881ed00ce21a406a860f00d600ac057803b0d664fb4a62406b90d217fc2fe86af27d900ae10b805f0ea2019446f80d50c1e01ac033886b10d216f41168af3155e07b458092210056052c01e803927da54a4b4085f906321c74341837d25aa29cc64297d11152064612098528297183c46f814b0b060642015c8df0c1e2abc91087511e3e07ac4448cad10d6019418598f3039a0de4015826507e248ac4228583053206469f6803f05c2538206ac05f042e237c557806b1e3e03544428355083a15a421c885b058a00ac91540d580be085c3a888df1e3e16f4116806700d6405438c80d5080200f4408822910ae146c89c406b80ce01ac38d901480d7019c37f82171d9216f402f8751045a2bcc333833900ca16646108a8511be21ac78f8b0105ca064453c81cd1751019e2de821700be1d441168af30cce166446f8aaf1e3e07b444780651602019c66383391d9240541728a0714f22a1c96a837d03223aec034806b0d9207344f68313059e60ba0c8c02f0582437c14783cd1d365b6a035d81f06fa237c0328b011afa06445748181147a10f4341885124bd019e033806b01ab017c03282170ea2183c2de822d15e6199c46f8f1f03da2c044479015080208a406a8ae915d63ffca5d4229805e171206ac2dd0b323c7c2de8b01276236a4c79823b08260b1403488570d921f9c4f68c85045101ae033805f088e15a42c48583007e04cc1aa821700be237c5578f1f202a151480a806b00be085c46f8aaf0ea212dc53980d4896f27c42de822d15e6)) (q (ReplayFast.packedGroup 6 0x28643418e931c62033e04c8cec8107085c1b8405980562bbc843916a80a703440298af503da0dc2029c0d115ee020c02c834319b6014c4128afb15e22bb40678103a4922bfa067c661040e0f0a02cc08301a2001c02c80cf104a350c3cc8dcb0c3e0c74566810302ea2bfa081cacd15e21b4c57b941d117e2c040818af31d42198c2354103a83a187c7dc80070b5a3dcc26985231ce6145c034902d1ec6195400880b3020606bc8928942819f001c54980590da63ee4575816d15ee2bb4067941d15f615cc08986e300c63b7c50a40cf80b22bc457b8aed0926001c54986d31f722bac0418aff0cc219d433b8af300c62c0438087631d82079c40190751ad217b43f1809f17d90166068800700b205cc1e2408381a2001c0868aff0356052c304817315da07cc56680cf010507ce086814b15fe07cc068417381a218240b98afe8297001c54981ab15d605b40a5810d15fe1b4c0688fb915e21b7c50c8a171ad229d4c028dcb08c506ae0a586d301a20d0c66d8053104a2bec7dc8af115da27f4c02414b8da6034457b814b0686336c4128afb15da014c7dc8ea11a5214f2029c34301a218240298cca8297043457f86d301a2001c0a58fb90c1206ac0418f17109106ae0868aff01a21b4c0a58fb90c1206ac57680cf03e73f348b540cf95d6043457f800715262b3423180cf14fa3b6450e8eb515f506ae0688173800e06aa0a5c14b02e62bc20d5cdcb159a05d61f3808282e70344304800715262bac0b6810d15fe1b4c7318395159a0cf46e58fcd086221220a5c00715262bac0b6810d15fe034457b85e11d42398c36f8063101e0e5450a8b01159a32145ee85b52f99043636980d1000e2a4ca0e80591f720434750806324922c0457593d12f9904360038a9301a2016457886d31f72507457d8af724922bac086816d1b9632e4576410d959a001c54980d100b22bc43698fb9283a2bec57b8aeb1f8205b436f8a19142a26346b48c85300a17a42f38d430c3e125c24a88bf16020a2ca828af31d7e148c034933881a3001c5498aef045a00ac5798aff06e2166457a8ced01a22bac0a58aed021a2b34a4a8689149a3ee2086caef045a2bcc015837119da0344575810d15ea001c549816d15fe507470d8d45117e349c580414b95de08b4579802b06e233b40688aeb021a2bfca0e8afb15ea16640038a9304523ad445f8a191c3620ea086c02b15fe507457d837115ea001c549879915da3b4c08640d195de001c015837115ea2bfca0e834319364bc43cc80d10c5e09acbff40cf8f322bb43ca8afb15ee001c5498aeb019e2bd43eb816d0ae62bfc068806302260164577807708e633b4691411395ea3ee45788ea10e9d03463cc8aed0f2a2bec57b8b010452081c02c8af080a71e541a18172800f001c0a58acd02262bac06888e100a621fc3118173993658520a5c053000e052c621879302ea58520a5c007011e188c16f87492781044e1fc80d100a621fc003862302261e5441292af15f62bb457b80cf15ea1f5c57f88bf00b23e1c5804113a9562ac4174805301a2001c3118113037e2bfc3eb87e30fc2580457d88c711be1e1c3c98b0115ea2bdc0a58aec80a7001c31180531115044e55880d1283a5ffc17494ab07f22bec15388bf037e044c3bb8b0111aa2bd4003862302e62bb43cf85730e2611542438af315e2292c3f3882f17f233ba0b9c0d110fe2ac40df941d15f60a9c45f8b0111aa2bd4a5580070c46294457b817305161b5c57941738e021fbc3bb8a871512289c4b58a31149e1cbc10089ab1082119c0088f5281a3001c311888501a22bb43c98db281a341840b98af7097e034457a80070c4622146bb8acd1b1a2ac48328aeb0f3e40540d58b0100c6105c6b88af315d21a0c1aa8af109263e5a0d5c0070c4622146bb8acd20ca2bac6c68ab10fc21f8c0b984bf202a06fc57b80d115ea222418e88a1029707cc13d8af115d216ac870814b15e606ac2088be11421052e3ae8661029505ce003862302e62212068c0070c4635dc566906515d622141b88173019d001e00380d0822b1f6483640d195de00ac830400795de00ac57f941d15f60dc457a88d7117e2bac580800715ee08b456182290fde1c045798ced21422bb42cc828b27b22a1c5428a89151a2ac45138a3105da27a4527890d054e1f143978d331356191432187d910821f6c0fa85410892045484d400795de00ac57f88bf1602001ca0e8afb06e22bd45288aed0ae603445798ced21421b746a6810c81a3001c577802b14a22bb457f88d715d622fca0e8afb06e202647b98ae904c23964068426196022bd457785731f722bc4b5b923f1d060c145448a8b0cde19cc5278a1d0ae21dd2114cb0115de00ac57f941d15f60dc457a8af7045a33b48508d28800f2bbc0158aff1bda001a04ac47508de09843ed8bda800f2bbc0038af300560dc4676834515d62bfca0e8afb068e2ac4153833f159a0c7457a80b71602428420e8aed0c5606fc3bb811304520d44824826707220e4c16d8475122e02544a4896912de27a450e9209201603ca16dcaef00562bfca0e834706e20d1418e833f000e2c04850841d15da0b6c38380b715d62bcc676862b15f62ac41538acd037e044c114826706fa5ffc3bb82ef0e5d0b6e18e833f159a2c041a38ab115de00ac57f941d06e20d1400390a1083a) (q (ReplayFast.packedGroup 6 0x52ec574830d15e23a842498c6d24aa27344e8404f8056016457b888f2c2a40540298ab10eca001c5498af5009e2bb430f8793053a222c575900f06921f8c78c816d01022ba418682dd15e23ee47f280830e021b7c7318a19142a0e645188c852d921f847998bec8107198457985ad310d020667c96ea809f2bd4015805915ee40540298ab1000e2a4c25f8ea300261d943808493095e079c92a8ec10fce200c4a189cd0fc61f846ff9103009e119c5438ec3234234c483c892315d24bac0a1900901861d245df402b95de00ac1b88aff283a2bec02c822d15e616640408fb90106033c575408380b22bdc577802b15fe0dc4003822d15e61c0467685990d7e3f7c56691792ed62ba2040c08115de00ac57f941d0c265ffc02c8af70e02014c5588aef00562bfca0e8afb0ed6001c549837115ea08b46768af30b32020c1fc816d011235146938b01019e22fc341868b0d0e550445a8e1f079a0a5ca54958b0c0226c424489f11462171c2e4873d08de01b485d408980a6001c6dc805915ee1c045588aef00562bfca0e8afb0ed62a4c1b8822d19da2bcc2cc8acd22f206fc411408395de00ac57f8059045a0dc46768af515e6166457b8053000e2bac53d826b22f22c044f6827b02150206577802b15fe507457d8059045a0dc46768af515e6166457b80531562001c5498aed0f3e3a5c12b857b15d501660298ab1000e2a4c02c808115d6024c576808915f6020c577802b15fe0dc40508af48107024c57680531562022457d808115d601640418007152618242d583f320a62bd44ea9435136a5ffc34182052b161c4cb1484b12f066102044c08100b2014c003941d0f0e2bfc015808918b22bba049c08100b2014c003878d1c9a0d24049941d01122bfa049c0070102014c3c680591c9a115c1a4408180b2001c040878d2b4216da040c08300b2020457a80531562001c5498aed0026024c46b88cb11c22bfc5808afb00561e0c2b98aef0c1216ac05c8acd0132133c23385d48133273c6c0888714362ba4a3381af15e5024e02c8dcd283a1e1c57f90cb01a9020630788e31e7d0166040805906e1020602980071f72020441b809300c63a8404c8aeb22d62bfc45f80cf15de417c63040cf95e62bd40298ab1000e2a4c67694951c622b3450b8a211a8a27a44868ae90c8a562c1a990a28133020404988371196020c1f4932b24925942049c08101262bfc0678fb915e249245778af5000e2a4c57580fb1a8a02645668ced24b903ee5758b0100a62ac400380fb1525033e0498aff160202047dc8af500a62ac40038a93019e35140688e0b15d603eec20965d1ff1034641b8053000e492463040cf95fe020441b8053000e033c0818c60819f294c63c905e81271f5c040caf51f72020c0298afb283a2bfc044802b15de024c13d8ae9035e2bcc7508afb283a2bfc33080530112024c580802b15de020c0998731202a1e9404094b914e6118a049c08300a6001c4638f85102656b41a440838126020c6e640b98672182464d96128127020c829808315f6014c5588aeb054e001c00e8a9315ea45ac57f809315de02e43c6899314a6187c6ea8af106922c046a28ae9308238e491f40b981262bbc0418afb00a62ac457a8aeb000e2a4c5768c61286a18242d586830bfa5ffc6df8c0a8127020c8b58aff15ea2bac57d80531562001c549809315da3184050c7c50e6e2be47aa8b008127020c3c697ff0e2606d46ce408380a6001ca0e8787186e2bfc0158aef202a1c4c61190f503fe022404083491996294c03387be81031e1c61181ff21ea1c4c765829d0c12019c61a4053800e2a4c029808315ea024c7dc8af101422beca0e808119b62bfc5668aeb00560e540b68aef1cc6198457980630b5a033c0d78f950f1e049438990f52f06114c07d40a1800e2a4c0418af501262bc47dc80530f1e20dc3eb8aff10fa028457680b9104a350c6e5861f117e2b3458080cf01a22bcc8f1871310e200ec0898489094a3e8c5fc8d6920262a1c8b24113a24208343ab40d1993e3dca067cb0115d62ba4c2094b28173020c57a80071526014c3eb8aff10fa2bac0b6809315e23ee457796b7019e2b341ef8d45117e2ba4c208b01247e31b45438a8915162a346b48a1d121a454c4a893611e5247242058381070602e2067caef00a61f5c57f887d15d6024c57880831f722bd40038a9324ba33b404c82a515d102860418af5000e2a4c02987d715fe21f4575816d01263ee43c784bf0ae61b8c50c8a2113e224340508aef2d6e18bc9d28dd522f2033c74940a18fae2bfc44a80530f1e024c25f8c4901063ee40038a9315ea2bc42b987d715fe21f4575816d0dc628546428a191ad2285c45f8b01278a388c91f848b15f22ba43898d452f062b340dd8af31d424be497a922707aa3afa049c05301262c0405084792ffd024e45080d115f6507457f802b15de020c0298093021b0e2c80a40d19142020c029878f106e3f2c577802b15fe034443e8aea81a3228404180530f1e20dc7e58aef00562bfc57a800715260344566833d1a8a115c2f88ae915da1ccc6768f73024a560cb10985681a3020c57a8007152605b41fc80530f1e20dc7e58aef00ee0344576857308e6348c676809915d2610489b40d185d20fe4577808315ea014c3c781f1000e2a4c25f8613095654e45db85f91362) (ReplayFast.packedGroup 6 0x182c05b8fb900c63a845788af515da2bcc0278a6914c229ac5278d65143a4bd498e848f00ca577c57d4065a16a001c57e877f0ae646046a9813700ca01344bb40658146378c49d87ed302e2faa02cca6313d219843d59140809f001c66e8afc8057001c57e802b1562013c30e86210c162bd45768fb900a226ec5358ba080a3018c579805115fe3a84578931d2eea122440e87132f5214940f187491816227493f87bc80a3018c7508af115da1e94579800715fa020c57d8051143235a498e977509121e2c87a40518cc242d436e856b00a229e46b48d07263a130c43940518cc2224c12e8fe300522e844f08a63228227a43828834809f00ac558806315e6001c57e8a9300a22bd402c8af7009e2bb431a876d010221ac38c8ba114c629ac5368d0714ea2874486806515fe19843eb889315f61f8c1be80930d063c0436f86dd234209b40b1856b1245024e406806315e619842d5800715fa22d445e88cf079a2bacacc846302da3accc428215261a1032032c00715fa2e84536890d14d628745348a4f00c62bcc6398e1315d6566457d816d1d6a01943ec86630d061a1c34591c911f20226791840c8107198472840818b56001c57e876d15ea018c57987011742298c5358a75143a0204341808315f615cc3eb8aff18e621bc57582cf1d6618ec94740838b562bd40318af3000e2bf44068e13116a2bfc467866119a6118cbb9880e8103001c57e8ba114d628740318af300ca2bec4068e1315fe19845328aeb119e2a0a032cd530fae05b40e18afe809f014402c8af70c0e3ee40318ea115e22bd45498af3000e2bf40328a6114d629b46b28a1d121a4bd434d8c5f02d202740278c7315d656640b68951113a384c1be83d915f5013e57a8af114c2359498e8fb9097e013a032c0071c122bf202cc05115ea2a4c0158ab100c62bcc0038afd103a1c4c02c8c530f222bc43a98755091212940f1931d137629ac6e88acd26da074202cc71300a22bd4549802b1562018c579800715fa2bb431a979d00b22bec2b98ba114d629b450e890d0fae1f6457f8c7315d656640b68eb30dc6198c34186870d1658a48e48eb680b3018c579800715fa1e2c46788c11afe4d24575959915fe00fc330887722321a44531405180562ac40038afd0c322bb402c877f0eda2bec0288af680b3016457b806511862bfc0158ab100a245aa032c71326563b3cb698dfc80a31e2c466805080b31814578861915da124c549800715fa00ac385959900c63a8457996ed1216298c5348a61013e28cc6b2870d18be014e3808d3504fe4ee2015c1f1000e2bf40158afb00a631cc5758ba7176629b448680590c421864549808315e901660038afd00562bec0f8805318e62e9c5758bb314c23594535806315e62bb402c8af719ce2bd498f957115e227543058a9280b3207438985fb14dd014e015961480a31c4c11e402b800e2bf40f8806315e6203401585e10c16181c3028a93202e2bb457a80131c5a298c5358a75128e28747098aff0cc2224cb1f87e30fc23d945f5893b01922bac46783c6805707c40318af3000e2bf45788ea1005612fc31086191526405c57a8fb9242e29846b292f51b7a0274709804f94c627a457a8aff0cc2190c3f0844f228100ae0318ea115e220340038afd0ef607c4579802b1526187457a8fb9009e29846b2931d2eea122438985fb0a49013e00390b280572bb45788837000e2bf43bd806315e602dc716863514d2298436988cd1b0228cc6b2869b00561a0c34b8ecf15ee1c04249827f13a100ae46680631d422bc4bba85e70d6e4cac2bc8ecf0912056c54085d6800f001c54980531562016457b802b0e021d940278b0100c601945798af501022bfc33080890c12187c5788fb91d422bb4249931f151e004c4f789fb13fe075c80a89e91b021e943f086430c8a37fc8d7850500a240fa044c08115fe013c580806500c6016457b87010056022446592b10fae2becacb901515222bb4a218af11f723a84b67956e8113013c580806315e6019457a808115fe198402c8af700a600ac0038a9315d60f9c3eb816d15da2bec4639015121e3bec4448d7115e20c34341880f1cc502060278ded1601013e015804f15fe0dc4a0e8afb0102182430f80d08103013c1b88aff1142014c0408a7b1fbe5d52040c059009e2bfca0e8afb06e22bd4450808115e60a2c546890d00a62ac40038a9315d6020e70e90a28103013c57f802b00a6001c92480810c3e39cc23f98d906923b72040c04f15fe507457d83710056016400383c501a1013e0158059000e223cb0a9015009e186c46f88892646020c7988081014e227c181910e8103013c02c8af7111e585446f9323000e2a4c015808301020f14578805315622bac78c87e315e63a84335866d22ce31b45f64083809e016457b888f2c2a237c9918aed0056186c36990150fae014c5588765000e209c5668a5715e60f145788ea104e10206027805915ee223cb0a88df0056186c444831d202a22840298ab1000e2a4c5758f310fc602042d787192ee62ba4c2094bb1ae6203c4b69159100229fc09d890d0fc20362040c04f00b2223cb0a80070056186c79888df2646227c57980810d061a64783962a8103014c558805915ee2bac78c804f111e5854003802b0c363cc446f932315da222436990150fae1d943808a931d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e84080800d0e3640243de87bb269e053e78088bd079a018c1f794a924b62f3c8118c5b0a361854478802d1e3a20b41434101800e1e843ae8f01117a0fe40318bb9318617e45e786150c0e062c01f88f10ace1454c21972307de0b7c57f85150a1637646698acd06fa07b408040fd901a069c804932d01fa307caee814f067d03f640681a720121c4c996809701fa019c8f6814f8f1607a429240fd800e069c996880d2012025c38981c307f2384c0448063184a36543c4900501fa129461593552a222fe47d388bd19761d2c29a82db1bea053c105820903a234441e7863080cf019c3a941a7812e203438987bd00c60d0c8a5828d034e00bca888c1321e90d16003806317322c5481082e3174625b21a1c007012e1c4c70980890386018c5798d950a4a4b0c611845b0ab61d7425a834517322c548108b3f158e25b453c89f1131a3c145228b5106862b8a1a2c3f900c62bcc1a2887314c629d44c58347301e31f45868abf2bf22b6a1a3c06326da51a4478896d160e2c14b4282ee868b018c5798b1716822b245d08a63191e262c51a8a4515ca0d0e9b69468867f1c4c9968d7f007d0cf678088b11f15070e0038e1303862bf2186c3091c110bbe3bc934c83872bac17781c30276018c579830d15ed0ce68eb86dc861b1c047048aff15e20c263f0914085df022457a413b8386233c044880d12b630a4ad680b2826309fc4034089901a022446688b68113022440688cd15ee1c4c76794911bf902260038afd101a23344d683cd026230ac44a80890b1604ec3ae8854827704c46158ae9101a23344d683cd026230ac44a80891eb2018c579813b05de1864577866715fd0bbe2c588cd0de63bdc6fe413b8e62162c57f8aeb101e335447383030f2e006c31393ba81133d640318af30612001c04480b715fa2bac4078ea115d22bb457887010ec221e495b8493177a29b4177890b1e4a04ec16c890d0d2e4b7c6f14309800e018c5798089016e5ec457f8afd1d421c043b08ba710e64a3c53182cf22021c94577408981120c0e003959b15f90226003830315e22bf4575880f15d22a4c57680890e021d8495b849314d229841778bbd121604ec05f8f251b0228cc4d1869705b2014c6ff90ba8607001c432859f16c22d8c5848b1f0ec2566c43c838514c633544cc863f06b50bbe5308aed1aca373c5784131901a233435a88b4820304c408042ed95da2bd457b931f15e10b8e003806315e62d842cf8bc71732408432142df800e2bf216dca491c8d0b1e0318af316a623c4904400f801e1ef2155ca6515550a9e2e385c900ea493a143cae915e60a1c1538877055613b456842ab8646374454b42a7800e2dec5958aa915c62e64190958c854b0c2481d429d8ca22fc214bc16b1835017e435805e8427084c7f4428b963a1974591427983fe582c1bb42718aca156437a426ba6aa1772061c71b0185099e7d9803084c3484c54f417382e61aaa12bc32324f1085e36e8fcf042d095636e85e70a8243420a5d23905aa052a127c7610e020c8caab93e703820b5445193e511ee110469b423d8aee1b747e78680845b0c8c24588f70fa24ce46eb90fc814b0e4c6f49545014908a698290ef014a0e44aa2421d87a64da4202894b17d6093c8cd42178a66245a100c8610e4e35ea00bd13b0666005c2028200841b22741be9108840f06fc13941f794c6298453a8c85123222920fac8c526f234b477f41d788e61c043b091f90ae6363c5318a69037e07040dc8d811336133c64090ef2c31047e13e8d60823709744cf89e3073a009408f811b03ad07ce1d082dd06320c5419a81cc83db1c6c38c87b90aba156c13c8a7683cf1c643dd41d78b9e11cc199400f801e1eea0e1c8cf03863c0440d93748387233c9bd86ca83771f8c82d4079864621d4531898b221601e443286da836b0c8c43a8a691b02298c64787db08e6433474885330cfd06bea3880790e5a37aa0d5c7d10f9e245a050c7490c4a02820d4c58b119a2fca0bac7490c4a027a0b9c82f0379058e15c88570dd621620a5c5a313d50406c73855e801f090411d8101007e142ca87800e829323746508c41086a06040a44135990e2eca092c2c3066a10d2089c74919be027a081c1c70622342a07dc1830c3a482c7358c451c4a0b1c01040d98e02351c82d40d5858638f2068c11f134101161bf82d106462a1c5428a8d131a341c4cc890d1bbe0be443a83592e26102412a840703ee04641378135008a3412067c97d0555032643b8a6119ea3a345f640c385c6540205ccc6709562ee430140a78d0614ac81240a18e9217542ec847f2f8d027e3a497c28133006c10e84e703c600fc0de81788127341c132841a81030b0c4058cbb076a2fbc1e84065858610d465b8f51029a30da02cc02b00ca188430c860700b22984b008a93000e2bf46e88acd18aa3c2202ccaf92ffe0db457a8af1000e2bf40318af313723ee47508a930cc229943218aeb09fa233c02c887323561d7455882c319ca30f2032c02b15f201940408ceb2c0d022600381a8810300ac57c8afb01025842041c7ed17810206673806595da00ac57c806315e6001c57e8af500ca2a4c0408afb0efe15cc0418aeb2b3205b443d8a6914d629b45278a1d121a3acc6a986630cbe1a0c343868b0c9e472404440838f8e31cc57f408180560d8a032c02b15f2) (ReplayFast.packedGroup 6 0x21a4230405d8f22017207dc33701f50fa638c84ac87cf16ac62443df8f1229721ecc7152bcd0f3e16e8924878f16ac86943c5902a43521e1c71310550e7630c8f7087271c4c61f41a38e26068a1c8c71718cd0e0615a82de86ef00ac58040e1982203821b8d6e90111062eab0818a84bf409c12f436d8cae2bca1b1c65b15e50d4e5ca818b1cce2e1a1a7d1dd17e90d363898752800f001cbd8434b800e2daa1a4c0070d810d1e0038bc6868b001c6674343800e600a19fc00719c10cf600391c483a7001c0e94339800e56fa186c00730350b8e0038c6285b7001cb3542c7800e593a155c0072aed0a3e0039728851b001cb3a4289800e3702143c0070c5909ae003834e84bf001c5634247800e2dea105c007165507b600388ee83d3001c31841cd800e0d320e1c0070695069e0038b928337001c475418b800e2e62098c007167d0446003863481fb001c5b040e1800e2d4204fc00715c502260038b84810f001c3cd4085800e1e8a031c0070f4101867d68b8d124500ae00387a5106e018c579880d0112384c0e180fd010a00ac478806101c22dec5cc8b8516c22f1c5a8809f1c7602ec3f08467010e38aa070c8a11066018c4788af3106e2bfc0708b4b16922d143b8830c81c303845ac8b750ec238243808cd328164a3c5318a6914c20e141cc839708de11d44f48a331aca245c637894913b214140a640e181c21a1434382ef16b61d847048cd31d1e298c5358399072e11d42a48a1d23ae3aca070cdd914ca440450b8a630dbe1b7443b8403112629e4539811113e226e449796350c862764297844321c9027e003806311e22bcc41b8b7b17322e145b08bc716a21f8405d8e3b167e1e5c043963508de027c50c8a171ad227a462f87e321360b8a04fc0070dba38c42b48aa92202006c4fd908b09e5021e4f68c8f1aca285c62f94df0db9018600388a11066018c4788af30f4a021c5bd8b99170a2d845e3813116a22b1c3f08701017638ec3b28f110fc6245c48d9057129227644998ae92012010403089ed191e313c6b28a1718de0ce2030c00716a22f1c5bd80612c6a01ec2378e31218600d2043c06315e62284ab1887314c629a45308a6b191e27a44848a331aca28740438b7d16c62dc45c38b53058e2b24805931d18be066c9b0804b065a12549a04087aac621cc5318a6b143a23c40438b7516b62d2c342899c810f558c4788cd3072e0e641be887314c6038453a896d1bb227a464788330fc21c0448b928f12920b3c0a684fb0f761efc38d871931e60c6403493d5010e299c04f414d8c8619240a094c88263001c38c87bb0a2a13ec006806315e62e645c28b6105c60d1481087010b3e281c4de800f1856261453e82cf252503865318a751b922b5c56d98010611027e04f8b7d16e20aaa04fc7a501c22d6455087610e0238242cf832f19a6298c5348a611d3a0e641cb89e91466359458687e1122e31bc34d900912922764521804101e6027c282864881c303847e18a9d0ec23824197816d14ca334c5348a6b004e1a2c3438399072e28cc4a38a1d1236245c37289331246475c0218101898a09fa070c701061902ee1cc816b1cc5027e24a813111e90216015818b101a05348048bb906aa0b7c07e8e130112027c04287192d8612b204fc06311e20b7460f8c2b007e22f495d868301d604041638d15140d0216003880d029a40245dc80890d8602142c085550bf2180c8ee8636810b20340a6818b01c21b0c8048bb9010a0ff42fe84a70ab65c8c241853b0175021636180e1029a062cc84880d20122ee4bc1809f0062021405dd3b105ba104c18a82150422216204fc50b0a76159c26880ba80570534406900903160b747f2802b013d062e00382df1c2602240e183f92f622bfc651806315e629d41478acc829b02241b6814d15e9053e9f3912c829b384c0e183f901fa0b7c0318af3187a298c53a880f18f904060318af31e020cf412092bb06fa1efc075889309f62e8c32340e1800e03f4709808903860fe4406806315e6038401e80391dda5eb408088bd0d0605341208d4f0f7a1efc1be886b0e3213ec28d92bb005e1d2c0758057039a09acb1188f1063a191c50389bd1a0e29f45d788931731053607e81c31c2602240318af315fe132c16f956311ce2ba2080c00701c200f440680392f5a3bb407e81c307f2384c0448063079a0facb6982892e5e21ac38c93550a363c7429a8ef710b222c43d098c30f624774b9188f1069e0c5414340e1800e03f4709808903860fe440680631e0222f41e68101029e30ac01f8157029a2bfc0c5875d0f42136c26e98c30b2a16acabd88f131e6069c07380e1063a01a416f88e7194a2c1a0d3c00711e20d3c68982868317203478088bd0202053c01f815703860fe4031818b2a2200bc29a82468317203445e8c2b01fa1eec3df951710d24fb412f8da710b1053e00380fd03860fe440684a70ab615543d087bf10b2097c6544101800e203478088bd011204040a7900918562ee42fc860303161c64c2191dd034e159c2c0802b0c6d069e0c5886b03860fe440685530f722164a158ca88317070c1fc880d0f7653f40c5414f8202203478088bd03860fe4709808907de52a492d8bcf2b7255ec4348bb931e608e43dd82c5029e45d442c418b8aa632a2080c007101a3c0445a80fd1c2602240e183f9109a)) (q (ReplayFast.packedGroup 6 0xcc4e740e595f602d6072961280df0d2c003831d17a21034446829b05860af42148afb2c2601bc0f18717043e3e0405a8af501cb281400340b585be2bec0058aed0ef247e42b987c514d22be452780b480df001c16f8afb2c260e9c0058aed0ef209140378af523f215cc53497ff149e1c4c05ad303108101be00382df15f6584c1d38ae92d9e32840058aed0ef2388418e806f15e202d430e8aef2d6e039437c81f50ad214d4580850d23f21a64b548a4b0fce56ba072c00b15da0b7c3bc8acd0d0637f45808145251e59ec741807122aa46c205ac0e71a1a1bda037d1d300bb184437b400b85be38841a58007063a006c0a4805d15ee1e440058429111901760a482df00ba2bec71080b500de2c040038af5097e0b7c380961519420e9cb67815915de485407241598fde1d9c5d58e7d251e399c534859b0b2e16742a686951466076a0a4c05d113a5852074c41108b503967dc8e6680170b7c71080b5069602a47dc8af100ba2bec00391fb14c23594005848908ba17b4310893080170b7c710834b01521e4402e80b500360c740058621278600ec890400b80de0b7c71080b5069602a402e8afb15ea2c048fd8a611aca0e04578879100360c7457796b70016454c279809b08ce5d6c7bf40e3884e1eea02ec00706960b7c710805d063a1e5c1a0801b0586088c0d08acd2842551c7c080e280bb0d043cb82c3052a0b3440a805c81c7038c1a0801b05861e5c11181a1219e160402e8af72a920b7c3b08aff10e640545318d4f00662ba2071c34100360b0c3cb8223034220dc1fc90351b2610f47c8954902ee30da037c2df1c420d2c00380e305861e5c1a088cf00de36945f28f5081c758546398006816b0d2c00382df01ca0c7405a80e30b0a0524b0a40e59c4202d400386270306585446e86fc81c7189c18e834b0036001c0c180e91b46055c9e180e302b213c47f586af23a6585469282b711ba58f407241598696001c18e85850afe00fc15b8d2501cb088410c8f5f2c2a237410940e38696006c313831d000e060c6d181572786129c2fb803f1a4a0adc11084d72c2a237437d40b59c420d2c00384b521da22b421f834080b703fc230400b95de0d2c71086d3000e0c742b4949b016a00ec0bb85910b2600b400d80e302b2055406f94490016016c0728a191c521182072ce210da6001c05a8177069600ec2c9801b063a15a4a4d859101c6056406f802d2892002c02d806902aa2bbc4f88e190cba1182071caef1c421784071809b2c8a12141b640e395de0c7406f848d00d23e0c50c836d13e240e205ac6d3293615a45778afb1c420c742f080b501ca155c275828715da47e45358a1d1c520eac1b68b011f061a3c071890689d703942ab8aef0ad21b4ca4d8afb016a0d2c710801b091a286468391fa891b2bbc18e8e2907562c0434786e302be12341b640e595de15a4369949b15f602d41a58e21000e0c742f085910b2600fc059802f00360adca10877309d621cc0728a6b1f062874714836c816b178405a85e10da6026cb228fb9222635a450c8e290826118229ec59f26ae2e3487493af22d23192297c2e9064e097a296d8a106e914ae15c88568a47114c22b451f971a232228dc4f70ac64eea28cc17b186d145e2c184350df11456622858929dd144e34184568a23190c86186de8a1b104c22d450b8b5642da27ecc8519ea0182276c6890795139e5e089db0e0630bc6f280050892383c3a18765277113963c4840089c7110420e803e89bb182c301902d096223ea26dc45b2f7a118226cd0fb1dce624c22b44d3a1f614dc8c2884708ae636480c81291df9134638b8715037913263108d08898b1c5cbc144bb93d226648a480ed0975028e4608cd8809715042cf849b13962504051804b0c89130e32f84c481071f2c3e4816b19662fac04141658efe21ec5358a1d1aa605942b98fcf075642d4536890d14c235945348a4f11424c7424788f910120a0441e44998ae6354c7e7906283b712644e389cb11ee076c48144b7a42a55fa248c5731aa618ec37242978ae648bc420829f0986124425b868b124e2454264829702da14c4c9444c98dca50b4262c6632391130e2b98841053e605c91784cd099214c48838d530dca1a2c343866317d912de2b986e3216a0a5a25ace21215a0d2a257d4d7007d12b643b809e89530c749368e20892f2e9416f41c58a5a210204cc8ad0952006c2c584ef057e02640e28859037a05e461b42af83ca3f1213fc02b202905163bc86da8003051439f827f277200046f142a985520aba1e4c765079112561698bcc829b21940a640bb8cee02ea032c78b00c9078634781e0890f218c84b40798efe01e2007d009001d0f1e35783c6801318e400444798c72146a235c6390a3d118e31c86c688c31964579445b8ca62bca22bc65515e51156bea8af288a75cb4579444faf6e2bca07cc0f915e503fe07f8af2820b041457944478a1a2bca220c6bd15e510e63568af2886b1aa457944318d4e2bca213c51715e5107635c8af28837146457944178a222bca209cc0115e510462d98af2806b199c01a43c9800a0f22032c33500c910362138986881716f45384405911e53c205ec599017902063cb80808807315c857440181521392190c3211a310ff685582de81eb186407a42998b320a621f9c3311b5d0676191819c87d7) (ReplayFast.packedGroup 6 0x2bd46b28e1300a25ffa027c303085a587c388984d063a10cc25e8485063a0c0c219842d0e226134b0f820b048e03f4574923f190e013a242c8a130823ee42348cdd14c22bc457a8ae9190a48fa234cb1b08bb1de4b3d404f860610b425e804e88670eb49cb442d892e2e9c105442b833e613417244298e021fc463d4147828e50320b3c167239110960cf8421205a118422b85372bed10860cf85d90bba1ba429b845a881b1a2c5e043bb8d16014a1a7c4ab0c1a205c3c4858b1f1a05fc8068d3909ee0d3c00e43a7805e227438983a702dd0ece000887686f30ecc1ad8b08864b33040cf8325113a32841d383bb1152229c698868308b6115c29b8417294a17542ee979f09ba0de21f6c47b08410de61f692b316b90d2e8c285dc864b2284172c1ed1129054e0cf83cd11420a34454868308b6115c0a991f510710a26213845a84371bfc14487bc8433086410d8797003d0b869b695892e390626435871b0e320622166c4170f810b2e230845b02aa3af215ec00f17950ade1d080e3265a628401f81051cd90aa60f3900908a50a6e85f8e4083cf106c0f342958e2e3a7a0d2c4b303490a1e20b8e26846b21ac38c845306f105be07184172a3a118422d815502dd06763089009265a2ee40ce400b8c22474c5dc800b1641087ebfa8ed7007e104c21c845a84274cb438990090f76109c20d8417314200fc1d28fa683eb1fdc5dd41a58aae1da2071c713103e038a0d0c1a10f75068e3dd94fd0343105c018419da3a61aea0bec8a50a3a1b720bbc6af09660f0c2fc81e3177105be01f823f0345039601880ff08ad019e03387ba816b109c21a845a801718442dc400180162becb098001113900f634a869311462104c0b91db1e7a0aa2005c001000e002c580802b15f237e4b03400b80162bb416f8e21063a0004003834b058638f457a8acd06520fe45d08a631bf22bfc0198ae90126039421980b507c661e40d0803d01fe3072072c00707f20b7c56683291c420c74000834b058638f457a800b15da2e846fc8aff012605dc0be83250079024e5308c850d121984049403d959a0b7c710834b000e0b0c18e80011bf238f40058aed1742298c57f87e3191e00f42ca8411033e489c5788aef30f6423a01ec2df00162bb4710831d0002001c1a582c31c7a2bd45d08a63159a37e457f8a7514d628745308c8506523ec41fc87e10fc62fac4a9816f22e629a45198779033a039401e41a18002001c6fc95672c01067616f800b15da388418e8001000e0d2c1618e3d15ea2e845318acd1bf22bfc0198ae914d628745308c85065229d47d883f90fc21f8c5f5895302de45cc48b89a514d228cc3bc80e50dc659ec5c6856907ba21640a1878b15ee3dac79a8af915e2353c11d82410062138c0a4c41708b5039616f86830d2a116c82d90bf15ed02d616f800b15da388418e8001000e0d2c1618e3d15ea2e845358a1d14c232145348a3314c629d4566832907f210cc21e83cd11b62bfc6988cfb04ca229c01987e10fc63ec480a8af1231a1f9c574905b04da0f8c57b95dd0f160d32000c00b15da0b7c3bc8acd1c420d2c0038001016a2bec3c58af70e02039457a819d02922c0416f88e50306068434182cb0df23e6c30885832d6e6284b67928e834300f416f4149800e538c2c182e081cb2bdc0728dc3000d02d6000800b15da0b7c3bc8acd06520d2c0f88007106e021c39880b515ea47e42b98a6314d229846c08c852c260e9cb678ae9029217849bf8b0119e64a248ef8923124e24444e48015099e133483f849e82932ba4b6782df00162bb45668af523f229ac50e8a611aca321453189e90652001c1fc8af11f72354c8c0814916020eac2cf92f51ab625dc325861715f10526679928923be33da01ec3cd2cf5000601e814915f6585400383a72d9e2bdc380800b15da0b7c3bc8acd000e000457881a115ea075c577802323c5068600388dd0341000657b800b15da0b7c5668329069607c424981a513d659544f78235145e1fc400041a58bc22bdc0058aed05be001cb5b80231abe2be20d0c2df1c42001c0c1861105ca1bdc58086831ccd052601e8af70e02002c57682df0ef2388400383f906960c7441b82c3029240d49b78ca1077215a429c885728421f9c0088d5109262bc42858aef08e6133c4e789cd144a313c6268f790e7505261a580070586002c57682df0ef22b3457f80e515ea06744728fc9314211a457440e595fe0df416f8acd000e1b4c70487cd14c62be453a803311262ba4c3c8661074a067c20b8461020a0dac037d5670f7d00f616f8e210696001c037803d030605dc2168af5029230dc641403d80de0b7c710834b000e00f457a80e502922e2c1e6800b15da0b7c5d08a61190a0d2c00382c310ae1f9c40988a7160105260058aed05be00443bc8e2106962bec8fc857314d236040a440e580162bb416f80110ef238841a58ba114c629a46c080e515f615cc0a4c4cf08ce11cc57783e70bba036c2ea40e5800e10ac56688db15fe00cc3e68ae915f232ec1d2403d85be0d2c003831d01ca0adc0f2821b2a8e069401e84b50952052457d403d807200f42124149800e2374b0940e5800e039446e88e52c290396037801100162bb416f8779159a38841a5800701ca12d41618fc9314200fc574815b0df23e6c2b4858915de32842398aff099e))) (q (q (ReplayFast.packedGroup 6 0x1874ab8812da1c205ca027c41708423b5c0de40398072186402788d90b1648ac37e812d1bf5013e16f80390c32002402790a700d202840d88a8702ce2c020d8cd0707025bb20b3d6cf0002618c7fc86831cea2b0c8af9123176a0dfc574407f801248540008a0d29e655fcb6798412e1601fc543898d1a0e0be45d997f280ff3fd484198ae809f2c040048f0914c2013c536890d190a01fc01c861900020584c208afb30c64be441e8b1e82c302842ec86ab0e921a648b240a1913a04bc1d794610141013e642807f00721864004819f0baa176423d902d08c2115c2138683087200fcaa8804f17f228fa03fc0390c3200240b0807f1e1105860cf85d500a31764816855a807333ac16f97ff0072429c30285ab0baa01a400f8009039a00040e996ed14c6262c44e837d025e50e4a3084812a8e3c9cbc5808718d22b34bdc82fe80730024bff8051113a2c041be81d3000221dc536890d14c235946428a6313d20584c208afb0fb200e20b0c37d17fa148401c8afb030a2bc429083510f4a167c9ab869921d21f9c14081f522ca5f344ed8713129a13d43dd403982ce4be401c8cfb02c22c7a03fca61190a1562028c009000221dc5308c85033e22740278b011ff21a0c22b845b205a0d2a027cbfd084a2252004caeb05be013c44e92370012014403f8e1303a6587c673887b14c25ffc3d28af515f62bc46b283ab0d0a2bb498f816480ff227491b82df0012587c02883ad009e01fc5978b1b0ef221ec5308c85036217447fc41b185be013c44e92370012587c03f8b1f00a22c6c3bc887b14c232141d68b2f011e06c434c8ff882bf2dfc1e98b0c80ff227491b800905be587c03f83bd075a013cc20815f112a07b42b5819f082e116c230828302aa559cad7415f913a0eb4c20800905be587c03f804f0ad6227491b800905be023c1d6804f033e10ac10e85dd09a6116c34188772fa2298203fc89d246e0b7c004961f00a2023c1de83ad06fa013c30e849f0362044c2ef8d4b19d64614042984109d61eec60787e7229601fc7138b0104e2618c0af89b6843b067c01d84b30bb1027604e894c831b2e5c1e98b1282c3101c0b0840882cf2a7497c8aac82c305840b3418590f629846b2882916862d9424786971f4100e65cb92f916bd002644e923706fa0b7c02780390756384c0c28009242a2bac57a8a9315f63c243b9816d14c229ac5368d65143a24342078fb915e239dc2cf869b1e52130a004c89d007248dc10e828f05be013c0c2889d246e00e470981d310f629846b2821d112a0efc0c683ab077a0eb408881130e3640c4004829d0f7a1eec8a591ed0a4a0bb2147c5ab1fce0164089421d844e00e20c2cce70073227491b83ad05be013c01c8895030a07b410e92151956147420b421d830a22741d682df043a2c04c2084cd1e1108760c28039112a07b444e9237075a61041df837d05be013c0cf841709b60b2c22d84610bba1764341815501d614e4088806f2822138c11283432b6a1d7443b8a6d121a2bd41ce84691cae3db42044185807222741d69841077e0ef416f804f19d6061410e80f52ae22c0497c824b950e341c5d98afa843b227401c818519d648dc1d682df009e074c254984110f629846428ffd1601061691b83ad033e105c26d81b0807322741d69841246e0df416f804f0072061490a887714c229b4642890d15ea08745979267155908767fc8d310ba21ebc54e4185807222741d6984106fa0b7c027821d0a6e092c2678184849721ec2468a61190a330460a8b2e843b013c16f889d075a48dc01c828f0b560b941f88521077e0ef41be803b043a52f412583070bba134c2ad847d0596116c22a834309c630dc15c8be6843b30cc43b8a6d121a29846428a631332610457a821d073b2cbc60a8aac843b60f445388b30d2a633c203840902d60872147c11110ee298464284f7007506163bc8b428077067c26c85d88073227401d8ceb007100ee91b83bf077a11fc30c80f50b0a044c0cf800d0a7611ac2ae803b030a0e7201cc89d075a610491b837d05be013c0e98039051e16ac30285d50a72283427998af0d062a3437a890d02be1024862428f83a621ec5308c85315e0a3a01cc89d007216ac8538307860e34f44374039913a48dc0e983ad30820df416f804f10f629b44868555036200e41fe41b18842225201cc19f246e0eb47be84d909b62254374844708ae5c748fa81b10072564a2aac1d30aa915ae580856598ee135a2b1c3cd276a61022afd357114a1a245ac455b88c243ec22b45358b3e135c34c83cd0c8a03ac736445996b214d422c455989ba2c022aac87b14c232142788a0c8a932a1c6838106836300349b68d3d036113660cf84db09b217522a2c8650c9115067fa868917c514de2678b7e8a6b1a143448b648a3b21dc5308c8509ef610426b8b0089d713ac58044f3ae163a6480d911f114913c62788b27163e4c9459444f189e22d745af93f5161113c634c92f920363c849928b1289d7074c43d8a61190a137657886991fe9135e66092f916b1133e57a984118ee3302266ca61190a330457a4051811e014225ac113006112ce20b84da895316ac3028fe70225129e7f298850631127e388984c891b2a8455686892cf510ce597832d1595014623f8c18809f0b7c0278303085a587c388984d1f7212f466e8a611602) (ReplayFast.packedGroup 6 0x1443d2889503da20dc02d880480a32f7457c859f0a7a000c028405b8e02052a028c5012065013e02280390012016c0b3804f0c0e01443d8404f8072011402d804f00de0024003887714d628745308c85008a12fc4528af90fd61ff457585bd111e01844f18a0b047a1484abf405b912a07b402d889c80df00e457a405b85062ff2027c009113a2ff423f80a6808b002401c804500b62c042d591cb033e1654027820b0262027c07e8ae9048e0f4c13d837f1c2a073c5ec8a8515122a2c2478089133212ec5278a1d07ce5c4c85a878b01de1dd40d3404f809e067a02dcb0105be01140cf8351007216ac8e585950012001cab8887714c232146b28cf509ae2e34874891d134e0f7401c80450b561d248e5819f0012001c43b8a61190a4594ab88af50b2a001c43b8a6119ea32146b290e9171a2f042af8a6b143a298c4c58acd15f22bb4116870305aa25ea022cb0105be011402d80090072013e0038bf7000e1a241598b23161a2b6c095816906fe21d45318a6114da2664642890d06b6290420480f10c824da48aa9054808b0b7c02d98410012000401c804f011a1a0c0378b1b15a62c1480d8135008901be01c800900b6013c04686833082117202dcb0105be036c01c889503da016c02785e10012001c037860b213e04bc3ae876104b2202c7c6978a82d31de459b412f9d521f9c804817280df002401c805b00de22745fe852115ea001c5768a9310ee29b44868a6b143a29846428aeb02d205b48b98061025d036e16f8009000e31dc0378009009e001c06d983d159a2bb45d08a6313161c3c03484d110de0b3c7d4415f8bf217f425884c523b9036e03780090072016c06d8af4825f50bc48b40db800e21dc5358a61190a287457c8aed216a1f44575851f152605a448b406f8072427c02dcb010072013c004808d0882138c037805b05bd01be44a824103da01bc052c4172afd016e0048039000e013c046841d08821a0c43b8a61190a02942ee91850ab6016c44e83af06d22fec43784530b763844c1e40a58072013c004808d0d06001c43b8a61190a2bd456680a50a1622745fe847d037a1314c1e40a5801200e4046868309c609b42f08af915da0024003887714c2321445287fd14d6251c50e8a63131616f444787d115d63eb403089271526282c10b893d14ca15bc0528680811b06c422b845b0c1640b48c28344809f2c04027808d04e2002401c80db025e082c04f80fd15d20d1c168837f07a6406c9e38a851d0a086a097c04f011a00e4004800710ee2984642984109ad04ae0af8b2281bb122c9138ebe81b70234004804f039a001c43b8a61190a092c5318999025e3fe2027c04f02562c02027c08d04e200e40048895113a3c9c02783c11dfa098c134821d0bba175426d81110836036c06e81bd0e361ef442182232ea904ae16f808d0012001c43b8a61190a04ac2ee918508b605763418ff88257002401c80070076174c7fc899530460b44106408d84e200e4004808d113a2ff41d882df0506118c580800710ee2984642828309ae157c1e687e7201205745fc812b0bb2177408891850a72312c4fa824106d612e4ba78567095d04ae80481bd0255057638c895c82570444095902d2872481c2ea815d230a14e462589f504825c12141c41708c202b615481052acd023616f8b010072023405685d90bba044423380b700720024003887714c2321426b855f1146298c5128acd15f21c0c57687790e5e22741be828305e22ef45784283978a0a72056c06900720024046800710ee29ac5308c8509ae157c4518281143a298c4c58acd15d62bd457c93210a3e2bb485a87fd122e198c868408d801200e4003887714c209c4046889d050617642ee8111230a156c5fd845b015a041422996f70d06381c6429645067260f43c582b8850700e4046889d17fa0ebc1be8271112a0024034828f016e0bb48c2855b17f6116c08281bd0d060a0c01f8e070ac2001c14e875d0596446a176c28f0baa037406d80b700d2001c7dc829d0eba446ca108853109614ec8f68447037a0b2e61982b983c61d6214ec87714c235946428a6313162be4b3d8ea9171a1ff456682f910ca0b545758af107ae378c2f4428f822240b42ad85d4811b03fc2ad85dd0baa0234088427180720b92125cad115a62b5c56787790d320f4cb3d41cd84162c0404f80fd15d20cf41688d02825f1a6458f8b09223a0dfc1e98a390c820de2094cad70d3224a203fc1d31b05013e09781290bba4614230403999ce33ac0278039039a092c03f82de84971c3c3d8847b037a023490a80310b56059c38d82390f821ef44408479086239d422b935323e901fe01c81cd0e1e013c034807e839b0b7c580804f00720024000824b04e20a3cb679841039a187400495c109921754034808d006211ec44e8269037a0df477e8bb50eba2b0c6ab8348851f00240008167033e1d24ab8869918ee4592138c0091599092e01c861d00120004125803b18ee13c2125c009000209c40cf824b09b909c6027803902cf1324abf404f99d60b7c01c8009009e1784387850b011a5ffc44e81671e4e0f04131821da30a4f243e041cd833e54ecab8404f9602074c004800110ea298464297ff0072187402798411ff21a0c7fe81b1833e461c22d404f8c3a20bc44a889d17fa013c0b3869922ca1d240de95c082cf)) (q (ReplayFast.packedGroup 6 0x296410881f013a0292042c08515d903062cc88a528e21a74822408595e25adc23993c50109027621c803e811303c4060809d222501fe044807e81d34764420407f914e01fc54340a18e260294a7e80a0814b208440f803f020a02941b6408995f600240378aef0112061c5308c8501d2298464290b10106105c08a98d9000104565308c8525d629b44868d0081fb16645d98a6d121a298c64780f10706140c204866902323292078c59921ed03a63fa87f712461b4c2f081d315da11cc074408980122bec57781d310e629846428aed01122bc2074d2ad0b3251c418d40db88620286050841708362ff4018805701fe35f2053c2431f4d028661d850c813f0294041406f80de2be2044c47319f641643bf85971e660216a38904480df1f140e9806f0da6002444781a7172e2ca459e8b13169e0634588967b08e6298c530966d133232140d987cf1d121f443d487ff010a02242cc88c928e2245a044c5e11d121a0c3698411255a115c099814123ea5c4c1ae836122ba0df41678318810b2d3c0d384f12d6656a416d406f80de0b7a041c43101d101be0049617169a2bec59d91f914c232143bf8b2717221b4c4478d4515be001c03c87db036a11c4858882917d641645e040698aea48ba02cc00915dd015e2098522809f00ac57d404d85a63d5a022d41516b100e64608eb1102601a43c5852b1e01002616f8aeb009a0024b67804f0072001c0228acd075616f402b87a500562b0c43a8a631316266412b8af51f8627ac2d385a500b1015e02680092d9e013c01c8007008a2b3457a805710ee298c4c58257075616942d385bd14da2434574837f1bbe291417c81b921ae23f44c0893500de478ca22406f82d6422202bcee92ab1013e575806f00ae00240268045009e0eac2d285a72d9e00ac3d28007159a16f457d87731766298c4c5899904ae0166574837f1bbe2ed40dc90d711e625d449798150c8218fc53291f2809f015c004804d008a0b9cb678039000e2b3443b8a611aca2bd40278aeb0056020c57d404f8e26207401583ab0e9255c498e8489009e0162041c0850082020a042cc0b0e2620740d687bc810721dc53189eb0e0a489c4c5825713321e941d588ff12f22ba41bf81153029015e02b97ff009a002402280391182336440988971a5e3a2c1f78f271a4a09dca1140578012011401c804d07565b3c02b8069918233647588a811c19015eb34859f15f625dc57c404d85be0024026874900ae00e402288692ae2001c0348e1315860eac57d8aeb10ee29b44868a6b143a29846b28a6914661f6c57a868515ee1c0462f87d9107e22746f3837d2a3d01a6121947280b3149440e81e3010a1d4a026c2df009a12dc5758069001200e4003804d008a384c1d580590112020c11940898c161784096408383a621d45358a1d14d236045278be315f65a2c3f4829680b3011470980090072001c034804d15da074c43a8a6314d628745348a331b02293c1d58afb15ea016457b8a93040a0a5c214816d13aa12243f9849909221c341dd4069809a01147098057181620745fc8c1f09623e341ec808503ca3c045d8860b1405016e0dc93e4809b0114004804d00b217640b380a080af089c022404f8a4a37742fd404d85be2bac00480451c26001c0e9804d009e2bc443a8a611aca0eac2cf9774809f00e402280091c26001c0e9804d15ea21d45358a1d14c235945348a4f15e21cc470983ab25ea4c7457d8aed1aa6059424781370105013601c8fb8808b2c0402680090072011416f91cb000e2fda022c2df009a01140048039000e013c02b805b0112027c581827b1ff22a1c68388751ba21d84034409f801200e4022804d009e015c02d8089000e16f404f8a87150a2a344c68d071332243443a8e3f014e0b441e9837f1bbe5c4c52082f906b2064c078826f23e624bc4b888f321820942053ca95242e1d8455980a9161d027e0048039008a0134027805700b63fe2044c00718ee24a202dc0070d061a2473a82b316462c3456d812b16ea1d84380887514c626644f586412e25015e02b8045009e181c2ec80090072001c026815d150e2634683887500b62b445818dd10ec209ec034ca9701522c9202dc009000e21d403480450f6211ec0268e3f095a3a0454a92170ec206f45598391161d015e022804f0f6211ec30385d9009a00ec90a800908ae03ac02b8b9f0e3608e444e96cf30821ef41be87e715d243e479c404f801200e4003804d008a12fc43b8a6314c232146b2804f0252135c2af812b0502016c5818b1f05a20f6c98e859f22d227ac49387011392113202dc281114627a480d90b116124c742cf9169244e000c02d853c809f002401c800710ee298c0268a61190a2664027405188360fb2027cff90d0626542e8982308ae0f4c6f9404d9602002401c8045097e0d4402791cb05be067c3a4818f0b2a001cab8887714c629844f48c851aca33d45c688a9114a43a47d1902f1782249c00188f71392013424d873513d5013e58082df0012001c63b804f00de1a2402280510c0e002466088a5079a1f9c044816702c1022690a983d1fea032c63893950e2a48843674051809e00e40288af480c3489c0a5400380061124819405180720024003887714c2321426b855f0502228c6b28a6313d20d4402284bf159a2bc42cf8fa3028e489c67a8037148e) (ReplayFast.packedGroup 6 0x20dc00480ed169a2ddc2cc865d271e52e2076ca61190a2e344528a6313d203a441b88c90ffa278c02c8299014a29ac50e8a63191e197486e96c68143028406d80ec81df11bc9f240ed987a60fc53040a195d6016405280db01d2028420880ed17423c242728aec81db2be45358a1d26c229846428a691b02298c64780a1082217840748703114a2e347fc8fad0ffa351448e8bc1159a24fc0768a9309ca2bb43bc90cd1b1e0514178928e81db29ac50e894714c6262c1148e30814300240508e3f10ee21cc003832315f25adc3818d4515d23fe45438a8b13e2261450e904305b24d843e8872912364f7c2e540a195f229ac50e936114c6323c5308af12d6e410c05040db81b61a2405240db80120294349869501b63ba40768b1d164e2c943fc87611c1239f45318a6914c228dc5198c852d7a22cc13e921b1ac2139c1ab822b229e27aa076c0db014a002408a800715de21dc536890d14c232145348a3314c603b457b8acd0ec203ba076c87714da243453194f92eee2e043b080ec822b036c05286950d265de408a8af907aa2bdc2b18e09044a298c5348a371466139a08acc891879036e5758115014a1a5434980db0232016457c800710ee298464288a707aa248c003887714c6262c6478acd01fa06aa08ccd4530c62a1c68388771e1210b40548cdc81b7045405286950d261a0c4518af9001203a42088aef0fce4a7448880db065e0cb42168303002a1e2c200876919ba2bb42448a690ef211cc4e940db8ffe2f0494e800915de03a441b887714c629ac5368c8f143a24344f187cf0fa243bc48b80db1bce15dc2048473209904560308fb881ff075c4398a69146634cc5308c850e021a5434988a702b209f41688d6081fb1b54c7f40ef8e0239f44c58c8f20ba229c828921b229e093cc7f9043244903b640188010d2a228c82e88bb27ce44c2074c06105c9036e6f390ef0dc902960308af481431a3c3e884fd122d027e168837f23fe377a04ac0772a8a1a343fd408985aa493c8a3872e80ff166433498ec80e31e2c126406980d221da037c1050872115a034d0b915e1018667582df15d601a419697ff00c22bec03780890bc212fc369800916020004181849715de02a457b807f0fde1c042cc8d4530c62ba45438a8515122a345138a31130a27a4527890d135634cc16c82eb0fb60254038869f01de482204ac69d0a8e190a038c2d905ae4ee40ed829f08920254076854480d32bac580806900de5ffc030800915f6022443a8a61190a61047fc98630d06343c044887514c2321457b8cfb1792104485881f515de03f4574406996025ffc030809f00de022457d84bf0da601c4004887514c232145319059105242c449189e3124e258c5348a33149e62c457b8aef0e0234cc2cc806880e301bcbff8061014a02842558afb0112002443a8a61190a027c82c90b114c6178425f80db0fce2294566807115dd036e38985fb0eb50226306875d15860d24255871302ee2edc6aa408389560d32030cb0105be0184041808880d327ac82280e1004a01a2044c54930c5020e57580612ffe0224561958f10e629846428009233e21cc5318a610f4a3ccc6e986990d4262c42cb8b131706268c4018701178227ac4ed82d92472020c47b408980c22bc42a482b51e661cc4bff87a500de12fc00480db0d324be480d8b8d031a2c1c3fa81f513b6022206dcf332ffe2bec3fb87f50e261f9c06d9045021e001cc6581a081b72bec4398a6d121a610441e4095838a03a2041c46f1256149c283406185be0d44bff800900c22c745948b1f0ee621cc5348a61146632146b2809526ae020c6a28b25000e1c04b1796c90b2e229c874811e812b002458e8b290ee621cc5308d65190a165c1a891230fea1fdc04183b725f101866a2806101b62becbff806f097e47ec5318a6914c2293c5198c8501fe2b5c0038a250ee62294453905920ba0f5c0388b5b1f8658bc6a393b9037e0254897407193161f6c64787730e62020c2cc88291782240c49389cb093a04544319155221641240388beb0e4e19942e641158b32323c51289eb009a11bc495872f0c7a36b207fcc8500de12fc3699357010632149a285970ee63fb482c80371246249c4b289e306360094a38857508de48bc39189eb01c201346998adc81c306640ee406181b62becbff800901c22d146a28ad5000e2ecc5318a6914c228cc6429357268a020c3b88b4b0e72229482c85e300c1036e57d97ff00de351402c91fb14c232143b987f70fea1fbc06d8b5b22be0dc42cb88731e66298c491831b131606ba06dc7730fee1fd43f783510f4a12fc04190b103ea276c5788089a16221cc97c869914c6298464789e91aca0222060c46f17850296255860d168e0e443c886b323a616e487f817f17f2610c14892bd06f5028638982dd075a5dcc49c8bb904861f72042ca25191e27ac8a38c4c80df01bc16f40838e2602840528439086a53f40d0803f076203fc1208a3f0f86106c5fc407f810601e620b98d880df2c04575807f15f601bc03c9841010a01640e9818714d229845198c850bc20f541eb86d315da11cc06084310142229457b86a50e02432203cc07f308200240378afb00fe0f5c04287e70fde07d45778aed23f2298c6478af70e2653f449c80db159a03c403c9176810b074c1ea83d7030e016453080090109)))) (q (q (q (ReplayFast.packedGroup 6 0x42407f8af6821326644c588a303f20d841c3905d045d041e561800907f22c4c5678b0f0fde03fa05cc41107221c4c05c88712442538420d83628107000443b8a61190a020c04340efad9e000443b8a61190a12fc57a8689010603bc57d4083af9a22943f38082811b0a2422b8105007d020e3c88082810f5ffc00493e9003e023404380090ebe2252046c0970046023407480e30b26002444e8ca107720e9c20b853b07d6120a06ec41108b6115ca0f9788811b2bbc0c38a63191e074c06e808d154e2a844fc8a9881bb2b6c57089f915a502362cc909502125b72011c009004602f406e808d0076181c0798a871a0e4fa41d940f3812e4f3a046c0dd0046025c06d800110ee2984642808d1f72036c000887714c232140cf800901e35f341d382a280a3067c028408d833e1784303808d0d565f34816851281bb036c05e8023097e025c00096cf10ee29846428afb01de03742a040ef90ee29846b28c850abe135c3f788a315ea0e04578859f0a7a1c1494740dd812e000443b8a61190a008c046909f2f9902363c88713080500f65fc84a51bb9008e04b8009007a008c38980db000221dc5308c8501ba16ac43782cf017a0b9c57d80f102a616ac00480230e26023407784412dee138caf196a524f903c604b800110ee29846428a631316074c4148ae9159a2bd454987d91bc20c9483c81c1070e1f5206ec097000221dc5308d65190a298c0e9811101d22bec07780010abe135c0c2828111462bd45668a9315da2bc42cf80dd25e903be0cf85d50bb2461426d40e9a882002206dd3e9001102f604b828c807b2bec8fd81d303e2025c00483f914d229845278c851fea2bd4192803d0f8a4272051d8b904bd025e502800880c316647dd403981e6192a004c2df012e02f4030800900720eac86d802b159a0eac577800710ee298c9138af507022bec32e87db208d01665ed82fb00971c84100403980c20eac0048097159a02f401c804b00b21664003887714c63ba44f580e901b65b3a025caef000e2bac57a8af915ee2bc47dc8d910ec24d8c0528a62807301841d5804b00b2166404b80bd000e2b3400480e91182028c4098eb101b600e472f8e8b2d9e070c69282772236008443c8a63191e262c4f597410be617dc1c48d5d0cba102a074c00710ee298c647807f10ee298c1c080a515f1012e00480bd15de002403088a110661cc404b8007075621dc5318a6114d6323c4f48d65143a2bac57a804b15e1036e460835481a71a1c2064097812e0b7a025d00b0cba171c2e48685263a4bd4714870922a2130402540979a8a02f406d82e9001203a45778aeb00c200ac1d5859905de2bd40838a6314d229845358c8f13d224245198d65143a03c42e385c9201611bc57d838115da2ba42b689a301de178404b8af70e0227ac16c88f703b6034c69b409787562ba440e87130956025c2928ddd09f607542168ab10c920a8483640ef9f722bc45329361231e04e2074c0bd00c20eac0048ce315dd036ebff8e1300c102f6673806080f71a242cc8a6314c229ac1328c8f13d23214a5c8a1d01da171c3218b8d2426110c88b40798b321a2432e807907a63854182967b017a2a1429484c713d2190c221853f0a0a2f4c2bb40798cba1a242cc8079150e2a1454589f113d2287407685c90b8e190c904900b0dba110c4ef80b080f319743448599216233045c688a501b60ffc6e2854b0a21018603c80e900f60184004811f01de0b7c5808aef15d6166457a938f0d12197470a8af7150a202c3898c38823f0b7c58080010f4a20dc84f811590ee29845778af50b324e3c32e8265297103be6a28ae880f301e416f409f8e021d8443b8a61190a29a45198a63144a351c82e8119124e44c402681c1195d01e6580807b0f4a018403c811501de6104575800715ea21dc5308c8514c626644c598631f5a33ec57b880317822ba44b9809f159903be0778aea82331c043b0887714c23214531945f20ba4a8c94740ef80f60454004806100f2001c43b8a61190a298c4c58c8f15ea3eb4577811915ee0f54566945f124e2f0407e87610e0241748a7913113d60704077804c8233229c45487e70d06079c8048056822b018403c800710ee29b44868a61190a298c4cc80e900f61e9441b873110161c4c3de8225022a610457596cf30c604647d6956d04ea2ba45208acc82332c346588ada822b01ec074880b0e261eec20b81e7015a4cb48048bf917fa0dd467e805680f301e46a28af71c1229846428ff900c201ec57a86830d1e2bc4208814931b101e6074807b10161c4c03c87ba81db19bc4eb40db8cba1a2466082612162252c06d8a1714c61b7c1ff887681b716646478114817b1664660865d1c8901ee03d82de814b06ac3e88c8f0e06417487189eb05aa493c2e582f12cd902862ce859b14d228cc5318a25122e4cf44e290e3189a0f2203dcb0115d62be4076800901d2036c0508aef1c7e166441b8703014a197443b8ba1064604645438a85151602f44f8898513d228742e480f10c861b7402384ff0aee01ec49b89e6823319742cc88a5115242c480d87fd07fe2a7c36f894b1432285c4f8811593d21724058920881db028406d80e9106e01840048a6314c229ac64789e9190a28745c680ed163a2c8c593828b0532437436e8265145903b65308c850142018485880db01d2) (ReplayFast.packedGroup 6 0x3bc3b08b75258a2c9204fc00910ee29846428a631316323c5ce8b8716fa2cb48288fad01fa027a04bc07f159a02e480a887707161f8c68380f114c101fe0038acd097e03cc03bc83700ee0eac0159015001216645c38b7d171e623c32e8a63191e489c3e8807f012e171a03bc00907f221dc5318a6114d6323c53a898b190a287405c87e3280e022402c80ef0ec22dd4bfd8b890fc20994894926f23ae01dc82586e481df03bc43b4089801221dc5318a75280e1f8c647886310ca0b4c16a8089249e1d84bfd85c681e72b3443b8a63191e262c07980b900661f8c02c810d020d0166430870700b1041eaad89eb1612166407fc0c720290166382886700b103ce003887714c629d46478acd10ca0b4c16a80b90fc6501c92798790b8d001e00382de81b7383c701930f04fa48e2044ca25191e29d482e89eb0fc6501c04440c99f5e10c420880ad08ad00563b0887314d228cc5308c8531d2351c3f18d810926012c2d085a31a6a2194064905b124646ec85d807312220ca400a40c98d4659ec0a18f34800f001c57740a3a44e63a453a87e30fc200cc4f486991f5e4be448b905b206623cc22485ee80b716842d1805a80e70e6c66a81211769016e0148917138623cc23b805a80971d844398a691466298464298e91a8e298c3f18d6513164a3c91390e905aa48e482d85eb00a6378c0df832700e5001e0038025805602f2008c411086218342c598db0dea115c47298e0800f20dc3698011159a001c619804b004a21cc3808c3314c6036c000905c804b2ce4239802510c21c1c38280c90289012e0048c330da620dc5a085e5170e1c04012c8731b1e298c53481bf0372070464780851b02219486690e3004a24444f189bf25ba048c8fe8014800f00446198acd014602e45808007002221d45318a6914c229d482e8a33190a1f8ca03804b15ee1f84c74891f12ca07747928489115a2ac2003c0070a5e43b44568341087e42b2077ca6320ba036a051cacd0022000461980a3017103ae306858b31b61bf450091d2814721cc53187e3191e334482e80db10c2218c380886724e2028c55140db8fc633443f0891721c64a3c16a924f287a4f92064c7e30fc22f6a008c2df15de00440d48acd000215e401583ab0b3209fc004858f162e2d0451c8a610f5900460088aee80971dec0df907714c6289453a898b20ba1f8ca0387e12092245c92789f680232b34000804b0022026c05e800b223621e453180c90066184405b80eb086210440af8ae8819300244c58c8f144a2d0482e80c88017202c3c58393052a002a064c0091592596c8f48c4d22764c2c916853304ba2f6a008c0db01722b3400080bd10162c0443b87e31a0e298407788e5190621dc5318a75280e1f8c5308c8514d224246478a252236004482e886701e6032455d8b33037e32649858bda819321dc5308d65190a43a406440f3840e2ac206dc0b9159a02f402580b7000221dc0758a611a0e036c3f180f1960203be5788e8d1fda625c57540eb90ee440453140a5886210442fe409b8f4e1e242728c371a71012e16f804b0056029404d40e98ef22cc2052c3ab0af200ac5668599202a00242c78aab162e0ca403b82d10e55012e16f804b15dd026e00495f4812b116c20d80568097025405e8acd01722a4c3898077000221dc5318c8f14ea262c96887e3280e4ce4208886f059e392c025809b0b3a438c5ea89170cf2173a051c0a5122d025616f8aef16022b3405e800101722a4c03b80a310ee298c53a94071316323c57596b70129028e472800110ee298c647880b25a2036c64180a281b7239440587130f12162c7a38c8b0c660aec01881810b7e145c04e40c79016084a05ed0150171029643b8a631316323c03b933921c6172c24380a48173002457f4095872a0252051c0092666446c66880a310e629846b28c8514d224245318c8f002224b43f18867182e06fc48b90e919ea09cc49140af9016239465a40a5813619ec16982d5249d026e03b872a812f301c927401194be06fc1b240098022370c004401185be0044639800880230044580403b8f7a1eec0ff91ed0eb5004657d80db0ee602f4008809700022ecc5318a611316321457a809b1fea1a2401d8aef159a2be4574910d014900ee079860b0075026e04b80bd00022ecc5318a61190a1dcc4c58af501362ba45668aef221a477c9448cf320ba44c41c381c11dc5026e04b80bd00222bd400483f9012e02dc6c5800117662984642809b033e3ee4078409b80022ecc5308c8519e61dcc5318d6513d25b3c3448b8d1cce2ba457892890b3e3e8c493928f229227242268cf7120d021e20884e30119004604b801101d200249f497548107166432e8a0e80471a6c6b0401181b6021c04b8023000221dc5308a6b190a251c0418ff515ea2b34341868915de2bec04d80111f71026e3b98ff52f3e1f1400483f901fe2e02008c41100021e44255833f013648841b184e900221f1455280af018d020e0118097000221dc5308c85010e12fc0748af501062bec57491df306a4a2467987ef124e27247dc800110ee29846b28c8514c6323c5778acd15262bc4b5b8ce922a24eba041c097004603a404380ef0f4a1044041868315de02e457d810701d6115a083c09700025b3c57a810715861a4c34a887714c23214531800907f2477c566803712f2)) (q (ReplayFast.packedGroup 6 0x54024c0092c29005601c8baf14c629d43f1956314da24345308d65190a29a45198033000e012457b801500962acc55a80c9072a3cdc06c404b8c0a262c51281bf11322baa00ac7e10e02351ca1f88370fc61b4c2de8085037e01f430e8fb501b2005458f832115390056380801500b6012a042ca750fc62aec55a8f331b92416c49180cf060101f64c58a25037e44bc44c8467163e01f40cf85d480932394024808500e6018c02640858c0a3cfa026c8e52ace215442b85832e21012641b9563175e298c5308d65190a29a4519890900661b4c02687011a8e02145598abb00fa012400a8ab6810b2ebc531956314d224245308c85144a01343f087011466351c47283f9106e00cc53a87a50b7a06fc0519571161202140318b33261602c40df87e31f5e245c5f589d912fe141404f81fc810b28940df912f08ce1f8453a87e313d216f425f80851f5e036448b891b0d3e27144e088a90792094c09f90d70c95028e5318a25037e44bc23388e5106e29846b28c8514d228cc01986d300fa067c0428063014602c603780ad2ace115c42b84352e21028e3808089802a2c12042c19f31ed01f6380859f13d60b54051404d87f220dc3f18033144a16f45608b0f037e1f841398085033e01bc024956716724c2c7da8beb123625fc499804d2012079c1568a550082404403e407b90ea298464281eb122e0e64839404991ca067c037938b009210d4500803e8047008c97c407391ca03aa02bc86505b243a491c890317823e8c4f088f70a0e114201cc051017200e413f8afa80073304344859f00064c7201cc03900a31f5c05c4039801201ec01c8afa807b038cb2f4039801201cc0588039159a001c3c580b900ae066c01e90150e26202c418403d818e21dc5318a610066321404490150e26202c01e805110161c4c0cf83c50346003c804845725220334ba74089b0463fe202bc08900ae4052044c78b000e2b34c078089202a202cb678119087210d40b1803e8233067c22d9185221103ce30280f281131e2c04486190b16046421c8435007e56d480a4119833e1bd4c70845680e700240588039159a001c2de807306922e549548ac5165221d40df839514c629a45308cd5202a1f8c3f08a75131624246428d65012e4cb491682f704e619f448d808727ca013483d915116bd01ce00480b1007201cc0cd80b902234054389880b0f7a1eec084878929b233c412641098f7a18cc42b8285058901ce56680b9000e1b4c2de90150fc61f8402b980f2d9e032c88d8cd500e619f2065c71310161ef43c4858b10b24bf4a6640579016038c0f3932d2012027402b40b180722b3405c8afb10ee298c01980b0818f1e2c0658e75095631c43c082af09c502c680a80c715d100e6004803900f72e745cb8377202900e643b8009017201ec5668a6314c229ac50e80b115f61e2c01c819b202a202c42a8569020f519c57a4039800e00e42d58605202a03ce3c585b9101643d41c982952bba474ca7085fc807300cc4f48a750e62001c3e6803915da016457840398f161f8c7d78c850b1618642778731202a1f8448f8901148e253c7ff88a5171a3fe457891651fae20142cf80410a9600e2058c0b900f62bec161878b01621cc4079810d01fb405476a880b197641f41a640f394c232142af84d7114603cc3e680ef16b103ce5358a1d14c23214330817c816302c457d40f196be03be6b28c850b3e1a649ab8cf521d22e346e240b18f16405440594f48007000c29e407f9aca32142cf807f028e4be203dc07b1601027e90b8a63144a29d43f087e31f5e24044a7891b13d2262c27081bf2616004c026849514aa0bdc86b889125350266472991523a501ee56680070b7a01ec05c81510fc21f8c398887514c629846838a75131627a40198c851f5e2fac48b894901320e5485e90b107aa2f0434e8ea90a962ac40df8e3505ee02c4432864a81331f8c3f0887514c629d47d7891b1382247c4c1896514c2321453489091316289404c8ab480f72b3439880070b7a0fe403d80b9156202163f1887514c629d47d787e1123e260c48d89c112ca29846428a691212262c512809880f700240c583490ef6446c38f90150fc20e2c03d8abb010a2afa04cc1bf04e60ab40fd81df000a125438390111171025e090812305fd022630c858b033e1e2c00d809909f211fcc134085a28221da03bc01300ed01fe6428059253a4d5a03dc7890c32300cbe2801d186e0f7cb888f4680ef29ac4a38a61190a2fac48d8953126605c402140599aca32142cf92f926ae43a495a82811b89001e0048007058e00240038f4d000201dc00380b90702016203bc0092986001e16f8aef000201fc5668007075600ac2cc901500122d042f2858f0ef21eb40428a62800f0024003807f159a21dc5318a6914c2323c6c08a33190a022403d8077186611cc02c8b9d170e2df4380943f010a219486681190ce60992044c87714c629d4044805902d21de43388dc916350226004887714d23604531898b191e2d042f28b7d165a1de407e905d219a0514821808510c61c1412b8bda80f7001c03f887714c62b3441b80b9006601640b487790ce21f345a18b05202a01ec063405990ee298c647898b0fc603bc431805880ff0004577800900fe00acb00407f800e01fc43b8a63131629d46478acd012e027c3f1808900b2) (ReplayFast.packedGroup 6 0x29d40648f2e81b7035c00040c18d3604d2058c5c11535004613f8010813f04ac59c8785158101ce05b80578b822bba029c15102b1004600880b8804b27ac6428d6513461d843808a332d920b648748cff1aea036c060805680232c0457b802500221c043b0887514c629a45308a75146632143f18d4715d22bc40a4905b23462bba012caf7004a027c574402595ee0004012819f309a0044380876110ea298c5348a6114d629d44cc8a33190a251c3f198e91a8e2ba480a8fe700ba2bc40a4905b124e0e3c4b188930242045c08e8a9315da124c1f9873f00a603840cb835e80bb000430c8174804b2ba457b876102b900465808af701720094574984100221d84577811b15d500965808af7004a00443eb8ae915de2bec369876110ea1f8404f843114c229a46c087d700e6017400f8a93027e1d843808aed08e6363c55881b7260202c4993413f80022394161830b207a012a068c15125aa0344968405d886223940c1805c80e701cc80a402587f22c0457b887714c232145348a3314c600443b087e3027e009208dc38510ea3a745308a6d283219e4642890d0fc6406c7448f370656101a025c04b202902c687589e28097559c42d402582a221d45358a1d14c232145348a3314c6323c0588b0f160e2c34025883731d2517c66a811b04ca248a008c0b9160200440af802502c22ba2012c0010c0a16ac2f084310d56175480a8025028e461420d845711a205d47b091f5039208e438d919c8023004405c41038002072c0e384b4802b000416180fb066a1814a0981251ab21624081817b241e5b6c5f2821880232c042d5815f0c0a00540b08010802b00040f880b1161e2c6441b8037160603ec2ea80010ec221d45318a2505860cd438084670e5e40540d9889b043246140ea913d11d258ba008c1f102be005461980010b5618142ea984d086221d45308a6d190a24340a987d7004a2e5c008918482a71b4c2f0901502a60e1480d8f371d120f4c203855104ea1a920a9c0010b5618142ea984d086200940a3918508360f4400894ae802b057c0588153002a2c0a0afc0b902be2ba20b0c09f15ed057e619815d160104fe09f8af482bb21d453187e314c232145348a3315ea04fc57b41598cc213b20a9c0b1161e2c6441b803682a30ba4000414f87463eda072c4110862051c072411f823e09043a3414b89aa00d2037c06f016a00fa0a4c6a307b622a20a3c4110291001e57781e115e100060008006828b02140a1c38f0cda224a09fca75236a4a2406c41398cc22d2209bc58b0c1a12ac5a395d4826b274400981d9232e1d0203fc07f0fa504c60bd88e50b161acc30686fa825f2c3c5848b05282a38bc2d8412d83ca506a095c76f0eda2ada084c80b021104a63308a6b143a29846428d070d1222945c68265225237140fb83ca824f02b41b1841b084e2fe42964123a9fa099a038c80b0e264cb43dd883129b201c208fc71304f21d6c1e183d92bba62847d34007800e0b7a08cc78b01f900260048352821700243be40dd80121bb2067c0091d5d033600484148193002440740c7801261ea058c0092eb1028e00495ec812f00247a6408980125d1202dc00930e5012e00498388083002478e40398012066a019c7e331f900960cf845a802b23940254007817245ac012804900722bdc0038015160200243b0887514c232145348a3300662b9456d8ad10fc63eb48b080d8806702e441b80330ec221d4531898b14ea3ec41cd8b2319aa00dc0df809680671d8443a87e314c232145348a331a0e03640198b2307ae2512019c76110ea1f8c5308c8514d228cc06c8fad15d5001e05c805b159a2c043b0887514c600cc3808a2514ea1f8c5308c8514d228cc4f4898b002a001c2de87e11a8e63a457a8fb101b2246c48f80291202245c34a92eb1266258c4bc89e111523dac1188143027e028c058808915d2031c0209014818f169433085050c8d01062d585e10ec221d45308c8511520f342de85a9015a0a0c0ee83a51e4a0dd4225886b0082255a044c86514aa022494640b1802a1d8443a8a630e0229d43f180330fc229846428a691466351c57a8fb101b21a5497588a90286028c1fc89eb01620b3c00385ab11520f34b679015015a0a0c6c440b18cc2042a051ca6b143a20dc37191d71e6a2bc2044c1bf124244bc3ce844511e501f60568375147e6284271842706c5010675491650fce010420d87c306c609042714015817245ac012804901720054003807d00b62c043b0887514c23214531883703e202240cf803715a200cc3e68b03164e01bc056845708c21a0c21a841b115200fc5fc8190806f1d8443a8a61190a29a4519943f0fc21f8c536890d006e4bac1eb941917d2053a01bc7610e02351ca1f80d9006e0e644c182f519a902263b0887514c232145348a33287e1f843f1807b15d501f6580805b0ec202f400a82c311ca20dc05c86d30072001c43a8a631136028c0cf804b159a00cc03e870101122c22051c7610e0221d45318a750fc629846428a691466351c16188e5013e2b347d7905b02661a7cab388a9079a2ba4b6d81270b12614204fc76110ea29846428a69146602141c79072810b1f8c3b087011a8e1f8482d9079262901f603780ad2ace115c23086ef086a105c1b3405b80722bda025c60508623e6c9c580dc802b2c0405c80bd159a))) (q (q (ReplayFast.packedGroup 6 0xe8416e807c80831d845a5400b809202e413f800a805f04bc58e4011819e0cbc06e400d95720cc454d40099602022405180970d1e0784004400b80920044017800d0082002c5d38303017204840339014801700445d383030172002c80a4041805e2c04006803900b2121402c8011174e02e418180f700021e2c7c6829526da4f5402f80412e29017e3c58855034a163202cc00100222e9c3c580b906060c7405484bd00363ee409694c719263fe41228a8514ea32f4778402f8002017c0088081202e035c01780fb030623940108b01017202dc18e911b00b2039a017c0010102004480b80d7160202e4006805f07f22bd4017809b223621ca04dc007017100be1fc911b10e603cc01790148103003404080b9010b04d480a4081801a004418e80bd10160204161878b0e26108c802408180021e2cb1d8c93229632f203fcca70001017e0008011063a01fc80b80d70042017c47281830c22021202fc001002201fc57a80b9202e035c006831d00be2c041fc911b10e603cc20890151016047203fc001001a1e2c161807f0102239404d801f0616217a040c0b9001a0b0c3c5808101f9029640a857d10b1020605c810d001901fe0068011063a04ac05c80010586006408c4059801a1cc441b808110e6298c5308a75028644045a28b3100fe0162029d101004b014c5a4400d80220034c208b01014a02d405f8c3d15d22bdc57896b715de298c5348a610e02009205fc0010606127c5d340b5960261047dc8c332cf5029600880c7060602e404f86110da61784acc80a5187a2ba457b8aef14c629a453091011466321480a8411086263a474492ad0fce04cc05a845701f252947b740a5800200440638ba7060602e404f861103e256645928b1d0ec2170405f88ad0f2e107c05240c7817204ec0648af7018e1d84669413b8022027c181412f865a2ae205fcb1b02a221cc5308c8514d228cc531899914ea28945818b1d0e0231343f087e32346432406c825b20f200140c9967b02820e32055cab5157e0fec55c409fac3e0002006c0b90002004405f800d015604bc80b8b01016e035c07d809f10e629846b285c116962d14a0a8b30825f0004055800d017e2394008831d202e2c0406b81830042027c073c03b1c7a10ec62283cd0b12376cb3d403b800203ec15d809d00764d44171409d886a0272055c00d017e02ac5808af711361d84097887314c629a45308a75146632140a240ab817e039c00082c311ca226c00f830b015604fa073c0010586003405f88e500220c7406b80fb01aa31142c482e3015710e4025400d800202fc4728011063a003480b80d70c22060c010808581ce02ac11b82bb087a482c622401595960cc4556400d817e004418e813b1602003444d8c33010221cc5318a6914c229d45198c850286021457b400d800204ac16188e50b56181469f8103002a0864b6695491a4a00340bd920b07a104ae00090ad01aa04ac0ad83f7188a1624835413b817e004418e84310256226c00f813e8257000428a80d481e7341c02940e18fc6036205fcae9187a2c045318a6914c228cc6428af514ea46d49448af728be06ea04dc09b017d037e2d584e48023004405c408b879a419a008c011202901a63bc8b1a80770004472833705fa060c15d82c10a2e10dc01f81570872037c171808b240900468b5812b007600440158377308201a2040cb05222a2c1a008c0110256038401d4011802204ac015883700761e940408731308203cc88d887514c229b4642890d15d62c04c318cfb2162371413a80c9080d03ce00085ab0056202c3c580f318460a547c6803910ae4db4b8e820904060c5a095c12b22d501665988b5500b22d12095c081002204d488d812b027620dc01d87a510ea298458080110e6204de0778af0825700ec008812b010204dc88d8aef0cce166443a8a63191e128209cc667027104de40587130f160b0c6bf94f519764202095c03b002204ec040812b223620dc1fc8137160221d40088731025304a457a4137800204ac2d5880b0e2618141e390a70baa46143df81ff18461d6c1ec91ef2e3a14e46b1823e825716ac389878b058603cc6bf8ed51976163201dd16b0256004409b8081007503e60f380f92f5a113a09bc011010204dc033c80b0f161c4c03341378f16202c3898411069a3e349a482952bba138c22a84568077202c389803a805f202c09a80010e2600bc3de81e731e64db4623809112ce5c7209ac80b053504ae00080110822202c389811d83ce589a02dc7d700b503c60788b96810302048b540af8002104c0e38d12805f067c389802f02dd02060408011015e032c08e9014824300042c587890c4e0cec00d88ad298e0f7c25287df27aa05e208ec0810b1600443c48ed5057e202c38987bd2296308a065c0cb2029046e3c4880b052a0172057c011010202bc80a4117800222ac28c8e24817f1e240988137069e474a040c27f202a020405f887714c23214c20864d06ed02061fc8081017e21dc003cb01000e2bd205fc10d002102060008011021a035c43b8a6b14c232146b28ae915e22a4c50e8a691212298c53a83f9106e12fc3988b0115ea3ee43f198350fc246d45c68e1717d61ff468e854f12c225fc57c85ed055a020405f8ab10ef64292008c0b90fae2bec00880b881c3038443b40c18926317c06040e194c6) (ReplayFast.packedGroup 6 0x1161f08241019d010e0088aef07f2010c01dc5990cce002c1a8887319a63a3c531825d0a6200ea021c00b00b20122008c051202a013c0088afa806f0cbc01b4011800600440218302803f21cc5348a61146632146b280448023004480a87a503e221d45348a61146632146b2801f008602340228037160102365ad80ef17110116001800b06a22cbc54b8b1f164a484c011d43f0045010e80a800b016e035406580df01ad00b67ad80a8803f4054008801f15ee002c80a85ab10ea29ac50e894714d228cc05b85bd03e2000c0478aeb006e2ab43f187e10e020234016809319aa0df41cc8033123624cc021804516fd010e4f2816d1cee010c19986e50202034a049c02d0b5640543308b7f0c0a03d406e85d5230a3b5a046c7e100062ab4005808f016600c408780910066026c04980cd214e2794108803916fe62ac330816d097e0cca022c605214e040c04f800b011e011407d401f8b56002c05b8003011e021400c82c301aa02f406b80f701e649dc23e850f08ca07bc1f484a33142007c06d8ec50441004680a81f10006002c0888b832dbe02340088037165102360cf808f010a006406a80bd0176035c07b80f3050e4eac046847d200104460cf800b0006023c04080b7050602b405980bd00620dd40488ccc821b023c389881d19dd00f601e97fe820f023c0cf886e8007000c02440fd8e3608d203bc15100ed000629a800081f7129c00040f9857a000207bc189000103ce170800081cf074400040df854a000206ec1130001036e092800081b305d400040d783e60002032c06500010356606800081a352f400040cf8a120002066c2150001032e0ca800081930f3c00040c7ae3a0002062cd3f0001010e0a88042817f29dc00040bd876a000205dc20f0001015602a8000816f642400040b585560002059d3b1000102ae52c80008153284c000409181220002051cbcb0001027e189800081370c640004093862a0002047c2dd000102261d48000810b0e84000405786220002022c30f0001006e0e3800080330cd40004003817209fc05c8b010002015c00c801b008a446c5d3887514c232145348a33000602dc005809b0832335480a837d04ba0214389880b001e39b41e6836f25f206742e08b44810b006405b85c1163a01c65a590b10125015e022800300021874047800b309a177c3a491851dae4052022c003003602140228b010032032c00c8ba72ac62ebc0178a6914c228cc6428019174e335412e8aeb21620e6406c8af6808b000400d8019010a000c313808f00ae01145804057803600640658002808b2e9c5d78a61190a002c02e86ab0d320312017d5630cce03343358ab9005e2d2c020c7e31e3201ea00bc77b1571000e00d8019016e002c01c80032236005c02085c1202a02245aa40418006006401c800b008201c480a40419602000400d800300c6006400b8ba7223621cc5308d650072002c16e8aed0082335c1be944b31e60dcc6d487dd1df1010600086612c3e01145ba40178036000c88d8019007220dc020887314c629a45358a25191e29d44848a1d0146006405b8acb165e10cc00b40418002002c00d8003003200e416e81110002018c0cf80392c3e0c348c2886f08b611849e481550166155c427400380062c0200bcb7f0fc2042c5aa87e319aa502401989171226279400b872d036e516a001c0190072006c020800300ae1e2480a87130211015e05b956300ad024e1cc80d8800700645d384bf00160d44049873101be159443b8a6314c229ac4f48c851aca28742af81070502346c57a800315e1024e00c8ba7016e2ebc5308a6b190a359450e809f0aca157c14088a315ea2bc433080930b3e1f8c12a4041803200e400d80410147044403ed563202a01e6005807f00a501ce0558aba808300040cf9170803702e4051807900362f14039401b80f2028c03980010f2e162c313801b09f2119c090800b05ba1c940208667203a323c5318c3c80e7000400582dd0e4a01ca03cc00101460cec05b800b05ba01e403e8b7f168619843bc8cd30b820df491d8b5480fb01e45e28079014601f400c8039016e002c80a85c1011301c4044407d80020cec00582dd24760df45e284cb19a501e60518b010002006425e807d15ea405441b87a50d12045403c8aea8147021405c409b80164054040c00105ba02b403f841308c201bc20b8c0880ff0004056808080a700044398a61190a002c05682dd0826014c53b8a3f1cda0f3467e83f5114e0d8c0ab87e700fd0226619887314c629846428a69146629d458e8b3116921dc45a587e30fc243247d6943f20b641ec05d408580324054033c001001602b40408001001602b416e841300ce29dc51f8e6d19fa0fd41b181570f6e01fe3dc841b00fe068a040c2431afa1c6c16693b080fb000425e8aee80cf000400593b10506002a029c00110e6298c53a800b06fa4ec414184048077323c53a80d0803300640244021856e000200cc0b90002002c00c845f066e5fe41d080b701b6008488d80530306239417e8c27086e2bbc1f182370b8200ea00cc0b90002002c1d0833701aa01f4bfc8019016e019c029c87314c6341c64783f9202a017c2e0805316a901f600082c30742330c1f288cf0491019e0428c3280bf000400583a1015a01645e58d7d05620f34209967b0d06049a02cc0010822)) (q (ReplayFast.packedGroup 6 0x1cc40018f0914c203bc1818aeb15de2a74796801115e9006e80a8067001f003c80a81350019003e005800d000e2bbc04283f9022e003c80a86670b3220dc005808f06a20ddc00a8af501061a244f68a73142a1b7c07692d105e64b5200ac00d0e6204a443b400f801603fc0064009803e0032003c00f000e002480a40138002000c3bc8a9880130034005808f0012006a003c00f202a004c0018377002a2bac0038a928037000c0098837001a1cc400087a506ee3c2453080ef0ef22cca00ac00d02362bd2007c013001e4052009c0130019004643b8a63191e000400580810cce1ca480e400d98660002003c6611e55000600080b8800b002c00781110009000680a8011000200341d587a5000d0006005800d0002043480a401184fe003680a800d00221e9400380150036000c0068011063e0004389800b011e00f499680e3020a008466a837d1f7a35f420980948043016c011821f0826105c0598d7c8037002c0108000802b00347f7800d00221e94003800b0002006c2098015000600340088303011e00f4996802319aa0df47de8094804701bc02d401b8e26023c00d81e32a01007e010800a802b4054005801100020fe4577803b0041004680a80110016023c00080090f4a0034000873110e629843eb80f08023002c0008713020d003680a80150f4a003400f801115dd007e1bb800b010201e200ec80b2012017200cc7130f12042200ac00d001e002c047800100121e9441b873100060ddcb76813714c1003e00581110055003680a8001001a21cc53088370e62002c3d2800f002a02040088b5501de2d1200ac00f0006005400e87a5000200344398a63191e0fe4005801903d202b402f80a307be6282007c0150002202c0058713010a003c804811e802b1e94006887314c232145778011009d003600690148027002c0428003011e1e2c05e82c3014a0194c5088e5005a0dd2006c00b00021c4c40594fd01f24024c5080d70122048a004c7130b5603440734001a2d609fc0009014800f004404b4005833e023c042810701f663cc07e400180921e940028003000200240038061002621cc008800d14c22a6c5a58ab9168a0fe43f0801f00d5004e001800516aa2b2c5c48aad002a2d94333975d1af2485c380847508de01d40368a6914c24cf44848a331aca4cfc98c8c5f00662f02006c00300160d44439801114d2298454d8b550ee22d2c5a28a33190a3594b648022800f002c0408007000a000c18f8baf14c629ac50e8a611aca29a4519890914ea323c0008009001a2d545658b89155a2dfc5978b6502165a0c6bc94090e021b9cc2780272ab611bc0239340800f002c03f841300060004004800507f202140228127013a405c0038bae801300043d280050006002418f8baf14d229845198c850026007c66a825d00222c740388b54803f00bc6484013801602b400980e5011208ec05f401380120014001831f175e298c5358a1d14ea17840008837001a2d545658b89155a2dfc597810b0fc61c04801816d004e502405086e505de150c8eb400d8002001403e4009800a11b40058085000a1e9400083f900b2006404c88e500120114001808f14c629a45308a6b14ea28cc64289471126097400681310b161834ab3803f00961bec8048293085e0152006c0050f4a00041fc80190006018c00880b1009a00345aa8b4b15722cc4099921300263d9482d401990e60044683802516a90026005805907f2000c33381390cc219ac3368a9b001a2d5455c88e5175e03ac00c8b30800320dc00587a50006001400e8029063e2ebc5348a61121236045198c851aca0024015801f011a000436980350cd600c401b90510fc601ea01bc00315962ab45b280c1168500c630c858b01b24024ab38df10a35000600f800500060c7c5d78a6314d628745308c8514d228cc4f4800b0062335422c837d00022dfc3808308806319843368b5916fe3ccc070402b811e067c14180ad016600c405f40098052002c002808f0b5600ac30280c5027a429c2ea80090e36030c121927700ae36a2015c00b005600a40028003063e00d4330866b16462dd455f804116fd00d6002800304d60c7c005808f19aa0df407b93ab1b5200c6c7980b4805716ac0478283015a02cc51f8086805300140058045010a023c7f280292ace00fc8048749018e03ec05580d731e6053c3df855329f500a604280c907c6029a00cc7e300ed002606e80d9006208ec10e4005a02a00141d587a5001200462cc866700160d44439803b19a63a3c5318399072e323c4f492d10a6200a448089e1129e4a6c221814a80130044002802b1e75001680a80490012004402187a503e2002c41b80370032000c4398a6314d228cc4f48a75191e29840058351003e018433392d125aa02340589409072e171c0368531073e00a448080050e1a49c44f0894f006a1534028404380921784004801103e2000c41b80432dda298c5348c8f14ea27a451980370cce166496a825d220200ec968901d281201b429882a712360bbc938872308de06644e48fd90e7e2bda01bc00315362c745aa803716950146282814c8087002c00480110033020403f80531601002680a800b008a000c008804315de00641fc887314c2321401d80af009e01bc004404f8016000c00c8085015e02b409380a30d06022a021c0432029) (q (ReplayFast.packedGroup 2 0x1dec0394009800e0004002801700060d2458084df07f2405c00880150011001600380010692446c0068b0109be000c0058005202e007400a83f900720062003c00707020002003c27f202a006c0078003001a001c000837706063c245318c8f003e0e2c03480e900263cb433380110591007e3d28837001a) (ReplayFast.packedGroup 1 0xb7c05c800700020d2413f9015000e0004580911b06920034001838b000a005c004831f0022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h61 h64 h91 h110 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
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
  have u50 := (R (R (R Z4070 u27 27) u91 91) u114 114)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3722,Z977,Z977⟩,Z1595,(R Z2221 u123 123)⟩,⟨⟨Z450,Z3097,Z450,Z450⟩,⟨(R u7 Z1130 7),Z3880,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1742 u66 66) u114 114),Z2354⟩,⟨⟨Z618,Z3327,Z618,Z618⟩,⟨Z1296,(R (R Z4076 u27 27) u91 91),Z1296,Z1296⟩,Z1869,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z781,Z3547,Z781,Z781⟩,⟨Z1483,Z4153,Z1483,Z1483⟩,Z2043,Z2665⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2845,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z3764,Z1002,Z1002⟩,Z1623,Z2264⟩,⟨⟨Z487,Z3211,Z487,Z487⟩,⟨Z1174,Z4024,Z1174,Z1174⟩,Z1773,Z2399⟩,⟨⟨(R u6 Z651 6),Z3380,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1387,Z4093,Z1387,Z1387⟩,Z1905,(R u50 Z2545 50)⟩,⟨⟨(R u65 Z821 65),Z3602,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,(R u57 Z2078 57),(R Z2697 u114 114)⟩⟩,⟨⟨⟨Z368,(R Z2884 u64 64),Z368,Z368⟩,⟨Z1045,Z3817,Z1045,Z1045⟩,(R u1 Z1644 1),Z2289⟩,⟨⟨Z538,Z3292,Z538,Z538⟩,⟨Z1204,Z4042,Z1204,Z1204⟩,Z1800,Z2424⟩,⟨⟨(R u7 Z701 7),Z3430,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,Z4111,Z1418,Z1418⟩,(R u7 Z1965 7),(R Z2619 u59 59)⟩,⟨⟨(R u50 Z863 50),Z3635,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1528,Z2124,(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u57 Z2926 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),Z3858,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),Z2332⟩,⟨⟨Z575,Z3308,Z575,Z575⟩,⟨(R u121 Z1252 121),Z4059,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1837,(R Z2459 u64 64)⟩,⟨⟨Z745,Z3500,Z745,Z745⟩,⟨(R Z1454 u61 61),Z4129,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z2002 71),(R u50 Z2649 50)⟩,⟨⟨Z925,Z3670,Z925,Z925⟩,Z1562,Z2170,(R u54 (R u50 Z2770 50) 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z3739,Z982,Z982⟩,(R Z1610 u64 64),Z2252⟩,⟨⟨Z457,(R (R Z3101 u122 122) u123 123),Z457,Z457⟩,⟨(R u71 Z1144 71),Z3884,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2385⟩,⟨⟨(R Z627 u69 69),Z3335,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,Z4080,Z1303,Z1303⟩,Z1880,(R u57 Z2499 57)⟩,⟨⟨(R Z789 u72 72),Z3563,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1487,Z4157,Z1487,Z1487⟩,Z2051,Z2679⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2850,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1013,Z3780,Z1013,Z1013⟩,Z1627,Z2268⟩,⟨⟨Z504,(R (R (R Z3234 u59 59) u61 61) u64 64),Z504,Z504⟩,⟨(R Z1184 u8 8),Z4029,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1778,Z2410⟩,⟨⟨(R u70 Z667 70),Z3386,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1391,Z4098,Z1391,Z1391⟩,(R u6 Z1918 6),(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨(R u65 Z832 65),Z3611,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2086,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2893,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3825,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1653 1),(R Z2301 u61 61)⟩,⟨⟨(R Z552 u44 44),Z3296,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1213 u72 72),Z4046,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1820 u44 44),Z2430⟩,⟨⟨(R u71 Z714 71),Z3441,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1422 u91 91),Z4115,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1973 7),Z2626⟩,⟨⟨Z876,Z3645,Z876,Z876⟩,Z1532,(R (R Z2140 u44 44) u58 58),(R u54 Z2756 54)⟩⟩,⟨⟨⟨Z421,(R u121 Z2942 121),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3862,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2336⟩,⟨⟨Z579,Z3312,Z579,Z579⟩,⟨Z1269,(R (R Z4063 u27 27) u91 91),Z1269,Z1269⟩,Z1841,Z2467⟩,⟨⟨Z752,Z3509,Z752,Z752⟩,⟨Z1460,Z4134,Z1460,Z1460⟩,Z2011,Z2653⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3697,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1570,(R (R Z2193 u44 44) u59 59),Z2807⟩⟩⟩,⟨⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨Z988,Z3756,Z988,Z988⟩,Z1615,Z2256⟩,⟨⟨Z466,(R u54 Z3178 54),Z466,Z466⟩,⟨(R u71 Z1152 71),Z4016,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2389⟩,⟨⟨(R u6 Z635 6),Z3351,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4085,Z1312,Z1312⟩,Z1886,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z795 1),Z3569,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1492,Z4161,Z1492,Z1492⟩,(R Z2061 u72 72),Z2683⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2856,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1028 u5 5),Z3787,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1633,Z2272⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3247,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1190,(R (R Z4033 u27 27) u91 91),Z1190,Z1190⟩,Z1786,Z2414⟩,⟨⟨(R Z682 u110 110),Z3413,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1395,Z4102,Z1395,Z1395⟩,(R u54 (R u6 Z1924 6) 54),Z2594⟩,⟨⟨Z840,Z3616,Z840,Z840⟩,Z1517,(R u121 Z2100 121),Z2713⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2904,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3830,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,Z2320⟩,⟨⟨Z557,Z3300,Z557,Z557⟩,⟨(R u57 Z1223 57),Z4050,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,Z2434⟩,⟨⟨(R u71 Z723 71),Z3469,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,Z4120,Z1428,Z1428⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z3654,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1537,Z2147,(R u54 (R u50 Z2760 50) 54)⟩⟩,⟨⟨⟨Z431,Z3052,Z431,Z431⟩,⟨(R u7 Z1116 7),Z3868,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1704,Z2341⟩,⟨⟨Z599,Z3316,Z599,Z599⟩,⟨Z1277,(R (R Z4067 u27 27) u91 91),Z1277,Z1277⟩,Z1847,Z2479⟩,⟨⟨(R Z763 u8 8),Z3517,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1471,Z4138,Z1471,Z1471⟩,Z2025,Z2657⟩,⟨⟨Z951,Z3710,Z951,Z951⟩,(R Z1582 u91 91),Z2198,Z2812⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2840,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3760,Z998,Z998⟩,Z1619,Z2260⟩,⟨⟨(R Z473 u66 66),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1158,Z4020,Z1158,Z1158⟩,(R Z1768 u3 3),Z2394⟩,⟨⟨(R u6 Z644 6),Z3373,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4089,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z806 1),Z3591,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1497,Z4165,Z1497,Z1497⟩,(R u57 Z2070 57),Z2693⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u54 Z2860 54),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3810,Z1037,Z1037⟩,Z1637,Z2276⟩,⟨⟨Z528,(R (R Z3260 u123 123) u125 125),Z528,Z528⟩,⟨Z1196,Z4037,Z1196,Z1196⟩,(R Z1796 u67 67),Z2419⟩,⟨⟨(R u7 Z694 7),Z3422,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1414,Z4107,Z1414,Z1414⟩,(R u70 Z1944 70),(R Z2615 u59 59)⟩,⟨⟨(R u50 Z854 50),Z3620,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1522,(R u121 Z2107 121),Z2745⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2908 u118 118),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z3839,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z566,Z3304,Z566,Z566⟩,⟨(R u57 Z1235 57),Z4054,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1832,Z2444⟩,⟨⟨(R u71 Z730 71),Z3483,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u61 61),Z4124,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z1994 71),(R Z2645 u123 123)⟩,⟨⟨Z905,Z3661,Z905,Z905⟩,Z1549,(R (R Z2166 u110 110) u122 122),(R u54 (R u50 Z2765 50) 54)⟩⟩,⟨⟨⟨Z440,(R (R (R Z3076 u44 44) u58 58) u59 59),Z440,Z440⟩,⟨(R u7 Z1124 7),Z3876,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1720,Z2346⟩,⟨⟨Z610,Z3320,Z610,Z610⟩,⟨(R Z1292 u58 58),(R (R Z4072 u27 27) u91 91),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1851,(R Z2485 u110 110)⟩,⟨⟨Z772,Z3524,Z772,Z772⟩,⟨(R Z1479 u125 125),Z4143,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2035 u8 8),(R u50 Z2661 50)⟩,⟨⟨Z972,Z3716,Z972,Z972⟩,Z1587,(R Z2217 u123 123),Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3733,Z978,Z978⟩,Z1599,(R Z2222 u123 123)⟩,⟨⟨Z451,Z3098,Z451,Z451⟩,⟨Z1132,Z3881,Z1132,Z1132⟩,(R (R Z1743 u66 66) u114 114),Z2382⟩,⟨⟨Z619,Z3328,Z619,Z619⟩,⟨Z1298,Z4077,Z1298,Z1298⟩,(R Z1874 u5 5),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z784,Z3550,Z784,Z784⟩,⟨Z1484,Z4154,Z1484,Z1484⟩,Z2045,Z2666⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2846,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z3775,Z1003,Z1003⟩,Z1624,Z2265⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3231,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1176,Z4026,Z1176,Z1176⟩,Z1774,Z2401⟩,⟨⟨(R u6 Z653 6),Z3382,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1388,Z4094,Z1388,Z1388⟩,(R u6 Z1909 6),(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u65 Z824 65),Z3603,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R u57 Z2080 57),(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2890,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3818,Z1048,Z1048⟩,(R u1 Z1647 1),(R Z2297 u61 61)⟩,⟨⟨(R Z549 u44 44),Z3293,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1207,Z4043,Z1207,Z1207⟩,Z1805,Z2425⟩,⟨⟨(R u7 Z703 7),Z3432,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4112,Z1419,Z1419⟩,(R u7 Z1967 7),(R Z2620 u59 59)⟩,⟨⟨(R Z866 u2 2),Z3641,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1529,Z2126,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z2927 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),Z3859,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),Z2333⟩,⟨⟨Z576,Z3309,Z576,Z576⟩,⟨(R u121 Z1260 121),Z4060,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1838,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z746,Z3501,Z746,Z746⟩,⟨Z1456,Z4130,Z1456,Z1456⟩,(R u71 Z2003 71),(R u50 Z2650 50)⟩,⟨⟨Z928,Z3689,Z928,Z928⟩,Z1563,Z2181,(R u54 (R u50 Z2771 50) 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z3742,Z983,Z983⟩,(R Z1611 u64 64),Z2253⟩,⟨⟨Z459,(R (R Z3102 u122 122) u123 123),Z459,Z459⟩,⟨(R u71 Z1146 71),Z3885,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2386⟩,⟨⟨(R Z628 u69 69),Z3337,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,Z1881,(R u57 Z2502 57)⟩,⟨⟨(R Z790 u72 72),Z3564,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1488,Z4158,Z1488,Z1488⟩,Z2054,Z2680⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2853,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3782,Z1022,Z1022⟩,Z1628,Z2269⟩,⟨⟨Z507,(R (R Z3236 u59 59) u64 64),Z507,Z507⟩,⟨(R Z1186 u8 8),Z4030,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1780,Z2411⟩,⟨⟨(R u70 Z670 70),Z3388,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4099,Z1392,Z1392⟩,(R u6 Z1920 6),(R u50 Z2557 50)⟩,⟨⟨(R u65 Z834 65),Z3613,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,(R u121 Z2093 121),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2894,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z3826,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1655 1),(R Z2302 u61 61)⟩,⟨⟨(R Z553 u44 44),Z3297,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1214 u72 72),Z4047,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R Z1823 u44 44),Z2431⟩,⟨⟨(R u71 Z717 71),Z3443,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1423 u91 91),Z4117,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1974 7),Z2627⟩,⟨⟨Z882,Z3651,Z882,Z882⟩,Z1533,(R (R Z2141 u44 44) u58 58),(R u54 Z2757 54)⟩⟩,⟨⟨⟨Z424,(R u121 Z2943 121),Z424,Z424⟩,⟨(R Z1105 u118 118),Z3863,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u50 Z1696 50),Z2337⟩,⟨⟨Z580,Z3313,Z580,Z580⟩,⟨Z1271,(R (R Z4064 u27 27) u91 91),Z1271,Z1271⟩,Z1842,Z2469⟩,⟨⟨Z755,Z3510,Z755,Z755⟩,⟨Z1462,Z4135,Z1462,Z1462⟩,Z2016,Z2654⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3703,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1575,(R (R Z2194 u44 44) u59 59),Z2808⟩⟩⟩,⟨⟨⟨⟨Z161,Z2837,Z161,Z161⟩,⟨Z990,Z3757,Z990,Z990⟩,Z1616,Z2257⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1153 71),(R (R Z4017 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2390⟩,⟨⟨(R u6 Z638 6),Z3352,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),Z4086,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z798 1),Z3570,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1493,Z4162,Z1493,Z1493⟩,(R Z2062 u72 72),Z2690⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2857,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3789,Z1032,Z1032⟩,Z1634,Z2273⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3257,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1191,Z4034,Z1191,Z1191⟩,Z1789,Z2415⟩,⟨⟨Z686,Z3415,Z686,Z686⟩,⟨(R Z1400 u27 27),Z4103,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u54 (R u6 Z1925 6) 54),Z2597⟩,⟨⟨Z845,Z3617,Z845,Z845⟩,Z1518,(R u121 Z2102 121),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2905,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3833,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1670 65),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z560,Z3301,Z560,Z560⟩,⟨(R u57 Z1225 57),Z4051,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,Z2435⟩,⟨⟨(R u71 Z726 71),Z3470,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1431,Z4121,Z1431,Z1431⟩,(R u71 Z1988 71),(R Z2641 u123 123)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z3656,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1538,Z2158,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z433,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z433,Z433⟩,⟨(R u7 Z1118 7),Z3873,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u50 Z1707 50),Z2342⟩,⟨⟨(R Z601 u5 5),Z3317,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1281,(R (R Z4068 u27 27) u91 91),Z1281,Z1281⟩,Z1848,(R Z2482 u110 110)⟩,⟨⟨Z768,Z3519,Z768,Z768⟩,⟨(R Z1476 u125 125),Z4139,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2028,(R u50 Z2658 50)⟩,⟨⟨Z952,Z3712,Z952,Z952⟩,(R Z1583 u91 91),Z2201,Z2813⟩⟩⟩,⟨⟨⟨⟨Z187,Z2841,Z187,Z187⟩,⟨Z999,Z3761,Z999,Z999⟩,Z1620,Z2261⟩,⟨⟨Z474,(R (R (R Z3208 u110 110) u118 118) u125 125),Z474,Z474⟩,⟨Z1163,Z4021,Z1163,Z1163⟩,(R Z1769 u3 3),Z2395⟩,⟨⟨(R u6 Z647 6),Z3375,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4090,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z809 1),Z3593,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,(R u57 Z2072 57),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u54 Z2862 54),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3811,Z1039,Z1039⟩,Z1638,Z2277⟩,⟨⟨Z529,(R Z3261 u125 125),Z529,Z529⟩,⟨Z1198,Z4038,Z1198,Z1198⟩,(R Z1797 u67 67),Z2420⟩,⟨⟨(R u7 Z695 7),Z3424,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4108,Z1415,Z1415⟩,(R (R Z1952 u110 110) u118 118),(R Z2616 u59 59)⟩,⟨⟨Z856,Z3623,Z856,Z856⟩,Z1523,(R u121 Z2109 121),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z2909 u118 118),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3840,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u65 Z1679 65),(R Z2328 u125 125)⟩,⟨⟨Z568,Z3305,Z568,Z568⟩,⟨(R Z1237 u27 27),Z4055,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1833,Z2450⟩,⟨⟨(R u71 Z732 71),Z3488,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1451 u61 61),Z4126,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z1997 71),(R Z2646 u123 123)⟩,⟨⟨Z911,Z3663,Z911,Z911⟩,Z1550,(R Z2167 u122 122),(R u54 (R u50 Z2766 50) 54)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R Z3077 u44 44) u59 59) u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1126 7),Z3877,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1721,Z2348⟩,⟨⟨Z612,Z3321,Z612,Z612⟩,⟨(R Z1293 u58 58),(R (R Z4073 u27 27) u91 91),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1852,Z2486⟩,⟨⟨Z775,Z3540,Z775,Z775⟩,⟨(R Z1480 u125 125),Z4144,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2038,(R u50 Z2662 50)⟩,⟨⟨Z973,Z3718,Z973,Z973⟩,Z1588,Z2218,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z3735,Z979,Z979⟩,Z1601,Z2250⟩,⟨⟨Z453,(R (R Z3099 u122 122) u123 123),Z453,Z453⟩,⟨(R u71 Z1139 71),Z3882,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1744 u66 66) u114 114),Z2383⟩,⟨⟨Z622,Z3331,Z622,Z622⟩,⟨Z1300,Z4078,Z1300,Z1300⟩,(R Z1875 u5 5),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z786 u72 72),Z3553,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1485,Z4155,Z1485,Z1485⟩,Z2048,Z2667⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2847,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3776,Z1004,Z1004⟩,Z1625,Z2266⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1178,Z4027,Z1178,Z1178⟩,Z1775,Z2404⟩,⟨⟨(R u70 Z661 70),Z3384,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,Z4096,Z1389,Z1389⟩,(R u6 Z1912 6),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u65 Z828 65),Z3606,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1510,(R u57 Z2081 57),Z2700⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2891,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3823,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),(R Z2299 u61 61)⟩,⟨⟨(R Z550 u44 44),Z3294,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1210 u72 72),Z4044,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1806,Z2427⟩,⟨⟨(R u7 Z704 7),Z3434,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1420,Z4113,Z1420,Z1420⟩,(R u7 Z1968 7),Z2621⟩,⟨⟨Z872,Z3642,Z872,Z872⟩,Z1530,Z2135,(R u54 (R u50 Z2754 50) 54)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u57 Z2928 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),Z3860,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,Z2334⟩,⟨⟨Z577,Z3310,Z577,Z577⟩,⟨(R u121 Z1261 121),Z4061,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1839,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z749,Z3505,Z749,Z749⟩,⟨Z1457,Z4131,Z1457,Z1457⟩,(R u71 Z2004 71),(R u50 Z2651 50)⟩,⟨⟨Z931,Z3690,Z931,Z931⟩,Z1564,Z2188,(R u54 Z2777 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2834,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z3746,Z985,Z985⟩,(R Z1612 u64 64),Z2254⟩,⟨⟨Z460,(R Z3104 u122 122),Z460,Z460⟩,⟨(R u71 Z1148 71),Z3886,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2387⟩,⟨⟨(R Z631 u69 69),Z3339,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,Z1883,(R u57 Z2503 57)⟩,⟨⟨(R Z791 u72 72),Z3566,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1490,Z4159,Z1490,Z1490⟩,(R Z2059 u72 72),Z2681⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2854,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3784,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1629,Z2270⟩,⟨⟨Z513,Z3245,Z513,Z513⟩,⟨(R Z1187 u8 8),Z4031,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1783,Z2412⟩,⟨⟨(R u70 Z673 70),Z3390,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,Z4100,Z1393,Z1393⟩,(R u54 (R u6 Z1921 6) 54),(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u65 Z835 65),Z3614,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,(R u121 Z2096 121),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2902,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z3828,Z1057,Z1057⟩,(R u1 Z1656 1),Z2315⟩,⟨⟨Z554,Z3298,Z554,Z554⟩,⟨(R Z1215 u72 72),(R (R Z4048 u27 27) u91 91),(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1824 u44 44),Z2432⟩,⟨⟨(R u71 Z720 71),Z3445,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1424 u91 91),Z4118,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z3652,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1534,(R Z2142 u58 58),(R u54 (R u50 Z2758 50) 54)⟩⟩,⟨⟨⟨Z425,(R u121 Z2944 121),Z425,Z425⟩,⟨Z1110,Z3864,Z1110,Z1110⟩,Z1698,Z2339⟩,⟨⟨Z590,Z3314,Z590,Z590⟩,⟨Z1274,(R (R Z4065 u27 27) u91 91),Z1274,Z1274⟩,Z1844,Z2470⟩,⟨⟨Z758,Z3512,Z758,Z758⟩,⟨Z1466,Z4136,Z1466,Z1466⟩,Z2019,Z2655⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3707,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1576,(R (R Z2195 u44 44) u59 59),Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2838,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z992,Z3758,Z992,Z992⟩,Z1617,Z2258⟩,⟨⟨(R Z469 u66 66),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1155 71),Z4018,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2392⟩,⟨⟨(R u6 Z641 6),Z3353,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4087,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z802 1),Z3585,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1494,Z4163,Z1494,Z1494⟩,Z2064,Z2691⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2858,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z3791,Z1034,Z1034⟩,Z1635,Z2274⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z3258 u123 123) u125 125),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1193,Z4035,Z1193,Z1193⟩,(R Z1794 u67 67),Z2416⟩,⟨⟨(R u7 Z688 7),Z3417,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1412,Z4104,Z1412,Z1412⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨Z847,Z3618,Z847,Z847⟩,Z1519,(R u121 Z2104 121),Z2738⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2906 u118 118),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3835,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z561,Z3302,Z561,Z561⟩,⟨(R u57 Z1226 57),Z4052,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,Z2437⟩,⟨⟨(R u71 Z727 71),Z3472,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1434,Z4122,Z1434,Z1434⟩,(R u71 Z1991 71),(R Z2642 u123 123)⟩,⟨⟨Z898,Z3658,Z898,Z898⟩,Z1543,(R (R Z2164 u110 110) u122 122),(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3074 u58 58) u59 59) u64 64),Z434,Z434⟩,⟨(R u7 Z1120 7),Z3874,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u50 Z1710 50),Z2343⟩,⟨⟨(R Z602 u5 5),Z3318,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1286,(R (R Z4069 u27 27) u91 91),Z1286,Z1286⟩,Z1849,(R Z2483 u110 110)⟩,⟨⟨Z769,Z3521,Z769,Z769⟩,⟨(R Z1477 u125 125),Z4141,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2033 u8 8),(R u50 Z2659 50)⟩,⟨⟨Z953,Z3713,Z953,Z953⟩,(R Z1585 u91 91),Z2203,Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2843,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z3762,Z1000,Z1000⟩,Z1621,Z2262⟩,⟨⟨Z478,(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125),Z478,Z478⟩,⟨Z1168,Z4022,Z1168,Z1168⟩,(R Z1771 u3 3),Z2396⟩,⟨⟨(R u6 Z648 6),Z3376,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4091,Z1375,Z1375⟩,(R Z1901 u69 69),(R Z2537 u114 114)⟩,⟨⟨(R u1 Z811 1),Z3596,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1502,Z4167,Z1502,Z1502⟩,(R u57 Z2074 57),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u54 Z2863 54),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3813,Z1041,Z1041⟩,Z1639,Z2278⟩,⟨⟨Z530,(R (R Z3263 u123 123) u125 125),Z530,Z530⟩,⟨Z1200,Z4039,Z1200,Z1200⟩,(R Z1798 u67 67),Z2421⟩,⟨⟨(R u7 Z697 7),Z3425,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4109,Z1416,Z1416⟩,Z1958,Z2617⟩,⟨⟨(R u50 Z858 50),Z3627,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1525,Z2117,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2910,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3841,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u65 Z1681 65),Z2330⟩,⟨⟨Z569,Z3306,Z569,Z569⟩,⟨(R u121 Z1249 121),Z4057,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1835,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z735,Z3491,Z735,Z735⟩,⟨(R Z1452 u61 61),Z4127,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z1999 71),Z2647⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3665,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1555 u27 27),(R (R Z2168 u110 110) u122 122),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3095,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1127 7),Z3878,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,Z2351⟩,⟨⟨Z613,Z3323,Z613,Z613⟩,⟨(R Z1294 u58 58),(R (R Z4074 u27 27) u91 91),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1860,(R Z2487 u110 110)⟩,⟨⟨Z777,Z3545,Z777,Z777⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,Z2040,(R u50 Z2663 50)⟩,⟨⟨Z975,Z3719,Z975,Z975⟩,Z1590,(R Z2219 u123 123),Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2830,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z981,Z3737,Z981,Z981⟩,(R Z1609 u64 64),Z2251⟩,⟨⟨Z454,(R (R Z3100 u122 122) u123 123),Z454,Z454⟩,⟨(R u71 Z1142 71),Z3883,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1745 u66 66) u114 114),Z2384⟩,⟨⟨Z625,Z3333,Z625,Z625⟩,⟨Z1301,Z4079,Z1301,Z1301⟩,(R Z1876 u5 5),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z787 u72 72),Z3555,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1486,Z4156,Z1486,Z1486⟩,Z2049,Z2678⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2849,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,Z3778,Z1009,Z1009⟩,Z1626,Z2267⟩,⟨⟨Z501,(R (R (R Z3233 u59 59) u61 61) u64 64),Z501,Z501⟩,⟨Z1181,Z4028,Z1181,Z1181⟩,Z1777,Z2409⟩,⟨⟨(R u70 Z664 70),Z3385,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,Z4097,Z1390,Z1390⟩,(R u54 (R u6 Z1915 6) 54),(R u50 Z2551 50)⟩,⟨⟨(R u65 Z830 65),Z3610,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,(R u57 Z2083 57),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2892,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3824,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),(R Z2300 u61 61)⟩,⟨⟨(R Z551 u44 44),Z3295,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1212 u72 72),Z4045,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1811,Z2429⟩,⟨⟨(R u7 Z706 7),Z3437,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1421,Z4114,Z1421,Z1421⟩,(R u7 Z1971 7),Z2624⟩,⟨⟨Z873,Z3644,Z873,Z873⟩,Z1531,(R (R Z2138 u44 44) u58 58),(R u54 Z2755 54)⟩⟩,⟨⟨⟨Z417,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z417,Z417⟩,⟨(R u70 Z1097 70),Z3861,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2335⟩,⟨⟨Z578,Z3311,Z578,Z578⟩,⟨(R Z1263 u91 91),Z4062,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1840,Z2466⟩,⟨⟨Z751,Z3508,Z751,Z751⟩,⟨Z1459,Z4132,Z1459,Z1459⟩,Z2005,Z2652⟩,⟨⟨Z937,Z3696,Z937,Z937⟩,Z1569,(R (R Z2191 u44 44) u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2835,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z986,Z3749,Z986,Z986⟩,(R Z1613 u64 64),Z2255⟩,⟨⟨Z463,Z3158,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4015,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2388⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨Z1309,Z4084,Z1309,Z1309⟩,Z1884,(R u57 Z2505 57)⟩,⟨⟨Z792,Z3568,Z792,Z792⟩,⟨Z1491,Z4160,Z1491,Z1491⟩,(R Z2060 u72 72),Z2682⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2855,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3786,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1630,Z2271⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3246,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1189 u8 8),Z4032,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1784,Z2413⟩,⟨⟨(R u70 Z676 70),Z3412,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1394,Z4101,Z1394,Z1394⟩,(R u6 Z1923 6),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u65 Z837 65),Z3615,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,(R u121 Z2098 121),Z2712⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2903,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3829,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2317⟩,⟨⟨Z556,Z3299,Z556,Z556⟩,⟨Z1216,Z4049,Z1216,Z1216⟩,(R Z1825 u44 44),Z2433⟩,⟨⟨(R u71 Z721 71),Z3446,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1426 u91 91),Z4119,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u7 Z1977 7),Z2636⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z3653,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1536,(R (R Z2143 u44 44) u58 58),(R u54 (R u50 Z2759 50) 54)⟩⟩,⟨⟨⟨Z428,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z428,Z428⟩,⟨(R u7 Z1113 7),Z3866,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u50 Z1701 50),Z2340⟩,⟨⟨Z596,Z3315,Z596,Z596⟩,⟨Z1275,(R (R Z4066 u27 27) u91 91),Z1275,Z1275⟩,Z1846,Z2471⟩,⟨⟨(R Z760 u8 8),Z3514,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,Z2022,Z2656⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3708,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1581 u91 91),(R Z2196 u59 59),Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2839,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z995,Z3759,Z995,Z995⟩,Z1618,Z2259⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3206 u118 118) u122 122) u125 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1156 71),Z4019,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2393⟩,⟨⟨(R u6 Z642 6),Z3372,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),Z4088,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z804 1),Z3589,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1496,Z4164,Z1496,Z1496⟩,(R u57 Z2067 57),Z2692⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2859,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1035,Z3803,Z1035,Z1035⟩,Z1636,Z2275⟩,⟨⟨Z527,(R (R Z3259 u123 123) u125 125),Z527,Z527⟩,⟨Z1194,Z4036,Z1194,Z1194⟩,(R Z1795 u67 67),Z2418⟩,⟨⟨(R u7 Z691 7),Z3420,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1413,Z4105,Z1413,Z1413⟩,(R u70 Z1938 70),Z2613⟩,⟨⟨(R u50 Z849 50),Z3619,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1520,(R u121 Z2106 121),Z2742⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2907 u118 118),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3837,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1675 65),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z564,Z3303,Z564,Z564⟩,⟨(R u57 Z1234 57),Z4053,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1831,Z2439⟩,⟨⟨(R u71 Z729 71),Z3477,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1439,Z4123,Z1439,Z1439⟩,(R u71 Z1993 71),(R Z2644 u123 123)⟩,⟨⟨Z902,Z3660,Z902,Z902⟩,Z1544,(R Z2165 u110 110),(R u54 (R u50 Z2764 50) 54)⟩⟩,⟨⟨⟨Z437,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z437,Z437⟩,⟨(R u7 Z1122 7),Z3875,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1715 u2 2),Z2345⟩,⟨⟨Z609,Z3319,Z609,Z609⟩,⟨(R Z1291 u58 58),(R (R Z4071 u27 27) u91 91),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1850,(R Z2484 u110 110)⟩,⟨⟨Z771,Z3522,Z771,Z771⟩,⟨(R Z1478 u125 125),Z4142,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2034 u8 8),(R u50 Z2660 50)⟩,⟨⟨Z964,Z3715,Z964,Z964⟩,(R Z1586 u91 91),Z2214,Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2844,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z3763,Z1001,Z1001⟩,Z1622,Z2263⟩,⟨⟨Z481,(R (R (R Z3210 u110 110) u118 118) u122 122),Z481,Z481⟩,⟨Z1172,Z4023,Z1172,Z1172⟩,(R Z1772 u3 3),Z2398⟩,⟨⟨(R u6 Z650 6),Z3378,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1386,Z4092,Z1386,Z1386⟩,(R Z1904 u69 69),(R u54 (R u50 Z2542 50) 54)⟩,⟨⟨Z814,Z3598,Z814,Z814⟩,Z1505,(R u57 Z2076 57),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u54 Z2875 54),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1043,Z3816,Z1043,Z1043⟩,Z1640,Z2283⟩,⟨⟨Z532,Z3291,Z532,Z532⟩,⟨Z1202,Z4040,Z1202,Z1202⟩,Z1799,Z2422⟩,⟨⟨(R u7 Z700 7),Z3427,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,Z4110,Z1417,Z1417⟩,(R u7 Z1962 7),(R Z2618 u59 59)⟩,⟨⟨(R u50 Z860 50),Z3633,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1526,Z2122,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z2911 u118 118),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),Z3854,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),Z2331⟩,⟨⟨Z574,Z3307,Z574,Z574⟩,⟨(R u121 Z1251 121),Z4058,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1836,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z739,Z3495,Z739,Z739⟩,⟨(R Z1453 u61 61),Z4128,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2000 71),(R u50 Z2648 50)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3666,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1559 u27 27),(R (R Z2169 u110 110) u122 122),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3096,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1129 7),Z3879,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,Z2353⟩,⟨⟨Z616,Z3325,Z616,Z616⟩,⟨(R Z1295 u58 58),(R (R Z4075 u27 27) u91 91),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,Z2488⟩,⟨⟨Z778,Z3546,Z778,Z778⟩,⟨Z1482,Z4146,Z1482,Z1482⟩,Z2042,Z2664⟩,⟨⟨Z976,Z3721,Z976,Z976⟩,Z1593,(R Z2220 u123 123),Z2821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
