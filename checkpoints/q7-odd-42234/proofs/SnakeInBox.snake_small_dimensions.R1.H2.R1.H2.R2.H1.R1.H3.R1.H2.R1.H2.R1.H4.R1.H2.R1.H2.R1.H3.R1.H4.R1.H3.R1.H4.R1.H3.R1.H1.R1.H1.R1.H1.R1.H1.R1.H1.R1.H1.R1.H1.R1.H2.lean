import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2303345 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 1026937276696404162) (lf 1585320401457348640)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (lf 417811) (lf 7315529805) (lf 9150666052578913616040)) (node (node (lf 6241394717) (lf 3457393) (lf 6241394717) (lf 6241394717)) (lf 105015911276715) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 12013887651) (lf 109963377180726) (lf 12013887651) (lf 12013887651)) (lf 9371810785588751548574) (lf 122610245001371) (lf 68726792364093))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 1153045214162190496)) (node (node (lf 1253401) (lf 3260747) (lf 1253401) (lf 1253401)) (lf 303125) (lf 5302214727) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 14295793812) (lf 140203773485263)) (node (node (lf 125355869642914) (lf 119859250413626) (lf 125355869642914) (lf 125355869642914)) (lf 141300197744801) (lf 68725987057741) (lf 210015244632126))) (node (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 720660063086346376) (lf 3391835) (lf 720660063086346376) (lf 720660063086346376)) (lf 991287) (lf 1712209) (lf 59930565189709)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 123709622509781) (lf 132507192107217)) (node (node (lf 128104447402121) (lf 128655746220096) (lf 128104447402121) (lf 128104447402121)) (lf 6644359235) (lf 52232909938719) (lf 141304358969585))) (node (node (node (lf 5704491029) (lf 3178801) (lf 5704491029) (lf 5704491029)) (lf 106114751783081) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (lf 11511308769138040963096) (lf 123709085556937) (lf 139104127639781)) (node (node (lf 864779649745649816) (lf 102265856147496) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405471) (lf 136904298930377) (lf 9445818463007429755056)) (node (node (lf 102816082665643) (lf 117661971955796) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 140202699612375) (lf 9482770506747171700960)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 123710025179345)) (node (node (lf 118207768879251) (lf 3227973) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 14027432139) (lf 59930565173323)) (node (node (lf 85837127663781805736280084) (lf 3424627) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844221098) (lf 51132995624981) (lf 62129856929871)) (node (node (lf 2751766563) (lf 123157516910646) (lf 2751766563) (lf 2751766563)) (lf 1581121) (lf 14698496154) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154248) (lf 6778806307)) (node (node (lf 2214797333) (lf 3211601) (lf 2214797333) (lf 2214797333)) (lf 105015642841255) (lf 7449862223) (lf 129207851638955)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 1540282755446358086) (lf 1080995317913600174)) (node (node (lf 100617059377319) (lf 128655343566906) (lf 100617059377319) (lf 100617059377319)) (lf 141300197630113) (lf 105180088500219139439820828) (lf 141304358887615))) (node (node (node (lf 10134659219) (lf 3408159) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 1603340847750348836)) (node (node (lf 972865490711134344) (lf 3277149) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623145) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 53330676293661) (lf 116558433779736) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 123709622509769) (lf 132507057856721)) (node (node (lf 1044931881915957412) (lf 139650862661696) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15235326147) (lf 69825364418591) (lf 141304358904001))) (node (node (node (lf 117108525670547) (lf 3424565) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 1008921229322191048) (lf 139104127639725)) (node (node (lf 1008911880453062808) (lf 117659019165736) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 140200686117047) (lf 9150593986187843240136) (lf 203416228479026)) (node (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 140202699579599) (lf 9482770504547611443392)))) (node (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 100615985488019) (lf 3227975) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 6778363941) (lf 131953610063926) (lf 6778363941) (lf 6778363941)) (lf 4362575905) (lf 68725987057755) (lf 17181941996))) (node (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 1917034) (lf 7449600047) (lf 7449600047)) (lf 114912455614601) (lf 15772459235)) (node (node (lf 84122774184073) (lf 3424597) (lf 84122774184073) (lf 84122774184073)) (lf 104465887019174) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 14966595743) (lf 3359103) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 12617996332616565440534) (lf 62129856946257)) (node (node (lf 100067236446375) (lf 139650460008506) (lf 100067236446375) (lf 100067236446375)) (lf 9445602264933595480224) (lf 69825498701915) (lf 140754603065534))) (node (node (node (lf 12013723795) (lf 3326241) (lf 12013723795) (lf 12013723795)) (lf 62125695672361) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 50031738740763) (lf 3408225) (lf 50031738740763) (lf 50031738740763)) (lf 991297) (lf 12396644407632502292552) (lf 68727060930605)) (node (node (lf 106113677910173) (lf 125354526933016) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 119311441666201) (lf 132507057660081)) (node (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (lf 1017924579749298371) (lf 140202833862875) (lf 141304224751809))) (node (node (node (lf 116558702747794) (lf 3277113) (lf 116558702747794) (lf 116558702747794)) (lf 1080961229026328744) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584825526706189451290) (lf 1080987069898653896) (lf 139104396091597)) (node (node (lf 6644129827) (lf 1376296) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 9150593986187708924056) (lf 3080313)) (node (node (lf 129205167022243) (lf 138552693194836) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 9371954918371161194654) (lf 3195139)))) (node (node (node (node (lf 13423018121) (lf 3293453) (lf 13423018121) (lf 13423018121)) (node (lf 11879686309) (lf 1835104) (lf 11879686309) (lf 11879686309)) (lf 117661167575234) (lf 1013431976446263456)) (node (node (lf 963857191877664914) (lf 3424585) (lf 963857191877664914) (lf 963857191877664914)) (lf 4094058533) (lf 5436465227) (lf 131407546245347)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 14497259716) (lf 132507192090831)) (node (node (lf 125905692565667) (lf 105565599039546) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421857) (lf 68725718605853) (lf 140754468831420))) (node (node (node (lf 1204243) (lf 3326231) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 2080894) (lf 16040468655) (lf 16040468655)) (lf 128107132035269) (lf 15772442787)) (node (node (lf 119307280507017) (lf 3408215) (lf 119307280507017) (lf 119307280507017)) (lf 855784546461073558) (lf 14966972615) (lf 68727060930667)) (node (node (lf 12819095703) (lf 3473791) (lf 12819095703) (lf 12819095703)) (lf 1135012671898730668) (lf 122060287959238) (lf 1657386792661942320)) (node (node (lf 2751766537) (lf 119859653066816) (lf 2751766537) (lf 2751766537)) (lf 5033730115) (lf 53332690001951) (lf 141304359002361))) (node (node (node (lf 1677893651) (lf 3195179) (lf 1677893651) (lf 1677893651)) (lf 11216124835161333661736) (lf 58829979607107) (lf 1062977070778040516)) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (lf 4362412057) (lf 132505178595533) (lf 132507057873125)) (node (node (lf 106113677893785) (lf 136349643374616) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 123709622493337) (lf 9445818464107210014896)) (node (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 123710025162911) (lf 141303956250849))) (node (node (node (lf 47830836387863) (lf 3522875) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 5167996997) (lf 1117024664621449384)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 5704933395) (lf 9298240007368016167116)) (node (node (lf 15235063971) (lf 138549740404776) (lf 15235063971) (lf 15235063971)) (lf 140200551833775) (lf 52232909905995) (lf 17181909208)) (node (node (lf 1053944578930204834) (lf 125358687682646) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377215173) (lf 1843297) (lf 3293443))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 1026937276964839618) (lf 12986944728738600452128)) (node (node (lf 10256632915856673923090) (lf 3547567) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959873587) (lf 6241755205) (lf 1925227)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 6107586579) (lf 9298240007367613317292)) (node (node (lf 15235113123) (lf 116560447045686) (lf 15235113123) (lf 15235113123)) (lf 9371810785588751483038) (lf 14899962058) (lf 208915598770268))) (node (node (node (lf 147339658756124) (lf 3260687) (lf 147339658756124) (lf 147339658756124)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 44535120437257) (lf 1859683)) (node (node (lf 18143619768341) (lf 3293515) (lf 18143619768341) (lf 18143619768341)) (lf 1387141673934684180) (lf 6375989323) (lf 131407411962059)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 8389140541) (lf 118761551593620) (lf 140203773485231)) (node (node (lf 125355869667493) (lf 123157785346106) (lf 125355869667493) (lf 125355869667493)) (lf 106115557105825) (lf 68725987057693) (lf 210015244501054))) (node (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 128107668971721) (lf 1603340847750594628)) (node (node (lf 7969714099905612644488) (lf 3440987) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362526761) (lf 53331750412361) (lf 59930565189677)) (node (node (lf 35736342749209) (lf 102264782405656) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 119311441764553) (lf 141303419363561)) (node (node (lf 128104984289445) (lf 131954281152576) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 69825364451407) (lf 141304358969569))) (node (node (node (lf 10182981046451145187346) (lf 3211569) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849705) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 132505178579145) (lf 130307900350669)) (node (node (lf 1008894837821505688) (lf 105564391079976) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 140200686117051) (lf 123709622395033) (lf 811091)) (node (node (lf 129204361732267) (lf 119860995244116) (lf 129204361732267) (lf 129204361732267)) (lf 11953868503918762827842) (lf 122610245099679) (lf 9482770506747171700928)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 1785946) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 141302345490649)) (node (node (lf 100615985504407) (lf 3342661) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 13758980293) (lf 59930565173291)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 855787295844221082) (lf 46734814781461) (lf 62129856929839)) (node (node (lf 6778298403) (lf 125356540198966) (lf 6778298403) (lf 6778298403)) (lf 4362592317) (lf 122060489179290) (lf 1711436585126035516))) (node (node (node (lf 13691617436) (lf 3195157) (lf 13691617436) (lf 13691617436)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 1477224663142137864) (lf 7181459523)) (node (node (lf 2214797321) (lf 3293521) (lf 2214797321) (lf 2214797321)) (lf 105015642841239) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 1540282755446358038) (lf 1144046262788145326)) (node (node (lf 100617059360931) (lf 131953878499386) (lf 100617059360931) (lf 100617059360931)) (lf 869299194305052832) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 139654620758136) (lf 26941189365801) (lf 26941189365801)) (lf 8560226109437932765320) (lf 128108474425541)) (node (node (lf 972865490711117960) (lf 3318163) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120623129) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 53330676293657) (lf 117657945423896) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 136904298930391) (lf 132507057856689)) (node (node (lf 1044928033423917192) (lf 116561655005256) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624729795) (lf 105784551419033653416149022) (lf 141304358772929))) (node (node (node (lf 117108525703317) (lf 3522869) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3359083) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 1080978823360118984) (lf 139104396091621)) (node (node (lf 1335331) (lf 119858042454056) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 8265118743802991411352) (lf 1859763)) (node (node (lf 102816082649251) (lf 128657088397396) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 140202699579551) (lf 9482761497348356702400)))) (node (node (node (node (lf 145138219417609) (lf 3195149) (lf 145138219417609) (lf 145138219417609)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 141302345490593)) (node (node (lf 118209782145171) (lf 3342663) (lf 118209782145171) (lf 118209782145171)) (lf 837769598262853778) (lf 15906480325) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 12544200348022960848916) (lf 69826438324271)) (node (node (lf 10773348923201055662114) (lf 136351656640566) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4362477601) (lf 53332555816989) (lf 140754468831420))) (node (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 1966192) (lf 11879702699) (lf 11879702699)) (lf 128107668906183) (lf 15369789635)) (node (node (lf 119307280507029) (lf 3473749) (lf 119307280507029) (lf 119307280507029)) (lf 104465887019158) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 122610110881991) (lf 1657386792662171728)) (node (node (lf 100067236438178) (lf 109964048269376) (lf 100067236438178) (lf 100067236438178)) (lf 1153027620231053472) (lf 53332690034719) (lf 140754602934462))) (node (node (node (lf 12013756563) (lf 3227941) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 1663051) (lf 130307766132901)) (node (node (lf 50031738707987) (lf 3440993) (lf 50031738707987) (lf 50031738707987)) (lf 335897) (lf 12396716465226540220488) (lf 68726792429645)) (node (node (lf 106113677910169) (lf 1245208) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 136903762043033) (lf 141303419314385)) (node (node (lf 32438613270563) (lf 125357748158536) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 123710025195679) (lf 141304224686305))) (node (node (node (lf 116558702772373) (lf 3359035) (lf 116558702772373) (lf 116558702772373)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 5839167571) (lf 139104396091565)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 1794139) (lf 141303956185305)) (node (node (lf 837765199746654370) (lf 139652204838996) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 9371954918371161129118) (lf 3219847)))) (node (node (node (node (lf 13423149193) (lf 3326221) (lf 13423149193) (lf 13423149193)) (node (lf 12685025453) (lf 128657893703776) (lf 12685025453) (lf 12685025453)) (lf 117661570236615) (lf 1153045214564909216)) (node (node (lf 963870386017198226) (lf 3457353) (lf 963870386017198226) (lf 963870386017198226)) (lf 4094058517) (lf 5436465223) (lf 131407546245323)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 118761551593620) (lf 132507192090799)) (node (node (lf 125905692598437) (lf 109963645616186) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744829) (lf 53332555767885) (lf 2089087))) (node (node (node (lf 1543675923) (lf 3424537) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (lf 114912455598217) (lf 1053967672365564066)) (node (node (lf 88520954912905) (lf 3424599) (lf 88520954912905) (lf 88520954912905)) (lf 532535) (lf 16040714439) (lf 62129722712141)) (node (node (lf 14966579351) (lf 3506559) (lf 14966579351) (lf 14966579351)) (lf 1135012671898730652) (lf 122060287959190) (lf 1657386792527724592)) (node (node (lf 128104447402149) (lf 123158187999296) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 69825498701903) (lf 141304359002353))) (node (node (node (lf 1946329107) (lf 3244331) (lf 1946329107) (lf 1946329107)) (lf 97318524526761) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 120407194837147) (lf 3162467) (lf 120407194837147) (lf 120407194837147)) (lf 8120705065) (lf 123709085573321) (lf 139104396091627)) (node (node (lf 123705863938201) (lf 138548666662936) (lf 123705863938201) (lf 123705863938201)) (lf 96111964126363120197550110) (lf 136903762026697) (lf 8892402629997261095088)) (node (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 140202833862863) (lf 141303956250817))) (node (node (node (lf 47832447000599) (lf 3162431) (lf 47832447000599) (lf 47832447000599)) (lf 450611) (lf 7315497035) (lf 1080992018976014504)) (node (node (lf 6241361947) (lf 3375473) (lf 6241361947) (lf 6241361947)) (lf 103916399648939) (lf 6107619411) (lf 9298240007368016167084)) (node (node (lf 11476983971) (lf 139649252048936) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 12765570287955625001034) (lf 16712007896)) (node (node (lf 1053944579064422562) (lf 1753174) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 53332690051153) (lf 3326211))))) (node (node (node (node (node (lf 141841429446674) (lf 3514795) (lf 141841429446674) (lf 141841429446674)) (node (lf 4094042157) (lf 139652339056726) (lf 4094042157) (lf 4094042157)) (lf 1026937276964864197) (lf 1585320401457250336)) (node (node (lf 10256777044239291965458) (lf 3178821) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840803) (lf 7315497029) (lf 61030211084387)) (node (node (lf 6241361941) (lf 3359091) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 1744981) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 117659958689846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371810785588483047582) (lf 14899962010) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 8707709976289488486564) (lf 1867876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154308) (lf 7181475939)) (node (node (lf 1677910037) (lf 3342667) (lf 1677910037) (lf 1677910037)) (lf 1499191) (lf 7449731147) (lf 131407411962027)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 8389107757) (lf 1761367) (lf 1144046262788374734)) (node (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 68725718556749) (lf 1720444884026638398))) (node (node (node (lf 5570224147) (lf 3490077) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 119311039013001) (lf 1603340847750594596)) (node (node (lf 972865490711134356) (lf 3490139) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362526745) (lf 62127843434569) (lf 68726792478797)) (node (node (lf 53330676293663) (lf 105563317338136) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 136903762043093) (lf 132507192074449)) (node (node (lf 128104984289417) (lf 136352327729216) (lf 128104984289417) (lf 128104984289417)) (lf 13356277955) (lf 69825364451359) (lf 141304358969537))) (node (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 132506252353741) (lf 130307900350637)) (node (node (lf 1008911880453079196) (lf 109962437656616) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691372719) (lf 136904298930329) (lf 811059)) (node (node (lf 102815948431523) (lf 123159530176596) (lf 102815948431523) (lf 102815948431523)) (lf 11953940561512800755778) (lf 140202699612367) (lf 9482770506747171569856)))) (node (node (node (node (lf 13020446866) (lf 3211529) (lf 13020446866) (lf 13020446866)) (node (lf 7315365933) (lf 128657491050586) (lf 7315365933) (lf 7315365933)) (lf 1468216364308684866) (lf 123710025179297)) (node (node (lf 118208171548823) (lf 3162439) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 15906480331) (lf 61030076801099)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 1531274456545771588) (lf 69826572574799)) (node (node (lf 3020234789) (lf 1490998) (lf 3020234789) (lf 3020234789)) (lf 4362592289) (lf 53332555817045) (lf 1711436585126035516))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 10330320810210796666888) (lf 3375445) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 100617327796375) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 1540278906820018198) (lf 1144045712696787118)) (node (node (lf 95668787273890) (lf 136351925076026) (lf 95668787273890) (lf 95668787273890)) (lf 1153027620231151792) (lf 53332690034775) (lf 140203773386943))) (node (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (lf 8560262138234951729288) (lf 130307497681093)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 532521) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 10625612834976808796184) (lf 119856968712216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 69823350956063) (lf 123709622509721) (lf 141303419347153)) (node (node (lf 1044931881915957384) (lf 117661166649416) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15235342531) (lf 123710025195735) (lf 141304224751857))) (node (node (node (lf 85772108734610) (lf 3178809) (lf 85772108734610) (lf 85772108734610)) (lf 132504104607913) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3391851) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 1080987069898670284) (lf 132507057823949)) (node (node (lf 2885984291) (lf 123156577386536) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 9150562459341049888920) (lf 1851570)) (node (node (lf 129204361715875) (lf 131955623329876) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 9371954918371161194702) (lf 3162371)))) (node (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 141302345375905)) (node (node (lf 118209782210711) (lf 3375433) (lf 118209782210711) (lf 118209782210711)) (lf 499763) (lf 1062963875027697860) (lf 13355938164705535279146)) (node (node (lf 12684861589) (lf 3424633) (lf 12684861589) (lf 12684861589)) (lf 4362575931) (lf 1531274456545656852) (lf 13503521126143666798638)) (node (node (lf 95119098552483) (lf 138550679928886) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779502624) (lf 68725718605909) (lf 17181941948))) (node (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 2031736) (lf 11879702695) (lf 11879702695)) (lf 128106595147913) (lf 15369789603)) (node (node (lf 88520954929289) (lf 3490133) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 14966972619) (lf 1941613)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 122610110881943) (lf 1657386792662171696)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (lf 1153027620096835744) (lf 53332690001999) (lf 1153061708313116862))) (node (node (node (lf 801725406134829203) (lf 3309861) (lf 801725406134829203) (lf 801725406134829203)) (lf 62126769446953) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 10404224882845128286226) (lf 3473761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 991273) (lf 12396716473473078771788) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 128653061865496) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 123709622493385) (lf 141303419314353)) (node (node (lf 58827831877675) (lf 1638472) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 123710025162959) (lf 141304224686273))) (node (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (lf 1080969475564880040) (lf 1679437) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3162479) (lf 2214830107) (lf 2214830107)) (lf 105016045559987) (lf 6107603027) (lf 139104127590605)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 52233044189211) (lf 140754200363224)) (node (node (lf 1053937981860438178) (lf 119861129461846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 9371954918370892693662) (lf 3227907)))) (node (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 15906250925) (lf 131956428636256) (lf 15906250925) (lf 15906250925)) (lf 117661570228418) (lf 1153045214564843680)) (node (node (lf 963870386419859607) (lf 3162443) (lf 963870386419859607) (lf 963870386419859607)) (lf 3422855189) (lf 6376005711) (lf 131407546245291)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 14497259668) (lf 140203907735759)) (node (node (lf 94569275629730) (lf 116560715481146) (lf 94569275629730) (lf 94569275629730)) (lf 106115691323553) (lf 68725987057749) (lf 69826438225983))) (node (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 128107668906181) (lf 1876069)) (node (node (lf 119307817394325) (lf 3490135) (lf 119307817394325) (lf 119307817394325)) (lf 450601) (lf 16040845519) (lf 62129722712109)) (node (node (lf 14966841503) (lf 3539327) (lf 14966841503) (lf 14966841503)) (lf 1135011022429847708) (lf 118761685827734) (lf 132507192107241)) (node (node (lf 97318121824393) (lf 125357211287616) (lf 97318121824393) (lf 97318121824393)) (lf 5033746499) (lf 69825498701855) (lf 141304359002337))) (node (node (node (lf 5704425491) (lf 3309867) (lf 5704425491) (lf 5704425491)) (lf 106114751783085) (lf 12175328513094859710530) (lf 1044961022799544484)) (node (node (lf 102814874558611) (lf 3195235) (lf 102814874558611) (lf 102814874558611)) (lf 8120705049) (lf 132505178595529) (lf 132507057873101)) (node (node (lf 123708011454621) (lf 139648178307096) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 119311307448473) (lf 9445818464107209818288)) (node (node (lf 10994520702001000833058) (lf 138551887888456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 140202833862815) (lf 141303956119745))) (node (node (node (lf 47830836371475) (lf 3277119) (lf 47830836371475) (lf 47830836371475)) (lf 483379) (lf 5436448837) (lf 1117020815994978472)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 5839151171) (lf 8855504637150434525356)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (lf 7084410014100092207262) (lf 12765570287955625000986) (lf 140754200363224)) (node (node (lf 1417261) (lf 128657222615126) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 53332689952801) (lf 3350935))))) (node (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 7315267629) (lf 123159932829786) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1585320401323032608)) (node (node (lf 100615582834835) (lf 3195205) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 7315628109) (lf 61030211084363)) (node (node (lf 6241624093) (lf 3391859) (lf 6241624093) (lf 6241624093)) (lf 102816351084699) (lf 51132995625029) (lf 69826572574827)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 122060489179290) (lf 208915598639164))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 1433647) (lf 128658162139236) (lf 1433647) (lf 1433647)) (lf 1477220814650114056) (lf 6778806339)) (node (node (lf 2214797335) (lf 3178833) (lf 2214797335) (lf 2214797335)) (lf 4228309015) (lf 7449731143) (lf 131407411765419)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 8389107741) (lf 52232641372183) (lf 1144046262788374702)) (node (node (lf 100616656707747) (lf 1523770) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728417) (lf 68725718556701) (lf 141304358887647))) (node (node (node (lf 5570256915) (lf 3522845) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 1603336999258325028)) (node (node (lf 972861642219094152) (lf 3178845) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120705079) (lf 62128917192783) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 109961363914776) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956091) (lf 119311441764505) (lf 141303419347177)) (node (node (lf 792726454291169416) (lf 138551351017536) (lf 792726454291169416) (lf 792726454291169416)) (lf 13624713411) (lf 69825364418639) (lf 141304358904033))) (node (node (node (lf 117108257235091) (lf 3391797) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 132506252353737) (lf 139104127639757)) (node (node (lf 1008911880453079192) (lf 116559507521576) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691372703) (lf 136903761928345) (lf 679987)) (node (node (lf 129204227498147) (lf 125358553464916) (lf 129204227498147) (lf 129204227498147)) (lf 11953940565911115702338) (lf 140202699612319) (lf 9482770506746634698944)))) (node (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 131956025983066) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 118209782161559) (lf 3211591) (lf 118209782161559) (lf 118209782161559)) (lf 12550824099) (lf 14027432133) (lf 61030076801067)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 1531274456545771540) (lf 69826572574767)) (node (node (lf 6778331173) (lf 128655075131446) (lf 6778331173) (lf 6778331173)) (lf 35738356162593) (lf 53332555817037) (lf 141304224653501))) (node (node (node (lf 148439304618014) (lf 3277077) (lf 148439304618014) (lf 148439304618014)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 13060772240729089523746)) (node (node (lf 88520954929301) (lf 3391829) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 1540282755446259734) (lf 1974385)) (node (node (lf 100066833784994) (lf 138550948364346) (lf 100066833784994) (lf 100066833784994)) (lf 1153027620231151776) (lf 53332690034767) (lf 140754603065566))) (node (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 8560262142083443769480) (lf 125909316706469)) (node (node (lf 50031738724379) (lf 3375457) (lf 50031738724379) (lf 50031738724379)) (lf 532505) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 88521357631641) (lf 123155503644696) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 136903762043081) (lf 141303419347121)) (node (node (lf 1044931881915941000) (lf 119860189937736) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15235375299) (lf 123710025195727) (lf 141304224751841))) (node (node (node (lf 116558434312338) (lf 3227961) (lf 116558434312338) (lf 116558434312338)) (lf 864788446912544936) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3457387) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455804051482) (lf 1080987069898670280) (lf 132507057823917)) (node (node (lf 6644080675) (lf 125355600674856) (lf 6644080675) (lf 6644080675)) (lf 105015911309487) (lf 9150593986187843141784) (lf 2039929)) (node (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 8265145767599913156766) (lf 3187075)))) (node (node (node (node (lf 11275534473) (lf 3260685) (lf 11275534473) (lf 11275534473)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 113263121064130) (lf 1153045214564909264)) (node (node (lf 819742003801809042) (lf 3408201) (lf 819742003801809042) (lf 819742003801809042)) (lf 417813) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 846764701413228692) (lf 3449251) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311931) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 125905424130211) (lf 139650191573046) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421873) (lf 68725718605901) (lf 16980476092))) (node (node (node (lf 13825851550) (lf 3277079) (lf 13825851550) (lf 13825851550)) (node (lf 12819243183) (lf 2064508) (lf 12819243183) (lf 12819243183)) (lf 119311039013061) (lf 15772442819)) (node (node (lf 119307817394327) (lf 3359063) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 16040714443) (lf 62129722712165)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 864795044787617948) (lf 122609976533143) (lf 13577312605488510795824)) (node (node (lf 3288670245) (lf 117660629778496) (lf 3288670245) (lf 3288670245)) (lf 4765294659) (lf 69825498701911) (lf 140203706269886))) (node (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (lf 11215908654132681343016) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 10404368998033204142098) (lf 3490145) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 991257) (lf 114912858317001) (lf 110016382146554406048989228)) (node (node (lf 123708011454623) (lf 131951596797976) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 32438747488291) (lf 128656283091016) (lf 32438747488291) (lf 32438747488291)) (lf 55530236715075) (lf 140202833862871) (lf 141304224555201))) (node (node (node (lf 47830433718291) (lf 3440955) (lf 47830433718291) (lf 47830433718291)) (lf 1080969475564863656) (lf 5436448843) (lf 1117024664621449416)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 5704933443) (lf 139104127590573)) (node (node (lf 12013838499) (lf 136350717116456) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 51133398278171) (lf 17181909224)) (node (node (lf 1053944579064430763) (lf 123159664394326) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840344261) (lf 9371950412022486253726) (lf 3260675)))) (node (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 963870386419851410) (lf 3195211) (lf 963870386419851410) (lf 963870386419851410)) (lf 499749) (lf 7449747535) (lf 130307900334283)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 118761551593620) (lf 140203907735727)) (node (node (lf 125355601207458) (lf 117660227125306) (lf 125355601207458) (lf 125355601207458)) (lf 141300197744817) (lf 53332555767837) (lf 210015244632158))) (node (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 119310502109321) (lf 59930162520133)) (node (node (lf 119307280490633) (lf 3359067) (lf 119307280490633) (lf 119307280490633)) (lf 450585) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135012671898615964) (lf 122060220711062) (lf 141303419363565)) (node (node (lf 128104984289447) (lf 1572928) (lf 128104984289447) (lf 128104984289447)) (lf 5570617411) (lf 69825364451415) (lf 141304359002305))) (node (node (node (lf 5704458261) (lf 3522861) (lf 5704458261) (lf 5704458261)) (lf 132503030849709) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 120407060603027) (lf 3228003) (lf 120407060603027) (lf 120407060603027)) (lf 8120508441) (lf 132506252353743) (lf 132507057873069)) (node (node (lf 123708011454617) (lf 100066832859176) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 136903762026649) (lf 9445818464106941382832)) (node (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 122610245099727) (lf 141303419248833))) (node (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (lf 417827) (lf 6241787981) (lf 1117024664621220008)) (node (node (lf 4093911069) (lf 3441009) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751548590) (lf 12765570287405265141786) (lf 2072701)) (node (node (lf 3020251173) (lf 131955757547606) (lf 3020251173) (lf 3020251173)) (lf 1026932878649893058) (lf 1585320401457348688) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2303345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1802617c6a9062130b602980ea98571b243c14c2985121db2613c4cf0296181a56ecadd0f3d3096149876c96fb1b245be4c2382ee197a155c2ab0ed9308649c8c1f8e72307648189009837133c2124b738ee22dcc2864c198b622fba60bc3470f41305635b8bc096cb2d943cf4821904200ba609cb390c0130463df8b8a91af236446b4c0f8d721e0a606cab10d25302e1f58676981311bc53b83070b15301e18e8786924b1aac3b5830a8fff244c3ff8925172d30163ff89250f05300e1918c0092631ccc498893311f530065b7878697ff1e0c5fecb6f0f3d2fee300878717f32bf44684be797ce2f8a5fbc0cd0af92fd60478b8897e72cd43b64bf18d4a0c425f7ca6b0f3d2fb649b879e97d71cac3554be98d6a190a565cacb005d2f9e45a877097cb153c3bd4be3899e17fa5c2c08f0191241618a82ee901320244828768966b001c004863a922b22e44938906915f2e1445748b5966a2452402c805116a2f1a45bc07b029614ac45b8809119e18025f0c14b0c012f7e5b0891097bb01ec2954bdb915a01ec40488b70a552f6612a873497af0f7c2864bd58e0a1d6a5e9c4f30a192f462678bcf8b5a17fa5e6c1790ed92f2e383879e977b189435b8bbc97932e1c5614bc789e6143a5e2cb870c892ef63838bbd0f3d2f0e0a58b58978318943224bbf8f761e42473cb9d07be239a440c63b0ed9201e4038880977b24c440488e10c892eee3838bb8900324a440088e50c892ee62db879e976f13cc2ce850f16861e2a5dacba914af295c4724bb3899e1cca5d8c4cf0e752ebe1ee8642975b16ac2c14bab8b3a1e0a360c6250d820f843214ba98d7e1e125d3c2830ed12e963128a8f8d6e190a3f8c9210fe11fce3f983d9151d29f653e802e97471afc52f4b0b80be2c2a408c81100452e862798b9f80be143a5cec3df0c851fbe279805f11ce190a3f6c7ef0fd92e6e35f878297331dc402f891b15ca143a5cbc3230f0d29663218a5911c92df63c188f996fa249222cc02f0e2a209446588f883b707540ed857d0af6033c069845908aa29ba44ec91f11390cee1e3848b08050ce619d802506711bc63ea86f0972b1e1c49188091262298a5a2c4e516892e4e028809695d30cd457446f78dee1bd43c846f796021e42379c7910dea1bdc5c946f18f221bcc3788b9380562e4619a8794971f12dc255875e971b1c7426e875e97170da43d9461f8ac6187a5c4c5470a792e1e54f8770970b1ffc4688600970706940e54b81834e0ad25bfc511115e2df63ff8b7b92261dc25bccb230ee1226e481889a96ef1ad432c4b758c2603225b9cae112252dc63c18b6f95b6248a5b6c5530ef52dae38b8aac96d316dc5b3c3490f452d96567852896c7245c45d4b61926622da43ec02f06b6208c47b887c96bf18c43b648319062247c4254b2d893a2cb25aec2610755209e46687fd805e1ff44134b5b863a0bba5acc4cf0c092d5e3b586ac96ab22bc49388d096a7133c2154b518b561e8a5a7c3c5082d2d36074831096971bb40154b4995b623825a3c3f90cb12d16376876096531bc45944b4394ae22c25a0c35d16212cfe144837306152cf62db87a294d729ac4984b3b8f3e2ce656d88ce966f090401b4b359002234a599c8b50f0e20144964b318b221802597c5bb0c0a2cb624f879e90cf249c4334b2b8b9a14ea471c92711c52ca6379802a964f19bc3ba4b2587ea1462591c801122920f648f883c96431e8c25487a0963f17a401b483f924220fa58ec289065a0c2a58dcadd0f452c6629484a70f3d2c5e386879e962b202449887a2962709b41d94b1185120aca587c931101223ec39a4b0d8e3a137c3ae4b0b89e61442584c3170f0d2c1e2ef8b0588da162a581c3ef0a312c0637b802a95ff244c57ec92712492bee2a58af98fba1dd257bc5450ef52bd62a2877895e7153c3ba4af18b621e8a577c5e30a7d2bb640489310f4121ae403886a95d71c7c01b4ae9866600aa573c51115cb201445a4ae38fa21de2473c51111ce240c4594ae1924e22ba56fc7a115bb244456dc93312612b662f0853e95af16443c34ad58fa21dda439c80910e52b4e3df879095a3156c3ba4acf9176245c49b4acd8fb61dda565c8211123243c4484ac987f2197a563c5430a792b163ec877495870f7c3234ac189ea1da255fc5450a752af632e865b09261bbc0154abb8cba196c24983fc957312ec5574ab783e21aca55ac6250d6e1a4a559c6250d7e1a42558c92311d724cc4754aaf848a00da556c7c10f5d2aae2468588955312343c84aa785fa1612552c1e106192a8e1bb8375006d2a8631a876c953f238c4938912953b017c4a74a9b86ee17ac3db4a99861604f42c24a9781d2161254ac6431007200c4734a8d951a22da549c5e71523179401b4a8f8fe20012546c80911592a2e32f86590cd60672536c005032229b2544c33114d12a1e1478a8585220032541c6ad0d66088c540c48d005529fe3918721006d29f640f8a7b804629e63f988128fdb1fb40024a778c6e11bc3584a758c6e29ce31c800c94e301740308a6f800a29b601187ed123e2042535c80912221dc2534c6e90dce00aa533c46d14cb17942c14a6386a21e82530c6c914bf0c8c3c24a5d881e11a41e84a5b903e00ba52cc78314af20044944a5587920f1c3554a53811e14f2528c2c105a225fa527c10d0055) (ReplayFast.packedGroup 6 0x14aa6aec2d105aa258a6adc2d50582257a6accd591ab6281c2df89f69ab716c42db89f49ab3288c50285ad1429355e0f186ae9aab287c2c88a109aa712bc25c844e9aa307c437d4d4f899a131c53e4d4d935227041a182ee9a9710dc21e875a85bf2bfc5d442c98592257c16f894085930b2c164893e9a930f1c2c44d47931e1afc4c54d45826e03b26a1ca230b2228526a0c13102c534fe377802b07f6197a69ec23f0486061269dc993135a34745254d3983e233a43564d3799d21aaa69ac035096a34ce35988d903e534c625c84b507a113be25784ee9a5f12e420e4d21943616445064c9399263482696c34706a225fa649c7a31a3a324a693cd271a57290435f8a2e9a5304dc0754d279482347c5174d25989e348e35f86429a4326645b3897c9a3f18943214d0b9a1628ec35f8a289a3b0d443d14d1b80621caa68cc4bd0e5617c601885f48bdb17c401985ec9a2f1d0c3a386aa9a2b18dc3b64d1382760262688c3f50891343e09d809e9a1b34344af82c5127d343616c82c31281342e35c86c9144d342631883f308de148435588d90b121b8c5274d01942e16445044b1d847600da499c00b030211c435948c5923e2312493c3f30019248604982b2923f0c743c24917878e0fbc486490f804e03aa486c6ab11b21c0a465c1751195242e237846707fe1462462c8c50f0524261458907851a003247bc63107e6237e23783d091bb156c46dc6690ef5236635582170d65232e109819c918b268c2c889a08def1f5c37b48c186ba2c7243fc2331a01008e43f8022800b21fc002485190fe214241cc87f107100be465802e8ff3232c3fc48ab919622aa451c8cb1145205e47b88168ff723dc3fd47f791ee1fda450c8f71141208e48788228feb243c3fa486f921e21ba429c90f10a520d64878834905b243c416480f921e203a317c9210c5d227e490889e90b3248442c482b924220aa412c91f104921ee48f887a90af247c42b4847922e211a45fc927120d22f649388c090eb249c43a4883926622fa107c883041d0426441810890f3220c43c481b91b2206a42fc8d91189212646c88bc8ed324343b4484792121da2422c90b0ed118be46e862e904b236c317482391be18ba107c85f041d04ae424812a8213211c084481b908a0422017c825005d205e411802e8047206c0114815902a008a3fdc817004500163fd80048ff31fe400247f78fee00123fac7f500092ade31c8ab690031b244004bf380a62fca677c63119dd341e1b98b109a0b19a45f24cc5842633123c9c7d10f25312e2458c4a9a0719ac3bd4d01842209ca67fc029067d33f600a80c899f711b42c1456d8c3a185c0af856c99f312f4257875e99ef1d642588760967311b425f490396721812477c90311dd33d600a80ca99e7066c0e74cf195b62f2a670c6a10b1121a648b886891db249c476481f82160eba409cce30e2200bc40f89211026338436386c5004533be37186ab09161962676c4fb13c133ae38d8719006d33a636e86df0055339e0f48308903b207401745d78bae1eca672c4c10c09338e2d183270f0d33863c28783064e0c942d0802299bf0d6466ec5bd0f45206601188cb1031336e2df84fb0a5133663b1864299af1ae43c24cd58b22278a669c75909221d7a668c4cf12622ee2480c90112062352667cafd1171333619687949937154c3bc4a7999361cca406c80d0fe31fc4002486384ae008c53c886296af2d5c1844889921e2222443c921110d1e4e1968792999719d4664c5670ef922ee48b88bb0a55331e025810d00e133160ba81a0998700540604cc182fa05ec1844cbf802a159c0644cbd8b221e0a65dcb6f0f0932e62b3877a996f123437f4cb58cea2bca659c1f1061132c62d58bee995f0c4c1d64cad8bc21eda655c12d0216058a654c6710eed329e3358776994b19d45f24ca38cea1dea650c4fb13c5327e3ef84e70ebd327639a8c9b8f0a326657e88fc96970fdc32c4a8380ea0ada37dc3110612043c54146ef8dde2d2a37cc6f900521bea64bc02f103a2182446c91f11190f8e32286490c4e0f8a64ac28306a20bba649c34712fd324601380250df9323e3ca8c8d8b0a160c1118c8b821e2aa40154381827204f455f437f870200c41bf4c319252234c2d18c310f0d32261ac8c878b921e8a642c23f03e9320e2da8605093614a2640c02700520cda63ec08f18fa032463fc4350a7931f60888165026214ea63dc6b90e6531e61b3808b056531de4d48317138131d624884e8920f241c3b44c73884217fa638c1970cb531be01b8c6d826a1612635c71f06ea1ec258fc5eb163d31a627a8bd698cf153c5934c658cc61982631c36d006d318639e877698bf0dec3d94c5d821e00aa62dc379006d316613e827b12f92b062a2851c952b0f7c54a8ac098af0dac01b4c53806e2a8c6294c55806e0dec629c5eb0f6531462a289fa989f18945184ba7821e162248acba7122a2f7240ec91f10392a5654a890a989b16245054c4b878e11ca624c1151651311e3b489150a5131163db87af06c61faa47ac91f11e9310e0178083104623dc41b4c4181462f1a61fc7b90f5d30f63e087749877095439d480580be20144964c398d920f7c61bc78316861432458c91711612006400878291cb245c472483b922e20ea61ac7c50ef130ce354858a9133245c44c4c3181fe)) (q (ReplayFast.packedGroup 6 0x21640ef82f1007a035a5dec85914b52e9e6d28bbd174d34ee0a68602977b34ec16a82cd138a365c64686f30de216ac5158a43031e2ef26b1c18f0c9134ee3ca879105c625dc6468d5d09330cd45748aa90926162424c85209063076c51b82e31062115c4f9483190622e9e4b38ba7191f16ac646c795191a1e425d3cba713ce1bcc5ebc2cd13692e9e0c782cd136a1bc44f68bbd1bc920c617184578f2a1e441118c8f08ae1b8437a802b021e04542c485210d1312d462544578f2a1e441118c8f08ae04540158aa90b1212660258d2888af088c28e85210ab6124c1ff802b078e2e9a0edc1db1431115643c893c83b728e46e4883112e20b540ed420f8b3e166c53d41db83b629241698c9b12b5076e0ed8dd7041d092e1dd83e4841f282c3cf87a3068e0d4c1aa834104fa0b8c12589ef1a7613d42c682d312b2023c15982b705160a3400684550aa2358c4ed88d311a222c442388bd0a1a15ec1ef868d041e28aa22ac53d0a7610542f980310359092e3cf87a3068e0d4c1aa827d13d213d42c6824b05a61de42a989511ad236ec46988d112aa211c45e868d0af5092e3bc85530a9e0b4c6b4894711a60f7c458850c83b724ec46b8935117a24dc458827d17ae27bc50884f50b1a16c44238b9f0afa15ec06780d301a2126451581db041f36ec51e41db878624d445e893d03b618b422a84570d121fc43f6881114b60c640c6824b041d12661e182cd0c4a18a43f88005109a22940a6860308ee126422e4bd79bae2f5c5054de989ee13e43f64d678b3613225ebc93711622f5c6b38de909ea16345cf87790aa625546dd89509bd7198c4ab4de993ce36ec4f54d67859a359a6f3cbe312ad359e49b88b1126a09f46ea893b11ae22f44f484f50b1a211c2be8b9f0c0218b406780d31acd2f5e49b88b105a61de42a9854f1292251c27a858d17ad37966c089ea9bc713d44f44de1811e0312281c5030fe9377e2a287749bbb151428c4ddb8a8e3766047853a9baf16c45054dd58c56140445f4dd3829a181a6e4cdc91b5d37462c784c9899217fa6e7c65d0cb208840ce4dcd85aa25c26e5c08f0565372657a88309b8f282c6e2c5b11431370e12a87389b3b28ec26789d69b2722744084d7f8cc636cc2678a32906320c46ce8d7e9b2313cc49b893b11622d8c6c988469aff35fc6c88da594960b544bd4d919afe36946ac8d7f1b2137065aa850c9b7f235c2ff4d919416286413e863d1b7e13ec49b893b11622d8c591884711ae14a43b889ef0b1a36426dfc7a306aa0d4c1a384fb146a27a43b8858d12362e6446b8d629aff35fc51c48c390ee230c0ed82ec9aff27ec6ac8d7f0eed36f618c88109b771b843c84d7f9afe282a6dccacf0f3d35fe6bf8a189b6f017c2c6850e9aff13ec33189e91b6628cc2c68be311a623444588b63117a143c286857d0af6017c02e80d11afd36764188daf146e28e46ce8a189b6b198c32d4db38cd227526cecd5913f6282c6ce89709b3f24d43cf4d9d859a36746d989bf1b3e1bc45194d9f89f614145e58707126e24d449c893b10d22d8c45e8c1d11ae14a42958db51b3e2b444ea4d9f8c5a18ac27d8d9e9b6b18b431584fb0cd227546cfc4cf08161ccc6cf868901a615fa6d9c4fb04fa22fc49a8db31b3b36744df4db3979628cc37889be9b631c1c60c4d9f800a1fb44498829081a2f8c2c9858f1b3e06344084daf9b4225c26d6c3f307a136ae27d8da9917e2dea6d3c4fb141520c64188a249093093439c483185c621244184da594020b544b44da386aa0d4c53e4da185aa28d26cdc2cd1371365e6c08a3c909335644fd8a0b109228626b9c075056535ae0698a6e909325c4424827d09f635ac40488bf11c224d43d18d729ad728dc3128d970c52189c0c7827d09f62cf449b893510d22d8c43a852b0f2a0c4c15182ef00760af416980d10fe220cc0414c478abe1de2424c18f04fa13ec2828d6b10121da445f8c4711c2233c432884910be24d4166852b1b3635ce526818f1ae619126cdc12706a61e7c2538817103a20bc4278d9f0afa18040678d9a9b3f09f42c9858f10220c64151803b05a6018a6b5cd6b146d36766c08a309b370b4c0a64d9986a61e7c2538acb0819365e5208d81059a27226b5c2cd189e36044df4831934e35ac4184d95943216b45054d9391ae14a46c8c8850bfd20c64188a249b1f0f94002888a910b0f0424d850d084211f4442483193d227ec5058a19106225c26c6c27d117d362e6b080d49b1309fc6c3c7f51081361608d804301ea03526c1c6291ae136063c88795066a29a2442c3e5110a22342064d7f8a5214ac25084210bfe233c56d87a31a3a35f61a98c429af70a2c0d64d799a3a35de45f89349ae71ad43c8483189ea09f42c68d7311722344294852b0bfe180424d82bd059a0b4c418857d118622c46b788469063046c06780d3029a20c40414d6f8c52189c2868bc707be01746b74d75829a1fec4274d738b1a13d413e8ae1117a22fc2868bc7059a15f42bd86270c5218941ef83e100c2017c02e80d11ae214a45b088cf0bfe180424c88a1829a1174450884e9ae312846b7c40d000a224a6b6c59b07c214326b5ca0b13f616b450c4d69929e358c4a64d678fda03446b2c84b0299358e27a858d0bfe18045968817109e053407a80fd0afa143c45888c29ac320fc52d4d5f89f6) (q (ReplayFast.packedGroup 6 0xb3415e82d505a6042404288a11c1e0d4c1aa834105c61dfc6aa89c5180e248c4968adb11ae3722450c35306aa0d04171877f1c6e33546038929124624b44418adb11ae38fc2d8879f114237244da48a18b6222c41aa827d09ea211c2bd857d094a1a341e180cf0a1a18042ff847d114138fe4dc894d1b9238f664d8d5899ab167466a4e3786a60d5413e89ef1422355427a85b1180e24a4491892d108e220c56d88d70af615f43cf84a50d1a0f0c06787fd102e2294427845d029a11dc3014d659afa180440e80fd1ac938d62c885b11c57301c6c9cb6f0f4534966c9845c8087048402180d6810b021451c4813807a010417888bf045a3882042c08514310efe2d487fb119102160428109102625c413e831d1a4a0af416a82cd05a6383c3d18937126a21a45b1887505de0bb457e857304fa0c746038ce30f0a168410083bf0ef237ae6f58e24877f15cc4c989c512b220543fd882d108638ac1df8a009c5f0a8c01e80629c57376c41585e30bbe389e1b280369c1f16dc7078e250ef1383e4c98e2712b134962b9827d063a34941698949193627842db8b3d126e24d44348b6315fa21d46038ce30f0a0bbc2d08e351bd720443fd8815107a20bc1dfce1500c6035c1518121031214bc29583bf0fe9349616a89ee9027204c4b84b89925a235c30044c98b42132259dc6831a492136419884d14b6053471b482b8a8e2e22022c52f0a5201140414813810a04246d789e905a606361a3835306aa0d0413e831d0efe0b8c3bc87770abe156c7128945128e16dc4098929124624b44348b6315b6235c6e485a10b4638e4717818d10560a8c01d8062902716dc1a3835306aa09f418e8c0719c61e142d08deb14f6383c4348b6310262cec7174813903223c453d8a5b0b6e204c3868e2b0dad37ae36a86d11bd6254271dca570f0900ee01d84ff0a5538e653d8e2314b538de3028c83093613fc041852e9c6b1b5436889e71bde27b2719c6310cbd38c60c682a29c5f213452d814d1c5b130c3024b89811e0acc5c4828b051a14641e2800c9c57063c36a82a314f61fec52d882f094e018c01d852e9c5327bc5158e1b0c62342403580670a321ab400683fb03ce00aa713c5ab0b6e376c5004e258a8a157c4a54e238b7635f459685a11aea1812710c68b03bd387e4c189491632278270ec3f90cc1386e28e89ee9c3324243b64e1787f2146270ac4ff008614aa709c3f30a31384642180d69c1f24dc469884d14b62cb40a68604810b021451c4df5823a1802042c109010a37d450c4e0d903221740ef468f84fa24a44918869108e21cc17782ed02e21a3c0ef801d031a035c705c05d0545381e41e88109bf72c644db4df58b3a301c4918adb0f4616ec2de87a1063a09f443982ed045e0bbc4948869116215cc211881714b6210c06b80610546143c0b684f69be701841514b198aa63762436c06110770a8c287818909ed108e27c805d0a1d02160848df3010a28620a3c5c7163102b62538528810b0d1c1a9835106aa15cc18e859d180e24a4491892d116220ec434887315b6235c6fa876f04fa35f440e8a5b104221b441f883505c2017c5cf82a30a2a2f1c27c84f712d202140b6818b05e225bc06b8d05028e25943038423015937d6169859d180e0c744a9892315b624b446b8d7d12522d8c43488b111ca0d4413e8df5031e37ec151805d1c0e16dc27981db0a55381e64d87790ace27326facdf50b6e13cc2ff8529110a20226fac7790aa627ea6f9cda112da25dc2ce88f9180d3726300879f0bfe050424f83af0766207410d884b067a03cc0a64d7d8b7637ca24cc7910f2a12646464c8f880e10925d3c6290c4e1fc248ec5b71bad042650c8109146d083e1078b9f09ef13dc27c87f0906318c432d45fd82f607ca0edc3551af9042641881db021228e2285c5671be90a862798a048213323c70389771ab63574379810905420bae53587a2854325bc16b893f0b5616dc4b4808f0a7e14ec203855112ca0f7c3b889131232238c570889b084a17ec28685150ec60a84561410986a60d54379896f04fa2e445d386f10f2225d435a8a6912e61dc431289131232244448e88bf11c621d44768c1d15b62e943228ab50e661e7c283850b053e372417585fd0212353a703cc8f1b4137ee1ef850d0ec62b0a6fcc81d14b6204410783e10a2937ce59685fe991f25c416689bf191e09f44b88df305a637ec3c88df91c1223844748b6115b62b943d1835506a6381c27985291012129c1e0862914b636643f883df00ba1442703cb910de229a4703870713f6326c4ab4dfb831e37ea6f9cc8f05a61e443cf8937127224ec4728c1d11ae37cc35a8e090ef21bcc37889511452159c39984cf13a537ce16982cd031e06240c682a116c622c46f98bc709e614a42cf859b041e211c295851107822044011884d0fda222c03e83e5029a10843024e098d6a2e443228a69189d381e4fe8c9b12a938161778e03819a1612700c3df0c9137fe3d18dfd868e26fa6fdc7911bf32e4437986f114d228a43838a269bef017c1ef85149beb19a43ba4df38de6254464d89f89be335d43004def8cc61dda6f6c4f70c56211a6f2c63903ce1ab25d3c6f112ea1c1c5d34dd789e614aa6e4c31904fa06440ff896f05da1bcc1a38962974f36044b9483183b620c45d38a369b2f04c41d84d69907e) (ReplayFast.packedGroup 6 0x6e6318851d0a321db4033828b124d021612b873a803b25c473d831d1b5e09f4042801d037238d412587db17ae1674603892310e62b6c17787a316421e8409284f6849738d418e82d3049616f42dd83e30b3a301c27cc92315b61e8427bc27d124621cc176822f05de24a4434802f102e296c42e88430d1e13e427b80d7031237ca1f1c2d3049616dc2d582bd1c3d092e18e827d0f4624dc49a886915fa21d46038ce30f0a0bbc1768e370b42167466a86b503a220544f6882d0d721b244f589e70c6229dc358846703a6061c71741d38cb6197c33483fc83730c7413e835506a60d1c0dc89b51a5a16746038929124624b4458886915b6235c16989451afa383c41d8d650b5616dc6fd41b986a21f6c0dc85ab0b6e0b4c1258e1f06a216ac2d885b707c609f418e8c07125221a44918873116216ec1a983551c1e208441f883b00ba018406b82f1110e074c27b87f5108e374e1dd850c910f301c1aa80610b760d4c40b884f125a235c1a38dd287c726444ab8b1913fd092e2ce8e1e83730b4c1f1892d11ae248c56d892910d20d1c1a9835503720c646b2859d13d106e61f1892d11ae248c56d879f04fa0c744948869113222c471289e91c46007c03082a3037206240c78e45049635f4707424b9162221c27b88470496144a722cdc90a1e13dc7074e23868e0d4c1aa8e231c7f39543004e258b4616842ce8da30e1a27b21f1c34706a60d5418e8c0719c61e142d0859d13da1b446d187fb0e1a213c3cf893b11ae38fa00ece7b0efe36bc042801d0fce0f8c2d585b705a60b3415e8e449bfb376c73943e3863a09f41698dfd0f4624dc1668869128a157c28e80570546063c3bd86631379011627e8528803b36bc73d8085008a1f6c1698e8307c616ec2de85b107120c7413e8e25180e24a4491886910e62b6c17782ed0f421c3c383802f102e21744218e8f01ae007407b81df03120a8a747c001007a0c640ef4e258b6e38942dd85bd063a09f42d085a30bf6147402b8e8f0f4224dc49c8869183a0a8c74ac1b70e713a3e18e870f14b63a3c3c28929124624b44348adb11ae0c6471c4e8f8da229ea1f1c5b70b560af41f14e8386a216dc2d5895313f6376c4c64e4384a21b4439a43e39c86255a022ce7b008a0f8c49a8afd180e23162c88a0a87c73a3c3cf870d0f460d4c1aa8bcb1b5e39ec02282d307120c744628929124624b4434887311ae0f8c70788590c023a4472a4d998f460d5468e8d9903b614c21f1c8c5125a235c1a983550b220f8c40b89cf109e3a0a462c2e3180e338c46285a11d271b446d14e8f810a36bc3ed8a329d172f8c5fc8c069d131644706cc071bd72fe42ff484d8b22301a022cdaf010a1f6c1c48e7b05a6011449b8935127224ec4348b6315fa21d460e88d714660c743c286c90da21ae460385a119c615cc282827d109a0bbc1768deb0a3a015c15181b70a3a015c15181890ef6383474587389c1b1c3c706484d863a1e143688c070b42338c13e835506a62134712851d1a9e015c15181b70e721c34744484d86a60d441aa8a7b109901163d1835306aa1e7c3ed838914662f2c38680451c4a3a244948923125a21a443988d706a60d5418e8e0f10b23a3c2d186011d23007413e80fd01ea0a8c178818903bd3a3e72a86010b42147402b831914f53a2e6bf8a249d130c746038ce31d1101161c48d1d0fb628cc3d18bcb0f3e1c347458b63008a157c4a940458ae60f8c1a98355102e20dc0228407131a1dec33d8a3111ef23dc746c6311c313a2e3cf870d0f460d4c1aa831d11a624a467187850e62395430243e386a60d54282831d04fa107c2ad8e0f103a236c4438a25031e1b24745892912462394434887307c619141518021003e18a46b44e8b863a301c67187850b421b544084e898f0a20742d086d1102139ee73d89709d0f13cc2944e85811e154c0644e83899e1814732814c9d03133c39c4e7f8516003273ec3470f4539ee51b80851b5e1f4473cc2cd137d39de69485889c6316ac2c2431984fa0c647184e758fa226fa739cac11c9e161272cce590b0539c636c86589cdf197c736c8cb0d6139ae2cf8061178d39a61f6867e9ccf0a343b64e5d8b263972732c4cf17c6040430246bb94d628d2265c4cb0d761cca731c28b1cc318e43b64e5f85162a8272ec0cf0af9396e72785889cb304dc2c44e578c0235f472ac14d102e213a729c28d051611bc0064e5183560ac2727c10d009601b2726c10d0a41392e06f800c9c932ba43cb4e4794d21e5a722c97f128a376c4db4e439322376c4ff4e418dc21e5a71fc14d1a9e181271ec3cb0966105a6e9cd4f1ba538de18f878504020bb2424c70f1091383e1aa835314b5372659684a70851258e034811691431e8c1a983550f0e1e0c2ff8d7d063e120453e418d8aba385a084c48909d102160428a38814f277c5f18a46810b021417181090efe06344b6896b0b2216c471a8c0706820d541a983471252248c496896311622d8c56d88d71142259c6e48977188e24fc3bc85450c0225a40538d5e9b93258c4b6896b0b620b5c6e448a18b6213d45cf8dc8831b021408482d505a606347078a07143e253c6238e3d13ca1e8c2ca88a09c572bf46034e0f9c6a28444a68e371c7a335471548a196de301a0c6ca1905a60b3416a8085021222847078505031938de623894c9c1f)))) (q (q (ReplayFast.packedGroup 6 0x1de2062cd9b063a37ec0628ec105aa034c436881305a625642a68559140227bc2e485c703af13e4279831d04fa301c3c28e8f0b4e169436486b90ff6205453d884314b63abc49b8935108e21d417682ef03ae035c001882290270b54409486d8f3a0b4c4ac85630a9a15644ed8a0113de171c1dd8929125622c460e8e43110e2f4c5eb8bc6906701846d148138b7e28042a6824b85a62562069c2d50b56092c16982bd12b2264c06985bf10650936209803681a73b0416a82bd13260b4c4ac85ab063a09f45088dd9140217242e380d3124621cc70240d394223a74169895902be0c7460387851d1e1b3c36486b90c3228ac51e84c101a6169c53d824c8b2f17142e1831d04fa301c74785750b2e16641778a7b10f2296c49e8eae84973b0416a85ab06a2264c1698959049624a46ec8869140216fc76082d505a62564125892b183a0d1c4e2815f06a2264c3ce85ab1422376450085c7102621b439986cf0da222ee6d18e95063521b6260861890d7383c13e886d1b45219641f827d003e11f4289805d1ad2035c0b882f090271864260881314561b24399481381a631ec51e424b863a301c3c28e8f0d921ae451e824b14560d1c4e28351132616ac06988130b8e20ce6ec8a00849728442e18ed481a727bc70d85851c2e393c0af8e9e818b366c18e827d1bf63a740628ec105aa092c3d18937126a2d8c57e8875180e1e1474782ed05de1b3c07d8a7b102220cc41e82d3057a25642a68559140227bc06983198086375a125c2d505a625642b1854d0ab2276c50089ef03b713cc0ed8937126a2d8c57e852908160eea0edc24b09e60d443cf8bcb0e1a0c641dd805d1252076c45d40c59b360c7413e8dfb1d82031443287a3126e24d44348afd180e1e1435a86c90d720b5416982bd140228ac51e895913263a9c318815f011e006c6f08b2b00ae28441518595030e2b244f7486586820d4416a82d31402264c4ac8ea7011e006c159828b051a14f441bc411001903166fd8d9b1d820c7413e85f905aa0b4c15e895902be03143d18937126a2bf443a8c070f0a3a3c17682ef0d6a1b3c36486b903a203ec53d8811145628f441988570c62034c1df86ad09e61ac425b884702e2077c113872a81a72d8c27d80d101a6211c04181710a620f043f640c585aa0b4c4ac831d018a2194435824b15b624bc3cf8bcb180e1e1474787050e1a28f435a86c91daa38a450840c586a60d5416a82d312b20af418e827d018a27bc2798d99126e24d449c8b6315fa21d460e8c070f0a3a3c1dd85a70b4a1ae438687fb1032210c41b885d1c6a165476982a29c6b13cc02e8e349da709f40c481b703be1ce4178849b008614c26ccc4f304fa1e7c5e5870d0632015c02e80cb03b6006c20f83bb12522d8c4238531078236621ddcc071d1e204a18cce0f063a09f418c82a30312063c4098c07125222c44238513077618ba409c5a70b4a368a062c2d505a6256418e827d0a0a3b4c50884fb018a24dc49a8939108e2bf443a8c1d0c46301c3c28e8f0b2e166435a86c91daa20443fd8a2b0e1a215c4178ed70546018c00088129daf061c0db865f0e720fe426289da818b13ec3cf8bcb0e1a3b5c02b80c500ea14ac45c8afd180e3a3c76a4ed79c1e0c7413e8319054606240c78ed5180e24a44918847110618bc1e1857a9dab165c2cc8da29da7141416a82d312b2147402b806b00ce14641518187031e28ac70b83f307f6003401586351da624d457e87850d6a19fc32d4ed394561e7c5e58705147a1b947144ecf9246220c2bd4ecd90f224ba760c2d51485366e6cd89709c132b943b44d9b9b5e37ec7608e091b360b344e34d9b8b560b8c3e78ecd0a9615847678d9b1da30b344db4ecf8f221e546408223066e043c08985870c3a12ac2754ecd8f9e16ac1718ecc9b3716fc6cd4ecd8c361e443ca81131d97088c19b4e099c1228da764c7dd02be186a763c42f078a0ffa126ca5b1c1e0932704cec70aca152c7048ebb85a6252a704cebb1d8e155c2b287dd04fa0b4c4a88949031e3604279879112aa382431288449d8f1f747634827904e172a763c5ab0f221e5430b849115d13b067608e789d8b186c31084af09d53b066d78dfb14663b0451b4c15831e3052761c54b13f53b063ee8ebb144a063c6c08ebd189e24dc47286451d7f1adc5184ebd979628c275dc7dd0def2e4437b4eb98aae1de275bc5d90baa00da75acba51d672d245e5484590062112758cc1d0e653abe1a98b018e1e1e8237ac6f516013ab61ef8ba49d57057c2ac861a9d4f0b4c15e89591d4e264a754c3db08493a9e0af854d17093a9638387a09be7173430d431b84fa0c6c6f94ea387c21b2c6b14ea19bb225fa74fc5590b061864236846709d53a7616a82cd138939162aa8e16849b1c3c1268e449d373a3c74c88110b421b3c3c14e998b460c843c34e518516394274bc2510e753a4e4698c3109922042747c31f1d071b443c24c4196c622c46208dd69cf72fe43c14e4598421e8271ac0830a5538be2a88dd89c4b0f1c711c48b07fd3886727852097132e24603480f901e205270fc0cd05e1102620480449c17150c28c4dfb803a28e26b2c1711c412f5e03083db1b45221e2d285a71c86368a347c18f1c162e9a1f1c56711b5092e18e886510d62b6c497879f180e1e1438685a50b4e3a4a00ec01d1431) (q (ReplayFast.packedGroup 6 0x1e7a7b1c6251b513d862ae806c9ebf122c2384f5d843609ca7adc10f01d53d6610981f29eaf0f7c5b94f5582220ec242cc49d10b13d4e2db85fe9ea30c8c3c648cd87c20f644664f4f8fae3602791cf2305653d36338877c8baf0da42eb4f4b8fba3ae27a4c67115893d1e09980988e831d0430e4f458ac21dd2672cce508913c3678681ac9e87055c1d94f0d84863c327a0c3af07561d543f04f3f89f616fc2954f3d8e0a1ab279dc6011e732fe45cb4f378aae1f0c3bc4f358b7e1e8a799c4fb0b5a14aa798c7c50eed3cbe2ce8bd29e5b160c795c4bd0d553ca639085e50f6d047e08e811f0f453c9e3db87430f653c960478b409657023c2a68b2a9e4709040d64c9d84aa0c8c64e4f1d8f923c72790cb7911fd3c7e0ab86189e3b0da43d844d58936135278dc5950f0d3c6627a85950a1d2da656d8b689d0309547404f178b3a301a78ac7170fd53c4e0f783109e2314dc224480f901e004a787c85303251ffe2ce87fe9e1b08ec3564f0b83de1aca784c24507093c1e0f783750621364e2ca85bf1b262e5a782c5c7081614a2781c5ad17b938b62da8e2c97b713d45d085bf17b53c063ed8b269d0708ec0fa4bdf864a3a0a042c47f010914b65ef852c9dff03341854efd8b4a1e0a411c56510453bee2528ef98772116a6fac5b91be90206040852a9def1ad43c64ef58bce160a779c80912213bc61b18eef865a0c22776c23904e133761aa8cdc9dd71ef43d74ee988fa11fc5e94ee7820e040c5e34ee58aa214ea771c70d0b761e7a0ebc5c703ad3b861b187cb1dbf17443d94edd8fae1e5276dc1a906ca0ada76cc8f90f093b5e0f786ac8c7f2bf43c18ae1117e18fc2864ed5827a04dc1864ed380ea05040604ec98c4e18a43f64a6f8c4e18a45374ec18c3a1dcc30c4ebb829622bc5d04eb182960c8c3038bf90f193a9e1b187c50f653a8e1f083d914dd3a864048922951b13cc5ee8a8d173d3a7e25a85889d3b105c29f4e9582d20584306812f0f653a4609881649ca7150428e4bc183222f02721c6e50dc600aa714c027004a1c02705c4571c0b1e546f7c791065e0cc46f6c4930055378645f88b89ba713d46db4d9b81c216226ccc3c5083935a649488e50c85358e1858215062134ce09686188c5f188c31786429a5b1894383864318f72f645ebc8e311f92116312884518292d9628e8e4f12161622596c13102c12bb61b98308959321143214a6d822a00aa49ec62904fe211a466c18b14d922ee19288878daa1e1243cc62904fe22fa436c5410a3121ae3e28c9a8baf1f2c2eb48658266025a42cc12914b520ee3ed8dee8ca7194c32a849490671dac699482587ea382a411c15f0195206e29e84b9169d1a3e13280368c5f0f4c28c45cb8fa6170e37587908b2f1394310457589ea15f227cc04900d913de035851c877709ac3ae43198b9a3232128c05b12e1076e0b681ff03bd075e386840b16c90626758892a818b05bc0c9405b9b3637ec06281db0632016c0c485650aae152c18e82d31292252c12885c90b7e075a0dbcaed1245062616682d3036e0c7413e8189031e1b243c2892912462394434887315b619141778eaf164204943478a5a83130b3416981b7063a09f40c48929124622c44398adb05da0bbc75787a11642049438384f714b615d427a884702e2374c3174189859a0af416981b70b560c7413e8c070f0a3a3c2cb85a50b4e1ae43fd8a7b1022210c1dd85c90b8e13cc52d8eaf126e24d4423887505da0bbc0c48822877720940698ea1136d06de41281b713d10c6e07d83be836f204c4df405b8632076c18e827d0bf21e7402d85650aae152c169894904a20eec70789291256248c4588869183a21cc56d88871c8606dc41d86cf106509462e38eba80b7076c3ce83190bf2016c27c89291256248c4728869183a2b6c128818f0d920c6c7518e430e66358c53d8b2d07be22a42684251863a13e4494886912462b6c439892b183a24b4169834706a617e441281b70d9e1b4435c82510b96170c7078da310b2018474880cf1035172e2fc84f9125224ac60e892310e62b6c0db86d10d9e21a4169879d0b5621942e385cb117521961a3882501a634b46ec89b684a316ac2ca8ec904a106de18e886911621e743998b2d1c1e221c2e584f510ca327472181b7063629ea432c47d0a19172e1aa83530ffa2334410827d063a21a43ce88871c1e22c42e584f3108e21ac23e88650a2637b4316805d0fe921ae18e88871c8621aa432c02110c913e618e87850d9216ac18e8c070f0a165435c80d304a30d1c4de8d2d138226e40dcc6310eda394c2c1405b8632076c3ce831d04fa06e40c786c90f0a3274494892b124609444728869183a2b6c3228d6305461ccc596847d1c1e29ec02d8ba683730d1c169879d0b560c7413e882509f221b4494892b10d2307428e8057054606dc64e87390d7213040dc87dd0c2d21b61a384f90b560c743c286b91d9206e61a389bd1a5a06e44e0482581a6251227cc0d313690c6618c84f890271f7462343198aca20920edc31d04fa204c2b285570a96158441281db0f4624dc49a8b6315fa21d460387851d1e0bbc36780fb0ff6210c16989491296165418c41db85a625244a581db128d209616989569047035c0018824831321a40c48171054614244234813859a1de43ee89be89f30b344e180d38fba) (ReplayFast.packedGroup 6 0x1ec21c5c59d21ae1e1c2db838b0722304c59e50d78b3a16dc491892d15b6235c59e838d0c01435601a8033005603b423690d304ea1be411250d38eaa1d1c1124ded9582377408a8deca1a316142c180e108ce00aa867c7db18cd43362a2853899cf0cbc67350cb8cea156c3bd42dd85ba2514163894085bb0b74165897e965b18845968616a193156c3378c3c9b8316341ef8dc1179d431e10a81f682ab05541bd808b027d431638e8036a187005c22441ed83da00da860c5ef0f6d42fe0d3867ea17b1bd43cb50bb8bba00da85cc7530c3542de1958329005542d63cb90b3866242c6197802aa15f1e543c883310de9346e0198d1aa15b176c01b50ab8f762eba854c35d0561429e0f28308a14b1ec43d9823f214712f401b50a1860a41d284fc71b006d093e0338fe2845f093c11787369f4718947d1509d843e068284dc5e7006d42663d88f8d0571425e2498520a12b291c1a489c2a1271f646334b998ee2246c46b891115b6244c57e85b709e616745dc8ce30c022e646be87a3023e08c472a50918b3a2e6a847c6330019423653486aca11714e429f8551012d4226015908788c6160a3a0c73f0e8142162d58be2a10712dc2c150818092025a83fc009000e100c01481a0a0fb1474290855507fd41ee35886ab047e07ca83bc6ab20ee1aba83cc7171a6e1abc3d890778c7241d611e81f2a0e71f446c050718fb63d32837c4b3079611c2836c00b08d607d2835c467005641a606d8584a0cf024c15c5065832e34f2831c28f001941860048098a05704cc815505f827a31b282ec3df0849416e3128ba90d7e2e6c38986450986041c10487fb14f6232452d85bd0b8a16a282cc4130a71400e3399002a0af04f481e5055862e3c6a62dc37b18b5414e38e87aea0a319cc3b0504f86da315a779c4f305063bca826c92911622f4a73dc75f0eb2130435a8e7b0bfd412e308815d19d21d72824c1d10d25411e2a78e3ca08b305c5b78fb0a087152c29c504197fa2e6a81fc4b9166d40f62e78036a0773ec481ccb6f1cf940de56d88830f461e7c2bd8231094a116281ac4f320673a843c15031934a063c4b0502f85760b344af502d93561b244d2502b809e03aa803c7b3200e1eba814c6c9172e26f2813c9d518370f7c60d5025937e408e167895299ab33544f28595140d40862c1901f89561224276501d8676160a457c14b115e2e7a80dc1a90561406608a833ea02f04ec7c6501586f2403a809c5e920231c843d7500f8e461ec2806c2450e51402e35a86ab1a15402611b81cca00f04e455c5005802a073a801c01503993e3612180369f07025429d4d6f99aa1e0a696c2cd12e122163b18884978313cc6b7435b86460d6a02dc1b500b5248635b8d2c84a31e6c12846c38d862f02393c28d12411c9639280350e4d0d6e193835a9c6b017c71a405b8f36016a00ec79b0039245e1e4891692671dac4994d838c4a3e0a6b8c3bd1ae10f0e1e18d829a6b12f469a4f818c723e02576c28915d935961008d649b5b18cc6d645fd847617f27acc64d1f1905d60ba8f5890cb013c4325001889a12b42284fff987226027a3c04f1e8d3ff64888adb17753fee0498f229ff33e4449d4ff7851e1db27fac7d10f213fce74c8da29fe316c42c885fe9fdf0a241b982b09fdb001c036485994f621627f5c28916bd3fa63e28c469fcf13cc61c4fe5879620ca7f1c55d0a393b661898ed89fc3069c158480d802601744064fdf8e2e1f247eec3630f613f6e57e8baa99b316743648cd90a193f661ef859d14b13f5e1b482b0910f189435b8bc4863f0c7c4434fd5801201b27e9c4f310110d361a687a29fa316343004fcf8d9a20427e6c1cf039a05cc0d04fcb8b622d9a7e4c6db0f21245e1f989169f8f001c0754fc58f463f0e093852a980b301445c4fc18b4e1e1a7dfc5a507b614321dbc24f076d35ee1598d7b056d3ef62798b729f7715ec3c184530d6a1aaa7dcc63f07c912a6102873a815b12a4056414796c22b6c0a34fb7926e24d44588afd0a1a2dde3c183d316ed3ed65cb8fb396863c627d8c3170f09127624e84a90e653ebe23785829f5b0f3420b4fab809e16127d4c3cd08393e9e3b88a9f0c8d3e96074830e9f471afc3224fa18ed60aca52cc6c914b13e7e2ce8c378d7230da7cec5950f053e6e401892b14c13e662ce8c0e9f2f0f242014f9581d216227c9c4cf07be1ccc5eb86429f23235c5f14f8f87920ffa7c6c3c91ecd35de27d8d771e693e2e028876c9f132b6c58b4f8781960324024809e9b33113c6cc84509f0b09b43ac4f838d6e1a42711ca551c453c8e79182b49f0307c43584b018b6e1e7c29484a7081908a61148b0086431e0c3c386cf064220427bfc0e1022d3df600b844a9b17178c281c0e50b0914062808502902f22f42bd85750f461294091803d01ee08c440b882114b6210c3fa8ba701aa0a1445f457f8afe15ec09180fb1b152ebe3ca879106622ca243dc4e70aaa185a261c6d3175d0d6e18e832506b621ec40840ff899217fc30084c301fe29f27bdc5eb1ef30db43d94f7786d61ec27bac6330c6a00327b9c4e70fbe18827b8c02311e61b5a74fce9f0b09166e0308f7116aa2f1a266c4cd0b363d4a7b8c1490b3e18027b7c11500d90ede1298a7c808b0edc0224f6d93120b0450f4f6b8a423da6623806c9ecf124c1ff4f658b7e))) (q (ReplayFast.packedGroup 6 0x46641fe519f8ee228f28cec6430f06457e8af89e6a3371fbc019833b000e002c2019199804e465e0758588a32b1e5c1cd8790a3270cec2c44bcd8b5646323f7c28f15421fbc00583d3179a19bc1ff848b14ca464a8c2d195116623948c251938b0616ac7c08e9f05f21e5c8c95195926e1e8a8bfc8e522fe28928c9c6710682464651c87a3126e463e4728a25146e45fe45991778c8e2cec0c78972979b45dc74f82f90f2e1fbc1a083d322fe2f342d584b51f02463658d8a9e979b1fbc74f82f901c20c14005858308be0ffc339802b051e462c1358bcd0449462e6ae8a34a3132b6c8c3d1470f452a7e5258a4d0ee22a7c69351858c8e28928c1c8b3144a3e9c51a517f9d3e0384019800b0bca299422f84b309560ffc21e84410a7245fc8c0c7c70c2d45fe1b9836302ca14747c38e4ea2ef1fbc00591770cde198c2005177a2ae45da8bec59d0a1945ee35d87a0a2f32c8c8ad51778fde002c1e9833b080219cc8bb4b1b9636456a8bbcf810b12160c17c85ab0bca0d043cb8a371b4a45d63d1893711ca2c8c3b88a3d167628aa86aca19146a27a45ccc9fb07170e2c5cc47ef851e2a8474f82f90f2e43541e987ef0b5612d47c09145946e450e4598d0b146628e48b78ebc8fdf0a3c8a187ef1d3e0be407083050016001c2c1845f09660ffc01590cd087a110433a851d179a45128b9ca39228f28642db89faa28b00d4019822504ea0e741ae8f8700d91fbe8a190d50016001c3f786690cd60ff48a2801b004e173c8a387930f223a440388773019645c64df897105b2254a8a3c5ab146e0d045198a390f4624ec46b8a1913d236cc2ce8be29a1f06c40c247efa286435400583d308060cec2008027091e10f4220842f0fde451a490ca33144a26fc4b88921146122ce6278a248fdf173c2ef8f810b120be42d580071fee188c3cb8d0f116629145018a3f145a27c44ad86b70fdd343e8b88d0f00e2031a8b8c35d0fce1de2459cd0b068222cc8ae87a322df24dc8b6c8e522d7190c512515da2ba28127cfcf9f1485450e8a191578c6a3fda7fed157148a29345248a03147e28847fe8770a2af45548ab8f9f0ee2244c4888ae115b6457459e8a18a2bb288c79789f29f3f28f44f78f9f143d455e4f68a43143a16745b951479f021c9425f51458caa18d41478035001630a42c1858508be0c141fe81850cda06c28a1d0d500163a7c8b6845f0b0212ac1ff843d228a185c30c83a12285451686a91571d3e0c1417c916d09661604005845f07fe0384015843d0a7211b43cb828f06820f4c33c8195044a099c0df8a35030a451c685916f0ee2342c489916b11c6349c317915d228945be52389ff143a16dc8b4516d9d3e0be43cb90d507a63e042c185ab22b20d042d58d0b22d228d43b8916b922624444718adb1d7a349a8b4ca47147628a431287a316932d24321516791c2200c56d89190ee228f47528a4aa2af43541e9833b22ad45963cb8791065a1fa28a9d15322c7167450c515d8b6e285a8abcf810b0616242ef85cf060a0be43cb85ab22b20a3c5e685ab22ae0a3c8ae916182fe1db28aecd0b051e0d040c28623116645748a2864317a6457e2ce8a16a2bb200c48c915b8ee228d28acca45149a28fc75a8a2ca2af279c4f989eb1d6a27b2459c8ad11662b6c40187a31a4d454e5b98c37147945164fc89ff174a27f286ac28f154217948a9914506c60a3c0038e9f060a0be407085830eda117c25b81791f1e1ebc33a90d4a2ab27dc4f089ff1f3e27f28a9d15308be42d28a9c58705f21e5a8a2c28f228a18d432a91531d3e0fe41fd830505f2038433f8185005606fc1125153a28a195431a85e506e60a3c01a91530cda06c40c283050b09454e00583fd0916160a8a2d14522a317948a7c583096e1eba8a6c9130ee2452e4c982bf12b1452652f8783136a16744dd51458bca160c1b187eb06e60a3c005845f08da0cec1ff85550eda28d48a2914785a2271a8a2cd0b228a200c31782d1137945164958a5f058225fa8a1c45f051e001c2c2830505f203843cb87e30cd219d43b6817921a945062f18036a27f04e40998310a27b04cc027809ea2771adc3128ac8a27328dc2ca8a0aa26f009c014833ca26b032c681801aa2670c744d851318a7a14ec25c8fac8b2f1f7c2cb512f891e1882896c26122570d941d951299d3e312c2c451279d3e16246258520a24b1d743ab82330422199c1375123806200cc394461f89ce187a890c2871011447e0cb8aba901f05240a5880e9ad7033c6b5511d8d72327288dce67001931ee60a86b718f5446618e891f222f3b34177511581ce00da889c08f056d44461e48518a21f0c7466b510d8a864162885c1630765442600c81c6a20f06a415c510586f600da881c08f1bb6440658f90ff83520ada059c5210166146287ec60b0a3143ee01b841521b543e623786aaa1ef18842ea84eaa1eb0d7418550f389d61882878c4bd027a2aba877c0930a7d43b613381f69c4f0d9c71350eb90a62052874c46f20f541268248308a18b044c0b044d58e3e4312213c42709aa10aa873c1cd0396086413950e58e421eda871c02b07f61462870cafd1979437e2ac851ca1bb1fac3d750db963e14fa86cc3730f6d41ae2e9906aa1af098c3ad4ee98d5e1aac0c181f29d533ba47544c1386da1ec2296c4f30a5a1dc21c8cc6b218a) (q (ReplayFast.packedGroup 6 0xda154c2a90cde460e71285828553417c1a083d305522a7c8ec8a3485530d941e98ddb240e10f428b867d003209b41a08a350ee2244c43a9183030e071c01b82af055214fc20a800d00aa269c51b80cd2369481e29d8539006e024c20a800c9f37471482f8341070648042d592071f35483e2ab920a9f370f4c8ac88b31f354836049800ca40f0e5c82f91c50706091411b9201006a481c304920ba25248268dc851c8c131824305875ca40f47cc2fa875d0fca48165609203a37244a2900c03523ff312c2c151fd887a19da8fdc91912561dc47d889c4a3f347cc3ae87730fc947168948135238a17943d687ab0ba247cc01b83d3046e0dac3ae91f7946e28944df8d0b1166190c401892b23eb3ec44d351f38872123c27451c5872e44a409a91b90b06122c1e391c4a3db1d5433987c9033e47ae19c8224a3ab16248c9c0e900190e5e1cb8bcd867607dc2c48a8f81d20c0c8f547d594a20e864c982bb13890e5e19d90c723aa0f4c1d08bcd23260e0c01b85830b5612f41cb8ff506822a3a1cbc7d523da0e5c3cc51938676431c8f94bcd8676431c1a083d323ea464c48780370b06173c5e68675233147d619d91f394ca00da8f8ca2f13e629044ef8a4d148e288c3128fd8a3df27bc5158a3d1492424450f4399873218828f6c7d50eb90e8619d8589074200c45f991e99eb61e5a547c8b3170e1e8c49b88e516461dc45158a3d151e290a5c3ca4b170e473e5178a41174a291a1d0c33b03ee16242c185ab06820f4c1d091e9239d46e602591b8a3d700341e4876ca3d30dac2f08a3711660f4c6858bf323d20f2400651e98eda09e44df8a250c862b2440191a312563ec28f2c8b31f3e1dc448988e323c93e7e4f78a49140213cc7cf43a18062243c220843d046e091401a91d50fde1d743d586730cde462c1b291bf074217d429e91e7809e21948dc80caa3cb2bf48f18d0b2339478e5168a3f151e29128f0cd0b0f0934ae29e85f494af29344e48d2b23ae295c7d851d994d6461a8e0d1c1038d475e6938a4c921f10042028009121d475621c848f080945d6247875c8fdf10bc1e2840083ef07dc82f80370fde47548ec9174a3ab18d432a91d4a2eb1fbc0fb905f006e0dd489482f90f2e312c2c185ab06be0d041e99175169322cc8c886711f3628b45268a3f148a1e8c35b8b489f37342c7cd87a3126e24d44728afd0c861e148ddc32313793e6e5178a4713923e6c69351758fde44a417c879703ee312c2c1905f006e0dbc1ba835f068228d48ba89c7058e26528bac3d3146a16ac8ba8b5b8582265a3f7c1f716b6417c01b8237047a09148eb86350caa1ab48dd8c4b22521fbc066810f02161e5c8f0855f0ee60ed481251e1966e00dc11e8635030a09e41a08ffca3bf057401551bb800e46ec89451cd9a16473451651dd9a1619248edc785063a26928ebd1d723b318e48e351d780622d6c0058007225203ac8dc8027238b46dc1ff4b5b83ee002c5ad91c50c6a195455191d5006e039c09e85871896119c0f883fd0d5a199439551d5851e09048e9c1eb030947461bb8036a38b2d6c0fb800b06820f4c19d84011f02160c09e803706ea471433791cb0b56473e4598a39144a1e8c49b88e50c86342c8e6ca3f0d6e29128e2c13d006e0dbc1ba835f2389472e3cb82f90b1147162d58341146a0bac4e482c7132d465e6ad8a349cef248451c4c6f92f60b6c4e44b5b8016001c5ad864b08060cec0138e770b052d6e0fb9197088210f41e991c50caa19b4334866516b6312c8e38037027a471c63751c99bf6356c4d651c7848a08f43564b5b8fde160c09e90f1006e2cdc355823d030a09e41458589019a043c085879716b6454e51c8d5b12ee016c4d64b5b827a0d042e885e11f0e28dc8a9914d234621d45ad51c58016100c19d80270fdd470e18b8cd6a383061c8c151bf8fbe1d728cbc00b07fa009c24587ef8fde431e09e81350b0d1fbe003919683ef1fbc0fb90c7087a00cc0038e9f237714748dcc10d01d5431e3f790c7237646e28dec667233146ee01980351cbe0e1a876c28b0cfe42fc0c290ed038d46e601987ef0016001c1ff802701d63a7a8c2cdfb136240c48c250c783ee1fbc01980070bca160c74f845f096e0334075810d021e1e5c86391b7887a14728cdca2d233629128dac27d16b5466e5d28a3ea18f002c1ff86350a3a431c3b987aea18f0d043b682791ffb28dc8ad891310ea2d6c4d341f78fde00d4019800b06820f4c8cd86350caa07dc22f84b308da12dc25584b503a60ff421e84410cda199486383830a7239247fe91b38c2e0e8430c50c78a72431c30b87cb06fa46be145876ca35339e44b850c7800e46a43cb8ad306fa0a2c8638185055e46bc8d8c0c70192044403851af9aba46b64e282cf12b146ae4e182cf12ad46a600391a7013e28dc2c28cc7018e454c4f484f314020b044c2515593da13cc4ff51539f3e45543b8891315c246a48a989e8a35327b45858956a34f0da486e41f7a336195431a87ef0066002c0038a6503ee074c01380eb0b0e173c8d2c66b233337ec4d341f78fde466c019803514ca0e1c1c186550c6a0d041e991990b06177c2e784bd0d5607dc33683f71c923ff67fe8dfb2347267c279899c83ef0a2c00583fd217e07da8d0c43d085e14e20fbc185005207da8ccc0330fde466c00580070cca) (ReplayFast.packedGroup 6 0x2652937c43d0872185a934c7711226238c51b9269146140c64d289a920621894323526d8b0e18640968d48a4d726941a389bca4d32cec512526793520d1c4e0526584ca1d72931ccab076146062e89180a4c340748fdc583072e00cc625519f91ca2c8c59d919ea29b162401392089c3728ac4f389f922be3ef26a3c6bf1676200c48c91fb0ee226b2691ca371a46386c43b892918b2269c18e8d471a9a263a691cd231c372c8c3b88e1a9a4721dc8da914d134a26a44718d229a8f0c7448f8ba91a8e0d0c4de525fa43e1e1c5cd8c76a4bb28cc3838a30a4b71ce451952598b9e12fa92bc37106de00da8ecd1d921994956331866f07fd494e11e823704492a461ba8a90a4a307a4358524f8cce19cc1ff524d8ed618e49114b398bca1c8459c524b8bc214e2924c6ad0d6211b439552479f020032922c98f0d722642921d20114093b3618e8ecca4831f44379523f939627945f189eca47b28c491dc7830d7228ca91ccbd313f548de3b89214a46b301c51b424b849625da919ca33180e303c4d45231848a1eba917d2151bf626748d18b72a45b0614006522b933a09444f95229980e269a913c4bf006d48963df86f29d9b301c76682eca447015400652219aba34344e2521f934a2c244de520997e603aa120d20916f6473412052099456292452c8a429f2f1f4464d4bcd91d2200c57289190ee227bc5e98a00855327c45018fbd149109064718afd0f06478a0fbc1f7055209045e6864b238e3e5c1f9905f21e3465490c42f79c820cbc19882f70056122c3584f9785522f3432591c7048207dc904813d22ba3e5c851c3ed00193e5e904813d04820aa45e6864b238e483c8514bcd979a417c12092091f2e457415481f71c46389487890c69f2f48242d58bcd04820aa40fb8341048a0d7c1ba823d06de471c7cb90c70ed603a42338e25061e10f412783130a3a01a4015832f074219bc51b8a390f4624d457e878524361b2490ec98d057626f290dc9910576270a1d0c2dd0741486654b800ca41307dc1548241236f2a5c1cc4bcd979a0902851d0a3218f1abc18285889f2f091452a800c84830aa4120864b238e07dc7cb813d1a6a00da83bc13d006d3e5e15482410c96471c6368d5799f600da5add20f1aae0ff21cccfaf0019090612081f705523e5c82f839716b6002401b8e9f097a46e48db839896b707dc1548f9720be2d6c711c3eb00192d6e712858901d6009c0128f8f20f52b1e53380368733388c83b83fe872f160c2c28e25237246da120c1f705523e5c82f83d3006a091411e8237238e0e5c52a8e230c461dac233800d087a11042178439049e14748dc804900d21614563802b0b56431c2fa82410cea067c112837f165a1f3c904437f8fba0e62120c2410a390b2e15a837e848308dc1208245068248641bf91bf0cf2071c0c38a35059624dc3d18b5a85972394323898b0596254290cc04904820ad2863c24f046e08f41bc836b0f561e449048187033e19d416e8a2b0c8e238c8a64f978676431c1cb80370b0634d425e8f9720ef00a483b4d57805241ea1cbc2451aae41da154c3970551485e1f991c5a32644a28cac00d22bb00dc25a8f94963745745264387952e0e1c2c142a996364654154510f935a28f4524910f14852a3e033851c855347141548a8f2427198c8eec66b223345a451c50578f0e16744f58cd713d9342e13e911899e314fc29c855310c92a3e8e28d0b055207dc1a08a8f0b5633c433391969a172c6c1b291c5055207dc6858a8f20ae4692547c64b151d44ce27884be9a1747141a08d0b0b56484c678ca350ee244cc4888a3f149a33c452251338ee247744888adb0f4644ca90ac9ad1496016c4bb521385522c6c8e28d0b0cce46cc1b2903d233147768ee8770a41f122c1e383fca41726c4520910f148d48260348339044a00aa58dc2a91636481e33591a8a40b26bc1288a4ca40309444cf51dd9226244457e8adb0f0a1e8c8e74b1ba3ba16ac8e28341163628e28eed1b3238a48041c151cf94821ae452351c59a160aa432585e5189607dc3b6858900a6316c14951c1a346267c5ee8942a36700cc62590c6920b09f4482516984a2269a8b3cdfb13613e6e01a837c9a170aa432581f7151f1db42c2858300a60e1a154c2a9072f07dc5479128870f0f1c00642a9872e417c154879722521e448dc810f07361474075843d001232041ff42a9872e417c0fb8341238a3e6c1548d0b070e48048d9920f07a616ac8e6916922ce45643d1893515fa24dc47291dd053e47828b3d167239d46ce82f8d0b070e00d42fa920520be342c1c3823704820f4c33b8441238219e2685cd0b0b5645be1e991449a17342c7a591fd20be352462584ab2365342e1b2905f06820f4c4599207146e342c51c916f230d481e903843d0a8a19da8ebc5b71d693526904858685533e6c8e2839720be0aa43ef91d7070e091411b92010eba182421c848f07fe14748dc8d48a3af0aa47cd905f06ca40f41cb8f9b05523d2c1b287df238a417c1a083d310f619f41368a350ee2244c48888e315b6475c3d087050eba137c01b42a99f3647141cb905f07a60aa41c38035048a090411b920123e617d43ae87db241610f42a38019238219f2905d05f24154616024800c85533e6c8e2839703ee0d041e982a90b5646343389184a4231f6c3bc51d98bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x4706201833b004e160c2c4928b185a40ac2d5929d019a17942f080370e461abc941879715a607441898165018647044c989c5058a25628e0c77112222d844898875131a470417882831319453693082f30cee10f493e8403067645325c3cb870d77497435d51dfa2c627a2695c0eb03da12f42c345fd8bfa34ac2e991830b0a10f421c8d329a570bcc8ef85fd1a5607dc92685cf0cee19e451a8037087a110421c92ad0ed616ac80d92a7a54e1dc2956c03725520cec01b92a908ce147495582430472071c956802b032a0034026876ca55b044408a862107561f8a955d2a908ce4a1c35681e3251d4aa6355823f0d6149362c183970675407616082d7128134ae2e891830b06161421e84390676186409683968bfb477c17981f70cee10f4217901d0b5617f451a929d07ea34ac0198031027604c409b872b2556003492692a90ed61dc415992a6a55328d451b87e10b561ab410a821107624aa2926c031005607cc034924d0d594aae31c86ad03021db2954c7711226244457e8adb147226fc73e902d14bd34ae17991df0cee10f4217901d0bfa4a7469585f508da4a86945851c9a570bcc8ef8d2b0cee40742fe8a350fc24a82953c91115b628e4952c9a71a3a2632951cadb0f3e28e2950c43d085e4a741fa844103ee14742ef803725464a8412d81e30d5a090c9498195038d4a86015806b022a01a408892a0a54718e494952a1806e0034950828b210214f2950d28d001a4a1c11c83b105b94a76201833b004e00a42c48e59205634a4003853d1a3217d459cc6af006a07ca317d295006d17f617991df1a5619dc21e901d085e10e459c84410bfa28d41fa85e70a3a4a740158b7b03ee238c01b872304b6078c94a824703524a7c950862f05822652950c2c1131518be364862ea53f0b044c8529d80d24a6e01b872320ff4a1c00645fd8bce100c19d80270052162469480370e461abc2fe823320fe071a94cca0313e22c2c4ad529780621cac8c052958e46078c356528984ce06540be81c6a4ef1b2448f501d8b0a0bcc33b843d203a110428e839724eb04cc09680c91c9d49c680d8036a3b7247c4d4519ba39a1dc448988e315fa466c32191daa49f1edc8fecf730b0509068e683d3067609042c151df85e6477c8fe91c8a3f709841d651df88060cec013858324ea1622120c8b30ba23e7c12087711226238c8f1864322bd472693e91fa9ee712dc6254ee98ba640f2695c2f30cf1345e8fd91290a3a179c8dc42f385e6345c92787970de2320268bd2770cfa10bc21e81f705e62efc7e486f10f2e1d0c3e98d1707ea14749459289022a0cdc2368de5042a42343b592930bea00c409d81ad0572472268bc4030676009c01485830b1239647748d29009e00d469542f39a2e0bcc93b91df1cb2119c712924f087a46640ab8f72a3bf0bcc93b81f723be493c33980270052122c8c185890b560334694804f000e33ac83d86af1f42074462c9271135a29244c98a4b06a2347418e845505d949c662c87711226244443a8adb252a1e8c9389281134d4a564d88a4d25030c7417851dfa4ee33ac93b867d087210bc21e8d1705e64a041fa83970a3a4a2c2369287252617d43ef8f730776477a949d1850a794a1e31c81ed0d594a06201833b004e00a42c185890d561abc694804f0c7207cc29e803504ca46fc2fa51f98c72079c3584d1785e649dc68b924f0ce6009c014848b0802460c2c4928b1cb234a40038ceb0d5e07cc28e803504c618248fc518181b603948c04d1785e619f4220843d1a2e396419d851d2502174c94d52818b0a0434025902b025a03240364d17a4ee33ac93b867d1a2e110421e81f725020fd428e928b08da4a4c31c86a9250e00dc0d7802b04be091a940c4030676009c2c4928b2056031c9104d1785e649dc33e842f087a07dc68b83f50a3a24249469281252a1c143a192990ba64a5a94dcdfb1aba26b294cd26f252f28d43b8891115b64a6494b89a6a53327244db8bb913754a5e60b8a38a52b4a242e99198a50349dc33e843d085e0bcc484928d03ee345c28e928b08da0fd421c83970bea427c94983390c721aa4940819f0056434c1128621165a097c0578d7aa5271ab40f6928f2523078c01b528fa50a00aa8c0d18100554a3629e876d012629ca945c58324f6162268bc4030676009c01485830b1204dc616902b19d61abc2fe82b885e749dc38b81f714ce0bcc21c8d170f921ed43ae85e70d1d4a262c28a4f009646066f2800c9a2f0bcc21e81f724ee1c5c3d891810ed6345c356833b030214748f6c04d001946060fb92771e4e179c179867323da10f421c9181085e492c220876d0c724a1c7488f8724414a1e01384030a3a4a16034800ca3db24240fb92771e4e179c38b87b105e610f4533876d0c724a0494183f50a3a00ac8dc85890d5247b2941c33b006e1abc2c4823b20560ae2940c02708061474034927e85e707dc93b87171c4a0ffc35586af0b12009c014876b03a217f4066902b20f20ae43e48a350ee2244c43a8c59134e0bc4179831d138e0d0c4ca527f856200340d58036a4f30d444c15277a4c249e421e927d08060cec93b527da252147493dc137237149e69308e2507fe49de2c4802724eb2fcc69446bb8d761e7a933ca350ee2244c48888e315b61e8c933926b167628da939ca37167628c2938c9af06a2) (q (ReplayFast.packedGroup 6 0x49744c6877112222b6c53189a68c1304ec099858685430a844f942158066312c72c41ed96363e7a0bec0c305e6195432581f702fa199c0f683fb1e5a1f94304909f0d5a4a1c69f858523321f7c10a46098fca0bcc32581ed1e5a030c0be8655224a47cc30447e585e607b41fd80c302fa199c5ad91988c13427c3f28f1e842b18241dd821504d618441d8460983e64a3c13286090a394496796909f224934fe72592911a7d449679692870d5a00dc00692ab0466078c28e86091a7e442606f85849e3f44943564b5b8ba616148c0812d0e861d1430e41ed85e605f4332864b241e2d6c35586b10e3239640f6417d81863c7c94482f30caa192c0fb91090cfe34ac1fd8f2d0faa46840be87e123f600da0becf2d0faa46840be85850eda48bc3b68f2d05264a1c01b8239258600ac0ae83aa82fb3cb48dc851d0ab21db400c8053052605f494380370472071a94bc31d134d4686796803123424a5c39587e10b0a1ab43b68131030207cc13383b0a58b151c27b522f809a00dc28e860d245d437e03590de9e5b11b479652c383c64b0612e8224a2a707b4846510981860bcc8a98f1fa512030c17986550c9607dc78f867f1a564af41fd91090fc23d041d6826104ce00ac40f8151257f3a7c01b51098cfe45348d09109001a0a2c85f81ed03093cae2368f2a9cff39fc3b6499f934616dc4cf52bd946a4aee16889bea56f26fc1a389a6a45f4aa42c081170056078c12d82249e3f4a2406182f307a610f421783f90cda4ad49159205242a242478f8dfb13461674946922e9e3f19b41fc922b087210f432581f71e3e4adc2d585cd0b9e490c3b884f312222d842958075056e00dc0d58f0ca56f10e421e8f1f07ee1954937861902ba0ea4015822503c6355a95acd5d24294a9e10d833ca5134a2406182f30c964ad469583fb256e28d42d592a6a573006413081c6a56f160c2c2846d252e3bd2695d20f07fa2d6c35586b12552009c0038d2b00661caa95ac0c325120bcc8a9c66d22a54a6e0878c2ca5130bcc3258e18a45b0b544b05109806e06a476d8261010e44228d0d14d0ba64a5c2c2514d88da173c2c1508d8d5a3e349164f1f8ba63c7a58dc77112262b8458d877112262b847fe891115b6461c16d834712c13ff64da89c713763cbc4db4f6d9f1a0ada77ac10f23413a6e2c285890bca312a708c2ed0246035a061c2f3018648943258d4d8eda24243ea4b5393f62f744a94b1d85ae254a103c739040e1cca1a7c2f105de08b40ef416b933e4ac460340c3869e179c2c280e5001a036c77a848b005607dc1798b1d1a9a46043538133025a033434186550c960f4c3b687b31212030c1fc867f02d61f2c3ea416b84f205ac0fe87eb2512099c0078225062628dc51a8a330ee2244c48c8afd10ea226c5a982f105de08b40ef88571d363db2061d20f00e210f4220866d0186092a6a6c5e7006647fa58ec5e700663bd42c2848b18961c5c8c0434f85e6192c0fb914d07f60d3c2e88585163a299c94d803701be4a540154b1d8ba2493a483c31d0646266244bc7170f690d3e7fe914d1a9a299c17983f907f6195432581f707a615cc3b68279211a1fac95a85e10f4e4a1c35586ad0b02074433f8907001a00e40268037163a147494a82330ade00ac0798159038e045c0078313146628dc70889ad13b6287c4c984cf0856225c57e8875069d38463b8891312322bf443a889b131a0d3c5a9c99b16a6268a1a7ce8f0f0a1e1c17882ed090e0d3c3fd8e10a56b299c95a508d8f664acc3d84ffd85e6192c3338e19232d3536179914d07f207dc89491b90a3a4adc6a6481f821e207a6a6d1b9019a192c3b6924f185a014c2f0810f021615bc6a68e7f227a19fc06081c50755353613c89091ffa28d43b8891315fa21d451b898d134e423418e8cd71a994ade179914d07f244a48dc851d0c9607dc92785e10ade199c00d91b90eda30b4029810b1cfe4abe89e80c0a53b03ac013810b07fa10f421c8618a29b45342e882f30c96160c2c2920f087a10e430c810b2341470650c8f2f13d13d5608a8f548c5f4a1c725862f00554536179864b229a299c94e83f70cda110421e91c10eda4abc3f58909256e1e9c943800d009a00dc028929500564ae4125cd5b04954ae60ac80c2a56f299c0fb92b5a55a1eda957c1f70f624abc959c72315254ac64fb859d13c14abe53381f70f6a4ab63918036a53b483c93ed2a9006d470632586650e2e4a1c5ad514d85e645340fb83d323823e7c93e924f0bca312c2c48c2d00a6009c1fe866d001a4a0e1458d5aa4fb0bcc93ac64b0ed949366258f730bca1ed28e0c2f30c96199490783fd0b12009c8d0cc2d0ed945362f085832342483a846c9c306862642699c8b3131a17f614188be85e717f4179908d0066396462584671c4a1e5c574843d08721e448a687e90ba634cc2c2514da11a396419d8e25087a147422085e724ea1612846c5fd05e607dc8a691c1249a1e5c3c883971e9e182c2e7851d251604542338e250056110410d821f042a19e484692619f1a071a926d14d238217f417981f70806100419d8027087a11042c18589251619e4616902b0b9e1e447a792710c26030c1d051c1a29a17f417981f70cee10f4220842f23821e5c1fa851d0f220e5c72491b9022a1fa419b8e9f0f4e0854846d287211a1dac8c282b30fa9) (ReplayFast.packedGroup 6 0x165e344858905fe36940708e59051e0f4c194802b07ea0c4c2d580070eda05fc2cb92eb0bbe00dc13282470e0a1e7c49a8afd23de49fc6ad52eb91662f3470d91a125c21dc45da8a3c8b2f0c4c2d585cf0b2e0e8c8df927f0e0a28dc975879f176a24dc5bc8a2aa3cb3bc405b92f3051e4bdc0fb918325ea19cc0f283090652462a778d2f70cee10bc05b92f303ee3bc434485891cb203848f292ff0f2d2b7692e8adca5ff02dc0fb92f725e610bc77886890b12038433b8e5923ca0cb433c828f22ca173c97e51e58b560a3c1e991591a4e4784189830903ca07ac015803707ea177c2e791e49a4f24a449188e515b6349c97dd25d0f3d3bc614792f503ca0c2410d8679032a19dc220876d02fe071a217d2f325ee02dc0fb8e9b01ce10bc77886731c4a299401b871f03d6069413182469de310bc05b92f325ee07dc33e84391de22efc74d80e1051e2a4c38f81eb0612499419f825f22c2091a932c71f0f924992778c1f7249d10be05b8e9b01ce4bcc14792f703ee19e433b843d088210bc925924f0bca00dc0f592fb1de24bf693887d4a5f73a6c073924f0bca00dc0d280e104820fd4015819504b6071a97cca3d14922ed451552f7816e192c7fb92f2a383177c2e791c0a5eb160c2c2848b01c200aa979d1c5016d4bc634491d4a5df2a143b652ed865e1e5a975ca3d0582263a587cbcb0e0e2c3a974c1e503094b9e92e8bfc981b1ae46068cd6a5cb0c8c4df52e38376091a970c18f12f1425684a8990a417482c4f652df946226fc51992dd8646335a96dca3513d240e45b952d9937e0d244c652d7937e052c4a952d580560ca485352d383e20c42968ca25259628c2401c8b3239a289432188031256478451b52cf8b3a27aa966cafd23c14b2e51b8bb5976a2cea4b9ca3d13820b6c4b95273a4e6386a964cbb913f92f3670d86471f4e2f344f78a490b3a287a70dce1b145949ce51a87711226238c93952c781ce174c2c352b3946627a45189039186d474e49a8afd146e335c5195119a3a600da59ccf95248d1cae35592a90e5518266fd909f224a26944b089990e0e31ea0e9c609013102de88c80b703a62ce433891988be300d42f852ab9252484e5128ba914612ce688c80b72566484c0e992ab1c4a0ffc01380291671450e51c8a37228e450a59cd2a10a8a160c2c48e591a3234a42fa800716722fca955d2ab016d446605b92b30aae147490991190cde4ad288cc0b72566155c28e921322324ad6712928aa233074c05b867522314ace05b921308024aae33a866f25554ac61238036a557074c88c529da51644a46259291806646e2909c0b703a6484a91cc557233135262758033095e35225f5d2a91e5a2faa201c3511319074e0e980b70f721e420e9c1f7016e074c2019291087a30d491c52919c4a0ffc8c180270b12179c2f2928b1a5200dc28e8bf30e461dcc3d85239816e19d48d452078f62179c2f28aea880702dc0e981f70c961db490392390f8a100c77a881f0b1148e63e281f70f621ecc2f285e7247149be50c8d7f1c1948e628e928b255a4932903d207016d1fbe4d389bf06862632201c7730f661ec4959924c83a707dc05b83d303a6100c20087ef005210f43378675249648e43e287b1226e3bb41d65239a4de27a451b82f3125222c491c41d3816e192c32a866903a6483c0138ef50ed94a269588a02a4df3b7c90ad03913d1482e522859d143940e68b18a369deb162472c8c2c9dbf1f0c76f4c7793f63ef44f44b09a0722c223e9cdf501fd0bce483878681871e1c3c18c770d7226ac58489c2816f28d406182f3016e1e443cb87d31dea0fec57491bd0fd13bd690a864b241e162472c8ef49a5728e492e877112222b6c5d6879e8fa7030c69580b70f221f4c3eb920b147148be2e685829a570bcc06180b70f2e4854325922f0cce34ac1fd8a35246f1e5c57492baa45f1e443cb92150cfe1f4c8cc52158cda0fdc3328ae9256902de17980b72407199c6d751c1a2b646864898ae1146e47044fd50ed947e27f450d8f2f13d52c6e51a877112222b6c0bed2b70f4502de0be80c3016e2c6a78fc53b0972105a73fccd71321085635c873483f740ac2c240b785e6192c0fb80b703da024c73f41ed92120aca05bc0c3042a05f417986550c9607dc0f68f1f234248540fd92030a3a48bc3f0856f016e021c05c912d21da0032917ca35146e269c18e922e83f70bcc0fb8655018605f410a81ed1e3e46841fd92151472497476d82b7225206fc85f800d237207ec06f851d005608941898a350ee2244456d879f228e48be2ac877112262bf451b878505ae255c35c8954a42b28e451a920ba4ba1dc44888adb256e1e828d0d20f07fa123c0138a3924ba10643928a3517de16ac2c384bf205643fc01b512584a226aa84fc25113513c7e0f6867e8753013c00641ed818608540be82f30caa0f4c21e843907f219b41fb872503da48ac9029215246e490c48989111f7a2bf456d859d241649743cf85ab075231be6fd89a2875310e4217843d03ee31bc93785870c3212fc94e810b074e0ea401b804f00560adc11d822498df10e421e8c4b006a12d4937861902ba057c1d383a9005608940fd800702f6026415b41ed8fc607b430b85ab18de49743cf8937164648da637cc6f149534fe4d789a30b3a267210ac17d04292c6e51c8a350fcb))) (q (ReplayFast.packedGroup 6 0x47cc05b83c71cb200dc2f0800b079205e405a80090b1234a401281f90216009c94581f707a649942b48b1b07d619cc70d8973149225e416d89c692e7351c4b94b1b8e3e03341e984050a0a19f413188b3048e07040d4913d018215bc69145698e3e002c1f683f30cce15a400d92750f621d5412381af055a032481247e3816e0f1c2c480b5001234a408583c902f239642d581f707a62c6c6d291cd22b23cb43f18677087a10e41f586211a4e4522796c0091a52042c7ad86791e82173c5ae80369b4b07dc05b80b5078e39641e481790b1200247ad8d2902162c6c6d285ab07a6499c52bca57136136963478da50ce64662347c7df0b9e1a3c1d84da58cfa09b41d54b1b80120f1c2c48d29021639647ad83d307da0fcc6d285ab0cfe470401b8b5d163536961f98009078e1624694810b1cb23d6c1e991c1006e36942d58b1b963628e26d2c265075530860c7896695bb2b743b84c0b8f2e0fbc85840b5816a302c19692bc98171e5c05a4b8795b6100696c87a2816b02dc1e383c902f216240708e59016a17942f085d1006e10045c38bcd981609025c3c0b7078e162407083c902f202d42f085d11cb2179401b81f708020f4c93984010e3e0f241f583ef0cfa00ac12d864b05fa1db2200c3d30caa0fb41f983f1005607842008f9f0ee2244c57090ed15fa4b6c33f8a3722aa096c66b8313044910060f0865508012a7e3d18a4117964252220c9ed24163ef44ff41e583c24b0205ac0b5016e0f1c1e481790b560f4c5c380b7078e0f240bc80b50e4a16240708e5903ee0f4c1f683f307e219fc8e0802b006e096c0f2864a816b02dc1e383c902f239642c480b501c20f4c220831305fa49d496848958352091a220ca3508820f4c9344803a5ca28da3e9c59d17fd192e0f092e3044911061e9865507e60fc48e0802b006e078486941d38466225205ac0b7078e162472c83c902f2110407083d3016a10e41f486730056074c005819f0c9600dc0f0825f0449192e25e83bb231502d605a80b7078e162472c83c902f2110407085ab07a619f454f864b06264be43e9803723e6098c5e6875c8fa70f4c8e0859707de09a4015464b87a6110433e80e1079207dc3e9802b07de4704614803704c6192a3e9c2690b2e00dc0f087d30611165e25784bd0eb902d605b83c70b1239641e48179088203842d5800b07a6173c2e68037016a0fa4339802b033e078412f822503a70c4c85b8da4816b02dc1e383c902f21624070800b001207dc1e9867d04c6200c44a83090626427497c8597016a1f5488c848f216d02d613181a9048e1d1415b81c703a602d405c8620948327045b3898e912b078411f91750055200e33e826305fa1f4e144864b875a1f52220c0e107a619541f983f10056470401b81e10803097c11281e585fa49d20bcce591e5a49f205bc1e5016e0f4c3e990a7062605e42c18585070e4bd4553848b18960bfc197821f24aa00d4401864b0cd6343a0bcd0a70fa6079405b81f70b561a247ca85891cb2038417e82ff02f21e4c19787910f721dcc3e687cf0eda49d4748800d02fe1c9415884010bbe00dc123824904ee19d451c844124ba1e7c49c8c1d24362c3c39c86b713a6133c50b44419482286c6ce8a3b24ba30843cf4401865e00ac04f8895080201c42208675018e45c244ac3d30a3a0fd47b78f87001e28cc51c8a1913aa4b642678b15112a10aa0bcc0b7214e1f4c344858905fa038472c81e525e245742f2803724ea1db40bc817f231a0c4c1e991ef231e10028f7c31307a647bc8c7c675146e47848c78928a3df0ffc33d8029067e3fa495c518d8f8231aa8aed0a70fa645748c651e39166165c92e879f126e24d44728afd23c2478a8c6c5ab062646328e9c98f057e25528c6ca3314723af48e98a30a2bb1f4c0f290a706260f4c3318671146e45fc9554d0f9852343a853c7d3016e07dc8ae838725ea0a3c853515d8d124754147830922a7060c3b647d3816e1f4c8ae8a970b0616148688aa701ce087c236800d0c72454a8aec1f7016e47bc8ea81f7016e47bc61792ee8fa702dc0fb8cb30fa64862542c3070d611f4e0fb80b719662a148ea41e583ca02dc0fb87d323de484c8c6915ca42707dc05b81e50fa647bc8ea81e503ee02dc3e98a8523df3e042c0908ca31b4754617c76b0b0230ba659c28f19652a162c08a85061545768c6848b1de346342c0908d150a0c440f481ef005604540068ef122b947963958581237f2a1c185518d8b120bfc358508d851e4b4a778c13b00a929ce2f3829101d23c1c8ae47d383ca02dc0fb85830b0a434423681e90f0207a40738a97154e087c539908c8f032a1c18441e59de2079437892bc885f069412341e5816e47943448e590b563bc421792f3051e4bdc0fb83d303ca19cc8f7830903d600dc2ef85cf153e463451b8a350ee246fc45987711226244448d88e315b6235c512879f0c862cec11886d50f0227f44eb87d3143547be97b83d306264be451b8771237f244c57e9212a34328948cfc6bf146144668df8bcd8e0a2fba2cbca2f14822ed452641e5885e4bdc05b91e50d1216240708e591de24bcc14788b303ee0f4c33e843d0872165c1848cc1119607940c191190056177c2e783f5179a386c8d092e1233e1dc44948a3d143e42444f7459787a60c4c2cb8da5944a357451e8bb51491) (q (ReplayFast.packedGroup 6 0x3cac77891c720ed3bc6795872b08de119c77891e49c6702d490182491c6618c454b8f69033243427b4c0b5001a3b5e23783d10d5612ec39542499472480c12486bb1cd32a5c7ba4249a406092435dc5ab0d7512be2c2858301c2118c0154249849212bc7b48197181b2a5c52ec58501c200ac843800c895f092405a819b0cbd0e8e22985828493480c92e8e690492188c3b586351eea03a41888d63061607440fa831304760e8c5218a49181a28f21d1c2b11ab509269018e690cfe02d41d1865f119609240738ed6849316ac32f88cb25f624e460e8e6924ba1c9452e819d051e05cc188830901c216045e690b7092a13042578037048e092492d43a39cd202d41d180e70cbe232c76bcb49051e0c42734ce6914690e8e7b480b5240619fc52e819d051e001c46583090622043c5e6802b1ec228d4189819d02e6232c33f87251dae00dc12383a5074639dc7cf4f618a423d8428c4f9f946e1dc44898afd0f0e415c9058cd714353b5e05a8ed694bb232c3928219043e066451a8e6906120a4414481af048e00dc52e800c9ed302d432f4f41865233049744f2d8c2e0e9c30c4ed789ae117c24a4e778c3a110c30d4e699aba0d746ad4b4991962d240ce4e1b806e36ce07385849b4b1c6c76b4d479c7a14fa693c46d0e321aaa192c3250f0d348e8778f749a2f11a40064caf801a307e23480368fff1ffc3b843bb877600aa5f6cf750ed92f3610f833e9693087c1864b1b85822632552c03701ce162a52bd179125129064f284cf139525ce57e8c0f1461243e38b8a5491d342dc186460992ce27ac4f38c7b136910162678255183e23520fbc60922cd0796518925d208228920ead2d70c0102de1978aa4816b02dc00483c70792030c05a858283a7155c12040c38f2e162472c876d05fa3d6a05ac1d3016e0f1c1e48179016a00240fb81e511d23a6c2f38d291eb6009408580c303aa19d48d487c507623bb43d841d59d3634a401383d3080a345c3b9868f23ed030e2f285e7006e089c74d80091a52042c07980cd1dbe0f1c94585e107a60fb41f9927504f2243c4d38a370cd60c744b991350ee61ec438280c3125224ac49188b1183a21cc8768ffd236a4a041a281d514661ae43998c9d1a9e25b2061d0570186286a4b9ca37134e0c7451880c3125222c48118ffc8187030c66b920a921f1f1434748e983ca074c05b83c7079205e405a85ab23ba45ba401c8b322d91a062ef914083cb02dc0f283c91852192e4c68569857626fa0f2c1e5016e0f1c2c480e11cb2074c1e48179016a07dc1e9864b0bca178401b85690d0227a451b89fb09e64aca340c3eb07de3fa433d90b719562d72325c1e5016e0f1c0e983c902f202d432586808fc74b3c50d46818b5628e41e992fb126e24d449d88e515fa235c51b8681239a22cc8ce4681943228cc6d989e920722f8a325c1e5016e0f1c2c480e11cb2074c2d583c902f207dc1e983f30c9600dc2ef91428cab264415f895683cb02dc1e38e590b9e00dc1e4817903ee02d476f858901c2074c2d583d303ca195433591448cab0f1c72c85cf006e3b7c2c480e10b560f4c73b83c900160fc46148725147206bc0158a9f24ba078449c8247183a092451b921b0e6a1ae4518464b87a60fcc1f583ef005619ec12d87250c960c4c8f141e58b560f4c3ee856903ca098465791e287d30c2411983ac83cb15a42d5800b033e15a41e9867b23c60fa418981e48ad319541f890b703cb079401541d3816a1a0405b83c7079205e42b481d3016a19bc33886630b5600240fb83d30fc6200c20280271a523a6c51c817d1bf624dc4729030900707dc05b8009078e02d41e481790ad21f8c33886630b560f4c4748773240e200a474c0b5016e0f1c1e481790ad2198c8e4480394ae28dc8bf893702f91f8e3ed85890d1f207c6944569816a15a4340c7cd0f2115a60e980b50ce2198c2d580b707920f1c0fb83d30b1239640bc868f0ad21f8c614876d05fa28dc3b98a390d02154c65583af10051f8e05a8663016e0f1c72c868f079205e42d583d314721f8c6148803a5b22d223f1d21101691a06459917f125228944f4917711d22b948769091143115a605b80b5078e3964347858901c20f240bc81d307a60fbc614802b0ad215143b98a390bea165c13586808ad302dc1e3858901c20f2405a8c291cb21a3c0bc800907a614742b4868114711a3e2f2918d006d1a0633886630b56289451b917f126e290440192ca8ad31f6c7b441d3816a1f643c880b7016a074c1e385d30cde198c2b4890f0b1115a62ab92a088833d547b441d3816e174c2e78037016a1f641e3858901c2074c0fb8edf07924aa433185cd0ce219bc2d583d3088218442b4840500521a0419f8309116609e451b8a2522ee27a44fd8fd311c11a063ec826502be1d743828a390f3e24dc458917f253115a63ec83d307de00ac12f875d0e0a28dc51c917f17d911061e385891dbe174c33886630b560f241e9876d18520bf451c868f25b2464205ac0b7078e02d42c14241a172186205ac0b7078e002405a82410b1239648f442db8b561aec51c4241816a02dc1e483c703ee05e43f185e10ba20b6c1208bcd07a60fcc7cf87710882244c5708afd1ffa43b44d391c3146d09061e38e590bca00dc2f080090b1234a40858f5b16ba39a412083eb0d010b6e3f185d10bca) (ReplayFast.packedGroup 6 0x36bc33980250b0a160c8158e3d0a7e43520ddca3711f240c46d7877104d200942d5867312262444471887503ce1d142c28583229a033481580e500a600dc71e8ceb03c61ab4311853f03763b6c62c880923460b2c1898c9513190b2e96181870c8e141c79e41bb867208940dd82cb048d1d162d58faf04d2209c3ef800d0c72379469387452171209e19c81950019079e7d78269004a0bcc3c38313032a00342c28583229a40ac0728e3d006e33ac76d81e30d5a316431188090a7e301c8d14195832a079c1124125824a209a818c5ab20621b7c868515d88ce3e02818c5ab22b22a5c2c28583001a039c2369030a2b318dc2378d271b4a2a92818c6391b4a00da454c4e52061180e4548602a1f33544006863721f145260748291152e2c1c18891458bc6450e0f780369aa318e41478d50a2833e046598467216d180e52d84d3028a180a88cc1110a3944561ae8289211143d605a8518a1df1b7423384e307ea125285fc06700190eee67483baa1130c2c18480e1211142e638d803702ae187263bc6dd016a40c21f0c9e907c2169463b48df8c6e237a84ac4870c8542260f4802aa0631b747e0c46709293c361938fc09dcf155428c4be987a62fa405a4ed78b92296c53d85a71dce1e1a369c3e10da6190a73fc4a31df1187e3ef815f0c3d38c60968ba3821605825bcc5210aba393a41bc18f1f450e8e47683a315651f964df8ba314491bce04988368b97133c4ea4249923e28da0fdc8f9123d070e51c8a3519c2070c0fd86e10c62197c12485cb032e066c83d8467246d172e2e5824922d107ee51a87e50b9609240e18e7f16f229ac37987d70cda49741ab92fb068216ac0fd86b50ee2246460e89d514662ecc50c4d9d9476286c6ce873283f719b46708797066a0ccc84481fb037642fc32f800d1f563e820fdc1fb056d2de65bc89370492172c7184e7f8492070c6ae86f30fae4662718d2b706ad1f9651a85cb04921f92657c5d30b0909260e182490dea03842e586e1146a29ac71892fa95bf38f42c145cb8386172c37582492379070e0e18a3894c7169c2d288108387070c51a4877810e003216dc02b221200320e1c2db2406070c336916888673c3481881ab2491100e29f84330a75070e3b882db0386269c3188877080628da43bc27d10ed100e67082db2406070c33f8403134e298c4888b611226219c57e863106822b7c13e831d123e1ad416b8ed70cbe061c0cb81bb0546003415b8057010e01d4290894b1bae252256fc91315fa18c42d58faf123e1ad432f85830b0a065c0cd846715be0032531c91115b618c43b6890908de0f442c185370b561a0476d8dfe8807070c16d8a6318b218c43b8840310ed2b7e06f802a90ef28dc4898afd16460c7448f86b510ed298e16d89a683870b6c901872522d2298c4d3877124ba244c4888adf15fa21d456d8341146e4bec13e831d123e16ac35a8ce10b06161406682f103a2070c32f8f75009e3e820e1c1970376070c15b82470266013c6574e219c421612531c9a70ee24974489891115fa2b6c51b831d14c639fc4c74f3d8582260a43bc877126e0bb43d081d11e7940c60bd8f0c9a570c7413e82ec99c3194405a42db84920b6c7218d2b0512338451a4ed9a16e421a670ca3701c21ad476c8ce1061d34ae12482db1c861b9437180e10faa42dc86885890d4211b44748ed51de11aee97d8a3886af49743d042db946a092416d90b9206219b48cb828906ba0d5c37f848d1a550d5e1948217842e0c2216dd03104920b6c84a8a390dfe123435d858285b740c416d903104920d5c37f848d0b050d5e51a90b90652092410b8e33043a0094818865106ae148428c806d0ab202f43f083b486af28dc12490b920621ad451c867f13d207f40da8389131a1dc492e891312322b7c57e8c1d06ae1e143c18a33020e16944318734a17340c412486b50faa28e484a86ff091a160c2d590b1a5f6429e49a8afd20ee28da84ac21704460a241848a39068249748bd507794be26fa818c2490cce1bb437787470e96462c83b9030a10f0a2487a5077a16e03841d6813d06be4afa820c783146d40c607085849397272c4ee4fd38c6a18cc7e98aa30bca48627e9cf270bca179c7e98ffd8f923e927e9c6330ed63dd40748d6306160cfc01384731f293ef6070833e9a2f333c5cb49cb939616744e84b49816a197c3338b491fee06725a4c6671196092410c821f033238cc57681af14ca2a8c5a48f271f7a04dc3d392b094cb345c5324fbd96923c9c09b85971f4b31ac01b4f9f8bca414a658c71d0eb92ce6073865389aa1ed2124c0b50492194c318865f0f2232c476b8e831c820cc4015846716713a0e10f8e40996318c4333874311961ab2329ca39146a3a0c12491651f3e194c12487910f2e1f5c198832f005632c48e5905f08be00dc1b787d4996318d43b58f7501d20c440fa901b0fa9194e51a8249016a197c741925d1f3e065c0cd879122ca1e5c198802b0ca600346588a968ca712bc231860f0ca53e7e1248e830f2245943eb8d5c9ed30d84778c35f006d3a0e51a8ef10c6a18cc3b582490cce02d47348f690f221e5c3a98331065e00ac24a85811ab6495c1888e8305613da6019803523293bc68ab8ef09e570a3c188824722293bc63338249016a197c0ce821f0f2d38ce1488fa48493092431892031c66)))) (q (q (ReplayFast.packedGroup 6 0x8ec0bd81b2810b36346cf4021838602ac33c867700424af4042843c89a3451c56e443d946249745198771122624444768adb1b062f2c2298bac810b134450c8a33083e14bc221855d087a15443b889e9228e27ec48884f315b62d8429580750bf629a40ac8cc300ae2dfc1ec8ee3230e1e7c5808127010917ee7e08e488a5f134450c80150a5e451c4fd87711226244448d88e316c2235c2fd80b517d229a43b181590a5601d406445fb8a3227a46eb84f300ea14a4064840702823392297c4d1002a17ec3738a6902b2032c064806b021a2c1c29745fb802a1e5c1968ae9066a119c2c4928b2056031a297c4ed0b12161419d8f1089a300543eb815f0ac639dc6f985cf0ba63e1c89680368993157428c44a98ece143a23fc21f0436071a1f0c467216502163878aca8043008451c407791b24342010c1c3144a008405581c3146a19dc20f807714661dc44898911146e2bf456d8b610d9228648a389fb0f3e1e8c771878319c622ec38785a1102229f444681270a5614bc27e840c80ef02ac01087e1257a070c51a86790ee228cc03b8a370d920212102c5df0bc63b6c01b4085922624440428afd15b6177c2f187850f4600dc189834123f501de51b8a190d9216ec2de877116fa244c48c85fb0b42168c57e8c1d0e761ccc3c2822b040a29f2010c1c3144a4af405581c3146a19dc33c802116561dc451b8a330d9217e42b9891312222bf456d8b610f061e1445d891f0f3e3af43d18313020e269c382870f0e1a0d046a883e112a601dc2828555077e11d484485190522388a1f0c15f0ac6005406580c9075646141308ee91f5d01de4fd89e907c2375c093807714fa296c5d384c8810b28dc519891312222bf456d891f0f3e3af43d189a70e0a3ebc1a08f0a804328dc51985f90712107c0da857310b21dc44fd85c90b8e1b24489891912222bf460e8adb0f061e14083847f0e1e207443088c7095214142d48021010912a64fd85c70b921b2448c8c1d12222b6c4898afd0f061e1423f870f103a229c57089e907c23b5c26884a890b321643b84b2b85ae0b044a98b2b1319216651b8a330d92244c48c891115fa307456d87830f0a0c4c23f925d245e247c1608467134e44544c6447f820e1cd439987a1040a08a423f88589e1735448a4800c9d2707c40c24e399466289451b89e920722df2084c75d02121aba6e4c8111bd244843f640ab815628e26d7c28f25d1365e67481ba98930a3c1874bc5827a365a597c23d061523d613e88089153099438d904a90db078418448278f2a3f243c88b291892043c89347138c1a057c86140ab815628d2388cb3505221db2055c0ab0de24aea1cac32f03d249443b5830e82930c5448283950292035a261c0cd1209127e1dd83d78e4e00320cac12d006d02ae51a81c3144a28dc0e18daf0ce60654055849f07ae28c44d386bf03f5127e51b8a251166275451889fb0d7e1dc45e289131222238c57e8b61098613245cd8ba90812041c408818b05321fb427f880887af02ac0ca8daf0ce6070c24f8a25038621b451b82e3116615cc4ea8a3114321afc5e287711226244459188e315fa23b456d84c3167613243cf83d71d261c4c388818b10ae22740ee845b0d2d132636a8bc504121e1224fc8a9144902ae0558a3487770a2c7f0431f9aa243e40068ce908de366a055c1c3144a29ac1dd849f032a1e7c3d18231104e1dc4489891912362bf444d88d702fa0e2451b89a71432337474c831f099229f471c8b2f015637221ddc49f032a1e8c3cf87051b5e0d0495283bb256d21b69178e2510d9127e5359031093e06540e18daf0ce61e7c3d18705068223d478592bb0ce609b482d85190ade42dc1d580bd0a413c2e3cf87050f460d046a89149001a18dc2378faf1e161a0282dc6dd08ce162424a86af05fe1d4c1d65031893e070c6d7867311ea14642ac8b1c91eb02d47128d9b19d1209e6d7867313a91c5685b9088893f127c51a43bb84da19cc41387df07660eb40ae815702be00ac1dd8019043e137c0e384a7835200da24fc683032a070c6d786730e5e275451289e9146e1dc448989191222238c5708afd11362b6c45d8f0d0f3e1e8c1188ff3102223d438a84a7093e41727f9c4c30ec63efa63bc29d0a212d6e18f8ff2904f139463b4195946a070c5128a37104e06546d78771122619cc5ad4de59f6226fa5adca3115fa238c28285ab07461c4482d89d4904f070c5128195038622cc6d786730ee2209c51b48a9946e1dc4459882793d2244c471919f0e872e744ea4195832a33a43a487470d6a16ac0e18daf0ce61d0c2c28583021a389429047438b561d0c3b8891315fa28dc8ef87828e8718740858584832b065405a85ab104e1d0c51b48278b0a160c2338a4f0a411d0e3b89031032a244c57e874323be48a23a2c8bb10211d0e0f380b50b5622a401591090b56003483481bb8c72349c0dd41e7801618dc87441bb806e1c6c9434195a0621a0c2d581c30e5e07f40ca8a2d134a06ec50b877112262bf474c8c07123e16847b841bb934a07f4341872f03ce279c3b8891315fa301c48f8f0d0b4a3dc20cac5ab206206ec05a8daf0b0a06540258520832b16147d78269004a00a4075800d230204d409681950e860ecc19c46479ede1482165cc071345079e01485851f5e2d6c8dc907c837740c42d581bb146e) (q (ReplayFast.packedGroup 6 0x23625d6d1a70f6d2cee59d87b296fb09148824b4998da0e5a59dc2450cfa420c01b4b0da43e1e0c3c3902d0d920c5c4e147479466289490a8c2a8bfb45542fe89908e7b28dc0838a33144a269c36481fa8dd7099c1d54397872e1d5218fc8650b09041e0838a3485971c7c1b587b4820f041c3f082cb0e7a17942f386eb063e00da375c6eb0e8d1f9628c852100d615ba3a3cfa50fc11bae3f086eb0e8e3f4c5a4473d820e0b2c3f08b0d0fca39a45a4873d15461ed2586c7e1020e0b2c7cf87e58e8e39a45a444e58c62349a165c1070fc21bac3f084e50ba2041c33285e70bca16ac3338ce10fca2cec51b8b0d0ee2246c46b891315fa48541654b3b8ba217842f385e51aba315c29085190ade02f403583b3075e09ac19e42cb8f060b2c01b86b509824992586c77112262bf4539d21505e51f963f081070cce1f246ae44e5820e1f8427286eb8dd62efa272c7e109ca3c9a283c12d2371139651b87e1020e338458685070fca2df43328a7316760db41b5856d0b06139426f8d3e96770d043b8891310ea388c2c280cd167326fc4d3898d062e3392539c7e50fc22c34539836d1c91141e38b86d90a0d2c3651b87e50fc21f1c3e48a73a3be2eb43b847e5820e1b5667086d38b0a148409a91b88a0f18c48e386ad02ea197a18fc31f0e8e31aa18fc1ef0e3e0dd46d28e770d5d0aa6549871f06ea29cc18f407788da01da104c6db177d041e0838a34821304d43aa4107944a1f841048109020e174437882a906c628c43b886d512250aa63f082090f92041c2e88b8b0fca2df408488b305521dc43e4891311da28dc2e8858308a62acc38287ae855327ac4fe877113523bcc4c7410784121bc410487e10da60d8c3f287c90ee2244448988ed15fa238c5be8109116615cc51882a9146e041c7d18b3b173609e4610850710111b563e48be9146d0aa633989e920720aa2369c2090de21f943f082090f921dc44898afd12222df408488b30da62c3436a89af13e213cc4048283132a2e2c78e8f9f0bce2baa36ac77112262bf490a8b9a8da72bf457088e313d627f451f8a1b0fc643b44d486d309e61e0c1ec8e990c7e1b541428dc88fcb1f945124b2b86c62ce23f2cb7b04121f8459587e50f92209c51b8afd0fc20d8c3e48ba9062637945f4c3a30e0a1ed2595cb7b0fc208243e48827146e1f8410487c9021222cc4718be915fa1f945d48b2b062637962f285e7006e1f843e4836b04ca0eb2595c3a30e0a367c3aa4b0d93c227dc8488a0287230dcc1c847e5821228c2104c7e1161a42ac3f2410797362cec5d486bf1f46120c189810704120c2440881d1113a1a4c77d86968fcb04243b8891315fa1f9451847e38fc628fa3f2c7e5146d0aa65cd89f113ba0f7c1544b0d961a19cc8d44b0d8fc22cac5868827021222cc5128de505a226ca6f2c7711226238c5df86b5173a27a2612c4730012002c1e78c249a7f307c2394ce585060bba609c3790f612df62f08df31f3e3c9c38f80370cfb178409c81350cfa162a595c7e10f762c363b8891315fa28dc0848a25134e28c435f8de488871dc48d084428dbf497c69f915f0fc61afc7d889b5212226ea33ec4031a8d04263f0871702121d1c36f867c918f057430e46df8fc2367c36f85e519c91b7e6cf87b506d62b1a33ec10919d219f407087e10e2e1b7c8688a670b12179c539846f006e1d4e1ba8d51001919f608486db0d6a1dc451b844392262bf448f891315fa297c4cc41098ea63c443f087170ea61f246cf8109016a2df453387550ba219f401b92650886146233ec7e10f921c5c33e8ed704da1d723aacb0d0b091d4e0848753104e2cac3f081090ea61d542f385d10bca2df438b80b5182619cc01b81bb033e0ce40bc800d1e16412c4634f0b86721c5c92987b0982719f4274875d04c600da3aac7e11e161d4e08480b50fc21c5c3dd875316560ce47f0867d182617942f387ab037605e47e08037001a1d54015903180d214823aac7552062078c9714c1396561d4c08480b50fc21c5c7d785851f82304a7f0c7e10f762cac19c87c7021202d43398fe10bca179c0dd819f02f200dc877800d206200ac825c0df00d2146c08b855d02cd40c60f190d29fc304248778b2b016a1f8438b8faf0b0a304e8c08b0da3721482084c7e10e2e304c3398b2b02121f24136875d16fa2c3476bcf0b0bca13a25bec0270052231a586c7170f921744586904f0f6904263f0871716fa2cac60986731dae3c2c2f285e7006e098c3ae810909d2078c01388c69e171c5c3d74ed78fc21c5c5be85d10f5d2df659587e10f761f1c3b8891315fa28dc179903905a226d20bcc63708de05e2595c7e10e2e2df43d8837516552df638b8ed71fc22df40708f0b03de2a4c8684fe186ea0ddc3d581bb22b243c2619c0e9186638ca609c7e118263572165c5ff05953c467ef87e09e171ab43b583109daf1c5c0f486ad0d5e11b45518e77985e3c9a724cf9f18ad388e7cf8c5a9be717843d748c7918e00aa6cfc36d0bce1ed2609c7170f923e7c3e48c1319cb315c3d84bad92262bf41794b7d816a1c5c01584671f82431c3a987b096573e7c8e848c788ce41e2446c7ab2142162a42cc7c70f5d1f860108a388ecf01ac7f145fb80ba23320e1d28b0a4100860e18a25004228d2297ca890f2910f67fb800c80432c740108a348157) (ReplayFast.packedGroup 6 0x2c2c4a950a1841e074c2b0877a8677160c2c2833b227a158400a8cbf0c2a114284ac7c30ee9424620384c1088d422e4b8906985a6254a76bc54b0ee9351e10788ef83a61f643bb431b9c6e0c6c177420f841e23bc3e281d30eed2b364a982c5131923be0e988ef17ca3c44559c553204923be47781d3146628944df89fb059e3b5c4a98cb913a923be10787c10f663e7c8278a37041e1f043d98f9f155a1c7c0e98c3d15661c145b588b311de1b7a559c54f006e04d409c8d470b1523be62d8c5906fa23bc09a84530b1523be494892b108e23bc56684f313f22acc4fe4acd93ce2acc4f5420f94322b3451b89e9144a485451986c90e8e24a44588b6312462b6c49688d7134e09f483e831d10d228e466e8eaf20d2254c02f8d7d0546296c0c8818b041d41f651c89fb228e13cc74c85291afa2f0261ccfd90ec630e2834c1d316d92b365669069137e0b3c4a98b1920f30aec4c64df79bee2722834cacd08074854201505d9cfa363449a4acd83a62b326fbc2cf12b919f64d98df71289100e4d38a371472451c58489be83a7100c0e9867d08ae1dcc28e85850a32043405a8a69253919f60e984030cfa37263dc8c8c9a9327e44db896918f627f2537c72118b519f620181d30cfa29bc3e787950f22372437a4a6f8806469433e497b92f60b4c4ae467d8806074c73c840320ba19d40e9867d144a100c82e86751a92074c4d389e9147228644fd914713aa13cc1ef84cf20d226fc6ff82cf126e24ec4a988b111322d8c46b851114de10aa834c72f1fea1f446c086b5116649747c9505d9a921cbc20181d30cf6466482dc7cf1ed715843bc4ed38ace1de26a4c4031a9219c45194e798f9e32326a4c1d314661bc48d44bb59c121432537c91d0c0a015c0078ed28cfb3c443b98c8c83a7100c33e8a6f03a619ac4b88e7904823fa45a4c98d072f0afc4a941d394de100c33e8a3703a628cc4d38a25072e1b2450c891f1256307482d867513aa133c399870516921eda537c4030cfa269c51c8a6f19c219ac557801c967737744fd4a6f83a628e433e89a70806094433a8f6a872f155c55783971c4a02d42498d4924d919f62018a6f0cfa19ac82d467d934e28dc18e8a6f080627a4512867d1dbe1f0c3d78b3b0cea27541ef905d0e422ed4518505d8f861ebc122803706f62efc3254b3b94de100c33e8edf0f861ebc1228705146e074c5198a250d92269c13e89e912e22cec64e89fb137e13cc5df8037108a1c84518467d944a29bc0e98a330806416c33a89d50cfa3b5c4fd505b92e246a4120904b857a263276bc9e9146e48547f34cd98f8a1ecc76b87ae94df27a466c81d31472269c2018a6f144a40d6335825094df28dc4d381d31466100c364891f1252239445882510cea275479383df1c0227ec321819109e63f9c7df85110b4e01745374cd9934e28dc0e989e91466100c90a8c07125223944588cd9144a19ac6fd4cd9943237ec33a89d507be336221cc2bd05a625021cbcee708723b042c2812d072d3dae2c283971cb2036c0728e250a321dcc7b5467d8cfa100a564c3df159140b62b080d2948f44945234fe192b60b3c4e34fd384ba091a7e0c7b30f5e39248064fa58ab614627cdc3ab0fcd3bee1e78582955f155c28c467d9e221dcc3d98ce50f5e19f48098aae831306243c142418f8a2e2a0e9c40303a62dac4d384030ce225c46fd82d312a609048d44ef397a62d0c1794cf18aca1de2120c15f0aca090256fcadf19e216120e9cef3080619c40e991988a0f002404b41d38806198c3378f2703a627ec4598efa83a716142ab81d30a0e14724ced27913393c9e2a58f1195be14e2785c4b30b053bee4d38a25146227a44ea8a370d7e13cc1ef827d15913bce20186630f821ecc7cf87af0e0a1c7c01b836d026a162c2298ab1934e28945188a37137e1afc5598ab11f613b5e390904e99cb1ebc67287b29b3f448c6cf4403880628d2281cfaf0a0517ee03085fa9d33167481a434385060c5c7d88343222d39de37a87970cbe37ce10f83368dab009c23944038fc21b546d28c2d0805330e50d814b12a930b691292ba88071b543f084030fdf1efc6464403820e1fbc6f991230cf219dc61685850b0646e425b8403227a0b74661810b02c930b608387ef1be6448c33c86d50b0a160c25b900d0e52406c94d8e691859100e201902b009e009c845841108e537ce08387ef0daa1f8464685850f7e1f546f98bf31eb603ac734cc910f2d39260198f9a9c470de43db4df386f61eda6f2ce410b0a087c62e4dc9821e16126d2c7bd19191fbe36a87e11a7e1fba6a6d1f900191fbe3f78faf0b061a8c6a64b7996f214623f7c6d50fc21fbc69fc7bf1b01349e24190948fdf1dc448988751a4e269c3f78585019a24144df4d278fc21edc5338c5a99cb420c80646d596361f8436a92bb18af1f2c5c54c2b8f964aea5dfc7cb1ef118be31785848e7b41ac2c146d59856041c36a8bbf146d1b5636a810718561cf484186d48e7b1ca4018873d19c21d52615c73d0daa1f8439187210c62338401b8c210cbe05d453b876d02ee140a109c21314ed140e281800c9843390c34d80db0b0d1b5636a8a36977f1dc44898afd18411b5647c8107177e1b54610d21524792efe3f08a67177e041c86e87e097d31b4c3da4bbfa09e1eda36ac7e10f6e1b5439e48d988da))) (q (ReplayFast.packedGroup 6 0x21c01b807104ca0d947aa417184fa26d44f989f1062a2c241a3903b1cfa121c49a8afd10ea0c6a021cfc10b5615cc45087630eca28644f489fb134e108482e89bf062a130c51c92b71cfa166c49b893516c621d448e852905de0bb41e08e15008605c46c344c3a0ba26fc2f285e70f7200dc26191091449130e4df90ed189d10864fd89e91432269c3b185ab207228dc80791152332130c7068c07208e24a44ea88b116c63cbc2108528a22b28dc4f490390b5617942f387c5006e0dac3d88723116649bc3bb500f946e40e450c89a70ec626fc5cb89291c1a403c4588b630a52126c5e050d582ea1ab282ed24120e622ca807c7630b3a0bcc706892911622d8c442852898eb1d7c63a87589507170c7e488b291433f042d58a1913d227ec4d384f304fa403c5418a391b1a211c3b488d1126a24a4572859f20ba40e44508a36a0bb41cc378904f94622eec5194a838bca179c01b900f0f8a0dac3d887231462419c51989fb13d213cc4d38a19150643548278a3724822892807c9fb13d213cc4d385ab137e403c82e8a38a1f324d473e500f93f6179c2f28037134e26fc4f484f3143221cc51b900f0f7228cc87c9109994e34b287cc9a7137e0b3c4a984f310e628dc3dc8037144a413c51890eda02a41e2827c27d11ea211447089711d5a332c4ea500fa0ca0de483c4b9186d6403a541c7c50bce17942d58a831722350401b8ff520e649043e2836b0f6208e41d88ae9091a2e262c48bf31eb52a0e3e28a8313ee280c944803706d62e243d8814104720eca541c27d0f8a13cc876904f12b61ec47c688bf122a22e44ca8a831bad43b6279827d117e22e46eb807521aa253c01b8bdd05a6262476d896ca1d3159c78050dd9742257286ac4f310e5434e4ae8bdd132d41b66548dfaa0cf0dac832c7c10e3e1ec2823c567002a19d46a985f5027604c465f5045859e25027fdc6750eed3f060928a349f27099c0cd90048b3f01842cf850e902f13d440b4d0f851e343a7c4c79b23310c86747832085ef1b8417b4713800e1c4a1cac6e907293d7e14690668def1f5c37b43d78c660f5a7a0d1c90a312a7e3cd8a9e9b8313cc6e04c7d8ace31f277cc5c71f111c4e1468ffa8c23184438943e986be0fa2779c28f1e813b3609991e69d430f8c89a459b8b3e166a454c61311512f3e2c68bce977f17842c147538e461d4a2eec5dd177d3a7613e9280952304f454841558bba05526f6c2231bd939fe31a90649a7318e469c42cb8f920b2a73cc5d11b4939b623c8e7e9c0700d48364be588f23be2497c3c71ebd21ce13e859d1d42301a418c6e1106120362dc81450c01139636c84e4829300f41a7412583a604944978e7902922f9478885531c050526092892f20e621cc0e981491cda380481280a1146627ec4d389e914324adc8a389d5144a13cc02d9187099e0f7c49b88b111322d8c49e8511085610244064e018c621b8432c8e010cb539b60e98cb9024a24bc701d073204905260a48a389b930fdc6f24d619432305e5198a3111de2752497c873029224bc09287d1147249744d389bf1c0611561a38c1708aa241265bc8b3117d308629d90470a7d2e8e1e7863a972b2d4c4c64b3995661e5c08783369567123437e46f38a9e14ec379853894df26ec4e088ef136524be646812491df1adc7c945c38f9a170a3b0c76119ee13a2439c1250f9a32320a4cdc9024b05240e98125100f152c3bd43d78cb232dc1e84125946e052409281d30eee201c3ed8f311a0a21cc3bd855313d228641eb89a690e7052409281d31a0a18c47d7876d157605dc006805300a22c1c74e43d78b3a006451c925d24660c7413e892912462e54458886915b626344a9805f054614540c383d304a21e840e5865d0682069c31983d6900f05240e9880595661dea0a4ca3713f605240e981250eee1f743e2883b100a0f8c51c89a7242a286451991471d162752402c9a70292074c3bb87dd13d2130e90a8953100a301a1bec4b10c3908be7db92a4829328dc4d389bf02920494325822f03720df2201c5650ef50df651c8a311466497435c9044829305243e1812503a608bc1be87751dbe15941bd87af14de40341c9c4b1096e18745d1858686fb074c3e187750ac23b7c3d782451f820df43188c210cb2196c9078b38845f23bc0a4420f8c621b6432c865b241e39b20a4ca37024a074c2b989e9242a28644fd82f3125a235c86989d5041e28cc5f184cf0b6a16e450c89bf13f60bcc49688d70c0e052c4a9892911622f1c02b892f100e248c439892b183a3bcc1e989a704fa108c32584030cb21ad41c683931d9a05241178d6088071dac3198635001a021c15980550682130a107c20f0805434e09283e32049431e61d8253101d430e32c8e01a41e351e9548b3982ea1ac2590c76d02ee196a107c7c10f662ab438e8c5b0f821ecc556871f18da0df2092ca37041e074c7008afb134e2894700820f0a4a351c2fc81d30ae628cc4df86c91f62248c56d88731dae1f0c0928b192045049651c92b71466100459c8eaf16420492700c1d3041e380485cc7dd0eed42ae3ee90a18aca1df2700ca25134e27a46a3820f03a6428451989bf13f62754364831709e60f7c7f38fb10b4e1694494892311ca22c456d88731c02190c3b290ab0f8628e40eb92b71d5e40ec17685c903fe29f2855c77d0aca) (q (ReplayFast.packedGroup 6 0xc5423a829d0f8a0d8c3d98d9f0f6217947c68fef0b8627a450c91cd116628dc4c6827b1d31170e3e28ccc853b107423a88b31ce2473450c89e9146e3a642e1859d0f0624a449188e515b6413c14e8a2e9ce30e3c3b783151af31f4466644758ede0c545bb841d071e41cc50c89e9146e1dbc18a84750b3a13cc5128a33131a09ec364863f175622e44688935125222c483e447594320a941ae828916821c5403a8475147230262ce85b7123a22e45b18afd11a624dc3c3860117722cf408f823106b5170e2ce8bc7115a22c456d89290f06413c8e745a786c20d7c01b846d0b1110761c7883b13d21dbc18a838f0b86169c3e28d9f06c61ec43d985e51f1a3fbc9208a19146628c451b9215131a09ec35c841d1d31170e2d3838f2482170a446c8b11741169e3b78315111a27a41c7876f062a169c85b92411af218c431e8a19146628e44c68a37242a451c13d8a8d1b221a3c4a991870682422414883e3001a27546048be30d6a3f6c4684e3581c2390a604c46f181234643554d798c620d741448d151cce0ac40068cc122820cac7214c839ce200da5d1c37307750bfe17f858917461db23d2ca3924ba1e925dbc8ad16c22e52587c4671f292aae555870292e711bc5f546ed8dda2d2a41ac027004a1bfa12ac255161d170e51b8a331472497450c89e9177216744b989348b4f18c4371846717d5166e32f80b50cb50e3e4fd838f0ede0c544f48a19137e166c2d38a37242a0c8c3c3892d11ae40944068a330b861c1483c83e321b242144ea480d8cc61f043bb45c38ede0c541c789e90b3626fc83c872f137e169c51b83231432485427983731e5228c495992dd0d7224ac4968bb7183a235c030902507c627544068be3099e0f6c2da83b70e6d166e50c89bf09e61dbc18a8a390b36170c51b9215172e248c56d8147167a08c446c45c38e0a170c92e86310dc21aac23390b48b3728e450c859b146e48546bc459b9472170c51982bb0b6e13cc4c6828916be28c45dd8937127224ec4588b63183a235c48e8529099a01d441a8c830b36089c71a4d8f84fe363a71ac2891c6a0acc1b88c290c6643c271ac2cd056a069c4b84c83828a01e43028953099e22461f189d4906b102c64189d502960f8c4a9459b89e614a42cd8a7d076e208435e883511221cdc71a84cf0a22011420648d98b6e16745cb8ebb1252248c49688b116c62b6c46b8423123a2d9c4068c42911b18c47948aa30bca1c8446c846d0f5e2adc44686b29e531d4c79489f1006d403e6b181f49e0f133c7834fc185120ac2783c3b70e713b7607083109ce3179c1bb87b28f1b168c2d083b68b4f1ee4857438f944a26fc4fd89e90f1a169c1c78d2c8d9b0514302438f943228e42db859b036a39c42678edd11a623fc49b84cd0c0a05141c7870f0e1a29f4129c2530d9a2ec21c7c7a5071e1ce276ec3df09e62394458889916c62c2c288842b08120174009880b1d921fb40c58ac29ce3275445090229b0f0a2415a45a78b4e28ca3c6ca250f1a1dbc18a87b90f2214bc2d38d87137d383659a8e669b0f28644f488b3146628c469687b91b0e275447787050f620dcc83c4d878f723fea6bccb9716de2ee23c6c78d146d32e601b8baf86ee27c23c6c78d14492dde5338aa313e200dc3a9c753052203a478349f181ce42344f8478d8b4e27a44fd8a19137e485451983230d921e3449488b11e5e40941ef89d50ace2a0e3bd86751a5927c601885e70fe64862450c56719451fce2378aa48ea71c8c0f787530c6e1d9623786b28b4f1dbc18a85a70c071f345d745a7946e27ec4f4860314722894279872f143226fc90a8b971252248c458893d15b6051c7978423167a0f7c1a585a68d1f1e8c3cf83410e0a3542308c66f1971180e3b78315098746343e08f9f2136130a14ec29d0c89169e2db859d09e62e5c494892d1162235c6b68f2f0fe6180a261c7c1231a47443d94283850635e222dc59d15c22bf45bb8f2e8367073c0e58235036510863188e70883b417451b85e50bce1f14798803720ce0dac51987b10e0a1c8c51888b30d7235fc0c443c1851a026218dc37920c90c560218a3482e31f7c13286d90e361d62038cd830d82116a021cfc100860c6c4d386230ba2173c2e985ab02e241744f489fb006e28e451b831d062a01c4519825107821e1466b86b50d9228c43958a25241e19ac32c43c19252248c5b18adb1bae4a9403a8eda80e300dc3ee807104ca254c15f898d10760d9445988a907650c5651c87dd0ac20c54128837f8cea1df20b8c5d10b9e05c43e787950f22088c640833702262a0c51c89bf04a20b3c4a98565199643ca0b8c7650ba2173c2e985f90b5615cc0b88037147226fc51b8227256e2c2481d87a30b4a169c49a8afd10ea38dc695881910ba359218dcfc1008617442e785d30b5627a44fd89a7147213cc13e8d8d101224d44708dff0fba0dfc51b924120e63fd43788edd144a28c4519822315d23ab4559849309220c6c4ea437f8fba27a44fd84f3134e09f43b48ae506fe01c418a895313aa2c2c16983df12e2329c512437f934e0c7451c827d1012248c6c689351466247c04287871e1a2f7c3d184870e1a368a18dc5cf0ac218841bf877d0cea18442c4841d00121a3a18ac0710cde15842739071002e3662038c7dd2156057c2b290e90ce2006c7c380cb0192) (ReplayFast.packedGroup 6 0x30c1ae844d1af20a2414e8dcb002e3f043938c291eea05fc00681ad1a2a0f241e6823504760c24188831319560ecc3ed8d61143227a42a786f3089216ac2608a3720ae16746f5444d853a030c5a0809506ba1c9c226891d07761f4e01b800d08d2160a3a3c26303520732301ca73146d030e14e8603024a177c2d580c314de1d1c3e68b0f0f2a1e446408b29021e30942c447478e8e2c646fd87d3057625f258cc67116d91d1e6fb8fe10eca324c49a8afd05e616743a34b0f9632030a537c0c3053a2cbc5378b0f20492cbe338880496331f347e44a6f853a006c812855314dd1f8e5b787e2960f0fb46e74999965e0c3a481c53b0a720224208843d9eea10f2301c29d0c06153c061866f0ef5180e51c9025137e27a450c80c30c060a7458c8a370b3a240c2d58c030801240e14e8b1915bd203e04a80368fc71e1c3c287e30d7e457a33ec67d13791df61478e60889b247434041f7889e113424784ec8187030c8cc829d03ee129c812476593760b3c4a74747936a0b3c4a444a78cea2db21c1c93515fa094e3a38a3683ef28640618253024a07dc2d58a39137e4a9451989d512a6052c267890284a7030c09281f70b560a742a98d03036a28e450c89bf13d228949528a3313aa24dc49c893b07be133c44c8c1d11ae18142158d6704a6203a0fbc29d03ee1f9c1c184a7204a153c0478a6f0a7a10d43be44a7853a129c2a9838301861d92253c3830036030c14e8a6f0ec90e0e0fb87e7053a030c09285e30bbe329c65a80371ac206a41c185350ef107de061829d094e2664583854f11b607da587c54f011e2db463f8a6e960f2664253829d018604942d58b0f0aa62c1a587c9990036129c06181250b560a745378b0794721f4c63791ab24ba4bec49c8c1d1bf6266c740896094df023c389c7132361266614e8ca5094e0a7406181250bc6177c4cc85530a6a0064583866b14dd2c1e01b81a920120ada4ccc4a71a0629ba3e9cdfb1331129e14e84a70a9e328c06181250bc61a04812854f011e14f41c18713082206ac00644a781860a743e984a70cf62db43b2cdfb1332258416c8942894f0a7406181250bc6177c5838535094e0e0e15a82b70ed60a2c1468383047a09143b2800c960f0a7406181250bbe1a04812808f21fe14f411e82451c7a3eb435947d38c621b84700876d19c20a2c32f8e831515030e14e8b0701861f4c2a78a391ac22c3c6b685ab0802305e49d88d7143227a45198a370b3a39c2587c289053a1f4c2a98b07185218cc31a8b0e8fa72c1c3e98c171a1a2c1c0618c171ac21f9c1bf4c178fa62c1c06187e71472305c2d58a9f126a2bf451b8a19137e0c8c82b4c17853a1dd43348f108fa72c1c06187e70e4a0a747ed8a1913d2358465a8c170b5628e48e6925d144a1f4c4bcca3f138e291463d8978982f0a2429c853b0de6104c04a9257006e07ac0d58309182e091a6b0c9e9116647c4512925d1ac13f6e3ba8c290cd218cc31a920d2261030e06190249c1330744df8e0914613dfe18f853a8c1318244f64ebb946228cc63d89709d331ad43c79048982f086c13b4a6f94de27a248ec28906de406a061c9e9160e030c14e891d182d34366868a24982f28e458c925d182e2892704ca3312e21adc5ec4d0d9472497460bc569131e25fc4c88c7b12bd29be50c8a25116628e492e8c16923b2c1c061829d16da19d448e8a6e970f1e5c24a90b294df28e492e88b320f2270c53789bc84ab262c4c786b71321030e12a80c30c6a18cc3b58b07053a154c587c00d01d22a5c7ca85df0a6a11cc02a802700e5095606186350c661dac14e800d04aa177c2f180371a062c3c5c38d0d137d2e1e3198635001a02246829130961f03a458c809306de0154185811500e509567d5853a81870a743b68291185209542a9806f161e178c0b38a87170e030a587c54f15bd0956587829d0eda0a441478b071c1216ac12a4e7197c6275212ac76d05220a3c0068c2901861ad451c8569131e25fc4c8825512bd030e06187971c67118c8594e09801a14e45f5c3cb0b052c3e14e876d052230a43358d030aa6153c0378a8715be178c0b38b0f170f1bd41988f7e961f19643cb83f121652c1e4f4829d161e28642ce8b870c6e18e4006914901d22c1c92b8a39152e03a458385ab0bc62fac01b831303de38ca6b9c21f034535b656f829c97d730042004b87961e0a745f58b8718673fdc9774b878efe286423789730d6a3ebc2c485ab0d0203840f786b3048a30241848289170e37da604c223067d2fae587877f0fce326c14e4b8797562e1c4914b3d811e2e02587c29d161e28da58cc2891632372c2ef9256961f2cf43b58a7501d22c3c583830f228a30ca297c52f0f212c3e58790b2967b1db41478291001a11bc0bc8d9b14d124762a98b19011e30a42ef8fad0a79130e5af8291051e0034237863117d638d42c4429d853a27ea23ac3b3075a10760898162871f38245cf429d853a1dbc18a84c3083a0e3c14e86f10ede0c5423a88b313d228645128a39146228dc35f8e9904f209ec4c6891d06ba35ca48ec4f3123a302445c8ae11ad911d620e838f053a1bc423a89e91432289451c8a37242a2634279827b0c7e22e449a891d054f0a9c59e44758ede0c541c7828906ba1c5436e915d05661f6c3bb87791a2a19bc00680870ad50a7620e838f0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232c76e8bcc8c3b137c2e7875f073a18724f8c253006d265e147830885f332ec3d140a785f2029c03987d919e2422a32ac1ef0df5184e7a3831089870384604435f8442068217cc0a700e61f64654423584f626320e2c997057e25720d7ca9703d6078452e40a78ede010c03981af0b9e174c053823505f200dc4c6835f072e1f74855815f0aca3e1c33d81c507650be603980a7035e173c2e982350b56130c30990ab02be15947c3866b003508d63ee80d306ba18341d98fc1046a00da053c1af0b56029c5238a3913e206bc2d58a4714720be405380730f9e33c45128655126e2a7a32ac9e911ca474c32a8ead13020afc4a34a47835e16ac05382f900e60e0c51b8a3912e7100449a8afd137e28945308a3285f3029c0d785ab12e628e417c89f1a39a42c217cc1af00e61f3c3ca879119e242cc246828900e6174c2e7858905f249c48454973851201cc0d785cf1a2a495c6148c2f0c7247521c1c7cf0a5d029e0d785ab0706029c261861393d228e497d893716c627ec2798b94814f01cc0d783e91fd6184c1c185d30b9e0a248ab876d1e4618cc7a380370b120dbc4cc84731ac6029a309cca70c16340a1c1c07307d206bc2d585650986340c00d8383147228dc54f89bf126a2bf452f82bb24890fa63e790ae870715943bc86130192021c1d141af80e60fa40d78973012e27a41c189f1131a27ec27988b3239a28944ea827b159127c65a08f470b0925ce3ee8cf08fa700640e74715853a2a0432c41af87d206bc1b0835f152e455c3e941af952e01cc1f487dd194e0e0c39287151eea2a5c8ab876d0b0a160c1c381af01ce03841838973005600347e98c1e92e700a42468a8a8e2b2a5c1d1438380e60e0c1f487dd152e3ebc0068973131a1c541b0835f006e11b455b84b10c3a057c1cb4715952e3ebc006828f00e61c548a08cb309223cb42b2839692e70d743bb83bb0cf51f8e7d78a97248e38d42c343e980e6025c1f489e90fc625cc8e68a3925b20d5c49b89d5144a0f7c40149738efa46da3f9c289062205ec7e047e3889a01cc04b83e9147247343f1834108791f8e614844d07d21c4477d800d02fe3f02393c9350a6f2bf483b444d85123454594443da4ba429c3d043e9952e0e8c8ab83870b0a03842c18a971b6601cc04f800d0c6611a423184af09d60a743358ec1198e006c0b08565018d0e8e8ab908f18510e0e7d78a9708790a7632e82210cb1094e12980e7152e42340064253806200cc3f9420581ce32ba053c027067d025e3e787950f22333419890b309222aa430e8617258e15940b04073853a01cc2f081251d4e029c2a7924b0a76104c20890070f721f04102803706ea1d4c6568a970e0a3e340069157239a3fbc04b84a7144a26fc5198971146e28c45ec83a311f9029e14e80730bc2029c56f420580662a6c1bb89f12245029e14e80730bc2049486c8db32106178486c8f8d1fdd01ce14e8073024a16ac06180a7040a433c12983e901860a74102854f00e61f441bf919884a70a74682820581860814587807323310816053829d00e604942f180c3040a35843e88ff5041f1e541998ab31711081603980a7024a16ac061924114e5029e14e8073024a178c2ef85ab018641cc05390cf1a0a113451c83832549029e0618073014e2c3c8cc40a7841e030c839820500e604942d58a1913d228dc2ce8253124624b456d88d7254a029a107c0c30a6e2c3c331820e8a6f18c43b68205018641cc03981250b5614dc8b3922b240a291c6fd8c6f254a16747fc899a8a6f030c83982790c6201cc09285ab053a340c335855300321a0413081cd039e08ec12181870d5a1ad451b92970f0a24a4491886915b64a944f9895d0a67017c1514205818641cc14e8073024a178c2ef8205089a1f6c64d803708eb09941b28474889b00dc1b287271ca2003468a863708de25cc77a82ff804e0094381420581860a7403981250bc6177c318876d1cce0a2c1028ce1006e00341b2846f11be14dc17f4205840a0a74318876d0516030c03981250ef6373c29a920f0d020d9417fc2b70476090c3594205853a030c03981251a0614d41024073853a0bfc2d58073089a14cc06190cf1a0a0fa64f48a19239a28dc2ce8a39079b4b9c3c142ff853a01cc2a7844d079a030c7bf85390a7643a4046841308223eac01b8725001a0d7c0f5828f06121de43b683a502fe3caa039c3cd053a030c0398533089a29bc2d58a730fb6326c2f18a770bbe28dc59781af0d020d7c13287e3048e0d7c17f82fb07590bfe17f83e88fc70d7c382823f0fc60c4c931830c965f0a3c01b876d06be09940f5817f048e0c2438283130fc728e43f1879e94ef030c299844d14de16ac41d8a739472305c97d444d853a030c299844d165e29dc2d5877d001a1a0431b846f03de29cc9544b2f8a9e14e42088b298efa486258cc77d001929de2f185df1de24522299cd790185113653b8a6e80e70a740618d79079a329422685df0bc62c3c53b8d611a0619ac8ab85530a6a14cc00c81b303362c64006829101d200dc4cc8055065601ca58cc68106be1a041eb826107e2073485b802b047603841864a77853a030c2f185df0b5635e43be8a76961f1f6c6544a77806e0d7c0f79149001a18dc2378a7714e71acc35a8705147228dc90a8bfe889b0a74652844c94df0a74226cadf079b) (ReplayFast.packedGroup 6 0x156c2c5c519016a1dea03bc5e50e4211b403b858b0c6e464a537d11902c91e3626788d111fa38b43028607176216e43c64a5d8abe1dea523c00900160a4c68a4979847200da123c1e304b6091a485cca32351240e2af890b254123be31b8781951e00320fbc1f70f0223bc80a87771526074a3c0c1f71e521e040fb48ef988e01543f947818f022a443d747818e422a8a18dce250d5e38947ac86b283ef45440fb8c8303ee00dc2f387b323661b4a0fbc78103ee4324635871f20ca08dc63a86630636157c7a0431b80aa07dc18d87f3959a26fa36ac951058a262a1e7c521251601b41e786d48fc73d6405a4781955e17448ff41f783ee1ec41bc86fe83ef311c0fb476f9c161462122cce10a3107de0188705048a3e3411f81f70f66178468982b70dfd1c9e7b7830c8dff015432546478f2a382c32341f7932e07dc3b6804d00a63a6c29041f7966a329c02a8457146e28cc4b889bf223a28c202ac7c522a207dc3c0876b12f23cdc39386ff1fd21f1401b836b17221ecc3d890a5166a17843828f8d0472265c22082b100a911063348ad080ab02740048a371466110402a8cab07620c4c5188a1913aa1ae42678a78888346e47aa81630b120ec489b847283ef1f148a888ef0f0225e479b87270dfe3fa43e2803706d61fcc3d987b1002e178438282391f521dbc00686350fc6156c0fb844112051dbe3c087c51fd21bfc39388ef006e0dac3d887051e6e1fcc4bc86330ede1f8a4bcc7c50b861262477ca750f031bfc3e2878122a200da3c0c7c50dfe1e04477876d051e115c0bb80070e4e3fa41b58edf0f621fcc382823912e6240c3ba855b0fc6196c32e8835249a3bd24b9cf5500d923be5c880370bca40423c0c76d0f02014c74f87c50dfe1e043b6805311de0a4422b804d0e4e3fa401b858506d617443d887f30e0a240c3ba855b0fc644a46e749038a42338437c80b491df2e4401b85e516091e0653286ff1fd21f144778781172200da477c6ff0f8a09041b485e10f62344c7b647818dfe3fa43c08f37006e1fce3e2836b23f609843d983b3022635023c0c76d0e4e1bfc7f487c5006e0dac0068edf0f621c1411c876f0f020a4c2e187e307e6373a3f1ca33144a47344b889d5146228642678c1517ae1cca3c0c67b19c214847aa910a8edf0fac7d247278dfe1f147cf9067006d1c961b48d7a8dff1f142f38f7887fb2aec6e7819d00520ff230ac7cf0ee9183e31288ee89872aa47ca444d8476265a21ec031001a0a441d1440f98021e7a1d1d00f06210e4e2b28d0284a7255c1698974840b27cc86e8a048307009c67f4125939a27444ec8bbb13ad01ce2c280e10dea19643cb83f72165010e03980430ba204943e18edf1d4e33c42e887af06ee0e4c55140a7923a00da04bc7d90ce24282021c0730086152c06980730086025c2e6854b21263c4204bc0730086173409280972086094c053841308222ca43928711001a0a3c3b6818302fe0e641a0820487330a3c79583090622086c7de40a780e6029c02142538b9a152c8ab80a712061bcc7bf40a78b9a3c9a021c76f014e010a0b9c2330611029e0b980730fba3dac053417380e6029c2b081730fb22c9a0b9c64b02e60d0403980a706e20dbc1cc87e304a601cc05383990ac2328c0b9836f06e219a400b80370b9e136c2278619096638c42c34399814e01cc0b9836f06e20d041f18cf10f9e094e01b85cf089a081651c91cd087906c639387a0830b2bf496f4173830a05cc5a44185830a00c401a81730746029c03981b113d226341028a3925b227ec27983990b56094c37f439992e628da19dd2e505f1094e54b825319660e62129ca971f5e2a9c0068a470c7234f46a842058ac219d400a90a11b3218547c341b182e60e8c03980a70f9e14bc6658d0c830b01cc05381850ac206c43928205006e173c26d8a9704a60034147833b061638c430c433ba18a1862129c4db081e307c92c41b180e6029c0c287e304a600dc2e7846d152e06c40068cb3211a130c7c041b180e6173c7d7418582e60e8c05380730c1e27a44c6833b036228e496c89fb09e6061437fc8b306ae24dc13d8846830b094c01b85cf152e1bfc1478cb303e218e452381848dff173c1cc433b80e619d48508ee9067505ce1d18073014e158465181730f021f8c3f98a3924ba1fcc8e680730ac2328c37f8a248fe70a240f78d15062203a458c47e38ac21f3c3ca8331216613845964781851233c43e782b31ca2021c0068d15239a289451c925d0dff25e4219c9bf146632744b841738ac2328c1448433040a00dc2e78a9701320ae40d6817302f605fc687460f9dd2025a219c56119460a2467887cf056206b466087f302fe0c4c0708c09086647345128a3924ba25e43c28e0912550e8e03980a70ac219a41f48a5d14de005c3ba83a3006a36643078a970fc50e8e537807307d2029c3348781074606c410280370b9e2a5c37f43a3840a0e8c81e8a968f031e040394a6f80e6029c2b08ca28f03094c01b85cf0f01094e2e9825294bb0f8c05347e39eea1f8c14781eb06120c4452380e11812196a4cbc29116991f8e8518dce8f0311b43f146ff9eea29743c0899707da0fdc32b86ff0019265e32e8dcf1196265a3c0c6590cb60fb4465878094bb297432e8659106a2f3252ec3ed07ee2a1c0068a470cb61bfe6d786fe948f)) (q (ReplayFast.packedGroup 6 0x244448d8b23146e2bf443a889b16c2235c61885a11d1e10243028815111228dc46f827d123e1ad43648a2507ce18c421286ad0816074453e811d05d9042671283ff0d5e123c0844343937e28dc4d3834313190426119875a817f1fac01b80bf202a263205ec753152502de05e825d016e160c2c2805508be041c16584ab09aa3dcc08444d58f96160c5f487b50c3a312a255c7cb1655117e05e80b704ba1f2c2c18d9f1dc21d547b987ae817b015405e8a3484cf099c679442f89822f521cec4e9001906565188b9b144902f605b85830b0a38f405e842f032a3c4429f8547009e04cc01b886509aa299486c87551cbe38920cac055085e041c05e80b70b0a160c22f84ab0f922e2c89e8195253a312c9268b8f0a3a09b41ce856f09df006c0604195816e04262c281090f92209c2c287b50e3a06543aa80db0b0112ae02a845f09de02dc2c18e25189612ac24583c71ee610bc0838585249e39244848e5f0eda29947ac80df0eb600ac1348d5c89df117c05b86d300aa10bc413810708be193c05b858308a61edc3828ab088bf10bc05b858501ce117c3e483630ca513a631a81990cb5117e21780b70b0a039c26a90d914a110be05b858300aa09743f7842f1ee6110e5d68b1a885f02dc2c18585017a0974217875522461b4c3db442f86c62a5c07080e7183e0034147803708be4b5212ec055257906be37a802b0f2e087c32d40bd816e160c01a8c4b00621d5405b8583006a312c02a92bb06d60b2c2c28a9701c206bc2218f750a42146438a8e4f0cfe02f4130825d075612bc553800d1cfe10ba221c0b725760b2c2c1803518961fbc3b88a3712262bf42c28a9706d600c429085191c9e02f412e84af001a096c18991e0834b0dd43db40b780aa28d405b8055020e17442f385e5034a085e2778036834b02dc02a8107042e17842e884430c9e44a41f983fb0bce179401b85d10bca13a43f286ef0cae037c0068d5d034a098c0e447e58e3e1d6c12f802b01be3dd4590800c8c9f148428c928b0ade01ac0338f750e29110e10b80b7104e110c51b421780aa085c51a44ef8e3e1f241328c74842f02dc2f385e51ffa13bc34491291f2a038405b8055020e209c2e885e70bca29441448391006e1e9c32784e9042e00aa327c3ef0306193612d800c842f097c63a875b0f56302410b44ef8ba2178402a85190ade02cc6838a5084b70a3c01b81eb15460c2205fc2c7137d02de02a80b7017e13bc89483f319c2096c2f385e50c9e014c02780370c9a0dac3f248df863a28da326c5d1016e02fc12d805509de33841f991290c9e0fec2f385e50fd61932327cd29001a20d431a8b208c9b014c06f80370eda00ac327864d11be0ce492948df806e1ec4852823923d516061d792a7076513be05f80b70a424a2c2f284ef001618d4239876d091a308a277c0b70a42178402a85d10a3215bc033806b016602fc945800d152618cc3b68715120619fc1bc90fe84b7015451a8c2d016d02fe05b85e70bca13bc05f8ce10d120fcc1fd91291f2a0384015800d051e066401b81eb154618d4779865b18120c2205fc0b709de2a4c8ab85210bc201542e885190ade019c05f806b0bca106c2f38375001a3dd42c083d108c61c543f5802b0cfe1ec40cd825b24c1160629085190ade019c0068f750b0113be05b85d109de178402a915711be1a241f991d491bf148428c856f00d6019c46f800c8933324476540b7816e015424c91cd146a09263b889a712262bf41244499816e015495e82778f7e126205bc055152202dc3b58a9315520f4c1e4863b03d60c241898277146e4be43b892cd122509de02a8a91016e1dac5498aa9079218ec0f5830902fe3e3c0148f590bce17946f78ad30f4e3cac97e8276955302dc3b58055152217442f085190ade02cc3f2c2b3163628d205bc055152222cc55487a7016e0f4c7028aba816f01545488aa90bca1ca42f085d1083602dc8e68a350ee2244c57e8a3714be1f944df4aa980aa22cc3d88aa907a62b4455dd1cd157628d2568c7b1155244a407086891f2a0f4c02a876d20c6302c35a8a35159322cc55dc7711226238c8b54aa99526015405b85d10fd617842f2841b0fcb16043b6871120c516061e8858108c623a40f087e5005502de2f085e50836174402a876d0a421464388856f20c601ac54983d10b02118c05b802a951f27141a1899294e71ebc1b587ea947f291451f8d831459209e3dd8826935f26bc48289c692070024149425d865209741d548df8dea1e5c7198b868dff054c1d546bf947a28ac35f8a48848b160c2398585004e40aa0dccafd0f19015637f80550bc237f202ac6ff00aa23740dc8e63048a156c3bd851907d602d40068e670d3e4a820fbcf47057106e60fb87c10f721be4539805583ee1ee451b88df0dfe01543188e671cc607dc0dc87a71a1200320dcc1b90dfd237e02a89030dfe398c0fb87b90f822a3c2f287a71502106c46f8e25122e16240068f47051a3c8a46fc8df001a0a3479180490a412a3e02a91831c42240e37f8903048b0dcc794405580aa2a3c812855f048a1dea547c1f70f821ee437c8a8f0b17157c2c54a9b8ed60f42547c1f700aa1f0c3dc87c1137e473452f8afd146628644fd89d512a6052c3c64a818bca179c3d5803703520adc158828d1a2529de5198c3b12e129d62af8d0294e7) (q (ReplayFast.packedGroup 6 0x1342f2807700aa14647b0811d0a4215740128f6f021a1624239800b0342014c0fc80bf0f9209941b58f54817f46b438f83a106f2357405ec2631129014e03b85190aba013438f805506ea110c59f87b1046608ec3e48107048d013602685d100ee16142aa80530096147205dc6b50685014e029804d0ba2161403b8e451b4a299c7d780bb006e003402685d100a601dc2aa8585025a186c3e58055049502ee018872301d6003431c80ba809b01dc02683f900a602f402a8b77017d02f610b80bd000e01dc02987ef0a06093c6ab87231c461fca10bc0530bca179c01b875300ee01341fc8055017e014c05e80771a7e093c3f980531a7e085c8d4429392a225bc16c89bc842f01dc02980bd0bca179c01b85e1049e2a0480a40bd80a602f467d805500ee0134029821705262ebc51a83f909d10a4e10b80bd00a6015401b872302c1092e73187d4848f072491040bd80ee013402a805307f2085c05e80be842f015403b8053009a0fac69f87d51cc6003205fc0bf22b5058653987b681d700c43a980ea809b01340ba40bb804e0094486870308de41fa026ca9300a60584290928b08de01dc28c855d00aa02ec318876d009a003472f81770cba19b412540bb80a61c8c2f081610a424a2c1e5901f08de01dc28c855d00aa02ec2f385e5042e091c0268049052613a48a5429386f2441a123c5190aba14847278f61001a0094555928682c302f402940bb8bce17942f0805300ee015428c85210aba02f4945846f1a7e02ec3188e77022a390205dc3cb203e34fc10b83a11a7e398c8f6876d0d461a7c3cb8791022a0cdc3d580370352091a029c07700a617442aa85851c8a36942c186f90526312c05a803309b612cc30b8619089e1f2c085816101761472149c0531dce01da072c6d51379014e072807700aa11f41e983f9052628f45218a2b0c4a1adc0298d69221d0a4e072805300ee11f41fc83d30525014e03b847d07f2039402985850fde160c6258b390066009490444ed8336072223ec05302eb05d403b43cfa24604d43db417589923882072c05300ee03941fc817481cb01540728a3482eb161454b80e11ec10396029858501c22a5c03b8f6107a603948e68ac881cb160c03b8a970b0a03847b08f7321b21fbc528405381ca014c03b83f90a42385c2ae85e508fa2a4c27692bb079e0134024901d1db605d228dc8df134d0f3e1fc85211c2e157472785891ec204741e78025106a11cc5a3865f001619b40ce44ed80a601dc1fc85211c2e1574549847d06ea13b428d80491a0e407228dc3f9088608cc2908e170aba3d847b78111075513b602a87eb00ee0fe41ba8443047e1ec223ecc2d00a5110e4cb844280a7014c072c0551469014e2f385e5006e014c11f80770f4e03943d6847d132e13a223ec05300ee1e9c07287ad0bce179423e83eb07ea0034274828f04b642dc6ae927114a111f602980770f4e039423e84e98ee202fe4898afd017d13562508be4890723b457e91cd0d22476c51f447d80a608fc03b87ad08871464290855d1c9e1c9a072c7910f2a039411186fc80a7179c2f28053006d0f2e1e58d2e84ef120c23e85fe82eb35746ad836b056502fe12e8a3680a702fc03b8175049e110c1e9912900a60a4c2f08f4704ee0b7422fc3790565110e00480070a420134440442199021e5a0bac0bf0bce05d41e991291a523d6c6488797052722cc8cd41758bca01dc08e84ed017e178402a85190a423d842ae928b022a32441e78d1308e60f2c3cb800b042e1db414983791db605d210bc6791ef9047601383f51ec102fe2f385e5006e085c08e871100ee17942f390b704b600341f588b3017e47341ba8f6101c21dc42c488e91226114c0e888ed0d2e28c208ec11d00ed0e76033855d0a3504761fa80270239085e02a80bf06ea05d63f587b0817f02fc03b879721660cc41fa811d8e223d8205fc6f91922179c2f28077017e039423990b31f2a1932072c3f5091a2de42c440bf80120fac7b040b7846605d203bc055146a047405b8077017e1c5c42c40bf817e02dc08e80771f5e161410b81d308421cf407286e50739108605b8a67255a047405b8a671636388c01b40bf823a01dc05b8a670b06119c2758585017e04b430c85592306388212eca33134e49dc51240bf823a085c12e4077823a02dc02a80bf0e2e041c21280770c621b64272842119de243c31744259f5e160c2c2846701b633a48c04077817e01dc08e825da3061d5203bc0b7023a1c5c03b8aa30f6d085e5bb80b680ef1c842368ab700ed02fe05f811d016e085c0e9825d084a110c382872108be00da255cfaf0b0a105c0998ad888bf275450c8a33134e28dc46f8b1b099e29e404a86b50d922bbc5128fad169e1962212c0b7042e097421284430e0a106c4ea8a191466269c51b88df1636133c53c86c911ee2892221c21700aa097408e8442884b299c05b425d823a074c05b87ef04ba140c1f3ce6314a1085e05f80b7042e1c8465c4217816e0474868821700aa311210bc6e925d902fe05f811d016e1c8c10b40bf80aa02dc08e80310ea6074c12e8035017d09763aa918307f63794418421786d61eda08ec055146a097402a85d10bce179408e8107042d047612e85e10ba2179c2f285ab016e14144ea89fb143228cc01b8be7099e089c3a987230ee209dc4d389131232) (ReplayFast.packedGroup 6 0x289465b8ba51d5a0a1c14283d90fe200143fa888f114a10340388e870e1616e4410411d830e166a083c1f9138101ce0a5894680a70f7c5bf40178092010c51a80bb002e1c8c711805305962942029c0bb002e1c8c0838160802f02ec12580bb006a01cc0248053020e0474018816103a61c148068f8d04722c6c8898f5f0b06114c6258227002e22cc3b884831225089e01a82450356003200bc04920422fac29c85710896005c27683d6823b047438f82cb1c46091a083c0bb020e093c69f8723044d093e05d8ce50f7e4aea0fcc9b31d5a26f208ec9fd13fe1dc457f811c80e70dd403980490ea6014c4f489fb195a1c7c12d4073817601cc95d4053946a02ec12580490176014c0fc89e9049e074c12f426388b62dea12fca19146e096c318845b1226456a12dca5702d5093e05d824b0092014c71c424b8e3e0b2c113ce2314a107e605d837503f21c7c3db41f980a61d4c0d2c1f900f905ae50c8a33146e3e6451840e5957a066c01540818b720202029c0bb020e014c0729225137d039603e80e50176041c029816b1a7e26fa0b5c4f30a4a012418a8771122602ec4df89a7182234ca072c0bb020e014c4df807386ea1efc3d94053809214941258a3500a60dd405d81a5047e265c7ba870500fa1d4c3b8891312322b8460e80e5044e28c450c8a330b7216d4735816b13aa01cc4b88bd91b861af46a7416b89963c1a072c07d09e61dc44888b6100a60dd4295807501ca41e2029c07d0ea6012411385730ee2244c4718ae100a628c451286c11462286451285b90b6a1b0c7358a7c80a7149402941078f763232039c66d00e502ee2f385e5006e041c3a985e1009202ec69f8315049e280c3b8891315fa05aa127c07d020e1d4c2f08049062a02ec69f85ab14320e241138a370ee2028e2ce89131222246c5918ae116c2235c6188bc71d0e375c2ff86010936028a125c2d10629091e4db82c7130902ee08380490ea6178405d41e3858e26320c2ce8713f5041e0248043146a06141b581e30de21c7c3e48265020e334c3ac820f875a0ecc85b822302260cf20f1c07d03c607e65198a310ee2244c57e8a191f3228da0f5c5fd1355078e0c2819d244a1efc2f3820f0f2106763df8ccc8147046c0518e54830b012402192bc823b4a246078a0281cb0a243b68f75089a0ae203ec04913d1014e1138a33146227a451289fb110e062c3b8891311c61adc36086c3174a0b8c4888b6111da2b847438dd70bf6286473588cd102201f442b889d1bf207743848052817b286c50b8c1512d902ee95d831480ef29044f640558f2a12643c840538d2a135468f404d830a244a024c077009a01242e887c710f5012602a8049009a014c38b8a67084a00da02ac07700aa013441380490b0a014c7d787171c460b2c3a9803123720334877851d01ca037c00680bb03750156029875300621d54024c055009a041c0298049152601343e4807721de1c5c132836b017a1d7c7aa8521086e1472072cce90056097c6a540499526013403b8055020e014c8778717009202f43b38053009240543f940bd99d200ac12f87588093015451a85e700ee013402980bd07d607ac0b38827023a0ce40ce8049042e0f9c006404980ee013402985e7017a0fac0f58827023a0ce41fc83d321de1c5c674802b0376352c0f19295001a147411286230ed601240c3845f1f4e03920f5c24f0ece365c006419da1de1d3c12f81bb005600343b38167042d02f654980bd00aa014c0f59015074102f654987ab009a209c08e83390bce01dc02990ef0e2e01540ce81eb03f233a401581bb03c64a541128631033e02f41d0421781be258a0fcc05303d6047402a8521251601a4237800d1cc60e820f5c4c900ed06763a7825f037605e401590310019047602682a900a7014c02a8077009a041c413811d07f20fd40ce85830f923dcc62584dd171a1d5c1358700833b047402991fd023a0674026882700ee0fac1fc805500a6041c2c18585189600cc01a84dd221a07e47a381eb1212085c0128e2901be1d6c0068b8104dd085e1fc920883d7015403b8053023a1614066819d07f2013441381ea83f301dc08e819d253a3f8a0cec11d00a601340ce8f730e3e1c74552419d80a6436402a87d482eb07d4576411d82ea014e0298077023a44a41fc8bf2823b014c0fc85e50bce00dc02680770cca1c7c0048007023a1484034928b0dde11cc330802909c6435c0ce41f9809a17942f38053006e1c7c0048055023a07e43e48265020e334c23981c283f3015403b8053073a38341d0411d80120134413807701d23e541488375061611cc271848d24ca060a075c23b0611014e2f385e5006e013438f80530f923dda029c0532252033403b83eb001a01341fc8055104e17840758d13023a06ac0f5c2dd135a292435f8a8e83570de40d5828b057104768948e4f009a1c7c03b85e70bca209c12d80e118120cfc12f8d4b0a3903ae029912900ee0fac00686890aba4a8403b855d009a1c7c2f385e50bc2209c1ba825b01c207ac604833f1d220e6405a825f03561d6c21d8f8680a72a4c2f2804d00ee014c3328f751c2e1974376829d0aba14847278f6f0b1211cc005819d04c603ac3e4836b12e503ae2f285211c9e1624239800b00aa013407581f90faa1c7c1bc80bc81d7393c02a8b3f0fa902fe00a874680a7)))) (q (q (ReplayFast.packedGroup 6 0xc843f643958a8a377428e83cb072a42042f1853888bf36fc49d444d99c22aba225c5570a39110e66189c08877350c526443793ee280c2c889f4885b27dc5018591181a27d2206cadb1f950a8615080050533103414c89e0884b3c6428889dd07be28b2210c987069226e2206c29919410f5e4a589f717c226da1cfc9c70b2a26d21cec7d91dad0e561e58b4f0066420212ac1a91fad06866b190190615019e2a280670ef5024e85991be811315141eb406795ea0e742a2866b0cea024c033808f07961462033c7cf0fa21ee40448ddd15820f4c03580670056124c1f7800d04aa068451c42558efa10820d0d21b24ba0e541f38255099e23fc47d889915b62a7c2d58c8f219902263dc87cf0fa215141cf853d0a72022404685ab034228e492e8a9f127230741ca921b07ce095612a921c87cf26ec15d898884ab09545d9439593660aec4c042558d6e095415d89c08343009453490f5004a29a46a285f3096a0e540d0439f80523b1c6ee42ad899e1adc39941a1948e3532049cddd0cea0f2c335839f012606848668ec7004e01b456041a18a8a19ac33a8e2507ce0f2c1cf809515ea1f3c3e887b9073a17cc01a851d012600640368027004a0ffc7c78273001606840e382ad0ed90f9e72d851c879715141e543d78a320e7c1e5c81b157d0e7e2a2839f074300cc09d8b4f21990e7e840851c873b19c43e68dde87331b2c7e743438f56440219ec43500350c9e764862b0dad0c8643c827f0dae18b445f431f82760b0a18ac7fd112613cc6eb85291886000c20642dd80561bd45a542c38bde00142fa42ab82b233d2154c0050fc10a764f48a350a5a27ea14cc4f509e627d2143c035006209840e68b3707550a1666a8a3684df238c7d1818b0d862bf43128b9b1752349c14c8327117e205428083be84c71f3c3c8425f8a0a010a12dc91f1341093e27d8f02848f1e9c3d4813e842700143598181106641d401a8031218107b629c853d0bd217ac028800d006e1c8c49941e78e42105a0ccc9a10b62268a026c21303cd0086002802119c237740214049947200160248043146a013400285d119f601340f68005033229445c88246833340540cc41ed985600120f1c7231c45013651a80050ba207b48a7804d03c600144df82478bba00da0f1c1ed009a078c0ccc199006d08e636286c7102907e61b987b283db28c400287cb137e07b400287c7146507b60fc81ed0d7223e48fa41f983f228c2113c6cf1df907e600287cb137e00143e38a3303da07e4163898d06e63fbc47c80050ba22a5c66b8313198229920fcc005009a174470d404d800a1744026822703f228d2113c3790f6507e602680050ba229441b587b283db28dc73c8004809b28d400287bd0f961f1c51b804d0ee106960a983b28333179c62f40bb8e3e304a002c0490086001203ec9830586259a038c9ed00ee062200bc8751209001651a80050176005c8418cad033201c40fc8ad91a460aaa038c0710176001400b9083195a06641b4807d19f60d040248585019a1dc44898afd10ea1b7c4d74199817600140f68ad90a7206642a8831e833302ec002801700e2420c3d7819903a607b45df84690a722b641138cad073e069405c8089001a356c0cb81ce844f02ec002801700e2420c3d781990f92012403e8e3883f302ec78541ed81763c2c00b4199a10639246564161937e2754740897080fb005c00280bb163630442c184b315b2023c812407181762c6c00b908321b1005e0028017017600dc0b0807d06f6025456c81ed00e2069203ec0bb000a005c01b807d15de04cc2c2407d800a02ec00b803702c22ebc03e8a5106da32b40f681a503a610446c585851cb2003409980db08ce1a6c29d802b085a066433041ed848e12aa03ec161009201f405d8017006e29441b681f8834b01242b88f1080fb005c01b905f0176005c002816100fa074c0248cad047207b431881a5106107b60028017006e089c04a8ad900e2005c0028161041200dc113809515b2101c02481ed0ee1092e51990271449089e0b080051a7e005c01b822715de023416e422782c202ec0028d3f002e00dc11382dd048f0234772422782c2089c3b842398d36160a113c0490412101c0f6c91913d2226c51989d51432306c5124161800a02ec00b803718da1ecc65687290f924aea038c41103d900160248071062a001453389fb009202ec002807102c2089c4f481d3047109167478a63064108e63188a1904c628da113c161000a012405d822704720da40fc42398176005c002822702c244143db8f150f65089e00b8a5118c60124002816114a202ec0fcce3903d71f2444b41618176001467d8160834b38046e4865882c3058400b9105000a058405d8017006e3ebc0d286390a050696608911b077646a20b0c0051a7e2942038c071000901f655189f080e302ec00b8db3158d001651a816100e202ec5c587c9000a0692038c071000a01f451b877112262bf450c859d0a361e1a038c0bb02c20d8c038929f0f921eca0cec0d705e105860b08a3482d70f7c5124161800a01f44df8a370ffe2862038c049000a1dc44898afd0e5e05ac4f44005809202ec95e92251822067418a80050de222cc0f58b7a800b27ec0248017257a48943df872f1b3e067418a8771006e125c4888b61122615cc4f48a19134e23b44718a3109e6) (q (ReplayFast.packedGroup 6 0x2872362c0751e7d19262af806d0a3a01ac72346478b6e22b457088b115b6051c4688c31191215c471f45f581d219ea257c5190a3a44a41fa8a4e88af156c362445581d219c40218557158903a6021806d0df203a433a80b5000a01b45578a1904ba2cea19dcbb3146509768e68a3924ba27546688a3281d301b402191cd000a0cec50c8af713f603a43bb87e714721154827893515fa23b4512925d116628c412e84af0d251156002806d13f628648e68a39209e24dc5a4855f0a320f4c401433b8086155c3bd4165a5b20cea074c06d146d02c671d864880db010c3e6800500da115c3e780b101d214642af855b1c4216ac0b28a38852304546f940e9816201b43e680052252033451c89a724ba1152058c06d1cea115a036cd79137e28c403687cd146501b626187cf0f9a001405885450abe0a442908e211c9e17c474f85f520be03a40368f6f0c8e0094186915703e903a600380e88c8f01b47b78e688523130c058855b0abe01243e787cd225203841488e250b0616ac0b2d2fb1276235c25940b18092130c3e78d790f9a146428e83d3225203840738e4f02ca0a440588921197e38942c185ab1d6a2892058c0490a3244a407082910e0e02c463d8a248163147428c91291c9e02c426187cf0092039c6bc80e102ca0a441e987070c8e3a14614877b0fc619d44b7896d23ae3522323cf8700ce0aec4af429187f61bd485a40e9800a03a41488a971d3e17c42fa905f0745130e021876f0f2a157c85984c30c8d013e144837303f21ec425e91230e52426411f8aed06220cc402780ec91bf1f7450c48cd8e1e081a463c58d0935224e3358892916f33547da45c18b8215f245acb9f0a1a13544a848a384a2250a2f4c5e920a52256469892905e6225244ecbf91e35225e4da8b9f1289225652289c712b6288461389dc902f205c50d48898d72140a40bc81713d5216687b861a89c726fc4a98a0b146627a450c87ed13aa1ffc2c68888864f019c3e680430daa19ac5b684e310b226fc4a98a0b146627a43f687ff0b1a2b8419388d1196a309c4ea48938c6a447a447c5b102963f42444cb55184d21ee45887fe90b319ac2718a18864f1f3427a858d10b216c44578327138521663dc8df6906b32d43dc8a38904f24dc410c8b110371ffc4f4481792aa374c50647ff92a6282c6db8a188ffb09f43b447ef98d228923f6cde314151fae50284fb14291f964ce89f28f9b1bc43e687e18ce246a23e6c7cd0eed1eee3d8813d0f5d1eb601b82c30e3e2ab2048c091001913be277856a8d3f1a7c4fd40c3800a030a251c7c51fb900be25181dd10ba228c01785c51cd911d601884748f5702ec3ad426584ca0dac1d947a98ee222d45ac47a78aa2294a3ccc289075605cc108830882e70a240b982708ecf0994895475b97161774856475586d230442ee87b10bb625e226ac4d512911d4e2028bd08e7b1f5c3cc445f88be39f239bd013202a3152393c7b90a151c7603d84828e2b152c84a47118ef61ddc2a587e680e701cc4d94087810e2fb2380c5db21751bb63dc86df8f661ec489186db897a0b0a36ac7d1194d0ed631886d91b6908de1d783b5046e09c2369c92f096e1ab2365c6310efa2d7c6e78291124d1b163bd87790cde1f9a05bc7570eb2137c49780b70d5d1b068358e588d7b1f3c67843859d9e1e0a0dbc033070906c636d8a370e2e28e438d8719006e1c1435a834103620d840db89a70d6a247a0d8c34103611a8e1b78f128d3f16fc50544b184c615941208eeb0f662df439084b119223a54760432795c223445f18ca5064d126e51989d50936289234bc9d918d228a234ac8d71ce119e645789528ccb22bc4a5465d936e25fc54689448ca726e450388af1299193e2d88bfe8c9b155c871851d1c264a12257c28906ba07447778a370d0628cc35b82e307120a944cb830906260ca43c289291246239456d8c1512e212bc4fd92fb06ae171c2e4864c895f0eec48e800d0d0212ba326c22d10f901de4f989e513c601dc7f8462f9f663e72315c1f1189118763ef88c68c2b25744a68483129517f648087368913122435540db81b616222fdc15f0ac633f22f7c9ef0b2a28422f3c3af0766207c95345e592960b6616c89688bc3283c4ff8957143a29142d6814b0b223cea07fc5b119be15c407f412b8ac6005409545d19e6a2b3c79f45c19106248a2b8c79f04621e8a296c66b1e6114463368b468a07133c2c8818889db17743e18b9109d300dc2ed901089c7152c30a44dd93720b344b540f181e2059c08b4385806a0e1226ac3df128d132658a88ce8927124c28c44b392a628cc50c8bc313a912ae28c851d0926293a24dcbe316aa31a224cc7c51722404c246cf7b006d12163648cbc889f274c35b89d6868b1b843188e6e82870874139412b89ce19cc227407984da19cc64f401781a2050c1a285c100f2005c09544839e7e16fc6dc447d86d20ada239c5ad116d11a613d8de087ab1384688437f8ef21dec33887e6864f26cc28285f9128e0c9c00287b9139e27744e58dd316862e5a193c9df136614144a38043139e13d42c685b1115d0c8635e8e968537205c3cf41038fba15841bf403f95fa2b8427a8f1b0f0614341068103090a2044011888b11e60f5401f829b06420c9c45f403f800600fc7dc43d595c213d428683d506432b8428684850846) (ReplayFast.packedGroup 6 0x6243bc87e702b2032c02b8f18831324b446b892315b6154c8c38d5914321e7c11889fb04e235f446c8df51ca905de0288a3882bb06cc02886e51c861b8c36c8177147205743ee8251134e42dc11b41778dc228dc02886e102ee01a435a8dfb147206240cc87a3126a2bf450c8cbd141506660348d590a8a146432886cb03310626142878312462b6c6e387a282ef06cc02886e100d21b9472186e30db21ad43188341031205dc113822f0466466485b8cb30a4e373c1fe920f078a0eac27882850d6a0504085815111d207bc34e8037097e16ac8208271925a235c3008a18846708bc113817703120d040d9805100d2390c37086d90fba2bec0ae82330fca28dc220897a84671b9437186d90c6242dc65983b11b9e09c47768233241e1aca117c22702ee06241a081b300a201a43728e430dc61b8436c86310ca208bc85b85cd02ba1f7411b45cda16e1ad414285270756042c0a8830b11d22a1c0f786a1006e2a6c20a8299146e1e0c41089288a4f0a141388eed046600d401883090d6617cc5c9845318420a646ac8a37070a282a117c34109da08bc8cc815d046d08be2768113076609c401a803109d646643108ec10a9617da113c6d902ee006c1a081b300a21b9472186e302b2089c11784ed075e0454411919889db1f748cc422fa16e0eac11b827104661dcc1868a4f1d41089e0d98e4302b205dc00d818906821b8403480510dca1b8c36c863121562db41428d590532089c85b85cd0756331c138823311d1089e3f29167045e48120bbc1b3068219a4113818900a201a437086b50c62236c2b0854f02ed089e3718631216e089a220c251114648044be89a10b2a2f6a0bbc17722cd089e6598b5f160e2a1a0bbc177146d062646e86d90dc6390c0d9822700a201a437086b50311089e3ee855702ba3b120c4ca37147228cc50c807d93aa23142678783031224b43ce8f9080a3089c03e80510eea1f140d9405180fa1b8403484ed00a21b6435a8c35088113be4dc84f5136911061428a3714320e564df8d7f1ea2326453b409f997a2d0c44b407d80d213b402886d90bc201f42a9849909c501f62f0822700a213b403486e51c861b8c37086d90d6a18c403e91a90f8a2e4413885e480fb28cc142809f072a01f44fd89bf146e14dc494892b125a22642208c1d11ae275450c8be30a4e133c7548bb10852431c301409f8ad61f145c8815919b209c411b83b3022a0db42778037013e001c69a45e18cd23cc42f045e58f8a3a9c25190b7178a1b6a2f0c56722e1089e37286e30dc21b648d487c517220da4138820e842728844e3814b12b507b6328877a80a318c402882130eda151414581ec8427089c02888dd09da1b943188c290eda398c146800d07e6373c3b982130e421a6c20d8dac8427084c3d8846b18b5089e02886310eda398c0f6c519051a249a0f3cbb317b226ca0c0c5e11385014646e80690dc618c4113876d0a8a14641e583f300a200340f6818120de079c3594537920e1e22220cb6314323ccc50542278dc2390c03484ed044e1f14220850b8abe13da220c6b50882142a04dcf8b0135142e2f289b6888328dc6ca8da7172a14dc45c424993a2273c4a3898113661644239422789da01a437086d90d6a110411387b10e0a28dc51989d51416140c50c4227849213b43728631044e0d8c5c8836d006e1c843d784b504261db2113d1710abe089c3ba44ed8f8610c427684e9a02a0dec27444ed8f86390c37186d909da056c2b2850b0c3513b627687f28c071e0c57e8a190f1a275203ec07d13691736957811688631f0c3d987b10e461c021cac8b11252180a0b0c16114310b262df8985069226da124c5451bbe089e3288518842f253c2d8894c83f744e44f441b3a05e26fa0bbc2851ab20a640bb92a51f6e1f920bbd187050a2dc206fc6e1146d01a637089010d6a0924721806901be13dc2af8a3480d301a406fc043146901a637086d900d2240435a86310386037c51a81770d0239ca0bbc005134e28dc51c851b228e094417c834106a226341dd911a81bf24040e180050dc201a401a8a3511ba105c0bb85f1146e24040e18e430b0a037c0068e5f019a001435a89a7147226341a88d0a82ef151456083951cc64a4a034c64d146a1b940fd914d0d8200dc32686e11c8624040e18e4521be00641548177001a037c03485850a421474305860d0cae085c19c82d5036644b44b841b383660b220bbc6e503f6453436080371c86193472290df05522d7c0bb801917064a0a0fdc64d0dc21b6448086b5044e291452181fb1355089e218864d000a1b844808e4301e6269c4f48a37147227ec8ad891312222bf456d88fb1d5e089c7478a7d1b46321a218ce43245e1734218858508de392a218c9011c8617348a685850216240c2e6858500162414432854d1e2214e430c84311d99241629d853f0a92105a481c631235d070e23783f3038519363728903000e1932481c6e51206193632680429207390c72f804321be112c7218111229a1b8c36c806f11ba155c27586210fba1fca480ce4301c2162423788ff950e2d7a47dc4f3028d23e60af85630c3123de3b582b502fe3c8a051c91101462b6c2b84713811e006c38948f38fba326a30dc61b0c42176c27548039c4a200a327c5910c9d200e48b8f670d5503460688a7c8edf00143e18a0f0b22))) (q (ReplayFast.packedGroup 6 0x1f0c12483790e0208fc3e68431194e12c43bb44318aca422a11fc1fb04921f0c21e8369047e155c2b0856522e2269c65388b3066e473451b89bf144a27a47d8892911ca1d0a083cafd11c63ec408389b4849315945a4423f83f60d8c4df856506e62b320fdc54b0aae15842b287c308623b0c32487b104921ecc89187010bb6090c11f86130f360a843d985ab03c622e457089e903f628dc4a990af161628941ef82bf130107ee3cd82a103f5184e1448613213107ee3bf800513d2254c0fd8ba1115a2d847f781e28c933b0c21885570ac215943e180050c9a1dfc4ea89e912a607ec28d82d30c92194e65389708c9b10c43cd854b0aae0a842b085650f8628dc4ea89e912a61e4435a805f0ca619344738a248c9b159432646538aca22cc326c6f7194e45c2324ca2523420f7c826878a84931f0c8c682488c37152c0694475961e186c4b842418fb611d439282411e3a12f418f461b8c1641a2306c5ab2199182e2af92110fc21dea301c5d5221917662ec8f828bef16547da45f5816a2aba2f5d0bf018d02fe2a88015017e2e140a98dd91aa600da2f2c7df04da139c82845c589be1712246d0670bd21232206c40d1245178638087ae8b9b12e478545c789f6164468b85288b8b1f2465845b58eb233dc396454d8b2a00fa28ac5c91f8905ae0b58bb489031c043da442b8af61a3445f4133885604cc003442b875204cc076419187be1d8c7d38b9d031e06440c58de91016204424384810a2a10ac02f80128a6f1dc457f8f0c8a4f1534529434d8b8a0d32292c15f0fbe2c4a285c3231e3504e62ab8af8813304e404c45038abe3f52277c5bd0d990e6626783b71e0e1cec387881d073111ce2e38b168883154c389443d89d210c21fec66315890f3e90683ca873f2fe461343378f8232a2148c56715c5086e2af84f700da192428c851d254229a41488337016a086c41881cf002a38921bdc15f07650ce62678bb30e761274115881c851b119483d427186d20eb212dc5bd023e180201fcae1007e3c62124c7010f6508de35c87070a0508ce27584ad0baa14e2117c54d1bb1089e51289d5146e27a47ec8a18842f13ec48a42138f721ec20f6cd7f1431013e002804e83c714945ca41b98f9a1bb2084c71b02110666484928c831304dc1e741818bea0aa20bbc00b112505ce1458b3c82bb038c21e415b85121a8a077c00514150376839806c801b037400640e381c60032032c0650019012e025800c807300e40064009801203ba076c00901d9001e00380ec8133001c04c41219292253478d895a82170e7c4dc40f19ca6044442c40cb9e422eca041c03500620b0c0f1406f8f9640543ad403b80d2390c07986e10db21ad4341805100fa01bc01d8a370cd6100c06540778d6a1b643708e4301e601a4028807d0d0601bc01d87c3194d00ee4f4807714660a1414c803b01061e0c494892b1162307407883e3137e048450c85b90b5a16d408589ce824327d44fb89cd0b6616bc085cfbf076e2ec2078c2990a1e2a745cf894b173e16b44a64083942628842d68a0280770a148208a3700ee28cc14280f114320a64152892d11ae17fc5f184c7112224a4458850d125a235c13b86010a1e248c4418b630ca60f5c1c2857d1e6600ec0228c4108ba04840418839114903c650c8a33125a235c1428be313aa0f8c3f94077850a18f41c4852d146e1e0c4fd89e91ab2286449688d712522d8c458828505322f4c294852b00ee09c4022827718e6046c1f2814d10a2222a03bc285053228dc3c189e9125222c45cf406f80fa014433580691c861b8436c86b50c622db40858285146e056c6538d030a9e1e0c494892d1162235c037849900ed027e0c4895c80df0a145b68a3718521f9c19c876d051a1d9403780f1013e0dec2f587b70e0a0b3c51989470a0625320adc6e100d201f408580510cd62db436c86b502b612643f9409f937213bc04f415b850a19ac5b68783125224b445888d71a0a01de03b815b142a25746e98a2282b706640c4410b80a219ac38a86e10db22bec388407d80a219ac57b8e430a16014403e85571a0501f602888dd0cd601a437086d90d6a01f47988a371466356450c8a0b0b2232f434a892c80fb01f43188c2911ba01a437086d90d6a06043b2815d02b605cc0858947059e26ca0b9c8d115fa28dc2c8853682b7284c4e789b9129a096c0a581b880fb237403486e10db21ad403e8181143205740ad8a0a82bb280c21b89cd129626dc2678eb082b713ec2d68b9516c6234c085824913b9042e2d684cf17a218142c8821280fb2864370806900a214b451b8d590d6a282c65e892912462d8c56d807d140a1fac869407d91ba01a436c86b5230e01f451940c98b2213ec23940518dc228dc31886d900d201440ae80c91852042c0bb86b502b6490c0b985bf04a226820b9c907197605f2085c6d90dc6390c028815d01921b947a5810b2331056e2a281ed0a31032637080c9146d042e1ae8ed9216e042c0b983aa819301a435a80c907c6032e4f48a0b12a6017c31740c993d21b6400d817702ba1b8403480511c861ad4065821714163e744948b6312a615940ad8e8501921b144fd42178d6a01a402f862f1415032e1428783125222c4065819980be3c6450540cb850a1e0c49688d70312032c5054189928e253c10b8de6819724a4458828501e6) (q (ReplayFast.packedGroup 6 0x2bf456b891f0d6a335c5058a3102f23a3223cc043141627a457e831d1e35025e23c809713d20e248d484790ce20e2452e9024812f0e2457e831d0a0a3c5c1678f1b00862bf418e877f09ba281c04b81208b532bf45cb8875068e46d407d8a5f090e09f400e88bf0bf215dc2d445cd8b5e147223ccafd172e21d41a391b501f6297c2438d2b04fa38dc433831d08f200f440c881510222174416883d059e018c82a850901ae00b46b288be88f30a8c166816d1466206453084788b8741c4338826d0abe156c3e945af80ae0a8c0c3859b0cc218c494e40c58c8203122cfc77112262b842118b730b3e3a8a1c3c3870d121622263c4c70b5e17fa16dc63105b6166a289ce590586160a23cc855032510ee21d87871499036e08a80db08de488a1edc00b0c720f6a10fc21f14d90b6e0cb819b05b511c676d82b30d02389c2e6853e87c3464c2c483e10a3d0b263cf82c90f41117636491390f0509fe2be86c90f06248c56d892911621e7c3d185710e1a048c52d889f04fe11e41ec845c84ff2964289803d174d0146021827f146e09fc21084710fba0a1402883e3147234146ac92fb126e24d44588afd2476205a238c6690eed10861f1917085930b24210444389c20fdc22840518c6219a402880430cb6196446583f707da0f6a13fc6691472010c22184710b8617644b8841f04fe27a22ecc9e9088628642ec88b10fda1ffa2ecc8d312a6282c44789be8b8718c441886e11196196436986b08b732f4c1e985ff21223a1a2d9c93b11ae24dc5b188b117a6133402284231b1e3642238cd7908e114ee3348af288e3269c6fd84438cd21f3c7a2442b87e623fa214c51d0a3201ac5348c0a83831514866853d027607021eec135000d0f6e35686b1096e11c2140d257061109fe0368a0b143206d4282863d147213d42d8858d20960f8c2208125139a24dc49a8d9116c622f4140827f1d0e35c42bd439f8fba329a148c66915ed089e02f88e68023497451c8011044e28dc3dc8776844f497451c80111e6226fc519925d147207ec50c80050522282c1ed8953073e052c4fd85ad0c02234457e822687b726fc92e8a3903f600141488b97235224b446b83db114227521edd25d146628e40088005141607ec50c829117a22db44fd439f80222012190c4430c010a464628a18844f2e5c96e8d2083db16dc7a986010e6231044948baa82df155c3e7877880234974008806d14721ee40f6816f146628c450589fb131a13ec148827b057e254c62383210cea089c4228970852305bc4fd801100da282c27d81ed131a28e40fd8a1914621c143dc87bb187e0b0c24b8213068216ac2e189a718b20a4445c88bd057e254c62389e90b1a10aa148c06d141613ec5198a310e16093c4a98291188e27544f48f33010210242c6807f103a296c3f8862d11ea211c5da88ad11860f6c2cf8dbc82df05bc008832714721c141098c3f163e0dac8d4416f80221c1451c8213187e2c7c1b587b906ea05ba1cac58d0d2d07b63828a3900221ee41098c3f18260da458f81ed1da628cc62382a1064300443828c3f0b5607ec03689d51432133c5188a0b137e27ec4f48321179e163451288d111aa19ac45e8c1d0af61a1c53b4321899e282c4fd8dc113d107b600887b903da329c382821306d20dcc0b742278cd228920f6c0110e0a084c1b4917082df1ee402a40fd937216444e34011a4ba28dc519816f0cd628e400281fb002228645188a0b0d7216441ca401182de19ac29d8a3313aa28dc92e8a39146225c450581fb0e121c2c50c81ed0b2203f47f489530022303c494892d1132235c2148bd10bfe101c30689fa81fb282c2c886b90fda27a46b78929125624b461b88b1183a235c1ed8f1906422f8c30385b301fa29f20b7c53b146628dc92e91cd0cf606040da839f071222cc4ea8a39144a282c0fd8a19044e16442428a59100230d41ee816f18a10e7e92e8a3713aa47341cf88b31472282c4df895303f628641138cbd0b22311c49688d717a227ec15d898d011e0d0c6ed439f9472282c4df81fb143232f42c8839e8a7728cc5188669146e497433a8a39144a25c400281fb14162864242892911ca20da293c2891a2a30a473191b72326056c2c48e9f006e417c617451f8a3e266495f451f81ce2a6223fc7071b050ce671380370dd606a423f422b9c9e0682101c7330e76080c115886282df133c495892d183a235c399873b040608ac43182571cca21842dc8338823b09f43b8891310ce2bf42828c07123e335c5ef86b50d921b3c4e089bd0c6205bc0828599054604744dc416f937a2704318827d0ee2244c43a8811102a215c416885302de141e16b814882df26f413e87711226219c15182d5030e064c2cd816f1b5626e20a4c0630002052221ece531c2629440b990be864b164419243758f5e1ec41ba8b1e886318cc9064379820e0de43ee9024856f3f547f692928383420428383ff0a3d041e35e88f30a76041c325854b0bb208bc2ea80a6820f28dc4d3843d03f6201c479853b0a961de45198569131a17640478527045e10c471e85ab0baa07045a78fad006e0adc87e8341157208f480586b3020e24d43d2453b900e10f433d44b1822a0c3221ec54b1a06006c1bc87dd0862023c0d9443196ea14ea1bcc54b0ef107ee3e181fb0ef109262cc8814847f2b9c3fe41fb83f6) (ReplayFast.packedGroup 6 0x15dc1df80d7142217e408c81790b0a3a7c0dd82c3006e483476d411d95fa0c743c3891f090e034443a827d105220bc41e87fb1176080471b8a2f05e20d542bb80d680b3219c13e831d05462bf43c38105123e121c04b88bf023a0b5c02c8a2b02ab3b243a2411d84fa2bf448f91a10d06219c18e82a3023a28920a4cf1b00c5047657e831d0f0e041448f848710ea09f445d88790ff62064421882f10ba05241a7859502a9031651980a581a2025c43a886715fa0c743bf827d05c61cbc48f878719ae2f7c35a84870d920474282819d0ae6166406282a300ae29ec3fd8819105e21740a482d7014a0b4c525910f145635544bb86310a2208e44ed8a0109f6075c70785d0818b067443a8afd063a03443978cd717be1e1c48f84870b32206442e83b50aee215413e88bf018a016c51c419d833a0b540f943538bf20efa0f9c19d03e62bf448f86c9063a1e1c5ef8cd710ea10e2122c6310b350676171877f15fa025c397891f0d6a1b2418e8787023a14142438bdf19ae21d4433827d1422443c51581790c620aa432d8187054604143fd8819105e21740a482bf1c32264a08ecafd012e0dac068872f13de091442b883d1e1a292c08e831d0f0e247c43a886704fa016c1a982a30a1201740aa88bf033a0bba1b5c11d15fa0344397891f0d922f7c18e8cd70f0e21d40f9836b13e6016c21cc35301f63a741da816d1e1e216a1a9cafd123e1b2418e8787090e2f7c66b887504fa1fec40c831f1086215442e88bf03260ed4023835286d707cc57e891f0d920c743c3848717be335c43a827d1e1a091440c883d10ae21541da82d5032600041a9c16d1c21055657e8f0d063a1e1c48f887504fa142402e88bf01ae048c0aa41f395fa0c740688787123e121c5ef8cd710ea219c13e82a305ae04143fd8819108620bc42e81490a12017445f8155147206761a983551aca06720aacd2b236a13746b2411d95fa0c7404b80d10e5e1e1c48f848717be335c43a886704fa15cc78d85990bde27cc3fd8819102a20bc42e805b0212141c151410995fa0c743c38599123e121c43a827d03e60daa068cafd000a04240688155023a09920edc1db1a550ed618e827d05de3a7411681da823b0c743c3891f0efe0b446ae82d71386042c4a286c90ab226f421e811d136d0dae18f88be8473394c2f7415584ca042457e831d02aa1f2c16a82d712e208e4380836b04c20ecc0af8955202a407211cc2c10f9600145c5901d130e3aac78d8f3c82ab04243e580d115fa0c743bf82e319ae0b5416082d712ea26444ab836902be179c89681550e0200dc1be848081fb2bf418e891f0f0e166407e40d182122bf448f86b5076a034434191a104ca1f1c16a897104da199c2e287590e3e00dc1b68f4281fb08e42438875063a09f407e81f3117d0ed604b92bc84cb025c51a40fd8c5a1b1c07e4205875a44dc10741eb93ce165450440d18212025c068810903b31f1c38b81d906d617820ecc7170f8e07ac24088a904c903463e38a3d01a20b5c0af895481a328f416a82c112e2263c1b48b12819f21d469591b503b2033c06840fd90ea375434580fc83e715dc280816d1d39042618e8afd021203ba07ecd6b05e1025e04b80fd15fa247c8d0804903f621d423c86b5040a07cc3648a17109a282218fc20b21d60312102c1fb0f8243245b587170f620d0409e8d2b03a21abc18d84b51bba1eb204bc0971471012604b804881fb025c0248a0b063a025c07e820503f638ac16dc5911431081657e8ae10efe285421d85570a9615944f9859504090a0e3d887250e420c7a07ec09715fa28e400281fb0ef6198c07e81f3943a213450740fd81fa2bf418e809714721e1c0fd877f000a0a147098cd71d1a348207ec77b03e6025c57e831d0efe19ac51c80490f0e07ec81780fd137507ce04b8c351471042656b8a18812f025c4df81091e9611e20efc43912be0afc49f410988f2025c16d810913761f6c0ef8ca912d9077e1698c47129d042616d8479012e21d457e831d0efe09f4671891f0f0e1ad424381090c7a077c0c3820b18ca0ed440c8855003a06d42e1819301fa05b470f912883bf0b6c0848afd063a247c35a8479012e219c13e82a300ae237429083fb137e198c3ed876104da0072084cafd063a1e1c48f84870d6a338c56b82db0e5e11e404b886704fa46843418109137a28243ed8f7104160a8c02b8521016a1dda084cafd123e4684341831d0f0e121c6718ad705b611e404b88bb021226e440c87fb0fb6217441781df030e063c2e1896a83bf141443a8867063a09f4151814905a632a44b5410995fa247c8d0831d0d6a0b6c23c886704fa0b8c0bc81df0546015c2908ac10a3a02d42ad83ff1c4a04248c180270052144c2c48e59097a3f1c0f9831a83bf2bf448f86b5063a1e1c0bc847911761a0c2438ce315ae025c43a827d030e063c0c5864110321fec42e8843069e03342c285ab05061764731803901ae00b41aa81df1a550a0e1a882831a56011c2d745d992fe170c4af42db95fa0b6c93b8a328b5f076c26ec02d01ad0b6e50c8afd063a1e6c48f86b508f2219c13e82e315ae289400e866b15ee282c2d7852107f60fcc26e863105b6196c68c85f121a9137623c8afd063a0b8c56b84dd003a19ac505827d10ce247c35a85af0a4221d49228c95019a44a226eca33063a))))) (q (q (q (ReplayFast.packedGroup 6 0x75e339844683271f242f48192838715c46188e568377145443e419d8b2a13d436483850f06248c56d8883179609fa0cdc5150629065e2a68b7a83270b2c01b41718f621ebc8e38b1e81772e2c05d8b1e8293164465e87870af615f4106847b01f23dc2090c9e10b1a27da08ec1f103d2038c06c8465005504260848994821704740858a6103d504768148782823333141af86ac82133ffc4c5410584da400a07ec00d005503ee0af85630cda17ec00a8cf51f26022c221802b022a0a1c01b84db1aa623e2079c4b91c4d035e1b48c110f62069425e86db1f1a444a068c6671689033e7f28908818b0a2485440b78abe376c742813114dd02961f5851880c70b7c3b84047903e04ca020c22904ad00b60008b7a803b2c94015400f88de2a1a000c0d114722bf400781b5005a3c34000400f803a003c6ae402d803a2bf418e8097001e1e1c48f86b5008221d4433827d05c606d400085a301f616641778e9d05ae1f5416889b9068205b44a289b513760aa42ac882b136e033c2e6926a80032bf448f831d0f0e121c020820b10ea09f43fd831f1086000200ecafd012e003c48f831d0f0e121c020820b014a21d413e89c5068e34ac8da816d01f620643fd881111e2232400e88bf0aee37a401681b50b51007610586410d161b5a007c0a5001e018c020887515fa0c7448f87870416121c00e80471a5605b405b81b5031e3dc4345804115fa247c18e8787090e082c40880d104fa03f445f8dfb1bd20d4a05bcafd123e0c743c384870082082c40a827d063e042401688be808f010457e891f063a1e1c243820b00c6003c00e87fb10e2025c050838906a2047200ec097014a290c43a831d0efe09f417180f30b4603ec50f82ef0fbe057c1a08580801f018c1c48041030e029404b887515fa0c7413e891f0f0e1ad41058487018a00742d18f0d0b3203ec16a82ef1d3a25c41a0816d04da02dc0cb8a0713ca0aa441581cf200a27dc00789d1019e1dc450b81931232198442a889b07a622ac213401d95fa247c18e8787090e0104105887504fa1fec4218119003a06d418f8001917e0414016800102da0bb4178835501ad00b60208afd123e082c18e8787090e206442e881510a61fec421887504fa064c5d4834f008e035c016812303b504660208afd123e0c743c3848704162044062806310ea09f42fc87df02be0b5418f88bf12e22c4c1a08d2b236a05b42bb8de9077d033e105887515fa2ea4320834f117e217427f84fd0ff1018e052809700c6290c16b895680c7018c067801d036a046408282d7129904660318097019e00741368afd063a1e1c48f86b50082061c15481190292048470e87d28293167416b894e82430b5c4a44119819e407457e809700c6247c35a831d0f0e46840bc80cf003a0aa413684870082082c0c3827d121207240d3803905ae253c4a88ce30316190440a87f5117e13f44a5920d08e1033e57e80970efe018c48f831d0f0e121c020820b0d6a061c068887504fa25646aa8a1f05523c5c67189ef103221740678977063e09b445f82bf1326073c0e48019034e387451586bf03162ea40bc834f00720462067c1b51bf5018e04b8a350242033c3bf82e305aa1f7c80e806312e104860908264820b010457e891f04160c743c3848702120922067c7df09be04140908097092e00cc02080a515fa0c7448f87870d6a121c10582a9142216646d180cf147a3dc4675818f0eba09b44bb41218082029404b8afd063a247c3c3848704160aa416b894d01fa16647b88815031e0422082c4df00661f7c0208187012e2bf41718265123e1ad467b875704d61c6425e84b70976468430e81050cc200ac1f883f70ada04842c38fc7075214fa090cafd063a1dfc16b8120820b137c3ef810519ee198413583fb0c3a00aa082c61d0ddd018e1368e27076608140ab85e5006e00643a3405989be33dc3af8cf90e810106433827d063a0a8c052887515fa247c3c38487020a016431e804100c61fec7b88843105e099416b88bf0d160bb41788123007a052406b406390ce09f418e82a315fa1e1c082891f01a2025c43a82011c6e0bc4091803d00c6165429980d7108221bc0b88a4b06a20d1c08e417190ce09f418e8afd0f0e21d448f8e3700c614cc2ce85050d8e07f402c80c501a21dfc16a82d112e2199c0cd894f12aa04844a284e502e21b0401b419b86820b8c8b18525256e272205bc2d512e20b040cd406390ce09f418e82a310ea2bf448f820105e200f40668e3702460d04363804100b21e1c08286b5018a015c3bf826505aa0b4416082d7117e25c40318623105220f406b857315ae02dc0cdc98912fe149480e40b7816e25244da85250509065e3ef837a816f199c171865b0cb2065c1f98909244621dc048894f12aa251467587df016d04766d082e080830164433827d063a0a8c57e8787020a247c06280a501a2025c43a82e30a12010408e86c7040238dc17881230aee035c420882d00c60b5c15f8a3d13de28444c986310386386208ec0410a1218f408284870d6a015c3fd8f71105e1a0c03180a105ae0afc16782d313de264c4e2897704da199c290851d07e60fec1fc890900321d1c0e785b50336065c3ef802b1aaa15bc725920d24450166433827d063a0a8c57e8787020a025c02c85090082047403182d7146904663fd8843019a) (q (ReplayFast.packedGroup 6 0x8342be80f91276235c028863d018603dc1dc8023111607ac1f240f7807624dc4588a1909ea45f2061c03b126a1cbc2a6403b943228e42d884f500a21674061850d07a600ec41d8400807728e43cf870525f618c401d86590cbe1ab433588ca807b00f407b80d4818728e42d884f50b3a22b4458888312521e0c3c3820d0afa03e42bd847b0f461e7c2b88123094a29f2028c05104be282c4c68a19147216c427a859d03da24dc49a893b11622bf445e88d70f0606543c3857b0afa11ec34180f9041a030c0a441ed943228e42d884f50b3a1e8c3cf8d1d06821c144d381ed115a22c444189290af615f43c181950f0e114c06686b5062624920f6ca190b3a1fbc4ea419d80222ff40ca414993a62f8c7b840c398d22752028ca190186077c02890e90365014651c85050086282c2d880510339030e6528a19147214140218a0b0b6213d406186750b3a05241c4898d13f609ec5ed864712a628942b3829b0c7e23442dc4149994a228412440c387c607b43978b0f0c7a286451c85050b3a030c50584f50b620afc4a2889712fe017c45688b104f618bc56d888312520e3c3cf868502910afe2ce8b97081a4112124ca391432167412441ed87c61dfc51c8a190b3a07b43f3853b04930aac32e8b97059e41144918b69129507b61f18675083e28641c482490a9e0aac31e8a390b3a28cc0f68631079a4bec35c85b313f907b631e859d057e25044c285b308b607b45dc42bf8c7a167415f805f00c2252c2d9845b1772337c2b888d10e1a38fa15fc59d057e252c2798647178d07e625187c503f203145a084bd202d0bfe0218a0a85df141445b8a0a84c70bbc0fc423f8632282a113c227146e1af48114227946e0bfc35e87cf047e0e0c13184c307d205bc35a8a0b07420e944d98945138226f411389b4874b130c196804687431f3c2618a0b04c61ad41c183e902de1af41d2827b07410e964c7898b128226044c182278c4a089a1d0c3e902de0e0c4f487cf0986282c13186b507420e9466689b287431f3c1f483a0874b22cc54a43a1999a26f21c8c4fb13f508fe51b82ff137e08fc37b8a24847f1f3c75c89a713d203745058f4f0d7a1f3427a823f12aa255c26a827d227508fe4ea80dd141613d431e8f4f07be22cc02f823e870f40d451c422789ea089a17fd05b146d0ad647588090af211fa14dc8b916c62b8449b8bd30a1e0f6414d4163869a15c452d40eb82fe03ac0d640b58a8a03a457b837f1cc637741e780b5056a0fbc7638ded05fe058c06d91d8870b113409c42499e02340c124436d86da0a0c66c436d86d21f140fd86de85c30b843db436b994e37ea1acc10f02650d5631880770cb50d4e2db85ad01de28e2155d1731432001450582a98b5a27ea0d2c36d0349079e0f38bb312c9003e72380e11b36003c28f4101820241cc58e8a348433306450c41019a7e1bc45198a390de2073405090731e9e0e2450c8a3513aa451c4fd877117ce1ea4488810115b63be45f7870f023e39520e6c5470432151c1548d3f1e9e41cc8b28547039a269a10cc2a91a7e3d3c8399165233208646c090730f2e146428e83a515d20fbc1fd848b217e1ac46a3817b0cee072210cc6370c721e020e6c1cd0396391c4128ae8839b34fc7a78dfa839701ac15541a781da012a00ec015034e00dc0d481cb0039022e0458cfc834f00541a9802b20020fac0e581a710ee17aa0e5c1cb043207321a9c3f509ae11421a8ce9f0585011e5a0835d008e421a1a7c37116210cfe3868a5a83db23440f6407d8c6219ac03e865907e630ca00dc3e30aa6340c00d80b708810c7e0a58bfa85e30c9c21042ef86e60e4409d8b10850712645c881fb06d20a0a121c1fb0f9a0da4608877904261b7c58f8535048611f2176ca9b150d0b8601a803105850b7e574873c85ab16ac2c38d58851704f481f409985160262165c31104760e8a162c909241a3c8a15ac3a1079509fe15a83f31bb906e60fd81b90f721f3413f900d0f750ad66ee8e5f079d0916034824483ef0dcc0fb8b3e855313dc53442a7929626dc5e189cc850f494c436427f858600dc91887b284d717f430242658aae0ff2064c953141603244c642118c62351c32f415d80d6045a06dc0351c4e2d72005c15d01b6002c0738211070e1462108cdb30422157c72c815d01b600cc625852104ca00947ea421182ba036c00580e7006208441448371074508463ea80e70b0a05741b080db0016039c0988e59070e118c13290b711d208441d5415d81b611bc72c40db81ce16140ae8a87027a04ec06d8e5884bb286412e89fa82bb2a1c6d9813d01ce0c448a9815c81b7039c1858d6308ce423406d802a84cb002c01881f51cb2148476a84632166045485b833e81ff156c2af8947129e164413288b916c62bf446989370f0e0c9407f42658b2213ec7998081054e24d449d8afd11ae338c1928dd11be1070e46981c2849f13ec6bb88bf108e0d6445c88d1126a093c0e14257917a2bf41428c0f0f061e1c2be857b0da21b3c07c83bd09423492124c8dd00a108e651c8d59080224dc5b1829913f6211c49d88d7146627a450c852914161634263893711622f046c8420b9fce28920ceca33033a2892102d2d90ba108064fd8a0b0e3a254a0fec9b3058a251a0f9ce4f0a3d07ae5f18a3281330ad404c82b083b71c5c80a84e90901) (ReplayFast.packedGroup 6 0x25a201ec077131a15a4022803d00ee00fc435852d03bd011601f8077008a1f143254045807a011403b803f000a282c27a8a190b3a26345128a3304f6121461c86c91252275481988b111661ffc24c8ccb2351011601e8077007e001450584f51432167404a82350089031e3e08c6b0bd2314a04ac7c1000a282c31188b309322dac38b85ab163e0dd40b887b1047a241c35a86b30f16114c7674045807e001450584f5143216744238929172e1f0424689be807b00fc0028a0b14320aac063809513f613d42ce80f91252248c49688b116c6220c46b850f1e5e108c799857b0afa2f8c3008045023e046c42388731b1200f208fce8708460f0c08f40f9890a289204ac0f9012a28cc0638077055600fc0028a0b1432051427a859d0efe263451289bf04f631a41ef88ad11622ed444189290c46313c2bd87171fbe114c355851b1ded05164ea90e9137d03e64fd8a19055600fc0028a0b09ea16745cb832305de171c4948923125a2fec4588b631106235c0a28f2f0af615f45e78c7304ee128407c84d310e6229c41e803c818f27ec04a82ab007e001450584f514321674282877f018e0f8c4ea8be311a623445b182571d0d031e063803e812b254c03b82ab007e001450584f514322edc6e94077812a00fc03b81490a0a15ac0919024829302542b389d500ee0aac01f8005141628640a48177030a031c51241858b3a22745f1417780ee0aac01f8005141613d450c859d0a0a1dfc0bb8a3317c6234c4688b6304ae06120bbc051252d052603b82ab007e001450584f51432167431e8c69115a22c444189290afa121451987c100a2269c3c3831705ca202419b88b3137e0a0c5b541238f8a3cc47fd866f06d9031e4068a32812b031c01f8077186a02541558005141628642ce83130246241c8dd8b3f019a15d44418a3312461212091c313007e30d41558005141613d450c859d02ee234409188ad110605220bbc313000a282c45e81498afa033459f890682470aac01f8005141628642ce8a3317c6374c191894507c626ca08fce87110a2f3a063c03f000a282c03b82ab09ea28642ce80951e36248c441857d0af624b446b892916c622c45198be301f221cc40489a704f20dcc06340f993f63a1c5e78e1507862212063c2b300ea3c6c4948b6301873ccc4fd4095807e1f043bc4077807e030c04a8c3500ee0cdc8b84077807e025461a80c300ee328c8b84077807e025461a80c300ee001450584f5143216742828123116a2d0c2854095818601dc01f8005141613d450c859d0efe153c07c87c10f8a047c04a80c6824716744e189bd187226ca063c0c704a61b24149411f8a0a0a2408f8894812b00fc07c87c10f8a030c2a78077000a282c27a8a190b3a141404a8373161a24a408fc8b11169025601f854f018601dc15982b1012a14d40d4803721ca468406340f980ee00fc39b91a10a9e030c063c03f000a282c27a8a190b3a141445a88b1125235ba061c03f0aa6023c2828c9b018611041a18dd8818700fc5b68553186a023c4508c7d018e0cf429e4077807e01dc435801a80ef341401f8505018601dc24c917080ef18c403b866b01f2430c1aa40c38186004401f80051416286451989d5111228c207cc373051232940bb82b3086230a2061c80d007d01463e08262807f01440118a19147214142ce803f161e010c50585b11bf6030a01fca190b3a28e401f825f141616c458480f8807f141417f80510e5e286451c859d09ea16c401f82e3023e2b6c44187a30f3e33742bd857d05d220243469036823f28642ce892305e500fe50c8a390b6213d401182a50b3a027c50c859d1472248c3c185050f0e083446788ad0b6213d4028872f1ba6225c671861113663efc01f8601126a047c6ba409f95b6220c3d1809f0f3d03e62d884f50b3a14145cb83231246103c56d88830ae20d342bd857d094a296c41f803d116d030e28289a70086282c27a82a507121f6c02383131e36103c4918adb11061e8c04fc5710af615f409184a510f901460118a190a0a167402882ab0086282c14c80f9013e052449a80c315fa22f414487870afa0c4c77f41499432008c02882ab01f2027c2828043053228e42ce92fb02923c5c7f589a6829314140218929125a22c446b8a3317c627541f187fe813f14140218299141628e4152859d13f6027c0ce841f02921e7c2b881951252248c4588b63028e374c0cd41958e0a16743c187871e2e2e5c35a8313134e26fc5ab828919662d0406281ef061606b44508f46829314140218a390efe167449a8afd146611742d940f9947201442828043055628643bf859d0682461c49a893b15fa235c519845d17c616cc4fd40f79276235c5f185b31399030e49a8afd0a0a01440218299143216744d392331bf618c43358fb6813f167424d4051813e24a44588051004614140218a0b09ea1ffc3bf80c2813f0144011877f013e030e64d87e71e4a466204fca191472167428287870626008c0218a0b09ea16c44a98f89172e374c4df88ad210e220c5fb4051943216746528051013e275450c8a390a0a010c50585b109ea16745198be310f6234a04fc77f0a0a28cc2a9804308ba340c51240519472141449688d71466010c4ea8dc717c500ee5058dd3013d008e28282ff1432167451c803b126a2bf43c185b109ea22f42bd847b0f0e))) (q (ReplayFast.packedGroup 6 0x1df431b82c4808b010c48e82510f9a079c12982490a5e095c3b98045064e32945b68019010e391c3cb802502863f32043c32f1eba3f32022c2510086094c124828916be094404388a104b63d1c03a804304a6092429782570ee6079c3e6891d14160a2402283410776339c18582731f9a42cc544843f088a02e45c3803708ca0242022c0451471096e128808711421dfc11382530086282c4f484f514720a241598341104e461a05cc797065e42cc7ae8fcd09ae118421f8b86810f09443bf822704a6010c6ac82490a5e095c3b989e903ce1f3448e82890ad6021c159825b01be18c417b8658810f0a2405c90e7055e339c13980871f99095e128877f044e094c4f4804304921f346818ca304ae356412dca0b118e286212bcc290efa18dc9068f1f0331094e3dc852f009d09460238a36849327a451c8a0b03ce03da11eca1d1376285c50d8c7b12d903de01e8a370f9a004411384f5143226fc5198a310b6216344578953043e18f41f1801b01ee1e7a10fc03d044e286427a858d115e254c51b87cd1466289424d8c7b114225c20f3c7d10749069e3b683c9017b14642818520809f1f343dc804e80bf1f3451985730f9a1dfc11381a70f2e0cc405e805f047902f63cb90b30f9a004451c877f044e35e449a8939017a23b460e80671b3a1ccc6ac84c1116628943488eb508a60f4c24a41a78f9a00441448a390efe089c2b98c9103ce356411e8935127223b460e8d9d034e289475a83d3043d069e3bf822703ce35643c787cd192200441448a390abe22cc51286931d323ad40e8837107a60c3c29183dd034d08f62b98d590d75079e6ee8c291f1e0fbc7b340bd9272307449b88e503ce02f211ac27b1aed087e2908fed1faa2202106c5710211064e3e48193163e1c7c7bb41938f923de40c94171821e001a052c0a502e1082e0f786310df507b61448281023b0d6418840d184da034207ec1ef03d2047401b84611c0603f20e2c491091100762ae81cb003a022e0a9808a8387191414f878483730c241888331026506be1ac8308833728240028a2e832b01940604185851e3a4a0bcc92315b61e8c0e241779c9e087c18740f1804e150407841718a3214741fa928e8213246c46b81091afa21f20b1c00b02f22a1c8c983111d3e450a007c52f001e2a1c1f04149964604240e1400f801e1e3c0bc41479c26147428c90bf00d60fec31a81ae828b1d8c3118afd117a3eea08fc01703f628640028a0b13d2047c2c6803d055628dc24d87b91da5047e4f4803d146e1ee464d410b8e462c7a00bc9bf146607ec50c80051416005c4f487ed007a163451b87b91b7600440858953194e1c9c4b889d50ea627ec00d9078821700f400281fb146e1ee46dd8011141628642c68a33021614ec19389d512e21014613410b83f628640028a0b0b1a0aac4574017937e28cc0fd8a19023e254c08587b91b76237400889d5002e309c46a8c1d1d02194a00bc1fb14321ee446e89d5099e42bc4d38dbb02960014505858f0b261e443ca86b51bda0aac4fd81b904d6005c24b83b6821707ec50c8005141628dc2c8810a823f26fc53a8d2c821728dc0fd8a19029628cc01e89e91e72180461382ab05222752084c91b11ae244456d825a820f0eac3a783ae81ab0c8c18f8952812f00e43bf837e80ef08ac28e4039807226fa030c1f11966060c1ed4039a0f2011c2ab8a8300c201dc0fd8a39008e155c06a8a0b0072269c95b8097126a3cd44fd80d306f100e6023806100ee03545058a25064607ec51c855705c60a2468a8d2d1e9228cc1bc86c914c21a7c4fd892912460be427d8b63127a2b6c441834106961a3c3cf82b300721c3403a857f02c614c41de87f081f32b3c66d40d5955e112c29392b480ef34b403080470aae034c22a8a0b03f628e48d08a5f12462b6c92e8f6513f6432c1bc4061808e155c6818d2c80bf2b046ed84f9157d011e01e89e8808b17444fd403d808a035403b8061007a14143bf80431416254c27a859500be10944588929180e2e5c78d89a7137e0c4c3ee804681ab01840228505007a33c43ec8a33020e010c50589d513f616541054077807a01dc3ee8cf1169101de282803d03f628e406a87d900ee00f406a87d90aca3d340d940d580c201143bf8505007a07ec51c8a3301aa041c021810b12462b6c34f840081ab14145198043008a1dfc2828a0b021613d42ca8929116219f415d810880ef1de42a5807705fd034e3ec877880c3018402280d5007a152c1fe810701a60e7c3f940d580c2097c50580d3007a07ec51c839f072601da069c061012b263415e897080c300f40fd809501f219ac331825f1416165451c8387023e254c2b280d3137e142c494892311622b6c1a684f50a1e108c03080d5059a25a208fc2d312e103e604a866b0cc6011401e861b020e45c204ac25f1416025401e839d217207ec2a58d03080628e412889a705122d7c92e80f9127e2514519911d12a903e602f85f71386270435c862e812b00f485c8403054a097c505804503f628e404a89be81ab16fc56d8883028e058c2be883f01a902562ca84f50a1624a449188b116c62b6c1a68b9f0b2a13d44a589471b263c1479f84230696310a03bc077129625144a083491b2501de2ca80770a160aec494888d130901de4db8bdb12fd011601e902d007a1584485403f9da2) (q (ReplayFast.packedGroup 6 0x8d44fd400f8efa003a019c64f1431003e003805100ee345431b8301001e0e0401486b3078e3772007c0771a2a0bd4028800f02de00cc0038e4702ba1fca019c12f14de157c0b3400f80ee3454180863700a2003c5058341000e28dc03e86b30d621c1401486b5036200cc097813d06ee28e402f82c9126a2bf428c83eb07de13ac01d812080fb01dc68a83010c6e01440078a0b06820f1c2358aa30a32017e0038a39146e0b8c2ab855f05561e8c0bc893b0242235c35a83e70d5a164438283d7064a017a03bc051000e021c3f9406d8f7214ba030c55701a501460288363147241cc51b8f69001e282c68a863708d60c0435986b10e0a1ad43278f4b14310146003898d06c22a1c02892231582021c04e4051a17e0e5a01dc5570c3100a653f8f08801f169c3be800f146e001400381b70b0a1624237808700721df4007800b000a001c16184570111001e003852700a2001c036828900761db4002806111ba156c3bd84af0cde00a437c85f508ae0d7406290b701d50186144800700761db40308af70fc63772030c03b000e0a243b6807700a2018431a863311ee46148e28521007501de2ab8aaf0fc61dea030c051000e0a2401d876d001623dc03083411f8205fc31d906114ba182c0c04061800e01b451b8005144a0aac8d0828900761db43118a3923120be447083130c860f4c29080b303e5014601d90cb000e014457b82890016029c52e80610eda361c0bf8e9f01c2069c8c940619e8e3a7a028c66b0ce20602003c289000e0dcc030891d17460acc02883a302660094087817480a3282c03b8a37000e01440fc837305120184159807500762e8c86581fb1a2a01f40b083a910ee02448c282ab06222cfc00c8a7f10fe0c4c3d885210a3a0f4c3b981cf030e020c3b78d010d9202c2041c787125224b45b188d71abe0f5a03bc253000d0186003837303f2094c04c8077196642340878c0900c101de01d80070512026468a825306e607e40fd876d010e2d7c1158077158214842ad80831f1e06b40c181f68133001c1b981fb00760a2404c876d013e02e490683c91bb902e605c83a91e8e0f2405940b98622358c1d18c8505c1027e68380068133001c1b98b11000e0dcc1448fef02f6047466040878abe1e0202fc5b109f63d9449d885f0af615f446b84830c0217fc07a8d8508ee381a003c03b000e28dc144805f013203dc68a809f0eda021c7238797250a3d642904087807602e42a28007146e089c02f8099013e0a2407b8d15083214bc3b9855f003217b40f38a392166021c79180751e8e02448c280f902b600dc290870508c2123c25f408783ce1f3448e808681ef00ec144876d0f9a18ec0d383311cd102e604c803b0512017c3b680b90076001c51b805f0512345428e90bf03ce409205cd1110c75027e01d82890eda079c3e690cb0ab6067c0528025013e069c31d409f865e1ba40f48225050e09d204cc03b11ba001c51b87cd051200ec5af81e7044e28e413f8d5901324bec53a893b11ae12cc4df4099800e28dc14487cd16be00440f382271472356404c405f85122a8402f409981724bea02fc09f0076001c51b87cd044e282c07b8067219617b404c8c471466398c51b803b00be3afc51240f7813e001c51b81e701ee26fc512817712e103de07b8d73034600947234177946e1f34519801118f628c207bc6390309035634792fa813f0a248b0400781aa027c7f58b41018a0d7414480070eda18cc1d482ca800f05ec6608311227e0cac003409f81aa00ec23a80d5168203dc5058a391b8e28642c8809f03ca05861448d150efa483204fcb4106ba0e2451c8289054a0b8c4fd819d09f6345404f89230f0e0c4c65983a9210d035607b877f141628e401d81611b8e26fc50c87e70b22311c06a416182c203dc51c8a0b007605dc3058a190b62282c8d090e111a216445128321141616445cd892d11ae07520bbc16101ee1dfc01d82891a2a30a431c8177030606641fa8e25091e0f3c2f6841903720c2c1d482b283730dc41b781b8833300ec28c877f01ee08dc0bb8183007630a41448d150a8a157c2f684190a42393c115815b061e0dc401b86a90d4a06620dccceb244d05de01d877f185218e407b81b9046e14642af80190a4200ec1448d15250a46140158f2303d209a43388177039d08de22b803a837300ec3bf82891a2a058407b845707fd066626c84be82c33fac07b8a39141600ec0b088dd143228cc518823713a9058607b8a191472282c2d885910cc603dc01d8af7137e2e5c191892317f60e348c44143926e24ec5b188d71e660f5a090ccbd0f0a0c8c4dd40f99416185424182d9136d03de01d8f4b0071013e7598836807709444f4803b03ce010c505804f01ee28e205cc939183a0584519404581f23cd201dc04300760a643bf822703ce01145058c290c7218dc29787b91472356447b80b900ea21dc1a085d113ee26dc4f081210cc902e60228043051206e47e081ef035900ee0f3877f044e00ec00d87cd00860bc4271403b83ce1f340228043141600ec008804f147203dc304403b8076153c0218c290efa18dc379920d0332104c1a7877f044e00dc2f987b9202900ee05c80450efe089c0f384410f9a010c5058011009e28e411e85b125f624dc49d88b111ae00ec2c68608807728e450585b1007648fa05ccc29008a) (ReplayFast.packedGroup 6 0x345401f82fd0efa012c0148705001e155c2af82ab1956017c1d8806d001601de36d91b680db28dc50580ed026e04843d992a31245017e00c8a370ee60eac0e78432807700a434d86b5007e012c3828007131a00946cd803b01b2155c2af8a7f19d628e46ac870320e61e7c49c8c1d07ce0cec0fe403f8052003c04c803f0d3a0c341118a8900be0fbc1f987030e7e318202fc5210a320454281403f801e00a404c8d15007e017c29083ef00ee00aa02fc00f0052026401f8fd50abe017c0f48b030055017e31b86b1078e1462028c039044d00fe0078029013218dc3be804b000e00fc08a806b02220c340b1809b0d4e014428b805f0e0a26341008a3880a3003c01480991a2a012c17685190976024201fc00f0052026401f83c70a4100fe012800f0052026468a86370efa012c00386b12552014417d851d0aae156c2af801900f601b453f87170e4228dc20d8dad198a045c0988151007e1eca03dc04b000e003c01480990c6e14742ab877d0d6201445058d1505f61c144c68a391ab21e5c08b8a37028201ec0a8879f010624ea03dca371472157c2ab870502ce0e244fd806180f6120a02fca7f048e1de2025c029001e001c3be804b00be003404c405f8a8a146401383eb07e60f1427b81c0809701843be8029001e017c0158ac1009601f404cca8717e230ca03ec05f00560fbc6ee404b8096345431b84651509017e030877d0a8a003c0f485191582017c03bc76b150e0f1c92840618a8a00a4007869909261a746f68c33061a00ec0158a6919d208742a2851915820fac1e28e4f06f214f429c80af02163e6c3bc403b804a12aa014c007005207a403b8a87007615140308493005614641f583f3078a4b140e0406194aa146201dc02900ee0c1c17d8a870ed6003c6a8805103de07a4003807d00761aac52a8a8b08ca11ac08c802b006e14642ab855b0abe026c3cb80610bda04fc088852080c328dc00c80070f621f0401fc77304e6073c01f89bf0192286201dc077150e01841e2803b0a3202462ad841a80c300a40f7803b006e1a8435a807d00ee0c1c17d8a870ed6003c6a8805103d2001c6d68a9b07d60fbc0158061146e200c048814f02b90246505809b01221de4069851d0f8204442f6813e8123155c28b82ab022e0504090892d0107235c59883e680c301dc54380290d4236b454d83d30d6a01f4183800f000e26340b7821305aa28e40308a25080224dc4728b630c861d8c5a940618abe10a201dc03b00ee2a1c03083c50a41018601486a100fa01dc543876b001e354402880071b5a2a6c1f583ef01061dfc401806101221f043d840919472282c35a85ed097e0484260892d11ae3fc41f34083946e089c3e682130bda44ca01dc0290d4201f403b8307150e003c6a880511416001c01d87cd02de084c37382d50bda28e40418a9b097e0fac2784083880e100449b8b6319b627ea01dc0290d421ad403e8077150e1dac0078d5100a2001c51b803b122e34c43db8a390d3e059201dca370d6a1dac505898d1a6e0444041803b057626da041ca9b0a2e1de406987c10e9a17b425f403b880e12e425687b7007628e466d8ccf024101f60148077060e2a1c3b5800f1aa2014450581ef03d2001c83984a3146e01f415585ed0106157c04d80911faa044409f803708d61aac35a89fb05b60262048c0910a41026627d8c0503c502460078d51005207a40288077150e0bec03e80830abe128c2f69073146e0aac0038a39060e282c0f783ef122e0f1c1e28a5500561f6c08b8151006e12fc26087510e92024427d81e316c6234c7f88a18812310b473d89f68107146428e907307de245c52a802b0fb63d543a5877480fb41cc2ab81390fba204c28c851d1faa245c52a874b1ea901de0078d51005201440f781e9000e34543b68b5f0d5201dc18580870106146428e80a51f1e123c8c28089083202640c184a300fa02442f687dd225d02660078d510eda001c68a8087005207a404180a50112106428e9185250a2d7c28c8f8f091e01dc354805103de05bc10990730bda05a4048c4bf027e00da041c00f1aa2345404380770052001c3b686a90c460144505898d0a8a155c2ad80830f9a084c8398a3905aa10045198937127609ec42388d707ce13ec15340838aae151451b82ab001e3544014805114161db40038d1500ee188c4c68091244606841c484a31472020c4fd807b8aae01ec07f40838aae15141558a0b000e020c4c640918aae1514155800f1aa200a40288a0b0eda001c68a80870c4607a44c68075013a04ec3db80990107020c21b827b0121026651c8007131a08144db842d13ee050c5b34083947228dc1558007141626341c48082812313ec6f0852a810728644fd827b049d01f61d3877880ef003c6a8876d000e3454025802903d200340158ac116be33140f780e3006e02ac354862300a2282c4c680870a3a14842ab855b091e0aac00c8419097e17b425187b10f8209cc0e3803f09f611a40f1405183de07a400590d1006e12d474f91d5060e3452014c00f1aa200a4028805f9a2a012c18840518052003c3b58a870d660f1c28c855f1faa393c25840298a3a14842ad842b0635003e003800f06060c1409a8d150efa012c5af805100521474290855b0635014600783030efa1db43118d152326282c0258341000e26341b18ac11472)))) (q (q (ReplayFast.packedGroup 6 0x1b5451288b3010a13ec4ff82ad13f900fe011879b0bf2011a01ec00b00361e6c01185f9000e269c51b803b0fb641b201dca0b004616440078007134e27ec519800111a22f4200dc0231416003c0058007134e151400d8a390b622b8c9088a370b223a2c519401b8a8a006a011ca19002e01840054017807a089c50c803d146e1f345198023001e133c00b800b007600fc66c84990b561414005803d146e2b8c113800f083e15ac0508ad50fa2282c00389a704fa01144fd804f1bae012c03a898d08fa06fc06b404f801e163445c8ae10fdd012e4fd800f1416163427a800b0712001c4d38a250812375c0408c690c5201fc4568ae10fee220c468884f1cba34ea022c00f1416163427a816a807f005c0078a0b0b1a002c01e8a370fa213d40038243116631640b5403b8046005c005803d146e1f34007841f0cf63cc2011c03d146e002c91280179416002c01e8a370fa2089c00389a7002e0dac5124017947216c4007858d007a28dc3e68c6915c223440f5400f93aa008c007898d001630d42a78122801f005c011800f0cea002c3e282a51da6077a007c00b0f8a3324579879b0542002c0fd800f15aa28da007c007134e00f415589e11292003c5ee4023802e00ec00389a704a21dfc011403b801619d456a82508067002c00384ec8047089c6fd401b986a002a00bc00b002e006c7a589d08037156c00588df0ef1005e2fc89d50016156c00389a7219630d46fd400f800222e2005c64b00a2001c4d3803f0016153c6518dfb0016003c01e8a37007e00cc00387b90a761cdc02a400ba35200fc007800b0a0a010c505858d007a28dc0198327002e154c6ec85ab0935005e007803d146e00fc19385050066014400380230f7200ea007c9e9001e00cc4df8017204600fc0198a5d008a012c33d400f807e00cc028902514ba006c022800f0cf500ee01d80548097023c2a98dd906861de2022c03f00a2297405b843517e900fe01f89e9007e010c505800b0b1a00cc0228a3300a2001c4d389bf0556047c51c8dfb08be22842e54045937e0114167894a808b00fc005835313d200fc0218a0b0532002c2c68678807f00cc51991a921964094019800b00a2001c4d38c4714ea26fc15589fb13aa2894267803f14721f9c1a38dff08be086c49c893b1416307446b80450b1e164c277840b073100fe00389a7000a282c3dc8e89146d00ce3e68033007e012c0288a39146e0dfc2a282ab000e269c4df800121f1012e028803f008f001c8cc403f80661f0401f855f195245c201fc7e11879008e007802280771de439b856a8047010c505800b00a2001c4d38a39007e16c42c6803b129227b41a3814b0992008a01fc00b0086282c51c85b100a2001c4d3804702fa24dc49d88b111ae00fc1ca4047936a27b4520845e8073163473840238c0a18042c68a40801f0144033854506fd002e0288a18800f002c0038094801701ec4df800b008e27a2005c03900f6008c007806d0abe01c44df8b0f009e28e4025800b01d2455c90b852100be3882038c07b1af226fa036c07b00da28dc57189be80db00e403d8023001e1dfc4df8d03161e30d4865825c8073089c01c803d00c31f7475c89e8809f008c00787c506c61b7a014cbbd03b9008e03080070366013c01187db0051013e01180338f9a0942014c02318ce001c64d8088804700a44df8023001e00440308eba8047008c5124029801e004401180290a8a152c2a780431af228dc8e68285007a01c2014cd79146e00f44f48023001e1be451b80611166001c4c6803303f604e42fa8a39141609ec51989711462289460a8029009d00ce011806d001e1be40198a0b0b16002c007800700e601dc7bf84af0bbe1a0419481e11ed20c2203bc007011101ce0038a87172614f41e2851880db1f1457a4033801e004451b91a1006501860308067146e15140368b0f018e025a036c06100ce28dc0118073001e46842a2801101d2282c0368c35006700cc51c407380ce28dc2a28f4906f2040c01c406193d2010c505800f004622cc003898d09ea00f451b82270f9a00440308a27143628ec13d858d071e22fc3b4895511fa2b942a98ca31b3a31a42274061807a28dc1138d79001e1f3400880431416008c50c8a25137e28cc307821f13aa16c441a4023804601cc023c03d1af228da011c0610046011c11340239a0a01dc030800700fa1f340638a37004627a203ec04309c501de03b8f9700d901ee003907880ef0184128407393d201862a28e1322ae151403091850a3901862a28abf0a7a12e446e841680bf393c1a8404b801e28dc15580110f3e24d457e8a0b009627f44ff8437181d012e0038061131900fe2ff8601099e01ca014c2b511c1003e014800f044d00a60148a37001f00f400789e8805300a43c9806c807726d42c689ba805314bc370800f0fa21ee43e68043000e00a45058a391b8a100449b89e91162282c27a89bf1432206c166858d12e2129c24d4029931a09ec11c400f8efa003c043803f0096464c01480e314fe28e4003870504022632007c03f1a2a18dc183800f0d620f1c726803f1a2a0c1c31b800f0d620f1c05e400f807e003c2908519021a140a007c6b5007e345417e877d009600a400783ef07d60fcc1af803b14d233a4015821d00be14747ea806d10260eac096807701d901b6003864a80bf) (q (ReplayFast.packedGroup 6 0x2d8456d85b113f63ccc0528003188502ae0288b1d0166269c01ac2a500660e241718f25006a30642d887710e1e1c34175891110fa2d8409380c2806b00cc196835d11820a246598ce71dde07bc01a807100e601dc01b8a69005618dc35584bd0155025612589e8812716f443e406d899e0102028c029143100be019832d012602bc723402981c600cc7a78a39144a00a402880330fae28cc3b8891312222b6c4f4802f09ea08fa017c8ed11c628c43838887174a11fc7528bcb156a3d8c0b6822d03fe0b9c017402980663d3c51c805114661dc44598a2512222b6c48988ed24ba00a4072809500da27f2072cf6509e601b44f54029922636340148a3080db2f2c23f85ab00d900a635b8028812b13d4676405180661bdc05980331e9e1f5c04a8e5300a220943018ae905be1bf4713821d075901462a0851901e2014430b86210baa057c5a782b6812b02540198f4f0fae333445989a704fa0e446d440e38dee00ca04ac0330fae33347a787910dee1e541118ab315d2025484b40299226246448888e311da21e460e8adb0d8600a2070c8e315c222fc63b8ac281bb01cc01540c594d20312067c073217900a65e58ea50e0e127409480288193398c067876c80f70154626806b819201c4675402180e601ec290851900d6008206cc519028e0fec32890b4805300a455a40d78122035c28e40918122147203dcc4d0d1201ea048c09501221462028c48f00a1035e02a809481a7015462640a982523f0a011cddb105603cc5fa401795e2008c00b8ae90f461e842d5807d00aa497200bc0170f45024e3cb8e470dce01cc05484b500b63da4049401795e216ac3cb807b00fa0d5c7238e4100b6043400b918680471e6c0118b510f221e54111807d191601ea030c06100f903460e381c90ce60062064c073019234e403b40c980b618dc355408d82a60232034c63102be019c7b4806906521baa034c15f00d2015485b8065005501a6954803700d201f2063c70f067d03163558055005502fe3cf842f0bfd02f600a86731f9a08840e740bb898a1c3449884728173238c57e81c280cb01cc315811700ca016c62640b78dde05641958106811b02342a88cfc816b054c37f808d0446317409f40b3931a0b0400740b18f9209b47c28cf715d502be039807a80cf0184033807c808316f42dd879d0e72081c1148c97008102b64888adb0b6216440a440ab80aa01f2054c0731899029e26685b70ee2133c73287a91232244460e8b611df2375c08d8d75119a3952052c4fb1eca15c428a8b01015a2b2a051c18d163a003a04fc7df01a10276038806900f5026e1f682dd02b2065204cc63518e100a61168028812f18cc1f9865880db114c03e405f80da017c01b409580fa49ec62640918d12312c948807a80ff01fc3f8408985ae269c000895a810f3adc117404180820962042c5b70145020e1ae8798801315cc00440818ae603b203ec583141501ee2c28a0a80ef464c505407381c2282a038c0e7141501b62f18a0a80d3174c50540678b9e282a030c46d1415017e2ef8a0a80b711bc505405588ce282a028c23309e1013e33380e4809b19cc05f404b86ca406a024c55d0395011e3e48b8a808b1f2405d40438f7a1d5201fc7c90f5500f63368f92807715541ea403583e203f2019d2bb001d00c604790fe800f001c14e4025800e4592011c0070fd10086003856e8037001c33f4005800a001c1688a34802f147429085431ecd00160038209146a26fc7ef8017143226fc4d38193000a282c1c88193000a282c51b82a90e2e00145058591000a282c3b88913146e22f42be8afd028a2b5c17288be802f07644df8007002e26341638a34802f1f1c0ed40118e02315a005c01106e60a24002800b0062005c15c81ab04760c241888881021e03b200bc00b006a0dcc002801b03d9002e144800506e6341c00b91530015005e1d18017035d0046683837305120014008811d06110046144800506e6004400b801b84763fba00bc3a303ea0094099400ba27e002a008c2891541003e0038a3480170c240b88310800f002c00389a7002200140218017161e003c1328dfa801f003c00580110086005c5878005000e48e2007c0110086003c20f80070a3a4ad428c40178022001451c8023007a00ec00d8021004600f401d8011000e001451c80431432006c0e98681002e002c06e8a37001e107c4d38af50066012449a92a5016a023c76d403d8022010c007841f00160e14409855716c900ee008802305562864002800b01ba28dc51c800f0712001c4d3827d00920c7446888fd126a016c2b887a319ba4a9401d89fb14662f8c73284cf08e6289440e86c9109616843028b5b04060534494886901520a8a01dc007048a01a40268e8c804700440118a190086003c20f800b070a060409c40238016004406e8a37000a28e400389a7002e4bec02489348037004457b8042802f00442fc8043000e16ac15581d315ed004600b89e9002228e400587c5007641cc121898d244a22cc011801b1fd217e45058007134e0aac4fd821712a500ee0118a37003617e4005801114723fa401e803b00160cdc120403d803627ec00d8a0b004628dc2c885f90556002c0088a391fd2001c4d384fb03c622e457e92348023002c01e800f00461f3400d90730022282c2d88007134e4bec49c8c1d007e) (ReplayFast.packedGroup 6 0x14005826d04e20ecc028811300a600346a087b2801b09b43e48045008e06942cb82c28007003c00182d71b9a4aec4a987df04da02cc292815f1c4e016426f8667000e15643104003801e0b5c4a980111b9a000c95d80b3001a28e44f48a191732006a006c00d002f006c009c04b0ee100466e682d700064aec0598007002600444a9401394721dc4489801b002628948d088b30171004e34187711222244c3978001134e27ec4ea8013003d0046339801c8007003c00b92bb0fbe02cc01a8dcd04da00440018667013e008c00c874704ce3adc01b802b09be1872011c4e70a921794011802f0cae075a001c017257602cc01a8dcd000e00e40014017801e005c58e40238822104c713849e802f02cc95d8f25011e0174011872f1b9a005c0168041032e2792016c01b25760e2405982a5005a26c40278770802f0134047805f002e14fa001c00316f5008e95d80230165017695d80b31db63732027c91115b616c42c8820d15e10036144835d0cce02dc04c809710ee42fc7d092230cb200341fd804e8097244c00089a6807300e41ae804b082a127a02bc0431a61012e1448b410096203a001c0030111014e001820e80a3000c89b40438006245a020c0031441007e020801f1db1010636e807a807b034c76c40398a820a240258038805316fc204802880733adc29c402989f616fc7b28f3510f202a42b88f3f018e01fc43e401396c22b6c27d8f351eca1454782823108b1001e00789e9144a004c003801b257602cc01480ef09ea16545bd8afd10f222ec3c1859f0d922872014c2d71b9a0b4450c8a3912a600e43b88085011a27ea003c9e9000e4aea012c37d0e51001e5128007004a02cc6e682d70042254a003c0b31b9a0b5c4a9856302be023404585fb002a33d44fd807500ae13cc0038b7f080e0f4c22484db09c200dc19c802b022a036a009c00f13d2000c009872f257602cc0148a2d05ae25443b881971226066c00080411e4a2692014c013257602cc014801b00730b5c01287710a6e244c48c88e315c2000444d803d0b3a00e431f819113363c944a3403d929e3c944d1402993d202cc00992bb007a373416b867304da25440268029008228bc3e481a50161010600189f9142e0e2c516403d80064aec0598dcd05ae19cc136803d000a1f241b4827107760c4c84e900512b6018c4aa403d803628e495d80b31b9a0b5c01e808d12a500f600992bb1b9a0b5c50c80390b3a09b4339895313f6451c01484f30c7e234449a80be8073167414b8295166612a201ac7df02be1d9c043402f84da01e43ef801101a206a47c68eb720b1004e009800e805309b405e4021811e3b6c043401393d2004c512401f80e633a403540138e5e17e4010801b13aa0f7c3b8801312261d8c314862711c62b8457e80531fe622ec53840138ee22f244898919031e062c4718ae101c2226c0c88de9003e202c453842705ae004a012c01b13f6275427983df0ee214dc7ab80531226169402e8afd02aa0382010cb1d2576373430f812b020a0a2c292401b800628da00bce3d00f9000e01986f1000500460ab83670765000e0078dcd0066000c3df80b306d2005c00880430bae177412a8edb06f60f0200bc03318221efc1b487b1097a005c89187290db600c4130912d083a09c200bcd3f0065000e51c8a3314d602cc01a80030052029c8b48029000602cc01a8017163a008492e879f0b5638bc8a3401780a202cc1528017006a000c0148033071200946fd80cb133625843b884cf12323074424801b13522f2c7528ee3012500960148051016600d40018033071206d4010925d0f3e1e843b88919183a0102010c0330dc218c472080af15d20ccc19a8055018a1cac68d86db00c1006e017801b1c01005e5198b1d000600d40c680290072008400b8dfb2459005e001803500722c740148033071206d405180210122151c92e87711232244460e8adb1432005c3cf806d0249008601280d90dea151c0104039806602547208ae907f601541a2403594662c740018029007237ec01a80b3019200cc196808302b2029201ac0390166014458e803522d100e601480c301562c7400186e10c6202cc01e87711236235c02885b1007227a201ec033007a19b400a80990cb2026c1f68876814f00cc05388c0819700cc19680cf1181032684f8db11345030e92e8218815f18c461480330dc236047208ae906660e6c24f83bb051902ae02885b115ba000c04a8dcc814f01cc052c6f50049025631886e10066144408040418b960102001ca33144a01440018b1d016600a401980a51bf64974268808f1db61dc460c891900be376c04a40a580a2000c0598b1d0052497405289a90d6e032c4cd8a6b0f3e16ac717899e814b000c92e8051163a02cc019835d05123c9477781d10ee2244c48888ed15b62ad49644003963a02cc014803300a200d400180ab014a37ea046c08f0f4e023476d824c814b028415283890ee2244448d8adb16c2235c7578cdd1dc602944f4914713f6029c18a40a58ee2244456d8919012a16ac05289e8812b023c44d8dd90a7e15442038094814b023c76d81730f461e7c1a087051b96127c7d088330192016c3d388c6800700a40598b1d00a200d405082a5006607343b8891115b63b8c0558dfb1d5e3374080841f0aba012400180d715d2391a001c7711222))) (q (ReplayFast.packedGroup 4 0x2d84014400d86ba1564282802113f6057c2fc80030bf6005467a80490116003457e826f0f0a28c41898cb3210e020485f400b86ba0a2401082a50712002c48e80168017027417186c90ab214144fd85f91462497413788fd126a1cd4239800b06ae08a42e4887c80331c1492e820b002f027403380368023057c0348e4306560192006c4fb0b7e01d445c89350a62035420391850076020476c400ba5f603543cf806711de1c1432a8036800b2c746e68005016500260018a32800b000c002879b01de0da41dd8009002e002c144891d168231e443b8a7f006e18dc3db846b0b561aac35a800d000e27a415086e31db2033406f85950b821e0a006c63700ad00261b480ef000602340478f25222600c424f90fb163e440c86d83c502a604fc0c480071c7a331c00482110182009c0de80b4800b286400d80131e4a0b8c008800314720a9405083890ee22444056800d15b61c1492e9187000a08c44f4859d021100460018a39054a0e240038a190ee2244c4888adb0036000402789a71e4a27ec2db8bb925f60354382803d00e201dc31b805b00860f4403e84b9058500364888adb228e1e7a002c63106ba0a2437d81e9000a1b8c1fd8055038a1252002c0dd1db1000e0198005000600fc05940058066000c0028dcd001d001605987c906d2) (q (ReplayFast.packedGroup 2 0x844fd82a500120e24001800701f627543b889131232244457e8001183a2b6c5b08ef9134e0a241ae800b0b7e13ec79a85710375002e008801914623af41ab82150996335c2e4822906b5001e00280b31b9a0b5c4a9802113f600241c48003000e2894364801305c6002c00689d50ee202ec489891115b6) (ReplayFast.packedGroup 1 0x66003c00d8005000602cc6e682d712a6057c0008a390f9601bc1b4912d0e0200942404001800a02cc6e682d712a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2303345 : (runProg 6 (evenMask 217) (s2303345,get4 s2303345 0) p2303345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  intro h28 h44 h51 h52 h58 h59 h61 h64 h90 h105 h110 h115 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u26 := (R (R (R Z4057 u51 51) u90 90) u115 115)
  have good : Claims4 f s2303345 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1743 u66 66),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1921 6),Z2699⟩,⟨⟨(R u6 Z648 6),Z3829,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1465,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u65 Z835 65),Z4065,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1583,Z2317,Z3178⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,(R Z2487 u110 110)⟩,⟨⟨Z527,Z3666,Z527,Z527⟩,(R u28 (R u26 Z1283 26) 28),(R u7 Z1971 7),Z2736⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2846⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z4081,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1623,Z2343,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1841,Z2548⟩,⟨⟨(R Z574 u92 92),Z3735,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u28 (R u26 Z1379 26) 28),Z2011,Z2759⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,Z1534,Z2250,Z2888⟩,⟨⟨Z987,Z4097,Z987,Z987⟩,(R u1 Z1656 1),Z2395,Z3295⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3545,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1194,Z1881,(R Z2593 u122 122)⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,(R u28 Z1400 28),Z2048,Z2784⟩,⟨⟨(R Z786 u72 72),Z4034,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1563,Z2266,Z2911⟩,⟨⟨Z1032,Z4113,Z1032,Z1032⟩,Z1710,Z2420,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2466⟩,⟨⟨Z504,Z3635,Z504,Z504⟩,(R u121 Z1255 121),(R u70 Z1935 70),Z2706⟩,⟨⟨Z656,Z3837,Z656,Z656⟩,(R Z1476 u125 125),Z2124,Z2809⟩,⟨⟨(R u26 Z847 26),Z4069,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1587,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u28 Z539 28),Z3690,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1359,(R u7 Z1978 7),Z2745⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R (R Z2191 u44 44) u59 59),(R Z2855 u115 115)⟩,⟨⟨Z929,Z4085,Z929,Z929⟩,Z1633,Z2351,Z3246⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3462,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4165,Z1163,Z1163⟩,Z1847,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z578 u92 92),Z3746,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u28 Z1384 28),Z2022,Z2764⟩,⟨⟨Z755,Z4021,Z755,Z755⟩,Z1541,Z2254,Z2897⟩,⟨⟨(R Z999 u92 92),Z4101,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u65 Z1676 65),Z2401,Z3299⟩⟩,⟨⟨⟨Z454,Z3566,Z454,Z454⟩,Z1202,Z1889,Z2687⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,Z1440,(R Z2059 u72 72),Z2788⟩,⟨⟨(R Z791 u72 72),Z4038,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1567,Z2270,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z1039,(R (R Z4117 u51 51) u115 115),Z1039,Z1039⟩,Z1720,Z2425,Z3315⟩⟩⟩,⟨⟨⟨⟨Z161,Z3372,Z161,Z161⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,Z2470⟩,⟨⟨Z512,Z3645,Z512,Z512⟩,(R u121 Z1261 121),(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨(R u26 Z863 26),Z4073,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u28 Z1599 28),Z2332,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),(R (R Z4153 u51 51) u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1832,(R u121 Z2519 121)⟩,⟨⟨Z555,Z3710,Z555,Z555⟩,(R (R Z1370 u92 92) u123 123),(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3880,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,(R Z2196 u59 59),Z2862⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4089,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1637,Z2385,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3475,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1176,Z1851,Z2579⟩,⟨⟨Z596,Z3759,Z596,Z596⟩,(R u28 (R u26 Z1388 26) 28),(R Z2033 u8 8),Z2768⟩,⟨⟨Z768,Z4025,Z768,Z768⟩,Z1547,Z2258,Z2901⟩,⟨⟨Z1004,Z4105,Z1004,Z1004⟩,(R Z1687 u105 105),Z2411,Z3303⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3585,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1212 u72 72),(R Z1900 u69 69),Z2691⟩,⟨⟨(R Z632 u69 69),Z3816,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1453 u61 61),(R Z2063 u72 72),Z2793⟩,⟨⟨(R u1 Z811 1),(R (R Z4042 u51 51) u115 115),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2275,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z1048,Z4121,Z1048,Z1048⟩,Z1725,Z2431,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3378,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1095 70),(R (R Z4141 u51 51) u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1796 u67 67) u115 115),(R Z2483 u110 110)⟩,⟨⟨(R Z522 u67 67),Z3654,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u26 Z1274 26),(R u7 Z1962 7),Z2727⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,(R u26 Z1486 26),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2835⟩,⟨⟨Z878,Z4077,Z878,Z878⟩,Z1616,Z2339,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z368,Z3430,Z368,Z368⟩,⟨(R u71 Z1146 71),(R (R Z4157 u51 51) u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1837,(R u121 Z2532 121)⟩,⟨⟨Z562,Z3718,Z562,Z562⟩,(R Z1374 u123 123),(R u71 Z2002 71),Z2755⟩,⟨⟨(R u71 Z729 71),Z3884,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1529 u90 90),(R (R Z2217 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u28 Z965 28),Z4093,(R u28 Z965 28),(R u28 Z965 28)⟩,(R u1 Z1647 1),Z2389,Z3291⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3519,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1189 u8 8),Z1869,(R Z2588 u122 122)⟩,⟨⟨Z609,Z3763,Z609,Z609⟩,(R u28 Z1392 28),Z2040,Z2780⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,Z1553,Z2262,Z2907⟩,⟨⟨Z1019,Z4109,Z1019,Z1019⟩,Z1701,Z2415,Z3307⟩⟩,⟨⟨⟨Z481,Z3596,Z481,Z481⟩,Z1216,(R u6 Z1912 6),(R Z2695 u115 115)⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,(R u57 Z2074 57),Z2800⟩,⟨⟨(R u65 Z828 65),Z4046,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1578,Z2287,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z1055 u69 69),Z4125,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1733,Z2435,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u66 66),(R Z2459 u64 64)⟩,⟨⟨(R Z495 u3 3),Z3620,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,(R u57 Z2083 57),Z2805⟩,⟨⟨(R u65 Z837 65),Z4066,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1584,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3386,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1103 70),Z4146,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1812,Z2488⟩,⟨⟨Z528,Z3668,Z528,Z528⟩,(R (R u26 Z1294 26) u58 58),(R u7 Z1973 7),Z2738⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1494 26),(R (R Z2169 u110 110) u122 122),Z2847⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z4082,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1627,Z2345,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4162,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1842,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z575,Z3737,Z575,Z575⟩,(R u28 Z1380 28),Z2016,Z2760⟩,⟨⟨Z745,Z4018,Z745,Z745⟩,Z1535,Z2251,Z2890⟩,⟨⟨Z990,Z4098,Z990,Z990⟩,(R u1 Z1659 1),Z2396,Z3296⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3546,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1196,Z1883,Z2684⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,Z1428,Z2049,Z2785⟩,⟨⟨(R Z787 u72 72),Z4035,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1564,Z2267,(R u57 Z2926 57)⟩,⟨⟨Z1034,Z4114,Z1034,Z1034⟩,(R Z1715 u2 2),Z2421,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1076 6),(R (R Z4134 u51 51) u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2467⟩,⟨⟨Z506,Z3641,Z506,Z506⟩,(R u121 Z1257 121),(R u70 Z1938 70),Z2707⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1477 u125 125),Z2126,Z2810⟩,⟨⟨(R u26 Z854 26),Z4070,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u28 Z1588 28),(R (R Z2328 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3413,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R u28 Z544 28),Z3694,(R u28 Z544 28),(R u28 Z544 28)⟩,Z1360,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨Z709,Z3877,Z709,Z709⟩,Z1510,(R (R Z2193 u44 44) u59 59),(R Z2857 u115 115)⟩,⟨⟨Z935,Z4086,Z935,Z935⟩,(R Z1634 u92 92),Z2382,Z3247⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1164,Z4166,Z1164,Z1164⟩,Z1848,Z2570⟩,⟨⟨(R Z579 u92 92),Z3756,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u28 Z1385 28),Z2023,Z2765⟩,⟨⟨Z758,Z4022,Z758,Z758⟩,Z1543,Z2255,Z2898⟩,⟨⟨(R Z1001 u92 92),Z4102,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u65 Z1679 65),Z2404,Z3300⟩⟩,⟨⟨⟨Z460,Z3570,Z460,Z460⟩,Z1204,Z1890,Z2688⟩,⟨⟨(R Z627 u69 69),Z3801,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1442,(R Z2060 u72 72),Z2790⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,Z1569,Z2271,(R u121 Z2943 121)⟩,⟨⟨Z1041,Z4118,Z1041,Z1041⟩,Z1721,Z2427,Z3316⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3373,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2471⟩,⟨⟨Z516,Z3651,Z516,Z516⟩,(R Z1263 u90 90),(R u70 Z1950 70),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R Z2142 u58 58),Z2821⟩,⟨⟨(R Z868 u2 2),Z4074,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u28 Z1604 28),Z2333,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),(R (R Z4154 u51 51) u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1833,(R u121 Z2522 121)⟩,⟨⟨Z557,Z3712,Z557,Z557⟩,(R (R Z1371 u92 92) u123 123),(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3881,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,Z2201,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4090,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R Z1638 u92 92),Z2386,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3491,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1178,Z1852,Z2580⟩,⟨⟨Z599,Z3760,Z599,Z599⟩,(R u28 (R u26 Z1389 26) 28),(R Z2034 u8 8),Z2770⟩,⟨⟨Z771,(R (R Z4026 u51 51) u115 115),Z771,Z771⟩,Z1549,Z2259,Z2902⟩,⟨⟨Z1009,Z4106,Z1009,Z1009⟩,Z1693,Z2412,Z3304⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3589,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R Z1213 u72 72),(R Z1901 u69 69),Z2692⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,(R Z1454 u61 61),(R u57 Z2067 57),Z2794⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2276,Z3095⟩,⟨⟨(R Z1051 u69 69),Z4122,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2432,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3380,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1097 70),Z4142,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1797 u67 67) u115 115),(R Z2484 u110 110)⟩,⟨⟨(R Z524 u67 67),Z3656,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u26 Z1275 26),(R u7 Z1965 7),Z2729⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1487 26),(R (R Z2165 u105 105) u110 110),Z2836⟩,⟨⟨Z884,Z4078,Z884,Z884⟩,Z1617,Z2340,Z3211⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3434,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4158,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1838,(R Z2537 u115 115)⟩,⟨⟨Z564,Z3719,Z564,Z564⟩,(R u28 (R u26 Z1376 26) 28),(R u71 Z2003 71),Z2756⟩,⟨⟨(R u71 Z730 71),Z3885,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1530 u90 90),(R (R Z2219 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z981,Z4094,Z981,Z981⟩,(R u1 Z1650 1),Z2390,Z3292⟩⟩,⟨⟨⟨(R u26 Z427 26),Z3521,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1190,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨Z610,Z3765,Z610,Z610⟩,(R u28 Z1393 28),Z2042,Z2781⟩,⟨⟨Z778,Z4030,Z778,Z778⟩,Z1555,Z2263,Z2908⟩,⟨⟨Z1022,Z4110,Z1022,Z1022⟩,Z1704,Z2416,Z3308⟩⟩,⟨⟨⟨Z484,Z3606,Z484,Z484⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1915 6),(R Z2696 u115 115)⟩,⟨⟨(R u6 Z642 6),Z3826,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1459,(R u57 Z2076 57),Z2801⟩,⟨⟨(R u65 Z830 65),Z4047,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,(R Z2297 u61 61),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z1056 u69 69),(R (R Z4126 u51 51) u115 115),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2437,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3337,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1071 6),Z4131,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u66 66),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z500 u3 3),Z3632,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1234 57),(R u6 Z1924 6),Z2701⟩,⟨⟨(R u6 Z651 6),Z3833,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,Z2117,Z2806⟩,⟨⟨Z840,Z4067,Z840,Z840⟩,Z1585,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1105,(R (R Z4147 u51 51) u115 115),Z1105,Z1105⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u28 Z530 28),Z3670,(R u28 Z530 28),(R u28 Z530 28)⟩,Z1322,(R u7 Z1974 7),Z2739⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1499 26),Z2170,(R Z2853 u115 115)⟩,⟨⟨Z925,Z4083,Z925,Z925⟩,Z1628,Z2346,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3456,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),Z4163,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1843,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z576 u92 92),Z3739,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u28 Z1381 28),Z2017,Z2761⟩,⟨⟨Z749,Z4019,Z749,Z749⟩,Z1537,Z2252,Z2891⟩,⟨⟨Z996,Z4099,Z996,Z996⟩,(R u65 Z1670 65),Z2398,Z3297⟩⟩,⟨⟨⟨Z448,Z3563,Z448,Z448⟩,Z1198,Z1884,Z2685⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,Z1434,Z2051,Z2786⟩,⟨⟨(R Z789 u72 72),Z4036,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1565,Z2268,(R u57 Z2927 57)⟩,⟨⟨Z1035,Z4115,Z1035,Z1035⟩,(R Z1716 u2 2),Z2422,Z3313⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3352,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1077 6),Z4135,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1769 u3 3) u51 51),Z2468⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2712⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R (R Z2138 u44 44) u58 58),Z2814⟩,⟨⟨(R u26 Z856 26),(R (R Z4071 u51 51) u115 115),(R u26 Z856 26),(R u26 Z856 26)⟩,(R u28 Z1593 28),Z2330,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨(R Z549 u44 44),Z3707,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1362,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,(R (R Z2194 u44 44) u59 59),(R Z2858 u115 115)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4087,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R Z1635 u92 92),Z2383,Z3257⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3470,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1170,Z4167,Z1170,Z1170⟩,Z1849,Z2573⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,(R u28 (R u26 Z1386 26) 28),Z2025,Z2766⟩,⟨⟨(R Z760 u8 8),Z4023,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1544,Z2256,Z2899⟩,⟨⟨(R Z1002 u92 92),Z4103,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u65 Z1682 65),Z2409,Z3301⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3581,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1207,Z1892,Z2689⟩,⟨⟨(R Z628 u69 69),Z3803,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),(R Z2061 u72 72),Z2791⟩,⟨⟨(R u1 Z798 1),Z4040,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1570,Z2273,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1043,Z4119,Z1043,Z1043⟩,Z1722,Z2429,Z3317⟩⟩⟩,⟨⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,Z2481⟩,⟨⟨Z519,Z3652,Z519,Z519⟩,(R u28 (R u26 Z1270 26) 28),(R Z1952 u110 110),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3860,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1482 26),(R (R Z2143 u44 44) u58 58),(R Z2829 u51 51)⟩,⟨⟨Z872,Z4075,Z872,Z872⟩,(R Z1611 u64 64),Z2335,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),(R (R Z4155 u51 51) u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1835,(R u121 Z2523 121)⟩,⟨⟨Z558,Z3713,Z558,Z558⟩,(R (R Z1372 u92 92) u123 123),(R u71 Z1999 71),Z2753⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,Z2203,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z951,Z4091,Z951,Z951⟩,(R Z1639 u92 92),Z2387,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3495,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1181,Z1860,Z2583⟩,⟨⟨(R Z601 u5 5),Z3761,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u28 (R u26 Z1390 26) 28),(R Z2035 u8 8),Z2771⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1550,Z2260,Z2903⟩,⟨⟨Z1013,(R (R Z4107 u51 51) u115 115),Z1013,Z1013⟩,Z1695,Z2413,Z3305⟩⟩,⟨⟨⟨Z474,Z3591,Z474,Z474⟩,(R Z1214 u72 72),Z1905,Z2693⟩,⟨⟨(R u6 Z635 6),Z3818,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1455,(R u57 Z2070 57),Z2796⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2280,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z1053 u69 69),Z4123,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,Z2433,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1099 70),Z4143,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1798 u67 67) u115 115),(R Z2485 u110 110)⟩,⟨⟨(R Z525 u67 67),Z3661,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u26 Z1277 26),(R u7 Z1967 7),Z2730⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1488 26),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2840⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z4079,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1621,Z2341,Z3231⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1839,Z2541⟩,⟨⟨Z566,Z3722,Z566,Z566⟩,(R u28 (R u26 Z1377 26) 28),(R u71 Z2004 71),Z2757⟩,⟨⟨(R u71 Z732 71),Z3886,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1532 u90 90),(R (R Z2220 u105 105) u123 123),Z2886⟩,⟨⟨Z983,Z4095,Z983,Z983⟩,(R u1 Z1653 1),Z2392,Z3293⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3524,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1191,(R Z1875 u5 5),(R Z2591 u122 122)⟩,⟨⟨Z612,Z3767,Z612,Z612⟩,(R u28 Z1394 28),Z2043,Z2782⟩,⟨⟨Z781,Z4031,Z781,Z781⟩,Z1561,Z2264,Z2909⟩,⟨⟨(R Z1025 u5 5),Z4111,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2418,Z3309⟩⟩,⟨⟨⟨Z487,Z3610,Z487,Z487⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1918 6),(R Z2697 u115 115)⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,(R u57 Z2078 57),Z2802⟩,⟨⟨(R u65 Z832 65),Z4063,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1581,(R Z2299 u61 61),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z1057,Z4127,Z1057,Z1057⟩,(R Z1741 u66 66),Z2444,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1073 6),Z4132,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z503,Z3633,Z503,Z503⟩,(R u57 Z1235 57),(R u6 Z1925 6),Z2703⟩,⟨⟨(R u6 Z653 6),Z3835,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1471,Z2122,Z2808⟩,⟨⟨Z845,Z4068,Z845,Z845⟩,Z1586,(R (R Z2326 u110 110) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1110,Z4148,Z1110,Z1110⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R u28 Z533 28),Z3689,(R u28 Z533 28),(R u28 Z533 28)⟩,(R u28 Z1328 28),(R u7 Z1977 7),Z2742⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1500 26),Z2188,(R Z2854 u115 115)⟩,⟨⟨Z926,(R (R Z4084 u51 51) u115 115),Z926,Z926⟩,Z1629,Z2348,Z3245⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3458,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1158,Z4164,Z1158,Z1158⟩,Z1846,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z577 u92 92),Z3742,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1382 28),Z2019,Z2762⟩,⟨⟨Z752,Z4020,Z752,Z752⟩,Z1538,Z2253,Z2896⟩,⟨⟨(R Z998 u92 92),Z4100,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u65 Z1673 65),Z2399,Z3298⟩⟩,⟨⟨⟨Z451,Z3564,Z451,Z451⟩,Z1200,Z1886,Z2686⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,Z1439,Z2054,Z2787⟩,⟨⟨(R Z790 u72 72),Z4037,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1566,Z2269,(R u57 Z2928 57)⟩,⟨⟨Z1037,Z4116,Z1037,Z1037⟩,(R Z1718 u2 2),Z2424,Z3314⟩⟩⟩,⟨⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z1079,Z4136,Z1079,Z1079⟩,Z1773,Z2469⟩,⟨⟨Z510,Z3644,Z510,Z510⟩,(R u121 Z1260 121),(R u70 Z1944 70),Z2713⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),(R (R Z2140 u44 44) u58 58),Z2815⟩,⟨⟨(R u26 Z860 26),Z4072,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1595,Z2331,Z3199⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3417,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,(R Z2511 u51 51)⟩,⟨⟨Z554,Z3708,Z554,Z554⟩,Z1365,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,(R (R Z2195 u44 44) u59 59),Z2859⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4088,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R Z1636 u92 92),Z2384,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,Z1850,Z2577⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,(R u28 (R u26 Z1387 26) 28),Z2028,Z2767⟩,⟨⟨Z766,Z4024,Z766,Z766⟩,Z1546,Z2257,Z2900⟩,⟨⟨(R Z1003 u92 92),Z4104,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u65 Z1685 65),Z2410,Z3302⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3583,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R Z1210 u72 72),Z1895,Z2690⟩,⟨⟨(R Z631 u69 69),Z3806,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1451 u61 61),(R Z2062 u72 72),Z2792⟩,⟨⟨(R u1 Z802 1),Z4041,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1571,Z2274,Z3052⟩,⟨⟨Z1045,Z4120,Z1045,Z1045⟩,Z1724,Z2430,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3376,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1795 u67 67) u115 115),(R Z2482 u110 110)⟩,⟨⟨(R Z521 u67 67),Z3653,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u28 (R u26 Z1272 26) 28),Z1958,(R Z2725 u61 61)⟩,⟨⟨(R Z682 u110 110),Z3861,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1485,Z2158,Z2834⟩,⟨⟨Z875,Z4076,Z875,Z875⟩,Z1615,Z2337,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3427,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z1144 71),(R (R Z4156 u51 51) u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1836,(R u121 Z2531 121)⟩,⟨⟨Z560,Z3716,Z560,Z560⟩,(R (R Z1373 u92 92) u123 123),(R u71 Z2000 71),Z2754⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1528 u90 90),Z2214,(R Z2883 u64 64)⟩,⟨⟨(R u28 Z962 28),Z4092,(R u28 Z962 28),(R u28 Z962 28)⟩,(R u1 Z1644 1),Z2388,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z421,Z3517,Z421,Z421⟩,(R Z1184 u8 8),Z1866,Z2586⟩,⟨⟨(R Z602 u5 5),Z3762,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u28 (R u26 Z1391 26) 28),Z2038,Z2776⟩,⟨⟨Z775,Z4028,Z775,Z775⟩,Z1552,Z2261,Z2906⟩,⟨⟨Z1015,Z4108,Z1015,Z1015⟩,Z1696,Z2414,Z3306⟩⟩,⟨⟨⟨Z478,Z3593,Z478,Z478⟩,(R Z1215 u72 72),(R u6 Z1909 6),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R u57 Z2072 57),Z2797⟩,⟨⟨(R u65 Z826 65),Z4045,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2283,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z1054 u69 69),Z4124,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1731,Z2434,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,Z2486⟩,⟨⟨(R Z526 u67 67),Z3663,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u28 (R u26 Z1280 26) 28),(R u7 Z1968 7),Z2732⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,(R (R Z2167 u105 105) u122 122),Z2841⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z4080,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,Z1622,Z2342,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1840,Z2547⟩,⟨⟨Z568,Z3733,Z568,Z568⟩,(R u28 (R u26 Z1378 26) 28),Z2005,Z2758⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,(R Z1533 u90 90),(R (R Z2222 u105 105) u123 123),Z2887⟩,⟨⟨Z984,(R (R Z4096 u51 51) u115 115),Z984,Z984⟩,(R u1 Z1655 1),Z2394,Z3294⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3534,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1193,Z1880,(R Z2592 u122 122)⟩,⟨⟨Z613,Z3769,Z613,Z613⟩,(R u28 Z1395 28),Z2045,Z2783⟩,⟨⟨Z784,Z4033,Z784,Z784⟩,Z1562,Z2265,Z2910⟩,⟨⟨(R Z1027 u5 5),Z4112,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2419,Z3310⟩⟩,⟨⟨⟨Z490,Z3613,Z490,Z490⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1920 6),(R Z2698 u115 115)⟩,⟨⟨(R u6 Z647 6),Z3828,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R u57 Z2080 57),Z2803⟩,⟨⟨(R u65 Z834 65),Z4064,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1582,(R Z2302 u61 61),Z3158⟩,⟨⟨(R u6 Z1063 6),Z4128,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u66 66),(R (R Z2456 u44 44) u64 64),Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2303345 ok2303345)
