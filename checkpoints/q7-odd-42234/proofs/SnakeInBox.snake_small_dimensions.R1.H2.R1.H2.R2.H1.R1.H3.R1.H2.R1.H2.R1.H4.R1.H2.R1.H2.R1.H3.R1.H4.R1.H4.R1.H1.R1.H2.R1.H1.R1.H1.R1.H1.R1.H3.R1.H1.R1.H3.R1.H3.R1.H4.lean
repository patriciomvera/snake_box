import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (lf 828759099802173604) (lf 1053962173263995074) (lf 1071986469458493610)) (node (node (lf 1695919) (lf 15301927012) (lf 1695919) (lf 1695919)) (lf 11215841098488869093392) (lf 14430134419) (lf 140753327751344)) (node (node (lf 101715094462613) (lf 126456320278586) (lf 101715094462613) (lf 101715094462613)) (lf 8389107771) (lf 122610379350219) (lf 3178765)) (node (lf 14966579351) (lf 125908377182403) (lf 7181459523) (lf 3195211))) (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 15906480325) (lf 15906726061)) (node (node (lf 3422740499) (lf 13422362641) (lf 3422740499) (lf 3422740499)) (lf 103366442385556) (lf 119311307415701) (lf 208915598770236)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 8523341871) (lf 139103053717661) (lf 3162391)) (node (lf 3422904355) (lf 113812943986883) (lf 130307497681093) (lf 3424599))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 13893198023) (lf 69826438324303)) (node (node (lf 10268876947) (lf 16912449553) (lf 10268876947) (lf 10268876947)) (lf 1515689) (lf 122610110881943) (lf 210015244632126)) (node (node (lf 2214830101) (lf 136354072559706) (lf 2214830101) (lf 2214830101)) (lf 11806195463340117327904) (lf 52232909938767) (lf 3424553)) (node (lf 125905692565667) (lf 44535120453701) (lf 130857387704518) (lf 3391845))) (node (node (node (lf 1679533) (lf 1187975) (lf 1679533) (lf 1679533)) (lf 91277957943850287122169894) (lf 1728595) (lf 140203773485263)) (node (node (lf 118207768879251) (lf 102265856147496) (lf 118207768879251) (lf 118207768879251)) (lf 11584834534455804051482) (lf 136903762026697) (lf 17249050873)) (node (node (lf 2214846491) (lf 139654620758136) (lf 2214846491) (lf 2214846491)) (lf 15235342531) (lf 1144036915530023070) (lf 3178813)) (node (lf 11745419427) (lf 58829979623499) (lf 61030211084387) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (lf 828759099802157192) (lf 7315497035) (lf 68726792478821)) (node (node (lf 270353) (lf 15704580202) (lf 270353) (lf 270353)) (lf 797232803100295312) (lf 1744981) (lf 203416228479026)) (node (node (lf 7969714099905612644488) (lf 139650460008506) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107373) (lf 122610245001371) (lf 3326221)) (node (lf 2214846493) (lf 125908377247941) (lf 15369789603) (lf 3178833))) (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 129205167022243) (lf 5436465227) (lf 16980484325)) (node (node (lf 14161191059) (lf 14362001425) (lf 14161191059) (lf 14161191059)) (lf 12819161239) (lf 972894631594852500) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 12819325087) (lf 1135028616763637916) (lf 3375385)) (node (lf 15235063971) (lf 127007486189767) (lf 129757741859012) (lf 3359067))) (node (node (node (lf 7379382255801213173892) (lf 15436128358) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218155) (lf 16040714439) (lf 13503516619794991923246)) (node (node (lf 14295408787) (lf 92369177608216) (lf 14295408787) (lf 14295408787)) (lf 16711622825) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 10805813403) (lf 128658162139236) (lf 10805813403) (lf 10805813403)) (lf 1441185969377509408) (lf 69825364418639) (lf 3440943)) (node (lf 15369314469) (lf 114912455614661) (lf 1071983720075411622) (lf 3408231))) (node (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 16040468655) (lf 5704933395) (lf 9372022478413690945710)) (node (node (lf 10671546515) (lf 119858042454056) (lf 10671546515) (lf 10671546515)) (lf 105016045559979) (lf 1117012018962530504) (lf 3195139)) (node (lf 2080595991) (lf 1613893) (lf 23623090208) (lf 3408193)) (node (lf 8486285992611741450374) (lf 12175328513094859710530) (lf 13355938164705535475786) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 14027432139) (lf 68726792478765)) (node (node (lf 1319057) (lf 16912539772) (lf 1319057) (lf 1319057)) (lf 12685090981) (lf 186922681532436) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 125357748158536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021021) (lf 990912328639266970) (lf 3260687)) (node (lf 270365) (lf 1630279) (lf 15772442819) (lf 3375445))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 6375989323) (lf 16980484269)) (node (node (lf 945840594210685075) (lf 15301640209) (lf 945840594210685075) (lf 945840594210685075)) (lf 104465954029718) (lf 1540282755446358086) (lf 139104127525053)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 17114325167) (lf 6376087631) (lf 3522841)) (node (lf 1017906985415508131) (lf 127008023044291) (lf 129757741613220) (lf 3318163))) (node (node (node (lf 630801) (lf 16644087928) (lf 630801) (lf 630801)) (lf 12684992677) (lf 5436465225) (lf 16040943791)) (node (node (lf 14295474325) (lf 117657945423896) (lf 14295474325) (lf 14295474325)) (lf 16711622809) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 10805813397) (lf 128658296356966) (lf 10805813397) (lf 10805813397)) (lf 5033730115) (lf 122610245099679) (lf 3277107)) (node (lf 56628003282983) (lf 119311039013061) (lf 8121016393) (lf 3391851))) (node (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 6107586627) (lf 17248919761)) (node (node (lf 7895918115861830975622) (lf 136350717116456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104466222637226) (lf 1117012018828214424) (lf 3326211)) (node (lf 10805829787) (lf 55531042086981) (lf 1859683) (lf 3547567)) (node (lf 97318121824421) (lf 129206375243971) (lf 131407546245323) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 96218878664867) (lf 14027432133) (lf 13429788191944442740780)) (node (node (lf 1543675923) (lf 10201735192) (lf 1543675923) (lf 1543675923)) (lf 12617973924) (lf 121510330785941) (lf 140754200232120)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 1564735) (lf 121510733455517) (lf 3195157)) (node (lf 88521290481808) (lf 56630687883331) (lf 59930162520133) (lf 3490133))) (node (node (node (lf 581639) (lf 14228168788) (lf 581639) (lf 581639)) (lf 4094042157) (lf 14027448523) (lf 1957999)) (node (node (lf 46731190542357) (lf 15704342545) (lf 46731190542357) (lf 46731190542357)) (lf 8120639529) (lf 12617996332616565440534) (lf 139104060407996)) (node (node (lf 981886983818403986) (lf 139652339056726) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358177) (lf 8523604055) (lf 3277083)) (node (lf 55528357437477) (lf 8486466154191170060422) (lf 131407143526599) (lf 3490145))) (node (node (node (lf 1417361) (lf 17046741118) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 14027448525) (lf 17114718415)) (node (node (lf 47830836387863) (lf 128653061865496) (lf 47830836387863) (lf 47830836387863)) (lf 33539064487963) (lf 119311441764505) (lf 140203706269886)) (node (node (lf 14832345237) (lf 136355146301546) (lf 14832345237) (lf 14832345237)) (lf 14161584323) (lf 140202699579551) (lf 3359035)) (node (lf 127004935774371) (lf 972888033719779464) (lf 8120999977) (lf 3178861))) (node (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 14295916739) (lf 140753462198448)) (node (node (lf 10330428900450345598996) (lf 116560715481146) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466155389082) (lf 1558297154224275482) (lf 3482023)) (node (lf 10671579287) (lf 117111478853827) (lf 6778806307) (lf 3342661)) (node (lf 97318121824393) (lf 129207314800843) (lf 131407411765419) (lf 3506553))))) (node (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (lf 792726454291169416) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 927837191354318982) (lf 15435874311) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 14698569923) (lf 811091)) (node (node (lf 119307280507029) (lf 128655343566906) (lf 119307280507029) (lf 119307280507029)) (lf 8389107757) (lf 122610379350171) (lf 3195149)) (node (lf 14966841503) (lf 117111747322053) (lf 15504023779) (lf 3244363))) (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 15906611405) (lf 139104127639781)) (node (node (lf 3422773267) (lf 13422960712) (lf 3422773267) (lf 3422773267)) (lf 12819308711) (lf 121510330671253) (lf 25502392380)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 8523341855) (lf 1135028616763703500) (lf 3211543)) (node (lf 87650737709102135901454371) (lf 118210990497987) (lf 130307497681061) (lf 3473751))) (node (node (node (lf 40134926082057) (lf 15301640197) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 14966972619) (lf 69826438324271)) (node (node (lf 117108257235091) (lf 16912621692) (lf 117108257235091) (lf 117108257235091)) (lf 1515673) (lf 119311441649815) (lf 210015244501054)) (node (node (lf 4093911069) (lf 138553095848026) (lf 4093911069) (lf 4093911069)) (lf 1441185969646010416) (lf 69825364451415) (lf 3457321)) (node (lf 15369281699) (lf 5436416071) (lf 130857387704486) (lf 3424613))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702699) (lf 5839167571) (lf 140203773485231)) (node (node (lf 10671562903) (lf 109962437656616) (lf 10671562903) (lf 10671562903)) (lf 11584834534455803985946) (lf 119311307448473) (lf 141304291885304)) (node (node (lf 2214846487) (lf 139654889193596) (lf 2214846487) (lf 2214846487)) (lf 14161633475) (lf 1144036915261587614) (lf 3277117)) (node (lf 127005338427555) (lf 58829979639883) (lf 61030211084363) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (lf 1400875) (lf 5436448837) (lf 59930565189709)) (node (node (lf 401425) (lf 16643981319) (lf 401425) (lf 401425)) (lf 3959840803) (lf 186922681647172) (lf 1859795)) (node (node (lf 7969822190145161576596) (lf 116561655005256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107357) (lf 999920078253867210) (lf 3162383)) (node (lf 2214846489) (lf 7822338331541218279556) (lf 15772475619) (lf 3211601))) (node (node (node (lf 1122437) (lf 11274616837) (lf 1122437) (lf 1122437)) (lf 837765199746654370) (lf 5436465223) (lf 15906676941)) (node (node (lf 10403111059) (lf 14362484822) (lf 10403111059) (lf 10403111059)) (lf 12752191654) (lf 990909030104334484) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 139652204838996) (lf 102815008776339) (lf 102815008776339)) (lf 17114325179) (lf 1135028616360984732) (lf 3408153)) (node (lf 11476983971) (lf 127008023060679) (lf 129757741858980) (lf 3391835))) (node (node (node (lf 7379454313395251101828) (lf 15704342533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 16040845519) (lf 16040943847)) (node (node (lf 10537345173) (lf 102264782405656) (lf 10537345173) (lf 10537345173)) (lf 16711622809) (lf 999917878962176198) (lf 141304358887647)) (node (node (lf 10537361557) (lf 136354743648356) (lf 10537361557) (lf 10537361557)) (lf 1441184869865881632) (lf 69825364418591) (lf 3178801)) (node (lf 15369347237) (lf 119310502125765) (lf 8121016421) (lf 3424615))) (node (node (node (lf 647175) (lf 12482723847) (lf 647175) (lf 647175)) (lf 11745452199) (lf 6107619411) (lf 17248936173)) (node (node (lf 118208171532435) (lf 125355600674856) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559963) (lf 977398781112287384) (lf 3219847)) (node (lf 4228112411) (lf 55531042021443) (lf 193520355377184) (lf 3440961)) (node (lf 1384489) (lf 120410416455883) (lf 13355938164705535475754) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 58827831894059) (lf 13758980293) (lf 68726792429645)) (node (node (lf 1450129) (lf 17046683655) (lf 1450129) (lf 1450129)) (lf 12685090965) (lf 121510599237843) (lf 141303956054201)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 16980091053) (lf 999919527894007962) (lf 3293455)) (node (lf 270361) (lf 47833655337027) (lf 15772442787) (lf 3391829))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 3288703019) (lf 7449731147) (lf 139104127590605)) (node (node (lf 1220629) (lf 15302008932) (lf 1220629) (lf 1220629)) (lf 12752044182) (lf 1540282755446358038) (lf 140754468831452)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325151) (lf 8523604059) (lf 3162395)) (node (lf 1351717) (lf 127008023109831) (lf 1892455) (lf 3375457))) (node (node (node (lf 630813) (lf 16912449541) (lf 630813) (lf 630813)) (lf 15906218149) (lf 5436448841) (lf 17114718439)) (node (node (lf 7822122132367603810436) (lf 119856968712216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614182553) (lf 999917328870719638) (lf 140754603065566)) (node (node (lf 12684894365) (lf 136354877866086) (lf 12684894365) (lf 12684894365)) (lf 5033746499) (lf 140202699612367) (lf 3178809)) (node (lf 56628003266595) (lf 972891882211819716) (lf 8121016361) (lf 3441003))) (node (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 6107586579) (lf 17248919729)) (node (node (lf 1253401) (lf 138549740404776) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 1794139) (lf 3350935)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 6913040483) (lf 3178821)) (node (lf 101716168335525) (lf 129207314784459) (lf 130307900334283) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 14832771277) (lf 15906726117)) (node (node (lf 1812111379) (lf 11274616849) (lf 1812111379) (lf 1812111379)) (lf 12617973908) (lf 117112149942421) (lf 16711876792)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341807) (lf 139103053766861) (lf 3227925)) (node (lf 88521156264080) (lf 56630687948871) (lf 7315693637) (lf 3539285))) (node (node (node (lf 1122439) (lf 14362001413) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 14027448519) (lf 69826438324327)) (node (node (lf 10182728842672787832836) (lf 15704662122) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8120639513) (lf 119311441748167) (lf 2089087)) (node (node (lf 1286173) (lf 125358956118106) (lf 1286173) (lf 1286173)) (lf 4228325409) (lf 6376054815) (lf 3522845)) (node (lf 11342749859) (lf 8486466157489772093574) (lf 131407143526567) (lf 3514795))) (node (node (node (lf 1679505) (lf 139271) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 14027448521) (lf 17114718383)) (node (node (lf 10256524826167014998022) (lf 136349643374616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 34638576115739) (lf 136903762043081) (lf 141304359002361)) (node (node (lf 14832607389) (lf 138554169589866) (lf 14832607389) (lf 14832607389)) (lf 15235326147) (lf 1144036915530088654) (lf 3391803)) (node (lf 11745435815) (lf 972891882211819656) (lf 6778593321) (lf 3195245))) (node (node (node (lf 1695879) (lf 14630469639) (lf 1695879) (lf 1695879)) (lf 3288719405) (lf 14295916691) (lf 130857723101360)) (node (node (lf 10330428896601853558792) (lf 117660227125306) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 1558297154224209946) (lf 3514795)) (node (lf 12819095707) (lf 125907571876035) (lf 7181492323) (lf 3227975)) (node (lf 101716705222821) (lf 129207314768067) (lf 129207851638955) (lf 3539321))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (lf 828755251310133384) (lf 5436448843) (lf 1071985919098699946)) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 14698569875) (lf 811059)) (node (node (lf 119309428007061) (lf 136351925076026) (lf 119309428007061) (lf 119309428007061)) (lf 8389107741) (lf 121510733439179) (lf 3244301)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 15772459235) (lf 3260747))) (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 10134659219) (lf 14227767313) (lf 10134659219) (lf 10134659219)) (lf 12819308695) (lf 990910679573217476) (lf 208915598770236)) (node (node (lf 102814874558611) (lf 128657088397396) (lf 102814874558611) (lf 102814874558611)) (lf 69823216705567) (lf 995415378645057692) (lf 3227927)) (node (lf 11208532131) (lf 127007083520195) (lf 125909316706469) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 15301910628) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 16040714443) (lf 69826438291535)) (node (node (lf 10537312403) (lf 17046683665) (lf 10537312403) (lf 10537312403)) (lf 2039993) (lf 122609976631447) (lf 1720444884026638398)) (node (node (lf 4093878293) (lf 139652607492186) (lf 4093878293) (lf 4093878293)) (lf 1441185969646010400) (lf 69825364451407) (lf 3195179)) (node (lf 11611218085) (lf 5436416069) (lf 127008761233574) (lf 3457381))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 11879702695) (lf 6107603027) (lf 140203773452495)) (node (node (lf 118208171548823) (lf 116559507521576) (lf 118208171548823) (lf 118208171548823)) (lf 11584825526706189451290) (lf 136903762026649) (lf 3162371)) (node (lf 4228128799) (lf 15235375299) (lf 6376005665) (lf 3350935)) (node (lf 15503515811) (lf 58829979607107) (lf 59930565173323) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747504683) (lf 7315529805) (lf 59930565189677)) (node (node (lf 663569) (lf 16644104312) (lf 663569) (lf 663569)) (lf 3959840787) (lf 186922681647124) (lf 1851602)) (node (node (lf 7969822186296669536392) (lf 117661166649416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091067) (lf 999920078253867162) (lf 3211535)) (node (lf 270367) (lf 8412634141899923931268) (lf 15504007363) (lf 3260753))) (node (node (node (lf 1220741) (lf 11275378728) (lf 1220741) (lf 1220741)) (lf 1053937981860438178) (lf 6376005711) (lf 15906676909)) (node (node (lf 14161207443) (lf 14630469649) (lf 14161207443) (lf 14161207443)) (lf 12752191638) (lf 990910679573102740) (lf 141304224653501)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866543) (lf 1826911) (lf 3424537)) (node (lf 15235080355) (lf 118211393151171) (lf 125909249589412) (lf 3440987))) (node (node (node (lf 237585) (lf 15704563818) (lf 237585) (lf 237585)) (lf 12685025453) (lf 8781650092566125297862) (lf 17114718443)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 999917878962176150) (lf 141304358887615)) (node (node (lf 12684861595) (lf 138553766936676) (lf 12684861595) (lf 12684861595)) (lf 1597507) (lf 122610245099727) (lf 3162419)) (node (lf 8412490009117514285188) (lf 119311039013063) (lf 6913040457) (lf 3457383))) (node (node (node (lf 647199) (lf 12483354682) (lf 647199) (lf 647199)) (lf 12819226795) (lf 5839151171) (lf 17248936145)) (node (node (lf 14429642899) (lf 126455112319016) (lf 14429642899) (lf 14429642899)) (lf 103916399583387) (lf 1117012018962530456) (lf 3227907)) (node (lf 4228112407) (lf 46734412161093) (lf 193520355377184) (lf 3506497)) (node (lf 26940786647049) (lf 129206509478091) (lf 13355929156955920744490) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 58827831861283) (lf 14832738507) (lf 68726792429613)) (node (node (lf 1712273) (lf 17046757502) (lf 1712273) (lf 1712273)) (lf 12416491669) (lf 119311307530437) (lf 17181909208)) (node (node (lf 50031738724379) (lf 128656283091016) (lf 50031738724379) (lf 50031738724379)) (lf 16980091037) (lf 121510733455565) (lf 3326223)) (node (lf 88521357631641) (lf 47834058006599) (lf 8634112179769926238370) (lf 3424597))) (node (node (node (lf 188423) (lf 13422862408) (lf 188423) (lf 188423)) (lf 7315234859) (lf 7449731143) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 15435874321) (lf 15944596496403) (lf 15944596496403)) (lf 1515577) (lf 1540278906820018198) (lf 140754468831420)) (node (node (lf 981871590655615122) (lf 136353804124246) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019321196232862) (lf 6376087583) (lf 3195163)) (node (lf 55528088969251) (lf 7896134315035445444742) (lf 7449927751) (lf 3408225))) (node (node (node (lf 9887797121271134814212) (lf 16912523388) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 12396576851988690042896) (lf 16040911055)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 119311441764553) (lf 140754603065534)) (node (node (lf 14832378013) (lf 138553901154406) (lf 14832378013) (lf 14832378013)) (lf 13356277955) (lf 140202699612319) (lf 3211577)) (node (lf 10846892702916925472774) (lf 7969930299079227113608) (lf 6912811049) (lf 3457387))) (node (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 14430150867) (lf 17248690353)) (node (node (lf 18143619768341) (lf 139649252048936) (lf 18143619768341) (lf 18143619768341)) (lf 855787295844155546) (lf 50033349713947) (lf 3416479)) (node (lf 12819112095) (lf 97926681079912863791333380) (lf 7181475939) (lf 3195205)) (node (lf 92919941079177) (lf 120410416439491) (lf 130307900334251) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 57349) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 15906513101) (lf 16980484331)) (node (node (lf 3422724115) (lf 11275477032) (lf 3422724115) (lf 3422724115)) (lf 12349374612) (lf 121510599237829) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341791) (lf 139103053766813) (lf 3277077)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 59930162274341) (lf 3359063))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 14966989007) (lf 61030076833871)) (node (node (lf 10182981046450943836164) (lf 16643981329) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 66524279021593) (lf 119311441748119) (lf 69826438225983)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 4094107681) (lf 8523604047) (lf 3359011)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 1417373) (lf 1187847) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 14027432137) (lf 140203773485287)) (node (node (lf 10256777031044682629126) (lf 138548666662936) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638576050203) (lf 119311441666201) (lf 17249067261)) (node (node (lf 8117414157133615939732) (lf 139653681234026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13624729795) (lf 1004422578034032798) (lf 3506491)) (node (lf 127005338443943) (lf 972891882211803272) (lf 8120770601) (lf 3342701))) (node (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (lf 3288719401) (lf 14698602707) (lf 1153052362329948336)) (node (node (lf 10330428900450345598984) (lf 119859250413626) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4094124077) (lf 1558295504352788506) (lf 3547567)) (node (lf 14966579355) (lf 117111747289283) (lf 6913024067) (lf 3342663)) (node (lf 97318121808009) (lf 981897982156300482) (lf 1071986469458690250) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 828759099802173576) (lf 5167996997) (lf 1941613)) (node (node (lf 139273) (lf 15704342535) (lf 139273) (lf 139273)) (lf 11879686313) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11658900734477227884572) (lf 121510733439131) (lf 3260685)) (node (lf 1318945) (lf 125908377215173) (lf 15369789635) (lf 3342667))) (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 1695823) (lf 139104127639725)) (node (node (lf 10403094675) (lf 14228267092) (lf 10403094675) (lf 10403094675)) (lf 12416508055) (lf 990910679573217428) (lf 208915598770236)) (node (node (lf 120407060603027) (lf 136353669906516) (lf 120407060603027) (lf 120407060603027)) (lf 12819325103) (lf 1135028616763703452) (lf 3277079)) (node (lf 11476967587) (lf 118211393167559) (lf 130307497435301) (lf 3539287))) (node (node (node (lf 6198790635083801870468) (lf 15435874309) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 14966972615) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 17046839422) (lf 117108525670547) (lf 117108525670547)) (lf 12416524441) (lf 118211661586583) (lf 1720444884026638398)) (node (node (lf 10478020867438799962132) (lf 126459138850916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1441185969645944864) (lf 69825364451359) (lf 3457325)) (node (lf 125905692598437) (lf 5436416009) (lf 130857387475110) (lf 3506533))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 12819243183) (lf 5704933443) (lf 140203773452463)) (node (node (lf 14429659287) (lf 117659019165736) (lf 14429659287) (lf 14429659287)) (lf 11584834533905444192282) (lf 136903761928345) (lf 3187075)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 23623090256) (lf 3375425)) (node (lf 15503581351) (lf 12175256455500821782594) (lf 59930564976683) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 58827026571307) (lf 7315497029) (lf 68726792478797)) (node (node (lf 1187977) (lf 16912449543) (lf 1187977) (lf 1187977)) (lf 1378133375235407890) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 7969822190145161576584) (lf 119860189937736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021037) (lf 999920078253801626) (lf 3244303)) (node (lf 2214830105) (lf 8412670172895966150788) (lf 15504007331) (lf 3342673))) (node (node (node (lf 1351813) (lf 12482723845) (lf 1351813) (lf 1351813)) (lf 1053944579064430763) (lf 7449747535) (lf 16980484301)) (node (node (lf 14161240211) (lf 14630920282) (lf 14161240211) (lf 14161240211)) (lf 12349390998) (lf 1761367) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866527) (lf 6376087639) (lf 3490073)) (node (lf 15235113123) (lf 127007486173379) (lf 1062975421309026468) (lf 3490139))) (node (node (node (lf 368657) (lf 16643981317) (lf 368657) (lf 368657)) (lf 15906250925) (lf 1712209) (lf 16040943823)) (node (node (lf 14295441557) (lf 116558433779736) (lf 14295441557) (lf 14295441557)) (lf 16711622825) (lf 972895731106496662) (lf 141304358756543)) (node (node (lf 14832345243) (lf 139653278580836) (lf 14832345243) (lf 14832345243)) (lf 4765294659) (lf 140202699612375) (lf 3227955)) (node (lf 1368103) (lf 114912455614601) (lf 6913040425) (lf 3359083))) (node (node (node (lf 9961593105864873607174) (lf 13422362631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 5839151123) (lf 17248936113)) (node (node (lf 14429708439) (lf 128654135607336) (lf 14429708439) (lf 14429708439)) (lf 105015911211163) (lf 1117012018962432152) (lf 3260675)) (node (lf 6375858207) (lf 55531042054213) (lf 23622975520) (lf 3522881)) (node (lf 89462576903014139050622984) (lf 120410282221763) (lf 13355938164155175485482) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 15906480331) (lf 13429720636300764741676)) (node (node (lf 1204243) (lf 10200743953) (lf 1204243) (lf 1204243)) (lf 12684927125) (lf 119311307530389) (lf 17181909176)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (lf 1135011022429847708) (lf 139103053766869) (lf 3178773)) (node (lf 88521290514576) (lf 56630687899719) (lf 1876069) (lf 3473749))) (node (node (node (lf 319495) (lf 14227767301) (lf 319495) (lf 319495)) (lf 3288703013) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 46730922074131) (lf 15436226662) (lf 46730922074131) (lf 46730922074131)) (lf 3825541145) (lf 1540282755446259734) (lf 140754468700348)) (node (node (lf 981886983952629915) (lf 138552827412566) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228358201) (lf 6376054863) (lf 3244315)) (node (lf 55528357404707) (lf 8486430125394151096454) (lf 13208364209366475784230) (lf 3440993))) (node (node (node (lf 1286289) (lf 17046683653) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 114912858317001) (lf 16040911023)) (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (lf 33539064487979) (lf 136903762043093) (lf 140754602934462)) (node (node (lf 12684861589) (lf 139653412798566) (lf 12684861589) (lf 12684861589)) (lf 13624713411) (lf 140202699579599) (lf 3326265)) (node (lf 11342766243) (lf 936859236700815496) (lf 8121000009) (lf 3539307))) (node (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 14698586323) (lf 140753462198480)) (node (node (lf 31338296188951) (lf 109963645616186) (lf 31338296188951) (lf 31338296188951)) (lf 103366643761306) (lf 1558297154224275530) (lf 3449251)) (node (lf 14966595743) (lf 112713432342723) (lf 6778806339) (lf 3227973)) (node (lf 101716705222823) (lf 129206509461699) (lf 131407411962027) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 1105925) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 14832738501) (lf 15906726093)) (node (node (lf 1812127763) (lf 12482723857) (lf 1812127763) (lf 1812127763)) (lf 12617810068) (lf 121510599237781) (lf 25502392428)) (node (node (lf 87421711769747) (lf 119860995244116) (lf 87421711769747) (lf 87421711769747)) (lf 8523341883) (lf 139103053717709) (lf 3326229)) (node (lf 2886000675) (lf 98531217785703672605851654) (lf 13134568224772871192612) (lf 3408215))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 16040730831) (lf 61030076833839)) (node (node (lf 86321931657363) (lf 16644186232) (lf 86321931657363) (lf 86321931657363)) (lf 1405189058262794264) (lf 122610110881991) (lf 210015244632158)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 4094042145) (lf 8523603999) (lf 3227943)) (node (lf 11611185315) (lf 1646665) (lf 131407143297191) (lf 3375461))) (node (node (node (lf 1679517) (lf 1105937) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 941365585509941392) (lf 131407411994799)) (node (node (lf 10268893331) (lf 139648178307096) (lf 10268893331) (lf 10268893331)) (lf 11584834534455804051498) (lf 136903762043033) (lf 17249067257)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 14161600707) (lf 1144036915530088606) (lf 3522875)) (node (lf 15503532199) (lf 1663051) (lf 1925227) (lf 3285391))) (node (node (node (lf 1695903) (lf 15301640199) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 14430134467) (lf 140753461969072)) (node (node (lf 10330428900450345582600) (lf 125356808634426) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094124061) (lf 12765570287405265141786) (lf 3383707)) (node (lf 12819095703) (lf 125907840311491) (lf 6913024035) (lf 3162443)) (node (lf 6789194545579406164104) (lf 1053955576194228418) (lf 1071986469458690218) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c1a54af183221c0e381806e95df0254049805b00b2194c56f8aed8c6e19ea575c5ef0bd610241f34ae98c121a7a570c1b30126023c2e58ae104112b9e15d889895cb064c2b64ae385920822570c2c9117d2b7e04a80930dba274256ec46509152b6e0ef82b28e031c0402a4ad58a5a14cc56a4ad98cd219ea56bcacb0d4525b64b687f295ab142c45746e787220da41eb46e58dce1b92569c39709612b3656687f895a3181c3404acf81262aaa566c9f509192b2e40386f70fe61a42564c3d71145286623e8a18958f01bc32487130f621f82562c211042a13e427b811502320f941f0897e8eff1ff43bf4ac386ae104c1c74ac1834a0a9c14e4abf88ee143255ec6b70d6a14844be4abb83be081a55cc41d083216a255bc65703c6170a549c3b315252ad620f838a956711fc1d885c109a6195c32a80ef01052ac620f838e955f195c33f4aad8ca622da555c05900b6025431b86809553246c2ed894e954f160c2d64aa5808603fa551c93909ae24aa550caa11226176c4764aa18b9a173c4714a9f88fa144c28584d3015614740994a9d899a0f34269498d8a3a263254dc3a90b812a6634584a8952f075c1574a9583be0aba549c6550b812a4630385a8951f07941574a8d8a5e15a2545c6530b852a26425860910852a1e4f987f08f8f094403147998f32167c37d87c6950b0b4434b4a838b161702540c1cf055d29fe37f879d096129f634f8a7b93da200253cc4df0d3529de32689b694eb14e45298a6d93ae12c252ec7f50f41296e4cb84b0949b20443ce4a3f839216aa51cc63113b30c4c35a496988ee1a3241dc5850d1920ce0e4882b8b0a186c2d5471590562934427442f885a10ba379c06f0de61c52415c83b01aa25a407b8a3f14da28744e782b501e60adc41581df108e296c18c8821103e008c52e882f060228e441b84e1009220cc53a86ff101e294c4ec4a758ece0d1c13c85cd041207244214a5d86320cac52e885694e7294c538c80f0dfe1ecc2b44a6d856a1a6a4b4c0d5107625a452b49cb88d614bc27c49698326009401380ff0e5a1bdc3b587290dfe203c50e8319068a294c42b86db0656214c180882e907720ec06a89cb01ee28fc524896909ae20dc36f8857056a0adc4158a6d139d28f651e849094df1e4c40287b494db00a401386e110a612443c887930f2a1bfc37a86f7101e1ed440386c10ade1a8c34f8639089e0bec303867b03e20a624b4c821103e008c15b882b143a273c0ed81d712d2133c26684470306020a535c355076d272e41d80d50052009c012819301fe1cac39686f50dee1e4c3db8a6b1396124441b4a6b8a5a15a2322c6450d7d29a6162869a94cf04c417c4a658c56018a531c61b0cf51d063fa874094c30e1c2d4497d8c5e25f251cca39143d297e4b5879494bb294c40786ff0f6614e42b44a5b8dc2214a52cc1df0b85295e162869694ab0cac1794a538a721b0a528c6650da529360c98a4c949f0eac2e04a4d8576009c01280ff14971cbc37d87f90d21292618c8a1c948f15a4522c6bf148727b43d94a4184e2020a51fc2b50d2d28f63ca856f14771bdc3db4a398f321a8c37d880a932326444074a378a6615a234cc2c50d3110be21786be946b20143e04a338f761cba518c63b0b6d28be37b87f28e671ff43994a2d8fe61fd43b54a2b8d8610dc360470d80de047438687358ffe1cd2514c69113de1b0a513c4b1086a1afa512c6ff101e1b0a511c30d05e5287e0148027143d28861c48062943f118c2474a1d858a0ab250dc3010d451d0e37c8742943315341fc8512942f0df42524a158c6a018a509c6530da928461d884d2941f1fc4506c8051005282e37a88030d45282626b869a940f135c34c49d58052009c4ea4a0589b61a52501c5330d8528060e4829893ff0fec28949fd8ca61b4a4fdc7f10d2127e6314868093ef0b0415749f58df61e624f9c8050f2527c6167869a93df1fbc4f6c811101d27ae2a784d293d3203c37f89e78fde1a4239fc7ed0e7d1d6637f875893cb18a435a49e38ca6171a4f0c3ab13a5277e1c383dc93bb1b8434a49db89c21a524ecc6df10ad275e3d087f510291dee3f6877a8a8311ac2a0839b09612756232848e93a711d426a84ce93a3194c33f49cf858a0aba4e6c41f00c5272e23a84d7099927261a8840707ce0dd43b9c77f0ffa1dca4e3c5ad0b5610843168062938b16b42d58421071526e622489b8938708a430249c183b217124dfc64b0c0926f62ba86090bd126ee40087cf90221f3a4dcc275010526de36f86d2936b163c01049b38aea17ba4d8c21b05e926be36e86d6935b162434649ab8dba26a632c86d28f9b1f8c3e6497192e200324d3c0b30919269619785590db1268e36e86d4934304c4286499f872211324cec6f90f89266e1b7848a933312cc246899793221e724cac61d0bf9264e2c5868c93231bfc3c8498f890a120c010498d8a36018a4c5c5ff0c0a095420b8062931318742ff49878c9a17fa4c2c6dd0d651c0e38686eb80aa1bac38146e58dca00324c1c59107f6180a4c0c5910b2600824bfc00d00aa1b943fe870092f325e4385497d8c62018a4bdc77f12f31ff43c449778c4e1894031497587f2154c28549738756132a4b8c06f0dd21ffc386496f8e1a01ba4b6c69f12d71bdc403496988fe1204010496783be17124b2c0cf0951) (ReplayFast.packedGroup 6 0x291e04a80930dc219fa0dac5df012a024c40788130dfe1bd43df87ef148e22fc37089f90aea177c58c8695036a2b842cf4a478126023c34882b516e6291c4594b75957622725b9c095012601d403986290cf62d4c3344b718756136c1ed4b6f89b61a6a5b6c1930ad11f2e3fa87ca96d720644fa848a96d3187433449f993f222ca5b3c58b0bf92d96073810e96c7015c41280e701da034a5b0c05b00ae14aa3c9c07500e2158c02d80570f2614aa3ccc6290b551e4e3cc852d0f252d7e00d801d0b292d763cf88050fcd1e4e3c988bf0db6295a5adc7b50ad12d662318397132f0dbc258899709152d5e04a808f00ea218402d8825077a0e3c1eb479d8db6173c58d86968f27229c4558093011e1a3c27687930d220ad415c889d0412081c0e481df16891e4e2318091011e1fbc3f886ff0dea1e743c984b3165e035405982c3020d2d5619582f8936b2184412858d13692d4e2c1868c96a319fc5a7c6810ca618a45a2c8b71333172c4594799914e22ac5a288bf133214b4048808f169622640878109056a02cc3cc869096970aec0c986910ad228ee51d87f296930bec3514a5b94b62cba5a2c07500e2016c02b85630a561b6c34c4999914e14b403a807100b6015c2b1852b133222fc36d8b44933322ac06a899901662d22588cb1102212d165a28b490d3222fa5a4c0d51156118c259879d0dfe1e44245836916922d2c451836f11660a740e48b4d8bba22725a5c095011e0f725a4c095011e0b0444e85dd168f0f744514b4581aa22ac059899988c626625a1ca4d0fdd2d06059829a967f0f6c4514b3d8632035450e4b3b812a024c02d80590dc21afc31b8b398c7219ea3e2c46309151b9e37385970dbe2bbc37cc697116e173c58d46e7964e231c29c84e1114e118c0f688bb0aea02540478b1916721e443cb86ff0df21e743e284b10dce167a59cc4e1165e229a59bc6390d7d2cd637384b096670e441eb4b27914617342ed88b7113a2b6e1648ada9647145c2854b0386321b0a56dc093011e2aea37bc2c9055d03e60f688bb0aea02cc07c88990dee230c06788a715b6137c27388ab1146118c1b7848f0f2e1be43e2859f0dc2167256dc8bf01f222640828093011e291e2ec85cb113a2aec45b47998fe21bd43c98b2e8def15d430486f7114e13942718afb117d1bde3cc88bf0d3e201c37b8795165e2c0c45547999646139c45588a306de1e6459740f98166165c04a809300b6016459380f90c6e2b6c45f8a470d012cc61678696948f22ec2ba81ed164622ac04a80930cf61b7c31c88c70326291a597c46309192c8e26b8ae11646229a523c539148d062e0c5856c95b7230c2ec85cb113a22dc1a086fb92da1a4224bc6f510061a7a1a0c093011e0ad455d40f981f21b742cb80f3068203e402b88250d6e127c069801b003a02a43468aef0b2903e607c8341092e1bec35b4ac983ca17223e0c1e50b891cbe04a808f0bb62b2237dc05b00ae1bea24bc8bb0aea07b40798341164e03e4059807500e2016c02b88250d6e127c45380d3003a02a405383ff0a26158c24b88bf15c22c8a07cc8c7016622ec3e088af0a6603e237dc49f0a4903e637088bf0576064c34887ef0ff21bfc37d880f0e5e1b0c35f80f9063218ec2ec80d5116e2b6c44e47c1892e1b8445f4497892e1f0437a87f1165b0aec34844978d1e2c9c07981ed117615d404a808f00ea01c402d859f0b96175c1b488b711462bdc1eb84ed0ac60e9424f849707fe142a593c34101e622ec03a805b00ae2094303860911862c9c37088bf0576064c34887f30dee1edc35c849f0a4a15a406984ed08fa14b400e80a716570ffc2894b29863e280a593c3410c0e22ec30486b511852c9618f8b1d83260d121a0c341117e0a5c1498093011e1764104889c868302cc0f688bb0aea0d0445584d715c2229c58e8b238b3e1f1437c879709212c7645d8b19812a024c303860911862c4e370868096031654346476f90360d1437ec6fd0edd0d0617d83410dc20a4c34b4341816622ec2cb80950126016c02c88c30c6e18241a088a709c2228c58288010dfe203c2e688b70cf62bbc31c88c70e5714e435f434188c60d0424641ed836a1bd43958769162622fc58e81ec8683297c35341ed83662c6444e81ed1132139c58041ed913a2c7c05981b3056e2c2c06a829905f60ab418c8193056e03fc0f683409643064c02182b701fd2c7e0d9829c963b2c4c16288be96370b2444e4b198126023c104496b92d61f0a58bc2c505312c4e0da86f50fe206cc5894b158b9622da589c093011e176444e820916230ad43484b0f8bb22272586c46d0dc92c2e0c980f89613033c14e4b0785860a72582c6090d412c0e26e8afb8bae228a101c0b3092106d6101889d036a176445f41b5840622743c981b3036a0b1457d88ab09b62c0257dcafb114e1384580c5db11452bee231848f15a302cc14e459d812a024c56841b5840622740da81b90f262b84455859d1146138427388a711320dc41b5846315f6123257fc2c505392bee42e8821010a02dc05c897e8b3b167440181b306de229c162859700b6016457d863715fb1b8434b4afb853a0a6424f82fb15f61a844614afb8dc21aca570c4db09ae228c1b788a684072b8445b81b30126023c0ef820295f30c6415946e98ffe1ba257bc095011e2bd61d583d695e7)) (q (ReplayFast.packedGroup 6 0x2a7c295849309ca226436f88c70a72064c2b487b90f76206456fcb5316752a7e4c78a9e8f871fd43e14a9f812a024c33f8653118e167446185391729263e3f9882510c2016c28b8b1315de22cc463868d0906263c1c78a9f0e5e270444e4a9f8fe6167429c8517114e2b8431c846307222d3a4c0c7a50f76206435f459d8fe622ac23e868d115606d42ce88bf0fe611f45b184d31786137c56f851700e2015c412807500b626045e28bd301a60d9454f4981836a1fcc455847d16c6134c412886101da26025e9c47d09a6137c0388057104a01d402d8bc507fe034c54fca9f058a0c3414d4b639156167445f8bc309b62b7c430807517a60d845b14bd38fe62cfc4554b6396c60eda5e1c59d117e1a642ce88bf0dc22b7a5c0c8150e5b1fd43964adf9156167445f805700b62e3c295459d9156015c02d8adf170216725d3c4d5174d2e065c0852a8b3b2f0c2ce868f0dc5200e2b8868c8b3b230c34887f1100a200c2ce869e97a3050c2b44b638fe611f45e84adf8fe622ac23e81b515be134c5b18bd18d1a2f362dc8ae096c722dc5e187f308fa01cc03a8ae10d1a19a42c2899895bf1fcc28b88ab178611f4412886101da2d8c5e68bd116d21abc56f4bd18fe611f45e84bcd915603b43f9847d179a2f464da868c979b22ac073868f0fe6145c23e81b5099613c40768095011e22dc2e583d711660dec5e64bc397862d4636e8b509787015c02d8bc30a552f3e2c3868c979b209443089ad00412f1600e80ab16552f0e04a8093178a22dc329867b1786162c2e0861b07562bec4594bc395de160c5e14bc58b96174445988a309aa2eda5e1c7f3167f11f434645fb8bf60be256fc68d053e0d840d4802093f3064c2b747f380ae016c29287f311662f1445f89f9036a209402d8bcd15be22ac5dc83b107560e345a349fd8dba27f256fcbc5117e2f0c457852f08d62f343f988b313f202540478ae115be18e446386bf102a1fd43d084b10722175c59f4bcd978a22fc3f98b4497970254047886100ea0f6c1ee8379077927be4f786be9793025404986390c7619f430e88ba978b27e45e2869896d30254049807300ea2b845b48680978f0b4c44e4bc58dc22f0e02b805b0a512f0634f8807177f1fd43d084b0977b042444c47f380ae016c3f98528976f17445db4bbb8c721b025dbc9df11451fce3f98ae093bf025404789de9623044444c4a87950e122a3f9c05700b618a43f9864b0b0a22dc58988bf16221492589c629012a024c5894b118ba216a41c388a28fe718a431c89f9115e02540498091011e015c02d8bb70b06194c2d48681118e1b8445f85250a66128c35f8815101e1fd440887f30f6615a40c98b1111312ede0398075176e19a25dcc47509952ede314809501261b743404bb38b0607242d64b73863e1b025a7ca6d0d7d279618689e4890f006c00f84868e1f1c3c03749f9915e06d402b805b0a4a14a45a784e311462dcc46386dd13f12dce26c88ab09c6228c235852f17662dca5dac06f0e221f7c39380da9767205440787f510221e843d984b1175f0f0c2b34b4f836a2d3c45f84e109ae228c455846b0a5e2ebc5d988b7072e12c43d287bb10322b8459b88c697671b8404a80930d0218a44598adb1763176c44e4baf89c2228c36d89f98da602540498653116e17344fc4b51812a024c5a84b4f975e231c36e809501262d3c5704baf913214cc5b687b90f7620642998b7286830af41a0889c975b2db444c4bab8ade2ea63dd87b8974f11d44b94b09961222da5d1c01d02622caa5d0c3d511452e7e32686d8937726ec2f54a0f941e1aa25cec3810b512c262c188b295cf024404782d109ca2e4237ac4610d1915865d08568836b14b45cf8b9d15ce1b7c45f85611696226403880750aba06d423b86cb0d9e0b0c4618b4b11322c243f886f51006033c5a4829a96130254049886100b6016441286910cf60ae444e8b09055a1a340e480df130218da573cb9f173a06d457388bf012a024c34a86970cfe13841648653114622742ea88b695cf230c04a80931746194c32688b70d022aac303869f10061bd43f88ae7174b17444514ae7812a023c1c383dd09c62b9c3484ba3812a024c33f4ba1949a1eca5cfc561036a01d403885170ab92e762b0807500e2158a5cac09501262e525cdc095011e17641ee838711652e4606781108ac306d45c888bf170215825ccca7b0d4515862b08b91172f1a4445f4b958d0219fc3038b938c722df634f86ff94f61afa2b0cb7d0ac2230c5c888c70a5a025404987ef0fe21bfc37a880f10061afc34f86390c0e1b8c33e4b47812a023c2eb8b46972306d45c7c4d714d12e362b48b8b8d462e2650687b4970f024404780e7021f0b2c0874561836a01d403885170ac12e16064829e97070c341784b818122023c15a82bb1132039c26c810e96fb015c02d854f0a52025404986dd16fa1a025bfc3390ad12df602b805b0a9e14a431488b316fa22fc56f8b1496fb015c02d854f0a521b740da84d70d291e4e5af868c836b016c02b8793036a153c29241b596c21e4c296805b00ae231c2928b7b036917de34685f705f12dee30e80950126023c57086390c961a0445b86e1117e1afc40786ff0fde1a442e585d3056a22cc5bcc89d16ef072410441b588fa22ec46381b516e71afc31c8ae1812a024c33f86ab0cf5) (ReplayFast.packedGroup 6 0x207e12185fe900b006c4024811808200fc2e4480581921ffe14e829b0ffb09440e647f587f60d9a3f6c4e10d351fae2fe82490c091fa60c982b706951f9e2c68ab2804320f401047e590721faa3f1c8550fd11f7e42887e68fb721643f247bb909a1f8a3d8c8350fbd1ebe41487da8f5721243dd47a9908a1ec23d2c82d0f5d1e3641887aa8ecb21043d44083904a1e9201dc8230f1900ae015803a8047008c3b2404b8056012a023c02b008d01260158048803300640414017802e020a00ac0150105008643c80208fd721d401047e9912200823f3c88d00411f9644a80208fc7222401047df90e200823edc86500411eee44280208f63220401047af90d200823d5c86d00411ea643e80208f4b2184010478d90be008203cc079004101de03b802080830104010403f807e008201dc03b00411d9640f802080f701ec010403d807a008202ac76500a900363b2800c8eaf1d943ab471f8eca1c7a037c7b100dd1c1e3ef87068de31f7c37846ef8fbe1bba3c2c7df0f191e063ef87848e131fb438446ed8fda1bb2392c7ed0e491c6e3f6871a8ee31ffc3ed475f8ffe1e023a2c7ff0e891c663ff87188e231ff438847218ffa1c8239dc7f50e751d6e40287e68ea320143d5474f900a1d6a389c8110e25068e40881a28e9b20443d441478ee2051a3a4c7710ebd1cc63b887308e8f1eec3d7473d8f761e92120c7e304811a263f586888e771fa434447138fca1a22147c751051d1c463a6828e8e131d3c14742618e920982120c7470481068e39e81a2828f1cec0a3406f8e2601ba383c71100dd015638480548e0b1c1402a46f18e0e0152006c6f100191bbe377800c8ddb1bb400649c38b26270a5cec58d17392ace00c8ab297bb01045ee4ba3890a2e8a518c57b14612f6e0208bda956f163c55b49bf8b1626fa140c08b050102f601380bc81bb00d406e40db806a036a0eac03703a90e7601c839c873f00e41cf437580520dd24e4c02913910dce01483729383163c4e04455811a115205dc0270175107604a841c970f137c5c34a6b808229aa55ac03115692ac60188ab0877b01041de43b580820ed21dcc04107710eee02083ba876f01041db404b8076012a22fc09508bd034e01680d28513024c144419981220662023c03b008d066e048819a809300ec02449b9808226e2078c03d01e10e2e018838a832f02440cb41e9807e07a21c7c031071d0e36018838c839b00bc0e64ae188262b82561c031158510fe33c843f0d011f563f187d4941f283c3484c1795962c1260ac0450221304e4f4872a9823150c48f47d1900a1f42607c3850b6130360be82f2981711ac48e4c098c3e1884031470b8e1601ba603c2490459301629f86c29807150c600c46b09612ffe3518a0d0f3d1ba6374800c97cf2f9c2b647778fda1dda5fec22705e12fee17d82f08eeb1e2c3ff877497f301140834bf783560bc25fac5850b1208b41784bf3848a0bc25f8c26b05f12fbe31d86be92f311544bc806e97db14b42654beb8a9e1b625f4c46b123d2f9e22783da97cb0e142d4498b85f20bc40a6898a94cb18b45324793815e1e4a5f1c1df05552f860f282b297bf201c3db8bd10d451f062c787c097bb0ed421d84490cf52f6e19489b897b309bc1164bd78a42147c0314bd58a662d2a5e9c5370ada10ac2584bcd83060cd25e5c29d0532055c0694bc78602240a4e2c9c5006216b220ec41d08bd1f9e3f38688978b0f042b34bc3837a16aa520c03f14812ef632d8bad865a1b525d0c65b06621b524cdc46513352e5623a84d7094d2dee36f8a5696d30c3435b4b63911a020a5b0c55906661b5a5aec50d0a1e0d8c1ff4b358ae615d44a8470b8ffa1c2a570c35707fd203e4a084e1121d1fce016815712f91e863448b5d09611e5645b8795118e22cc24988bf0bb222743298aef0b1629623cac1b50926167429c88c30d761b8c5ca41b5892622fc459859d0fe606d404a808f0a2e229c231880f116e175c45189fd15c2231c31c85390d7e20543fa87950f422cd4245499993fa231a407c4930f73266445f46db86560aca249c6db092622dc58988b30f3a1b6c370849316d11b6e5b0859d092622dc40784e509c2226445183970db6231c29c81930ad21edc3dc87f50f761e8440c84b7169f2cf452946db8dbe1b6c34b480f901e231c56fc6df0d29203e2ce849316c22b7c45b84af1796228c1cb88c3012a024c048808f00e601d435d8539169e19ec31c86690e56161440a880f0b521fd440884a30f421ecc25b856901aa064c5de4b4f8c0e186c45d863b14fa1caa56fc4af15be22ca59dcae911752c6e303869e95bf22dc2e68bcb11451b9e04a808f07220e5c5d046a785f61a9a36dc5d51635124e24981b515be2cec36d86e69677124c56f859d118e14e45bd4adf8926162c3f9805700b625a42954aab8c961702531c0950126192c5314a9f89c2277a4eeca5f0915263e3fa87948dcf19743694493892616743f9805700b6277434a86df0a56231c23b85390dce203c40887b315ce2eb2373c6df118e14e456f44938b3a12bc3f98095011e209402d84930b1a160c459898f0a2e0e3c3738a9f0d2e2f341eb872f178e13aa54fc6af0d262d024c7c05b0926015c29585831166016c02c8637012a024c04784e111462aac33d86930bb616ec103889c8927263c2ce805700b6))) (q (q (ReplayFast.packedGroup 6 0x271a031c00f00c525de00789769b0710841c64d818a861afa6bfc41307f9348e15d8d229afb05340994d7b8af61cea6bcc245045521160a7813482df10b40b748418b1617223d2c29b053e0b3c0e6465f85820732016c5390acd004e07782ac8023162c32f8d2a801f00b442280130022003c42082c50fbe0b042ec87a49aef05e40784d7582f204d26b9c3971ae311ac29784b09adf0edc2694d6d8ac212c26b5c3050d4535a607782b29ac311ac6b04d678c761b026b2c44f04f219ea6b1c65b064e1b62540c0d5150135862a184b29abf061c5fc4d5d86461c0a6adc5430d853566235852f0965355e23184b490a319842a986d882cb05940b386c280630aa4269402f84e207a2016c03110a200b40178afe9aab28343b44031802600440078d5500621e926aac02d005e354e160829c9aa315bc21684549a9f0c3414f47e18fc202ea6a6c4650919352e32986d89a930bec1794ca389b2328a6a3c22705f13516113832d05f1350e11682f6945b1a4451683449a8309bc17c4d3f8cae09ac2e148498c821c2a018c031005e174c4244d3d8c261a7a69dc09b02352d0e3488b43096934e623b84aa9a6f14cc36184f90632044c17947638de21d8a69ac35107cd212655388489a671c4c3f74325864a3012698c40b0f890506697834502822cba697c145165d34b626e84cc9a57089c2ff4599941a166434f4d298c96293a2ccc9f30eb616642454d278caa170a692c18302fa0bd2691c193068a1dac5178b2c82e704440868173032d3486642880a9a3f0dc41b5897e9a3b1c4c4004d1b88861442354c61506061aa268cc0cf0535345e02f805d0c6d345617d829e9a270e641cd89709a230c4c18a8062939b1ad43598313062a27323e3c6b50d6616ac0ad87c69a1f0d541de4d0d85e6091c17c4d0b85e60bdc1368c069a130cac1784373880e0dca555c58b1555341e16282aa9a0b155c33286d88f7716342c787ba82df05bc4b74a21894e12a40ad8a209a070e0c66e4d01802e006401e45458a8a191267fc64b0b8533f61c485a899f7151435f4cf988ca13e267bc46319eb12cc679cb430d2133c652e84b499df20043a684f693eb27d43444ced88c6239250ac633142933ae01c8035096933a602a878e99cf0c7c65386c299cb0adc65a4ce38f6e2f7c62140f594ba263c63180f5165d338615b81930691337e1ab841307192a662708387153216b21c9c39319a5337623a84d50949336e26c84a699b311d423b898a99af203437e8caa99ab0e1c2544cd388da12c2668c2cb14f1333e23184b0999b139c34d410f81ce137c087497389b625ca665c74d0f6532fe65f850a99931a743714cc7870e331630d85a89987121434647998b061e62660c9590aea252a65fc17d0a2132f60f385c8950724cc541893099771d3c3b44cb9921e2e9c49e4cb78c461ae265ac31f195532ce15e86909963031c0ae4caf85be0b8c146811c994f329c4094cad8822117a655c301163932a634887f1194f283450d4bbf902a0e5c5df4ca58b062982651c475095132860aa8110993f29ec361485b87d21e1c02a885b001905a62028566813f05a404f811c993b010c07e4c9b802e1e9264cc0170fbd323e64788da992f1a444454c839906202a64ac09908de12ca649c63b12a53246228856c991f14b429c8c4b1269009601380250e2a03ea646c3870b61322e1c384a4944f11bc04f84b28a9315245134c89886a12c2536c54914da1912634c53d18d1321e40c8c858326320e5d4856899031adc35a8635131931fe26e8c488aef15e42bb86e898fb14e46314c7b88ce11a43744c7986d216b263bc5850b5531d60d5822a98e711f426f8c4898e3118c49c4c6f81ce31b626e83ab099d31ae0f283b318bd31a62178566970f22645c388aa98cf0dbc248458188ce160439d4c658b2608842ff4c6388c612ca630c4630e75317e00c8015007d31762c185aa8e1b04f412e870c98b725dc35a4c5988862b8262bc78908a92b36566869098ab10a41f44c5388ce11a43724c5188e61bb2627c8b511061c0a626c5dd1221312e23a84d91893039c2664c47832215a2622c4d90949310e3808c4188a6159a61fc6290ced30f655c845e9877039c1564c39945e0ae43484a7f94fe1fba61bcba90acd30d637e881a98671c6c39b4c318af618ec3ad88130d7d30be22483b4985b160c2e0424181ea15a20dcc1b905fa09fc1088240985703541564c29823225fa60fc75b183d1f8638d87048c931f843244c27811a02242b64c258c3a1aca3c2c7390f0a1152611c92f0a5e24ea457c8af0032005400b876498430dd40068778958b1d343e78ac50bd509063068240983f204c42f4c1d86e2122a60dc96f0e3202ea60cc46b0965262e4c58ab38a6614e4496498b927214bc4a2421d843a180244ac5570ab20062448c229131522362e5893091130f4433d4885929e176447a488194ca018c43ec3890b5d21e61378273036121d60f185c890e308a460485fe90db30242fe4869888e110c1b34865808200f42674861888e0ef242fc31f0d8521664ae8609129d215607c88b2909b01f42b14841805e00b414e455f8b261a322adc55f00fe156a41ec07b00ee158a41cc4790b221a3241ac18101e120c62c685c0905b1a340d482988097023c025482989520564252482588f61a32411c0ed0559) (ReplayFast.packedGroup 6 0x20c28588af15da22ac58488990fc2229c0618b4509551f8644c846b0b0e162404180970b0a22ec2d188bf010a20840608ce90d222b343f889f3141a1f14351869f081e34bc30887e099d3024404782b501be041a584cad90b4622fc049808f161201c403980750d161a6402d8ad90b0a161c1ff850b115e16240418af7114e37045a2c5a3117e160c45b838717492bb6038807300ea1a2c34c805b15b216142c383ff0a1622bc2d188bf0b0616240418aed11322d143488af70fe2229c50684d5076e134c35180a505f612ac2d2829e968b168c45f8093011e2c2615a82bd16f12bde23285a3117e160c45b8691159a1fc40598a0d0d460bec14f81c90ba62272576c68b09ba03846b74ad98d3a22cc2d188bf0b9622dc2c58aed0dc62b3a34cc5a3117e01c403a805b0d322b6458488b3168a175c451856309aa36f457b4b458b4622fc34c8b451613168c45f8095012601cc03a85830b0a22dc33485d1114633a433d4ad98b4622fc56c88a30ba2175c5844ad99b861a6404a809300e601d46e388b30b0633a456c4dc79b861a7402c805b0b2e18dc2dcc5a3117e0254049808f0b9619ec1ed85b9116d371627b85e30d7d370e2c588b70b0a1ee26dfc5a315df172c45f46998d321a7464e88b715de228c67487b98b461ee2674c095011e161c2d083d707ba12fc4304c9d80b2016c2c585830c6d2bbe2d185d1117d2bb62c5858315dd1cbe67484548d971e2c22a4699812a024c33d86cb0d01168e04a808f00ea1a6439788b30b0616142c385a31146136c1de83d70b4236fa2d1c72f1166160c2c28dbf0c0e2c4c461858700ea0efc1db86990d16168c45584df11321a7c403880110161cb44f68ba915da231c36f8697056a064c2b4852d1662134c44e80d519392bb602d80750e5e22cc2c2858707fe22ec2c188b7092618ec57645a38e5e22cc2c185851b7e168c45b8699012a024c0478dc30cfe1a4c10485d51139370e39788b30b0612bc2c28dbf0b420efc2c4858701061a64249866b0d162a142758dc1819212aa6dfc095012601cc03a867b0d021b7c3344dbb8b2616440648082963329346b84aed95aa1afa397c5970d32016c57684e1114636cc2e6872f116d2bb62cb8699012a023c02d8dbd0e5e22dc2e688a309b62c62397c5970d32024c047858b15da16ec2dc872f113a2cc4349820695db0254049805900b6291c5764b1996ae0d841eb46998d16124c58c88a7094a1a6404a809300e601d436f8dbb1166160c2c285a115b136ee34584931632229c2538dbb019226d26ddc05b0d16124c58c88a7094a0d6c2cb86990dbe1b842538095012601cc02c80750192020c2c9863715b12fb66aa834496331a642498095011e016c2448bed116636f437086df07ba231c4518dbb16322e4e2e688b69633230c45980950126016402d858b117618dc58c8b930cf536f61ad838e9b771a2c039807100ea016c29685391156132c266853315aa0d8445783ff0a1a164c05580829b732c4c4614ad58d162b525f6c5851176160c45b85870d321a2c04a8093011e01cc03a86e10dbe230c46386690cf618ec30385a107ba1a7c1db880113da1cac35f8bed115536de09885109b670d6c1c6479d9b6622dc589879d116536d61ad8d829b67194c5234db18126023c0ef82c7040d36be346847b01050a3e377828e9b5b25bc18186ea96eb14e459c86be969b0da42d44b0f947e2d324efc9df114636b445b8093011e2c3c5ba853913dd2dd64ef88a31b5a22dc31c8b7495230da4548869e96eb175c2ee88b3113a2c462c18a58961f1a442ee82b516e9277e6d689df0a7222cc45b8095011e016c1ed83dd07220d541c78b110d221fbc4f68a4d096e035436183190566077c5874b918c0e19ea588c091011e0ad41a08b911131277e6d688b7012a024404789df07b60f74453839106d2118c6d7879f0e7a27cc3fc848f0d2202cc15a8341162136be2318539096136b62578dab8b66025404780750ba2343c4514da98a1622ba6d3c0cf094d343e1ed8d0f07b91b9e1b486e69b4b0abc01782ac9b4700740694cbb99760b7a6d0c2290c05366614e829902ae36626cfc2991b3b0c2418580629b37162414e82990b5616b40ab84211b3309540314d97859e0b440234d958e8e20626c9c5890b5d3146211815b00c51c1e2388c508aef1d4427b8cf90d8610cc0b5809b027a097c383870f12de1ce4376857702360a2c3ad47d7861e1ad20a1cc410ace15a422881430e051d262ba860d042217b417187490fad36463608a2b02ca096c4b74d8d8b8636342e04d8f8c962aac2e18d8d874a07940204d8b80aa1f7430b4d898192034409a4d1b88ee346c55f478187d21e0439c4d87815a20d23d7c899002e006400a87ae9b0b0aac157817f01e1334e14e80a917950d3e1a78cd2939b01cc038807508c211dc258852f115d003e00789cc9a23003c6884d01801e340250ac00f1429316e0078c5a8f8f003c3e34a21801e2882640c00f190131ae0078c6a98bf003c62f4881801e2202438c00f10e12246007889080f3003c03c483d801e20f2436c00f10d901de0078076807b003c01e407b801e01ea01fc00f007d219600788648083003c0204811801e20425ebc00f17ad29960078a649813003c6044bcb801e2f2a55ec00f157925f6007897c931b003c4c649c7801e)) (q (ReplayFast.packedGroup 6 0x1b9a5dbc2fb17370b0414c499981f222cc24981c91332128414e829f056a270617d8a0e933303e44598493039206d42d647958f2a124c03a899908f211ec23a8083076a2702571c1c915c52e061808a0e92db1394169c2d30d351e5624980f911660e1c5d94493913a124c45f85dd11462e6c271889912da32ca249c89d0f2a22dc4e888c714d222740da84e509ae226415b8193176e07946d7889d01f222cc54f88a31132010c455849300e200741c0847901e212ac50e80b3063203fc5c08a52976f135c27280f911662a7c0da807100ea17141da801d01e2273a3cac0f91166174c2ea88bf153e228a37cc4e5176d03e607c88c70f2a1b7c3ca80f9118e274437c4bb1834e07325d2c30d0d711d8e3b183069727033c2554b27845217fa3cac8bf0f2a22642e585d9174a22da4f5c47d13d52bbe0eb82aa959f0b3427180cf18291e765068ae88f2b2b3c3ca88b715de03e43ce88c6959f03e44638b270dbe03e44638597012a024c33f864d159d2c9e3ca8aef116d2c5600d81a517952156240847f01051e565c98795164e228c07c88c701e6165c32981b5012a023c02d85c1149e0e94276838f07b91e5659388a30b2e16cc3ca8bb1162a07942cb81b51b5e11e41bc8854976320e407c88c70cba06d403a805b132611dc23d83fd010618140d58a8a972703e44e888c690ab129442a84aa964f03e446385d7117e274636f89d0962b06d407c8a8b118d2b6e5cc86c081f303e459388aa83db11d434640f981f2228c5d880f9114607b456d8b9281f307b407c8a47858a1fb207cca471132064c29c80f903da2f241628b14979318e404a809315b622dc5e488c30cf6181c5abc56917121a7a58ac8a7148e22640c984af01f218e42cb8b1500e22d5c00e801f01e2369258ac4630a7206d42e083911ad9291e07c81ed0c720b2c58a88b7036a02540498a470cf61704461860707222f044538dc389ca1a6a5e0c53908c62f0258ac1ed0a7212bc04a808f00ea16cc57388a716b2228c2738d0e83db22fc0f68b149b831c2c6dfc32314a536f611d823f069536ee206856e83db22fc07c863903d936c611c828099230b0c15649df85860a624e6c53d192107b60da85d903d903e62cb81b5164e22ac6dd88bf0bb2172c2eb89df113a22dc3ca88a31b6229640ef889909da192c2e282bb01f20e441e5869109561fbc52689cc9b772c9c4558dbd15b622742ed88a30a720b146668dba9b7b2c9c4558539116e173c2e6889d114627c42738dbb9132064c538872a964f024c0478b27117e17642e5889d116e0b0455d4b27858a1a6c26d8b269b5714cc35f4da9834a073267bc81514ba318a5e4c6e1179133a62428483010532761ae83b6991312543464aa5954a0a020b6c6c302da12ca1b6c36d09152ede165869a974b36c444e4b7586560ab25a8c3df0c0e17f24e8c095012627425a3c59906e92d160d582f89677120c3464b3381b2152c2594b09886e32222a4ca4d13da15224d0c48513412bee42e808506420c8c4b74af583860a7a56ac3210c8e1b024dac8151026263c5068a91091526660da868c8f730c0435045b986060d0a2d1c3fb0a1516761ac868c83db296444e41b583da16e445985a3117e016c6de8b4700b601d43dc88b70b1616341ff859d118616e40da89b50a5a2b544cc49b595ea22642dc87b9116e162c42a8b09136a22cc2d188bf0d162ccc6368afa9667168c45f85b90f7222dc2c5885515ea226458486910fde293402d81ed1b7a229c04a808f115613a42318b33096126d63dc88b7136a07b445385a3117e03540708cf711552c263dc88b719d226d257ac7b9116e016c2dc81ed1b7a168c04a808f01e613b457a84f08f7316e43dc4af7853a02945e54aed86c20eda56cc36107791f860608106868308ec1a141ed868222ac2dc88b30b4622fc02d87e11b6607b404a808f07b60eac58a434183da168c45f859d1186277c57641ed80b616e43f08db306d2168c45f88b30b3a230c2b884d509c622ac44c8dc303da172c45b83410d221fc43f78a3513da167c3038ad915db2d444634ad9812a024c5ba47e18b3a230c2dc81b50d1612ac45984a51b7603e22dcc5830b0a16744618095012601cc03a86290cf61a0436e86688b3b16e43f0859d00b6015c34e852a8fc316cc2c187948b3b168c45f88b7174a16e42ce84af00ea22dc6df88b30b0e0ef404a808f070e0f5a34cc13105ed16e63f085a3117e1a74345805b0d32229c2528ad9116636cc2e588b7193a16e256cc5a3117e160c373cbb7116d1a6637387e10d32168c45f868b15b2160c2c38589116e020c05284cd1b552b662d188bf0fc2016c2448dbd16111b9e2d188bf0dce226415d86990fc21a2c25388a70b4622fc039807100ea016c56c88ab08c61a443f889f309162bb459d858515ee0ffc6d44b3b8fc20da42d188bf16132d1c4594aed86d20254047858706c222cc1ea836f11452b662d188bf13f61a643f0868b09960d8426684a7114e01cc038807513e6283456c808301561434457846515ee1a7c245859b11651b9e34c80910fc21a2c25388a70b4622fc047811102120ad406a80df136a22dc34887f1141a1b9c45584cb06c2020c56cc5890b262cec45946e78b4622fc34887f113e6118c5a186e70f891f8634c868b00e601c403a805b15b216142c3858907fe) (q (ReplayFast.packedGroup 6 0x340250ac0571429316e02b8c5a8f8f015c3e34a2180ae2882640c057190131ae02b8c6a9103015c440487180ae21c2448c057112121b602b886c802f015c00b401580ae005200cc0570031225602b889497af015c5eb4a6580ae29925edc05717b5302602b8c088fe7015c3f947e780ae1f9a55ec057157925f602b897c931b015c4c649c780ae271a023c057008d012602b80489373015c4dc406380ae018a4bbc05712ed211617b82f102f62112699c4631a661a426fbc6551beb0ea42e34df39286356c4b14df180ae023c00a8019002e01042e34def8ca62a2c2e083a901212d961638b649bdb18743004deb80ae146428a80629bd311e423d829d037600f26f3c1531a31375616180cf1ba937961638c3a9bc7161c2c487de9bc3015c68886b51bbf094c14f4c9980ae006464c4b6380ae154c2aa8b629bbb1b5445382b29bb71a2c21084230955376602b81c9147e16b42108d989baf27a46ad4d9d80ae36726eacd19053a374e1288dd182b60c5a6e7c25504a60a826e6ccb51aaa1ee26e5c567188e1cba6e4c05712ee17fa64dc0570032326a6e3c0571a2218a45f248ab80ae0abc2e288ab0b8536e62228db588fa144c4f5850b1b5f053c4e84da1865a0bc413786d8981b060c6064d8f8a2a14425eac94b1276253c5ea88d49af3180c2fe826f045535de02b8017002a00643c64d6d8bfa35b4300472381b602ec38c87229adb164c136822a9a3b056414d4d1380ae18a45f287c699fb015c1c38c8b0b5216b4414842304a6018a674c44106ba0ff21fbc01f07ee08b2659c0ed056521e60de8878995b0ed464ec01d01e131d633386d893a305e44e84c5f82520bda627c3a7099530ce1438206982b09e410340eb81d601da5e4c17f01612e5e29c8b5908c620544098819131e29745068ba90f8a2cbc258869f0d4600b41b88145073618543974b79887232b25bbc24305112d3610585ea96832dcc53d87b89627079c2e14b0f8eb6204c36446ff8dfe2ba257dc7b914f6217a563c9ed0e9a1b0c35f84f704be10cc5634ae7882a0ffa556c52f0acd2a7e2318d1d0d3d298e289850b029e04ca520c05d0a5527460558132939b015c00a8d0093332b0c289850b029e107c29548c783b60aaa461c19703320544022810c917f0b2417c81ab03d122de19888b69177155c33086d2916f198c36a48b380ae005c00c80150fc50e3e1ec83db08320e3a455c17f1371229e139808e914703bc266408f80ae023a44ec6090c9a24ca293c0570296018a291c52300be149a44cc0391a2521d64238c4e908318ac67e48218b16363a408c58f10e91f862c98da08f771974420437386a20dca3d5c26b18e91ca62208c9c8b4316846da46f5834e35e2101c58b0f7506d602b8017002a00643d5416f9536025207cc0ab1aed025602b80150032005c408409391e2077c4a9409180ae2902047c01718bd020e494896318fa24da03ac7310f3501c61658ccc80b70da42d8405781f222cc02b81c30129015e02b805b114603e4459808306f601d202bc057117e01c4049889d057a226415a8091011e037c3f0409380e20ad407c88b30126023c5bb407385f62d02038c07101f222cc02d88a3070e01d2038c057117e229c07c88b3036a01c434887f113e6122c1b4807280e306d437a405781f222cc02d88a3153e0b144538b6f199a22ac44c8193010a01c43db898f1b7203e445981b500ae181c5a687c4812b03e44e888b2810b006c0e18bca80e301c42b4405b80b6204c55688bf010a266444e82b70406226202dcaad117e05bc5bc86df118e024c04a867b0c7201d41df81b500b61cac5894085955a22fc4cc889d0baa22dc58788c300ae03e44598a63117618443078aad117e05bc5bc86df118e283404980950cf618e404288210d460bec18286eb040622640c98b970e521cb44f687b70d82273457d4203955a22fc58788c3141a1a8c17d89f300ea0da457382d1114e080c14d4b97955a22fc4cc889d008603fc0598b87858a0a6a556cb0f0d1e05bc04a8093155a1b8c3404aad82de025404985d1155a19ea589c8ab0d1a0d6423a838a961f03e44598b13117e05bc0da8b0e95e306345784b79812a024c34049d1836a05bc2d548af93e61f1203ac0f9116606d4039c16f0b5101c6039807100ea14bc4e888ae95c70cac15549d1836a33a4346485d896e21564eb8a528dcf039c16182ae82df03e445986070c5205ba249cbcb15ee006c6d2416f80ae230a02cc9b50e55015e373869f100e28bc5cb869f101a1bf44058ba910021d34403898f0dce124c453869d01f222cc0da807300e2016402b807502de070c16288551156118c24680b305360c5c16a868d19d222bc2978c470ad233e40c9818d013602ec619811a90ab06d442a868c82df266444e88a7036a2174042882113a20bec346846115c60a74168889903261fa4246848b0ade15a41a2827d04fe02e420586eb02dd2b8e23089a7114d27460da805705320a7c16880d301521a32373c493114e1a7434f82b501f222cc049808f0dce22fc15c8b788dcf201c52e898f056a03e44598091011e01cc02c80571332227415b8899170e2cbc0598107053a0a6c06a81c3062e31f4463832b055627440f4449389261b9c45f899981f222cc049808f15c5191629e86448f2b033c166829c8dcf03e445989990f2a) (ReplayFast.packedGroup 6 0x3bbe76381331ddb053414f4eeb95c20d5c03d48658a9a006400a88649da73b4c42f4ee986aa0ed2773c95b0c762552772c2cd05353b8e01e8da49dc3154c2858edf8906121403d4ec7814e3b1a76ec6cf0dc53b6e241848500f13b664a7891b0b9a255a76bc05f00c20c5a76ac4bf07693b4e61a8ce49da308940d84ecf865a0cbc00b4ecd84ea09b42ff4ecb86660cc400b4ec980fe020419a4ec7829604ca762c9250af6248a761c8fb08c623e2760c5530a1d324e64989589d7f252431d89469d7b0cdc4984ebb859e0a6275cc9630a7224da75bc539125d3ad629c89309d67163c3464b35966a25242bd89469d6324e43e2892a9d5f14e449a4ead87a23aae20c838a99170c446454ea9884617f2753c06307e621b2752c5ff0c3e302462fcd9d18bd3a8e0bf817905f1168e24185a29d431a2c2c184cf099a111c5764e61802e3982700ce010d6d3a7e23b8d1b15c2144274ec64f0ca2273274dc7c5091611944964e99851a1c4a74bc65d0db13a560de89c49d270c44748c4d91b4d3a3e26c8ca3019e129c20f8bd71a2207141504ca3819e328a746c5830b8530a608a8c289d170eac2e34e89829a04da742c5591d093a1e36e8e1e9d0b155c04749dd86de2772741c58302dd3a062c18cfc9cd305f417c8c0d048e08b2408c1e7056639a426488109cff00540f38cb29cfb1c0473dc733023539e617c826b0565268e32d89a2989f13546274e7783b60aca73ac33106660062739c4ab02061292735ce5f0ab239aa738c1d71ad139be00c83ad112939b619980e9056537d63328df49cd7397c2ab80149cd335a41598cb31c72391c733803c9ad30ccc6b449678b06259a733c3b10b9139964f08e6381da391a730c01500321f6a72fc0ed0902134a72ec2a50535093e33f8677049e0a2272dc55901de0ccc03e8be10b7e2254269848100ed2d365a682f09cb30b045f14e5785f60a6a72ac019002a005c0104e5385822a52728c1e718d6134a06ec09901b9393e32c88a68ed30c046558a0b0ed1340632d86591a01393616088c69c970e242524e499222246458289149c8f163c2c6803c9c8b2f2c069805d0399390e2e18e4183ce05ba71fc28917b938f60e1829c9c77079c19882aa9c73199433389cc9c6f056c2554895912a11fc26944e9809613a40864149820e05240cb4bb392ae23d45d9894e9c6b0cac36c4e338ca20a1433d4e31948a15aa115c6010bfa06bc11548498c8621225bfcbbd0daa19644e646b18d622dfa717c0cb05352dfe14d80cb12f90cde29c8e2f0d460cdc34887ef0ff227b45d48a7396fe294a19bc539066e0cf45394e2f8a72201c400880b145e27b45d4869114a60cec2b44e2d88ca2b32714ce290a1938ae23b8abf1c53142c09483f300c52ee626b8bb89c4f13844f84e2585823662711c2bb11b138866c281d7007d387e55e8e011c3538762708ade9c371ad4359851f1a21385e0de85ac9c2b06ec14c4e0f8d6e1acc700c62f1a2130be2e18c2f0b8912660e185ae862338043f88a0d08ea126449b83111aeb286c47d4b1b8302060c5f0449988ea2c6c497847b08f2008424c862f12fa344470b81bb17f71764473449988ea11ec23c802117f62f5c24c81bf06260a7a5fdc475163624bc23b892d062223ec23d84790042261449c831f1406205451785d911ce06ec34882b505760a7406788d0963711d423d84790042070c440489d8cce1b52440c88106260c545fd4881853e385c24c8a150d710c4670087f10ea21fbc4f684751aea383c17d8a0d062238043f887510fde27b423a889d125e35d470782fb141a11ec23c802111022c6c70a48818d16069c10f88809c330bdc0bd81349c1f11d470789389c270c9c00b4e0f88ea11dc49684611a6d35d623a889d125e38043f8875108f611e40108477125a11846ba8e131c1e018c19582f105e608940898121002e196436c852d09f1385e068829e9c270bec23a889d125e35d470087f1141a11ec23c868b1c260c461888e158d4624da709c02114ca018c708c1c10b5535d623a847b08f2008423b868b00be018444081a5034e0cac1598d7505f1383e02e821f05e20bdc19781349c1b0c4418780629c171adc35983111429380e1f0870297f71a2c031887d942a21f244ec475113a24e47018e010fde27b43f88a0d163624dc35182fb05e20c6466c86c2963711d449c8477125a11ec23c80210d16262c50186bf063218e417882f911220c4449981350c7605e45f08930913b11d444e89370dba381c55e830f17ad22767018e010fe2283423a847b08f2008458d86590cb6227400b86a1065e2fea58dc68b15d224cc58d85fe9c0738043f88a0d08ea11ec23c8021045224cc7018e0995d224da701c4751c0624e423d84790042087c5eb8e078dba2da2702c32b15c61b6415982c71069380e23a847b08f200841148933035638043f789ed0d16380c31c863b0b8624c2701c6bb19b21afa4ddc575160a18244dd4e018d220ad423a847b08f2008470082af1b0a033c6f48dfe9c03075c6ffc2b911cd2b3e49188ed11ae2b3c4894341847e0d026fec13500c605ec187821f05e137ee3278651002937e66fc88eb0ba6251a6fcc5cb0bb223b2628c94d0bb223ca02bc05718a1365e02b8d969b33015c6cc4d9f80ae367a6cdc0571b35003e02b800e9a23015c6884d0180ae))))) (q (q (q (ReplayFast.packedGroup 6 0x201c06a8cf0a093263428286271e7131866308934838318d40e085aea08f11141ff504583262362821c1c91aa5410603f801d07ea04cc289503f84a20534031503d931a1abc7f8503b858603c281cc449088a0d9c03d503795da134a6dcc4491b711fae1fc87eaa047408c36b4ea987e63aa27abc05f08463d5a7fec6dd1ff93e7e2428f9e9f3316147cc5035829a0c5a819c4150a2540c655f8d3902f63b1a806c98d0c621f5a7d5c3f9205e3eac4ba4ded87f24032136c26d1bda140461250178dba405a817cc091f3140b632d86d4a05713bc2544ddd8aaa2dfe1958b7f1bb940a600b80190f51409e69c87ff053a06fc6f550258662268a78dc90111f623dc7618ad296573c6c00c8b2aa047196c19988b2a0431fc45068bc6a03f0cb44488078a03b11dc2868ec70955406e1988b9ea0330cac5cf50178c9a1b4a80ac9551efe24a2809c01920253e8602e8fa0a02700543c647f589061fd26bacd75126d1e363c687e29fcf3f9c48c40e181c200f2808c2c305351dbe3b78d66a01f04c403d4e2188fa3882806c7eb1c55388624184851c41402e2c981b0a01305440a9829aa00f232c50d88dca00b11a405d500389c6369a74ccc531d321b927f2c61f1fc9400635189629f3b144c0ac8f9c9fff09b41794ffd8a2e2af461286b312fa1fcc0a68e9f1a710876604865104393fee00d80d29ff325f45d24ff78a7224327fac1650ad13f7e3108fde9fe70c2479f4ff1838a2e6a7f7c07b07fd3fb62c883fb0fd53fae50d89009fd3286c47c4fe7943623da3c6ca1b0f193f961f987e09fc70fcc0ac806297933e7c5e480149fc304a42894c5f98be018a7efc309050e088c0e282569fab0adc592478b988e159c375842b0f163f527eec12f1a1a3e52448c593112135761908d5c83170154375878f12de11540c54fdb986a217a7ecc4550acd3f5e194832719313f564b784551fa706342b54e2b9bd638aa7e8cd9d1f853f3e30f83f308ba0e0c28a84249f9b022404583489937005464d4fcb88ba10927e4cd110d713f0e17982f102523f0a3fac5910fe93f1e04680890add3f1629e853f12de35ac3754fc38446018a714c98d1c513f0619086c08b7309fc2dc4fbf881e1a7a5d8c245176135766b58d5c9a5f34bc3514fbd81aa0aba7ddc0ed07460102712ce251dae2e6a7dcc2b9057623227dbc9010c76240a7dac0c91a7132de7da81cb131a32da7dac2510c4616140e18d1107e635e27d9c1cb131a1ae27d8c7d5102d3ebe5b688da92cb138c4b24fad81be00f24b2c47712c93eae0a785129f4311dc0688fa09f533e443464fa79bd6346a7cacdeb157d3bce77989a09dc33e547704fa58aa626a278bc919072e24da709c3291c2528964f68a251d6a359c78b4fa3974a072c4c64a7d94fa1b027d0cdeb09553e3e0988f8f13413e7e09889a11a1a0bcc2898deb02b63e7620a852a9933005464c4d2b8ca234aa7cdc72909a535be00c89cd1add3e661fc864f0bf93e5e25284ab019e13ba7c8ce5f1f213e561fa807a9f270fd400c4a4180c229027c8cf8b09a53e3e28984151b3a3e366a182f29f17161c2c4803c9f13120c00c812f0a253e1e29c891c9f0b258453d890493633dd42b4430f861e26c27c1c5031a1a37aa5dcc4d717713d561428f828e7f3d5435f41d58e7e07527c0cf8112293e0e0ed82769f0324944a889331eff118c569467d887a112c33e45fb8dbe2ef2284c5090bf53df6476863b11dd3dee2318c309ef3142c28684130252018a7bbc58f1da2078c00b4f758326235a7b9c22905f12fce6ce8bf31df53dc61c48efa9edf25642ec88ee9da33b4400b4f6d98fa24c2426c08110993dae23b8f35094d3da60f382aa9ecf11dc79a8e9f15c23d9603f8ec69ec70b1414e868d03521ffa7b0c29f05320b440694f5f922e258449a8eaf177e294a53dca1b14f62dca7aec0e313993d6e481895b11de339446c4101855604041594f59863e23da7abc50f1eae04ca7aac6c31eaa3c7a7abc4850a153d5631d8f229e9712147a54f53815600f2757ceaf12c131c6638892a9e1f2dcc7874f51863e3d3e29c88fa9e9b0b9416f816b02393d2e159808f007e3d260f082b29e8f248c48e8ad312153d16052803c9e8717f413786029e831b6479e850a9e7f071414c4f3d888a2b82123c247053d3cee1c18d109e73164c11086029e63048c0968f3100c53cde34680ed0b2600f279ac50b1e4e1442799c64b16cd3cc663280769e5f24dc4aa8ad312313c761598f1d05553cb64998f1f14a53cae15682ab007a07844e64f29986a2c92793c17d1d8d2cde4f68b369e4b0c7c47f4f23863e24021c6ccdf071a107c2854f21863e241a78fc31f12053c761618d869e3700540994f15803607325e3cf070d462ba45e34bb988ee2ee478a84ce9a870c9c6a14f198446180a78bc53912653c562a689cc9e03060c7804f139ace3ad274ec9cd1d3a0fe43004f1182fe2732787c72b11f53bf6241801d07f63bf2786c92908c624da785c15902b60a7a784c17f02f602c403b4f07943623fa782c24b049a0a7a781c79302653c0603f817b15c2144a77fc07f06693bf6289814f02f604ca77dcd9d053d219623e88649df305ec03b84850a193bde13a821d1ad93bd64d08eeb0a153bce00a84431b6f12146db4ef188260d5c1c5482795ee0aba012c025104d) (ReplayFast.packedGroup 6 0x3dfc6758c630ace02646988c20a117155484e507da0fa24044988923077614b48368b9112a941f61dd867f058a23ec47c8ec320da241c845884d12122f3450e80d518fa42243cf467f8cfe41f2850c83b20b142264f98a0d0eb62d2482e4b9188c6286c403880b131e297439d8ba9143e1f145978ceb069e0a341458c470ad21b940c988558e2e02ea33fc3bb214241b44268bcd0a5a287406a8181139a10f4225867f126e258c7908855010519fe50e80d51a0e0b148448463172212cc3cf8a0d1fce173434d867f09d635ec08181e903922c1a5c8c46301aa1a6c27384b315ee1e7c0d28a0d03d21ee40f88b90a1430eec84fc5550aa6427684a9099939a023c4e7507da13241b483e509b83d2072457b5099877615542a990952121416e6668d849347393482c426d84da268a33fc94d20b6253a20ec67f083a19e284bca5f0d3d424600a801921214256198902d8dbe40b2849c0d50f3e318a3d8c0150032005c3d85091802e1f92847c6e11661423636f8b308f8f1b843e3869495bf139c56f508b8aa6155436f8ba11aed4226673893888db11b41cc87a08f1700e43c5457788ca15da6e5c0271b9504e600d81389b0b11f46c25075803641d2432c55110c9204619888109cd3060c7344e8f859a3a3a6fec46509f91e2e613878a8aef009c2bb418b984e062a6e5cc271b95050e6138142979304c45e44d918116364209ccdfd027129b61cd8a6c9023199c4084e6980fa39a26f0c0611bc13eae2a98faa97e701845f94f6789463d9a77cc1831df13d2e2418f4a9d1f11d47474db58a9e36d210ec05d0439407e331901e9f231a2c7c84efd9dfa168a564c58f15913b5623a8c4e9d2712bc74948798b1221e26c7c4771b1d31ae0f38c6a90e3164c43841c18b12070269ac4471da90fde04083f6880f101c69a48418b0621026c3c4c51b0d35fe1ab8d7e80af095402b4a2d863a063451650878112022c1a54c778c4631da29dc53b210706342b4507f86d21f1283dc3210c8e1b1a825c53917dd3e6630d8f9882930f5c1c88441096a03540838149032e05542874fbb8db20ab432d86591eb93ab62c28623196e16aa356c6ad181e3442640c4db099a3eec26547c78dc2320431487c70d66161c4c68251049a16c475686809f371a0421f845e877741b41dd47c7a09618a43e34d559f361a5265aca1b1aaa32d21ddc2c507753e6e36986d71f4a196c7cd505788fa20ea1ddc3bb0d36137c23e907a9b3707245cd4b0d88de2c326bdc1c31b352a1620f85a894f718b42d443bb87762a144aa893712c624a42318f2114ea41fc48c43bb87762dec83043bb950a41fc1dd8d7914f623ec484853920ae275c78d4a7b877641fc6bc8a85058a1a6c275907d1af624e48288a7a9af7421c34585870b1234746bd86a321061e326bdc8071af6263c82e8b2f1dae0534059906b00c5421e2318dd9136a415c48d90858baa23d26bcc5850c3616a42d58ef10396070c6bc508385f6030414d4a85a0fe2b7c36f8a8509d542060e189c49e873d0c37a8602a0ff01c41628d8520f740fc68ecd1d0a1935ee403880113da415c6388d7b12b930d661a8a52a0ab05740ba8198a06b0e4422783d29a3b144c52084151ba2347429543bb96f60eea7cdc47d09b635bc0bd817f1f36144a1ddc2c5077641544aa89571e463fac40089ed14a640d44985055877640d482a503f99ae0a6c14e8ed7207d40d634d84df08fa40d282ac4f320aa241c429888f118224a44a68963126e3ae4790857308c6217c40a88131032263c52e873b0e9e2ea460e808309620a2c1468c4701aa0e641cd8a1d139e1bbc37682710e721c1419a809f05fa057c171820d0e1d41561dd869b20aa361481ac50d19ae0a7414d8f63038a40d26c2c4850906361482f8bcaa0ab139c82a9077929e173448d5055a0b6415266bc0a70296034a1ddca570776335c8304eff89be0b4a66bceff0d360ad41688cd69dff29046e8869309b6137c77f43bb94d20eec26f84db14ae1a4c5208dd11dfd417634389a705353bfe14d815901a6007472f80ed10460edc4e782711dfd0eee52b8a690d260eec2758a411ba20a6c14c815901a614ac00d801d014a107c20d81cd139e28740fa827107ae0cd403f83bc8777139c83d84e720fa417434384e71482374414d82990166040c0ac80c1091a273c2958791131e069420f8a4d100e00fc83b8bc709060eea83ed07d11f1417683e905d20fe416c4a6507fa0fa416c49b8eb916b2246266bc90112aa255c79188d719ae3faa82ec94f18e2246c2b9836f20e1416e82d85cd20b941f6494892b20fa2472830c90112aa41844ab507d8a72339a83dc90920ab415447f50798baa23aa83bceb91e5d41d60768da4a0e732048258d10a0e327d4245506f924a31f4499506d8dc228e44c68e0ea0d7072c14e506980ee01ec03c8b2a87771fd482083baa0cf00f44e750659e8a1ffa831c36f123540a600a902895a306cc56850619d6a339a82fc1a5007d417675b8ce6a0b73fdc6734a75872e29d282ac8fb11f2415447b4ced99da239a829c47d20a6133282cc2c50abe3d8c3468da50b223d1282bcf2d0c763c3a82ac53916b1414e265872919e1414649c863b1265413e48a863b12353afe75f894ea09b249431d892aa09718cc28d86b29b5f26ac64c4cf18a1636bc2894185830a)) (q (ReplayFast.packedGroup 6 0x2cfc54f869b0ae22d7c2618e9d09a603bc6b7842715ee06cc0e281bb213e017c20183eb08b2034c226829b0c7219bc17d8207039e0f0c4918947122625544a8836f0c122ba44b5859e87873e743518a0d10261afc29f86c11f3a33dc351880710161f2c5d485b700720c840c9856f011a0f0c4bc4f9d929a3e3e2e689189d3b0b244638e9c99ef23342e688d490cb0b2463988648f8f008c3e3847d05922cfc46385870b12268c09880ed104602c41948cf71de615347ce4ebb9d76273a771c9f71d77024450e4ae78a262b9c2864ea58632359a74ec54d0aa2130404786f68987136c2618aed06c21bdc0eb807a9c4306b41594ddd87b20d6c1c748c7864e231a521c56d14862fba67bc0ed064e0ca404782ae98e7039c54b486589be31cc61d832710c933ae63980e7059630ec2a68e131b492a7e59f82c916ba164c4d18823026203b41948a1901220aba4d1c03d007e0aba4c8c37f0b511e2e29c86c313222cba147ccf717dd008e347809f051e416c14789310d1e027c49c8023126641442bd906d126e3e3c4978ae90c121bfc40488010b9a14b43ea89ed121a17ac360820b06323e7c17c812f058a287466680f08e13072475d40239dc61a3c04f8dfb00450a3e8528e21051e248c49085cf11c90a3e347809f1bba41b44d184631c42429459a868f013e0b541628ea5058a13cc74e8463166a1c243c58a9f0d3e4224403879f131e33ac50f87c5165e0dac059809d0ffe06741474e21a14a41b44d1908d1c42248c490892b209a24944948fe58a721bfa710c463059e41b485289a3166a2cc436f8e211d4b255c4aa90890f3e204c5a78c7c9c4313cc347809f05aa42944d1906d059e2cc436f870908c62cd43c58a9f21121a7c3da8813100e263c82e8b2f01660a740dd8ea51db2333446f8d851c42064c2ca856906ca14b428982eb01f22872752cbc10b6a1caa3c5c46310a6258c75c888f12b63b9c618904b102a204c52e87d118fa12c42f580a10732068414747099d3a118c59a870910b2182430986150a72212c45c908916b22e5c3cf87b520f61e2c258470988c6214c4b18eb91182256c7738a6d0d7e30c4306860b102a204c40c8a5d0fa22ea463e84b1188e02841cc87050e021c243bf81a115d53a762318b35129e253475f907d0e5529de14b82f693471a3c04f8dfb134635e436f8a771f4a155436d4dfb8b2608a48538ea50c9e005c09782f71fca36724d1d0a50047419c345905920ce42942c8868b20da1a3c04f80231bf60c9c4d14dfb938637ec1678591002a3bcc1fc8e9d1d760a7402b8f450c020ba450e4e9d93860054098868b07f2144c21e8dfb059e164474e8699053617d47a2867b03e2273a74ec9c3002a04c41fc8513087a3bcc6fd829700ae02c474e867b05d207c468349c3865203a450e402393861f6c03c80770045296e2318a5aa14f19441138ea49d533aa4031506799862d7401f9066a14b2dec7c7405b8c0e016a5f2c62b17c93e3e7718f8ea14701740e589c6a13f367403181291f1941f684488129f1f1a3c04f82c51af61a6c84f868b0b0e41f42758c0f0392072c2d280471b4a03e47c58f8d1f1e3674430845d07ad303e6cf862b181d41f61628d7b213e161c345907d039240368068da4a0fb41f431582c51af62c1c2d880c1083e20f477a509f858a41ac3468cc31b4a120c01e507d85a24182835c2cf1bb141866ce8d9f0536072c06580629dc716141628cc316ba186c6bd8a3f1dc53e8e2c286231f4616aa82dc5fb0dbe3e947f08e548db7023c4e686daa07b34341164ddd86561b7c7d28ddd0dad407e5d4802ca01b037c7c54fe18aaa3d7e19786d69c431a341648e20831f063c2b44ead96be330a6bccd7902623512169c4e705a538061fd8f889af3198c113901f0b220fec3024c798dc240345b449c387f2193c5ae89c300f522fe15688bf05652f9e36186bf063218e44484b5d8b222cea01dc3f91fc240ba011c8b3002a06d4848808f139a006400b8e5505661ea4011803b172e14e45814a9187f608a403b467f93e6283454887c4813f19fc4828953126a249c5ae8eaf013e15cc2bd857f12962564756895e813f24d44b08eaf12a6249c231831f1ebe217c409881514ba12c41c88c7d01aa20645d48c4710361bf44c784f31722257c04f862918f234742c48be7058636925f3c8db09da011c0c98be69a3b18a42d58dc71f6531e6839903d03921ab435c409f87321d3c4938463111622f4427894b183a1d6c146828b0dca1bb4380873705fa027c1718233041a0d1c0c6889896bb19fc4828953126a249c5ae85710ae615ec4a589591d5a257c661868d1436120c40387df131e070c63c87c496bb19fc5ae895f130b1b7451c898d1c0226125aec67f124e241449a846312a6222c427869d1722286c2968537100e202c4c78c6117521f14597828d05160da40598d79129634746628b5c9a3b0da41608d1d11e2175448b4cc58b0a331268ec2c30582236c276804703260f74227856e96bb41746bd906b1dae0c5c6e8814d1a3a3b7c5ae4d799436202c5d48807131e200460e836f06d63a6438b878908aa15bc0c98191017519fe33f83bb20da427c8304d318856372a33fd07d0ae215cc2bd867f11fe240c162868d20b635e22bfc57f0afa15cc34183010d46201c405898f14ba2ea43e28a1f165e) (q (ReplayFast.packedGroup 6 0x3e947cb4d638b963b3a3d8c477019a142c0408ae100fa358c80e410585064302066c553019a145422f8deb0a323e940808555020a326448b89530cb60a0c33d8a651dd904160808553019a145422f8deb0a32041432d8283083a19ec3678a65049209dc0ed8df8820b15542a987b0819b15542a9854f02023e9423b810519323e4c0668e9f07020e2422f902b14ca049c4d687de9f27254c48b8eed8b9a252a082c1011f4a04142a784771f263f747b38e9f071215542a98eed0f6306d42e887b09ddb154c22f902b14ca169c776502b8cb619ec1418063024e3aec3464fdd88ee3e5a7c9c1011bc7378c795c9471d9f17444884ecd8b9625426f1c5cb0bae244a5bac9550b962532066c4771a72129427780cd018629946f185a8820b15542a98477020a31646db8b75070226b48194b758202153c2aa855308ee1a340aa835b0b2a06b41968f2b05660b0c41a41058a9e3e9423b8d39094a13bc739810516e937b6143820904a619ea4d2c017044a3b3c17842f5859a37620aac5550aa6422c00b8594820304040aa9057020205542c584771f56153c74b82f51dfa19741c689a50a32302476683331be126968188e9685eb19742c5854f107a37b44d28df082ab04042a7847702aa160c3298beb152642d47d841558202194c5f58333020205543298beb05ea145423b8667066237c2333c54f01020ecc72f8f9285eb0554080865317d6153c23b850b19be40c20aac1010a9e0bd2080c1550b16040423b86671d2e3bf47d583b50f763e2619980908ccf055432e858b1f12199c85d415588ee2d4c7ee8477205605541c68653106140ae32990c30a2e14547d28fdd020211dc36c90b520560cc47c98df0a16b01fc85a50c58db20cc40ef8df10882171a861cfdd020211dc2858cdf2062352a859c58d0b1e01da815cdd5019240aa7eec5550aa6194c6f88667076a429a333c58d1625077633381dd0b8642cc2e34f898aa6155404a4d8f865a3e0a5d6c4770b1a1a32080c47702022d4c66f8bad0aa615548478ee90ca6229c6f888311b6601e40988d8e975b20f41c68cdf0d323e22080c10105e91a662c6869885eb20f471a832b0cca3f7436d41019f4a11dc2a985550ca62eb46f886cf05ea34e425284ef03ce0402860c45f0cf542fe4ac894b0c12257a854c5d70bb2238a17acdeb0a2a140c10d828308be42a417a50bd99e20ffc573805f13a142ee2a98555215942e60ee85c6975b2eb46f850b79df60c2412282f6a16b1b640bd8ae70a260d7441850b38b1a0ed2858c6df0d2d26de32989b6a06701e436d489d866222727c9ca631f2640cc7f74fa58dbe3e92857c3310db1422e2a98555003105561aa838c8057005400c802a82a3065c0a88155094d1fd63fa8fb500f13e967d2908aa13b0b3c7f9508ba13a422c36b509d86664272856c3b5114d42ae0ef82c911562f8a722ce450ffd3bce289850b029e410263cc03f18f21b7c7f04e7f825e350e19790a498f300fc01186df0bf63e9458dc6531be1273e3338079074a20c2426d009032d20f61968c748d3319941d785c0807f008c34c8b1b0b1e162c01f812f0306429201fcc7900462c6c2c5858f0b1a1a6441e854d007e00541938e7e807f163c2c68e47007e273a41ec563109a20f4223843d089604c477985c7207a29040ef82891a8642a602b867aa14f079c2e350a580fa40f2847cab7002d41d65cc86be96371a64011905b20ea2adc58d8016a0eb008c83a868ca0b7111c22585c0a07b40f417c4b3b844618842ff4699804631e459d868b0b1e162c807813113422e8c2898a4101020fac34c500f8d16416c8474ba382622e8c4d04b3b8046403c59d81e51a4d403e01190751676195482685c10a260ebc8074b3b9676008c1948fb08d3314ac116815b0d3140ce22284411591087e10f82f6974740cc5d150758906121483c4fb1914e02444dc85c29f3f17a47d886c09677008c63c8f9f20ea11f482d8a931d662cea83acc791f3e008c84790750caa349c2e083af03ca01ea847c58d0b1e160c10187db007e008402087e30f5214e42e386390dfd41d60118b3b156e005c09782f90356341a59dcc791f3e008c83c848320ea2cec1ae8f890a26195c09485c30a560994211841b0cf541e601f80410b8941d6285850d025e229c836c35d00812cee01185c5167600fa833c019002e2d7a82dc58d0b1e2d7a828c2c917c5413e490892f129e3adc66748a78b8a229c2e0504d888a11042e04ee39ffe3b8a803d04f12253b8e4e68ee29fff0b244634f9d88820f4a7b1c57b0bd53b661f784249d77161c2c480789d3b161c2c4807a95432a844889079128d380607c82f89adf0a24121824d05e1355630d85851a5529ee53d85a9082e018a67bc0d3025e3e7c7b9807681a701f403f8e008047008c069854f0dbe3552425d04d12451c0e425888711721c0a675c84310fe22c43814b5f808200f42694b3f850a076c1034a9f9fd625521ddcb6d200d034e01180d3077615442a682c51d76130434d4a779ffe0bda505c2fb14151f9626d8a6881a7034c3f2802292d71a0433b82690511219664386c28fcb11f43468ceb058a41d424981a91346161c7b18bb119ae29da3e3c5870b121f92069c02301a6130e26d89f0878703bc4e640d381a61f1c76c40d38f8e423c011886500920b24463847d1662) (ReplayFast.packedGroup 6 0x26140848ab7139e07740f0894b129a2f1c0668c39100d07860f0830f12b224d44af89050aea2e42187c1e71c76278c15a83910d2208763f887ef141a29346678d7483c323e44948301020a0ad471d41dd8cb60cb40988a6705e6098c6ce845d0cf6015c20b8db68213154c2a781dd0212252c0a8cc4d11d5042685489170bb623c2082c927124a248460b8928819b23ac1988e5881572634281830e805708746f581050c9a14646048c651fda04240558fcf08ee00ac03b8f31019202c40bf86d88057078405581050c9a3e9410e8deb0a3230240668c6502a23ff464c88b3005635dc50d8807145e1a4415a82b9216a326a066c45b07f20332141c58b02dd087623b8105021219347c9815112ea02ac80187af002e3e9464c8ffd05761a443f88a0d202611dc082810902a225d4770850c83c304140848f791c550546084901b020904262aa85530a5a3e94055847703c22d8c4e6801700562d2c3d780cf09c6054408441e1820a08742aa84770156400c0cc8fa5020a14b47e7864d0abe0f4c1c3837900f203244128eed094e0f4414181e1024e0bec28885f31c66222413c8df911b623c43f48c850ed90a0e6048063050622221e9c4770abe35e42a780ab09563ed43fa8f35139e1ec210ecdeb0a0208720f0c1271961041608280ab08ee1e4c28c8deb0a2a07841c3837909463de43468ddf1e0a0f4c3298f3d0cb216546788ecb1c410f4e0558477215e1b6433d8f0108b62caa0f0c7931bd614640f08a65043107864c180ab12ca1e4c28a8deb0a32041423b868d03c2194c32d865916560ccc36b866d07a6228c56c43d387a60f5c24f8047038a354a0f0c5150a3202ac23b90af0db20ccc59581e11d5a03246fa8b890546409a0f0c51908ee410422d89650a2a37ac531813320d226940f081bf07ae127c6a9804693071e4c6f581051ef11e4e08280ab08ee142c2868983070e2b8403f8a7b1ece313c3c98eeb1afa1a340d4829e989f3d9c23b850d0156400c2858ae1189e03e42208f3d070e2b247298df51e820a8c3ff4a7b88ee041428589831e7a38d24c1c4770156400c082850d0a163ed47d08cdd01f23404329865b0cb23b848188d3914f616242c389831fdd34e634682b306ca06b42ca4d01820a340481886d89a03041471a48a389aa228a5c4c1df1be92e164d28512906b08b468441e188b63e720aac65b215d041605581050aa6155400a81550cb631640f083831d3e36dc7b5812700c60a0c5c2888883c337ac14180ab070e196c1988ead03ce171c13b83c9049219ea0aac10502aa3ed40648deb1bbe08620aac5530aaa041400a865b015611dc7da80c91bd612a46ef82831d5a079c4f183cd0cf504162aa855301563e94082838706f205545b1808f002e40a402085cb13c606d20aac0ab020a0de432d807903c202ac1bc80790a9e11dc8019018820b15542a980ab1f420414845808f002e010401589e307ae11740318d0102a908660e585b082ab11dc0aa868c820b3e8405581051d7629945304105815625942a788351f4a154c2968ffd08ee086428081051b1e1a3419882ad1b262b6415a804707ae113c779869112be159c5c48bc6843334e405589650a9e20d423b82191e6a1a347a4836500f1086619682ad05660a4c13582f083c337ac14182190662078413b5019906a3d261988f489de730dc3fc41e3858e011459f41058202041454581e300f12e1612a825317093bb623b899295e72bcc4654ddf80ae377a73bc07f07f2298a6c9c3311ced2696220835d15cd260e02f83ef00ee04ca3b9c1c31b250dce1b98773080d21866ce89a48f630d74430457d8816159a123c95b0aea2532082c3a506cd04062c6858f00f102ae055864d0afa04042c2861b1f3230f42ff85ab0cf6098c37a41018156040432689831f4a1ec405581010c9a15f477685191bd614546048247020a3262776c0ab020215f4776498388ee01fc7c985191bd614546048c6508be19ec121824d0496260c5c28076848f319423b808107f23bcc03d860101921bd41234f938b46142c28683f3024630247984eed88ee168c1c6901c9d9f0a1c33d457d8156040480c446d8afa11b2080cfa50156154c32681010f622d8c4a989170baa1734478894b050a161430d8c3d0cf51ec605587b11cbb358c2e885d30b0a186c51f88e28f6302ac08089130bba175c4768833128d033630082430cf502ae7678fa50f62245c06681012056414c0558deb093a3bb4680c1cb0c5a16c2055c10108ee142c286872909a605e40558ec71a0235f472e8bea9d9f04047d287b1122e254c8158ecf0a3237ac7c98a65039616c47b38d530baa23c2776ceed12a540ce32c8e349ef30cac7bc4dd597d619ac36b47b18202033481587b10a2e37ac28c903320ae201c5178691056a375402490b51bf229940e585b11ece0a7285ac287038a082282bc5151bd6146423b8bc70d46428c0e585890b0e0bec5c29068a06704043d8851712aa174448c4b39889e2ce2815c7b11bd60cac0668f799c6a343432d86591dc304bc36d47b1819a040423b850b0a1a1ca43d88f7909a602ac0bc89cd1a023b8471a901d135a337a7eec04b020d3de67bc8ecf9f4a11dc066850b1d9e3d9c66f84a709de1a342d28b069ef311dc066850d0a1604a4767847719be3bd47bc8a651c2316247084ecf88ee)))) (q (q (ReplayFast.packedGroup 6 0x251c38985d706d60a34145800d0dde1df4393839f01b612d20a4cb2f0f8a02cc1b48148880f1a4415a84071af61e342a7866d0556426c156478d866639d400a89a2880f101c2e58b2d2052235434cc3330cd9101e0da8b2d066619b446b422f8f8e06c41c789850fe208bc10cc02b141a2f1c4f9815501562cbc3e286a30d3e1964059836905f6181c33f86d92086086414d868b1d3a0a9452080b10512049c33d84590a5508be5068bc702aa02ac33f868b0b0e1624573878d025a404a0d8c38f015605044c2815512aa1a6432c86d9045e1a442e58b2d0572253446e88f30362410c0608e9c845f13cc4c287c7028224dc1c789070d32109c4ad89550af6118c3f887f913e61f443ad8ba9051a0a2c20341b18d1a428c76f822f038635ec15181b08433200c3458e9d0a1a142c09383eb14ca086403148038d1a16b40e18ede8aab0b046ec90430d161552203c88f10a6230459787c50a7602cc203894d2086174c479440786d60034374878712de101c109863f13651a664c2815511660ccc34c8b2d0cda237234cc0ab02aa26143e38141126e22cc19986d70db219ac3f889f320fe2dd42d885a9038607242c387e303d239b20a0c38f130a02ac0a08d75100e194c5178691056a0ae440188e682831f1c1c7814102aa194c05586d9066637c434c865301561b641998bc7100e263c5178b2f0d2202cc15a8803113237bc85482b911d522662c787fe90071b641998a59152a1a2c8628cf082831f1c4c2838f02aa02ac32986d9066622cc0a086999d1a079476f8b528283055405586530db20ccc459869910060c644ad824702822532401c2bb057223744798e5303b23eb20a0c907111e214c46084630d2234cc3f887f70fde1fec14589f3141a1bf460e87c502820dbc1b58fe71d322e2438081b911e51f1e4c2838f005624a447c88030f8e248a430c2b905e91f1e50d8807145e1a442e582bb0572248417ac8cf11ca072417a8b0701821f1a401c02b125223e418080ab0ca61b6418c8d23119e286c4038a2f0d220ae447283bd9ca6296406f8e46871f00ac4c28155015638d419586530cb21b6c73f812f0fea007c17c8ae705f60c2c1de81a7035606bc230866d138e2b8c2768793056a0b0434880470fe20e3c4f98a0d1c92122c1b78f2a8feb04bc19782f28f63091411647af9fc236ba34ac1c9059a0a6229bc39b0a6d153e00a808f0a9d19b60718c908cc700e401a8d5710ed14de29b8cce83b3163c0ec8d268aff245c1b7894a8aab3b1c2864155815605522a9c9c7038e018a2a7c2ab20760aca136c2fd0dd503362c188a6815715542a980ab0a9e395401590910a5a03340da898511661b6c2378d76821327dc64d40cd8156154c2aa8b1a815702ac06681092059087601a8bb4821300ac011858b0aaa154c7d840cd8056153c08480ab1af2027c19880cd1262174c72688e6819b00ac2a78109019a14b40558d79013e0874198826d0cc61a542e98e5d165a19b42bf87ae8d2b00ac296854f015635e4084809f019a154c2aa821d066209b433187f10fde28345268c6301aa3d2c2e58a1b10762532331c5cb0ba623fc41988e0861f186c51f426d953e201c5a5898f14ba28bc46b8b2f18c61a4418782c31c9a02cc06a84e8843b00ac2a780ab1af2027c19889230ba6393447240cd819a02aa0a1c0471bb9042605586630b162c4a066c6630dba09b2055c5530056196c0558023205a1b7c13882670d2a171c20e83cd155d02ae2a7852d005603340a180ab013e04248128d751696201c4688a2f0d220ae40f188e6821303342a7802b0156027c0a1852d09e64094084821d0d220c3c2e98b2d0f5e19b42bd857f12051ebe596866d172223840f188ca8cdb23cc0f188dc861f2cb415c88d703c623b210ec7f10fde1fe410e8a0d149a2ea454f8c63184e0c3c481895b08df15fc5c8430f873627cc50f8039141a118c12c857b0eb60c3c3e286a30afa311c29d8dac861f028406a8259120e0a2c1988899055a036416188dc821320dc4528873124a3b1449188f91252042434882b9057623940f188ce82130c043f887ef145e28343a78a4d17be1ee4308860f0e0204243ad84b1051a0a2c18741098e661a1c2378b0d042a3d32055c143077e153c066802b04b214b40558109111622f44ac893512a6249c4af84630cda252c57488071016263c52e8ba9183a333c2b3853b073625e20eec5cb125d04260a1854f019a196c0ee866d021237e23c9c9230b962482336c1dd0aaa154c75d8be52146218484f430f87321b920a1c0cd0056153c0a1809f0f2600ac296854f019a26140a1809f03c2118c6f1830f0d220ad46bd8edb0cda174448a88f7123215ec5c8466d92aa24044018b90861f1fc43f78a0d149a3f9c5698a9e82872614066854f04b214b4187866d109e222c49a8953122e257c7bf879f14ba28343db86a30a760c0c0a1466d819a153c336879392621744486466d861e0cb401589850a9e03342a9852d1bc619b434882b51af61e4c53382f105f23aec03c8d9d0a0630f4315837f1db11e4e1358ae28cdb118c3f887ef0ff227cc5068a4d17523e046678f2f0f8a1a7c2b38b2f0afa2f143088d308a03244c1e9c5d7128d0c3e01580cd124e078649185d1121504260ed8e0481570cb40558e06819b196c066858316250336015854f0a5a) (ReplayFast.packedGroup 6 0x41ac35288030b7e25940cc8afe92cb0b44038884d1fb90666291858303320574148869b1c8213aa352c3910dc2160c83c868d090a1fd436f898b015a02a423085970b6601fc1da807114d20b144e18a1d07960a6c18c840705f6181c4b286c3102a204c52e8a0d09621a9449b496592c62ecc459c8df12120adc3b4485181020a22401c5c31a4e195c00a40cd985a195406647f58b0641e4240868c80eb01d407f437f832628da0b8c5830b52195c32a8a3f21460dec1bf80190096018c53482c520121fd40b887e701de060c50e47f581c61fd20cac0e3032a1fd60658106892b12542508f0882e32e741bd84ea82a7054c0b881968fd73cfc03147df8396018a3bec0571c351bce0818d0715821ffa353c1810ab9199e379877d08c6318c2588bb500120e7a330c45d0d4e19543304563926e2a344a1437786ee00641d086668abb157401585628f5f123436dc46508c624b2353c3a90ccf115c1eb4661884219ea316c1bb03ae08122bfc27d06363382203c5830b510f4604e814512fd0446068811109c20e1c54c882903860f42088c11114d10f4623c847b0fb5044608888df1236034402f84d70326410c16288f505360f4415b80431a2236744c58963121215a43db87bd0e5a1bf407e8b3d19550f467d084891546044446f80d1053a169c203857f12ae0f44162868b01a20a7414d85a51c6d15fe53084e1070e1a2c41444078b06101c2d485ab0702070c41287da880f064c25780d10c0e18a44b184070b4e3e844c585690f6a0b1450686a70535101e02f82c51b3104464b6804b02210f4648d8a3f2109044606882d109ca379c088426987ea16a4040826907a219da1fac5a9087e1a041e8c3d118790fae2328944871f0a6c6cf80d104a6018a1aecabd0cd61ae2117c92b20c6253a10cc57f124d07c6310881f0cf105560e585aa821327340478108812b3a5c19880948157183c3088704813f0cac36b402b8156027c01589b70045050600c90ac82673c2c7b0412d86ba0ed204fc09f015608640968141026611f4015807f10a219841fc8a1912ea39dc0938a410a563d5c6b641338266055464c80ab0fea04b6099821912be0504482809f02aa02ac0968db917d60c640f889eb1b6a0fd450d83011cd6039c15282a9101a1f7c46d86fd032632ac1a382b704f223c40dd820083e3027c0a0812d026608641d383b3122e254c2e681f1129504b60998959013e11f40aa80ab193208bc5f5863901de27ac266838f12a637541f5894b080e0e8c1e58ae70b6204b482f8d6887d700ac10c813312be05044828a1b10162ea440487d50602057c45e888b013e11f405585cd137626f448b821307be1f1c285851311b62904091819300c615bc201842912f108660559017015626ac099809f02aa02ac64c822f135d05060558e350cb202ac0aa813307d608640a045559cb635a21f5c6dd0f5d06c60978ae68267027c23e80ab03621554401813303e23ea20fdc62d0cf507c60558db908fa01fc0aa802b074e11041d6843b14c6142c2898cf114822ad40938a650cf616c414481fb03e20aba099c8030156027c0d88db917d6155423e86db0cce00ac03f8155133222cc4f58db51cd6039c15283eb08721fac1eb8047026614345208dd10a5618dc0ac89648267011c7638d7d0266345c4b2c67b03fa0a82459cdb917d611f436d866700fe11047568a628ccf01fc23e83b30cce0fac6da4803836202ac8194555836202ac4d541b1813e11f40aa80ab036215543fac333173d1fae01584f120a51f1e0728d2c8aab02ac0aa809f08fa06c41178beb0dae0e3c33580ef13d613342aa840707460f2c57385b1025a417c1594555813e02ac0aa847d036203bc4f584cd045e0e3c015855507462b9c09680411ce237e22aac66d09e1101e5768a6b0b510e3e04f847d015605540d88d4b045f11f40bf817b170a27aa0d8c01520cd050604f847d02aa02ac5d19067025e39fc00f8ae6813f00ac0a0822f0362027c32e8555028208bc055802b0362027c0aa8094836308bc0a08155015606c420388510db61a2c1c746db87f219840158e7712ea144c5208127181235b21c7c3f90cc201fc3028fab205e1bd42428f0b071d15561fc858b137e1fac3d585c2880f02ac0aa8141036208bc5cf8efd1d960ccc4598d77002a0c0456b82b513450e3e7778ec0812b3a5c32e858b06660252117c14102aa02ac0d882198656214467b86da836302ac80b8141930a02ac01581410362254c04f8e350cb2257c4ac81550156326473f812f065e1fd417c82fb0616082c0d381af0d46202436c87d50c723d8c4e390be836302ac0aa802b130a050449a895f124e352c0d889051436201c4c78b2f0f8a02cc1b48333193208bc2bf8219054637da117c58310050866199857f171222646f741b1815605263298e3482832614055838f028205244988d75100e28bc3488b2d0b960ad415c88d1125e239c7dd83330aa905260d8838f02821f1c015898502aa08bc34882b5080e08642e58b2d0ba601fc05581491af63b7c3468e9d0aaa369406f88c88aab00ac2aa81c9148237445cd454f8182410a0a4c07f08c602ac59a8bc71bf2358c46a9089100e116c022879f131e052210cc4270d22118c4238883153e240410c8b2d0572201c400879f0f6a23b44c7853b165e1f140599043166a)) (q (ReplayFast.packedGroup 6 0x208623e8992900b1b0418c8a1d17c6341c56089828ffb1af472b86a3101a1bf41a3834504f20adc55d88e08e1b2bf425d80cd0d3642c401082030a7a14fc3378cd109b6012437984f314360c7c18088071002202c4c789ed0eb22ea47e387e310c62354466836f091612445b9868708d20b8438682de8fc7033457e80211436203437e880113da201c4c78301063e42c425d869b19a2136c02486f3032633941a382791576238c4758c6716e602cc31c87ff113207942e146f3925624a447c88cf14360c7c1808cb50326203415b86fd11ca1b161a381df182919be8588021040619bc7c3892a8cdf42c425d8afd04063ae406680210cde03cc03888591d6e14fc29e85391fee22a443b8d7511f625941b7880710020c7c180868708d2263c4f6875916e60b8416f8491027a097460d466f95fa42c41018eb909761b1429c89091436201c4c7866e8d8b1a6c01084eb15fa42c41018eb9097614b449c88fb11a232d415b88e71b0a42ac0ef8a950b1616346fb90bc8cdf2bf40108203097614b459780b3053a361481f829b04a2374428644bb8406008457e90b10d36033463c898b095e136c25d866f0d2e1a7c40387c3131e1b142998aa3045e2b72362c91f121e24ec49f8c6706de15d40598b1f0b3d1a5e4b18533128519be2df853302e1080e0668afd00421a6c101866f1252247466888cf032615a43da8a0d097625d2337c0cd0d3642c457e8021040619bc34b893919a2136c46f822f032615a43db87b5131e28342458a1b08ca242463c89448d2f033434d90b115fa0084101866f0de627cc4c787b5100e15a42b3869f081a1a5c6ba8cd107751a5e066869b21622bf401082030cde263c40386a3047e0bec4f987b5184e1e443a689ed18f20a6c34b8cd1097605c4822846509ee0f8c57485e310fe210c6ae86c489772aac2c584bb0d191a5e4c7880713e61ed449781991c12156c06580c11266403c34b46f3819a1a6c8588afd0042080c33786f3125e1f8c63c8e9b0f5e0dbc059890d053601c417d8b8b03311f8e67388fa8de7033434d90b115fa0084101866f19a2136c3f184910de602cc3fe88128fc71f8c63c882106de2354402893a904323344878805832635342b480b30f6a1ff6505829a8fc71e2c1b788cd1a423f9a3c5c8d51a423c1a379ccd1092202cc3618319143a2f8c683882315823912337c963126e334426d88dd0282064c2b487b70f66263c4f6848b10be11944838c791285080e0668afd0042080c038866f125224640a087c50f2227cc52687b5175e333a337c20300e212bc0668afd004242c4337892b045e200c42c87c518f21e444c789450e9a201c27b869f07be181c79985be8cdf033434d82030cde20044f68a53063228745f186f28cdf0334010820300e219bc5e38aab0722339c3c547db915e1e7a3c5c4af11fe23dc47c8ec3132d19be0668afd00421a8c17d90b10d36080c2578c790536156c05980cb0182040c80786970cde25d234bcaab0c9621c4836886c8cdf29243c54203819a42c457e869b0042080c25784eb0cde15a40c988df119e339c46587a90d2e39640ef8a951ffe0ca46fb89cc8f53163c0f288ab05551a5e4c187ff143a02cc18c878a8cdf12bc34d802109d6033485887b70f6a263c5068a1b0cde253c495890915d22cbc4ae80b30b16192c4108b3b053a42ac78a466f8f6627b43da8a0d0d46294c17d831905322f8c6838a1d034a260a101c4af11ba24a40c985690f6e263c52e8b2f0106333c05980d507220a7414d8e530f821ff2010c0211b861fb4024869b09ae1a5c57e90b1019a396485581df152a0c64345858b0b1a081c06a80f90cde171c1c88d35170a262c4c287a910ba066449987b5141a080a3d4c8df0b7e04060c98b568043033434d87ed09ae008449788e70bb62432010c0cd0d3642c46e187ed09ae00844c581010f5215a40c988d5119a176c46447a98f6e1ecc3968a5d13da1b0c18c8d07143a079406a87ff1ac202cc4c64101955223d2010c69b15fa42c406681010c722eb401042039c1224ba010c80509ae268c2c782030fb61f8c0108fe50f51268e23b88051345040623b8805175a04044d1ceb320f104062c790b3020201ec6f8499991ba23cc5908918931b234c47482b71615261649b8df313ae12da4c1c7ff014a3912260ca950a1a144426084430d4d25e649588071016263c5d4848b0ade08bc2278b7092eb2484574892492cb24bc48e890d13ba35d2459c53914a6275c6674859845e24247588a5f1435200e638802b0feb1fd436d891c8b7f21644b141719276250c304893e828324641b7894c819b03341628d7a819b160c066801d0b7e29a416290ab02e230b47468d8d07620d541d781e709d6012c2d48141032a29920b8ca57019a19ac0b847f58db62fa22dfca57019a160c8518841070211e403185a91052034434984ab00ae0a6a0cccb6d11a1033652b87f50b0641e483590a30dc21a3441280a9015a033453280630b520e1453482c509d60a6c4b289c3062d0336370858320f2209434684850fea1b7c4c580ad01521184835805f033230b406686390cd616a416289c3143a0e2c14d831900e20bec2df86c51032206c5d486fd0ad21a944da8193119d1a9646e88f31faa241a2dfc963116623d20ccc6e10b0641e4412868d090a1fd405780ad0152) (q (ReplayFast.packedGroup 6 0x625a3c2af035a3692087c04b021d189e23c851f17ae189c79c822113ba0ff2583c0cf160d25fe27c84f7027a0d444bf46b78d6e148462d4173819e05ca59ec4d713e12cae32b85c692e725cc5274b2188ce008a58fc3b110611f5e19780148c6b382c5eb86350fad26a62ab89a896233b2c1d98ac8961b162474a4b0b8166410a57fc53317dd2bf61f18e028f1b3b2c3c64af993da2ca2537ca6f16d92b46299891e958324f42328922957b238c4738ad311d9261652988e6816302c403b40e98daa060c369403d81d200f2370c6e114ad0fae1f5892a87eb0b3c14d424b87ea092c2d5497389b60eac4b9844b13092aee03b80151d060dec81c4ab991de18244754ab7870216ba554c54310bd22ee2d585b10b0e2ad435c44c18982217a45bc8bb116e2d8400a4a99872209a2548c5851bb129ee0658ca094d7365427c40df803e1624840404181be3e2c020807684d318e4616424b84d2092c1444a67851219ea531c6590029297e06590108cdf19bc35c4a498fba1862062c0c500ed28f631a8154946f2ae44b54a1f87923aaa505c44b0ab927fe2998a4293d71f7c14c49e5888e060400a40a583be0b047298e5900420c6445589611c8e037c05288df05360bec69140bd803e163c617409981fa03fc04c80bc8ca3193c328801493c7273c5a949dd8d1617fc22286028d271a4c26649cf890211fc03b49cd864e351a039c7b70f6a263c5068d4d00e61a8a3c0c4290f01270e197832d002926f62ac8014937314cc5be49a18a32008a063c0c700ed168e2d189a100ed26961628da500fa05fc0f48d06820735ec14e89a31b4a040c0528f4515ee3e2c1c085ac9347160c55385ab08423662241c48313fd267611482f6890b16147cc861b1aaa2cec2fe85ff002a3a9c5488485134238a40ac8bc8933333bc34f4997870e385a4c6cf8512bd261626786f3099525e62d585a903960e2403145f18b0617c2129c253039917c682d88a6882f162c20b8ce90be125d6242848300ed01ee26984cd075613c203cc5831bb101de03b807b00f200522f8c5f10b81259625684ab08ea13ba464c64b0b16187c33d84110bf9048e09185109187077c45746578cae195400a48af8b1633fa436c58b10d91e2e4a68c230f1521e61618c3a90bb1fbc4f687f10ea2371242cc629147d214e6ad89d71ac1213600788458b421a32410c2c11fe62f5c5d2480586620ccc5c480148e1b1d34400459d808a31240738b6502ee230a1e1cb110786077c4b389b902fe0aba293c5e509ed092635f825f0d8506d61998014807f1b8401f413394de1232084c98f165d023e25284a70842149a020c59d0b5100fe18686b7011e01040158517007d023e18686b50d6e108c4f2801b011e316c0318d0b014e3782047c05d02b21e92020c30d0d6a1adc21189e5108a09245eb8063026605640d387a480330c3470c8b82802f30bc1af85c4802b1c347308017003200540208109036a023c4f147fd8c1e1a7a3f1c57d0915042684c8c990212174c64d475d88d6150c27b84b106a60fa2084c1eb02111d265dd85c68e1b426464c875d0e1a1fbc4f687e30d7a1d223f1c7ef13da27340478af90d851c3684c8c990e1a27bc3ae479b861a366a386c019002e005429685390a661c323cbc9770d711d966b0854313011d7634882b902111d2600c8017002a1b0c5298a030a5a1c3672a876508fa2d7a233c2cf004105060a08add1285107620e8467049d1bce2648181114d1b1682d88a70302133a2bbc0b9091905d62bb86be821f0b440878c3b02ea2132352ce531cc642aa1e1c9670762077c2c18d27162232cc83c8be110f20f0a337c41f053e3c2c25185248c7b0f8c31e85e88c2f22b401588c4801328344f984650d461a7c245823f028a103c37880550e3a1de43ee86170176002404e8b468c2f27cc232848b081e1d441b786170176027404d875b0bca37f2218c009013637f467c843107d1130661b881889770b14010446788be018414442478b7e00ac0b8423780ba14a2117d0450ad1080e2998ce68043033434d90b115fa008410184bb045e262c34b8cd109b6012437982370a66234c3f188fc846f251446f890908ca064c4bc8a1a845f033434d90b115fa008425d866f19a2136c02486f3104208dc2df895d129e258c48d822f12121ee42ba88070f86263c2cf8ad118cd08de337882121622bf401080cd09761a6c1018cd109b60124379847d0a5a14fc29e870d129a237448c8141048e256c7908193046e1304233879b0d8a1bf43524467920e3c8444788c118ce122c5b984670d0e204c4b7874f04260b7a362c79b0dfa1b12260d03f120e246444788c105f613044b78213053602cc24887910f9e26cc1ef85128983241c17e82ff11ba064c42988c10dd6114c2338a3c846f23740c989071e4224644478853118214f429f8643109225bc3a58467147a124422987970f36267439886fd133207ac11b834704db0bfc1364237850208ec11b859e88cf1cd446e8193120e3c844478853118213cc05980b701720474233848b0f361bf481f829b053a0bec1288dd109821a92233c75f0d0e119c63d821505ce1d745d4856f08a61bac1f382fd0e911c360668afd004212ec3378821178e20044f68807131e42c434d820319a2136c02486f30e1a232c47b88ff0326319c05987fd1009) (ReplayFast.packedGroup 6 0x5c2153c69d217e2e8c34887f1141a0a9c2df8289048609346848bc6854f1a7435d86e285472eb415184bb0d3a0e9441886530b7e42fc58f8bb30c722f2c5d18c1285472eb44f782a30cae429c00a42a38f821a745e58ba3097642fc15386910fde27b4151854f20410a8e18c833305461d242df42a78d3a12ec85f87c1054e2c7c5d98bcb17460ab418c8183066605ec2df8dd702e225d45734bbb8cae02442e349ef87222eb458f8bb30d3a2f2c5d18ab9097642fc34887ef0ff228bc4f68a4d175235c40b8802b0b7e14e42ec8bba854f2c7c5d9869d17962e8c153839113de2fae25d90be97d331e423b8ae693df035434e869116861fbc2358a4d02e212dc01585390b7d0a9e58f869d17962e8c3e08be9007a163441885c50c72194c15380d517661a742df853913de1d943488171217e1fb45e24be99796195c2e085c712fe0a9c44c4b1f87561f045f480ef163d2fa634e83ab0f82273c6378b9d09a6133c29684db169642fa5e5c60705820f3e0ef8df717c62a540bf80150cae099c59f90b9079e19ea5e4c69d17921a445d18bcb01c6394a5e5c2bb17392f263f789ed1d6e1afa1e9cd6307a52c6e2a8854d002910fe33c843f0cd126de4a3860912a1227636f889d0ca626dc5098677066610f458d4bc58976008a5ddc9490c1e184445888430d3a2f7c02a878f0ace1154215842f1ae2091a58fc657163e03b23c2c3b107661e125dac2c701ce2a52381c5390d221fbc3fc8a2f13da2ea45ef8c4118d21a443f789ed049236fc2a5c54b12921854381454b8c221824675416d8a9605b25d9c9330c1224ba5d7c9250c1224825d6c9150c1224425d1cba3056a2ebc5d688f2975f2e8c15a8ab9175b0ae485f8021199a2a825d1cba315720adc5ce4ba391e60adc46e4b9d91b2182446a4b8b88b619da5c4c807100228bc4f686910d8614cc4a04b7d96fa05e400d4b7d9ea605e400e4af18ace15a42068af08a8f151c19186c296e30e446b843c385920f0a5abc58b16ad058625d816096cf05fc0784ad98abe01da417c53f1fa51e1607680ef211d0eee585848c82c30eec01188fd11f21b844838a570dbe242429981610f2227cc4c789ed0f6a201c36184798ad20ce435143bb87760b145348a570dbe1e121ddc82f077601c427089db070e232c02383dd07b2064c227843b1c3a331433889091f6e29842c48ad908f22a062968e30905f27c41648e27211a1e1626b88fb121214e448088f7072e0eec3be89030c36161464485a88efb2fbc40a8a5d0f9612dc5408a308ef337648218d7b0d6f161c03b45618a5e15846b944378d6e1df461243bb92020eec47f843709c2173447b47758a7220546e08ce2886f27c447f89010b9e23821ddc8f9004623f45bd89090776232c29981930ad21edc4c78160877733445bd89091202008c47c88fd11fe23ec1dd807111ed0eee2a18b5886e31be4011436d886e096c3854161891211942458369091a20bc44f86e1120e12ec480837111ee0dbc1b688ff198a240c0b08f1b19a2232c0c985690f6627b45f78b7b12110586232879f14ba28343a887b717be1a8c34f84f90ad208fc04d81611cf90dc623286e1120e0efc417889f097624041b8879113e6263c3a687b5100e2f7c27b85670d461a7c2048429047e1cba1b8c6e108ca122c1df837107762004405874d175213dc2b3857d06a210a4218c3750eea11521ddc8ff120e119424583691a9a0efc417889f10d61a8c34f823f028a181c20780550b521de42c4858706ea01c404b800b0776332c31e43718dc2241c232848b1a9a12241df882f113e30741b5837115d235ac35487010e661dfc21887510f6a204c1dd8dcb15be1514484443188ca13e427b8431023601b41f4437191f2119440388011016263c3a68ba91a9a122c1b7837111ee2d9c27c84f7013604f48418567023610a43c24b678a6614bc48488fb0dbe2812440c88116cb070c06442458d221fc45068fbf04891ff66b587fd0e02357442486c0961b14fc7fa400993e600246a64abb858e271626e859c92ff16342c78f4490db135467e48238782122a32ec0c90d1901d603a848c8c7b009c4bf43d1804e0f42313c01f161915662bd863c85071974141454f82564292240c9751de904d609a862688f7192c4364479939e3202100c65d16cd04d68248974819311e409a4077819201da092c12500ed047e08f8076825704ac03b40ed81da01da05fc0bf00ed030e06180768183030403b4131826201da057c0af00ed02a60548076826b11ec03b40a7814e01da056c0ad00ed025e04b8076803b007409a401b803604d2078c01b01e1021610080850ab2155c0488480810b08040428f8909030ab44118f8b0d19021623f8085040201fc0408481074e3e4472f8abb179607240f44481810201fc23f8085090203b457b807703920eb40f48e391859120623f807f010a08042668e511b4a4234278447f840221e407386e706660cc47378e851ca226b40f4854f00ed080634584750902273c23f8201055e0ab47a4905f1d963a1466989c509a30e9c26e84d08403273c23a80e7010906f60de820096c7020403e855d20352d864a1852f126d2d7e0c988dc904b209441c807696af330c2af8076950f208c5778076824f049c03b4a7f88c629fc348424588c62a1c348401982b22f5c28b80c9048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ea5cec9cf18dd0dee1bd85a8805f1b9c0178c3a972b071414e8b93907201da5c2c2c9019a1de40114b778d221fc450686a316bb07245db4b5b82620bda599c5d311e92c6615d88de890325d42408c590a210f5606484d5194633742548829008e01dc03183a307a92b563bb8374957335ec2c380c0954322040e08b929443034450a45798a6a420a0adc57905161c4a091c97502b6055c09183fb016126de7b48f5d0559030e06184a892e725cc1d587c1139d25a6608891c8deb1f141b48567206a333a1c2c58518ee188c7a185a91afe0e141bd80810dea25a2088c9b714422a8427083870fda04446cb8a6507ba16c422e87de954326dc51080cd004601c416288df16de27be0c9898b13de2d6a544c39107b1288625d894f12ae15cc4db82c514421b844b187ed0d3624ac401802309ce42244c588df14531ed45b64a21858a2dbc4db43d588360f5242bc4bb0dc2258c4958939118a215c4ab8023128a35cc004879e93df1b844b1892b13e6283450d816118f2251435186b71a9926f60c982b701f926de25d88f5123617544ab49698bfe180c22283fc88470bc4194832700290366030842312d5035e06c80d712e11f5e3eb8e8c907b020403e855d1079240e35382b29063201472c47db8fb6333a3ebc4e11d020e1c06481a5154d1e3603b829a8f0b163c2c680771131135e23a84d7172a1e14254472f9b7e275c59946d78b1a163c03b418f8f6e2054299827f0be2063c621450996ba11dc346855f0b4604c44e685111a36005477c85088d6f02cc17d8b868d33192c2ff46358b2e22142e588c312ad17c62a3870b109233ea2dfc29d0396288414d454b92d231e2264cd3f16ee19ea0e0cbd7062607021d0c5890d6d07065eb81cb053e2f5c0e58521142a128c0e042a78c6a0a9c5eb85170d56072c337829f038316bc0e086b6854f18a45d242418a5e09046ac40e598da137407285f109950a8e0578b00848f09d478841d984160bda0b8c6590fae1b5a039c69d00e62eb412390bf02e201c45ce41718d3a091c85f8171175e01cc5238bac82e301cc5d6869d048e42fc3f2869d054616fc12390bf03b21224011817108ca2cd45d98543032615a43da82c521110a8e34e824716f642fa123c1d91bf201cc5d682a3173a091c15382470d3a20c42df802b02e20a8c5ce82cd00e62eb402281e306561e345e3845b100e0f6c52e8391074e35c45d942a7859a01140f1862d0cda0054156845b1f5a0e841ed42478d3a20c42df802b02e20a8c5ce82cd00e62eb41538a890c0e152c27184dd048e2ebc5d9855d0a5a282c22d86770b961b3c45882ad0012424a151c69d106216fc0158171169614d426442478d3a20c42df8073175a076459a82cd09c613745d78bb3048e2e44151832b1f75152e34e88310b7e057c26486991739132634e88310b7e00ac0b8890300e62a2426482bb03262d2c34885310ff21fec2a58ba90dfa019c2b78dbd0e5d240e18286a3100e28bc481869082e70b340b94903854e172c0398bad0d3a076441885bf00560c143518df910162ea415a82bb173a078c0c885690a5a308c6f280e709a21e32418c2a712061fbc4f68ad50fe228342648645113a20c2481cb2d173a01cc5d681d90d2237e415a80450c5a0cdc5d984dd139e167244ec323180920c66b5854a80e71a741df81d900e60f4c85f4785883e36ca3a4c2c31a311c0e5f686a280e71e1434e874902e21c0c5d984d709be2ebc5ce8193058a01cc2b4853316f616fa3c2c3bf03b227c455047498e062ecc0ec8b8f00451c0e153839703b22cd434e82c50e0605c42358d710ac21e7c0c99089173a1be45d747038d3a091c16282a7072e00ac2df877d0b9a2522123c5390a5e091a0b1c52f02c51a4e232908882c71fc43f787f9141a29345d486a3047e058a20ec5571379058e3a8846b09662f442b48fc70eb613e40b180a10e020b6473d42a783b226da151c9030c1223fa0ecc41d17661a740ec85bf05460a9c5d184bb0e0642fa264c6130c1e2522153c1d9083a2ecc3a482a3077e181c52c8ae70b1a2f741da84bb054d076620e8bb30e920a8c303869d005605c426483330662005444e90bf10622b9c0ec83910d222c643f744c98c0e227434e82a3217e3964418441d883a2ae42648c6b0f0a0aca264c4bb0d3a27bc85f441d95721a741d984c9002a0ccc3a482a3077e1a4c0ef8bcb08391a4e55c869d0766132400a83330b7e05ec0c180ef06321d2415785c3056a1a2c5c281710a6628a2264cab90e92181c34e81e70662099c26485c30f0a19e434582af0d261b8a264cab90d3a0cc42df81e7063214b426482af056a28a634e8a2917d52f2e25d86e297932b2407682a90b1a172258fc26700292ae634e8beb0e922ae4573c1df0b8d2ae641882a28e931a7425d90bf0cae1d245d989ef81de0a8c72988318bba2ae23a4c4bb0d3a194c2df84af0cae18e415190bf0bae2f22153c69d217e076432a80810b7e1a443f789ed054e296469385c103ca0ebc3a442a78d3a42fc0ec86910fde29344f680810b1e163415387498e924082153c58d0b1e1a2c32a869d03be171c2238e5301aa3d4c6b08b8502e1076632a869d17460aec0ec8a59173a16347d68e528547181c5d68bcb0546020432a8b8b08b619ec25d82a68e930a2412682431ade0bdc18c81311ab6) (ReplayFast.packedGroup 6 0xbec82180b3006e04fc019803501f61cb43b58b250dba224a261d043058231cc4e78bcf018104fe44582b505760ae4431886718e6410c060858710b1049e01b85cb1115016e01b888b0b961a7401b888b000221dc43f805b056a0aec431847f0dc5016e43f812710e6016c01b8cc880b700ac43d8465006e222c2e9886703921a443f889f3141a122c02d869e824f00dc34e800110ee04fc09344b589aa3352093c0371116172c43f81270ff228cc25a84b98ba6219a25ac033006a07248218795016603ec431413f91160aec43188791dba312a093cc97006f00dc43f800110ee17342e7886f0986219a081c515216e37aa01bc2c5000221dc01b886716de175443740378b661b8444786df11260b3c0e48dd917361de42c282fb0046221c43d85330c7641d2001c085104d0006000889300061b7c01b406b9662219a01bc10310f611ac01a8039000614bc25c87a70e62000444980331662219c2ea886f15be26f443140039116172c43f810310f6174c4338003111e11ac01a80391ae21e7c5a18a0d056a12d435140038b9621fc2e988670ba221bc0008893095e00dc01c86dd0c521acc6898571000621cc33187a30f9a16dc31c86d3187e1b5433c80e9087a2c7a002c1c9001e16c2001cc8d038e2f5a000c10310f611ac01b80350072150c25c87a30f9a28c444380011116174c2e58867106621fa000c039006e040c43d846b006a150c25c87a30f9a28c43cf8751141a01ac002800300022074370888f09ee13e4093869f0d461854309813f10b5049e081887b08d600d401c854309721e8c3e686e1111e00dc518879f0ea2283440e804d0d3e1a8c27b84f9047e102409f8d8a8207040c445802b112600e401a8539096e172c43f80370f461f3451888870c3616142e98a3f10cd040e2d980230056224c29c810314ba1edc37c8b6d10c5040e01588930a7200d401c84b6818716242c380c2811b2abc1338a12811325d409380b080d3077c72c82c11ca622ac4bf829a80cf1d4467c40658452088c095812107e2018a02cc07f084501463708940809f1e1c1f4404d820622f445a86b7115a008c30b8477118a22a40328067009e01a4026805110ea016444d8089011a1f5c52188b91c4e228441d85cd19d51ade45888c1118a22a40328067009e01a40268051116a21d408188bd00b2226c044808d09e61f5c2b587b70f6a15844c78a0d1142389c45286a30d6e1eba462c0591136040c45e82c9020622f450488b5020622f402c889b114a008c4568fc70f6e1ed4370898f141a23046a686a301660bec1fa48b580b2226c0818467117922c608189a281cb273c1d580e4913f1a2c4e78897834a16aa00bc68b002d215e0e084ab0712344414f47f7874212aa352c12500c5040e35281030d211f5e29785390c2d1db652580fc8e870b043bc46a58576225c02c889b0d4a23143a188b5017b077c72c8e53100a1b9c54580bd0b1a3eb23a1c2bb112e0ad402c889b0b9622c43a0cdd91572410a352c06900ce01940288089009a023402786a5115214e42b687b313da1d0c3a088748e87016444d8b031cb11d06044808d0d4a22a429c856d0f6627b415a80591136412c2e588b9152222c2352c2bb112e0ad402c889b00d2019c0328051009a013c3738c7303be273c43a85d1138a228225ac2fb140107be3ca81bb019101660f788bd00ca019c0278069009a014402c85d310e9040e08187f883df269c0328067009e01a4026805100b221d40f782b5056e225c66685d5114107be02c81eb03de421c7e682fb06020c6444f82bd962e341c0d281e9010209ac21141ef8eda040e5d48fc681170b140818a68810f0de4252405980b212ec45e804f00a201940338069009a215a02cc74300b217744504059857a1a9402c85830b8a170431c8657034a194c46284b51152073c45e81b3010e150c45689750d19021e04580870d7e20543a082b903dd12d6044808d01de273c5ce89d3150201ea02cc5830dc212d461688c1114a01644b988a8857b0af43a1c0cd1179016623185830c72194c02c88c4896b276c3eb866b19490af625a8ca514ca160c1c383ab11520e941c886a5057a231430b8a8b08d6069406280c909560ae40a78b4301aa02c215ec74309c6225c29c8c27057a28ec348474396ca3a0225ac8a5075622a423185830d4a2f941d283910366022c04381cb0386018c06282b90d221fdc3f7874313da29340f784b5039e03541d588a9074a160c7468a8b0c72195c462811f1b0202c44ba88ac934f1b8446049a38dc222f2352c6a5097622f2352c04f00a201940338069009a1a9442bc5d919d51a9635280b3010e02242c189a3056a1a443fc8a33138e03fc06588968d4b0ae434887fb0dfa34548434699870612b2311c61b0d310e1663b86a5147a188c2d48f43070a104c7788bd71f911a967d18cb683e317fc33c81f104c60a220aac58502a913962c58d2887d735442b4411194d2044423383eb09122a8c270891b09ca237c0c989570ac225140888b8507d6138483b43eb87d6136c27388df0976008c4f743eb92361a941f584ea8d4b03cc26f885687d724ac08886a512ae008c4a283eb0dc22ecc17d9001100e263c4cd89a72086253a5d9c1110b9a1c244a74baf81da02c24b8c88b109e25c24c3c585130d2eb61cb877c8d33162c34c4ba38056)) (q (ReplayFast.packedGroup 6 0x14448f8e27040a243a028cb3109b61b7c02888d3011624ec104890f19a224b44c58b588413014416988d280a3082402889428413423410484db88ce24f2104c205121e27c426d898b09121fd4167808b127615cc8448a28840b022c49d84670b9a24f2045ca5701161b7c088408b819a022c1048cd10409082637c808a840b1aec0288943040a022c104892d14a6205452e898b0fea01c4424420986320b2c37c8a79123e0ab449680d518fa1e7c33f80ad8b12160c806408b819a022c102893d11d21a3c53485d5101d022e35d8205123e12ec49e808b0412070c16289a516de369464e892d13160354056883b051e24fa104c20511d212ec49e85d5121d022e045820580a2250c4de87430c4e0b3c0e48775009208141048265097620ac85a893d20d624fc8218b9b0b0e18ec66b80c505f60c5c56d831920791dd60e48743123e26f4487805112861aec41f8eff019a24b43fa893d13160e5c5698a7514da20ac5e08a5d064224fc3088774937b0b4c469805112861aec1678b6f1402262c17d85fa917f02b441d45fb83262e320b8c1610bf605c4369444b86561b54225909516fe06040be88be80a31a3c02846f3810201f42ae415982b20c5414d41d583aa185a07fca4f174e278432a86f281bb064c15b89bd01ba03fa51ec21304221f3251dc95511ae3b4c4764a058ef6185a4f7ce011439276e0768da493a701dc4d28c9c938b08a432e49a78efe16724d1c0d112fa1ae24bcc5571da925ce23a8cda92e3020432c8a6692df171c62b423780c208da486c1c90b6123160dd8d52918301dc25348bd819e2d4c1618e3d019122e60d2829c8b7b163c2c680ed0d1605ec0be82b30b7a134a086c0cf059a138c02290031bd2043245ac51f0c5e0e0c7e548b18a5a14cc5918940802f032423a81e5002d21464b58f9b10a2117a441c389110522b648685d5126116fe23a80cf058613642df41b5866206d224cc68b09320322454c2970b5d229647a8b2911c1228654986571626005244dcb6d11a9224e27184ac911f2e0c47e448182621202445c5870b12030243fc87f0029221e0e482c1181d220e31585b084ab10f433d41239106048c23b80d307f6164465f8deb04463c6412a8d249107048c00f812f00fa21fe194903c90f72b2c0d8c0730d3d048e09781231f2a0ca46864123836211dc0c181811f06048c65f41b188ee01fc0d881831f0604bc17c854f0356303423b812f1d3e12ac0c0818305260ac2091c12f05e634341f98f730246018a43bc9ad1076153a43ac5870b122d6a439c229201521be0df81c505863eb46d2486b8c22183c2ce4867926a3abc297802b1281218e07084cc8deb2ea437a485b998a256a027c055009d212649e8ad3121d207614b829304111ff6359859c8fb7171c2ce404d809a25c206bc04d1b150006000804d01ad1f5e000804d15e117c6000804d0be1063e0268001031d1f36026800115f90db6026800106d91dd602680010ee918f6000804d0c79002602680088f4f000402687fc84db013413643d1800201341e84175800201340ba46678002013433347a38002013468f40ab809a02aa10ec04d04391de60008c20831700040c5476d800201346ae4763809a00047e2473180020134614470f80020134424470b809a2e5a383c001009a2b1a382c04d0ec51c06000804d15891bc600087068ddf00046c846ed800231ea375c00118a50036000800c8dd3000437746e580021ba235bc0010dd91ace00086e48cc70004026896e8c2f0004026870e8b8f0134000870a80df0004026806e8b8b01343784055809a01522dbc04d0e0916b602686ea8b3b013438044b98b9a235a25bca6512f10ea602680010a8636042da8a5b199e1f6c3cf836b02e905461cb8a5a824f42a40a8410b855e2d9c15540fb9c5e018a01cc0c101c2042a01bc1a90182161c0e64035942a3eca019c0d112f9000601b888b006a219c15c8127006e222c0198039062221dc01a88670002220c63785dd10dd00e601b888b006a219c15c8cf3007100d601a80fb10c600cc035c2c70ef100d643f8037111600d42eb886e806b000444181df006a0ea41d2806b01f6218c16389b71f5a163c45540fb806e12e2035c001110600dc4458a95056a0b1c09340358002220c0ef85c50f82171c2c68e530002220c01e8656806700dc4458001110600cc01a887300d6219c25b886305761a443f787f9149a28cc33180fb0166077c8218e5310fe03bc2ce886f0cae3a2a25bc4b700d6219c439800111061fbc5268bb50cc5167601b85d7111512de0358867006e222c0008883096e21bc34882b50bae01e443f44b780d6219c0008883027f077c72981e31bee3d72035c037111601ac4f3813f006e222c2ec887f0bba21bc43980011106293433183ab0f82039209fc037111601ac093c13f10c501ae01b82b9111500e601a8039096e356429c8ba3112500de00084bb110500060008877024e00dc502886f0baa01aa093c127111512e644582bb027f00cc01a81930ed9049e09385d110dd049e0008877024e04fc4e784b909870b1c639413f824e000443b84dd0ba6219c163859c824f12e44318b2d0ff228cc15d8033006a172c07d8b0b10fd016e2d685b10b12161c53280c5053d00de01b888b0972000443b812710fe016c44781c91736130c431830d10d6) (q (ReplayFast.packedGroup 6 0xfe01f8dd8937b07244de9042935f0e3417846d18dba2e844d5841d0da21b545058021128219b45a588d28da300844a086dd135606d4368843d1c1e2d2c46982c30d6219da4d5c9af135606d2527c021128217642e588e9118624f2525c0210d222502514c957005624f24cbc583132e1a324ebc0c916a526a615488aa932f0e1c06481c3154d23062c489969177032446045279102215c25083a10b5d020e3ad828d0105058e3f88751141a1a7c29381628187138c061467d87122a82197c1b5065b19f44d542e9865e0cb400a86590c3a26ac221860105d21ad2431c73509c121664d48bbd002a10747af46db93fa194c5098ae7088e06d2311c2b51bb23ee22b2c69f0d4635ac11f840f01ad13262c186230c961322229c879123900fe445829c806b1b6c4a9803f10b21a443f789ed140624f43f88a0d0912217c2968eb5006a286c4aa403588fa18a401a8d1d09ba16242c38862806b11f406f803506ae1ca407084d2806b41cc28585130d5e053c01a88ba84db114c2b2826d06891b6e37c8923057a275a01fc85906323c8c43c803f12aa1b6c4a986f9057a248a36dc8591e460c6443c803f1d7a255201fc2c320c2017c01f830d12a61d2414d8299124602cc01a86db159921665148a5710b2292c49e8ac106320cec527853310f2044c49884f919962a3252bca2912460ad44aa82bd12a60ae43a088ec949f0c645118f22949728a44918859127a2b0452586e112a5292e15c8a0311da0eee1dd881490b328a40118953057223b442c888b208528a603586f911da0ae44a94a0191ae268448949d78dc225524dec0cb1116271a2d1cdfb0b4526d61f084f693432aec26189ce92db1fe45d487ef13da2c324adc4d5191515860c88b8c8a13048c23b855f0ca2142441c89a10ac237aa44cc9d718051e0e35b8782825b413409648918b1e16340608898909335cc004879e9023204420e44e796220ecc4e783399792134a15ecb7b0222139c01082c5057a14cc10286c30d7e09242a3863910921ed42b48c690672185c351871b0d2d21262998465141a1d44844869f036213dc2b88b50857b0b1425d8465057a204c4da857121110af62998ce702c21b0c124854706320af417d86a310161a5c5d4871718d2171a15ec70905791a5e23288071002202c4c7874d1752123427c8b6d188e026c05d44e789122f12270c09b027a046a102c815102620644c78ba913aa15a40c9800882eb27b43a68d3681eb1b8403840838f9e1c4c2f485eb05160f941f082110ff901c625d84e112522dec011802108ca01c44a689630d2e081449b817501ea2d3c04142058fca212207ac8191752205442484e1125208142b484e701ea23720bac79f14ba27cc40a87c5091a0dac0ba4205902a081440c487590261d4440a898f091a04f427c48738a8e0924331485b83ae21ca424c0711232253425d85cd12a919fe6d18b008ac33024111867e89c312ec4aa8071129a15842708f8e8ac301c44a684bb12aa27c42e788f28a971c3c2ce442f885e25ba066ceb300ed01c6066893700e224645bd89631d7221242b084770a96255478b883b12b61df416485d511e5152e2b0885b16be2dec0668eb912c6160c2a581610ac729c442f456190b62d7c066893700e224645bd8eb912c600842b085690ac6255242dc6f9109312ec5bd80cd1e1a24a449b807112323ae44b189550046405453a8a6d00421e7c52e831f06460c840a887510f6e198c27c8735188e34ea407c5832155158e3db87b314ba27b41e1cc0315323602066c0cd00e224641e188f30baa25521e1cb7b1dfe23741e182c9141224a401180210d2e11945b687b70777263c1dd40718fca03340388955126e2dec4b18b5f14d2138401189290ac61edc3d9898f13da1f14825836910b51e968218da48d4f1a9c156479d834a07a23bac32b11211bd636f8a1286af161c1ab85a88c4f18ac542446785a6295c36f898a871b05345be41558c420552177c02308ee4282169c2ef05a600ac08884bb00463ad416287ed0baa3fda177cb2105921a74015811105de058418f852d08ee25b4713804908ce157c34685850b220e3485a8fa100ee0c5c3d244678c4e00ac08886f508ce3ad237ac02b0222359c409879d170a3ada177c02b022214b463c812308ee1bd4313868d05de195c37c877510921bdc1648ee3035a0ab422283190a26289409888010b0e203a424c52d18f21bd417786f90eea048c32b84770d1a0b145a3477598f211dc09180f9193a144c2228be885df0b1463c86f90dea0bbc23b868d0d361dd40d6810a8eeb11dc2968775157e144c7ca8415093e42da3bac0f9026216346d242ef98f211dc3468627024600ac088852d059225b47138ee300921dd407c8a95055a0c6417582ef144a21d4400880f95d23ada3bac4770a263e5421c8dec8deb11dc091852d1c5619442af862104463fb433fc60102620fe44e6801485a70b4c473462792660b4e29c852f022200ac010421f808615fc16980dc8273147c5eb85171c1a04e410f40c3870e298434580c287bb11741ee44db858e112e7d682ae82e701141668a7b02e50b4e3928616841314cc2968ab3123e312c4694171860636f4507408d8ca60234127408b8dbe0b54225817080a305344e64021858a008402888e9011624ec2e7893c840b263c52e86f480a3) (ReplayFast.packedGroup 6 0x25040d38bb1139e2d4c2e9893c847b335c6c48311114508e614d82ad19ae05e46c44037812a227400388d3007e1b0c3608a2b047200dc4a14239832600844a082bb012a20fc3488ad717121fe43fd830317521bf41a4825b04131d8c6dd869e806f064c010894105761a7434887f90ff628cc5d486fd06920d1412d836d04721d2c3b08789060e014c0a2856f154a1152003c021128200dc4a182c3007e23f410490610806165c00388e90572025441f83370df61a444b6892d0fe21fbc3fc87fb10f228344f68ba90dfa0c646b58c690b721e9c06b4037858600fc47e820920c20184003830d0c660f4414d8ba5006e189a104c00711d2008453d8940800f0b0c07980950042250411e81c912760bf44a18a4f0d221fc43f78a0d13da001c244817304121b0c18c8be314b5001e003894285fb08f40e4893b007e23f4186802105fa250211ec2c3007e23f411e8807145e292c4a1826d861a2e6a11ec23d0531001e00386a2847b00fc47e82fb061a1a8c4a1403f8042250411e894304da0ad415c82bb11d2234c33786831aa600fc01089411276172c2eb87f3127a0f3c48746838042250413c805f039224ec2e585d7127a243c4be83ce8cdf00844a0869512760bf62e58069127909e66888a5f0fd509b60108941047a250c04a831f05aa1aec41f826d123e1a443f887ef0ff21fec4b689f30e9e27b45d486fd16e6217c31c898b0cde09e446982c30dce1a0c0c887af00be018420187ab067e0d0c17d82fd05361674445870f1b9224fa19fc31f0dde0cfc39a85ad046632ba3d7c2c31a22297c4f54683868a0d242b782fb05fa0bfc1b6829b0b3a02cc205849084f318e418f8193069215bc13c844f0c5219ea337c0211282025434887ef13da217c5b987fb0dfa25b418f893b0cde064c592834905fa096c1b6874b0bb20a02337c93b012a1aec01089410d221fbc4f6885f131614b418f8b73047a250c46980e70dce19bc1618683127a1b460f287ff139e2844060468385861aec4c586e701ce18e42d98d67005e2d1c49f81ab131119be07380211282394c52b426d847a250c0108941012a0c7c35d84890d221fbc3fc87fb12da27b45d486fd16e6217c5298a2b131619bc49d82090d7600844a087ef13da217c4c5852d16e61fec37e87f917520c7c41f8193069215bc12d866304da172c65c466f8042250441f81c112b63a4c48788d3032627e41a4826d04b6198a11ec02113fa250204ac23d1286292c3f88a0d1436025449d823d1286251452587f1141a00844a088fd065619bc46986830d462d2c17d852d1a12295471a8b9f19ae2fcc57a8bd88d0723f433788d3128a0cac04a893b047a250c52587f1141a00844a083110d1a0e845f986a316960bec2968da117e919be4a2823d1286292c3f88a0d16920e8a2d2c3a10b4a3dc22d7c68b03820e243fb45998b12160c4458fad05861e92268c879036a039c2ab84d087a30c3414f80cb1116285433785ae87470b0c1958a5f14aa2df4156423d847a25121b7c31910f108f636889aa807327cc51a848b09221a0c23480bb0e3a171411e823f0b3d001e07980211282247c41f8a4f0d220c0c18287f113e6283434f86130b6e1c6c003848b200a1242003c0f3149e00844a086910fe2283434f899511d20b34181883f060a184c02a878f0b6e1c6c2ce87f9175227cc1b4836f06d6243c1f58045030e0f440ce800701761ebc26e803907460f621e8ca0d0d3e184c375859907a22b324cac0210bb2250204ac0211282025452b48c1819e3b9204ac09512890c4618880c88f07161c55b43e78f060f9a174c64d0dba0ba436a452180ca26521cfca05073d126e6848e35044e1072188c02112820c444a18a4f0d221fc450688c10d1606c434f86a30c0e0bec57a81c3093616ba188c02112820c4423088c1127e3a1c4a28cd90a421fbc53c452193da293482586c3096624f418c80d517c104e6290813894f31a44010894105720aec47481ef11a5292e5278a4a94af172c49e48c194f224f4010894114ae172c72e88e9118224ea540c14d003529e604a8a79063200844a089450b262a0434887ef13da293434684610622336425886c7072218e45644a81856a07944554a798b262f840f280d505560ad401089410d1a11841888cd919e91eee0be8d42812b29e447e832b0042250404a88110f76250c52786910fde2934496852d1502247c6318b4b01aa32444694a8194f223f41958e5911d200844a0801714f7176449d40178b061a344cb801694f300844a087bb128627f65278ca893f71b7450947bb812a1b4629686d0889729e422540958042250404a81df11d20ae44fe8021128227ec0a488fd141a286c4a14095829223f432989fd1d1a250c49d8a4f0602292c3f88a0d160a1ee449f8607012a1eec220820094f3163473a83af0b9129c603987b894cf03bc26948bb861a01a2043c0c9010e22ea52dc90f004225042e8893c8d4b0b0c5118cd71a9d0fde211838d871a0be2032c2270446019400a83ed07ee1a9252bc021128217742e985d9121e24f44cb893a942f032450b88ba949f00844a08a4f057223a2527ca4f127607240108941056a0aec01f88d2949f0ad434e80211282165c2eb85cb121e24f452783cf1cb2394c0ef8d1702fe26a46fb897f002a0a6c6e788c7062d05ce27181730219)))) (q (q (ReplayFast.packedGroup 6 0xab415981e903ee19ea177c0bf01610b4e2c88fed1d510b464ba818302fe144c7f180b0859f2d2c46e403b92ea2c6c50c803b0b2204c2164c227064e3d5215ec02112be23740158b6116950a9e3298ae682c30084427890512b2046408a8306822311d4254829f06b606a407640f58612086c17b408b9946107c46087951d1e36746e94071861a0a9a011c73109f5008601081610976022c16886e1199a01c407a82bd0046248c4858a1b000e201c52e8d73123a3bfc16940f58df2022e07a808b097600840b086e1211a2cf4038811100460af45688ce681eb022c16782c900420584177811101ea1b844f8807109d61d0c0398afa85df423404542c58056001a045cb7b0dc201c425d82cf05a6119c164802102c2044439f82c51476206c37e8f5b01161df41cb88cd19ca238a167ca47058a0bba164c02102c212ec1678023000e0dc41b986e100e20af449188cf05920c040c9908d171a14cc0884373858a0b3c1b882ef8dc201c45b782bd0042058450d880b1752233c0c984670ad10b3e52386e116f60b3c1b98b3105dd0b3e1b984bb140e0b3c1694373858a2824010816100e21b7c0888467194e008442f816085df12ec088802102c20dc41778007165201c400384bb022200840b084671476206c37e88191752205452e819908d635cc55e8ce511990dc61688dc305a233341b886e1004205840158007097601c415e89231216286c4038a5d1ae6334448e4371822212ec1b880070a661b84010816119ce01c2175c5eb147a17a2169c6e100e20b4c15e8b8f12450b4e3708071171e0b2615e88e50baa242a091c3970a8903d623380f48207069c3d8408b915a239a010c021011611dc081883916ae1422081c2c500422824010808b08ee1a3416481230b12160c2c38b470d363d14081849d0901040e045802108ee1a342c485870262040c255412381161b840388467004211dc346802b0222048c2c7858d02620b4c18c8c9f03610b4e7b4903c82470b24045802108ee1a340918b4705a60c6415581ad0b2a1be464e42d381161b84038802b0222289440081b08593022c01082c9213a37aa164c38f0632008471382c901162824015811102463b8c37c804907722a5451287b30f7e11dc34686f7035a1b8403882d3084e15c427984891a3604c4175858700e62e6c0d9837307da0fd449743ed87da12e21fac947175a25221f6c59f078a2b921b9d007122224547cf83730b3d0ee615480f918663e9a1c7cfff0592022c01084770d1a048c8288aef055a40f4098836117720dc407c410fa07a2df402e814d1069022e045810e86c706ac1c68bf6821f043c07a42398e661672117c47510723cda087c10f022212ec003802104721be4299811100e6125c40987b50d7e3afc117811115d2200440589ed17522fbc4d84239821e008416287ed06c608e430f8d9d071d0d8e010883909761a2c2c98ad920b2135c1fa855b077236741b1803d1dc619441f6845908990d8e50e82cb85d602c211cc0210cba1a344e289dd1c260fdc50e410f8042043c2c2865d038620aa087c0210e8600845c78111000e14cc01086f909760b146bd80c91b4a03544e980f905360c2c6ce8a65071212ac20d810f0d7e1b0c31c83190cf627bc131903c821f205440c8a5d175235640cc402189760b2c63c810f097a169c01082c5134a08e464e88bf13050b2e25d82cb18f2043c25e85a7004236940718fad0b221a341b183590ca22cec66285fd039a187c6cc44bd821e008416284bb14d2137c11c84bd2141043e087808b86561bd4045410f80421b8463c85ad022201c415e800715a2044415e89250fca0af408788cf032615a43d989ed09762bfc49145ad98f200843708071057a04444b487f5124a001c16284bb1246212c57f86ff20ea205449082fb14ba35ec5c38f47134a36947a28ccd1939169e243855e8a8b22646ad44459eda248a010c6e1097601c415e8c790042248441b80070592022c491811115a2111469e86a30d520c142d68521102a206452e8ba90ad2064c4678eff199a1fd47a345218a8a21ca222c8071002202c52e89ed17521b0c2b4831903260ab446780d51ac2114a010c68f1662008436f8310804301c415e8c7915a21aec03882bd088a0b2483a8b8d101e18e40c9884b119e1614662861b199a0082222c2fb0e110f860c6832306890f460b0890486db0e84104431182222582183c3e507c21ff217ec3e509f9095e30185ff088a108a11ec28704ad08e61578b151b49082625588570712169c7e441718b5a1b2a04ac61b0b0a298401fc5fd16f219da01bc593164d008677885fc800f00844a0800711a60aec4f3800711a6064c01089410576025441f89ed006e0c8401f89430d221fc43fc87fb141a2ea437e8171041215a201fc09513da00dc18c8007007e23f451182fd0d7e18e411e80f9063200fc47e8a23111e0c34003823905660b045fb826b03d20c1c66b86d706221a32183ca231a9e2fcc5d8822d0b06148211ec037063200fc47e8a23111e0c3404a800704720b0411e8d4f034e2ec44e78b53107624f45f7893e847b0c3466b8d89062201fc60680ef0d1a08f426986d715d90bf64f68037063200fc47e8a23111e0c3404a80070d7614b44c5823905820bf43528d4f062203446c4823d0d1a2df403f85bd206d0bf6474898b0042) (ReplayFast.packedGroup 6 0x15cc2358497171a201c400873b02b61e7c0c6828d180230640d5c0db07321ba439340cb96ea1a7c403880b14ba28bc5d486910196047e446892e819737e406585cb023e23fa065c2b5128e175c6ac80cb151a244c06a8d5e823f172c6b18c2308de05cc49040bf817e047c02886210c3e302432680e7116e00ac43c82c301961b9c36787ab0c0a33a426988b9139d047e01080f10102047c5ba895e823f008401580070102181c028811f017e302409d869f100e202c406898f145e2ea437e81ab109e252c482895311b60c040c9834703da249c2b4856f08ca17342bc8c1d0a620fac0b8878904f6171a0d5cb2d02f3235c0a0c5cb11a9047e010864d06321b6429680f10c0e0ee432686d90a5a020424b87b502022d2c44d81058b96235a080c0211f5d03ae25384ab09aa360a05fc0bf116d031e010895f120a1da446d40bf80421934604868b0b26164407585f30ce204042ab844d074e03b42d084cd017e02c40a6814f0956297c27840bf8042031c05f84f081d703ac08f80c50161040600a86730bea16442c9868b0c423024040864d066203b47aa82771b52031414f814d01610146604864d00a2302408085930b2217d40928b5482030404082860701e20204326802b000e177c71a832b0eea2d8c296814103561a7c4038a5d145e1a4415a82ad01aa30640bc41ab81e204140408b7482f324bc2e58a8282830cac4f2844705660ab400a81e9056a0b1c60689c10579040630f864d107a05044e18df10db205f408041418c9a17042238e34820b19346048105004200ac003846b00a224d2082cc090c9a0144082410f883a1b3c5fe40519c6a126c028841c820b0084078895f0c0e00ac003869f10021d3430f886709f2044c080cd9d14a903c630e86dd05d2193451c86b5184a344436a84151ad9022e0458e928103193430d85850bfa03c433d85850102098c121830f051103c6015841108720d5c1fe409f804200ac003893508d6219c27b40818c36261a02ec0f1065600ac02e807d01020acc7a4826b03ce0bc417c82a3029a0072040c05d010203c4195802b07ee09ac1378ae31c6a0ad4296809f01ce040443d82ce82030084078805d0056020419583f7013e09bc71a80e70a5a257c85f810111b5027e02e802b01020cac1fb826f06e50176195814105e60bec02e802b013e043c0d7868d04160d8c078810502f218e471a841d1e390416015832b00ba027c1b18ae302820bcc17d82b5021e06bc346810501e206ac628414180560cac02e809f021e069c5be805f02963bea082c10502822952082c32b15de0b1c6c38e350c720ad40158363021e06bc10581a701e20bec08280ef02f20af40d5c073141d05e6010895f12b226ec4a5414186562bbc1638d871c6a00ac1b1810f035e069c0bc81058cb23b4204fd03d03e626ba02ec22506560acc01581ad00ba06ac1c782f902fa38d4335809e80bb008407881ad0c0e0cac15682b5056600ac00386bb207a07a4603811300ba194c50982f10d1a38d433982fb0a5a39a420e855d05860a4c6ce80471bb61984401810509f21eb43a3898f10161a840a041ad86560acc116868d035a07a42c685bb0a9e38d46f8843d04ab35bc33d422d804203c402e81499bf2252c4a980af8b9e23c202ec32b00562f8481e80af00ba08b4178814d029101761958be1005601740a4c01d0f760522078c0f106560acc1328bf71a1209ac603822d00c20174121832b05660c242a9868b0b0e21dc00a865904aa38d2132c32b01e20acc13281ab04d60bb481e426586560be40a680f1056600ac532822506e20994184841d003e2f840d2838f0b6201fc44f84d3099a0f2c1db426581e20534532832b055a0acc0408f4904e609944e782910cf616c420c838d08be0f24267438d8832222422f437186560acc1b8830904e60dce3798e3486e30cac1598589112d0c260f48653185a38d42238e691be1089619582c1055903c6195802b01e20e3417840f181e20cac01581f304de38d437980ed098a2f3a0f9d03d045a01745be40f1865600ac087822501e1043e751838e81e303c471a810f01de298a087c10f01e238d4015832b06c62b8c15a819d01aa07cc34887f1141a1a8c17d8a550cb205e400a41f3804200ac003884f12b224d4433846b18321e7c52e8751092e13e427b86110bca1d6c5ef80a3060d03c6015832b06c62b8c0c0841d01e1043e195802b03e60dcc71a810f071e08940d5841d05662b8c078c2c301e1043e195810f05660c245f8903c8613043c184802112be364c479832b0566079c1b843098656043c1b98e3503e60054223843d07da0bc40a68c2d14ca0c221f6c3731c6a07cc00a843d088e0cac0878c07185a0c22087c32b0056043c015832b01020fdc1358ae306e638d41618d870d1a161c07686f287730b3c4af437383e60cac1b983b907da350481e43ed80562df402e814d17b234221dcc32b1c9e0aca1b9c1f3065600ac1b9838f85e22a0417c437383e609bc53141f3865600ac03f807d03e606040bc83f71c6a408c43f8103035e19ac2d541f386560acc0f98e351cd205f45a241f380420cac159895f03e6153c0eb8be111e60dc62e9895483e7194c03f801f0f76408c19582ad056601f40f4866b058e07cc15e85b106aa22521adc68b0b26164409585f680cb17fc03285fc8613)) (q (ReplayFast.packedGroup 6 0x8464942278042219a112c02111610886010896480f7008403d404d8042013210cc02119810836010898c840b008410c4201804242fa0fcc0211fad07de0108c6083e700847cb41dd80423dba0e9c02109d1024e0108092836f008464741af804223c20d6c021109d068e01084ec82d300844ac414980421b8a09dc02112bd03c6010891681a7008427740cb804224d2057c02109e10226010892680a3008446d404f8042254a01dc021129500e62c58aec806f0084027895f00220c4401b852d0a66001c23e80390c7219444c6812f0a2614341f985f91482317a01cc0210022257c493804f006e0c44299800708fa14fc29e852d109e00e44038801101a263c3ac86fd007624144c6831f060202240898a190a26143402883f314820674031813b015e198c12c864704b600544a98343056a03bc54740af8e6a1bb408e809b09190226010890508fa0b841718687051a0a2c12e848b107601341b5894a80a311f428984830a1a0fcc5208063018a03b4044403b88fa168c6fd8a4100a2144c1f98fd11b3a00ea028c12905a604c201dca1914ee120c16880148073008400883110a66001c296804f12be213c50d86a307a20c0c2d18dfb090a29044a58d3d0ec6096401d801519ee04bc06982d0806f008449380110622339c1e880390d7e1b0c5f386390632273c01b8087015e100c02882fb1f8621e441d800717aa1194087405180420142057c0210d860c64096884f0b3a0c0c028cb8d032621e446d40378042191463489530f6a162c506869f0d46181c01b40398042249c096884f0bbe204c40c8a0d17521a7c3518b6d0ace0c0c20680d70b3600e2027c02112be249c0088311109e177c49a886708c604b467383d1009e001c040830300a2017c20183f30b3a11ec4a98a6d010e2054409870b131e28342b287c4810f227412485c68103118c3518b8d100e20040c9818d131e29744f68549091a12cc64a806584920872028c021109e0c0c7e883190d8622cc40a8819131e2ea43e2857d0ace0f042158170809f118c00883110bbe081444e86c3009e1c1c40087b308f1013e01080110622339c1e882050d860c646c0863917ce14841d4871912961a5c2c2861b0d4600de0328d48802300842ef86bb0056001c04080f10022021c01b880300a2032c427895f1296254c49a8867124e013c5ac812d021e0da405787c481971aec401802b000e05040658b748283210c2e5884681971e4c0658c230a5e2232065cb4b00121ed43f885690ace1a4419e86a3100e200434b898f0e9a1c5c74d84f70efe15f41a88c54809f008435d88030056001c427895f1296254c49a8867124e043c0968b59122e02bc74d836b01961edc3da8a5d141a1d442a086a9009e027a065c021109e159c5b6844f11b60024022879f16e20f5a057c79113e6263c52687b5100e15042b386a902e101460108148806f20e40158007010203c400880870196014432680af006e05040b98d62828300ac003864d01e2020402880870022032c057803703ba14bc5a58140806f00844af893510ce05a446d81af032600dc5c680770582395a0b4c02102e6230448b82fb17fe35ca057c0210056001c0658df9015e252a096c3050ac1043e309849713321ed40b44105983211ac0508a270d121d1c27c40cb8042254c498852f1696235c6fc802112a605cc2804087820a021c065801101e202040158007021e2dd409689471e0e201c5178d63165a268446a412d858204b43f886910b96175c15d8a00825b283454f8a1b0ae61a4c47c41058196193471a82c90839021e010802b01e2257c040894b019600440038105120a286c403898f010e245c4cd8927021f11d42af802b058220e40768ad901620ab414d817b1d11021e010895f021e11d426a855f010e08dc6e882c117260a6a087c021077e241450d880b1752201c4c7880112a615cc427892708ca268446d8579183a122c6a6819316da0dac05c80b707d615bc298878902e2171c359820d051606dc0e981a2820b1934082852d1c690416010864d00a22164078895f1c6a00ac003841d021e089c6a282fb0c02044c35183df0e1a13ea065c0210022014407880810c9a00ac00380cb020a1b64296812d044e0bc430082fb07be351408984fb0e8e202c6fc86a312bd04b601081050c9a020407880110db214b443c8df912be24140d688da820b0cc4065c64d083a1b6406581b500a21934220843b0c0219ec12189708197193420e8e35083a193436c801101e202040da81050196134a082c0510c9a1a2c4e789dd0bfa088421c897081970c640738df9018f008447888db056e031a008c0510c9a032c0088105083a38d2082c64d00a20804096858b020907b611c811a825b008402880cb0022193401b82010b1600ac54d8a8b0b820a0c1d289c31afe33a436c88c9082209544f2817703f207dc41283dd09da03045fc4105825a1702065c051040219342c585ff005622bc3d5806119d22aaa05fc02112be241404f870d143500c620e89cf00621b62028c02b0c42014405f8417115e1eac4df40bf80a2181c0788081005602fc06581af020a2d841674105835e1a7c403878b145e2cb408241af8042257c48288db10ce06b618085fa819700840158007010203c43038051017e302407980cb109e257c4a5890512a624d4433869f0602) (q (ReplayFast.packedGroup 6 0xc442ba81ad0306110c40a881914ba2ea42238101058605dc34683a9076e032c0f28fbd18c5111e2968227075210f63468eb30b1a10f2221c31f10be2dcc44e8a2b0a5a089c321804d07520d343468eb3087b05dc076807a83071a1c299885f063a204a0c0cc7d019504160be81368047165c100808901d2181c01183a307ea1ae408280cd030212ac1738431000e05f40a68f0283030f4402782fb0746107420984a50302109c221818309aa10ee2e680f0830714b4188831f02d2013c6b3881b0dfa1bcc036866901e2138c0288193068e3594521418182ae3b1c4e8817b05260ab2066c31107a20c7c1fa86b907460ed40ab841d082612940c084271d8e27440bd843b09a60ec406641818886060432b855d002a12fc36b8cbc83030c441e8831f07da06040c1843b8196294c40d86fd019e0bec0288b25056a0ab220ec4311e4e001a209cc5915c23d9421343b586220fd435c82fb074612ac1738007029a27441d1822507a20c7c361881b0d1a1bf4729817706120ece02882b516490b9e2098fc8820b0fd45d2406d8b9a013a011c597040203a418885330046041403683210d8e20645d483d101122db402881ed861a1d22036c1050b2e0804044802301d20c440b4860d0c1615d417381690a661afc409875107c601b41e881ad09ee13ec1d98473032207b21d9c16907c614cc35f8e31102611443a887d101e213dc27d85ef08d6044c10580cb059e383417b42e7820a0b9a1afc191031a1f6a173c0e9062214cc0b4860d035a29143eb410581d205a430681050bc60c4432186410a6606b427d87510f6a1f5a082c16901d20c4432186410b2e080401183d10c1a044c0828319144504161888533035a1b0c40c8ba90fad008e0748311020a03a4188831f05aa14cc0b4860d0c1615d40d6874f0ea20d7c01185e705ce0eca011c0e9062214cc0d681690c1618341af87d10ea215d4011435f8ea214cc1af43b389f2058458742e78d0e13d417340238bde13dc10a847100450d7e32086430bc613ec08b81150fb504164098b2881d3165c10086dd01d2387c04440e98b2e0804074810506bd03a6074835f8312032a074c6dd0c0e12bc36980e90de6005421e8676820b05a4306860b0aea12bc113865b0cb2005408282c508d605a40d689f30ea21d6c18e8b2f091633e41e8809d0c7a044c0ce8d42820b196c32c8015058a11ac0b4860d0aea12bc11381ad0f3e1ed4082859b0f8a41c43c8874d09ee33e408981611a860674623830682c30f441458160863b1d4418e83e509ed0ce633b865914160cc60da866c863b1d443ad8cf905161cc205bc0b700510b8e05c8170857b0b0435c8b9b053605640dd81c5139e2f5c33f415d8d5e4172018c607006205740da833103a50a9e0da86651022139a0e9c4790dba0cb44ec828882bb27ec018c0110062284c0da866514a2111c6168073054e09ea018c0110c0e057436682e300620af40e9807314b209ea0e9c2c306661b3419881b5058a2d4c15188bd1d06113422582a903a602a41d78c2c857b1b341718031036a181c15e8c2d08760a8c851897080630cc40da83b3162200c42e442e38d9a1b3c0da868b0b0605dc15e83b306710af603982bc82ef163c2c682c31f5a2a541e7415d8022396414a815d0b0605da14ac8111a0a1b6463a85550029057672c80110c0e0b1418e81e703ca194c36c815d18ba05de039827a82bb14b42e0905b0722279400a82ad02fa05dc15a829505221a34064835f08b20b8c1da815d00e62f943ef431d8d1a3c746a542e3926e04ec53f892884670eac3e08b9c83131b744d58ba10839059e18e811705c60b841a1834504660854343828d0312059c18384fe81071fc404187ee82c711ac3f881630c1e125a1d6c41d01de03b426583ad00290f3e2c1889080d31ea415782ab1bee11dc0bf85830b1a25fc00a906505360c9c1e780690c5e3b5a034c2c1118601e41e78dcf00c618dc18a806884e31b9c138887888f70b045ca42099102082223cc6dd0db511de15289a8832b0b0c0ca446f8b0e1662233c4f30a51117e2798524803713cc00d401d89e6007222cc4f30a4511362798486880313cc200413789e604da220c4f30ab5001e28880068863142c00344278a1a001a098c131000d106628a8006882f146400343fd8a3a001a1fdc503000d04a60948006825f04bc00343f98a0e001a1fbc505000d0fd628b800687df0fbc00343f38a36001a1f6c551000d0f761fc800687a7153400343c187f6001a1dcc3f3000d0ede4ba8006875311f400343a388ee001a0c7c27d031d0e3e30d84c8871b119443a432d8dba0cb2070c9cf01c105060a081ac84130704104402b80560e8a1c2c40b08610dce23289b4805f0b0c01740018e2a000206cc41b01b100a601487a286e3018485b436380521de21aacbfb019509e61618278869716141c2433d8b1a399a187c47510d90c262c1878485df0b0431642e98caa2a6a169c2c11bb10b4623a84b4859f147c68142c9877e0f4a163c635062104d609a80c88547160c51f42839c4605a213dcc51027509de442831084e70d5450f426b81aa3062132c50f000d098e289800684bb134c21d8a9d076d095616382ae846f163c0f3858d046d090e2c3858901d908e60c982bb0ada35941a5423781da0aca116c0d101d5038607082ee8043) (ReplayFast.packedGroup 6 0x1a7402e80c707a20a341458a1b06360b6c026880107ca1d3427e4307837e019400d803b0e86000e01d81c90582000a0b0c1bf02c2006c01d8031009e1d0c1628607054b06bc100847509aa0e1c66e8773105207041ea806108cd08062ea80f082c30b14032805103261a1c00d803b011204cc5b680b30f6a1ef43a886fd208633e427b81af02260adc6de816100ba0cac51141bf858a01940288687003600ec0658227037e02240d1813316da02cc3db898f14ba410c01887c50962011c027836907220e5c1ec80f0837f014411380bf01d322040e0836d0d1902fe0c9813b171a0c040df4065803600ec0b481ad00ca022407482c50b7e089c0e8813b00ba18441e880bf051a0a2c1808561060d03a600d803b00ca022410080e908ea098626c80e71d421a32100c0650112006c01d8607018503a60328089003600ec07481d18cfa1eba0a2cbbf209503a606580f300ca022418881b70d0e05a40d6813b0c22183c096859d010e20045a4874881cb072c42840658036039409d81d10622019401d8169028a03a41b782010f2227b46b386c3009e14cc11dc3a916a50806343860709160da4203868709160da424680b30c0e013c6b3881b0dfa0d0415a8773053a072401741458d0e1a1400d803b02d2100c2068409081e122c3c889f313da1f3c3da85670a660ea45a9804f0042359c5b985ef06320f441058e0d05e103a618880f306de1a1c0d6861902361f643ee877103220cf43ab88151032206c4c78ba90dfa123462381450a7e14f41a283470cc609f415f40e583a2019400d86070d3a0524188803b02d2039402782c310f203a475240e58546160c62e90a31526070c4b580e518790746032801b021200ea0dfc05d07a1060e0c4813a82130b0c23f40658d0e006c01d86070196089c084813b00ca0c440c1898f14ba123424584b301660da406a8773058600c43d24183858a03cc3438169035a1dac3d687b709f213dc2bc80a30bc6179c1f283e303060f440b0828b05b600c411d8341009a1b9402782610eaa074415f4183861a00aa032c109003604ec113803b0c0e019440a885f07a211bc3d786271749019611380cb01e61a1c52e84b30142060c032802c83072974258842b131e122c411834f0709019606586870f6e1ecc52e89ed0a9205b4032408793da1524043411b80aa2922084c227019605a40d6812d10d604241e8869d02d20174161831101d21cac320808682131a145c840658d0e032c1138065096503a6343868520f902a63c18076814f2d4c5e789da80fb1a1c2998a6b0d7d008e09883f9179d006e30381690c1618342cb820101d2008c0c1811b014e122434383d1062218245d2807d0036353c78580b30586368c7fd848d1e8a02a43c889ed1ace294c361804f019614b403d401b856a0f4418684890b2e05a418881ad00b2040c0a7801b05820b0c0e68051069a01840c982a508be0fec1fc81310d1a16341b0804f09a6359c3b780cb102a1c140a281088037053c00d81bf06a70fcc031407d83060f442cb82010c0e05a407480230236029c03e831082070bdc53b810280fb0c34244807d20ba1e444f68d670d86111c027407d8a661b0c40a898f20b9016603e810300b1029e1e8859706320d4c5d2830d05862e0c511814f05320a6c5d88103034e09e403e80a7003a0fca1a9c31909120f442cb834d861a2e0c5118cd705360a7c1608bb0833f1a94249411b8236013c0cf81d58b9e06ba0cfc023033e118c065811b009e075410bc9a108750756011819f08c6032c08d85970402060c1e88607061a0af20cfc0e90622046c0278183004605a430685750e7620546b3831102d2013c0108c310a7a14fc29c85750eb61f2439d87d302d60c8433186170e8a1dec0ea8217033e002c51885cd07390756331875f0aea26cc575800b06a628c42e781d482d714cc2328c308237060c011816901d20d34232857513ea119418885330c1a182c2ba81ad091a1cec3d68cf9027a171439c84650e761eb440a84f719f2178c04d811b02d61b221a6c02302d203a4188860d0c1615d40d6834d0196089c231873b0f6e20546df8c470887152c35f434d8b2e08040c183d10046122430380f587522e94759868d07fa0fcc2c6806302620dc407a80c112fe0aa403d433d913a1c3c3604183804605a4074860d0c160cf4188853d0a7e14cc0c181690aea06b418f834d009e00846b3881510261cec2c0874f0fa211a42218213089b0854026444385be2bac17f89a6869b0c442998489088d0cf60b4860b0c1a165c074802303060b542ba834d08861134123ce591ca6077c76480ef048e423c19e80ec889b0c4418f82d5089a219402842a987da0f4c00a413388ca04cc5b641e783ca273c0f382a9179a01ea226c2c310f209c437380e7179a1b42221c3110196118c60f434d82d2183407480230c16060c02782d5062230c45f7846108c620640658ba90899060e0b4844300530c44010828b05aa0a3434381690aea06b45b98183102a20644c78a5d17521164296822707521a340148181189221e426984dd1d922bb2014c0510aee013c2cb81ad0b3a00a4359848f0b9e0d3405981af118a165222cc311063e013c16a844b07521136080887904e20cd45e685cd0f8e03c2225c1ad019622cc62383990ff9060606a80e70301110e145828d0912))))) (q (q (q (ReplayFast.packedGroup 6 0x32c11381f720e211b43db87a1155a0e5c1cd83848007010c18882c5011211940b48053009e15ec005801b035a1a7430780030196089c838846d017e04b44248ad50155000e0b4860f0c221a740218311058a02242328053003600ec0d6860700ba0f4450d88071016263c5d48003018e046c028819316da12342b7853105c5046e1618d7b005d000e01d82d308de000a063c089035e12bc34e82c508ca01741e88a1b100e202c406898f0e5a2ea437e848b0af20da43b9802f00a2087c4fc842d16d901d6153829480a7010c01883108087006c01d860700a6010c0e18c5c8087006c005816900860224029803b0b06181c2d4836900ea278c06584630f8a031c3c840e5838609f206ec30d174a040c313814f08bd031e4f687130bc21afa035c9e316a61f042638be080ab0aa421340538086022435d800b003600ec0b481ad0c0e013c010806b018e014c03880dd02760524308860f00aa0964142868101ca113c17d90750d4614f4405835f17550156044802102d2013c038803b018e037409d805502360bec56d83191bca40f466b904280ab015401d411b9b3600ea072c43f0cf209d413782f081bb0ea42bd80c300aa037429682a917de0a1440987d101ca046c1fe83f30d5e018c0e3821b0479046e35c80071c1a0f7c20885ef0cf6082c13a82f881cb0fec09886b90b0e264470640dd80aa037409481310b0e0d5c2d48553083e10c206ec42704c60ff41f9835707fe411c0318439050e07ea029c3d1003600ec005804300d6031c0f58169009e15ec01086bb011206b45b9831f102a204c40d85810e761d3c37e820d0d3a2d7423482df05c2084c11a82150dd61adc3a587d90e6e0a0430c834700a6063408e40c782d2013c0b5808880d7013c021808902d2002c00d803b00d60f44038816b07521a344d685870486276c09880c7084e0f4c15481f91cf1031e1d489ad0d1a161c098824301620a4c011c3a90d1a26b40118a7710fe0aa47c88263074e1ca2061ce0b0d6a0fcc70640718196089c7bd406b82d2002c02180890042006c01d8b7300d62064032840d17520b0c4fc805080d706bc01d81ad00ca0b0c0288b73063e206c37e834e80cb013c2bd806b102a2bfc5f7822707520192035c1f70e761184032c9ad014d01562c48bc28087006c0b4800b00860154035804f00ca20645d488130e9e20543e58a5d00a204ec01d8607036e01c41e880c301e2031c35c8e0d071203740658145072e17542308a31035e39cc0e7825481bb11d462240c781e20fd409c8d73019209840654071827600ec0e0831f027600ec0d686070d720bec16f80c3042608d407884c108a21f5a035c01b002e00ea02ac0430276006c01d800b02d2181c03881c107a2015402788411f91015601d8099063e064c3b78d6705fe206402a8ba91b7501560d68055047e046a02ac31f007606b404c811b164a08d465d4043803600ec303804300aa0142032c1b717dd015606180f10d761a740a4806b00ca06bc2ea804e80871aec34e814902d2183c308801b007606b4303819300ca013c010809900860bec182820d00aa1e3c06385d5060e06ba063c16901e20fac1c38a61191a1ecc3b98587020627b457f813081330adc3a181ae80871aec34e814900ca013c0c980430edd01964cb82a301c9010e0d68743035e0c8c19086a310162ea4021400b803605a40328051018e0c440c181af0016064c343803b035a026418f832106460f44038819f0276184419e80430f6a28343518763060a110a021c193067a15bc2b48c69085e14e43b186170086201c392872d01b90cf64098819141a2ea43b185688133122415b81930d0e00ec0d6835307a201c40cf813b0c221c0c18285b70b3a015438d833d0f1e205440c872d1752026402183ea86a70adc0c9803b035a32d409d888106a6206440d8ba90dfa36ec1a743539ace2d4c027434f856e064c6de8cab068a0bfc08d40e598ba2104072434187461a320cfc60708061034204860f0276383435c83f50a6615ac66584f68017006c01d806501120144303819f0386002c2c185a906d21a1c03a80b884fb0edc5a940b994de122a03ac9e3044d002e032808900a2060c0d782b7018e0c440c98687003605a40d6804f00161dbc6b3823f102a204c40c881b131e28345d486fd1b760d2413e80750aee046a03ac76316d9002e06383110042013c00d803b033e072c0e180650112060c0d7805103261a1c0b481ad0c0e0c6418f83d100ea04ec0a4834100160da402180f112d616a4227845d0b0e27fc6ce8131020501d65d28a230226053c03e835280170c7c15b81930d0e183c1a080750172027443580ab0e221ddc00585d506e9067e00d803b00ca060c063868702d2181c62e804f01120c440d686070b620da41a0813b033e2dac6b3419f86220c6418f819f07a10d06308860f069d060e06383110d0e006c01d8169035a181c0c186110c1e0d0404482a30392013c2d88369069f122c3c889f3131e27b43da880718d21db46b3434180361d0c01d4307839228fc2d285b08307006c01d86070276060c0e4888103822e6c2938e4b1a2109b61fe8352837f04c405841838112006c09d80c706221a1c01d860705460724010826d07a20eec5b9416180e20c3414d829919ae040a063c307058a05842988535037e019434381690306) (ReplayFast.packedGroup 6 0x3ac17d830d0d5e025c02c8e871a2210dc357806d00a20b3c065830d07a20bec188831f1e52294a036c0cf011d016674383d106220c7c02c80cb044e294c40a881b14ba1bf45928051160e0b0c0368461019212cc0d28fbc80db03c401d899300d90166188847500b220e456c84ab00a2337c59282251fb503ae00f861d01d21ae401d8bd7026a3fc44c981af0127173c027401f803e2f5c189874900a2064c7f881af038200ec0b483f51d0e0c4429980cd077e024c065846b0e5e15a406387b70f660f941f18a5d13da300c57f8249073d024e00f83f517ae0c4c0e0803b0e923fc40d780511d0e0334075809301fd03ae188853302d2013c6438afe819b176c07840979a22220431983890b5e22a4255401f803e2c1c06781ed05861d240e8897304a23444065808f01e200ec1e88e870c5e0c4403683b5021603547298096803f014400c8e870622033400f82fb061a34441e882cf063e2c9461a80ca803f03a4743831100a2064c35c863112fa18bc068829f05360b040e68bb1003e03ac06582270ac60f445b4835d0ce2108c17b8b8302520c642008441133e1512075c47501d503360b48e87062201440c9801901f20bec1868d1107a218bc18f8b250ede1d9c02789ed1652033207cc0e901f2034c35c897d01a2043611084a706b2360a07cc0e908ea1ae4318897d01a208b414f829b003e197a07bc3b9083903be41c8ad9053d024e26a89e10dae044202cc4751d2100667438018803b0aec466401981de007407c80f7059e012415a80191f72081c28f805f00b21a341b680930c5e383c08688c509560df40768a8701623c2409b410d852e07fc140807706ca109433a881c81f300640778fb9003a017c4be882081ef0ad400c80ef1f72007428f820701ee03e40918743077e017c0cd84890219048e5f18a950dae11da086cfb903d60aec46a85cb159d042e18f885281f3147c02480d305de285a07bc26701a6129a077c01d0a3e0ad458380cf0e9203bc10381bb09560df47d680b102a6041c0fa84da81df007428f80cf011e006433e812681b70ae447a408f8706224a00ec019056a34443a4829b0532034403181c51f71006607c82b50032035400e8b070e92094404780979b520aba047c01d019e1d24583825117ae25cc06583151a2207b407980f90032035415a81eb021a081c0dd82bf09561d4c1be8721012e02c406d815f026e0b14047401d856a014415b81af01de0074688806301a20a6a00ec2b500a20adc0d7820701de2f5c07b829b04ce129c18683d1003a0b140a580d281ef017c07b805112fa0adc0d780ef17ae1ae207bc051056e06bc0778bd701f2006406a82b50fe603dc2508a97142d03de02882b7035e03bc5eb82b5040e0c3407c801901aa394c02780f702160ab415781db03ae01dc41c836106ca05a420e8425089e27fc18881b5112a115c0f9410b856a014415b81af040e1a3200ec2b7035e03e401d8311063e042c065801d0125042e18880f101f2006406a82b7035e394c0278123011d03e60e88051056e06bc82181c91b360e84068887d1a21006607c8019035e0adc0288b07019e1d2427182511a222f5c34c4019856a03e4743831101de2f5c086820704ce034403182cf0196042c03b801907de22d2133c29b1e7612aa07cce8701f1081e23a80c903de042e0eb810a81f300ec15a80f9019611d400e868d012606bc1848b47056e039c028409387ea11d415a8e8f009201641868d11012612ac4628cdf06fa03b421882af03b60aa2049c297083a07fc1f7807680b30ad44d1829a803b11d407882b502960344067805100920adc0d780ef17ae024c1868821105a0a643cb823d1a16016400e40ef86263fc2049c14b019e014415b81af056a0a14077809305560cd41338206850b394c03640938b9a024a0ffc1d703fe2bba140c4a106fa285c54381d703ff0abc0ff817f04ce0cd20a5c475056a0a7414d8251061a344418a8bd712e6129c255805106fa0adc0d788c5150e03b424a8137016103e618882b5011e0066257876510a60c6418f83d1061a07b41798b8305360a6407c814b1762006472987970041023e25782b50502033c02882b7035e033c1d183f501a607cc66f841d000e3fcc0478ba485030e8c1fa80f100760ad414d84ab061a344421083b500d909f606a8d5884eb1a1c16d84f882730c7c3648139102608443e88f6284df0f74218426181e2176c01d42558d8a132a11ece1500ed08d62c985910f19087e1dc8602843704a410988710261084e1e085910bf908362fe83b900c507e635f8b390acd073e1548430838f160c549419f877210c20c6c129000d060e2308465086105be0e482c1104d05ae0988426829f160c32b8a59185a2c4c0b78ee9075e38fa09cc465063e1b24409875106e60c7208ec2c320c103861d4868c8157007c2c683b1139e0d9a029c5831141010e1ed84491a1d006e1b48406801705a4029804f0af6010c18882c50016006c01d860700063a1c09d80ab0196089c23587130d12200439e874714361a8c6b984f907a20bec078811302063232055c0430622006c00180530c0e02aa063c4f7199615a205fcca3070211d426c8ca31b4e107c2338f0b029e070c07040ab858a00ec3a182a5009d000e0b48053009e15ec0218311058a002c00d8003027606240448465009e)) (q (ReplayFast.packedGroup 6 0x205440c8463051e100c31783f3131e297439d8ba9174a333c0508c4711fe0e6414583630d66215424741538002235c4d08279008a24c431783f308ba0bbc5d286b9076e3c8c39f88b3102a0e4452e83d7088a2b0c08280d5083a054c5fc410b832204dc3f789ed021625245f789468217042c3f789ed026e064439f81650d85042e3f789ed026e06440008b350f261cfc085895120f61fe45d48a4d0fe227cc499906f08c614dc7bf8c1d113a1d6c21780a10ada064c10e410b8ff22ea43f789ed0fe21b0c18c810b13da1afc3208bef113a092452689f3126211142318186832306440f98b2d0d22235415a81770d1a1ea41db41f3826e064400087ef13da217c361814b11fd06460c88b2d0bae1a4415a87a9076e1a340bb8fb9039a23320e8c3a9087a1a3411b82a8832304dc3f789ed10be000436183191cb204d42ec88e0830f1d6c60e80a1043a175c0c9842f0ad9052e18c8135861a04d209bc53303a206441d48001026e061c0f687ef13da2dcc360814b11fd07b659688d51bf226846f1418783a200042968191075204dc0c38319063e042c0f5c5cb1201061e36085cb102a28bc59685d711ae31fc48941378a7e14b475f86bd0d1a3b3431d86430e1e061c15d82b911ae3df407384c3026e134a0c3c74b0d221fec37e8df91bc617644d08f75030d07460c881c18a5a0ea4000843c832314e4499892f0322172c75a41918a7224bc0e08f4f03a22dcc40a8a2f0bae1a440c88ff7056a07320e8c5390c72074415d8dff077a23420e8c53f0e1e1d2c321831f0a721a443f787fb13da1bf42eb85d91fee26140c38193027e23420e6c1df00d107060008539125e073434881c10fde27b43608319144604a41a68ff902ee0fe434641cd917637fa0e0c6bd0d221fbc4f685d91176261207ac3a91d6603d4186897d0252342a0d4ce0f147209b20cfc3f3033d069667c886310e5030e70580c307fa28520cec0870b3904e60b4857b001606b409c41979ace24c20c8c355125d063e1d587c113c5001682181c91b36055c3568a150009061e1a48db1068904464bb811100c23f220b5c9e916e50596000814b8632042a09bc3610b2904d65c18e59069a2ec44ef412388ca3072088c977041904361db868c821721e41a64107876e05aa046c9fb100a06d422d808c81ef3a8c15940e983222a32037c06f0c91025e2c883f10bf901fe1dc800700db086c09786508097055c0a680338956337c003401f820a12aa000ce870001006615682af066636a40cb81f5020d00060198d110a3e007c0008e9300da033c189830d05f6006416186910fde1fec4f68a4d0dfa012c03f80f714060d1448d8939030e35cc6ac895701aa230c7ee404b8032007c0198d110a3e025c000806d1d261a443f78a4d13da0b0c186804b01d203de18c808f01ee24e442f88fa81ef30ac6ac40e98fde27b4501810c809700041618b070066344428f801f1d2601b40678315061a0e8c255862f05ce0414218815313a21bcc5e68107056207d4025407f8c4a147c1d183b90862001c379817d0ca208aa000ce8700fe00cc6888001059e0efc28f809708060c3417d801f00321a443f887ef0ff21fec07b875113da29345d486fd021604442ef80e9121224e418d8a2d08d6023c0c98bd312de15b2088c9ed059e04444a78909127225742ba846b116a023c38983df05b613fa088cdab0c721af4317823880ff00cc6888001059e0e0c28f8097061a0bec00f8019074612ac20e83b907de01dc75986910fde01fc4f680d301f3253c2e58a2881a70c7c7a7873e80ff1fbc3fd89ed0dfa0d1482280d300733c4c39f40018066000403f80390032007c34887f9146600943fd86fd0fde27b4517830d05f603e4088891b003e00cc688851f012e175c4a74111863201647ac8f1f063e39644658af3031e229201cc475062a0c342af883915b21a340768039016103e63f787fb13da1bf41a28a0301a501fe019830d1a22006400f851f012e1a4420182fb00fe03e4086c94f0bae246a07ccf590bae3c9203fc7f10fde1fe43fd874f13da28cc37e802506860d1403f80d38326237a03fc1650326064419f88ca800300cc688851f08060c3417d801f0032034c50b819d00fe1a4407c85df0fde29344f687f10ea203dc085800101d336ac18f80e9086a300c47d40f98fde29344f6819d01ee042c07c80019212246c49c831b0a5e35c46ac8393072a000207cc3191b5603e418f86bd17c209ac47d40f78fde1fec4f686fd163a042a03fc51f074601fc07b84a6821723444658aa911bd03a61918321063e198c47d875f0eb901fe1d1807f094d00ce743874902162f5c1fa803301d2007c00c8ff11bbe3c1444286910fde1fe44f68ba9140636ac35e81f8821700cc074801f0d720d74318829f05360b041298da90352170c6fc4105800e31642134033803e00cc07480d1020a0b3c0318ff11bf21b5c07f41058066007c00c80e913460fd45eb84a3093e3fc402388850d221fbc3fc8a4d175204145448c02820b023c0cc40f98e7e3d44501407f8746107420984a48073041409b84d300fe00e2019c033003e07045eb8ff1024d03ae36b868c811f14bc299893880b314cc39f40338d7200cc23a884500b100ce35c80eb0e9200cc04740eb94420822047c0d30219016623a80330955007e00c801f086e) (q (ReplayFast.packedGroup 6 0x164033868700ca0b0c080406780b2263c04e804f063e022439d828d05ae1f8c22583a9015e0aa44d682710766029a02cc52d015e089a01ac01b02d20c440008003011200a42cb8035009e0084061857b0196089c8258463102a204c0a28a6d131e1f442f489c90f8900d611d80aa803700d401486290002006c49580590d222cb406d89bd11bd016623287f113e6123424580b306d2101c4ab90431665006e0338035005218a4000807100361a442cb82b900b20a0c4de88ee80b314cc0d2401b88ca1fc43f789f313da122c00d805880e323e45948815145e1a44596886080cf019c03880f480cf0b5401a80290c52165c052846500e2019c4a880ad102a263c24585d306d2243447740ad8a66280c29085470e6a02b43da87f10ad20cec34840ad88ca27cc0a940678a6611940c885330d7e09243208547030e198c3488e2d0e6a1fc42708066814b00a400080711246174c2e888e5110e242a038c035005218a400087990b06037201cc46516d6280a01ac029006a257401c807101723cb2038c815145e1a4406982b911dd00e601480390476030a01cc03512ba00a431489330a722e941f98b4b023a236201ac0ad0ae2038405b80ad0af615c4052802900e2255c4808039102a28bc34880350c4501c62b880710f3102de056857101c202b42bd80290156255c01480b7015718a40558798815b02b401480e512ae03dc59980d3835218a451f8d9b2086243434586af01a503de05680e501eb255c014879b1665039604e8028815b02e405640c3875226b43468587048604c4061810705520c9c73c40c381861abc01140b9805208ec1d4862900021a342378243017202bc29682a90e7e20545178691056a3ee40ed82ae815f0ea4346824308de26b431484d3099a02bc00283cb014e16c414881cb04da1ae205cc30d00462e92056c029014a027405b8629000200e440a8a2f165a1a4415a82b91af60edc05c80ad08c633b4468846f147d02b615a8a5d131e06a4314873b02ba1ae40728fb9015a371c55e40e58c52410c48680d38826107205cceb50ba23fdc00285391bfd00e60698038816f0294014862900021e6c5d283fd07e6047403181611f72072c3488d4f0d4a1fc43f780b3063227cc4f68b2f032d02ae20385830d1a0edc0f28e11034e1f042e1814f17b603da052c001125600a404e884b1246029435f8815145e2cb42e982f4814b14b429c891d07521a342378243099a02bc00285d311c90276072879880e3070c0864029814a00040448029062205a401d8219000601c404e40a3811211940c9813316da02e406380b30f6a0da410283df0ea202ac1d58cf90f82044c4e78bae813b11942998169035a013c0108aff1862173403e8815102620641c680a3131e1f445d48c1d091615647b185790ace0dac0b881a1041e0132038c001011211941888533007604dc40a881310320e344c7873b0ea22ea460e899b091a13dc5b6809c805302940008169007603d4027831100520224343807108c2050c13882a9016d050e052831102d20004001821901ea0084027808900521a1c038814310261f442f483df10322ea40d4805116da013c01d852d03061abc35582bd03a902de62484dd087500a600080a5062202240018169043200ec07a804f004202841d481a902862054409898f0e761f442f483df00520144161827102ba073a014c0a5062205a40008003043203d401080890076013c050814310261f442f483df102a1cec7b181a10416263c60e83a90aee02dc21883d302960f44108802882970c3421140b787fa0fcc245848d00c608c405b414386222dcc360816507a102860d680cb044e01c4147904b14da028440a8813131e29743e88c1d199e3d8c2f4839903420f9a07ac0a50002022407a846301960ea401d843d03a23acc34683d307da1634048865701da27dc0d78e8b019903d60528001000605a410c814b02860ea4188803b011206b409b80f51d66205440988171032206c1e8898f0e761f445d486fd183a311c346843d03a204fc2c682a903ce01440768259055e27dc15a81af164a06e42ed82d7031619042f5414381960c4401d8001011204dc40a8a5d18fa333c06a83911ca606bc2ed80f10f820edc34681770346050a0a5c0a50382089a09fcc6f176a03c42ed81ae826f217c361814b07a1042e13882a8814b042c0528135929e172c4ab40a58216029413b410b826a042c09b8001027e24844a48691034b11940c38191902a204c40c898f0ea22ea424584f70ace0d441f183c5070904fe09a813f03ba172c34885d712a20ad40e68914827f04d40008137021604fc59684650aea1a442eb8187102a204c40c838d131e1cec3a88ba9091a048c27b809d8ace02741f1845501761c7c3c7418788ca1afc361854710be190419d88730ad21cd43db87b5131e054e3a8848d09c233e209fc5d90f26239459685d7119e04fc4854135821604dc3f789ed0d7e1fc43a889f30002151c42f8135124225242328641034a123209ac7ef13da042c2a38137000204d449284650b961c1a09ac7ef13da092435f87f10ea217c43208789026a0dcc3fc8ba90fe227cc4cd8fd8826b1fbc4f68bef10be1b0c18c8001124604d447c410b83222cd409b80010f26042c5968691056a37e41648de302a6172c421894903da23545f7892f04f2) (ReplayFast.packedGroup 6 0x1a7a063c4750d1a26b42c3824300ee06fa061c41700c502fe20b841900c502ee09580b0807f181c00584e50c96162c01f4001800202fa01bc001006d0176000805c817300046e940b780023892057c0011dcd02b60008f208157000476b40a5800209ea04ec0010291026e000813a811b000446e4085800224a2041c00112a90206000896280ff000448c407d800224da03cc0010a5501c6000831680df00044a6406d800223ca033c001120d019620c861f00fd018656580110361017e30380730b16192c0f840598fde11ac2a1885d0e0d01062a3870f1f8217c201cc3a9027d00d600083110276089c04080ca805f04a4604806c805710c41e08106801f14e453f869107221fbc59b85c0801b09c43ce86e6800b0ea41548004800f11d4075400584de109c097801480071194605400180060624015800d000e000404480cb044e000c00286dd13562e843148a39001e00ba006c00d005500168218005003602cc0788151009d00ae003803b0056013c0ea80070002022401d80cb044e00ac0278b5901e20b0400182c500021b744d58e0f02b2117c4be845d0cee19640da86a68057001c0018479035e098436e808c800f000c0c4800680530b040e480850dce209a003c0290056001a017c773051207a4196832f1205001e00180070d220ad46bd802f1f7236943d78633008100be8218d9b000a37640ab868b12fa1b74426890c8057000400182c50d76200c01580070fe227cc24680b320861fe45d48579005e1b744d58ba10c5228e4296828903320cb4197866d002900be3fc8ba90fde29342978d5901d2090464a8722805700a400380011246174c2e888e5000a242a014c007001b18a4006401b858201e2003c0030022000c162800113561b740c4852d1c1e001c5a588d505861ac40ac845f08360ce2006c0030dba2e844fd81d30369001e00186dd000e175c48a808d1d99001e003800d00061b7470780010d76062440189ab0a5a0b1400d8029165a1a442e582b502b225f422f841b01b219dc23c865914160cc446b40298aea1fc43f787fb13e61d443ad815b0dfa048c4ea848b091a13e427b8275051a0c741b5813d022e0b641f186e50dd2183404186630e3a096c05d82bb0685006e00186dd0bae23dc04681ea801b000400185d90b96239423c8922800f000c000830d065600ac1a640038006001c00d834a800f003401d8007000200340448465062214cc00185df00360f4459484c1102a204c40c838d131e1d445d4848d0916307467c84f716da0dac04d842907d202ec38f87868037001c000800d011211941888533061a05d43c887b3091a2db4059901100a10036001800d0036036c41988c30269006e0038001001a24ac23280030c3a1a443f889f309160da400d85850b51006e01a800d801a0ae400380030bbe000400d84650a6600a418f8b29098200e4409840b078a1d4427b835108520fa44bd8454805314cc2328029102a204c40c898f0ea22ea43f1848d091613dc67c85790ace0d443c084e0805314cc23285471406092435f80ad067601bc21980c68037239441988c30f25003600380030bbe000434887ef13da151c00d84650019006e3f789ed0fe21d442998a0316520c6447c8a2302262d2c4e58453119d00362998707165202b2003c003000e006c1a54007805e000c00d83d100760c4430e80010052013c2b98059056a0184033805f08060fcc1dc800d0752067c00382a913a23bdc156400d863e1b0c40c8ba9102a013c04481ad019607dc23188b314ea29b4146828b073200343c78455105e15b40c9807080c3089c03083a91a223f24346855f07fa16440318ff113b50166017803b000600a402785730622006c1e8831f0c3a000403286c310361bf403383f30d720bec59283e100a2016408580718d86205452e804f011206b406581f708c622cc259828d051606aa033c02f0622000c014801b07a20c7c36188191752205452e8001011218746888fc907fa2db403180511fe206041618b47053221bc1e08f4280cb00a4027861d00c234447e483fd00c63fc40ea40618a5a089c1d4819e805f00bc01ac003058e253a017c003003600bc792801b063e00a40f5402f805e16cc001801b0c3a00d415c82bb0b9623ac46a827900c20fcc1dc80591bc6078c022822b05de19441db817d000d00d62d9801b0c3a1a443f789ed00ca217c5b98a530a5a18e401a821307fa0fcc03185cb125e0ea42af80ed04ba3b3c6fc40658b9623fa017c003003618740008029120200bc15a82b9057623b446b827900b214b43618de3102a26840f18a5d088a2f34615405987720fcc30e803504ca19440bd866c805f177c34887ef0ff627b437e885f16e628ac192852d1d6a18e403780350752096c1f9855f0692064c46b8279005d00d67e4805f033e1a2c08840298c3a192c2c585fd0772264c1fb8fc880371874036801b07e60ee403f87e1076d006e4e68e0d133a0bcc17b83b70652088c00a806307ba0ff40c64003803600040018029006a022423283110a6605a402c804f004215ec57f8139186201f440983d102261f4418681d90bd5016604484650c521e642c1840701ba0da41e8848b15f21e4201ac01b0002000c014803506220f4418f81690112034c04e804f004215ec6b388151026206440d87d117521bf42f582150422)))) (q (q (ReplayFast.packedGroup 6 0x331413985c0808b1a8c34f80e915b9008e1d480e1135a161c121813101620314532802f014e0a4c0118a7700a900be443890d156a0412002c61b0b0a34ac419802f008a00141548263082a367205cc1c9060e220c53280d11df502a605484aa803f0e8c3468eb30dae1634098801e8157003c05580b8806704bc6fb8b2b1eee0e94098400788ea0d040038eb30b1a04c401940b9874601940178d9d05ee2ec4077402b87460b040258ff1053608d401580d1047a3034031837d10d2157205bc00f015b11d4160804b0d1a08bc2c88235055a2b6416540ab8746003c0018fdf00ca00bc6ce806305e6034420b90548153106420b87df1df500ce1b880bf074600ca045c17703de1a32001c00f000601f6008805c808b0ea404e8585005e34ac0f88257055217e413140038006003c4de804501b2160c094813b0c56047200ec01d076e20ea038c8e50ba6248a022c003001e11bc5f2811c8007000c0228126803305dc00c40458006003c1618df9079e006607583290cd9002619b88e68007011403e801902e60efc079807113421e4c0a08009023e1e7c40981350006280c6d5854302da2c2412f80ad0ccd006600c804580de0114038c2cd00e10076017801c8033006403ec2cd1bc601c65f181df02ee22aa025c1bb10b50076114899d0b26367430f821e80332684034811f066e03e2007c00f056a012c00c8fb9003a07248218d9b016e055c038824d021602a48218d9b02ae368c05581c9016e243407b838a803b003c00c808b00fa175c00e407d801e00640258fb91062172c03c4031840e25e40da8aef1c9a0eb41564019801e02e415a804b003211fc6ff807d058a032406c80310ca61a7c6168807072229746b840c9801e02e400c846f00fa012c15a8be51af6428c07d82fb0d46201c52e8091001e02e415a804b003211fc6ff82c504fa369205cc019001e0ad43a040198032049c007801900960ad46fc83cf012303ac1748333136d006600c804b017a378a00cc04b1062006408940458b96020a00cc045001e0ad485a82ef009620c400881e302e60b145e38807131e1e4c6a680b3012201c403182a10032038c1bb8fac8123012c26882c502e6000c0088bc7100e263c418879309160da452e804503c6065400a845b07ae0e446b8811e8097024400782b5009602e403e8dff066e036a05cc06903be39647298ec9115605fc5dd817719590246025800f056a091c7dc8c3b04e21b9c7648bcd03ca273c0738a110121022e15d88d480f30aec46b404b801e012c03c807d857201b203cc00f0096036c03c83371bfd01e60078fb9023637e2025c00f0096020c15d808d0b9626f4037404b813a003c15a804b00f201f405c4079801e1d0c6f1817300e5012e04e800f056a012c03c807d9bb2366c821846f02de02ac0ab81db00e20a1c0724079801e378c4d080728097012c007808b0576237c10188ca8097003c15a804b00fa02e46ec868b00f102e60918807100229744f681351e1e3af4056c5cb0b6a413a03ec04b001e01f403983a900f320cc03c407d87522684138887901ce0aa419a84d302f61ca4131404b801e1d0c0258073857605e2025c00f056a081c0b98749160e02ac05c81c50096018a033c45b0c9e19ea007c00f00e602b403e80c900ce1a443f78a4d0b060b143298b710b8102b60338075001f0324007807300fe019c00d80858bba01b2007c067019201cc04080ad001e375c0c7807c801f01cc06480670102265c042858301d6003c07fc3ab07520fb453340c980e601bc06485d700fd0326039806700d20292039c6910fe2283434f806700e6181c203836900ce01cc06485830d1a118407f413b813a28dc42840c980e6019c094884100c603440648acb0d420bec09bcaf513ad032603380730c0e31740e189d6818323d42ee891a80b3016448e4073818201cc0648b8111ee175c47f40c1819204dc093409190f21b9c0f2809101823c2209cc3a3132504de46180668253160c85140ff8d221fc44f98a0d09163fa2034c1df058201a2064c067019200c437d40c9813a019c06480ff0d221fc43f789f3141a27b434f860702522f1c2c1801b080e428c1b4896b1d620f241348f0e8253162c32588c3162619e440f828881ff027403383ab09ca1f044e786910fe228345e3869f0b06259c303824b04a9032604e8067132e1a443f88a0d178e162c32588c3115e2aac58981e5074a093c0648077079a0f2425440dd9cca03fa02bc387019e138c66a84ad0192126402b8af480cf0374041813701ba020c0338139025203dc2e8807e827326f409440f783921d0c8218d9b05822bdc0558157055a018c0da82870cb2116c0fd40298e8600a2057c8d901ee2342033c0dd00ce04a40408083026e20cc057816a826f174c03640dd995204a45bb80dc80f307246cd9043137a02dc2d880ab02ae335c03c810482670ea441d412b861e0e8416840d981b2244c2ee88ec8253044c34887f1141a048e7f585cb1e0d044e04185cb00dd00360068b0682230b0423a88390d1a157c56c823501da11ec058814d00e1043623a883a8217075c0de4107842a0b9427a85ec81ef14bc0b140f5878601f2075c6571c85004e194801281d3103c18180d681cb29942a98585087d037648085d311c103662e985d111c500d601a8088801f003c03e40d390d6) (ReplayFast.packedGroup 6 0x2c0b482c5009e00342cb80010196089c23584970f3e1ed46b980f10026015c044869f13322ab429b880707ca263c1c287c48027000c11381008003000c00480050022002c162804f02d2000434f88090faa156440686fd10162ea4400874d0eb20224232800d0af60174014810907a206bc0288301056e15fc3f481930af21c0c13f80128003000c002800d058a000402880030012003c0c9800d01320014162804f002205a42bd800b00ba1d0c1e881af0f720c044048801101a1f543ac874d0dfa1564655857f0fd2059c30b827f00261a1c08386f08027003c0018013002a0f943e68115028e0b9405a844c802b13f416e85ec8027000c146828b05b60bf4026400d800600240028011009e00ec00680890b9a03c40b4857b00ba0f4400984d10196089c5c840138006002400780050022002c027803b001a02242e682c508ca05a434f88090faa15644058ba9100e263c2bd8051032615dc60e857907d60bac3c4863f0b8d0036004800f00060014008800b058a013c0b4869f10121f542ac88010e9a00ec2bd805d07a200340658227013e11ac4e5870107ca056c08b81190c7e0132006c003009e00ec0ea8003000a00ec027843b058213540184005800600240068005062200dc009400d8012000c0028311001a004e005802113710036001800d000a013c00980cb00060c442a185850c362984078801b1ae618e44c04013821a0032002c0030622013c0028023004a00540b4800b004215ec0018311006a0bec00940258006008c006804f017206bc100838700960182011c009000600141e88301006a000c18883d100462dcc4098a0d14360022011c0030622003431c80210037027404a4005801a0ea400d800500460034063801b80060f4401381330019004e004869f14fa202418c87d5169900360018013001a013c001803b00060c440018009001e032c2a1846b021e29b4096801b0642191c83d8adb14ea20641818171203d006e004846b14da150c087801b092e1e7c3da88131ae614ec217802c8037002400786150fae167404387b2801b000c02783110076004c006801502d2002c0108003019602242318573014100560018036801b000c027803b03aa000c0068013074600ec11382c11fe6006c03280c3074601946ce802a8027000c00981af012600ea009c003001a00ec18880130a66006c05680368027000c004800d004a01440c9804f007615cc18882c10026231c00a82a9005e00dc0b4800b004206c400d85cd14fa125c404853f06421ed440987d50ade17a4202842e805f000c027803b1daa10ea012c0030076013c0ea80030076013c0018216803b2b0c5588430801b000c00483d1004e0c4418f8301006e00940d7800d00a2064c15b8702801b002400183d10622003400e402780060024188800b00422d02012c00300120f441888111003b089c673401b80060024188816900421bfa007c0030359002604d8003801e01f40018009011a0aec00e801b004a014c34840258012007400789970172021403f401b803a0024052806f0bae01a403f40098012007409480250006006c2d9800f00aa00cc7dc805d0d221fc44f98a0d004e0304022869f0c0e101c0a7836902be2b7402c40278012007400781290b062f940758d9d00c60ca40534025801e007400488411b3a012c09b40098036000c004801100490026004801b000600967dc887a8013006c13b8127003a000c2728fb90d2200243fc85d917523adc44d401b804a006c00e4025805e0094013402f91860072013c027057621ea013c00311aa175c466402580d20076007807d007a003c00e80830ba61744036888700fd0076012803d0b2e000c0178fb901b201c400e8465008601cc3488acd15ae1fc43f78027060a27cc50689ed0081010e007858502aa186c5f2837b1a5616ac1448d9d00c6070c0338125002a0ca4179401d805e00940018fb9007a0074007807101b200f434887f113e62834351869f05f6181c021806b0006003c0598cd70922040c1b4805a803b0074007402f805e009403b81e108ca00f406f8003009220cc00782d320860b0459f85710166335c844903d159a204c18c8b1900f2359c1414077807a221c007402f807a0094001800f05a6410c345858719ae00ba039cb3312ad01ae57a829f0262072c7c640438b0e0dea012c043007a000c00780b91f72036409583870d221fe45198025009601840478b4b015d01861d180a8809703441d084b6808700f42c28743198e036201ec11300860184001804302261a443fc8a33004a1fc450689f3007a1e4c0d88ad70d3e177c025823f023e09143e28d2f0b36035a025c043022637e46f1809d0d221fc4506869f0c0e003c1608013118e19445c58014807b003c03e803d10f6010e0018072807b02ac6fc8de3016e047c235800f1fbe0b040258207013a110401e8b9b0536034403b8c0900c60de404b83f108ba1094340849f03fa010a01ec003001e367418583830c3e11740cd86770ca20ca41ad806b00ee00f405d406b801e367417d83f106ce180c1c882ed030a1a8a029c7ef13da2934040800f006603d4022c053065201aa017cd9b06162994419802e808301040228924814f048417940418082034a019c58316a60edc0e181e501be1f044e380330b860c2c5ed82f280ab006c2c1864b071e)) (q (ReplayFast.packedGroup 4 0x44004869f1002202c4f68ba9000a0004009800d058605dc048401180060004003800504660eac02887c10146273c296807b0fce03b2007c003000a00dc00540078012000c162803b000a02240008037001608640d888071002202c3e1898f0e5a27b45d4800d0752001c028819316da15bc296807b01aa003c078820518ce0f1c2cf80b301fa06cc15a829c801f00240018001000a0b1401b81b1100227b44058ba9001a0ea40038051032615bc2278b6d0a5a0eac00780470fce00741eb400f80d20002006c0030622032c1138a730069001e001803b00720002002c001002e000c0048005000e0034008805d07a229c44058ba90025001e0028075000100160018009001e0014188800d00a200ec0008193000e032c113812d002a11ac0098b8d021e1ecc181819c802b0e8c09c83411d66007c36b858d0832105c098837100c5001e0018009001a01440028193013a0c4400080dd007e001c34f853319050016001800907a20c440068051000200140d7809d056e017c6e6400d8002003406782c30f521ffa006c00d017a0002006c003002a00340d7803b000200640664015800600241e8809d001a0c440798001036e017c57d400d81160002002c00300120f441808b9900060c441e8831f0002294c12380ca8003000c00480050022) (q (ReplayFast.packedGroup 2 0x343298c2d0722003c0658227199d003e0008075001b00240018005006e002c34f880b175220044f680070002003400780df13c5003e00480030002001c002803700161a7c40089ed10162ea400681c70622160c1d588a7046603fc1bf8050800f002400180050112001c0078011040a425c56e4011801e) (ReplayFast.packedGroup 0 0x48003000e00140448001006e002c34f880714ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z999 u116 116),(R Z1903 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3966,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1186 u56 56),(R u121 Z2106 121),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,(R u32 Z1485 32),Z2304,Z3372⟩,⟨(R u71 Z730 71),Z1727,(R u57 Z2505 57),Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z382 1),Z3991,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R u90 Z1321 90) u122 122),Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,(R u32 Z1543 32),Z2374,Z3422⟩,⟨(R u1 Z809 1),Z1773,Z2573,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1079,(R u71 Z1997 71),Z2820⟩,⟨⟨(R u90 Z450 90),Z4011,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u91 (R u90 Z1403 90) 91),Z2203,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4137,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1608 32),Z2393,Z3510⟩,⟨Z878,Z1800,(R (R Z2641 u116 116) u123 123),Z3776⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3942,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1132,Z2064,Z2846⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,(R Z1451 u61 61),Z2263,(R u120 Z3301 120)⟩,⟨⟨(R u7 Z688 7),Z4166,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1682 65),(R Z2432 u112 112),Z3598⟩,⟨(R u91 Z935 91),Z1860,Z2701,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1003 u116 116),(R u6 Z1915 6),Z2758⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3970,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1210 u96 96),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z575,Z4089,Z575,Z575⟩,(R u90 Z1512 90),Z2317,Z3380⟩,⟨(R u32 Z742 32),Z1736,(R u121 Z2523 121),Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1048,(R u7 Z1962 7),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z403 65),Z3995,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1365 91),(R Z2167 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z616,Z4121,Z616,Z616⟩,(R u91 Z1572 91),(R Z2379 u112 112),Z3432⟩,⟨(R u65 Z828 65),Z1778,(R (R Z2588 u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨Z189,Z3928,Z189,Z189⟩,(R u70 Z1093 70),(R u71 Z2003 71),(R Z2829 u56 56)⟩,⟨⟨(R u90 Z457 90),Z4015,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u91 Z1410 91),Z2214,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4148,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u32 Z1612 32) u64 64),Z2399,Z3539⟩,⟨(R u90 Z886 90),Z1826,(R Z2646 u123 123),Z3786⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3946,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1146 71),(R u57 Z2074 57),Z2858⟩,⟨⟨(R u91 Z512 91),Z4039,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1456,(R Z2270 u112 112),Z3319⟩,⟨(R u7 Z697 7),Z1693,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3615⟩,⟨Z947,(R Z1875 u5 5),(R Z2721 u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,(R u70 Z1935 70),Z2762⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3976,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1306 90),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,Z1517,(R Z2327 u125 125),Z3386⟩,⟨(R u48 (R u32 Z755 32) 48),Z1746,(R u121 Z2531 121),Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,(R u7 Z1973 7),(R u120 Z2794 120)⟩,⟨⟨(R Z417 u89 89),Z4001,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2191 u44 44) u59 59),Z3204⟩,⟨⟨Z625,Z4126,Z625,Z625⟩,(R u91 Z1578 91),(R u48 Z2384 48),Z3439⟩,⟨(R Z840 u89 89),Z1786,(R (R Z2593 u116 116) u122 122),Z3756⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3934,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),(R u48 Z2016 48),(R u120 Z2836 120)⟩,⟨⟨(R u90 Z466 90),Z4022,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u90 Z1417 90),(R Z2221 u123 123),Z3257⟩,⟨⟨(R u70 Z670 70),Z4153,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1647 1),Z2421,Z3559⟩,⟨Z905,Z1836,(R u52 Z2655 52),Z3803⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3956,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),(R u57 Z2081 57),(R u120 Z2899 120)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,(R (R Z1476 u89 89) u125 125),(R Z2275 u112 112),Z3327⟩,⟨(R u71 Z714 71),Z1710,Z2488,Z3620⟩,⟨Z978,Z1884,Z2729,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R u70 Z1944 70),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z370 1),Z3980,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2150,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,Z1534,Z2362,Z3413⟩,⟨(R (R Z790 u96 96) u112 112),Z1760,Z2547,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),(R u71 Z1988 71),Z2806⟩,⟨⟨Z434,Z4005,Z434,Z434⟩,(R u32 Z1393 32),(R Z2196 u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z631 u69 69),Z4131,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1590 32),(R u48 Z2388 48),Z3446⟩,⟨Z858,Z1796,Z2632,Z3762⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3938,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R u120 Z2040 120),(R u120 Z2840 120)⟩,⟨⟨Z481,Z4027,Z481,Z481⟩,Z1434,Z2253,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4159,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1675 65),Z2427,Z3589⟩,⟨Z928,(R Z1849 u116 116),(R u52 Z2662 52),Z3810⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3960,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R u121 Z2098 121),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z550 u44 44),Z4079,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2299 u46 46) u61 61),Z3335⟩,⟨(R u71 Z723 71),Z1721,(R u57 Z2497 57),Z3641⟩,⟨Z983,Z1892,Z2742,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1000 u116 116),Z1905,(R Z2751 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3967,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 Z1193 120),(R u121 Z2107 121),(R u57 Z2926 57)⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,(R u32 Z1496 32),Z2306,Z3373⟩,⟨(R u71 Z732 71),Z1730,(R u121 Z2516 121),Z3665⟩⟩,⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z1039,(R u70 Z1951 70),Z2784⟩,⟨⟨(R u1 Z385 1),Z3992,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u91 Z1353 91),Z2161,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z610,Z4117,Z610,Z610⟩,(R u32 Z1544 32),(R Z2376 u112 112),Z3424⟩,⟨Z814,Z1774,Z2574,Z3721⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,(R u70 Z1086 70),(R u71 Z1999 71),Z2821⟩,⟨⟨Z451,Z4012,Z451,Z451⟩,(R u91 (R u90 Z1404 90) 91),Z2205,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4138,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u32 Z1609 32) u64 64),Z2394,Z3512⟩,⟨(R u90 Z880 90),(R u52 Z1805 52),(R (R Z2642 u116 116) u123 123),Z3778⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1139 71),(R u57 Z2067 57),Z2847⟩,⟨⟨(R u91 Z506 91),Z4036,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1452 u61 61),Z2264,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u7 Z691 7),Z4167,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1684 65),(R Z2433 u112 112),Z3602⟩,⟨Z937,Z1866,Z2703,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,(R u6 Z1918 6),Z2759⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3973,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1234 57),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z576,Z4102,Z576,Z576⟩,(R u90 Z1513 90),(R Z2323 u125 125),Z3382⟩,⟨(R u48 Z746 48),Z1741,(R u121 Z2525 121),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3905,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1051 u69 69),(R u7 Z1965 7),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z405 65),Z3996,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2168 u122 122),Z3198⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R u91 Z1573 91),(R Z2381 u112 112),Z3433⟩,⟨(R u65 Z830 65),Z1780,(R (R Z2589 u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨Z190,Z3929,Z190,Z190⟩,(R u70 Z1095 70),(R u71 Z2004 71),(R u120 Z2833 120)⟩,⟨⟨(R u90 Z459 90),Z4018,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u91 Z1411 91),(R Z2217 u123 123),Z3245⟩,⟨⟨(R u70 Z664 70),Z4150,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u32 Z1613 32) u64 64),Z2401,Z3545⟩,⟨(R u90 Z889 90),Z1827,(R u52 Z2649 52),Z3787⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3951,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1148 71),(R u57 Z2076 57),(R u120 Z2887 120)⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,Z1457,(R Z2271 u112 112),Z3320⟩,⟨(R u7 Z700 7),Z1701,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3616⟩,⟨Z951,Z1880,(R Z2722 u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3977,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1307 90),Z2144,Z3097⟩,⟨⟨Z580,Z4107,Z580,Z580⟩,(R u90 Z1525 90),(R Z2328 u125 125),Z3388⟩,⟨(R u48 (R u32 Z758 32) 48),Z1748,(R u121 Z2532 121),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),(R u7 Z1974 7),Z2796⟩,⟨⟨Z421,Z4002,Z421,Z421⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2193 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4127,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1579 91),(R u48 Z2385 48),Z3441⟩,⟨Z845,Z1789,Z2594,Z3758⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3935,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1102 70),(R u48 Z2022 48),(R u120 Z2837 120)⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,Z1421,(R Z2222 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4155,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1653 1),Z2422,Z3581⟩,⟨Z911,(R Z1846 u116 116),(R u52 Z2656 52),Z3805⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3957,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),(R u57 Z2083 57),(R u120 Z2900 120)⟩,⟨⟨Z527,Z4046,Z527,Z527⟩,(R (R Z1477 u89 89) u125 125),Z2276,Z3328⟩,⟨(R u71 Z717 71),Z1715,(R u57 Z2490 57),Z3632⟩,⟨Z979,Z1886,Z2732,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u70 Z1946 70),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z373 1),Z3981,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2152,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1536 32),Z2363,Z3415⟩,⟨(R (R Z791 u96 96) u112 112),Z1763,(R u52 Z2553 52),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R u71 Z1991 71),Z2817⟩,⟨⟨(R Z442 u26 26),Z4006,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u32 Z1394 32),Z2198,Z3211⟩,⟨⟨Z633,Z4133,Z633,Z633⟩,(R u32 Z1593 32),(R u48 Z2389 48),Z3458⟩,⟨(R u90 Z873 90),Z1797,Z2633,Z3763⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3939,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),(R u120 Z2043 120),(R u120 Z2841 120)⟩,⟨⟨(R Z495 u27 27),Z4029,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1440,Z2257,Z3291⟩,⟨⟨(R u70 Z679 70),Z4160,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1676 65),(R Z2429 u112 112),Z3591⟩,⟨(R u91 Z929 91),(R Z1850 u116 116),(R u52 Z2663 52),Z3811⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3961,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1165 32),(R u121 Z2100 121),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z551 u44 44),Z4080,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,(R (R Z2300 u46 46) u61 61),Z3337⟩,⟨(R u71 Z726 71),Z1722,(R u57 Z2499 57),Z3645⟩,⟨Z988,Z1895,Z2745,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1001 u116 116),(R u6 Z1909 6),(R Z2752 u125 125)⟩,⟨⟨Z315,Z3968,Z315,Z315⟩,(R u120 Z1196 120),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨Z569,Z4087,Z569,Z569⟩,(R u32 Z1497 32),Z2307,Z3375⟩,⟨Z735,Z1731,(R u121 Z2519 121),Z3666⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,Z1952,Z2787⟩,⟨⟨(R u65 Z396 65),Z3993,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1354 91),(R Z2164 u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z612,Z4118,Z612,Z612⟩,Z1550,(R Z2377 u112 112),Z3425⟩,⟨(R u65 Z821 65),Z1775,Z2577,Z3722⟩⟩,⟨⟨⟨Z187,Z3926,Z187,Z187⟩,(R u70 Z1089 70),(R u71 Z2000 71),Z2823⟩,⟨⟨(R u90 Z453 90),Z4013,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u91 (R u90 Z1405 90) 91),Z2209,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4139,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u32 Z1610 32) u64 64),Z2396,Z3519⟩,⟨(R u90 Z882 90),(R u52 Z1811 52),(R (R Z2644 u116 116) u123 123),Z3780⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1142 71),(R u57 Z2070 57),Z2849⟩,⟨⟨Z507,Z4037,Z507,Z507⟩,(R Z1453 u61 61),Z2265,Z3317⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),(R u48 Z2444 48),Z3613⟩,⟨(R u91 Z939 91),Z1869,Z2706,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1006,(R u6 Z1921 6),Z2760⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3974,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1235 57),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z577,Z4103,Z577,Z577⟩,(R u90 Z1514 90),(R Z2325 u125 125),Z3384⟩,⟨(R u48 (R u32 Z749 32) 48),Z1742,(R u121 Z2528 121),Z3692⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3906,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1053 u69 69),(R u7 Z1967 7),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z409 65),Z3997,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2169 u122 122),Z3199⟩,⟨⟨Z619,Z4123,Z619,Z619⟩,Z1575,Z2382,Z3434⟩,⟨(R u65 Z834 65),Z1783,(R (R Z2591 u116 116) u122 122),Z3737⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3930,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1097 70),Z2005,(R u120 Z2834 120)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,(R u90 Z1415 90),(R Z2219 u123 123),Z3246⟩,⟨⟨(R u70 Z667 70),Z4151,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1640,Z2419,Z3553⟩,⟨Z894,Z1830,(R u52 Z2650 52),Z3789⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3952,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R u57 Z2078 57),(R u120 Z2893 120)⟩,⟨⟨(R u91 Z516 91),Z4042,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1462,(R Z2272 u112 112),Z3321⟩,⟨(R u7 Z703 7),Z1704,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3618⟩,⟨Z963,Z1881,(R Z2725 u61 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u70 Z1940 70),Z2771⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3978,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1309 90),Z2145,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z590,Z4108,Z590,Z590⟩,(R u90 Z1526 90),Z2360,Z3390⟩,⟨Z766,Z1751,Z2537,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1067 6),(R u7 Z1977 7),Z2797⟩,⟨⟨Z422,Z4003,Z422,Z422⟩,Z1375,(R (R Z2194 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4129,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1584 u96 96),(R u48 Z2386 48),Z3443⟩,⟨Z849,Z1794,(R u52 Z2600 52),Z3759⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3936,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R Z2034 u56 56),(R u120 Z2838 120)⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1428,Z2251,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4156,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1670 65),Z2424,Z3582⟩,⟨(R Z919 u27 27),Z1847,(R u52 Z2657 52),Z3806⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3958,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R u121 Z2093 121),(R u120 Z2905 120)⟩,⟨⟨Z528,Z4047,Z528,Z528⟩,(R Z1478 u125 125),Z2294,Z3331⟩,⟨(R u71 Z720 71),Z1716,(R u57 Z2493 57),Z3633⟩,⟨Z980,Z1889,Z2733,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R u70 Z1947 70),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z376 1),Z3982,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2154,Z3158⟩,⟨⟨(R Z602 u5 5),Z4113,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1537 32),Z2365,Z3417⟩,⟨Z792,Z1768,Z2560,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),(R u71 Z1993 71),Z2818⟩,⟨⟨(R Z446 u26 26),Z4009,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1395,Z2200,Z3231⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1599 32),(R u48 Z2390 48),Z3477⟩,⟨Z875,Z1798,Z2636,Z3764⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3940,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u120 Z2049 120),Z2843⟩,⟨⟨(R Z500 u27 27),Z4030,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1442,Z2258,(R u120 Z3292 120)⟩,⟨⟨Z682,Z4161,Z682,Z682⟩,(R u65 Z1679 65),(R Z2430 u112 112),Z3595⟩,⟨Z931,(R Z1851 u116 116),(R u52 Z2667 52),Z3817⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3962,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1168 32),(R u121 Z2102 121),(R u120 Z2909 120)⟩,⟨⟨(R Z552 u44 44),Z4081,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1483 32),(R (R Z2301 u46 46) u61 61),Z3339⟩,⟨(R u71 Z727 71),Z1724,(R u57 Z2502 57),Z3651⟩,⟨Z989,(R Z1900 u69 69),(R Z2747 u125 125),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1002 u116 116),(R u6 Z1912 6),Z2753⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3969,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 Z1202 120),Z2112,(R u57 Z2928 57)⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,(R Z1506 u26 26),Z2309,Z3376⟩,⟨Z739,Z1733,(R u121 Z2522 121),Z3670⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,Z1958,Z2788⟩,⟨⟨(R u65 Z399 65),Z3994,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1356 91),(R Z2166 u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z613,Z4120,Z613,Z613⟩,(R u91 Z1571 91),(R Z2378 u112 112),Z3427⟩,⟨(R u65 Z824 65),Z1777,Z2586,Z3724⟩⟩,⟨⟨⟨Z188,Z3927,Z188,Z188⟩,(R u70 Z1091 70),(R u71 Z2002 71),Z2824⟩,⟨⟨Z454,Z4014,Z454,Z454⟩,(R u91 Z1409 91),Z2211,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4147,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R u32 Z1611 32) u64 64),Z2398,Z3531⟩,⟨Z884,(R u52 Z1818 52),(R (R Z2645 u116 116) u123 123),Z3782⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3945,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1144 71),(R u57 Z2072 57),Z2850⟩,⟨⟨(R u91 Z510 91),Z4038,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1454 u61 61),Z2269,Z3318⟩,⟨(R u7 Z695 7),Z1687,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3614⟩,⟨(R u91 Z942 91),(R Z1874 u5 5),Z2710,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R u6 Z1924 6),Z2761⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3975,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1237 u26 26) u27 27),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨Z578,Z4104,Z578,Z578⟩,Z1516,(R Z2326 u125 125),Z3385⟩,⟨(R u48 Z752 48),Z1744,(R u121 Z2529 121),Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1054 u69 69),(R u7 Z1968 7),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z412 65),Z3998,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2170,Z3200⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1576,(R u48 Z2383 48),Z3437⟩,⟨(R u65 Z837 65),Z1784,(R Z2592 u122 122),Z3739⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3933,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),Z2011,(R u120 Z2835 120)⟩,⟨⟨(R u90 Z463 90),Z4021,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1416 90),(R Z2220 u123 123),Z3247⟩,⟨⟨(R u70 Z668 70),Z4152,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u1 Z1644 1),Z2420,Z3557⟩,⟨Z898,Z1832,(R u52 Z2651 52),Z3801⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3955,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R u57 Z2080 57),(R u120 Z2894 120)⟩,⟨⟨(R u91 Z519 91),Z4043,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1468,(R Z2274 u112 112),Z3323⟩,⟨(R u7 Z706 7),Z1707,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3619⟩,⟨Z972,Z1883,(R Z2726 u61 61),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),(R u70 Z1941 70),(R Z2776 u56 56)⟩,⟨⟨Z368,Z3979,Z368,Z368⟩,(R u90 Z1312 90),Z2147,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z596,Z4110,Z596,Z596⟩,(R Z1531 u96 96),Z2361,Z3412⟩,⟨(R (R Z789 u96 96) u112 112),Z1754,Z2541,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3917,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R u7 Z1978 7),Z2804⟩,⟨⟨Z425,Z4004,Z425,Z425⟩,(R u32 Z1392 32),(R (R Z2195 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z630 u69 69),Z4130,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1588 32),(R u48 Z2387 48),Z3445⟩,⟨Z852,Z1795,(R Z2620 u59 59),Z3760⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3937,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,Z2038,(R u120 Z2839 120)⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,Z1433,Z2252,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4157,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1673 65),Z2425,Z3587⟩,⟨(R u91 Z926 91),(R Z1848 u116 116),(R u52 Z2661 52),Z3809⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3959,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,(R u121 Z2096 121),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z533,Z4078,Z533,Z533⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2297 u46 46) u61 61),Z3333⟩,⟨(R u71 Z721 71),Z1720,(R u57 Z2496 57),Z3635⟩,⟨Z982,Z1890,Z2739,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z379 1),Z3987,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2156,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z607,Z4114,Z607,Z607⟩,(R u32 Z1538 32),Z2372,Z3420⟩,⟨(R u1 Z804 1),Z1769,(R Z2566 u58 58),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),(R u71 Z1994 71),Z2819⟩,⟨⟨Z448,Z4010,Z448,Z448⟩,(R (R Z1399 u26 26) u27 27),Z2201,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1601 32),(R u48 Z2392 48),Z3501⟩,⟨(R u90 Z876 90),Z1799,Z2639,Z3775⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3941,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R Z2059 u112 112),Z2845⟩,⟨⟨(R u91 Z503 91),Z4031,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1450 u61 61),Z2259,(R u120 Z3295 120)⟩,⟨⟨Z686,Z4165,Z686,Z686⟩,(R u65 Z1681 65),(R Z2431 u112 112),Z3596⟩,⟨(R u91 Z933 91),Z1852,Z2700,Z3823⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3965,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1174 32),(R u121 Z2104 121),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z553 u44 44),Z4083,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1484 32),(R Z2302 u61 61),Z3341⟩,⟨(R u71 Z729 71),Z1725,(R u57 Z2503 57),Z3661⟩,⟨Z998,(R Z1901 u69 69),(R Z2748 u125 125),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
