import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2477626 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1139548160517701820) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 120410684874907)) (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 140202833862875)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 126458199326806) (lf 3691405347) (lf 3691405347)) (lf 15906480325) (lf 843817)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 12416639145) (lf 121510599237781) (lf 7449960551))) (node (node (node (lf 303109) (lf 17114833145) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 12215001142) (lf 30239321546787) (lf 30239321546787)) (lf 17114325179) (lf 68725987057749)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 136351522422836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023044291) (lf 9371954918370892693662)) (node (node (lf 10330320810210796666888) (lf 3490135) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661834773) (lf 138553498501216) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 61030211084363)) (node (node (lf 6375612447) (lf 12080685108) (lf 6375612447) (lf 6375612447)) (lf 9150418326558640242840) (lf 1540282755446259734) (lf 140203773485263))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875364007) (lf 15436226662) (lf 127005875364007) (lf 127005875364007)) (lf 1564849) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 3506485) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3342691) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (lf 123709085573325) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 136904298930391) (lf 203416228479026))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 828755251310133384) (lf 119856968712216) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 7822230218758660702340) (lf 3309885) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 15704342600) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 129757741613220)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14295916691) (lf 8389500973)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 11658617006051033448476) (lf 52232909905947) (lf 16846250203)))) (node (node (node (node (lf 548883) (lf 210015244632126) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 9224371956933029609626)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 118209782210711) (lf 3457357) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 139652339056726) (lf 12282405043) (lf 12282405043)) (lf 5436465227) (lf 991333)) (node (node (lf 12684861595) (lf 3506559) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 990910679573217428) (lf 8523735143))) (node (node (node (lf 1351813) (lf 2089185) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 1187912) (lf 56628540203047) (lf 56628540203047)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 12214403126) (lf 12684992683) (lf 12684992683)) (lf 1035945575865442438) (lf 53332690051105)) (node (node (lf 88520954929301) (lf 3440987) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782356) (lf 136354743648356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 4228112407) (lf 589829) (lf 4228112407) (lf 4228112407)) (lf 33539064487979) (lf 122610110881943) (lf 1076488969238724782))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 16644186232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1548449) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (lf 11437260579666835947558) (lf 5839167571) (lf 1126029664986939562)) (node (node (lf 10625473221738958618640) (lf 16644087928) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227824150620029082) (lf 123709622493337) (lf 16778936498))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 25841543503907) (lf 128653061865496) (lf 25841543503907) (lf 25841543503907)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3309887) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288703017) (lf 117661971955796) (lf 3288703017) (lf 3288703017)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 14698569923) (lf 130307900350637)) (node (node (lf 6644129827) (lf 589831) (lf 6644129827) (lf 6644129827)) (lf 12685107357) (lf 12765570287955624935450) (lf 208915598770268)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 17046757502) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 53332555817045)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 12080185396) (lf 3288703019) (lf 3288703019)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 7896026205551422750854) (lf 3424597) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 128657491050586) (lf 12550856883) (lf 12550856883)) (lf 6375989323) (lf 6778593321)) (node (node (lf 14832378013) (lf 1089543) (lf 14832378013) (lf 14832378013)) (lf 16711622837) (lf 1761367) (lf 61030076833871))) (node (node (node (lf 319495) (lf 139654890193120) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 14362484822) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 123709890977997)) (node (node (lf 14161240211) (lf 3309867) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 123157516910646) (lf 12684992677) (lf 12684992677)) (lf 5436416069) (lf 1585320401457250336)) (node (node (lf 119307817394327) (lf 3318163) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517816152213) (lf 136354877866086) (lf 99517816152213) (lf 99517816152213)) (lf 53331750412361) (lf 13355938164705535279146)) (node (node (lf 10805829783) (lf 14362001413) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 999917878962176198) (lf 7449976913))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 17046839422) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 117108525670547) (lf 3178809) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642841239) (lf 6107619411) (lf 8389501035)) (node (node (lf 15100813471) (lf 17046741118) (lf 15100813471) (lf 15100813471)) (lf 1548349) (lf 1008925627905638552) (lf 16711876792))) (node (node (node (lf 1695889) (lf 3195157) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 98967321215016) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 47832446984211) (lf 3227973) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686313) (lf 126458065109076) (lf 11879686313) (lf 11879686313)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 2214830107) (lf 3375485) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 12013838499) (lf 14362001415) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 138003676373211) (lf 1711436585126035516)))) (node (node (node (node (lf 873787397950718084) (lf 17114718399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 11275477032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070564040734) (lf 68725718605909)) (node (node (lf 5570224147) (lf 3457315) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 123157382692916) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 18143619768329) (lf 3359063) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 8120770601)) (node (node (lf 8117414157133615939732) (lf 10200743941) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416524441) (lf 1540282755446358086) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 15033573472) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 3375413) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (lf 58829040083011) (lf 15101305049)) (node (node (lf 119307280490633) (lf 3440993) (lf 119307280490633) (lf 119307280490633)) (node (lf 846777897163571348) (lf 138554169589866) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448841) (lf 131407546245323)) (node (node (lf 14966579355) (lf 15033171973) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 999917328870719638) (lf 1657385143260282928))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 102264782405656) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 117110136316053) (lf 3440955) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 14630469704) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 15839568068)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530070) (lf 6107586579) (lf 68726792478797)) (node (node (lf 8264866511433774596240) (lf 10200743943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860077) (lf 52233044189259) (lf 16980598971))) (node (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 116559507521576) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 105784551419033653416149022)) (node (node (lf 84023517546408279781031942) (lf 3342663) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 15906480331) (lf 6913040457)) (node (node (lf 2214830101) (lf 3473789) (lf 2214830101) (lf 2214830101)) (lf 12416639157) (lf 1531274456545656852) (lf 1135037413930401964)) (node (node (lf 801734203301724323) (lf 15033171975) (lf 801734203301724323) (lf 801734203301724323)) (lf 12685058205) (lf 121510733373595) (lf 16980484317))))) (node (node (node (node (node (lf 286725) (lf 2089087) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 9224371956933029675210)) (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 123710025195679)) (node (node (lf 118209782161559) (lf 3162443) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (lf 15906611405) (lf 8121016393)) (node (node (lf 6241624093) (lf 3408255) (lf 6241624093) (lf 6241624093)) (lf 12416639129) (lf 119311307415701) (lf 8523735147))) (node (node (node (lf 565253) (lf 2089213) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 12819292335) (lf 53332555767837)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292645) (lf 138550545711156) (lf 97318390292645) (lf 97318390292645)) (lf 127008023109831) (lf 9371950412022486253726)) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538930286613) (lf 139653010145376) (lf 33538930286613) (lf 33538930286613)) (lf 14966972619) (lf 61030211084331)) (node (node (lf 2080595991) (lf 12214255621) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 12617996332616565440534) (lf 140203773485231))) (node (node (node (lf 756683911430455428) (lf 3293443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 15704342545) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564833) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 3522869) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 117660227125306) (lf 3154468903) (lf 3154468903)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638441930775) (lf 114912791199888) (lf 1126030764565946570)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 123709622509721) (lf 2056403))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 828759099802173576) (lf 123155503644696) (lf 828759099802173576) (lf 828759099802173576)) (lf 14161584323) (lf 69825498701911)) (node (node (lf 7822230220957683957892) (lf 3162431) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 16643981384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 1892455)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 14698602707) (lf 68726792429645)) (node (node (lf 2886000675) (lf 12214255623) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 52232909840411) (lf 16846250171)))) (node (node (node (node (lf 9518817198302440767492) (lf 210015244501054) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 16912449543) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 9224362949183415074970)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276964839556) (lf 122610245099727)) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550840499) (lf 123159932829786) (lf 12550840499) (lf 12550840499)) (lf 5436465223) (lf 827465)) (node (node (lf 14832345243) (lf 3539327) (lf 14832345243) (lf 14832345243)) (lf 136901614297241) (lf 972894631594852500) (lf 8523735119))) (node (node (node (lf 1613957) (lf 2072825) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 14227767313) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 12013723795) (lf 3195179) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 1585320401457348688)) (node (node (lf 84122774184073) (lf 3490139) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363446580124630417428) (lf 138553766936676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 58830516477995)) (node (node (lf 6375596055) (lf 1089608) (lf 6375596055) (lf 6375596055)) (lf 34638576115739) (lf 119311441649815) (lf 1144045712696787118))) (node (node (node (lf 237573) (lf 3449251) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 1515681) (lf 9298167940976811344076)) (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3457387) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947542) (lf 6107603027) (lf 1126030764498567338)) (node (node (lf 10625756950164884652048) (lf 16912449541) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9224227824150619963546) (lf 136903762026649) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 136349643374616) (lf 32438747504683) (lf 32438747504683)) (lf 945866985711370435) (lf 52232909938767)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 14698569875) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 1105992) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091067) (lf 12765561280206010400794) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 17114816751) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 10200743953) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 53332555817037)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 1253401) (lf 3473749) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (lf 7449731147) (lf 991305)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 52232641470535) (lf 69826438324303))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 14630469649) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 7748434236364146507923) (lf 3457325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 125356540198966) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 1585320401323032608)) (node (node (lf 119307280507017) (lf 3342687) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (lf 5436465225) (lf 13355929156955920744490)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 999917878962176150) (lf 909393))) (node (node (node (lf 1417361) (lf 3227913) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 117110136283283) (lf 3227961) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 139650460008506) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3457393) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 5839151171) (lf 7315742797)) (node (node (lf 10805813401) (lf 139271) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 1117015867454570648) (lf 17114833147))) (node (node (node (lf 1302663) (lf 3227925) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 100066832859176) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 47832447049751) (lf 3342661) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 128657088397396) (lf 797232803100295312) (lf 797232803100295312)) (lf 100344827939109294114947140) (lf 15503769766)) (node (node (lf 1946378261) (lf 3391869) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 1531274456545771588) (lf 1135037413930598604)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 122610379350171) (lf 1711436585126035516)))) (node (node (node (node (lf 1089541) (lf 17114587327) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 12080021521) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325111) (lf 68725718605901)) (node (node (lf 3422773267) (lf 3195173) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 125356405981236) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 8265145767599913156766)) (node (node (lf 31338296188951) (lf 3408215) (lf 31338296188951) (lf 31338296188951)) (node (lf 6863008549520194945170) (lf 126458870415456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027448523) (lf 13282196221107966115880)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 12617996332616565440534) (lf 140203773485287))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 15301640209) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 46731190509587) (lf 3391797) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 138550679928886) (lf 3288719403) (lf 3288719403)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3473761) (lf 119309428007061) (lf 119309428007061)) (node (lf 828761849185206420) (lf 139653681234026) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510223437) (lf 131407546245291)) (node (node (lf 12819095703) (lf 15033475168) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 123709622509781) (lf 811091))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 10201137176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 117110136348821) (lf 3506491) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 15033172040) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 15839568036)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 828762948696850582) (lf 14430150867) (lf 68726792478765)) (node (node (lf 1335331) (lf 11274616839) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 52233044189211) (lf 17114816747))) (node (node (node (lf 1695903) (lf 3227927) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 105785658223678075989245982)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 6913040425)) (node (node (lf 4093911069) (lf 3506557) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 119311307530437) (lf 9298226494919463764140)) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 138003542139035) (lf 16980484285))))) (node (node (node (node (node (lf 155655) (lf 69826438225983) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 15704342535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298010295745849426076) (lf 8191345281055680184474)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878448541828) (lf 123710025162959)) (node (node (lf 118208171532435) (lf 3195211) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 8121016361)) (node (node (lf 10805813403) (lf 3441023) (lf 10805813403) (lf 10805813403)) (lf 16711622839) (lf 121510330671253) (lf 7449960527))) (node (node (node (lf 1122437) (lf 17114800353) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 12483436602) (lf 30239724199971) (lf 30239724199971)) (lf 12819292319) (lf 68725987057741)) (node (node (lf 12013707411) (lf 3309863) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 963883583311200390) (lf 1843297)) (node (node (lf 10330428900450345598984) (lf 3359067) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638464533) (lf 126459138850916) (lf 31339638464533) (lf 31339638464533)) (lf 16040714443) (lf 59930565173323)) (node (node (lf 4228112411) (lf 12214902838) (lf 4228112411) (lf 4228112411)) (lf 34638710399027) (lf 119311441748167) (lf 140203773452495))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 15704662122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1548473) (lf 123709890928797)) (node (node (lf 46732801187861) (lf 3359031) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 119859250413626) (lf 4228243499) (lf 4228243499)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3178857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772698647) (lf 123159329751184) (lf 1126030764565946538)) (node (node (lf 53328528793625) (lf 15704342533) (lf 53328528793625) (lf 53328528793625)) (lf 7010609527555859234970) (lf 136903762043033) (lf 2056371))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 828759099802157192) (lf 125354526933016) (lf 828759099802157192) (lf 828759099802157192)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 7822230220957885309060) (lf 3211583) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 16912449608) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 61029808365639)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 14430134467) (lf 139104127639781)) (node (node (lf 3422871587) (lf 12214919222) (lf 3422871587) (lf 3422871587)) (lf 12685107381) (lf 12765570287955625001034) (lf 16846119099)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 16912539772) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 9224371956382669815962)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 100067638165556) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 140202699612375)) (node (node (lf 7895918115861830975622) (lf 3375445) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (lf 6376005711) (lf 827433)) (node (node (lf 10805813397) (lf 57349) (lf 10805813397) (lf 10805813397)) (lf 12416622761) (lf 990909030104334484) (lf 8523735087))) (node (node (node (lf 73735) (lf 2072801) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 14228267092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 105180088500219139439820828)) (node (node (lf 14161207443) (lf 3244331) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 117659958689846) (lf 11879686309) (lf 11879686309)) (lf 4899528773) (lf 1585320401457348640)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 122609976631447) (lf 1144045712428351662))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 3825541157) (lf 16912621692) (lf 3825541157) (lf 3825541157)) (lf 1450145) (lf 8265136760400524181660)) (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 11437233557518980268054) (lf 5704933443) (lf 1941613)) (node (node (lf 10805829789) (lf 16912523388) (lf 10805829789) (lf 10805829789)) (lf 9224218816401005428890) (lf 136904298930329) (lf 25233924152))) (node (node (node (lf 1302673) (lf 3490067) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 138548666662936) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (lf 6241755205) (lf 15973802182)) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136281) (lf 8043744303020015894674) (lf 139104127639725)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 12765570287405265141786) (lf 208915598639164)))) (node (node (node (node (lf 1597587) (lf 17114816735) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 10201735192) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 68725987057755)) (node (node (lf 1812111379) (lf 3244321) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 117659824472116) (lf 4094009387) (lf 4094009387)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3490133) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 138553095848026) (lf 12282388627) (lf 12282388627)) (lf 6375989319) (lf 991273)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 52232641470487) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 1220629) (lf 3457327) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 126456051843126) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 15101321437)) (node (node (lf 119309428007063) (lf 3375457) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 6510223439) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 972895731106496662) (lf 909361))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 98966247473176) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 14227767368) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 59930162520101)) (node (node (lf 10404369013426501156891) (lf 3482023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 5839151123) (lf 7315742765)) (node (node (lf 15100813469) (lf 1187847) (lf 15100813469) (lf 15100813469)) (lf 33539064504349) (lf 1117015867454554264) (lf 16980599019))) (node (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 69825364418639)) (node (node (lf 84022336846697872777953286) (lf 3162439) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (lf 13758980293) (lf 130857387475110)) (node (node (lf 4093878299) (lf 3416479) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 1531274456545771540) (lf 1135037413930598572)) (node (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 121510733439179) (lf 16980599021)))) (node (node (node (node (lf 73733) (lf 140204578824415) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 12080783412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325103) (lf 68725718605853)) (node (node (lf 5570256915) (lf 3227941) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 126455917625396) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 9371954918371161194654)) (node (node (lf 18143619751945) (lf 3424599) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 128657893703776) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 1925227)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 1540282755446358038) (lf 131407411994831))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 15302008932) (lf 127005338427555) (lf 127005338427555)) (lf 1564861) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3424565) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 139650191573046) (lf 3288719399) (lf 3288719399)) (lf 58829979639883) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3490145) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846776247694688404) (lf 138555109113976) (lf 846776247694688404) (lf 846776247694688404)) (lf 6510223433) (lf 138004616011947)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 136903762043093) (lf 811059))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802173604) (lf 116558433779736) (lf 828759099802173604) (lf 828759099802173604)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 6641530511650192507012) (lf 3522875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 15301640264) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 15369535652)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 14698586323) (lf 8389501029)) (node (node (lf 2617548835) (lf 11275395112) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 51133398278171) (lf 17114816731))) (node (node (node (lf 1695919) (lf 3277079) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 15906513101) (lf 991335)) (node (node (lf 6241394717) (lf 3539325) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 121510330785941) (lf 1135037413527748780)) (node (node (lf 29139809902627) (lf 15301640199) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 122610245066955) (lf 16980353213))))) (node (node (node (node (node (lf 286739) (lf 210015244632158) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 9224371956933029675162)) (node (node (lf 663569) (lf 3522841) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276495052932) (lf 140202833862871)) (node (node (lf 118209782145171) (lf 3342667) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 6912811049)) (node (node (lf 10537361557) (lf 3473791) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 990910679573217476) (lf 7449960495))) (node (node (node (lf 1220741) (lf 2089209) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 589841) (lf 56628540137507) (lf 56628540137507)) (lf 17114325175) (lf 68725987057693)) (node (node (lf 14161191059) (lf 3408169) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 1035941177349128326) (lf 53332690051153)) (node (node (lf 10330428900450345582600) (lf 3391835) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608782372) (lf 128658162139236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 59930565173291)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 16643981329) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1548465) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3359083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680279) (lf 1728595) (lf 1071986469458493610)) (node (node (lf 53328528777241) (lf 16643981317) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029098) (lf 136904298930389) (lf 1728691))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 126454038577176) (lf 1400875) (lf 1400875)) (lf 14161600707) (lf 69825498701903)) (node (node (lf 1237015) (lf 3277119) (lf 1237015) (lf 1237015)) (node (lf 3288719405) (lf 17046683720) (lf 3288719405) (lf 3288719405)) (lf 7315497035) (lf 56631493189671)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 14430134419) (lf 130307900350669)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 12685107373) (lf 12765570287955625000986) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 17046683655) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 1810525)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 7896026202252887867526) (lf 3391829) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (lf 7449747535) (lf 8121000009)) (node (node (lf 12684894365) (lf 1105925) (lf 12684894365) (lf 12684894365)) (lf 12416622745) (lf 990910679573102740) (lf 69826438324327))) (node (node (node (lf 188423) (lf 2040033) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14362001425) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 123709890978005)) (node (node (lf 12013756563) (lf 3260715) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 119858981978166) (lf 15906250925) (lf 15906250925)) (lf 5436416071) (lf 12986944728738600452128)) (node (node (lf 119307280507029) (lf 3277151) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608667668) (lf 128658296356966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 10805829787) (lf 14228168788) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 122609976533143) (lf 909421))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 17046683665) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 855787295642878112) (lf 9298167940976811344028)) (node (node (lf 99516339626131) (lf 3522871) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 136351925076026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314784459) (lf 106993846205060452603936802)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 5704933395) (lf 7315742821)) (node (node (lf 10805829785) (lf 17046683653) (lf 10805829785) (lf 10805829785)) (lf 9224227823600260169882) (lf 1117015867454570708) (lf 16711884985))) (node (node (node (lf 1433745) (lf 3522835) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 139648178307096) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 47832447000599) (lf 3178821) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702697) (lf 125358553464916) (lf 11879702697) (lf 11879702697)) (lf 7315497029) (lf 15973802150)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 1744981) (lf 139104127590605)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 122610379350219) (lf 1711436585126035516)))) (node (node (node (node (lf 1597603) (lf 17114718431) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 11274616849) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732412989545260630046) (lf 53332555816989)) (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 31337759301653) (lf 3539285) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (lf 7449731143) (lf 598057)) (node (node (lf 14832607389) (lf 1187973) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 47834326425623) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15033171985) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 128655075131446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 15101321433)) (node (node (lf 119307817394325) (lf 3408225) (lf 119307817394325) (lf 119307817394325)) (node (lf 846777897163571364) (lf 136355146301546) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750395977) (lf 138004750246123)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 999917878962077846) (lf 893009))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 100065759117336) (lf 97318121824393) (lf 97318121824393)) (lf 6644342851) (lf 1826911)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 14362001480) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530086) (lf 6107586627) (lf 68726792478821)) (node (node (lf 15100813465) (lf 1187975) (lf 15100813465) (lf 15100813465)) (lf 68723570860085) (lf 1794139) (lf 16980599003))) (node (node (node (lf 1695879) (lf 3162391) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 11274879016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681079912863791333380) (lf 69825364418591)) (node (node (lf 84023517438318590189256710) (lf 3227975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 14832738507) (lf 843877)) (node (node (lf 6241361947) (lf 3441021) (lf 6241361947) (lf 6241361947)) (lf 11511308765289750265880) (lf 1531270608053633044) (lf 1067481769849749676)) (node (node (lf 12013887651) (lf 14630838362) (lf 12013887651) (lf 12013887651)) (lf 12685058221) (lf 121510733439131) (lf 139105067180221)))) (node (node (node (node (lf 172037) (lf 1148555359906676926) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 12214255633) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 53332555767885)) (node (node (lf 82814444134824463330082835) (lf 3309861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 128654940913716) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 9371954918371161129118)) (node (node (lf 31338296188949) (lf 3473751) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638579221) (lf 136354475212896) (lf 31339638579221) (lf 31339638579221)) (lf 16040730831) (lf 61030211084387)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 1540278906820018198) (lf 131407411994799))) (node (node (node (lf 79791760605864921497911300) (lf 3260675) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 15435874321) (lf 127005875298467) (lf 127005875298467)) (lf 1564857) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 3473717) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 12482838586) (lf 4228259887) (lf 4228259887)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553310987325458780586000) (lf 130307900137643)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 119311441764505) (lf 679987))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 117657945423896) (lf 792726454291169416) (lf 792726454291169416)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 7822122132367603810436) (lf 3277117) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 15435874376) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 129757741613220)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 14295916739) (lf 8389501005)) (node (node (lf 2885984291) (lf 12080021511) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 51133398212635) (lf 17114816699))) (node (node (node (lf 927837191354318982) (lf 3375385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 123156577386536) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 100615985504407) (lf 3424585) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 14832738501) (lf 843849)) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 121510599237829) (lf 1957999)) (node (node (lf 29140078338083) (lf 15301927012) (lf 29140078338083) (lf 29140078338083)) (lf 16980091037) (lf 122610245066907) (lf 139104127525053))))))
set_option maxRecDepth 524288 in
private def p2477626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcac44888631172072c03588510cce302e4bf8bc8980b18842bc4bc98f16201a5c0c85112fe201a151c39106160f945b6844f078a0cdc3f182a305a21ed60f7828a8757222c4b78878849f000c20389b10236068c073804b0042007c000898d138e093c4d180f9181e21e44cf8839111605441d58c02849f039c0d18347138e008400f8c05138e101c0a4824f0d4a1ed44e7840d134e2db43ec88308f6b101c0e18149170226d43da83a7134e1f7c5b64b81932a263c2b1868d0fba181c30685b90382207c23284f70a422e0426d48a792ca21de4ba89728f6b208c3e689cb12ca185442489730fd9093e0258993000226e40e58891106a22240a8840d1052273a001c9b11792271c001811b0346039c0258001131a305c4d180f910ee21e443d8835107220f4448888b10ca054412781528f3316f43e842c18712302a127c04b1326008400f801d0f32266c60d89c10396209c4e7865d0582267c17c832b117222ec428884912fe229c40887b5049d0b0641389cf132a263c4c98021003a006c4c68bc5181e090411f842516ae01fc28384a300d616d42de89ad178e24344878851109225fc45388110582093a60dc021003e1b8c41389cf183626e432e8c1f133e0be419588b910a225fc3c48810983f0e144c78309178a303c16e824503da10f419b4c1b8042007c2e08c1b183b0dfc3e8479987121e644e08c0b84720d6c5f084a116a11e6602589930042007c4c68827139e072c32e8799133e0be419588b910a225fc408879718151e664ca898f1326006c4c68bc5181e08d4118842516ae01fc283806b0f3220444bf8851121a2f1c4d68bbd0b7a149c2da4bc78046007c5e34c1b933e306c17c832a983722e4428897f0f12202260bcc17179b2f344cd4c198ab616d260bcc17133e008c00f8bed104e17042de89cf137226b441589cb0c4215e4486891110a2212c4bf897710121ebc3f44c178042007c17b832b182b0d24600cb7511712f26001811b0346039c0258001131a30044d180f910f220e444581510dfa2f244e04c118cba202a606c6570b652f265e48c0c981f0c241bc8358979308e45fc899f05f2008400f8239179130066008c0d8e2a266a603c68f0b7130065f782f505ee0bfc4cf89a7071a0f9419b8213137a1c3c4d44bef86922f5660888c485871dfc37740038236068c0738bcd17de03bc00182c28457157460640039346266c10f804b000600044c68407059208ac4508839111605441d583a706ba0e244e3802117f2267c5e8cc01064d0b0e07381a302362f345f780ef1346266c10f8021003e2f544e38389178a0d741ad899f05ea0c444d38bd1065e0b0c45c89c110a21bbc4bf877f103220244e74bd581ce068c08d8bcd17de03bc4d1899b181e0bd410f804b132600044c68bf906be267c17c89a702a22f54218888b0a0e273c41c88630f9a01ac4b182cb180d303e08d8bcd17de03bc6074c1397f62022608c85112c61f32607c9a31336087c0738021003e2f265fc8c049147135c30642c38096264c010801f000600044c6832f1172214446a8919075a0b0c11588a1114620e441e888b10ca054c5e4806a981b18bc3034c0b8f3201aa427c84f11852fbe4d88bcd133605240738c09138e087c60589c10226263c4ca801b0082070c1cd826305de2fba605c6ff1351302638989a8980f21444bf8808980b267c601c32b180322ec4248bff92ca1f325fec3fd00b92fee5f487cc97f30c241bd835a97ef213448a4bf586562fce48a893f11812fc64ba890e97df26544c787d10de6110425185a7038201fa5f6c3950fa12fae1c6821304b92fa64b18be7930225fa5f2c68d0b712f8e30a87ec97c3263c00d8bdf862a0c4c00c4bdd92c2228a5edc3ad17b3214446a4bd586222f541af4bd7932a263c1c2835d084a108c03f4bd5932a263c217842d00fd2f4e010801f06552f461eb882b13952f3e48e896913092f3638b89a8979701ac24d886511ef258447b4bc98aa219ac24a8598978f152c2bb4ba1974222ea5e2c30906fe0d6a457c94d115d2f0e17c83d7064d2f063af8761009d2efe1fb805c977b156c2de85b29777115427184c108ee2ee6481896d11dd2ede36e86db0a02120a5d4c52917512ed63d3852900fd2ece143874a97631afc3a7872e975f1afc3ab872c975b25c44a3c981128d2eae2928ba985c201fa5d3c4f9055601725d2c35f06ae0e2c0864ba38f8e0ee43034ba192ea25925cfc0f301e22d925ceca6301862a625cdc0b50ae92e6621a8697103d2e5e0b38606972b03bc1a54b9388ea15ca5c8cb8d12312e3e42488bb06512e36428890c971715ac2b48018971318f402e4b8787ea2dc25c2c317063200625c1c7450e960ad427c805c97031e8c3d0807e96ff218c5bec04f16f720e442b48339066002a5bcc4d70e912dde005804f106625b442a4b75930223125b9c90312da242a5b8c76d0ed601725b7c4d50d22180a5b6c30b07ca0f225b5c40d10112da623a8ada96cf13442354b65844e08a45b1c00b00d620dc4b7886296c320e45afc86300d52d763f48b5b909625da5acc4610e852d5e2b2856700312d5611986f296a7040c2da4b5184721bca5a7c47f0b152d36103833a9697084c36e4b498dfa2a725a3c6fd15e12d165a28b290dee2cc25a2c7090dfa2c925a1c0270146061c0b4806d00b9) (ReplayFast.packedGroup 6 0x26b44d48c230c422f3629e8911171a1aaa4cac397131f17143e8493380d6105c433894d11cd2456010801f05ee300a287c50d0a1d00060008c09138d22ee177844e90d7008c00f8c04908f0c2c1f28336874b24cc001c06b108e21aa000c00301de268c073800102360e92445c3d7075d0e961b08021003e0e944cf882f1056209c41c89b91396273c4d3866305f20f5c19688bb109226a449b853d0d610e9660b8407105e209c4dc888b139d000600180ef0002039c1d248d58aa219642f343a5874a212e41789b8874b268c42587cf1056209c41c89cb139e269c33183a5133e303c2038bcd0581212e47289a2874b008417c83d7178622e445e8851109623544bf8977075e0ecc40387eb080e099c3bf87830e9a0d644e287c50e890d1e2b183a4800726c4001811b068e17042de89b9135a26a4011801f1056272c310853d187e15e247dc90f109b25d449b434786c21f4200dc45f094d000e4d880e70046007c00e801b0b8216f44dc89ad135220ac41389cb0006273a00dc8fb1362039c011801f105e20ac4dc89cb003626b43108579122a213446087d10042007c1c283911346267c1a3832a8037209c4e7882b139620bc4dc8995131e008c00e855b177a16d432b848d0a4e26a429e84b511fe212c49c86ab0c1e18542c389b508be1a3c253807f0036268c1208bd68037263c00d840d134e2e1447ec7e50f911e5e3cb880691f726c40738023003e0074417882b104e26e44e589cf11f616f44d689a90007188429e8579121e212447e8937096a1aac24686570cba000c2dc48fb8046007c00e89a90a7a23ec4d686210af2243c42488fd126e12d4355848d0cae16da47dc53d004600742ad8bbd0b6a195c24684b5184e23ea612c2f706552f860b383ce91cb0e143e8404b96b61fb2001c5631369000600180e7000203bc4d188e50096271a4c6c427181d239600080ef13460524073898d080e305c4cf838510720d644d382f50f8a1f1c5f08021003e20bc41589b913960f5c472832c96b72d6c45e498d931a209c4e74bf996b624424c6c003000220bc4dc888b8cc6202c4bf8851126a1ac429e89a89073106c612480d84721bba1a2c311086230c2160c6631015000600083450006039c025c04b06ea0dcc4cd899f17f208e44e087031351012e00f801d1875000602581a3000226341a2834101f221e441c888b02a605444d8800301ce271c4068407074e305c4cf832f06de266c16089c1105e20ac41389b91396273c32e86150f121ab4621c80711032f9c49a432f8042007c00e8127065e20f66198880901b271c02581a3000226341a2834101f221e441c888b02a621ec41e886500062032620c2dd00fd30fe48886b3171b212c49c480d93262634417882b104e26e44e589cf0cba1854356893510a225fc406878b0f1a01aa442cb8d12fd0d164d880030346268c1a283431109143e2878806910b007c00e88851876271a619c975117522160258993003e0074000898d105e209c4dc89cf082610340a8888b1072218c0358667179225fc428887f024d0e9633e85b2868b000c0d1801f003a30cc1a2812710fe2214428884d12fe25ac61f89b91882273c41383a49883012c4c98001131a202c40486670cba0b2c6154c3f905e0e9261ec39b0fa130ce00180e7003e007461989cf104e271c1b68c3b8f9a049c4b58c39927e2212619c023003e30cc1b4836506da266c4cf89c7105e20ac4dc89cb187226b43108579121a243c48888511092212c4bf893712ee202435987b10fd130e62de8bec9867008c00f801d024e21fc440888510a2212442688c512fe243c4b58c328dd31e3c3744c379096259a444c96d111130d64058519101130ce40583490f9a195c3df89c70aee2ef44d64c318fbe0f22615c06b02a6218c614c96f11150e963e689c68007068c073811b000603bc1d24c0b86220fac1e443a59346302c4dc83a5080e109c4e786631852271c41589cb10162f364bf885111720e1420d89a7087a00845e1899f06122f1419b8bcd0472084c4e086f7137930a63318c28874b26e44d181490042007c1d289c7070a305c1ac899f05ea1f143e3831117c2269c41589cb07ae0cac472c8bd109625dc3f587ed0c1e18543a889b5138a135c30543a5934626e41d287cd12c621444bf81490096000461589a702a2222c41c88e5185e273c331880b100e0b3420b4c2f86221f7c1ac8c2d888a0f22615c9cb0f9a259442488bb00422f0c607899e874b012c4c98021003e00044c688230f9a273c4b189650cc62144424897f1176202c40382cd0f1601ac4318c0f1072267c445832b065e0e940a84c0b8096264c00086a50396224441a886111120544605815298531f345f4880a9817302c41789c69817302c61445178b32145c4034c0b9326263441487cd139e258c336840f10a2302c0354c2990521f344e789630cda309e428897f1015309618883589847008c00f8c1a9843084c36d4c1f8902017260dc5490aed305e184837f06b10a8e34584d50c19093e3b8805c8007000c20389b10236068c073804b0042007c000898d049e0a8c4d180f9070a303c43c8359133e20e417a832b111623040a9884d122a2f1c3cc89ac8547101c08d81c30346052402589930042007c000898d068e209c4e7840d0826269c0a882a31112222c4cf88351072)) (q (ReplayFast.packedGroup 6 0x26243f488070e9a1dfc68f4d538eba354a488c9691221354e23a8d518ae62d765ae89109a9f25dc3f44d4b94a2198c6664d47948a352c4ea8cd50c1e351c516862f104e28e4526875114a2198c61f8cb49a8f29146a5805500a215bc6a34d4d83da2e2a6a5c9d519aa183c3198a39104229443c18663100e35264bf8981126a33345144cd197161f22441c969110527566688a49105627526a3c82f0ca927566688a49105e28c46688a4900a2015432a85bd13a923fe4b488fe9a8b05ec3564d4381a60ce2467c8ed119d347e3e487430e8a135c0fb8d1e9a831f2c4184d3f80da014469ec0af02d134ee3e48bdf932e275c5ef4d39802a128408585b89a6f1d743f44d3586221f22699c399089d34c60858c7301520f22697cbe9100d34b618d87c89a4b1fa469289769a5708cc3774d298fc61f2266ac05100aa33543288d2799a220bc5244d2592d224742cc4d238e262922690c95512a5347e5c282889a3b124c66686530b31346e18787c89a33156c2d84d178f12124c68acc27100d15b600980170ad92e7e1a58b9f06912196432806a9a2712bc3554d118cba1aac3d988069a1f01ac433894d112e0722686c6b31a1724fc49e4d098ea21fa2683c01502ce32aa680c60f190921264248d009a0b17dc3e44d038f8e135c5bc83c30c1934064b987e899ff11fc36c4cfd8aba1f2267dc551197d012e025832690a324644288cf992e21fb2040c08119ef334467ac827149133ce3a686da99c30f5c3f6484181ce02ca351c3d10fd9194e602893481030204329807100da1a8431786a28d0f01b44eb812d0142042a040c0810d0e338432986570c1e01c403686b50d3e17bc2f985f1108229242de8cf2929f25fc4c0894e99e7294452687d107360e4421f8445143a33cc4bf885112e21fb43f483d70e9a1d745128a3d0792331c36d4cf3944201bc4eb8807101632d43bf8789081a29145208a250dde2ecc1214cf18f5a1d0a4eac9d50fa1336e18583c893ab0e6c473ca190e2e28a2420c68700e201b435a869f0be217cc2f78081144233845268a510ca6195c307884111ce10fc22287cd00de014c4b1896510a221244bf8973100e202c3f4877f081a1d3451283c907960c5c3a1828a91cf194c0408a2110821a1c6708a4d14a2195c30787cd011a022c4b1896510a221244bf897310161fb420383d1089d2106045808906c20d9c1b68a1d142a16fc06c814681031a1c5288ce1149a194c2ad86570c1e0234045807100da336c1b086b514721a7c2f880810fda0f44227841b144a0f5c6778a1c81030d044ea808d01160204029805112e225cc428884912fe24dc403880b0d561ab416684070a1e067c227806b10ce2104473841707461014677c3090f9133a65eb87ec99b7336c67487cd149133b65eb880699b71a1c6708a4d14a2195c307808d011601c4036896312ca2144424897f12e6202c3f6840707a21ad434f844f0be617c41bc8a1d07ae336c5124ceb8dfa2902674c65319cf16f44724ce590ee24da671c08b0112040c1c5814499c3194c038806d0c72190c34f4cdf86261f22343c68700a2015434688230ca13376109826499b70c441e4465399aa194a66cc77f100d335e3c4880699ab20ac669ca4919a31c4c5144ccf81860caa666c53d0d55332e1a48cc9930a23264b488c8928725a44a14b8d82060e0c0a24653971a015402886550cfa194a663c053132e07c410b4cc5924224fc4664cc3923625d44ac4b918a92124c23a8599172215ca5c6c07100da015402886b50d42208c32a49678f9a1ab45c68966998330144b14cbf81de167265ec5490ae532ee600834a997302340448cb7871231ba65ac783100d32ce2b581689963101c4054caf8e1628a2656c5490ae932ae26d860c99531e0c6524ca794a23296331880699470dfc184833699430234044838904c9327e2a98832993b18843f44c9b861a0c3c00c487f918a260443f4c9985fe1f0264bc7d9078d32563bf86ec906f25bc41b4b7f96fe01aa649c0ef0b3d324617b834a991f1cd439784e7098132361ca8264991702fc1944c1b8186306a42ac855009d32261b387cc990f0234045836106ce113c20d8a20914f229c3e64c8596ba259a641c5491903030c2ba4b6196c2215a41ac3730f9920ce41a883298ff124c2cc4c7d92d62fdc2ba4c7b81860ca2151c7e10ac60a8a63cc26f04e6179c2f2814b029e12fc25d8b7696e72dcc260490392da240a244c46109ea122263bc55d0c0d31d63f6897110a225fc5b54c738156042a638c38118df08e41314bfd87fe2ff227dc4fd09f61b62636c38106ad31ae594870b15c531a638b8ae298cf13fc2414c6595b6170456b4c6398c629dc3868adc98c71c5c3858a8098c32c242de8af898bf317c56f87111505317e37c86fb14ed31763e987d7167e19745894b898c7e2e2262dc3fb067130662df8c1898b30bc41324c5784620d6a62ac45f0db924064aa890098a71d3436c4c51843e1bd2627c23f06b5313632c86ac989710341604c4993521c4c4254c47843e1bba622c8511232166261fc7e917af2f9c4b8484b938e31144258c3f00022664415882717ad31164e38001133226c42e287d1187f00041ce89989877124c3318c318582309e5e78598981325a448e4c05930224625ebc9cb139e198c5eb87d0980722144034bd78b96) (q (ReplayFast.packedGroup 6 0x2e124c5c07f0a5614a45aa8b571a7235f2461cad511861c4c57a48c395aa1bfc578870b15de23143ba8d85155627bc51689af073620ac41788271b1a2bdc5768af915262dec1e883e907ce01744618ae9194a260c4ba89730fda1fac30a874d15d61b6436d847d041236e2461c2f70fa227bc51689af0b8a2974020836504ca098c60081fb1abe1bac07383270b72230c32b88ed1316201a5bdc82b15ee209c57c8ad5073620bc5768d851b7e1f4429e86ff15e21dd44f78a2d135e113c0e18b7b15d2198c6528ded91021ac25bdc82f073617140208b7a929725544a5497f8ed21cec3b3879d12fe0f2a6f5c413101137a6108826492ff01fc0ab805c918b25fc2238de915f2360c56a871315ea20ac4178af715da36fc4624dd98e7e182a4bfc97f1bcd370e1b083671b8522f64b488bc9b9f19b45754dc584221b6a4a4c975129125fe3ba89ef145a26bc413882b105e2be457b8aed1b7e2b5437f870b15e22bbc6e286ef0dda0f441f483e7046601746d18af30ea21fac4b8898112fe201c652865d15d22bac2508db9970a334262ac2510ddd218e3318dc090af37743c9806b10c625bc42b8dd90eb61d6402747758efe1dd42238de915f21e243c18af115e61f8c462c9ef135e1bbc3768daf04a22b543858aef18aa35f23bac8c507d62bdc3d783d10efe11243ba8af90f062bcc3f183e9145a26bc1f3805d15aa1c2c5778da38ece1d0c27a86d88eeb3614555882715ea1dd448cc7cd1b462592462c77f1b0a2aac6f48af90f121e0c5788af31bd6373c4178ae915ea24641b08399071a29744628a9292331dfc6f48af90f122bc43c18af31bd620bc57a870915de373c5748d851556113c6c681d7152629741b388c5906a03bc4b18981118a24646dc4deb8fc6379c6e2c9ef145a26bc1cd844f0dde1bb46d782370fa235f4250849f1b8937a64138de795ea37963898ad49bc706e41e44de18aa22ba25e0c27f078d2d863c5878d1782375c5b08dd890c321840354bc19bae37745e04ddf85560a2a6eec6271bb70f7c3f64dd98fd61fa41ef83dd0c4a013a165c2cd05960d226ebc4151bab19a44054bc196c22f0205fc0bf07be0ca26e9c181065137460f783c69b9f27bc51689af0efe1e2457886ed0dde128c2508237046601fc00c868903a2058408281c090bb013c498885c9b9b19b46e5c5510b3137263a887ea9b8f18545754dc580fe073c2e84dc39b1a2a4a49dc95312aa24ea6e0c2f701de0d941a68cc50b4135f65c280191afa0f226dfc7e50fc62bac6decaf31b23197430a8d8f996a34c65eb8d0896f7098c6c7844f046e1f1c5c28d3109421bb42dc81b31b2120de41b800a916f185468442eb85d6013c5bd88b691e325844784dbb857e0af41a44d9f83f6367a6dcc77f0dde1bb410f848d069a1efc2cf4db792d224742ce4db38efe20146d94db58146061c0714db38b4212343784db183de08726d7c1f503e60f1a6d6c77f1b5712343764da98c2a1fa2600c2f704ca098c0fd821f064e30041a64da7979e32fa6d2cbd70fd5368e4ba89730fd536863bf881e96af2d545ab4d9f8e9a1b826cec7c30b65366e27c87789b3319746cbc78f100d36563e38b571b270a1c1e34d918a5601fa6c7c3c91b0e113a6c6c213108d34c60d884491a61362e346881e9b13158c3e44d87835e06140ec4d8587020c441ab82391b072bc46c0c6ff15a935fe2a88aea97070f3c1e3818917051dd61b0836715260f9422747738ee6016c3ba4d7d81621f2247ac96d11e935ee3f087449af308e41ab4d7785fe10341d74d75847e0d7a6b9c05900ae1dda6b8c1bb037e2ef26a2c9771272189c6a287ec9adf105433b880a99a31f94668442f885e2ea2323c6490c8e01726b6c6610d62142c2cc4d6b888a10f41ab4d6986760cdc0c980de9acf109407f83589acb1f743f28ad29ac72c5c3ef8ac4976f2edc6b0c02b0db9357e014820916ad25664ac87c09abb082436d4c41807231026adc0270056162a6acc54b172520f641e83289aaf0be417b8aa69a9b156c2de85889a97282403f4d49837616e2696c015002e34b2234c6070c1211a426d4cc38d7a1afc5974c999932330c65f486192da21826a3c46109b5347e3e08cc30b313356210881e994f01ac07a8867129a21f25d2c2f9064d24f6218835e921f0bdc5ca484d987e32923ffc7570fd117de3a687e886670ccc36e45f58bea290437f8a288beb24f44108d4719aa1f8449e884d0f8e265c4eb8b8b0bea17dc3ff8a250ad620bc51c89d50b2201b43078a510cc63524625880b1442101c11f8ba48fff0a1c3a487ff0799213666a893d0c72329c4178a391a8e1f844ea80810c1e1f2442684d70c1a34fc3fc8d02909b28f451685490b22275c0388a29094a11d437685730f36243c4268d4a9937265c4eb8c9a927b329c4178a391a8e33543f089d50102014402a860f149a19542ae87c91a3e16440378053132e275c0388a29094a1bb43cd893d14a1347e3f0805300aa135c3068d3f0efa340a653cd47105e28e466a89d500de014c4cb89d70c1e355c52686390eca28b436c86db0a9211b42b9890d130225fc68f877f0f36329a68fc7e10dde353468f4d579a8e20bc51c8cd513aa01bc0298051132e275c02a860f0fce19542ae8a29127a35564138a50927b1f843318ccd126e24f44ba893f12e6) (ReplayFast.packedGroup 6 0x370e34a869700212e0e1438b829b7f14ec29a8b7e9b732c0c58087810e5d36d606d83f9067136c607785a09b2b2c8c30a8b169b1b01c4036869e9b0f06cc0ec4d8589021b7a6bec2db05be07e26bac23d0de9359e03e85231acb1d2c4b682889ac7149c291846a9ac300ec01b85b49abf299c37f8a5a9a8f2c7430a8b108eaf2cec3ab8b2c9a732d0c65a8ab69a0f1e043964c13837205a2605c07100da1a82014c0291ac12d0e206880a942314ac3d6869d80f21a8234cc69d00f61a62506c07700e61a82504c55f0f91280e0de810c93ff06f408849fb8e1a1c5459449f7861a1f22012c089004927ce3a8875d164d27be2ae847f09ae16343a1896d0c161d9c5a149eb9632185458649e594c203bc55749e195f6185457e49cd802e07dc26c874a92bf257c4e687e893bb275c3288586805700ac23f89b693af162c0ca8586932f0c3c2b087c88103020431b899693a3041c1ac49cd8fd60f5c54c8615152d2726230847b13412606009830f1301270e67087e90eba2a6a4ddcb5b0fd526de18d803700720d724d9c60b134201640b449a5807600e437a45978b2e0d324d0c74312da1df24b4c1ef12d1265e2f7863b12da01724c0c0d312eb0cec19c82b10431257e4af87e892df135c235496d8e860aac3a54969854e085a4b0cb59090213643a1495f958e1854562495d8aca34e24adc7e51a0d00664d9801892b326bc4ac4957934a255a4aac9cd12a925364dd894c928327244a0493f93a224fa498c9ab126124ae4d0892a924f270c4934925937e2492490c99d124124264db890891d7106c605407f932e23aa01ac02918250096012803480830094020403d810600f201fc083007d00f6016803c807f00b401f4011802201fa007c00f00fd0036006807e803327cc00c495993de00624abc9e5003125565068018929b27ec00c49419412006249fca11003124c64f580189257278400c492794060062492c9ff003124864ee8018921327dc00c48eb93ae006203ac075003101ce0398018807700ec00c40398072006203bc077003100de01b8018809f23ac027400b91d6002a035c93100d5210e498884290b7253442d4845929a211241fc94d107d20ee4b0883a91a72584469489d92c2227243dc96110f521ce4b0887290a72584429490592de2412455c96f1155226e4b7889a90e325bc43848e392da238a454c96d115121a64b4886891db25d44ac48dd92ea249a46bc97511ad219e4c08866916b2604492409f91da027a459c8ed11b9221e476888690bf24fc42f4899927e24aa437c93f124113ce4aa84f2859f255416742a192aa0a820f5c95503d51f064af87c090db25743e0486992b61f02433c9570f811b3e4a086ce89e7242427942cf916a0b3a150c8b3054107ae44c81ea813f21bc04f485f90da027a035c86900d5216e433806a809f217c027485990b2013a422c85b009d002e422800a9087210c005483f907e002a41dc83b00152ece3f18bb297071f8c5c14b6580622d9269cc0111a71341e2b58d069a071f8c3a24ce38fc2340a617c431185d1ba636286e8885f00ec2174cd1862635d264ac3831acd31ce38a8c68922b0d9c48a4c0b8fb2302a5dac03b176903de01780f6839302140e441cb810a072a063c01f018d0816010820481f300bc07c40f5805e03d2116c0310459125e0198496893700cc24d44998066126223bc02308ed2eee0118bba88f3008c23c453f810e14fa5b7c7e116dd00f600e803c807f007401f4ba38f8a2e8a633c7db0f91304e1538db098030e444234bef871a36325ccc5c519c5006e01d801a8a8b00ac63344a9806e31ca047c08f0a89129601d84a4894f00ec25444878076129a021c02b090d00d601a80428a871f7c5cc40dd811e150a013c02701b9038601380e081bf009c06f40e3804e038a179c08d05e5010601a804083b3022c0ec4ba980762ea2085c0370215043601b810c821f00dc08742478072091a121c0390485044601b8110890700ac24140e5804e0392124c0390491091601c824496f31f845bc448580561212245c02b09150876014821c843300a410c421b8052086a10bc029042d2eae0458d869717009c6da4b8589ea351a5bdcd651ac51226015848896af0c446bc498b89461bd24b9c94f1011231626a87428eeb1dd421f88c515ea360c2108af908362aac20389731b1a370c54982f718261dfc377821f17dd25fe1a48cc9101125ce4628af512a71c24577491d89aa1e743a148c59b061dd421f841b1556108457c89ef145a107420f807f080e28ac4d689ed135e20ac4178af715da36fc4618d8d152623144b4891d12a620244c1897512e625fc24684a3093e2ba45c286630f92151c2cc497f93de28b44d786ed16aa2eac295879d15e63424307861515d62e2c30149538eea27bc516841d083e01fc2108af91b0620ac57b882f15da230c21f87d11b7e110c21e89af0efe1e0c64a86ef15e61484251849f04661d2c6d185d1170a006466883c104fe017432580c9033123164bb898516c22022461caef0e162b523bacd8513de28b44d78775118a2b5437f8af111860b9417787130e162bd4577839b0fa2111c415882f104e2bdc5768af90a7a36fc4bf8ae9194a261c4aa89530f721d3436c86db041209446be845f0de525fe2e2898b00f61eac4bf8d950db609443798d290942)))) (q (q (ReplayFast.packedGroup 6 0xbe41ea8c8a9d9f021c04280830d66049c44189389d9b31cc765ca871d931c4c53b4e858ac6040c1ac835d19a20c5412089b71d0a12846034ec78392224c29d8b7c9d8b07246df86b29d870f643f5829707593b06208840f16bd388617f8e209d7f202c20784110fda1fa4355850f07b213ac5bf492b943a0034008800f12553af636688329d7321dc6704e598ab6040c1ae835906260c5472c89b69b8f18846e34dfb946a143c356886102f237ea759c65d0a1e1aac5af8b7d106e13842ab85e49d47185432e8ce117ae202a726c1a3012e054a65dc8a719c124b60d28e9e8c5b18b4422892c97b7172c52f8a35133221644228873111e3a8a5c7c32d012a031a46cc00f1281212e73782f907ae33843f5862517b6001440589851306262445e88d71a162f4c5d283af075a07f451a883d90ba3af2002cce10c1e1f2c17c83d70cc620f44258005143e28bc2de8d4d1d1202d45c7484b90962f4c65d89a2800b19a41eb87eb17b633843128e6f05f23acc4228005005e278c447834b02a6231c46b83ae907b338435486630cae183c17c83d71d7223640418a2f1c9a35345de8a13016a039c41e812491b3338435486630cd2195c1eb87eb17b6189473782f91d662114002802f005a27c44478e4d02a627641d7812511062362737c2f907ae39ba75ece9f11623af248ac91513453af60328ebb8ea209da75cc32f136239344cc4ea39d46031c0a9832d034607f42d0859d08b220ea737cddd12ee25c445e8bd91cdd3ade51589ad0bae0be41eb8eb7101626144c188bd119221dc46b834b19c20ebc0d186251d3d3ade4f68a2b135a175c17c86631d6630ac574887714ba158c2e28e889d6b37745ad80be9857199c33482f907ae3acc4bb8971117a2f645f38329075e0eb440480b718553ace333866905f20f5c67087eb0c4a2f6c5be8b5f0f1a20244c28983117a235c74f83ae97b70be45ed45378c4a14da6b6c87911262d7c0e48d6c983316fc60c4eb18b42166404c80f49d5f02d41964ead812615542ce4d6d8d6235b4285855501ea1682100c20106593aae05a824d849a0cb260cc10306b230641ae8313062a161c22f80388973103c20882f907ae199c402886516be20ec5be8e6d09721d64365872c94bf16f42e58a5e8e4f1c9c13b4001803e0074000812290af2aac52e887b15d11c8e4bb8ce10c4a183c1eb87eb1bba261446c840f08220be45e98ba51c6e0ca442b8e9f03fa215405a89ed076622a46a6827713e21c8c6524ea995ea15742c44ea792d21b6a42bc98511b233843128ddd081e104417c83d7174a38dc74f81fd16fa21741d98b5f1162199c13b8857100d3a965d28e3703fa2dda751c555012e1672750c47f0b0d3a7e17c8e370652211404a888f02a51ca617c897712e222f44348bd9075e0eb40f4872904ee01341008153017a0cb25edce37052e2f6c45c4e9d8e5209da74dc0c5065921ee2b185c51c95145e196857503fa3a42259c54f017a15d2090c6750a2d03e64ed899b142e1f2c17c850f10c22d7c43288d1185221ec1bb80c319020cb42bc8cad0a9e3a4407c81df0766054c0e38a770d6612cc090450f8cce143a238c86108e22d7a74cc78915393a5e3c18a9e88e3215423888369d2b198c73a4e938f062c72748c54d0a9e20da747c46d0db93a3637684a1176d3a2e0f982889d13231c4c1834b1016039c6064e878a922c22742c5631d0608fc2dc868b1ce13a0e11f84a31ce13a060a4860688e3153423885729c0f0d2c1658e0701ed143e28786aa9cff24dc6664b99944228545cc8a309cfb1e0c5934e7b873a0e1452b4e79946a38043564e778a9a1b2c4344e758a921672739c2f907aa03141944e718022003401c4e6f865205cc1d74e6d985222ac13b83b31cd702540a94e698ed21b7a733c1c90d5d30ae1638c2a9ccb148c5c24c7d98fa1f32731c78316d5398623685769cbf188c30f8b7c9c6f0be471b4e5d8f122daa72dcbf30af139662da85b30942127434f807904892fd60618bf51901395e0f786de9cab040c0a04e538cae039c5de45598ab220ea728ca3f14022dfa727c4ab0d5539362ad85bf1c97040c2d94e498d96391e2ab88ec9c8b184c29bc5370d55390e0fd86da9c830dc43e64e3f88da38f636e86d90566085a71dc7c5070638e608183589c6f0f4c10083269c6b0e145544e338a7a2b82707c549130a26244888c091c1e21a2718c8fb0ae5311662289629c5f342c3554e2d8f1238ae6218ccc9c5315dc1958e2788da07ec36e4e25979e201a711c6110ae93886206834a9c3f1b143c788ed1c3b260c4034e1b8a52129270cc55f08fe11aa70bc411081e2dfa70ac2ff1c05384e0a78b769c2320dc43c80f4946b021c04286b0921328d4008800d001e2422707cd0b0b323824355400b88ee002c4794e0988b6142c2ba8573017a12ac2748e089c1b0be44764947916a251c63c872e9c17067404b817102a1382623b88ef11ea20cc36484989c0f21ec4324e059686380e47689829bff1b0c36086bd006615cc6568475017a37fa700c1c9108a225a6ffc499001623e26feca970cb22a526fdc891039137e648284c29bef15442ce4df59bea0dac1b88a8c9beb29c41b38a729be737cc6fa8b0b0cda2bf26fac65d0cc62bea6f9cb231612196458b4c5d98ba2c7a6f8c2ff069137be58f86151625) (q (ReplayFast.packedGroup 6 0x12e44b88bd91222199c20784111d8221946148517017a03140a983b30e4609b4748883b10d2115c2b9472385f233841eb8411018a199c207885b112e25dc45e84b912f6342c76245178972145a354c85715d51a9e31088571b8d08061eb82f906de0ba410089ed0c42030c67083ab96b60ca2174ca2b0c42030c767420185f20dbc75a865d07ae0804670897712f225c445e894b17b212e45e183291c6e1c8a100c2f906de3ad440286670c4a188435389ad05d1013620683ab1cf61aa44bd8d0b11ca1aa44bd8d0b117e25c45f3880712ee302445e840f08221ecc02682011bf6103420383a30c42371c51689af155629743c587891d822bc44388e85018e3ab457447b38d5225ec68588bf12e22f9c40382f907ae25dc45e84b917b222bc40382f90972103c2088cb50f163b0442d88ab112e396478787b30d5d22be31388ae91cb27b43108ccd13d122fe51586211ad922be312878b1c2d1aa6207841107ae33846ee87eb0c4a18844d68a2b13da1d8470b88450f16225c40389891a163b421d5c40f08220f5c17c836f1d6a0eac4bb897112f622f45ec88b517ce342c25c8bc3065238dc40381fd018602dc51589ed196a1e2c7608e171cda186c75943ab85f20dbc75a840f07ae33843f586250c4218544d68a2b13da1d443b08e1710ba1e2c4588807130a260c45e88d7178624b4786432f8ab615746f9424d8aa61662002cecd1dea09340028df30b7a0cbc4f087d0865f197451989f5136a0be41b78eb5185610344728aae800b198c334865d07ae0be42ae832f0d5222bc1b180051cde25dc4b888bd11922f64194834b075e025407b83ab1c9922be73d86631d611aa63318a5f081a39ec3e844b9803e0084196432f8aba19a432e83d705f20dbc75a832f000a25dc4b888bd17b20ca45e18e37075e0eb405b81fd02a6223c4578be710121e343c18276865f0dbc17c8eb507ae257c1978ce112ee25e44b888bd12962f645e98329178638dc05b81fd1e12198c32e8f0b09710cbe402840d05f20dbc75a81130cc6199c32b83d70c1e189435486a7065e264417489e31de627c2174cec11c2e3bf41748761117e34843dc4991943e3bcc517495f881a0be41b78eb502261574331865d0cae0f5c3e783851ab6278c4d18a1f14422ab468c85a30c1e18dc31d8ce100ba25dc4bc8971051e22f44a58bd906522f0c391c0b703fa12e22d1cbbd1a9a0284778424d9dea3b34126872313c2168c4c1887719c2185475d8a608b473b3477a824d0e460e8c4058b43080e257c019802f13ea264430a89f119c215444bb8c090b45257e403878b1016103c2088cb51d9a3bd4126872307ae257c4bb897112f622f45ec8d0b17b635b476088ab0d5a3c3c6874d6d810e02143574bdb92be25ec685840f08221854519885b15b2225c77f495f874633846ee895f0c4a18543b089b51466385a4f0ce7b073a10347518a608e470f5c17c836f1d6a1c8c4c28983117a302443b832917a6338405a80b70c1e189430a8d4d13ea28cc4f08ea50aa63b8443447238ade202c4038cb50f161c8c4fa89e90c2a21f66668ce519c11c8e207841105f20dbc75a8723110622f40008e371b7e21f430a88db99c23394355487d9466236a391c9770e46212e30a8ce0849b3b3477a8e9f10fa26144c18989117a302443b88d71a163c241eb87eb0ec23384312860f1bba15742eb856f05f2093442583af17b63aac2c4424d87ae1fac3b0855d19c2183c3128ddd05f235b452f824c9adb103c20684110aba0f5c17c8d6d049936fe0438dbe9adb172c51a8d6d13322df2126c589016a0934194487d968639ec43e8ebb13b121f65a18e7b10fa3ac2787c04d05f205e40b8832d1e1b0ecc0fe82769d63297c3e8487d968639ec40588070f161e247868c090efe103c20887d10b96284c533885b10fa1bb42468eb09e1b201c3c5880b081e10441eb893912ee37743f587b11e0f28d468786b09d77172c3e84e9f8aba175c7668ef507ae0be41b78eb51e0e26144c18989117a21dc46b8d0b17862f4c71b8ce110961fac0fe86250822103c51a8e9f10aa0ecc4548eba9e0f3b3477a85d71e0d3c2e3cc8a2e9e0f3c1c784c71713d13c1e1b7880b100e15bc65a878b0e46220c45e800111b638be38b8a2691b70dbc5e181fd1c6e0f5c17c8329081e104475a8ec11b7e3bf473686251c5e236a391c40f08220be41b78eb507ae24e44bb8a3519c21fac43087230c4a1d8446088551872000277acecd1dea20ac5444f05891a3c0e2a485989e031bdc599445b88b6126277fc53d0d6205f40e44efd86de322c71b8b7c9df707145bf4ef98b960e743e84ef78cae31da100c2f907a6080277acecd10561c5c5724ef38b7a2ef468c81071de316f42ae8d4d0b0e3b74013845f18ee181402c87e113df148426d49b393de135c4d98ee79dce180a777c82b157532ee3108cba9ddb188c0628cac9dd315ac18a87c88c2f185c7744eeb966e1afc5944ec78d5a1aac0ce8ec682fb14f4666817d0d613ba60a585e69dcf06e43054ee589421bb2733c2410ddd39666df8e66932326444ec89e3070616fc72c4ee384821bd2770c45b0b313b7e11d83569dbb061c051802698d331a45434edb830e163276ccc331d113b5e38a8ec89ba70be46e94ed5818631f2769c7651001374e1ea8dd29da307246df86b09917) (ReplayFast.packedGroup 6 0x6d40864f6b8cda32d27b4c68f0b653d9e24385b89ecb04241af47978cea1e5a79dcc091d29091612282df1e753d862a88f609ec71e3c4044f618cda16727afc66d10153d762a886590b393d6e3108cbc9eb315242cf4f578d8e1b2441d4f558c063d4e29587429ea31e84348881e8397072c7a7c19f0342202a7a6c383020620e21a3c1030b860d1a7a5c2dd04893d260e886ba83cb07940ee83269e8f11bc5bb4f4581de39d27a1c6190fd93d062a586190ae9027e05e809e9e7f18846704f3d913a081279dc2d70e893ce65ee822c9e6f0a1421983ce9e6b03cc1a54f338cea12442cc4f318fb22002797c78310113cb64058c3507493cae32c8cbe90ff048c43f834c9e53090c37a47938f262182793c415069606ac40548af87ba22ba792c41501d60d2a791c6e10e9a3212790c6391e3f15742c64f1d843e098278dc6290fd13a6e2e68e9a99770d9c65d4f1988aa1302789c54b1e253c5e079859c9e2b211446f83e09e27030c5f94f1190ce258a6eac4111ba93c3e0c1817f19593c361db82889a2b19d468a4f0b85de0b8a784c65919993bfe1eb89189dfb14f43594efb846a108c1ae4c85990a1f3277ac41305962022779c2850e891b4e43b87e917e223b43698572937f195430149ab837e06e41e54029935600a438589be937726ec1944d1d8a923472778c9891a163332438c87119993b8643389709dbf1e746b24ed38a46182a4d1c5bb13453b463b4876700b93b3e06c83388ef7016402b877a9d9b1004201805c9d9703bc5374ec587920aa41e74ec38f7a0c9a75dc7df08620f1a75bc2130ed21d9c19b833b0326017275aca39001e00344a64eb386fe0d5a5f9c3d70c320ca45f985749d630e3c4234eaf8d2a1e9440f4ead836a042a755c1ad16bd0b261a582c90699123e2a9848f0b3d3a9611c838904c102de05b82fd0651307e2c4858b032e307a5dfcdb5177d35963e28d649d3f003c00880369d37075c0a34dfb9bf62f0a748c5b50a4e006a747c4810db13a1633888069cf7152c2f34e6f8142009a736c7b318e639b25d0c0c3106a2e84194429383be0a4c13b4e6d905e3b2a68ac78b0922345272cc1e1040939563848a809c6f390c1964cc18a92167466087cc98e71ecc4178c729bf707ec6794d6d8b3212b42bb4d5b930a302473a4b8f83ae2e3a63dc61b0c3a385a615c971116a17925edc8b312f92e3e1c18e54971b2fdc43646798aba18bc2c443a5874a19e25b0c4650a4212925adc82f0f65297e4038cb50f122cba4f0c40f13671e34404424f8ede093a4d7c3b50e5617b2321c6431347156c2c4499d890203724cdc1d70b862e324c8c033005e167a4afc6c511d90f5617c83d51d3524b645f892110aa18943af87e89243189c1ed87ec91e30c4c76f47b38f6629c438b8a9091cb14f466685370d62189c77d447988f223c442c48bf87b222be3b087ea90f730244888e75022a32b2438cce50fd1215e3ea87651d4e1d1241ec46109ea1212402cedd0b191ece00287228e53082c36d47279d1e15ca391ca8b0e2e2b9a354c85310b11a9e2a585728973333457344578d9620ea174c48f04990b1e5458715167d09b62df858883fb1f5476940f983d21c9a026c53f0f710016002802b94fe1c5c56d40059d9a0be477a87e707ae001450b89db005629e43108ce112ee25c44bd8911110622f45ec8be71a16013475183af075a202c1608c351012069c163865714f62d7c6148a7d0ac6052453c8783150a1f84303860d09ee19540b784b302a5013617c8411081a103c539804d0cae19743318a7d14f621ec52980c301f20ca2015c0051dea3b340158ea314fa15744ed899b142e0be40fe880b058230d440486570cd229ec3c687830f1216f468c8bbd10ca2a1454184a101ce2f743f087c9015624840ed8313045a29cc1a78b6110ee231a0feca7d0aba266c50b83d705f226144c188bd10ee235c6708ddd0fd60ebc1d68ec30c1e18943a687510eba05241338859108a2174542889d111e22c43f0874518ee182c29281fd02a6001c04a8205065907f60cd80650d4209dc6a681df1d5d00ae0028ecd081a29cc1c28ef50056198c3cc8a7a80571034539838507ae00ac670897b1a1601366668a768057103453984070fce0e8c307861514fa1574026898310ee1fac3a8875d150a2a043f087c9062a0c4c0158e3c809b15744ce8807196a1dfc54287e10f920c5418989b3136d001677a8ecd000a013475183d705f209b417486570cd2199c33186a70c4233844bb897110ee23245f38809097207f45198a13145e115c2b185c506c63a2225cc02f006227d44ec89f1069e21ec4f141fd85f225c45ec83ad058e0ebc4bb88bd097201ac42d8b5f1162223c394854f1d22054c0fe8e9a8d4f09b417486630cae3a8c57586a906c639bc75b42e987ae0be440589851306262445e887711ae342c25c8ce11bba1fac1d78ec3117e1894310874d10b221cc3ae8aef0db607ec5c7426d9d460f5c17c826d10160ba431082010a2f2d6c67042e986de0ba417c8eb51d4626b44f68c2a84db0dbc17482f91d6a0f5c4c28983117a21dc46b84b9178638dc67087eb075e0eb40fe8625107908061b78c7a809b103402686570cba198c10086a70d52115c13689f513b2278c43d89f088af28cc5098a1f10f628ba136c65d05f20f5c6708977117a))) (q (ReplayFast.packedGroup 6 0x21dc3f4904320762892646ccaf147a02340448c8c99eb101c1a54ceb81b20e4c19d4c8999d61a1e67b868693ab1c4c67a4815a07e353440a80a50f911a1e52886870a8e40642ad8d128d0f2944473806f00da01c43439007125634fc00a801713aa289418d904319723f2c4bb8a49142a30dc41a49d5995e28f4528868700e201bc03688e7200e24ac69f847f002a0c4451089d507720efc77b89771b1a30dc81b8c8914913bde473808d011601443f4860f089e16341cc802693ab32bc51e8a510d0e01c4037806d11ce401c4958d3f08fe00543e28d27147201444ea8d8d0fd2183c30a85870b1a242401386070b7e302a6c6c015145225dc4b88c3717ce201c3bf86ed0942363438c8a4893ab349c51c806f00da01c432b86630cba27547de4d3f8f8a2f7c69f8a211dee289418c8fe89def349c51c806f00da01c4821840d12e23a8c5f389090582202c4ea8ef6a00f32bc51e8c9b08fe2d2a343ca5111ce32bc51e808d01121a1c5129007149232e451090371686260c43b9043143a32361098c8ca0870f5c3f5500791ce32bc51e808d011201bc036807120860d84803504391ce32bc51e89191dfe0f4450e900f8426334e1c683368d0f239c807868719a636366578a3d00e217d46c6858d08fe01fc820c4a516a936366578a3d00a236342e585831696009a6c6c0510fa22fb41cf80268d0f28a44738d27147201bc03680710b2227543e487e51212363430a9041149232e4343500f9a4e28e4514806f00da01c4807859113aa1f243f289091b1a185481f8a4920831fa44bb8c370e3140fe6a680a11779403e5288d27145201bc036807114621a8481d900f12121544689503d8b960e7c3e84d139a4e28e4518866314521fa44bb897b1812342c6898598a01f403c2fa8d22a077349c51c806f00da01c430786151212403e3f2900ea0731f7c3e450378bea349c51c86570cc628c4343cd4d0b7a1f443438bbca06b0c44694503383ea090a2cbc597197d0b0e10f82c2a06315246a9502f8b8a0442816c1ef04310fc61f88800a0570a1c3a24be58ac62f92814c23106ad40666938a3900de01b403886210c2a406451648498c422122813c2f706992f565ea834ca04b23b448d50238876113a810c015004d407e4158a4ca03b33a4404501b993a28b2692c6630a92188469250198aba2422759c3091d65405e3ec8d34a02b158c69a5013811a022413281ed04c540462328486998b198c5ca8cc51b6134ee2bd847f1a75403e0b38c76a01b187430d8b7c939311fc4e4500b802605a20d4c80b03521672804c8af16fd1c66046808900de01b403887cd0e061c3c38c8361148228f450c900798e20994510821306ce24aa802c62b0fd9400e31484730ae54006045808900a2051c0a280a101c5336e3f18cda9fff17943f484b70e9a1d0a7fec0e7182d3fee2b487c89ff31e346f54ff7870235e2090cc0517ce04827fac56b02ce1f943034ff3841a0cf27f8c7e30e853fbe4c28983122221dc7df85729fdb11b46294feb97f23d0269fc0af1a7e3fa618b807e9fcf135c3014fe585121d2a7f1c47309e53f8619d80a11ad1388e2a58e229fbf07143564fdd82ce0f3266eccdd14311d8e3b187e89fb718846a8c7511aa13f6637f8a409faf18643f44fd58c4234227e9c5511c063d7a7e8cdaf04853f3e05680ab0f913f363078c7c9f9702340448239070e098a7e4cbe717913f1e2af8ea09f8b11b436c4fc3843e1bca7e0c147028a02840884fbf88da314c3f44fbd98ee24227ddc76708fa1d0c294846a8f6b106c1bc80571f76061c0c68b6d078a113c3f182d10f6a0cda7ddc37906713ee61ff8b709f6f0fc418583c69f6b1d3c39645978f7e165a7d9c1950a8a3ec600a80de9f5f1f8c14387489f530cec19b81931f513eb6185833707db0fb41f7805c9f570c3419d83370db61b740c985011f530ad402e4fa78e262b7a4abc3170632255a4d9c2bf13653e963f487ed0ebe0f6c42a4fa3913226227d0c2e1087601ec3d54f9d8ab63e727cfc56b0d1e058c3034f9d8b7a161a2acc503032e01722abc5570ab1238e11b86ee8a6f0f5c1ee841711c621520bdc5370d561ab4298817b16fd3e6e510800f001a00444ab4f99861e0c344d2830b1aca3e5e23286ec9da715747698c76940702b45014f958a76187c7bb4f938f8e0d5c1ad81bb02192efe05380e088a70cec0538d68849b114c126402980522efa766c0291d993a7e0148e9e849f00a41274ed180523b4275bc0291d6d307e0148c1e983300a460c4e8380523a0a738c0291ce12e0e0148b8280eb00a403a4a0d80522832040c029010101ce0148072806f00a401b49b7805226da03bc02900ed00e601480389ac300a46b0403b805200ea4d2c0291349191e01486469ad300a46b44bfd80522ff25c4c02917112e9e0148ba680bb00a402e4b7180522dc25c3c029170d3e460cb818b07953e3e28084849f1b19b44034f8b89ea1362786c2a91e193e260c481689f0f0a9c1444f7f80523dfa7c2c82b12823e0e014803900761bf437989269f031f1419c4eab8a1a3aaa7bdc7651ef53dfe3bf8789134a249a7bec339067a0e5410c4f7b9ef620ac4a04f7b8e1224927bcc1e304593dde33186aa9eeb167c28a859c9ee70e0420d8b569ee3109c7b7c38106b9145e28b8bc29de71f8c3cf8ef29edb) (q (ReplayFast.packedGroup 6 0xd42046cbe71949022e3d6874480a30144514408985fe0d3203fc40d1be101c61e880b5067101be009820d1ad101b605a857880ab118c2ad848280a70c5c3e4405180a601546918a151a460144522901f0ea20222028c71913aa01bc029807100a21eb403687c50e8a07dc03f8319051101b650e89d50e320154241807100de01443d68a5114821e246938a390a7a01b404587e10faa2424526865d100e26246858a20811732bc51e807112c21f22028ca1d00aa1c6424189d5195e28f4691806f00a601c436d8051002615840458d290f92023414487e10efe13643a3408b9056022a046ca1d00aa1c642418561011a1f243ea8a4c80a332bc51e85f500a201fc1068a190b7a35343e8839d004d02366938a390a7a275450e80550e32120c5288d230bea01bc03680710ac21f243f089090d3e185481f8a31194a22047bb408b811a022c037806d00a6014464d8bdf03e2085c03f839b063210148114719995e28f46918a1d011a022c0378053002e118438c8a2d10561f1452680890ea229143a482891e1a0c2c1de86db042e0e6c2274719943a117c4ea806f00e21c643d586ed1fb128b66938a39195e28f450e847f145a118c4ea8a511a4611b4037806d00e220ac526853d011218843a88a450f921f84484854b1c6228824b0c55d12c128962ad87c89443197430a86aa943b348c0298055195e28f450a86d8943301c400b81ed094a1bca50ac71910561de238cccaf147a1d343b2871892570c44218835691cf198c3f9c5a1179e0b023f8c30902060df41ad47278026009a38cc08914991a1e00a816886a33fbc652408986a229240448a29191a1c5c50c43518e32349c51c8687203502260448687145a349c51c86210fd225ec685897712220d441b0807100de01b44958687145a349c51c86210e4e28841b28a15200217144138a291462294465e86631c9e3492393c97718120d84038806f00da24ac6938a390682209c528872714321ecc1b78a25173220e40738e948e4f209c528834112e22f9c4bb88bd1222349c51c8621011a022c65c8ca1148207ec3c48809194a101c5cc844f018632041e887bf06590d46038806f00da24ac52483510e3325dc61b871914510d466938a390d0e28b43108ce10fe628941e88c86811302243438a2d1a4e28e4100c62116b902263438a2d1a4e28e43108d4f06a22924038806f00da24ac3438a2d1a4e28e43108c09040228c46418cad142a02d45188a2d1a4e28e40458089073a04f40738e951aa908063938a2500e201bc036892b04021a1c5168d27147218843f880c319023d042a388fd12111fc61a88a490d0e28542e2839d20011c9e1a88a4900e201bc036892b04021a1c5168d2714721884045808907ae0be43f88977122222f419480b50186285439385470a92152c51889090b8a1f240a387dd073e00145284727978607ec6938a390c4232bc3938a3c86a31a1c5168d271472188464242018d0e28b46938a390c4201bc03680710402292450e892b06a228941888a2106ce32121a8c07100de01b41008a49143a24ac4738a150d0e1f9c02980510746101477f807100de01b4495808d01160224028836106ce288418a844f01c60d4409e4a1d8d0e28b46938a390c4232bc51e808d01120c2451087e912ee30dc3e6836106d63372473c687145a349c51c862111ce28741848a2106da3212473c687145a349c51c862106e632121a9c3d71375080617a8687145a349c51c862100de01b4038820100260054052831901560c3c18a8a25125628841eb87f112ee22f41a98a15102b030c1b2832886a732bc51e808b0112014c09e839f042e2eda100cd2714721a1c516862104020c2c51287e912e22f9c1848a2106a601bc1868243104e29445b5877f0f121bbc520420186a6349c51c8687145a18846578a3d00de01b4038892b198e205450a80c30dba11b472d8353198e32bc51e8a19102a28543438a2d00e201bc036892b0dba0bd410083d7144a0c5c188807f0486117c51486f30e0e290240ac6870fce0144071808d01160224029839d027a20541a88311080a113a40ac05101c6022c044806d10290d4e3438a2d1a4e28e43108051011a022c044806f00da01c4646892b01c60e6c132826303f61fa44bb88bd181628541a988e698170bd40618ccf065a0d941eb8a21062228921a9c3530279239e0288c8d01c6022c044806d073e2056800902f02791a1e6938a39195e28f46448a491452239c038806f00da323449585f50d0e290440a8d4d1462124c6c6858d08fe347c5288c0b0cc60e6c69f901300fe344c07385a119ee246a68fccaf147a322452485f5102a239c6a68a310d0e290451484931b1a16342c4807100de01b4646892b011a022468f87c91a763bdc1248fbd8736098a77bccaf147a0234044820903ea097a6c6c55f0ac201fc1cd90129a3f349c51c806f00da01c43ee87df0fb624245128d1f148920566938a391912292451488e7207a01c4037806d191a24ac2fa8687148201440138d8d0ac202943e488150fba1f7c3ed8a311212289452284931a3f154432c82f90d8a347a6c6ca5100e201bc03688e719122924646892b00a2009c00a80a1073634fc689c0131a4e28e4528807100de01b44738c89149232344958687011a02243e882630b7a09245188c0b06b2101c160898319ef) (ReplayFast.packedGroup 6 0x2422848c31506263e12154c1b906220f3c6f182a905153d9684886970d2a206c40b8a150d2e1a5485582411eca0c4c86686f49ecb09041af8f650b5e35d2855c315001a09047b65091a122004c85d90ab086e10e485650aba1760c5440f86eb1ed94246855881f1e1a432c66890cd0b7242443e3803906bd42ae21b8439103242ac8568a1500ee434c870c3550de9437e1eb904317b60eba86ec31300e5436e3088c80a1b3040c1c1835ca1af0f5c6e440278b16275c013412f8b1a04bc2c350d5870e4342869c011093a4242868c439219f03fc1ae50cd894200ea865c10921293d967b2835f1eda425486380369ecb10e47b250c999721bca85bc4a3084a108c85b50c789421bd2862c41b0791430e11c83812183331c7fb50bf801a004449f50bd8a5606fc170800ea177041c2b385b8a17310944b0830906f2108c689835aa16f003c85650b58f3e1e7468950b3913a2162858c4d71fd142be184837b1af142b625084a3001a00ea855c23f001e1e944c550a9802200340078018a1030c241bd9080a14f090474185b89b171f746c550a5832a037a851c05d0902161a850c059031a037435d509f9ad2037c02b8218a13b21dc6d4509b855a0bca84cc5c9200e162284bc20d067542563d287a71a25424e10a8fa90dbd42466e185650b71423e5458aa516962cb2846c4310fbe207a7c3c6831f0d422e1cc81d702811abe62186aea11307d40f8825ea10f0c3c186893e8f2b0b4c17947938f2a1e4a842c3831071420e06a8338a10308e41ad507f8c3217aa83ec3f907ee017283dcd4d1f3a064c280805ca0ef41dc30350798aba31dc83bc60302be133c02e4b9f919221a43638b9ea0eb1f0c3a5896d147141ce2de8d1897831f8c1f98bc0a0e30e243e84e318c2211d47188dc6a0df1f643e4506d84723dc407f8b51176a20321d8c3b507620c1418383db07b22dda835c207066d386e3778e1b0de540364158b06875326144c1894910d20ea43974c7b92ca258c43b8be713c2403463d878b1d0931ee20888bf18f621847d2500d92c62f9c4f0896510ee22fc4058c350ce621845af900d1f4941a6141800ea0cf1bf45804d859afa1bba2bec57d0802100c6c2457d8f8e1f0c19e90670afa093c40050678f8e036c19e506587d20f9c02e506387ea0fcc02e506189762dfa6c2c05d049e361282fc41b06ad417646b8d76a0b70f047ec4fb9963e1844589405180a23ee22acc0510ab13ea60288fa89f5b01447d64fab80a23eaa766c0511d99093e028824e9da301447684eb780a23ada60fc051183d3a0e0288e82970701445c1400f80a2003a006c0510019004602880109b8701446e1464780a2191a217c051085d2ff60288bfc971301445c44bb580a22ed25d3c051174d01060288040975301445d4405d80a201725b8c05116e12e1e0288b86a0b30a7c78a4f118a923c443e64b658a9a153c5b2505780a218ec31b805ca0ab156c2df858aa0a703640c781911d9e1f1c2c4402986fa00a2828c05901bd413e159833c91b3014400888d8a09b1f843a14d4b80a21a443498d4aa097014482586970d2a0032825c0510d2e1a540078dc31281412602886470ef1411e28085030b194116028821318421b742808fa8a07f2fec7af43ed80a20fb2014c05100523b3a81dc2b505660cfa81bc7d51b4540be0288b710e89331e028835b0de6331c37750238a4a407e2b1860d17ca180c80dc18b1a4d406655a86fd1571404e050810a9bc706fc6f150118de61bb416f8242a00f0144320864500b9400631b860a9fd31d243a182db05113f6616c82889f970a7c5be4fbb8cc6345a7dbc52108ca13627dac01709a60a2a7c3c051099e017431a81590c0d3db6083835e9ea308246be4f3780f201f42528f13802a0432786c7a7103d349e0da8d269df7057c1e64ef786da2a32618c54918613b1e08280729d7706ec0594ead93062daa755c40d05fe0d3a74fcced0fd13a2e3d98a8e846b08d46364e7190f61ab2736c23304c1396e08281630165204620688ed130620423ffcced0ffd394614c87b89c9f0bfc6b34e09951e0bfc5464dff89ee136a6e3c6590d5536362a48d679dc21fa26aacac90dee2b2a6a7c60d0c06062c0b44d3f80ae195269dc75d1591349e05481689a472a7468fc6ff1521344e028800d1d3d343e6e38aed0c322c2a244c4890c1a180c67bc18b09fe195266ec1010b652556028800f002200344aa4cc783762ea265cc2df121301444844caf80a21a5c6e1800f001a3e6c01c803706bd32863dd8e08993715246ff4c73849631ca5f9c54b17e52e861b98ba09913200c6444005863a00124e6c7c51399243e1b2890e93a30c544e8464f80a2061c02e464b8c9601643274c8d946a3b1a29bc3df0a6d31ce4018c7297e70be45f94c89863a39b2002c803000913162628fba990f0be47894c41810a343a60cc9c11ca1302e35f8fb497bf156c60c4b998a56359a040c5f1010129463f08f50949b1f8c79b4a49810e3aaa522c7d91f6d24763f0891c94831e6c37a4a3d87023bea321c5bb0c850a5e1888eba81f30a5c07c4a3985ae3a2a518c521202128b60f78f86945302a47564a1d80a2003c0068011124d28660548f6c942b01440068011001e26924eaca8704722cc24b0c051188124260078e7091032bdc5a08e95160d1c663c485f58c42))))) (q (q (q (ReplayFast.packedGroup 6 0x49b61eb8aa084072a4c1018a78a4d7152463f52698c423a7a933c5691dce3d548f68010a4c70bbc9314d93862e364a932c3bb0e91492e18b924aa4c708bc17152618fca180c30384f502be017292fc165079d4976293852b0de9496e18b9141047a003a92cc27d03f1495e18b924ea4ab470c67652538e022a2a928cae11f762c72927c07500ee01cc8c0524d88ae2192925c287079d44be18583e5225d49263108af28bff17fc1e75141a282003a923c7e51f5e01dc922d04d248747b43d6469d80fa1a72094c129089d48d63e29234a48301d403b8073220948fe37b8ac8a47b09041ab4ccb99122a745388a55151a088c3c48369081a332c5b5523b80f6168a678c7e123da3d546785239a2f616ca91bd1f115e147ee8fd8b06a3e347c459952358f8e182c7738d3ca34b1f1c8d2523381fe344a848d0910f9148c60778e20a45f2424689835ca45b149c243522b9a7232d45665229959a322454f40a9815200da913c7b3158d301e2b18c06a44b2b4456386211581487e0de921ea447446459f5221836a16e290fc1b50c093a1e7438af8a43b479c4034f558fc213547aa521b806e00e47b74f538fc213547a95219958e198c561521786120dec19b521585fe0eca909c1891a7948463f084d50cfe180a907c3b3241b0eb40d28152a4172c0465f8a6684ef0ecc1d782c504ed48260ac805ca40f2b0c8fd8ce0a40b1d4477f5203955231fc55a520195e22ba463f8ad4a3f347e45604d7d8f8e35f48a351ff83a604fa8feca35146d47ee57e862115d147e61eb8a92a3ef0bfc55c51f5942a35d44d25163a2c62a9a8f9c0a1006d47c63108b1aa3df0e3419d51ed8e860b6c3a451eb86ce0dcc52b51e995922dac55951e78f1247965658b43156944160068a1d001e44128f1c22f03f147865f38c4aa3bf01e43d6427b8f4609ec6bd51dd82c601ca86ec31521b9476e3ae9042a3b3083c19b51d78dee2aca8ead0431531474e2928b84a3a30f5c1d94d618b6a02846b04e098c0647343054d579aae3822501c7c706be0d5c1be8a02a39f103455551cd8372168a8e5cbe719b14726568840d1575471e41e848509fe180a8e2c00d02d1470e3c48783165d470632b860ca37f0e4419c51bd95660d9c54d51bb84fe1d228c8c1bf232146e63e48319062e35828dbcb0715462aec4878a6ca36b1d241e0860ca3671d4455b5171a2e22c222f7c5ef209a14ac3d651b1959e3384550518f8ad2463a8d7c7c913ee0c3c039518f8fc2005426b918ea35b2b546668aeca35718d402e51a995ae1bfc5805167a346459c3f451a795ee152458351a5861a0c3c6b051a399c246866848a9ea32701ec8c9519f86f645628cecac301de29628cdd07d21ed44d61849134a3332b0457c8c891525463627f848b107a12142ae863b0c1a00548c65197a0fa0ce28cac20f20fa0cfa8c9c07d0875463e8c7860ca32301ec0db8b850c19463e0c5918d836e05a28aac56322a9462e559836d14c946261708742a30f1f945cb915b0c0540563f29014a1af2b3c59b8b3d21ae2a82381c703166945be2a4916ea30b1fb43108dc915e5437e17c90dea30716e42d885c5145145de5699177168146063d58a149d2f3a5c552517f89ea1184241517d959e2cdc55082f90ea2437a8bdcd270c0945e65678b3f19122a828bbcb3b21ae2a928bacacf15420be41d7517395a22d046448aa2a2e32b0c6448a94a2df1d44581516d95c645ae37f8b30a2d300044cc51678ea22b328b2c7511675458e8988ac3197e29627b1c6c51c063d8a8b0d15d1a4632248afcabf0dfe2b2a8aec7b315a5456e5c2846100ed4566184833aa2af2af41b38aa4a2ab1a2c008800d1ac1454e22f84a4a2a31c24567421b84360ada8a7c30918b545363488603229715a42b58076a2932cb43858ae691671c2459f45a38146168a3e0c8b30f813f6e57a8b3d160a15247ed51478ad215ac03a514593e61faa8a1c5a7094944f64f9913d1655450614081f8a27f10cc21a800ea27b1d3c59c513b901620243c491249aab06fc0db86058c0a1f0c304488b8f6635522d1c18702d105162d1907282870be444540e3828605140c680e2a23f447c58451398fae44de5fe8800a26b41f4899c379066d44c65618549158144468888aeea25f0e3c767512d8c4215ca895c39520d544868908ae4a2530e5419b512796822c1c3318b20a227444c57f51259636198c5805123965a1bdc59a51218dfe2cca88fcb2315ce2be459a86211a39447657386ff1669330e6618b270d8a2c9288dcb0916463d6c57c4fdb966e2bd47ed8b1ea2332c143318b1ea22f0fac40051158e122caa889c663163144463108b18a21f2aa437f8ab4a21b2a84885c713152144263848a9a87eb0fd402e510786163b72882c6f71249440e281904ca2030fb477d50ff837606d41e74111836a02a408850fd8c76353287dcb330c322c3a202c05900b610127f3c7e10ad23f9a5cbc56b172d43e6204840b16bd43de109838d067d42fe00790be8b2f246c4638596a1eb32f42b9854b15f5420e02e907d210543ce1038e6ca1a71e6c86950f18f920c34187803aa1df18646a850ed81862a32082c567020a16e2875c209176d43a62368b4aa1cf084c5db50e5841e0cfa871c5b10b66128c0808d12883301ac4748418a1a71f6c40f4e138296384a855c6970d2a) (q (ReplayFast.packedGroup 6 0x36329cfca9d166a2ad43318e0f18954e765638ac322622b4c56686631c3d1e3e8fd8aad152a2c243c792c09c2322bc8218855111222a411441ab8926152445e8c0910d20cb4935859f0d8e1b2405e81ab1c214e6e1068bb6a733084c8228c21176e1f1c3b492cca72f45fc9cad1ed145a1d229c9c191038108a646482ff1aee21a41d68e4d01f208a47554f1d83f63c729c8cb190dee2c6a445c3910736222a9bad37527222c9264dcb3513822c0489285491b1a16642878c9aa7231c2c56f531996822c1c8939318a71f1bdc5955365a6ca4d9a9c6c6f715dd3e4e158805c9ad30c242b585691f264d846b4538b8146061c06f4b9b85ea1efc5cd83388e0f1c1c540538995ee2b0457c8c7515554e1e00a856b26a618329c2cabf15ae4bfc98c5383971a15ca9c0c2b320760cdc05280dea6ff081c6b4537d96662bc499a897712e230245f38b1b166a2c0489d8e951ffb101c7fe537ba2ba1ecc8b89285958e48943319284a6f3406c1ae505d829241729bbc5630c0e180c5189182a6eb1bdc9b9c6ff15b94dc63c48b40a6df1e2459651df80f6477a96ac5030ef94a3696a830f01a64a3482b51e9a3d22cb29b6d1c30f022cea9b5cbd719394b3e3f0856326ba4b3c8d787c90b8a43c425485b880df0c34037536988ea2b9a492c00d12494d9e37b8b2ca6cb1bdc56e8aef163244448898d1d15fd4d8e5938b1922222bfc698cd3119514d860f68038a6bb158c9ae85b2a6bf005408551cfa39e2b029aec5b11462406a3c7cb090f1e2c0a9adcaf30f1e2be29acc3631541406e301901b0c194d5e214842b11b14d564148b1e9b1b18846c653538a4a136a8cfc213233d4d4631c931e82d301ec00a84d102d218329a7c18900b94d3654d86bd15394d2e294852508d601da9a4c07b00f21ea29a3ced10e7218d49a34b778ebe2dda462c7dd0f4223129a3c1590c09408e3ee852920454d167f393439a7e4b329a0c2a716f14cfe9038a94a59b135c7f392cd216139a61088e689a0f1b14683533d89aa25b299dc427103d4ce626a89a0a66f0e34103833ea32f0e348cb5335964a48dc69b5103899e440a999c2f1089d4cc669d87e8a65f01642818608a65b09cc23852df8fba10d403991c58ad64b7a0d7c1af030a4712995c21520ae4a7a994c4f70c194a3e560928f1be22aaa014c30900514c9e63b8f1f036e168a98fd31f18ed4c4e26a9312924b003c0088924a6474c8c56e529d8be64a72992d24916714c8e5928aef24d62bfa655d1c5002232aa990c433170601d298fc5a31e3d499e26b9266a567015c959496f8ad225ba82dc0fd006d206e3ee881b20b6183298ecc8d1ce94c5e13f931716f224fa98dce091e3d4c662a48e1ca62f09fc7ee531585ae07cc1244e1d9c1a387233cc0d70cf144065b888009bb30fec19b833f061a1f5c1fd88010ed62dc43b68dd9019e382426b8f849bb3057c6ec9100a62725b483c5311a0fa113a648c36719214c3e14381f8a61b06340c78338a4b30c5c92c530b862e0f32984c2d9079132ce17c88668c13180c6598608a60f15245554eb580223ad2982c01301bd4c0e1c0921ba052274490d5301958e0be454c52ff95ae198c56d52fd810e02143595029862640a297dc4931b614be6832902ca5ef15742c352f586f62ae2979ca9f07ae2b32978c07709b54bbe3f49043244942c63f0801721614bb65638ce115314bae2a38606a5d3135c4b652e7899e3eba83cc7e120f13aee4ac862112992e5e18c8b971d760032880c30b22020172972c1651d8a4aea970c7e125c14b8e2b187e102ce0c645cb82a3079e1a3c142800c97070c5c5c152e19f5e364c2679064a5bf0c645cb52dd883a107c46c5079a0ae41e21fad02d17820fd296dcecd100140b63f083c9078e057c81652ada0fa0c2420d87b5078e40b613f805ca00b1f845c490768ec70f7c80245938c4a1d8a28ac2a72059125e28a859308b2125a1d4c98307524ab296cd0b906b14b5e2679138a5ab034c78f52d39296261a968c62b0c522152967c4d7209a3f9c966c60d03163b42965c0fb006d367e61988772086367c5e14805a576415c40252c995220d9c55452c795260d9c55552c58ad6346a959c55d01b64aca961c3d705f20eb21bac37106ea2952960c3d718e94afe83290c4a57b470c40450c58622431295dd05718ed4ae656a862115b54ade1df84d10c193f7618c8fdca09b135c235904d0a5249123d6cfaf050e07e426a8d7b05be1eb295acc3f10114ace82b858ca56315a4303860302be132c02e52af845e24225cbc167172e3b141e4860d20ae46ac0cb84f70ca94ab643b8dc8a5570f9c6d79258a5530e3c84148d9801a2362953c5690ad601ca952c7c7079d4a8e7c8865492af0c444ab51ab8c6246aa950c3dd0fd94a7e2c3858d01b2174a94ecec520ad4a6e26880109a7f016c69f5299a02a042a94bc20f20fa0ada7c1cf8311b14a562b4801102ca1832949c5b10b862572948caed0a7a2b52947ca7904462aaa946c20f06754a2e590853d15c94a26540871715b94a1e83283caa50b2afc5638ac11a3a2b2a941c2db05ae1bd2940c31704fa0f3a7c4c1690b463e2402b8f7ca4ff1a2c3478010a4fb14ac3d5527b8cfe1a0c008527986161f2293bcab10c422aaa93acae524e71c2c5955249a4922c72938c7e124cd49be57a85491609) (ReplayFast.packedGroup 6 0x4eee00a801706354ee6114916c91df1bfc571453185621b820d5c6c5166e1af459486c90d8e2c7c5038a47138e2cf41eb86210fda06ac4bb897b1da22444685816f1eb612cc419889111de4ebc274853d08ed06ae31083d70d921b1c35e82f90a921fb45fc897712e225ec4888c0917b2342c7ad93b7096611b4419883b106e1b8444888ef111a07ec9d784e9194211dc2cf81ab0a62393487c8142a76b2bd49da8acea76f03143118574a76b2c7c582854916623b8459e8823167e488c9a3c7891c394ac659e93a916510ea63a883a89f4b22fc7d24b978fca2e5a6b4c5631ad14a4e2b29292a4af0c6492b51558d1e4552154c1bf055149c63f292b0a0ff1f948e2507b8a9641fa80fc7dd203d027e17e809e9edb135c9384ebf8ab241ea3dac3151ed90fbe1f787b4946b28d475f417b946a05ea995c55d26552e5e0b38b969c6315247184ca18066328290bc379242d48e62b19238a48b1f8492251178fb2445a66ac7df19a93f2633a8fc8a527128494952ab862e4aaa882c01122090aa603c82a8a14306548504caf8d2a32ba639c31d18e54a7634193468be317c494e52958fca4a528a0c31722814ece00b90eaa0ef1f8c83b4f878fc23e1a9d8c0172021371e3088dc6a03f1a3480f435385f20d4a04fc54f013d19e62e48678a67b1f8499e53218f464c829b6c6e326d946ee3f191baa55b1f8c956514d8fba45328e8c2f923a1463e8c78fe6a2570c34895507b856a41ea97bc54b21b52e3e2e18b8ea093140c82450018aba4002817c7d5205d1ed618487b49d070904741524b8c724bda7eec7e51fb9364e3f18d92a29f1f8c925514386f2453a84bc52722853ed618690969e3301f47da43f18fb20fc2271c4e31e313ece2c28fb2a4270ee49094f8b88c23e2a2acc2b50ab13b8617c86211dc233829d7c54919021aac359866503914eb63b286daa757025413b53a98eca4e9636c93970db508a64158228a68b15a45db4a31946216e2905d20b15694b3e37b8a64845320bc11483910736209c8b04f6799923882114c2292241366e36c8d9b08d508a61149375259e209c88e91c31ece1f442e28041274a2b2c91b8b2f15be34244b88be70e2e2dac541921715694b3e1149375104e3d9c2b187e124a24d149bb8545259d4e9611493751ece1f442e28041274a4e8490bc213242e4e9e2238264a74b1f442e28041273e4e8637f870114ed4e7e7d58213273b099413082ef04913d9e7b39120a70b1bfc5724f6784524dd47b387d10b8a16446c1931d16361bfc632531da63a457a7b3c22926ea209c3e885c50082158c3f093450f922edc0f88f6726c226dc220826322c13d9e2b180af01560a8c7b3531d8c42348c8b383d705f225dc48888bd1abe030c1968e270af146a637f8abe845320bc11448d189f21b62114c82704522342739c701151108a611491a88dcf1e245618b6b130621dc3f4874d18421c0453d4229a6ea08a46c183911ce61b9c9bd90830bea424e98e8b1aa1070c243bf91c30fc249446d185692106120c849537b8722360c2a48d6924a2470c2fa8b1d158e2c6c362875106120e441d4913b080e303c7f0821326b71c0453f45f58a9217d2351c6a317351b9e73993751b061b9c8f38ac68dcf39cc9ba8d830dce479c58d46e7a6ea360c73986e702261e249d28985130626244888c0910ee342c7dd931d8dfe2b6a942c43d0426485a64fc555193d49463f08cee9f5708347d54fbb917e1884331886b12424c72373c5490dce2b2c5638aa714b2198c3c48da7100d1b9e2a486e716362ad4892920b179e312a373c789274a26144c48d0b0dce0bfc52b8ab124ee198c73846e7930a3024464854910d23fbc8f3927714c61034077859f0dce0d3a75dc70114f139ce413911c8453209c417822911a32ccc57b8b071682449c2a4878e845308a441383850fa220bc1a087cb1d762ba48fd8ac3145e27c457e8a95240e2c244bb897112f631cc45e8be71a1637544f0850f10c223442e8811306ee2b5c739853d18821aca75dc827105e3aec54e8a9315322a9454885491f753aee9ba8229105e209c9bd911d250a3aec91b8b1b224a21f456f4ebba6b649443f08ee90f121e5c3078fe7176e082475d479785f215246708fef12ee44ec6528797122221a44dc89f9146e3b0425986c70d9220da928c5492386494436286ff27094d6e5608af115da2be49ad8ad50cc6151c68b53898882098a5fccce117f2320a9adc3d715e22bb457c86630f12201c4c18877230a33843f093450f923ba41898eba845320bc1148b3315ee2c1c2a4882725d72d04893878f9a2e2b92114d375104e08a45608ac71586479c5694229904e08a458091fb155a2a545848789258108a69ba882704522bc458d91e7166908a69ba86d1104e1e3c3f085d712be08a42a491e7137228dc5588a991c231e2420688091306235c43b898507ae31d431586291c21479e2a486210cc63fbc8f38ca48453175c4d68a2b15da2a4c55591cf07ae312c3c49389130a260c307862710ee235c821892d1aee2224454814925d608a24afc6ff15cd1e3e6ab878f273a2b2a3c7c95f0f1e2c024afc95f138228045789237273e2c6a4afc95f15da2be45498af326b632941eb8bd71b91257e2a493a123864e944c1887712be4c948d153a5994a4e8e5b58ab0a7432c8c8b28b3b0d8a))) (q (ReplayFast.packedGroup 6 0x2c8c4e78a0f149e2af454590bf0c420bdc1b182230a0e0d245cf88c712ee2fc447687e90ec622bc25986c70d922dda440c7cb0356107420f84070e321524888808b22762a644dc89f9146e2ac453f8eb5130a0bdc1b18507173d1b969008f9a8117479c3e581ab1102101c04592e123e2453a045d1e71102101c38c87cb03561f947cd9065205a0bd418c86e50e9a479436d807700ea25a404546e58cc618846c68d250dca3a7a440c6210a923fbc89d4719a3ce1f2c0d587e51df61f1c18b83190e3224fc26b91e51da2057c3068657223d1c663e581ab1df60c6418b87c723ce1f9438c8881129a195c26b91e50c1a47c60af8ed09df7479c3e581ab10561f943d68f9b20ca40b420f841d1df6447c85f865723e13bee3e581ab0f5a479c38c92068f5b1f94143820924023bec3d6520790561f2c0d587e51102195c7cd9065205a107c20e8eb523e313548a591f09f371d9c2678f9b22964912440c7891102201a38cc5490e3148063b392e69df73b448328efaa3e3180c306815f0ca9479e2a4882b25d5479626b87e519c628443a151118fca106c18883851ff63ba441c8357006e36bc970908387d23b42380c70116010c0e181883aa09b1bdc56f500da6e62c927fed38d15e13c067808b2a99e3440c02e45ef8ad2135c678904d23da17bc2444fbf80b2015c3bc4fbb872e39c27cdc7e50ece133c8f6924519e217bc262860d02ce491a79dc395208939c618583ed1f5a0ce410a80d500b9115e2fc83ca83d3198433288650006241c27187310e5a07a422b4c3b931a294461d8a1c92af0bec005493d921200446898f9b12ae24f270ac7431c0b45fc36c481b8e96452c40d4e039d8a0a2a6dbc31106ad314e3a68751163a26344628a4d1d69071e31181c70d59293621a8c3a931b263418c8167149930ee0b2914f00f21a4c96f8bf789ae4a524c6c7e50f460a1499087bd89ae1d2a3cbcbbb1a0d1d5e69f92d48dcf202c40384070efe2e0a351caf916463a1c5a08abd0eae188417b8d6686a32f3c5a141ab86a206ac59f8b0516622bd42a492231a2e2b8a2fac2ff1c0906ae1a881ab15422c145a28823166217d43628b37167a1f7457a8b1f0d46195c3738701150d1e3e3108bf110ee3efc7ad46e7871a4e62351c6211a3a2b8a2facaf5163e208c59e86210a922cc42fa8ab9131a0de407386a31236167c2498ae28beb2bd458f8acf168a208c59e86210a920bfc9c1846d18a636321a8c1ab0452195c1a887bb0f7a20ac2fa86e716362bc458091f11666209c59a878f17e221dc3698f5b193a3fb4592478f9236260c74a91e51ffa202a373c1ab06a220ac1148657104e1b9c3c78b068dcf06ac1a885f5104e30ec41386bd0dce2b0c5608ac70f2e2b22373c82704522844415869d0d8a195c3738bf7161247ec58187891d3e1f843a68745145a1b6a5fbcd830452195c3cb8b2315622d0c440c985181249ac56d47978452195c8f3911e8dcf08a432b879726cd17d61a8882b0f762a545498a99269a2a8c3108fef104e2a9474c8ca486a308a432b835116362bc45808a9d0a9220ac5998827166a1b9c2fa937c8dcf2b2c55a8e1523c90d465fb882b104e1b9c561835115811b9e41588270452195c3738c3b16422d049b88807130a302444080e7182e1bdc5958701250a2a2261dc30904522844415869d0722195c6c18c3b16122bf48fd8789100e260c43b8c9d0fda34243a683d116064cfc19b4c3b9b0608a432b854926ca447c80685f587224dec84185f48dcf20ac41386e7160e2bdc5908b412392152461d8ae48dcf209c4158db7161247ec55686f70dce2bfa6dbc8270452195c6db8d830a92380c3c48807130a479c43482ff1561380e2a48b23157a188417f8d671fda4e0a6dbd39126ce1bdc9c68ab30a920bfc7018c4a9b0324442ba4bf78452195c5478a951532209c5528789100e26144c1898910ee342c4158c0912222a4c5518fbb0c4239c2428cf3b13091a8e5f888770d4623b2255cce5199906ae2eb93b90cae12ac57a8b05138e291c5988acf0a9206ac341867f0d02236459f882d167a1e247088c89100e2ae451e898501ce36da0d5c4ab159e2cc45828af52772175c42886bd0d8a2ca459b8bf70d3a06ac3b28f53248a17bc96b4bf7963e152456789c70cae0c744118b3d0c4246c446d8d8112ed214625593b48f2f1af43dd8aff1a2e2b72255c82f27722fdc415879716022bc458d8acb0f76195c8f88b3311b633844bb8adf122230247ad84ab0b311e5e3de86570d7a209c415879713ce2b0c4d38ac1158e2b4c9128e0f19ad1e5e41386570f2e2c24583878919da481a3cbc7bb104e1af4888865710a21e3c88e879720191e3e3dd878f16811e5e88e86210f121e5a888c65715f21e24403898518124802428cb2b22224c8c1eb8850a67f28b46bd500d9a2e2b6a6c0c911181232842cc4bf7a772195c6c08a0116362bc44e08b011596152417c8827166a3834434886d126e260c4bb8bf7276e20ac8f88a35166536069dc8657063a209c6c08b090f12201c4c18877267e40326c0c8271b024d1c4158351958e2b4c3c4854915a248941a8923ea68f36044138657105615249e393c5268e2c8a9e3d37126314f162a48ee0a787320c53753c197ae2d0a4acc00d002225629dfc82115a14ef60068011001e24c24acc00f12b1) (q (ReplayFast.packedGroup 6 0x188425c89c119c248fa25cc97112f62f9c685921d097126de3f08d8892df006437282290cae20ac6dc87e10ac61f244db8e73132a0c3c4fb83910d161f442d38d3100ea135c4b7924508fa1b5c83e833f1f663822739d15d233245cc3d99227243a18847788abe936f20ac17a87e10dca08a432b801907361f442e28041136226dc177826304ca087c16b82df03f61d143a68e731df63d3c1eb8a9315322a9474c92689e9f2b2c56992250f123a7a77dc7eb12ee25c445e8be7243a2be45378aa51d77030c1964e7396662d045518abb14da4dc48e4836512fd26de347868b087649fc007800d136d36e641580190dca08a4347868b070a36e43f091050846274447892411ff617be26b85ef0eae48d46ffc05900ae1df26dccdb90fc200642b187c9062649441c286e504521f4471e85a922fe34c4211835d05ae0b7c3a54db980320e1437282290fa216a451e8d30973f49543f446e58dca25325bfc9c5140a290c5bf4a31937a27f451d8b7e9263140c3bc4927807600dc2dc46e58dca2fbc9ba46e5803220ac1cd8b9f0fca158c518868b0d1e1b949ba87d100a617142d485a700824e741088931124e0c640b3800d18ae02cc1f480e49b2f2a8c55d82f71b2d24c693f841d1b71249e49889269b731f942b1927f1b360bbc23e826320ca017416b815f079524c637f89309b2f2a8c55d8a6d1ab70d9466746e580321a3c345865710561dd43f2856300a61b943f29391220a107414292e32482135c5bc874b0e9a1dfc93a86211d3e4522372c0190ac61f94029839b173e1f442e286e5008241949ce821100ba057c698841d050a0f2a698c68f0d162dde9de86ff143928c65cf8b7726ea1f9400c839b26ee20ac2b187d100a617140208a31083a11041248262946300642b187e500a634fc83f8c9b021628c42dc860d0076057c22f86550a061b6264dc7e500f601e40b28073252a0a2c27b928696ef006441587e5173e0e6c9bb8d3f0ac6014c64d8d3100822dda698c0190ac61f94029882b173e34a418c93770dca19540af860d1462135c01b4c9b91d2006222bc1030716115c71c495592aa16a43e84c57a6120f325cfd01500312e360848d1296ef08749ce4b65872e1f424e0d335166526c61ca939e92b32c643858ada92ab2f144b08c16929b4e84541871715bd250e3068dff0c0d24fe345868f001e4552474c39f131d2216290860c9093333455447ad88be38f2380c63f1712093c6e246e98206315a369c5010915115e4b0835a827f16bc09f408b88ae46ea00cc8270116006424bcaff0dee2c0220bc47d0db1006604587cb035600645f785368033022c4158ae923f61f2c0d5801915290eae1d587ec84032e34640401995fa2c244158b07160227c451789b10746006458186c50ea21bfc684897712f225c44a1894b17ce36e465a913b058a19a4333886500d623dc474841705ee219c5b284970dd100664158b070032080429bc70114f500665848b010f121f943e383170632006426b91e50e9a3b4474f815f238108063728afd16121f9497c87ad080e107c20e913b2152260c26a914b10ee32743a68f532369022e413853707221f2c0d5830b07ca0ce405a808b10561b4c7fe9391164a2ccc91b875d040232b2369c08b0a6e3ff49c883910f9606ac18583e5067202d43698621195a24345f386f70e332cb49b78ca48da720ac045938e8a6f209c0458537105644f442493911ffa1c6431087e912e22f9c44293668a6f209c045882b27223ff438c87cb035614dc89186210a9224fc54e8b25156a0bdc3ae86d3193a246c49b898312ee244464d493fa3ae198c31087890dee32944de89fd15360bdc7074537a7220e8c1a0841b06220e1441c92f901ce137c89186210cc63a5448d8c0917e221dc49c89851a8a308c64e87ed23fa1ab465282c120b23d3c16685368e333c04045c82701161f2c0d58bef0e32220675d8af08e3320ac3e581ab01162fbc600820d042a0e4418583e506721c6444080b510924d6c3108cad121a24445f389770fd24594442c66314bd22067398b328e3302d41f2830b0fca1b94816805d0c9e101c20f841d032a0c844aa90bf1d6a2564310866310162214656432189aa452c305408b904e022c41587cb03562124190871890932c6c59a8b2f166648dc69843219056022c3e581ab06422a644dc89f9146e2c8c58e8b2111022ac4188884891031d44362854905ee3d8c70f88691ace1054209867512ee18a43159008909320ac58e87cb03561f9420d838510720d5c07388490cae471469a8569129a08c49ad48499ab6365a190c95f0a921b448e18663100e26144c18911181221dc611899118fe2b943109185234232b41908e0e8117209c3e581ab01162bc438cc7751d75022e3e581ab0dca419441591110da2022c4e08a0116362a7459a8ab5166648dc89282f71c1e1b9c89d8ca5080e40b418c8f7f15be4794666874d109224da045c7cb03561b9483286d10fca479c38c902d1b261f1c17a831901162a9459189cf141e24fc310845109ae47943a68ed11b1a1fa40af86c912ee25ec30689111a16195c7ad84b31a3a1aac274800a81171f2c0d586e520ca1c6481683190f8e364c8f387e5011625343c484d723ca1d34768815f0c16183430786571d3d1c6638c91e70a921f2c0d59111080e107c20e8881154a) (ReplayFast.packedGroup 6 0x17fc341868f0fca34d40df81650552453c780882b037a01e432b86ed0de61dfc1218775091601cc18c8be10166378c3a080b507a23b9c3078d8319d22c245918d3715cd360e5838ae5164234de5e68cac8917135c235848b1dcd33a667488068fff1ffc93a8807130a260c60488771a6e42a23ffcb2316822b9c596875d10e1122e27f848a8553147c2ff81bf02ca01e43f28f010ffe380c3e382a88fff01e403d87ab062e2e8a154c51f0bfe1a3c3f282a91e0201e40df81651c06495c18c882b00f62db4341865705be12342328ee70c1e34fc4988d83227a1a8c93a8a3d26c61e0c3ff45ff8a3e3c042ff91050ad215ac2b1882f141a374435051058bfe147c78091050fca458480486a10942169c8dc51059e0219fc85f9009220a19fc8eb91c08bff147c3f28f0122c2460485f91b523ce1f1c2ff51e78fca014c780851f22c242fc8c091b517c220bc8f24909955a24242cc51e58d4243348044e039c060f3a8ebc7e50f3e0a143a58be109ae00ea8e0c68324f6003401c42d385aa0b4c37751b585ae0b6c37751618a4e14ac376451f905e147a8aaca9b15fe2acc4878a64a2472be49e18b089f271e0c5704f539cfa2cb24d2c9a509ae26824adc7e502ce256c7fa46a3954a2cec59686bf0d45147e891851f1ea63c047bf823303da4d146314dd189aa37427a9c51f062e23f26e8c79d1765147e8918f011fba147c891914b1e023e4c7a987e50c06183469f815f02ce017403b8dd108fa127c2354f538fca13547a94f93a2961f947c9906f256e01da4add32912b5448e28f8f01083e42fa88fc5690ad600e285fd00912c22ea43774b9798ae2e5a83fc2e10f5541de39692d310113e4e2b5831920dd34163108d250ae611d456b45a98fca180c30381652012119401d451f9e0220ac83f851f0ac616a403d84a30b6216e42e292988b531f9428f856300a616a2300d0bf164d16a6780882b0a3e1f9483f85a90c02158c24491c122c118062b1907f0fca3c048da87570c063f9c39c8b83124d16a62b1882b20fe1f940299155219a181c2d482de8a3f1f94780882b20fe147c3008d05224637447bf823318c53746780914b249e12245b3c49f16cd341603e8d3f1efe341449886db0db207b427f828b254534163ce8b830dda127c4d246018a3e18046e883171e021f945d187ab05b634141e74dd18c023c0441587e520fe147c69f89311b06493c64d8569002249e410e8c63073608dc177825c9b071b6c36c82df08be13fc92b803b20ca3742300c51f1e0220ac2d487571b0516a641587e51b061d9c76892f902be3e443e3873f0c19147e3f28f011fea16a47c9911f249e18047ee851e9f371c34538484d963a2c0c59c93251099147e41587730086147a468cad715b632a4570451f9efe36bc83285050a3e147628e86ec8c033c047bf8fdd1f3516a641585a911a21dcc83b85691fea023c252860091a33c0483b85691fea234251ed1e515e516a683b882b1fea3c042d491050ad228f478050778fca3c04301907723ae495c3e451e5963a2c0c6928b38a3af119416f50779fea3c047f3907707ce364c01cc03900761bca8e0cd3f249e433423584f70caa3e44941828aa36b41fc2b185a91de64696008800f124d462686682dea2c3181c8aac7c91a6a0c5c8669182a24724740458756a23f01f403d85692536180a888c70b15213e4e7fa879d1fce2e0c03b4d83a0fe16a477980111afb003c51ec03b21910b7e37986ed05be1eaa3b6c2370de518063f28f0124ae493c02187c90eda1eac6c18a3d1afa057c30083c70a0a3e4a882cb830f3e003a864d0c923e9418e3c18af29d273a4c5914ba38fca1bbc11e81f324be28523b6c7e50dea47d40f9925e811718f48318b890c7e1f945b8827f01150fd63f2876d0f8e0fd43b584cf10024994302476d8fca1f248028ba30eda20025abc38916ad42fe3858ae0a1532bbc57f8b2d22263c0a804c6f319721bb2468c4a511a22eda7eec5250a421bb27cdc7e51fea180c2b4936126893dfe37785290de523469b086f288d3181423484f511a13d8e25280390de53d4e3068f4f877e1f22780c82f09712f863f28be09df71b143974e73899614126dcc22312fd36263f28c571fba0c5c03a4c5f8efe4ad25f0c31917c11c1e62f8add0e0e2c926c3cda51015360e3f28a3d254a181a5fbc0171c7928f67fa828104f249c403a49c18fc241f41fb84cf0ece3fa24b7c27f1da21d224aac5ef0db213e402e4909a60e2ab240ac2f71029222e9678a668dcb156436d45ef8dba0acc36c45a98b52059483f914f00e516a603c807b17ed12e641380188453158c3ee8d3480334dd437284b9003208a4347868b0cae20ac88e85a9129a48ac1cd87d1130a171445e80411362360c2f781fb04c24abc9ce45ef9aae365c691910f263a2b1c53183d7102916a600c86e504521a3c34583850b5225548b045a9870a1f442e285a9008228f49178909271112e6415896f1b721f8400c86e504521a3c34585631ffa441444589c113ee36242f784b9129917be3f0830f0bde490225cc2ef0fc227dc9c886571ff64904780862109721fb43f483d10e9a0ce419b80cf041e361c02e844f099e46226c4c9c112de20ac3f080190dca17144db85ef234927064b7882b1b721b941148657138234c654e86f7153527069c88ffd24ea)))) (q (q (ReplayFast.packedGroup 6 0x2cca09bc6fd1f4d020604081370d1a0adc869855d0fba2dbc30381b7217d04de0d780810d1a15743ee8137043610e482b863904a617bc80d857f0b6510e62ae87c90c06181c8e99299015e4c7c866922084371f742ae87c90d1a014c18c892708fe484a09bc7dd0aba1f24040868d1b1604dc10d863b0c6e10e494286ef046610ac219d0ad0dd9086e6c587dd0aba1a3430186071e5206dc7ee8a14835f0204346855d0fba06bc10d87a50f4e10cc31d863719561a042d4470f82c6250a340c1b703764e1c4a18c07002e43322d4c1af086618e441380810aba086c3d3868d0fba1e9431d86371956415c30785a90b7216c48658581222a318c1c691948b5318e4307855d0942250c92b8163007633443e4830d222910ce10d81af01021a342ae87dd0c06181c41e931f1f3e06d460385b3094200ec2df935300b615743e4830d1009086e0d780810d1a15743ee8d8b130210cc3ff91c7264e4d44307821b20ad10ce2ae868d13021f749428a14835f020434688270aba1f7421989250d0204dc3d2895b035e415c31b8c6b0b5210d40b28ec52502419494382f5219a0a942dc86f301ce06c410f844f06c21f344b18b75069a17c63898aa88b531e949208bb5219106be3ee86070b5205945d141378d1a3352040c1af010217c415b81af026e17c4869918f0f3615745b79244810306bc09b855d0fba0204869918f238e434c3ee9327056f1f743cd90d320ae4cf4942828d88562852040c6910d262f840d7879b010204dc2ae87dd20121294146801509ae2694305805918250a36252845f1e42492a0d7c8230fba06bc2ae87c924e204dc94282530c06183431d9057015e34f42f7807b08fe454c86e870f20661bca129cfdd170a1b647df8954835f20a49388137104e15743ee88850c1e415c31b8639208220f490391c7231a1834379801702d23c340d7828d18d6318c3b9823904a641f415b5041904e221431c81370c6e415c31d860f24e215743ee90410f4a1e9c6358cab0856318c3b982f124ca4d4c00b8465051a1bcc11c9297056d499680d860d035e058c387846b0dd63dbc15b838d2621491e3898adca083221431c90570c1e49c409b821a930301ec923421b8fba207c20388270aba1dcc9428427085610f421f8441142a410410d8fdd1a9d086e0098981043541067ee9040a22b0adc63550418aba18346a78149251a499415bd11522ce25dc61b82b70f992216631813724e2209c2ae87dd0c0620f494f8607263e058c442470fa08201ca15bd2c90e1e46f2129c2f1089e094c15b48858aba1f7478f85870f923b7409d906d02720c6c0f881f504c110e63ee92850aba207c2138439206632ac69e88850de14a6600b81f126a613e436f4f298aba180c03e8079170a4c7a21cc7dd00f606dc21c89430c1a005c2328f28a50b10a478652718be2318c50692558f4e238a2f8c6910d262f842f8847f24a928363498691141947568ea8ac690fb21f455052698e262b92932d17d16793c862ae909708be11947048f20826f1f7409b879b131a499498990d3086a2852932c6910d262852920cb67002108ae1f382ed089d04de2ae87dd026e3e0c11586809f0711fc0298f830f911a063ee8433238e20f43ff9294845704dc3488693248104de09b89250fba484c1158680924b1f742198341211a10c418887a525ca24f2115c7dd0866209c2ae862f0456180c0b28fdd1249484e2ae80530db217bc3e4904924e23e0e18c80388d03209c3ee81370866157466a87a512b610847c18b6d02ca1a027c1c137104e157466a87a50fba10cc7c1860702ca24969de892511b13e0e210855d026e209c66a87a512b61f7421990570c6e0f9c3408165250e250c30682a508ca4ec469985d3004d34ce0e78d328d032e8c0088f82826f1a443498ba3026e17c634086930d22209c2f786dd24aa40249958217245e2ed447141378be210843488693174604da7b1d065078d04de41386810aba1a4c34887dd1e3e161c2e9813b026e03347b18d4b277a249638789249ec701d484f87c905a6182c909844e8be31084348869317461f7482b86370be617c4943831904f248bc7b1525f8e262b826b8cd71217d495e80d84db1286016469352558d221a4c8eb52478fba207c0db89431f2e1832922c4a50dd949068a9900884370a3410d523f999a2a4291bc437103d20162ae8804a45f1a443498010a40f117c8e35201802a005c18d8a0896cb172c5b2459792ee21dc60485971b6147d641e874aa3e31e7c47151e78fc21e7499c51d7894a40228e0cbb71c7a085c02d8482a18308e41c490c0a3031e0c581903115c1441655f90a98e2e29d284fcfdd08ca40226f1d09f12e935d63a686d9227934de3cf874a82d31834301818b02d1315641382a897c3005c00784a50f4e35d25d1c317001e44fc3d38ba2941b205c50a443388663c323ffc7a50bff127c376451fa5a61cd2245c07900e60c6470142a98a3e17fc0b281bf0552453c95387e50a3e17fc69a81bf02ca0aa48a78b6d036606f434786831e02122c6948319141a135c77387ff08be1b7436c8e3d1da215641cd8f91089e1cec62a47ff90561bcc9d8846b073611f43e890650caa1744227819504ae04f2245c51f0bfe1a3c3f282a910561a0c03d86570916123425284651dce183c69f92d50e861dfc3ff448b8a3e) (q (ReplayFast.packedGroup 6 0x2fac7d5824886d70dac3e684e320310dae4b288770dfa1a3218fc50b06d600ec3ee933b0f4a102c72a8d7d0872188413d88a722ce0c7c4bb8a95186e390449e8a7a914f1f742138081114d0c7e2a4819b0c42175c8b3897712e225ec4888c09186e2f64685886b195a29043e68715127a29d4538831f1dc23bb4542853b922212cc97e8e770d9a0f4c419853b11224eba49ec4270fba3fdc11c8b510f8e43747b88465203510e628587dd0816109c0408b1d1d6a229c3a88ac726022a641eb8eff17420dc4531906d14fd102e1a08d6b12790dae04088231afa395421c89fb0fba00ec384840b155a2c0c57f90cb12ee30dc12987cd06c20dac7d58a7b223e30843018d3f1261102e411803b1afa395421c89fb081626345938361137e329c55b49bf86c200ec04087dd06d60db46538a8514d22d2c4df82b6994f152431087dd1faa35444bb846d122232b405a82530bde3ed436c87791262447c773932e964f1f343c78964881700ec04087dd137227e451b8afd158e2ac458e87091632102c1b0836b14fe2d2c82289bf9842094c3e38fbf0a0226fa205c75105fe15243e68f11123225944b186cb0d9a0f6c1ec887716ea30146848629143a102c79a49fb843618848b38977186e1f34234c7132591086e5638ab1163a086c54c44399caa35f401d88230a1633543d2843907ca0c2c653827a887311a457e8aad16062a5421c8fd488d31f7401d8421238a142c04089fb164e340455b8a9f04f60d9c0b287cd08d2259469f893117e2326c6c08f5a9a0318842a48d5108da314c0b2827b802209ea629c4690db217bc4984b278a1600ec3ee8ab11d6a2a640b2836718a611a468087cc93f744f44fd8d690e122c9a6b4c6210fd225dc4888c37195a1f348de91090d7e0c7c6c649fb95622c7458c8a990d7e0d9c4fd48a786f2229c6b48cee9ad7109c3ee831102ca329c701823f1ad539564119268943b216442a883b143a03c416443d3906620ec42a888d04de0f4c6f3c1530765360623683171cae0f3a6bec0811bc91e5e37f87510f2d352e184837b2089329e3ee8165086a0f225ddd0e91aa12da6153828a9693084c1c98336968f057c12748a7861203fc4534a41806600bc7ac89f0943b218441980f11ee92836695911e940708cc7bf49fb85ee3c424e0c9fb1caa2a1a4c8c98d18d51a4e5768b691631142e04086930a163c02349c03b0fba1a4c2148f0d22d92636384924691e32afc3d3c70b1591138e1b38b48892b2cf459b8af5163e291c5038591092a3f6c7ea87510cc219944bc80031296241c2718d068d27142c09b4691970a2552346cb1b16663f54597459b8cca3c5a285c03b0fba4a12049c56908ca353a01dc0810d221a4c049922f001a003c01d850b20123c02285c6930d22024c6a58a1d0126283213dc00d1af9024e413809282f300bc65340938f4e26343468081012606ac83387a70a1605e44c6868d0102024c0d584290572195c2a4827b0b36188450187cd168a0d8436888f1228e49445a4899119c23b8446d8977122230246118ca11e05264637e8aca8b371e9c040868d1046024c4c685fd0355142e3d3898d0d1a020404981ab20ce05e43d3898d0d1a020404981ab104610a43d186570fba166c2a482b90bfa188450187cd20322d141b0836706da2d247d5878f1b46270448d89371e0639d44c886ab0d5a03cc28581c31882113c0b782ed00b9280e310854912ca258c4b58c3717e230146858d45195a3c0c73a89910d561ab428591148bfb1bf4599459b8f4e26343468081012606ac13dc6fd163505e63d3898d0d1a02040498b470355024e04087a7104610a434687a3131a0ae432b85fd140e291c58f8b0515ea2cf4310817906820904771848d04f625dc4bd89111812342c656859b0d561ab4049819d022a14d4653427ba3620c245018c6682f3020457a86210d1a2c142a48a070572195c55c827b123624dc73a8cbf0d561ab40798535188235140bc8d8084f7263434687a30d2221dc3f4874d1af609ec16b90b1094a29022fec68d0bfa1c4c56b45fd8f4e1e8c73387a70fba1e8c349869117761f3480491f1236a37d43a585fd09ae43c25ddd18d0f4e020438a91f114f11e9e413868d0cae02042eb87a71bce2cc44118495966e2cf457a8b05163e3f6c3a88fd50dfe25dc4bc8c0912963c0c68386f7092a2eea6f3c1370f4f1a343d38de7160a1c54377823714f5379e41186930d22195c6f390c9166e2c7c59e87510c421fa44bb8c0922d5379e0408de6a31b1a4c348865712c630148b5cf03091a402288ac19d022a31022cdc5490b35432e8fd8d09160d4326389871524aa29da827cad70e162bfa820caed195a2bf2655ccab0c1910de1458296847710dc11d831306bd40ce90492ba9f4f15648274f2980f613546a74f2196662a7477f8aca9def47ac77b8a54943b1bf450e4de9861e0ce26dfc21104b932ae29084651285304e9a481b7103d13b63a889791296341a0d7c1af159507160e28dbe89d313b427486aa97c32ce435f8b2a9747293446c49a58fba3f9c3038487036a2f92492c55d0c0e3b7478f4081904e2494571808122d5249637e89249303099c907492581023e9a453c37d06b122161788de88d03009409e45a9849e017440082b10db510e61b388a6856f0e4c822421b86ce48120d7ca9d07ae) (ReplayFast.packedGroup 6 0x6f45b7c01b20e52d162ad858b004e028400a8b27977a48b42da4a518e1a2a2a526c615095636a2071c10301c5290610a805c942b07b470d49fb8ade172c7658c60939b20ac5a049bf9f722bd24d2caef161a184458c495b9a1e2c54590861115ed250e36688ec92833d4c8f4486395a62b0c5538ac7151e218c52c493d9fba136a493c1bd0d352366131826105e20872462c80d16a210945d448bf8f8e11aa453c30920891a6e34d80110d411ea640f87a90ae9207e2a5854915f5206e83e8819a666017240bc23705de098a3eec2510de51ea6687861116291e9683e90e500b91e5e3e28d790472331a329c5fd14de2b9c06d80570ade0e446da87c70612421c55e847f256616344eb8b170c1e401c2de8c610aa22c8c6f980ef199a194c2ce4705872236d22fed03d004a036c1cb85cb20a6051a285c54b162d00362d98101001913b618583391f5a036c159805c892b07d43e287c71efe1bbc3cf87391dce003a221c5511e5510d656783531541102e40b8819038100de2d885b50d2a1a5c05580371a261e8c4e6436ba68242c2151c0110d16169c16f428d9d0e166c584419d833e06741a5424995f24da459642298f4648da10dcbad1df500464148010820b1d7c78d40fd841a1b6a008c8270021022e17f86bf1acd020623284a480d3039c1a7403b90de167a008c50b007602043ee80690ac6004458f8af501162b3c4118b3d0c4203f412488d904362f9480f81050212040426b8941157229ac17f89f7045109262b180810fba01ec3d084d505462dbc794815d0caa4cbc3a1421b8492086c5a242498022022c28588d9043603f4411806900761c12114caa107ae0d9406183aa843703f400880690076434c251935681fb004458f808115ea208c59e808b00d22cdc10d901f096e03f459884ed1fa903f601d806901fa022c1b5821b80d203f400884a322d903f6034803b0a16004446c828d1b161dfc0408af51046022c07e901f0f5212dc59b8b1f167a3f544bc894b175e094c59440fd802201a401d850b11b20a346c587a900d200ec285801111b20a346c5877f166e2c7c0408af510462cf404585630fba1bac2508ae318d6495c4a18fd50ea214f42d9816312f217548668d210e2e1ee454382e50732082412e408b8022142c01d8823011612545d1408b9046004401d8cd501161e948b6408b80763354285808a802301a401d87dd002208a4811933b0076004403482292046208c2b180810fba03f41518b6f1e52057420540fd807601a40088229204610d4124901f09a2131c2b185b117ca086c6c58441087e17f409980fd25e225341048264886b01a401d8249045200441b5d0230dd909261148823043600ec3ee80690022408c6c58441088610fc040807b0ac6142c29084a30bfa353c306901b0026168c1248de5027a00945f5836a84372d140088069045200ec81186ed0022086c034422980d208a4008803b092a01a42b180110fba208c21080811d5e379493c836a8437128c5a2401180d200ec2858563001a00444118a4d043610d4382c5fd149a158c04087dd02022f944d29343090d17f604087dd0baa4d7229dcd3f08734b548584435968a086e01d850b00d200442b1800d0856434a008c03b0a1601a42b1800d051a362c3d480690fba3d94034856300760204285800d0022301c2d881010ba9004600880690ac6208c3ee8d7d094243c488683f5043649a465d85f08437086c59043f58e262afa146c5630fba06ec0db8cab17c9003600691a4802301a42b1850b0076256c0088d8b1046022e3d480690076142c2b1895b0022362c04087dd011605944a18607002e34fc64d4011886a44fc00889268117344c5da8be480d302043ee8069011610e40d5879b051a13541fa428d80d2022c01d8081087206ac285828c887301a429d8a51084e14ec034850b0116294404088230f2e10fc22085fd15d22bf45838ac316022ab43828cbb0e1229ec54a843915fd17f6034808b104614ec3ee87a10a162944220843f0f2e101c26a80810bfa206c99e88c50e961d345168a391fb209747d58df50f9a3c8436e896512c611b45f8887716ea47547ad928e90372d143cbc069011614ec26a87a10fba0fd229dc53b00d11a3645f92d11f4914ee01d850b026e0a36869879b0519138e0f9824287eb4cf418fc74b14721bba045c0690a1600ec04087dd063e022c5d187a109aa2ecc8a5914d0c1a34fc0af8cf081170fd446c8435011512563d08cd4863f108418f440ba206195218fc823007601a4285831f0dfa30ea1fac7a10815022e04583f4881713545d9914b229a40143fc827f0e8d0c7e3ee90d30f3610d450a84d51ba24cf440d40698102142c01d87dd10460c7c58f8af5160a2cf4310806903562b3c3718fdb08da102c99d87a511b2229c5508bf914d632541c1831321a2275411c870d1c7a2ca2205cb3d0c422c1459b8fd512ee25ec685897117b230243a88549140e271c2eb8ab905fe166c6c686bf1652102c55086d904a61b742f78931041a447c301440b922215249db853a80d30c7c41180810bae102c5988b3d166e2c1457a8b1f1fb612547ea806912f2252c37b879688171f74411803b08420c7c59e8b37160a020457a8b1f0a16207c7ed87a50ea211b446c840b02ca2ae45b68aa105ee363435f8c5316510c7e18f81368873))) (q (ReplayFast.packedGroup 6 0x1dec4ad8df3100e4ad44618985122233c2603c05900ae0fe406a90f70ef915de41583fb0aee43dc4c845778aee20ac06a824f13212ed686686ed26960b7a37ad0cd0dea309c4b049bf998e42ba4a9c6ef1efe1eaa459c56b0ad201ca2bbc7f5104600e42bb88b312a627dc4df8309061e21c486682df00f645844ae49bf8fea1f224d2c5d50b65254e1c687c70ace411462d8d7301bd22ce3fa87f907f60e345b88bb5019e22cc19b87c9040e15947bd48b396e21fe45da80cf016a1d944168823105600e41c687c7061a0c2c18483311ef643346ec86ed0efe1ce4235846d12a626148f489a511662024603840d22a126963848cd9167d254e4888953137e15e457a49539222254c2bc87091349309e0df8d48976b47c45b883fb071a0cfc19c933706160c3c7bd90cd0eee1bcc0e6825121e11dde13d909f1dbd15de2bb876500e915de5da87f5105a208c41583fb00720e343a68777233602d48228b4b04260c2c184830f10e215dc8a982de8aef1f1c03d8fdd22c2127c6a786ed117e37cc40f8a2d0efe11b4020826505ca309c2bb922a984f29bc55e8b0915f20db40778cc08aef26144c389111a4215dc94887b88eef35cc9c08776976b1dbc03a4871861a0c3c92740759056264201cc38d0072014428084f90a0621c403a83fb066e081c039855f08d64334416882b253d27962a88c2680eb00e402885010a0621c45a580750466081c0fc87730e761bba438c0d30ac2163203ac075007201cc2af910701b20cd43f9c04106a30e349d34077a17242ba03ac039071a0ce419b80d3040e01dc039c07300e901de1c68039066e081c19c80d31d9e01442808b4b0a0613e43a6855f08d6161c24690cd0ee6319c03b87c90b8e43043f187e11be61dec1a88aff160e2b0c57e8aad15f64f047b843518fe6298c5588ac706a236c23f9c7f30aa216646048977130a202c6d491c88fe727945578ac5081a1fca3bdcdf315ce2c8c5a08d9510e101de01c80510a022d2c4c84051871a36d483e8bb480730e34186830f0072014403b8c5908fe14043bd87a501b20cc48844c5980ee01445a5877280ef0144187830d00720e344158077169635cc6d387770f4a0acc06c8c589b4f13e42818da698b331643bb4077871a11fc2808d730eee1e9415980d9221101d603b807504f5369e187830d0f8e3e14235882d219a4a7a516cb3f14d62c4c55c8acf160a19b42a88da7168501460288331061a036c06c80d3071a00e48848a2d208d44560208264a21b1ce437651098a02411e02e8c5980823162516d1f10f8e13e47cc846b0dd601041304051945a47c402890470ed5441e1c68339232e1564280858c945b1f1c2b0855f23de081c01c476b871a40ec8cd877c80a30e3481d87d50eca2dc4028876b0c8e316c19f933709da1f1c1878f85145a163422f91f50de61e741288cb9039a43c60cc81b7089d163e2c7858d0ab6174a124c249223543463f081590c15432e57a861916253d5659e8ce9167d3af640686ef0dc63af44138ed713a93af638b8715104e2b8a179c2a505e5382600b805b0a023fa239acbfb1685185e3f0883d0c063b9c34d8f550a02479a309ce09220e182a2efcf6b1312342c33686a523fa15444c188dd0c2e252446b878305fe103407980f1076a3af430985df0e6a1cc436586cd0eaa384a75ec5e50d5a323425f81c90eaa224475e872e99bb1f0c66e50c986fa38e2843c65d1bae0b340bd506783da090a829c54b1acd2f3e7af8bcf1ec1309e3368c271ebd408e51c874aa03f22d44b8435b901a1ed411c8b51175206ec1ad84a121b940663ed801120321d143a18fd900b63eda80cc7db00221d9c3b48fb71fb21d2a35bc6031dce1adc8f25005a0ae4c6a7edc02f0062409c4f142cd900e0b344054fb98a02161a23ac47514b53eb61bf83389f4b161c2c485010c9d38c629e8e309f3b184447dcccd11f635627bace1b08ce1bca7b8c75d1b513d6e02d821684ef384c13b4e258a1e31043564bf58c22152c5fa4d179ec219b47124b778aa219b468b427b84f62dda7acc58b09fe3532750c48d1b610f2e2e48ea0878b0f2c3e283c49e6b2be43108b4099e333c43538b149e5716bc0de90089e53458480481bd0b6925d618483911d66303c11f89749e431c2c56c47b596a2128411c8f7f101a1ed401c831319a23d445c64791897a1e443964f1b8abe11fc2c685590dbd3c5e5198011149d3bb6004809520f639ec28884c29dc7198c32c8abd00222aba765c55b1a9a162c2408650803716f42b18f9d0b122eb400d90130d1e346275ac7db0e853a4602b86509d0f0f446744e6784e20eb272bcb410cba2c5272acad318aa2c5a720cf971fba49126cacd951681379657e8b070c2a2bea6f1c309218137462b4911f047e386a4bac9750142378a6c5c523124d36062b4856b007208cc70d48fd861623f26bfc0171c351a4e57686930ae535f62468cc49ad72bf42a48aec9863198c6184d698cda3c0a66ace870022207e66a881f15d1344e4f28afa9a033d042bb8cf195ca11d45954cd5903e35fa65dc80b130a260c60488770b321fbc5834ca789fe017200dcbad003601ec8094c9b96824dc44034c5382ea416261dc7e518ed301e558865d155d2fae2de8c3c97cb1fe46e24bb5a3b201725d7cac7199a2afa5d6c5bd0ab63a445de4ba380f6) (q (ReplayFast.packedGroup 6 0x2822092c88302491dee3bd8aeaa34b2b642a58ad4a32b29f42a58a78a31f473c57c40b3816601ca8c6cb0f0df22b628b5cad305f22a92285c50b15f11a0634085d08f2b11fc36f40fb8622113c3ca8057054a0f141e387e5192a421407d816a8f2b0c443ca835688eb11d452e51018faa44026dcc3691b71071635681c50d5537f654a8dfd0cc60044552485190a232a28a8c0ef1a2d347641785d08eef196468e41698722209c1548995008244ac790821318422d2c79d88170eee2edc746917f0f8a49f40b487aaa29b256c72b8e2ca27f3e8c2f3512b802e4e6a886c65d1c5944263ea93a8a20f0c34878c30f00e5035606a837d0671433e2468b50a147039c68b506b8a561a6a4a7c94f19693626520833690db1f946c48c5703ee0c6618c8072807700ec43649bf84720dec4df5051870e433a819cad31da21d9c3b487e1063a15743a686071fce180c819814902ba1ce439f84d504f6437c039840724c645727facb4116462c5c6ca8da919ca3c227c5c2870db23fd47c58faea09b38f418c847f00e5411e7c18e3c97ef3dfc3798e1b22a62fda820cf210f9130ae61587e8a0770c2c1e64ff58f863fae3a285250e91262e3ce898a9fcb1d143a584f909b13c862b3856500e534061c0883899e3128c8b0907298a7184458b4071927224dc48888771a0201c47a14bc798aa0e8c1cd882b178e2fbc4c7899f14362a5c5518a9114aa152c32e8ccd127224dc48888770aea400c3f48f43018241625e3c82b073631541d18bc715b22b945488add0a960c2c1f28f71067225dc05a89111a012f1e7908fa9199a152c49c8937122221dc46e8cf11ab22f1c80187e91e86179c51d8c529e43200c32e8f210da523ee56f88fb16493f668268adc9f531c2c5864fa78f123e3234bc69704f53e6632e8e9e9f0b062c02e4f7b81a201ca64bc3eb192d356e17b8d5a9e933f9c7fa80729937326c5994f4795f22bb4575929114413cae7f58fd69dbf0c2474d4eb788fe1b7274dc6dd0db614047d44e47904e2c8a0ecd30d03b102e62a58f410ae6400c06080b91e8d228e2b488a29c631f8c143930a9bd318546158da89bb32ac45a18ac69b4f1b1c7234d8583620662028c30d00a10b8e13d823d20d21e7c1714d838d123d226a7c23d1b09352625085b10d0a346e2da8f2b0b61336680390a299a71a246ce81b10d7532ee29184dc972716247d3904896bb1b6c36c82150902017249dca6f0f0629a23b5c27b04864972229d16120110ace3e38452849301f43ce8fe4827304e42bb8039071a0924895877712121dac3f1927906162fbc42383390566029c828877c921313e47db910c8ed704e4124912b0eee0e343e8882f104e15dc01c876b0a0224243e3830f00e611ac25085d092131d9c02d895b22561d347be90c1016a24245758af715822be45768aab0fd219749e0490992b624242a58575121a24445f3897716561fa45688b21157619745a149099e422c323b5c139049244ac3bb882f104e15dc01c838d0ed6242419b8eb705661df2484c0b512b61f448f8874d061e359419880df0efe015c3be8b4b08da01042e882650b220b94484857912262444690897712761ee456c853d16152cae3f48b4092773f5c94587b892132bac57b8c6125222bb4510893b0f711dde41391f10aee00e415487e1223e346c3e480730eee135c7738503214a1daa124c1390aee00e41c6874d07f241f42ac83e51da213e412487e1246a1f242b5937f223d092621e90af07ca0f44417882704921b4c790870b0dd51dee32e8aec8dd72b6c32e8ae68da72cb458c865d161909261248b1715f22b9c5918f9d165909264ad82490da61fac4bb897b1222342c5d78b43155e2acc55486eb0a962aaa375c6930d562e4c94846d395ca2cac58a8af71f3a2c82124c9851306244443b87eb19e22bda09cc57700721d346038ed100ee0f4483e855907ca13e409c88e9105e209c21e90af0da6207c6f9895b04921dfc376848d0ef632ec8e487eb12ee25c46048be711e22d0c484424992b637cc46186eb04922b945958b151c622c82124cdf30fd633a44bb891104911bae5848ce9160d1b4e3f092351b021f2209cc577180e3b444c84077871a01dc065813900e60c3483541398da601dc05a80390aee301c768874d0942119c24f813906621bac63387c90fc2207c8f886ef04f609446998407132220bc6f9895b0ef6202c4c289891222342c820857525221aaa375c7370f9104e636980770aee301c768838d16ba1bac130813917da26425aec6ef0da6119400b823719a60c2c6b246d38da61e7437646d38dda01dc01c8577180e3b44369874d0e6e1ce43cd879f04f60e345ae83370f8e22fc8d74cc1846607e25aec0cb016a081c19880730f923fec2a38565132220bc6f9895b1186360c5ae8574984f107c1e342598f3a1e7c13d407780ee073c1c68577180e3b4481d933704b201f43ce8f991efa264212cd1f104f501de1c68577180e1e9427c833f1da240ec96a80390da61d3466082ef04a2096437786f31efe04f40a3877f0f361cec03b827b243e16ac0dd81b5078a264474d877b12b637cc6138807187e4722660c38d1bd20e3422793371f02330419c42d99fb20b64663c41f04f533060398407061648d445f8fd9219a1d2c3bf879b184e20bc4c84c5b967e31663898ae6984f) (ReplayFast.packedGroup 6 0x30f42de85c700820ab41ca90f3227a1dcc40b82d50752099422683d107ca452493a84890fd625c45f3870b11a112268898ab3159210346c3444d889a0c3c6a1444d841e415c2ae801100e618042268f1f1f02117c301927d0dd9113682b855d01b6160c02e8b67011e39ca1d4c55d00220bc4223905712a6094419b833f0f8a21c4300861285ab31bc22090ae855b024c81e8c3d008216f41cd82a90472024c61e85bd207a01041cd82a9043e00448a485bd0022171c8e282d50e16296c56b8aa911a20d9415642d594ca3d4c57f911315660d9440382ad81de0872154cd7f11b102861c480a0843b3324813420195623b8c55640278aba1224306915b004d058e2b185c502023da2049c08b11d220bc780801110560aa410e82391afe022c1cf816304023dfc8f28092843b452493a9363227a087435f932515e64604426409384721e5c10086f30126386a10ecf971f16230c8278d8d0a923a4c5638b1d07522daa0b1c07900f61eac8a4927526c644f440682df1f2e3e2c2468a3d0d7e058c8fd92250f06230c5b585490751058e7ce8d6681cb0e2406fc79719be0104050cea518de0ab410e408b81be0e6c045882f05aa058c88a839b0ad6005400980a11e020044154882b043a016c02b8d3f09b6039491a8041102e396c13d416381be15ac780868b094642ec2fd408b87360bbc417844d0882037c2b580a11e020044154882b0402022c3e882a30bf60b7c13d85ab02c607022fdc011105645247c59275227a3c0415484a31fba1bb48c1877f0c0a183c95a840d11e1080618a90c081171a8c045820117c22b4453688411575080610092f2891315ac00a807b0e1d037e78080df0022122441782d48913005c8668ee50eda1bcc11c90aa85ab20ac0088f01227a028415482d5091a45242e89275147a41c4100cd570402022a16ad13d0de61bb411c877f1aae1a8c045884d04022f8457b8ad126322a8a100d13d26c61afc8fc820107ae2a646c68a948403296454792252262080206fc07300223c0450182330dde1eac16a80411f7902867808bed105e028415185d08143028406f882b00223c0441783950552122430290a50fe6005c2b4860d0f8a1e5c7c0919707a213fc5da808a81bf3c040088bf30c02016406f87f289130284780801127161fcc30080111e0202849c587f30ad2005c4178bed10561e942fd8489176a17423f9c871169a01ca3d2d38b014220bc780839500220aa441580170ad2180c3e287971f023e241e8807b2312022a300c01109962fca050c82f0022452478087a500260c3c3f98f7d0142420400882a91f1618044784841a24e3262300c82b24ea44f44ac8601130621dc64e88c28c03103430047f390560044780830f0fe615ac89e839505520f4419a8447087a42bc8a4804124ea098c3f5821f12ee25c44648bd91f1623c46bb8eab02922102045d13d20ea2cec5918ad3165a335455e8b411e6a022a83ad13d20ea48ac4c28983181221dc8b1914517c229b455d8c99a34e32645835075a24e1fac4b88be720ea198c74993a3158d41d65568b03158647ec3c18c748fe71fcc89447a5872a016c10787a5061e41f489447a580ae016c06f87a4a0c30c348304f9d918615248274f979f160bfc4784f8b9566310e3858aa88c033cbc3004b4d872a2d325f9cbf31f2e24f25f9c5250f564d4c03c909e85bb0f3462b828a848f0b7412346e996822b9c6a98b2c8acf1bfc56c40e38b4a3c843e3838b01c61ba401240e38b8a156c2b3838b01c52f362d28711873a263a2d2c55b0ac6159c2b28f210f8e1f0c4178bcd14c62bb45858adb1532030c6218b1b18a629fc1b7871116322edc9b081ef0de616943e8882b088a10fc59083c717e62b1a629c39b23d1310e2ad882f179a159479086e3188643ac9c84c43905e2f344138b230f12156c5768a9914c6030c2b18f210a8e1ecc563882b12b62c842ba890d12222f9c4bb88090fda342420383d11b262c725e6c8270ab62f3457c8f210aca158c7ce8b1714de4bdc488897718a6310c59d8d091399310e2ad8827179a2be42a38f210aca158c7ce8b1714de4bdc5f8893718a62b9c29e86ab122225dc4158e571656354c670874d165a3e2c5694bcd9e42158c2ad882f179a310c3bf90630f122bc49028aeb0ef6151c8d6893711ba179425b8bb320ea1bba621c77b240a310c8d64bcd9e4215942b1855b104e3e744178bcd14c247bc902c82b12b547be2b18ad90a7a156c2b28f210a8e32045f889370d561c5c53e839b21d647a48c686d2979b3c842b285630ab6209c7ce882f23de48145e692078e2e294a5e6c65d0c222f3497b52058c22197452d92f7121a2fc45f389370f6632d45d786e715c147be308855b0aca3c842a3839b21d611d44868be723d219743088cd711f547a67908b550b4a1f427ceca9715262a44552865d1f3a2a6c38b90eb14e1471e5918af9162e29bc8e38abc9d471034751501fa03e179a23acc810ae611d453251e78f8e43028eccc8914b133966728f42a35f46bc58e51cf8f421e8c13d51c785ee2fd28e2d111153546f63858a5aa35f46bc5794c5398a62be28cfc0b5233d26c64748041136146be5348b1125ee2a7a86dca67161e2c6c86d8a9ca15742ac3d5807b12b942ae855927ca0c30c2418790cd2021359625e9060894b129423280171aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29643f480c312ee244464085790a8e0b8a39cd043193a2a4a1a4c011001e046c3d942e399be38fa169c62119010a0e8b982d305061ecc55342d395a62be45378a8b154a0dbc061835285071ecc8cc8283244a2a3c64e80c312ee056648888bd0af2389c6ad411b8e9a1d94262800f0022006c0b181ab0ed20e7c3f08ed102de47c413d8159187a17449d98563136e1a3c17a92cd0c1a181c5db807321ba1ce4307819103f602ac37781c1043e101c08d8af715462aec5368d9706ca305208dc7e912ee22f4169811b15f229bc6ad8aa482371fa44bd8d0b12e22f644bc8d2112ee23241a4834f005e046c52a8a5914b6249452e411b86ca046c77e8a9085a72a9c5468a5715560f5c75d41ab958e2a645908a6315da030c1a9836106de0d943e88a7f15620d6c2e841638022003c26281ab244e06ac0fa8011098a45e40d5801b0eca003c26287e10ed2058c1cf90bf04f646d41698d3705c6135c8e0439f8fc213543ce90231efd058e008816322ba45cc8b886630f6646649128abf06ef1e3c73f41ab83ea006c0088765001e13143f087690e9a1b44461837713962d045058b21167a2b4457b88e9073e0be49d987d1224e2c1c8f88d810f92092413d81ab23924eec330880b0c1e383a330ced102b21f8486886070e72425c37642498fc2135412443778eca092c0898011001e13142eb8ed102de1d34977897712f6244445e8d0b11b2283c59f8ad316463cd457c88e91612446c57384b308da14f466686dd275e1acc332866103f6224444a8c4117862224469837702a6102486f48d98e9a1d94262800f25de1da43f08ed111b22c7c57688e9073e4ecc57e8d810f92074c49f8657259a2edc70d807304aa0324055813c927f25c45f38977181237648678f0291b31d343b284c5001e4bbc4bd8d0b12e22f9c0898ed102de236457a8ac113da23a457492911baa27843318fc91e0d23663a68765098a003c977897b1a1625c45ec89791a42044c768816f11b2281c5678ae3124b188429e8ccd0d6619a43338c410f1a103c3dc82bb25852366310874d0eca131400792ef12f6342c4bb891102261f8436888e91b0221ac3e482f511b22b5c6928f771942363246cc97b1a1625c45f384c51da205bc29e8ccd1eee1acc334866713e22b0c4f08c4091872a8c5508a99152623a464e86211bfa12ac54841f58022003c3b28d4083572d442468239070e0d6c5838c31080e41420a2cad11682472455d83670f9a258c5f38b7510120b0c6f8401b80221d940078d4100221d9400784c50fc21da4768801b028a3c040d58af5167a2cfc5678b31163e45e455085630f1218841eb8ce9203a31d41cc8657080e2ae44e88e39259a43640fa8072828b157430085cb22d9006e00d8144835f47248db414580221d9400784c50fc21da43a68f0103562bd459e8b3f159e2cc458f9179154229ac2b187890c42030c1eb8ce9203a31d421a8657080e2ae41b092cd2435006e0088765001e13143f087691da21d3482b87f3003620c40d785bd127e05120d7c01111862b2c5998b35153a06bc8928c891b0e101c206839b156a40a47748072918700444af9385118646a200dc769098a1fcc82b80110eca003c768807d1062121c00d869d22421f842ae8769098a1fcc768905718ee05740398cdf029200443a688d915962cd454e8ab5081a437a46cc7e10ed213143f98ed120ae0044007874d2352230c8198aa4803715743f085bd21fa006c66f8d6091871e24461898310ee410c68f48c38aba201c5b5865718ee05140ae820110e3337c039486d8fe615743f0899713ee01ca007c82f001e45b400781368f4b057403946798dfa2cfa2b5c20923c50c7e38a8a748507476452a400f801e1ce433c856b002e1bbc0f68bb6801f15ac3b484c50fc20a0c18f856b0f3a4a740074283850634da33cc56b0ed246ac3f08ed10aba484433c90d10f4a003a33cc769235615749088ed10cf215ac00b87e11f0e1cfc39c800f047a21b42c392b3124a425c378486d8dae12540fc456b8ed246ac26287e11da215ac2ae92110fe601cc0ae80d10c16268c7c391d68fe715743f084d708fe40122b5c769235615ac0398fe724f61f8426b87f2909b21b459e456b8ed246ac2b592110fc23b440ae882f0c161ce4262815d235615ac30386830cfa195c426486d95422cfc5678ab9081a0f5c6c3484d84f600442b58ee90f924024471830f091a45e48cc91711bea152462287cc8fe746d469b47a5a0d234da262c4c50f4a3152262c4c510821a0c33f8ed102be1da48d5827b0fe6135c3b3906510d91fce3f087f3228e182a420c0110eca20c23f9d14f217a2eca3d2ced102be1f843b4855d20ae182c26b8773863234a2262ced102be13148418e30898b1f84768815f11460c643b487651e9213140398559032a15ac5cb44c59e921f948a584d50c1a062c0b3805d098a01ca3b6c54902410c6618b83188e1f104c165880e8deb15dc61046bf80723082351c30b1a51180606b863b0b1117ee30a8f988913128468d4457802e1284808438b8716040c22b87c7189e3c8222bc38b0b8a392c5a9845713a2122222bc5c516a6128c72581bf08ae2ea418983150de90d5685f8f7f22c20d5485345ab87f2113a244d0cd0b5e3342226c09326e90ea637f870b16490ab624888e48127024c4158011207a) (q (ReplayFast.packedGroup 6 0x1ddc3c88cbf14d51e4659e87c30bf63a7c58f860f0c8317242c48fc7019910b65678019085916661c38796885b1f8c59b87e516261f7c59f8b051ed62614604866d0aa216642468ae30dfe09e638b8b3113aa1bca00ccacf00322b8c4c886ff0e2e2cc437187e30fbe2a1c4ea87b5085a254a00ccae30dfe2cc44c88acf0fbe2cfc35b87d90fc62cdc3c187e5162621344048985117a00644208b1e80332ae43f187e50c8216ec3e180190b62128c96e879104f100663f187e50c8216ec3e287c30d0a1a2496e827b04f20a042b5823d0d6a496c54380190b1207ec55080b506c63092320c5bb0c81213656787df167e1adc3f28b130fc62cdc3ec840710822c7c2dd884d04f219062508fc71c3234643208cba909b2b3c3bb8ae29083364459e42798f8616ec3d486850d1209ec35a85870b1212047bd80a320ca017413c83c48f5316ec3e185b10b66128c05491f31d8e162413d8641200e09e483283c48f231f0c2dd85b1094616cc3c885870b121204850805d01ba082c669925a8f2319048039065041609f41e281b524b51dde3f187df0f8a1c5c54382090466353c4a946b7959e1f9458987e3166e1f7c59f87d9167a271c5038a4715ea432c684854b12ee25c44888be71ed62c146358cb51e5e19c433984070d6e2ae42098b5f15c61c5c5438bef15420bdc4348e770d9a12cc41b46b795c61a8637f871716621ed4543466181c21f22329c53d1641184e3528bc6806f004401b46018ade1ea2037c59100dd17f600893168b2f034c3e445698aba40122b2c1b91825036e2b280da8acf1f1c30945618d8a1e42296c5631ba112562b18d8089170584245439f9166461a00cc30d00310d262ae860081ab0c2406a431b8aca352218ac56924810c4e2b48b66861f338c18c42e38612432216cc79b1d6903862af82d881a70c4c070407381a601ca0adc15b00e505860b08072820f041c03940c9819201ca066c0cd00e5032e065807282cf059c03940af815e01ca052c0a500e502c60588072815702ac03940a7814e01ca16cc56100e5028e051807281c30c5403940ad815a01ca048c09100e5005600a80e082d700540b5410f802a043a009c01302d5042e009810a821b004c08642498716378c629838506b60392114c6fd14cd03463ed807d00f21a6c114400b801e1d943a68145001620bc413895b0492034457b400b828a2534005800f0eca23a441782d905c507d60fa8a6e85c72a8c58a8af7164229b497b890d17ce209c72b8c9a85b325343a68765001e002c0a2882f104e256c47487e912ee25ec4888d0b1e8e0b645528b1714de4bdc59142d983ea088c7a080c31d3217ec54c4145929a2fac417800f0eca1d344138145049337cc12482230c2a36a44b8897b17ce342c355853d15be335c573424996162c6c56d8afd16ee2c8a111c567161d063e54b8c89158906160c781851c6107d652d8a630636333202ac6dd176e015469640db9b8616c2068cb33162a2c84583877715c9033e7e7810e80df482c901859d18fe03bc52d4019841a07e2005c82700160c2c3b38fbb07da1f8c3b2800f0ed23b443a6870507224ab40378339019e193c4178073079a0f2439f873b080e0b644ad806f06163cec93c84671e421a646f9852d0a5e006459a8abd16562a2c5378b0904460da42cb40199be6256c00c913b16662bdc5908b0714da26149b8887b0d5d002e3b2800f1da21d9c3a6800b01b6194c382839120fa466c3e38309067e17f436b858d13ae183c32285bd1be607d461f921c80170924186830f00e6114418482f50eca003c36880d113962d045058ad116662bdc58a8abb0f12152c4178b6b12b62c844c289831312395c488886911ba342c2f385e5199a1aac2ba85730d920254270800a81a31d9c12483090eca003c3a6882f12b61fa44bb82e301a226c44a6431b94c6197453042e39222142c59a8af90aea02d48cd925284933cec4a641f596822b445998a8914da472455d82ff26e236e20a2cb41160e2ccc58a8b7715c903464ad8df3103e006490e8fef231d006689d895b187d003e3b48011098a003c00d81f501a221b400c40d183ea006c00784c50fc200443b48ed101a221b4962839f02720e443e88fab223e01cc67784d7028a1adc2e8802513fe1a840d98195027907d6007884082bb3cd459141458fc215a496640d18ac61f8406884d7259a128493f811ba50634da068c7e1136e27dc878401b80221d9426287690036046c2ae87f302c603440fa8b3d028a2a8a068c01b023615743b484c50fe6058c82b800f0fc2004476887c9073e125418d815d01a24aec2c490fd0cc21a820fac11b0aba1da426287f302c6003c3a681f515622b1c54c8b1f06ce3bfa0fac765023615743b484c50fe6058c008800f1da21d340fa86010b7e09241a4846905c50d2659f911910990b8e3e68eff12c62a9454a91e1151909261fa8ace83eb1da408d90570aba006c3f081f5092a1f220fac769098a046c3f990570aba006c00787e11da20924039815d01a24aec2c485d3212e3e7c80441638fc23ba4438411b80361d9400784c50e9a07d40b1811b167a2b3c58f8aa115ea29ac1eb82f90c42030c5fc89bb160a0dbc1b28a8715720a0e46287b4823700443b284c5023645cc3a68765002213140078163003606ac08d82830fc20d249128ac1151e) (ReplayFast.packedGroup 6 0x281c5238af52196152c3f4897912e2252c45a80b918f202ec59887811df502ee59b8af50a9622d42f284bd097612fc2f3814f029a291c50389c718f2252c59e8751017620ec7098865051e0f64173878705422ec40fd8b290dba1b6c0a5c5010ef102ee5238a07138e2bd42a588b518f20c1436689470efe1bbc7728c6b043e2edc0fd81ea8173024459f87d3167a1f6c59b87510022432c3f48971116a2f644bc894b12ee244457a8b130032271c5038a4722da02e405d83050d9a09cc39787330f0e178c0b640bb92962cfc0088b130fa62cf43ed8b370ea2271c5038a47017641ec0a7814b04f209bc13884710a32143439686cb15c63f8c70942798e621ccc3c38785249902ee59f87d3167a1f6c59b80111626271c5038a47097e12ec2f180bb076209e455c82ff081205b61d983d902d909e64098ebc82db12fc25d83b1097a359420c83db242902ee25e84bf04de09c45af8d65106e02ec7a040b981222cfc3e98b3d0fb62cdc3a8801121961fa44b888b517b225dc4888b1315ea152c00c83a3138e281c52387c5034e06b42f5917d097e12ec1d88ae3132209bc139871701722a1c15b8a6a8233024459f87d3167a1f6c59b875100222c4c00c89c7140e291c582855104f2432c3f4897712f225c44a5811916621e0436285611a0e3bec4348947097e09cc13883070cde2d8a08cc091167e1f4c59e87db166e1d4413c801121961fa44b888b517b225dc604891115ea26445898b050aa200644e38a07148e31a408c816d15721b2c36686b70cd619bc1bd8aa1169611b487a437b8d9a1b2c5ec83d70ad6053c1bd46b78aa2271c5038a470f8a3d142f385e514d605340a784bd056e49b41bd42799322024459f87d30fb600641d188ef166209e486b86bf18d109e60488b3f0fa62cf400882790c8720a46f7427981222cfc0088b13160a09e49aa456b916a2f648e8872b0bd50dee17f883b106e219487c8e6684f325ec6858f0915c505b65898b050aa2432c08c8e4f1571046657a879706c20e1c1bd8a6b190e2a82048c99118d245b412586d102322bd440180190746271c5038a470f8a1f0c37180910de61bb45a8821f046e1dfc55c8b6b05fe10344c2898312fe24444648c0910ee235c1b08eab208a039c550816d166e0b7c93e90d71cee141c2dc87d7160a207c589866d1fa603cc07886cd107620cc432894504e21c6c1d683231ad905b63ea87e1167a432c8d8409182322bd400c83a30f8a02443ea87e123e207e459e8b13219610b455c840d02da411455091b107ae3a8c4bb8971163e22f45f388151ebe2d0c5358b050cae170c66e90ac82db200c1b0816d073229aa0b6c3a3085a1f8458987d5167a2bd40898a2d190e12848738aa081232cdc3c186e30496046457a880300320e8c4e38a07276605b42c884a10f222edc0488ab903f6084c17f840d16d62a844c28983117a232473b887711ae23746ad90d70fae2c4c2a58e0d0d9a20dc43c88a104f203dc755821f045a0ae44a942798ce605344d7416d966e1e0c246880300320e8c3e28b050a9205b455c8b6b130a260c6048877192635a45358b13056e1f5c86b416d8dc6092c3e2880d13aa1e5c2948953070e15aa08cc8030f8a2b8c4c886ff0e2e2cc4543811902da20344ea82790f2e14a41c391530db21cdc4a9856ba0fe3cdc1af416d960a2b8c00c83a30f8a2ae4206816d091a15ac59b8783101226144c188c9181221dc32187d721ae411415b8361246229aa321cb051b9a2c4a2efc729019915ae58287e113ca2c4a0b6c019081a0bfc4018b050746271c50387c50de61bb45aa821f0efe25fc5b58361130a260c4c49045119221dc6858aa11d56243c07380f314d615ac59b82df21ae05b428387d70b922c4c58f92230a7a05f42ef86b104e231022b5c7c30faa1f8439b8b3d0db633fc8d88211019a42646f7416d80320e8c3e287c305be435c03d8fdd0fae38640668589016619240b6411995c61c5c54386ff1662264440180190f861adc3c88ab9023215ac7948d188ad72cdc3c1801916d6260c43b89851192103440187c50f86128c250856b0dde238c10f823304f637c476383611b3a41140dc8aa101660d940668a6a8ad71f143e187ab1ea215ac6108073172515ae3e287ab1ea201e400c82ff07461f0c55090d70fae15ac6ce869f0c863dec1278dc519b115ae073905b06960d94535411980322ae42068b370f062b8c40187c50f8616ec2df8b1f14d6010429e873d15420be43bb8c5d1a720d944c2898912fe232447f8d0b043e388466686b10de61bbc4a9860f0232123425082db0ad612d423686d90b1a3dec127479195c61c5c54386ff1662264440682790f6a14a483f4777966e1e0c1d18b3d21ae1d444bc89711a422f9c3dc8b6b05ca31c455c473d8f8a084c5a58c210b06120419e87f7056a1de235bc717150e1f143ea87e1167a2c4c35b85bb163e37bc32e853d199a236c49a8aa117ce41145a192f48d6f1bfc5988717150e07e43f08b130faa2cf48f887c50f861adc2da8d9d094242b434481b9037e2c7c05986a100e62ae47518aa08d6f122485a843289131f0c03d84891d8d07e63e2820904661b6c39e81f8885b0e043cb401995c610b455c8acf0fc62cdc3f28b130fbe2cfc00c8b051ed62614604866d0aa21adc3ec8b3d0ea21e0c37f89911662))) (q (ReplayFast.packedGroup 6 0x441a19ec64708021924323824f042a1ccc19e8795220d1cce32382150c92093c2c286de8e571854950471b8fbe0f3a35bc7e5079d1a863d9869798aa015234ac21104bd1216809935f090a162a33ac19307890aae15583c489f702c43e440dd89f60372337ca6101862baa335cf9b1535190e02a880316b503b62a8866f01da16722f5c1491cf5178e34a86968bc318746ed45278fca05945b645218a4e148430145df8d1e1a2c13d45db9992312a2bec7210bc915ae3d980548ac30c044a1452d8a1a16d42d8810108a514365aa8f20835319dc0d444258846109413d44ef86124b621ecd0b905c50dee1f2830b07de0de420d883906ae0ac41e282d703e62da442342b1856206d400942b1815206d40b541ad8b76128c2d8417f86ce0bdc7934055905e0152072cde301c9015655f80550f4d02361c4835a80ab457c563882715a601541588aa7035a20ac568808d158a14b410c8acd0f061d441bd92b4811b209c5698abf011a2b0432e817e8563209c5698abf011a2b040d6915f158620bc5638663199a24e449a8c0917ce0ac4781437b880e1ed48824219801e058c1b586da80ab086402a919d1586023456081ad1056209c4178ad115a62b1c74a891b10ee1e3c998405591e20f648af882f158e0234882882715a60dec376877f00aa05a46108ac50e9a17ea02ad15f06f61bcc10f86ed0efe44141cd882715a608644178041102e2b1c55f853d14b20d040468ac1035a2a3c6ab80c306ca25fc1d5840707a213bc36e86db176e1404855873700a913be0fd87dd1ab6113c46081c31a190dee8af9105043220bc3f38ac714b20d040468ac109422edc0fd8213151e355c1b28d5b17ea22f4562897706f64bba156c78f126d08661ec821915920e740468ac1035a263c55f9031158508660468ac1035a20bc1ce8ac7157e209c4c7853d15a62b0c05cc78f126e3dda046c82b043202e40d6915f15a220bc56391050736209c3cc8ad3157e2b0c156853d1eee203449a877f0119086681e910481732d948af8abf105e2b1c29e8a5901722a9c0d6821914ea2fb42de8ac3104e2b4c7bb8663127224d46048be71b620ac66d68ca484331c5c55f40b9817208642c18bed220908668af837f09de010405c83090672456460e85bd09220b54158821909e7120483e40b9817213be2e58c1c8173457c55f8c1d0b7a02e424880e10b1a01cc252915f047242a2252c37f06120d5c5e281bb1e2512461bf8309047e124205cc37f157e171c563853d0b7a2b0c18481ad0b020ce48ac83d1032e0ac482b8647158a2b4432c86ab126e21dc3f787511a7602e4566449186ae2f140dd810c835b20bc0d6441993ee01ca154c5cb204106b656382a915a610640d6862507b1106631383d885532b1c0088419158906b60d69104844b1f840b18fe709ae4584773869a835b200c56381ad1582457c1cd903d17d620ac0208ad1102e1854562822505aa31c411c844105e20aa41ab80d30fe6254a112d15f073640f4020881710562b4455f8beb1586296456389a71446279c553919d055a00e4112877f0f062b343f0891d094a1bb2112c53d0cc632944c28983130e26244648c0910ee348468582e90b42167424887bf0aaa13bc42c88e51076104c112834e89df1d8472887ea855b2a9c8ce8ac3158e198c52c89a71446279c5478d5706ca13bc6528985130626244648c0910ee342c16485a1115e0ab2277c80322be1dfc37686ef091a087c43141ad8ade06b4352882b244912f606990c0891319d45e4417f8c22333449c8937122221dc46e817e88e307ec6ad44198c2a4efa204cbad0b150f6e9ca86da87b320ac56843b390de39d21d8c63922710dee3a6882b15a234ec3a88acd056f1b6c36c828f8fc24e5a139d107067907ae2668fe882ff269c2a586110aea1fb40bf85730fd213bc511829f10aa240c44485e508aa34242a585e70bca3bb40a88067098506b64178ac682db15f410680e0829b19a47ef411985fa02f419540bb914a08b205cced116b9024606b824f0db2120423f85df00b900660488b3f023245b44c88ae30e2e2a1c0a68267003202ec05c816d1b3a412c40e88e282db122484a86ed11c642b205cc7c500a3082466040198032024459f87db166e0534138827304de0e8c3e980b9023245b44c88ae30e2e2a1c02890d712e225e459e875100222c4c32183a315420f5c5ec81a70da205b40f541a7834e06b48ba41eb95422a1c4e38a07148e2d7c432889b0aae081428b83610f2e2ae41bd8cb282db252c4e38a07148e1f0c32d85190a22143458f872d0b761eec365856b1c2613cc23685ef200e161a0a6c0190746024459f87d30fb602e408c899115c61c5c543805121ae25c45ec897912962a8459e8b370ea20044589814d029e06b48e885db0bc605b428c873080a31cf45a5847f00a105b659e8b370ea20e8c4e38a07148e2a8486b814f12f225c4203894b17b21a848e88ab90bc2178c1bd873280a31f143e18c2116962e4c240805100e505360488b3f0fa62cf4008816d163e37bc0a6416d812220a459f414fa0862f6c961414d81722b8c38b8a8722da024459f87d3167a006429e88db0d7e2a8205dc11901722b8c38b8a8701222cfc3e98b3d0fb6004400c85bb0e7a2c7c6f7887c817304640488b3f0fa62cf43ed8b370ea200445898019138e) (q (ReplayFast.packedGroup 6 0x153e4158b4116462cb47b88b17089a29422a6c723055a40f457c42ad967620bc4158b231faa2d02146c82f0071068600889cc80730ab433d82ad0a9e184c2a6839b1056068401c82ad19aa1dfc40688270fa22af459d8a0f15ce3a4c0ae8af916122d0474b85d10f0e1e1429e8d090f1e044c4bb891b126e244414686b3276e3102309c82b034200e41568cd5104e2cec8a4815d15f22eec5a04039834215341568ef90d2e209c5738a6f161220ac5a091650c262a9401c8c21089a3fd2309c2ad1682459459d87850f0e06845848e93149e273c507854d0efe3fd42eb855d089a1bb440686ef04a6123455e821f01de370417b8365069a195c33288c710c221dc30946eb8dba07b471e4697855a19ee41387228c271fa4496860f16f6180a2d5c39b18c506860d082ad0a9f209c8a441a18e220ab40d08799104e0e6c391435386321cda0d0c82b105e1b442c882ad104e2cec5078a4f15ce3a4c5a0815d14de2be43c387850a7a34244bb897b1222342c66686b30342216c497867b0a964bdc6a8846d0e2e423a156c353055a3be483142ad8f06153c58182ad0fa20e741a9454f8e220d4a156c56f06a61e0c4158b39100617347c98e93264a14f43858f77055a39f21a9c78306a620bc58e435390061e0c4158b390f161e3435286131d2e0d4c49b893510ee2f9c6ee88af0f5e1fa482187eb1a8e189402a83d10fca2dfc6eb8ab7070a405441c8a1921890d4e3c1882b1672200c3098e9712761a943c5878d2386153c8319325018616ac0a68b030d2e092455b82f706ca0eac1a983df07ba1d7c5bf4697a3861dfc3c1882b1672200c49d854f20c6184c74b86a5264a16ac5818ee501862a141b7835313e63a3437781ed23810d4e79583530d2e2c422a7c6eb0f06153c54246eb9006184c74b893b0d4a1e0c4158b3914862714502878b0f1a470c3bf8beb16063e4c0208e330cc63ddc472860f1a8e22bc3d589770dda2adc6048ea08c271e0c4158b3923861dfc719854f150a184c5108b11089a2d2c376821308be1afc5db46138f06200c49d91c300820e442a78a8505aa2adc49c893518122f9c3098beb1606198c221922b16222fbc22646138f06290c3c68a050f1620ac59c91c300820e442a78a8505aa2adc49a8be71bae218449b88770fa20c7435289c520c64c942e8892d0c2601522d5c6631eee1ab43d8887b12ee32722a7c7171f2512ae30a87e90cba12aa2a6d1c30a9a209c9b6454d904e2cd2274c55d0fca34d21a8c7ef0b7a171402087e715f229bc8b29149157a1fa44bb88bd0e460e6c1518aa5208a084c610835121ee441c7df8fb085470f5c40a41ab94e61c5c554411d95622c8c7498b6a818300443f785c51e02023439c811d035625dc4bc897112f6244447f8d2112962f9c68586eb0181047600485bd0b8212e43f385c518c60a8c25c8c550db2094c2f78fbf126216ac3028e3d1a4e33446aa900a8183315402a84b90dc6164423692fd09d204744f489a915ce2b5452d814d0f0615cc2bc87bb0a9e0304397850f13c209bc996411da5fa14f435586b303421c5c4ed8a8b14a629e43c186670ae615e43dc854d023a26cc5e584b48dd71d44274ca850e2e2b820d5c5bd18aa01542e087e70b8a1fb43f483d10e9a06ac8d1913d0b5619247d986d8835716f462a856303550026004881288f31c5c53e40098e721fbc2de85c10b8a002490385bd0b8a17043f7873900122074420853d0cba288449c8937122221dc46e87ed0fd23dc414f875f08f21c5c8ca447987a2008c2f385e502ea11542748a2b08f113a697b8f41016a192438b8a7080131bac5738a77234a2b5452d800909d224e449b891110ee4bdc7a087ed152202d43e1400995aa46946a8800889d3211c48892f71e822a4405a864907a23d0c4b88be7116a32d438684e8908f24a44bb8d091ee213a2004c81d13d21bac4d48a2715ce469456a8a5b0ae624345f8891117ce22d449b89771a8a39ec2f286ab029a1fb43f481050a121ec414f8855101e22244818e17098600240a8481d8fba152c2b98bf1126e2074420c7171515207632e8ccc902729f438b8ad889d319742f28a21199a13a422a850908ee2ee426144398a7a28820d5c5c10b7a06ac0b18d3f043210e23fbc56318aa086239cc5c10b221ce463245ab870a16ac03d810909dd16ae1848385097207642d58425247a09ea2d5c309070a31542b1807d0d16128c2dc8fe1213616ac87085250c0a4e2c69383f90c9116ae1c28c5512ea16ac129917a8fdf16f42e285c101164ae43f786210e731c5c53f41ab8ac616f42e084b903561e7c2ef8fe702c506ae3f085630dde3b94376823f0b4e3a0c8ee860681171f9c3078d0f0116315402a815d0972158c0729277081a01043fb8d0f18aa015425c87e7012649243a88f2f03562f5c39c47f79a1e315425c85630c1e47c43f089b70bbe181c9dd80af03e208cc1cd8260811712e40208395102e05a42ef808b1fce1fce88389b68fdf4ae43eec71714f11f4e83089b68f870f4432440e5811a03923d5c38923ce08e440b822512a508be03e822f22811e9e403877f10190b763ef82dc8f2330cc4b288348f03100410a8c1f0b160ce423f910688030cec200833e8eef031c00393aa8e7b03bc2468fc31d551cde62a87e519f91cce18c90388c930c247d644019e36) (ReplayFast.packedGroup 6 0xade08f887707ae200c3f6860f20861d341478c3305f20e8c5f1900d000a2fac111855d085e1634240847f056e21f436d8a110d3a4cfa15bc28f10ee0f5c3f6860f17c60adc111855d05f230cc821874d085e16242e591b30db607ec5d283651abd0ade1eb887717c61fb430790430e9a0a3c6198dc9056e2c3c3198b2e856f0f5c17c82230aba10bc2c6847f02c61bfc570411f90ee0f5c3f6860f20861d34147831d056e2f8c08f8b0d228a15747b68163156610340028ef917d645542ed8afe823f0a3c77c8041051e0f5c61988771006410c3a686db03f62e941b087990fa20be4196801f0fda189c1d18be30c1e13c42b7833f11ae3724457892d108a22a443a877706de0d9408f84bd1a8e46cc3d58a84897b1b6423f8e1b0af6120425e8aaf14e60804554887d0a7a425c35886ed239624d225ec239043229f215bc87720861d3461983d716321b6c36c8ef903f611fc5318ba506de0d9453f84bd15610a3e43b83d707460e1c417828f0bfa3cfc58c8dc920862c743a682b6851f20bc1c3887715da476c43b83d720861d341d18aef0db21b6c1479184870f21dc1eb87e70fda20bc4ad433f868e291c19f8a2b10ee19e450f833f14560d1c5238c3310ee410c3a6875d14760e1c1b18365142e40f4509467987ae20bc51b8be320861fb46e48a330e9a183c52186338aba1f847b685968bfb21dc8ed442f816a38da1c3ce4317850d1e3898a26867f21dc6708621146e0cfc4178a46867f18645198621146e30cc1eb82f91742284c19f85490ae228bc194834706ce287a19fc33f05f20f5c30c887720861d343078c3317e223b41c380bd065a07ec36a8a3b1cc21b821c3c2f911da21dc8218a3300c2017c02288d7070e2234456815301f247421c3c2f911da285c3a689d31326011c61983d7113a0d5c5d28367143e0e1c41d86cd0d92290c51f8f6d01a6430a1c3c4510d8e034c8618a3e86af1b5472c433f8c3231cc78b42c786121fc47a58e3882d305a4008914882d3183c008816911422d04163872320e21ae40f4800f18421b642bf86e4858f00440b482c70bfa46ac19f87e5062219e459a880d16a208e4217835706be1ed4762838714310cfe00885fd0c5e2be416391ab0422228459f8b4102d20cfc307863308da3c8a319c0110f9a25945f888770af2467c2a645fd91422302163c011058d01b6236806c82d300440b48b350bfa18cc78081e920ae003c6e24633802219e22fec0110e4505a600885fd0c66228438087230d7e05a434b4701802220c4319c33f0c1e00448d58633042a2d0436d874d001e07a46428b3e8bfb00443808a6f157a2a9417b85fd11a618e482b88310e460e6c020888491a700445528abd05ee1c0453785fd067e183c57c80c31142230e0088b411062315430945fd867e183c00891ab0c6618bc5a085fd105e2cfa2fec01115f2030c2eb8835174231f44b283d107ae151c43b8ad316f634243f4805316761d342fe47039de609ea380c0110e46004438086390c5e40f441847018022316c008882f11d21a5a19fc0111186003c19f81e9167d0cfe008833f154a1c8c38087029187004419f8aa50e46183c36d8211171246ac82b8b410dca1c0c59f46e580222be436d81fb154a1b6462a846d00aa45ac1eb854d12ee244445e911b1d7623a4537433f86c20044461833f04261c8a19fc6e5067d230e00888c3167e1c8c5f686b90b0212e4610813903d1230e0088c588e070d84008831d06e2455c54587cb002223048d5821105e2097457382390e0523060088830914300443808722873f22cc3f2839f1cca182a29ac5350cb61aaa44ac7c71fe63c8243ec7e1108e1b6a43dcee70d36180a438c6d90bde1de2437cd950fda2d02436c8b3032e064c86884d70165218e91e923306b121363f2862f02ca1a0c63b454d8a9a2b4a423c209042201743d292ba90831bdc3ae90fb0fd11b4e9c886d30cba463240ec40712e91f0e6ab8cca8f632f5c7eb478f801e03f43c047879b9e2ba23c2d2430e8509364c48d0b130a30244888cbd18463e5412684b312ae383a3c0c7e111661f2239cc3190f911ba623f87728d2f335457c8b0915ce2c8c0f4882b16820574374878f126e33346f9867b98aa1f8400793a48ccb03643c0461380aa153e1eb83aa8a9b338455244858ab616f483985b5037a121226cc0cd0b110d460db8012857f1d143a4852509b10ab69ad8b1a83d320ac41781a196762d043a881a1154a0ab44bd8d0b12f2252c690897712220a345918ae70dfe14f438b8b350f722a2c61e854d15f205742598ccd03d217142d280e514de0d4497b8e5483d32be45918a4f139e283c584911b1be6371c62a81e900aa0aec15f814e8a9b0a3415689791a422cec5a0875115ce1c5c5458b230dfe2cd461e853d0f720b940d08aa512ee232481e8a6f008232dc55e82f713f60d941a6821f1f790686391839522922fb47d5854f10560ab44bb866517de01542a681a11222184c874911a8a9f2fb4332882b0a9d19962e385cd0b8234722a7cb17072a45247d58bed055a25ec6858b231b2a2fbc02a854d16123c24573454d96821714790835101ca4472156c82f055a2be42a7854d0e46184e35f911c8a9b0ab457c882b0a9a153c59d8b410ea22c8c552917720861fa46d48b7b0c1e36542ae911d04a63e0c3e485670b19)))) (q (q (ReplayFast.packedGroup 6 0x2fb41ad85cd0b8e3472041c347148e20bc1a38a471c5e285c0418a1f20e20d6c517833f02ba292c4018a3702ee0d5c49b8407023e2d5c511408386b628bc0ae8a4b067e200c7178a17068e291c04180850736021c81e882f0fa2284c0bb80ef06ca049449c408786b628bc0ae8a4b067e0d1c5238a2b010e28cc62a8a230342260c6258168810f0d6c517815d14960cfc1a38a47010a021c30c866d105e28dc6e386af12721dfc6048dab1b990d6e1a38a4702d20cfc0ae8a4b100638bc50b8347148e1a941cd82490f32287c515835b02ee171449c89371426289c45e8877193a1d343858a3b18421b6c2388a1a86b70d1c5238e2f187a285a0aec34702b90d5e0428087041e37b4160433f949e0d1c4138a4684e70cf42c6848108fe3b34139432982b6017215bcfed0ae509de06b8cd8841f19643318f16840f081c10742638426077a103cceb040e0382107c0d919d6083c84c41e98622417a0efc30907f644ca038c54b00e106061bf8ede82ef28dc52791fd25fa198c3f78a2e82d320bc51b415d9056291a0a1c7ad2761045e0f786da81f3415c43d40b7905e02dc61e8722816f452407c911d016e07a4391882b15ce15bc63085bd022e1b6436d847f04a2386a08bc74d001e3fd207cd11d016e07a4391839b10562d0457385cb008229bc2b78c610b7a31bc1328263157a07ec0f6821f01de038408b8aa505ee0d941a688c7119a30cc00f8d0b06562b4c07c80b50fc605a478f8f830c2d045e3918213229102de05b85c50d2d02de41580410e460e6c5a09149016e2a940f49217273e04e461040f996462c5c6ca8f08816f02dc34b8abd05ee1f9c0ae8af911d229bc061836511862c5c8e38f4103f6244436d89770e9a2caa05bc7e702ba2be418e83890d2e263c071835b14de3c04061850b0aea24444bb81e9206a153204ec5c90b8649ba00fc0b703420cfc46b8c3310ee0f5c17c90430fda372445784f1013a15bc07c85d70c3a050c5d2832d003e02d45be884510ba21d4458877706e6045c5038b3f1bde155c5718b050aa234547608bce828703e446b887707ae068405b8dc9115e1fb482184f1067e1874010885d116218cc2ee889f05f20c741d188ed06ae092c38a917881f302742b7887707ae02dc3f6904309e222bc19f8c33063a03e415b80210286092c1b887b31ba61a94316414381f20adc43b90430eba0f5c3f688af1b92235c0bb40f987460c743f388770342410c3a6875d07ae1fb4307809d0ade13c44578dc9067e235c61982f9138e2c4c86b8b291eda1b6c21781fb1d522e941968181108a2174316887511621a943bb811306ca174c55c80d3136d027643b833f0342077c4e380b715ea1a3445488890ec62cfc13b83d70fda410c46b8c3305f231cc04e832d0ae202f40a188ed01f20eba0efc27710ee02dc821875d115e0f5c6e487ed11ae0adc1948af918e605de04e817723a218cc0ef8f3d11590276010887720861d741eb87ed09e222bc6e4833f11ae0be4422885d0c4e223c44f88b111da0814319809d081d0ca615b802110ee410c3ae83d70fda13c44578dc9067e235c61982f90ec61a3442e88891152227c319814306520dc41028007081f077c906414390ee1d8c1eb87ed2086235c17c8571017a23b40a981a502850ade43b83d7016e1f9c3f6860f208613c43a688af1b920cfc46b8c3305f20c741d18ba5065a0d841b88373003e0604764884510ba2164447887511621ddc2b880bd11da050c20380f9141e45dc58b91571eda034c6bc8f57166903e6207841101f2379a0a1d2c302860adc07c427790ee0f5c0d080b70fda410c27888af1b920cfc46b8c3305f2175c7a1861d21962be44d689ed108a217442c8875116231cc13b8ba5065a0dcc3bb427790ee0f5c3f6861d208613c419f88d705f209dc2fe463387ae0be41d791d1058a0a4a2fec62711d9155e30789a3219502de41480b6853b281c4e38b6284ef17742ab81df23a102de1eb88770fda410c61980b7178607ec00885fd19e627aa05bc3d710ee02dc5f189b913f21fb430e8011034237bc3f3895b0c1e410c278833f11ae0be41b0837106ce0dcc7648ab114c641b42138bdf163637946d38dc90ec2154442e88ed11621b2413b40b7802221dc1eb87ed034237bc05b837106ce0dcc7648aaf14c241b437e8b0e816f21dc0088b0b1bba26d43f383d70fda256c2fe89eb0ade410c278874d067e235c61982f917860ca414e885d10b2215445888731112372458887770fb602dc6cf848108fe260415f41a18bb620942cb81a110ee410c3ae8b1910962c32313c29d21660d5a2cbc1a1023e00442cb45db8342047c2cbc5fd1659068608f8c330fce176c31380110c663c042e381a100223c042e58a6f07ae002c3f086db0db2165c0fd8abd06ca2e92319c6270022047c2ed8eb90fde30cc43b87e7063a0e8c31985c70b9601045378679157a0d945e181fb22ee1a7600786da8cf3004439181690f5518ce417815c8c4f0f5c08f85db104e21dc5f887e7162e21bc2e385c10b9a2be430c91228b2f11fc2bd85968bb730cc43b87d106c237ec821411f905e047a25ec3651ece2d0a08fc87723b6047a15bc06502a5047e43b83d70fda410c278874d051e15bc19f8c3305f2047c15b8b1b13722c64457800515b62fac36d8afd03f60cb40c08b770c59) (q (ReplayFast.packedGroup 6 0xe7e06b819886071b5c2c642a582ce0e7a12fc77f1af6045e146811683671dfc40691c2827701f41c08425117502ce21f8fd0806b060c2fe40278a3e005c059884d02ca01e42ae87e50022107c29387391c0604ec1888c3b25761834655860f0c7218dc25b928704ce0a9401a80270386073c0d885b908960c0c0d987c304ba4c54376877f1dee1fc426d41bb966e2a7c1b38ab6836706cc2c2897712f630dc68587cd163e1fc435641b3967a449c4b38b20804f107c29380b30fca059409d8c3b0c6e4a1c01a92bb054a1ce431c807b0aba18345c283e70c1e147c00b80791c060c4417a81c1089e039c1b08135004e1f3c02083a104be087c0d98b3d17aa2aea0d9c58512ee232461b834d0f9a2ae209ac135025a162a09dc739083e149c28f801702ca15743f281b30b563b9c1cf84cb0b1a161c0dd9065250e015c15290210276113a2d5c7e5083e0594059884d0c72415c31b83e7250e0a940d9844f0b56230239cc41f0a3e05942ae87e509ae3b9c800905704fe4a1a2c2c9f30fd1147e2ae87e50e71136e59f8b371dd6147c40341178f062cda059c16500f615743f280b30b0a0c6476286b720ae4aec77381bd1076136c24584f9022d20ee3f2816507923b14267914f10da01722c2c7e50b0a13145bc926704fe415a2c2c47f02ca1f942f792bb0377005c03c855d0fca415c1458ee71356132c83240b38fca05940df92bb0b0a17bc3f28165037e4aec0dd855d232211fc26283190e5202ca2c2c165037e30ec3f292bb0b0a17ba41bd1eb17a120ce3f288b302ce182a412c7e912421d663ad875906ad1fc658f8b05244619640088b128f8737d4543935915711eb682d85b2818f083475840338ade172c52d8a6313321854019891b181221dc49c89850fda1cac36a403385ee18543d3855105d23ccc7ae859b0066260c4c488771a1637743958e451cf100ce07882f705820b34019834309e222f4439854d03c23b0c19583df018d00ce49c80328f4f15447e988ed10d2105448d89371306110c01947938f8601523bbc51906ad0a7654186f7150105765808b0f22a2299a016c02d02b90116022829c8c4f01143134723808a3802126c02d04991c0601680451e5909e6022802d04f11b96022802d1ac91b86016804512651b560169086838b00b40e243d3808a00b41e946b9805a011450e4179808a05e2357c02d193d0bae02282ea8d5301147084697808a3c521d2c045005a0e92346c02d008a1e4a344c045005a31ea33cc04520b105ee016817a8c6700b4524462d808a24b230bc0451cbd17f6022862c8bbb00b462045cd805a28d22e0c02d008a381a2d0c02d108515c6016883e8aaf00b441b454d805a20ea28cc02d1065142e016804516bd13c6016804510c910e6022802d10c1000e0168045000510be016804510b501ae016804500d5103e0228844875b011442e404f808a013a1d3c04510b10d6e0228b7c86af011442a4347805a383a19fc98518124bec37c8a648607113463143018efe3a1a179c3e5184d0b4680389a2841f47dc56741af8e96148c7f241a195562b043bd8b4282ef0f9466d4123a20e048a0b4c1cf0202050204cc2b10b69025e022802d11ae0bfc5b58b43081a388477a8f270a32381c0358099012e22c44768d77076a0a5474e412381960ce205cc2d105e500ce01682cd1a8a3892018c3ad076a05d4726402f8d0a1a2413d402d805a281c38989e8805b27a405c802d13b240f4107402d904e283c01689f1005e198c0bb402f805a27c401780330b42247c480803113be20bc4fc870b060627f2018c033005a27c40188dc113c600cc01689f1104e283c01785a1181226140b48a010e2e1e9c4ed40b9824620bc4fc853d13da00b44f8882b104e282c50786210171050e49b86aa805b27a401681238e1627f2016c02d070a06bc09189f5005a0d840a189df104e283c7ed88cd1a1620bc4fc843913d1050e1c8802c824700b41c88169140220ac505802d06c2277c7ed88c70342015439b8c5506320c5c5f58142805b00c401787d10f3227a42e089f9024627d40088c55141e279c01689df0602278c75588cb12020c0a180c799024627d462a85630fa2170410c80c1035d00b60b48a010f32048c4fa8c5513ce1f442e089f9131e27644f680c305f200b44f1808d13b620ac1b78a0b0c42184a016c031005a00bc1b2887e824705a450087d10b8227e44c789d90f3227b44f4802d005e0c0448989171202221c18189df0186048c1b2836f13c602344ed4303805a00cc38b853d13b643a425a43018c22152c97b857313be11b45a5820f8e2e276a0d7c82b141505de41789f882d31bfc4f4415d86020c0a092c5e7074e202a08fc309137d029e6fe8a98810f0a1c13f816102ae133402e408380aa020c4c28983119206840d740858dda4ce404089a081072dac100880680c72ac45908b19081a1d7495a40618dba117c5db405f9ee22b72024c5e321c5011e18890c0807f01146e6891b17e221dc7a18fd7020a3c3c7e5401d808a0074354803e808b017c030804700c60114024808318321bfc5134083867e200c7178a17068e291c0ae8a4b06b628bc0418a1b17da0e540428a3702ee083c1ab8935080e2f9c8578cb5100e287c521877f081a288c37686a306160f945c18467014e0ce2042c347148e38bc50b80831436) (ReplayFast.packedGroup 6 0xe1c49c814b12224bdc55143db9642209c5a08b331e0245321d7c33715c90e1e590895b1cae333219dcae50b7a30f419bc71715110c3e16b84e2861b10c45c141ed861a3fca053c00f0fc20f6a042c7e70cae006c0f68085104e37cc25c8c5504a60c3c05383911f561f4419785d106761b6436e88711f7e140c3028d27066e349c189868709de01e48338952867712e41c887d10ba23eac62a833b1a7e151427f845f20fa017406a9010867717447d588b30c0a180c3e28e9b042a4aa402c847d1a4e0cde051812308921a02197c4b904a631546108f3b16963efc883847d0caa48d2187c1ed104e37cc62a8055010a12e400d87e704a602dc1c38657003e260c7318201070a0c3c3cb823923ce23149bc430f904e02dc0f68df318aa322402a4085810a19920f6c1ed00361f9c32b88271be602dc197808511fa0c3c3e2910708fe4acc2f789550ad10c3e47e83910fa23eac1ca8b650e0a2d7418780730b02160c2f789551b36181450c85a300f601e427784a70486254a187c391237e0cec2ac86d71e3d021600d808483db07b44138df283db029c00d8387002202dc0f692ff061e1f9402a801f1306398c10087970dfe4492187c1ed0736006c226903d0082221482b828d002202dc2ae80a70fce195c40292bb08fe1204930805d0106337c3d241ed802202dc2ae801b0f6601543f281ed010a0ace029904683db143c00887b300aa15743f280b7224a1bec8898053209a1982042c3372225006e32b88271be602dc3f0801b0aba0214007869d061e0dac9ca87c900aa133c88388470f65006e4138df318aa1f840f682b300364e92159c657104e02dc6f98c5500aa07b4053801f130612e43e587e7222614ec32191db12e22f641d7820116d60acc3bf84790ddd0ebe8f381628567209c6f984b9016e315402a801f13060f5c2068b6b075e1dfc50641ed8cae209c6f98c5500aa02dc3f087e70722037c883878f22261d740f683d107f241f43f584cf12e22f6415986090c0a01ec90f814909de35dc10042b38cae209c6f987e701be441c3c780b703da41f426783d109721e043f087c90722315402a860f0eae440c48e93950e921dfc159906918ea325410040df98aa1f8429d88a31fce003c67b86d8810b444c4098055100637cc3f087e70cae15743e4875d010a441c18484d71fce08043078637081a317c4d04085a226200c6f987e11026157437b875d00aa1f9c053801f07ae410c4c1897117b2190c81e80df040210345b583af0efe18dc0424813900637cc32b8c5520f2157413f88130def1bdc89248138fc21dcc26b884b1a6e4a5219bc6f7224a200c6f980930e1a143a0f6c7e70cae07b400880b722261bdc892809318c507b625c8c5507221f8429d9107066e1f243c081ed1ee914ee29d8fe6901f34fc858466f9156142a2edc1890561168618580548aef1574928450f94fe0ddc53d40bb8b4202ea1d7c8031be61f8432b8e81075d11e63ab8d3f1472097a1d7c8031be61f841d783b185ea1f221c3cb1d16060dde3318659016e00440a6430f98aa15741878d2884cb0fec2bb8800844720ac4c8821d8faa1d949d686d9090211fc5fe83b1057e07f41538646831f3b4c34d41798f16142a0accbe7180a203c6d68f0281bf0e248f380de829b2b647d4817910262fbc54b882b105e08744ad8aeb16162c5441380b7136a063c5e688e914c219bc11190351a522abc17a836507560f7c1ee8159127225dc4c2814d020a143c1ab8ff90871088e10e817910262fbc54b818f11d219bc530882f16162b6429e824b1056256c5758b15136a2c4414687510dfe3f54587897712f2023448888bd119234845578579102a1ee417b836508e60f7c1ee8dbb05d505e60bc818f1026052e1c8882b042623a4020921704ca4e7c1788b4b184204e40a5418f904e20bc6f98afb105608744ad8aeb16162c541bb8ad882f30154415882f043a256c5758b0b162a209c05b8a9719c20e1c4bb89711236260c488818f15f637cc40f8c831d2a312c1668121035212cc0bc418f952e01540c784790445063e413818f016d11e64158b15105e08744ad8ce112ee22f457588e9011a29841518aae843b2b6410e839508f108764178b0b104e21d42de8223016e2bec6f987cf1df201045308a971026205c2ed80551ee621f45578d131622254c1b28ca9043e08722edc827016e20bc585882b162a176c4c1880718961dfc4068aae90fb20bc585882710ea16f411188130bfa1f3c77c8041102e2a5c34c8afb14c202dc7b98d290ee62abc17a810f08fe0d9436c8ed1121221cc246849f198a09ec2038157039a070243acad9187a11e2439c8bf063121be03e80790d35100e0ca840306711b9650a86da84e3237448d426f84e209bc372479787121e5a436c40d00a921965a18e531c4121865d18bac8ccb209c05b43978b960e5c332485d92060d5a42dc69f16dd21660d285e690ab03842c6426d8ab609b2426c05b1d210e4e1c990e48ccb03643328fb501c1212e3ce874a908b01f403c91d690871ce484844f389e6163241fc5bf009120ee482850a8e7303842ad823f1ee91a562508e18880303641c98213080117f626d80e08b5716cc8508e6e8a4f1c5c56b451f855e1a5226dc2331afd0e561098bed072a2d2c2c184008897290489a441f8ab216321d0c7d91f05))) (q (ReplayFast.packedGroup 6 0x1ecc8d188e912ee25c44888be70af22dac8768a56811b00fc05b806d010a195c2b780710046053433d828d1e021f9c1298c5500aa0cbc89584572022120c2a284a309be18148ee827b057202345b581aa811b19a433384390c4226144c1891110ee21ac3f487ed1242209414f8b7e80db15bc038803f0046053433d828d1e02315402a80b70fce1884046922b19d226144c183d107ae244443b91a10fd20cbc8308d75072201b419c408d8c4234e44c18fef10ee45bc3f44023807e188405b808d130621dc3f4865d0a9623742f284e70fda0a7c2f381751312342c03886d1024a008c22a804f11e611dc2588a20824b02344c28911007e152c896408d807e01c4046854b0c420adc05b865d059a201c405854b0c4236a46f4897112f6144c45a8d0b0bce06942858c29024a2d0c2ba8095812a05cc0a84125816e1974424408d816e19742a58621121a244445a89770fd21fb414f85e702ea1d342f284e7096e202c40382cd024a06943bf87210a2601547f88b7e80e302340a6807104922aa455986f91569092601f80b70cba152c3108249130a260c4c4891110ee237468587e90fda17942f384e702ea0a7c1d78d5913522b7c1d686bd11c221a42fa82f707c1092605b803f0cba201c310865d0f1223ea038c03f011a053403880b70cba017c40382cd049218843f687e9053e1e2c7b8810515662a6c6eb8ddd1461092605b865d0ade017c16688071016188403886e30a9625dc4b8897b122222d468585e7199a1e2c0d28aa915ba2a44278870d0eba0bdc23a88f714ee359c47486c109323412038c0b70cba152c310839101be017c405840700e225c44bd88b51a16179c6668149155205dc43640719ee202dc31087e70fda1fa414f865d10162b744de8ab30daa10342d0807080bf18844c1898910ee342c666805e81bf0a346768584811b02dc3f3856f18aa015406f808d051e0924151828d16d6310a151cf0105461f4a124c56f011a037c62a8055007e02dc3108085168609248188aa885471f847808c55092a04e43e49107101e3db2147c56f18aa015406f9111011a310c01f80b71e7e25dc45e8b430546021438891bc811b037c046803e81bf15bc62a8055007e1f9c3108add07b6260c4c48877051e342c2c28a9b199a195c06f808487b702dc559856f18aa015401f87e7168602141ed8a9b0f663cfc4bb88bd11d20a8c53243db816e315402a8ab31686195c4a080df81be1fca1d7cccd15b90d4e25f802c866f1f8c80886ed0de60c5c0f9877f0f3a32e47438c2684932ab457f8b43011b1d749b5403f92b202342b78827016e00fc33d814c811b02344ac8827016e15bc0428b1d0fce1d4401f8cb5029a260c62a887723aa0cbc015408d8e22092454c8337029a15bc780808d1ad61f9c020835300560e1e0a5809286a7315478083910fa626dc0a58817220e177c29d408d92b215bc19b814d18aa01540088f0104922a641c887d10ba21fbc046814b1fde1f4c08e4337807e391a124c827063a298c2b780b7007e424c0a68c5500aa4c0414788c7130609245588047191109261b29231081a3c944f08700808f09242e89070807f18642a5856f008e0e441a98977122200fc34987d10ba2052c015403f807e18642a5833715b5011e30c854b15b6011c19bcd531631011e023803f8c32152c56d89b90e222bf404283371a2a2c6c7f78f8d1ebe0b343bf86ed091a35a401f891b0a16237442c4047953218642a58adb0ade298c8498b9d1aa615d47958b19122e24443a68751109e25dc36c8b1d0db64bb48bf81fb1f5e46ec6ad8217008e2ac21a9c6190fd21d7458c874d184200aa19bcadb16ee2bf2046cadb06a629fc046833686a715bc12580c1870a209c3e880090fee030219bc6ff16350c5648688b91c51003e572800f24e50b5618586a30e6e0a3418a40a187360b5405043159a2e05320acc5dd0d61003e8908ae5066e0c5455d882702b205345a0800f160e2b944178b2106760e1c77c839514da2a8c221836501de248c68b88cf0efe311c813433b927224d46048be71b9a36b47c64315904e05640a6800f160e2d041c283af118a203411c825f8efe428c1ae4159801e2b9441381591df201049c28b3304be0cdc167c385105e221482b87aa84bf05644178827270a2ccc77c8a6d0082003c893855d160e2d0455d80ef04be0e541cd8817154612f4568826b8e6e1f9401383191f060c5212fcabb270a2ccc0ac882f1df229b4590855d001e2c1c4138b4115120da412f839111fa3eac02a91c920220bfc6be425f904e003c5fb86eb22e611fc1a94159905e3c0462a882715ee2d040078b0716420564551912b04be4724618848d2022308409c832e84bf0564551839115ca229c19b415995ca003c7808653104e449c5908c5500aa469c57b8b41191230f424a85d1022605643cb88c5101a08e410c90511ede094c835901a82b3015417c8ae5001e2c1c4138b411a2a1b444e58abb2392312c6188159130a261c1a3848d126a302430f86230de61bb4358859b043e1dfc2ee872305ce09ac167400f95ca0cec41783db075e02344138b41089231548e4805511d201049d98af70f96052c1cd8885102e0a2423c89851012045c007825e88f329b455d8aa306ca22f44648d971e3a37c2224cae5067620bc1d788e914da209c5908af7029a) (q (ReplayFast.packedGroup 6 0x2dc0bb831106820e8c24b80df0aa21f8c504802312e21fb41e88d93015243121f6c3ed09d90916417814d062205dc39c8d29218202dc1c2883900721e640738d170a4e29ea0bbcc5508ea1f8c0bb84551056003c0048449070a07a4233824500163ff2233cc5508ea1f8c0bb8455070a20e423b92cb06221f242338c95216a1bb223bc82b001e00241c2883918aa11d43f18177104e02dc3c3881f029a0d041d18a19218a0f44417895b004633e20bbc47518aa106c7a681770b4a40d223ac8271056003c05b8c55029a20bc0048dbd15d911562b68cde889320ac00780090ee9110e2c382a90b19107e352882307de19740a6882b0fb2195c3f883eb0ac620045a3860687ef015456743ef816e2cfa1f0c4bf09761dda139c58d04e6120436b92da81ab0df41848ecd01aa362204bcc3505fe025c00385c087b7108486940b98172113a161cf7900610426161807e81a708e44c584251fee3dbc0698109216a431a1ecc41b0622364c82043af87ba1c8a1d6c33907890e4e0c480128717497449343898bb60f3a1bfc3830622218a194c2e1037e14ac13d4087850a09fc043827b09923c64194437b8e5e1cc436584e50a222174260436b97d2398a19cc41d198d076620d8177981e0fbc1bd82b102ed06c61bc8309084a113c0ec81b109dd081e06c82070f8e42641fb839285c700944cd42c7858e040c1ec82e3216e3c846b185b886673ce427843178bb60f1a189c01f17fd05360a68b130e262b62180c571112d0b2618b930e856f1fac4b88be7100e045c77b8918854b46d414540739f5601cc14fc41f1f0104961c68124851f1d243a291df0a4a32e2135c2091cd909966448a7084931f8c01392670632059c35b8ed303570a1413d41758fca06ac78f848108fe419418c902d078e0f24152896902be05d20d5c7e51e3e120423f9065063240b41e482a502be08240bad2ab00b905ce04087131571046e3cc855b0b7a2d14199858a810302040d540838ace046a040ceef1f162aa40048aab221e0e545468175105e2ac40b98aad040201042fe8827157a0e6c40b8081199a0cec124814c81031f9c3078615029a0204135808284c33e0c189831881031dfc14686ed0fc20204290887a849324dc49a801f17ce01546528027051a09ec262891c82e72fac0b941f588fe0a920bacef902e72aac0048eee812302442c441638dfa2ad20a5c93912ee26146a286ab0fd21fb42e684eb0cf1046e26b87e11fce3c7c5cc845f023609ea09cc87711ba3ffa098cc29012904965f782131842229c82286dd0e9a14043e382f50f8a441c8cd847f1f62118422f80b5271601047d9939f04c2182c13286ed043e3efc3bf879b027204c40a5918f15ea2aac52e812515f104c655d8a6d167a2b440988b408297316c7958aaf162629845628131881a04961b6897e81ff0bdc16440c1859a1b82056cb4f0ee502363f1896e81033f740404009905e0022036c7b11ebd0026413800880bf18846728ccc807f3c0c6118ca11b8d008e5f388b51016201c16685e50bce069428986e0801300fc0048085011a017c060803f00460024042806d011a03fc02f80b70c42297c403800b1d3204943f68f3f07a201541888d291b260e1441c80ad08c61b62092c97b1a1633343c48ade80bf15bc780805f029903fe05b8009011a15bc780806d010a00fc3f38621080e44ec4c1898910ee342c4208ccd01fe34c4126849681ff02dc004808d080e030489d40e39312342c6668ad7049a2a42060c56f00120234780881f007e18847f7408d818215bc05b802300da023420d86428183008c2b7803f016e00240368621010a02341c280c1047e1f442e887b300aa0c448428863259604c424f80fb06021bb2060c0b71b6e190a046c3890fa208e4462835d1efe011c07f8133102e09ea036c009004600fc3f3856f0c4201b44c28983122221dc3f487ed0e9a0f443248ca3016a15d4300854722de31541b5816280db00242b7806d00460dfc1848085016e02344058807080e1dfc60b8eb310c608fc2ff92ca811b0dfc038c5d10fa101b64a6802306fe229c2b78f01029a0024042803f00bf125c3108fd900be23ec5c887188013008c01f80b70ade188403680711e02053432e800902963f6471688fa80133c040048c1c80e3008c036803f016e15bc6f1838b00e202340a680c100be32c44ba408d804615bc6f1803f016e18843e980c101bd01c6011838b0ade01b46f1803f016e19740a687d3018227cc1468023007e02dc310856f103a4ad2036c023007e18842b78071011a25dc4bd89111a16038c1c586a100d9039654880c314b501b603680b681c702344b88be712ee24440388023007e02dc2b78f01029a152c32e80e319ae436a071cf4d0ad502360388023007e15bc31080e30182161481a89c300a901c6011803f016e15bc07188e901ca3c040a6865d00e22b7c5488a5b0f12300c97b4071807e02dc2b78f01029a19742a58621199a24e44888e2d21b501b60a681f50cba4bdc91f40238ade01c401f8023029a19ec62a80551e0202dc31087e704a60a340368657010a023436e86d90bde35d443889310bee3efc95a860512f248e4203840d1a4217145548bab0a7a1c5c3dc8a7305ca084c1cd8405089d023603680850ade01c401f8023029a19ec1468c5500aa02dc310846d011a) (ReplayFast.packedGroup 6 0x24005877518aa1f8c18583e5180246fc28a903b078e0bcc9c5818702d60d4406540ad8f8e1a7c04cc5b10b721714254400b905620bc0bb80ad01c2453c2ae8d9302920f440a685470132002c007801b104e02dc06d80cf1f5d036e3a68da50dcd033e05b801b0efe12dc06d85ec815b1dcc05681770fc628241e180cf0e9211840878f911db5043e05687e314120f0c067874908c2133425b8053021e0c2c0a4882f0886053404c800b0efe183c3288821016e37cc2f480db9f46201a067c177015a1f8c50483c3019e3e445b8800f0c1e1d3404c800b0efe209c41780b700363a7a067c7e314120c2c05680cf0b1a161c0c382a8819f1f8c504830b08f611fc067805d055e036c09a858881b71f8c50480ad077205dc2e385cb17561f3c22740cf80ae20ac3be40ad8fc6002c0bb877314120c2c056873b078a0ad42ac8b87019e11ec23f877c819f16342c38193055102b63f181770ee6282402980ad02ba04a42c5858d01b6171c2e580ce825311ec096805c819f043c0a6800f0132006c01187e3019e2824005877f02ee183c2bf86510db213348f68873091a14a4253879b016e04a40e18807130a26246048d0b1b9a1ab457e415d8fc61dcc0568a09061604d677c9020821f06bc5bc40db8ffa191c13f83c4815b1f8c0bb800b0ee6014c04c8023015a064c0ca80d7031a0f141248801019e0a143a080db08fe20bc0878129801e006c3bf8081016e1a640e0827b0f3a201c0ae8497067e3f6206dc7e302ee002c3b98a09013221cc4eb85290b8e129c13d879b065102b60bb800b0ee61f8c05684610e823e442c640ad8fc6002c3b98a0901321d241db80ad01b60b648e787a1094e22fc2bf81cd0331036e04c802302ee002c3b987e3015a172c06785c700a61d240d7814d14120edc8f6830b01021a646f980db100206642c6847f039a003c05b85cb0efe09ec3ce8497006700cc68b40db8afe064443981c10a5209ea056c7e300a605dc00587730e9206bc8f6805701321dfc2c480ad0c1e191c8038191001e006c06d810f016e1a640e0827b0f3a201c9c88ef11fb1043e20591ce81b70264011810f207a318a04cc00b0fc6008c2ad812901321dcc2ad85bd13ae015c02c847f08c2117c24291ed0b6a16c41a480d72132036c080852b0d3d02662ad87730fc6156c094809900ba0914504847b099a0c2c43986d9204212844748706813304a43f1855b00a616f40bb827f0132161c6a681f3025b0c6423091ba813305dc2ad85bd025202641f9827f00b61f8c0968ec5063246ec5bc84650ca21ad42d8412d82ee156c2de812901320ee4694409984fe1f8c1e383c5063246ec5bc8465013104a63f1855b0b7a002c0bb83bf0e763afc3518773078a061402e8b71055e04b4190858b1dba20bc42685f3177a04d409443218b7a156c22f882f0b6217cc426412d8b7a156c2c38d4d08be3b742da812d0251061602b8f911f49002e0bb87e300462e0c070818504fe0a141908319001616f41de83bf00ba275c23f845f0b6a16c424281bd11d21dac38343bf8a063ee21dec74316b213344eb805c86531a640e0400b830a0c841e18319061605dc5c181af050a03843f180231056209c4178699077a172c06783290b06408402c818d038209ec269874310e6127c00589a08653008c19087e302ee2e0c070818504fe06bc18c882f077a172c06788270d320f0c14283290b1a0efc3a184cd09a601749c9827a877f05dc5c180e10652163401183210fc6061413f81af063220bc1de85cb019e209c34c882b07860a1439f850310e601740c881c104f6127c00592d486531f8c190832906310ef641589c90b0e277428184f70e850ca641589c8864305dc5c187e30cc100ce2e380ef0066295215fc551204a16720d7c28504fe1f8c013907920ae09ec2918ed310660f0c7fd418582ee2e0c3f18185035e1ef418c41af8fc628240b386b6830b05dc5c187e3030a06bc0f9ca0901460f3a0d7c1af030a05dc5c180e10fc60c2c18c874b08c2161c2e590211dba19d20d7c1770fc63e440f98d0316e220bc3284185835e06140f9c50309ee1d1a0c2c1770fc606bc7c88184835f05dc5c180e10fc6163437491f4830b05dc5c180e10fc61dcc81789c90b1a162c2e3865082ef1f8c0bb83bf0cc21f8c0bb83bf14120f04029855d06a2016415f882b067206143ce800b1bfd06163f180530ab610842ae80b702ee0d441df8339031606140a6854714120f040a48bb3035e12dc28d81f31be617b446e89830dcd05de0bb843d1c610a3e2fd939082ef0a3c21080b71056003c19c8177029a1f8c50484d3077a1d2c3a4884b0efe1d3400585fb105e4e42147c0e10ee509162de8f5883e7171c35d41778fc61574029855d0fc60ce419084d520ae1834194933c804705dc274802282e3015c0c484368047209c01141078fbe07cc6d785db0e35037e32e85511f1a262444c85e50bce342c4c288831a2e45a435686ab02e2382c270888906ad008e01180399056003a011c177105e09141c281e91072039c01180df0072041a0a2c18703163532083c7e7029a02dc3e885bd1a2e021457e8b011bca38b456b40df82ee0c443f181450cc20a1c1474023870a20e4122882f029a02dc0bb86d32722185401180df13e62e7a06fc55b06221f8c5048053020d008e1c288390836))))) (q (q (q (ReplayFast.packedGroup 6 0x402a8803187a2d6a041c14d00020154415882f104e003c54c8b1b15fa02dc00f89831f4d01ce039804b15a901ce413807315ae02dc04183910f31020e0398ad70f32000402a8a911056003c00f8983118e01cc56b836110ca38d2039c073105e2b6a039c82b0106026441380b700e6028605b83850b2240f411c84db008231c405082cf0882203412f814c80e7026405180830d4a1644000805519122a44005cc630922038418483851b6a002c2258cef03022d74120848121360a7c27c8073066a386424f81b08147000402a882716ca2d6a04cc94d15be003c0418385000201547ec8827114e02dc5488789003e260c65240839df20204000805505fe0ddc52d89a901de020c0a68011105602dc007840d1016239c4c289831192302443b88d71d5616742aa85530c5a248444488f50d5e089c0f18499076a019c0a94083800201547ae8c09130a209c62580b680df00440a640339812052a013c72f04de1cb2011c4d70fc2157477380828037123416f401382da0cf43e48273220e0cc475b400b9c3612945fb4001802620bc013801b0a6e0ab4417882b001e209c0058013003602dc0428a5f130621dc04c8ddd0146261418e8023010222bc054860f0c4a00cc30a814d01b605d405a80011df2357a000cc09119222f444182f7022603bc1b280011b6201bc1a6832b074e11642aa81dd0a99036e415800f0016004c00d882f104e02dc0428a5f130621dc04c88af0146261446488bd004e008c04082f719860a744348ef906c615542a9888b17a603bc1d3834d04421532019c0a90c1e20bc415800f0016004c00d8827016e021452f898310ee028c19c8033029a1f942ae8f4f1da502a6417882b001e002c009801b104e02dc0428a5f1312342c6668d8f15c100ce417882b001e002c009801b104e02dc0428a5f130621dc4c48d0b116e18547848ae0804f11244178099063a004c0058c3d0b960104415839b104e02dc01987e50aba009c226888500a6415c0fa90571e3e04a44024099905e20ac413800b01b6300404c8213015211340a640a38012002c62a8af301462baa07cc1ef16d1036e00d8d22816719bc13a40138166004c00d87068167004c005882b105e11340a688270153002c146800f13e6006c14780b68027004c224804b0026006c44040a3916e2bb204cc01b1299004e009801708fe02641cb903d1c790266009847f0036046a009c01b004602640098b650146042c03d81bd090e41ca051c5bd0ab62c9a009c0990b7a006c0118013168a2eb4430810a80270264051820b24b209f4009801b004640f412383c5056a1b6a051c0a30ab616f402e8481077e1b62051c55b0132006c01185bd13ae2eb4430810b207a035c012858903220e740a3409980260c642de855b0036002c04c91f31d8e162c2c480a300ae18ec0cb864505ba216c03e828b078a10fc3cc40a3813247cc05185bd105620bc76540a386321f9433040998b7a156c00d8b26802716f42ad801b0026028c0548408802705142ad80530fca0ac400981b91779006e011801b0132036c059874d01f2043c36c86db090211fc4b481350ab616f40bb83c5025a1ca43278f850b1104b607c809901b602cc3a6810f00361b6c4b480230db211fc09a8177078a0c642ad906f025a056c0ae417799e235c20aec5bd0ab60ac40518bbd1d961ad42c441358dca2fdc422824281f3002c05980f913e600e207cc0b30e9a006c36c848120c902ce04c800b105e043c096814d051a02cc3ec87df001e03e405b40b3821e006c06d809900460acc070855b1eea08f437584810af61f4483280b2825b036c04c801b0fca157415941299dba063a087c09918c5036e417882b001e026400d830b00161c1441380b7051a1cdc0a680db01f317ec01540db8e9a2d744f940cf810a33ec57e40998f960264065c82707dd0266005801b01320e54049814d1056003c5f685c70b7a021414685fd13e640f40118081100e260c84e8afd14c603bc16a4099803640f4005882f10560e6c41387990fa202dc02085fd0132094c44280330fca1cdc13080f88067002c0078085051a201c4c18877029a00cc056cb031bca3422019c0230066020204cc01b07361e640118827016e002c415800f105e02141468807130621dc3e8903d0102024c2c2814d0066379200dc01b0097002401c401b8eea29e438b8ad4801720bc415800f0012002c3ba93a11056003c004800b0eea2bb462a895b029a1f8c0118af1104e02dc3bd801b066e012c3bf879d0bf633a419c874d07a2364c36c845f22a63c843b9404b8dde368c1878fb70e95006e0058c551056003c0048827016e1dec576814d0fc62bbc056801b20561b9c3a6909d1305006e413800b1056003c0048af115de008c3ba809900f2090c06d801b18aa207c53c808101962a4c1b182f7040605344ad80b700960f741ef80ce81b7002c415800f00122bb462a814d104e3c8405b8773218e02b63bf875d0bf50266415800f0012002c3ba8c550fc6008c06d88271e421f243b984a1015a026403e876a81b720ac007800900161dd462a814d12b61f8c011881f0036036c1428ef31a6e1d3425b8c2a81b709ec1218f7e819f2ba457689ad15aa1e9c36186c1019e104c20a817b126e21dc7b840cf90162f3c4c2898301e6232460488770b261ae2065c82b001e) (q (ReplayFast.packedGroup 6 0x18d40a6420f8c620532105c62f0299080e26a814c83eb1a2c0a641f3898e05320f7c4d702990776267814c83b722cc0a641d98ac605320e6c55d0299070e3eb814c837b1f940a641bb8fc2053201fc611007d06d617c83d283630df416340fb870603ea01bc7c7006d003e3f1800e835f0e3440d41ad884608d20d3c42506fd06862ad85fc80430084313419780f208ba0c9c55b0359064627a8e08831f157c1e5418d883a08aa0c2c7e32055021e143808683032454053417ba592024a0bbd2c7010105d68ab83ee82e33b24056416d8cae039c6fb416b8c0a05320b1c60d029905760b1836d14cd056e5a1801f1305000600081ba82a700043e1414b80021fc20a3c0010b1d0516000820e826b00044d240458002011204ec001013904b60008eea825300040d340198002006208dc0011ea9043e0008434821b00044c8410b80024ac2083c00126ad040e000916c81b7000486b40cf800245e2065c00113a902de0008c5c816300042e740ad80022a1a054c001163d029e00089c68147000459b40a180022ae204dc001106102660008b3c81270004571408b8002174a042c0011609020e00085d48103000457a407380022a82038c00114d5018e0008b308097000459440399f1e1632011c0011ef603242ea401188620c443ef8011004601e4025835f04760b5c1e383cf09f606240b540238622004421880630fbe008c7018039062d018e21883110fbe00441af8063047208c4701856509f605c40b540638002270402ac43106221f7c025835f00aa36bc14b834505ae377c07c90390dbe118c0584055862210c4025844506b1012e21883110fbe00440258389078d012e00887df062210c4011803905b64234414886f0b5a1f22023c4630dbd00e6701828b00ae0ac2011c43106221f7c00880390502008a01cd0ff0071008e133882906220044218810712560d8401187df008e42343bf80550096040c0ec8063144a004468787cd12ca2fc48d787cd12ca21dc684406380022cdc6f78b311a121d4410d404b8046011c025908c80ab1f7c84a81b51859012e18880110862041c495836103b6039c02587cd12ca258c43b8949180a02b43bf80e7002205346fb8f5d163a34242ec87510e61012e0008011029a271c59b8b051bde1fc458f85511bee246c60488dd213a179c2f2875b0e4a23b46a2809b07c1011e18880110862041c49581bd0bc60e0c0864039878e0e4c1e74023800249a459e400f8e8a021c3a1400b88420d04188908d105230bc6578d8a8013000465f8b0480031f2c065800b01020024415800f00460534023800116ca0214038882f00aa10344058985181202840058081105601c40008055081a202c4c48d0b001e008c0a680730c2a3332005c009008e020c5b2808506124304417800a804720bc01c802b0046020c0048047072a024a011c011001202dc023882f00720004415855d00aa1f8404580230f92183c82b910725d2135c3bf80a700c500e6004855d008e020c5b28085105e00e418487c90f2e002a01cc04b00e614f402380090002020c5b28085002202dc038839100aa02042068b431312342c355860f004602641ca8fab2022123438b8a7b0072294a04cc44d2511008e004855d008e00040418b650fc21f244fb8023220d022e02385770011020e0418047001201cc04583950e2e2a0a045c3a900e5021602383910f320022041c6ff00e501c64158047001220bc1c8800f0f32021201cc0ef11cd0026415800f00720024577804b8e1601ca01cc039008e2654415800f001220bc41380b700e64a44576804715d21bfc57880a3029a19ec19787dc8073012c3e580cb007220bc401807315da011c0008071029a3d1c25589350eba2f9c57781a106123cec3ee40719e021f9c4178073008e01c415183870fb901c64178047072201c2023c82f1056209c05b80990106000402a800f00122a4c9488aed003e24dc4c18047010a3d1c8cc8cb51686236c24a8af30102183c112404780020154007809900122a4c00f8937118e0be45769291104e02dc04180a911d2011c0458a5d01021acc1b28e21022a184a054c099001e002441380da8143033c531409980020154417882701322fac3d94099904e02dc415800f01063be4417800100aa026404080a915fa02845ad40a9810601cc4178ef91056003c41380b7013202040428041000201540858a950a7a236c3078de50f5602a2085c08300e620bc77c882b001e209c05b80990102000402a80a101531c5c13240a38676288204cc0850106000402a8b43130a260c4648c09003e2a5452a873d1b61020e0418011016e3c0441780990106028c415800f00e6021405486ff153902a6008882b001e02dc7808073000201542cb8983243a0ea42ae80010431028e0418011016e3c04417809901060044051882b001e02dc0008055153202142cb898314bd028e041882b001e004405b800100aa028c52f8d230b2e260a051c083002202dc415800f0d4a3c0400080851df21e645f583850f25020e0258083014602a401c40db80024662054ca93104e000402a801f126e1a947a340a39056028c00780730dfe0534041861500e6000402a8a9d1602007c49b8f088147339c04186a5104e02dc2de814d00020154040882b001e3a8c61e8e8a8107012c3e58083105e2bb406580998b7a) (ReplayFast.packedGroup 6 0xfa466c42658b860c6a121c1dd04bd090632b922a845f057c0a6422986e205c210bcd23106a08a20f8cb5122a61b620f6c1c304bd06c611784610a6201720d1c1bd02ce092200bc01709423c8423540fd841e086402e40d984723dba05bc1bd02ca089401ec3c90f8e092201dc36500e100a623289ee800b0014146882d0131006e36284930075001600283ef051a208c04c4005851e012c3a6800500e6006c07e80b680370a3c01480a301b20204081800500e6068c025801b007a41840a5403da0c200f205bc28f0052028c06c8081000a01cc0d1804b051a026405b803d0032410201ec74d1f8a02142a48cbd007a24320d1c0a90e9a183c31086110132070c1fd8800800b006c08180d90102028c401828f00961d3400283f7051a026488b81a300661f640ec90170f92115c18c41a3863a062e3ec86db0db225a427f87fd04de015c0c5821703e20f3205cc163049213dc49e403d97ce219c38f8806800b001400dc28f0096040c3a6828d0db211b46e2809901b2020405180f91e5e2614488801b07ee445c30784ff00ba1a9c11e401b81461d3414780d902060a3404c80f91e5e261445e891100961b6c0fd86d908da35743a98755184201cc0408029014e0f5405c83a711ea214c0d1807d00f2006c60d8d5b010a028485f87b4803701f405383a710a6261447f8803049602a401e80930a7a006c25a41a38146200c7978985117a07ec040824b015206540508d5b007a02040518f2f130a200c73b88ff08da1b8c049917f0a7a12d424682df0a0e45844c48d0b130a23fc053853d096a126c00c8663068e371c30781db04bd065611c895281f3012c6e286db0db2101c0ca807d01f2068c1fb840d014208e47bf41a38fb2445c7c88ca6832b101c02586d9032a117c8a985450f6a445c050840d07ed065640182de81eb0fac798823d0456371402e40d981b20a5a059c2c5016503663a680d907d63cc43078235022e03d2091cccd012503d6054865d1c56024a06cc28f0e9a036400c80df809620047478bfc81b30fdc147804b0c8e0cf4039874d1b8a31cc05640b7829602dc82040d5847a0ab2063c1d90f91004617b83f70022028205cc7550ea60d5a019c31d029602a41f79117196a183c0714029851e012c019802901720a5c0a283f705f201cc1c1830505fe0c1c040811305ea02a405383fb2286077c06a8b49016a0834091845108fa155c0d88879010a052c06381db045e08ac0e1829e818f1efc3088cad121a301445a8e750bce068c07a40b98172028417b8073051e012c019838f07ca1d340638123082e39c205cc029010200cc14780a901461d347a6814b01720a5c03783ef037a3d3402583eb1002183c11580d501c632d205cc029010202a4308829711d6208c0a483ef022e0aba014c0330f7e0a3c02580a90146029c3a6802901720364897807305ee0bec17e80a11e9a02140a581951e620264008875b0c2a037a0cac28f009600cc01480d907d60a5a06cc2f507ee051417c838300e63b3c06c907d1f6a120442a40b980520a3c025803305ea073405c83f7028a0be41c180731d9e036427940b9839a00cc89781bd00e60bdc69a80a0805300cc17a828f00961d3405c8243005244bc0de807304820bdc050402987ee051401482f900e502e601982f5051e012c3a680b907ee051417c8383056601ca05cc60f00661efc05180a7225e01cc17b82fb05fa02847a68085029602e4475809900221d6c06fc2b101261d641f085190bca09c417440b9806644bc03982f701423d340a580850c1e1efc05181490bce23744c1829710463dac1f74033851e012c05c80a105ee01cc01980df067a0a5a06fc0b9028a028417b80730e9a037a019c0b901420bdc03981450e9a00cc06fc3f1052d00ce03880b901420a3c025814505ee01cc5f780ad06d20f9417f80a90146183c15383b10066208c1f781170eaa07b406f8085112a3c840ca930483db08f40ed930503d900ce30780810132099403781d900660fba153c7d904ca06f2019c2f70152029c042814b00663d1205cc0b9052d09f60e68d348483106c121824120ca4afc02e83c7054e09f43ca8166856736d45ae42b181321efc2f083df12e2046c45a857c81730a3c025874d003202e41fb82f900e6208c1f7837907f60bd40548801022e183c19e84030102112c5cd822b121a19745c040b985ea02a43ec83eb083623ac40083c70292062c5d5860f10460fbc08b82af056208ac40c80b885631f641f582f508360f1c1bc83811d4d0abe3df865d227e201a156c22b00b907d611381f504f50aa61b78070851f1b4414742a38b7e16e476e84a108310a7e12f91cd02990a767328b85247609220a3cedd028d0a5e1468098851f028c3a7804a851b1d44051428b81ce04041a6909518a10a062dd85b10ee63f1c232808d200d04e630c854b027109d6548871300e500fe32c803e8363005c0d840fb883603ea007c185001d064e3428192811b015c04642738bae1942137c5d70c9909962eb864a84c3175c26e414d8c16053212fc60302990926303814c82cf059c0a642478f4a0532122c4d10299090e31b814c848318ec0a6423d8c7e053211dc5f90299057e0af814c82cb05940a642358c720532117c4cb029908ae31e814c844f1a3c0a642258d060532110c67f0299086e33e814c8433))) (q (ReplayFast.packedGroup 6 0x47978cb50686105432b86bb0b92170c04e8177010a04844348e7704d61b340b58045029202f442f407d90ee007c3f583f707a21074227407990121dfc3c488e300c5006e0b9807306ca01c40eb8031013201440ba82f700ae1d340a9824b033601f406d83d10fd625dc4b888c917ce006c3b38ed120ca06241fb840d029e202c4f08e5d186a195c27881c117ba039c7bc834e8037014401881750e9a026406d83d10fd625c45f382b50ab201e40b9807306ca01c40eb82f702a60d8400087791e5e32d427e84f90a020d0c32b86bb012617242e1809d02ee021400d813d00c5036e0a9817300ae01cc1b2807100a205d4018809900fa075c3a683612666041c768805d000224c427e850102ae260c43b80db016e3f5c04082570205055e7318cb507ee195c05b86bb1ed6170c042410786c205cc039836500e2075c0a9805700a205d4018809900fa113c03c874d02ae260c08385c3005e42840b44107810a041c5b58f8d07ee086405b415782e601cc1b2807103ae21dc00f87e907ee183c0ab80b7073e3f5c0bb41078f12018c3bf86ed0dde454c12886dc80fb066c17b874d080e0ce40df83f7003e0f5c82190df029e260c6c389771e5e202461a89e11cba22f4051877f085e142c0318ed1111e22ac0bd816f05260214196866d1cd500c6416876500a2015c03e907f080e05d40b9807306ca01c412781d3022e0ffc3a68153015220244c28983130e262460488d71a42342c049853d0f72006437f80630ff200c477290bf0dde06dc11980c9033100c6054833907ee05cc039836500e20bdc053808502963ddc358803112c21a6c3788f75091a2d846e5825e8063101c0e9816f033606dc0e4839f1122224c0bb88890c2e3a546e38291006101f602881750eca00040b9807306ca01c412781d3022e0ffc1b0882d089e02a4172807d0a7a024a080ce63100e107c1fb407d8e9a1ee416e897280a3208c04c806f0e9a20a405486151b5225ec68580510cae048a028c74d00ae041c41480a9013201bc6d489791a42014417280930a7a1ee400c8da080a31d340a9805702e601cc1b28071020e20a4054807d00a2040413d9255020504060e78d3302020ad49a781c080a31d340a9805702e601cc1b28071020e20a4054807d0ece13e428080930dfe018c92a801704f6073c6998101080a07043ef848b06320eec028407d813201bc6d4897b1a1618540428f090125015e3a68057104620a40b9827506ce02641b28071014e01bc283807d015236a44bd8d0b0c2a024c7848085044202042ad85bf00920ba2110c53d0c2a36a44bd8d0b12ee24444bc854b199a4edc7a085730966400c359865f064a0c8c23785dd03921c8c44882e70a3209a4150405788d2024c02b86a504421d9404d422180ae11a40b9807306ca0bdc352817502a60d840008117013601a629e8071014e141c03e807b0e9a092c127876f07fe05bc0e9825505ba20244c28987131223246048d211a161ee400c86ff05ca018c22787f90876107c11087bb0d9a01a404281591eee166c358859d05ce1c8c15d80f109ca09e2034c4a31efe4584286821f00d216e20acc0850b360562110c25502de029c11084b70e5e21a42a3829105760bac25d822e85bb1dbc3a6840d059e0fdc17287f90f72107c4a74255929625244c389511e5e1ee417282ce844341dc39682cf12920b944a887b880af11a40548057020605d476881170002093c04c817300e60d9403881d705ee01f403d874d02a60d8412a805b05e236fc15a82cf043e08cc2278809256a10ec4c289830c1e232443b834f1b920f7c11085c90342063c26c42218c1e054c0b9807306ca01c4053817502ee088430c862905aa0b5c0428265034509560a98ed10002093c04c817300e60d9403881d702ea01f41b0805d1262150427c850104ae05dc11086bb0b8604f6042826b02d604445c5813d0dba09544a942d7a766076a16ac54905ee03c41a18809130a260c73b88770ac2146445783568563152417b8cb51b1e26144c1862b181239dc43b85611cea22bc078877684d719b413542218cae0884135c6191b1d095e2e481a10b0d015e054817300e60d9403881d702ea01ec3a6815306c2016402b82d705ca20b43bc809900320b7404282571f82172404e817701260b54031879d056209ac1a182af0cda3d8409c891a85ab029c5bb86a90432088410182d484af095c0498f7f05d31bfc03142dd82a602a4416809902e601cc1b2807103ae0bdc0ba85070b861a1416d80630f120b74203840d082610541fb90651b260abc790828f02ee152c7eb861912ee359c48886c90d8e12cc02242dd90124ad44c3860f1a421aec29787b885b7128c29642d7905a016402b874d0ef202641b0817300b201cc1b2807103ae05d4167815305ae040c158d1610f3a02140b9807306ca01c40a982db0b9205dc03682b085b71e74042815305b6260c7af82b183760ac216dc79d02e601cc1b2807103ae21dc3f4860f0a3a1aea16bc68502061e740bd42d582d6057c1fb42cf880e1034227906507ed0b1e1018742858b06ec0fe825f03ba2ff2159c05d02be0922158ce4109b625b40ed80fd04bd05ee2e18ee50dde08cc79087ac82e705cc0bd42af81fa076c156c203054f088412f4297a0ca1724138848101c2082436f428f99b2035c168427187ce) (q (ReplayFast.packedGroup 6 0x70c0e6829f053a161a00bc01704c201ec291895c837f091415341b985b21e6c72041b78cae16e40cdca291b0a12a20c8c7c7046231b20c7c6d91b8a12043239136830f197c285414581420fdc0a2881082f302a46cc83ee82ef1dbc747417590460fba0b9cc11039a070c11a817317fa0fac1ff880b10120b0432b825f049213d40ee8d270b0e16348e182a302ed05ce4058c11046a070c40081cd0cae198c12f824909f205d4014817702e6093c0c3858d257a474c3764173838608d40e6824904be35cc41e8ba70b0e16342df81731dba291469382a3257905de7978b0282eb08d40e6910103fa061c41e858c82e708d40e181cd080e200c01c880b0cae097c12481b70b4616342c484f5107a022c5fe81fd257a2e141aa9192807308d40e181cd222e0ce420e843f0072022c2c483bf07da3b741248523029900e611a81c3039a07d412f824903e609140af83ed0346093c393803882a7080c12f413d9e5216c2094c1bb03ba1d2206fc7c5029a097c0dc8d3c81931864829405f8cda056a00dc01f1d59001e7f5808e800311a400380c908d2001c00d80010102017c04980190e16037a02fc00708d20004040801b02a6191c6e2810c8003017c0ba8469000e024c00d817302a6010c000823d045601743858dc50095023e13f91bb067208ec94340438cba152c3088ccd127224dc49a891111ba2f9c2b985e5196a201c0ab847308de144c6fc400182f2001c00d81530086001c0e1856f00be05d42348093003605cc0a98001022e1c2c02586d90202445c40082d722fe260c1fb83d120ba0532021c1c30ade1a9488b814f011e04a45fe83fd03ba14147f481912766010a094c1c310010276311861f07c6103c46f405f9046001e2348093000e0ba201dc7df050a1e8c3a24007800e017c21084690036054c92a803b000a1e6c16c90d30bc6390201dc00700de11a404c8829015218540a99255012601cc053803b0226027c6d4812912f605dc685813c80bf001c41484690132001c04e804b02f201e402f876102a6495403983f7003e24dc0378093014e00ec08980a9013e18540948177027b14d41104079813201cc1fb83d7027a01ba02fc469031e054c92a807908d201cc1fb801f126e01bc049803b0226054c30a8f09010a04a40bb854b00bd04a60d0883e80bf185429e897117b225dc45e891100e60fdc00f893707ae029c1ea900300be1acc0948722831f006c721417988d2040a09ecbe300f10276234870b0125001e234801b0076054c0ba809b000e1dfc08b8789013a018a02cc0590e8e1d0c3f181f91b8a47c4144409d803204343a180598db245fc0a88dc5200d001e04d817508d202640498073014e006c01d817302a60d84003860f00321bfc086806300b205440bb862b0c3218a41ad809d037e04f4404409d82a600ec00d815102ee11a404c8073014e05cc1b089831312007c1fb8179013a000432b821b010a0b541d9413d8132186431580a704961034209841507ee04f432b88071306261c43b8d21020a0bac0bc80050f7105462e481a10b12371413b413d8c1e075c053818f013a186430e808106b6142c2e482570a0e267435d409d827a0b5c702825e80b31bfc03181d701320d84457876112ee25e44b88c091a422f9c403880916d6195c203834307ee02743dc82e5009e0b3c227819b03b601640a8409d8a5e12bc35d809d0b86167c042418f8c1e18a430d8081037a063c0e68053034506fe7fc88070c662022003c09b08d2024c003810d08d202640ba801b0076054c0df86ff0f6e018c74f8d5d033506fe29c853308d205cc039809925820fdc01d86a50036054c1b08179000200146848d8f256a25dc4bc834308261054604894b00060e9448384af091e167c26081b18f761cb2003c46902e601cc04c817525820fdc01d809b03ae024c00d815306c2006437f810d0e16018c0038001000a34246c792b512f2195c2038d210f720b9422782cf052e0fa4027819b041e0b5c0a8c25f0362068a027c20904660972003c06301324b041fb82f7014e1c740bc8ef300ce066c403811b1d3e26144c183dd07be1d7c46e840f009e223c0034067841208cc1644007920e018c0cd8189010a15442f285e710d2117426186cf00ce001c0a841898b8600bc0c4419b8cae19b404285c303133c8413287ac82f3075c0b5833902f20f9c99941798fc6075c07e816f03ba4194018805c82df1f8c8f68faf04f6076c112825e82d71f8c101808d1f5e0aba0b4c78d02f1055e7fc8dd702f2201a0a7c79d058d050e0a18742829312b465e414383ba0172006c02f001904f60e68cff1aba068a090c55b0b7e37143238090820f2f9c3b68d6f0a1500ee0b98ef7007601ca06dc0f301e20112064c82d0151027e04c80930152052c526407da13a050a00dc01b021901e641480a880af027c2ab40518e7e134c1d6403182be38c40cc81db019207bc0a6401b88d20144018809b00620264028817502e601cc1b2807100ae1d340a9836103ae006c13d82ef00fa260c06d844f080e01e206dc3610e9a01cc0188051013205cc1b2807103ae015c00d827b02a60bbc03e898302ea036c1fb840d00f1036e028803102ea1d3404c83d10fd625ec4b889770ab20d84039817306ca01c40eb8057003609ec0a982ef00fa260c15c82f707d2419476884fd09f2) (ReplayFast.packedGroup 6 0x20402180928027208c009403d87d6093c3fc81d302be0662009c01318b100ae2ad87d90742063c3e4876f002e0c62009ced7002600f44c640138026021c015898d105a025c4c28c090e2602c456a8ed7026e095c5a88ad725fe3c12058c0e3157e00a43d940979dae021c416801300562634014813704ae0982023c8eb02be093c07a402983861d94071809d008e1d9404e80e3038607f40cd8bfd07fa0ffc21e81dd02863fa43c291df20d606440a940139dae025c00080870056070c009898d105a1f344b18be7005248ac32b811d07324ecc16b824904be2e2c8bf895503a6091c9dd81a3016204440a0402980562634014811d97ca0352014c0010f9a258c5f380970056263488b925f196a3cbc32b84070051025e4c6802b010e025a071c7650386080406a822b02e5021e76b898d0026021c015898d043a20b400980e300022fec08e40e3846a07340e191170122093c2df822080573b5c015898d105a04a409781570366197440387130da22b5437e861115be095c071412f8252000414d865d03d904a64c68765036e0a6c32e8001131a1d943ea802b0f9a258c5f388070efe3852015ced7002626340158087843a04dc2cc873916a223140c780d92122117c3b89049025d00ae00081f90535008e3898f928027008c4c6808703be08340dc80230026021c8a1938b11d626340ef8215041a02d41bc8263061220b4094802b0cba04d44038715130a29e44888e22826b1e0c38a8a8482530fec3ea876503fa3fa420184f704dd021e76b8023042e20b40098023131a04d404381290f660c7a094c0870eca0e0404e87650faa010409481fd008f035411e822b1cd208448bf8483008e1d0c3c291df0a561a1c0b141298faa2ff41fe84470252077451c939504b504d64c68765105a004c0f581710f6604d20f5c98d00461d940dbc09d026d066e0cd83810eca1f540fe8bfd07fa10f490d902903d5066e3ea83eb07b1027640680d30f3a07c2009c023131a02741848379002636d43fa8b5c813b08640b8898d0046066c0db8235039a070c04e90910f9a11fc4b1858d17ce3b741248657196a48a210cc023013a085e0208195026d06de0e1827c833706dc0b8819b03f3197404e81ed8f9a258c5f3829e836f066c32e809d004606cc0208807130a30dc10b81958702205c0ca419b813a008c4c6882d00563a4c5318a9906e6086412b813682e7023c101808c826b1f344b18be7026a1974403877f10ad04d64168a6315322bb456380c30a963f3488b402380463b5a04ec21d1319008e4c68023007b1bd409b40298ff200f2011c029105a008c00087cd12c62f9c1304029905a008c000898d05121f344b2896311ba2f9c10e8029012f001c88440298eca1f5432e81f905261dfc3a19037096e2ff42f2860f03f9008e09b829b012e000401187cd12ca258c4b58c3317ce2dd468580290cba48ac69c809d0ee900a60118001105a1f344b58d0b12c62dd45f389651866263414d809704aa07640b9821101aa00a4546829d15263a5c5b583eb222e0c6404e824f002a12840db4029905a26343e6896317ce05cc0fd825505ea07640e1896518660c9c19583d1016a2004127876f033604d432b822708a648ac014822e82e707640e186db0dba1dc412780d503e628a40af82410269008e4c6829b012e0004416855b0f9a258c5f38173080e07b41048211054a008c32e829f996a497a011c2110c8e08242ad81c304aa063c12786d707fe161c2c68edd00460f149dd41ed8db61b743b8876f209211fc49e83a12456195c32e81ec853720b40abc71315b5025e4c6882d05121d943ea80010db237140c793ad1aba07ec8208f210f9a0bd44b1896b17ce342c04b883707a207f430784ff00ba344411e409780021f344b18b75151a295454981571e4a025a0abc157000e2a3a144c98d105a2ac45318a990f221d943ea818f275a11c457641c781a64dd2043c3eb083623ac1888d931782325c14280870faa05940af81db04f62dc402e87430a560a2208ec11d046a16fc0e7415792c62f9c4b2865d012b18446eb8157185202520e2ce5d00fe388417f840d058502760c080010fce32d455b8a69153e0bdc3878ba1199e071c14d809d038909fe0a9824902ca09ea130c71311a1025e2c8896317ce1cd45b5840d0cae025a003c00704030fac100910104c2076a003c7d5047a08ac5b8805d04fe001a100c3eb0faa2004880822f03de080c39f83190672325a08ec82d245604741009219081a05ca08ec11d158d05c61ba8170853b000454f8a8d151e0dac3e6429798e609a403f41a9868219b40d48f5f059a101c3708ff719110a4e2a58de08523064c2dd855b0b5503de2ab80f6833b197c0ce86ac81ef21e428580f701fd061e32d8186812b152c5f888dd0aea025473d409792ca258c5f38b751c42025c073811302690a263ea822b048506060c0899e84f30594112824884ef076410d85b084d3079c11641438faa2dc40a1426182be38c20dcc1c30371095e40687b505c2065212ac1c3018d06e60ed8cee83474ecc820403d8fb2093c3fd815f007906160ed81a2807700ec3cd81b90a86061421942518db206847c1423b88fe0c64512423184661bc2110c15f03e616342c380d70115073e0e681cf0b1108665fd81f99f1a201c32e8afc83e705347328248839f)))) (q (q (ReplayFast.packedGroup 6 0x342c4b2801f10ee2fc4086806f1b521d34055809b08421f7c7578065116e4bdc579879b010d02ae0378da90e9a18542ad805322ce2ebc3cd87db24021d14633865703ee02ac86990190b71014e2ad806f0fbe1ccc029803b04a211fc3ca8f5b002d04ce6d487e90c322bb202ac113007209d409b8135025201bc08687cd12ca25ac00f8c3922d2022c5638a6300aa0c4407a879b15da0c34070903881171f344b28877115e01bc2f0896b1a16258c602801f11ba18546d488b70e9a1d7c09983571112022a09ac039084e09d403781371eca1f143ed87df1fee08a43e6896510ee007c8b38615158d044e01c8275026e044c09e8001028204d40ab4141827a044c01c815700cb00043e6896510ee09d4457806f0bc225ac685896316ea007c0c081370c2a36a445b875f06b6050415c80650bc61c8c359853d1c660f6c55f41418c2a14d428581870d5a1c4c646819f19222aa209ec137007209d4213812f027a08a411c8ff701b243543e2909507164cea09ec137007204bc089827500de04343e6896512c6007c6028135158e2bf402a908502da0f6a09ac06f0f9a259443b85e112d6342c4b18c05003e18543958da90e9a22dc09986591eba31246464133960600ec561412f884e38ec7b2412986e61c4c52d412185ee007c2068e8881231c4c048411d8b76156c0eb839926660a3a047c1bd07ce023c6c9818481eb152c07a40e3915e04143b1835a8087010c071827a823719dc208880a82230764121410b87ba0812080c619203e1fa207cc375055201ca04dc09b158229642a58ed481eb186476a40f38f62201a078c1bd0492097c0af869081d705cc07e409f803e260c46382f9081a006c79382cb0e0101d603a841b013e127498140e9878a3b744d140d78fc60734105804301c609ec14280d681c706ec15640d79a6e07bc3b940d5846e1e7c20e82851e15034e3468deb0871027e1888d01035a2e32002c005013d01e60028078819700141394055800a0152062c00510e102ee002811a8163001460340af800a094a04ec0051f7d026e0029224813300142024097800a1de204ac005013102460028ae481173d746268e0b11a9021e2a181ab1a05020e3f1820b010e09fc0f781dd050a020a043c1cd041606ec12f408386323d8a03ac5bb062206b403a4047837a011a03fcac31ee62ab203ac02f1a3101a63f1831b23e20c64017827b0b663b1c14390fe80c719b467d4047829e1c0a021c1bd04f100f676381c08073001404d4033a1162e3c073834b0141004600282f9002100a61ef862b018a0eaa009c21b03b216ca002c013000a009e05687170125001e4c181a8800b004c0ba8075004e004c04280050102152400380a3022e00a4050803900c61bd40398001105a0bdc00980850102152440186d1014e02a40a58ca910a226144c18be7068e03cc07880ef1cee235c2b083150c22187c3118071016a06d41fb803d006500e60138013105a1b14050814b028a387c5f782f700e500a60098007014600140408027010a00a403188c501b220b40738851015100a6009807504c601cc00380a3000a02043688027010a1b14014882d0cda200c05481790dfe18441264029802601d41318073000e045c0138085000a02042a4882d0296011c70e83f6800f004c002808100ea1b443f387d5105a1d94054802900c6027405080930216010c0034029905a009c009814b000a02040428029014200e493580928053200c03a882d004e0014009814b01520204368808504c601cc01486111f4e2ddc1264029905a00a2002c80300ea009c009821d000a028c08b80930dfe018c03486f5014201cc00082f700fe20b4042866d0aa2024c0548ca90a7a345c68a8985130e262407788c91812348468587b902fa36ec0ac407f80ea200c0138013043a028c04986ff00d2018c37a80010142068408b8005038620b411a818f01520404127853d130a261c11088c91a420fdc0e7807f0f72022c10f82e50732035c181825c80d3004c031821d004e092c1c080cb032a23145a8835d085a3dd442180410266117c095858a8073009c0098081029602a4042891b1812261462583f7012a001a015c66d057d009e009802700ea1bd40814027905a208c03a8087004e004c12b8102804f01d4009808700e6000401381030026020405082f707de02a404993b300863c840e182550056044c1cc80390942018405280af20b6084405c80d50b4e05340f9814103a6255201cc01301421b441f780a3022e02a437982df043e01a407c897e8057020417b8071010604f42508061237207ec1fb8ccf081a3b62013c01301260ba42ad8075010e009c2df812101221dc4824402780ea010400980a9012614f42ad80a100020fbc0438117014600140398177004e070c11a8255031e16a40808771130e34843dc82e521120a9401593bb015e24f40a6402b838600e40af9286804f004c03886e3012614f405082f70496045c0518005014e19740158cb507ee26144c18987081a12f445e88c9129239246908df101d203ac64587b9057a009c0f380ba810f025c3b28013010e02c406780e30316445a058c21d012f318c043c01307de02a4111808701a6018c04b819b0c1e024c8868028812f071c043c0130206088c00983ef015204343b28dc523e23574790808701aa07d416240878142) (q (ReplayFast.packedGroup 6 0x1b4401c83ef012a00c4010828d014600bc33886730066020430c8fd701924ad44bb86cb0d9a104c45e80450a1602f408c889b02160eaa019c00d07de00e402a810d002a006c04a807300420a34051802f0cae00c47b980a105ee16ec2ad819300660a4413885b306720b4451482ab1b8900be0068031012a363c079860f010200742dd855b0326268c1388339052203a48da802e80433dcc05082f70496025406a8067005e3c840c4828100e202042a5802901863d04795890d122e1d7c433884f00420caa018c77f1dca1bb469588e3094642b4017833903a2058401e401b802a043402a800d07de01cc04a80cf07ee007c4c1801b010a19b47c6815b0efe2034050401b812a007c46382830142042400d4015801a024c023800d0086021401c8055021a0fbc00a811700620e8c0518095051a01cc0538f7301420bdc01a80810a9200a40498d15009e19dc02b8ff9082626144c192b51192302473b88770ac218a445786b880af152417b80a7012a142c61480e302aa25dc4be8e7710d21b3406d8056809f363c31482b0806b3dcc0de86a5001a15bc0e6804f041600d432b825f01e22d8429282450462061201ac0710142045c0518095051a01cc0538cb51b1e0adc4c2898307ba30244a48035001213940d8404380720154086800d07de005408b80310126010c023c7170159010e10d81d9037a3dcc021807b14063f74949816702c5010e0ec81bd05be128405c816502ce09ec1048196806300341f78073012a033c1fb801b01420a0c02981d7008100560868055007206ec02d80d70086419400a816b008e0ce407580b6802b010c83281bb0ed23b4407e81d502be0664018801480b7003402d808500aa1b8c01c83ef00e6025406783f704960be400f88c71306046c4f0848900d610bc452888f00c602840ad8e21052e07142ca87c080c72034462823900a6414412c405b821a015401c86a5001a0fbc03980950b22016c06783f70506027c0504043841e1d9c0ee816b02dd00567188bbf002a029462b804280b7086c031805b011a1da40f782030672023a032c0950c320fbc40380bb13060f4446e85eb2189018e3f181d9043603f408882b280ab0034081403380ea02842ad85bb04e2075c1cc828f023a0bc4108818d080e0ce4017880912fe261410f88c904b600cc09585b724b212740664017818618843f683ab12ee1efc48882d280270be42a7400d801a20a400b400d8122442c0098001001a005c09b82290252075c020810c805b17240eb838301f607a4138823f01c1004e0098ed680470e0c0eb8839034e03ec0de81e920ca08fc10792cb03b606fa009c00d0046004c4cf8aa5152a29543e6896317ce3014244802d207e19b434480ed00c60302016ca9514aa1f344b18be7091230145ba89651292267c09b824b002e1b8c0298a8d1ff235bc077923100d613c40018a8f114a241c548848f005a2e541a68407043e08b47ba8db303ce078c6978f11191e195c5498083153d004e62c8023026e003400980550f9a258c60287131552296c0318ad680ab0d0411c880d118a3dbc3bf80e70626345c03f4013826e005c029805500ca01a406b801280d31f344b18b7517ce05fc17b896510ee22bc4a48c33062606043898a5b15ae2b847c980ef121e02fc2448751196a34241bd902703c602ca032c137002e014c2f8405586260fd2029c239118a2d442168e1b1ede3dd45b08a191e2608940b14023a216316409b800d021a005c0eb804100a60154011877503021f3438980871551008e09b810d002e0e640eb85c9034209c402f801d0c1e401c6e293330e9a101c01192b4803b068402f85c90039017e0338641200e1da46e240558e262aa456b805f157d014e09b810d002e075c020804f062606043e6896512c621dc5f383f50eea038c3898aa915ae3fe4083404f8342082c26d864080833dcc11c880d118a2d448288e1b1efe117c12c827b018a026409d401d8c82161c0a88233041249642408096801b005c09b800d00020074114817100a219aa00ec13705060432006d10b003a003402a8c591dae04dc08680170be201043898a5b01ea2b542dd81930ab60c6c09080dd157e09c419c806923722b847c98751009e183c8038e9f1b8a195c28f82330f51013e00b81370b76064c19c8d8301d246d413d401da21604dc00b800d00a6015462c8ed700271f344b28877115e25ac61c896317ce30cc0c080170d4a092c3898aa914b62b5407282f7017e038c0828893003a072c093400da216004c02a8c59026e005c086800d1dae170c16d82650be201941fa83390eea1c4c045897117ce026c471804f0efe3c8482d8c0d100d026e9d98188811718647a18d0907a22b846c980d50311021e4b2896310ee2f9c5ba80e31fae3fe40bf87af1d0a142a032c01b02b61dfc32b817a801b005c2e18137021a064c2ad828f001a3b5c1768399046e36fa009c0170b8604dc08681d904ee004c25084a320b6003476b804f87320bbc0274055826e04341418ed680a7086c10582911345014614182e2802f024409b803904ea01540008181002e022c0ab4017807209d402a8001022604dc3e68965003e21dc086806f00ca2b1c53187df01ea2bb42ad80530e661d3411d869512321fa427c83d10c1e005c0a3805080cb01540008113026e00e413a87cd12d6) (ReplayFast.packedGroup 5 0x49200ac001002a0432004c0010022043401c806f00121d3400acc211dad0046000810d026e1afc76b400f8c3226b457c86891581002600487cc801b047c000400b98420002004c96510ee04ca003cd4b0001001618e8001800a20a402a80050012000400683ef0016021400380f9015a203446280530efe428c06c4007821a0034005808500aa0014004800103ae0104067802d0046001c040400b80aa00140048001001a04340288283002100160048001001a01cc02a8039002a052c054809500de185404980050a7a1d3414688db05b21e6c06883f7001e002a00ac009000200340978f6501f21f1400980ac802303e40564009801220a40084013884e3fda008c00900de003403980a7012a02a4009828d002236a44bb897b122222f468580170102024c30a84b30a963204014853d199a400c00a86b30cbe0ebc1934017802e0034004806f012a004c146810d00aa00142ad8733015e1a5200bc00d021a015400b80a1001201bc04a8013051a00140548da912f6342c4bb88c9117a01cc00886e307ee043c05a801d0032006a00ec09507ae02a4049853d0c2a01c429a86b3033a045404480ff03ca1c5c199401b8ab601bc2df905504da0124240925508523c34065802523fe16bc1454017801a0024037809500260a34002805500323d9200ac6150a7a333480186b30ae6197c39181c908de07fc180401380121f6c02a879b00de003404a80a90c2a0054040801307b6195c09c89370245004e004806f001a0054040854b0fb6015408686d1012a02a430a8073014e0fdc03c82f9003e0f5c7708517002625dc463891b126e005c0f080bd122200fc0428f650126028429a819d0ae611bc07b401580120154037800d012a02a430a80930a7a00541ed803b0cae1d3403e4015801a02a40868055012614f400487db00de025430a807307ee0be400f8013118e24dc05a8f09010a3d940509201002a01c466686b30cae045467a90d2802b1f6c512855b00de16fc82a826d0092120492a84291e1a032c01b802503a604fa003c00d07de025413580a30fc619b42a88073062201943bf878b0272246c0034009801a009c00d8015021a015401c800d07de02547b980a1004202142a8866d012600ac7c689851306302443b800900e200c4040801d005e183c68480a280633e344c28c09122219b404a861902923c0a015c0850cda154412583a30dc601cc04a877f022e1e343c5802b00b21d340178081020201b479581a5026205a2017c1a100bd00ae042866d0aa20bdc03880ef00122f3c0158923082a233c0359027114a09a2010c00d00e6015400d8f7301420bdc1258015021a))) (q (ReplayFast.packedGroup 4 0x444c38d210f7214245b9853e8023002400380a107de3fe42448d6f10761302005c017001200ac014800701420fbc08b894b1292261c4a884891ade034c00e4001802e002400f80290056043400380a107de045c1fb8e63081a260c95a88770c1e37241e8802d004e008c00b80110016000400d402d80460024086800f004d001e004810d000e009a015c0170012028a014c017003e002414640178012009c011810d002e002a012c6e30047002408140218012029a00fc00901290076485804c80133b5c0048019021900060588000800b001434b401997de000200acb4b0001004e1858000801b0f9400040099dae0024008810c80130024006810d0002084c09b8b4b0db601845db80b10a021ffc83e805d20120bc42158d32801300040098009021a1afc20086fd02b9004e0008d4b001a0004184801326e9003676b8009001a00540088018802b005400681370072075c086800118422d2c1098061002e02c428086ed1f4206ba00ac001001a04dc01c80090d7e005400cc709231500360068136802b081c0004011824a0002007c6bf000100260488009105200443e6896510ee00543a687e9001e005400c809d0e9a004408681370fd61fa41e8860f1dae006e00082d7201e02bc06f4019802a043409b8ed7002f000476883f900ee) (q (ReplayFast.packedGroup 3 0x11b42a590ee800301bc00b80090052007c1f78117000e0284000802d0102186495a840d07ee000c00c80268007005c0048029003e00ac01083ef0002001c08b802d010203cc33880a10c324ad4209867309e23f5c4bc894b009604b4605835301910006004810d000200640568717002e00a401580250012000400981bd018e021401680810a92003400380a107de045c002897712f225c4604894b17ce3fe42448d6f1012000c20388f9078e099c39786cb0d9a116c06d859e800b005c004801f004200ac014802d0102000400981bd018e02141d183ef022e37246848fd5020a060c00282950532002c398872f0d96) (ReplayFast.packedGroup 0 0x4015801f00460024049810d0e2e02b400780150102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477626 : (runProg 6 (evenMask 217) (s2477626,get4 s2477626 0) p2477626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h96 h100 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477626 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3209 u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3967,Z856,Z856⟩,Z1525,Z2320⟩,⟨⟨Z315,Z3433,Z315,Z315⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1736,Z2411⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R u57 Z1231 57),Z4126,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1950 70),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1406 96),Z2156,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3986,Z900,Z900⟩,(R u96 Z1564 96),Z2341⟩,⟨⟨(R u65 Z396 65),Z3500,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z4060,Z1079,Z1079⟩,Z1786,Z2433⟩,⟨⟨(R Z549 u44 44),Z3722,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1275,Z4145,Z1275,Z1275⟩,(R u71 Z1997 71),Z2703⟩,⟨⟨(R u7 Z695 7),Z3908,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1425,(R (R Z2195 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3324,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z942,Z4004,Z942,Z942⟩,(R u128 (R u96 Z1622 96) 128),Z2366⟩,⟨⟨Z434,Z3569,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨Z576,Z3774,Z576,Z576⟩,⟨Z1322,Z4167,Z1322,Z1322⟩,Z2039,Z2742⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,Z1468,Z2255,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1001 u116 116),Z4023,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z471,Z3603,Z471,Z471⟩,⟨(R u71 Z1156 71),(R Z4108 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1375,(R u121 Z2100 121),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u32 32),Z2289,(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3974,Z875,Z875⟩,Z1545,Z2326⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2415⟩,⟨⟨Z519,Z3675,Z519,Z519⟩,⟨(R u121 Z1246 121),Z4131,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1962 7),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u70 Z667 70),Z3885,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,(R Z2166 u122 122),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u96 Z3300 96) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,(R Z3992 u100 100),Z916,Z916⟩,(R u96 Z1569 96),Z2346⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),(R Z4065 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1797 u100 100),Z2439⟩,⟨⟨Z554,Z3737,Z554,Z554⟩,⟨(R Z1292 u58 58),Z4150,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨(R u7 Z703 7),(R Z3915 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1433,Z2203,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z4010,Z950,Z950⟩,(R u128 (R u96 Z1629 96) 128),Z2374⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4083,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨Z580,Z3803,Z580,Z580⟩,(R Z1344 u59 59),(R u57 Z2067 57),(R Z2751 u113 113)⟩,⟨⟨(R Z760 u32 32),Z3934,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1477,Z2262,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1005,Z4027,Z1005,Z1005⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨Z477,Z3611,Z477,Z477⟩,⟨(R u56 Z1176 56),Z4113,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u121 Z2107 121),Z2786⟩,⟨⟨(R u1 Z811 1),(R Z3955 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1510 96),(R Z2300 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3237 u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3978,Z884,Z884⟩,Z1550,Z2330⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨(R u6 Z1060 6),(R Z4051 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1751,Z2422⟩,⟨⟨Z526,Z3710,Z526,Z526⟩,⟨(R u121 Z1255 121),Z4135,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1973 7),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z674 70),Z3897,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1414 96),Z2170,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R Z3311 u120 120) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3996,Z926,Z926⟩,Z1573,Z2357⟩,⟨⟨(R u65 Z412 65),Z3524,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4069,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1811 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨Z1303,Z4155,Z1303,Z1303⟩,Z2016,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3919,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R Z2217 u123 123),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3341,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z4014,Z978,Z978⟩,Z1640,Z2379⟩,⟨⟨Z454,Z3581,Z454,Z454⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,Z2541⟩,⟨⟨(R Z601 u5 5),Z3827,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1360,(R u57 Z2076 57),(R u56 Z2755 56)⟩,⟨⟨(R u96 Z775 96),Z3938,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1481,(R Z2271 u100 100),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3413,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z4032,Z1019,Z1019⟩,Z1698,Z2396⟩,⟨⟨Z490,Z3635,Z490,Z490⟩,⟨(R u96 Z1200 96),Z4117,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1925 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u6 Z635 6),Z3873,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,Z2124,Z2797⟩,⟨⟨(R u65 Z826 65),Z3959,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2305,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3246 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3982,Z894,Z894⟩,(R Z1559 u32 32),Z2335⟩,⟨⟨(R u1 Z383 1),Z3483,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4055,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,Z2429⟩,⟨⟨Z532,Z3716,Z532,Z532⟩,⟨(R u121 Z1261 121),Z4140,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),(R u52 Z2667 52)⟩,⟨⟨Z682,Z3903,Z682,Z682⟩,(R u96 Z1418 96),(R (R Z2191 u44 44) u59 59),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4000,Z933,Z933⟩,Z1579,Z2361⟩,⟨⟨Z425,Z3563,Z425,Z425⟩,⟨Z1110,Z4074,Z1110,Z1110⟩,Z1858,(R u128 Z2473 128)⟩,⟨⟨Z568,Z3760,Z568,Z568⟩,⟨(R Z1318 u122 122),Z4160,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u56 Z2023 56),Z2729⟩,⟨⟨(R u71 Z727 71),Z3923,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R Z2222 u123 123),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z4018,Z989,Z989⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨Z463,Z3593,Z463,Z463⟩,⟨(R u71 Z1150 71),(R Z4104 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,(R Z1371 u123 123),(R u57 Z2083 57),Z2761⟩,⟨⟨Z787,Z3943,Z787,Z787⟩,Z1490,Z2278,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4037,Z1032,Z1032⟩,Z1718,Z2404⟩,⟨⟨Z500,Z3651,Z500,Z500⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1941 70),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z644 6),Z3877,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1402 96),(R (R Z2143 u44 44) u58 58),(R Z2803 u120 120)⟩,⟨⟨(R Z840 u113 113),Z3963,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 Z1519 96),Z2311,(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3968,Z860,Z860⟩,Z1526,Z2323⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,(R Z1741 u100 100),Z2412⟩,⟨⟨Z510,Z3661,Z510,Z510⟩,⟨(R u57 Z1232 57),Z4127,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1951 70),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z653 6),Z3882,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1407 96),Z2158,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u96 Z3294 96) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3987,Z907,Z907⟩,(R u96 Z1565 96),Z2342⟩,⟨⟨(R u65 Z399 65),Z3501,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1084,Z4061,Z1084,Z1084⟩,Z1789,Z2434⟩,⟨⟨(R Z551 u44 44),Z3724,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1281,Z4146,Z1281,Z1281⟩,(R u71 Z1999 71),Z2704⟩,⟨⟨(R u7 Z697 7),Z3909,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R Z2196 u59 59),Z2847⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3325,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z945,Z4005,Z945,Z945⟩,(R u128 (R u96 Z1623 96) 128),Z2367⟩,⟨⟨Z437,Z3570,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4080,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z577,Z3787,Z577,Z577⟩,Z1328,(R (R Z2060 u100 100) u120 120),(R Z2747 u113 113)⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1471,Z2256,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1002 u116 116),Z4024,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1675 65),Z2388⟩,⟨⟨Z472,Z3606,Z472,Z472⟩,⟨Z1158,(R Z4110 u100 100),Z1158,Z1158⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,Z1377,(R u121 Z2102 121),Z2770⟩,⟨⟨(R u1 Z804 1),Z3949,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1505 u32 32),Z2291,(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3975,Z878,Z878⟩,Z1546,Z2327⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1745 u100 100),Z2419⟩,⟨⟨Z521,Z3689,Z521,Z521⟩,⟨(R u121 Z1249 121),Z4132,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1965 7),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨(R u70 Z668 70),Z3886,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1411,(R Z2167 u122 122),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R u96 Z3303 96) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3993,Z919,Z919⟩,(R u96 Z1570 96),Z2348⟩,⟨⟨(R u65 Z408 65),Z3519,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z4066,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z555,Z3739,Z555,Z555⟩,⟨(R Z1293 u58 58),Z4151,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),Z2719⟩,⟨⟨(R u7 Z704 7),(R Z3916 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1440,Z2205,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3333,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4011,Z951,Z951⟩,(R u128 (R u96 Z1632 96) 128),Z2376⟩,⟨⟨Z450,Z3577,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3806,Z590,Z590⟩,(R Z1345 u59 59),(R u57 Z2070 57),(R Z2752 u113 113)⟩,⟨⟨(R Z763 u32 32),Z3935,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1478,Z2265,Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1006,Z4029,Z1006,Z1006⟩,(R Z1687 u113 113),Z2393⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,⟨(R Z1184 u32 32),Z4114,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨(R Z628 u69 69),Z3863,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R u121 Z2109 121),Z2787⟩,⟨⟨Z814,(R Z3956 u100 100),Z814,Z814⟩,(R u96 Z1511 96),(R Z2301 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3239 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3979,Z886,Z886⟩,Z1552,Z2331⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2424⟩,⟨⟨Z527,Z3712,Z527,Z527⟩,⟨(R u121 Z1257 121),Z4137,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1974 7),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2181,Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3997,Z928,Z928⟩,Z1575,Z2358⟩,⟨⟨Z417,Z3531,Z417,Z417⟩,⟨(R u70 Z1102 70),Z4070,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z562,Z3757,Z562,Z562⟩,⟨Z1309,Z4156,Z1309,Z1309⟩,(R u56 Z2017 56),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R Z2219 u123 123),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3353,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4015,Z979,Z979⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z457,Z3583,Z457,Z457⟩,⟨(R u71 Z1142 71),Z4089,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,Z2547⟩,⟨⟨(R Z602 u5 5),Z3829,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1362,(R u57 Z2078 57),(R u56 Z2756 56)⟩,⟨⟨(R u96 Z777 96),Z3939,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1486,(R Z2274 u100 100),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3415,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z4033,Z1022,Z1022⟩,Z1704,Z2398⟩,⟨⟨Z493,Z3641,Z493,Z493⟩,⟨(R Z1212 u120 120),Z4118,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1926,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3874,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R (R Z2138 u44 44) u58 58),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2306,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3247 128),Z35,Z35⟩,⟨Z895,Z3983,Z895,Z895⟩,(R u96 Z1561 96),Z2337⟩,⟨⟨(R u1 Z385 1),Z3489,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4056,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,Z2430⟩,⟨⟨Z533,Z3718,Z533,Z533⟩,⟨Z1263,Z4141,Z1263,Z1263⟩,(R u71 Z1988 71),(R u52 Z2671 52)⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,(R u96 Z1419 96),(R Z2192 u44 44),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4001,Z935,Z935⟩,Z1586,Z2362⟩,⟨⟨Z428,Z3564,Z428,Z428⟩,⟨(R u7 Z1113 7),Z4075,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1860,Z2483⟩,⟨⟨Z569,Z3761,Z569,Z569⟩,⟨(R Z1319 u122 122),Z4161,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u56 Z2025 56),Z2730⟩,⟨⟨(R u71 Z729 71),Z3924,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2250,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,(R Z4020 u100 100),Z998,Z998⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨Z466,Z3595,Z466,Z466⟩,⟨(R u71 Z1152 71),(R Z4105 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,(R Z1372 u123 123),(R u121 Z2093 121),Z2762⟩,⟨⟨Z792,Z3945,Z792,Z792⟩,Z1491,Z2280,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3425,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,Z1724,Z2408⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z647 6),Z3878,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,Z2145,Z2804⟩,⟨⟨Z845,Z3964,Z845,Z845⟩,(R u96 Z1520 96),Z2312,(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3231,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3969,Z868,Z868⟩,Z1532,Z2324⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,(R Z1742 u100 100),Z2413⟩,⟨⟨Z513,Z3663,Z513,Z513⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,(R u52 Z2656 52)⟩,⟨⟨(R u70 Z661 70),Z3883,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1408 96),Z2161,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3296 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z3988,Z909,Z909⟩,(R u96 Z1566 96),Z2343⟩,⟨⟨(R u65 Z402 65),Z3505,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1794 u100 100),Z2435⟩,⟨⟨(R Z552 u44 44),Z3733,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1283,Z4147,Z1283,Z1283⟩,(R u71 Z2000 71),Z2706⟩,⟨⟨(R u7 Z700 7),Z3910,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1429,Z2198,Z2849⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z4006,Z947,Z947⟩,(R u128 (R u96 Z1626 96) 128),Z2368⟩,⟨⟨Z440,Z3572,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4081,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨Z578,Z3793,Z578,Z578⟩,Z1330,(R (R Z2062 u100 100) u120 120),(R Z2748 u113 113)⟩,⟨⟨Z746,Z3929,Z746,Z746⟩,Z1475,Z2259,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1003 u116 116),Z4025,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z473,Z3608,Z473,Z473⟩,⟨Z1163,(R Z4111 u100 100),Z1163,Z1163⟩,(R u6 Z1914 6),Z2606⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,Z1378,(R u121 Z2104 121),Z2784⟩,⟨⟨(R u1 Z806 1),Z3950,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1508 96),(R Z2297 u61 61),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3235 u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3976,Z880,Z880⟩,Z1547,Z2328⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4048,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,Z2420⟩,⟨⟨Z522,Z3707,Z522,Z522⟩,⟨(R u121 Z1251 121),Z4133,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1967 7),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R u70 Z670 70),Z3895,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1412 96),(R Z2168 u122 122),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R u96 Z3306 96) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3994,Z921,Z921⟩,Z1571,Z2351⟩,⟨⟨(R u65 Z409 65),Z3521,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z4067,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u52 Z1802 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),Z2209,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u52 Z966 52),Z4012,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u128 (R u96 Z1633 96) 128),Z2377⟩,⟨⟨Z451,Z3578,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4085,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,(R Z1346 u59 59),(R u57 Z2072 57),Z2753⟩,⟨⟨(R u96 Z768 96),Z3936,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1479,Z2268,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3408,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z4030,Z1009,Z1009⟩,Z1693,Z2394⟩,⟨⟨Z481,Z3620,Z481,Z481⟩,⟨(R u96 Z1191 96),Z4115,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1923 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3866,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1385,Z2112,Z2788⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R Z2302 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3240 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3980,Z889,Z889⟩,Z1553,Z2332⟩,⟨⟨(R u1 Z373 1),Z3471,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4053,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1763,Z2425⟩,⟨⟨Z528,Z3713,Z528,Z528⟩,⟨(R u121 Z1258 121),Z4138,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1976 7),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2183,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3998,Z929,Z929⟩,Z1576,Z2359⟩,⟨⟨Z421,Z3540,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4071,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1821 u44 44),(R u128 Z2464 128)⟩,⟨⟨Z563,Z3758,Z563,Z563⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,(R u56 Z2019 56),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),(R Z2220 u123 123),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z4016,Z980,Z980⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z459,Z3589,Z459,Z459⟩,⟨(R u71 Z1146 71),(R Z4102 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2548⟩,⟨⟨(R Z604 u5 5),Z3830,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u57 Z2080 57),(R u56 Z2757 56)⟩,⟨⟨(R u96 Z781 96),Z3940,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1487,(R Z2275 u100 100),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,Z2399⟩,⟨⟨Z495,Z3642,Z495,Z495⟩,⟨Z1216,Z4120,Z1216,Z1216⟩,(R u70 Z1938 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3875,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R (R Z2140 u44 44) u58 58),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z832 65),Z3961,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2307,(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3251,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3984,Z896,Z896⟩,(R u96 Z1562 96),Z2339⟩,⟨⟨(R u1 Z386 1),Z3491,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4057,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,Z2431⟩,⟨⟨Z538,Z3719,Z538,Z538⟩,⟨Z1269,Z4142,Z1269,Z1269⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1420 96),(R (R Z2193 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨Z162,Z3322,Z162,Z162⟩,⟨Z937,Z4002,Z937,Z937⟩,(R u128 (R u96 Z1617 96) 128),Z2363⟩,⟨⟨Z431,Z3566,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4076,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1866,(R u57 Z2490 57)⟩,⟨⟨Z574,Z3762,Z574,Z574⟩,⟨(R Z1320 u122 122),Z4165,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u56 Z2028 56),Z2735⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2252,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z999 u116 116),Z4021,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z468,Z3596,Z468,Z468⟩,⟨(R u71 Z1153 71),(R Z4106 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,(R Z1373 u123 123),(R u121 Z2096 121),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z795 1),Z3946,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2283,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3427,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1725,Z2409⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1947 70),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R u6 Z648 6),Z3879,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2150,(R Z2805 u120 120)⟩,⟨⟨Z847,Z3965,Z847,Z847⟩,(R u96 Z1522 96),Z2313,(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3973,Z873,Z873⟩,Z1534,Z2325⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3439,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,(R Z1743 u100 100),Z2414⟩,⟨⟨Z516,Z3670,Z516,Z516⟩,⟨(R u57 Z1235 57),Z4130,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R u52 Z2657 52)⟩,⟨⟨(R u70 Z664 70),Z3884,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,(R Z2164 u122 122),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u96 Z3297 96) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,(R Z3991 u100 100),Z913,Z913⟩,(R u96 Z1567 96),Z2345⟩,⟨⟨(R u65 Z403 65),Z3509,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1795 u100 100),Z2437⟩,⟨⟨(R Z553 u44 44),Z3735,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1291 u58 58),Z4148,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2707⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,Z2201,Z2850⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z4009,Z949,Z949⟩,(R u128 (R u96 Z1628 96) 128),Z2372⟩,⟨⟨Z443,Z3574,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4082,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨Z579,Z3801,Z579,Z579⟩,Z1334,Z2064,(R Z2749 u113 113)⟩,⟨⟨Z752,Z3933,Z752,Z752⟩,Z1476,Z2261,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4026,Z1004,Z1004⟩,(R u65 Z1681 65),Z2390⟩,⟨⟨Z474,Z3610,Z474,Z474⟩,⟨(R u56 Z1167 56),(R Z4112 u100 100),(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u6 Z1915 6),Z2610⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,Z1379,(R u121 Z2106 121),Z2785⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1509 96),(R Z2299 u61 61),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3236 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3977,Z882,Z882⟩,Z1549,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1748,Z2421⟩,⟨⟨Z524,Z3708,Z524,Z524⟩,⟨(R u121 Z1252 121),Z4134,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1968 7),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z673 70),Z3896,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1413 96),(R Z2169 u122 122),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u96 Z3309 96) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3995,Z925,Z925⟩,Z1572,Z2356⟩,⟨⟨(R u65 Z411 65),Z3522,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4068,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u52 Z1805 52),(R Z2459 u64 64)⟩,⟨⟨Z557,Z3754,Z557,Z557⟩,⟨(R Z1295 u58 58),Z4153,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3918,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),Z2214,(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3339,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z4013,Z972,Z972⟩,(R u96 Z1634 96),Z2378⟩,⟨⟨Z453,Z3579,Z453,Z453⟩,⟨Z1132,Z4087,Z1132,Z1132⟩,Z1886,Z2511⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,(R Z1348 u59 59),(R u57 Z2074 57),(R u56 Z2754 56)⟩,⟨⟨(R u96 Z771 96),Z3937,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1480,(R Z2270 u100 100),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3410,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z4031,Z1013,Z1013⟩,Z1695,Z2395⟩,⟨⟨Z484,Z3632,Z484,Z484⟩,⟨(R u96 Z1194 96),Z4116,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1924 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z633,Z3868,Z633,Z633⟩,Z1389,Z2117,Z2796⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2304,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3245 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3981,Z892,Z892⟩,(R Z1555 u32 32),Z2333⟩,⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1768,Z2427⟩,⟨⟨Z530,Z3715,Z530,Z530⟩,⟨(R u121 Z1260 121),Z4139,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1977 7),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u70 Z679 70),Z3902,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2185,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3999,Z931,Z931⟩,Z1578,Z2360⟩,⟨⟨Z424,Z3546,Z424,Z424⟩,⟨Z1105,Z4072,Z1105,Z1105⟩,Z1852,(R u128 Z2467 128)⟩,⟨⟨Z566,Z3759,Z566,Z566⟩,⟨(R Z1317 u122 122),Z4159,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2022,Z2728⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R Z2221 u123 123),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z4017,Z983,Z983⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z460,Z3591,Z460,Z460⟩,⟨(R u71 Z1148 71),(R Z4103 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,Z2586⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,(R Z1370 u123 123),(R u57 Z2081 57),Z2758⟩,⟨⟨(R u96 Z784 96),Z3942,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1488,Z2276,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3422,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),(R Z4036 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1716,Z2401⟩,⟨⟨Z496,Z3645,Z496,Z496⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1940 70),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u6 Z642 6),Z3876,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1400 u32 32),(R (R Z2141 u44 44) u58 58),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z835 65),Z3962,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1518 96),Z2309,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3263 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3985,Z898,Z898⟩,(R u96 Z1563 96),Z2340⟩,⟨⟨Z391,Z3495,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4058,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2432⟩,⟨⟨Z539,Z3721,Z539,Z539⟩,⟨Z1272,Z4144,Z1272,Z1272⟩,(R u71 Z1994 71),Z2701⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R (R Z2194 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨Z164,Z3323,Z164,Z164⟩,⟨Z939,Z4003,Z939,Z939⟩,(R u128 (R u96 Z1620 96) 128),Z2365⟩,⟨⟨Z433,Z3568,Z433,Z433⟩,⟨(R u7 Z1118 7),(R Z4078 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3763,Z575,Z575⟩,⟨(R Z1321 u122 122),Z4166,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2033,Z2736⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2253,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1000 u116 116),Z4022,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,⟨(R u71 Z1155 71),(R Z4107 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,(R Z1374 u123 123),(R u121 Z2098 121),(R u56 Z2767 56)⟩,⟨⟨(R u1 Z798 1),Z3947,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2285,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3432,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4040,Z1039,Z1039⟩,Z1727,Z2410⟩,⟨⟨Z506,Z3654,Z506,Z506⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1949 70),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R u6 Z650 6),Z3880,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,Z2154,Z2806⟩,⟨⟨Z850,Z3966,Z850,Z850⟩,(R u96 Z1523 96),Z2315,Z3204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477626 ok2477626)
