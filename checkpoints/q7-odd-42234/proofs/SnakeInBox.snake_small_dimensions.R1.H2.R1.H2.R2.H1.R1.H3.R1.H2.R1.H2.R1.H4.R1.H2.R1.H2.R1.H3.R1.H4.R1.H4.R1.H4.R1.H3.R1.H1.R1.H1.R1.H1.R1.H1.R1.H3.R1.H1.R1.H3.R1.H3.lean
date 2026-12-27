import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141303956119745) (lf 155655) (lf 155655)) (node (lf 10773096719422698307588) (lf 17046683655) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 141300197630113) (lf 123709890977949)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077023240) (lf 123710025212121)) (node (node (lf 963853893275631750) (lf 3490135) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483379) (lf 136354877866086) (lf 483379) (lf 483379)) (lf 13893198023) (lf 15638012073)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 136903762043093) (lf 2039929))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 14362001425) (lf 56627600613411) (lf 56627600613411)) (lf 97322144410151951708749891) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 9445746397716005191840)) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (lf 101167217803412) (lf 114912858317001) (lf 130857655943338)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 136904298930329) (lf 1153058409375531192))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (lf 13758963909) (lf 69825364451359)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 15570862244)) (node (node (lf 32437673631771) (lf 3285391) (lf 32437673631771) (lf 32437673631771)) (lf 8120639529) (lf 1744981) (lf 8523735087)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 122610379350219) (lf 17181941948))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 12886278184) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 128657222615126) (lf 1450033) (lf 1450033)) (lf 990906280989769924) (lf 8121032807)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120764072) (lf 1761367) (lf 860241)) (node (node (lf 8265006124671624741008) (lf 14227767303) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 51133398294557) (lf 141304358887647)))) (node (node (node (node (lf 548883) (lf 1157564758855778496) (lf 548883) (lf 548883)) (node (lf 11342749859) (lf 11274616849) (lf 11342749859) (lf 11342749859)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035269) (lf 123710025179297)) (node (node (lf 18143619768341) (lf 3440987) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834773) (lf 138554169589866) (lf 33538661834773) (lf 33538661834773)) (lf 16040714439) (lf 7449960547)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 123709622509721) (lf 8121024568))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 15033171985) (lf 56628003266595) (lf 56628003266595)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 5570256915) (lf 3408183) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 14362869846) (lf 11611234469) (lf 11611234469)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 101715631349909) (lf 3228003) (lf 101715631349909) (lf 101715631349909)) (lf 4228325415) (lf 1008921229322190992) (lf 8389484621)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 9150593986187843240088) (lf 8389615675))) (node (node (node (lf 110512261243017) (lf 3391763) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347790445215167578120) (lf 109961363914776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 105785658228184424664121374)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 139651399532616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436448837) (lf 56631493189671)) (node (node (lf 50031738740763) (lf 3457393) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 1531274456545771540) (lf 131407411994831)) (node (node (lf 53328528777241) (lf 1187975) (lf 53328528777241) (lf 53328528777241)) (lf 8523341883) (lf 122060556427466) (lf 140754468700348))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 8486430125394151096454) (lf 9371954918371161129118)) (node (node (lf 1677910035) (lf 3227987) (lf 1677910035) (lf 1677910035)) (node (lf 97318524526761) (lf 123159932829786) (lf 97318524526761) (lf 97318524526761)) (lf 6376005711) (lf 66527500754985)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399003) (lf 52232641372183) (lf 1007667)) (node (node (lf 6644080675) (lf 14630469639) (lf 6644080675) (lf 6644080675)) (lf 1144019871287591070) (lf 68725987057749) (lf 17114718399)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 12482723857) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 109963645616186) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769540) (lf 123709890961617)) (node (node (lf 84626873552489231146975240) (lf 3244383) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750412361) (lf 7181262891)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 123709622493385) (lf 17249018041))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 15704342545) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 15705047146) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 119309428072601) (lf 3408231) (lf 119309428072601) (lf 119309428072601)) (lf 1396146674166186006) (lf 5704933443) (lf 1639378441197944876)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 52233044189211) (lf 8255266907))) (node (node (node (lf 237585) (lf 3227925) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 123155503644696) (lf 128104984289447) (lf 128104984289447)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 3342663) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 630853) (lf 13208364209916567142438)) (node (node (lf 10404369013426501156891) (lf 3391859) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136902151184565) (lf 121510599237829) (lf 1144045712696983758)) (node (node (lf 106113677910169) (lf 12080021511) (lf 106113677910169) (lf 106113677910169)) (lf 8523341855) (lf 122060489179290) (lf 1720444884832075870))) (node (node (node (lf 385055) (lf 3244321) (lf 385055) (lf 385055)) (node (lf 32438747488291) (lf 136350717116456) (lf 32438747488291) (lf 32438747488291)) (lf 1646665) (lf 53332690051153)) (node (node (lf 5838675991) (lf 3424597) (lf 5838675991) (lf 5838675991)) (node (lf 797232803100295312) (lf 138553095848026) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731147) (lf 7047028777)) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 1666398938913718322)) (node (node (lf 87650737709102135901454371) (lf 15435874311) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691389089) (lf 68725718556749) (lf 141304359002361)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 13422362641) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 139103053717661)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 123157785346106) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769480) (lf 141302345441489)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101716973625493) (lf 5436448841) (lf 15973834954)) (node (node (lf 2214846491) (lf 1572997) (lf 2214846491) (lf 2214846491)) (lf 106115557187757) (lf 119311307448473) (lf 141303956185305))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 16912449553) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13490495683) (lf 69825498701855)) (node (node (lf 46730922074131) (lf 3522875) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 1900708)) (node (node (lf 7969822186296669536392) (lf 3539303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639465) (lf 5839151123) (lf 8523735143)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 104576584825608357357961242) (lf 8389369917))) (node (node (node (lf 9887797121271134814212) (lf 3375385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 138548666662936) (lf 128105521225897) (lf 128105521225897)) (lf 98530627489893313900199942) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 14832738507) (lf 15638257831)) (node (node (lf 120407060603027) (lf 3539315) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 120960776315076) (lf 9372022478413690945710)) (node (node (lf 123708011454617) (lf 1572871) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 68725987057755) (lf 14093884496544365527102))) (node (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 12886376500) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101532530700077023300) (lf 1585320401457348640)) (node (node (lf 87421443301523) (lf 3359063) (lf 87421443301523) (lf 87421443301523)) (node (lf 434227) (lf 136354475212896) (lf 434227) (lf 434227)) (lf 14027448523) (lf 15638257833)) (node (node (lf 6241394717) (lf 3473791) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 14967038103) (lf 2089191)) (node (node (lf 93469629776035) (lf 16643981319) (lf 93469629776035) (lf 93469629776035)) (lf 106115557171377) (lf 105181121517887267174711324) (lf 141304358772929))))) (node (node (node (node (node (lf 286727) (lf 1157564759124410592) (lf 286727) (lf 286727)) (node (lf 10773132750418740527108) (lf 17046757502) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (lf 12101532530700077006856) (lf 141302345490653)) (node (node (lf 963857191877664902) (lf 3539287) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 417827) (lf 138553901154406) (lf 417827) (lf 417827)) (lf 14966972619) (lf 136904835670185)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 119311441764505) (lf 991336))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 14362484822) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 368677) (lf 139650460008506) (lf 368677) (lf 368677)) (lf 58829979607107) (lf 9445746397716005126304)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (lf 103366241058964) (lf 123709085573321) (lf 1024107)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 136903761928345) (lf 8523849851))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (lf 14295834821) (lf 69825364418639)) (node (node (lf 46732801155093) (lf 3490115) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 1892455)) (node (node (lf 32437539397651) (lf 3375473) (lf 32437539397651) (lf 32437539397651)) (lf 8120639513) (lf 51132995625029) (lf 69826438324327)) (node (node (lf 1318945) (lf 139271) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 122610379350171) (lf 140754468700348))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 7822230220957683957892) (lf 3342667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 136353804124246) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 7047274569)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424494424216) (lf 52232641470535) (lf 1657385142991847472)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 864796144299262110) (lf 68725718605901) (lf 141304358887615)))) (node (node (node (node (lf 548899) (lf 1157563659344150720) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 11275477032) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906181) (lf 141302345490641)) (node (node (lf 31337759301653) (lf 3490139) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538930286629) (lf 139653681234026) (lf 33538930286629) (lf 33538930286629)) (lf 16040845519) (lf 7449960491)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 136903762043081) (lf 8121024568))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 15033573472) (lf 6912532515) (lf 6912532515)) (lf 1613893) (lf 53332690034767)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 14631305306) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 119307817394325) (lf 3309923) (lf 119307817394325) (lf 119307817394325)) (lf 4228325399) (lf 1008921229187940496) (lf 8389484589)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 9150562459341049888920) (lf 8523833451))) (node (node (node (lf 6198790635083801870468) (lf 3490067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 116558433779736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 1531270608053633044) (lf 131407411994799)) (node (node (lf 10625473221738958618640) (lf 10201653272) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705583) (lf 122060556427418) (lf 2089087))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 123156577386536) (lf 32438747504683) (lf 32438747504683)) (lf 8486466154191170060422) (lf 9371954918370892693662)) (node (node (lf 47830433718291) (lf 3277139) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (lf 7449747535) (lf 57731273269289)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 1540282755446358086) (lf 811091)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 1144019321196232862) (lf 53332555767837) (lf 17114587327)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 11611218085) (lf 12483436602) (lf 11611218085) (lf 11611218085)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 401425) (lf 3522863) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 116560715481146) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 10330320810210796666888) (lf 3277151) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363446580124630417428) (lf 5436465225) (lf 61030076801067)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 136904298930389) (lf 16712016089))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 15704662122) (lf 127004935774371) (lf 127004935774371)) (lf 11953832472922519257092) (lf 69825498701911)) (node (node (lf 84672462880915) (lf 3359035) (lf 84672462880915) (lf 84672462880915)) (node (lf 846773498580123812) (lf 16644571256) (lf 846773498580123812) (lf 846773498580123812)) (lf 129207314784459) (lf 13060772241828601151522)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103722518) (lf 5704933395) (lf 1957999)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 51133398278171) (lf 8255266875))) (node (node (node (lf 368657) (lf 3277077) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 126454038577176) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 117108525670547) (lf 3375433) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 761933) (lf 13208364209366475784230)) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 121510599237781) (lf 1144045712696983726)) (node (node (lf 123708011454623) (lf 12080701492) (lf 123708011454623) (lf 123708011454623)) (lf 11732696719070832476190) (lf 1810525) (lf 1720444884832075838))) (node (node (node (lf 647199) (lf 3277089) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453701) (lf 53332690051105)) (node (node (lf 5838659603) (lf 3473749) (lf 5838659603) (lf 5838659603)) (node (lf 864788446912544912) (lf 139652607492186) (lf 864788446912544912) (lf 864788446912544912)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 6241361947) (lf 3383707) (lf 6241361947) (lf 6241361947)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 2089209)) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 141300197744825) (lf 68725718556701) (lf 141304359002337)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 13422960712) (lf 1368103) (lf 1368103)) (lf 5570617411) (lf 9298167940976811344076)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 368683) (lf 126456320278586) (lf 368683) (lf 368683)) (lf 8560262142083443753096) (lf 123709622460577)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103915996881045) (lf 6510223437) (lf 15973834922)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 136903762026649) (lf 141303956185273))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 16912621692) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13758931139) (lf 52232909938767)) (node (node (lf 46731190509587) (lf 3277117) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 15570862244)) (node (node (lf 7969822190145161576584) (lf 3391851) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639449) (lf 6107586627) (lf 7449927759)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 104576584825608357357895706) (lf 1711436586065559612))) (node (node (node (lf 1286289) (lf 3408153) (lf 1286289) (lf 1286289)) (node (lf 128104984289417) (lf 139648178307096) (lf 128104984289417) (lf 128104984289417)) (lf 98531217785703672605851654) (lf 140202833862815)) (node (node (lf 117110136316053) (lf 3490121) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 120960776315028) (lf 909417)) (node (node (lf 7084274890716363292816) (lf 1572999) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 53332555816989) (lf 17249067247))) (node (node (node (lf 1433745) (lf 3309861) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 12101424440460528091144) (lf 12986944728738600452128)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (lf 14027448519) (lf 128108608430249)) (node (node (lf 4093878293) (lf 3506559) (lf 4093878293) (lf 4093878293)) (lf 104466222637226) (lf 999917878962077846) (lf 2089175)) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 141300197728433) (lf 123709890978005) (lf 141304224751841))))) (node (node (node (node (node (lf 548871) (lf 1157564759124410560) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 10200743953) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 123710025212065)) (node (node (lf 963857191810515078) (lf 3359067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417811) (lf 139653412798566) (lf 417811) (lf 417811)) (lf 16040714443) (lf 1117020816129196200)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 123709622509769) (lf 8121024568))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 14630469649) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 9298167940976408625308)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 499757) (lf 13423345736) (lf 499757) (lf 499757)) (lf 12175256455500821782594) (lf 9445746397715736690848)) (node (node (lf 119307280507017) (lf 3162467) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163456660) (lf 123709085556937) (lf 876621)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 9150593986187843240136) (lf 8389615723))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 14295867589) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 61029808365639)) (node (node (lf 50031738724379) (lf 3408241) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 53328528793629) (lf 1187847) (lf 53328528793629) (lf 53328528793629)) (lf 4228341807) (lf 121510733373595) (lf 140754468700348))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 138552827412566) (lf 3288703017) (lf 3288703017)) (lf 5436465227) (lf 7047274537)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120665752) (lf 52232641470487) (lf 1007715)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 1144019871287689390) (lf 68725718605853) (lf 141304358756543)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611185315) (lf 12080021521) (lf 11611185315) (lf 11611185315)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595131529) (lf 123710025113761)) (node (node (lf 18143619751945) (lf 3277149) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538930286613) (lf 138555109113976) (lf 33538930286613) (lf 33538930286613)) (lf 8781650092566125297862) (lf 7181459531)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 119311441666201) (lf 17249018089))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 15435874321) (lf 6912598055) (lf 6912598055)) (lf 46734143692867) (lf 69825498701915)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 15033958496) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 119307280490633) (lf 3342691) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103820838) (lf 5839167571) (lf 1024077)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 9150593986187843141784) (lf 8523833435))) (node (node (node (lf 7379382255801213173892) (lf 3522835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 117657945423896) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 663629) (lf 13208364209916567371814)) (node (node (lf 10404224882845128286226) (lf 3506545) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 12544200348022960848916) (lf 140203773485263)) (node (node (lf 10625756950164884652048) (lf 11274616839) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216705567) (lf 999920078253801626) (lf 69827243532351))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 32438613270563) (lf 126455112319016) (lf 32438613270563) (lf 32438613270563)) (lf 8486466157489772093574) (lf 9371950412022486253726)) (node (node (lf 2080579607) (lf 3375445) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 128657491050586) (lf 106114751783081) (lf 106114751783081)) (lf 5302214727) (lf 8121032777)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 94905178124558541550665770) (lf 1540282755446358038) (lf 811059)) (node (node (lf 6644097059) (lf 15033171975) (lf 6644097059) (lf 6644097059)) (lf 106115691421881) (lf 68725987057741) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 12148088997) (lf 1572881) (lf 12148088997) (lf 12148088997)) (lf 5570601027) (lf 139103322218653)) (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 117660227125306) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560226109437932765320) (lf 141302345474257)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 6510223439) (lf 109412288176132714901618730)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658617006051033448476) (lf 123709622493337) (lf 16712016057))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 11953868503918561476612) (lf 53332690001951)) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 16913006716) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 15637979301)) (node (node (lf 7969714099905612644488) (lf 3457383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149972701069334) (lf 6107619411) (lf 7449960551)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 50033349713947) (lf 8255135803))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (lf 56630687883331) (lf 140202833862871)) (node (node (lf 117110136283283) (lf 3408201) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 14027432139) (lf 16040927463)) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 119311307415701) (lf 1076488969238724782)) (node (node (lf 106113677893785) (lf 12482723847) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 53332555817045) (lf 1720444884831944766))) (node (node (node (lf 647215) (lf 3391779) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 139649252048936) (lf 58827831861283) (lf 58827831861283)) (lf 57729259987013) (lf 53332555735073)) (node (node (lf 5838725143) (lf 3490133) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912512144) (lf 126458870415456) (lf 864788446912512144) (lf 864788446912512144)) (lf 7449731143) (lf 16712016103)) (node (node (lf 2214830101) (lf 3408255) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 14967054551) (lf 2040039)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 141300197744817) (lf 105180088500219139439820828) (lf 141304359002305)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 14227767313) (lf 25841275035683) (lf 25841275035683)) (lf 6644359235) (lf 8265136760400524181660)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 88520954929301) (lf 3440993) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524836) (lf 6510223433) (lf 130857655943338)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 136904298930377) (lf 141303956054201))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 17046683665) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295802051) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 3277119) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (lf 981897982156300482) (lf 15570862244)) (node (node (lf 7969822190145161560200) (lf 3441003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639541) (lf 6107586579) (lf 7449927727)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 104576584816600607743361050) (lf 141304224522429))) (node (node (node (lf 1417361) (lf 3424537) (lf 1417361) (lf 1417361)) (node (lf 128105521160329) (lf 98967321215016) (lf 128105521160329) (lf 128105521160329)) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 117110136348821) (lf 3539273) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 118761551593620) (lf 909393)) (node (node (lf 8264866511433774596240) (lf 13422362631) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 51133398294605) (lf 17249067231))) (node (node (node (lf 1695889) (lf 3309863) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 99135754491495030974873608) (lf 1585320401457250336)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 139653010145376) (lf 3557187619) (lf 3557187619)) (lf 14966989007) (lf 16712016073)) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (lf 104466222637210) (lf 123709622509781) (lf 1892567)) (node (node (lf 29139809902627) (lf 16912449543) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728417) (lf 123709890977997) (lf 141304224751809))))) (node (node (node (node (node (lf 286739) (lf 1157564759124213952) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013061) (lf 141302345490649)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 14966972615) (lf 1925227)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 136904298930391) (lf 991288))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 14630920282) (lf 6912548903) (lf 6912548903)) (lf 13624729795) (lf 1826911)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 14228652116) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 9445746396616225063072)) (node (node (lf 119309428007063) (lf 3195235) (lf 119309428007063) (lf 119309428007063)) (lf 3825623063) (lf 941365585509941392) (lf 876589)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 8265118743802991411352) (lf 8389615707))) (node (node (node (lf 79791760605864921497911300) (lf 3326223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582308) (lf 12886147096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7822338331541218279556) (lf 105784551419033653416149022)) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 138551887888456) (lf 7449600047) (lf 7449600047)) (lf 630859) (lf 61029808365607)) (node (node (lf 32437673615379) (lf 3441009) (lf 32437673615379) (lf 32437673615379)) (lf 66524279119913) (lf 1531274456545771588) (lf 140203773485287)) (node (node (lf 53328528793625) (lf 1105937) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 122610245001371) (lf 16980345020))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436465223) (lf 66527500755017)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 47834326425623) (lf 1007699)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 1144019871287689374) (lf 53332555767885) (lf 17114718431)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 12080783412) (lf 12148056227) (lf 12148056227)) (lf 1597507) (lf 139103322218709)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 12886425658) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668971721) (lf 141302345490593)) (node (node (lf 31337759285257) (lf 3342685) (lf 31337759285257) (lf 31337759285257)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712209) (lf 7181459499)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 136903762043033) (lf 17249018073))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 15436611686) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3359079) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973103820822) (lf 6107603027) (lf 1024045)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 1794139) (lf 8523833403))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 119856968712216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703129) (lf 1531274456545656852) (lf 140203773485231)) (node (node (lf 123705863954589) (lf 11275395112) (lf 123705863954589) (lf 123705863954589)) (lf 8523341871) (lf 120960977551514) (lf 69826438225983))) (node (node (node (lf 647175) (lf 3211553) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 8486466157489704943750) (lf 1843297)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766697) (lf 136354072559706) (lf 106114751766697) (lf 106114751766697)) (lf 6375989323) (lf 8121032745)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665754) (lf 1540278906820018198) (lf 679987)) (node (node (lf 6644129827) (lf 15033491552) (lf 6644129827) (lf 6644129827)) (lf 141300197744829) (lf 68725987057693) (lf 1153061708313116862)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 1573009) (lf 12148121765) (lf 12148121765)) (lf 6644342851) (lf 139103053717709)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 123709890896033)) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 1302559) (lf 1572869) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 136903762026697) (lf 16711884985))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 16644186232) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 29138736029715) (lf 3440955) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 17047224446) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 1900740)) (node (node (lf 7969822190145161576596) (lf 3506535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 5839151171) (lf 8523735147)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 104576584825608357357961290) (lf 2072701))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 99516339658901) (lf 3424585) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3506547) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 121510330671253) (lf 1144045712428351662)) (node (node (lf 123708011454621) (lf 12483354682) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 53332555817037) (lf 1720444884026638398))) (node (node (node (lf 9961593105864873607174) (lf 3178789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 40136939708425) (lf 1585320401457348688)) (node (node (lf 84023517438318590189256710) (lf 3539285) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864788446778294416) (lf 128657893703776) (lf 864788446778294416) (lf 864788446778294416)) (lf 7449862223) (lf 15638257865)) (node (node (lf 4093911069) (lf 3441023) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 14564384919) (lf 2040023)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 141300197744801) (lf 105181121531399715726917660) (lf 141304358969537)))) (node (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 14228267092) (lf 2751782947) (lf 2751782947)) (lf 6644392003) (lf 9298167940976811344028)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 401453) (lf 136351925076026) (lf 401453) (lf 401453)) (lf 50032947060803) (lf 8302034753247350751392)) (node (node (lf 84122774184073) (lf 3473761) (lf 84122774184073) (lf 84122774184073)) (lf 103366442524820) (lf 101553310987325458780586000) (lf 15772237994)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 123709622395033) (lf 136904835801273))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 1605796)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 102157552558725185994768402) (lf 8523735119)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 104576584825607806998102042) (lf 17181941980))) (node (node (node (lf 1679505) (lf 3473689) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 140202699612375)) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 1908841)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 120960574849172) (lf 7449944145)) (node (node (lf 8265006124671624773776) (lf 13422878792) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 68725718605909) (lf 17249067199))) (node (node (node (lf 1302663) (lf 3375401) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 12101532526851584983048) (lf 1585320401323032608)) (node (node (lf 711652314142883974) (lf 3473751) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 16040730831) (lf 16712016041)) (node (node (lf 6241624093) (lf 1105925) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 119311441764553) (lf 139654621610198)) (node (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 141300197695665) (lf 139103322218715) (lf 141304224555201))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c412888111ea300c3d086fd0dfe266c612898a9807166c5fe4bd1936e300c6148bef131e265c3fb89bf0c66008c0108775135e0be439c8bd09857259c4404c03980626da614c9ab1002265a613c35d132d3096011801f044e1bac1254c238c662fec60ecb890ad530164ae88fc97df300c5df898706ae008c00f8c1d180a1b7c5f7877516ee26bc4cf8be311de207c44086ff1316089c1254bef977e261c1ab8c050b36168c2d0899f13362fbc4d54c058f421dd43b9859b0b4616844d789bf133e266c4d584530a5a30143198b450ad530864b988f8983b265c6018bbf130e20043fe87f7135626ec4df8633183a307e1ab877516ee26bc4cf873917c62d643e84c1d8b36168c4cf899b17c617a428e88f117e72fcc33b4bef97c623bc40f8bee96ef260400e80db16ee0c7c1588320977f03c45df48bd9086250445e4c1b87661f0260cc4530d95305e1ce85ff0f89305630287c698270d243c344eb89d213aa5dfcbbf13452f56012802117a930461cb831c977f30444db83430efa2c744d74917869a2efa423c917103b01dc40e8846982303c46014c0f87160dba606c92f12e6234a605c5350c5216e25cdcb9b132d302637f898a973f23bc40f88d5173d301e477896712352e9e012801f0a3a1b8c5d34c05804a00842a785d30bd21efc4dd4bef91aa2fba410c89f06de208445b4c038eee268a3a2c7450fa1221e1d187c6904f209c443488392ba220a600c6df17752c86590889e97ff2c844784bfd97c6267a5fdc6330fa92fe63e88bf79746246242dcbf110b52fd616c808a97e7208448e4b5996b225c2275c4eb0fa12fc64b3889c97df009400f86df173d2fb659a887e90c3248c4304beb8e861b4a5f4c43f0ab121964af886497cf01dc0a7883f10cf258443344f58ad613d43e84be586361afa5f1c025004222125f0c2150e021ae25efc44500cd2216296854a9047208c4424bdd8ee2226c4b9894e97b7197425c85d097b30e743e04bd78fea1f025eac5e90a9d2f4e39f87d097a30c4c44d882912e21f425e7c86712c221525e6c6170f7d25964b3896497972e8c44d4b83804a00845c14bc9966a226a5e3c3d916592f1640f89308dd31ba43c44bc3869a2f061cb8bbf842a0c725dec3a30f812eee10a86b8977312ec2e84bb78ffa1f02452c82711492ed641489710fa52ece1d780669763209447a4b9b8fee1ff45cd4baf86262eb647a8bab9246228a5d4c96711dd2e9e39c84830fa62e8c4694ba588861b025d1c97312e12e8621c801a973f14742414b9d8bb21eea5cdc9bf0f4626ea5ccc36d116720a44594b978fea1efa5cac02300420c4a5c9c44309352e4639f87d2971f209446d4b8d8c1e1efa5c5c4570ad613dc3654b8991fa25744bb48cf92b6233a5c3c6a90ee12e1629a863b08ae15aa5c1c52f0a952e061d6840c96ff1fd41d687c0911f25044474b7d85f60e2c1874b7b8d5614dc3b84b7992e624ba5bbc55b0aba0c7c0c98b7589be019a5b9c72d0e5e01625b8c3a900cd2d4626c87be96530a2c39047e18fc22bdc3d28afb0f562bf45a88b290f7d2dbe13d837e96a31f8457b87a515f61ec45748609145626b43058067074a1eac5a88afc96db1f7c3e04b6b81ea03cc5934b5f94a2030c5414b4b915a2d264a58934968f0de42e847e18fc22d2457e47e196be2bec3f08b4b05120a2c1418a2b13de26b43d68b4715d212ec25c84b30036022c03381630c162da25a4cb5f15f62d245af8afb0f8e2d2c3f08b5f15f60a0c51589ad09b2019c0c38b6a96bf1f845a5828905160a0c51589ef135a1e8c3d38afd15d212ec25c84b30036022c0338b5f02c60f840c9837c96d71f043ef837c96d30df40df85ca96bf1f845a58289051628ac4f789ad0f461e9c57e8ae909762d7c00d8b6782c6172a5b2c0f1065d2d8e113832c96a715b42a48b4596b223e23f0cb4b05120a0c51589ef135a1f845a28afd0f461eb457d8ae902c2056c04580670e32182428585c8968b1f8451589ef16a62bec3d38ae902c22d1438c4b5396a61c645b0c7db0f811f865a987e10ba22ba43d68afd0f4e2bec5a8cb290f811f865a98b4b05120a0c5a88ae90f5a1e9c57e8afb0e321f843e04b51945627bc4d685cf16be2bf43d18afb16a2182c0334b5396960a2451589ef06ee2d4c57e8b4915f61e9c57485d116bf1994331808a96bb207c44e831096b702f42a44b59905223b25abc6bf0d6e1bfc10c4b55905223e42b54b5396960ddc1418a2b135a1e8c3d68afb15d20e9c0338b518c12173a5a7c60900cd2d2e4f78a2b169e2bf45a58b450e352d2e5a78afd16960f841c14b4f96961c7c1c08b478f462bec1d38b46969728ac4f78b4f030a2d2c0b0871b168a2bf45a3871e96972d2c5a7c37b0e3606dc51589ef05ba022c5a6c5050e3d2d2e57487a715f62d261ce8aac968f28ac4d687a30f5a2bec57483a50966019a5a2c74f0e9a022a5a1c83f16830164409c81310652cfe39a86cc967b20340064b3b89761c7a59cc0c5166f003402c880d12be20c259ac973114d2cce1d287c6966312e4597c6630b912cb61cb837c96570f243e9445d88ba12d42144b298fea2ab2593c22b045a2c9600680771022258441f4b23907e01da590c82112d12c7e2128718963b1b843c24b1b88861ada58ccaaf162f1b843c14b158dc22a12589c33d14f1) (ReplayFast.packedGroup 6 0x18743108c630aee2fcc09985990b360cdc50d8cbf146d2fce51585d3140e334c51b85970b02286c51186290a6a2fca672c91d12ba23f46344cd399a628fc503809b0132304c5078a170fea0d0c1d6878b081a1bbc1a68a0a99c714d43148c6899a715442e98cd3145618b43c08a07144616b429a8ce512ba24744bb8ce299cb027404b88fd0ad6112462a849499c71eb431686770fa20d0c3af878a924301dc421894110e6072a340c09b01321bb46528921124625ec3c587d5066e0f0c20145778ba615dc51186290a6a039c03c89c9020616642b6868114353206491892098c3005c0b18c60903f207c4778c8099c312f438c4cdf8fea285a66ec0e7065d2fce63486818a3a2fcc47e466d8cda1a0464bc773146d1a0663d8c97142e1a0404c809701b60d3c09e859919a1336e3d4838b0f7533663f3871899af308448c4cd58ed20cb2663c227066119b6663868100fa01e433585fb0cd9334e2bf8cd1995a286a667c7390fa1333664d86d0998f331c6514ccb92e225cc4a14cc98eae1c62663c6810f0e026404b8337067a0d0c5078a070b06331606d813c9987307c3dd4cc1983e1f4265fc6ed0f0932f633c87bb1977259448d4cb98e6a1aa43654cb781aa0c8a65ac36101b60d9262bc09b01321f5c3e883c30f5e315a5cdcb9b141d1a06659868098d71eac6354cb388ca328a658c6f50ead32be5bc88ec88cb32b450d8b17195e11945174caf813a025c3c187870dbe0d0c24c858d140d32b6376878299571ff450b4ca981860c4a653c2270d99329628e867699471ddc51b4bc5844e1dc43668bc512a132861968c9f92ee32764ae88aa993725dc641c95d1265314604d8099066e2e0450b468180fa01e462886810cd531463b987dd0fd628dc04d809918a2320a64cc1750cf1325e5078c95867a1e1a649c9011923248c4574c8f825e049c0594c8d91f6259c4a84829844e282a340c6811051322e6348a0696a704ec5034829943e288c6458a3716a6189c2e98a17105231ee50388f986861e1a414c52d013a026404b813b026a0d6419b80b514163194476882911f215ac3c484490dbe1bcc63d4c8b943e025c5a98099191604ec5038a230a5a189c2e9807d00f21dcc51f866b0cda31a42ff88f9147620a43d188ed12c6319464283850f75322e5118a1f0c4e174c6468c8b140d209641288f518c932366468c87141d32361a88a16991323e441489190cf1321e2968c7896a7039c50f8a230c4e174c04c80971912283c5a98a37190e02d40618a0718a204f25a9ca1f0ba6189c6448a0f01ce288c2968c8d140e030c5a94c8d8132025c03c89c9020a02b409e8c8b86ba285a644c099012e01e44e48c89191628dc08183570279322e0738a230a5a027404c809700f227242b688f9105223b42a3842b020604f419b83530f12282c36f86f30936286a644c0e7144602d4643c52d16a5321605a80c3063e283a641c40b142d32062a38c7f88561afa63ec52d18d131ee24c8a1a98f3030c6328c7791da03c441488f90ad931b6636831098eb193c3514c738a5a151a638c51d18df18a433b4bc997920cba636cc21113531ae39b87d098d303c42b64c67870a1f1a632c52d0a91318e02f805b0aa61872630c4bf0ba1317e3a186ca98bb18cc3e84c5b8136026403d807908161dcc1f54c5988a61b3a62bc409073a284a62ac6df0f05314e3a186cc98a30cdc3c34c4f8a6e203a626c5d30f8d312e2988533166d229e453897310b131264e28981011a02e40608b36988f1fc43df4c458c0a1efa23bc56f08ee045a408c96110212d0e5a18076988703c42b74c4181e20cc261fcc0d08f1129638a84c7094930f605f8310910b030c44248319062016261dc6270d4530e62c585a31446281c61bc52d167b030c2a4480f901e2cf261ac4530ad5237e06183108777257c46f43b9877601841dc4bcd8f822f345d94c338f461eec4b1882912e22caa5d9c3b1176530c626d86b6985f30bc30987be985f1efc3e08615176530b65a884bc9857137c2234c29813202745118a2b0b0e1a92613c02b005a1af2604c7bf0f820ebc5a74c03868a010408d4bef95ce160456c4bd18c5a2bba5dfc1af037610225a7c60b169d2e9e1d6831e913b30ac44e4b9f84121ae25cdc21504cd2dde4a588d896ab0f245fd499b8562019a193c9b7064e266c3b989bf0f5e1e8c4c989bb17b2265a4cdc327173626da193c9b717a22e9c19b8b5506560c9c4cd8c09131d266e3b989bf0eea26bc3bb89a3177e261c4cd80e7130225fc00e8b77133e2e7c4d5899703b204ec37e86ff009d2e7e2968025004218cc2a588ed105223e44a789710ad61dc436287d893371b7c012801f0b36168c2d0858f133e266c4d589a3173e2f8a5aac337177e261c3bb87750ee61e844d189af137e166c2d185a11806267c4cd89ab11da14b4229863316a92e9e5e88337136e2efc4c380e712fe008c0108bef0eee1dd43b9878d0f1e268c4d789bf05f20cac19c898b132e20043fe89ab13762fec4b8882911360c541c2838b13262e9c4cd804902760fdc200837b04ce09940fa82d30479302619c8c08983f2e8c4b14bef936e2efc4c3898f0eee1dcc3c789a3137e265c40089ab0c66307a5e8c9b717a22fba612c3850f812fbe5f7898f177e261c01180210eee268c6138775135e0be4189889d1146)) (q (ReplayFast.packedGroup 6 0x2b5236ec7330f9e1b7267ec0af0306038a36ec57108921b7245ec0490265100667e8d39143a267c4f087750ee61e343fe88010f1e2b4456c8ad7159e1ce446c897712ba227c5e08a7d117a10046a68a4b0d7207ec6a748bd978229f417c8801143e34f45258d3f067622f269ecbc113c6268402481391a9a099c0c483fd0412038c00b8d3c9aa7112424c4d5183ee0dea6a7c33b01e218cc3d182f90e7223644bb895d113e22ac47e895306260cc4197857116f602dc1e88457164d34f669e801a9a9b01242d1813a9a9703c45254d3b971231a267ecd390ac2278c6a583fb19fa34ea6a5c70113c6287c4d08d23080633f40d781049a930aa41bd4d3b9a7604126a3c22b0d5a1b3245eca1f13420e141cd8399061e019c35dc1fb08821aea1e9c73b0e7a01dc45e83d29a8b34c41be4d438e861f426a0c4b30b9134fe1be8d31080534f6057837c9a7334e45654d3b836a0df269ccbc114fa1ddc69bcad51a6b0cf43c24d3388721ada698c1ad030207725d0c2091741349e69386ca9a5f1dac3664d2d8e462b4a4a5c4b7085124d64a58733126a1b42695c7010d6d34a629a8acc9a4f1dac2b74d2592ca2512691c39b0732019c68ec4410d6d232e4af88ca87cf0c041e4836e87cb0f9c04283e49a1325a448e85ef1a121eea68cc3d10c8a1f5266ac6d1126624d44ae894b12ee22b466a87d29a2f186430b80668c2b184c30a80669a1b18c433e84e70ad533de190831d031e0382655c9510ee123c611388f10d952fd601d8bf4991b16042ad4c5d93f6022a62bc7730ef62b8a41ec95f107912fe21284be98731dc4646856a985300a4016855e96970bec18748ef98a215aa340c8ef08ca15dc3408605143e14b42ff8a2b0eea28bc2b0809d012e272403e85d31a2e286c2298773147e34343198c28925f04ec09e80ad020923be3b988ee91e32d2c19648ef8d0232ac3ba8a2f147e1ce42bb86810bfe28ac23286330ba6181450f8a171702315c507897712e225744b988f1123230e46868a1a91b7042463248d98f463172340c5d308ca1dd451788ef0aee17ec5158d191a3a24bc4e2808d13021a0467b8a1b11b6235c46c84530dc6248c4ae894b126e247447f86cb0da232943b586ab0c622dac2b7492f8d6e1b7c37e86ff1436282c229892f1a43089c368492f925e25cc48c8ca51a3f18cc68d4d1991de1544624c7930d6d23be51d84650eea28bc336809d0132016c02f85d3143e1894296860f0d4a16842ce8a071436114c3718d191a3a1b2c35586ad11de259c47d8c42904b030c412896c91df23bc2a3854908621cbc6244d1d8e72346e3b98a3e9a3314b449a894b11fe310a68bc6fd0936126421c846e9a2b0a2c38f4d138b2e1a02688cbff0a8d343e4ae88f09a1b28fc651c633194911965118465194521764ae885c9923324446d4d0b92ba235a684c1770cf1341e3548743194d341664e832e88cb119451148b1918222c2681c2150d7d34063d587d299ff0d642014b53866e0d0c5a94cfd81620df267dc45319bf15ac3658c51969223fa414cc9b0fa11a0637e8b928c1f200450b45778cda02742bb809900b6017c30786210d4a188c50b8801146e1e0c36f86ed1726286a307cc5119de1a0450d8829147e183c2bb8a2700b6017c2e98a2b0c3a2e4c36f86f719f628ba414ccdf18a11a066288cdf105231443de8a270ba61a046778a2a8d0328fc3d68a370cde18b4340880898a320a451b85770cda027404c805b00be1a9430e8c5119a22e4e04e80971725314636f8c5099f71ce467d4c5198a21e2a67dc09d012e1eb431687d112ee25d44b8895d12ce25cc49989071232329450d844309261124365876b0d5216dc5198cf9893a1c62679c9790ec625264a589489053183c6798a330aee289c336809d0132025c02d805f0ee61dd43bb8a3f145e288c39b86a90c7a33e43528a2b0c3a31ac4bb895d11ae24cc67b88290936286c3718c1890531b7c37f88290d9933de215844319ee286a67cc773147e289c3bb8a230c7a1dd4517860f19e628cc02d805f0f1a1fec63586b7145618744bb842b0886257450d88d719ef1b8c67ac4530a3a11e2679c07b00ba261403e805f0e361c6425e8019084a0a3435b8b57074633c63c687c08c1f01ec03e860f146e1dcc3aac7750ead1a4e09e8a068c1f1ccc2bb8a270cda027404c805b00be1a4c5178755147e183c30e86a519df1ffc50b460f8f5a174c3078a2b0c5a1f444b889731232329450d8bf38dee2c6a3aacbf30d2715dc336809d013201ec02d807d00be1b0c3ab86930c3a1fcc352469380fa01ec36187570eaa15dc3498cd099db14d43148cd788a6318e6528c2999ae15aa349c05d130a110c35b86bf0e021a4c10c855d06362d82349c07d00be00640fa84bd0e3d15de33685770cde1a4c6318a23185216142c48cec9757085437c86bc91eb23d45d5831099db28dc50d86ed140e28dc1a1878899d71ce42298c97983a1f4263ccc93065d318e6318a3700be016c2bb85930c4616845038a1f144e14d434985d3192e28fc31e8c79141e2e0450b4c9798c6325a5c0c09b01320d445c04ce98df21ada673c32f16d60cb2420c84100ed334e2c88cd0997f114c6214c638aee016c02f878718c6188c2ca8343140d318e3498c51867a31445074bf38ef228ba2bbca270132025c02d805f1456) (q (ReplayFast.packedGroup 6 0x11a009c01301150046008808a801f003c045401b93ce006a4afc9e3003525764ed801a92b727fc00d495993de006a4abc9fb00352556501801a92a727dc00d494f93be006a4a0c9d3003524b64e5801a925727cc00d4929939e006a493c9d7003524964f5801a9247272400d4915938e006a040c081003501fe03f801a807b00f400d403b8076006a01bc037003522fe4bf801a8107020c00d40398072006a02cc8bf00b1003645f800c80ef245403b4819922a206241bc941106d206e4a0881a902f250440b484b92b6212a422c95b108920564ad881490f3256c43c485792b6215a428c95b10a120be4ad882e8d67258435948e192c22382445c961111521d64af88749113257c44448e992ba23a2483c967195507c64b381f08157259c055490592ce241a45ac9671169230e4b988c2918325cc48242c991820b22421c8c1108522e646088b890c7230443144219246108241dc9231075242e491890a9203248c480477192b21dc2475c9570ee123a64a987709187253c3b8489392aa1dc2359c9270d6521d649286b2909b24b4359484b92521aca424c92b0d6514fe475853e908b23a429f442191861082164c893059107c643a81f0815721240554843909a02aa41dc84b015501de4228076906f210c03b40599076016241ac83500b1206e41b8058801b206c00648199032003240bc8170019205640a800c87a71ce41e94b6b80622daa593c033164d33f63c38af8901b008c4064b558f5e2d525f5c6a917d530ae1af8d3e96570d7c6a640f7806203da0e5c0910395073604881cc81930084064451f8f5e2caa173c09305cd080e01182028403008c100422f806608ba22cc03508b1116e01a845a886700942194435804a10d2022c0950a3d007e00f80448087007c0214047803e011a063c021018d305e3fe8bd897830d446084b1d81362c725c0c7fd170114ae0168c2a88df00f4237446b807a11aa236c03d08d911a601e8468809f00dc0274529813a14aa293c09d0a51037e04e8526805300a406f40e180520382071c02901c50bc604d82f085eb026c17a42f781360bda0edc09903b5078604c81e0809700dc025404d806e01320eec09903b903fe01c80fe820700e408141018072040211dc03b0475041601c8104888f00b422340e580520392179c09b05e5077e04c81de847300ec11c423d807608f210cc02b04312dee04c8d3090ef00a467e44bf89ae12fa406c6ab0d5a0034100880d12be21da58ec2a705e524be0c9862500ca0f02200c049027500fe01f8ad508021e1a46bc4b90b9122ae19e8b1c821f12e438f403f821e0f6456c803f159e200445587a30f5a2b5c60b8acc915700fc56788010eea2b4408783d915b21ce43bb8acb06b6278c50f83d507ae022c27183c3143a267c4f087d312ee257445589531a7229f417c8b7b19ce0cec52585a10fef1bfc3d0403f807e1fdc56b403f807e2f623fbc03f021e0f6456c83c30eea2b4439c8777159618cc3eb897712ba22ac1ad86ff17821e8453e8d2315721b8c22987f6807f043c1ec8ad907861dd456887390eee2b2c31987d712ee25744a988d711560d6c4f18a1f07aa0f5c04584e3143a267c4f083f50f1e0fdc3fe878d15ae1e8c5e08a7d05f22dec673833b149624bc0248ab90dc6147401f4b8799961f4a4a8c96712a22e1a6b8c4b90e3135b625c87490e3135ae25c850c807f1adc35c842b0412120c11e803f04c9348e17c87770b462b2c5258ba186762d92087cba1157235b45688d6b021d2e8608786df143e26846918ba09adf012409e4d6d8dc6043a6b5c6ed0eea2b526b4cba318d5100619b833d0801227e4ae889e9743043c4d089e30dbe287c1be8d651a3a019c0ab86b717421ae26b3c63d1599359610986b89277259c49d4d638302101a6b0c4390851357e38c84d70d6d3576141837a907b20f403b4d5b89be1afa6acc4810906104421a4d578bde35561c987ba858b0b1c162832c9a830f4431c87d4817f02fc1c983109a7b05f41884b7388561ada4b8c5090a021c6241cc059122a20e2499c63d0a6a15aa47ec1910d3d043e0878d3c907f095435f48338bb22b32200cbc114f9043e50e877315b21ddc56589a1143e0d6c0878bd915ae1e8c3ba8ad10e721bfc3d084011572114c3fb8acf0b42292c07888fd12ba25dc3e8864313c21f4c1e78d1900ee20fc4b088330c7a2b343138969133e2f0453e872316e61ae4569816b0726084c3dd80670ba6350247ec8fd1266349a3fbc51d11b225dc4ae88d70d6e10ac23c410f8eee2b2c1ad8401157208fc50e899f13c21fdc3fe880115b22b5c567851d0c66355446c897712e225744b9889f11ae246433b85ef0f722dcc5e086ff0d721adc4198a7d03f610ac4b082f9062a120c416830f021e010a6aac7f715b21ce43ba8ad09a9f0be4078833b0662324c2b84d4592ba235c2404d3986b62f0269bcad30e462b5a408c81100191006200835b15aa0cdc3c2481385ce01644098896918f256c463478985760ae419646bb85120dea200cd3908021c045e08a7d1a6e292c19d8d5505de1aec3c48ad48d77292c50e899f13c2287c4d087a10eea1dcc2ce8ad115b22b3c6a2839d07362b5c03386bb1a9d35563808401143e268469184049a6f2f0453e84011a7e34da6a2cd45080d34fe38185a30f4110062008d3d8f06) (ReplayFast.packedGroup 6 0x369c587470d9b7a26746df870c9c2f17ac2f38b409c130bec7044dbf9b4e385a386c70d0eee2c32386cd9b0e1a36fc316877715dd388639c851e989707f40ff8c4a90bf2ddc42f4e1f975a153a6c7c5d50a5e0bec1a280c3167a23b447b88c1114a16e41b48310975f0d140618baf16791c364ba890512ee0bec1b3877715aa2bbc29785d50c5a23a42db849d0e1a2c1c6c787c10f7e1c7c0c982ab05ae187414684df03ea1afa70ec6f50d79386e2988533101d386637a8aae984b25dc44f8c251695385e3bb8dc68a7b14f440a4e15945a27c45a14e138e6e147a708c7430a3d382e29d89069b9b160c2ac4dbd9c0e26746de8dcc9b93369c5864dbd9b7a2a243c38dc91afd36f67058b171b79383e2eb8e0d8a2e19da705c77d1602369c5364e09870e07fc1874e078eee26726d2cb4912f2147a616cc2d1a2e1efa631c51d158530b63e082b105561afc38d871f087a141461644e591d216dc2dc8dd70d56130c2728145094e0eec418499d9b3635d44ce8c6315ae2bc457d8a8b13fa26ec5728b110baa0bec4ef8da38a5a25dc4bd8d0f180a36944744c6398c6368c5878a751b4e2a326d1cc631b462b8c5338da714fd368e6318da31c0b29745448e0386821e1a6d1cd7518c637fc6d18e0194d62be41a38cfc9bff36ec5344da385f6366c6df853512ee25ec6878c0511d232042b580351bfe1e1c1a38a651316368a6ffc03515aa26dc6d1c5d51b45363e38c87bf0f822d446cb4c639aea318c57e8ae715b214b46c78ddc9bfb1dd45824dfb86ba2ada631cd751b36318c5658adb15ba17546ee86f50dfa2b7c6fccabb1bef1ce46facbf91949318e6ba8d9b18c637726f9c3c91ae537c62158def83f61af26f6c35d155537763df87c10d6e137c6cbc1930c39318e37e8d9714fa2a0c5408ddd14f614b42ea8c629b2f1bf437a8d97159a2af4575852d19d537ae5c487d09b2f1bf437a85351b2e2bd46d9cceb157d365e29a82fb0dfa1e046cb8deb0ad615b41938db29bd724044bd8cce9bd3030c6f3c5d50a9136ce29a803508a62ae42ea87390fa225dc4bd8d0f11d232046d14d978a6a1bd45688db70baa329448e8d0f180a365c2a3499d9aea366c6d9899d151629cc5888de59bc2378e3ba8b029bc3277c1e48339044e377a6d6cceb158d26764ce8dac9b1f1bd437e8b051592114c2b58c211232363c6524ddf993e35ca6eec6f50dfa2a142298a7a9bb71aa467d4db78dea1bf456049a986ba1e824cecd751b6e366c4ce89a89bb30f241974dd78d521d0c4838dcf92ea1f424cec53513be25dc602856b0892267422987751b9d26764ce8dd5954a374e2218dd18dfa1ada4cec99d0b2e344c22186fd0f42125c1ae804a933b267450d8bcc9b9f26c45178bcd155d36ce6d98dcd9516372e5868dc59b4e29ca6d9cdc51b6537265078991179936be006880f11a2213c22d8ca50bb6175c6d781ff106137166e28dc79afa29c26e2cda71b79370e37b86b69b7b36f45594dc1887a10a26dfcd9b13bd36ee6d38aee9b6f26946dd4a27879a0f2c5a149a99352289c6db4dbd937228dc5e64dbb94462f345544db9821219e26dbcbcd155536d64bb830111d136ce5078991179a29e26d8c14b166d36be17d85db0bae20c41c38315169602841a280c89b5b270451f8bcd156d36ae04a80910cf936a65138013001e004448a4da7868e1e1a6d2cc810ad6368e6cc86769b4310cc6cfc00d1191366620e84e70a92151c05e8473099236626cec2fb120d366e3d787b515e5366621988c51196203c356845a9b2f15ac2398677123236565d189de9b27215c4204d91920e25d26c7c5d30f7d36360e58d8b903621ca6c4c03509da116c00688d09b0f2a043148a7e9b0b21b40e54d838a5e175433b867909d620dc43981cb02da05d42dc85491a1e24226c0c8e1094d35fe530834714f135f63c38d7b86820cf452e4d798f5e1eb454b4d759aea35dc574863d15b935de316863315b535d657e8ae70c522bca6b9c30106591c7613e871c8a0f2be42ec8aee89fb13f428384989a9b26dc57c89f9146a295c33c86770392071c69fc51b0a2a2d0a69cc0dd07560c7a698c0f10ae1348e1a18341148133862ab84250b9d32ae57e85d915e5314e0d981dc963b0b5c16d81f894070a2c38d49ff8a061c624fdc7a90f4a2a724fbc7a70f4a2bb24f9c6a918a527be57b85d915d927ae4ef8a8e93cf06e40b249e380fa01e433549df87921f524edca5b15fa29d4564851d008212024ebc50b0eae274e042866a939f1ea43d18aa293971d9c3b4856d19260cc24e4c1bd0209013e04b804e938f0054169828d00ba003a4decadb0bb22b724dac55d032215624ccc7a70f522a5a4cac2f1054e1c6a4c4c9150bb225522b3c5670661261635f896183ea25824c1c6ef0f0925fe0cd883c92e710f44b3c4bb08512586154821892bf2c7c2228ce092bb1ffc617401b934a006a4adc9a112bd25664cc895c92af26f44ad4955935a25624a9c9b912ad253e4e08954928326d44a9492d933a253a495c991128124a64c4892c924f26c44954925931a24a2491c995124d24564d48924917f2614491403793062452013c027006d007600e88be81170b2c58e404f804e013a025c02700950136013804c803f023c00f4043811e010a023c08f008d007e017801e808700bc0214047805e)))) (q (q (ReplayFast.packedGroup 6 0x1f4c3ea81fd01460b0431c814f10d221ac428888f019209dc38988e9108a00147128c13146939de2d782fb0716336c2f68b991cee3a247464e8b9cd622447454e899d1232544db4e8d8faa25dc4ba889f116a2e545a5836f06da20c40fe8e6b11123a2e038872304ed3a26741878713f13a1e19c82fb07163a1c71ccd5712d2258c44f88b31c713a1e50e899f0b5e0bec1c58e870faa25dc4ba889f193a259445a832f19b60dbc0d085ed1cd53a1e319877715953a166ab8b21017d389631b863905f60e2c741896912c6227c4598ba306220dbc1b687d3016e3892741c6370c720bec1c58cdb0bda2e645a08b230e821f4c4bb8975113e22d4735836e97330bec5cc4e819b4e2b52706c5ed1c1939fe05a83149cfb1d0c5804e7b90de2c8c0e585110cf939e62c0859b14991c3e38782769cef1e1c51a4e7588861562739cb4b1c1239c60fe8b369cdf14e4053856c9cdb10f42ac4e6b85f63824188881b014621ac0a7453f800e002c29f49ad805a26b457e8a751cd30ce47344d0d83963432734c5e919b625a444f8d0f147a28044df82fb07160d9c4e78787169638b47048311161e07ec0fe80bd0eee2b9c2968c7311d210ac20b86bd101e1bf44188e5f88622b224d6c2fb005a0e2c1b389cf079226b44d58a291c02397c038877715ba14b43228e6b0fa9397e53585af1cd20ce451489ab05f60e2c3a08e5f0fa539a653585af1cd139ae4bb897511d2259445a8cdb06da17c42f9870f03de0a6c41c889104ed39a64f689ab14520ce47324e6785f625a44b1889f11d222cc1b7836d03de1c4c13b805703fe053c05e83149ccb0bec1c58e631722397e4bb8975113e259445a8e2d1c12336c1b785f11cbe21944184e6385f60e2c41b883d10d6398c66d85f10be620c45ccce0905362e6444d4e6385f625a44b1889f1166397c1b749ad85f60e2c2f48cdb12c622cc5d1836f06da1f4c3ea82c1132217a466d896317461f5431b86390fa60e2c17d88b306da0b041b7896d190225a444f8d0f0b5e2f545ad89ad1412273441b8b2310d6053c06283150a92079c72949ad867226b2730c0c5062926b66878b5b0faa18e43e982c117f6227c5a58e2d1c1207f43bb89ac932318dc31c8dc70b5e264272fc2fb1c5a0c4472ec0bd029d26462f48cdb12d2227c68782fb07162f544c8834713f228d4591886716b6053c06283150a9207f47294b5b8a662d6a4c8c5e919b625a46878bd512da32044b18ba3113e0bec1c58787169638b4704831113f228d40fe80bd1321396e5a4889289eb190c27a4c1d8c8630743a249ad93ca28844c8c70d09d718dc275470d907a26b4591402d8e1a00b44c84e598e722a1272bc737150d2646545899114f126b6418842f102126465078991181126963198e40805b1c340168afb155a28ac4d68c08805b00b44d28b109cab385c59e8e538a6214cc4084e51834a0724339814f0a662eba721c7391bbf089c6ef87d29c6307dc14649a594e60ce44d24d9397f638c24d2ca730f0e2c343d7877715ca18cc6f249a181e6203a016c9a10e1a00b43d78ab70f5e364a016c02d134938ae2968ae69b2b23d46324d93947e270460449a5947e27046048ab6805b00b44d28d9314e238ac6bf4d93934a00b41a38d93156526960168d95134909b613683709c3304fc2e54d958f0e364e4dc8a371811269601689a4885f14c4217854693630bec4fc8a351362226c59a88b3065e3094053836e93630bec7168311017a27e451a8c25136222a2612c32f058a364c07b49b1916a0dbc712836c89d713ac33b49a58f0e2aca016ce430672309401689b11b2a18cc4d24d958f820e145a58d95113526c661283670f821efc30583b705561ccc39b871b156100b60fd8e190f821efc1d78681169e00b436086f50e7226c270cc1fb1c321ae271fc739155d386639c8e18984b38fc612851e9c7f147c7218e3f0c6618dc31c8e51134b1f043df83af0d022d3c3bb89a49ca325dc44f8e2d12ea22d40ff81fd00460bec2d78e51079628544ec884116461f041c28311017a38dc72388149ca325dc44f8e2d12ea22d464e82fb0b5e1f041c2831106de02f4061814f10d2215c07b832e9c7f390c3e88977113e382471f83cd0fa225d445a8977193a0bec3e0838506de392e0d0832e9c7f0f242d787d112ee25d445a889f1c5a0bec5ca87c1070a2d2c188836f017a030c0a7886b10ca21b40e58e4b075e38fc727c6810f7d38fe71f81fb1c9b00b435f4e4b92f6320450a881b0bce19e2724cdab1b1a19e2723c5310d5e23a2722c2810e35390e7158a609c8314b42b64e3f969e1efa71ec52d11d138b617d8389018a0c42715c98d141630224d0c70d13421ebc7158b1093431c3471689a11b9538ee009800f007538e6188816f06dd38de433888b04ee0dc4051814e9c6b01042414e338efa2c0a716c70d13422c4471686331c631ddc5724e2f8e822c8a716cde514e5132e33e84cb0bf3016448785f89c57311456c49a1988a2682712c2c117cd26864d08a1f18122a9a703c503097d36f6712836e8e1b366c6de870d151a381453e8a8315021754297862d1c0e38a65418a810c5a277a703c97712f6343c640854708561adc37e8ca514f51c363868e071c01389e35586ad1649389645c897c9c471bd46dfc73915e92676215854a8e1b26743868a750eee) (q (ReplayFast.packedGroup 6 0x1ddc53f449f950629743c38a89079217a450689d1131e1eec1c6838f19fa127c3ea897712f6343c64e8c810cf219dc266883106020cbc6b98109043e386c2a44a0f941e003c00980111255127e5418a5d0f0e2a2467e85e90f760e3c1c683c9141a27444c786390c6e0c0424f87d312ee343c64e832f1ae603a410f82230e19127e54186370c7228344e8898f093d33f62f487bb071e0e341e48a0d131e1ddc53f86330a5a2fec4bb897b1a1e30146408cc798e615b433c84d1103621cc33ac19b0395127e3a08b230e5a2d02002c02d000a331c53a833914ea0e2c6558cdb12c622cc1b389cf05f619d4579836f028a052c67e896d190223044b48c9d113e2bf45a58e09062207f43c38b0f19c2127c6dc832e893f28f450089bf01921ddc427885315ce203c40d8535093e16da6c2c5090ead19d653a833914ea33f456c8cab19b625b46408969193a227c57e82fb07160d9c4e78e09062202d43c38b0f19c219d452d8e85078a0f1c51e8a01137e34fc33b4cfd9cd22bf2663c00506ce00b44e78cfd0672331a419c5e91065331e002802d06ce273c6638cfd94d629a41e489ac998f001417d802d07160d9c4e78cc715d20f2467e889b114a22cc5d1896f06de1f542d88cda99fb0f2467e8e4b159e0bec1c58367139e2d2c704831103f607f405a8d8515d228a44d589ed05f60e2c1b389cf19b6134c2e985e5106a32346ba8add0faa14d44bb897511d222d41b786b902961bd440a86ab15e9392e5748367139e177c66d8d8592c62e8c3ea8ce18eee35d2663c00506ce00b44e783c9135a1e1c57789ad198e258c5d18bfb0eee2b6a663c9ad1d152f466d584eb0cf220f40ba8d8489873a1405b862d09d619dc5918b411022130c29d85b693871e1c57749ad8bb218b466d8c1f0fa910562f48cdb12c62e8c3c38bd10fa9090625388e300b2270c0064005800a29d419c89ad000a29d451e89bf15fa16bc17d802d07160d9c4e784151c72090444d88a5166a22cc4b7836f06da336c14d85ed103621ac19786af8342029c0a7424195b21e1c5878367139e38e451e89bf05f60e2c5a583110ce225a44b1896d193a342c4598c8106de1abc1208e4b1cd51abe05180c9109e219419781a1029d19c61c582fb062202d41b389cf1c7228f450089bf19b6174c2f68c8d0ab6157c573859b0b2e10ac52d8ac9016e01047398537089619c4704883911222d2c0fe82fb06de0db47358071034a1c3c61c4415935a001456c8a7515fa16bc17d802d07160d9c4e78787161e10544b4896312da227c64e8d0b116632045a58311016a19d452d82411d0a1aba120c5ed04811abe17d889f0622296c05b8a75169607f47048a3d140226fc67088391ce60dc444882bf04ee1abc47485370a2f1ddc5734241816a07ec56c8cc717de165c56480410a2e19fc0848e1d0856120c12083309c3b3a3c24084531c3a2c12747c6df0d79331e2ae842b08862b2402085171d2119d653a859b0aba110c0278ab706ba1dd409c8b0501ce331a20acad914ea1e1c58785af07160d9c4e78cdb1aae17b421088a11136228c5bb8c2110c21cbc2e98ad9147a28044df8b41106a231c7478a5b0cea2fbc2cb8ac90082069c1e28e971646113c74d856b082a10d20d3c1a7033a046274dc511089e11ea74bc1ab0c622c8a33ac5d30ab6156473a80b508562b240208c030cea3a4624186eb1bf93a3e51e8a010b3615642158e7515920f1c55b835d0eee1e8457383c516461b7c227851108f110862e98a3d140226fc17d8b4b1c120c440fe8839016a2244646855b0abe2b9c2cd85970856296c56480b7008239cc29b844b084233841b88671916e342c602847b0ce215aa670c1a31cd5108615f82770e1e1c4421088ea800b26b42d78367005a273c0028a6b07920ce45f3ca29135627b417d838b173225a44b1889f11662e8c188836f0fa61f545c8816f01461d040d28be697330bec1c58cdb09a62e642fa817302fa0dbc486c311113e22da44ec2fb19b6134c44e85f502f205f405f885b023517d62fa881b121922760ff8e09053e22741274005935a0bec016838b06ce273c1e4800514ca28244c58e911d1e1f544bb8975113e259445a8cdb1aae0dbc1b685d30bda04fc134829b106a214443c8e9714e23384746c33b148133862cd855b0ab21dd43bb8ce1016a033c2e585cf124a3a3418a4e9786923a5a74cc01112493a5e14d8e9501920c540f382009d2b001c051820106293a3e3198a671af63a3a748c98b14120bec1c58e391d221f544bb8975113e259445a8b4b19b60db414c81e70bda20d4749c87904013a463198a670f0e3a3e3bb8a70800b0d9c4e7833900093a3628181fb0cd607e4042823a908b0c5405180c88e2700444a940058b5e0bec1c58e391cee3a2c4b48963113e22cc5d18b9516963824188836f06da2fec3e987d503fa028c1608639029e21a44358851111e032413b871311d221140028e831c493a2e71c82fb0716336c2f68b9900021f544bb897512f6227c45a8c81172a2d2c1b7836d03fa36ac744c8391d1500063c082fb0c662f240008e838eee28825e4c32717922e52000c63907162e6466d85ed1c720bec741881b000200c4435832f029e22a445a836e9c730bec1c58e389cef16bc17d838b1cee25a44b1889f11662e8c5ca8b4b1c120c441b7836d17f6) (ReplayFast.packedGroup 6 0x313459e45439896150c28d867688b729c456a8977113e38b417d873115aa29c44bb889f1c5a382451a89b712f6320464e82fb08b62b14652851d1c2e19f443781cb079a066e0cd832e88b71b0c3d78977113e38b47048a3513f226dc17d84710efa2b8c10ec977180a25d4296856b1b46241c70b841d10de233410e845a8e6328d44fc89b712ee227c68780c3062607ec63f84cb8a9e152c2f38c4a81df00b44bb8d0b113e0bec07786270c5a18cc2658a71161a2bbc57183c90c0a360c2e58107068a09b469e855f0afe10ac562851d13bd132e6e2802d12ee304c07786330c5a227c17d8da71af629045348a670b0634f2077c02d0f5e132c64c8a7101de19d66f08b00844b24fc39840ef81de29c41128e9c89cb0ce45384225844a2bba24fc5db1ca108963d7897505f614d448386c3146a26dc4bb8c050ad6107419c8977180a14d42b5856d12f6320444f8e09185204242eb8b4110de233410e845b0a3a19d433e421d92f632044bb8c0500e63432084c6790cee066c24f40ef95de29c410e8b0105f61ebc4bb889f068a1acc704873901de1b940838a35136e25ec6408975120a320c61e8ac50afe39d42e98d4d0cee089469784e481df1b9451a89f9136e25e44a48977180a25d457185350ada241c07580ef0d5a1aac084880f05c620c428d8762843b29c457785410f5e1b0c748877d043930f62a0897b190225dc68580410a3a383c41a88c71ab108764bb889f068a38243598a3513f226dc4bd8c81180a220c4ba82fb15c614d42b689070ad603ac077841d021201d41718daf03fa08741234109868a041c51a89f9136e25ec6408977113e353469f85d70cfa20c40848c3d101d32666d38c989b972c5c5364c998f061b7c3768b1b14c5132e6e585af0a8200b44bb8c9d0f5e0bec7408a71136e28d426583c9067237841978b0119323a763be8ae2993325dc44f83391c1225ec64080f51852326274dc51d194a05e433e4c998bf23a6a614c97b190225dc44f82fb0712131464c8310899700b474085410b5e29c41a28ab312ee227c70486b3020e1814614897b190225d445a84cb1c1228d451b89b70f5e0bec74e87c7070a2ecc1b784c11cd5132e0838a35136e01c40e384cb1a993a7651a89b70a820f2c6a685f989a617e2748c6df0de22c6c5624e818c0a369c6098a410f061bb47258a62805b00b47004e51828a16e2717c2fb17e2241418a80c90012052c25385be93bf1bc471a402d8f5e00b44ef4dff808211fa6ddc1b90b9d363e20e856a84db060c0578028805b00b43d786270c5a35f45868aef137228dc30285c907921f4c5598737160e12cc1364d838c5a2bbc3198ae314ae0ce42c18d3d11362cd4196877d044e2c0269ec60518cf156c05a8c670621131617d8d3c84db2ecc3e3402d9c021ebc17d802d04da1f543e883cd0796360c50489cd14d229c453285d518d61cfc75088e1182613126c1cd831ca21ebc3ea8d8f18262bba6c1ce811b0617546dd4d838f5e1f541e583cd0fa20bec6d38aef13f228d4635873f1d422384262c52f1b06247448d8d0f11d224142a385b7082e1314253426d8c5a37fa016c26d005a20826e3c733198d34f61c48d3c9363072c69f867c90431ebc4ef402d9b8e26c4740802d068a18dc31c86270ba61ebc17d8c13136e27e42e5813f07921f4c3a08b231c2e0e1c4108e08936326c47404c25911609da4d8c5af005a18cc31b86390f5e369c4db89f907920ce428f89b1070e385c717426d8f5e277c6e38c2504da39466098ad484db0d1431b863905f6030c5d78c13161a26dc4fc83c904da147a612ce81005a18cc31b86390b5e1ebc17d8da7136e27e41e483390a3e26c41c483870e8220f469f886d039619fc48e8d0f193a2d6c6124e29806200cc19a4c3d83fa0c4a359c2fb071230f2136c74104da343c44f8b5b1c1238b418981fd0e1909b63d78627068a030c5d78c13136e26e451b89f9116e18e431b8b2304da1ccc17d87390e6e2c1c3598389198e0db2359cb0713f20d140618baf1646219c48e88b7136e16bc17d8d3f0cfe1acc7288cc706e51ace445886705f607f413b8e531caa0dcc476814f118600243594baf812a0244047867f0236217448e426d85f60a5c1c381ff169e2ebc2e58e53027e09b2702cb490da1331e134871a893f072c437851b168100b66d38a34800b0d9c01689cf000a2a3452e8a831c0a2a042ec849f1c5225dc4ba897b193a320474e449f893e331c53e4e05800a00b41b389cf151a2a0c52e85af1c0a3a444bb897512f6327445a8c811d3a0c041e48ea31d4b0e3414d836c9d4717b44c78a0d0bde20c443283c906021dd45428227066a1abc3dc836e9d430f341e58b229d3b25943dd838d071e33f474e877714fe3a7e1e48301067e2d9274eca0d131e1ddc53f877506020f245428227066a03d474dc6790cee072c2668d8a9d2300140168367139e2a347028a8313be33f63198cfc9bb30c046ec434b86961e1a663ca8914ba331c3c14e05800a3812734c7d507960f343dd867709d60e342668b429c97166473a4cc78dbe1bcc58d8a7a893f297424f833f1cd22a2454185e9141a263c725897712ea25ec6878c0512ca32043dd838d071e1ddc53f86330a5a331a725ca831cd20f247258a889cd335ec24fca830f0e2a241e4849f12c62e8c725cbfb19fb))) (q (ReplayFast.packedGroup 6 0x2bf428e8541147a28044df89df0ba617b42f78dbb0b362fbc2af8a5b17a202dc4698e73184234fa6ddc5d30ab536be37e8ba499c300040028b1119c2364e3fe8ab68997132c23c4d8f8cee067c33f4c4b83fa312c70d851b10da19fc0cf81ca9b0714bc2a34d4d947a26fc08486790cee146c40d8873039606741974d3f889619d269ec0f3102934be2bf855899c300045878da714e92f46215844317a22b225f3c5830ab50b06302855a805b0f1c59140018002001401682c115f629ac3d783c917ce33843e9873715ee1ccc38d8e2301dd3386567838b145226ac17d897712ea227c4b288b519b60dbc1b68ea50bbe17c42f9872304d22ba440d883915ee3096435889116761c7c2598c6703f60c5405e8545029e23a4038870f83de1c3a5f3c339184a15043d78be70b5e3382486c2fb0ba616c4646836f016a2432612c541071628a44d589ed0f5e0bec3ea897712ea227c4b288b519b63a941b7836d0e5a1c8c0b985f5106a20e402c8831029616cc428889111c623a40f78277101e01d43558af50dea1ae40fd8b7d068a38ba5d7c0c50862289a4c8c5f10be626425cac3cb079a1ebc7508a270e4a38da160c7fd155908765918737184900063d782fb043a1edc1c58001141227345ca8a650bd2336c4b489631a1e22cc5d183c9135a0dbc1b687d517221f4c0d282c10c4e2c8c4338a69027e29942e585d109b218940b58b5b029d2e56000821d005a0f243d789ad172a2fec3bb8a66972b29a44c58a0907160bec4bb8975113e259445a8cdb1aae0dbc1b68ea50ba617b4391813f04d220d440d883914de21e443588910e36172c2e78505172a3a540a74b95832e01c43358277191a079c73f48458dbe1ada000c21d005a00041e487af135a0e2c17d8baf108a18e431b8633172a17a466d896912c632745d187d31c523a0c686c2fb12c622cc1b682c106de25a444f89bd00ee20dc591889110d6399c2998e53029e07f47304b958f5e26b47438acc908b0e2c3d782fb0faa25dc4ba897b113e259445a8c81137a336c6ab836f06da3a945ca85ed0bd220cc134883510a21c8c5698b3b0e3e12cc63381fb1089319e35c86bf0dfa111a5d7c7af135a0e2c17d8c670faa2ebc2f488df19332c8466d4baf868a2ebc3d782fb1d0a26b44cf89e11c49319e1a28baf05f63a141c5897712ea227c4b288b5137a2df47048cdb06de0db40fe85ed1d11237e1a288de989b2c841884baf943a17a40618bae972b28742f48b94987b11443684bcf8886157233ac5370ad50006016821d000219d24d8c72d1851000631986390c5a0e2c3d782fb13620f2419c80011c7225a44b1889f193a22cc188832f06de028c07b8bcf0d5d26f60108023062926c631c862d07161ebc17d83451d0a0f24000896912c6227c459831116fa38241b7836d016e07f40a7886b111e2e8c3e987410e6e09da4c8c72f144d19d610e838b005a1ebc17d8675137a20844bb897512f632744b288b51902336c6ab85ed0bb21cbc4d38a25106221944d8836f0d5e26424d8c5ed0bb228944d38b4110de27a41e683cb13612e5604a80910cf526f61c587af05f60d14742882112ee25d444f8c0512ca0c445ca8cdb016a02dc2e985ed0bb232344f48a25137a39cc29b8d8f11d1277e66d8cbb0ced19d6016821d104225d44b287af0b5e0f2419c8e8a8bf3025469f44cb9842234a10ec02d000a087453987fd14c1087601680050bf2087456b89bb147227f42658977187a0ce433a46b38a5a15aa265c8210c662b943d783c90fa61ce4719421d8ffa132c4ef8aa70d6608724c8c339065d08761e4833913b228544cb897b190225e44a48975116a25dc44f87af05f638247168991043a2a9428e86f1194a19f43b185d31c2e0b8c73d87c703320e141b7421d92ee227c7168e0913b228544cb87af05f611c46f08aaf0efa087455449df90421ace31985438eee2aa2265c2fb068a277c4bb897912f6343c44f8949190238243598b95154e28544ec80c3062607ec0fe84cb1caa10ac2a186390c6e2c8c3a082e3189a2a9428e86f10ec5313637e86c08a87030c1a2889f172a276450a8d0f0a85277e3d783c917f61f4c39c87750eee2b7a2fcc02d0bf2277c578862d187b1ebc6f24c29868a1acc7048b4093bf00b400287fd0f5e2aac3168de1127d071e0e38b428bf300b417d83c90bf2277c4bb8c9d06720cb41138de297a3147471a49df8f5e364a2fcc3c9005a1ebc17d80050ffa18144ef87d312ee25ec44f8c8117a228544cb85af0a820bec1a286b31c1230a42c0859715522a9431985f9194930a61a28d3c97a3291c2cd833918cd277e002802d0ffa264639c893f8eea2aba398c5971ce910566dd85c8805b00b46be8a7106721052261c2ab0e35105657c838b0f5e0bec26183c915aa10542f48cdb12c622cc5d1836f06da1f4c49f87d4898728d44fc89b715f229c41c587af05f61cc457785070c5a26b466d83cd079625a44b1896d113e23045d18c8116fa0c4470481fd09862f4249fc2c113211cc63d783c91c7215043d783c91ced00b67008d7d14e20ce4016445b8d7e258438f40ef92c21ae2016c02d01de35f45388ad512ee116c51a89f9136e19d631b8639113e38b47048c9d1a1e0bec1e4832d043e088c5918e1716b61c3222dca710f5e116c33a454386220c4c1c284cb0a86) (q (ReplayFast.packedGroup 6 0x16242ca8ac515c62b54322864304e2258c6868bb484e314b41c587af05f6336c39785f30be21c8c40d8835168221ac5918de312ee25d460288e9116a0db41b78271029e1abc004856f08a6212a44ecda710b628d44fc89b707160bec31e85b115c625a42c4857d113e295c46f8ad490bf369c42d8a3513f226dc1c587af05f6217c4b48963113e22cc5d18e4306de378c5c88ad5034a26c4591485f9b4e216c51a89f9136e0e2c3d782fb0cde336c5cc85f30be2390c44d88df1b7a295c322858915c5216e51a89f9136e217c42d834514ae167c2c48595158a2b8c56a86431c6625a4687872f132231cc5d78c6490bf0f2c1e68a3513f226dc337863f0c7a3a8441e8ae310da16142c4857d158a295c56a885f164238ca42dca3513f226dc1c582fb10b625a44b1889f11662df41888e0903fa227456a88df1c5a295c2c48ae30c862e5244ec57d1c6e190c571485b879a28d44fc89b707160bec3378cdb0e5e1cb444e8e330be6190c40d8ae310e616142c481cd158a295c06188df10b6300a44eca35136e19bc56a85910b2a2b1452b86f10082227210ec3390792369c51a89f9136e0e2c3d782fb1c9a18fc32085b112d2258c44f88b317462df4704836d1bc61f4c0fe821c8b63190431f838b0f5e0bec66d872f0b62178c2f2836f168222e4591897d1bc539366d38a3513f226dc1c582fb15de39344b48963113e390c1888ad5016a30a2726cda7146a27e44db838b0f5e0bec3378cdb17321cb42f98e43113636f4682c1a503520dbc68288b69b7b0e2c3d782fb1cca39ac6de8de29c870e2c3d782fb11662e8c1b78de3172206947314e398e462c1a385c36d0e161f4a71bca3513f23a844d8ca35136e16544d84435931a0e2c3d782fb000a19bc1e487d512ee25d4441889f12ca22d466d872f06da0dbc3968723067205cc17d838b137a1ebc5be8311130607ec0fe8a35168220c440d88e51112214c35c82770dbe01c403a82e3086a0af47358045049a177c02089b89c6b156c2e98cda936326c452b4e339322336a70bc8b912dd26e60a581450191263600289b91c2e26345394e2f976223aa714c1d90d41263653087fb1319388e2968a649c2f26e40028e171c45389670e8aa89c470ce43ba87af155e1ce41e48dde9c3b18f45554e17985e385a614c5fb0ab5217e37880c3068a38b461481cd0a3210c4601885f1c69385e3d7877516060f2419c8e42908f211c3234e01990630143394c2f9002393c5e84c278fa231ac39c8afe92bb20042ce866d0dfa309c4ae49b9937229844dc8a731c0200124c6c98d141630ba700c98d141625726f2c09501261d8a6f1c7af079637263a087d29b7706243534bd180562572336cdbb0132027433686a6937326e45e84dc58bfe1efa015c02b1c9936ee04c809d0d4936e601a80310add26e66e480051b4e28dc4dc895c9b5f0bec1c48e609a9b030c2a54cfd8ec60e14170840299c31644625c5fb1ce92f466d38ab28ce7114c05fc6cb0ed615aa002c673017e2a345418cfd000910d63a082e31381080e39781990e5a20c20ccc5ef071e1eea002c005017e19cc54687af1506297410186f10a3a2f443ea897712ea25e44bd8d0b116a2524640872f18961d8c4c78a0d0e5a10d4171851d0f5e274474d8ca50cfa2d043dc8e7b03320f9a0e3c51d194a383433e85ef038d2f4605f83c9151910d628e86f1008238d46528481082217bc2f48249886a231c41a42038f5e28344e8898f07921f544bb8883193a320c6258bd10e5e0c043ba8a850442089c36886cd1ae60cd420e833f0eee29fc07a80f308ae2064408887b105a2c8c101801f05c6092246dcc051a1e236c7204bd18dca2f42625c73917a31dd454249db92ee25ec6878c05190231946dc8e40800b02fc0028a8b0ce61ff453c49c199e61f4a379c6f30f051cc61138d7284431ab411086cc8d7b1bdc077871a8ce702fc5448d7b017e1e1c54440bf800a00046708a75067202fa338ccbb0cf510863918b0a817f29d46d38b0f06ce273c57e80bf1142226c45188a516ee22cc4308c8112de336c6ab85d315fa17a456c8a3f1382108452d859b1b76156406780d9087a11144a78067041a1e3435c442195fa17a41c58a7505f610845f785d315fa17a456c8731159229d402081070ce219cc08c86f10ad2276a210c5d315fa17a42108ad88ce32bf42f48ad90bda174c1b389cf147a26fc3978723103620e443988910ce2296c2cd8dbb0ab239d4067843d1592253c28e81e30cfa072c038819d04ee0db2338c4210b2e1e6456486b70de22f42210c5591cea2f443788ac8817f29d46d38b0f15fa02fc56c85e919b625b4640896905f60e2c53a88df1c5a2df40fd8367139e28f450089bf0842312c68782fb062202f47168a3d140226fc2a388e90856105c35e8e730dfa397a210ca750bd2336c4b48e2d1c120e2c17d896d1902327446f8d4c817f371453a8da7161e2df40fd8daf009e2adc6d38b0f16fa07ec1c582fb062202d46d78ac90a822bf428e86f11bc6166c5f78a5b0c52010405f8cdb12d2342c5e88e1c817f0bec05f8b7d03f60e2c18880b51b5e2b243788367139e174c2f6855f17a223544b284210ce1378e57e8dbb0aba336c4b4896d1a1632045e8867f14b6070c1ae813c9b8b29d46d38b0f16fa07ec1c582fb062202d46d78ac90de2) (ReplayFast.packedGroup 6 0x154c2494ed385520a32768ce0312493b3e0c4840889d3061c0b341ab89d206aa0f5c1eb045d3b363198676987715b461d8114993332645be4ecb8e96300a764c63d18d53b1e2298ec58a6a18a42b54ec38c861d12760c803080d3af629a8ebc9d7f1d0c6804ebd8c7a15b275dc7ad0c7a1f5275cc5350c5215b275bc5e918e53ad62ce84969d6714b42b74eb18b923abe2858718833f06740cf87d49d5b1e943dd4eab860a14cc4834ea9885a2cda61dc1c318753a9e4bb80f1193a0cca751c7a512a13a762ef87a70f753a5629785df0a913a4628e87629d170f7c1bd4e89817a210a743c5830ab93a1614483df07053a0e3fd8dc49ce307fc7384e818c86113c2b54e7f8e6e3402423c7d51722211a23bc0c30a5a312c188889b11463084430847698ef14bc61b863d18ed39de47d8c0512ca24144bb88a78f760e147324117822e229c1984d4f88a6353a739c3d1065e06a43ea4e6b81460532076c3d101da0cba36ec21b0db9399e302855e9ccb18b43d687d50b720f0c09f837c84e3168413843ed86420fb41914e6391620cc263cc0f118f231a2730c3f10d4122ee07a856c872b206c45d83949cbf19942e442038f52080a72ec35d026539561cb837a9ca31cd43548bc49c9f0b4417847898f121d8a0bfc17f02f6319242dc64310b539364de856e98070a2438d4bb1837e06e41bf48f591ea153a3ccc45300821b7c061852d1142226c4518b7718422ec44308481186a1524601850f0c4e174c0e186a30f321a7a721c901188538de2298cb898db14b40618c6d18d1335e2968cd69c672fdc6524e09920e37ee47d8c689bdf02241f14de99186258a6f0c7fd0f7d36f628185ce9b4f06cc0ef4d7d8afa156a69ec2270d5634f41984d0d86ae341606d831e992f15bc62886ce9923115422b8b24991b0ecc1da806696eb1f043df83b3076a2dd24cdc7c10f7e1ae40c9899a8f2f14bc6f4447f8f2e10ac17c8775160a1ddc57383371bf6296c0788ab706b611fc53a8ac9044e110c1988ad9115214b40618ba90a9511fe3bb8ae70eea2c14229879708560be419b835d06b6296c53a80f1044e1bac0208331192211fa625c52d018623d42a54bdf884611ba5dac6311a611e5e6fd879696bb2d7445447978f2e296c5da877715ce03c417c8775160a0cdc5ef889b166a0cc41138a75184b0d6c55b4c1186fa0e0c15583c097bf0be43ca83371bde0c4a5e4c37d05560e0a5dac0b50186157456c4baf8eda0c3a5ccc1b303b52e563f087b515312e1e3d487e115312dc65158011001e25524dec035168226f259fcb3511860cbc19686ab01d203b45934b21869e304207fc1b501fd26f627981ab83562c8a161c32f05860cc24dcc537089615ba4c8c0b705fe0c424c6c55b0aba064c5ef498b9a722dc2486c7010092125a44ec6a9167d217e35a84e0887f10fc69745b18022004c01c427183b204f210ec63f0e8907be23f89dc81df14bc2dc406f8f5e0bec002898d0716000c504898b139a0f2403780ef043a29c40f785a10b0e16743ea8de30fa62e445208a6714c6191431e8737018601dc138889112d2258c44f88b3062a10741b6421d982629042cf821c81df29942ca85931482304c538406f8f5e01bc6be8a7103de1f4c39987370e7229bc536871b0dea03ba0f7c541131628241c582fb12ee25d444f8965116a336c397836d06de177c2f885f30e4609a4534881b10723094537406f939a262c50487af0cde16c453881ef00de25d43e987390eea29b220ec1e7053209da0f7ca65139a262c504838b0f5e0bec3ea897712ea227c6028965116a336c397836d06de174c0b9872d0bea206c41c88350b66052c429887b11d207bc100881516fa0c5420e80b513723234085857114cd16c653289cd131628241c587af05f619bc42f87d51bc62e442d8896912c6227c459836d06de069442088791af60c3c0f38299040116c64e6898b141216c45348c4b0439217e1c582fb12ee25d444f8965116a336c397836d06de1cb40b9881b107217d4429887b0b6623a40f78201061e0c541a489b890b71cfc2278c9690970c5472e83708c8f07a4100421d995a298a001c98d000a087442583c90672000a037c38b0f5e0bec4b288b519b61cbc2d8836f0e5a05cc2fa400390be216c486838b0f5e0bec037889d10b62434001889b0c8d000e66d85f30f5e1cbc2f8883911220e2c39185df05f622cc5d18e4306da378c00182768c8f216c66d85f30f5e1cbc48685f11036244c1c585df00de0bec33783110a8a26447358dbd0c8e0dbc01a8031116e26c6602856e93231ebc682406f8f5e01cc03780750c7e399242dc90d10be216a486c78105f62f2242fc7af10be1dd4516485f8dca1ce45c38de490b70e2c3d782fb0cde216c42f889d92d2258c44f8c9d11662e8c5be8e0906da0dbc6f187d303fa069439b8277112201dc018832e90bf0e2c3d78cdb173218f42d889e1121a279242dc7af0c7e2e4460f8b988e171ebc45b89770e15046608c88631205212e1c587af05f60f243ea897712ea227c4b288b5137a336c397836d06de1cb4391817310b60ce4425485b8f5e01a4035806d1bc21dd470a484b913e0bec1c58b7d03fa05cc4de8c9d1072224413b82bd1ae510d615782f0843b26341c587af000a10d46d389b713f228d410e885b113a217c1a28a570b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3e14d870e8d030b4c718434b83ea3b4a07fc0b101fd02763918afe8137125c27d849a8133016c008800f0026249a04bc05b0022003c009895880fb016c5fa407b802238ea03ccad716222694572405f90c623da02dc07d00f601e404e8a0f00b6017c19d8a0680bf016c19b805f1436282c51b85a319a1016e03e807b00f20274507805f1436282c51b8d13143e1bf450b834b1456016c1ae8a0705f2030c04b8a3b0bd21ae435b81fb0856387c6544097941628dc50b80970d021ff402e8a130ee60274669405d873a1f1202dc097141628dc50b809b0132016c51d87fd18b60e74206405b80fa01ec03c809d141e0be402f8a1b0eee288c6898a1f0dfa017451788f70d7222940fd82191952005402d8a06812f282c51b8a1706b61dd404b41f38eca1f4204bc05f14361c0404d809700f609940f9823c941701f403d8079013a3254507409d813a28dc519805f14362e043808a0a9703027451b8a331776282e1a08a0a813b017c50d834b14561bf43bb8a23142e2e0451d8a2f11da308468f805f1436344c50f8777144614b437e809d012e15ac2248c8a946728cc3ba805f143628cc50b877714462e0451d86fd145e23b46108d13143e32cc35b852d013a025c03e8bdf191712642d18c8a996728cc3bb8a230696347c5154c758dbe1e2a51fc301066128ce3c38a36945f017c50d86b7145e110c50f4a2f869628ac4f1c5e9138b2dcc6394981802a083c67b44658bd214b4790408d8c66114c23c80bf11a5017e50b8c750d02017c51987231bc228ea02fc08d18ea27144c0805f08e2111c03e807b145e1d5c340834b00fa1ddc38d895f13c61192517c77518e926064e28c75011a01ec03e89810eaa2c7a4c0c34b145631d428e808d08561dd451789810dc611e42298777144526064e28a3f11a62e8c4c049c58ee631d24c0c34b145628cc6598f2f1445250e5d48c7284870cf4188408d8d6e1b7c6598a2318aa28dc37f86f5141628bc68d8453069628ac28e89c5011a26043198739017e24644a188d31d3619f43b1848108f20b8c17284d10082090c5a086d11cf62d240ce89790fad3cc636a871a9e5f18cc6354f2d802a00a2795c58d09353ca679088d89e4b1b1446c4c8581860cec188405b80b6038c04c809700f2321479281328e8b18dc3a242a186a60c8214ec34d0639091e150829d048d159e2b38c689e4f398c49c4f258b1e0412791c01501c52ed622b8bb49e2f0be41984f0b920a16da232c4650b953c261ce87c697db0cc45f6824a97430be45d04dfb99861f4a669c34b000922fe4bb8c051c8115de3c9855883e7026c04b826703e60992232c07900b6119400a828b02c9119603d805d117e058c146434b8696287c2bb8a1b0b22119473a45778aee285c4008c75995a28da336c01502c915de1a58a1f0cda164c6698a3688cb0d2c50f85fb0aed0d2e1a58c7508c91a4e19e8a0e88cb285c3368801146e1a4c2324cf98be61eea677c5f10862151a668c7771e11321604c809700b604f409d80ad01c531d62d0859f19a228da12bc6b70d7e095c382460f99f216da1a5ca071e463c2c51f834b0cda183c2968a0719de28ec04e809900f601e403e86810d4631d43138f171b5237ec2968ba912ca15242a38e9d08560e1435b879f19093c2e5038f0b1e4723e451b4f0b99de28ec3d1860f069619b4296809d01321a042ce86a31436189c6758775145d31ee4b08c6689eb30845d184f49737083c191434b940e026c04b8a17100228dc3c3834b0f06304c19b8a0b0dbe2e6a307ca2318f628dc3078f0a9e4325dc6878b9297ff2ffc74a4f1d81c20c8a677ccef1e393c7e25d85c89bb71b8c6ed4f1d8f7e17fc2bb4f1b97462cd43ea876916c93c660b183809e2f01ec03c807d0bd2177c515864f1b513c565a4897911b133ee2968cfa9e27058c2e74f119906329a787cc8119493c363718cfa9e17161c3364d918a6a364475d4f098132025c03c8b529e0f0f3c3a087d69e0b30845d18e810e7e3c0e3b387d085930f3c3a082e304460b22780c3770f8d2e4e5b985468d271a4c6684b53827604f405681048d273c04517809d0132025c37b8b930932126c50f8449085614b45a988fb1752152c3c380b5066e0d0c3494b538a5a026404b856f01ce2d4c3c34f018ac21e0c361809d012e01f436f86e71dfa286a77fc0db0ab53bf624c8bdf09353bee21d87190a1210a277cc3a306f5159e3b785669def2a8c6838a9c9deb0c741d0c39f0742019a779c2890e9e1c6a15dc2bb1b913bc63dd872d071e20c2777c37d0706064c1558066817f2de461080be9ddb16042ac453d8a7614f2775c7bf0c2a3ba61d287c09dcf383433b86790a2205dc5a14ee58bf635f26decdbd0b953b3650380110026003c494451b8a36179c7664ee3831e00a25bac48b0a5519d62088674805700ac5ba498b8056262a646c02b191916c601585b0979b00ac5e6499b8056266a4c6c02b131938ee0158e3a985b00ac61640818056020203fc02b00fd00e60158038810700ac041403b805600ea01ec02b0079345e0158d168c2b00ac30a4cf7805633da604c02b18112ece0158bb2969f00ac5a74b5780562d5a033c02b00cd31d604e809918e93b863d6863d0fa13b7e26b84bc9dbb0abc1794edb830a059276cc29505653b5e377821512493b560c8861d0aae) (ReplayFast.packedGroup 6 0x1b647e382b30db70bbc38246d79faa1b7c36b85030c9a34547f08fec8daf3f5436f8fdb0dae121424486f70db612e47f6cfdd1fd71e0c5864fe995fa3adc56c46db9a2a187c28646d79fd21ad47ea8019088e1b6c26b8d150b9a187c1bc86d703f13fa635a8089003217242e5877d09560de42238fe783f21c0411d4fe595c618cc57c4fe385de0aca7f0c7c70f7e0e744044fdf863a0c8c1a980e09fbb1e0c71c4fd58ee63f527edcfd909563d7a7ecc5cd1faf0dd43e34fd58d6a3f546de8443088a0de41ba815b0ef21c140fc806704a20aca7eac6b50cc602243bc8fd50e0208ec0fc83790b953f5600c844709ae17227e9cac70dce2c0a7e8caa50dce2aba36dc6b50032111c26b84db0b9a14341bc846b0db607e27e6c8a90f06295c5d08ae2890f121c26d84469c4f020c040828f12820aac3e3872317e92cfe59f88c3079e389a620c227188100de1ec8096803b056c3bb83670b96189c32586610af215d40078b710e2600dc1be87c7003a2fd201bc00f004e0e840c5818f141e04d46098ecc803b3e943d1800f006e00740b583c30faa25d44bd896519023f344ad855b01b203747e7cecd1826283a7e6c7a30bd21e1c3dd8677067a13347aa4fcb80ce3f2625987189cd70e847354fc785b20fa27e2c1b5016204127e1cb030bbe2baa7e0c06300ca0efa016c3c500593efe10a834d06493e960088fa498b71aa462d456791f622a42b34fbd9b7a12fc2e74fbb80ce3dfc7c14fb9840e36627dbc4df1efd3ed637c8b9e9f67085437c86b89f6308441924faf81b63a1a6d8c1451b613eb63918a9c9f5710f435b4fa98d0e1a0c2ac4fa78e462c427d2c00f0026253a7d1c50b037e0b740084fa190f220d27cfc4bb1e7d3e7639189409f37004c007801100353e6604e8b029f2f099413182ad05e53e5603384450ab13e4e06f869e9f230ab41784f8f9ec62b927c6c5950c1a156a7c5c20f06413e2610b86be828719440a14f8786b2076409b4bf997f219ea7c2c52d18713e0e06b831e9f03177c2de4f7f87560ea40334f7d8b9617240ad84b300cd339e64e88e90d56339a7bdc3a51ab93de61a18a4697331a9c5cc869c9eef1ecc3d88a9690531d0c41489f2971b1fec5c64f7580de29fa7b9c7fd17993dc66528aba9edf012c2494f6d850e00427b5c7f517993da63e383ef0f7d3d9e1c081b702cd3d962ec8e649ec71c8c5704f6187360e640334f5f8f8e3d761d383a500cd32d618e8cb506453d6e229863d15793d664ba8f57916a0f9a777c27f06f52e762d789991739016e02d8eee9deb016c77a4eeb80b63baa015c05b0055323602d8c8c979b016c5e6499b80b6266a4c6c05b131930b602d8c2c8023016c008400f80b6003a009c05b0025345e02d8d168c2b016c30a4c0980b630225e8c05b17a12ece02d8bb2969f016c5a7404b80b6012a026c05b0099019e02d80669eab0a941ca44e987020dec0db84e89ea71fd45ec4f5180b6181c30180669e9f062c682498b81b6262a0a0c83502822102389c05b00261c4a62ec05b0cc6199462e4f4d96f22cd4367876d06613d2e1138af49e931a8435284dd01bd0e8602d83a09317016c682832113160ac40c983bc9e8f016c1d383a506ea019c5a784b30b993a6602d80131d313d161e48ab517822a82265c4cb0add183602d860d0c22019a7a1cf4316221e9c5794f438f461eb45784f4195de1eb45874f3f8e3e1c6416b828c9e7b1fa438c4f3b85aa0a3279cc05b0c1232343e04f3780b61ff46044f3586b61dcc5468775150a1ce43bb8a7f1e6a29ec38187a110021ff479b8a8315162c6c2328a7c9e6b1dcc54684530e721b8c79a86cb06b61dcc5468739169225e479b87f69e072d244bc893712021ce43198f0318693cde40087fd150623645454f3586b61dcc54687650ed61bfc3d0880115063cce3198cea8d9f089c37586ce9df7114c5038c510ae1140628084270979210e00c84b7051d050e02d84b300ce18040aa85ca81772d0440880bb0286210a769c209163932ce0da8cb29d4b06fc71d4e7b83021a8a735c15b07013946141871a9c7706dc2e54d1f837e347a71bc1d90d4938c63918a86834b16f42db81a51cd5387e1ee83db141d38560dd80b29bb725d428f4dd787920c0419a48db91b619e26ccc23304c5362648389750fb1347e3268a0e9a370c0453b4d1383760f8a669c5d10b92061c0b24cd180c21892659c0b102c916c602d800f0b6120ce4198acf0bbe2ba2648c0fb01c604f2645c28506f531b662f85d10b92061c26e862498bf13e426a852698b7396c65c41e183be07840c48049027130ee16a871a90c30be429680f101860cec5b288a9115e2ea443089010a92174c61d4b5d96ba2d925fac05b0022004c0078956970310ac24b4a3b8092099a51bc2db00f7016c03d4a338ed6366250dc6e51ca1000e11f800280df1f2c0374001860e00023a9c2f914351d4602d818300cd187e3a880890ea5186e30d80630c3d04266d5810880071f2c0014a2f806a3242037c30700dd28ae3d48ea4935b1ea44d640018f960002511c7ab1bad287e39a8dda895312a477d46e78dce1e0a50dc33b18d924860488920942f26bc70a41998f52066224fc7b5093d284e20c8d8893ff142c4ff4a0b8d52317a503c6e31c6d06ae04a81aa843b1eb410e43e78f5e0f9a23fc77308fd)) (q (ReplayFast.packedGroup 6 0xe2c53c50979c8a3cf461d85c507c6344c84ac0b300fd35fe6bf8ab2a0ab2c0c58686e914e51cc664e8785153e29c43988b00a05341542bd84bf037640a282ac57b19661742816c42505213cee04381b71c7712fc2e84dbba05219aa3f2c78315aa31cc57142918ba2061c0db8164803b1b7c14887e51e7630ec71d843d1d4a110c222902d20aa414c0418f710dea037c3ab871b0506019c3c6801d0f2619ac6dd855aa0ab40b461d8b671efa020c141871b0daa1d5a816c7eb1efa3e7614187e90e3538ee3f28c3b1e760a4436f8e3b037e414c7ce86fd0872420a7cece3b037e1f9461d8f9d05221b7c83c87190a16004c6588f709c771f9461d86b51e760a4436f8f1f16ce172471d80830966319c6f74f9d8fd63e727ecc3a106453e7614887e51e762d9c78f83d912b13cee75287e518763cec1f54f71801e420a79dcea50fca0a443f58c3b0b96235c0b280611e761c6c3f483ea9ed3003c6f7c7830e25235e46b800e90ef41e443b844693933c7c35a86df0b9212cc633908290ef019479f47e585221ad48168def20aa21dc3df87c7074a0e9c1ce806709ae3f643f283e890ef0a446f783c30dbe21dc21e8fbd20e6058c3f590830dea1bfc835487785221ad46f79055205a0f0c21586df1ed21bd437f86fd009e41e47898f9d0f4a0fa45e0906b002641cc2e7864d0c4e19744e48877210240c48058ff112ee23b448c87950f26320c09c907120c23adc2f48f70a0d7253c4a08925200a249a7cecf13165e004c7ce8bf49ed30a4435a8def20aa40b436f8f6920d641cc82990592106004c21d85cf06f20dd40ad8ffd00ce0acc1779093a00e4082841c78312a541ce5b390590b9141ae36f8f69205a0fa27b4c3d91ed1415604482d5059e12fc78985cf01020dd40ad843b20d5414e00785031e253da61ef8f690f0631727b4c3df205a2d9c82c8b2f012d37be6f78f691bde40b435a829120e6420c21e8443088a41f41f58089010212fc84490550eee19ac2c99052a0ab1bd482a90918eee164c813508f961e423682b8784a1172b243738b04a1133dfc65b4dff958629bc57f8ae11bfe2952385cebf15360bec1c5870aa10741cc6f7902d0d6a0fac04484bf20fa1bd437f87770b9e1b5c1f69082a10f2c245818d0714e542163dd85e91a5923c619c88f0a10727ec8409041a106410453f508385f201bc54e900d1536286c52f504194ee2a1c53e8a5d20822a12840c421162141fe19286d70b9d41f636f8fec824b049412f4ef795363bdc52f507b8a52143272bce57151939861f98e60a0f3135c2128446a0ef1e0c83aca9f161e01bc54450738dbe1dcc7f6507195ea2bdc8278a6aa0df3dfc1914def9bde0f92836ca9f15120bec1b7506b8566019a834caa1162201bc5454f759eea2a52833cb0b15922b9c58284530a5a1aa439a8cdea0cb03440594dff88a637fa831cb0f160e2b145718b011d7e114c64d8a0a9bdf1fac6f7506195a62b2c55c8ad11df6292a82fcf9d12ad40b604384bf20594176809905b1c6201bc7d6505b800a2a8a6f7c5cb0b9206dc6f784bea0b312fc2128082a0ab41542e65057867a2a3282ac6d70ab5414e2ad86d71f79414658487431605402e5d18c210faa1d9c3d58ac320162bfa827c227113941365898ab2a09706fc1f550499db61f1a823c1851965411682287af0f562a72822caa30f662c2a821c1850f8d1b5e05786d693f727ec55087b316114106180852d143540fe05880ff0dae04f281ec06300ca0ef216cc6b505b10a461488ea500220b5403e86b503f140ee5638b0916062b9452c8efb81e23bea16cc2d920730a140fc503787be0f840084f799ef21e12802cebf1936341a3d2c7a5200940d60029007153d40ce4e787af154140c63ea87d30e723fd26a6cfcd17522fc48188ad51a9a295a818c2f91afe0c44557903101861ba453250318dd22902817ca9f1826291261dc2dd187540168028b10a05b06fc0db85cca057021c814c08907d51b5e0c181648523021c36b808905220faa813c6df0dfe00145488aa3152a2a6c54e8a9908a63c0c5055017950a29fc5418a8d14f63c0c8125013800a2a8262ccae7160a31645644291a0261b5c0448087002a2cc46de816500c2060c0c281810522405c245855a981f0bec60750178d6a1de43b990170e0940965428a7f150e281c53d501783f21f7c1298251081a0f8a809c6d70112021c00c86b5202612ac25c8503088e1bdc3809016a0471c8c5585021960e407e3918b0ca03b04e409d818901c5406e35486cca02f08ec80b501995a61aa45685017802a07e4148806102ca172a80ac72315ed3d2e7a58a6aa0271b5c0448087165e0faa808c7230a5a2b827f4cfe915cd403e5d987c6a01b2a542968a92a01730d4570500996222c244148b02a00f35ec3c250058f461eac5845003869e341273ece7d160d1e2e6bf878aa0031e0c5874fff8f062c027fec089010e0c8c0708b2107d11b5e04486d71b7a0de43ba86b51ff71bfc7ea4ff986aa0c727fbcb1115ca18cc57d4ff595ea18cc56f4ff388a62b8250fca1f15cd3fc65638b1115ca2c2457d8b031fdf3c0c5034fe995fa2b2456c8b050bd2335a50fcac91616287c5824fdb8f5620a27eac23b03f13f1e7f48ae68f4b1e8c3d28b0a8daf3f5404386b50dae36f4221844506f20dd40ad81f900ce) (q (ReplayFast.packedGroup 6 0x17ec16c8b6c87db1ddc235410f83be007426f85d307861b7c087842508463cf46bf86b5087210f436d8b4f0bfe0e943e08f79002614a43f183ed10120fd415983790ba2189c32e877f217e1be48038b0f0f562c1a3f1cee90fc6143236dc10f087a10e435a81df1e7a35fc2118425003a137c36f8f470c02019c7b486db20421dfc00b860100ce1b7c37c8f711ef2004c7fe90069f3b1b542864f7985aa0b3c1594f718742401a36dc64b0ba20de41ba82b3059e1df436d83e89ed3180400b86df07be0f6477480130ba20de41ba82b305ea096c3f4877b1fbe143408280e30d221a5c09a8f7920413d1e2e983c30c4a056c2e886271dd21e9485f4f3d884a1c7c61d8b1f06f217440df909c9dd30f7c33180128e170a0c38f425d8a1a004a087c1df003a1b7c12e86051ea21c2c08786f906ca3fb216cc1df003a137c04482d90102058c059857918c1043e00e825d0c0a3d442ab81df09be1b7c77483d507ae1ad42218fd90e0a424c6b6810f1ee13cee570863315ed3ba6385801d04ba3d442fd81df09be110c382877d1dd23cc61418f309dd32db41f48d7f837e3cea5b6c089010a0b643358c61010103fe07f857a8e17007412e86050bf6077c26f83df07b20f842218b6d0df214a43bd846b0e1641f26b5d02321552db612e84430ef21c12385c0970523198c3a68d6a84bb007443081df09be1b7c29586b5090a122437b870104ba2db4300806705220d9661d82830e361c7c25c875685230f0c38585ff07423bd4816832307e22014148836496db0fb45b68c3b16ea35fc25c8e1f968e1c7a6bfcc3b0efe15ec0dd85b096db0f0c385d007091b2c3c5838a71200a2c021f6c4df20523bd4312802b07e620221f2cee9169d097600e852b0e021ad40ef84df0dbe09741f286011f3a019a1f2c3df07b20bd424683e5169e3d1c14182b287cb0f841ef862502b6174425c8f68852304a4352425d9fda2d3c1d28b6c83bf007426f86b503be30ec12e829110c21c2c37a86ff0dfa319c02785fb0aae0f941f581bb03621ddc1f681351a9f00143f6ca9914be2a8c53b8a9115362a5452282270c66353a148c29113fe06fc009470b803a09740ef8c3b0e1617ec82587ec8e170074430825d03be30ec29584850dee2dd43854d139eea2b9a5bac5c10e32142c3ab48618aa22dd23f6c25d03be30ec35a801d0ba60f0c36f87ed0886155c2a886051ea20f9481583eb037606c41f690350df20bbc2348757100615ec38d8861055610341ac8fcd12ca1e0c6dd8b0c90c31e0c54447ed8a562dd424286f70e170fac0dd857b0efd09760ef801d091a1dcc12e448d8b821fb438c425d83be1ad400e84df0ba610ac36f877b0522097430085fb0bfe14ac5ba848d09121bdc380806718761c2c43081bb03620f741b0813b1afe344c82a4dbb953e336c5444d13a00e23d2430cc3b07860f8c08787f91c6e3cf425c8e1f1f36003c766886112b51c2e38583e31efe0fc418e470b83621f7c352425d803a077c148877b1876174c36f870b0886155c2a886051ea236ec3bc870504ba0f740878f3d09723dc212ec3c30dbe0f8c689909b036204d412e81369b7700740ef82910e163d442ab844309be1de438290a70fd2425a385c1df0d6a007426f86df0a561c043858c3b09be42941ee8d4d0c4a061c2e884b9001e283c64a87128dd30d04374470b8fbe40a479c86248523005c25d829083bf1ad400e84df0ba60f0c21581df037e42bc21c843d2172418c37a86ff20ba36ec32686010bfe004c03382d5059e0acc3858f7f07c936ee0df8dbaa0bb06fc32590b720b9237e53a8a8d11be296a82ec6ff0c4a06440c9905d064a0d441f25063a17242bc21c90bb21820f0c36f9062a18342e482290af0872077c00e86270ba60f0c36f864b217f1e0c85ecb0f158a2be471987d4a17742e400e81df0d6a137c36f86f90efa41dc0df83e520560fac7bf866b05aa0b3c15990b58c02019a6ffc7231bfd42be0ef81bf003a42d42fd90b9215e1ddc6dd50af803a42bc85a50b98fd6077a85ac1df037e007435a84df0a56319c37b87010fd642d485bcb4f07ca0fac6048bb307ea0b5415950b58dbe41dc816c77f0c9640a43124b7981023da20efc01d03be005c816470ba0d238ec2108f7518e623b46878ba316f225a481290b50e162a72831c78320c542d666d8e3091eb2a7c544838b11e91f9668787e491eb2b5454f8a7114ae2a24061834505f623d2858c96317461e0c3e98b0ea05306440c9832283bf1ad400e81df0bf6110c30385570aa242c485786f507ca40ac1f684692052409a859c6ff20b942c60ef8773003a42be302907ca15b2a540788a44a1572c245638ae5140e2c0a853cf7f1f7d427e84f905483bf1ad400e84df0dbe14ac5ba8c67091a1bdc38081df1fda17fc8538c0917660fcc854c31d20ed429e404802b214b1e2c55950a39efe0c721f8c3f107e61a92817c1f9010138ee5498ad900de29f20efc4df18ce1dec8518b4f0bfe182c6a681df1e760f8c36b80891c7535363fa8c0883bf3cec1e1842b03be0f8c04482d5059e12fc15985d1070a323409f8cb314f204d417c902f1a9a1d9c1b788b51f99428e26f8c671fd938de3fc8e36a1430c0450d509f8f761cc44b4509d8a16004a087c281021e004284dcab5151e1ea484c87bb0f0625947e68a88a133) (ReplayFast.packedGroup 6 0x22c81a80b10df235b400e86f720ba1114174857910061b540428b6d218d15e632885cb0daa2db2174ccb520ed02c604590350d6a0074058870510ee111414682e90af21ba440182590efe3ac42e585750ab606240338c5305de0d642024eb18dae2f9c5bd42599d82096420446e98af21ba485c85ca8dd31b5c772877e85d315e437482e90cd63ac42ba800f0ab60b5c0698ca300ce1c5c16882b285d315e42e58eb1001e05641744eb19cf64302374cff301be42e44028f3d0b2a1a722bcd0bb0efd02c6058828d89723ac2058c01d0d6a022c81a8701217e431440184411ef202c433585790dd2003c16b85c7016609f4033828d019606241b18ec084fb09f4864c2eb05651ba673d892712a61ba44924f79810e02147bc8757218f265420481b30b95431604590b91fe602c6045877f088242ec242848b0d6a172c2bd80b1007239ee7b68e7aa1870b5c04b4eaf89723aba858c6331529426e7bc86d685d3019c13e82e905653cf640285cb0d46060479e503581161b7c85f90350dee1be46b6905d088a3dfc83b505da0f2105484d5035a17e022c36f903510ee1114823905d0c4e3dfc47883850e0e1e0c4db8a35153e2b145868af916022c3c3d4851d0e720f2441090b112ee25d44bc872f0406320c45a89491112351c1b68763056e09da82ecf7f070a172c09f8185077e0aac38d87330f06430a823cff308d21dfc325857d208d21de83c844710ee1c6438f82d700c6005482e80870ead40d685f808b0916121481a877f0c96411a861ca9f161e3d6428f50c18102025a85fc6df1cbd411e2e590470af542ee0438f790cc2172a85cc64b0efd40d636f870108823dfc81a502f9fe619447bc85ca9ffb248c037892a9fe712e432685c89cf71c6c51b902f0ead397e3c18ab28117022c708cd4d1ac71de48524c6395fe2b0c6318ff308f133662e585cf0cc612fa647c36d0346053a4e3cadf18d2294a3f3cae118d22952340ca5514a6286c520429f853e1d8a129c37106de0afc13b42518f523842087ca95213a336a045c01d011619940878779010a021c35a842b0dbe397c2e584d7035a057c5b6807f0e661c5c3bd87db03f23f5410d825304a21c0420580df0d462c645628af916022b8c28e8453187e1b42087c665010e12fc2e4408b8dbe043c22284430116193c2e58fed1662037c12d8d6302ca1fe473d425b801e0564092cf6900cd022e0878443088a1ad400e907d16621de43bd8cd90e0a022c12d800f0e9e3da465182ed0e36019c2ad89c702b2049212dc6df003a1ad4087844320fa1dec66c87790e0a022c598810504b6172c3f38d1b2105096e36b81650ab606140c0825b0b59022e598880b1ac6003c3a78f6919461c6c3f786810ab6022c2e381258b5a323c09280b29ac73ff404b49c9830a358a12dc3590266096c201410f9392193c36f810f1fd942de1808c389d9f2b445658c351571272600e842b0dbe1dec3bc907d1662426c2208cd9021e1f743f385c71a361c6c5bc800f1ed20b2c03390a5139202cc7f580e70c4e1e0c57c8ae315aa3adc5a28e409393063c767428d81a241ba087cb31213611042e589c90fb6346c38d828d00ce3da4087428d80c20564040828ca15f36ac51450a596322aca84ecadd0bd22b2a4e4cb31003a1fbc3a7800f0022272266cccd90b91426e83c887705ae00425bcc66316f1397625f8e5d0cc61fba84bc0f3145d02b60568038a12717a457a5063869a0c8282ec1651eda142c2e64ca385ae12cc68d871b04fa328a16bc71905ae1c7a82ac9751041412e39c902d90422a6a815cb130f091c763a7871ca00b08c40fc4ffd8e9e3f7e68d80809f9b2b9456b8a8b110a29627bcc0850eae2db27b8c0850ead3da63a7827d0e353d1e108831c9e7b201435181ad03b53ba617684049cbb141425f4e45800a2a3a708c38b06e1346e7b6871a96db05540af8b6d00cd328e033828d01a602021bac5c906ea173a5b6ce4500fd270636b832291e30be468d47e39f7a0b041bac1b90dad0b661e48aa083bf2a845818e111611043e0078164803b10ac36f83c3003a137c0ef810f05b2005c21284231e7a35fc35a8439087a1bd437f87730c3e23c4030837500260fa460b8399178218943d2864d0ba214341bc850f05660b843bb87e3138224be39c873715fd1f8e3f18a8c86eb013c2e983c30dbe0f547bc838506ea0e841d285d1125e1e943c987770f2a189c3428105027640ec3dd896912c6320c5d190250faa1f8a478c04f002e174c1e18b4f00ce1e940ad8191031a18042e890810c4e1f544bb8d0f190641c484388f107aa004c32e81051cba418475b8f6291e325ec6408ca515491b6e1a8831e87db193428642d9821e077c00e84df05b21ad437a8c671ea21dcc1b242d9803a137c08781df0ba60f0c36f86b50dea1bfc37e8c670bf6155c3028f511afe3f643b987a505b20fa41cc83ed0eee171480b83810fc609fc818906b12ee25ec0598c9d19063204073907105f20cbc19c8a671946298a1f6c6df07861bd437f86050f2a1e347a883e9073217ec3d286fd0a52174c1f687771fe2405c36d86270b860e04153840d03861f8c818900b12ee246464190710cf61c8c63147e3960a2b245738b0b14ea1aa4229873505f223c236dc61f0a1a3184008906a85b3077c087801d09be1ad463387730aae)))) (q (q (ReplayFast.packedGroup 6 0x37422283a100ce0dec1be828304fe0584713403b8052007401d84df0a560e8437e837d02c640ba01dc01d005238044438f130522122c24384470d6a018c0328f1d054200ec37a86f90b4a16ac17b8d0105e61de4402905f02621a8c3268da6826304ac0988f8a85e735b4861403b80520074700829109160a8401d87930b490a862ba85c880770a4435a8029003a3804789803b0f3e168467b403b803a00a470082910916111c03186b500ca121c77285ab08d63c4c78e870506a60a84096803b05e6254c49686e7124d0bce680903d0c3e0fb40088231207100ee68a82d700760bcc12f4da7802208dc14286d505bd34060b086510b990a46014801d1c023c4c35a82910dea1bfc37e8c671782013c0318d010b9210543bb87951b4e2d4c67b4d0197823c4c44387731dca4164840892f1562419c68087231e89420e641889ca0cf25dc641872321550a46014801d1c02221c148908320f940e681c80109e3b0e5c5908f1c852300a4443801d1c023c4c36f82911fda416668a80832081411e8088d2ca0831c6416b8756852300a400e8e011e26221c817844709b61b7c3bd846b1fda0a4416b8d1500fe37ba81ec64f0b9140be35a870108820e847ec837b06fa1d4413f8ed112a5380626b83a10d6a0dec1be8fd902c61d44141827f20b1274e04489d281170dd42ad4029811600a4700878d18893eb61138a609c0300a404586fd0a56353e3c687be98c724bc28f8c5392ee2abc43bcd0b190641c46318a0b13e6320c823822708a6299a0edd06715b100a604586fd0dfe1bd435a8c530dbe21dc01485570bf6076c3bb83bc99930f3c4de4ca380de2a1452e8a43044e1ce419f88938792328428f43bda0b6344c0028a9114be2a6454d84531e06089c39c86d083b71e54190402990ee111404586fd0dfe1bd435a8c530dbe0ef40ed802919923ff42ad40298052166c2c088928053156c3bb802884fb329c52e4029851a426c2e5804f005219ac0d981bd1a9e0d7409d4029851a426c2e58627016a037c400902f0d4e075c0ec80670052003c651827d0e660e1483488f1139e344c7d687d112ee227c700806f06220ce452f4e0194f638045424fad960a29d45648a8d14b6089c020833901e2045a0edc3bd10ee111404586fd0dfe1bd435a8c530dbe076c7d681df16213eb655b8c9b1f593ff61ba8fbd097e021c36b4cc98dfa1bd484841db8eee076c2cd88938b26353a0edc28d0ab6426c2e580df009e1e343ca81db14f219ac0d981bd02761fb40378ab683b70a3481786a70312076c0678e7b1ffa253a1dec877088a022c35a83bd06a2428a1dec87701161bd462983bd173210544494b9985ae0a3466443bd8116314c35a86f50dfa21dc22283bd097e021c449cfbd0dae1e4c2ad43bd8972037c3c987770f1a1e542ad8eff063a037484d83bd1732172c15589d70e3521de04586fd0dea1ad46298c670a5621dc4fd86fd20f214ac37f86f50d6a1b7c81e88930dfa41e435a835106ea0c8281ec9fb0dfa1bfc37a86df207a4224449c7772082224a844c3750645411e561904f14c540ae2f48ab498a71dcc0454bbf8d4a2b42430d09d15c91a968498b02811b0c8c18e835701c1022e36f86b50116218404686050a56121437b87010d4a1e0c83a8b0f16021ce43028ad514e22a7c2ff8b4f0ba610ac01583b31012123411383c90602147c13e897716ea343c64e833501ce31cc2bd8ae28d4b0234234c6df1a9a397a046c08b09be1ad404686f70df214ac2ab85fb0d4a31542344731995a2a42352c779011911a654f800520de2aca0eec9cf0f750236352808b10c2137c00e842b0dbe31545808b0f0e7211a42958ac50c0e3d442fd8af90a3a0234401870516022c3c39c8b0d153e174c55982ef03ba0e14619408d95f22b140468ae288d32c045878739153e1ad436f870120ea2acc7bf83c90a3e25dc3988337063909666568ac683bb0964202835903ba314c0438bbf08d215ea47ac9cf1eb11a9604586a511ea110c3bd855709be174c2158c5515c62c04562845315f22c3436f87050a3a11e446a89651b76429c5594f599eb21eea7eecb0315ca2bec67a8ac69eb3426454748f589be174c35a842b0dbe18943bd8783161a2b545718c731a1e25a48148dba8d4b022c43084df0d6a10ac36f85fb0a56121424487010f0617ec586860100ce193c2e98ab30ff238dc35281d311ea3f747bf83231ed20a4400780e08163408c55a408b8116411c05887c7205631547ac844517662aca7accb0f160e41e454f83850b9e172409f86271eb231aa843c7ff1565411e04580b10f8e411c37c8c55153e2acc5e883ad0009420e36a8718a08f022c05887c7205621dc22287bf0f8e2ecc8238808a0bb1ebc81ace3f0fa140ae3808441191a2ecc758cab7151e326e0378a7883bf421c64d81de9b4b03c46ec4d079b4a341a449caa316162c1453a85790602089c3548eb111253f967ff8783160e2b1456a8ae30e861aa467d4f7995621d0c55740b1816241f279ed02b20413b9632585c887f30c841fc8322853b3dfc14e448d953e0f242464ec1961e380c53a4eb196923162715caa1153217a45494cb59fca2c3a374d08b161d15e67158ad885d3412c3e840b181161ad481a80b10dee1be46b6905d088a15e436f8d6d05d21b5468d90772112420a2bcc6df0d6a) (q (ReplayFast.packedGroup 6 0x100a1ffc3250302170431384df0dea1bf41ff89d70e321f9478e844687ff0c9437e86ff0dea06042e0862709be007436f85fb0c02193432886830d0a111c0339041002600640ed87a50c3e309c4bb8c831ad60bac204823905560b7a192c32507fe197c00e81810b8623d45a785751e6627242ff86270ba6411421c877d0dbe1e0c57c8ac5161e32945fb8c2687ff060447a85ff0fca15d431385d30dbe10e41ff87790f062be456a8ae31602335c56243ff8dbe397c192818111ea17fc4e9801d09be15d400c89e7052a1ad45a786df1766302415982ef07fe42a24f3c5c300b527261d28b6e91eb0c9483e47e5887a15d2192c575003206042e0862709be174c00e842b0dbe2c7c59d8eaf05ae1ccc7988f33002619940d983250fca3cfc03082ab054e189436f84390f822024201833711ea1e1458748f58f062a7c3d783c921791f9633286270ba60a0c5a790011fd61e8c3e887e512ed0c962ba81810b820b5c75780130cca06cc7988b1f0e662cec31385d3003a1b7c21b85571ea2181414182ab054e0aa4401840911ea0c9455b8337206627ac3c2897b15f23c3c56248f5956a273c47a896317461e0c3e88b0e8aeb06042e184df003a016c014423784fe0e0a0c0c237084a15d46a781810b910bde2cd8efe830315d43b98a37046e10941b08575003a3cf40428181084a1b7c35a86f50dfe10ec85982f703bf420481181de85ef0d447bf907e83033cf42128019002e10e421d808901be1bfc37a81810c3e173c4f3806105260bdc66c41818b9e20044f389c903021e7c3534f3d8c4e3cc421e8f1d1e67197433080129e6319343288012946f15d43b98a37046e109420a83610aea3cc404487770cd53cc63138425082a004c32e843d1e3b1bfc3ba90810f4a309c4bb897b19021b7c6419071085610e443b8db715a21a946524eef872e0d447774a37846e109420a864d00260d842ba85cf02b63b6c21e87730c96189c36f84390dea076c51b8da69ddf0dec16584049db71ad421d8d6d9ec235b403349c99392279a4e0cf7f13820c8c18e8155069e0382713cbf1061d270676d89c08aeb08dc21280170aea389c2e7841520913b967bc87d09cf72b5467d8ae28aeb08dc21285cf02b6389c21d85749c4f08dc212836120f90bce39182f29c030e646b64da798d62ac26b6c27b219135265548aa71a0331f45234cf38026336611c82de981b247433c49278a5a30d21bbc34114c10d8620a828d04770b5c0094237847600a411b892706c217242e59073181a12fc1bb8775056202247fd43618476353c1b04c8b99e61f42629caff16162b0c5708af7125e20a67818c1886c308ec3b980290476249c11b8e070b9e007401d836106ee10543d28627070a1b7c35a86f50dfe1bf43c681f91faa1ddc3ca821b01120b3433588291916314c7b0840b088a07648308cb18e4632be570875314a9322e3d2900890532a345428829150d314e3d29081184e28de8338ab0924f08dc11d8029003a1f1c49390731dde3032493ce071e261054493866320be322c00849279c0e1054313836106f609fc14280110cba19343ba878d0f4a10ac36f86ff0dfa0bc48408795125e101462987d086c3381c789905e846f08ec0148361124e2d9c2e485cb1efa05841bb82b10ee612e40148a37046e39ea51bc4b9010232c438d49278476353c1b0801d005208ec01d86fd195e41e426b85c707063d8414187931822063c4c64361805200741b08d5d1ef90d8611d8773003a00a411d86f519b22e6211dc92704760d8401d8029003a1b7c35a828d146e32bc26b8b79995e171c098838305060a24033818f1a022de48294d0192a624ae69a892a946f28dc67bd04119b3171c1be4caf8b9e0ddc38f4b79837a02ca51bc665195e28dc5bc4caf8cca058c7429052946f280c58e8010924f00a411d8f7d050600741bd823b0052172425c85cb02c23df4141871b146e1ad45b383990d0e2562374c23105bd16962968a22847700a42d2836100760074493823b1fc21f1c1d290b9181908ee35a86df04761c044028c0d0c4e381c2e7841502b6019c2228caf207219747f286e8995f08c43bf865d00f530362e485cb09ae056c03348058dbe09fc402837a84771ad436f8705088208ec70385cf02b6019c13f837b07321e2c810423b8b92172c25f815b0112019c11d8686924f00a42d2803b003a1b7c49385c90fba1efc7f6492799b2056c36f84d700ce09fc1bd83a5100b0e6479e45a5805241cc7038f1312a600ec495833d18e915d6599806686c30d8401485750daa280a2bac36100523b2c37c8d6d0076007436f85a50aea135c2e3837d07060aac033839b031e025c0de90948aeb3c4c2ba45a586c200a47988f7c846f40e411b801086c300a401d86b50df20d847de844502c2058c0ad80670db21694343c27f03f1169604185a486c31bdc37c804f00521ad401d844720f2018c78985cf0b92038c31387790efa1b6483e87bf0f8e3f8434387ff0d1e0e141bb8361027a07e4494895b12561d4c00d45a58dbe1b6481c8575a00e254a2aad0ab195e3f32243ca7507db0be450d435395863ccc57b42f39fba3034855413185160e0a01dc029003a00ec09884df0aae3d44148c3a11a923f62098c029007604c42aa829085430e5c80142918d6a11147ec4131803a00a401d855b01aa) (ReplayFast.packedGroup 6 0x29f2494c9591f7624a22bac0dd0ae9244e40b8912938322dc4bb836d1b8e1f4a495c38b05f60db2414c6ad1a791fb61a08a5e8f3f0e2c619478ba06a1e8c55a4713925e1f4a244cf510b950e9e008828e8303007424481810d7e1a442578b4f0f8e0e9c03384b31e264162257c2b106ca28dc3e343e587ca1efa0c0c181161e122400e86df0d7e1a548464181925e122400e86df0d7e1c4c5808b070d520604380820904262b145a787bf1fc21f1c1d38067095e254c5b38fa90c4e192c73d41818e26122400e86bf0d2a187c38289610f163f845a782b1041a1f0478c88090302254a3c5c5ff210e1efa389c489003a1afc34a86df0e2608241098b4f0f7e3f843e383a700ce12bc49590b916cd12be2aa84af0d16217a389c489003a1afc34a86df0e0a1c4c1068b4f0f7e3f843ff878a8e271afc34a89610c3e086415887c70f823c642ff88091da206064b0821905623c6422e818107ae0f5400946bb810e0fa234bcba320163fd475f8f3a8d2b221c10b8b4e830308641568961030205846794489803a1b7c83e869718aa122475790410966171c35d869507420df235dcc3b037e12d234bcd1505160b6c25984b90e360834033875702b630ec09844898d2212244a946959d5e410425d85c109662de467b448982c614a45b385d106ca30ec25984b900ce12240074691897610a438c850920810b6e68a828b03f212e438d82db0ead15d67a8855e8aab172c2e4815b095e019a2a8c2130d7d14a60b18b6717920df42e88f51074a064c26c8624891f0e94247445d88ba020a247c6a3091e1a820c0c96103020862286c34f1f7512260dd8488896b003c3894489832202ca1e0cc3b0d750e962fe90b485eb0e443dd42958ab2157c06d85ac84bb2f247a84239896a004a0efc06519a1076e1be838105aa0a3a0d6c2b107810606158837e826b2c045058b06803b00ec37a801d0ef200ea014c01302c2174200ec181003a18142ff803b026a00a40ed84250ba2005c26f86df0d6a1be483b802b1382202209ac181003a2d3c1d286050bfe182c01d81db09be1bdc3e0852920f2111c40485d108463b6c0b08f9d002500760c0801d026a3d4421e802913ce060409a803b087a00a47a886b503b6174438581630db21a1c82f413580761bdc0c084df0dbe111c7f686d5163d00ee12e87730302077c2ff803b047200a421c81db04ba182c21285d119661ddc26f8f370dfe005c0b2808505ea00640d68087169e1ad42159041052a0acc64680e320b6013c36f8793026a318c3f641df84ba1dcc0c084df03b600ec11c8029084a10e412e86ff002e007436f85d1030e05940338625010e06b482081df10023d243cf8407055e102a234c7930f1a3d2212ec48908d20972244c18109be1ad411c80290032109421c825d169e005c30581db0ba205940438085217e2ecc382904105de3b62155c3c9156d097611c8029084a005c01d81db0302137c00e86df0ba2061c0b280670c4a06b412e8fed16760aac15390bf0ff21022235ca6715be2b84113901a84bb08e4014842503b6174400b8181030e059404386df20823fb211cc2390ee6060400e846b169e3dec00e818108d62d3c5e485c5047209742358489090a06045a783a503b6137c00e8b6106f6143413d855084bb11ac0c08b4f047217fc01d81db09be007483c84470a52108c2e88161074a2d8412e837a88d700ec0c084df003a1b7c7f6846b0d2a1892235c601146e019a11cc6b50076076c0c084df003a10ac23586ff0dfa319c83c8017084617440c3816100ce1c2c4028239074a33c211cc187002e038c30f8067009e1b7c31287771f8a08e47b08d6d0026143428786910d2e04d42ba82e10aaa20a43b1892f084120a64a38d0b1bfd20161d0808c8473187c00c8239002e038c402850d002609ec16f82af06f5201602786910d2e04d4811855488d71ad401d81db0302137c00e846b169e182c2ff83a50f8220246b68829090a122451b861f100a154621c86df18c21542414d079088e14a438584230c3e17442868161002511ae0c084df003a11ac033869582b6016a235c1db030200742358485091228dc30f8695100b279c2864695803a06042358439146e018435a81db09be1b7c6308feb204635b42a8cdef02c208dc03f446b803a06040ed803b09be01843129079088e1c14385861f17920584058842300c2137c7b08edb05de004c28686950d2e1022179c22714c900ee179877300750bce01d81810bf618147a8860703b6137c2e9801d0dbe1ad437e843d0a5200a451b861f0f4a2f240b185c502c21ddc2358ff105e614340408d6d04f640e41bd821b070a2abc3dd896921062ac2179c61f08d614347d2801101322dc47cd892f125a25043548828807706042fd86051ea215440ed801d08561b7c221843d005200ec51b88051792058c4a089eb05e528de4f3870a84bb09ec12e49eb807a00e42bd49e78b8a2f22192c2ab0e3d076e0ed8777064923d67b0837e83b70c943b981da90ef301c63947e595862bdc57f8cd715a50ffe5488a991526335c54d41db83020ffc2ff89d30c0a0c94313842b0dbe1bd437f86fd16ea076c49787e5208a1f444bb8c831e6e318c77b47e583020ffc30283250dea189c37e86df0bfe274c5ba81db0dfe10ac60b8aaf10ee25dc6138c6b0eca314a2bac4090f36))) (q (ReplayFast.packedGroup 6 0x17ec2c9855889f3048c3b984f89fbb083c35f44f989f21ddc09144f98316048c37e803b1fba13e47f84fdd8316048c37e803b0dbe27ec27cc6fd0f1a1e4c7c483a50b92135634e84f909aa037a4fdc9fb21021c8c629cc5315c21dac1a9418b82461ddc0c54f8b952a403452f8a4508a6089c6218e9798a21b420c5c1230dfe1bf4027803b0f2a1e4c3488f890d7e083c79f84b909663a5c03380850102062c068815916a6040c0594e978eae3cea339cc83180a2b3c56586330ce5388e25985fd0b9136560b580668667310c078833f0666240a6b8c90111d5308e2298c2296db388c53349b18bf6164c00e855892270f2454947db9906306455245a9855a0ac4204425786722a22091cc5502462c1c12b901e891f03c4159c33f0661095e62a8f8b0269049e10982b28247315409a8f8b18aa00ec09a81231e3e2cc42e585c90966049c3a784b502be05548004127826a048c2e484b30b962cc478f8c5516d9048e85f8c55161a00ec54f81350dbe174c091874f024e1c14538877b04ae1fe424786bf151207ec2a8c3391931095e54f8b0d0e9a1d3c25a83dd14e2095c56a87330ba631b40ef8feb1c9e11bc2d481d10aa20d3c3ed840a8aa32b8c54f87a9160228d44fc89b7151236ec17d89691a1e320c71e8c7316b6319411086ab0e5e134459c42578ba63d4435f81fb05620ab410b8a8919320cdc1a2840303a2295a093c13518aa048c3a6874f096a065c39985d3153e2c343d4803b160227e44db87cb0dbe16bc3808551158a2b547ee8ae30a5a114c6818a891b76049c17d896912c6144c28e8d0f11d202fc3248b5b0d5a1aac48941278a5a2a7c3d48a3513f226dc5448dbb05f625a44b58d0f11d225246328cef16b61ab4355829f1671048e85f803b18aa04d436f8fc91f76095c3828fdd1f5226c425a899507ba03ec3fc8c6d0c4a3fac0c9818d030e11bc20181c10b52048c093849293632b8c7dd8ad51f92174c15a83db0fde1fe457c8c6d0c4a3fac0c9819108de16a44d8834f063d26c654f83010a5a29c458687a9160228d44fc89b7151236ec1c5833912d2365484f8c0511d202f41e38e9684af315401d8fbb15aa3f242e990bf161a2c0409a8701158a1dec571852d08a635c412b84b507ba03ec3fc86251a0606340c38dbb038225a407389b084af00ec7dd813507b61fbc3fc8256a003254c800806696db2db412d84b4a0130f6c1ee84b49c7b38f45715001841a1afa5f2cbe50f8d0ede3e386bf05620eda0c2c7c70b960ac40c28066891f1afc1a582170e3e12cc2474ffb874a172a7f6c72d166d050e1d281430b913dbe35584328b5316a47b74feb9e3e077c6b64bf79cea2fdc2e54d73821e29fa2a8c5511ae53a5e35586ad102228bc74b856a9fcb17242e584b304b7346c12d808084af1c14176803b1f9218940c6819304ae100a7eec77b02693eee7a886bf05521c6a7d4c74d1ae13e7e17784029f3b2b5c5728c3715153e2e6a68ab29ef30f84294807e8aeb0f642ba4f458d522ac279ec4d90ba124ae3d4892a9e771c6c1a586be9e7314e431a8b269bff28b46ff8a189e672d3c443425d8b86097278ec35908153c6650180808daf172c36b855e9e233944678436189760d822bac3df07c2025a030c0610ae903ee1ee86650fdd00e607d80389b1f0424720475d8e7a1d746c78b229e1f14b46e74ef78ffe371276dcc5f0a4e13fc38c42d385063c620fbc2d303ee08f26e7c7af1b9e36763d78d9c9db33d7430487be901320243df4ed1a1622ab2760c5270925243e79c87be8bef016448785f69d330a2c0fc418b8312062c18f4e898bfa149434e42d585aa0df273dc0b518c90cce45883329cd709ec1bd4b7180262dc272fcf6107aa102270acab11a871eac6a14dff812a023c5108453090137be2298d309b8f3d846594d739ea212242e484b30ea2157a6b6c0191f3d08161028281056535ae1ac81d90819353e2598d149a7b14a470a800e99f339ac0334cf785f223a2679cf1112ed33c67a88f7c99b3003c74c4c8d991a1f1a362c6c50ad533461d08cb386fa0dec0ad8cb2891f019c0eb848e99670a0c0334c63969e3df20a8c865101e05447444c09872633e2603c0e70af5158e2f9817f0f75106e2798563083611625fbc55f0b3209b251bc4b3201d04d609a8c55161d123606a855e83032fdc2464135946e00ec0c081350d7e3154603820904263cfc5a784b3201e2aca603ca9f15662f4400283ad09192fde158820f191a22562598f3e891b085c0a3cb4f0f8d04d64978181208a28dc01d86df18aa2c0454f848d160e0f2411f87010d52147c562897712ea25e464188b5129204d43668d470e4a11342288d03045a2a7c51a89f9136e2a245598c090ffe2be428e8763053e0b9c44a8897107a203c5a08147071241b25bcc34314852dbe32885ca946f28dc01d86df16de340c8474b6f946e3b025b0c5f30be220c251bcc5516021ce40c08a9f206600ec36f83c90a3e25dc4ba8c8312ca22d46a38a371a062a7c5868a35136e40845448dbb0e5e1c1c607892b09a605cc134871b0e3e20e425c88910eae0ad413b4a3798aa2c0439c86df03022a7c28f8977193a0f242468a7100de2acc1138a891ae60cdc19f8a5700761afc51b8217041e12e479f4a378d7e410410b84b31f75282e35586ca93d70cf453d49e7867a) (q (ReplayFast.packedGroup 6 0x41c2427c31d063e085c6298ffa8567048c0c5877305662c0c56b8afb15ca2c447fb901b0a5a40cc3e88ceb12ee2b1c6878c05190601e456b852d15f615ac22a844913fa26ec1838c6901e629642d18bbb18da29cc24886e5044210ac4078c730a96213c2f580c68567048c0c5877318960acc56f886115ce006e39c89e51442268c54a8c330a3e0e341c7897719061c8c570872d17761ae441a8a67042e1b9465382211ada1aac00d809f10290ace1598123031620944948e19153124a61598123031620944948e1915e924a609188e503160d443b9882505662d74083852d139e312c39c851f12ee25d44bd8d0f180a320c4b28c810e5e2e844d589ed14520c0475188e915ee1aac3568c4f1fd624a44aa85f30be2027c59b4c4f82462afc5dd86e308a63d2c36848258ee62b644128aca8a7314e46274c4b841e1ae25d0c72f0bd218cc5ea81991b1d2d7629689cf16ba2a6c54c8a450c661ce469d87d096bb14b45ae8af51fea271c5c48b5496bb273c39c851f060225dc6028c9d0a5a23a470c8a51079203c42b789a18d920cd2412ca9315a2267c50e89e1159e2d5439c897712ea3274641896504062eec53282f30dca329c1108dd70d562682339c7390dc619ca159c12311ca062c1a88773139e2c145518afd0af22b642f484210566296c4128feb20fe24a60ee8385063e0c7435b80cd042e083c2208928904b0c0456c8afd0bd228f450089bf160a3fa456486310c6a147437184531b150ace1808a3d140226fc07885f711522eec53a8227056517de2f48ba912ca241c63282030d561ab405c880e899f0bec2968cdb1e4225a481888d91d86343c47489ab13da28a47508b5b0d561ab440843f587ea099223bcbbf14a60e264128cda8317239409185af11e2062c33789a908ee2a844dd8a3915ae2b945458a59067603c43b98b1105b2376446b88a9070e0e245d48c371f9a133c2fb4477824626a4478847715be2b2c54a8a7f149a0e2c061833b0622226c5d18773211111de09189a9100223c42d78773139e244c2968b5d1326284454d89d5154629dc5228739067603c40a88a910b3a1e841ad8a5f0dca089c78b88a9115a22bc64e8ba912ca2d244808977186e1cbc6048d2718d21f4c2f88cc882a303c419d87390a5a1b8c675845308ee396c3228c4307220e4c35586ad11f6240c0a88ba919de20c25aec1231352244c2968b5d150a2a3452190491cb23cd428f859d12ee29ec6028cbe96bb048c4d48913139e23c42d78b5d071614b41e488d714a628144c3904a96bb26a45b98c4a9227273c5688ad914fa244c52587391742327c3e948d781860cec5ae418b91e223940c58aa1160626ec4fe8a3915ae2bec5728a8b0a5a1dcc5888ff72036404c81e8b55144640cc16c8ceb06b61ab44bb8da316122b1c64e8c050ba62e8403c856b14b2039c07a80f3145e168c0248b2b056a40740e888d68317048c3b9818b15262a6454a8e191545062e3b9818b15be218453f8ae70e721e7a0c5c7730246062c5688af51c322c120c5c773139e048c2d78fc7031614b470c89ab14522a0c825c73907921f4c4ba88b512ee0e2c61985f30be241a270cc52d0bd218cc790904b11b1062e5678a7d07162d5439c818b12ea174c45a8e1907cd3f1e57e8ad9151a17a466d89691a1e2dcc7e34c4b95b22a346258a5aa1172a743198a22a0e3421c2e448e591ca2ad2836c5a121152396547812320e241b43b989cf0cde2abc5538997142a27645548ab71c7e14b4180851f12ee25e464e8c8311d2252435586ad1776298437282271bae1b4407a80f308a6115c51788111e420b8c47285f1008a1d8a6f8c0c31a1e227c4428df1062d41b63b98a8f139e16bc84c8aaf154e265c50a8aa9156e38fc29683c90a3e41b461950698e5e41a2845c35f0f4141c68388ab4a11338845735087a0f21ada6c5d083123a25a433f81990e5e072c3968d8aa10714b46878c05190623a4632856f0d561ab40508b6b10221b4439e8b22a0ff25a468789e2a0fb1ae435b907920ef0b5c839c34b0e3d41c6547877302462a9c55685e915522adc2968f2116a934466888f589e8b3d1447449a9900216844d44c4b86020e2c19d8c4aa0db25dc4ba872d0e5e17cc45a9069903620e44358891193a0c041f388e906da1abc387822d1bad419e224850f0921414e19d8a46a07b2c445728ff71e1d40be6da87d09f1736744ba4ed18562019a629c0af030603820c5cad7152630cc56c412382461dcc091818b1d06062c091890f9e6e1bfc722878d121d1f6e497904518a61aa43ed89771b4e147c7684eb1800a2a6a717ce2f0a8d2db679b8aae8f331fec48743bd8f5e14b4611418b82461dcc1de818b150a0ef45828a9b02461bfc037418b877a2c0c0c5809c877b048c3b983bc89f32db45318a67207a29ba1dec1230eee048c37f86fd007613e436f879920020ef23ccc1230dfe13e483484f902461bfc37e804f205e1e647a48eb08f3323c436f90491f1638ec3cc8d129f172a8c54887391f1541264788a7719462a327a4c8010b4207641ae8f49010e2d4a81ec6a91cb51e661c5806f11be2b2453a879914b5396e72d8c18a05f416c0028d13153238ac31983fe9eaf04fc7ab501b8e722c427b8c0871ee13e767ce8a588fb7320c3ed846a9d8300f40418ec0a01724bc39a8b0aa003) (ReplayFast.packedGroup 6 0x289a23bc1a9021e193c313847715462a3c79b8e45201a1ce43e88cf712ed11de0878e8308ed14de29688eb1202249c552447785f606a4087864f0c4e0c1c23b85110a6e2b94588852d0f5e241c4ba901b05b21f62344c0f1149114de3d483070ca21934327862708ee144429b86fd12221bfc68945378f52200431389a90a6e0d6c3d086890b3a01344888f9b05da102c03e826492230bec2968c3908a63ff456445378f520e2c17d830700de15e45ee88de8a232b5c5658e3b0dfe26a44894477954e11dc55444cf88fe1e8223bc52d0a6d043e0d48511021e2db40878adf15a22bd454d876b0c4e0c1c3528b030ee63ac423b89df19b619244b48ac11a1e301475b84730ad5043e3b687650c4e1dcc64f8f37021e275454a899315262a645518e2b1b46333a087c7730eca189c2678ae715ca1ce4660810e899f1d943b58773193e0c1c00289110d5a1aac3b68627099e192437f8d211f8e34446d94d218ed61d946d68b109a230c1c70c8fc6899f0c1c00286ff099e2bf45ae8afa899f0c1c00286ff099e26ec4fe8b112036296467587d112ee368c6878c050bce3f344d2843301d6367a267c3071f8e17a439c84ce9223189c5658ad90e721f444bb8c0512223b3a657cb09071632ba64fca8f0ee6274c354830713ae001464f8ae10dfe1ae465fc34b0e35327e3b98307000a1d943b586a9193e32fc32486ff20fa0d4c5854cbf860e001455b86ff197d327e5538627156a2ab43b58765060e17a47ac8d1113be25a4012884b9a1e3014519856a8a2314445578adf15a22a6c57a884b125b3cdc58145118352189c18385110ee624b454a8ae70f5e1ce43e8897512ca35cc79b8ae4925b1dcc313892d193e3cdc1ffca9915461ce42968aa11c5623641ff86fd1e41327e49687730c4e3cdc2968c9f10963ff457e4c9fa03640f2496c7730c4e0c1c5498ad90f5e1ce43e889770ce62ae471d89118c923cdc183891315ad235e61b8a5a909714b46a5475398d2296a1c4c00f00260e22288ca8f154e1dcc28845378a6e2ada324c5a300921c0c27e866b037a06cc59545379f164172288cab70e72327a27bc00f0026004449643898022256a14dc53708aa30e20d4c18502462c042888d2705362a7c2d786a917a22c3458386ad0d561d945718ad50a5a28d44db81a920962c3a0d4ca9f0cde2b8c56a852d13f226dc18385af0f961fe41c4810703b2212c4b48d0b180a320c3a986a10d46167c2878ac508a61b8c493856f090206a40798815101e24444158649008613dc69047538ff20e947d490090b521ae21c4c38b05f62b8c56a852d146a26dc52b8c85071203c43a988d7113617c42f983c518421cbc7264b398ba60e942a48b5b052e2ce214dcd270a223bdc0c28d270a222a7c17d8ae315aa14b45808b0d0f52230c3b888e912c6226c45c90211d860a6c5874ec3953e0bec29687a91186226c4b1838b060e32144258a5693830bbc1098a3a909707643fc8dbb0ba63ea435086a30b3e388c06f429b92ee2a7c1c587a905f627e451a89b7060e16bc6dd8c091d8627042f88a271d420f34151829b10ce212a59ec44100cd14460c28ad5153e2c045718123060e16bc80986a9160e349c2648d4d0d7241f400286b70882084c5a7900e89932be44fc8a35136e2c342f4838b0d5a1aac3b2852d0f7625a44b1896d1a1e30144598c811d6e409c5ad880f102a204443688c510d22cf42648a33086615bc28886af005a303a809c18515aa2a7c8098d26a04f03142f58548a0272be4571852d1602402e6a58b0d1a9a2c3c65a8ffd8e72373a7c0c6f51ff93bc63978ef09b231eb46c848d785f2235a3f1c6050fc53b9e372904e9cd314bc7c04c2d988a30b260dcc1b0c2a1efa6d5cdab1cd1394e6d58ee68177394c05d49c18f5e27027fec6fd204d3bc63d48ef09a7b058c69e4a33806a28ca760c0271d813c163218f04983b115c60e41b5836a40fa3f1c7e31dbd3d361138f4c80070c1c00142298d5a08a2777c3d51ddd0a4603282909ff7155c7fe4f818f4e3e02637c5d518dd37766168ddc9e331d3c78c4f0f8d86402a128c2fb04a1303e3d48c0e9dbf18142ac48438112210a722c7cb2065362e2128ede9a970bec2f487a91bd2336a51dc35914752cf62968b3d0cee19fc31a81ca9a7713442194d27830a2aca114c73d04521b32664c73b16451f6e58987868317028c129418583163a0c3ed8185024641f20c2c7db0316048c4aa877303163cdc0918184997f3cdc5478e3f0d6e10ac79b8aa70a3e25dc5548d0f180a32fc4428a46830b06147224c9f955a2aa43198f0e92ab060435c49299e6e2ada0c2c6b70d7211041098b4f03091f6e3bb818b12521ff455781230316327c4aa8cc90246062c3b989290ffa1fec64f8ab712aa349c10a884f0fb5349e2e490790d81332668e8c8c993f062c49487fb0ffa1dcc4788ab7193e24a40c587fd155e24a40c587fd155224a40c587fd0ee62adc497851f12ee23c455390450a5a3d1265fca83148603c44d24c9f95362a6454a900d211525564aa818b169e048c627c2170d7125563b9892903162d3c3fd87fd02462a3c6b280049253062c3df818b024618244cd48e59a962b2a0c5c7770315213e37186e514c50ace625821504ce098c176823c8317048c472818b06a20acc40089a90f4216744278f7f0bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2478c84bb0e4114463e88733140511de25d828b00fd0ffe2ce851086a7098440081850c9e189c5428a7f14fa2a343d78e590fa225dc602892714f6167437e891313524122130ca8f14f21e645578261030a0d4c5538aa90c9e2ad4155862720ba25d445a896512ee301464e876d14561ab4355899713b228541ff80f3101e205477885f10be620d21ffc76b0ae61b246eb4261830a189c1a98aa704c22aa21a9c1850c9e2ada166c6ff177502ee3d487af1621006e0d4801b15aa2b8c5808a9f15122be429680bb161e04d465a87af06a61aa458382cd161a17a41de8f2111f61b143e84353803602ec5878a9f196a2b8c56a82618a5a06663d784768177098400d81a915122b8c54f8d4d160206643548b070d5a1aac3b68b0d15aa14b457c89f9146a26dc05d86270c6a048c5dd8a710dca089c1a983bd115223ec19a856f189626dc51a8a9f078a28bc04f8feb12a50ef65d489e286a718d431885e90f5215a40799083101e25a410140bb8bd227e451a89b719ae2b1405d8be114e102ee3b683530d5a1aac2f487a9044e0ef44818c0511622474684872f0cee04243968515066a02ec01643bd8bd2335c35686ab0a5a15b4079880f118a080c4b48d0f1a763ada1a9c7a90a5a0ef20cccad515f22a7c6a68b0d0bd21ea42968b0113f228d44db8301120e230c71788fb123624c447689630856152405a87bb0e5e066439683850d6e2d047df86df14e22e2c3ae8ca685b3085462581dc859b06044aa803b0d7d098600d8ab283bb099c13182cd0479006e0d481850c4e098479b82d906a2006c5688adf0d4a2c0c3b98b0503662ea44b28c6503ba02d41c2831e836725d4816401b84c206a416c835100363cdc3b58765030a189c354877313a60d4c5728b111612275c80d8d210fa21bf44bb8d5f180a27fc7bf866b037e06cc201899518d2192452c43538352098400d82d90ee61aa43b5876507fe2a54549835315310ffe3b9818513ae274c354876b0eca0ffc5708eaf20823cec58f871b09660d2c63343ff87fe06144eb83510c4e0d4c57e8af7104225dc6028927157e1bf45ae8d5f1efe0c7410b850c86a706144eb89d30c4e17dc7f483531c3200ec79d45f793ae274c1a886fd1c322c2c5dd899513fe357c3358f7f037e06cc20143ff8ce62b2a16cc01b1e6e1dac0c28627150a29fc53e8a83151617a466b8a7b0dfa3c843b98a8d1cb2236200dc1850c4e006c5688adf153614b479b8b030f521dcc5828a9b1b6a40b200dc1850c4e17dc79b877300362a541ff8a9280373cdc3b981850c4e006c5728ad715f626ec51c8b1120360b6429687af0fa2308c60e8977158e3014641807918d215ac07a80f314b2115459386490d9a1b94539401b8ee606144eb8f3713a6189c3d4882514422b9c4d189e51596218439c8c33060220841c6838f0e5a1c8c4bb883115c223a470d8f3b03c6007400d48258ee606144eb8f3713a6189c33988250dbe1bf401d8f3b13f5209629687a9104a1ce481748258a5a1ea457e85e906022dcc7174673959e2b644128b550dfa25dc3398ab88bef06143138a7714fe2a0c3b98a8d0f5e1ce43e8897712ea25ec4b28c811e6e30146878a7d15162e842f488da84c32abc54782610d521db43b58765030a189c0d4877314f217dc487895516163b947a289768bef1dac3b28aa715520aac5568ab7156a308c70c86fd15490ef663485f711f509865578261151d0ee64bb8c051349098613081a9030a2a9c3b98a790772189c4878955208a2adc81a897719062ac47738a6084c306a4553877314f20ee41aa818513a6243c10a8c4b047a098476e831c87731dcc0c28627100e29e41dc83bd06ae14de2d185118dfa1e82264c453154911de6da8820877b0aac23b8ae515f62c441de8ac688ef1ea455483010a6d0ee655a87a9148e2aa429683011c1106a62d781a9021e2b5457189b7146a2c0454f852d08ee193c58787af07722f448258b0c88ef043c54f8b0115c62b540d485af08ee1aa458383b90a22274c2648eaf20822dd451b451195f214b454f89b70c4e0c1c6a68b0d0bd236ec4ef884b12d111de0878af9153e2b54571852d1602402c1dccab3021f06a4313810f0c9e11dc3b2876d07722a5454d8a9315462a3c40087390fa225dc64e8c05124e2a442ce86fd122626a43d08a5f148a0cdc62043b98c9e1934328862707723cdc2888b051606237c037872315fe410483c86ff0d6d237e4968b048a233cdc18386a90a22237c496806f0dfe26a46579087208124b6400859d00de244e1ad87030f41237e1838f370a221ab435586a910021dac5738a01137e28f45888fa516160e2c3458ac9124e23ec5d48bf119de2ce4400868b0eda0c1c16b8361096641e463386b703f61bfc5d7804f11be0cdc488c1d90b422d4a345c59d0dfa133a1dcce83155e189c327876b0eca193435483b9156e01bc37f86b720f241045708ceb15851a0e5c489268773189c3278aa7060e0ee43b6864d0b3a2adc82e806f12ee1c0c44f89110d1e1a0c3458ab507161adc35c844117be10e40fd82130412126418a8067004e02d40ac819492231c0c2ce87a118560cdc5548ab5071637c452344778352043c327862708ee2abc4968ad115be14b454d838b160a1ebc17d88c312c636744ba8a2d135e27c46e781dd18121cbc3ea84d30e7e) (ReplayFast.packedGroup 6 0x4162487c84b074a0a0c1b2870b0b8a23d20d8c01f117e06c448780b0900b085c402490f921e212c00f8529196633444b889590262056c0d68c6692e312ec78f870b074924b65728ad7158e14b43718e5a88d311a4487cc3b07d111a60988cd117922d5a0d8c01f010e05842e585d10bfa016c83c81b108d21ada46fc16116dd00a601481610a5204c403f4029810a021c01448db842e0c8a45fc7fb07c9007e3bb801e909f26cc4fa8a3116851e2e54582f915162964324c33b19510b5616a838086ab126424b84db0a4d0b6637f835505b1115e4278a6d0de22b02072c18f01c9115617c8a7887eb38545574309844e3f6a0a3c7b70f46330c3c5410985620f0200fc773003e051c3c0810900350bce65087d283b731343dd41099e6e2b947b1884b1b8e0f5c1ea8f9b09723abc70f407985f2368a00fc773028e007c1a8878100360e5c18f8bc1042e3cdc03c8d37028e3cdc3c0801b003e2f0c5e0820f042e0d441cb831f00f2076c0b181090f4a02d480a85e918ca23b45d184210c66309a084c7a516062b5c4dd8b111fee28e45848a7312ae14b460e81090dca103c5b58fda80f302d41cb884b1966019c3a883c307ae0f540c8807917ea3e945b883890f4617a431987d516b2319203cc4b90b9d007e3b9801f028e3cdc3c0801b1f3201e401f8acf15a6299456c86e50c660bcc7ed4079828e3cdc00f8079028e3cdc80a8afa821322fc6a140798f4a4204296892f0c661f444bb89751a1e30144b28be31b7201e42f490851c6231941848da280f318cc2968a8b16120be4511401f8ee61e0400d81471e6e007c568899f143a00fc5678a7d15ae299456c82f30e720ce437287a305f223641fa897707a20f3c64e8c831e2e088484b86d0803f051c3c0801b10963d8479b801f135e27c457a8a85160a2c0c5df8ff50f460be46d19031078632ca00fc1470f02006c4258f61196601e422b801f0a5a051c3c0801b07860f5c1ea8109151a2bf44df8a01147a29d47d285e905f20ce411384e3065a339c45489691752241c604872f16b61aac3568fec82131e0400d814707aa0f5c1e1807908ae14b40849031150626ac4f68a2914d62dc44bb82f90672138c67343f5994240c2084c147003e115c08483c30f02006c16dc84b1b8d042631985e90a5a40c4611897712f63c846878c0519021bf45f18c65134a29ec06280c30e5e042203cc01f0f02006c0a38f3705b6212c7b08cb307ae0f5411e8455151a2bf403c8fa50c4e0fd222ac457003e236c0a38f370f02006c22a862710963d8465983d707aa2dc41fac4b907e9115639c81470dfe14b479b87d112ee30144938c69157e29442d180490c921154636849912e22f7a46dc6ff0a5a17a446d48078e72236222bc01f0f02006c0a38b870f462a3422b8a75044e1b943d18a8d14ea0ce43b4876510963d8465983c3065a22a44568ba916923adc62c842b1ba1115e3c0801b08ae0b6e10482da88af1e0400d81470f462e1c79b884b1ec232cc1eb83d51f4a08f425c80790c4e0fd62e485d102b6189203cc35b0dfe17a47f48c8714b614dc02483f4803f14b40a38f370f02006c5458afb13762c447fb8a3913fa406c17c801f19d61f4456389771b46327460288e90ba6179c2f5807918d215ac35586ad0d9203cc07a8a59145e20541e78835065a0a5c7be83390c9229ca00fc1471e6e2bec80d89fd14723fdc58889bb1516007c4038a72803f1d942968339044e1b944e586cd19f6337c07880f5126224dc49c8b4908ae2ea4640882712f2409c28d8f07107a007c1728830900f051c79b878100361bfc35c821310963d840338cb30782056c1eb8bf509723abc2e847e5842a3fe20a3c147155118c62b48011206e18c2169c3a31e660b4c7bd808100fe0fa20a3c773028d1f861d0806702b6076a23bc3a11dea0c7c10b8c5303b5051e23b87810036051c34a90811a6e2ab43198da712ee30143f086331a011f8640383570a6e3fc48408d2d155a18cc2f487230fc911de0a3878100360b3434a884b19a20f0c4308477066e1e543f088df154d1f863f08afd1e962944753903091bf40ac557852d156e2ad446dc7391e5111de1d08cd11dea0c7c10b8c5319f2019c144819101a20fa423b85ce90c30d5c415484b89660b5c8208b9916ea12a42e8816320b120ae1d08ef5063e085c06b80668d2b1a54412c6bf003a1ae20a3c14715511a963718e90828f051c55744fb8cea12be17e8da0828f051c3b98e3f156d051e5538781003613ec4bb8aad028e2ad446c8773156d051e55686a5156e3cbc3198ab10fa21d940a38aa50dc633ea0a3c6a50dfa1ae435b8441095e3d740a3479997920a3a27dcaa70f02006c6878c9d180a320c3cc84fb0dca298227dc6df0dc62ab453c852d154a20943b98ab70c6626942b580e7089213ea412caad0a5a291c61b85e9156a1a9455b863318d11e665568a15132e29e42968773156e18cc4d28c350ad611243cc8a6104420be419c80f5044e03cc19683cf145d1e6655286fd01ce03c452384fb86be01242d18b2b121a12640f08441010e149a22ac049121a126c27d824f9862149a0ffc4551415007e4158831003e07fc127475d82b60e0a362c5eb0393072433c46a58fe20f92339c3e10c6115a62b481631d0918c60b081310bef02143328f79005312ec01445698e9e)) (q (ReplayFast.packedGroup 6 0xf8e7a885c10e390a763bc8cad158109766568aa4825704ac342877304ba4082142c5951c5109760958685046f1de434e41518ee61b9c559412b82561dcc810812b025f1dcc3478ab2825705443bc8237025e048c0958c4f1ea104be3b9812b0c063d443bc812f07b20e640a8829106f6155c154829d0e0a1b020a8c7790256181412e8fd2825f04ac30280b082571dec3bc812b0d1e1a72095c12b046e17243b9812f101605441428e5d1afe0f8a142c779046e054411cc1230d6d05460978773025608dc2e485cb16ce056c0b0823920be00442558067050a0074367412f846e172c2e48779025e048c0a886b6876f1b8435d415189ae410c03387c705621ae2097c2370256172c2e4877902c23c047eb837b1eba12ac346412b8ef608dc2e48089097e021436b82370b92022425f8773052a0edc34783db0b961de40a881850abe156435b826d0e0a04bc09582ed0bfe155482f8ed30dd10ede3bd8773046e172404484bf050b0a543ed425980220a1481b837a846f1dcc1db8f510c061814810823704b202c43ac8ffb04ba3dfc46d475998aa1ada12ecc951c6108de1db85c31ea2198c12e9037046d09763bc865f0cc611b41db85c11b821814332905f04ba003a1dbc7730ef20edc810869d962e3e621dbc69d0ee6197c32787790fc635342d683b708561d645628ae3160e2be458084530dc6147461f8a068eb33534373c7791fa11aee3768ac0876f0a542af80d9076d1a763bc87730d3a408435d803b1c0e10f42228fbd1e26056c033905f0d9f083435c46bb8ee61de432f864f052a1fac3ee855f0ab216b4097812b0fb6102c35d829505da115c80346bb8cca198c346c68d01311a763ee8c448d1f1fd4622468d8dce13da342c7f3188909761ef825c8bff0e6417584028bef074467f45679ec20dea294c461092113e62a980b289ab2f7c1aa446988d215a47d48a0e88ff06342ad4469810e17da1f8c0cf0ab90fae4b48965180a159c69843a78712114c3b58c428713114c113833f01e23c9c36742db8976334a133c74b0e4109863d18cc30fa108f63d18ab684631e641c141cf95b2235c573415182c605445b341ad81121aea0a8cf3d18c1043e55d8abf1e5e2b0a080cd1d00cd01763fe805c81cb1dd404ec7730eee007e00f8781013a0394087826102a220040d640e5803e0394400809d020206b61a883fe8203007c072809d02020f541eb83c3100216744898f3707fe0cdc0d6864d1a3e3e9466c809917ea0be411387a304cd06b61ea83d707860fc47308523121e004c008800f19b20264372906a8203007c0728801013a167448986fd1352012c16d81010c9a194477e85250d1a3d84204837b05960a9c1d341018b3a200437e89131d123d8435b837b087231ea072c0e5035a040404e86fd039d0406080801e835b039404e86fd035a073e35c86b7041e085c22087e0835b212c668410198760402072c01f117e2ad481180e51876007c072810187d20d941d288de81cb039400f88bf013a1bf40d640e5847a027437e8101010a040c0e781630166039416a41cf810a022469980810462082481c4101813a007c11e88bf0dfa040404b864d0a522e7c22e84390105040645f865102c214a408081c1039e304211ec01f013a08f437e88bf035b06b435c896106f506b635c89610eba06b2133c73905e508f637e801f0b3a0124836835f0ff608f40428b530d1e14a4082901c847b3e5c11e82091aa23b7413343538f4637ea13dc08700521d620d8c47f151906165b3828504f61554040409d813a007c3c0810f04c205441a88801030a194432686271e6e1f0c026898105b206c4822903b1ec6135461389770e46301434e41b1831206c461d840505a20b2c38d41b187d61d5c4ca840483133dfc1d4889482a30d4c53b409d803e16bc1b381b10c9a19442348801013a1a142fe85ff0c020e940a8800f17ea3e6c1c480991f4a243c3e189bb100a1e8c29684f882a30bac72f409d803e11a4400805d0362194431385af03121f0c4888eef07aa1f0c83084d5125e1e944008367125a02744b88457184e25dc6028c83204a11ac2968151138d25c61ad8ee89223194432686271e62003c0088f9b09ee02647668efb12811f0e4d4835d03b216845a986ff009d027626a8367070a027401f86ff1352309c4bb8c831962409204ec04f08ee4184808809c88ef0d744884189803e11a4400884b1ec211dc5e0835117863bbc10b8f91063e019c0c4840c88ef11a40d8884b1ec2007c328864d1732371c83c85c707aa0e04008828316ad11a600f84690bfe0e940d885c10e1602c2234c01f08ee11a4058469d95a62bfc4938ac288d3007c0d8865110962e6483c85c708d113562bc8a1e88ef1fec76c87c283631a7400f81b1100222fc2d784d50bfa0e944dd804f1e9211dc4dd836712e126ee1ad86ff05de084c4d4804d04cd13562e490790d6e1e4c26a49b386ba07642d0813688ef0d444c0847692e324b482387a5125a027604e8b05090f2c2c2438a8c813b027427cc92f08ae13e417c81511596406472d8ab889f3409453d8a4314fe24dc2298e4282a30be427c82f914362b844d989f514622b0c0a88a54925b2a2c17c87a516062c4458490510d5224b24acc2f919091a7600f81b11002212c4878f1f088e256425c80df18921a724accf1f16ce) (q (ReplayFast.packedGroup 6 0x1bec10840f981f20d6406b81d511790996220849a842308441778a3a846b199c00d866a83772c0444e8b06826b006c09a41218a5e14b456d40f9856604841ac80490df63ee411a80f90b62118c16d8497087202b207cc6fb06b201247dc812101f206ec0e8807f1ade118406b8499092e136c7bf8f9f00cd04860908375056508d611a82ed04c90e1e231852109290dd685382eb88822eaa159c04906b21c04159407d81120214176826500fa100a16dc359009235bc24c849703aa136c7bf8fb100cd096e052817b166d06a606e83570b363d3c09e419d8cde2b9c6ba8cd6833714bc579415f875a2eda0a1c7fb183504ae3818bba824b1afc10b820f1e7e136403340fb823e15ea01bc19d0335006e3b9825b1f520bac07d801b0c9e096c16d87790ef600dc092815f03522a2471190090256050c25a42eb81f62aca16dc0fb00361fe4559415f81f6096c2b4855481f7096c7d4825b05b6006c32787791632388c09580fb0fd212ac0af81438036193c0a181d302561de401b8f7f0812101c17782ad054e0fe41a78fd5167602b462981c081f7006c3278779163204ac07d84aa85b71de400d87f916310a76009800f00222502137c4bf161904966e2801a811b074478e401b8ee6006a014d0290119006e3bd8029006e04943bc801a83bf02d445e412f8e5e2d8477841258ef2048e58b8c95150a1e1c3c18341180229b2014c25b0246049401b802904de15543a684b9165e17440ef815b1f9500a612d812500521fa409784b9168e1c82097c5750053096c7d4829d024a096c0148123025d0ad67e48624853b049412d826f87ca318c3ef8f7a84b7096c708902084b71de4708869c8493203c40a883110d209bc1c38239829e0dc211bc2a9051d082e0fd8824830b00d40188eb313c9059663f854e82531bb43778a62824700dc094818518ae0494105874f02ca061404280890ef2048c3bd8c9514fe2aa46af8d1b1ed208e46b6850d00ce096c0819064841708dc0c2820a8473021416d8080846f1dec0c28d4d155105960b281850ad2082e3bd8f8e830b00dc2b081850ef2082c00d85692041082e09287790416048c58b8c95150a3ffc3778bbb14d9082e0c28569046d062631a88ba830b00dc2b0877902ca006c6a68b1882cb04943bc90a5073a06141ef8b4e824b1dcc3328663024a3174097c7790955049609285690cbe00dc3bc801b025e2c5c56f412f82ca04942b4865f006e1de400d812f1a9a0f6c3a78627041614b415a84bf0bd21e0c3c386df066e0cf41a18b1518960ef46af818911f6246c3598e411b7219dc33c80f509ce070c490840302d60bac033420b824a15a432f80370ef2006c58b8af482cb04942b4865f006e1de400d8b1715a104be01b865f0ef204942b48b190035049601b812502531de404e41258252197c01b8779025e006c0929020825f1de434e8d4d025104963fa83db073a04943e241298ee6358a092cb4f0b86272205fcaf5159e2afc4938adc80c310240948404806f0a7405f8443025e049401b86050ef201840b280d5047215a47d48d3c82cb018409280370ef2092411c4061824a00dc030812f0ef218140b282391f5219cc0074165824a1de40b282390ee604bc092803700c218147d486310ce63b342348c1309690596092803700c21de43028603017e16640b281231635059609780bf1f5218c433983e080c304bc3bc8603017e022404285690e9e149c091806102ca005c3bd8719020611bc2e284f9092105960978089010a15a43a782db1fbd018609180bf0b32157424880cf05b61dec2374037824a04bc5988f1f0b92172c259837500c212340338165006e1b5c03f820b0d7d00de0978161006e33420b2c0850ad205921bac12517ee02fa092c12f080204942e08fbb0d7e1d3c8394125880204bc09280610abe0dd4259845d9f12019a092c6650cc602fc3b985590b3204947e78c5c824b04bc3a784010abe0dd425984bb0cca198c0928fde88530cf45bc412581a60492200c6650cc604bc3b9856918ba1de4097856909550a7667080be84b30d642004249817e110c7a88603042e0e7c12483df053a3f6412c80130aa63b021efc3df1cd506160c28e8a87c3004c760429d811202fc221845d0d6e083413f8fe684930f840b08bc8825f1dcc1248b07025e407a124c0bf08861d620afc7830f0e0cf458a41559dc61f1a0a8c461085104ae1ed874f0fdd02fe3b9829d02a22a7c3bc80bf024604ac12481550ba63d443028b0d0d7207ec10b82131512154453841559e3e17242e584b302aa057c03386cf12a509260958fa902561dcc14e8779096a1dec236897304921de405f8151024604ac3b9829d096a1d3c6af825b0b95155633984b4897f2c5c58144ab962e02621f1c6cf00cd054605f812b19e201940a883d9073232ca0a8c12b017e33c414a815107c61d34339809687c704ac05f8f10852b18145994203907a080a0a8c12b02a209267b48f5082a304ac3a78085011202fc78f8fe4817f1dcc14e8ac50c9e2be428e877916021b8c0958c5d0ad22a7c32f8ae308a60ad40a88f6b161a28d44fc89b70c4e150405f8479049210ac54483e3052902fe46a88d316ee259461080bf123e080c2b8873b12fe19f2124c7a905f60a6c28e89df0bde17b4371845308f21cbc124429b8d560a6a14ecb170539) (ReplayFast.packedGroup 6 0x1d963df8b5109be116a3aec65b004d1d664008ab68d23362c282871a88df11bc5e88afc88df2edc1d883af08de1a3637e810088df2edc79b839d1546366c5d98af30c5214bc3fe8ac90eea37845a88b0509be114c85b86bf0d5241dc58544638d1a2a321f1cb4d0e350d9626f855c84f7166c1ab80db027100ee56c89a915fa1dd43bb8dd315ce2b642cd8ac9160a1b8c28e836504f6174c01d855b019e03642ac8e6d088a0f8a1b2c59b160a114c371851d1a16301464184791d8a281c2158af316160fc42ac8f510d7e1a44106894e8077174c01d855884f72b641ae8ac912d2247428e8723161609ec3bb8ae718e2329433f8af30c4e070c37f8bbb151a336c5518cf107320d947cf427b95b21ddc0278ac90e462c2c3db859b06ba247428e866f15ce31c4652867f15e6189c0e18cc520b62d4c231808507ae09ea0cec09d033a0fa62ea8af280772c14229842b08f2234c610803b1d8a2bca1aac12b151a0d5456c87030b2e364c2674355925215043bb870302562a341f48afd15e635d42ea8ab70ffa30ac34641e18b460124381901d1656005c0f0808708de0d521f4c7fb0b3a133a0dbc38106f606dc1f447558e723b823a5c5930d76156c73680d381a601fa39dcf6106f91c8604e8ad115d631dc2e9805d1f85192617c8648840718e4101471d8f4a309a23fc47f16051ba62978e950a8e33bc06080b91d511b9e14583808daf1aac70546bb8c1a3e52358c6b90d6e085c22280668d3b0374308855a837b06f45a9469387ae0dea234c7490e96009a040c3d7004d01fe03f808081070d3469c8f7f08d102060418081004d1a3e0ec859f04b11a3624d8ae7039e2d143a9468595aa177c57746738c7a2bc2333cb0d04c22c3a153c2a705e119962c88e748cc718b46a082c71ca518ee31d802c8c6b3aec5c48ebc8c2b00c40198f16858f1f4416387d48a57222c408814b04a513de3808b1a89ab0d4440087a0896b1efc35b848d89be266a1d1ca05141228d46158a1880531ce43eb400f89ee1b0c0148017177a1fc43fe87fb001e0e8c3f2848d00961ddc25a82d506fa1f1c3c6878f07d21adc04384d50a5512d65de83a3005202bc25a44f7977a1ff449f44eb97123522246c029177a0e8c06a8cb7063e085c3ce8d170ab50b4e0148017002a2ef43f887fd01ca0a3c5b38f13091a0b4c70340298052221a274cacd11ca1eb4070c7390cbd00a65de87fb001e0e8c14784e90052345c154831d0b621e6c360402980520aa40708191096b1e4418f40e181c2019c18f84df0f361ada147c60501c9003e1d187c107460d5c18f80d71a0a039406684b5063a07d415487fd0fe213ac042828f001e019c04384b10eaa1c62275c16705aa0fa41be400f8106020403f800e896b0e8c7b38ef8892f2e8c4608e64853b1ec44a842958df204d204cc4eb012f248433c407b842a418a01ec6150f91009e007807b0969003e007809680270bec29a814b01d602dc4c8883b1145004647786d0801f1dcc331829516e220043bb8f9b0022003c009803d004e3e9414e89a90f423b3419b835b06a2336450780f10eea02641d3822709ee3c5c24b88a9115e10ac5d48901110a3af431a895a8cbf3af431e8dea853b1dd414e80991f4a0a545b887771f36004400780130cbe15a44d889148ad314d42b4465f81321ddc7cd8011001e004c4ad809d0a5a197a331c7731f4a1dd43bb8f9b0022004c007829516e2164c4ad852d0b3a13dc04c809d0cbf36a42b4c7ad0c7a33aa14ac77305290a7637e84f6852b3e943ba80990e721dd404c87771f4a15a427b866f046a1b0c14a865f0eee3e6c0088013001e00f4013852d12b6165c37e8354852b004c008800f0f461eb43d587af12ae245414e8923013a181414a8f7c8cbf1ddc7cd86330ad21f444bb8c0509ee19bc3bb8f9b0022004c007803d004e1bf41aa85a318d23b322b4c7771f361dd404c86e30cbe3e9431987391e0630643b285688cbf004400780130eea026428e87770cde3e6c00d8da90c523b1c602891d0cee174c4c48c4712ad0e9e113833905f203c41d38c931e2d01ee3c387830dbe0cdc0098011001e009c03d8341124a098c76b86928c9f1eb431e8739191518d667089148c63136c26f86a28b872b642f48b108b833edc2ae45b189be0c8c81485570c3915e63bb8f488933142424c442590021674489432583261afc26f8425064a019a2baca25003628f2277c7a70012028c73480ef09de129a2a9c7a30e721b8c2a986330ad31dac6754555837a04ea2a9cf15183115462c98c288a4f2c443168af08a43250c47d44f999562c42273cadd15ca176456d44bf956a176455544ab8c7a1aca24dc57900360482248c3c306f60aaa090c49102422b2a155c2ab151d12460908d2886672ad42ef8aa68237291454a8a5f201a0cca02fc05f023511fe7a18b1120361f42228c22708a21cec368446d8f461eec26381711ea911a67a3806687e3166c1f844638e321c6c1458289050625841788b570d7241e4222843d1ec2019c4a780d30f1a1e4c23f840c87c70f8c4a7440191a6308476343f9889a114459241c98bb607221f2caf515d22e546678afc87c320cc5788afb0baa2b5a1efc7fb1dd50f6e358890686eb11245c042eb837a08d216dc9c1167908462308439092903e607c821100ce0bac15942118566)))) (q (q (ReplayFast.packedGroup 6 0x121c5c69080890f2c2c7d38b0b125200543ba8b050d52121c28b8a74890f2c1400a87770fca08fc243451786aa1ddc5648ae70fca35d478644879616017453a8487001e4284008442188422c4455b846f0a2d250e26a8a8c8a4314843594941955614d4554492f95ce1f946ba889c925b123c57349298eea244648a8773122124964768c211d79248e7908eba922b1dd449749138c7a1d9208cc1191d7924467878b04921f406c5814503921e0b542e585cf0a06009a487c16116d124061908217131a0c7a0c5c0c9000e062a477c4a70b6d239677f8b1291bf23941d9cd170766237a472c8ef11ca2f92477c55f11cb111464648df9a2e085c1918d17042e155c35f42f58bb20bd246dc73d19910c961c2838b06f60042015c02b064922fe19c833f14851ba62ef86e88faf1f5c66d48bb99963b8242cc88b112d1fbe2f28d548fdb198432e80268fc7001400843db86060f6a3e1c75d0fdd074e0e987e28a5329dc0088d35153d13d65478011153e0cf41a187ed14ee03e452240118eea00420bdc6b90d62085c10785c28237190c5e9401180222a4c04e8a9702361bf40bd85df0baa2a8454c87fb096905ee0bd8a8e87a71b945b1876d194d05ee0bd811b0dfa004404e8a9307a616744ae87730eee13542128aa109ea2a8a1e9c011152605ec5228a99013a2a5c54d87730eee2a8c54a8d7513b61d520bdc11b0dfa2a3c4d4817b1531046e08d8a8e834f17543e1411b9176046c4d485a10dfe22fa08dca9b15221ddc54a845300222a4c04e8a970a5e29140268c43023623ec37f87f306b60b645f881dd14ee07ec324411b9522291452f8041152a114c3718a1113aa089c19f90ad1e9a310c08d885911fe069c1e98e0480232a3c46f8a9b0a52297c372822711b6374c54888e50b261dcc26a8777154626c454a8739152e1fa4229863d002123966e988bb95322a6c3b988ba91bf2a6c2948a5f14ee2a3c46d8a451ba62a441d387771529236e294859b02f6374c45f8a988a5314a41ad8a8e8a531ddc54a88db0a522a644008a8e8a53374c3b985610a522a6a46dcdd30dfe2a6c3d087770ee6164c54c85298a522a3a46bc5d911ab18a46448ec6917f013c0d4417b953622fc549809d02f61dcc551417b952e17541ae87391af218b46fb87d1152225dc4ba85371a1e259448287fd02f62a8245fca9b0ee6374c45dc7770a532a8c548866f152a14a455085691e6e2a5a364c76d0d920cc2457c9011c8120ce55080bb00362662404c605101120a62228bb29013403c40442a598422e8c0c487671a8105ee4c9852f0baa15243d387bb02f6151c2688a11054a20c41dd88650b6e104c39184ef8a5e1e9c2dc85b709de053403984a68fc30bfc05e83128faf385c49547b38b2a156c73680ce88e711cc2a3405f80be1522124c7b304911e3e3d18daa836718cc0d9471d8eda20a2308c5610c21096e3e5871c82c7008412d40d58dc21f5a00fc01b003d01fe06a807e82af055c03f415d82ba01fa065c0cb00fd033e067807e819b033403f40e382c601fa057c0af00fd027e04f807e802f005c0714167802e059a293ca690bbe2992199c333155513a656c8ad109d22b2a23fc52708fd1e2e3c58ad68e972bcc5758abd0aa62b6a353cb1116062bc4563856915c91a2637f8b1a89eb23c465184f51eea29dc54b86838bbe31da335cee108a6333232ccadf0dca299a308c9c70ada30d434445c38c221d2a2bcca47067e29820fcc20f03f110367e18ad08583103416084068aab0f0c203454b8b862bf2294caa315222a642a98a9482b3056403f40bb8176273c55044f59066290a23bc1311f462ca21f8c4390a510b4e189854b0cea39c2167c5d31fc10b061678f9084f718f43418eba835f1a84353865901bd06a63bb835d03b211dc2aa8578820b036c1ab804f035204142228d051da20c82082c27b06ae166c66281af07e23ebc082428f810a06da04bc63311da2ea46878ba309ea246c6848d19058e025a118c3d9080d055673f8ab0802b039400a8c4502aa3fec3c782c082ab31143c78ede802b181416988af0ff608c400a828f1dbe399c2cd8154851f181445d42318c0a22ec77640158c0a0054118405d8fc2006c3d29045051e017433548bb888a3d7a335cab10f562ada118c01b02c62d9c6de89d30cd63a9411848af988a03923f0c7e110152276672867c901727dc4058b088fc31f8460b889d1561228e60b8aaa913b1f8460b87b11555225631687ad1bed183e482860e90970f244d6483b948e29e41a28a60906701bc522480b8f622bc21f6ca6b07da2bda402c74d0e9e009a1f4c3e915b11fce37f8b9e8fe3414c53c47eb94d218f453a46138c262eca3f4c76f0ed614d455e8a69149e0e2457547e595ce14d457940b3816601fa3f1c3dd08111f867bb8a9d0f6a2bb20cdc19b15b11f7e3ba82f915091f7656f863d15d5123624687be8fb707642cf86a6824b1afc41281248faf1b7c37286c1042a29c23e4ca7f1b0e18cc00d8a8c8ecb03c419f8c69192637621dcc3b91e5d0c963b283248f8b03c432f47c38c52335a3cec6b70876019a3c8c6fd189e1a341da87908f3706fc11a45b18f7e365c3e041258b621f1a015cbbd0f7e1f04015819302490346068807e8ebb19643ae47998a1608d23c8c3571f050c963e087bf0326019c158832518cd) (q (ReplayFast.packedGroup 6 0x2fc41c582fb0bba151412145dd8bba282417d838b0bbe1e045128bf11752178405e831503f60a544ce86c08bc31ea417d890700d601a402888b50bc221a4446814f0e1e09422f0c7a905f6241c0298bf1071621e4323833d169517762ef857500d601a402888b517e21ea41c582fb068e0f24188892b181e02f42a2814f120e21ac447870e8b23110c2c8855c8b3b1ffc5e64579984a00ea2b5c0e30701146e2b5859d0af2027428d8f508b3b006c01d84d48af3006c26a456b80361dd426a451b8426209228bc03b14ea0d1c587402d805a0db227dcd1504310e262bf8faf1a5e15744da804b00fe019c22f838889ab135458744f3807202ca26ac7830f0e1b7c3778a751776415a20ac4d5161d0b4e1698824846b105411a85c889ab32b4564441388b213b427985b6834b206c41a886b102a104c0d2446b9e8613e43dd8b10876b00641f6434b8562063c03342d38412084c03381590911099660280eb955238746a440799c4a1f4202ec03b0dfa01e405880d100ba043c075877701ca1dd41698d75024209946138977180a1c8c3f342d38b3a1352132ca7315ae2c2452c8af115ca2c0c31e8c7d18a23b9a0d8c0f1077103ae072877500f20344087804b007602c437e877701d638c403780110242245402e82f90d0206c45338adf14362b820d8c2f900ba1c84078865f14d2286c57640d181ca02c406886fd18961ae435b8217088210e47bf851700cd034637e80d081d72bc45728b091d9225dc6878c051f3a3f3449983e10856112475a40b181d61bf407280d1016103ae07580b180f202c2075c77501d506b6292826482ab359c56540eb8dfa1ae435b8217041e06c42208067087206b407583a102ae0df2075c0eb0af201e404e8f430076055400841b1813a362c8204155855629845578e3f1bbd03ae03c86fd021e03ac3ba809d0d721adc220843910c20fb483b834b0112362a075c77500f2043c37e809d01a31ae435b8961088210e41f640798eee00ec37e80d101ca146c48a805d02aa06c423881211aea01e441d83b508d628a44d589ed15d229ac5678a5115ba2a0c5af8ee10cbe17742f0897701d6343c44f8c0505a613ec442446b954e1754555407981ca055437e80d10a3606c4238846b0ad62a9c2ea8a6915da01e4540456b95ee29ac2b58ace88d705540d886fd01a2039428d803b122a11c42358aa715ee29ac2b5c0791505146e35c89610d6e1a4438f446b8b4603940aa8d7503621bf401d8da712ee25ec6878c051906320455384eb0eea11aa275cc73085619dc83386b2895f25ec6408977180a343c6398be30a3619d45ad84af1b450ed66ba812100960ed45748acf14a22b745418ee116b230da1dac7d116b21f444bb897b180a320455486770ad6143c22484950856151c55341b1982e0344008800502ab1bf43fd895d0361034637e800f01a2255400a40d18dfa1ae437e8d33001e1bf4627825b041e1a341da879101a21b6c01d800f02861ddc1558d7509d6055212dc6b920ee1adc6c58441087202241a583ec807700ec37e825b07eb364c25a425b80761bf421086b90d6e10e42208dd304b6258407283ec84b700ec6e980e507ea00ec6e98ad90dfa1adc21c84410d72085c033820f01a22c4412d854b0856066c2a38d0f12d21eec1c286db156d0e2626e8492820b11bc55b403b94ea00ec52d8ac90eee1bc43ba8389160900ee55b86590a823dcc58881050f1a00ea082c42107ea19640828a8d14ea0ce43bb8afd1592147437882f90b362b9c2678775160a089c229868b0856007423c840115e51a2e2ae86bf016a07ec4b083130e3624d44504659956e1ddc1fa846f95b22b9c5648afd08de2c442a5819d0dea0ef448d8ca501ca35d20cecad9033a2c1230ac0db1201145e06886da89430f043ab4491819e156a1fac3f5159212443ba8b050eee29d4378804f0712296c2508ab68a0b164c72885c30d7512862c981a887132b9c250876b0ede0e22248c77709360fd4564849114b629d43788dfd09432b9c0788453044e310c64b89030eda22c4496449187ea013c2d081a9156d121e3fd8c2d00550fd62ce86fd0eb21a2c4a181b087db1c6c38f8505097906c62ce87730f420fb4775814303610fb63ba83ed1ba602721f6c773156e1dd471f8aab156a16743bb87a107da29e46e98aa906ae1ddc31e84eb1dc10fb63b9859d0eee1dd43d083371ba60c1c554863d1dc225dc64e8c830666298455786b9028e0f4c4b0838509210c2645d8762836306c464d801084b703947a1410f8612150408783ed0612043c21090230a821bf43ba89a9013a1ddc5748d7704b50fb60728af08613374c69b410f8842043c184425b8dfa096c4ba87770e460ef4570430986121bf43918afb13522ad2184c6fd15ee26a4558410f8a5e1bf431685d50eea3c8412d4079802a01e43fe8aab00f21ff455684210eea18b41fa897719063b9c5574079847e005402e807915d214bc3ba83ed15e901e600a842100f21b7c37e8db7157a18b41844079884208fc00a810f0c5a01e46b488ec821f2af46f6853680f31084494805d0a5e18b42ea80790eea1e843bb83370fa225dc4ba8c9d1906241430a85b90b6e1284251810f08d71964235410f877231cc5f18da3014e12ba03cc5d5084218b402e85a30b1e2e0c08789dd00f22aea210c42115b2) (ReplayFast.packedGroup 6 0x170c03341058152164c01d85790fed037e2bc87a081531dd406f80a915fa00ec582877715ce1bfc34486b90d6e2b241048213085610f422286e300ce33d40698b770ab6247c28d8d170215037e3bb87750076041457e80a901ca2bcc56c842115ce037c0ce8ac900920d5458883bd0d6e23ec2208ec51db6354a082c777007603946ba8afd07d20b3423140df8dfe00ea054c7750152165c2cd804d0076037c16c8a8c815300ec0828355162202a40958a8c820b2adc082858f08dd04163bb85a681bf2c1452d8afd137e28f42a085810b2e2fbc56480df1232226c4698ab708a6296c19d82f915fa0c1c082851d0dc63dcc23c8b1108560c441c2838b1546042c28d855f04da140a085cafd15e613e46384105816a2bf428e86e308f21204215810d125e146c2af40df88a603c419d8b3518423c5c62189b91bde2ed479c40a981521ddc08240a98f6e165c2c585a30a96126c57381cf11da03946108d750ea5022609981370b3e013a016c02d0416090c45a8bf112ca1ea41c582fb0f761c8c39784d30152150406f85af0bca053c5a58315004202d45a0881b1072214c448818b0692042c1a289f9161e141c53884f701122b14571853510b63a8431a414f81be22d44b2838b041600b439187a90e5e1eec26982430bca008c41c8891032616cc43d82fb060e0d9c4838647047e000c83a85171305037e054854112ca1ea41c5802d0f76134c397824317e20c1c06f82990046053c11f8347000a131433785f4829f037c14c89650f520e2c3dd872f0e4622d40b940df86ce0c1c4b2820b005a1ea41c587bb01521504269872f0e46090c45a8bf105f626dc5779075052a1ae40fd8b4b062a05f440d883910a6224434840a992ca090c10581a3136e00b456a812f111221943d48c09161e037c1c587bb116a2fc417d800301520c542a280bd029e241c11c836e8347037c4b2802d0f521cbc1c587230f7622d414c828515b2000c0b9c0a902e609440c981e71d262232054c02312ca1ea41c587bb09a61cbc3918243116a0bec40d883908d621ac43d8891120e08040c980a903450a1614c802312ca1ea41c587bb09a61cbc3918243116a2fc417d8c09025e20e4432888910f6064c0a78311068e080400381a383ce323a0a7c9650f5230241c587bb116a0bec2a280bd120e053c0d18284853325943d4838b005a1eec269872f0e46090c45a8bf105f60c1c5a58315069200840be881b107221ac42988910316151405e8907050a415c11cc3cb079a1c3c11c42859256303c360870e81bf25943d4838b041600b43dd84d30e5e1c8c12188b517e20bec2d78e9d0bca1a1456c899f13c2206c41c883510a6224400180df16960c541a4818a81bf25943d4838b0f7617942698243116a0bec26780de83271ea41c582fb06de094415f841c805b259400d85e1005a064c3c387a907161eec2e987b706920ccc523859511c9064e105802d1565037e2358906805b082c64a85e1116a1edc1b3802d0e462c1c19d8a5701be40243a6865881bf0cdc3fc830703b2102c2038fc1055e0efc0c982850eba1f0c35186a10e9a167c06f428585da1392016c77b005902262e98d7d0d0900b63918c9504161de45808bf116fa006c1058c9515de2b8c29a87a905f6241c0f48b07136e27e41218905116a0e2c36b802d05461cb42958db106de18ec2dc402d992a082c00d82fb17e20e2c18880b50ba61a1401680890e9e257c2af402d84163254571838b0f52006c577853505f6241c5f88b7d0bc20c4405a86850b222b1422986e30ba61b5c0f489b713f21fe412188b50eba0a1452b855f132203c41d3842b1022132c4068513053200b2340c9f9136e2c9232cc3c3198e24aa2f0c01b041625943d4838b0f76178428344cf8b6614f40f38250892314746ac446b85463e84323420b84162fc4248846b0eea006c04e859b14b60e2c41281fb0d0111ae1c5820b09221dcc4b28ba90f6e2bcc23585930b0e168456c85df039d12461058bf112ca1ea41c587b705f61dcc01d86ff099e1eec2e986b903f60c5405a8ab70ab620042a5420b97e225941c582fb0cb2082c2c98491062202d471a44918416124432c859310020cdc3d08dd30dfe013c0d486f489231964105859317e225943d4838b060e1eec2e98e6d0e4201bc37f86b90fe208242484721860e2df40fd86b90dfe326a37ac307117e3a32360c071029d082e4b287a907161eec26986590a82090c5f882fb0eea082c57a89ab1ba61cbc0008abf0dfe1ddc35c8add03f60c540be85690be9082e3ba89650f520e2c3e587bb0ba619645f882fb06ce2e746e980010dfe1ddc3a5820b0abe111421e86c105a61ae44eb89d3197d1b0632c89650f520e2c3e587bb0ba60d9c5ce8dd30eee1d2c17d8bf10416157c45a83e7027e3ef2348c33b03151a0619d8b4a8cb303943ba82430cb22bac4d38acd0f521ddc090904a8cb325943d4838b060e0d9c32c8aa70f961edc3dd8e3b07c21bfc3bb89a909d119664b2838b1d39090e32c80b5048628742f08a3517e225943d4838b0f76174c3408b7d03f61ae437f806f0d171dcc51e4681867628142cd855a8cb3178451a8bf107160bec188831503f60ce450486ff0d71082e05a820b0629178619e8bf116fa07ec63a86b88487259466d85410bbe289412180e5146917764d48a148487))) (q (ReplayFast.packedGroup 6 0x20e202cc05100b10246028883480df01445a0401f80a220c200ec02f1b4500563bb8775003e005480081a7003a3ef42c985511362060c73686bb0d9e02ba00ec0150eea1ddc0d38ff3003e164c80085510ee600ec6e989b1088a042c412817b009e25841a5871b0eae0f0400888f100de328c0d48a78802b1dd43bb801f1ba6007404880150eee1dd400f8773007620940fd8213042e0aa415881310d6e1e4c7c090171fe215741bd82f9016a0f0c34b889b0e460c4c19c8a6e82630074412821305620aa410b80910eee1dd43b9803b02620e04008806f202d04c63bb8775003e10f400e88250426083410b877301c61f8a00ec0910eee1dd400f877300763d4400e882502623ef4222843d00ce1d440ac815b0ab6082400888f10b36328a00ec7770eea007c7a887770eea007c412820f026200747de843d02b21ac2098c5770d6d02463bb8775003e20940f98f5106c20a3411a84b300ce04c406e820f01220564175848882631ddc3ba801f03e63d44146823509660d8441281ef00ce1dcc10c87e319e2056c3cd813083e720943b98213042e0aa410682b1167615ac3f141ef85a6084c10482eb0b8e019c06980b2834f17ec00f41a38c1a35f20c9c5351225062e0dc8798830b0c0454f408f811e20ca0c0c1d101fa04da0bec0cd007204da0a9c0cd063d053e16582a6825b01443dd872d0729044e1cb8230813300bc1638d090131041600c8f3e81f30db41b981710d5d00c63c383410061025606d900307523e32049c7f90caa1a82019c6530cae009a018c0f900620d3c18e831f041e085c066850d0f062c5c36f8a6d1862084409683f080633dfc07c84411b86372a017c02f020a2772017c031005e2fcc4f8403193c2024c4fc802f13e21df40c28787120622c44ec8113139a0254500809313f200cc0188dd7067a27545e189d08227044c04986ef13f1044e04989f90682024c3c289f8820b024c65689f8812b00bc3bc89f0812700bc3ba89f0805f00bc4f28777012500d62bf8bce805f00d40178773140100d601a8094813b2e941098d16806b1b844fc402f806a00bc4f48535006218f42b98c0512ee158439c8104812b00bc4f48535006600c401a878313f202542b988ff16921b443b987391401025631e8773007500be0178093962e27e2017c01b14021b0c019802f006a02740498593200217ec2158739012a1b4449b8b8f1cea07ba04ac6e31cea2772049c01b140227b4319809311fe30145a48977006600d439c81f30da5024e00d8a0113da18cc01880350ae102460ac80b2811f26643da8af080db1f24541406b85160a0c0ae81530962019a034cb5b01e6249202ac67315c9014e47184a680a3060451a814f02fa289404e818b00a2338450c405182fa28940c08a35029e02740c590010856154405a809304722884034806b00a601b40288055142e023c048809508a611ec46e886301e2044a0c5c14f02fa062c51c857504722884034806b00a601b40288055142e28a40c990af12322e8c403417d812608e45108091012a14d412d82431429024e0a78181146a28140d1809d144a069c51e817d1452024c36f85dc82fb08e45108181146a053c50281a3013a28940d38a3d0c7a28740c58a390bbe01a4035805300da014402a8a1702fa2824048809518de235448e8a191a1e301438185a300923adc1ba86b2834f06043b98a348347060451a868b034e060451a859b02fa28241af87f70aea060451a818b147208e4510806900d6014c036805100aa053c50b8a15100228a42a98dd31431062e0c08a350346060451a868b0316069e11c8a2100d201ac029806d00a201540a78a170ad2024c50c86df1635024e11c8a2100d201ac029806d00a201540a78a1701260254327418b830228d411c8a2100d201ac029806d00a201540a78a1702fa287404e8a25142a1ff414283a3034e1b8c0c58a28850b060451a8a15029e027451282390242288404880950486096e51481931139090e11c8a2100d201ac029806d00a201540a78a17030228d40be8a090ee6109451e8569143108e60c087771469053e0c0814e82af055c03341cf8b2a3e340cec0d90d75064e31486330ae906063c3833d068628345028a1502fa282407c8cad143105f60be8a15032628e43fe819d143a060404e8a250a5e01a4035805300da014402a8a17047e305c50887b500564284427419d832628e40ce8b8d145106760c98a39033a068e5128f37142906760ce8a1900d201ac029806d00a201540c08a170dca1ddc51084011bfd0676345823f0f96066a0c9c23f03261dcc0cdcdd300b9064e3bb8a2100d201ac029806d00a201540c08a170dca024450c818b1452154c46b8574831701a4035805300da014402a8a1708a6024c04780950ee628f439c8de50612251c5128d0b013a4004215847c8303053c0c086f31431060611f8bf302e605f67018a3482e71dcc02e414f8eea28d2095c6b90256313c35b907704b6135c83c8d17191904ae34a8180820b27a477089e481cb190c31f8ada81bf0aec17340a989aa00ee01d80a901be109455b40df81521d640958b11020a00ec37f80e515b22b2405480df20da161c52d8ae70eea0b34582809d151a114c57980c318862d1474a412b80761bfc1fa40e581ca066a082c0a9007604143c6810b8d6e1ae422282090426) (q (ReplayFast.packedGroup 6 0x7da006c029021e1ddc00a80790ee600ec006815515ae29f4532803f0022082c82a400d80be00a40878777002a01e40908775001a2b6c5348a8106b6109455e84530fe61bfc4d4804d149e077462181fb11f62fc4324400d8052043c4008079002a1dcc01d8777001a109452e8a6714e6149c63b8a4106ba14da006c05f00521dcc08787770076003453f8a8b14f6297431e85df08a63cd4290879316e5003608787770eea00345728a6706b61fcc37f89a9009a29340ee80c303f63a545d68648801b043c3b9803b001a2b1c53185df18ee292437f89a8801b1dcc01d863d05f2017c01480151e86043c3bb80790242114c4938f85053623ec35486ad17e2003453986ff0d7226a40fd878a801b2ea45f189050c7a177c0168e9519de01a4062800d046a238c43584ee80bf00a43b98015021e01e401d87770eea2b7c5758ad1081a1f7c5428c7714a626a402f86ff14d9017e19c823f15d600ec5688adf081a31dc52981d906ba16843ee89af1e860484034805f11da23dc61088c1114a3af449985b701ce26cc09d80b5009e0c4c23881fd1425017e11f835d16062b4457588011d2a02d413883ff009d015631e87eb157a042c52740298ee601e40878143059a013c0d48325060e00547a18777024200ec3ba8457083a00a43ee8055044e0fe44d18adb157629342ef8739067e010402f8d0f110632746418e9519de09341e986d101820b9417182a680bf0cfc4b489770e5e1eec28f812d02ee030402f40298eea1ddc3b9803b002a0b3403c810f0286013c0d4841d08ae3d0c01483f115bd00a63ba87770ee600ec00a82cd00f2043c0a1804f03520c941838f431002048430888fb180a2ea44bb8be306960d4401482e907862f041cb8eef1f2210121a5cf4315d62c0c2068332835306a40874333921225a44bb85b90b6e20841a543258ee601e40878143059a07de3ba807915a2043c3bb80150242013c21081a98b4206a20a1c42500b9043e03c8aa7002a2aac1d38079002a1dcc01d87770eea050c1e18e2505562aa41ef8ab5066611ac53c8c77148e051c37e805d021e0e14192804906be0f040fb8f9682871dcc01d87ad127e0e9c3bb801500f204843ba8aa90c7a11b43fd81431c7e29e43ec82f912ee25d4602829d1a922ac4615848688db1dcc01d8777155218f44cb87ad127e0e9c00a807902421dd455a833308d629e417c8e3f028e362437e805d07260e4439686ad0d561adc35c801f042210e4104809e88d70e9c03c8773059a0172231c211003d10865328a4b15962ae4085c6eb02150fd60f7801e874f00543b987770eea2abc01d8aab155215a455241b7874e29ca085c453044e03c419f8c43192e240c3b68e6281db0a0c1e081b680f32e3403c86ff021501e607687771552374c3ba845701da1dcc00a8f4300761ddc557873900f225dc6418fad09921b421f4cdd30eea115c3b980151e8600ec3bb841d07ea089c1fc40ed802a1dcc01d87770eea2e347a183e9066e1e541a8835b06ba03b43ef842119461ccc488801114061412076c77300761ce407643a795ca2b1c52c83a7151503b63ba87770ee600ec00a8dd3083a089c22b8f430d4e03b41fc8abb149a29fc02082f905e60f0c35c81fb12c2092c1928e27110110765338a6914da15a453143e987d224a42c988010f421dcc00a8b8d1e8600ec3bb87751ba61bfc02781a9084210745318a670ad229a2210cadf15d61f14529441d8ee600545c6859310021e846e986ff009e06a47a1841c87d30fa411f8773002a2e347a188010b2600ec3bb87751ba6013c0d4841d15be2bac3ee8a530fd203c475e87650cbe3014008873312ee1444282441d9ba608fc3d086df002a1dcc01d87770eea089c1fa83f913462b6c55d8a4d0c821ce419f8041084210743668d470eda0bcc1e183cf07920dbc00880e90d922fb445681fb10461afc126844505c23d84202441d8ee600ec49c8b49104e22c44bc824b049a37cc3e981fb05c200441e1841c8843089c3b9803b0da2335449c83c30792209c008824b049a07ec170841d8d7e1014200c4451ec10fe63f4863d1eb6293c62187391d2d0fd66e9877300761ddc3ba83f18e7203b611387d112ee32746028c830d9a351c368876b0eda18444d18abb149a0cfc17980ed0d920f3c074836e87d3164c00a877300761ddc3ba83e914ce29a453687eb0eaa25dc6e98c05009e298c6f781a914810fa62c988010fed014602886808797014423541a580a23632017c02f00a206921dfc02f095d0ea60178051108d0e8e017805111b5025e0178096872b00bc3314203805e0144101437580a200bc738436f805e01441fc4355805e01443744163805e01440b1434b80a211b2124c051005e0922097c051025d0d260178538868f00bc6d0434580a2204a1a0c05120950c26028839485db00bc0288db085b300bc0288b3e82830144017814085a701447aa42cb805e14f20d5c02f03550ac6017871c855f014451742a780a226f20e3c02f00a2071a14cc02f1c350a560178920850b00bc028870c84b700bc2fc4243805e1e3a11cc02f10310036017800c846b00bc40b4231805e204210cc02f10290846017880e841b00bc0288b2283e700bc028884083df0144017883c834f00bc028881c830700bc028883680ef00bc028807682f7014440d413180a2) (ReplayFast.packedGroup 6 0xac57d80530ee600543bb8d750eea00fc563847f12ee25ec6878c051902374c37e83e109d62b5a02ac00d001e2bec67188fb17521e5c6e98ad6807f2bec5818ec7180a25dc23f402b80a600a43b98015001e3d0c3bb800d1aea00ec01f8099005615042cb859b149229444c3805480571dcc00a800f1e8601740298535007600a417c8777001a35d45118781017e00ac19380f30eaa25dc4ba88e912ca241436b86ad0f7616dc10c83930722131c048402b80521dcc3bb8015001a35d402e82f90076014c29a8a23017e00fc3ba802b07ca374c4bb8abf180a114c2b9402b8a6a0be43b98015001e3d0c01d884b002200ac48388eb11d225d44858969114d00ae29a87730eee00540068d75007600ac47d89751e4a15ca015c5350ee600540078f430eee00346ba803b12ca24143dd85b9070a04fc732837d12ee0f0c64e8c05005502fe04c803f00a6005400685d313de17642ad855914a20364736844507da033c058c28100cd026602e802900a60be43b98015001e3d0c3bb800d1aea00ec078833b0a6a15b432f88fb1206241c45886c7066101a607880e080bb00a402985350ee600540078f430eee00346ba803b0eea2bd42ec884b0022017473b8c6880bb1dcc01d800d0eea2bd402989af007e15040148015001e3d0c3bb8d7500aa374c56040558bb2015447d8c0512ca24744bb87bb05ea0e5202ac2f90bb2015429a8d3f1d023ae40c4805d12ea25ec4b28c811aae0bd47078e4880bb03cc17c8bfb058e026419581f3113e214410c81e9175e0c4c1c980c8807f00a4029853505f21dcc00a800f1e861ddc0068d7500761dd41f0803f00ba26bc57a8ad11582015463b8069012e409c6398cef003a105c5fd8d19058e026444f8c051d023ae40f98a17065608641c881e9061d026648e809880bb35d401d805d0a6a30740588acf1d9e2ae460288d7184625dc684819f079e0a52058c5351b66017e0348535183a0be414d8055012e2f54356801d0432346416381f280bb00ec0838c7709d1015629a8d91120e23a41e888fb123625d46718098807f00340078773002a0f8401480530a6a3d0c01d8775007e2bd45688c770dfa025c4e2403f80521dcc01d80150eee0034007847107c2014c29a82f91e8635d451187390eaa09844bb89750e5e1cb41c2838b072623a448286d700221ab42dc85b7027e017437e86b706fa0e0416a803f0d7210e41eb81f5077e027c01389ab09c60902029c0290ee600540078f430eee00346ba803b0eea2ba45758af100a60f84566874b08e21ce41df87d080a7003c00a8af10eea003457487730eee374c3a54029802a00a4540800f002a2bc43ba800d15d21dcc3bb80550e9500a6007800d0ee600ec3ba85350052017c4878053017e36fc67180b10e72166c52940bf801a003c3b980151e861ddc6ba803b0eea23ec602890512ee0ba41f283971ec9014e014800f0ee61dd402f890f001a14d400a8f430eee35d401d83e100a631a447d8c0517522ff419940538eea1ddc3b9800d001e00a400a83e100be243c29a8f431aea00ec39c89af15ea0d2c5688097180a152425580b500a61b6c1cb81b280bf0034007877306a214d400a8f430eee35d401d87750fa225dc602805f16062bec61a8ce3158e296415985a300f20172058c00f06a21dd403c8a53059a0fa203cceff0542036c1b2898a80bf1dcc00a800f1e8600ec00687771aea1f444bb8c0512ea14d43c0865f12660c9c02f80531a1a036c2cd85c105ed014e482896507c21c8c3dd85b90b6e1cbc3968171083213b402c805280bf1dcc3bb8015001a35d43ba861100ab0b340cd4029801a1dcc0078a8b0eea2a14541803b1cb223642a9897514f6374c37e83bd14f9003e3b98777002a00346ba803b0eea00a43b4876d0ede0be41808011001e1f7c53f8a831cb22a043e88977180a320c61a8ce314f6290c2d180550ffa0d7479a87a10dbe09f202ac029060200440078454805300543b9803b00521eb44518d7880531dcc3bb8015001a35d401d8775005240d44bb8c0500aa017c0758781007635d481a8977180a0484554856d064e039c4bd8c8100f23b3c05f80b10baa31c400e8a7a81632bac61a8abc80f302c41af81e080bf1ddc5548775155e003c02f87730076003400a82ab0eee04843c88aad18462a9202fc777002a1dcc0068d7500761dd481a826512ed01560148777155201363b98777002a00346ba803b0eea40d44bb8941180a2abc61a8dd4805726842b940298eee00543fe8029179a0482014c015001a1ff4026802912523dcc6ee86ff005501363fe877300760f245ec801080531dcc3bb8015001a35d401d8d890fb225dc6878c05009a00a463e8add15b61e5c0af8a7e809b1ff43b98777002a00346ba8775179a3b3c80c86fd1bb900a64bd8c810ffa1dcc3bb8015001a35d43df85d300522b745268ca506ba14dc55d402982be15044bb8c83180a1ff43b98777002a00346ba803b0eea16c460b806300ca2d446ad868d20ee02fc8128e33077d00360878c2f0eea1ddc3b980150052017c00680c1047e013c0d4803b00f23d0c02681b7117e01547a1812d00750156113823f0242039402a89a315b62aec53f8a4d0bbe190417c80c30082045c2a480e905b223b2096c23f08ae0fc2060c00d047e01e40b9404d801a08fc3b9807900ba))))) (q (q (q (ReplayFast.packedGroup 6 0x17400b8503015205da00bc01b01522ad402e801b01763d842598b29002d017600d80bb00ba12e438b83830102006c11e8ab480bb174400d80bb0e16142c23b805d074a055c1c182890fda0bac05981a901531e8c05441038b8a1c6400d80bb056a038c2e281610476006c05d82b501c617140ad850902050ad62e2801b1a2a02ea0bbc177003602ec15a80e30b8a2ca215ac01b0176280c15a4177803602ec0bb801980320ad600b8ab482ef05840ad84bb0e160b5c03384a9004d040e4b384df0e16019a00bc017001a006c05d8b0d02ee02041eb8bdb02061e1c19e8cad151600c45634177801a006c05d82f71619005e00d80bb05ea05dc00b800d003602ec58680b3056a020417bcb2d05ee1e1a15aceaf1771005e00d80bb032206a45dc8017165a02040ab864d056906a60068b0d0f0e0bdc06681a885ef0034586833d15150bd600d80bb0b9e12cc2818f6115690ba60068c6915c504e609c840a840718dc10142e588a614d461c42dd85da00aa11bcc05036500ae01585d70b7507d60fa8236859f14d46b8856c82ef180c7a88f6105060e02029c00d00a61f1a008c011153d00ee01d8b0e814b02940bb42cd8f8e0dec1418d16858f1b242b742c385fe08620f5c1eb01f10ace36686d10d561162155c7f50f822ecc5a8844100f10aa6392801e853b351c14c427d80d61c62138c02d20a9099605a829084af010c118882c849b15f435d420b92761c520dfc02d1bb5055e16e81bf0a16009a035c289050601ac01384ad1086055a0f4c20b03d102061ea808084871cb41fa4089816a022211ac0370399089629287da841700345778343149e082c5558031195a2af2111cde303de04ba105c00d15de0cf454041fd81e60aba0fbc6ad043107a600689c283c3006c0068aef0f961de40f086e1003600343c18aee83c32c1400d8aea82670d64065813283bb082437c8d98836f053c1bf41b38f4624744b489771a1219dc3dd8243099a0b4a0d4cb0d11f229620cfcad50a5e0a72049c58903b2024a0cdc2f90585060603b889882ef02841974173802e00e20b4cd090e5e363a0afc97b1902329455d83bf14f5028e051816f029905760ae837c82ab1d0411182f2808b011402c88e6828f0a5433e4139886a101a09bc72f0e5a01ba09ac72f00dd0486397801e823b34943dd40fb817a0314231408d87ba023205fcf6b1ee6167405f80fb073a305408e8f4115f22b145808aef0c5a0b3c6fb411d82be1e0a07dc0bf1ee6057c2ce870701f61e0c6bc87b7136e2be45628b0115de18b428e87391bee1f442ed85d712f2252414f80c081f73dcc09a8154817f3dac7b98414811732b44f54005979a3dac2ce8f730b0602fc08e8d170c2e18143de80fb01160014398907481f70a0c3858e5107da12dc3be84a0817f2f342c18f6b0b3a3dcc0908fe1073a345c30b8605028e0a0c05f80cf00720dec1fb83f3026d02fe2c1843708be05cc7438edb017e03ec24941218b0604e47b9815f153e13d43c2411d9ed616747b98fe102be022c00285288117022c3e388290ab1022e1ac808b1ed616745e686191a2e185c0a387bd05de05a42ab80cf02e60484013866918760b5c7cf8501023a15ea090c0fd0bee06fc2bd877d024105ce233894a82d30d64743818102d210f4279413986ce022c2ce817306b2012409c87c7087e2eca09cc617028e3b6c0bb8e87027210dc01c4177819e117c76a41739ed61674002408b8c0a28dc045415f8dbe05567b5859d1ee61ae435b8445087a2ecc40483ed0f8e0aa468b41478c2e345c30282810769050e39f820c827f0f3c6e44121884e0482096c06f035504862339040822f29c452b8c5702162b12087c6990d360b02041cd03088a020a075c33f16c5039648288fa81c32ecc7f140d180b22322060c131044902fe5d88668813b1c0404e409981ba117203cd0770d7d017e494805e80d32c1c19e8a8680bf1cdc583405d81c6173a02ac01d0fa9014e1ce8ab2809b0614461403f95f22b8c65a862900362bba015c5bf0b760b2c2ed8090805335ec12b8a70802b2f2c18b400f841e2c82006c00f00522ad4014800d155a00fc083802b001a1dcc0078029002a3d0c3bb8d7500761dd45558aaf097e14d40268aa7012e017c74a8a79016a0d5c18f8385028d013600a8029001e00ac3b98f43009900fe3b98029001e00ac00a8f4300761dd401f8aab00d22aba01fc029148d00ae2a180298ee600540078f430eee00346ba803b0eea00a456e8adb15be139c572802b007e241402981210e4616dc6fb8ae1093a2aec06887192082168c37e804909fe1262029c773002a003c7a1803b0eee00a4572800d15ba35d43ba8adf0056041c39c87d112f632044bc894912ee327401f896506ba139c4d18e791ba601e455d8a7f0a3a1a9417c8d570e5e19ec39681a500e200dc19c834480571ddc014802b14fe1ddc00787730076003456e801509ce1dd456f8f431aea37dc166819b157500ae0148777149a003456e801515b600ac01f8ba90f2e374c565403f8ee600ec3bb801500520034007877515be3d0c6ba8975199d00ae3b9803b0eee0054014800d15ba003c273877515be3d0c6ba8df880531dcc00a800f1e861ddc0068d7500761dd4014805300562c0c01f805d14b20154353405d95f6166c2d183e11bee2b1a01fc00d001e) (ReplayFast.packedGroup 6 0x1eac0dd8327073a1f1c30f83f707e2019c1098e0101c20f2c134827f00b60f0c1bc8ebf06ae25d424e820a80b7016c35c86bf02c2038c1fa8701084641ec01340f9810a005404e81e7001a02ec0d482eb002202a419387ab0d52147c4ba8eab116a25dc4748e47193a0f2417b82f50e4e1c9407c83e706da09cc13a82990432057c0a085eb02da08da07cc3c90f560e143e383f707e2019c10980e104d20dcc0b8815f10ca0a6407c822b1bad08de31b851517f1079e17580bb07da06a204ec09d015106ee11d803f0b49027604e801105fe0bac05d86a9001a00540d487ab010a0bdc11381bb07860f441e78237178a3f6c4f9852f0a6614c42968637126224e410681f300a22fc449d88b111c2215c252826903ce39540bb80291e2e192407b423781761b9417f41bb85fe02ec11382eb1d7e25dc64181ba813b0bfc17580bb001a1b946834015802a0c9a015c227091d005605482eb0f560bdc00a839d0f8e174c1f9805f0c5a00ac613897712f6320c6408237013a0a3e652826e846f02ec1758ee705fd00ae17b862d17e60a3a00ac0a905d608dc01580bb00221f1c1c283ad176605dc222855f0d6e1afc05a86f903f600a400a8e12805708dc05487cb010a0bdc17586c300560dc43e3861f075a0ebc5d983b107de0fec222855f0526055c2368dcd04de3fbc11d429382ee0bac3a180110f56041c1368f2d081a0a4c3138d4312ee327414b402b85ee18b417587430d521b0c11b80110f56021417a87c7184e0e143938725144600ac4ba429787920cec1798b65043608ec16f83ca846f00441758085046d0a3e6fa826e846f345c1d98177046e02ec132800305fd099637c8d64846f0bdc1f9862d1a2e0a5c2e987ab05ea1aa43a1872518d625d445a890512760b744838711079211aa0fac77d007d06c61fb828e82c715fc2218d2f1fba26d41d9838900ca1092042c0850151057e39382a8811f0c1c01f823b05ee00ec1898c6b0ba6057a042c185011e0be40bb8b21072e0d3c007882b02a6018c1938f530f8e021423781f482bf057c23883be811f0be40bb808f02c60ecc1934163830a0be40b18176811f0be40bb8185011e058e4438326811f06a40ab818505f205dc5e182ff067e0e5c17b82eb02c609f45bf803b011e1df40d8823a811f174c17c81770ede1da417580bb044e1b94773808f1fb624c44bb862d17521c4c1f883f70a920f0c132806682c7174c0d482f902ee0c14181830102ae0bdc17582f50f6e1cac394841903c200ec11b877d0176003411382d30c7218dc0b18ebf07860f3c1be805118a6103c5cd80e282c71dbc4bb89751a1e320c4b285490a8e2fac756841102c50b4e3948d4304c225ec1698c810d8908de17c82f705ea08ec01f823718f90a3e1f8806683eb0e0416a81f4810b02140fa828e88df059c1f843ed85ee18b42978a2287970fb41e5802686e31f043df83f1176500ae482893b005616d42d982dc8057241445a83710e2209d4015446d8b322fa2235c76f0b6a0dca16ec7150b6e09d429d82dc88c7233446882310452069a22ec5df0a5e183a22bc6b70d7e1c044b0445182ee2c5c22844558a46167c71b44518ef22a1221bc72300d110d62978de91d39109e266876286831e8c1a0406b940601aa212c5af0c4110862d78622883b16bc30e41678b5e059a20cc5af0c35105e2d784bc83d3173c0f444158b9207a2206c5cb03d1038e07181e882b305640f443ff8c0607a21fcc60703d10fde30581e887eb17140f4415b82b607a20b0c16103d10fce30281e887e318240f443ed8cc207a21f4c65103d10f9632681e887c3192c0f443df8c0207a21eec5fd03d10f5e2fd81e887a712e40f443cb8cba07a21e0c4bb03d10ef625981e8876b1edc00b8d56805f1edc00b87ba8043008401743758bbe13ba124c2fb049105561e7815483fb03d40fe40e180ca038207dc02101f50a3e349828e8047008c1ba42db8e020b6a1d3c6e508a10d1e3d6865e804b00941a343a580460f2a0e9c7f903a50e5638089c086f70f542ff42a38546191a1b2c9eb04dd0d8e4f381a886c3415c01d435f962a05da1aec43912190d6e2e681e886af17440f4435185ee02ec352826e837702ec17f86e503750d2e3d787d4801b003473e419f801a067a034c00d00d10d0e006904c80530034014403f801a00fa026c00d0099045e0068116830b00340c24051801a014206ac00d01a90ce60068666837700340dd4331801a38f2193c00d20410c960068dba862f003483a4313801a3f8217fc00d14e10bde0068af885eb00344db42eb801a2c1a15ac00d06c50a36006880284fb0034586426f801a2b1211ec00d0b5908ee0068ae2840f00342d541a9801a2b520bbc00d1511055e0068a56821300343bf4103801a1c1205dc00d160102ce103900481530034559401b801a006c0f48ae30a6a00fc00b8b0d0a0e16da047c00d19061e140dd4019801a38e200bc0171016006c3d24017801a005c0f487a71e8600643a3826e80d709f438d4019802e07a43d38ab5001a005c0f487a71e86023c38c871b003201ac5e38a8b161a1de44558b0280bb1fe43e14019802e280c0474017803602ec00b801901c60a2c38d8017003602ec00c80e302c2056c0818d4f051a019c01381091639006600b810306c1005e00d80170152006200bc01b0176)) (q (ReplayFast.packedGroup 6 0x25ec01689491902004433f826f0a3a174c2f481a901b21b7c02d40f980da09f417b82f501f20d0c036817704fa0d8417b8029010a005c064823b066e015c06a862d02f2189c137851d05ea08fc0dd86e301761e7c00880fd000106ee396872f00de0e4c1da835312d6258c4a48ba302bd03f6765815d0e92020401381d101fa05840e0415d9d96280c38c83d307820ef404080271ec205720bcc6390c5a1ccc02f87cf02861c6438d83d3077a09a40bc87d7002201ac040873a82f30bd407cc5ef0bda04d206ac26f05ee147413e801705ea03e40b685d30bd217b42ec81a9026a09bc17b851d04fa005c0ba897512f225ec01689491902004406a80d90e66017c39c81430176065c76581bb004d03662c1876300020b847368dcd17ce111406c80cf00ce3d8410241438e82050a0bac13f1a82050c3e8416d81f219ec5fc89190e821cfc5d1872f1a82090a07cc3b50bde19c202bc23b051a0bdc13e801705f2041c11f81c301f2015c1c983b5038a05e40b6817512d225ac4b18d0f113e32744a48ba31166230418a83e70022077419c87d50e66017c1e184070e323d8424e85bb07790776137851d174604fc31b81f310f2215c0c1862d03f60a8c10088c3000e079429f80f70a9e0cd42158e8f02bd03e617b827d05ea041c07c86390e5a1cbc0d240f985ee09f400b8107028225dc4bd8d0b0e5e320413782f70a3a0bd4083823f01aa03e20a0c13f1a821f4439f829481ab09bc17b851d0dbe19dc2e985e90352160c7d5855b173e033a064c26f0a3a0be417a8107047e18cc0ee81410dbe08dc652867d1c1a17a406a81a911363eac3978b9f0d72027c04881fb10a203243dc8314846f24645d1875b11b1050631981dd0a3a050433e891917463c14152872f027e090a0eece9b19760ed20a0c6330a3a035448c88d30e5e03e66528e0d00de02442f4882d118e010c6ac40d597463c14152813f0529022e3a481ba80db022c19e8029028202141a1833700da02b4541406d828201b45f9836280db0cf4042802902821df453f87c906861bec2288a8d00da2a2c00b898f020e0cdc29685e9012e06cc6398c0501a902b60ec859f015901b603680f90f0501b619e834300520214036836282830cf41af878280b73eac5cf805a81f31b7c0a0861901f1050636f83430f8e0ec407c40cb873a0fcc3e3406d995a0d940368783010a00a4024833d08a22a341a183370dbe0d7c07c877d072a07740a081d514fe370c21c809d0196039c7e2834707ee0652036c451151a1ccc72b8e590df61df438d8a7f0f061d7c5e883950282115c541806d0f8e10ac2e988770ced03e6042802906861bb407c83648267167c6b7868f0266048403e4211889e15c2105c0271eda099a0efc5350baa39042a480e703bd063e0ad86e7032a032c1e081e8815b01246b7825903ba02b4230835c80fb163402481f5041604f40138133031e01f2105c0fd03e9014e7098053002107d62c6825883cf01243808f2a828f08ec0c481468243012438085230b3e35bc27e88fc81e714b417c80f306561f4c4bb89751c8e0f6c1088120837b0bd42b4834107be0f941e9835b02b600420ddc3d30e31068e033815b0819067e026818187a60f9420a41738d7603640d1416f87320e6c35d403d8ffe35ac177803c82bf18e431b87cd0f9e1d8c14f82bb0302037a0a8c3bd082904ee09d81bd0d4105061d8810082673c8c0b940f9872a040204ec0490872027416d40d5809207741ca842b0cde390435980e70892125462f80d5070e019c0a8809c81ab19bc12740d18dca1b8417f4085885205dc19d815680b7038c206404d87ba0f7c033401582c20df2006c35502ad0006054800100322f4413e4001800200ec00c827d001a0bac00a87250e4e006413e80010076078404282f70352175402d826f015202ec37181e1035214bc17587350d521ec45eb8b7f073a05dc026819f18b623b4498844d0a92351c07d405b88e2000401d808503c20bac3d8801501761aa4393872500b6158417b81a9033e24c43d886a90a5e23a449e88eb1216230c47685d50e6a0bd4717854901a218bc31580d50012002c25184110b7a1c54369816f057a0a1206ac42b05ea10cc46288c91196016422c80c5197203540bb40d18a5e1ec42db80ef0946034202dc2f70352175429780bb05ea08ec01f83311c5e0a6c48488c300b603bc47684710a920346219816f01a1023e0f082f70476006c0728ec680b700fc13782e5047500560008779007500367b580a8800302141758015035200340008177011e07d43be82f7047603e4296805b085624646e1828e81f308ec2968c7300b623b2047c2f70ba617a413e87c7075a02a2000c00d002a06a417587ab0f960004008801904fa1df404740e18d721adc4b0848d09be1ef420e81870701016e3d58ba311861c243e840018002003437c80190d6e10ac132827d0f9600540d482eb00b639fc4bb8d0f01c2004418985d309be019c6c183f681c30bac00a800d003209f402d86f90d721c947d98177010a0bac73f8977113e07ec0d48daf12ea22d43d58e4705ee0bd43be823b00aa14b41dc80f501e617541ed8248813b0754099405b83521f2c7d9817705d61eac3be83c9011e004202ac2f705ea08ec01f8054801b02a40428015013a079c07c82eb01761aa400687cb0352) (q (ReplayFast.packedGroup 6 0x19bc02180530352015c1898011010a0d0c000862d104225ec6408975116a25dc60287af079209bc28e817705f20bd408380050f8e08ec1c28e9b0a6a0624740867d1c1e0db40a3826b0349015e021806d00a606a402b802904ca345a029c18f06c201b402b804304de00a4034805307ee0fc41328066833f0a0c385808107ea23d2034c7ad0c5a14bc2ea8ca5123a246c48c8d0f120a2e8c2a385b718d61f440ba8431085a13c46c0405380ae063c02180290686067c0218541031e0d84036866f00ae00a40348ce900a60c4c3e3907912ea00441c28f5703d1067e33783130f8e2ecc1d783bd1f6a3cfa02bc18f06c2010c036826f068602ec02b87ff05ee067c00881ab06c6072c18941dd87a602020e5c7b700da05dc17a8085020e00a411f83430ba606ec17581c1123a329431681c587ee0fc407e806683831ce4371851d03820a7c6878d0b190603cc5ad8d47018a0304268842f04ae120a0e0c51d0e721b8c4a3894d1a1e320c0798c8116b60314652867f0c72051443881ca83771c1c00041ab80da0d0c05f800081e7320c68787390dc62d6c2a487670ed637dc31c80f2833f01b4137851d01761ce437187b702ee0be417a8029047e0d0c1e487af1c4225dc4ba89790002343c64188b512921c1c05f8d47053e06ac1b1837306da05c418680c10bce13442a7405780da02ec0c78361008609bc1a1819f070a2ecc1ce801100ae184c3df41ab8ec60a7c00082b705ce1c1c42c827680af130439c86e305ea0bdc28e8e2112ee25d44bc8c83116a25241f3829f00ae0dc20cfc7c10085063e02183431ea601b402183430fea2e5c5eb8bb316a2052626f8079000104b61ec8ef3080e102c3ae8f610c6220fc0c7405d8ef21dec05d8a070475010e021812d068601b413e808500520cdc0a4843707b23bcc02e819f03b21fe43ae840b080e09547b086310d7d067e05d81e104fa09bc17b85d919da315a02ec0bb03c209f4137877b0476017440281d1031e067617b85d919d9063e77983d90ff21d74203808f9ec218c435b405d9de60f6438c849d00ba023a0a4c779008504b6021877900da09f40bb8011005a24c402181e1002e09bc17c82f5010a00a411f80bb0dc60004396872f0e46015c09687330e3609a412888b7117205244b787ef074a23a429a8c56825b004401689310716078417c82f51a8e04b443c8201029209446078253057e0ca41e3888b187a08320a4c0110716078445b88b9113e25bc18a8cdb173a3a7405a85d305ee06a42ca855a828b351c07986ab043104b61c5888d0122094c70b87ee81e7351c36686cb045a0dba02bc6e3029205140a5806f01220e8c6a382190d561134365404380da0214014836100ae010c399805f0e7202ec039c6f90e321adc83c812d00b70994306404380ae0d84036827d002e09bc042802906860cdc03985d300861b7c37180bb025a0d8c2f985df0be2016c0c787d280b700a4042812d06c601b413e801702ee0bd41a1833712ea25ec016801101f2016c034862707c208ec07988ae831f09f42ef83c9031e0042096c5950ab609940ce405b80b6421c20a404380e6015c036827d04de1cbc036827d02ee0d840218975005a00440428343005204b42ef81a9000203f40e7412d80da067a021c5d3010a0d0c0ec806d04fa005c17a8029066e04fc3e887d30a3e189c1e180110356010c287811d0d3e01bc2ca85f306c5010e1e181ab05ea041c11f812d008506ae0ec84c10be23d840d48f9f039d04b62f2818e80870d14153806f0ec620b44a380431a89047609f87d103561f4a039c05700da09bc08e876100da0d840dd85190a2609f400b817705f20bd4042802906860cdc09687d10e460ce44bb897505d60e441c98c83120a01cc04880591a8e1b5c47182cb11dd04b6036836103761464289850f02ee09f43cf8011010a0d0c0ec801705ea00a419b86270c7a190411d85890d3e070407e860d06c601cc0ee81c512622d244b289790e5e1fbc09f812d0fa50776194822d06a60834397839300dd071629786270a320be4368844908e615ec4768d0f01ce2e8c59a8969066a04fc39787ef054d07060368000837701b40bb827d0f3e00440cfc085068600a419b818f81f2000208ec06d02ee09f41b080850686015c00b826f00520cdc04f86e3000201ce05d827d0f3e004400b82f905ea1c1c07c811d0fa20ce44bb897507220e4c396890502f60164435807282f308241198e9880e7238c05d811d0efa08ec29a85b70b7223a420f84a7109a01cc093c0070299047631e80c98efa08ea04fc79f0022076417a8107047e000407c80fd013e03244ba897912ca252467e87ba819304fc3e886410c7e032204fc0010f3e0044391872f0e5a0be417a83c301021f4c1a984e312ee25d44bc8393193a320c482894900de05ec04880590ec6215443588e3068a0ae4038833507c60a2c04f87190e9202ec11486d70596086425380a70b79027e24e8843013e053407b85bd0aca16ea07ec2ef07320a0c09340f983b2035404080f907323e7a07cc1d9009a03641de8f61031e019a06cc2d7004e0fa420a40d587a61c2c0cf40c98e5e1cb403b820d113201bc1738393023a1d8a02bc36100da09f400b826f02ee02141a18029066e0bdc28e80c90476015c06a86270c5a18e431b817901f2083409f897512f2) (ReplayFast.packedGroup 6 0x22c7b5808b017e0bdc01c803b0202077c002862d047614d418b80cb0f5a026c1ce87c702d6174c68b8975036a1c2a045c0bf0072026c04587f5027a05241758779096a0aac0814149817e06a404581e10a5e05dc17c803905fe1ec450d8779017504f67a9809a811702fc0d4817705f20bdc17a803900760404002823b007e022c2ea87ad00d200741378755039602ea080c0bf0001028e11d853505ee379c0d4408b817e00e40a583168073026c05f803900762e5c5eb8bb3073a13640a44039817e000405f808b035200e411d809b17a20bdc01f810101761be46748b9f0146269463e80e702ae0274137907d00d20712080c09b17a200e405f803f05ee022c0d4823b0146269463e892701ce055c1378701173e027435b408b817e022c00040e196fe026a060c7ad0181028e01c80bf035200fc17b823b11f630144bb8b550022028c0e240c18c7a0b3a05cc081081100e605c81bb0ef602fc0008005817e00e417f856100760bdc0bb82f500520be400281a9062e052c18987ad0c5a01a429785d501c209bc36f81cb01761ce411387d1178a0bcc4bb89750d560f4464e8c83120a3c5c36880ef082606b40538462800b02fc01c8317017e00ec17b81df0c5a1eb404d8005073a0c4c0b585d31a2e25ec1418c8102d2329401a826e807302fc04581a9047e1c1c01d82f702ee026c014877d01761ce401c814b002238844bb89791a1e227c4a48e2d027a041c080826f0dc60302080c09b02020e540d840c1817e1ce417a87b70a3a070414f85e7018104f60d4816502ad00e63d6862d00d21f4413789770e02343c35b8b9f0f2e10e40ab80390139035e1a781d501ae04f20acc43d02b1040604d835906e21f1c1d883fd020102fe05f809b02ba00c405c81288297026c0a581b107e205d20efc3f30136022c3e38bb3088a0ef422d41cb8dee1af46e186b90e92110421c8961082e1c7a094c1290f05059606189590c920e140b2419f8362085c0924175833e0f4c38541658f8e07ec2e98164817f02fc6918786817f02e40ae408b813613dc04580be80fb0f2c03e40a38f5a17546a0817510ce028a0b0c7af1c4237cc6ec8301079207aa03ec07d081a058401341c58296071404d414b9e12026a065c0cb013502e604d83ad122d02ae180852f029603a405c80aa815b0d640564003800606ac6f941bb97a2026a07bc23110aa083407b819a83731b5c0fb8906810b18ac04241b5893a3c2a051c52f1752028a066c0cd0641028e4828549014603ba08ac16107d2103204dc115036a00a45f0809a836b1e1c054418f8a4a11040c741ad8f5a18fc27685b6835707b41174045884e01120c8c4d109a631ca0c7c3bd09c1045612e80a8808b01143b140b7816e03a408a418b85fa0b0a0c4c239109105ae3ea83c3059905a6136838082bb00a43c3413b847a156a04dc3770151025e3218210811733a413284451a2e403a042c62f041901f61e9841480db01ac5964053872e022c00acecb0102005401340438e66017c39c815d017500f631e8270805301b4029803b0ef600f419b834300520214021806d00a600ec03e807505ee078413e83630bbe005c0bb82f5020e08ec01f80931d2a0c343dd8cbd12ca070c47d81de812723b45d48d0f1842246c0b4407583c201240ec859f0ff235bc03a813b16a60644210865b0a4a38da03ac59f03b235bc03a809280fb010c27b802880a701b4029800080eb0644080405380da00f413e80850052010c0248343066e014c31380750ba61c0458d83630bd2177c17b80f903b2167c34781b5081901d6029803d008601b4042802906860cdc3808b1b06c601d43be80ad007d01d63808b1b072a09f43e58017009211c40bb82f5066e02ec39c879f002201d43e983c300fa0bdc146803f0c5a163404b81d505b6019c04d8121877a410204bc4070736040203ec70116360e5402481d90b3e06b407c80670eaa048403e823a80eb0be44bb8975190625943978c090e5a1eec00f8091061a232c463814708361dac14c822b0da5014e383806d007a09f43e58017008611c40bb82f905ea02140148343066e014c2b0877d017613dc39c83630fa225dc4ba8d0f19062594016872f18121cb400f809110ca222446583bb118e025c17b85e906720c3418581470ed614c414c822b03e21b4c13c807508b1051e68788e91ede153204bc011120a1c1c07c852f0bbe1b5c1ba854880a701b411d8053012e010c042806d007a09f40bb82f500520d0c19b80ad09ee02ec1b1852d0bbe0d0407c8010812f010c04280530b3e00a40248337068607645a9806d007a09f43e5801702ee02b427b80bb1ee20d8c39c879f0fa200444ba845d01f1014e014804309ee01b417b823b007a09f400b8177010a041c1b1852d0bd2025c2a49027061a32f43dd8c1f028100f61a18053176601b40148085008600f417b847102ee041c19b83950e022c6c5eb806706c60d840b581d50f8e174c1fb81910f5a18b46b788bd0b1a039c11d8eb9077e30140a08c0c80a700a4021870100a504062c68049192207d2029c06500c60404021403d8ffe00f430987db0a4a2eca021c06d0086014c17b8bd10685015e04583bd1e7e07a420a81b90415014e021806d010a0d0c33780530352015c0a387c7176606ec1758005077a1c640f4818b0829051e0c7836100da)))) (q (q (ReplayFast.packedGroup 6 0xbdc01b810d00922fcc137803b00e208ec39182eb007e0c5c28e812502ee0bd4399809700c2055c15a8043194a05b448c81c30aaa3c6a04bcf610e3611144c240718efa012201bc15d05ee01245f9826f0a3a00ec0bb82f5021a1df411d803f05f201c446c897712ea25ec64e8c0512ca32041da872f0cfa383401b81a501e2025c0cd81c680e305740bb80490efa00fc086803b05ee08ec138801117e61be4137806102ae03c40218ca5123a246464e8c051e361b7478b406182ba05dc086803b04e2004428e82f5020e010c652816d123624644b28ba3076a0502021c10d0bb2010a024c15d05ee00ec0bb82f5021a02ec39c804905fe0344030823b11b225dc4ba8c9d1906259411081ff076a1cbc396801f01220d240c582b1033101860ae8049062e0bfc01d80bb0e72049417b8177021a01840ab8071035217a406182f9044e0ad40ea81cb070a0f0c203840516f606da038c06102ba012418b82ff007602ec39c812502ee043415a82f9044e072c1e1807102061c8c17580eb02722dec1be84010d6d03ae601828905a20e0c5bd840a80e305740bb810d006a110c05a826d1a5e174c0ea838506fe053c20240618ac2057402483170176034417f803b0e72049417b817705ea043417c822702aa072c1e183d100c206a42f4808b00e2079431b813680e3089c39c807112ee320c1108ca70e5e1cb435580fb01d501c639c81eb00e207cc08a88cf00d725a464182b280c3018408186b90d6e2584222856680c305740bb82f9021a00d42218e4b016a174c0ea838500c2053c1bf801900d61afc1568e4e8093057401d80bb0e720bdc0bb810d009208ec01f855311b209bc07984f7035103ce2f481f0809308fc0ae815f035201240ab815d02ee030c17b810d0bd200ec05d873905ea0be4045813508e21b8c0f280f302f218e44a3896904a504d6086817705ee17a406182f903aa0e44045803b01760bd4396806f012201c446389771a1e051c2a78531086503ae2f4872d01bf1ce400f806f012201c4463897719060a740a3409d85f60e2c0ea404982ba0bdc086815f035217a411f803b01761ce40bb82f5020e0be4045804904de147437181e50c721cb439781a500de19fc44b891f123225245d180de80930574086872d02ba043417a817700760bdc05d815f03520be4024808b020e02744b18ba3026a01c204ec08b0bd21ce43978115003e1d840388977193a02740d281bb0c6e07bc11683cf0659027631c803702d901c607580708093022c11f8739009225144ba872d02390126238808b0bd21ce44b2872f022a1cb400f8091118e012403889771906351c14c8169028e1aac07d4071827e07ac106404980921c041ac823f00e203ac1e8834512ee25e40e58c9d1292086c197876304c6039c2878209013a079a12ac5d9112906fe0df801082bf05740bb82f9021a0bdc05d84f704de08fc01d873905ea057c0bcc0bb04de1b8c17b851d05ea04344bb897512f232744b2894904aa0ed439783510e5a0d120afc6e30a3a1ce4075813f03d6052c0a481ef02be2514396872f12ca0ed400f4093879a024a02dc17900b61eca08ec13f0e5e0472129c13f04a50956162878884a71cbc08a872d02860472002c35909ee001206fc29f01be1d8a022c20d05c601120c0c57d03b20d647cf8172822b1cbc39681c100dd009e08a8181004d03e61ac80f882670d640ec813284a319141e6834a82671c040994137826e083208ec06f068a04743b1424f876e1e0a124c45f1ac100f601e823a84870be401541ed805a25d445482fb079206fc0d882c503d908f61fc8066812719041a54017802e024a0a3c017028d047600b811c827f005c09f4141802e05020b6c01702d9027e00b8c0a80eb005c04f4055802e0152002c00500e908de00b87ee8467005c21a422f802e1172114c0050849084600284208037001400d4155802e0552105c0171789046e00b811a840b005c1994201802e32f20fbc0170825037e00b80de8043005c01041f5802e158a0f8c017077d07b600b83a883d7005c3a241e9802e1b5a0f2c0171bed077e00b8d8883b7001419c41d5802e076a0e9c0170535072e00b82f2838b005c19841c1802e30220ddc01717f106e600b82d8836b005c67541b1802e39ca0d6c0171435068600b885a81df005c077419f802e2e4200ec0170039066600b88e882eb005c3b8416b802e230a0b4c017120d059600b8d088297005c3e84149802e1f4a09ec0170b6d04ae00b85be824b0014146410d800a09f2080c0050c4903ae00b8d4081c30f4c1ab40cb8f860bc40e98804818b005c32083d10fa902fe0eb80388173005c29781b8814f001413e82f70bd200fc643823a813733747c3408b802e0e4c2f980c503b500e61cd80b8802f005c002c09b17a2001446f809b000a0eb43e3819f013600141d681010f8e174c07080bf007606a417b803905fe0bd429787ad0c5a01a4137808b030a04ac00886df0dee0f240cc882101761ab4355897712ea25ec4be82270e7232746028c83120a32040758dd70da2127c2dc80a7034206b4028846305660b241358d8e811702fc0d482f7000a038401d809b00d209bc316852f075a1f1c2e98497024a23b448c887f03f600e417f809b0a8e152433c842b016a370c4228ba701760cdc1a7822702ae043412540058136) (q (ReplayFast.packedGroup 6 0x4417d8c99013a352c04580bd0d56006c17f872d0045006e0ae82f501761ab400ac6ab047221ec11f82a280130574086801902ba000c0f0810d05ee176405d8009000e08ec676826f02ee13dc17f801502ae338c6498242802b057400182f7000e078408685d9017608ec676826f09ee16642218e4b136a08a403284d909f61afa004c00303c2057408682f70bb202ec0bb8011064a0bec016896912c623ec46080070476006c29a8ec7093a066413786a9088601e417540078ef6000e0ae803b02ee0bd408680270d86000c00a8367006e08ec31e800903521c8c17582f9000e022c02140098006057401d8037002a009c00e810d007a00640ae810d02ee08ec770897512ca08dc397890512ee30145f9826f0c7a14d41b386c30e0e0be4174819902ae002409e849d0e16345430687b2801314d417a810d0ba6178c3d9801f03c6219443a80090896107c2b9812b01ea053201ec03d004e2fcc0ae826f000600ec01b823b0c7a14d417f8015003a19bc0bb810d0e66017c3a0873f05f23944306804502ae010407882e918f2046447d890307a2259445881ef046e21b411a404594061eca021c7070bbe14bc361814b0e5a1cbc4bb8975026205ec0cc8905045e21ac077813d08d2107c0cb81271091001e17c808b0bbe14bc39f87410e6e1ccc11788a912ea06c40a1807710ce04544b4896303322304077813d029a107c0038848807b00540018027003a057401d8177021a00dc11d85350c7a00f413780431dc225dc60282e902ae01140d4805b003101161ac853505f23b844bb8199180a343c31e82f5021a177c3598c73146611d403a4043847e1b0c0bb873300be1d0439f8073047618f429a82f902ae03c417486350182240c1e888b100ee3c5c43e81aa807b04345f980ad03521a0c0ab40378efa009a00ac003004e057401d8177021a00443be803c800705740008027003a000c0228f6101aa0052001c15d006e08ec01386c3007605dc0868317002208fc17d802d115225d41288de3023601dc0c1887d10d609c46ec800302c215940cc88b6806f0074337815d007605dc086856100aa07b4008402782ba00ec0bb82f5021a02ec39c8043035200dc11d852d004e1d54391863d0bbe25d417581db120a1cb43978393027a007c24e83bb20820be427181e9094d009e0ae81770076010c0d48037008e004405d801d021a009c00c823b04de06a429681b50c8a068422986e30e720bd4086804d05fe0be411381550da208344988965022901161ee8044809b09bc0d4823b0a5a06d4313810d01f203f4103804d008a019c0eb81bd1f2501161de80d501b1009e0ae810d003211c40ae81770076010c0d48037008e004411d852d01761ce400e866f05ea043401382ff01a20be411381550116082c0e586ad07a201ac4a3896912ee1cbc08a811b008901ae64e8c831e2e07f4368405187ba063a013c0fd009a063c7b0806702b60b540134047847602ec17a810d05f600b41c5897504a2378c08d822312d2227c0e283110d561ab405e8050806f057402181a9017600740bb8037008e0bfc068806b04de01c4086852f00761ce417a82f9044e0554045820b03961aac35683d1010218fc1068051022a02f45ff4081821a177c01d873905ea052c0ed897707221cb4641801f074e07ba035c15d0176011c06882ff006e158402181a9003a05dc23880710a5e00ec39c82f5021a0be411381550116082c0e586ab0d5a0f44040863f034e0834468806b0229020608685df0a5e00ec39c82f50296076c4bb83910e5a03ec04888c7028d01c60ae810d00320156030805503ba1c2a02ac06100930e646ae4047806e057402180bb003a05dc0868055003206a40ab80c3047e00ec39c82f5021a03f4030852f0bbe011c13786e30a9223b44798d0f0e5a2e8c4a4896903820472023c52f018608fc01d87390cde0bd4086847105f2022c024863f0c8201c40c181f3041a21cc4178115039a011c4b4896310ba06e4074811080e308b41e781ca80c30f8402681510345015611f80370ac2057402181a9017600740bb810d020e04cc17c826f00aa03e400c40558dc60434045803b0e720bd429785df009218fc320805512ee25d444f8c9d190606640f48d470e5a03dc1d287e080ab1b8c39c813f03e6083408a89691a1e320c5ad8144809304342ef852f011600ec39c82f50296076c4bb897507221cb444f819901220e943f080b8808704240ae80bb003a00ec086857d006e05bc02182ff00aa006439c81770092183417c82271aba0f0c0e5405582ba02ec02182ff003a15f401b816f00761ce40bb810d05f205cc11381cb0786357400c4043803a00dc0ae803b01761ce40bb810d05f2010c00c857d02de012407e860c809315f46be8e6d04da1b9c1c080d305061aea021c57d02de07641ac817303020bbc109837b078602040198149039625dc10d8c9d04be026c08f857b0d0e119c067403782ba00ec05d873902ee06fc086401d82ba0bdc0868037035217a401d817705ea01c411d803f05f2029c02a808b003a0f3c1e8814102da08041c8825a806f01240ae82f7007605dc17a810d0a822fcc137851d006e0bfc3788071047600fc02188d912ee25d44bc897b0e5a1cbc44f8d0b180a25944a48c811a7e0ed43b18ca501221ee4463818b061e0914248404382ba) (ReplayFast.packedGroup 6 0x2c40118077007600141378059002606a405d80111c4225d439c86e312ee320c6a38965025e0a64003801d05ed001e03085e9103d001601180610032008c0308015000a02ec01d8739003e06a42ef803105fe0344015823b0c7a3b8405c826112ea1cbc39686ad120a001a015c061004600142c28561017600c406882ff002a007c0d485df0a5e11c401d87390e5e1cb4015807b006600f40ab804b067e017c4bb814900b60f0c220852500da3614249405f80460bfc11380d1193a320c65386d10892301c364405b81621ce409f821d029203141e1820d00923654037403d80ba014c00780a7014612c4124402b80460184058872d0e5e089c39c8011030a3884619820b12ee25d41c786ab1906241403786d1119a07da00fc4f7088600f200ac023017600140848061004600ec39c801900be0144018808b05fe089c0358337067e005c0ab805b010d00160308023016202ec01d873905ee001431685d902961c8c397872d12ee25d44bd8c0519062414640803105fe03441308221000e06a401b801502ae08ec29a8b8503fe027c0e4813d1cde0902003c0b10e7214bc0778171012a0da4176836b0d56077a002c02300c202c417b80bb00761ce400381a90bd2000400f823b007e2364002826112f6343c602817f0e5e320463e8d8e803f0184011800703520bdc23880bb00761ce4397872d00620bfc06882270056055c19f806b00f60f2c03e8099003e061c03381dd06ad01ae0118011030a224a015c023007602ec0838053005601ec05383cb013100ae0118061016217a439c8011030a3884619838f01be25dc0488c9d10a2375c050806a800f018401182f7017600ec39c803702ae001c11d803f11b203c44bb8c9d180a15b43b7802b09ee0bfa041c0230022061451f88b102e9019e041837d02b6314c0478066817333cc0a5400180460002058c02305e90186011810c80bf0154030805f01d902661de81211a2a0d5c25480e2810315f404c824c80cb019402d808080f70f5414480b0800701ec001406d80da000a002c005036502de0028204801f003c00140b39f12000a058ce55000502b60898002814f20ac00140a382a6000a04ecc4f0005026e5e3800281331a7400140978d62000a04ac0050611023e1488002811b0a84001408b9efe000a043c50d0005020e1d0800281033bd4001407f9896000a03bcbc3000501d6596800280e70c8c0014071863e000a035c005018d017e1cf800280bb0e5c001405b842e000a02cc2150005015e1a6800280a70d3c001402d80a6000a011c78700460ddc0018fb3024500a600181d9189e312c2c480d70f3a05f2011c0230f0e348c011802d0251009e0018589042a076401486bf09b6137c21d869f019a00cc14380b2803b000c00e8026809b094411140238086093c001891700463dfa01ec0031fba1adc35f8f890c1a157c2ac807f01320c6418d84b10079011e04a8002807b043c42f400b80061ac401e804700ce002c14086d903f10116001803d1efe0114023800b17361b6406e80b103f1011e0018f89013208f42af404580061ae47d586b1189e083c03f83f90efa143409d40439f66000a01ec06507fe015a00dcf3f0d6e135c00d40378006036c2cc8bce806b177c2978b9280632f84001402d8062000a014c003004f3dfc48b4023888234aa00ec3dd00c600741de9041010e0f94336835a8017000c222843d0d6a002a010c00307ae075c1d580dd032a157c5cd8158803f000c0338101189e3e242068485091603fa00ec065077a3cfa00dd079020a111a00bc31d000500560b180028027020c001400b80fe41ba004c003069e160c30a40078006110c01a809907fe10fa002c3070007000c0ae80a8800700a4001877902ba02ec00181e102ee0434003877b047614d417c800905d63a8c0d6893105fe0174137800509ee00542ef81a880130574003800300260f640f080bb0ef608ec29a87f902ee043402480090352177c00a81d900163bcc3ae82f1002e1024081808e802f167c0ec87f903c21d7417884550d4238dc05f84dd042100560d482f90476055c61b80f111da2cd461082c702d5002e3fc81d906b204b2004c01300060f640ae8007009205dc17c80bb0ef608ec306801503c214d405d80090cca240c08b88b10016073a00ac00302ba04340bb82f903c21dec11d85350cde0bd407e860d039e00240ab88fb120625940f4816910c622c439782370d5a1cb417c806f012221bc10c8235016d004e0ae810d0032057400880bb002606a40ae817705f604341c580030ef608ec0f085df005a22a417a82331d3a326404e86ab0d5a25a405e8231002a0bfc068822716c60f141e383a300d50056356815d05ea0052009c15d0006001c0868177005a23ec454838b05f6078405d877b047614d417a80090c1a002c0ab80f100262d940cd8f17078e08ac1578c4280171fe405d81d900160bfc5b183c30b521ae435f84430205002e3fc82ef011a35ac40284c28013078429a87f90cca09bc2298c4302ae07642ca81cf00ca06ba003c15d0176000c0f0817705ea043417b85d9001206a400d8367000e08ec01f8ced0016321c00b400b807e08ec0d4852f021a0bdc2ec82f51d6e028c8138b5b0e5a1cbc02c88c90866002c33a80e50041006e00181e102ba00240d4852f021a0bdc2ec80bb02ee))) (q (ReplayFast.packedGroup 5 0x4400382ff0efa08ec007826f001606a429681a10012327474f815720fa000c36a8719077a41e405980868017000c010800a801f008c001800705fe1bdc5f98051013a06a4043852d02ae0cfc3b28da50c863274004400d80c2008c01d801105ee00342ec862d104225dc4bd8d0f19020a3c011800300c21bdc5f9803503510036030802305ee00ec008800d04de003c0d485e9002608ec01f8e3316a9004e3be8002801f0114001400d8006008c03086f717e61df40d4823b08ca2d52004c061016225a44bb804c800f010c00140058d86000e01180a900c2008c00c8023000a078405d800305fe002411d8535000e09bc081810b013a055c029807f001a1fe402381d9015a006a006c023033a0182003c02304760bfc11381e108e200340d480070ff2003c0ab801300ba0f6403d80490195004e030802301e20cfc2ef8535044e00440418a3f0d5a1aac4548ba9015631cc0c88024801f1fe402981d9015a003c0458441044a136403c400f8582005a003c02300c202c40f082ff044e00340d4823b01a20bdc01f800702ae0cfc0788ce307d623fc4818c051d3a1cb441188b102ca091c51f8094800f008c06882ff03c2041c029800700ba026c1ec807b001e029c0328071015e0bc4031840303a2059a003c02305ee00440c28023016201840e981a90bbe1cbc39680070d5a0bb404f8909120a242c6878c05123625b40fa8d8e801b008c03080b1047614d400f803705ee00fc0ab85d918d20cfc0788903180a0fac458891d0e5e1cb451f81c9012a00ba004c77b0009001e03080b10e5a1cbc29785d9041608cc0cc87330e7a0e3c484871900de1274042813c800700140118061002606a40f085df00b2015c00b8003070a02d45ff802e800b008c03080190046001c05d800504de1b8c01d873900120bfc113800d0cd608ea006c02300c2001405d826f000e0024081809d05fe089c02786e300761ce400681a9002a14bc2ef806900ba0bdc00e807507863c840a4401d803a01c40148c52803b008c03081a904de0cdc029815718a6010403981fb049622045d48034801b008c030808104aa0bda004c0610162008c371803b0e7201dc02b8013002206a471083c90bbe01a44bb827b18660bdc6878c8304760e346a380270019001e01180610032042401180bb000e0bfc113800502060274027803b0e7200240d4801500aa01ec09283cb00fa0bc404c8101031a061c0708038802b008c03080b10176089c002826f00761ce4008806b1c420cdc19f897512f225ec0ab896512923204014835105ee0b8c2f48203194900260118009012e055c1fc833f00d601ec03e400780c2) (q (ReplayFast.packedGroup 3 0xec05480b100c2008c002805d002608ec003863d0a6a00240d485df016e343c6028c7d02ae014c73d80708013008c003801304760014046815701e218d41a383c30e6601b2003c003005a00160018779004602a40118061007600441e48185000e0034004800b035214bc007826f002a343c6028199000a0764029801304763af474a80e7011100160118061000a02c41e48015193a343c2ef852f000e0bfc3838157067e3a542a38df3014a10b410f8188802b0184058896912ee067c0498222801f008c03080030352177c29786f70026248c11d400b8046000c00382ff008e055c0c980c88013000c011800d0076) (ReplayFast.packedGroup 0 0x400187790046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h114 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3309,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z868 u50 50),Z3977,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1633,Z2359⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,(R Z1824 u44 44),Z2462⟩,⟨⟨(R Z524 u91 91),Z3722,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4155,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1997 71),(R u114 Z2689 114)⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),Z2252,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3333,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3995,Z902,Z902⟩,Z1661,Z2379⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,Z2484⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,(R (R Z1319 u89 89) u122 122),Z2038,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2268,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z955,Z4015,Z955,Z955⟩,(R u114 Z1731 114),Z2398⟩,⟨⟨Z434,Z3620,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4107,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z583,Z3823,Z583,Z583⟩,(R u27 Z1384 27),Z2117,(R u56 Z2815 56)⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1533,Z2304,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,(R Z4035 u32 32),Z999,Z999⟩,Z1775,Z2421⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨Z1163,Z4127,Z1163,Z1163⟩,(R Z1952 u118 118),(R u56 Z2652 56)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R Z1423 u91 91),Z2170,(R u56 (R u54 Z2871 54) 56)⟩,⟨⟨Z790,Z3957,Z790,Z790⟩,Z1576,Z2336,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3315 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z875 114),Z3981,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1637,Z2363⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,Z1837,Z2468⟩,⟨⟨Z528,Z3737,Z528,Z528⟩,⟨Z1275,Z4160,Z1275,Z1275⟩,(R u71 Z2003 71),(R u54 Z2701 54)⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2256,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3341,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3999,Z911,Z911⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨(R u1 Z386 1),Z3574,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),(R Z4092 u32 32),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨Z565,Z3769,Z565,Z565⟩,(R u27 Z1327 27),(R Z2061 u120 120),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,Z2272,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z187,Z3403,Z187,Z187⟩,⟨Z974,Z4020,Z974,Z974⟩,Z1746,Z2406⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,⟨Z1132,Z4112,Z1132,Z1132⟩,(R u6 Z1918 6),Z2610⟩,⟨⟨Z596,Z3829,Z596,Z596⟩,Z1391,(R (R Z2140 u44 44) u58 58),Z2844⟩,⟨⟨Z752,Z3942,Z752,Z752⟩,(R u27 Z1547 27),(R (R Z2323 u105 105) u125 125),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,Z1795,Z2432⟩,⟨⟨(R u27 Z477 27),Z3701,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1190,Z4132,Z1190,Z1190⟩,(R u7 Z1967 7),Z2656⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1431,Z2188,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z802 1),Z3961,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1585 u91 91),Z2341,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3987,Z882,Z882⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z4078,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1846,Z2472⟩,⟨⟨Z548,Z3753,Z548,Z548⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2016,(R u54 Z2710 54)⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2260,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4005,Z925,Z925⟩,Z1704,Z2387⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),(R Z4097 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨Z572,Z3786,Z572,Z572⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2072 57),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,Z2280,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3415,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z4024,Z984,Z984⟩,Z1752,Z2412⟩,⟨⟨Z453,Z3651,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2619 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3835,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1414,Z2154,(R Z2853 u120 120)⟩,⟨⟨Z771,Z3947,Z771,Z771⟩,(R u27 Z1553 27),(R (R Z2328 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3471,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1015,Z4045,Z1015,Z1015⟩,Z1799,Z2437⟩,⟨⟨(R u27 Z484 27),Z3710,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R Z1212 u120 120),Z4138,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u7 Z1974 7),(R u56 Z2666 56)⟩,⟨⟨(R u6 Z641 6),Z3880,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1453,(R (R Z2195 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z814,Z3967,Z814,Z814⟩,Z1619,Z2346,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3991,Z892,Z892⟩,(R u1 Z1653 1),Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4082,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1850,Z2478⟩,⟨⟨(R Z552 u44 44),Z3758,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1309,(R u56 Z2023 56),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z3914 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1509,Z2264,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z4011,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u114 Z1722 114),Z2392⟩,⟨⟨Z425,Z3596,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,(R u27 Z1377 27),(R u57 Z2080 57),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2299,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3432,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4030,Z995,Z995⟩,Z1768,Z2416⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1940 70),(R u123 Z2629 123)⟩,⟨⟨Z613,Z3841,Z613,Z613⟩,Z1418,(R (R Z2164 u105 105) u122 122),Z2858⟩,⟨⟨Z784,(R Z3953 u32 32),Z784,Z784⟩,Z1564,Z2332,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),(R Z4050 u32 32),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1820 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4144,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u71 Z1988 71),(R u114 Z2677 114)⟩,⟨⟨(R u6 Z648 6),Z3884,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R u123 Z2215 123),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3973,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1624,Z2354,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3311 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z870 u50 50),Z3978,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1634,Z2360⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4055,Z1039,Z1039⟩,(R Z1825 u44 44),Z2464⟩,⟨⟨(R Z525 u91 91),Z3724,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4156,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1999 71),Z2693⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),Z2253,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3335,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z3996,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4089,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1869,Z2485⟩,⟨⟨Z561,Z3763,Z561,Z561⟩,(R (R Z1320 u89 89) u122 122),Z2042,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,Z2269,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,⟨Z957,Z4016,Z957,Z957⟩,(R u114 Z1733 114),Z2399⟩,⟨⟨Z437,Z3629,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4108,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨Z586,Z3826,Z586,Z586⟩,(R u27 Z1385 27),Z2122,Z2817⟩,⟨⟨Z739,Z3939,Z739,Z739⟩,Z1534,Z2306,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4036,Z1001,Z1001⟩,Z1778,Z2422⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R u56 Z1170 56),Z4129,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1958,(R u56 Z2653 56)⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R Z1425 u91 91),Z2181,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,(R Z1581 u91 91),Z2337,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3316 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3982,Z876,Z876⟩,Z1638,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,Z1839,Z2469⟩,⟨⟨Z530,Z3739,Z530,Z530⟩,⟨Z1280,Z4161,Z1280,Z1280⟩,(R u71 Z2004 71),(R u54 Z2704 54)⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2257,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z4000,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1693,Z2384⟩,⟨⟨Z391,Z3575,Z391,Z391⟩,⟨(R u70 Z1091 70),(R Z4093 u32 32),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨Z566,Z3773,Z566,Z566⟩,(R u27 Z1328 27),(R Z2063 u120 120),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,Z2273,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z188,Z3408,Z188,Z188⟩,⟨Z975,Z4021,Z975,Z975⟩,Z1748,Z2409⟩,⟨⟨Z448,Z3642,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,Z1395,(R (R Z2141 u44 44) u58 58),Z2845⟩,⟨⟨(R Z760 u32 32),Z3944,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1549,(R (R Z2325 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1006,Z4040,Z1006,Z1006⟩,Z1796,Z2433⟩,⟨⟨Z478,Z3703,Z478,Z478⟩,⟨Z1191,Z4134,Z1191,Z1191⟩,(R u7 Z1968 7),Z2657⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,Z1434,(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1586 u91 91),Z2342,(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z884 114),Z3988,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3543,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z4079,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1847,Z2473⟩,⟨⟨(R Z549 u44 44),Z3754,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1293 u58 58),(R u56 Z2017 56),Z2713⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2261,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4006,Z928,Z928⟩,(R Z1716 u50 50),Z2388⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3589,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1105 u118 118),(R Z4099 u32 32),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1886,(R Z2511 u50 50)⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,(R (R u27 Z1347 27) u59 59),(R u57 Z2074 57),Z2806⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2283,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3417,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4026,Z986,Z986⟩,Z1754,Z2413⟩,⟨⟨Z454,Z3652,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2620 u59 59)⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,Z1415,Z2156,(R Z2854 u120 120)⟩,⟨⟨Z775,Z3948,Z775,Z775⟩,(R Z1558 u32 32),Z2329,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3472,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1800,Z2439⟩,⟨⟨(R u27 Z490 27),Z3712,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1213 u120 120),Z4139,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨(R u6 Z642 6),Z3881,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1454,(R Z2196 u59 59),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1620,Z2348,Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3992,Z898,Z898⟩,(R u1 Z1655 1),Z2376⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4084,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1851,Z2479⟩,⟨⟨(R Z553 u44 44),Z3759,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1312,(R u56 Z2025 56),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,Z2265,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z4012,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u114 Z1725 114),Z2393⟩,⟨⟨Z428,Z3602,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4103,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨Z578,Z3803,Z578,Z578⟩,(R u27 Z1378 27),(R u57 Z2081 57),(R u56 Z2812 56)⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2300,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3433,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z996,Z4031,Z996,Z996⟩,Z1769,Z2418⟩,⟨⟨Z463,Z3658,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,Z1419,(R (R Z2166 u105 105) u122 122),(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨Z786,(R Z3954 u32 32),Z786,Z786⟩,Z1569,Z2333,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3495,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,(R Z1821 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨(R u57 Z1223 57),Z4145,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1991 71),Z2683⟩,⟨⟨(R u6 Z650 6),Z3885,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z845,Z3974,Z845,Z845⟩,Z1628,Z2356,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3312 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z872,Z3979,Z872,Z872⟩,Z1635,Z2361⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4057,Z1041,Z1041⟩,Z1828,Z2465⟩,⟨⟨(R Z526 u91 91),Z3733,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4157,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z2000 71),(R Z2698 u120 120)⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2254,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3337,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3997,Z905,Z905⟩,(R u65 Z1673 65),Z2381⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4090 u32 32),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1874 u5 5),Z2486⟩,⟨⟨Z562,Z3765,Z562,Z562⟩,(R Z1321 u122 122),Z2048,(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2270,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z963,Z4018,Z963,Z963⟩,(R u114 Z1736 114),Z2401⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4110,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2606⟩,⟨⟨Z590,Z3827,Z590,Z590⟩,Z1389,Z2124,Z2823⟩,⟨⟨Z743,Z3940,Z743,Z743⟩,(R u27 Z1545 27),Z2311,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1780,Z2424⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,⟨(R u56 Z1176 56),Z4130,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1962 7),(R u56 Z2654 56)⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u91 91),Z2183,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1582 u91 91),Z2339,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z878 114),Z3983,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1639,Z2366⟩,⟨⟨Z315,Z3521,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1841,Z2470⟩,⟨⟨Z538,Z3746,Z538,Z538⟩,⟨Z1281,Z4165,Z1281,Z1281⟩,Z2005,(R u54 Z2706 54)⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2258,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z4003,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1695,Z2385⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),(R Z4094 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨Z568,Z3774,Z568,Z568⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2067 57),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2274,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z189,Z3410,Z189,Z189⟩,⟨Z976,Z4022,Z976,Z976⟩,Z1749,Z2410⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u54 (R u6 Z1921 6) 54),(R Z2616 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3831,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1412,(R Z2142 u58 58),Z2846⟩,⟨⟨(R Z763 u32 32),Z3945,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1550,(R Z2326 u125 125),Z3227⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1009,Z4042,Z1009,Z1009⟩,Z1797,Z2434⟩,⟨⟨(R u27 Z480 27),Z3707,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1194,Z4135,Z1194,Z1194⟩,(R u7 Z1971 7),(R u56 Z2664 56)⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1450,(R (R Z2193 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z808 1),Z3963,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1614,Z2343,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z886 114),(R Z3989 u32 32),(R u114 Z886 114),(R u114 Z886 114)⟩,(R u1 Z1649 1),Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z4080,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1848,Z2475⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),(R u56 Z2019 56),Z2726⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,(R Z1502 u32 32),Z2262,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4009,Z931,Z931⟩,(R Z1718 u50 50),Z2389⟩,⟨⟨Z421,Z3591,Z421,Z421⟩,⟨Z1110,(R Z4100 u32 32),Z1110,Z1110⟩,Z1889,(R u114 Z2583 114)⟩,⟨⟨Z575,Z3789,Z575,Z575⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2076 57),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2294,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4027,Z990,Z990⟩,Z1760,Z2414⟩,⟨⟨Z457,Z3653,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1935 70),(R u123 Z2625 123)⟩,⟨⟨Z610,Z3839,Z610,Z610⟩,Z1416,Z2158,(R Z2855 u120 120)⟩,⟨⟨Z777,Z3951,Z777,Z777⟩,Z1562,Z2330,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3479,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z4047,Z1022,Z1022⟩,Z1802,Z2450⟩,⟨⟨(R u27 Z493 27),Z3713,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1214 u120 120),Z4141,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u7 Z1977 7),(R u114 Z2675 114)⟩,⟨⟨(R u6 Z644 6),Z3882,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R u123 Z2202 123),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1622,Z2351,Z3294⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z899,Z3993,Z899,Z899⟩,(R u1 Z1656 1),Z2377⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2482⟩,⟨⟨Z554,Z3760,Z554,Z554⟩,(R (R Z1317 u89 89) u122 122),(R u56 Z2028 56),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,Z2266,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z4013,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u114 Z1727 114),Z2394⟩,⟨⟨Z431,Z3610,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4104,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1900 u69 69),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z579,Z3805,Z579,Z579⟩,(R u27 Z1379 27),(R u57 Z2083 57),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2301,Z3200⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3434,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z997,Z4032,Z997,Z997⟩,Z1773,Z2419⟩,⟨⟨Z466,Z3660,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),(R Z2643 u113 113)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1420,(R (R Z2167 u105 105) u122 122),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨Z787,Z3955,Z787,Z787⟩,Z1570,Z2334,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3505,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1822,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4146,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1993 71),(R u114 Z2687 114)⟩,⟨⟨(R u6 Z651 6),Z3886,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u89 89) u125 125),Z2250,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z847,Z3975,Z847,Z847⟩,Z1629,Z2357,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3314 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3980,Z873,Z873⟩,Z1636,Z2362⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4058,Z1043,Z1043⟩,Z1836,Z2467⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,(R u71 Z2002 71),Z2700⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,Z2255,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z3998,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),(R Z4091 u32 32),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),Z2487⟩,⟨⟨Z563,Z3767,Z563,Z563⟩,(R u27 Z1325 27),(R Z2060 u120 120),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2271,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z164,Z3390,Z164,Z164⟩,⟨Z973,(R Z4019 u32 32),Z973,Z973⟩,Z1741,Z2404⟩,⟨⟨Z442,Z3635,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4111,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u54 (R u6 Z1915 6) 54),Z2607⟩,⟨⟨Z592,Z3828,Z592,Z592⟩,Z1390,(R (R Z2138 u44 44) u58 58),Z2843⟩,⟨⟨Z746,Z3941,Z746,Z746⟩,(R u27 Z1546 27),Z2317,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,Z1783,Z2430⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨(R Z1184 u32 32),Z4131,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1965 7),Z2655⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2185,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1583 u91 91),Z2340,(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z880 114),Z3984,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1640,Z2367⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4077 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1842,Z2471⟩,⟨⟨Z541,Z3749,Z541,Z541⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2011,(R u54 Z2707 54)⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2259,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4004,Z921,Z921⟩,Z1698,Z2386⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),(R Z4096 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨Z569,Z3784,Z569,Z569⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2070 57),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,Z2276,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z977,Z4023,Z977,Z977⟩,Z1751,Z2411⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1413,(R (R Z2143 u44 44) u58 58),Z2847⟩,⟨⟨Z769,Z3946,Z769,Z769⟩,(R u27 Z1552 27),(R (R Z2327 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3470,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1798,Z2435⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,⟨Z1200,Z4137,Z1200,Z1200⟩,(R u7 Z1973 7),(R u56 Z2665 56)⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1451,(R (R Z2194 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z811 1),Z3964,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1617,Z2345,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z889 114),(R Z3990 u32 32),(R u114 Z889 114),(R u114 Z889 114)⟩,(R u1 Z1650 1),Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,Z1849,Z2476⟩,⟨⟨(R Z551 u44 44),Z3757,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),Z2022,Z2742⟩,⟨⟨Z686,(R Z3913 u32 32),Z686,Z686⟩,Z1508,Z2263,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4010,Z937,Z937⟩,Z1721,Z2390⟩,⟨⟨Z424,Z3593,Z424,Z424⟩,⟨(R u7 Z1113 7),(R Z4101 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z576,Z3791,Z576,Z576⟩,Z1375,(R u57 Z2078 57),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2297,Z3158⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4029,Z992,Z992⟩,Z1763,Z2415⟩,⟨⟨Z459,Z3654,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨Z612,Z3840,Z612,Z612⟩,Z1417,Z2161,(R Z2857 u120 120)⟩,⟨⟨Z781,Z3952,Z781,Z781⟩,Z1563,Z2331,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3488,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1803,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z496,Z3715,Z496,Z496⟩,⟨(R Z1215 u120 120),Z4142,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u7 Z1978 7),(R u114 Z2676 114)⟩,⟨⟨(R u6 Z647 6),Z3883,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R u123 Z2206 123),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1623,Z2353,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3331,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),Z3994,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1659 1),Z2378⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4087,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1857,Z2483⟩,⟨⟨Z555,Z3761,Z555,Z555⟩,(R (R Z1318 u89 89) u122 122),Z2033,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2267,Z3098⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨Z951,Z4014,Z951,Z951⟩,Z1730,Z2396⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4105,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,(R u27 Z1383 27),Z2086,(R u56 Z2814 56)⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2302,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3436,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4034,Z998,Z998⟩,Z1774,Z2420⟩,⟨⟨Z468,Z3661,Z468,Z468⟩,⟨Z1158,Z4126,Z1158,Z1158⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1421,(R (R Z2168 u105 105) u122 122),(R u56 Z2865 56)⟩,⟨⟨Z789,Z3956,Z789,Z789⟩,Z1575,Z2335,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3508,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,(R Z1823 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z521 u91 91),Z3721,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1226 57),Z4153,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1994 71),(R u114 Z2688 114)⟩,⟨⟨(R u6 Z653 6),Z3896,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2251,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z856,Z3976,Z856,Z856⟩,Z1631,Z2358,Z3306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
