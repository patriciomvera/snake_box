import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438535 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16040943823) (lf 286739) (lf 286739)) (node (lf 95668787273890) (lf 3359091) (lf 95668787273890) (lf 95668787273890)) (lf 9298010295745849426076) (lf 136903761928345)) (node (node (lf 86321931657363) (lf 208915598770236) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644359235) (lf 1144037465621479582)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 837768498751226002) (lf 139652607492186) (lf 837768498751226002) (lf 837768498751226002)) (lf 128107668906183) (lf 130307497435301)) (node (node (lf 123708011454617) (lf 3227975) (lf 123708011454617) (lf 123708011454617)) (lf 1116998273120764056) (lf 14966989007) (lf 61030211084363))) (node (node (node (lf 13423149193) (lf 16040960209) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222823) (lf 3375485) (lf 101716705222823) (lf 101716705222823)) (lf 8523341871) (lf 12765570287955624935450)) (node (node (lf 1677910035) (lf 140204310388959) (lf 1677910035) (lf 1677910035)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 123709958062288)) (node (node (lf 10805813397) (lf 3211559) (lf 10805813397) (lf 10805813397)) (node (lf 103916265447573) (lf 136355146301546) (lf 103916265447573) (lf 103916265447573)) (lf 1663051) (lf 135805726957799)) (node (node (lf 11208532131) (lf 3391829) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 14027448521) (lf 131407411962059))) (node (node (node (lf 13825851550) (lf 811059) (lf 13825851550) (lf 13825851550)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260913) (lf 68725718605909)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040583343) (lf 1638472) (lf 16040583343) (lf 16040583343)) (lf 954875284611965122) (lf 106993846205060452603936802)) (node (node (lf 10805829787) (lf 3309873) (lf 10805829787) (lf 10805829787)) (lf 4362543157) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 55528894341157) (lf 3408225) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 14698569923) (lf 68726792429613))) (node (node (node (lf 14161207443) (lf 206716307046456) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 109962437656616) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171377) (lf 53332690034719)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 12953460905) (lf 138552693194836) (lf 12953460905) (lf 12953460905)) (lf 126457663258823) (lf 55531981545509)) (node (node (lf 35736342732825) (lf 3178813) (lf 35736342732825) (lf 35736342732825)) (lf 35737953443865) (lf 15906480325) (lf 15638257833)) (node (node (lf 1026919682362613922) (lf 3342697) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 103916399665325) (lf 119311307415701) (lf 16980484269)))) (node (node (node (node (lf 1335443) (lf 16040911023) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 3506547) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 1117012018828214424)) (node (node (lf 117108525670547) (lf 2072812) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 53332690051153)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (node (lf 29140480991253) (lf 136354475212896) (lf 29140480991253) (lf 29140480991253)) (lf 114912455598217) (lf 1062975421309026468)) (node (node (lf 1008911880453079192) (lf 3457353) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 34638710399027) (lf 16040714443) (lf 59930564976683))) (node (node (node (lf 147339658756124) (lf 16040730801) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222821) (lf 3473789) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 86871620378770) (lf 140204243271902) (lf 86871620378770) (lf 86871620378770)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (lf 11953940561512800755778) (lf 1013431976446263456)) (node (node (lf 1302559) (lf 3457321) (lf 1302559) (lf 1302559)) (node (lf 846777897163571348) (lf 139654620758136) (lf 846777897163571348) (lf 846777897163571348)) (lf 12175256455500821782594) (lf 135805726941383)) (node (node (lf 11476983971) (lf 3539285) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 15101206733) (lf 1071986469458690250))) (node (node (node (lf 3422724115) (lf 2023635) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 1245208) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738221944865) (lf 53332555767885)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 126457259802696) (lf 35737416605737) (lf 35737416605737)) (lf 1026937276964864197) (lf 15369789603)) (node (node (lf 10671579287) (lf 3473717) (lf 10671579287) (lf 10671579287)) (lf 4362543145) (lf 7315497035) (lf 57731273269289)) (node (node (lf 95119098552483) (lf 3260771) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977629) (lf 51132995625029) (lf 16980484331))) (node (node (node (lf 1220629) (lf 136905775456473) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 123156577386536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 69825364451359)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857203) (lf 1867876) (lf 3959857203) (lf 3959857203)) (lf 44535120453641) (lf 13134568226422340206660)) (node (node (lf 10625612834976808796184) (lf 3211583) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288703145) (lf 5436465223) (lf 16712016101)) (node (node (lf 2751782947) (lf 3457387) (lf 2751782947) (lf 2751782947)) (lf 139100906021021) (lf 972894631594852500) (lf 1957999)))) (node (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3408249) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8523358271) (lf 52233044189211)) (node (node (lf 117110136316053) (lf 16980476092) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 14161633475) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 128658162139236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107668971721) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3260747) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051498) (lf 8781650092566125297862) (lf 13355938164705535475754))) (node (node (node (lf 13691617436) (lf 15638077617) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160329) (lf 3383707) (lf 128105521160329) (lf 128105521160329)) (lf 140200551866543) (lf 122060489179290)) (node (node (lf 1253401) (lf 1148553160883421374) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 7181475939)) (node (node (lf 6375612447) (lf 3244331) (lf 6375612447) (lf 6375612447)) (lf 4228325415) (lf 120410282221763) (lf 9076870068535266394310)) (node (node (lf 8338730055520019054755) (lf 3490139) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844155546) (lf 6107603027) (lf 1071985919098699946))) (node (node (node (lf 5570224147) (lf 1728691) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 126454038577176) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238511067168) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3211529) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783085) (lf 139651399532616) (lf 106114751783085) (lf 106114751783085)) (lf 1468216364308684866) (lf 15772442819)) (node (node (lf 14966579351) (lf 3408183) (lf 14966579351) (lf 14966579351)) (lf 8120639529) (lf 6241755205) (lf 66527500509225)) (node (node (lf 125905692565667) (lf 3457381) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 1531274456545771588) (lf 130307900350669))) (node (node (node (lf 46732801122323) (lf 136905708339416) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 136350717116456) (lf 4094009387) (lf 4094009387)) (lf 869299194036617376) (lf 140202833862875)) (node (node (lf 120407194837147) (lf 3277077) (lf 120407194837147) (lf 120407194837147)) (node (lf 417827) (lf 2064508) (lf 417827) (lf 417827)) (lf 12101532526851584983048) (lf 13134568226422339960868)) (node (node (lf 106113677910173) (lf 3440961) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 6375989323) (lf 136904835899561)) (node (node (lf 6912548903) (lf 3244397) (lf 6912548903) (lf 6912548903)) (lf 139101174472877) (lf 136904298930389) (lf 69826438324303)))) (node (node (node (node (lf 145140367032329) (lf 140203773452495) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121824421) (lf 3506553) (lf 97318121824421) (lf 97318121824421)) (lf 4228341791) (lf 52232909905947)) (node (node (lf 954862087250813074) (lf 210015244632126) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 123710025179345)) (node (node (lf 6241624093) (lf 3178789) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447603) (lf 128658296356966) (lf 103916265447603) (lf 103916265447603)) (lf 8560226109437932765320) (lf 13208364209916567371814)) (node (node (lf 3422871587) (lf 3178833) (lf 3422871587) (lf 3422871587)) (lf 11584834533905444192282) (lf 1513254010252525640) (lf 131407546245323))) (node (node (node (lf 148439304618014) (lf 130857723101360) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 3506559) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019871287689374) (lf 53332555817037)) (node (node (lf 18143619751945) (lf 3219847) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 6913024067)) (node (node (lf 4228112407) (lf 3178801) (lf 4228112407) (lf 4228112407)) (lf 1396146674166186006) (lf 129206509461699) (lf 9076870068535266164902)) (node (node (lf 55528894275619) (lf 3277151) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 6107586579) (lf 59930565189677))) (node (node (node (lf 10403094675) (lf 17114783975) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421857) (lf 105181121531399715324264476)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953460911) (lf 125358553464916) (lf 12953460911) (lf 12953460911)) (lf 127007486189767) (lf 57731139264581)) (node (node (lf 35736342749213) (lf 3359035) (lf 35736342749213) (lf 35736342749213)) (lf 66524816023605) (lf 13758980293) (lf 128108608659657)) (node (node (lf 125906229469349) (lf 3424615) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187765) (lf 1531274456545656852) (lf 16980484325))) (node (node (node (lf 46732801187861) (lf 136904768684216) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (lf 119310502125765) (lf 125909316706469)) (node (node (lf 123708011454623) (lf 3227973) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184537) (lf 7449862223) (lf 15638012073)) (node (node (lf 96218610196643) (lf 3285391) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 136903762026649) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 548883) (lf 16040943791) (lf 548883) (lf 548883)) (node (lf 126455112851618) (lf 3391859) (lf 126455112851618) (lf 126455112851618)) (lf 9298023808193998979228) (lf 1117015867454554312)) (node (node (lf 99516071190675) (lf 208915598639164) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 1144037465621381278)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (lf 119310502125705) (lf 1062977070778040516)) (node (node (lf 864779649745649816) (lf 3342663) (lf 864779649745649816) (lf 864779649745649816)) (lf 1116994424494424216) (lf 16040730831) (lf 61030211084331))) (node (node (node (lf 368669) (lf 16040960177) (lf 368669) (lf 368669)) (node (lf 97318121824393) (lf 3391869) (lf 97318121824393) (lf 97318121824393)) (lf 8523341855) (lf 12765561280206010400794)) (node (node (lf 2080579607) (lf 140204310388927) (lf 2080579607) (lf 2080579607)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 1013431976446263456)) (node (node (lf 12684894365) (lf 3227943) (lf 12684894365) (lf 12684894365)) (node (lf 101716973625493) (lf 138554169589866) (lf 101716973625493) (lf 101716973625493)) (lf 58829979623499) (lf 135805324288199)) (node (node (lf 11476967587) (lf 3424597) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 15101206735) (lf 131407411962027))) (node (node (node (lf 1204243) (lf 679987) (lf 1204243) (lf 1204243)) (node (lf 58827026554915) (lf 105563317338136) (lf 58827026554915) (lf 58827026554915)) (lf 35738356260897) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878649893058) (lf 15504023779)) (node (node (lf 10805829783) (lf 3375413) (lf 10805829783) (lf 10805829783)) (lf 3825639465) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 10773132750418941878306) (lf 3440993) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860077) (lf 14698569875) (lf 13429720636300764741676))) (node (node (node (lf 12013756563) (lf 25233924152) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 116559507521576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171361) (lf 69825498701903)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 864788446912544936) (lf 139652204838996) (lf 864788446912544936) (lf 864788446912544936)) (lf 126457663250626) (lf 59930430971973)) (node (node (lf 53328528777241) (lf 3277117) (lf 53328528777241) (lf 53328528777241)) (lf 66524816023593) (lf 1062963875027697860) (lf 136904835915977)) (node (node (lf 1026919682631049378) (lf 3359083) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103916399665309) (lf 118761551708356) (lf 139104127590605)))) (node (node (node (node (lf 1597587) (lf 17114718415) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 3539315) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956091) (lf 1117015867454455960)) (node (node (lf 117110136283283) (lf 16980476092) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 53332690051105)) (node (node (lf 4093878299) (lf 3440927) (lf 4093878299) (lf 4093878299)) (node (lf 33538930286613) (lf 138553498501216) (lf 33538930286613) (lf 33538930286613)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 1008911880453062808) (lf 3490121) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 34638710399019) (lf 14966972615) (lf 61030076801099))) (node (node (node (lf 1417373) (lf 15906709713) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 3506557) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117051) (lf 120410684874907)) (node (node (lf 10201784466) (lf 140204243271870) (lf 10201784466) (lf 10201784466)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (lf 11953940565911115702338) (lf 123709555343520)) (node (node (lf 2214846491) (lf 3522857) (lf 2214846491) (lf 2214846491)) (node (lf 828761849185206420) (lf 139654889193596) (lf 828761849185206420) (lf 828761849185206420)) (lf 12175328513094859710530) (lf 135805726941351)) (node (node (lf 12013854883) (lf 3359067) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 15101206729) (lf 1071986469458690218))) (node (node (node (lf 5570207763) (lf 2023603) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 68725987057749)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 1369121227842879528) (lf 128656283091016) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1630279) (lf 15772475619)) (node (node (lf 12819095707) (lf 3506485) (lf 12819095707) (lf 12819095707)) (lf 4362543129) (lf 5436448837) (lf 66527500738633)) (node (node (lf 99517145063587) (lf 3375461) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 51132995624981) (lf 15906726093))) (node (node (node (lf 29138736029715) (lf 136905775456441) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 125355600674856) (lf 1417261) (lf 1417261)) (lf 869299194305118384) (lf 12913153249393756454942)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187619) (lf 1884262) (lf 3557187619) (lf 3557187619)) (lf 57729796874309) (lf 13134568226422340206628)) (node (node (lf 10625756950164884652056) (lf 3350935) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288703129) (lf 6376005711) (lf 15638241481)) (node (node (lf 56627600613411) (lf 3506539) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 117112082825364) (lf 69826438324327)))) (node (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 3424633) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956079) (lf 51133398278219)) (node (node (lf 117110136348821) (lf 2089087) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 15235375299) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3391779) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 136354743648356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119311039013001) (lf 61029808365607)) (node (node (lf 3422855203) (lf 3293515) (lf 3422855203) (lf 3422855203)) (lf 11584834534455804051482) (lf 1712209) (lf 13355938164705535279146))) (node (node (node (lf 385055) (lf 130857723298000) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3408255) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 120410617757850)) (node (node (lf 18143619768341) (lf 3162371) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 6778806339)) (node (node (lf 2080595991) (lf 3260715) (lf 2080595991) (lf 2080595991)) (lf 4228276263) (lf 129206375243971) (lf 9076870068535266394278)) (node (node (lf 1351717) (lf 3178845) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 5704933443) (lf 1941613))) (node (node (node (lf 3422773267) (lf 135255098540210) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 128653061865496) (lf 102815948431523) (lf 102815948431523)) (lf 11806208974138999439392) (lf 68725718556749)) (node (node (lf 101715631349897) (lf 3227913) (lf 101715631349897) (lf 101715631349897)) (node (lf 11879702701) (lf 1736788) (lf 11879702701) (lf 11879702701)) (lf 1468229558850871362) (lf 15772442787)) (node (node (lf 14966841503) (lf 3424567) (lf 14966841503) (lf 14966841503)) (lf 8120639513) (lf 7315497029) (lf 13282128667113555558440)) (node (node (lf 125906229436579) (lf 3539301) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 1531274456545771540) (lf 130307900350637))) (node (node (node (lf 29139004497941) (lf 136905708339384) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (lf 869298094524989600) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 3162391) (lf 102814874558611) (lf 102814874558611)) (node (lf 417811) (lf 2080894) (lf 417811) (lf 417811)) (lf 12101532530700077023240) (lf 128108474425541)) (node (node (lf 123705863954589) (lf 3522881) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280857) (lf 7449731147) (lf 128108474212521)) (node (node (lf 6912532515) (lf 3309933) (lf 6912532515) (lf 6912532515)) (lf 139101174472861) (lf 123709622493337) (lf 69826438324271)))) (node (node (node (node (lf 110512261243017) (lf 140203773452463) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 3539321) (lf 101716168335525) (lf 101716168335525)) (lf 8523341883) (lf 50033349713947)) (node (node (lf 954862087519248530) (lf 210015244501054) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 101716973740197) (lf 136354877866086) (lf 101716973740197) (lf 101716973740197)) (lf 8560262138234951729288) (lf 13208337187768711561254)) (node (node (lf 6644097059) (lf 3211601) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 1513262256791076940) (lf 131407546245291))) (node (node (node (lf 1433759) (lf 130857454665904) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 3539327) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019871287591070) (lf 68725987057755)) (node (node (lf 10330428900450345598996) (lf 3227907) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452267) (lf 138551351017536) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 6913024035)) (node (node (lf 6375596055) (lf 3211569) (lf 6375596055) (lf 6375596055)) (lf 1396149973103722518) (lf 129207314800843) (lf 9076870067985174806694)) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 14698586323) (lf 68726792478797))) (node (node (node (lf 14161191059) (lf 139654621749478) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 98967321215016) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389105) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 57731139264549)) (node (node (lf 35736342749209) (lf 3391803) (lf 35736342749209) (lf 35736342749209)) (lf 31339638497305) (lf 15906480331) (lf 128108608659625)) (node (node (lf 125906229502117) (lf 3457383) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 119311307530437) (lf 15906676941))) (node (node (node (lf 10182836931263069331474) (lf 2072701) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 5570601027) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170899) (lf 128657491050586) (lf 12148170899) (lf 12148170899)) (lf 128106595147973) (lf 130307766132933)) (node (node (lf 106113677893785) (lf 3342661) (lf 106113677893785) (lf 106113677893785)) (lf 136901614182553) (lf 100949364644900102929465414) (lf 136904835670185)) (node (node (lf 127004935774371) (lf 3309935) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697964) (lf 136904298930377) (lf 13503584176538449985582))))) (node (node (node (node (node (lf 548899) (lf 17114718439) (lf 548899) (lf 548899)) (node (lf 126455515512999) (lf 3424627) (lf 126455515512999) (lf 126455515512999)) (lf 1564735) (lf 1008925627771322520)) (node (node (lf 117108257235091) (lf 1711436585126035516) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 1144036915530023070)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (node (lf 33538661834789) (lf 126458870415456) (lf 33538661834789) (lf 33538661834789)) (lf 119311039013061) (lf 1062977070778040484)) (node (node (lf 1008894837821505688) (lf 3408201) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1116998273120665752) (lf 13893198023) (lf 59930565173323))) (node (node (node (lf 630813) (lf 16040927441) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 3416479) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608856825886) (lf 12765570287405265141786)) (node (node (lf 1252017190694215698) (lf 140204310257855) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 123709958062240)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 103915996881045) (lf 139653681234026) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 135805324288167)) (node (node (lf 12013838499) (lf 3473749) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 123709085556937) (lf 131407411765419))) (node (node (node (lf 1543675923) (lf 203416228479026) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (lf 35738356228129) (lf 68725718605901)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 1026937276696404162) (lf 15772459235)) (node (node (lf 12819112095) (lf 3391797) (lf 12819112095) (lf 12819112095)) (lf 3825639449) (lf 1679437) (lf 66527500755017)) (node (node (lf 10773348923201055662114) (lf 3490145) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860061) (lf 981901281160872082) (lf 13429788191944845393964))) (node (node (node (lf 14161240211) (lf 206716307046456) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 1376296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 69825498701855)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466419) (lf 1785946) (lf 1466419) (lf 1466419)) (lf 1646665) (lf 57731139018789)) (node (node (lf 53330676293661) (lf 3309885) (lf 53330676293661) (lf 53330676293661)) (lf 66524816023577) (lf 1695823) (lf 136904835915945)) (node (node (lf 1026919682631073957) (lf 3391851) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100906021045) (lf 972894631594852500) (lf 139104127590573)))) (node (node (node (node (lf 1597603) (lf 17114718383) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 3252619) (lf 26940786663433) (lf 26940786663433)) (lf 4362592303) (lf 1794139)) (node (node (lf 99516339658901) (lf 2072764) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (lf 119310502109321) (lf 1892455)) (node (node (lf 1335331) (lf 3162443) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 16040714439) (lf 61030076801067))) (node (node (node (lf 1679517) (lf 15906709681) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 3539325) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 122060489244874)) (node (node (lf 10604445847) (lf 140204243140798) (lf 10604445847) (lf 10604445847)) (node (lf 7449600047) (lf 1572928) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 1859683)) (node (node (lf 2214846487) (lf 3162411) (lf 2214846487) (lf 2214846487)) (lf 846776247694688404) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 15235080355) (lf 3391835) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 1008921229322191048) (lf 1071986469458493610))) (node (node (node (lf 1812127763) (lf 1859795) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 123155503644696) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779568160) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (node (lf 1369129474381430828) (lf 136352864600136) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 56629748359235) (lf 15504007363)) (node (node (lf 14966579355) (lf 3522869) (lf 14966579355) (lf 14966579355)) (lf 8120705081) (lf 6241787981) (lf 66527500738601)) (node (node (lf 125905424130211) (lf 3391845) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 46734814781461) (lf 15906726061))) (node (node (node (lf 46730922074131) (lf 136905775325369) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 126455112319016) (lf 3288703019) (lf 3288703019)) (lf 869299194305118368) (lf 12913288357382577569822)) (node (node (lf 87421711769747) (lf 3178773) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187603) (lf 1917034) (lf 3557187603) (lf 3557187603)) (lf 44535120437257) (lf 13134550210374361710628)) (node (node (lf 10625756967207516225564) (lf 3375425) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136902151184565) (lf 7449747535) (lf 15638241449)) (node (node (lf 3154452519) (lf 3178861) (lf 3154452519) (lf 3154452519)) (lf 106115557138589) (lf 118761551593620) (lf 61030076833871)))) (node (node (node (node (lf 145138219417609) (lf 140203773485263) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582280) (lf 3449251) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956063) (lf 51133398278171)) (node (node (lf 810733705035423890) (lf 69826438225983) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 8338874188302428700867) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3424547) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 138553766936676) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 6644080675) (lf 3342667) (lf 6644080675) (lf 6644080675)) (lf 11584834534455803985946) (lf 53331750412361) (lf 13355929156955920744490))) (node (node (node (lf 647199) (lf 130857723297968) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 3441023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 999919527894007962)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 4228112411) (lf 3309867) (lf 4228112411) (lf 4228112411)) (lf 1396149973103820838) (lf 129207314784459) (lf 8781695141208057757862)) (node (node (lf 29139809902627) (lf 3277149) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 5704933395) (lf 68726792478821))) (node (node (node (lf 5570256915) (lf 17114800375) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 136349643374616) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421881) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 119860995244116) (lf 106114751783081) (lf 106114751783081)) (lf 113812943986883) (lf 8634112179769926238370)) (node (node (lf 8191210140627843104918) (lf 3473719) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953542185) (lf 7315628109) (lf 15638257893)) (node (node (lf 99517413531813) (lf 3359079) (lf 99517413531813) (lf 99517413531813)) (lf 95507501207548606221221916) (lf 1531270608053633044) (lf 139104127639757))) (node (node (node (lf 46731190542357) (lf 136905708208312) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 123159932829786) (lf 3959840787) (lf 3959840787)) (lf 12101532530700077006856) (lf 130307497681093)) (node (node (lf 106113677910169) (lf 3547567) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 6375989319) (lf 16712016073)) (node (node (lf 6912598055) (lf 3342701) (lf 6912598055) (lf 6912598055)) (lf 139100905971885) (lf 136903762026697) (lf 69826438291535)))) (node (node (node (node (lf 11275534473) (lf 9372022478413690945710) (lf 11275534473) (lf 11275534473)) (node (lf 92919941079177) (lf 3187075) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 12765570287955625001034)) (node (node (lf 954862087519273109) (lf 1720444884026638398) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (lf 8560262142083443769480) (lf 13208364209916567142438)) (node (node (lf 6644129827) (lf 3342673) (lf 6644129827) (lf 6644129827)) (lf 105016045559963) (lf 114912858317001) (lf 130307900334251))) (node (node (node (lf 1695903) (lf 129757943038128) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1144019321196232862) (lf 53332555816989)) (node (node (lf 10330428896601853558792) (lf 3260675) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 7181459523)) (node (node (lf 6375858207) (lf 3244337) (lf 6375858207) (lf 6375858207)) (lf 1396149972701069334) (lf 129207314768067) (lf 1908841)) (node (node (lf 55528357437477) (lf 3342687) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 14295916739) (lf 68726792478765))) (node (node (node (lf 10403111059) (lf 2039929) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 53332690034767)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879686313) (lf 128657088397396) (lf 11879686313) (lf 11879686313)) (lf 113263121064130) (lf 59930162520133)) (node (node (lf 53328528793625) (lf 3440955) (lf 53328528793625) (lf 53328528793625)) (lf 66524279119913) (lf 14027432133) (lf 16712016103)) (node (node (lf 810742502202319010) (lf 3506535) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557187741) (lf 119311307530389) (lf 15906676909))) (node (node (node (lf 10182981046451145187346) (lf 68726792364093) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 6644342851) (lf 1144037465621479630)) (node (node (lf 120409073901723) (lf 3424537) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (lf 110514274869385) (lf 130307766132901)) (node (node (lf 123705863938201) (lf 3162439) (lf 123705863938201) (lf 123705863938201)) (lf 864792845361676440) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 127005338443943) (lf 3342703) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697948) (lf 123709622395033) (lf 16040943847))))) (node (node (node (node (node (lf 141841429446674) (lf 16040911055) (lf 141841429446674) (lf 141841429446674)) (node (lf 126455515504802) (lf 3473779) (lf 126455515504802) (lf 126455515504802)) (lf 4362592315) (lf 1117015867454554264)) (node (node (lf 99516339626131) (lf 1711436585126035516) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 1843297)) (node (node (lf 2214830107) (lf 3244315) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834773) (lf 128657893703776) (lf 33538661834773) (lf 33538661834773)) (lf 128107132035269) (lf 1044961022799544484)) (node (node (lf 1008911880453079196) (lf 3424585) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1531963) (lf 14966972619) (lf 59930565173291))) (node (node (node (lf 630829) (lf 16040927409) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 3441021) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 122610245066907)) (node (node (lf 87421443301523) (lf 140203773386943) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 11953868503918762827842) (lf 123709957996704)) (node (node (lf 846764701413228692) (lf 3424553) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 846777897163571364) (lf 138555109113976) (lf 846777897163571364) (lf 846777897163571364)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 15235063971) (lf 3490133) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 14027432137) (lf 129207851638955))) (node (node (node (lf 1812111379) (lf 2023651) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 116558433779736) (lf 58827831861283) (lf 58827831861283)) (lf 35738222010401) (lf 68725718605853)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 1026937276964839618) (lf 15369789635)) (node (node (lf 14966595743) (lf 3424565) (lf 14966595743) (lf 14966595743)) (lf 8120639541) (lf 5167996997) (lf 66527500754985)) (node (node (lf 10773348927599370608674) (lf 3514795) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738221977645) (lf 1744981) (lf 15906726117))) (node (node (node (lf 7748434236364146507923) (lf 206716307046456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 119858042454056) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115288670369) (lf 69825364451407)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 434227) (lf 1835104) (lf 434227) (lf 434227)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 53330676293657) (lf 3162431) (lf 53330676293657) (lf 53330676293657)) (lf 66524279021593) (lf 5436465227) (lf 128108608430249)) (node (node (lf 1368103) (lf 3441003) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 118761551708308) (lf 9298226494919463764140)))) (node (node (node (node (lf 13020446866) (lf 140203773485287) (lf 13020446866) (lf 13020446866)) (node (lf 57727649128485) (lf 3375481) (lf 57727649128485) (lf 57727649128485)) (lf 4362592287) (lf 52233044189259)) (node (node (lf 117108525703317) (lf 16980476092) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 1585320401457348688)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 126459138850916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595131529) (lf 61029942616163)) (node (node (lf 2617548835) (lf 3195211) (lf 2617548835) (lf 2617548835)) (lf 33539064487963) (lf 16040845519) (lf 13355938164705535475786))) (node (node (node (lf 1679533) (lf 15906513073) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 3359103) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 122060489244826)) (node (node (lf 10604437650) (lf 140203706269886) (lf 10604437650) (lf 10604437650)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 6913040483)) (node (node (lf 4228128799) (lf 3195179) (lf 4228128799) (lf 4228128799)) (lf 846777897163456660) (lf 129206509478091) (lf 135805189808295)) (node (node (lf 15235113123) (lf 3440987) (lf 15235113123) (lf 15235113123)) (lf 855787295844221082) (lf 1728595) (lf 1062978719843958954))) (node (node (node (lf 3422740499) (lf 1859763) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 125354526933016) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238779502624) (lf 68725987057741)) (node (node (lf 119307280490633) (lf 3178761) (lf 119307280490633) (lf 119307280490633)) (node (lf 97318524526761) (lf 138551887888456) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 15504007331)) (node (node (lf 12819095703) (lf 3359031) (lf 12819095703) (lf 12819095703)) (lf 3825541145) (lf 7315529805) (lf 57731139051561)) (node (node (lf 99517413499043) (lf 3424613) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311901) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 46731190509587) (lf 136904835801273) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 128654135607336) (lf 3020251173) (lf 3020251173)) (lf 869299194305052832) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 2031736) (lf 483379) (lf 483379)) (lf 12101532530700077023300) (lf 13134568224772871192612)) (node (node (lf 88521357631641) (lf 3408193) (lf 88521357631641) (lf 88521357631641)) (lf 101716973658265) (lf 5302214727) (lf 136904835899593)) (node (node (lf 56628003282983) (lf 3195245) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 123709622493385) (lf 61030076833839)))) (node (node (node (node (lf 145140366901257) (lf 140203773485231) (lf 145140366901257) (lf 145140366901257)) (node (lf 89464347826477860678565896) (lf 3473785) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228341807) (lf 51133398212635)) (node (node (lf 954848893111279762) (lf 210015244632158) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8707709976289488486564) (lf 1523770) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3522851) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 139653278580836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7969930299079227113608) (lf 13208364209916567371846)) (node (node (lf 2886000675) (lf 3457359) (lf 2886000675) (lf 2886000675)) (lf 11584825526706189451290) (lf 53331750395977) (lf 13355938164155175485482))) (node (node (node (lf 647215) (lf 1071986469257216176) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 3473791) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019871287689390) (lf 53332555817045)) (node (node (lf 18143619768329) (lf 3195139) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 7181492323)) (node (node (lf 6375596059) (lf 3457325) (lf 6375596059) (lf 6375596059)) (lf 1396149973103820822) (lf 120410416439491) (lf 9076843046387410583718)) (node (node (lf 55528088969251) (lf 3342685) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 6107586627) (lf 59930565189709))) (node (node (node (lf 10134659219) (lf 16712130791) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421873) (lf 105180088500219139439820828)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879702697) (lf 123159530176596) (lf 11879702697) (lf 11879702697)) (lf 127007083520195) (lf 1876069)) (node (node (lf 1318945) (lf 3522871) (lf 1318945) (lf 1318945)) (lf 35737953542169) (lf 14027432139) (lf 136904835916005)) (node (node (lf 125905692598437) (lf 3408231) (lf 125905692598437) (lf 125905692598437)) (lf 95509714830349899919622172) (lf 12544200348022960848916) (lf 139104127639725))) (node (node (node (lf 46732801155093) (lf 1121531562716496056) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550840499) (lf 125358956118106) (lf 12550840499) (lf 12550840499)) (lf 114912455614661) (lf 130307497681061)) (node (node (lf 123705863954585) (lf 3178821) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184553) (lf 7449731143) (lf 16712016041)) (node (node (lf 10847144907794660253730) (lf 3162479) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139100905971869) (lf 119311307448473) (lf 69826438291503)))) (node (node (node (node (lf 13423018121) (lf 16040960233) (lf 13423018121) (lf 13423018121)) (node (lf 128104447402149) (lf 3219847) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 12765570287955625000986)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 123709622460577)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443753096) (lf 13208364209366475784230)) (node (node (lf 87650737709102135901454371) (lf 3375445) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648939) (lf 14027448525) (lf 130307900137643))) (node (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 51133398294605)) (node (node (lf 10330428900450345598984) (lf 3326211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 86441664369572614550798358) (lf 3260721) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1515577) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 55528894308389) (lf 3375457) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 14295916691) (lf 68726792429645))) (node (node (node (lf 12013723795) (lf 25233924200) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 105564391079976) (lf 129205167022243) (lf 129205167022243)) (lf 106115691323553) (lf 69825498701915)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953460909) (lf 136353669906516) (lf 12953460909) (lf 12953460909)) (lf 126457260597442) (lf 59930162520101)) (node (node (lf 53330676293663) (lf 3522875) (lf 53330676293663) (lf 53330676293663)) (lf 66524279119897) (lf 15906513101) (lf 15638257865)) (node (node (lf 1026915284316102818) (lf 3539303) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472891) (lf 117112149942421) (lf 16980484301))) (node (node (node (lf 10182981059645553156114) (lf 208915598770268) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7315365933) (lf 1474612) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 1008928926708908190)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (lf 119311039013063) (lf 128108474179749)) (node (node (lf 123708011454621) (lf 3211591) (lf 123708011454621) (lf 123708011454621)) (lf 1116998273120764072) (lf 14027448519) (lf 1925227)) (node (node (lf 127005338427555) (lf 3482023) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 136904298930329) (lf 17114718443))))))
set_option maxRecDepth 524288 in
private def p2438535 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x218a69fc3cb06b234f669a8882967f2cfc5094d3b80ee174a45ac74b09461ba2459c8b5116534e620283b708dd34de50c88c90ba534d651388c5918a284c4314d338796220a698c077062134be25186e913a21742696c0390ff223a44dd89fa9a570904123861f0c3a34a607180e71a4f149c2918b5a9a4b304c375498d943a26321fec4870ab2131a1fdc3fd00560fea691c6af0d622c6c3fe8b209a43288468fc8cd145e2d2a68ec313062a0cfc1db8472992716a464943f187e60fc268dc55f0aba1c0a68cc8091a2f07fc3994d158fc62222689cac10bf62b9a685c80910751f9644487e30fca342a688c6c30e0d343e4448d0d8fc21f7c685c0311a130fcc4464d0786b6341600980c09a073404564874f14d934063a0874314c133fe2c4857d107533f640585a1107533ee2fe86a899f313643984cf785b210f25d9c809176533d63af873299e712c43834cf186b2218a677cb9510bd33b616b883a99d70afc11d4ce9907a339e15a883299cb0b6c11e4ce394222cc2670ca1110bd337e51a8cdd98ca217a4c4c9ff1311336e3d9870299b312f42f64cd7900a1cca66acc171421334e148803099a3104444c4ccf8d5a079c3994ccd86e621d2665c37310e5332619f8872998f21fc662cc091441330e3ff8ba69983289c43f4cbf8822226a65ecbd3139532ee4238cb983b21db43824caf87ee0fd46574cb78d8a214a65ac1d90eda32ce36287c70e0931e62b58c7899630da46294c2b86d230aa657c7df006132b617b83d9064d23ae1b482e108d1230601c88c111d532ae1e083929953213c3d549a1934228944e04ca790861752652c7f5112d328e1738312994303fc1da4c9f8fb600c264ec3ef111924ae465892a924f28544934c9b9812272a64ccc911105325e60d8bd0992b12f43814c938fb620f2638c7df18e1324659e8946991f2cf44d14c8d8d5e1c6a645c9cd1249322640c88a8990f30244df4c85857a0102641c8c51385320631d869098ff1d744384c7d928a25ba63dc6630d2a31e62b6889698ef25841eb4c7586da21d24a2ca25128931ce3a28864939b28944e64c718fc200c2637ca1911ff271c47f4beb97d62262636c77510e131ae25e87068e3f1fac38f4c698972178a633c94f146225b2632c8c51425240e50e890298c7284c50a8970982b1dec60a4c6182a610ea62fc89b0af2226262ec2f7075d316e01c80eb11c6241650f890498b3218c62bcc0b113531564668a2f1135314e170847098a30f941d74c4f9016168c41c4c4d897e00c2625c3bb110524a64a48213118f231c4944c49908a250c5188a00988f12cc2f14c458fca00c2621c76518830ddc4394c3f900a22aa61ec8831877284461cca25144530de50888c38c76230c5118882986b30244a14c3388562d32618c8c313ad30be32f889a97c72f8c1094c2d87ca222a615c2e108e530a62dd862e984f0c4c4a6c8cb129930961bb8c2385c208ea610c8cd145e226260fc94511863076508886287e30fc401849a7942228944a28312919323244d34c1b8baa27464e889ff134930664d389c7129526164c28c17944a268260ac37110ed304e5bd894898231f644454c0f86d2076411a4c0d9132302e5078c09946228ba603c717180b2f4c5074c03972a2192600c63b11052ffe267871697fb26244ff8a1697f717c44384bf991322fde51788cd17eb283c4314923941a248a5f9c39112b323344ac4be397c624a25f8c75710e1262e464898a97df1f3c4454bed8bea21c25f5ca1514692fa61b68872930328344c04be78d6e21125f2c5af0ba92f8e4638be1942e21925efc8cd17bb283c4324bdb90ca2e4e5c9894497b32424499c9f912652f5e17483c1061d2f56173834303e20c4c38d894317a728c44ea4bd189461bb25e7c6af0dd52f3642a85ff10e92f2e25f85e117930cb45e3c3ed07d600c25e2c5b110892f0e1738a2f146a2334462894312da254c188844d01660cda5e0c29b04912efe38387050ac21f740184bbd8e0e1c142b084c0977716345d44bb9903616340204bb784be1ec25dac1fb0eca1cda5d9c80700812ec63fe87b0975f215c4294bad8d621ed43c74bab8d621ed45a4878f13c7288451889e297530b040204ba790aa22a25d2c53d1747097c0074ba18ab60a240184b9f84b20ed25cec55b11112e6e42883a10c5d2e663648852972f202c4544b95939a2e4e5128a10972325544edc9ff13b52e3e0f981f516872d0c0034b8d80d2174a5c5c30f171306cc3844b8780be214a5c2c06906252e0e1d78b8182a618ba5bfc0ff0c5d2df621483ae96f7231c4e84b79894617425bbc1f106692dd61d7884b11552dce46189a10ba52d6600381c116b12dc61f487d496df0bf45b6c2ff001d2dae3d587b1052a2da62ad803096cf079c0d981b096cb14d40184b6391c62d8601488b99172235a459c8b3000d2d7e368853d0f5d2d7603c8b5b800e2d6601488b3143a23525abc33516ab283c5a9ca31129d1f5e3eb88e096a326343ebca1d13311f563eb87d500612d3e29d86790c592d3617b83d9075d2d2e20d889896930f2c4404b4789462b125a2c53709292d0e01c88b7143e238a5a0c8e300712cfe43f8b3d918a289a59dca011462283a59cc48b090e1ea259bc1fb0e6d2cd60e5832a966702442f44b31869a218a597c1d90e0d2cb61a3834d14f1) (ReplayFast.packedGroup 6 0x34d46b24f1388422262788c01b01bd3c3e0eb80309887215c6214f0d8f3e18ca743ce87001d3c2e1878947942a251a4f2ca2513c93c260b880309e03046c2364edf90b222aa471c8551155235e77187f10072238c50f88d71e023b7a783c7c70f5220dc782c57d1e07155c2d64f018f7a1eec0144eff849e0b0a77ec4bb0e153bee3e887a90ab21c0a77cca2314213bde0a683ae9deb16a43534ef390063bc640080409ddf095c0184eed8f961f340184eeb84ae0eb2774c1171105238647080389dcf14bc3d44ee58512098a255c4f309ea11dc2554ee38ca23b861e988829dbf220443f83d307a2193c0144edd855a0aac19a4edb88463b66332889a80e701cc1e983109daf045c1884ed580823b465b78ed09da7068c1d64ed181f20eba46ec02913762372767c83f0dd13b3642883ae81f303e40074ecb8c762b52764c69f10793b1e41a855f10753b1642a88729d87051c2384ec182fe11ba75fc6af15b122de45b8006917300a445c893a995332a41d64979941a25e275ec29f053a0cd275dc3b707593ae603483109d6f1dec30088789d6b016408e809a9d67006c06a4eb1835606a41d64eaf909e1b14364826307593ab600d860101b93aae31d887e9447289451188809d53180443b4ea78fd222c2752c1f30d761c62751c7eb112d1f5e2cc87d700713a8632f8e1c9d3f097c1d64e9d85ee0eb274dc4b10e053a660ec8cac9d2f0f642364e958282046c0c24e9382f203f40aa4e91980a217a747c77110e53a361db88809d1716ac41d4e89946a225a743c0f3075d3a1625d87029d070ed41d6811f16d5327e3ee8c9e9b8b01946e2497d943a25f2740c6eb0de21acc2534e7f85de106c1c94e7d8b7622346148e7b8c5a0a5471ac11f173a00c221cc6c309b21cda21bc439007610da5f5ca271386194471a888293b32fac4ec4e7989ba15fc2c688369cef0aec1314e758c6e197c6414e73805a00bc1fc4e718e7e2184602871a9cdf0cac1938125012d39b655083bb156d39ae2af85ac9a5f1abc6974e698692399e1778e65880e0cd2731c7771b21398650188449cbf07343824e5d901a396e21888aa9cb30b5c406883a9caf0af41004b798b622de272ac7690e152f162518bc50dd22dec5034e4d837e39346e14e1f8016003470f4e538c5e18c424885409ca31abc3588b189c9f047c3194c8b9916084a470ca1d11c13936609830e9c97121c2a04e498e2e32f43744e47824a31c24fbca1d13ed3916174830e9c8717444e886ec9c8321544384e3f8f6a21fa71ec7b310fd38ee1db88849c731ff439849a3942a268a71bc80f115127164e289c7147232fa4e7ca15139d23f650a88fc9c5b38b451b4bd5837e2f52718c41105ce34cc1a08e30930f28544c34e3582221a42719c6b70fd635da718ca2712a60cda717c08b0651255e4ba89569c5b276c38b4e2b8f4e0ed2714c0630201389e3f487aa9c4b0dd42344df982ce1a5a5efc8051bf127565ef89d49c47302c44b4e21869a28be517889a9c3f0c044294e1d99be225a63fc85718fd386e6db88969c3307ec3994e179876218270ac3b71879384e3f488989c230bdc65b4e0f9b0a219a706c85f19aa1742705c76b1929382636181d90eb61c1a703c4970ba1381620588989c07002400685c49c031ac43754dff8eb61c0a472c8e50071301e603885e9bfb30ec42f4dfb8eaa1c0a6fcc859115128be5ef8a2e9bef1fa441c4c87990e1a426fac41b05de226c6dc83369be71ddc4394df1938e27126f7c9e30f2137b6428853d16be0eac31a4deb8f661c126f4c3c11105379e45087a89bcb1ea442783ae9bc71ecc59f4de19a6a21fa6b1c6af1ac5377e44181bf145a25341874ddd8122037a6edccc51105376643f8dd7998a225a6eac6911106374e61c89c09ba30b9c1874dcf81c2187a6e6c4051155365e2658d969b8f01a46e34dcb81160cb26e4c37f01220e126e3c4970bd137166d388529b8706fc5e748cd90ca283c46689d51aed37063d183b49b7f1ecc3744dbd82ce1a426ddc077062530c60f888450e3230c45014db9946a254e50a89529b6f28d46daca1513b136ce0df830f18262f426d8ca39119217426d7c0771a6e21926d6c6cb0f5136ae1b288629ab7356c19a8a03144a25426d4ca0f05ce28064668a011089369e004800b0da9320e1b2816710c61a44509cc83142536961db88829b4706fc18b4da186ce367e3a888649b3b0b9c1884d9b8fd220da6ccc1a710a5365e3f487169b2b1d2c6778bd09b270d1c4324d9186e221ca6c7c15d0d29363650888649b1733bc3754d89972a1baa59dc845167621926c3c8631b0b283c4668a2f197d360e1a988629b03102c6174d7f983e0c5a4b9c44d1197232c4b94d7d8fd61c5a6bdc2ef066d35e63f48d7783e21c6259ecb3d139d35d639f885e9ae70d344324d718e7a217a6b7c7eb0e3135b619a820b089535ae25086e89ad3101c19b4d678c9621fa6b2c7b51101358e0f8871a9ac319346afc5b30b6a2d6a6aec6b10f6e1294374494f8eba21ca47cc94f146223e26adc2ef108935661db83269aaf0cd45f58952916f287c45b4d5582ca2d8e5b180389aa70b9c19b4d518f2e1e442a485289a9f1ed45a44d4d8fd633426a5c15f081e11426a4c3b90899351e1ac82e907720c3a6a2c7670e61235646a80289a87196c3534d4186be)) (q (ReplayFast.packedGroup 6 0x22ec399873711ca1fa426585250b2a15ea7ecc8ef120d3f5e20d83369fab0d041884fd38d6e1fac4ba8a33112d3f462c684dc9f9f1b0c3ab88570e613f2e53f8af31f122bbc7e58a649f9b1f643814fcb86ba3f264318fa79f4e283a7e3c6c30e053e562bf85ac986330c45744d6d88160d541dc8d6d1c8930c633e83871f2a30c27e2c41f083a2d8a7e1ca07172633c27cac5c71f122bcc5788a6515ca29fc5738f95037e0ba45568fad15da1ac47a28a351472251c4a9890b1be216e42db841b06860cd419b8e45062607a41df83bd117622cc46c88ed0c7201f405986909f8301f445e88f09f37215c7cd4fbf81ce2d6a7dec5f919913eee47788d89f371d8c4384f8d8f922222618cc31080a3e347cd8a969f730b9c4ba4f9b9f362ba45698aef14ca2b9453f8ae706ba06fc2d888631f4228427d2c943140d3e6e5748ad310aa10145328ae514fe2b9c5d381bf0b620ba431b8fa512a23edc4cf8f9b14013ede2e985d100ee128c5248ac10c0221d4438833f0ec62ddc5754fb392ae0cd27c6cf89152e3ecc579889b146a31947c68aee9f6b0ba44ba4fb395a63e245748af314ca2b9453f8ae7113606fc2d886371f4a28ca664c37910e930c66188cc91f6321544564cc999922a5a7d7cf9301d1332653f8cc915a53eb6444888d07e61f52664ccc915d13e5e20e840b1f2d3e9e6048f449f4723d44724cc985d23e2457285b11f4e29a453a86371f46305c4ba85d10d5e128c3708a6d14c23e8442b876319913eae7a28fa992ea28ca7d3cf891f4d260e0b488bf1221001e00389829f4f06fc2d88af315ce18dc7d18fa585d2305c4ba8fa10ba21abc19f84a315d62b0442b876310e53e8e5198f449f430ba460b894512ea0c4c72286b30d6a01e403883bd116623547cec6491f1f12942e84c319f1e22bc3f48f9d15be29c45898afd15462a2c2d882e9115a216458d86af0e8630c27cfc9750d5e2baa7cecf8f15a62a5c53f82e91f3a28447c64f9d915e2b942d8897515d23e6e35786b11f332bb44078aea9f1f2bbc54b8af31f123e3a7cbc5b10c6e1a3c3488c7911b624440b48107021e187c2e989a3135d3e562058a07186a226a7c9c905168131ee3488c7b0c922d8a7c8cf9106c60d6452d4f9194be0d7453c4f8f9e8a28d46328f8d90c63e2e1a8834714b5281e1dc8a069f132bcc5738f878cbe2b927c2c2ef06693e0e12887ac9f032c2431d8afc9eff16042c5851c9efb101c7bdc3bb08953de612f8e829eef2a8455b840707253dd6282850b106d3dce04983ed06513dc61a9835114793dbe0a681029edb0d9c00982169ed7051c0c24f69993e00c425f87089ecf0aec15f81b09ecb07fc39d4f6384be3bb43d54f619dda1ea27afc03f0b0e3d763d889c904c13d6e3af87309eb3162c2c384949eaf05440564f558b16138a6b7c6b71add3d267a28f489e9f3d3c7a9cb250f6a2c5a7a8c14d02013d3e5928f47162d3d367288f4b8f6a1ba27a4ccbf15213d1e35886e89e8b106c44d4f43953e0bbc20d83909ac72c5c53a8d63163d3d0601d86828d031b4c17c88528cfb1a0401e867c9e7f16f436888528a2f12e428b4f3d895e145a79dc151015d3ce636687309e6f0be442981a7064d3cd6194832f05f2077a799c349069628f2730cb030c762bda5dac63b15cd26c64d88bb510fd393617d85bf10a52ed644083c1150618ec5404a3185061eaa50ac00905f62852512c02d0201287e38489c78346271a50ec1bf17ad28560458a0d86560ca414881de941716ec29e85350986178a4d8c9b110fd28263b18876940f0ba41aa81bf061d281636285bb096e27fe29e849493f317d44f7c76f10ed27263d482890f61271e14281dc93770bbc203834903e20cd4633844a93632a6c31d8a98935b06f45e749ab8e8639324b5c857176900a64b58028800f25ac0034039937600e24c9c9bb13251b064fc86c091b727e446d48bf93f222fa45ec9f9117926464fc8990927f27e449f48bb941a22ea48dca0d123523d650688f491df283447748d3941a234a4cbca1f13dd263e50f898e925f287c4974967943a259a496ca1d1259247e50e891e91e72874479490b942a242a473ca1511cd25d65128e60833f28940cf495f944a26b24adca2512b524de51889aa91bf25d446f491792ea257a480c975120124564e389b08af727fc2bd428193fe0a02422ca0b1089244e50488449217281442248e9940e2112360c9c90d8115ee4cb857a850324dc140419f9226067a473c915033d237e48b819e827f242c09f403991d200e246dc8e7007100a646f802891b3236401448bf91b600a2003c8bf000d22f645e8006917722ec0034bb78da62eda5e1c345178536ce3a78db29c931abc7244d2f8e8234ba6e2c0631b8936be1af8dae9ce31abc7384efb8d8a3bea38fc6b70e3d3ade1bd8eb6987f216461f44398eb210e2620c77118813ab61bd8eac98a30bdc6284dc38e86370a68cc6cf1a312ec63658bb0976b1b3c5da4f3186da32b274cc3691d312f061368bc09c9715647254f2f8ee221da796c1cb03aa098a795c16706ae1132794c02f08053c9e00d80dc9e4b14ec3164be78d4e1a840c08608940728945018be69e4730344304f218f92222a78fc58f0b0220ea78ec8350b0620f278dc83d1e33346c2d649e993fe27a278bcef910c5087610e85189e2b) (ReplayFast.packedGroup 6 0x2b9a82cc2e907821fcc3fb82a7160e2c141c886cb0eba257448b8947145a391450e8881036637ac5814bf39f4e09cc5f98942a0af1e3412550558c9637a45108c091136198c332889907820ba44ac8391054e0e4c51389471346183482888db168224240758079062a174c0c88d06a0a701e418a50518b6a01c42e9504f8d5e36ca81ac663206907b60f68a7ea09b215c39d504b8d622a22824c075018101be4708b41201e341c69b85d1094a127446a806f116d411e4c78b4083db07b457350438fd62c1a820c8c1137a19aa81fc76b106907b60f68af0a043403c69d8d078b6616d445b468d929623fc464894913122dec03b801309463e84683868d09e940763628704877b06a413041eda03a07b41de8af29f270ee463e4d0d8c023e4a1decd0d077a40845388d0f1f2140861de8d0d204140f625185d4877b343c1de503b81c218ba7d0c4a30e9e174441f8bd092670a84155821088fb11f44ba43bd9a1a0ef44998ab910c628448208945139a0ba40df874d20163e82817c5b500e234da63dcc6512b924ce3068d0d077a31ec3328663081624cc44c82e9077231f4174902f12862d4c4ac83371f4601341c9502f85d240bc18880711f4640ec4a84fa3866e3b747d180a4a077256c1c98e7d072131ee306893305d2226c20f841d08162ae44318a11143225146f8902f1f4e31ec81e816900ee40ec188503d921a243c470900f206b31e43474933946a31944998863157124ce51a89471f4e40bc1748a3b119628cc4ad840b077240cc22583930722391418882c7032201c40758907121222ec499903504950ef6174860d14e2297c20583b9077a218c44c889b14221994331894512b640bc1888393072201c473e4d0d94ca0d0c6864fb78b5e2802686cd0f14ca343482182e9208e196c44a8889207a40fc4ae8971111a0edc72283931286252c0708b53119218bc2d78849155a11343458fb6a08f2994821903d146a3d12822c4a30de140f64a3903ca08706fc820c889207f1f645744bd981d62f641254ff58d622bb27c9c76f10e134365a58d0d0cc619946878a35128e40bc3068f93155934365328897146a251c7d38ff51a1a40f6722903b876e2232686c41f112e40f4686841f207540f60df8a3b119640cc55987d9207728cc4ad8a3512a60ba444583b7072604cc19b4ff5883618345328897146a28cc4ad8a3b11963fd44a3902f05d222341db8311072601c403b80eb1212240c4868169147237c445f86490d2140e63008f9a9feb251c4a98ff4a06f1da443950358b661af44854c7d80ee3cac63e8310a0631b4c12a87aa877b28ec4658a3312b628d44a383b9081618347229033077a40c2819c3b902be11321dec3bd05d207041378a6b07221f942058a5ea06328d44a3902f1476232c519895b05d2102c1dc8f9308960e4c1888037127f011c0758909127e0b2a817c2e9077e40b603c83109f2728ec4658a3312b628d44a382e908160ee41c983910622112c02380eb05363e4a80ec1ed203a2bc2815c31102120e4a814c7910a921e5a7f1c7070e0606847f150238d861f1c8115027802613d2812c6c320471d54382501da03a2b4a7fcc1bf0d5e370c3fb8ff8a0430d741aa8d0f157140761c38d0f2039407e0df874d17b6391280ec88d11120a542dd83f91cf6047c09286330bd6161c3e48e4aa03706fc3784e7d854e316a73dc88d111239ec3174e4f911a222414a85bb1cfa393c3e787e30062047c09286330bd640662c38e4a9c9f223444482950b7639f4727812500622e7431980591ea1393e14a85bb0bce17ac2fa8561098600c42438e4ea02f128c53d4d379a6e218a80ac6b90d762d0a809c7f31131404624b85d4a01f19343248b60a01b0d747d3c2e91f4d402e18985cd907e17343765009836a06ec6af50078946268c2e850058ace14aa801c5b30b6a22ca800c6490b2d3ffe03b8a3c9ffb16e445d4ffb88160d8c5174ff98dda2d042a98b609fef1f1401489f49feb102c1dc844b1c8a082c7c244d388ee134a7f9c1bf1b8d3fc63a88ac69b8f27344a286ed1b8e0c4a68fcd1f141d3fbe3f58b4a9fdb1af47f5c5b712e93fa60f781eb1685388e71188608b2f165c3474fe782ae11ba7f2c7070e063f8e14981dc9f4f0ef40dd830e9f2f3e9c42f4c318b7216dc0728b428503263446a41ed986207b45788af305023e245698aef14ca2b9453f8ae70b6218dc1ae88631422283c50c8c1712be30246f885d30c3e226c03b80e51f2d3f4e6f8868e85030a0457945239a560e42140cf8915a629945728a7f15ce16c417486370ed23f7c5768fd315d63d1451a8a33146e28e44d1890b12be37c42e985d10d7a1afc695861d0c3e1a4403c807700e2125c45e88b30a461e140728d11122223540d98169077a0b241404fe188363e127efc7cf11113f76100800d03422ef27e5c0770c6e174a0f6cc311f9607b45784fdb919628ea0f6caf314fe07b45734d6d8ed21c122bdc37910f107b61748f8914ca2b947a28a35146e28ec4a38953119607b46b68aac83db254c1748fad15da15ec2dc85b71fb62bac361875710ae21c44398fbd0bea0cfc524841b066e0cd456080a303ce07a40f64fdb85d2106c1a18b768af7254c7e9890b15d61ab435e86bf0eae215c43888731f7a17d419f8a491582106c19b8335014602840f381ed83da))) (q (q (ReplayFast.packedGroup 6 0xec28d6c675172d46ae06d8143015d46a6170823ca34f400c48c81c2a34b1cc48d1c737101208026fbc6af03e23e144a88955139a231c4c489db0dd2085427a87190f660b142c98df6a3431acc35a88b28d1b06fc3468312a213128c5e88313107e44228cfc37b10e946760f88210a33720fc2ea51998bf631b28cbc0df01b6050c0c351958f921ea24d0c9a10d21464e01f8434a32310ac456518f894a12745ad518d940228828c5c5870c6546260c581830d3605144565187828e061a443c7c1079a221a700c1c11c011f463e987d1006146160488328a30700b401587e6a30306cc1db832ca2ff1dd428f517d891e15fc271517b87ea0fdc0184e4f9c9e22348bcc88907ce0fa42b08030a2ef16c47e5517581ee18ca8b9ca27110145c62d5851ca2df1214271516d8b561aaa8b5c97512a145a63f48834a2cf275c38c5165957a101c553516390960ebc1da8287080545861d782870769457e15181970491457662e83b305723b928adc1d90e0945661e58355037e273c4a391578dd64556420830e941716ec83390a1141618ca8a9c147030545462a384a6a20b44143744b5983722d6271cc6cb1c71453e1e887c11101453635a82eb12e9452e5b0913ea2932d4c5008337066a1ae405080a3171d451e1e08641062230642e9514586d632b28a1c6cd22831b3c007513f8aea04f45a0513d80d60bb4188513b8dfa1bfc2b14f5d909e3d7289cc74d10c144de0c080dea26b199c652501f86ba407a899c7fd0e6544c625f8dfaa25f1f64444512d8cce225a895c5a90d5544a616f846ea24f16c430f512580ae0252891c2df107144861668210a23f01dc6a0911d97260c4288dc19104de092a88cc195038930866108a20a22f04347d34deb836637aa88ac95d146a0e443c18898a227288449b861c922f245c51651119192244a887c1810d4944361ab8d30a07b01dc81e4bf190ae2fc2885c48d0b0a1372884cc190ba9441e2f88874a20b2dec4744c45837e084a3f1c7e31889440e10b8213053a0b32880c029133918fe312861d01ce038c31f8b5aa0a70ba41df9052a1ff3f6c44d50fd83a200c287dc8570eba21da87cc361210d43de32890f5878a220a879c9c317d6165c46a4dd39ba621fa878c2a105560852877c27d110143b61e18880a1d7217c54550e9842a084c13a82cca1cf1ef444050e586c2438e0b38450a1c307c47c250df8d7607ac38c50dd8bc6436e24390d98ab2130a86bc3b71cfd435685085eaa0f7102c83d50d391a62362868c497219f16c42e850cd81c20e5a865c6bd117543261bf80dea0db0114052419d833a41b2863c9470621431630089eea1871c14384876f098132466488de8a183324418850bf8b763e22716c7f5099e38b465250bd80d20d0c1884f9386ae3e4a504c601141142ee49b89bea173102c44d50b79ea218ca85ac5850a81429e853862ca1671f1c38150558c964152858c9c70f5d42be59086b1162542b620590ab87723caa854c6d310a5429e0a68632a14b05a446d89108a9b1a542a68690a14714843d450a1823a016404a509f823a17aa84ec95b12dd426e0f88b1aa133004c269c4f309a613d284bc41b212b1d1c0f8886116aa3e1276bc2e9077e3b5a849c55516c142463e787089f270ba47c9508f847e1eaa846c3c3110209cc1c8508b883e10745a050898f8226b27ebc2ef1fad421e205907c83db07b453f50858112049a841c89b083a107c441887f0d1e40d41e1854f16c542061c8839505ea03aa83fc74703e22d5e5ab8860a0fb0eec83dc167089907b60f68af29d97192c76546c1883641e20f6cae70d8207b420d8ae520f318ec32f8de9198a226a82cc133009a03aa82acd351bd11b063608af29cfb04e409780be97e71abc3a186ec8d83415430681ed1cfa29a420d834305d20f043608b0917e6289c510894712b2302418883931132226c62f8109008e416409b8c5a97e70ba41e08de9110215545f98fa7021a045c1c9831120ef251c4ae46c185d20f043609077144225646048393026e226a83bc2e9078237a4440855517e623147d3895d021a0e4a7d3c657183f22fc4da46c19a6a0f0480f82e91bd22204462895d0d82045c4d9cc1f06211b062aa82e90782195c4d989b7136a240c0148fa704e61ef44a1894d072e286c07588610002000c02a87470d82280273ed05503da106c73e8a64a0570d1451e4e7d868640ac73e505d92b60e4a815c2e9078240aa73ec60d05d20f0482e8a271442251c4ac8c0906220e4c44d80470cca03ac48388ef1cfa01f282ec60d05d20f046f488810c9e2fcc83b889b146a28cc51c88fd128e256c6f8831107262d8445f804720ba266c4788035026604ac03e8695017e004c2cc502b9dc6289c510894712b240aa73ec6630cca0ba41e09077144e28844a3895918120c441c98391113201ac73e50778cc6199417483c11bd222043278bf316c223745a089f320ee226451a8a33128e256c82e8392a0ef0ba41e087f3054e0e443e1895d128e28725f9c2e917e541d67dd807c8b2f193c2cb506f96c241bc5a050738fd62c6a838c5f9149141be331903518f2193c4c18694a0db1e1c125506b8a6a16b2834cadf20cf16ec2f35065897a178a831c1b516b5418625b85e2a0bf312450e505d85d23e9c18888bf008e416e48480eaa0ab2bcc0f6841b20aa) (ReplayFast.packedGroup 6 0x4d4613c827f08a54d3e2aa854f0d2d4d3613b82caa6971ac46c553498d5e1c62926c35724994d1e3da86b11aca1bac9a2c3b703660c9a9a1c1a103bd4d061b19138a67f1044357874303e2276438c533d90d2178a99dc65f197d4ce6089844ca66f0f2c6ce533581fe30a2999c00902013a363d98e8ca6630f3c997c65511054cb6329849f0ba14cae3ab8872a65346e42545327880a384a992c5c110a52dfe2e18b7ea647074c196532188261fdc44c4cdb946a28cc4d18c3919b61742647cc8f24654c7e1dd8880a63b025c196531b879a112a98cc53d0c59329e1af911f00ee329a98bc15d0d214c5613c844aa627217c5ca86eca623138c28c530f81fe0eca986c7b50dd54c2e3df887e813b034404e4ee9928a30e41e98ee9062d4c263258b3e8f0318743c08896a60f3d5428c5305810a182a70bce1710fd44068808598a607190443f5301a48a113297fc167190d4bf624584c6a5f703fc31952f9840e08da97bc64b25eb128c37492f396f628a443f52f18916130a977c34313554bb6245928ca5d71d1c3208dae970f3ac4100406180c22e1a974c0691a6d4b9e5088cf0a5cb0f2c78b52e38b7a418266dc49719b621fa39cc8470e714b8606e80df00ae02ba96fc0910bcd4b76376884106254b6e28e916f0a3d4b6624687a8a5af0b8441a52d58e9e06fc6928a06a4c3216493050d996724362969caa71c662a82968c25f0f5d4b261958327024a4b22967c2f7064e4b361f083e300614b2e17c86c906560c9c3828707024a1584964c295006132ce39e8cb2a58f211c3d552c584ba0eb416087aaa5870dc41b9801ca5831b243844ffd8b6e3ff295fc2f723094af608d81029d43197c42f8a11141e28647508e0d12be30246f884a50946449c44d90350d1e04d415687d69f5f189430e8135021a3eba95dc88d11120fa463852b98b622cea1fbc7d507ee223295bc5eb0e020cb295ac5ab0bde1a82959c761256307f43994d6b8f7e35aa784d2b11e1211b2958c2df08d54abe2cb868f0d2216540888b62a55b206c21688aaa55734d444192a98d16318a953c89918be491c1508b40a54b2aec7328aa49ebb0bec365884b05f2003c17b8f5d091a1cc439d92a38ec20802950d24105e222ea94fc02913ea1f0a94ec6df22a94a6e04580930205462e2dd918b18512646295899112114a66173834106694a5e0b292958c9a1a428bec51f22fa146a949c05b01314a460928094a51f2bac8708a96a0430cac02d8e6e878f01dc0b3926d078e030481088d100314a362b084c2a51717dc04a52898bee035a943c5590a7d23164628970a50b047c0805283946a0d344625281850a098293fc12108dd49f61a382e717b549ee36588590e7549e6194832d06e2077a5acc4a5093a2d6293bc1830d4d49d6357927124de49cc93a526f979e26b493752759fd22d04108827916c149ce0f789330e3149c60de926f836e2d6a936c1b905d60c4a7cdc5fb1f35335666a85d4a4d701dc60d52698bf64802933c77710f149963bb8870992332445eb52638d96204c8e25261901e22aa884c8210d4d306e3a784a3183644221e3c3c703820c5a927c013249d497e1dc82e9135549763238882a4b719a444d525982f211c2884c1bf221221045e852578fd6226292ac593058a20da929c49b0d661bb2928c5a31065493e26684f0a49b192c90288431a75492e20a8b62a49318b42c787a8a48f04bc098889aa48b30e44b7524385da25d214ec2a9053906660cc818f061d0a7614e844aa1231b14848524185e616d44ba523f8ad2166a2b5c6970ad6166291ec04516b548ee24c8b5aa337128c8cd88b4a4731ecc78b52378cea22a291ac641110548ce2d886410ba548c621883aca45f0f1c187922d84ea112a915c64b1bd148a63258d32a44f1d8439952258aea1c5a911ca11244330e46994fb383e23eca90fc2c10875487612e84310769486e1e5841105ce0d0451a8a3b2433251c4a988cb061e0cd410592178796112a831c1bb20c540b61e4902c98c7218c631844c9a930d042038d48a42b1b6c43052138eca21da908c49d1175483e44d8c5f208148362d88d36a41730ec5985205879601dc3259204a4131ddc1be520790ea21c43b8837ca40b0c444a38a271a651a3603b868c91f302f447c8338a4070de430092018eea21e2884c1bf0e9e44228ffd0c1110147f66838b40a3f7080439951f98fe223828fbc5730c4947d621183370276226a8f9c7bf203647c62a8887ea3df011c07449138846028c19b45cd861a1732372c913108a25d4464894d1422175418986e510c947b62dd85ea92c7197c44d861f080a03841d743d787ae22fc4b151eb92a2251450e51378bfe44da8f4c32b08aa0cb28f3c34720a947962b991e388f214a28ecc5b123b1478642488a8a3bf22fc4b183d4a3bb19ec31651db8cee22b28ecc077228d475e5008a0ea3ab0f641d65033881240ca8e9c41f1db147461ba8f6aa39f108c5a051cd8ce222b28e5c3c11e2d47260e083c7061d471e2108edd1131471612e87aaa387196c7a451c188220cd28dfca0f237b302466851b9987246e443f51bb8b9e0c4a6c4c74d1b1146e660b89750dba17428dbc3130dce17620b1c59902c61a5a5edcbdb061d36261ae81bf0d6236228dac60301b546ce4038732a3631d340df8d899b1221828d7c153029a)) (q (ReplayFast.packedGroup 6 0x30e42df85bd001e16ec5728849047e096412f8aed0d624a6c57992bb15e21ed4755879115ce1fa445588a9086619d402054b5864e3724196529ba962283c6048a1113ca30e44e694b5296621343f485bf0b7a003c0d4884904be2bb43f58aeb0e761ccc3af84dd007a2b043b08a650e7a1fc42dd81a310a2171c9868d65288206fc1db889b14fe101462e929b065952d62df85bd001e097c57686b1047e1e443da94b3a5762bc26f7c6b11aca1ed46f74c6ba95e2bac39e85bf0b7a003c42681a103f629943a6875115d231ac56054b1a95a218aa57c73d0b7e16f4007884d0e8a1d1c39f8ac114ca2ba40e68c6aa95b0d1c53f833f069a0d4c5568a4907b24afaa55c89918be34b298ac27f262948b613d922ca9530d2417881e92381529e12983aca94b200c0204ef19de21b44369800e9de31ea43d782bb1de1528e042937aa94352845358747161d528639f874d14d9527e58a874d14e5527613f91dea937475c43154998b6616d45c754978e7e07045e7827f061d52563af880709b21cd2a49c6af0e7e1ba2a48c8510b7a16fc195948f8396003aa46c0910246461442885e6a61b1ac4986548b8522078aa44c6cd001d521e364800ea90b19e4a41c67b008152063da92f4a8ff2134a3ec5610bd551ee0ec915b0e0e1584964547983e22c12a3bc84920c951d6922931ea8e702341b58f34a8e3192c71f4b99909e21344238b990d8e003aa37c1d9065502a602b80a89def054c77b4c8b99162fcaa36c4cf0b2a13ca63bc34303e21d0c35781bf0dda272c4e98bd316a624ac4a693490e360cd419c927304220c3c1898577027209dc220811511c231daa35c84b109e1cdc79c82bf040151a62f385eb0bde130aa33cdb7269151963d787a905760982a31c0ab02a951763d4945d0f59518642388a30f51517e3ff8f610f5a22aca2ec6d328b70ae413043f787ee2222a2cc2930061484e42b9212a8af215443a545583e21d2438d526786ee499aa29c585091a14faa28c00d0a72098aa27c535006203c4317544d90ae1d94399544b85fa003aa24c81b11613a8639f86370b623a829f2c14927c9511e35788b4a88b04840c154438e96128c27754418d6235943da8e3f0fe61bac6b5811904f622fc5b089b5168219943348656a87f1d64399543d81ee0ecaa1dc7eb15114f463bc93d0a8730eec91a491f923e2462a1bc1f103e6070aa1ac92d11a947be311861d026e47baa19c08900cd50c63bc883ca85f0b4c41c542d83ce4d22a15c6b1167550a62179427885a0102a12c50b0ef9374e41d88350b261ecc6e9868ea84708b400e542186f63c42a0fc41b05de0cf2a0ec0a7001d506e0bc8040a83307b453b541790fe331465f5415906a504e14182e2a8231a740bf940f9dda20e2a06ce052817331498f540983f608e2724c4a31c91501e4ba8a33113d375e6eb8e3ea80b162c642540385220eb2a00c8d5125a09229ffc75d0e654ff698f93fb998a42e29fccc39263d4fde3f5933ea7eb302449b889b112e187415685731a594fce3588f4aa7e314ec9f7c53d09b94fb62d585fb0d4139263a08e48a7d70bbc53b4d69868235a29f4d18d10fd4f9e54e81bf14b94f9602e8100a7c729e451f8a7726e70d2c9b953e19d962b5c3208af4a7bf16cc0dc8b5ca7bb09641d653db87fa18b24d0c167134234ea9ecc12508054f5e40b88aaa7ab138c28d851d0aba131a9e9c01b04794f4600d823aa79f0afc02053cda40a29229e5c7b527931ffc57652f58e824bd297bc74125ed1a361ad868ca28f16c48a3511f86be447a9e3c303278d3d363bf8f4c9c031ee47004739823a00c239ac7390e6918fe2d8863ea543210495052f58d5e4bd2346c74f0d19451e1749146a78f224c0f651d985d247628d8c35d23614bb61c38f48a4bf0d5492f520586ae4812898c7db226126b63a189ac9ebf163c7af4f6d8ea23db26bec6b71af942263a19088a56720249594a0990ae28227b2c6cf1ec94b4636992d0a4f7203c93d515188f245420cec27303390ef615b83bc8deb1bd4976528183464a0267cccf900814f1632589a9987a219a480c90113514f0e1778a02a783197c34853bf87964ef61a08dd0a77701a42ec53b98fd233429dbc3b724f94ed617e88529aab057c6aa53b38cbe18ec34753b1861e0c5c176807ca75f392c31653ad999618129d5c1a10e6d4ea64e383ac9b77002404a4929802624a46dd53a78ed22fa29d2c9a319814e8e3258de0a7430f048ff539f80ee0d14188539d868a36ea9cdc4b70bd54e661e58411178632fa9cbc66319494e56048939386de0caa9c8c3b71e2d2cde26e8b36a71f0f04440538d86d20c9a9c5c85910a54d8e9b18200a713104494c538784f609dc10853858eaa1cca0d5c1ab04014e0e0d08200a70321547de52f78d5e4bda9bfc37b1be54df60d181dea6f717dc2f3537980d20cba9bbc25f0f5545ce048832c9df33be442f5159879645648b94ecf982e2734767537586de17dc0488f10a2af27344a29156a6e7101c83e5371889a114c14f82caa6df1ffc9b6c42b11553b3e76785d0a6d70b9c19c5369814602fa9b3c3cd11014d9635a818f0dd54d8e00684dca6c301a48f64cf590b2201467a535f85fa0eb29aec8e126b71fdc44c82a926914d664e686e8a6af3ef463a8094a6ab002c04a53539bb6226287dc5f921f5) (q (ReplayFast.packedGroup 6 0x31d452485dd069e0cac0e58a6498d721248834b678b7630045724b3583a61c22291cb350a462bcc5b38a9708362d9c54b8c6b141e3dbc0f38b531f093dbe6358a0f16a63024508852315e62d9c54b88490b5e213475387e905de106c8fa83351dba25d43898aeb29561ccc358875515d13a9e5a58af298d72cd443145238a46289c6328c6b166a2182692c80b00812cd619f85bf0b7a003c428834706a60d4453f8a4914ca024459a45239d4e0cfc2918d2515e22d9c54b85bf0b7a003c2dd8ae510a234ac573863b180237a41db8a7f230a0c9c0e58f709d4f148c6928af10b762b945b38a970b7e16f400788490b5e21346358d2b15ce18ec6008eab1bd20edc3d98a7f1d4e10b4217804105de21844058a1123c2257c4ba865b0b0e18743d4878515d93a9e3d988ad1156163c40693cb00822ba40a381d308de209c3824d2b90923dbc406880b0082335e21791da8a472ab47538d2515e22d9c54b83bb0b762b9442485af19ae2b9c6008a2718ca148c57594af10c1148e5728aad152e0eec5738c01144224dc4ac863b0e1a34ac45688a9080a3e6417792ab0a4534ae5568a9715ca34ac33f803f103210d44554d2b8cb61c340a988ab1f3234ac17794ad880e0e4266bcaad1a4a2bc45b38a97077652b43d98881144e3194753886118d72124426873d295e31ac66b8aea9d4f16fc2de800f06b20d8c53f8a6503963a9aa56cb67152e16fc2de800f155a52b457688490b5e52c4454880515d62cc49e18a10a96319d433b8041101a22ac1598839106a16ac39e834d05de13744308f651422280c57554ad8ffe21348f087ab0cea19dc7cfc25b00813dbe42491e111563aee0a98675284d3a9e4288f6e9a4b22243ef8d2514fe45ec4464d25a25e2ba444487c915da1ac43f087b31a1e2ab45b38a970b7e16f400785af05d23494635874d1d7629946248ea69a4b2a5c1dc835915da1ac42d78f9f1d7606cc6928d469d772a5c1dc82e910a216bc42681b1047e09947b382b9242a2bcc2058ebb26bb25741c85215909222aa7cfc2e9203e21845328a1103f63e7a7b7c33f06ca0cac0488a489d7731944a382e906b2351c90a890a9d4f06cc0e58d4714fd374640d88aa96cf16ec572884d296228445078c39128a257c6048ebb15d22d9c5798ea7076e3744202839b1132317c44d92bb0fd219a4578888111061ecc2aa86470f562bb43de87f316c53746a588a11128a257c5078c091d762ba45b38af31d4e0edc50b89db187216fc2de800f10a221346e8810507d2047c57883b51102220c12f81a30f6615545768705204a1ef439e876d15d62d8453287eb1ade35f492b889703de44fa6e8d4b1142225144af8a0f18123aec5748b671d4e0edc2dd8ae5187252b42df85bd001e21449ae83b52576040c7b78af10282220c31d8ae7296e06cc0e98dd114fd52de64f884d0e12176c352535d909a52da753caf30b7e16f400785bb10a221244268ea726ba0eb4a5bc1a304a63da29aec40511321fa49ae83b30296040a753caf30b7e16f400788511092213475384051132226c3f4865b217e4aec578935d0766052c08d94bd0366074c53f94b70082109c9df8aaca97b214442681b1057a52dc020535d84be06a45769257297d3a9e2dd8ae50b7e16f40078851109221341d683af1d62096412f81a301de046c576804126ba2bc47538ae7296e163ca5e535d8fb24d72a5ec65b0b16225c39d93b78fd62baa753c8510b5e18ec4b14b679d762ba4a588a1112be16fc2de800f0b762b9442888490b5e4edc5b394c100623a9c1d683af04b2038407792bb00822bc440588b10cb619d45da861e9d4f3aec57493b710a216ec2df85bd001e2d9ca608031296228444a28a0f080a10cc215843100822ab44058ea70366074c53f92bb277a0f2c5784ea796a616fc2de800f10a221242d7884d1d4e097c0d48aed297a29fc1738a010d6e52fe9c28aeaa97b2144049832c9d4f0ecc0d8811d03ce530a5b3cebb15d24edca588a0f16a628444a285bf0b7a003c428884d076e4b3453f8ea7080a0e6c2158aad277a2d9c94c4ea7876e3aec57493b72962285c4ed8a11187216fc2de800f0b762b944288849109a3a9c1f4811f02462bc41da88811106068c3d9863b0e121c1457385db115620943554ea7801e327c01894bd03a20a1c5768705204a06c41da873d15d6079c7b786b71d4e1c629dbc5bf0b7a003c2dd8851109a00b401791311ed22bac0d981a303a652bca5f93b714fd530e196929914fd53060158253297f0eb41d98433020552f612f87ab25a2205429f54bb87ba0f6c01854b98eb233e29aec84d0e1212fc44792bd87d24a6e1f380309d773aec57985bb15ca4a6ca588a0f1812285c4ed8a1113ca30e42df8851109a4aec578935d076e0ecc1d6814b080a040c95e889918be226c01681050fd2196c85f866929722bb435887b51c7e1fcc322860f11c21e5413888d4a97316fc2de800f0b762edc29f94b78b461a9a9aecd651102220c57687b30f821efc32387ab11aa1fa43fe8899112e2bac09e86670e7e4d72a59cf89197d3aeea59929b2962284461c85bf0b7a003c2dd8851296e202c40693cb008222042198ebaa96f2b944288849109a52dc57687ab0f962edc29f858723c152de6b287b5076e3aac1d983ad15ce052c218923700814a6ea588a1113ca) (ReplayFast.packedGroup 6 0x41cc590555f96221fac587553da31603dc2dd803d001a19e4aba852d0afa130c285850f0ef21a84018842b030e179c6e492e12142073c9674727801a1c9c3ba876909891c9e01f803d092e1cf4a9e86c90eaa1c9caaf865b0cde559c687843aaadb3e44433556785fa101442d88530b5e5564578889b146a268c632885f15be2c2432585d0aab32ca45958ae32ab22c32aafd53d001a1dac26085590eaa1db437f86c905fa00fcaaf8630aacb217c58d47278ed619e44058726aa7b0bf401f800d092e1cf426383fd098a00b4017855d25a21d7c3bc956d109a55d4a9e858f0c4e55940f281a307660f64ab455658cb60bf41c3803f00121014ab9888f2aca559aab9c2fd07365572ab7d56f151d54f600683fd2aea1cf424b84c7005a13143af87792ada2134968955b080a18c4a9e83a90fd255e40d995732af7226451a89cf18ca1bb442f8b12aaf30bf4abbc03f2ab955d633c880b2a7955b696886330c5a0e7432d86792ad955ce5949571a6262c5aab7cb2914ea2c5c0df9312aadb0bf41c38009080a223cab3885b1b325592ab3d55b18ee559cab5c89b146a273c632885f16423d34589556985c620e2ab3cb2914ea2c5c7a991b1151d559601f803d065a025c8a2843aaac70dc41934c77962a2c745398a8d05ce31daab0c6cf175d557e1d4955d840a06c2aadce5116221adc58755598c963832aabc2fd2aa5555666f889a8e4b1c940d8555390b6214aaa8c64b1605553e3589312aa9b226c7a7554b8c620e74447554986b2551e173907e8e4f1bfc36482fd001a13042ac855d0c6216441d484df0e4e06c2aa2ca112a87217c5775541969221fc555953f8c962ac2644c859191154f631685bb098e13142ae84fb0b2154ee28295398aba13028a4c0f7024a0eca80ad1491402108480a55378a9e5272a9ac0310a6a3d82a99c2f70f561f2c776943da59a50f20a4c14f02920ed2a98c2bd087501760a4805d015d54be58e864115f154b60df83550425275639f89d5269154ae17f83b4a633170498c5529882e10645a0552783b20da419755258f2227944eb552386be31caa90c1ef2a3f1fbc38c512183d64482a8ec55d0d55546e17087610475546625189cd182e35749efcbd120a217649ef85d0aa2f16ec8c58e4b0c6526ce2f580691365545641c8833055e0a0c3b682e2aa27211c7b08eed21b154462e8950f8b622b92a86c4ad0a32155c24a54b180622f1ca5854098396502267dc5ab19f5542e3b6947aaa1317bc832550785ea2802a82c80f1161540ea5f8852aa030bec00754ff909e0caaa7ec6c30eb653ee0e68bbca9f3075419754f78d861d6c3994fbf81c63efaa7ac27f255d52e636194b8a9e70f049c794f1922e0e4aa77c0fd008153b640688aaa9d725049b854e985aa08ca913c805244d539e29e87a8a9cb01dc8ff463f893218faa71c3cb0899538615988389753163c0a98ba8a093058482454df907620cc14782e2a9bb246c46c54db900a22baa6cc53d28c9535e1dd8aaca9ab40ec1c948c3877641f4461896ea47f13c491f84f4a9a7205445854d1806212fc2f14c6f98723aaa05ec3670026219c63780bca99f0d9c0098be2a99b15fc26e54cb8be6179aa64c1d30655531e61d8c4aa36b00848da544f8ce6513aa62c80329870b5c41b54c1854e065c38881f6a97f0beca5ec2f9001d364e39f8d92a3f31fcc8fc54b7885e22aaa58c08d065152be1f28c2d06520234638540b8c82188a90bd2170c5d4d762dd8c29242f18b407b8b64923f0f2c14e844b061e48bc10581f7123e0712643c4110e261ae46435093879625c45138a35242e11345a48d3304f24a9c0899092a47b21343d891eb93920ef28edc5c122a7170c00750ff86a60d3452150ad8d56454c35050798bea386e3ba8e40990f0f2c1a082e7113228d45198a3b128e254c61c88cb066a0cdc6998b49245e0c440cc81170aaa48f2635c1cd0e0d2d9e20d8b6698931fac70d8d6e96cf16ec5b38aad18922bc41dd8c6b190e41e444d865b215a148c577884910e220ac35050ada0f221342d78c4915e22d9c55683bb18d6148c577884905de22643f48c7f10e22bac3b4925715d22bb435787ab121608fc9ae5079909a16bc2dd8c4915e22d9c55683bb0a462bbc2df85bd001e06345198c3928161ecc44182ef15ca191c3228a3312b630e451a83910726242c846823f01ce1e1c46c8aed11761ebc3d586b30d7216245748aeb250e1d5c3814c8791262b945738f891136230c5194c6b9126148c57785bb15ca17c48388ae71f12059c31d8c87113531265b38aad112616ec2918aef10a2312483c85dd0be241c45738f89113628ec46590ad14fe31ac19450799892148c577884910e93e660e58326989331247b7ca7f195f2234635ccaf1111312619f8b67155a224c2dd852315de0ee462485f120e22b9c7c490ff20f531261748b67155a148c57788490b5e21c43b487770eba2ba45328aeb140e1abc6244b678a462bbc4248f6f16ce2b9c2f88c6b10e231d41bb8a7f1f3229941c387690eba2ba48f5928e96cf16ec572852315de2144424865f113628cc61c8d0f15e241e453f836d16ce0ca42ee88749fa31ccc7e887369edf3dbc7cccd0f15e13dbe2dd8ae50a462bbc19f8c6b15ce3dbc83c8a7e96cf0edc5b34f6f867e148c57785bf0b7a003c42888491f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x5806af29516ab9b573485c55ffab1e16ec01f93aeabfb121426e55fb942e28a442f931f157157e659195f18fd62c72af7d5e1107156aeac79517029656ac33c88a70ce25784a708040abd30dbc19455e18a0e15742d655abab1e545c0a595e50b7618b42ac84872b55563e44487272bde5784af495f1070e0ff4ad695c7080a125c39e87750eee1d7426284c90b820104017862d0b1e077c32d88392b1e0b8aaf4d5f107fa56b420284970e7a57e4af48040abf30ff45bf862d2bef170400755f5972a3d32af9cb2d06822ae2ad9c34d15555616ad995c9113628d463288612b0957be39395e12bdd57c61fe95ad2bd957be1fe95ad087a0ff4af6c0412bd719e48ed862cabd3196c3379573113628d45198c651872217c56f8b1316422c9ca388b08abcf4a1444755e580b25642af1c6e916f62a5c514931eabc30acc16095c71071577e43a845d0d55576e58b8ae315a22cac58f8f5325ee2c32ae4cf4f1655289626284c900162892ae3c5070aba1322a12d3132b7d41ce15982c12baa2f1a62bc02d005e0ffa393c72720e6574402095c7284a572462b54258d921bfcae24c578e4e41ccae8804105660b04a128c56abb32acc1e58a84ab1b31dcac6956b962e2a3c53a8b1f157a3d4c1738343079626aaa12c00d1c414afe0e782969c431dd4aec4c57ab8e41cca8b839d111e16ec3938e4b0c5a196cae880410862109c20284970e7a576cabd8c5518ae4afc96f836f2849315e39e84972af6196c62b8b2b1c422aea62bc4972af6196cab58a8f157a3d4c59692e498ab315462b8b2a98ab43fcae095b3141e31547a755db8ebe576aaeeca3518ca5622aedc72720e6574402082b305820034aecc4c32bab157441c557d8bce0244aea8b272afa2caaaead5cb2a96315e62b95c0ab972c4c5948b211136326c98655c78e4e41ccae8804105720b042dd95c70d9212f425f87ab2b96392c316804105820accaea86832baf1a6441c55d585660b0433895d38b5a20e2ae8c153029630a2ae7c17f0061572e2dd80092b9557367ed90f8ab27556cab8889b2b2628d2ae5c5e72b22545aae3d5c72b931b4cadd55c7807641cc2dd800d0012545c0809591005a56aead284c2a0e71c9c00695ab20e61b2437f95c5008203f40a986311c9614d4ad055c585fa0af4ae1c259036156d6218956788660102839d5ab0e4e003424b84c707fa131401784fb20e61d7c3ba8153008210c42138259190a0bf4ab38c2d2b6a06c43bc81e4ab8343fc43055b5909a223c1ce8632aacf1de439e840525a255ec32d82fd2b6a06cc0d8884d0c660e74aa5889b146a3194ac48861067e0c9aaa5cb2b162e559cad85073a5a20bf4202954b0c6218b407e83a9109a21240208c85058210c40d88f6503661dd483955bf94d62c3c58892571b6e38caad8ca7526822af2ad5c7272b561dacad855bd83da562455155bb85820ae43d555b994ea2ca4547835d14ea2c7c83f8b28ab631c9cad5850707fa56b4ad850738e7a556cabd931320e555eeabd8b28ab6f4c7c55e55b5aab6196c39e90730dda272c5bd8c09142e226c53a8abd26822ca2839d073162d56ce4e58b7b1812285c44d8861165156c602095af85660b0441c55ab801a131426086c90dfe00b42ac95ab2b5b054c0a58630ab5700240208c8502020ae431988510361564608e81008e4f00f4393803f2b2210f2ad4c02b04c9569e0f68aa4ab2f2cac5918c4916395646ac885bb0e4e00fc01e80090cf22d3c316918b0a5a1624080802b023a0994acb95a58a16179aad1c2e91955565e00684c30dfe1b243b687552aba212c4545591801a5644acb852d2b431dac2604cd599aa217aacfc6b70e3156765828a9f156a2a1c8558a50ab372b9c57791e714fd566656e86b715b5565e393803f007a10f4ac886ff0d921c9c01f803d001a002433c8d990c5a0404428802d0056130427d85070eb21dcc2c8881504ca5572ac8c727007e00f40068009098e0ff401681011b3210f2aa8d55115b1366633c86308e4f00fc17e872723160ea46cc86c90dfe1db43aa955c9b331c9c2dd800d080a125c39e8d990eea1d74261855925a255d4316865b2b2206ccacacaf32b16556cac9c9cf0dda2ba2ac8c5bb0c5a1d7432d92d10eee462c1ce888f070e101439e953d2b1f3cc463b8af32b1b5604ac5ca35113556064e790e315d154f601f803d0875438eaad86ed1e9a2a240df8a6e9b331c9c8c5839d111e101424b873d2a7a438c32d858725a255cc6cc87612aaa55ea6ccc72723160e7444790e30b0e4b4439e84972a7a19bcab985810b1e196c1d485bb05fa10146cc9583113628d46328aef2b024614ac4cf8b10c1561e42f958596422c4c9f98b26ab07116c41c4d99807e003424b873d2ad200bc261850b0ebe3662ac0d57d15dd55fe1b59184aafb3dc451750e38e4e462c1ce953d01ee0ea42dd800d0e7a18b4296853b0b1215f4261850b0ebe1de43508031092e366644782fd080a179c87182df10b6366414b50e390720b1414595732af6438cabd8f912ada28445078c65139a3024abe8b2324ae2c72abec8992abe3d3455b90931511438e04892cf067e438c433557b96422c4c58d8b2724ae326c7a650e3941e286c60488cb21c655e692b8aeaa1c72adc58390e314a555ce5948b2b10be559e5ca8f4ea0e7556cabd955f2626) (ReplayFast.packedGroup 6 0x58044259095092e131cb408633005a315c19f95e5230e0ca406f9646a7b75a149ed5095954a2c9c5398abb06a2101c84a56858c5a57b401e8e4aad0753b40205681ad0259fc5745681964239b49e2cadd278a2c1ab3fc7b51e9a2dec50b95fb10be2a8aaa2c3e7187e436c261877d0aba55d48ee8041101a41a616b88389e972bc47a5906912ba25c451393e305ce2a5cb25967f1eed3d2e7a5906998ca217c8344f4b92ba25c49f195a32a8a2a7455089cd1e9559feb258d652cfb101c559567bac86220c71f8e6ca7c74f8c541567986da0ca2b3bc775099159d63378590accb0bdcb32562d8ed258b2b39c2b905660a5ab1ac48b090e17043d795bb16720ea431a81532c6959c61a38a84aae3095c3d75425aab65094ab8566f997a38cab36c591008159ae3b68779098557460a995d09feb3fd457455479632551c53755b9951e0b9cadc56699812599eabc8aecaccb0bf40f05663909e1b4cb245661aafa0ecaab7c2f72add597e42d8cb6acbb053c020565b82a60102b2cc85b2a01595e6258aaaacab30f442f565386a241faa80c8530d025402b28cadd15c6495c56d50d9807a4362b27cbc72a4d117622e86a8ac9b07b454b564b87820eec53c564980ce003ab23cf911e662ae2b22c861141e2d4cb105095954a2c74593909514e5590e54e8c4b156543864a98c6510c22a8c53890e1163558e65e38328a69707b45508a9d154a2a8caff87b5269558b63ba84c2aba300f40a58e4b0c69436601f843c914700fc341472785de44121f3c727114643641f386f30dfe56ecb1684b72ba258e4b1fd625001d58e69ae8c2904ae0e743d5962f904e0a5ab16c8a307ce1bccadd90d90e4e58b40a996252c5e58de258800eac5f58b40a990d911460f9c37995bb2c3e58dab16c8a307ce4364ad0962caadf4b3419643e7ac72574486c963f07ce589445187272ade12bc007556fa1b62ea4b1943e7ac7e196cb1c85bb21b20e1c4518727080a125c160842708620ae4add92632c5e58cc356884f01fe14d486d83b30a16528c96685e7011200c41f387750e7a1de463b956f16522a2c5388ab9243632faab7d5c1141e302444d956eac832dfc007563f8e4e228c86c8b7f2c7b4c64007563b8ffe1eaab1cd0d911461c9c1fe95ad25f658b4b179637ac6658d62c78040ac671ea43d6884d075218cab17c2c11672003ab16c62d0c6221341d487aea1b34364b1695d111461bccadd843d2c5a574445190d90de656ec393962f1ebe229c33887ab2bc20984b18c283107158beadd8c292c560404015945b0f561ffc21e562d9146436437995bb0e4e58b40a98f5f008158b645190d90de61c9c98c876b25f958ae2e18f250081584e0a5800f0b8618ba97ed61f2c26130286cd0d90e4e228c97e95d1087a1c9c45192fd2ba243642dd9629969e0102af6c5bb0c5a18bc86d95e52b49436645182c12bda436428395aeac370d4c527545d8dda2734aa252fd87fa56b4af6804123b618b47af858f25fa00bca2e5613805e5192af6c2c11f065172abec0ff001d228e393957d0dfe228cb0d96132bda57dcb129603001e170425a863307520e7407b803105be0a5aafbcb7f2bee589e5bf96030c5957b6af696130875586e01f82b90566476c72592fb0c66003c1ce80f7096a586ab12c0410b0e4bee2e192faabdb10c4a4284312c262dfcb0195ec923f066448f5619965258344304dcb85f6372aac7d257153e0ba41e09115271d53ce3c18390914755f43b488a2a3272c8c58e8e3314e541ce17494f29147228cb09843d007e392c39391db232655f437f840520e6212c31686332bca47a4b0c5073914655f439384052b1e41ccb0cc65b0e7a1db43aa962515de577444d50738e4e55f4ac788a32c2610f401f8e4b0e4e476c8c9957d0dfe101439e90732c4e0cfcb0c5627865e5794319558fa3b61bccac752d3953e4b4c52e5625954e0bbcadc561f8ab2121c26048a3a32655f4393961f0b7612fca8b9625114622943168e4b0afa580c07a9594ac4b584caf291932afa1bfc37987272b1e214c33c88a70ce2018caf08301178e560c197561f885a1bcc8ed961f114a588e31695a18ab2121cad05621a51e2992b0fd6132b1e19e40205193a32610dab0ecaa315160ba41c9561b852e00c27c9cf9314ad586632d8aef10c2283cb0bcc092c2b226c57954e19b6e35f28c9d193114e584c33c86712bc2538421a5613807a392cad6505da0ba2842b08c2e907720e4a7d4c6b71f52495ab07c1ed154d58261dc911eab572adc92b8ab4a3271c9c8ed862f0c5a052c8c98e4aab1f214c317862d00c6580aabec7272b1e16ecae895ab2a2e03fc07b96030c5a55f4213842b2c1219bc02056098d06003c2c78581096656568918030aafb563c2dd95ab0e4e545c07f96030c5a196c1ce888f01ee0ea4ae88405092e582421d921f2a6200fc159800f090a12cc2458031052e1a0cabe904d03661cf4aca55938fd6227aabec1b30cb61cf4ac9865b0e7a575c3b0957cab27564cabd557d836655f40f05609886257b2b01c487001d57fe9f38a76a87750ec54355abab1e5744ad5843d058257fcb0482b32c0558361a38a8eac170ba44ac8caaac1356acac795d1087a00fc34195feab0f55cc44d8a35139e3194ac3560789f657f2b02c6b115415806b0085e6ac07575ca8b95e520cd)) (q (ReplayFast.packedGroup 6 0x369c42f8a111436256c4658a9727c632acacd96b4ad87254c4ae56c1a9ba070ab5fccd5022e3832b5ed1d710bd5aee02096b99eca003a88ed11d10c1015e02b800ead6b101c55556b3870a2832b56c64b16095aa61b4832aad475a6c29a934b0f560944b57569b8f520aec3d7568596962a72b37cf45153d59665428347062157be0e481b0a5134a2406d8375030d573e40b82510f55556607d800eaa0b2164a8252bf9162326c31650e183aa0c9a82ed38f15053726b4295172b62179a64dc5891c95025664d8f8d0129347e2088a90812b326c1f384970e7a025442685af10a216ec2e184c7098a0ff4017875f0ef21ea43d794650ffe209c40081a31f3e347c33996a29a3f1fa46e4955920ba347c23881751cdd347e3f4833f1a3e2a8c54e8a5d27d62a7a68fc7e915de347c42f505d98ae0cb41938069067e41745518cd5152941765a5841b21c228d2451c0ad2c91025604a905d1936125c39e88a3214e14d41fe90db2cd6142c3af95cf104e1e94af68dc9257e179aaf6c17922d94afe049808b178e00c495f800eab9f326c45190a721b61d7c28585352cd60ff482e84970e7a143c61485e70ce65ab46e4c1ed15462a7452e95ff14ee2a7c1ae96b49147025482e8c9b1b9259ac3bc82e1005a00bc2ac84c52d2e18ccb528f510bce002477995d70f5a228c13055bd87820e5a6e4cc9b1de6326cb4f85070a16025482e8dc9097257b42f396a50a761a0c8b691232b9d55ee20d907ea6971b4c7cf87aa9b93131c1fe802f0f521eb4369968704c1025664d80952cd61de4016802f0ab21314b4b86332d4a429c7a880091de61eb413085e7007e0b5caeb95ee8f43429c29a803b0a1e30a40a880672af655a2287c0f101f65aa204ad05d19365a7c3af850f0a161cf49a595bd0fd2429c1fe87a10bce372404a865b0ce65964b5c40958c5e047402c93e50282037442d9501012956f69a58c9b2d3e1d7c283850b20ba59bc25c95bd0bcd59be01d84c7005e55a29a5cc9b1de64d2a9f5c1f113a94d2e64d969f0ebe417428583e70e7a4fac25c85e72d4a14ecb5986d30f4e4d2c020820300620b4c16153eba12a125c26383fd005a18b431987a91ea2196c0708e290d5a1b4c02193eb2cde3d24519969b152d5ae60f68aa3154e5ade7c88e22ab7b125c39e95bd0ce65ab40f68aa3153a2974aff8a9f1f225ad64308b9517e55ace3d58f9f2d5e5ac61288040ad5f426c01856ad8126022cb54d57b00615a9631695b10c655a7e86d877d0ffa36b2ab2c7ff115d417664d87ff07ce2d3c82e85072aca22bc41c867b2d2b0b640205565a0ba1de42838c9b0ffe559442387ab10720abca0955bd8c5e1ce402c957ba062003aab2c3e719361ffc45555458bce5096045800ea7d7131c1fe802f18ae18cc0ef93dbabca0cb29a5c02d098e179c84dc089001d417664d87ff21b6130c3d4802d005e211ca2f4da785ce4faa64dc4970e7a551464d884d10a216ec2e184c7098a571c1fe802d005e142c287875f0ef2369c687888f076e4174318865b15e64d2c7a48a3518ca559442f81f114e1417607081010076003c132905d040a4d2c0d881b327b6426c53853dbaab650949899698a6972bbc42f8a1713b62bb46b78aea9b4f00bc0168da70cb655ea6d3c63102024f9401e803b0282207435195732ad24d2cb4a836b01b9326e9ed8c9b0a1656f426383fd0c6600b47a8875f1b4e018caa29552acdf2c5c5538b29163e29d457182ef03e20d444328a11142e283c4e6897513b62d4c37685b31ac64d2419a81b7116e57262bb9528ab7b545c83395b1829a579264dcc9b27b6196caa2873d21b6130c2628633005a223c68780e11ea20edc73995b10ec2216c6e255b1942a0cfc82e8f49146a28cc632895b10ce39fc551505d962e2a9c5948abd2b620bbc203905c9937551424b873d27b6196c64d875f0ef255ee579957b16262c845388b27163659bc7a6557bad5e2bca64dd54527b655ec32d84970e7a131464d87612d6255ca64dc65b0e7a326c5f0558590125a1a64dcc9b2b0a56f42f98f7099372a8c5898b21164e1ed47a28c9b1e8d56f6ac28f7125be3e2aac2d58510c25a9c50889cd2d3d2f8659495c914ea2dec1a88be0aaf74f6c32d9545092e1cf4b54850b0a1e1d7c3bc96a52af655ccb5692df2b7955ee24b865b2d4a131c1fe9573005a18ccabd96ad1ea24f944308059067e036ab54c65b092e1cf486d84c3098a55cc01686331ea2016403196a90ec25ac2b54c009005e1cf40ef96a926962854196836b18ad5a96b52957b2d5a3dc443056b1aaf65abe42f96ad9422283c4e68c092d425a7c44d56ab9e9a2bb2b54d5732d522a8c5388a5508360d3cac256a990be3dc45089585139a5a7cb53c41b15495a7e20d969ea357037c50a91aaad2b5a54abd56a59652572452c8b7b06a62f82b51c50b0a0e1a82b4acf712d2a217ab50caa5163a3fbc591569f953a4fcc550569d953a2a84aff86b10dd95a6e4ad964b1cfd5a6654e840b15655a5e86d862cad2b285c50789db16a64b4cb49c41b2c415a46552840b15755a3e550840b156d55ee551841b2af555161f3954510925a36456968ba9da5212b00c1bf1519551644495450a16141cb4087790a1e0f9cb0093db290a5a26406968785b220e2b40c6710d41580661f873d27b619ec33c8e4b2d06) (ReplayFast.packedGroup 6 0x2bbcb7282c2ae8f1bfcba2c4bf2add5d0e0318c2d173e16ec1f384970bce024c04597430eaa5d1c3b0969f0e7a4fce577885f142227345788aed27e62ba2ba1cb9f0b76179c045800f00c62e7c2dd873d092e0f9c61692df0bce024c04597432e8a1564316865b0972007c3be90a70aba0bdc0e5974925a255d42c795732e9a0c9c1178838ae9b1cf457883b707b22bbcae090ff141e388c78b8c092abe1ed4ba5ccbf156d5d1617b9744ae870bdc37986ff097e3da49669742ae930bdc0e5804104b207e416b83ad064208caba3c2f709725d1696680312e870eb4129800eae8319bcb9e573f8ce222b46e2c8490c592e7e5cf84c50eea3712aa5c64b15b937165cf84c50ebe2e7c03184c507ce371439e87792e7e552ab9dcf4d167a35929e2cb21156e29bc1b193c4aa9730b424b92fb098e003c968802f005a5cec98e8c2d25a2125caa5573d8082570c7b3973cae7f2e7c1f380631b8a1cf424b92fb001e4b44aad95c72aea4774a2e81b32e7e211cb41545da8ba2ba2b9fc041101a0bdcae1973d856220e2b9dc2f703be068c1d683d92a972ba49fb954aae734d6c5b153f795d6299455693f715d95cde56d8a6315564fdc56e554baa962ca2b9ac0fd2e6319cc3184b9f8ed21bfc8128b9eab87570c0204b9f8dfe018c1f38dc525f60bdc39e876b098200b498e8b9f2e622bcc5778aeb10be283c6048aad1a9a2bb2b98d2fb2e3b4b44007571993b638cab84cb21156e1044631531d85ee0f648a2931c973f47743b584c10aba1bfc379806325f60f9c5cf88530c5a228433c800f1072545402082b103612e7e42491db115a19e43138b9f00815a363ff95349b8b0bdc2ac83fd259a1bfc1d68c5d2ade03fc39c82532c05018e031875d2e62018cb8e85bb2e325a343ba962d21b600b4017973310d218b431990a71ea21a0c0048dc5007e2004b9a4f41807e3d02abcd7092af15cd613087acae6716ecb5285e6ae1336dc51a8a3b139e36d446592d32e123d34b96573180c65c742f890672e3216ec3ba972fa1b65a92b96c41b2b7d5cae6bb8a5aae5316ecb5295171c965c9e01e95e4ae4b2a1cb91ca5b1cd229e2b46c3e72d1a018ab90cb0f14da2ad45038a86ad1b2154b46571f901a0102b8ec0632e325c6e3ba84c4ae331da40315717ad8a2bc2b56d6ad16395c56196832706e6025ab89c8510c66429c71451cd90aa4732b88ca2712a639a29fdd3fb18955c3e6258cc51c095c36a63885e9cd307c47344d25901a3492b85c8832c9629dc6998a90ad43592cb6a8a76ab1f217c5078c092af32bb45568a97081655e2031c88900c536de8c98db72d4155ee7f780949f3f106cac74ea795462c845388b1b0fd638cc6db8b4a812b2a84abd8a6e80c7025403187550eda3e7c39e8af315de217c50b8a0f13b630245768ea725a55c265508b23160e2adc53790f914a55c1e4188470ae0b2a4c2058aa8ae0717cc96f56ff8c625bfc0805543aa86283c60488972e034edc57653c5a78a2c8ab7dc89b2df65a3ab7fc5c30c595bf65088d9eadf71faca804bfd97fa409ab7cd38f150d5bd6034832c9d4f2bac3f58ea6ad63212485356a3954a2a6c3258a94aa032a7c2058ab49f3f018c04a86ff0de60f9c7cf85bb097e4924a8096a3294a1eac9a596b118525bd42dd92490d055a8ea8080950de63e7c2dd92490dfe5a8caf096f8aa0302543798f9f0b7612fc03187550eda5bbc42d95012c995be6a5296f2adeb5bd4891828705be5bde34e846eadeb0984b5782d92bae179ab51c5bb24925294b5156b1ad8e5ac47b456a38b7649249a587ab0082003cb5182af04a2179caeb8f6901ea30a2b79d5150f555bc65568e05152d5bbe3398c290a1e050497ec8250d4d3e7e04a876b0de6125c39e961f09824bf43d487af0aba20047cf96eb214e16bcb67d6cf15e15bb642f8a1118725b1444156eb8ce618c40a086a6add300c4b73c08f2995492629d9248adcb1fa471156e384a20b4414b557b85de0d44abd56e19dae3e9ab6fd4cb07095b7629d866f0c59018e4448062adb718bc31986791c955b661cb8391026a03aa031d1dd00c55b4e1cb8393054a092a9f1ca972d8a37a28eec67b007a0f9c456884923ba18bc2ac8e4b0ffe143a031c3e727c616ec03186712da618b2b6bc04101ea573c01856d587962a42b69c6712aca4f92031d3e30b76018c5a795e1012a1bcc3ff934b0f5620e4a8a82df05b20982b66d5891f225b32780c11f1e01018e04a93e3097a1db401085bb2a2e57942f386ff0de60f9cb6986790c165784031884b1142017441c96d72daa0b64a4256d79ed20b4c02056d5823e046c19694bd86fe0352031c76d004257944298e2900c6047c08d805d01aa52f42378827115552f6a5e837eada716ec9f2862cada3217cb66ca0f16a6588a20bc393072e105c20c82471685588e54b8aad080e58829f1c3e727c619c4b6693e30ce2588c04a53e387ce4f8c42496cd0cf25a0ab67caef15a65b1470656cd909222b293fc12524fd5b2e0438bc8ad93573c02056c781ea003ab62cae70c962b4a6f3cde70c59566e235846f06ea3a529f2ce4b193619e445753e3812a1bfc39e876b0eaa1db4b0f84c10c06008431686332d4a00b42ae867901c2010471493e5101a20e416282d918ae061c19680d7212a32ac5518a7116362ae4b2589ba9957))) (q (q (ReplayFast.packedGroup 6 0x2b3456f94a7161157d642f95f515d90b3eb32880d095e12cc3be8031059e20e2b32c4b5285f00c4406942eac7f4b341d6562facca0eb29f9c063090e122c1fe87250eaa1cf49f9562d88222ae2af8ccbf15654fce24b93f2abab32fc5565577a8761fac58e83cb1569555eb9d95f0a94f1ed497b53dd837e29c28eec34d06a2297a8bcc04105c6189a283c2af0a0d1c9639e95768c4f16042c788388a0f093c15d95d500610ff62e090a724925a6c020406387fa189c392888900c506b61a0844a80c7018c31385072032429c1fe81ad1de319e42628040984f35dc53546f38de6214a262c8551cb906b62838063035a0ff426283b70cb60e1c24b873d0ed21ddc3ae957518ee56045138a351102225cb4f955e898b141c1fe862700c606b41f3888f098a589cb0382fd294d131680c92fb214e131433c800f05fa4f7402044c5a032196c1c384970e7a1da43ba87770eba1314aa782fd075a06bc4298c7710d2179c0348ef114da2a1c5879557037e274c1738343184d3bc65799581146a38ae44b8b9b8fd62bb2283c3fd0c4e141c392c62d0ab258b2283c3e700c638ac1fe876900c61dd486d954e87fb0f9c0319179173638acb1f8ef107ce018c8bc8b9b1c5658bc39286270efa141c1fe4e2ba5a218a439043fd87fa553c3d0c84f0c5238aa1fed1dd0ab20ff48ee862916da0ed412b825d0f4a00c41ee8125001e1e84b124ef1a2f2018c1f38e9f1de158feb3585592a9d3a7e17e8e9e9de32e6c8bc862700c60f9c778562f8dfe1bcc5cd91790c4e018c1f3962f1de20bf412f8eb103613bc6778862916da0eba778d2fb214e3bc2b17c6f3173645e4313806307ce47742ac86290e4247743148b6d076a58bc12b8151001e00c40928066ac5f477431483b504ba58fa8eec63307461eba390c2fd0e413d9e33d82ff01fe4874b124b9b8c4e18b42ac966b23ba45e40318627242e095c31780fd0c5a14ec1f38b9b075a32a4b32962e97372dfc5cd8291001e1b4c7bc8f670081477603191790c4e485c12b86f30f561bfcb17917900c6189c316853b0c5e03f490b82570de61eac9e786ff16fe2e6ca2e800ea2f3018c8ee9179111d5c6e0fc82c2a3bb1c948ee84970e7a2bc4577885f14222734b558ae8ae132204b5ccae92d3f1ed45765575962e2c94b9d8b2aaaaf2c748718b0ea3bb1c9437986ff2aea1db48ee80630c4e555aabbc65b2a862bca8eec0630c4e0bf48ee95770cf219c4af0973caaef0bf431696071c96094cabb56078c5a18bc2ac95bf81ee00c2ac3c411156d55d631380632c4e4064aa7d2fb001d1c9639287552a9d55ce07e83b4aa9f1d7c3b0969e8e4b189c03181ad0eaa1d7c3b084c521b6130ca8b92fb005e079400782fd0d9e553c447885307461c92aa7c6270eaa018c3af969721b6429c39e81ad0ec24becaba800f098600bc0f282fd2b7e19bc2b2865b0a8a125cab995872a9e2a245919585084610841e983d116c5553e577885f1f16284471189cd1872553c2119606aa9f553c7a387b52b95581e3f98a851606235c58a558596422c44544958514dd55d63af90db25f62164aba88052c0e5ae4a4256cf8b16163c39d560185fa56fe36795c303fe0102a2ec2530361189e2dd86272e361da4313c8890b76189c1fe85c300c65c7431395bf0b7606b426287790b5e125c39e955b15d25174ae590e3139628045768a7f060a5ceaae5d60114e556fe2dd86270ebe1312ac2c1bf24f9189e3aa85c3001e018c0d686ff0c4e142c2dd953b2c3e180c95d84df2e6a1304017802d10a221341f392d10eda5d045f3873d0b76180cb9f8af12e6a21442d7884d08063ac4ae196750fd21a9c0ab8af315de217c7c88a11142e283c4ed8c0911322e7cac2959f0666280aac2ca89156e0f2cb844b9f88222ad2313c6ff0b861dac4448b9f001e018c2dd961f2e6a13042ae802f005a214442681ad07ce189c201974117cd189e42883af0c4e1a825f0c9e50f212e7e2dd88890b5e125c39e96ce90d71044556472184be0ed20d6cb9f0b76018c17b81ad0e4221ac28585e110de21a4261832b10a600bc0d3877703bd21ae0d6875d173e16ec2f3808b001e06b40318b9f0b761c845f092df07ce179c3ba969721b65614968877701263dac261802f214e1cf4341803f0b1e2bcc43581a71e623a5e9fb8e2195661044adf486b8eee0bdc429886b1c423a5c17155858b76429c33c88552d052f865cf81ad0be2419c04983e70b765c0c03187210eea436c2619697214e00bc2ae866f17c21ddc0ef8f3121592f8617b804104b20eb41ec90ac8e430bdc37986ff097e214c43592ce835b018c5cf85bb2e86142c2f0974721b6130cb4b92fb005e15740d68be1001e16ec85382f70d9e214c9c5860b0e421a0c01f8c552ad2072c9c94c5585ee0f64abf4be185ee1df4a47877d2726182a0d6cb9f0b765d0c28580630bc25d1cb4b84c30aba00bc86d90a7185a0bdc1f384970e7a5c0c0d686710ec25a7c5f08c5503be283419683d907093156338866f0cb61b3c02097412b0a09640d983ad076e31545938ab90822572a62acf7118aa5d2458a954f16455d2678b96e588222acc3da8ab6835b0f9c5cf85bb00c65d0c28585e12e8e0bdc86d92fb2d2e19bc32d90a7185a125c39e877d2e7e216c429800f03964b4402081ad035e0cacab982d7067e) (ReplayFast.packedGroup 6 0x2bccb7d931d0b761dac03197652ef3178c2f580910c155d96577873d15e22bac2dd862d0a422bb442f8a1113ca1adc3f5878f0f7a5d92bbbc7f711c15d9642f8a0f1812285c4ed8a1118721fac6be8d6f24ae1eec5738897055229fc771914aaec3238449c82ccadf74c742dd806318522dfc31685e30bd617cc8508b990e12076c0e997670e714c763b5876d00c61cf4b7d97652ed2216c17b931d0b865d82bbac1d323b55da65798aeb15de2bb442f8a0f1812285c4ed8a11182e1fac6be8d6f15ce225c2ba971714ca2b4c5608a7f0cca41442668fe8a63b2dfc316862f01ee5da498e57738a6e003abb7c53700815d9639e876d2df65dbc17b806316fe5d94bb057719cee5452bb7caf115de3e44911d71724455dae62e83b30572098ab7dcb7f0ed61db439e976b17ce16a42d18e5301ee00c4b7d81db26395db658d8adf14e22b345458a5506860b9c0f88928aed72dfc3b680630e7a5d94afd82f700c65d865cc88530e1217040e9800eabf72bcc577873d2ada283c6048f9118ca5d8450b89db2bf62254ba0576596fe211c424884b0e1218b431780f72eca5da60ed81d300625d9e298800eaecb271cbae83ad080a5d8e5778f9110c2283c6328c0915e65d86ad5889928765d7c92b909316395d7e8498b22aa932c745398b2715765524546575d8522100ab7dd6fb080a109c2148aef2b723e2c4308a0f181222643f491232eb7168c0205667880a2bbc4308a0f1812599c5795759a4ae2bb2babc29107615d562e0804101fa18d2ba3d74710bd5d4e07e9751acee0104ba7c80d115d5d3655c83cb15155d2620d9164a97b0084a5e5129a25200c2ba3ca172e87276cba0ca6515d62bb40f8959eae7f2a5cb86d70d15595cf696682f72e295c760f88a62ae272a246998ab6a4472bbc53f8aad24462182b3ac5a32ce95bee16f94bb08de11ac0c08382ad3b3a5c579568baade0bdc142963eacff1ffc59c5677901622bab35c88315e1599635b871aabf750bcba555e7ad7221faaf0c2df29760a5aaedc7692ced5636a5d83b0aaf328d4abbc9532c4555d65498a61159239a455451d188de4744235556b9422555e61c8d3314fd30f642f8227987a2bc2031c0630b82121c113862caa9717e496f53f38be21a92778d55b1de14f6e33793578ce601028bcc2f710a542deaa58b0687cf0bdc1ec836d07cd3bc64e786e915d128965128f47151128967a3901b14dd0f9e1d682af08d5089e444822687430b64237422780c6121c24583fd144a0e8411387750eee1d743b4865b0b82003400583e7092e1cf477890b7099200b40178c572e263d440ef96db2bb65c54afa81ed146a273cb4e50b787ce018c00585c1090e089c24583fd07422894778875d0eee1da424b873d216e17e4434968b2af259aa85bc22700c61704243848b07fa28943b48dc89de31dd43b48ef1099200b485b4ef1ae6621bc3198f011ea128964448a249d133a542364a25844e1da43ba8a25099200bc03185c1090e429c77883a11d121ddc341803f22f13a261d082270eba1dd43b48063090e122c1fe8a250b82429c7788777001a132401781df092e1cf479895db070e196c63b9581144e28d444b955f15a62bb43f594711609289603182270b82121c8538ef10c6603dc24583fd07420f9c24b84b300622bcc341862705be224c1c3875d0eee1da432d873d0d06289417b92cd075a0a0c3134a259c4231dcac08a35112e5d2cabb95568743222403182270742121c2e086730eea1da47448a250c653a262f897328a0f29947198aea8743018c339866f0082089c24385c10c6603dc28383e7239a122cb4d875d0ed21ddc3ba865b001a125c39e83a10d3a1a6c74484c9005e077c9ab93db05ee0eb41db8e972ae94f6e1c38e972ad631da9abc2d91e6220e43f48af3112e28d4ac08af09d130e1c00584970966179c01882d3049e20e43f4935703065c0c63b8af32b023a229abd4bb26ae3bfe42583ac8743121c2e0863301ee0e1c8e6875d0ce619bc02087770ed2196c24584970e7a3bfcae386ab10d2214c17b83a115e631dcb3295812b1a28d45cf93c5912e1facba54eff8eba1ddc00685f109661aac01882031062209477f422780c6121c2e082270c594a9694293da9e970a5c167c8310d4d089e03184870b82002c16782270c66429caf34dd1981257d45794cab90b23742113d3f30ce219e4af080630b82121c8538041001a122c1fe82cf001618cc7a8802b04ce046c01692852d4a12141f384970e7a5a246558227095e1d7c3bc8ae915e259fc73693c4844f203407084970e7a13242e392a50ec20b5caad82c3043e0894113832f00ba03543058f4aa54b038424b873d0efa216439d81e700ba4a945518b2716422c4c3da95fb16f63d1a952c021092e1cf442f8a11141e273461c895b16a63724305885301aa0b9419f92a52cf60cd4b3e969f1e2e3d1c736569f90fa1ed47bb567dacfa2a72655c80d0e7a1bfc25884b70eaa1db445580210c060384425832d00ba42541bf80dd19562bbab35caa7165655d41dd8abcaccb19bcb4a846eabeb5bec44b42cfa5760b3aa53ca7d037e298a94dc88f09664a6aa17c861141e3024711889b0fd62e7a167c0630b82121c31980f709160ff49f98671214e19e402095e107ce30fcb3284970e7a0b3ca1784ad15e22ba4afa8b211636)) (q (ReplayFast.packedGroup 6 0x33ea7f4c1bf06ba218450889cd0dda12748d88553142e276c46392731436232c5078c09128a3fa43fa9275082a5eda93ac35d11c227b43e28023292e0bb493a57b7a62a1f144f689f311c2237492383c908993fa60df835d10c228444e686ed093a285c4ed88c724e60d744308a1713b6437c38b8719141e30245088e23113215d409e913f1fd2341c92157b582825ece08d8182af63457c3cb57af80de41027fcc7f51ff15eb60df930cacbf2794b2f8bacaf572a1c55a8d4f161d5ea62d48030af4f0d8c1b28a3caf4b2a7c3f58aa0af47022c8f6579f952a38145554d6985de58446b48133009a2e3aaa9c03d0ce6394aa52c9e9146d02568978094966717dc5994fef811a0cba599c5bb16652e264a28c39271e2f5c3d98b889b6f284461c8c6507824e3c3d98fee97b7435461449b9868e29ea37ec34714f9025637e86fb012a1b143e389b91b6e2cac553876d0f8e1b1437d8a8f05d20f043848b2914ea2a3c1ae873d03662f6a6dbc70903b636da4dcc6fb137202543e386c50e12076c37e8db783a6519429e8db6a8f316ec8c9c0930bd540a607a862e9b6f003c2e182fb2aa526e637e80950f8e1b143b5876d0e7a36dc5668aa303da1a1c54582e9164e0f045388b1b2eca18340f8841b06863e144a8895512a625144ad89db146a2f5c188961d072206d4023823f0f561fa4a52871d113e04a426784cd0cd622f44dc4fef92ba28d41c88899047e389a6dbc6fd012a1f1c3b686fb0e7a36da7cfc3c105d20e42753c35d06ce28fa6dbd589141e30247538db7153d3a9e3628ea7169536de6d38f8b2b1228444a28a0f16a6285c4ed86c514ba29dc0f8907f067210846db8ea78fd2287c3d54db79c461c6486f871d227e1ae445b804517120c4a04ac09515e505860b08b62812b1bf43b6873d1b6e3e7c37e876b0eda1b5c39e8094838f0f0c1e2838b20523f1204acea710be0c0c5088a17141e319461c895b13b630245a992d31fde02545648b1905de0d4420d91f516960cd484691f903d224640e39193222a22028c9cb19141e30245a582ef1fde0d445a991f523f224e43f98a1112b630e420d908d142e231c1dd83c5059a5e7c46a8f6d2326194c528864f15b651e4bd0c5bb2e05025671980948df71bec0314fef94da3fbc537579f96321eec17791f52ed32d2c806d1f911a93e7e39e86fd0eda18347cf8b1f16522a9cb078b2b164a29d454782e907821a1c1ae911d10c2284461c8945140637a49c7900d0b963b5cabdc5551f4d3e7e6db8aef2b12284450b8a0f18ca30e44ed8c0925a63e7c5448a871c66296a7cfd57b1f3e2c625d1c3b30f3e2e8aa25d4bb17461e7c29e83b3261e512abb1c41115752e8e97d863310a217045d183b2accf485c3188851285f1e7c1d9531d87b60a241d6472593ca1e3a37ed31d0dfa1cf43e3876d0ed61f6c64f882b285e1c9407b9763259e2d3419f9666aec703dc6148be72ed1464e5088a171872276c43f9192abf711ac237817b070550be39e95fb285e55bc967808d070950be32d87b32ec658b47c88861285e28445958abd151e5e7661c8b48ac5b58b459455fb81ee20ac3d9873d185257ec966956f18ba048420286a715de2bc442f8dfd141e21fc60496692ca2192c5865791acee2b3abc7c54125f5591e07b8402a447591c911578b892a003a911d22315e159de55f864b1589366698e80630e1236640e99677086210ccbb89625ac4a2dfabb8d773008159de03187091b32074c0ed82f70ed64c74b3b92cd07b24c74bc583b52ee2476c2ab8632af1703fc07e83a32ee61db41018041101a003c1618531106244eab3bc2f72ed603fc07b97730062476c00785312f15366603187090eda4c744e3978f03ba5e440ee89c72cee10c4215839d2b6a0b8c6cc880b0afa20e2b3bc1a105fa0ed407b80fd2eba5e6c02086792ced5e6e40682d905855e3e3b689c7263a0a2c14881d1261e5dccada978eaee75dccaf5578f938e5d5c1d6978f029a212c31397999cba0102bcbc679172d5e5645797938fd25d02bc8c2fd07660eb407b8431085656d401882e31016167c41c578f875a212c456531d91124c72a17cf91285e561caa3578d85fa0ed416194eea61f0bfc987578b89c21252aa3d54715115e2696683aeaeff31946b84cc7998e2262bb6c5c10c5e18b407b85310061597e290862cab731a9c28886a4a63b018c3b6931d2eda1b14b2f86c52eca471402080fd2b721c84bbf55b9880a56e2bbfc7092eaf271cbab81dcaedb5db498e86c50eda018cbbf82f70e12076cbc48ef707c64b34a9a8535104a158aa58c36b29615dfe36291c52eca287c5af87af0c5201040a9872116da0ed2bb6d31d0d8a1dac3b680630e7a5dfcb2f86c52eca4714020870901fa1b140d989c716be1ebcbc5853503ba00c417e872122924d740a48429028a52f4bb6578b852207445b683b2aeff4c7436280632efe597e38481d305ee476cb2f57898d8a4714bc3d76500815dfe98e86c5238a5d943b680630e7a5dfabc2c4050fd23032bbfc6c510be5dfc38457838fd240c2bbfc9c70f561fa4606840500825dfc07e978190a20ed2bbfc0412efb03f431751c590064712bbdd40303b95d9629d88010f514c7698e8af2aa87109c1d0531da63a1cf432d95429c5738ac50750e787a2439a715cc091c555bee1e88882a63b) (q (ReplayFast.packedGroup 6 0x30e46048df10fea1fdc8ce97c8ad0f018c04a97c70ef94cd604a877d0ade01bcac8933515d556463e585350b4e12e42b153358ade01bc32d873d266a1f34614873919de1abc6df91eca66b4cd453253eb9422285c5078c3923e2276c604919d26b65f7299ac73d19be1cf442f80630d5e02543be856f00de196c95a873d142e276c99a93eb1422273461c88992b2207b4ad38a771536422477186651ff1564644c87e92b214cd66bc9334ab23196c9a0cc2926325e8c8f6850f2b214ce696682f7080a5f9a99ac65b266a4ce49ae497f810a003a037c56f012a1df439e806f12fe29b4587934110be283c6048e919d22226a9a0cb1d15b6139439e9341156a5a1c42f8b052d5a28445078a1918ca30e46048df117d6359c44b889b206a1efc3e082ad2f915a1e6b88a11141e5f7cb438c3918121ecc416881f11362204a088d38ad0f16ac50797df181219cc337889700821fa4b435341887e4d045078c092fef2e7c44d497f8ade3e344bf4f21a57a3c82bfac1ed153915a62b48716afe71a44347924711c226642cc84a50a9e1ba2707d17b111d25fe04a8ae914ca383c03780950efa139439e897f15c22b5c42f97f19422285c5078a1918ca27348f889db181237c45f590892fb63294be457ef994a3f1444d57eda1ee3f124bfc3510e7a02543be88610d5e28444e68dbf0ade25fc3e595698a6a169c2b14fe980b20cb24bfc73d012a1df4272806f1c1e3fa4ab488611c461fd42b78af1141e302444d84051422273450c8df1187231948f8908912fe5efc5418eef2fcb2a6cbe1cfc521eb195487a556990c2283c5088e230fea302450c8df11872319455d8ab123e225fcbdf4fe99c1e01bc04a856f0efa139439e93411422285c5078a191872276c6048df12fb63fa45708ad7233a47c4652889b082a2d0447089992f853fa621f934106c6388c7f487e9005e1f2c29a85a72ad220e4bf1c2af0f59383e1a8856f012a1df42d5816300de139439e88611422285c50789cd13b63024bed97e50ce619bc7078e23194a226cbf187e915c22aac8f890892fd604148e7cb61239d5fae77695949ddf2f1c17b8eef16995f8e4308a0f1812388c652889b0fd21014556804105b250442378af112fe2f1c53f4fe9887e1abc50889cd141e30243bf889b2fc642247f457e5812a15bc3be806f2fca1cf42d581631c461fa4bde8aacafd34b3417b97e7875e3bbe1d680f71ddd5f9639e8e0eafc710fc50b89db2fb61abc5088a0f18121dfc652889b2fc23fa6bec8fe915195f8661c91f1249501be2b78f8d00dd24ce50c8df1142227340b3934f0d2e152ca49406f80de2baa14fc93311320a7c1548210afbf16ac0b197bd10025f5640197cb808241fe0bc86a682c71f2c031931a80df5f4c04a856f0efa139439e806f14c629ccbe58a690cc6199442f864b1422285c5078a19187247c44ed8c091be2359c9ad87c116822384bee907f16c226640b157cb94c61cf442f97cb0b561a1c357865b0e7a18345088a0f139a30246df931b069a5f52be5c5ab0d0e1abc32d873d0c1a21845088a0f139a30246df931b2f965f5652f97bd0fd25f3444c57cb90c2283c6048a1713b64d6c50d88cb142247c461c9331233a5f3446e8b6118be25045a082cb026211428cec7c126cd01be39e885f2faa5f4c04a877d06a201ba83fc6630cca192c470906f1106266408885990d2d01be39e8a171422273446384e520fe2b84585806f135a06f413c919ca0ff28444e6908923e21cf450b89db2fb628646f88c3909ca41fc56b86630cca2d044708b61133219442cc888302221a5a83fca11139a422439e8a1713b65f6c5078b531812305c272860d00de41fa4ffc6d113fd01be50b89db2fb61abc5088c170cc6199403797cb11c941febe68c5f20fd5f76331866516822d8432883cf11055f5639e885f2fa65f5457857db83de1fdc9a457d9880a5a4417b92cd075a3a7c1d7825703be1ce419657d78aaa1ba2beacad3141e302439e8a1713b64d6c343860d2f9a317c1a88a11139a42245078b53182e183483f57bd8b565ef43e69122af7b00c40bf95b8a673095c8188b5f001d4c6e3e5931aa487286c4658a1118720f3c99c8882a3e330e44e687bf23e2524a4bfc6af14222734bd79089142e276c61c81bf265e1bb45b088d511b212744bf97bd2006490c45d57cd8d5e283c6048a1713b64d6c44a813d2f9a1c5abe9c09515d15f467348ab2af9f1fdc789531b8a6a158a164c2c926355f362ba9040a65f0f4c99757cb93025ef2985c64f26155f260148b61133a2d042cc92470d295f1e2dd97c58bde178a6dfc73d092e36fc03157c396c2166432881650d255f06142937caf7f359c3258beb21065274441524ba662492a2b7c56f15d94fae44a8d7680df1994037507fa0fe07c417893eaaf7b00140f584d10e355ebe25287bf0dd14fae19d813b2f5d15be2b78aea9d23343c5cf4e1d8ae2478a2b7c73d0fd63a449f597bd1c390a0644b8a3313ca30e451a89cf1bae4c347a68d65175a154413d81190ade0a048f157bdaf7a343c52f91dd10c2283c6048d4caf7b29ccbdc885eaf775edc428965eaf73284450b8a0f139a30e44ed8c09261a3d3471f8d651afa4d6c92b827b0aa204648a553eb86a24faabdbc9cd18724d1a9f5c7eb27d53a4604a8a6b0e7a3a4471952758302) (ReplayFast.packedGroup 6 0x5bbe369976505f2072c3bc934b02e61a94304808d27255b8e6258aacadc3003c6fec04110064d2a37ec0950dfa2ba26cbc6d10a7a12546cb8f608dfb025432d822b0dfa37f4031806f0ef230a4ae996e100b247b2b70cc2926320b7401580630202003c0a58141302a0fec2388375252247b2ae9c5bb2ef11736441887f0f7e435c33186650b9a37a41e29739150d435e54d8de91505173653b85cd153d37f62dd802f18524c64b7795e528d11bf6115865b0dfa2bc439e885f141e30245088c39263201bc16e802f0ef237f42e1862f0c5a03ec29d8ef32ba537f66fe96a3001e40c43f48b4a9bfb3694c0c46fd8456196c037873d21ae37f437e50d784d61dfc3bc82090e7a2c745678ae1154a1abc6ca885f1422283c4e68c092ffe435c4f88a8d0aaa0ba40dc87c5140258ae80189eca1af2a9498c962b157660447029783001d1bf6115806f0e7a217cc0982dd0cb61de439e860d1422283c4e6894512b6605cbea85c30c5e5b7407080fb00823bcc12887ab0d5a5fe46d38a01152e435c343826b2dc606cc37686eb0aa6172453e86fd2dc15fe61fd8297043e5fe2beac65b26320b74c0d800f0da640c4bb288252fa9606e1fd9819b02a003ac0bd31905ba5c2c44183b7302a003c2e1862f2dba03ec0208ef304a25b8c3d581b30d5a2a5c6f48a7b1b2a29f2c0ac1c904aa0a5ac09c65b0e7a58acc09885eac57075416e802b005e0da45e39801301a5b8c197962b012d604e5078c09142e276c32d93190e7a604400786d304aa0be481895ef0fd2079c44c93492a0160460ea82dd0b8618bcb6e805901f6010477982510f5653fc11297f9886e0b0a4f8cb1d159e2b8454686af0946365442f8e0d0372284450b85b50b6622ec8018c171d9e26244f888cf0bb21f1403b97f8b01f3bcc41c580d86ea602e0c08472b0131b4429e89c8b00f2c745678ae1154a1abc2518d9510be38345088a171086256c4ed91a7031e06449a488950af21fdc1cc81372081601654f8c4b156960060bc8c2aacaf595c54a4fe985f63fa2115c65b012a01bc3bc873d04561ecc3e68eed26ba03dc42f8a11139a30e4c009803affe2c52c00c7b311020edcb3357ff963a2b3ca238ae0affb03dcb33915382461a9a115c09504562ba2315c53525a108ae32d943d045616ec5bf8c290c5a003c07e853b2ff91736771973884571cf403787790cb608ac42f8a11139a305c61c8a1713b617345078c09287a485c315825f22a518ae428884d0f561ebc3f4862b11325e1620283b4a87b1b4429e9765238a5d52a16c0f70c694c6e17b943d00611736bf8931916fe4c6c5648adb163a5ab454384a30ba2220c2e685d8a637095c00786d305fa40c4af787e9285908ae031865b00de1cf4117822b10be4c6c018931916fe485c07b800f109a5e1298dc85f141e3024117825716be2dfc00781c9206257843f48b9f113108ae031822f0cb601bc39e822b263600c498c8b7f242e03dc426885f001e5e1612f87212f0a1eaa98dc22f0cb6095c16e8b5f26362dfc00786d303920bf481881b10fd2079c59689d4affb1b4cbfdd1c500814c6ea5d931aaff300542a784f4a6370a5c98781c9001d08ae031822f2fe24b34018822b02fe30aa117c5a9263508aebfc822b045e4b3abf8c3e105ba5fc2bfcc2f72fd24b34bf8803101ee4c641d9825f0572584c21d57f184ae5f7e0ea829697470bdc9668ba2afb30d8483d568784ae40c45af9334abbb0b9c485556d81fa30a2a73cf79001e1b44a734f798da60bf47bc544b944e424c925c4132495363e0148b61133a2d042cc8d8e80df01bc5774b85a1121f045c25361884e10a40205335a61e003a7fdc7bf2f5e2e1659e8d668adf422459e919c80df5f4c2b78f8d012a1df42b7806f2b221cf499a8b850f6620ac77693612b4a07b47fd8a6d163a2a1c54f915928962ad27fdc0950efa56940f687b30e7a1abcaee944b1ff655b45ca8dbeabbb29dc8d88a5ca89703dca2555a58b7651e404995a4a6c317bc355812120cd2e1699a80950efa15bc03795910e7a018cb438b8514da2c74aee81ed150e2a7c0df835d10c22844507894518125f6455a83cb26c20c5aaeec0630e7a2ccc528836710c2283c604889b080a5fa4b374b858e7a02543be856f00de564499a80632d0e3fec5c28a7314d25f7c0f68a5d2bba5f6644b889b0fd21014bec57df89ca35d45088a17141e28646328beb23e2276c6048df126b63294be4826b2d6f51e40184b858e7a02543be856f00de564499a80632d0e5adc42f81ed2b223fec2728a11141e2514604889711361fa42028b852fb25fc4ad357d9ab2252ecbf38e9f109e0bfc3d497c78a7a003a5c2ca83153606fc1ae94bb2fce0b945c291ecad6f1cf40318ffb09ca217c39e8a17141e276c60497db1136101477796a7141e302444d96b71422273484491f1141e30246528a191be231945f597c8ad6f10147778f4515353fee2728ffb14e629a452f97c7147a2cccab68f912d6e296c5088c650fea1fdc8498c3923e210548ce8ee316c53fee2728ffb2ada5adc5088a0f14321fd43fb89cd187230246f88cbf156229e455d8ee323e6453cbe44ffb89ca2ccc42f8a11141e273461c8c09194a226c20297d92fd247c48448ffb15625fb45484ffb9ff62a6c52097c79aea0d946418a11141e286471186510c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de439e816310be284450b8a0f13b630249ad8ca5112e226c87687e9252a2b4a99cc3cb06b24c2669984151f4e00e408994eaa52b10144e691f11872305c35784a31b2a22d413e87b32fc2473c53c82e1297620e4654846f0b460974a0d51cfa65e06e446a90031402457e18485d4a1db2afc53d8c3923e2453c99791ce845f1dfc0c7809500de1de439e822f21da2c7458a8acf15c2173455286af1c5a365442f827d141e28646048df111361014b48908b227e265c58590010f8943b6117818f012a01bc3bc873d22be43b45648adb153e217c5088a0f143230e46048df10dfa225c44d8405055a540420f913f2d5a2c149578882a2bf0c0c3bc873d158e2b6454e885f1422283c50c8c65187230246f8889b21721014b4c913f16064004bdf513f82c6452a876c22f0606063c39e86af227e38b4876885f1422285c5078a1918ca30e48f889db181237c49ad889b22be2b5c54a91a78dfa5fb28afc89b23e230e44e686af116a1f04bf097bf2fc943b689f822f031e01bc39e816321da00c40828cdf0d5e38b444b889b0fee10148a5915f152a42e4555515f8d5e217c50889cd23e222d43e08fc522bd43b666f826b0d5e38b444b889b0fee1014876915f21722aac42f8a11187247c4be1515f952a2a4442f97e1142143b616e90eca27f1abc1178303031e01bc3bc873d152644fc0b18cdf2172226c554840522970b841b48bc708d5058e2d48162a27f2afc42f9791158a28445078a1918ca4fec7fd8c39181237c4bdf50ed86d20fac235422f8e7a0254037877921da2b3c570885f143237c45078c09162a173458e86af1b2a09f43bf818f1c5a225c11787f7161640043e289ed13e6238446e9247252943b604a8ae915d6063c03790ed227e2b4a117c73d10be284450789cd181236fc44d822f267144fe39e86af1c5a0bdc1818d9510be06cc5088a17141e286463289cd187247c44ed8c091be236fc45a935b11361f0420297e12fd25efc1178ab107b24e32876c06f031e1de439e885f157e1abc39e8a11142e283c50c89cd13b630246f88dbf26b6329444d84052fd208bc82dd7912fe62b12814c4a3139a305c9ef4d7d8bb2174403c8d5e831f063c57743318f9a5fc2115c6630cca43dcbf688d52eee22620c7c09500de1de439e860d0456556c0c78b0f2abe2b1c5888b1510be284450b8a0f13ca276c6048d6f1afa495c1548575227e1334497898f1aa2106c198915f0f7a09c478b418f84560254aad806f0ef21cf4306818f163a2c8c56795f910be071e5088a17141e27344f289db181235bc6be9257055215d489f84cd125e263c6a8841b22be1ee413786ea831f063c115806f038e35c26dbc5bb0bc533be1f081d505ee0c9a5b2ca8907822a8237ec7c121d9071e39e877914222bb461c89cd0b76171c32d965f0fd61fc4a208ac8831f08ac04a955b00de1de439e860d031e2c3caaf8ac716222c5456c885f1422285c5078c3913ca276c6048d6f1afa495c1548575099a04f489f9041125e263c3258d6711061ef43dd81c70a525ec22e6ccef2ffd063e11580952ab601bc3bc873d1ae2284450b8a0f0b9a27344ed8c09163a2c8c5678ae12ffe35bc6be92571b2a128c6ae87b9031d17362e68a11139a2bb43da88b52f722b222e6cadb2f722b720c7c2a9031e452c89f8d072d7d08ae32d806f0ef2025439e85cd0f6620ac776822b16ca2c5456c978310be4c24581422b8b9a1f2c77687cd10561ecc115865b012a01bc3bc82090e7a1bf45b2c5bb185218b408e90db23d91bf6082865b09925e0c42f8a11139a30e437e97ff10fe4e3cb5146fd90be28444e68a0f1812285c4ed8c391b6e4fac440887f07865e4437e8b05288e2b5a37ec6630cca192c327973915b51736be986fd00c608ac3bf865b00de1de4104873d16ca173458e8acf15c22a943578d9510be284450789cd2ffe09f46db830305d206e44f88a01200615544f687c49b6f2b845678b1d0d5e365442f8a11139a5ffc13e8a1713b6256c60b84a3154a1dfc3068db71616198c33290291f3a5afc7fb5029908616d48d3818f03224d2444a87f707320e4446d810b20b536de5708acf163a1abc6ca827d0efe1834343822f300e00c42aa81051fed2d962dd8c290c5a14d439c91ec8b9b1cf442f822b0dfa536432d806f0ef2082439e8a11142e283c61c89db18125bbc81485cd2d462d945078c09142e276c5088c39001e1b4c6fe81291b6e198c87b864b0c9e2b6c53e935b11c25f368a788d49b6f28443068b0530220ba4be68db68b9b220c43f827f0b9940a6a6c80630cb608bc0189029020a1a1c39e9813001e1b4c53f82e9083636dac09ca0f1812285c4ed8a111872183453b8a9f001e453c8f8935b1bfa2354be6812918be2382b77c6fd0456196c03796ef30262d962e1862f0c5a03d45b258138e7a1de418193eb2e2e284461c94d911060edc00781cb05f20c9c1b496e29bfb1b4cbb28dfcb02327345828ac515ae003c35791f10946063445a8bd10f82070c8d3891d2ff35afc46e53eb942230e45498a9515365a8c54f92f727d6220a9bcc1b326f1536600686d129b15f568018e0ca7d71efc5088c1715262a5454d8a9f09464fac2ec811529395bbe031865b045e00c4b7790298b8640a2b77c65b2632018c11780310ef2003cb7788252f071a84353817d0c11) (ReplayFast.packedGroup 6 0x1bc3ff867102c622bc8f088a9108e212cbc197652b761eacc03842b178e5ef4940877d064e08c4805578390563bb4bc195b9023618bac03c7ff0ce25ffe454884723c222bca3095bb0f5614f4bfcc62f0a1e0ea421a57f3a9ae2bc2bf8c08f26f55fbe0388b58afdb5a948f657e5908640b2bf0c6af179e2d6437457d3a142545abe4c257261d5f0e15b81a9040d5efe2fb85e2af73210c2e9537b8b764deabd8c7d5111d3c3607b8f0d26355e46296853109c55dfe2fe836f011a05f4788577793924d72b9ccc3911024cc44ba83cd11b2064cb82c91b038553a60fc94e8addf0d1c6a956a784be06c2b15c12102460ca2ac7ca411486312c52b4d61939a2f440e08d60aa0f391c44454eb809601f2781c8391e061eb22b6c5b500f515a664181670c9e194434a8b61133616642b68568a9cf17dc96f54e186a6296286fd45d11a913460f590df191a15dc268545da006541c45954478fde5002315c7cb0c5501be0378af2a8870bb445d544185fa5172a19ceed1bf94fae17e83b2a7bf0abc41c538d9112454e415915318e1304e3768c1327794ce69b083aea6130b9c35781bf068638cc94ac1c713ad473e15c83aea2eb0ba45004ef59dea52ea834c52d20d2158a89fc2d910065042879c293259141a640f8590a053093c1d6500b85c2058c89f8c2b300232140bf809500613e0e4468f8d111231c4723811f2a2e47b2748c1bf06ba071c6c64e2b8b5656e435081410bfa060a66fceed10063e0a64ed4bb084e11ba0e3c9cd128a402c4ba418f8012025a04ac36903aa08ca037caef19be063c037873d10be196c5078c091d22196c715406f812a2ba439e809500de1de40c78cdf20d2071c7e28a9f16322b24aad8adb0946365442f8a1118ca273460b8d5d116a1ee48798b051ac22a1c64e958e9ac30ba40dc90291ac225d2879c7b3153e32bc4488a87076e0ba4653911514a21014a80908b86ea060462941c799be1cf404a955b211643cc306885f0fd6283c60481c71d4543ce8458cdf0e7a02540c78fc52ab62b7442f8a11139a22d43d98888a11701bc3bc8ac0a0d34aec0c74fc58b7639ea7cbc2e11071365e1848cd499bf3e340c74ba381c25842509c3b906b2112a4f8ca9b05d22a0a4dcc141008108be8348040831f183439e8095031e08bc5788ae905022baa089c11326e10a0657687eb112e0a04a7045cd9ef216eca73800f1dda14f48ba422f95de0254574873d19be1734117877f031e01bc3bc873d1372217c5758a11139a226c2dd86af1b7e5de4b538ca5142230e444d91f113e2469c54b49f195363f1454149b98b9a063c44d822f00de1cf442f966f2d4e28444e68163112e1fa43bf86af194a36fc3e289b91f8a2a5a4dccf4514ed1f162dd85e323da024c776803126820b74aeb45cd8e7a337c2e689f1045e063c037873d0f8a2c74357885f1422285c4e689db1b7e26e42dd889711361fa42028f79001e03fc17f8b7f22c20ebc7a0962514260544a198402937316ec29e91751b2d1f162e689f10f8a08bc2dd818f012a01bc3bc82090e7a225c44d87e9080a217c5088a1b18ca232c4dc8a13173e225c44d8c39055a171c3068ca523e229fc8a78ba2942716ec3bc82e1142636dc3058375297611a406591ec97472e8c87988e1082a2ab25d1d3391561284e3e585350c661eb41d1959a93e308bc2dd806f0ef202544dc97788b9b08bc0c7809500de1cf40b185cd19be2bc43bc85bb1372058c39e889711361fa42028db710be284450d88cb17462bac61c889711360ab465291f114fe453c34385c7041218341a389f1155926e603190db22ea3bb22e6c3310b991f160c7806f0ef21cf456787c51372337c53d8a9315921dfc652908a93731de45498ac92efe270c5138a350dfa329444d84052e0a44fc56290f72fda193c84147c580de1de45678ac9045e063c39e87c514f626e4562885f1422283c61c91f11812453c7718ac5194a225c3fb885f14265f224dcc77914f62b3c56486af0e7a058c4dc88611422283c4e68c3923e230246df914f1f2d416ea5d97e69f2f1a1c53d8acf0b8e08243068ca5112e226c3f487f7080a36dc2f9885f148a286c1af88cb13e22aa45d1c2e1297611bc34f817f2fd527c61e593088f8b16ec3bc83310b9a1f2c0b180632ef11736bf4931b00620ea4a3c8ba300c508be577877f031e0254037877904121cf4117929520b617347cb8a9c8b9b1dfc94a86af239e2b3c57085cd154a2a346ca827d05d2217c0dc89f1142215544ba962b0f89473e357877f271a38b48e78a9514fa422e42f8fc585d20f045088a0f187225144ad91f1181237a437e889b21163f144978117021a0c540dc96d2a39f1abc71684a31b2a217c5088a0f139a305c61c91f1181222d444d87c1239e5f0c53b538d95262afc53d885f1422283c61c91f118121bf499797eea52b2b245878adb163a2a1c42f8a11142e283c4e68c1718722624604914f265e225c44d82ad21da23544fb87f90aee15b4a2150ed9ad620fc996505b95d21dfc3bc82090e7a1abc82d8acf15c2173454684a31b2a07040dc89f10aaa1f144f689f320065fe282dc6af0ef21cf4876885f1422285c5078a1918ca27344ed8c091be24d6c652905b15a6302444d8ca523e230e460b89cd0d5e128c6ca88b504fa5f848e797bf1505416e82d8abea1db)) (q (ReplayFast.packedGroup 6 0x10140a595e52cfa2ba44258c39139a4c348c08d64acfb39b4b39c2ef072558ce54e8aa115262a543da88b4ac5319c4bcb88a9115a20340a580409b1f28445078d8f0c5e16bc6d38a009b1f30e4b3d895b01c2369c54b8eef2c960e4cb4f967c8ad301bc11286710b7630a495a862d21b617acaf2814b02824bf445742258e7a607c578873d10be58cc3bc84e5044a196c2dd81e12ab61cf45088a171432273461c89e513b637c4b3d962929ce15a42dd873d1b7e363c2f585212d4958ce2dd81e12ab61cf442f8a11139a30e4b14977900c636fc3d98ab3263e2a72112c06f03c21cf4112885f0ef2556c5088a17141e27344ed8b532c662c3c5358ab31cd22a72b19c5bb18521cf46df85eb2bca052cbca42258b761cf442f8a11187225144ad862d21b65de41124569961e2acc54e8b031622293c98f87bd0ad1363eb3996330f6a3d349868d65175a4c7c3ca855104f60f1455a8ab1148609143f68d8eac672c6455b8b0714de58cc5295673953e2a4454d8a5d148258ce8448568ac531cf442f96b91bcd5896b3d96a32aa242dc3da931f155651c455855fbafa229aa112c5bb044a3e5e55d8aa5151a20c61dc835905d226ca112cc2901c259ec8f68069044a08c67778830844b369c43e969f2cb1078603787ff0462078441687c91dda08947cb4fe982fe1a9a112c06f29b21ecc39e8fe90cf2010421688ab1092217c5088c39044a0edc4408af0844b11ac23795fb02360894319879f0585573e2dd927f23da179c285860b0efa05eca2fc37508e13fa6a6c91e1115e10b4b144f9780de07847cb8eed01ee48743ff87cd290a3fa290ed21d1096397286bc43100813fa68f092169f2f07843e487b304621cf442f8af11bcf284461c8de71ddf592c4404de7942230e4418ca7716922a420f0c1e11dde01bc3ff81e129b2379c2dd806328c22d3c3e2867110620104288d6890a22178a418c06f0ffe1df48358f968f8b16ec117c62f2bca17aa0f0cde71f061f1403782311bce435c33d86710cf251843ff8063045e1de40208dfd03c20fec1fe85bb001e20c47f4945e90630fec3ff88312ce622aa117c77d0b5a08ba9a0c2d70081435e03794610ffe5ffa7f4c0f50112179409385f703111f166f385bb00de1f1490b8f6707fa2d3c33d96e09bcf01bc3ff8de70ef23fa486b82e1107251849a0906ba0d619e42d65461805a00bca2f506b8ffe22a4457884728c25d9483553418ffe19c46279429115d435e4448fe90e7a217c5088c39303601bc3ff867102c65ffa1fec6d10a7a0ff27f4c06f0ffe3fa445588af108e19e433d97fa9fd310c42199811108e5e1a6f3c23100de1cf43be8de71dde343c3ff94d91fd258943ff94d91bfa211c3d5958928b609845088a19115e5a2461c8df10cb619c42c98af12e2e1a3c86b4fe98ffe536489185a13046211cb644eef80de1ffc215936f0f8a211c42587a92d1a14d41ee97e69bcf08c439e96cd0462379c03787ff302a03dc7f493411dde19e478655a58f56213c1da53419bfa10cc390503184ba01027f4c84710925d948e296869e1b56d44554eef80de22b4ada853b23b618d26f3c88900de1f143ff903103c20fec4189797115222ac33d9673008120c63ff802f108e21246f397650f56573c29e96331fd201023e2c06f0ffe095c3d587ad0a7656d43d0c8470f4222b2118c06f0ffe08c42dd87c51dda1f343e5809328f2569478685e70dea436c261877d0f6218cc316800d28b6047c33888ab2ad2182a3e2c23100c620c4a3c877900c616ec03787c5005e14d4c0a97ec8f8b16ec3ff803106621f14bbc483184621df4ac888312b4a00c2418c06f04621df403195910ffe20c4ac885bb0ffe17ac5a797a326825a9433d853d2dc120c681897e9259a5f2421884332ee108c603787ff106220b477687cd0f9608c4a6c83ed1dde0da4615846b024210b4c03937d90960ca2777c7ff29b23bbc9a181df034e4df43d8853b00825b2e216979a9ddf5364777962591565e5ca134eef9092212c5e4811d24fe229431742318e7a01bc1fb82311062217c5088c390f961f347768eef303555a6425808d2bd13bbe17b80f72fd24874c088849114a485a418c23100de1ffcb1294d91bfa20c43bc82e110723bbc01685ad23b62d3a777c7ff29b23bbca2f83eb2ff20614615545fad1a517c01854d9885e3fa633d88ae906301bcb1280630efa55a44188eef005653643ff81df1fd21eaca2d9817001e212cb654fe9908e5e5cc124831ac4a018c3be9569178e01bc3ff97eb10621684c108fe9304927fe2e089fe9fd300c45e387ff108e212c3d595cf050a3fa404b8bc8b04b52dcc11d427115560861b5847308d605d4a134eef88564dbc7778847109214d46f3562584620fdc39e9625303f217cc0eca111872606e5789717155a60666258a96b02f22ac03757f98ffe40c40ea98172eca1eac3d495cf050e5fe2c0bc36f0da25e0ca7f57f98a7a003c7f4c5c31fd25a1e020867b0c5d58ce42488a52ff1589603787ff05ee5a1c016802b01ee5fa498d921d086658cc12f96252f8d5a1e037981506625a1ac0ac7ff2d1a00c442385352c6622aab43c06300de1ffc3be956900624b34b43581395ce2bc454b907d155960462199807af2e0102a2fc8470a6a517abdecab118962a6abc1c083001d402ea4188ac8463) (ReplayFast.packedGroup 6 0x5b34a7a8d990fb6327c40f80f7008210c45ba92cd2976048c09290c924455b363d08040ad9301bc338867b0cf244bc3b5876d0df616ecb6494f51b32327c2f191ed011e182aa7ac06f108e5e62a30c0c925de01bca3094f52d9a366440f95b5115d5b3636386c92c8153d603780c925de5184405979723c2211c6cc8c9f01ee18baa30c6c50ffe1f1ca1e87ab04be5902a13c6c52ec94bbe064912f00de4bbc33880c90ed619ec33c865b0eda1bec39e942715e2217c5078a97143237c45a98a111872010414c8ae72e2e2b048f2888310fe1064a7a506b8d8a1ffc3e3946120d61eac9a596f322465a24130542795e216ec338867b0cf25b34bbc85bb284e47b42f1860b01a2032c04796e188e211b416f8400ad9b19c42dd977910be16ecb6656c98b7619c436287ff0f8e5b243d556cd941e2d4c5088c391f225c2c6f38da710fa26ccb928a76ad935de450f52ef81921db4037873d25de22bc3ff87e92e8d5a7e31789b90d4d5a1e0a095e4ab9f2ad454f83bb2ce55466412880d0d4e051421a52ef880a03243b6873d25dd50062968030a5df217c5078b5323c9487654a971d1f094796b1091d186a2299286fc7ff0f8e3daa800cc2923da052caf24f6b8d8a56ec3d58f67a5021c223d0c7a11dda03dc90e47a184ba203421891c50f421eb22e6d485101a10c47b385cc9e97273461c89e523c93a4629d97769b7f0bbc1e092ee9af33bb4bb2456982961f12112c6af0c96220c51389cf2f5e28844ac89a309462f4497b85d10bb21f0442185b307260e44084819121bd07861a5907c81932bbc57480c900de08940f0955b0e7a36fc3388d0f1d2210ac57685690ef2217c5088a1713b635e2748c06f044a36fc06481e12ab61cf4576856910be16ac3bc86711422285c50789db16a635e420286710d4217f47b896208ad319c45f388250b52168c8f094d9115e18b421685689af31cf4456884928022c746bc8a729b7f089468780c90e7a217c5088c3903c2546457640c981922ba2288c405115d0326800806f044a16ec064867118524ad431690db0a2235c621597528a2301bc7c18d7114223a4457840c98e7a3384112806f23a210ac7a5877d20023e0c2dd81e12ab61cf44e68dbf1ed62c74539885f142e276c6bc86790cf6010428880c90f660f648d88a8c9af335e44574f6b987201bc21585bb1aca0edc7b59401acbe1fa445751d18e7a33847c18af100de08940f0955b139a36fc61c90011aca3a441db8f6b8cf219ec02080c980de10b416c95cf08d611bc7b580c923d93d2e800806f044a3e0c2dd81e12ab61cf43bc82e110be28444e68c391b7e3d2c2158af11aca0edc23585e306ea182a7a5cf8315e201bc11281e12ab61cf442f8a11139a36fc61c82e1200235941db8e910cf219ec020842d2b9e4742748c5bb2cbe1fa46c7d4d90f8935861ae8a1c844b2ba40378f4b03c208946c7877c844b40047a58687044a3a4495d8303070e0784aad873d0c1a082442f8a11187235845788c39139a35943da930d1e9a154413d811923be3e9c2e49738a68f284461c95189e972ba439e81e11e96217c5768a111872089495d95189e973a44112806f0b764d1c3388c29256a5c0c31680fd01ee1df40c186a7105620942ab88af259a00c41d481d51e954d1e8008f83044a3a4417b81e12ab650043bc8ae90e7a217c50889cd187236fc5998385268e2bc2a00c73d10be28444e68ae90b7636fcbbc500183c22bb2748c06f03c23a446c782251d221de495d940103c21cf48008aec9d2308940f0955b0e7a1834748868715da4aec574885f142230e4b438acf1552353c53d568790be284461c8d61139a2bc46b58f4d1aca4c3425181192cfb09ec7d34e91844a4aec39e940110be28440f08e90a80301bc7c1822503c2556c39e940115da2bc4574885f0cf619e450889e51872273430680410862397442591e4a8031cf47c1885f03c22bb45788a11187216ec11281e12ab650045598a8507962d241ac87b300c658a617389b2a803284461c89cd0e7a38fc7a685512801479671f8f4d1aca1ed49868551076e046413d83ad11aa08fc4c6879123ca1e52800caf110be284461c89cd2c52217c508955120013a46b8b8e90ac67002c2a05401987238fc6b289cd0e7a4c3413d81190f6a27941c3965f0c5a14843ca8191054e5002b14c7b5261a5504a539471150556e655b83cb2b095466b8b8d60a31342dc5914e91aab640047488b231512488455b5001962a2acc9108a849d2330e44e68e3f15c22b3cc018a8d0f7254626b0ce3f15e1089603782251ac219c47154d61844a07846b087790e7a217c5078b53142225147c1955b195e2a5cb90972315d20ba45698e9114c935861128f830e7a0784aad91890cb62a5c6578ac115d2217c50c8df114222b4c5738a7f200235828c4c06f1c5608928c0c03d007e202c21a88ae9c5738ac4248e7a9c5722a440f88888ad35dbc2a0422583c201bc11285691b1f16ac33895b92d0217f46c788490c5e046c7154d8faf2e4624016811b1ca515a6578873d0ad201bc112885f0efa19c40f0955b1b1e46043178631109221442e091e12f2e15044128c572d021a9c30480cb2bd1460603781e12ab6089433885690e7a217c6c78a112c5246044578825101a202cb4086a70c1205dc020518181c2556c4e6963312b6))) (q (q (ReplayFast.packedGroup 6 0x7cc2598490d0e34045798ad314926046689981114c9612e170823b047a068410382bf057a20ec34f8470b09321548e69847af2e50a2c21c40b2e7143e60f080c915a621e42ff984310e6212442590f90c5d610e43c85ff1b4e3b1453f9843308b0d041a28a42b087592c52480770622251c5798aad0836424a88bd08d222e0e4ac19ca2d11964dca0f0c1e110aa3ec4bcb942915e2078442a80c910e60cfc661983306e26106b12983faaee289ac19c1e11f622e9c40687e91986556cb128a271b4e10d4c19890b029614842d78634b06728a44f4960b95d22eb4576491795b22eb456e41e1922e582c57581e115cd319e485909283c32bc46338ad30c9659341bd81e098cf0cfc1b8837303c25a8c3258c66ae730d5c03b90c7a18e424a48bcae7122e2baa87cd83d06520cac62b9738922f2bc4b8b960b0192245c43b90f903c1245e424862f01c22bcc54b8aad0776312c48b8e7ea1f3180487c8a96ac1760ecc19983b307e2124317971701c22bc45798a7f152e106cb058de8b07f0324439583b81922fa41b6884910f218bc316984130762f1c29a855b0aae60fac20c605307a4df45e385350ab6169cc1fc52d106620f415a881cb07b016408e8096b0774df406595e5029611b2c1cc37b10ed60de7eb8a74844b1d041124b8d85ca210c5c6832883c32a5c0f08af2b06b29fc17493cd15e15fe65608ae90e825fe27c9cb2b15765a447c953cda79a2ab287cd83515e5319e5708ae32d6a298c5238aab243a319c87c41e195e2106c5568c4b145a292446581e09a2b1abc68a583595a6106c5788ac115d22ab43a083bb044960ce1bb964cb0631d0c98456ff9a062ba26d9c3c11b654e3675a80d49c571d245354d15894660b2064c0c91c564e32684c11f0246394c318857d0d4d157e4468d1522f50fc64468d0907e22e742af96eb2dfd60be0f68a9ea71b01bc3bb938cb05b44442e8538d819260b49c6888cb05b593465780c8a5df2234444917b0ab6157cb7592eeb0575d045c89620b053137c2c84d69880e35a2c13c4a32209609615e8206b04736d4ba05685ad0a2c5ac10c5bb303f17c42f15815978e58ac236580389462b42b49c28b051a0cb2393c4a30e4d278e016802f0a6a5bccb7f40c995d601bc4f18cc315e60324578568798ce39a28d5c09106e617e48d540c980de1da4574806f0eea2b0454b806f13c60324b438cc30eee1cf40f6969315ce2994524841b1bee0d3c250962112a225544a989cd1872276c51a908921ee600ab49c5bb2a950326037876901922ba2af1ca65155a29fc1aa82e91b65032654b806f0eee5a4c3ba98150e7a2b043578a6515a62ab425180c91cd2578c26689510f7e2734c0bcc3924822f449989270b02b2a5c037877515821ddc39e98152e0f1dd43bb802106f206042ff80dd0d524b840a79706b02b29945698a493023128c6fb57ff830217fc06e92e1029e11b29bcc4a3192e0b9450089cb133e2f449bc85d4992f128c194832700d206cc64b57d78342003ab49c06f0eea5f5c54b873d2d262b0457397f9955a0eec205822515a55a4e03797d7152e10fc115c77515821ddc573822b2ff25ffc513895314ca0d3cb4957ff8eee2b9c39e98110eee1abc57390f70dfa1cf44e68d6b14ca5c5cbff57f98d5e2b9c39e89d713ba276c4e68c391be228dc6b597172ff108ae35787770e7a08ac5138a211456273c6da8c091be235ac8e98a6515a65f6c844841b20de0f14112422b8eee1cf411589d7302328ccb8b90f70dfa21fc3df980284571abc3bb873d139a35ac532971721ee1bf411597ffb00628e46f88a3512a65ffc3328691025a07c4a0f5803a3a62994bffc6af2fb651542678b62845743dc4ee89db1be228dc8e988bf122205a41158690aff343dc37e822b21055f5e03797bb8ed22ba2a06caed0fd65bc24f1caeb15e2278ca068af2ae5b5eec4eb540d95da1cf403787690eee278cb9687b50fd62a5cbeb940d15595f5e39e806f0ed21ddc4f197d72e5a2a5c3f581ed06da5eec4eb9740afdf51c459ecb3d1e8d5cb658b972d153937de009841b069e37dabf5c7b528195f9e25190e2afaf278c03787770ed21dd439e968715d62b045788aed15a62ba45cd84a32f923d32b43c5bb185217c49f996870bcd5f4620d8a94af93272c5e9974097372e6c579579ba8762a3aafdcacb0fd62b42a8cd55f162d3b3e56e87eb15c5278e03787770ed21cf442a8fb12f2e22a43f4880d1d9e16ec020842f029618d429089e3152e2bc4a8c974093c72a7c5878b19163a2ad43da8bad13c64c7aa8cc9d713be27944ab9747175a57ea767d51900de215445487770ed21dd439e97171d9d5466037885511525e5c7d894292a313b3e3f48ac115e22b4c57497412796128c76789d6af330a2c148846eaf2b400445757878b522f1abbbc34315155dc603c97eea9e30bbc1dd931f080e53c2bb2c1db0e115d4e2c48540ae8f2c6455b8e6914dd5ce6148811f00612f66225844d053604ac5ec57258aa25f5ab91ca850d5e2a1ab05d60b14415bcea27862cadaf4d2cb6b800ead932a741dd8ab2ac730da4b1c54f5885e0102a30c2db08d14bbe01696fea44700fc01e8434a19339a458d4d99901a10b4457406f80de2bba064ce6917225152037c0c90eda1dac010806f0e7a4bbc89794610cf219ec33896c90c06) (ReplayFast.packedGroup 6 0x624c3b48873067e0ba456993e315ce289c9e6895306f6588ac49c2e910f65894513894715a62bb45738aad15d21ed49e68a0725ee299475b8ac0b12328cc702588f91aa2364459891b00e20c4418a835503893dae3e387ff115e20cc3d48f6b0b56587ac46c90920b1622e0f08aeeb11301e432685d2b10f05d4238588580f2174a7fcc7431ff15ce61e59738b1071d0c93748d78fe6235a6e4c5bb1b914a2600d9288a99f1d44a6758818d0e4f1aa39c3ed28e5598e3689662a81716c4a05504d901e215445486710d9619d44558153190a413402082b90f6256ec2ad9452878f0d5c1e3441785de105a6e4cdc90bc541aea13906aa51317dc944587f8e9a456263ec35718f95ff601597fca1c71b5c871492986b624a2645c743191532ce0ec8cb2ae0f5c1c23f576b85ee5daa05ec751017952be17b94aea8e700aca39587d8e7e4d6a927c749249d457617b915c87cf109c1f357db8e865f6aaf0c02f2bc15a2e017968aac27054cb095663909a598aae1c2fd2b8553f600694fcaa431adca90546b801a51aa9d0c2e92741337e0158cde812b0b6c04a55bd85d256f2913c859244d528e2df94a2a87f1b0ca1f587b8e7e2192c26c5bb0c65512642c94489ec71b4c7b15749870e5d2270ec43f3099151e2a38e1cabe70c0caf958798b161372a64c2f92991514601f9450a3c7151c8f152ad90b24ab2898c6c322614a1e2439286a7a70dd49e9501d8f9e4072c3bc15f0d2161d68eb8d74b0e71fbc0fa959e889f0b2c22754278f8e509ac38c0472da5612603b8d36ad871b143e787032d861c12977c3b9277939ceaad89749a132ab45738a49069641ea1f8d2ef111a222414a83f11ce634241fc41e183c23e340f08d0f195e612444688891ce63424638584983c20324c248d0f111239ec4468c710fbe21242e0811f10e618c4729837b2ea600fc2be94deb0df20f478e85acb0930784064912f111239ec4468c710fbe21242e0811f10e621c426386311ca6181467f85850afa508c28c5843920603aa843cc4b248a421ac1dd2cb03b208f411c82d5040d344e7348a6883c307840648d1330860db4c1d847f17d221e44238849109617ecc248bc70c5a587cc32c55b0e056126194983d0c5d4b2e0e992cab0770324689984306da3b14c1d58439a260784c218af1019211fc6d3984915a62a5c53f8af31492106c1e08077068a0c444a18b5312b25884ad18c4101c2614aa10c6012841610e68981e10192610cc32986d8d8a1f1c381926b2c9a61ae93382e10a0a20f2c34c6010af5619654b80c903c2344cc21986506f215ec3008873108e2124c3382e103d9619e316862f2c3e33fc3818f19193e20ec78082c1103961960f6986398820b841bb8847109218b43178cff1d2a392c2398703023e327ac21c855308e3ec2689cd1315e149aec2190b09bef17fcc2a4d1383c2344c9358df701924fb4c2c8a9730c32ab400f985f15e63cccabb9168b0bf07641b8985da596616e11e823905ae081a8b4c40b077625c45138a3508964c7c44c82c50f6645a2c2cc5ff06e621e26fbc855239a22a41608df70869615e0d993bcaf671a9cbd98630a4d7344c93581e0a1631b143e387030e0a587c858526b819249ac6d38ad3152e2ab453f8af32c96101cb9c8341212629244a985ff2c4261561bd8878b0a7212431758518fba1c0ac26d845069628fa935c0c910aa47345d38e4110e620342fd85ff086a0df40a5862f109a170c2e094fb001d344e5788aeb152e03240f0926b1a262b4cc268ae6b09f1b143e387030e0a587c0ed81d328c96136325984d155a312c513940d12a61f1c734915b14c961363629810a4d749ac68981e101922a5c0f6981130871b143e387030e0a587c0eb81cd28c960d6b0f8702b06721549d68e409a2749ac0f08d1310aa03246618ba7101a202c7d88873086a0dec0a5862f109a170c2e08f19001e2ef40e882e3107a1f6c729582b83a62ef2b61d61f2d375a6c94087aea4d72a5c06481e124d660ac56998330c020dcc43b88471092212ca3d862f01c260d45588b0d14d20eec73f96c31cd160d6556864b0776312c51089591cfe2bcac19cad314922b9c3258aad3066312ac15ca9724d607b475b89f0b023606ca06ca211812503457949f195a62924c1a89f12c962ac45419843161943161b990c4ab53049c0a28188a7970dec862526b819239043008d139f6221540f080c910e62e9c4068435028a052c6898df79f6221540648ba7101a330c73182051b66213442885c30b82003c0e98bbf2b5206c26d9c14b0c5d344e1fd837d0c5e21342e185c12526003c0e68127177d07860f08af09a03128cb9d447f8bfe15ea0f0c1e11a020cfc569847f27da0db41bb8ae91b4e2bac54b86af158229fc6d98a6488ff2a5c5758ae903c2340456986af1a262ab41dd847f06e60dec6b495e3158111fe1778aad080e0eec5248d691582128c3a0847f15e65ce46fb8a7f06e229926b4c5ab0d41344e0f08d0115a61a1c2ff8a49155a344c1dd874105de101c23f8af330225ce41b88a7e88ff101c177874109461abc19f8cc3174e2bb43f493cb1e9a60ac724910513960dc423f84cf17a62d4c4ac8a7f1ad21c62680cd01152d43e61ad926a9a03340487c548b85c208ec11e81a12916078c23982931d9134065758ae90192078443c85ff0bf6)) (q (ReplayFast.packedGroup 6 0x493642e822b285a29fc5568aeb249a2bccc51971715e234cc1e58a27128e629c5cd86c50ed2615ac53caf12e2e34cc8ded1bd144162968b08262b14744bc926589f8ed240fa643c2e70682321c633589b8cf6622e21988acb0c3298c1aa971d05ce4702c2bc7c730ae1c12c2ed5b52d9a03f4390803b0cf65d54b2058398c021decc1c57558a7a5d52a41d7712779493642e822b257629fc578948315e65c5c9268ad2b0ab1abc633584f85fe3bdc8b093d900cd49365758ae7155a2ba469986af144e28844d189531812493417384110682319c76d83371132317c0288fa2b08f226c44b84050fd23de2633c2e708220d0463353258da24c92754c7751d51610669995dd144d520e42e822b285b21542629797290661026bcc53b285a35e2c20c4c52ace3ec2c19c5fb0ede21e2ba3c1e10ce619bc1b686710ed25a0c43c984f0d361a64ba382d908e20b0441d5747903a10f4ba3428195d607843379683195e19c41b686730cb618345798af115d20104560874105020b64401913f08e62f1c0b18ec6b02b2f1c239455f8abe2a5ab41c7753021157e53f96830abe0784338866f0ed26164c08986115e160462fd85ab10f24b0c96d568395d629fc65781e10ce219bc339865b15e62ab45788ae900824ff485c87b30f6a28d45768953100627c47348a64845708ac5774fab85de3eaaa9fd53f2f2e5214a1494ecaa7f611c45650b383b2617281fc6c521650fe63b4870284570fe481f8aeb2a7e08ac54b4fc18a0a1c0a115c1e11f825a0c341858f0b022b4c7a08caf087e196c21e974715e62b9c5788ae91e8a08ac519883318721ecc6b357478ed20db45f4883310961f6cc0a8c9ead073f04657836d03c2196c0a9814708da0edc5798af12e2e62644414fc19f820782a9fc1e114ee3f040f687771d1d40fe5758a9707f240fc5694da5982e30e44ba8da5171940fe0f0903f1ede196cc088af0a07f3dbc0f0867b0cf2215453f8e63207e54fcbdd9832aa7f078442a877510e60cfc57886790cf621547319683175210d4159953f2aeb1ecc41a503f90aa40fc5788ae70c9655d43ff88ab086a0acc15c8f030f664bdc56055758dae589451389532e8e5204aba503f90aa1dd4439833f207e1ffc4558435056620d43d98af12a7f60fc935d31f2a7e21fa81fcaf10dae61027c9c2d90f8e200c41a43f9835a2bba112c81705b21f1c81f906a835b622c0d686730cde0fe41128a9f00821abc35b8a9d15420c0cc2a926a844b19bc339822515d61abc35b8f93313545a60c0837922d1626e181926aa7f70ddc3bd8878a2d317fc9704225b1362104338866f0ce61a1c32d860d044a45a40208b1f156a2c7414c950127f64ff444d86530caa28cc61c895b211a3e7c46e8935033945a618186af0d6e45a4935cae90ed249ac57651698cb619c433786730bf61adc357877510f2627c8b498a10f661f1c59193fd156d62866748040a2d30cfc3578841162a2acc8b48953190f321c8e0589f80822c5c59298558f8e33a21fcc3f915d530d63bb985487f32a5cc4581ad0ce2196c61a8d0f07f162561be887887f322341818889052a0fe409187b3225e1f24569940d15e62ab45608ae91736102c2518741113e61b67788a34a81b17ec8b64c35b11606b461a8af09f2750343ba97f8986b19cc338865b07823e4c569940d05d22bcc5248f45186a4e7abfcc5fb0b56499ca45c01d25b5503623f818106f217fc901877700424b8288bc3772916499a7c9c2e90d0e18341128af3155a2bc49fd840b0772194c32a90b9146a28cc4a3890b1872256c2da85b30b9642341c8831511b2064445d4ce98eea16ac6744ec39566443452749f185ae6252112c2e915562b8c57083b927f6102c9fe90b90aaa28cc61c895b222d06b6c4581ad15d60c0c35786b7044a27c47618a9d15421da4c364ec38d5e08944f8830315d21da40f68e8f86ee0b8478f868302a63b0a4f8ca97044a1adc357989b06062b4c0f6877713e23a3c7c9926b281a2c8c9158b069f272c5458b97f9160527c618189f11f2508967e08224a7c72bb49eb8040844b4f8c33d86793136215435b86af10821ab41128041101a53b41598ae90ed23434c4ec83b1cd739ac41a589ba25e3e34aad422580822bc457682251566293c9028b02a7c719ec33c86af0d5a566456c8041044b215411294ec835b2bacc4593e303594f5e21693d6a7c72a5c687865b1f822bcc57893e3313333147a24fc18cf219ec756c04110aa10b4a764e8f8c02006c3bd8f7f0d0605440a38eac9ba30dec7474d0986824ef418881b91f8106b60d68a9698fb1b14112c7c72b7506b6c458ad3044a196c1818c7d1e8207b43bb8d0915e24dfc75b88492e923e346e88aad12da222444683b918e2047c3198587103a39ac41d82c5035934267c98af3111a3d241db8a3b119634227c9cf93161531f6c45822518fa44bc5784c7db1162154569830318fa624c9bf8aad15d2578e56083b92bc531f633d8679155a215417483b915ce01045248c7d101a3732c4bc28d1071624e3ba86011c815f8682897e0844b2a5c32d8225302321ecb8b8af3279b4fec5564225b02219ec56988550ffe22ac9e69893279a1014181964b27c62b9c5568ae9144e08944a38ac1140e3adc53258958eee20d29e6c2e9279a2b9ac49cd0d20d5604643d981110aa) (q (ReplayFast.packedGroup 6 0x487ca9889f104761ecca1e5207849a4aec93b865b0ed237dc00f92110ce619bc0208af305ae324cbd980f7240e1ecca72884b076a0adc11d943d867e50f4b1ac2e714fd539632d8df715e64aec02082d710e221cc34c833f10760aec1da82e5287b2bc4a1e8aab082258d465f543d94fe5394524520785ae1da46fb883d13e21a6415d920710960ed293bc24d318a49dc01f85a308766344766c6a72f6a060c31781231d9949de12698c5287a6344c67804116fe49dcc5e81d303b6634a127cb7f04b2093cc69d76d001d49de96683e30b5249dac67d8d10ed20df4c678872b1a31da42ff8871319f211c424985301ee327c381961f0c5950f6126943d0ed237dc00f804105ae324cbd980f71ca55ece16b8769193e00c44f881d7279e08daa1ed89f0f8e587ca1e84c10b521a842ff97b2b18b1da412698c5313e631cb0f95ac8917122c26042d185a23272c66c47f06f206042ff92e10ee20082bffc3792ffd632e00f823c96d361445b48702a73f0b9c9cf58c9a48e1132860c2e706824302c63d75501fa2dfc390800eaeab00ec01e9754b18b03f4b9a862f2aa6587c42698649e5f0dec79758c3b07a0cb2acbc2bf0f614a5658e8a7303e2565a767cecf15b5027617f80ff0082019c8e781250139358e53a8b171ac60d0c0df82e7252937ce1bb8df2b183081c11d58bf9b723d22689ca9b1a262ac2c5ec2f72e2a03dc8e758bb8642473ab89c64b2e2562e636493b4a39f473c1d958b5907a20cc15a82e2b0d72b1c56495fb267e2982c34c7491c651a36173868cb0cf2b8458a8acf094631dac31c7b51511617e441888123121ed4aa8573985ae08eab89d71328e25ce455950a985fa42a2bfdc1e330b55fde5279205150932f665e8d6eae7321fc69997130f6a2a12a40ca4514a6520452753c5a78a5fdab1aca4715c229f4aeec3cb17854d260f381b3046d4bde1739738a40b0b9c90252a195362b5c5588a4d15060ee4886524da0f628fa908c77130bd3cb655a8a7914be4c2455b4dd786820d2452d4d538682354a5c2c29103c925ce14981e48e3f1dec43843e7852a100a152c5610991093642e822b285a2b9c5758ad3049a2174115871f15d2343c57882a514fe0bdc79883d906da0f9c194897315da3cb43da83b325ee60f49018ac092e73cc431589733162003cbe081df0f9a2d7a152cae715e609346878af12e2e2bac38f8ae90d5e2b4c5c28aed17361ed4a388dd725ee289c5148a210cca198c56089a3128e27a460492030f22226452482a500ee0d1469d8b4124da341a5c2cae715e609346878af115d61c7c57486af15a610fc42e822b05ce25cc53281bf0e862e141a181f1038e24944eb8a3304224d24bed8edb0fea5d824b9c77706ee3a3c5bf9319001e1b4c90887e5909221ca38fc24d10ba08ac38f8f3107b2074c0ed8769274e0f9c42387e52ed662ac07f87db001e12d438147e583b6074ca13989f0f8e58d238fcae715e609343f28af115a65c5c575843f10ba08ac53f876905ce1c7c5cd897314ca0d0c0f8924d0e922b049018a4900ee43041db8d57080a4a8442782fd05fe58dc7f252a1875a0ebc4e380f701fe2e645df50c1a182220a888d1111a7549365758a6503e20d0c57686b717360b9c57997411892275c4ef86650cc630e44ba892b12ae359c77183350f761ef480484212ec2084238fc7690d8a509cc4f87c70e3e471438290b10082271c742842901fa5632796cf2d2f81325e3578741192d48463bb8e8f1af2485c31787cd01fa5fea8ded5dd14693fee29d91db0c653c6e1bc860492e709343b482e106ee310474788471092618cc3498668e3f1da4170986b1e35093642e822b285a2ab45738aeb15a62bcc1268aed173625cc578871f15d246f4a38471f95a625cc578971715e609345768aeb0d6e2ab4573885d0456493417b841124ae28d451989a312a636d461c92411ace220c99887bb0f7a0edc46c88d51ff629940f894a90e3e22ec80184770ba13fee0ec956292e732bc926424d95e62ab45738aeb15a6493442e822b195e5c5c57898b515d21abc315824d14ca1d0c2b7933f069207c47fd87f50fee25cc51a8a3312a630e48e093311086239c46c497388223b6c65f8b412fba2d845168165079e25ca126c41115d62ba43578ad30efe2b9c17b838704120dc4198824d1ace505c5138a210cca198c4a98c0911321fdc47288f511ce104442185b529320cf48e0834b0149239e4d1890b089f174417982f12421093635787bf0f82113c51a8a33134630e4920888326620edc46c88d524f20c9c4968069036609342eb890b093a4a82126c8f512a6104442185b3117607cc19e91c111ce0d2c12680330149113e208889918be3b6c65f87f72fba2d0401c8a2d16c225044658165079e113ac5ac85d045649343628769284e627c3e3862b316662b43829635808258d4c5a800eac6b12d4b1a97e8b16f2154731553385e622ea315c2f70da6097cc5995331002010407e83b30c564b32c5ac0ff0b860bdcc5a98b7064a3bdcc5758b781fe170c0338f5716fd62d604180a700cd62ce401825d2a6562c6be081df05224c3ac57c5c3242d3a163ed8e84ad4f1b1417b81d32d4d62b601581db177d62ae966803101ee5daac54c5a70a31629e3b8837128f5628e17b92cd259e0ca40ed808d0061615e38480630e09) (ReplayFast.packedGroup 6 0xeb407b80ff2f825c52264caf3007e138441d8833055e3b340f2d2f71d2e340c7158b0e81372e844f892bb19ce0e1c04d880330ce413cb7f8e9681372e844f8824d2576339c1c38687174a196c796840505660af415c9867209e026c39e889b146a28cc4e7895318720794aeb95810992481c97b44c9853200ec01f934b0f562d7c3568847001e21d4987833f06fa0edc05884c8ab032b6c555986114f91326a25889b146630e444185551476232c51a8953139e2b045748bd10caa1f04556844b089a2d84487893b02d60b2c096820b0675079639e904f007e13843d98881076e576498781e525ee5f9c56941e582c613240f2409b870e093495d98670cb6008441d88350d3a1a643d9989510e2212c04d930f076e512e44d8cc511013cb65d2865b174200fc27089f10042093495d8ce7070e3cb434e85a90d32512c01f989510e2212ca95809b00165e3a04dcf3b01ae3ad404d8125239d54ae425884704ba3a0a796cba50cb62e8401f84e113e2093495d8ce7070e3cb4a25c73d22c6619c82792f715a64f149038a34a2c709740b18ecd2bb6569407f91629e5b20ec41982af05a63b348c187e707ce156c2b083ad261e213c42882fd2f153b363e58eed099203dca959162974b2e844f8824d2576339c1c38ba50e7a3b342029867209e5604ae3882b2c824bdc5698e21240e570c7968a350f821ed43df8dd718be512c5445641807e138401d934b13fe5902ac0d04f080a56bc3d9941525ee2b4cac08e209d9b2e9439e8ba1007e13844f8824d2576339c1c38b7f1d9a571c8b198671d2e413a903c9cf2fce2ba2766c03b1d992e965d0803f09c227c412692bb19ce0e1cc33904f174a16a42649207080a0acc15e88350f665d5497b95c315a55d563e698af03c9570e5748d032b03128cac08f2d146a289c5a4979b1131079601d803f13fe1f3400781e50da6570a903c24d174a16a495d824f2f0203dc01882d3106a0b0c1f38eb10405458e7bc89ff001d2e9601d883b05663b325d0c24d27b6481c5d088252eaa2094be49276974309344f8916327b6481c5d085a90b4620ac5d2804097432e84baac43b1d995cd6149973c97435f2407e82f72eba31741da883907c62e84b9a5163849a4f6c90391632eaa209421d97c9828a1a9abaad163049a4f6c21d81450d4e09349ed920722c610ec2d4882b174b03f45bf97352aa618bc5d2884d0f55458e12692bb19ce27c49ed92070e7a0e1c8b187e924ee619c827804110024bdc5698e212dd75f24bf35163add627c407e916305c60a3414183b0a09f2c7c5718ad1157a2c5c5478a750796375c173904eadd70934bad824d27b63b3676685ff0d41599e1e58aacac273b945d0800d0082539626f9674a82b5ff4776516393e2093495d93db16fe03f4c63941506fa02ac0aa817322c621d434f96eb1072156caa95415849a17fc0bb86a4a5ef61ac554520793e2339c12692bb240e4bdc21d803d01fa505440e97550c56584aa0ac2f729be16a496683b3282a0a24b3387e6a5ef0934903985905ee27c467392bb16fe5d74a7282f71d8e20d496697e90fce460c1499714a40f27c412692f706fa21cc4249855240e539693b94e4a5ef27c412685ff10e2212497b9855aefa10eabaec2e305060a341d652f7a40e49dc02085a30d4149de01e98c71039481ea6f85a3182753bcc2949f1849a1ddc6fb801f182619bc339804105ae27c41b8887904761a6415f883a93e3093495d87771bee304c33786730082007c67389f1080a49dc57949f185ae19cc3378777257627c44388699107620f49e7975d046e0bf4814c29303c527c616b877710965d744f88ec72052212c8b183b504ba460a609c24d0eee37dc00f920705ae304c1b8823b047a07e40ea921796fe634a609d20705ae00ec12687771bee007c67392bb30aa101490f953113e23b1c11b81b3052600c43f380f7242e599c2d783b725ee2c7c5718ad1157a2c5c54784a30e821abc6095855a40e339c95d978101ee62f477683e7049e0eb4428862d0a422bac5cd9854b17b0b5c12687771bee007c4f887e910065d74428862d0a4261565768aad14fe2ba45d58af0af03093cbc0862ea05303dc01883e720515d7601d803f05764f3c1da83ad046e03dcbae5207849a1ddc6fb920705ee0dc45bf8e6f03aa072cc695207849a1ddc6fb92070876539602085a31d994ea62d49552a40f09349d49206a4ef2bc493b8ad2a75309343bb8df719ce4aec20280fd0c5e16bc57992f795e249dc56d8aab15b2615453e5277955a29fc97b8a48a40f03f401e87771bee4aec5bf98c7015620740aa817322c621c434f96eb2aa6156c4194ce7849a1da493b866f0ce6481ca7280412752339c90f82b30572324c41a87dd2635339ec5e80f7307a327cb4580310b52339c64958bd85ee31741da92cd055e324a9d4c6730ed20df4c4a88730d324ea490f97b3856620eaa72d207049a49dc339866f0ed217fcc2c88712162211c42480412752487c1598c93106a327c07b86332c3e1504a1ec00d1fc94ea64258847257650f407b8bbf2eba4ea2a1ec84b1092211c1da82590c66587c7f25207849a49dc339866f0ed237dc00f921100820b5c64997b301ee481c1db91cf10960bfc43880990d36049a903c24d257649dc339866f0ed237dc00f921100820b5c32d8af3240e))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c5df8cbd15c62c3455e8b2514ea2cac58b8f530c960d2444086b11bde289c51688e7119624c45e0844a997b22645198c3930be2bc25f0d04f1dea4aec17e81e110ae1d745dd842901fa18ac68c800d080a394c1d9823f04a6068c0d487370e6613743f48be105c632f4579905b113228cc61c8af12e262b4a65ec75d19792f863ae88570e661fa47948af315d222645768af114661ed43588be09e531d7442b87330e6e3a1468890c309fa208c11b4e539ca625ce0168f288c57413c17e92bb03c21d7477a88570c561ff412f8f631e5a1ccc3d580f7177607ec3d987c7076610a44b983b70b5e5c5c5698af110fe289c57489a3128e174c2e88a7f29062ab282dcab114d22c2c541921b1131413e0f0875d10ae476c82788071a021cc431a84db2af9413e77a81e110ae1d74bbe8bbaa08b1d7442b8d11043621ca796c53b10222eda686c253076525ce0f08ec92efa0104b00897324c532f642b887310e200340048cbd1a1a0df44b581fb039a140c11b4bbb9a0632145dd87329deb4aec5bf81e10eba215c8a18ef5007a00fc40391b319f21cc426d857f001e0bf47bc81fb03523ac41da80f71e5a20ec23088729e5b0edc3ae975d1cf2327c5d785af15e2617c51389a315d22b4c573864b0ba2128c5604ef596fe07843ae88571dea3b3417e8d19008203f41d7887306f2118ca314ef5a5762dfc0f0875d10ae3b3400682fd1a32358c02087fd01fa45841d783b5034606a439b84dd1dea3bfe0168e529deb100c73783730156062c0aa4e6f9d5239ba766cb7f03c21d7442b800f0b8218b431780fd1a0612340074b4589b62d12764c2f7175d3a5e9cf8a4c9d270bf4ab04e49a08a2b2a6e2c03f007a1704bb7862c9af30b9c5424d6989ae51aa6b1c73303fe06a4ab980409a071cdc9e78730997b1b0c26e8cbd177934062c485850e6132f6beb8736994318c4729855930c9078612680990ce2078442a91cd2f2e56d25e6c37317992e96afd8ac883cb1ddc6fb41ad85fa5e341d683b5051a591a04cc24d10ba02640f281ad03c229fc337968283cb093404c81e524061dd4bfc866f27d927c62fd93fb08fe522a0f2c24d013217ec3ba85ab13e20794c088ba18cde35a24f8c7e50ce608b60a286a883cb079412680990bf61dd4438884b10f24aec2d58ba127da19bc33992db13e21dd41168041107620f415d918307ce0eb25d0d3ed0cde19ccc508c9f01ee503409183ae83cb093404c87750b5607949f686730fcb487cbd9843a83cb093404c85fb0eea21e42d581e527da19bc96d87e513e36254069940c8fcb1dd41168041100620ea2afc6b70f210a06298856283cb19ccc63409b85fe328204cc24d10ba02640d6855f14fe5d1c1404099849a026c04c82f71e620f641b683290fca27c400f983d07665f043bb81e493e311fcbff877700411f961b687e508520f6479893a7319a074c0ed8849307a5dac319961f313d1f961ec8b4d08da0604c1e40998136093495d8387013210a42138ba1013a619c02093db15a6168c3f28801282a27c426447e5adfe2bccb8087e4974309343b480410b4619bc264858902c63c7464f817f221113262d1866f107602a622f86a68133093495d809b0152026404e8af115a613243f488032dfe2bcc3f2cba12dd62ba2264c09b01520264126809d007e4aec5698af109c20b64264873d22c62bcc57693b70fca2e940f38827847e0b0a3f2cba115da2ba45758cbd2fcd132616c8ec7107652ec64e869f0d3a21c41278efe81330b6412687690132324c15d94bb193a0eb40bf884b193e3b2443840a9849a4aec04d838701521fa4264809d30ce4f6c93b80410b46162440087e5103e209c0318563297611bc0bf803115da340411f8ad315e62e96aad8ba513ce339c3c84d01ac5e5782673c7b515d11f9612692bb0152026c264809d27b649dc02088012ab616242d1838730ce1fa40b18f1d0f661f945768ce713ce1e4411f83ad10a218b2673cad315e62e965748d03240e2e865d08a7a8fcb3bd42318dc510e51326126876908fe007c0f290b1103a168c337858902c6324c78e94bb09173b0464f41638d4e18b423387e48153093495d809b0132027401080a90e7a058caad84c927b62dfc0558e93008227c43d991832c26122ca5d83ad05fa003cbb7967514fe132c5698d6317422ba45758aed0fd639225d0cac915962b1c9848a60891700bc24549f18b46448c031976d0d4e137c0bf906900611326b83867322d1058e0b1905b109e21449ed8d79318e0102054c24d01324aec23f93db16fe02a40558e930082168c41d883305be1f9c245d76d0a5a5392054d3db318e01042d19415106502763bb91171bee007a04cc24d0ed211fc00f81e5216202642d494bb015220d404e82df138e4d7c0ee40a98b5252ec64f882f02fe03dc93f8126813b1da472a848b0e09026641987db193e52ec0bf80f7024e1a9c355846d2aa6026405492930cde02720f2c3773096499a04dcce713e22e8404d880303ca2bca04dc24d19ce27c404d8ba12576132415982b9174a1cf4680969c9c573bc451a93c4873b4b341ce855b0c613406c59862b02c61b449669334974b3b1c41a92cd26364c3c0159734899300fc270824d174a0edc264873d22c62bc474b8ae315a22c5c6808b24899309345d292cd0b5213225d2c2f718ba) (ReplayFast.packedGroup 6 0x1cd25dcc8590cf219ec7b286c3177212dc756505da0ba2a6a982d30523d94ed655296111575396e42c8e5aa66b217c5088c39276a2bc4aec93351c7e2a229dac883162a2a34ae5927c968b1b345a28040a75f3974a4253a9a60a178a5b6c6c3096e62e45b68852a71b18b45bf930ea66b38fcadc4d6390b21b346b1530f90b2340436797729c4b05d471244438b5a20da220c5bb2ef247b42f180690c16021400786cd10a61ccc4b592b305ca079c22087b3106e164c6c48b2d10c628444a2935f08862adc3da8aba9b132c8458987b5164d11062208ab915662adc53c8d8914bd11066eb8b2d10c6284450b8a0f139a30e44a288c716a64d7c2219357266a28949878a7b1512296c27683351aca110410a535f962a5764b2c444388864d5e3a5874d14c1110eac48a11128a110c99aca8d2b960c4a221ca191be24c3c54184430d294c3e1e5911c8887283c5a98a1118722a2419a84431ac9375e5938a8b1bae5d348ff4bb98ce219ec33c88591b661b0cc2887071a06574c0ee9485177207f4a7b4db3a0f236ca958c4d70a293ab633c867b218536ce6d98ead10aa4c3c3ae880525614c6e0fe8734a563458c45488ab0cf610d415e92b117754c3e6d988551cb75e5c402989b1cb60102984c6cd09b94b5642a894ea5631cd43669878a52720145d352778d624b525edc5bb17b543061e590c09d2316ec748507d80d2179a748c679102a14ec74886350da255f2180c00b001a0c0479f506b810a17a260ac5f51829402e2fc837c9e07436c80587ac9b6736cc42a979720f21ffc661867b0ce23c0c3bb934131393c0ea168db3198619c433d907920d621543ff88ab080a5e5c7c18ead0b7649dc15c82b31e061ecc776900b28f2178c2fc8aad15e22bac574907d233f4c7c54b507d944e41f44e78a3d1b8628fa805d0db0dea1ec26d9c8552f2e36ca727c5f9233d36cea168e4f1d5a21542dd9277201610d44538db2a4ef21545d388ab0cf610d2727ce4f10aa41e472e880d29da0accc4e876924ee17e46e452779d5a393c7c1907910aa397440694ed056662743bb8af1080a2ab493b87b315d62a5c524931f20fb3ccc5138a2d12a6232c54b907d1a2549dec4e85bb1072018c2d685eb0aae5a92903cdc314c947eeb908a9e9c9f16ecc108671275d36de7278db68e3f17d438f51cd8b765b6c8f651638cf232225f6c76f17d93ab68b188552f2e3ab28b1c67b085e3ec288bc2fb175d204e40992b0a187137468150b19a021234681506990261ec282dc1e110ae1f94c4d87e503c2215c26298069ecb003402084dd10363d925f0cbe11509413e1b98a08a08b10c46554f2d9036003c26b8f389bb710c4a244d639032136c39847e583c2058c6b186cd0d9e1b2c3f280fd02a63cba3f2c1e10eba358c367816310ae1f946ed8df310e621c41bc86831e82181410094949bb71f940f08d630d961b3c4278163228603fc79647e583c21d740b187e51bb64f6a3f2c1e110ae058c3ae84570cde1f94822804101360abc685504583c2450c6b14f2d9e8237ba761c9531aa53a3ea5287969bdf10ec7294d6382c6196c0f08857122e1d7495d8ecd1d8619cc07e81531d1e21448ed8c7f10e63bdc1da87211ac60de41db94bb047e1fa43028af315e23a145768cbd1bde5542747c1631d8619cc0f0875d122e3a3c0a980fd0076215c79687fd0e4247ea796c1e1122e3b0c01d81630ce603f40a9875d1d1e3cb442b93b51e5f00ec00782ff1ca53cb63ae8857001a080439b84d718fe3ca678d88729d87078442b81630eba3b3448b8ec30d053bfe68c80409d873b349ab8ddb90120b646858ec70d3a327265ecddb112d245e0b1865b03c2215c3ae92bb1d9a245c17e8d19008219cc07e81531dee0ed43908d63076e068c3f48af3112e28cc61c8af130be22043d99024922f078442b81630eba3b3495d91db1d92245c3fe8bc12a6a03dc65e8ec3001e3bd629e90a6997b2eec65e8040922f07848ed8ec92576058c77a80fd1d86003c48b8bab891a429a48bc1e102c63bd401d80fd2576215c3ae91db1d9219cc32d87310e6e1fa40f382010c66148480c904515e6225c51a8a3312a630e44f28eff122e617cb8995d915622a0c5d58b069dff2a349c48aba9deb215c3ae8ecd00821a0c404896b08ae20ea766c58b0b1e1cc2761c15102a6613a729d8a5076939262ff8f2e997b204c12e87b101365f1a4b5c2b505621cca22bc69910e10e7615b82bb0e65058e0f08457073a078442b896b0eba201c2d18d0110761a9c35086310bfe058cbda4ca1894606fc5304be195b235e4761496b873a078442b875d12d63b3400682fd1a32010407e88710bf64ea426e873703525f241da496b8eba215c3fe8e3917825db44b54bc184ae1f343d5496b90e217ec26e462ba61a39221cec1e1073a115e5bf9142873b07843ae8ef510ae413c004800d05fa34641ce803d100e46cc67c873103f606840d494cd004210ec0578f311076117c22d845710f20ecc9c68604873b18ac0f088570eba413c68c82fd001a4aec77a8405177610a407e977d0b5e2f844b584dd1782328472992cd07c20e742d382e3197a39be3968836997b0edc42b87330fd232f45794e5385fa00241d981a31dfe5c525e0c00906e2072c737496b85fa06343ae838710ae1cc44b587370fd206840d483b3076e)) (q (ReplayFast.packedGroup 6 0x1bc9a04a05847e5b622cacdb30b2a2bba4dcd0db09861eb42ae909c8b2b11041188db300de16545ec89ff1372217a4ffd4470e8a1d1c36287c722b629824dccaad0ce236cc5078b53142230e42dd82310cf611047c189ff0b2a2bc45028d71233e1ecc6fe800f05f6022c2f3860b137229941b1962297b31654118844115922f6442f87510e9629b46598b0e97b33e0c2208b1d046236cc33889ff1ae22a7c33d8b05156a28142ca865b0efe16ec3068a11141e286c6328c3912b62d4c4658beb263e1ecc6fe800f00860bec04585e70c1626e45368363156a2a7c1dd840705de3e140f495cf211a2f641c84a05888208c47c1867913fe125c6b884e10b7614f41fe8a050c661ecc0708597288e217c50889cd29262c546f3cab329e22a722cbcab5163a53c454f459593fe125c11886790ce211047c1867b0cb635c45758af100822b04556874510be285c4c48a1b119628646f88a11128a30e46f3829915ce165c54b8a7f21ee351c1ac827d20662d845a08595099e13ba6b8c67b0cf25b324ffc2310cf219c42208db31f0619ec2dd97792d9a01bca728d71288e217c27089ff0b763e5c6f387b31bfa37ac007509d855e20da6f5c5bb275247b26b8c5bb156a2a1c4188a9e93730244af4939318ae0764261449383aa08da118c231092616ec8e6862d185211046d9806f1b3235c484e880b193626e4b4f87c50b5220a4078842f006211bc1f58deaa13b16ec3169795115e13247254fc58be6443a249cdb315de16ec8e682310c5a14847e28441275e032486a97a1213a16a42d18e4b0a8251e4bca849300621fa4c568bb914222794b058af0a1ab4ebc2dd91cd046218b4614909d0b46392cbca880d13721a942f990d4a75f47341188c2901fa16ec316909d0b52168c2a0976f266b10c4ba7509d98525a0435385f32f693cae545961d213a3caa118cdb304622bba6cdc435257d33fe16e81d504792e162c98d9a8ad3007c11b444393fa1fea118c4411b6601bc22185bb239a18bc3168b85046201742b497291c964f9467f85e708b60b8422f860b004203522b4c5bb239a18bc6d997790ad237ae7c185bb0c5e22bc40589b90f8a47b42f180f121420344b704231970a11046d9806f088616ec8e6862f0c5a08c4b9490db1936392c2ac803d0afa179c3058deb266a211c42598ad260a00c417180f5106e1c049524deb9b662e1411885bb239a18b486d8e4b1f061104037862f01c237ac99ad223257d37ae4238b2d10c6284463d8a7f165a251461c8a971dde37ac5eb4c7b95762a34552840715764ed463d8cf0846336cc7c185bb2ef211040378b8529ca47b40348f97165a369c4318a1118722514b3d823110fa4eba5c2c4411b6601bc2dd91cd0c5e18b407b80fd266a2e142159750a66b16ec86d96272c0e327c692c6c903a21c125c2c5bb239a18b4221862f01fa5dbc07b8b7f088236cc0378b85290e2da25c2cdb31f0616ecbbc91cd0c5a110c31780fd01ee2dfc1c3844100de14846928b85080a0104296857d2ee600c40c6826b266a0b7441d54478e7e1d145635335965a218c50889e518722734aad96ff15d2552499a972528d6551c6b287b5175a1e5408c9446970b36cc2dd91cd0c5a18bc07e80f716fe110403788b1108e212c8f685e32142034406780410a5a15f4bb9803104a651241d68b852ab9110e8e68d99088236cc0378f830b764734316803f1c9600ec31797790f8a203401f843101ee093c458884b075a0f9c201897305a6110aa31c091065d47366d98aef088236cc03786710cf619e48e69341a68201028e6c4411b6601bc8e68f830ce2518ca7297292a2e12dc25f867b0cf2010433886790b5a55cc3d98c9f0e0203d40079581023e0be4196558195e2379c431833f1f2207e416b8234aae7203441954e58b7647b42f196a50c16023c042948397322da2a31d1cd1f0636cc33884410b76518c24b8af115d22bb43da9483294b35d4a45cb952925520e55a8ac9153e0eec3a5973aa8c72bc4bbc955b0b8e369c59688631422379c61c894512ea5c2c2aa887d275e01a408b804b0bca182c058807d11e222fc3e087bd16214ebe596935f0622618a8e6cdb3239a2bba9a0c80d05b262728e6c4411b6601bc9d793411142212c42386710cf23c644198c9f01ee518c8e653418cf219c42208db300de4ebc450989d114a212c7c1867b0c1a4d04b7f885f1422556c5748af11e962bb2a35d7ab1631518e07b8125239e5212a24c2dd047a0a4c41b541585fa010412c95b507594c161b7947a9cb72c5454691b114e503ee07d862e8883110440788591152110433c867b290a396c29e84dd24f632149304e5b8d9641a415c92609b9353c455c4bb9a1fe218a59bd143166e003a220cbdf08821d545dc44418cf619e44028dc900824ab46d986711f064c2442c8f650cb6396c98284dd0e6a0ac422084c3251a157441b5305804216ec00586cd21623ce4b528633090a1794080805d2ef20dfc305811b01a93726a4294151b924a340314dc990b219e433d8f65282a003c6d986711cb64c146e454159f0619ec72d800b282a50b6031951723060402a0acdb30ce21b340058761100a216433d8e5b0b765de495688ab1e760af439d848d2d4a18cc2f281010c16046ca5e53ed9dde2a4454e8a5d30fe29da984c859103607f43998eada612) (ReplayFast.packedGroup 6 0x19ec0c48381052e13ec0078dfd0f662ba457586af0b2a396416b81f90a1208ea2cac9e30b2920c67768f770061173615787aa8a17528cbf89433001d0a5e07a9084835b04046d985bb1061022604485ea82031734042cf83046236cc2dd8e5b010a04040d684bd09722dfa0d6c085020208c40d68b3328f236cc72d85bb0c5a18bc74a82971b1e4004402850b178e44a2285c5a70ab65e4441e851905c2007214bc2311666366421583d901fa23aca6d88af08de5dbc00e880b10524c42127d4a110c104060d680851b6608c472d85bb0c5a18bca73824f1c9600f401f82972e52179c286850b1b365ca4725803d046212e425e8db3109604041c2937d142a4a12080ce4b007e00f408080f52c06072c9524101806204040ea82dd00124be2285c5bb24610a5e6d985bb035a08c4042862d049e392c2d08f83097a326c25c85210606396c1c382f72c4e581c966938d17b206340e7826b064e52d419f820905ba142c41b424f8b7606b411894e7010a18bc3168db31cb63e0cbd19479049e203440594ef2906345a127c1ad0b7608c4a3c80850c5a539c6d98e5b1f06093c80088b1108e2da468b424f835a08c4a3c97a30b7602143168db31cb6520c04281ad05ee0e1c2dd823128f25e8ca73862d0a420c0c6d98e5b1f062f6412785a11b8a14b49c68585001e146401892cd031a073c129801d04d6438416e829704120cfc285c7b315de218c50889cd13ca2bc45768ae915d6597c3ca873f0fde092498697051261093e2dd862f01fa435c2dd862f01fa0bdc11897a329ce18b445888590082435412792cd003a169cbc88518849f0bdc12790d505ae5c6cbb392cc835b02146d982311cb63e0c2dd81ad097a12e42858b7f8c5a326c72585a119fa20cc16f87e68a172dfc2854c779e562c22285cdb3046202142dd81ad0c5a392c31780e10a1612f424b8f8324464afc42c8c7a96ff08c40d6850b2e524dea285c085070e08c40d684bd092e36cc7c18e5b0b7618b43178b7f1c96161498780fd01ee168402e850b15de2ee450889cd18722ba4578946b0e7e5aaa285c5f70a161474034801b18ee438c5458d8905ce375a871cb2d2942218450889cd128a438c9484f2b95725d347958a548a17061c2fb9288835b4d04042c2310cf219ec0d68041101a021480c850b0972545c97d973301ea00c416993af1ee9461e0fe8f51803608da72dc75f00dd16565458aa316262ae458d925f14e1142e33c867b035a010411880850972545c07a803105a6165480c880d2e661414285883a93c72ee472d89e3142102160d697a3035a021433c867b1ea201027bbc2d310693d46118876b101a002c00485bb0b2a47b404496a5193e1504385802f0b4e530c0ee4085835a5e8c33c867b035a0104406800b1b6616ec2ca8085255a0b640378ec70a825fb2042c679035a19ec02085951b6616ec11881ad010a3e0c68b459580163e0c11880ff25f60bfc21883af0a82169c2ad968912e506b6a428595035a19e433d8231097212bc007909d2e520be480c84bd1f0636cc2dd951729ce3d449429733254a460c194850503965a241c245958cf619e42ca80409b9320143af87348b2b06b4a3c82310b2a2e6464f8e0a8b2b06b4a3c867b04622ccc0c291ed0b2a0b642168471064211ba2cac1ad04622ccc6d98f830b7618342ca8d1795d22bbc5dc8a1118722bb45788a970f6a179698f8aac8b2b10c417b8bd90bca2bbc5dc8a1115d22bb45788f4b04b31cfc57541ada90a20342ca9019046212e425e8f831b6606b495682d9085a01bc41d88ab106a141442587e7263a5cca0d6c5952a2e038411884af001e203425e84971b663e0c33d81ad04b250b468b8c7b98f62a8c5938d891b9131ee6d38c7b177228444e68c3912b651acb3d8ae90e7e4e4c7a6887d1eed0966a8b90a1101a08c433d86791f0616eca0a80f707ce100c1698f750bcd06b62ca9517046212bc00790190bee5ccc11885f7101a19ec33c8f831b6610c4a0a80f704b20f9c2019187035a018c16981f9106e0dfc28492e08b2b1654a425289a5120dfc06c52919af24d7a2cac2311b6616ec2f1859523da17dc948811d27ca20c416c842d24fd4f96406843116e9375e6eb8ab8a76b072c1c253af852a0a4c6e553a980364b6a9c9d48b10bd13ee33d867910b2203cb5d9485001e13ec68b538b870208d29a0d19f04614b06af98b2d151531ae3b98c6aa5170d1c1a98a3e90632bbc54b8a7f10622ab2918c8590c5a326c45451cd8eb21b0cc284f2786ea3c9a8cfc5bb2f7e2f6a887c1d32581435612792309453211c45649e98d62026c97d82ff01fe08fc29083af0f2a0edc4f48a291ac9427696694149a2f21648a18d16a06706bc4294f978aa2152c3474d7196461ac458a4cb389ae12525ecc6ad2716556a4f1cc3927d917968a1938a810b02142fb85e48b2b16ec2f1928b23d911063b382348463110411887ff17b216542dd8c2913c62d3c98c850f11525e544238d712d2d110611887ff088216545ec80c919661b143e394271e321eac748c705106e0abc9404cb3846216543ff85bb0a1e32ca6f5c42d102e22ba6b8c7c72dad143e98c862d0c5e14d40788eed0a1d32ce5ec85950b765a5c3e24bd9846216543ff935d17b22f0442395b511612f6640a853b176e3a422cac5951b6619c4220867b0cf2))) (q (q (ReplayFast.packedGroup 6 0x2b9c5788aed15d62a5c17791e714fe31ec6078a6506a21d1cb298863080a285c45789db2f2531ee5758ae9268e31ea67cd3d127a6326e0d0820698f7218c42f833f29420b8439f944719fa0d4c0208a4f085e621a607c2e106d2303c96582069827057c27d809b085622b4457880b182531de1a38a7e82bf057c5774b998d9e28320afc085168e057c3e2466d83b21c2a0afcb99010a2d1c03784fb112618345698ae72e2e2bc45568aed15d62cc41a686b71422283c50c8a1b1a7e30e49208b531be2232c53f8883266221fc17b83b7079a1ecc3dd88d90052235447a89bd18ee01042b2880b02be2384336840d03ea320c052833a82bf057c6a592550d2d31de07e8433075d2f6607b9400973302145a387c510b202145a384fb01362014458843315a62b9cb8b8af1155a2bb40208b31142234fc61c8a7f28e22ba43aa94b91ac61b0c42c808522f25dd45de4b479a1e2d1a5bfc28504c52d1e1fd8085168e4aec1154b4f83b20dbc1934b4795da0fec0428ad3155a2bac657834d0d6e29fc43182e71422283c50d89cd128a2d4c465902d25762a5c89784071cca45d4574922f03e61cfc6ae8d5e96671b3c0fd91b2959b128c66a4a1595ae2d1c58144fb810a13ec0f0881b01362e9a27dc4fb15dd1e8656d8aab15b21cfc6b9467992b6278a27dc0850cf213ec04d87a093c70eeca6a48318d864e123d0cd990f891a5654d8407156113ee04d860d0f42376c2188679106220340378d9911622ab4423884910962bb45788b310d6e284427d869515d120c604d8ddb15d5209e00d90b28d2b00fcbc0862d01ee392c5b4467b9e1e2efa33cc09b0a1f20348f08e7a87f7026c5ef42258eae1b0c681409b8cf619e4020809b044a2154a76808503c21b2c42a88170cf619e415e82b9177649ec3d8876327dd089604d87a1010a1a54115850f1f5a10b440b867b0cb62bac5738af105b201bc112883510762ba43d9859307f635d234ad2ad0a1f0214287869501361e8411587c58f8a2ab234acf8d0135143e577809b10b23e3436592b30f420214c0e91dd10c503fe98f8a948137021404d80ff255a078207fc09b085a19e404280ff0a1e08ac40682d900de54fc7638835109652ec98e95bf2671143e07f809b085a196c5738d0f101a0b640378af11d8e20d441d87b30802164c19f83fb10c51006235847129762f1c14a812308010fee5088a19187237c44408695076e3f9a07fd2ad013719e4042880d0136078442a94ed0eba0af41598c7f0e6a627427f8d0a8137021407f806f07f6026c1158aad0a1e1f16905981a8a1f02145698a97155a2bac6578a7f165a369c1dc8863080e447c5088a0f2ca629244a28b5314ca006c6a3929905ae4d22285c64b2e15026e5778085257610c41fd80ff00de18345758aed155a5c5c57886b71a7e29fc17b809b15d235d427d8a108137026c33d867917323a14c56909d315513ee39f8f4a87f72bbc04283fb195e03fc14c865b15d62b9c5568ac12e2e2bc43a2885f1422286461c8df111061a441e6815f255d1106a238ac90e962c3a1fdc0ff010a13ec115844109f603fc037880d0cf2627416b82b3242a44bc1fd44fb95de021495d844194fe2ab4973823194fe2ab4b8b922115e103fe07f875510b21b0c33c867b177653b207fc859088232bc1188e5b1a323cb404d8ae915de2bb45568a9715e20d34285409b901a10c407f809b18ba0abc96685a7106e156c97d4231888232bc04286790462411427d8b1314d62b1c58a875110be30ecb1244fb8a1e1f145668a710e9e13ea3e2d35710be28442cacc392c4a2bc2287cadf15ba2aac54a8ad914c62b841b1850b87763c5227dcb09159a2c9c6c484a32fde2c82220c85909f6396c72e8441152e2ba45568aef14fe3f0c532444190b2346416b81fd0a16461c1c084408a1720340f18509852620d227dc8590cf619e47b291db046241141fdc08507f613ec6d3837f0a122bb42858b13150a2accb048a4e8a171ac455695e314fd142601080850c0619ec33c92e1030e046c090802d236a18ccb198f3a89f72a8c5508a9d152657fc3588d9487f72b7c5558a9515b229f47e18a6284631d84984422f858a209a0fcc7672635021611880850ce24ad20c4cc391196604cac7410190b21b2c67c40858b7602145a7818902021ffc28780408313040404287ff1b321e8401d82312b2236cc2dd93190c5e57940fc94e70f8a179c0c480f5023e003c34082f926fa4ed419641f983f216ec080862f01c2021498c8d990f4200ec1188f831b662a8c5938ab9080e142c63b41f9846207e46d98f830b760404317808526321ffc72d822f1b321e8425e84970076579407095910b76142c2f38bb90312284407a89cd001e2ba46fe87b32926165a117c03b007e2164a8286cb177507e604287a1007616ec11781019b6608c472d8085020207e4a42429785be20d20fcc2312b221ffc2dd82d9085a20c441d927f23da14142f34101820252120d6c2c508a5040604287a1020236cc1188e5b2b221ffc7c185bb29ce20c4015809328f2179c25e850509f220cc41d8e590f660b14158838524f63cd484a83b7035a2a8c55c8b1b137629c20d6cf711e2d0626776803105a63dd2080d485046236cc72d80852b221ffc41897f1010a1ffc11895911b66396c4188f8302020fec0d684af097a) (ReplayFast.packedGroup 6 0x86626b84b10a31029e00d837508b20b849e9804102ea029c1488472814f006c04182e106ea546c9e981fb014e05d40188d5f08e6053c09280d4814f00b401785a703c612ec64f8e6f0a31020e1ba801b014e1cac10c876708b25024197803105c2546c9e98683008205d406a8083095a135cbeb46838b4e16744038f4a8a37213c428849485ab1abc6c54219843218041ba801b05aa132c79682e127a2079c5778aeb15d21cfc6ba8c0519190b56395868305aa00fc28d472b814e0dd4046817b1d651a0e01d851b8ef20b841ba8cf885ab0dd400d851b0106010473d82d50ef208ec9e785a71ec9146e3bc801b06ea1a0c256c375003633fc018801b0b4e1464256800e84330dd400d82190e56308c28d872b014e3c9c0ba801b06ea1d9c72dc4590081146e3bc92db0a36157467f803098471de40538f2700360dd406d808304321cac0ba8683001e135c96d985b03aa169c018472b814e006c1ba80db01061de41ba801b05c2168411d93d30a3a068426a800e8d07072ca7480408cff19fc042868289c70c74429432f83aa0b6c3bc93d284330dd4046817b1e21025604a8030814f1de405340c3aa1e3cec2e940a7814e030c1ba801b043200f40ba983b26ea0cbc00693d4865f030c1ba821902ea3c44053801b029e616c19288ea8433029c1ba801b04320cbc0578009040e308a197c0c31e4a029c1ba801b05aa4f4c11d81cb09c5029e061837500361d9c22c80a7008213647928219810602ba053c76706ea006ca0480c3014e053c0ba800f1e22135c046851d0a3615745e394610061030e1ba801b0e561d9ca0480c3007a08645e38e5b065d030e00d83750e561d9c22c80c30bee0104795876708b2010426c8f6b015e002c26385a10a313cae39587670036396c2ce445983fa0b5411d432f814e003c26b98a88433030c395876708b20dd400d9409018a0cbc7958041014e053c007914308d2135c10c87368b3b13642ce85189cb7030c395876706ea006ca0484ad0ac2003c72d82e117663dd27b5d64f097638227b2c5191e97158441b4f2d8ee660ea395c0c506ea006c170877927a24f4c0d08f2d178e0dd400d87790b4e1cac0e585190ac20b8441b823b057e081a79dd3e10c6e2bfa796d8c11e5700fc01d82d5047632142344f2586ea006c788851d0a3605ec2ae8e7b978e53e4018472b86ea006c170823b27a60684271c207007e00ec271445986ea006c611837510960cac0e59639108e212400d821908b23c4473d81fd0e561cbca86800f1cb601042ce85190ac23dd273dc37510960cac0e58e7b0076081a22cc37510960cac0e5937d030205d422c8eb71e4a081c01f82bf10b6021433f88ae9e4b0dd44259639065608643958ec69e2b0afc76344e389c63c3e00580ae9cf70dd4a108f110bfa216c1038085007e19fc6cc4e65829e10f272dc0a702ea3aca71bc35f05da01ac1894dfd939a4c340dc8e0118721ac471f8d652e4a0c141e9897511b23ff47d345838b06163c3544deb8b7a16fc0074de786da3dca6ebc5f528ed037e04983730bf2523406f4d8785c60abc15983ac856b3624381803f056a361c4194d898e063c7441e8d878a0a3c62671c857129d32c617b8329259e024ca2c4bd99d923a4ca444b479e923314b854671879610446999093243228b22cbc95321250fee55193a1151504be2088c0d1ae504b6097812d066d0a3e124879481eb2b8cc018b1681370d346c34085810a03d40f0809b0ce24a4a07acaef051e026c3388b47051e026c33880f51bd61ffca6c804081eb0a3c5ec809b0ce2143c1fd80c91f1a02143ff88a923c222bc423884b1ed628c4b79968d190a10d431782b9056656ec07080f510761eccb1e85ab0b2e06c4a23885f036628444e68bcf1bcd28c63e68a3110692f661478f8d15e123360ed87048a1f216471b44c98eb6456a147caef051e026c338850f22c60324466880b099222ba466c28f013619c48c0850f95da143c04d8bd91b1201045758aad19c61adc217817929b221243f48dfd196229943a388cc9963010404d8179085e0214569867105c232c46af846f14fe29241db939f128a2844a918dd7158137f663b8351196229926ebc5ab2d3d3716520939f14ed338e0208cd715592f665ec828f1b122a5c57582ef080e338c50185af013619c433c4db3a1fe61ea6cdc7bb0f7a23626b1ca5f06ce290a5eccd6315e10a3e2878d89013619c40378d9b0082168cbcb880b107620cc424828f0c5a2f643174d9b813619c407e98533135362604d867117bd358e6c48d630a1e601a6c4c09b0ce2358c456814b2b5a2e74aa94ccf92ea333c19a450f95de026c338850f1b12206c0648d99101a22bc15988350f662ab454b834d1b1f0eec78b450f8a1e2bc240dc859103622a2287c09b0ce2143a6c4c09b0ce24cd26b1c849013619c473d4d5f82ea517a0afc76b0b59026e042815f03c2026c9494d4b891a137268bcfd900f5344e3ee88369a071b0c3aa873099fb07ec9134c7b9a262c12115c695066d057e577822b02be026c5a3c8151152212479247c581d606441cb44fb885e5592115c08504562d1c27d87c529ea026cab2815e982706a41004c0f83664bba5a3c15f07f7617440a853b176e57aa115cf8d02bf021404d815f18262f7c115415f87f6057c0428b4709f6026c60980c915a6)) (q (ReplayFast.packedGroup 6 0xc6662b85f500ce332c3ae885717d221cc1908319210e3f9c94686f5001a12148d24fe79fce00bcb49986ea10f315c0338caf23da413e5738af1200f18ec5724fe7b16a1574c3792f112d60b8a62bc067063602146578f26975f302499d4ac390ae1b2c3409117001d2a66bde887f1c7e1ecc58386cb0ffa498c3998c130f550c6e54c831b20b6332c95d80671e4e1d7442b8be922523e245568ae915a62924579904f197e2b048038a3495330c6c82d92bb00ce3c9c3ae885717d23e2454c8aad02ce1a444df8c09197e2bca18dccaf06351c9e68f8a97155a3e2457982ef1f5632fc7fa8a3514661ff44a98cce86371d7442b8be900ce0c6c8278a990e4e292254cc06715cd1c9e57896c515e62ab454b8f33210d0c6e18d837319c50c6e033875d0c0a3dda033ccaf00cd025e5748a6515823fd43a7872680cf215c3ae8d9100ce003436691a5091a025c3fe873304020e743d8409790ae1d746c88067001a1b3418d809715e50c6e3ae8857100a1ccc10082bd20d6115c457416395e6021489440978eba215c43885f117d23644033800d0d9a469418d905b19962bc426d848d10e60cfc54c87e910120104b9880e1012e058a54cc8930e66079c1008fe7152e25ac51394d7106a0fd63d988808637332c7fa8ccb0eba215c6c888710bf617c4033800d0d9a44a4449831b08ea002c439833f17d20fd43f4873303ce08044b58ec7106a1f9c8c182952e7a5c5468f82e522d643821fad12915e22b4c57483f515522b0c56584110c821ed466343f587ea28cc1ffccd115590fd625189cd182e490499695110caa190453390d724e21bba18dc06710ae1d746c8800d0d9a46942478baf10e5025ea6b8a9680cf1d7442b88710bf636445f4809700ce0c6c36793aa8637215c3ae8ccb1b222fa443885fb012e019c1ff880510e60c8c18d831f2f8206cc71c85f103be4694017969305261ab44269753107a32bc22b862d225222441fa8ad32fe62a745498a5d154a1d3c2518e430c822a62448c3b3075a052c90f4509880a0eb468f43ff8e621cd4367820126860ac4284409789ba533401f90d480cf1d7442b88710be217ec6c8985919962fa471c8097234a21344278caf07fe416c8948c5721c61fa440388091122394c6f78405029e003c033806915a62b94816899f181222645794891b07a5ed44489109029a1a12871c73504020ac415e82b71d8e58fa62bc75d100a131459ec2010e690ffe42b875d195e2fa41ff8805174e22ac39a8677057a10d21ffc8570eba025c5f483f52fe62a5a1facccb0eba215c43885f11c7217ec6c883f5153a2a4c54a8a5d154a2a8487187b50e9e128c59e43f59996215c3ae8d9110e217c471c8be915e621cc19f83f501c2469442686ad07fe315c39a82010562342c22b862f2253543c5694c578fd2201c4048c5715562b8456e97eb15b1315ea8780410b8b19cc31743ff9a3e0bbc422890b12ae28d487081e70e6a1fa4b7843f59a3e44a40f387350fd22bcc0b1c16314665bc20b1cc3912b639fc87140978eba215c71c8873067e21c42f88d9130b2332c5f4800905f21b3c05587310e6e201440393cf03ce0ffc1fa85c50ce6058c21b8097065a0edc62b872b2e6203848948d1fa2ca5d2468f5129a1c2254461c895b2ce6438e54e8aa51aca2a82870cf85152d025ec1e8097024205522e2c75d10ae21c42f8800905f217127a9cf531655435e57b8aff0f6a2bea816d2330baa400656784a316292246196956f07c2245a1fac891065a0fd48bd89178b5262d2448c32111210ffe402875d10ae21c42f88ccb17d232bc36782f90012460cb8a829507fe245c2e2c5c52ac13e1e2088aae99971d7442b86c3199600340e988711f0e17ec2f88bbc9f0f215c86b8d03100a1d7466592cb0d8600340e9902510e21f643e387e90fb61cac3d9837305f21c1cc538be915ce40b45799001307a2bc4870865b0c623e1a870c897146630e46b38ad2a0030cb4ab783b715a65bc45198a3b1872232c6b39000a05b1784579832d2ade5bc41db8a33147630e4465902ca1af1b0c3ae8ccb03a61c1c17c98a710ae34640068be910e213e4a6684dd21ab201ca6f502d91024002665cccb0d861d7442b8d9110e640b4242848f1a222ebe18d8baea18f28e4855cdf1213b29245738dbd1559421655d864115553f9e4a98fcd952e5d247c24ccb8d861d7442b800f05f6629c438902d1fce17d42fd84f91f9a332a7f3d4cd09ba41ac10091b29997215c3ae86c3001e0becc53902d10e621c466598ad17d21814742803109f2136427f989f1a220c7c8358041040203b467a91170b5e170cbb58f891e4e3f9a835c96b1a1540b636191a31a05400652b8a7315765f645524fe795a62bcc5788cdb1e913f6601f82e2920324040604f7790ae21c27b5d3a12daa47fa761d16127b20eba0c3c1230282061a686ccbf08223b0c51a42fd85fa34327b2d0e100613d2e7ed90aa9e7717e42df906a9e5b076c0184f2b83423f424e9c4cd099e2d0a05ac2e71396274c5a9892b129a4dac10980b506253c9e9f08aff161618dc5704f25a3421af43e14f11a29a0bac3e18e6f8d7e25d267cc3cb218d308e42b876510e5301654b94f11559227627c84dc8e5734042a041618896113416381608d070ef4acb44ad82a219fa197ca1114662274594960d10c5) (q (ReplayFast.packedGroup 6 0x116426d804106d2338cc00860a88030da47b98bc71ec90b6e1b482f905f61d8400782db1a1e100425b8561230639ec048831d19c910063b082fb05f2213c007885106d20b84200855b196617ac048831d31951006687876105b63824170918310960bec17c884f001e21441b48bc71cf600c40488cff003e32cc8588473028a100216dd3ed063a0be442588510126024404586cb06d2003c672872d00620b6c11e801f09ae32cc3cc873099cb15842578031003e3392396c84b0d96204c428855b1eba1254659872d003e08e29f6c6cb0ec24fbc9fd884b102651f49f653fba8fa58e29f7c8510b7e16f4a4796a8a7db58e43fe8f5ca7d321fc59553e58ffa1b2c3e588370aae1ea29ecc0f10c654f563208ae2a7a7190469f53b58f9616a441953afa97610a42374c9b8eee17e400f8c9b04754eae2ff8c7ea7272b7c3208afca71b1a9c35285ab0c114e2e76e87f111c947ae365880710b2143c9b785872d9e47ac5d8538589b23d6a899c6cb22651c9e89488931f122ba417383031e9228d44858aad0d5e2bac70e875d10ae1c9a9bdca4914ca2b0456990f915d14dd63658f609ea33d449c5535f85de2a5a9a4c09300614d1e55a874714bd1e065078c091422257c3c04fafa66a4aba293c2f105e622ec2938faea6872fdc7a452178bfa006c90b53058b624fa25c8ce3317224aca83ac1b9000249b4187811520e942ce1b7801b0ee6076498292cb2166344417d9636a6831d2c42f47858c7620fc61c895f10fe1e1430e5335912e0ab444d4c5386ea314a994c7711d891f8e44487e307d2223298ec8492e054c6e5578a67140e2bda988d2231156163c456530f8ac2178a984c4a314894bee2f185e70ac21ce297cc3e511194bbebe08326891f3f442478736a5cf1d34bd652d98ca64afe3dd887e87af0c4c187811504fe0f5a95bcf970ba14ace1a881f11fc115d665287f50aea1c728b8c5ef22e14a963a38e32a5231d6c3618736a51306e47fe897497bb45d43a58bdca50b188c2a4887ea4bf0d648495255a3ea4102918c283046d488646b8899112e108433188e0a43340d48528690a3af219435b91d6a42f16ac3bc851ca42b0b843bc8e8aa417196c7a251ff805e62d2612c7771849479e2fa8c6ca3c317ec8f04cf988220d041738cf893f3375c4fc51e18eea45c22d2c08f02fa035a28bc5a50a2d46d623f90a1234b0db443c51a38eb21cd218dc4f30635326e64d823ca2f71574353516b95c6192c5954dcbb13a372ca6f4e6ba0d625ac4048e6aa2cb0edc91a5163a8ea3df28a0c8570d86468c7e75117803a147a872c84306be0c42871c84b1092024c95b4c1187de304286bc84b2f11435696d8f7f0d4142ae42b85fb0ede16acc089833007e0db496194df2133163428e50878a46179a292c5250fda1e3a803c5fb27f53f4e2de939a9e4b1d344328b9526193b261b48cee9d6330e460b85b1246a21fc2e8827f022a154c46a88bf005223c44bd89f51d923f4c03d83071d623c944ba4fd3800601249944ec9982e16c42e8855312be128c24c87c31d6201ec024804712ea1e14a054eb1982e17442a990511e2222ca73cc003008e502c8938e4d8ae214aa62bcfd314712f6637d98209533054406e41898be2419a003cce306e60dc4003806719961d7442b8be903122f645818b0d15324a4c515865b21552f665ec865b2526315a6e5c5ad005e0b8a62bc18915e52f660c48af3010a2b943ae885717d2332c033800719c60dcc5ec88051d561ecc41a95e719861b2c9308ecd12d6596a5ecd0ab14552b0e79f8e4d001d27a660495d48313338c1b88893063606244e2c5f518fd0626671837111260c6c003806719961d7442b8be9031227a44e28ab116062a645108c09296527163ae885717d2332c0038ce306e2224c18d818913d20dcc03389c515863464367800d05ee224c42b8ec9217e3f440d48bd9007a137439887e911220edc65e4bd983520bdc21d8eb1076a0f8c08149c58b7e27143658ec8938b224c43d89c5155e435c7c49416938b224c32f89c49587338c1b888930636003c2de8bd9031127a617b85bb1d9255844f48a331872220c1db91433162372a4f4c5bb1d921b2c561840508225b94ac38ab313d22f62561c6cd0b76226c32d96972f4645020c4cce306e2224c18d8373067e019c3ae885717d206242dd8c57000e332c3ae885717d221fcb3d87b31c721b2c3fe92d91585315e51688cb1492224c68f887b30250626671875d10ae2fa41b9833f000e019c4498d1f10f63e247a48a33031228ea602c245072127165798aad130f271484e46898d122b9a47ec84d0b82170c00781fb1fa11a26578863b242e2b92003c00709e70dc4671400780ce32bc003833b95e22b9c0429006841b083419d4007800e31fa18ccaed0f6a3012003c75d10ae2fa40338c57195e332c18c8e7915e22b9c5798aad0bf21c34799864f0bea10445748a6520e22b043a78013210e1a24331800712e2289c16490e5058e5f72003c01302ce23f44a98987017e52a427990272132028423b8006a10f059c44d95cd146a2a5c47e82f72dea030273ccc570bea1d7442b8ccb1cf2003436685bd234a1214271c4e30bd539e673c884d0d9e077c01784c3284a17aa73ccfd12686068414582931cf246927f3c63b16023e1ca25432195622c3458584112895) (ReplayFast.packedGroup 6 0x22341f992bb13ce1f249bf8caf023e1f7c89785bf0e4d248e4a9958a8b7f0934319862f0b0e15043668e1e87e310dc43892bb11121f242f8912907e219cc0f0866f08ae16f65d98ced008110de4448c71111a0fcc95d89e70f9221c4439833f26fe32bc09183b7020a44bc21b91990be215a49b689428ad3347c6d387b317c237142df890b11d225745bd839115e62b4c2de81b3032209bc485895d07220e4c422895704121ecc6ad833715da079c099804d0ad220bc353865b231e501c882938b1246530221bc88918e222341f992bb13ce1f24439833f26fe21c46578da7076e44bc21b85f515e62ab49b6896d12864a846e2907b14914db66d390179fea280221bc87126fe10dc30245bfa0962f843588ab714a6443456e45bd8dde391480b4437911231c444683f32576279c68f84370f9221cc19f937f195e369c091811f1c8e1f7c8978f831a523e2433e884d0b7a16fc00780ab02aa523caad936d152d523e59990c2a6db242c6ad8a3503ce2bcc5768f2926da2baa4f3c873067e4dfc65792bb111231c444681231c8e0fcc1db87df0f921ecc897808526225354a45948f291a41e43f488052ab634a42d78a9713ce101c5564d298bd64a349788e1e93cf369c4858d5b12ba279c1c9839115da2b940cb878f048234a2a6ad4d522122e9aa6ad0fb08ae3962a5cd0fb1159523e4498163010a4c44897948b291a2014aad8ad31b4e21144a692a1291e18dc5724dc59b8a2a52a59d47515e5528e5798a7f15a629945748aeb30622bb2a47cda7291d412e8258a84a91f29fc5698a491fea4442393ca7f0e4e2bcaa46c8ab02a622a2a45c0410cfe20345d3548982a622aaa3ac8551f12215c44f94750fd62ad4582933b15f151d655b8b0726762bea9b6c41b2b2515a60f2856885630afc15888349b133624a3a8704932721549b645718ae2092449a8993007219a42a34e858ed63a12a39c2d9085a11c2608cc1128e631c2a43c4b70e1152163f49352a6134c2452353e785f24f9a7f7c36f1fdd315e62b90b8a9070034364982aa8fb12d4018547782a619fa6c8c7711b2151d615a828b05c537ee3618dfaa8e30b8c41b4087810e003aa35cd1b3169513e27b9538a1f719d487d543d8b1e19fa8a0c48522814f9e17b82fb2c065192922c6c50f8e35b287dc67700813f9e1bd90fa9f67162c0a880409e5300343678fd088a7491422940bf96da3f9203fc0bf0182011403f4f23a3661cdc7e895fd28793bbe41286ab028e1a82610d44f214d14363ab8f2917e10bfe3e482ff15e10c8617b83b285ff0bfc3ff8af285ff1ffc3fe87c91dda1f1c3cc8803100201043e58321028a054c0a58823103e1e6c3f487b3080a3bbc610843727d60ecc103885110960bdc17f86352052003c28688731132331c51a8a3318ca30e4093910911023c9c7c095d9011e36ca286c84b1e4621c4281837d01a2049a281c37b046e007c281850d0a353c8e1bf8381046e03340934c21828a208c3f487b3080a10a42398fe71b4e4f9c61087b31e464e3c5424f23867e1fa43d98f231f660ddc9c78a8a9f671fa43d9946b0e863ecaa35c7b3271e296a7d9c6af1f665cac1e089aa9f673ecc4ef53e7867e2a7453b8f2315460ddc1bc93e714ba29043a18dc303e202d2791c73f1e453f9e3f487b3080a3f9c6634d5b85de356a7f3c14502a6052c09395ad2212024c7934eef828a052c41187e90f6610145878eef085211cc19f8c211fce30ac1b68a6d16361d347914fe7953e1eccb7c4eef880a10dc55a83b305ee2264543979d146532f644c8cc51ddd0c860a281531046207c3f487b32b5a44241db84051fce2bc4a3583212976115443c8cbd0bea326cb264cbd9e4e32f2a35c3e307da10da7f3c3b7080a51ac5e394bb28e222045958aff164e2c2c58a8b1d151a197c1a38fe6a8e3289c5108c6518122264a389684a8d70edc202843707c651ac4408a27144231946048899162e51c65948b1f0e7e5862a35cb2b15fe2c9c5858b15163a197c5968fe78e7e388a65ed353162e2a3c58f8b0115c61abc173930486433e241908af11fce32f2a30c84d0f5616243d7545f8f561ec42ad853ea37b46f465f5459811e179a06dc5f906e6024406d457b8bf215ea184c9cf1346242c5e883090bad51264af8c0912c550ce1d983ad029610ea4c8c56713214bfe97f933aa85b273460b97e0a84f08dc4118732a84334bc574541785ce44426ecc65f1bb141862f894d10bce418484d539d85ce4e72a0aceb51d85030e4d18ae701862b4aa05cc8f26055006b158184a47716c491985d1265a01d4036923aa7d7097c9f5441d8fee107444c51138c76444c7554feb8d723faa8d6c84923594fee2df85bd001e2134635c4bd18d548c60e492312bdd4fbe26b84af0a293136382870303b631329f6c0930bcd42c62978040a0430a4c0ef42db8eb60b6a7b2c851204132f65798cbd15e13d7642583268e7710a41d6421f8e62087c39d4ce58c822b9222cd61b10c50b6e361947a81170b6c200856101160da422c872d83f6072c391c76105c208d2045c08b0b7e17aa22cc45905b610042b0855b06d2003c36685bd19664fec0488325003e1d848d4445985b610042b0855b06d20ca4193808b0396003c36685bd092a1164391885288b30b6c2de84010ac20da48c2855b0d9a32cc2f18495003e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eee1b48bba99b3023c66c526b95ca2924a05807714fd49365b78cb6a427048c08d93eaa41301a49194dc59b8a2b6a8d5d763165545a642a93d7115222b440a94f480c301840555143880e230a799cf3314860d3c52f4cc180d2030c660511582460484196481790aa3ec4455881721f544165708ad5152a291c55588c315ad43e6a978adaa07740ecb515043880a11b281dd31f24d62aaa79dd16b1619334e965808706512a6625892b08b9320fc43f85c90dd10bee3a6942a82870de40c0916915325c1a06dc09106e617e401080df1bba036c0a18f3b015e46ac17d84bf230a334c1954f3b81b60dcc2fc8ddd02863cec0574dd98c763762814c64f10fd3fce17386af06861d0c7f945758e8607c4492895113ae28cc10891f52fb615d4bb04c4583e20d0c3a18c449fa324f49b84ce78692339a2cbc59725313dde01d9432997b0d241738cbc9ed7187c30e810908f22d6a7a9c88d16e22222785c033006a1fe265ec1bf19793ab6215846c9c5f17e443a4ddf90ae4caa673c3cb05ce377a64ccc99061d32f684983cb1e152eee1f68468966f054c5dd4a098b76178c2f3951709721ce247ec091232d1cde0428b9a88a7114c58243198eee03ec2f8887901f60dec1b8831888a7410c586408981124eda140c77706ee499c17085f5193600fcc4e408989e6022211dc84f1c5e450a044c8571be603ec7f388fd0bea007c2f8876510ae02640428b371e523d2c578823b19ce08dc1628089157a29645478b0d14120f2c0b384528113007c11b82d71e520b74131808515e23d2c2dd87370f6602244b98281109e50cc6d38cbd21b62f6c2f5865b00d23d245a38a35147621f44a388cb062210da65ec6cd0c5a429cc3c8bab97661cd2044c5bb01111cde00f823705ba16ec65e8089806202243998fd10e6e2eac5d94089a2864bc40444cbd803e08dc16b8cbd284e156ca3f90a1309932f64b980850502213c36694330a1232f43f487351c3b53344194cbd997a2a5a140c7331fa220a4259828099cf08a4644d02903c600bcc37423b8eca215c11d4b3781f63f9c0f38a7f01322bc47a58aad0132021459b895112a630e41e58a0911021044673975e966f0b9c8e08af2847708ec11c8f2905ba078a599ca7908222a3a504cabd151e3d4c5a448fd8eca3dda3f2c5a10a3916567b58a7e86330624be9982081f70784644837b1412078488280fb0eca00fc0fe8ead289903ee70e8c8903c202143f2809911fa03ec32d859515e503ee04287e503c21d9470e80fb0082215c59991db013240ec18c48fd86f643e207dcc8906f6078487c808503c2215c70e87650fca02642798af301f6196c2cac5951e910c66574831915e103ee47e803d01f6450c70f8b36a20b387464480850fca02643f481e515e65bc42cac595146543e62ff92129913078442b8df31911387662181e09913322404287e5013229fc68f8af315e22b4c6d38aad1c3a29241e58077221a3dac4a38aed222a2a5a825c733044220ea2e1c08515e503ee2e180fa991313cc0f04b3d807e2cf2611c37b1845206e7d88c891036559a824c3b3239e098a15ec2bd040940f63b48e408ce30b9c1aac3550ce13f2e3b88f6e991f4f846478d3296e737cc0f648fba092190c5b988fa9f4b21c490488749bef37dc5834f83902a205c0204df79bee2b727b7c6c929f53d2e70e984514f137de5298afb22ee2a226e2ca5115f22c147e58a868a172aec555850b156134a60a993110cfd33b60f68a5c984f54646134c49a07a28f24f3cb0f13ce2b225f0c4071ab5279e5438a6d21f229424b6caf90b622b6a4a6caeb18922bb204cc0990eea1d74897873d0eee4aec6878aad15d22b045328aeb152e39a43008f6e8e4f5f44571460192aa276c4638951139a1abc0f89455037e54b42738bf28b7f2234a8385e68ad3347c54b8ae7149229fc5568f4b197d0fce9bd8a7e87e300f401d881c8133026465783f110e62224638888d07e621c42b4860106f915a62b483f110e221cc04c888918e222341f98caf25761f243d9912f0b7e0df42ff81630e4e2a3c58b8b25154e2af4568927714e91c9e6d3912f2622522ca4687e9100a556cb7f974311d116fe1f8888d195e026444487c9225e15a4449887118e2047c1f992bb0fbe1ecc39385ff2fea369c4b685bf129a280453d8a9314c23e9455445bf8b5e16fc894496da0961ac49e38aa0929b2994569874f304d1c9e1f88873111a32bc04c888918e20fcc1be4569813232bc1f88873111231c444683f3201621c221bca8314ee493453c43f181322224638888d1c8e0fcc65792bb0f921ecc897884910aa215c68f83f11f06179c2fa85f10bd65bfc579849730da51d21f8c85710aa528a04cc88918e222340918e4707e632bc95d87e10f9244bc6d383f110aa215c68f955b086e0264894890b146a15a4579940d28e915a644487c925760fc442a8caf1b4e44bc3f0888d1c8e10dc42b955b013244a44858a3518e20fcc68f85691bee52ca2b4c8890f924aec1f88855195e369c89787e1111a391c21b88572ab602648948845129a242c51a8c7107e6347c09183b7020a2bcc5699475225215a453f8e1d273e290a21bc8571092179c2fa85eb10da17e400f928d001a5fea1f8c889111a391c65792bb0fbe44bc21b85af07e21c7c69443f187e210dc2d7888918e2) (ReplayFast.packedGroup 6 0x1b343679424a9c710540ad94e2a9af06fc52f54b98be231d247ecaaf0c762aea06fc3730bf2037c47e4cbd956a2e7c65e545787824e7a7e3c7571f8d50863fe87aaa51f021cb244b839706473c31786330b0e01025c1c0fd170543be1e890ef22a9475e3a391d6a44f216495694b8a25b53d447091f92259413625b94be9fa73f4c195504580fa0004c384fd39fa652fa70dc6c929ad36fe31d96fa9b2343ecc458040979b07b482d8a9691931c1c38586c90d8e327c3ee83dd001e412240bc125076118fe14483b08c23191c46c422d845a184481e445d80621a842ae85e2845b11743088e410c7e3ec4160880b104a08b4020463f88ba203487d46018582597222ec8c908ba2154308887506e20cfc7208bcd18ea573457480850c02019c5754601952e1cf4556809915e229941dd84070d5e1c3417781f1251e2f844a88955139a256c4638ae5158229246b583930b6e16e400980e32c0d117631f8aeb10aa184443a95cd152e2ba430083770132117440b8a7f1297299457896b91b7d180653f86111c821ddc57488c90c7e2154ae6861110ea0cfc5609623155a180453248c98c22386a31fc61118fd1176216842f008243ec30885a308ba515a120c24115d918463088099209a411457846178d861d5c40292271f9e086cafe8d108c2358ac54b85f10bfe02145728ad31492184453f834523b25692308d62b0bfe29242f88ad3010a2b942fd8ac128421014449816310aa56949af8a9715d6190468a8ae91b2229940098749069e07c4b108d5b12a2255435d8c17118e48ec10982750429090653f8da700ee0ee488689431296256449b88c92c220e442e985d50c22185c12082470c7d58aea1084330862010442a90fb172d589e5438af92c4b2b6c8ec8a50ac3b0d0c1a78a3e844b296c5338a6323b228f20ffcf231fba00fc01d81ff218608942428fe49fbb3f74791561995f62b745298a8914de0d6c8ec523b8c8248ea4e8c4a30f6a54444e88f46ac27292c03b8ad4a843205c44985f102c617ec2ff8855010a2b045728ad314922bb4b0c8aeb0d6e569432094210ed221cc19f9613152e476453f8d91274e29945568be183e22f82b09c4c52c2558666559613a1f63ec2822d045152e17c4569808515ca17ec56086412c325ae457484a32a22268c51388850782584ab0cd045152e17fc52485f115a602145728ddf067e4764b09c06714fd5086b5c9420a08b206c82290faac1b289c51a8edb11ad582e2f88878a8471dd42d585fb107a21e476cd42321a91c5e20a8ed885571c6c1558716ac131054c645301a602220ab03d2710425493ec1685d105e20bcc4d288b31312493ab01c02d0b5242b2affc063304157ee2bd877701b557be803809cabd70b9c0df857512ea16bc7f94333866625d2a18c2e10b5650c2770c6471dc15796b44880d0b561df441a55e3aafa5922af0d57d0c5d576e2fc8c7eaba70df467155cf90ae206c2c08f0cab9b397487d88a8905305e441485a9275d564e33b9592ab8f168402055c381fa2d32823d0470a5556fe2c585850c5956ee5d98c850e6956e607d83190501207641a8f1d103956b61bc8ec4ab4b026457855978c823ac2ac8c08503c20c6c82d80fb2c9949465d992512b21564e21794daab232ecc02082d9106939be1788e6e9aa319047588a108487090c6a8558f8bfa45b2ac5c5ff028556265e3846d08d605fcac0c2df006155ce87d88aeaacf1d7c2d088329dbf20142158edeaaa721644028755204a20c41589382aa8f2124c0f553f8bc613dcafe55398d1e1a442a78d54a44b32943fa922489eb128c3a5883f262622d40df81c10372400c46788d50aaa153c2ec84f500ee0052a97d24702d954b63ad806eaa1f217c61d932eaa1b0d1c17391f4aa0f1fd45ff5505a26628c41de54fb8ec24b5aa7cc41124bd53d63348415113546ee37091ba991f01dc64754f18e0a076c0e99060a9df1a04a1254ed8be231faa74c5f926a953960d081dc999b17fc66654d98ed221c25f6cdd717d9535e3639424a9ab17c493392030042050aa60c5f910ed1c564208715067152ce0dc93b72299528e3bc8e589cf315e415088e086170454223830b293900d62d8861f0c3a39e407480350a552e563a59341172a3d1aa47c655291b01d469b5475a6624b6446a924b23f22262a26d1f130fa2d8aa15c4131131509e3a5930ca80f19949238690a7c3199498b53d7822a1762758cc171d6248ca9dbc83f1086071a9c5c85917be1d844028c3f2622523487d8b37190a396436687350b5653323e8c7d118994dfe09b813d2c39456e045915a980b0bbc45d88b711ca54a460253758be6179c971897e920337ac42943619202174a0b0c36102c1165e1a085968ad3224c2b4503b90f640ea47dc07511f502d61a780b4a5ef224c97b536d90f658924dcc803137118063a78600a65716ecbf650619bd641827e5c00d1f953dbe0068f6e97231d1c5c845258d6e1492080c80f02013cbe07c8f2e9bdb16eca2c4dad8ffa4dd25a2c5bb29cd17062e08b44820737b45b740f3901e36b2007c0f3001d03b6076800e81030204007406580ca003a02fc05f001d016e02d800e80b3016400740438086003a005c00b020502ae00580aa8013002408140af801202ba958ca73299e2b3a950ca47149648d452b5299a10a2aba93bc63730ed)) (q (ReplayFast.packedGroup 6 0x237448e93c704125b940e288fd03224334a8b49b780c630e41e0938f0f663004285894505d2391418a806915ca0cfc4fc83030b7647b42f384bf0bf23d2c3b4986f05c24f1a031cc390782220c9c785551dc6256c17496b90efe018c94f858f88364232031cc39271e5ae43bf83c1110615547718c010a1615a48a78063155e237445f893511e2163c0d981bf2dca299a2c7c5c712b625141e082e91c8a0c541a2904480c730e49c796b907821ecc285894505d20e1c2dd83fd136e0c5403485eb0bce018c2fa84c321b626e4b4b802d005e59d4c2690a70b1e4ccc1308f02936f30e49c783c11106142c2dd914f0efe15547718c0112b60ba40dc86df11ba22fc49a89092da60384317865b08363eac7cf8055136d34c61a28df4936f446c43bc03301d5142e4a28c39078221dc0f0850b136e34c47cd922b1606377c1bc8e969f3730e44db86d710ee07841e0887b1f361b2cc2f4f9b90ee078461c875d0dae26dc42b83c110f60e1c9c7985f0f661ff47cd4d31936e21dc0f0885718720f0443d8387271e1ecc69886d730be1b2c3fe875d1f3754143d54d3198720f049c787b303c2251456c87570d861c140d98e45067e377a4dbc50b10ee078442b8303136e34c456c8f9b18861d5c36181fe9a6326dc285887703c2251418186d70eba11fcaf789e3948e3f541ad8a62936f142c43b81e1128a338c1e082e9067e0ddc1bc8bd706223f540d980771ffe293a285c8770ad230e443d8303070e142c55581e1128a0f041748ce327560cfc6988a4290ef15a461c887b10ee4a646f4487798723ea443b894507820ba44f18fb5067e0ddc5eb81b31faa26dc7ffc7570d8634447cd8bbd001a45027eac3c105d20c445eb8303143a3ffca534fb599c621da4dbc9b715b1278e3ae847e90ef15a44a28c3910ee278c56a8af7155e3ea47da945714953ed63b4847e9f5321ec75ccf271bd1278e43b8569128a0ba44f18aab15b22b6c3b486c115ae11fc5239129068a280c5eb8add19db06cc92249e398720f0491a49b7928a4e7c5278379240607940108a6b217a44da4b6ce070e0521de61c83c110f621dc56d8af921f225b444287b50f7e1f044ad894507820ba47da914d0d661b7c7df96d320a650d243bc2e90d5e44a44ba456992b630e41748b49081634cc3d98f9f2b4608fc4db86d72d723ea4950856915b60784357911915a915a61748c391a662d243d9895b08163e7c11f89b70dae5ae47d48945140e568c0868555211a224c181838723f618342b48fa70d0e33b22b4c40b12b630e45a489b70dae5ae48fd82e90b76278c32d95a301c234cc8c5860d0f663e7c11f92a1021a1554846843f128a0f0418183870eee15a485c8a3b119621dc2f885f90cfe567409486af12ea235402a984290ef21dc2f3833f1d7115a632d85bb087e0f041748303108e1eac77986730ad23f542f34569870e17e42b451fb85d230e46998b490f66256c2058f9f047e26dc36b96b92542568c21f8945078247eca10884710921eac3d78801250e17ac7eac0691fa947ee36b894505d20c0c1c3931b2db647eaa10c77717f630e4699910d90f6413a7d4c43f128a30e41e082e90b8e48ac88692351f520784950c6cb28413ea64a28c39078221ec98d8af503ca4a824dbcc391a66256c20595a3021a2d242aa87b305d242344a283c110f60d045eb831111ba06cc4f987c30efe5ae481289b70b8e172c0f08fa921f126de61c8b4905d2256c205908d1a661554ad1810d128a0d0446e89f30f862f5c7cf8787123a06440e28209005226dc32bcc391a66256c20595a3021a2d242aa82e9278e25d434386150cad5b96933877706ee0b842fc85f531955b6e35791198c2a25d2278c6df223111f63a884f088f711ec23e56d98c8e26a2b6bcae32b2e2caab6acf3f28495b3624a9648ad770eec4d453bb892e4eeab55cc9d00815aa63a38a74ad4b0d4453a569fa3b657dc80c863280df1d54037569d860e5ee25bec0fd16f95a363b0806ead0707a419c568198724cbab27c6c52c9e615ab3ad0a70cfe18b293bc66124ed2e2e42782e517153ede7db89b2a7b3476c09293d90a7a5922b39c0fd0ce630a2060c111022a0302b2ec97f0bd1596e00686d31b6d596614881250061593e0e681d700625b1c614425190061eac128953493b35f6c3fb841313b14bce3df92f32f5d591e940803f250d59065b788529ad335a4a5f4199833222ea813c4b7249901e61a490c11a660f2c1738c9900f2289c0da81bb1346251c485932d0d72623a4c2c985204d58fe18d81e0ac7b3fcc4eb517f92fe179a86ac179275d42ae0a5800896d70bdc561825f16d64faa6dbc7ab0f5e162429f4ce99b6e0782069c5fb1f364b6a066c7750b564354066802f0ac262d2066d0d5019a42ac2fd877510f216aca0686a101a605dc0be8f7f23c201042428ce9193e131a86ac5ab0bf61dd443c90ab22fe034c35540cda15617ec3ba88790b56466442490d50bd203348bf50d5a33221243ba94ed215617ec43c85ab21aa478406694caac0700fc01d8684a1ab45bc01f858d29bd42ae2d587750bf600748f0851f090a580c85584c729da4352855c7750bf653648559894ac6f00fcafe4ddb807e00ec33f8ddaac67215c5d38b3711c558be2c58ba6ac5750941944b99909e1b3c366942517313b161b68ec4ac0f) (ReplayFast.packedGroup 6 0x453c139908d162e0e5c20f861501d501ae4a282e907820c5461c8883022e4e3c2aa8e450a1625d40ce835f00d62c4c8d097cc833b0ba461c938f2d721dfc4a283c1062a39142858303033a59c45894919a46a01f20cecc390782220c08b938f0aaa256c174914f229a22fc46e890911e224d482296d30c82067243bc6871f4d12063629856833b30e499783c111064e3c4ad82e90b9601c44ba80eb026a3e7cad18877033909be61c83c11106191c9c7855512b60ba4240826e901b446c7cf426f89e225d20cacc3907824e3c441864713f1039e0ca8085128a30e41e082e9271e220c3d9855501ce09bc3bf87bd2d7226e44068bd706223b5c6cd802913ea287473982e912322b542e58071219625d2739c7bd0aaa3c4448c85cb15a928760ca8c39271e1ecc073826f0efe5ae44dc8a1d101b0c0c19f8f8b05c21db46278835101a01042179258943b30e49c785c70f7a0f0444185550d0e25145eb8ed71f4e27e66cd89198aaa256c1e082e9123212044ba49b98a162bba288d47321f5039e61c938f0f6602142858511137227e4b5c8b210f7a142c4ad894507820ba49de840703663e7cad19025048e039a4fcc5111ce630e49c787b30ffe27e24dcc5111ce630e41e08883271e15544ad894505d20d644ba8ed721de4a7494f8787295914467398c390782220c9c785550f6602144ad82e9155e25d43568e9712322adc3d5823f137214441c849b985d20f044ad819518724e3c3d98e730a162ae474b88830aaa0214557897512322adc4dc887b253219d433b934b250e37ac50e49198d7e1ef448c4e978ffe201455b8a03156939ce5568c390782220c9c78555032a1a1c042850b12b625141748e9727260d646a383111dae09f42e58e729d2f171c0ca86870a162bbc61c83c111064e3c2aa895b128a0d646a38ed704fa39ce7d3848111b139866cc880b2836442257bcad90c822bda6e6caeb180b1abc57446998d3254fa533c80d21f6299a073c9e512b62bf458d8fed01ca039c7df8c050f7614925c4c833106a1ccc39885a30b5625ac9b140a9915e02a4a144afb91563aec45449f992b60ba44ba84070d5a423c7cf426f832a0214285895b128a30e41e082e904de27e459096b915f62c445c48d61110a2f5c53786450c8e070446c84811ce61d84ac9925093f3065404288930a16257c4ad894507820ba418187ff137214846e6922711565594ab989f91092196c33a968905b20cfc94386992bca0c442f1837502c6584cb1389750c3a1abc6fac64115b13736202842d1f3e43ec11f92c7115127e63ff95652ae644fca39426f8a1625141e0830304de06cc72289f9171135b6362963a97130d1c590426f832a09bc217842d008243ec054cc4f0b4602a259bc4850b2109be0ca826f1b3222bc533c80b0082299c514870494cf05e497e426f832a224c4a283c105d219d487d880d2d120b6434c869d08e20cfc188806914ce1c242f686ad04dd299e042895b07820ba494389b915d9281625e93fb0bd527e636287ff0f56271c4dbc76d25ad170e2c392870e1111f63b682e10e163c7441e84bf097a16b20cac5c3010a142c4a28c39078221ec174938f11061ecc7938e611f02065457a8ee308fa366c477834717ae0c440d9902515f2280c03485c70b5e26cc02584bd0bce01f4058860a88fb30e4042819515ea3b8c28583c111063e042e18e6110f63c9c57d847d068e1b1461c83c111064e3c2aa87b312b625141748bd706222e2413e804b097e12dc46a8db71206281223ec5c3010a30e41e08883032a2bd4771850b1f024e3c2aa894505d225d41a390ef253d0656042850b18720f044418f810b86398443d8f27068e0f0461c8c011106191c2e3938f0aaa1ecc4ad894505d22f5c18881b304fa237446c893511de12044ba86ad09e206545c48705092e12f439e8ac510c2285c4c48919208a5b4c009847d1f7d24664ad8fed0f0e26da240c6151ffa0644ade447d890211f22e1c0850dae30e4285891915fa2bd49c796b90ffe0f044418ecb0f66256c17489b913f210147cf823f0f56211c2e14a1dabe626ca4fcc085115622bc4248587250e0d1c4d949b98f5a1ea411f88471b9a0e424dbcfbf072d246604286d70a16251461c83c105d24e3c441914f18025ae42aa8f810c8e1ffc6b088d914d224644db8ab0923325141e082e906b224646a349b78f66251496b873d068e49f448cd29d251113c613e94dd09e1170e48c88a880c7170c0318c39078226dc580923515c526de2e18c3910f608b475c4919915610140a98f9f0cfe08fc2c387ac8b8702140318af28a17018c2e1850a8ad312fcc37450b987237a40318af3045a4432151cecd166d09be0b1897480c715a455680630a1653b42f8895b128a0f04174926729aa23f45eb8311036601a4833826f143a24c457b89191cfe106c1518f9e926317c4a6c88490bcd24667f58fed161e491458c42a3928a17c493394d511fa0c440238109036a06cc61c90631176191449888850f661eec88d82a3054e0cd44a98a35113e18644ba86ad1ada2ba2137c94507820ba447e831117ae256c61c8a3d14da299c73f841b00d63fac7cf826f03223efc4598645123222143df81c491fb0c0cb0e902a80c72b9c285856912b630e41e0887b05d23b8c9c788830f66155403186d7136e06cc13e8e55248a))) (q (q (ReplayFast.packedGroup 6 0xe441cc810b20b11846308957e9f530d447d445118302144493a4fff9aa2217a3e7c3ef0f9d3f560a986848c2352fc42880910c213ed60c0958e9f53020c5324cd3a97e334a7cfd09b1f3703b40934d599ab248d27c8c7070e16213c36486c7193e021c1964f8f83b20da4170876d259608f411a8f112a4e292cc12801f018e23aa788c3690eda0764170823d25962f1c1f687db177e1c2c36394ff09765e0c00f4ed983664efa76bc8791db220ea765c6c50f8e627c41985a3250e1ea275dc63b1d56220c30e861f04fe1524085929e99d307842f88ce8974307840c485f10b5650345d0812113e242b275cc6c90d8e597274bc2f12a650e3630f838d1135342e3af8d0b056630fa739d1db2d8e5922730c25f04ae03e407785330061368604c8afc9b233c9c8948af115a60b9c8dc8ae89ac32a5c5a58a330a162bc2075c09d01d534e63838485177934c63b286cb101e215c398962f2c6533ce3298f8e994f434c00c4c8990b22ff2634c46f107605e4bad4c539422283c61c8c09110234e444c448f909a123a608c7790b56396487d921510165f2a5fed5cd1cba202c6c84ad5a7f641924fcc2e113f1292e3b981d9064e213c67994be943b012c60e49f986ea4f42450c8a11cc1027e04f96ee93eb003c01849f3909217cca65808f29a126e6508987a936b1d2c4324919901a5c0a478c5a928e6233687d86a690ef1db4649480da72a072c6f547cf9822222a3e2c4af0bc51e1e3e392a08caf40743e787032d3615647074611895e17a22e5c66715c91716aac85c48ad71b1446644f180960d746c6447d8ad61a4220fc36b30150f061b48cac86bf0d7c323864511b90d7e441887f079e1efc46e43158bde09ce4248c6884df31a401841c5832a1c120cec9cb14421bac44081b3076e558a0cac1cd03ae4182075c37705c21ddc6128e63047a068464440e7adce327a035cbfd1b41012e073804b15e501562f7916c809701ac02a8c390782012c4418945060662047c893c7033a172a035cc390782142c0258883128a082403595f31dad01ae61c938f0782220c2aa806b04fa256c17488bf09e2242407540559872142c025938f0782220c2aa806b04fa256c1748ab908163e7cad18191021a237445f88d513e626d40ca89750c2a400c02a82090cad065613e86df0f0e1f0a025c1c5009601ac4ad8c3907824e3c441827d0aaa09cc20d8f9f032209bc10481bf253e1e1c0358c39271e0f04441855504fa235407382e9060606544ba81ed200621da137cc39271e0f04441855500d609f446c82e909e209bc02a897484e7142c4ad8945078221ec1748303070e0414328810d1dae2c241c9833f03021014b7041c5928a30e41e08883038a0d1c76b41c598724e3c1e088830aaa01ac13e895b05d222fc4848315278e082427880eb92ea09cc02a800103220e441cb841f01d501560358c39271e09f41e088830aaa237449a88d9123622fc484895b05d207146b296d300aa03ac019813510190c560358c39271e0f04441855504fa2354025895b05d20c0c3438181033a13c418a89751f16314c2028f9f2b46064430a90031f4d012e3088919278e0824025827318720f0443d88831e4e171c9e38209271e1554035827d12b625141748a4b15ea0d7c039913d1a8222fc46c89b9141e242448d8d650f89012e308850b12324f1c61c83c111064e3c3d9806b0366305c306968d00961b5c385849713ea11f49e3820918724e3c1e088830aaa01ac13e895b128a0ba456b8a4711e23b8c1af913d1a82366c45f8a0f123624243e2cc09038a474c3e2404b8c1a246461c83c10c22220c9c7806b182e5ae43bf804b2aa21b9c47889f58c96329c52648f1928a0f04523835f227a26e2025cc390c224e3cb5c877f0c1a24649e382090782220c2aa806b04fa256c4a282e90b8e0d1c1888ed7117e237427888f1126a25d4822804b137330e49c783c111061554035827d12b62514174835f00e622fc46e8fa7253e242449a8d4103725b4c50780eb1812474a48ccc390a1618449c783c11106155403580e705d229547c08b090c1a3b8c48c84f112ea01ac61c938f0782220c2aa827d117e2424285895b06060e1c73f805501d641649bf8d3092330c0c10481ec8c2326e4343894518720f04441819d068e172e76b831585d201ac61c83c111064e3c2aa84f112ea09f434389450622172c1398fa6833b01ac61c938f04fa0f04441855512b625141748d6108360d74ad183111dae4a7c4fa85cb033909ce0358c39271e09f41e088830aaa09bc308406f80de5a349ee8b1280fb060403e419d8c2a3e9a03ec5a31e3a20ec78f910880d7251417483c1062a39144ad8c39271e220c2aa811700d61b5c03e819d117e4a7c48488f104e60d7c4ba878707220e5c09a8047123203aa139cc390782220c9c78555128a0ba418a806b0dae045c0ce929f00fa039c285895b04e62ca24facc39271e256c174827392ea106c3c38f9e833b25141e08e45068e30e428582e912b64234073841b165101f64a282e907820c5461c8883022e4e3c722895b0b96012c0ce8273211a0e5c09a861501d6241c477807c833b012c2e581170aaa22fc478807c80d7251417483c1062a30e444181171c8a01ac2e5804b033a01f61a2807c833b30e41e08883271e1554073895b05d223b44788903117e) (ReplayFast.packedGroup 6 0x17d40e8418590ae07840e685f5030a07440e6818510ae07842fa8a09005e21242f185e72a2e12bcb948059259a094c0e78e9c830b215c0f081cd0bea282442a8849030a3adc90181ed152e099431485e284cb1dd442b81e10bea21544258847007e1684a9e82052eba45841328515095e55f41299403288109962d084d50b1a55f441b8293288106160e6877510ae07842fa8a09005600bc42a884b04ca0b7c933801d03da2a5ca5d8b7d030a0b4402085a1213220ea132c85703c207346eb95a52d7217d442a8af304ca28846048aeb155a104439b889884cb212c4248881076e5a8486685e683a30db490041cd939207343ee89c9108e0fe40e689c9108e615c145802f0df661ba0e6c1d11392215c0f088551092211c132985705221beca8b84bf096e00c439c96c701ee03c42f381cd10da0ad46c4843d1e0109964e481d10902215c0f0809910921ecc21b9517097e12dc38092fb006221b42fc96c701ee0994314ce4b2ce9099642a8af3152e106c6d380e110ae212c423803f21b2099478081b115e23d2c0f390732f36355a21bc7b313920744240885703c2026442a8af31096212442391ed0bc601a4434886d0bf21c1c5ed90a10cb63d04319918b0082156c2a08153028e59640068e5308da2a5c57895f51e965a8451d93a1119610da240c85703c2212424086290c66545c2ad96b68c53215c0f08849108e4bec434886d259618a4a3c91ed16d20164b3a8f590c5918a642584bf0e024b22240c85703c2211cc2b81d305221beca8b84b72d8e3132148c849108e4cf438141d19392215c0f0884b1092211c3e3848103a20ff492496750a6a00c4148809303a639ccb6384ad18510a4642b81e1139221243e3884703a24924b3a853507fa1204314803110aa0774b26935d01ee51dc39041d193921f1c24088551096075c0ed828503a20a445af96612c9927264248c9b13922004b3a8c9b13923bcc42588490f4a33ac07e8b81076933ae64d89c921b62004675802f0b5a1f3442b81e110922a5c2f18855109621a4436883d05ba0a2c146832703d933ae64d89c91de61fa404c885703c22154579884b2d6214d486d87a5219600c4a3c91491ac229fa4e4cc9b10ae0784424884719d62724b3a862d0f524cac85e8f5e9393211c64d89c92a6a215c0f0885515e633ac54b841b0132212478290db2196178ca3c808f10d207b45ed88330502196c3d98af12c96512a4e4c8470f9a27243d58f052c6133ae42b81e1109621244238bc12a6a03dc3198b83024a432a64dc09910ae078442a8af310922bac5768ae915e22b045cd874119d6196cb2f89d714665d0444c8c9b10d533ae42b8aeb15d22b043a0809915e25ae442a8b9b15da556c0f08af3109621244a68ea303e228cc6048a6518722794b2f8c9b033a35942af8f41076e5a8411f943299371ddc93395b906ee0b842bd8c9b003e33aa866d0a117050a06140926706ee0b8440185f51935432e42491ed0bce17d486d50bd801a4a32314c84b1092593c0eb81cd095a18a4018909b2c9120964238703097e12dc2e287050be2215442b884b10920fc461094d10bce452409088249843215442b884b05220a2c44883ad084e20722e2c849108e36dc3d58ef30b8a3494610414390ae050c779508faa26551a833c769193e313274ec8551096211ca1995c51d39418e0f292030199415e3ba836d10aa2bcc42588471d0a62b466d8bc70062226cb3c812120853fc65798da71a3e2a5c7f88a5b14be142cc484ff19fe22a1c55a921b1c093fc60f88d56904b160c34286a4828717fc0108099045a1fa40bb8ff1104a0cfc0a186a48ce329fc5328aad0ce22bc281dca7b159e29843388aa886ab2a146bc8ab314d60d5458a4cbd950e29b465e8b1c8287216c2ff8021028605dc579884b0cb6054c0a8814d01ae3b0c68f9579113d20960bb85ff01ba209443c4ff182ee17fc1b9985901ba209641281510d511cee1ec873a9f5340ec43f4eada6ae3fc45354d07ad7237825c6d30d162a2b846b890010dd92d165d48b01907256bc1714af5a69251a23e7c8e3076a18460a6943c8bd359bc58f45118f62161ca2f44a99a6a3002028c95b05de2d2c7a2841b1fae471c8fa85791f4600e4028804d126a25d473f839904e2415a1f7c1a72f061b1c0ef422781061f3c7d4822707de020c1b584a910c611ec2888405085a10bc0208a9710c6283c5a98f8503ce5254b1045118162021428883b7143237c45088f2708da11ac0ab817505b2010440588af0cb62bc43488ad71d622bd223dc08506d60f6417b8c33085611ec780817500160024bc183288a23284461c8f272cd512a61b5851088f70f6475643ef812217dc3088bc7097217b2113c227168a3ed47d4808306d602c42728af31a1e5c5c4318a1118722b4c1f782ef08f60edc1ec8883154911ee4318a11182e2e341f7cae710c6283c6048b53238e47d450c8df1142240d447088e5168225dc47a8a6515e24e8c1f785b51a0e0294b4143ef982e17448dc847b0aa612a2113cfb51f5202c42f4822707de2c0444696d718390fbe058843f111a3e2479388631422283c50c8c65181237c444d842315e20fbc56b959715e90fbe99a8beb2431089e1db83ef1e4e089c43145e98bee02443088bc70972148c2f450618bee1842829c00d28c941169af91f4a057)) (q (ReplayFast.packedGroup 6 0x2a5a18cc0cd028609040ca885715d62bc45608a650e92215457981850b96215c575802104ca2b94532866906310d860668185016a44a49228f3115d24d7c68a431983e22b045248013069e061457280cd06da10fc05a885515e60c643f487f717360d84513892707f3084c10a83eb84ea5d821b0c18515ca190456091291096211c43f88830f660edc3d48c972c3e0d56c4f8ae88633190406680b510aa2bcc42582b5144e28d4441889916960edc2028a972cf260f45a642b583e2004c1a789a3124e36d410982151d4a09d491d4291822201d41b04265ab160332120c0cd24ce03340a1885710d217fc00f836d05c2309411e81a1304a081c78a914a832b02d4569414386da49a2066c185016a44a442a8af3028609cc0ca8aab0822026457081cd019a29f20cac18510ba06546d0885515e606147c38aaf04e6050c05a912915fe07340668a80839b0d048498953190d065642a8af310d60652066c5fb0eea0994066419581322bc40a185fb10aa215c32081950fd21dd42d590631dad06565798cc70f66418ca11414390ae2bac0ca8a65158202d40c29129028606545698f330e922b945248aad002623ec04c8af10c82073457486af094615bc92792f311a907360c28ae501322bc4320885515e62ab420880b52252211c3b48cdb11321fa47658b9a832b08240a18185016a44a442a8af31096211c5728ad314922ab45608411032a2ba4c538a7f00ee07443f18fdf04822a5a0cacae5155a2b4c89484a30d5e1d0404c8af10c82319c97a85d125e6345472187c113460bc451393312d81050e0f285ff016a215c0a1837310f22bac04c8af1155a2154579818514ca07c43b4873d225206543fb87f515ca2b4c5608ae90c821abc2b792f3039a3234266829129ea28d451989cf302d0a464728b411d2e2d844858a27266107364eb89db187228dc99894f516c50656532933f15d1050e0c280b52252215457988570132050cb7f8af10292071435781951552319c53d4195832a29fa0e2caf706a9065617391290d5e28044e58ad318ce535c5e84149997a2c3a0a1c099004217fc05a8857108e1da443c833f02862ef45df92450e0a05240ca8af0829305f404c85ff016a061442a884b0292035ca0a86a52a7a3f520a4c00d10963c3c01d8ee50291065653f8a9700c62544b1141438bfe1da443c833f013202d442589c702861ecc3ed81952cb201a475a83b31b4e165457841438ed202d4423870302860a2cc5a81dd0b52003426041958bfe008464f87dd02fa077406b80af02a21a920a1c7691926271c2ff8879067e026405a885510ae211c381883509821fa40a1800d03ba30847f88af0816b212442385f1016a1da40ca80e713e61c0c69284b722fd065614881cd016a1da4b05833f1bae02642f8818510aa212c4248847003e62540e28c9f0bce065409281210d561a942d1882f0d0a08dc77b81e7152e347c8708af112a2142c53f4291839a29fc42a80b51bae09cc2f8926701322bc415a8a650ed2582c19f8af305ce2ddc4a889550a16276c54b829106310ad642a8af3016a375c13985f124ce106c54b8291056a277c18ccac105a32994c348aec856b24ac05a8dd7158217c4933840529aa09cc05a87692c160cfc4238a4914ca004c0f88749042608540d982c5126249fc5df4291839a02d43b481851d961f1c92289c7104909ce42b8aea839b02d42f88849108e4fb483340b590ae2bac05a82910be209cc8d28775158202d4148884b04e60db40e6832703660ad40f8931d15d22924009834f1916125caa341cd8be221249f6818510aa2f1c1f5912b08ba07340bc84650c4e1a1215ac0b514ca0a463bb83712c1509ce5328ae910ae033405a85f110924fb442a8af3155a4cfc9fb87e9211d034e3ba85ab23c23a2c2c680d284a3026442a8af315d22bc453f8a49068a0944556841103a238c41e580b3260109461a286af10aa2bcc21f92672bd6299205ac8550be22bcc42b88490bc6179c24b806904a22bac5748aad14fe53549338a4914ca07c40df8743016a2fca128c09903a32bc467c8a7e839b21249878030831307c444b8a3512a636d438c8ea50e3a21045608a49069e355c4898715084202844e9418590ae078442a884b1092211c0c28189304217c40e695172e5203f40e887b325f60a541498289075a09445ec92e3236a0164a9881b084a3608424b8af306320af4a20957d2bee12bc9ed865b2dfe109c71541d190ae07840c29821039a545c24b85f1031233a442a8af3109257fc8da81d10632033486d96ff0c5a196c9e29295146a5ae477841d1823a212497194d11a4a01620e6c18510ae07842f89821108e07343e38bd925c612fc92281c529e2271c2e241cd90ae07842f881cd03ca1ddcb058ba106e2282a0e6c85703c217c4c1081cd1bda418c0a19512839b215c0f0982110925b748b785f1108e00748f08a0b21b64fb4b588ef31ec1061642b81e11096212442381cd0bea061413981d10522178c2f384af012650940188eed04aa073c128955c8523215c0f081cd0bea07443bd826586e221e2129caad069629220e8c09910ae07840e681d114fe2bc4556885515e617d4424907d19f1074642b81e1039a17d41398855109621240e8825303da2a5ca5d85e7170642843ba857a84a7215c0f082810309074642b81e1039a) (q (ReplayFast.packedGroup 6 0x33c215acaef25822fdc15a8a8f25ca2af215ad2c1112e5d2c44d8b3310c63c5c50883cb1872235c55840d181fa30a40c284292b8601bc00680fd0b76051c853969f0a6217ac2f1831929765634015828326aa0344234423fa942385a0c2c06f0b763bd2037c0fd00de30a2067c1d1155901be0378b6f0b76054c0a882d1214d01be5b780fd0b765df40a983b51e5e06bc037818510a501be2dd8b6f007a5df40a990a70a8200b407e83b51e5e068c0d781a9047e545c77b865b010a17ac2f18853019e1fa415a8dbb0bee137442d806f0e690ad604283b7050203f4ae18c5101222bc4b5c8881144e28846328c0917722ca4b16889a819f02142dd80fd2a2e17ac8538521076e054c32d828106aa033cae18c5101222bc487f819fad723c5a067c0850b7603f4a8b85e30bd601a48538521076e196c1408dbb01a217dc067885b033e01bc11c419f833e0d547568e23056a2a3a1aacb29164242bc747889680df196c3b0873d0b7603f4a8b85eb00d20edc140819f06aa0f7cac2806f144e0d8442f8a0f086e5c2458a44379aca1ac454682e71f6d0d865938d65162501be39e8c6500de43aa1aac19f0e7a02141aa8a8b166628bc54743558b7617ac034808500de28d415a889b2c5258b215acb29162e29d40df8d7e80df1cf44a38c65062e219c037428181fa00f42dd8281056a2dbc1aa83b5108e30a4853815105a21504797855b0346615a168c0fd075e458429a872127b200c215ac2b50f8e0ff215ac4b70d8e0034168828101fa00ec72982f7056a0c6461442b5b0a254b415a4319801a00ec2dd8263214e17ac8d78531257a0494a5d840285a303f401d85bb030a62e41688c29214e054c18c85eb06aa14c429e803104c604948d74355b172493479743198b7612dc926951685a3061407e85bb05a212dc5b7924d2ba24582168c5bb030a62e407e828122c2213c17b98510ee20ad6bab8709052a18fa140c0fd04e7054c614426590fe43dc128c7bd0f762352120c6250c423ff431e88d8833f3e2cbbb8a70832b074c8a24189909632ec0ec8c9f222a1a9a05ac0b510aa02640c481851f122bcc8278aad197e28e46f8909d01322bc442a818503122ab405a904f1f122bcc65f8a33187234cc53f88492a9602645788855030a062455680b5209e3e245798cbf146630e46998a7f06e628d444183b726fa01a40614189832a0624058809915e202d40c2904f15ca480c12095fb033e29fa120ceb115a5067e0ca81890162215c575884920e215ec933876914ca3fcc574419583120de404c8af110aa2bcc05a8185209e215c5758ae51f1221244238a331e8a226c7518897152e101457687e9240606541db94bb07ba220c3e58f61144214847828559126e20cc30e88690bc644a20cac84b108e3a0c12b952b075e11b478081751ec242c4018418990aa2bcc05a81851f12065453f836d031228cc7a2889b152e10141ec8e8918b9062661c819514fe0db404c8af110aa02d40c2904f1f12215c0cf81890bea44a456990571b9a36920c4c19f032a29fc1b6809915e2215457980b5030a413c42b8aeb1f12212c4238ac10c0a379c8338ae910fe220c3a087b32d720edc140832714ca5f047138188833f065453f836d01322bc442a8af3016a0614827885715d63e24425884724ce480443c8a650e7a1da40f88189129a1fa443f88830f660edc97787aa832b292404c8af1016a2b9c0c2904f10ae2bac5728303068a06540cf8c17187245dc6df8ad31bae17d4128419f90aa2bcc0c28ae5016a2b9c04c8af10d822a5c42b8aeb1f1228cc44d8ea3112e101457687e9308e54ac1038775033e499c61282e10a2620ea0cfc85715d62154579818501322bc405a8ae71f1228cc44b8ae50d822a5c3f4889b080a212c4238ea315da3a0c1738303209e10fc53289c7248a2ba40df8c9907a215d20cac85515e6061457280b515ce026457886c1152e29241a282e70606413c42b8aeb1f1221244238ac1032a3a8c44b8aed0fd2611c5e0819f24ce0774532924500261d246e68ae90d1a06fc6228ad31b8e24920cfc85515e6061457280b515ce026457886c1152e3e2442b8aeb209e29245608195112e1fa444d84051096211c7518aed1d0608fc5e098471db64cd465288e5068a0b9c18188690c0a0a046e981dd14ca0b1492281f100261d2410a8dcd15d224944ba81bf033e3ff20cac34505ce28d45198a3912a630e46f889131b7e220c95784211dba07d46ab4143917a2422066cebf15b502d604c8185028609cc1208195019a2bc453f82e715821d24672827304820334104802104ca02d40ca8a4903e208240c2912910aa2bcc03b8ac126f624a42e981b3133e49145e982d081a707c489485cb15ca2b0453f8a490c8219a41738077002623e42e980a1202a267a066c0cd2406090410480cd10ae00742fd87750b5649a48f080d313e2162c23386a8848302d4569818515ca0334120900714c909060a18a7f0286033405a885715e229941bb809d1f961dc423f801f1492616c03b81b3246630649ce41438632215405a80cd028609040108265032a0614894885715ca2bac5608a4915e22994320834f00261d240f882b517360d840d98213124a273460b85d11f42125c1aa42b58e9219040668185016a44a442a8af3056a26bc51a861f113e0384202841b169a) (ReplayFast.packedGroup 6 0x2e8605a8c410eae2fec0ff4b819466257c51a89a30c86174c084861e96e753d499a8b408faf31e43eb4b6d8d5e58f46bb4b5d816a31b24ddc0850d96203c399873109b2135ca2f894b856e304a461c22d100a4a4c43487d08cf300ec2198e5285f30be4991450b8a16040c044867911263e24126905b000e2a5cac8868d816a31040f6467995e602d4044865b1701142e0818aed011202d432d850b06da479c7318ce3274e2994b7f8aeb0cf22e0457946798cb6224c57487eb1c665cb47c4450b8a1619e45748a7f011202d432d8f8923222a5c081887b252637cc4a58aea8a1729fc04480b50cb619e47c49191152e142c4eb895105d24e040818aed104a2fb4532929315d623f435b81f116ee101445787e90af61c6233cc089016a37cc04285bb011202d432d81ed152e19e47498fbd2bee2f6a05fce93016a1b0c3ab80be8cf30214579865b02062bb42dd8a6503da2a5c57587eb03e219e457480b53172230c4808b6f096e1da47f246798d6e597c3a191668207022432d916915e6040c32d808922d23e24126905b152e0c6c27fc1ed060302d46f941038206224c7c480890b7613fc36580b5000e37cc8f3875d1c720c0434684dc89ff2a5c4498f89011202d432d80c917d22dca081c8931f1202d432d905b23ce040a038c07116b9022605a865b174202245768cc31f1213fc54b905b10e217d408144ff81122bb432d8cc31f122bcc5568387081613fc17787e90ffa5bc40f08a330b7619e227fcaad0cb602245768cc315e6102c5d080b505de13fc5328e6314fe0d042858b6d12a225bc5198aeb1fae399c8fa8c5f03ea23945738cf911ea4dcc83644ff8cb602245768cc3155a0eec5798ba1016a0d245b68aeb137639a4162895109fe20d25b6c3870d9644cc51881e7077a3f84950895109ff1ecc9fc40898cb613fc7c48b83152e0bbc55683bb16da2b940448a6506924a4c57586b71cd225444ad83930c322f825c1c0b517052db62028fb089ff02245328ba1155a02d40428af3082213fc53f8871000e2bac92b8a351b6a078471985f50e922b0227fcaad010a2bcc208808914ca2e8405a8303243613fc92b8aeb10e6576c1be48c38d8e55f4614471f91c2094227fc0851799022655688c3010a2bcc5b68a97081602d4731877f1742022412695910d862fc46ef8dd117a6181444c87e91a0613fc8254089918602145568af316da2a5c20580b51cc61dfc5d0871f1c9e21cc5e9889924ae1fa40448aeb2262340c3618f9520952db6461808515e602d4731877f17422ab432d905b0b7601bc38f8e4f08222ef401f8bd31132495c0448aeb16da62e42e095e097a72ab42088a7f2bba29225decaad0822007c3bf804105ae62745d993cf2cd208dc4a181b3277e29fa461c0b50cb63e244618b83152d230e57280b517422ab42038873067e0dec57388c314912e865d08af31f1202d432d875d0eea1ddc3b480c903c22ba408193f697432b9c556865b010a2b9431d8ba1152e1d743bb876919862bac53297112bcd2e8605a865b170722b445484331016522a081c06f0b764d748548ef30f9a095cc0481030f5a598478298969037206c7c44b81915a22a4405942896fb10bc6af4b3586d6518a594c4bd1c16213475c49a786ba06fc4d39138964321342f34aff8ef2169c28f4af7840e5f0c40187aa8fcb13643f24aaf87960c5c8aa80690dda125c2f64a81879a4d4478b4a378ebe201468594de945f54acab94611845a02d461991910c22264a505d68726e526ae0df82e706860c3c4d589450f8215d2504c8390b4616a486a804093e30bdc19483272f820c847bb983d023a0024005978292631ddc49849c98be225ee05a9264926302d41bd94c0924f0f3c5b048fba8ce226247cc9c72ef521e6159989c8bb723e428741ab8eae3b145f886c3016a310495688791fba08040d58fe30bb6558247cc2a324c121e605a86c30eae3c8a221c8c1088521b628d8b6e90d70bdc8ea4869807e00ec33f48679c061a0242ed59f15d9035e0bb941d01ad215e3618f2b0e0921561a78b76904b0ddc994480d805225ea3fac15328091f8e25e917d20c91f865cd8aea8fa32e9c6e5858129bd1dc617b8bb7259a49e238ac5f906e61c5239ccdeb0bd51cde36287d08e2b024496f94c91bd51bee01f803b21851aa6a0e96488d1b00fc42981ab236518fe25b8b6e8c7b02441b7949129cd18a63668cb28c2f214440645fb81220dbc0ec8fd28b9762d4c378fd90b59144e42485131bd50d5625f83548b8b02d42cac5f129b115ee560874915d5156e99d8db92381145636180b525aa201430b8d030afe412a289c1fb1e51124e0158d1305162efa1f5cebd07d512060498e1b2eca00c2234c84d166a37aa232c08f024d11762fb85ec886f52fc5e543df94f64e3c54943618d8e1b24bc143558fb61c2a0ddc1bb07a249f2168c1cb07810ad696691ce85031cf42498eac84e704647d341859aea1162068cc27161d01be01d80fd00de00340c280d105ee09cc72940d1830a01bc00680fd0b7603448538c292d3e14c418c92bd0fc2223a068c18500de003407e85bb01a25a7c2f140d1aada03442dd85f9214e0614037803d0b76392c2f5831900564d52068c185010a59cc14080d101fa04a415a865b18510ad657782d12d720ad2168ca8d23562aec595889b1816))))) (q (q (q (ReplayFast.packedGroup 6 0x417a0d3d1d914fd042e3ae80650086171c3028e40820f332c361875701d2010c2e380b5020e2fc4286880517d9041e074806500860df496a40e980ca171c021808515ca03a44128ccb155a29fc6478a4881d313cc0218d3100ca142c0428ae50b622b9c3258c43155a5fdcaf38a271456268c4a38df10ba617446de8a3f2ee24efa032cc232072010c3ae8ce306f2230a029c5b1144e288451589a3126e37c42e9861f1b7a4a5c023807a8087171c573804315ca416c54b81e115e6192c05a831b03da37cc0448b468087019451c8df1146a268c51985b100a62b9c32585d10ed2192c5798c3910fe197c2d8895f0c3a1524441827f0c3e042c3d986d7092e235475d8e550e06240c3c281a70d8e242c021838f01d24c5cacb406595ce2bcc32f85b10c1a014c2e3864b016a019408385d1092e627c9e293a717b20de46e28ea31bed041e573805300ca16c432581070f66381c7e3410795e6197c99a8897113616c43258eab222628842b989370c3e04d45a089051e8a174c055c047021203a2032caf30cbe16c4325899f134624dc513887f110609fc30f810b0c3a152444d8897266a04d42b98b6280a7014c032810715ca0ac45738af30cbe16c421f864b015628d451989a31872257c43f95e71106187430f85490efe042c13f929f16f22b2446e86af12ca242c7d582e707a902ae5738af30cbe16c4325889b112e3d1420287e9152e02ac4cf89a3126e289c30e861f10fe119caf340ab95e62b9c32f8f45152e225c3f4889b080a16c43258301015626bc513861d0c3e21fc233c8830a4203843d983b71bc902ae573864b15e6197c44b83010efe3b6c99a85b101562b1c587932d272e17445a08499131e265c295861d222624543e18a2b04fe220a055cedb0cbe4cd42d88b7915921abc9cb80aa86032e945bc955e85632b9c579810715ca197c2d8806500a6192c3868bd30562289c5108c09126e187429083012d723b6c7a28dd911364cd49fa85730f162394293890a86031d7405a86cb06021ff471c91330f521f2c7ca906b04022edcb2642b18eba02d443f95e70f660c043fe913310660ac4782820103521eb2083c5c720b62a5c032963f09fd01965738af30b8e014c0838ae520b6347c03280891135041e0328af30c9616c432f95f1020e2de44cf8c17134624dc4e08a270c3e1a4443f8883025609fc7d74107a6762aa2032c64b146630e4083806515c9041e2e3888303c2416c18d96a080cb192c5798a331872579c3bf888310fe09fc4af85b10cbe187430f854902164a7c3258a351346017e5bc8ac080a72b9c579864b0b8e1d8c0f08ae50cbe017c9e6805f00ca2b9c3b18af30b8e0784572865f0b6213943258a9708ce289c5108a2b181224dc6f8889711364cd4af8861d0c3e2e7c2b981350d5e2d04485890500a603a401281070fae1a4a233c05f00ca2b9c3bd876315e6171c0f08ae510f6192c91a83b708ce19c41b989f088cf171c3b181e115ca2b9c5799235076e019432595e700be197c5ed89ef14fe226cc2382f7080a14241d78257307a49e202fc0650b8e1d8c0f0867d15ce1dec3ba8af315ca197c32580b5087e2fa490181ed152e1a3444b889b0fd210146e982df05b2239c43f92350f660edc419805f0b4e16842338f090081239e32f93350b8e16c45138a2b134637c46e28ae9206a1abc76d80ab91ce239202fc87f2bce1ecc74f88330b4e1684018804101de05541d780ab00bd1a3632f85b10c9628d45198b81134630e42e98ae910fe48d49858c1280cb2b9c3b1877515e6171c0f08ae50cbe16c432580b500ca10fc5ae8be90d1a2f6454b8a4b146a28cc5c089a3187254442e9887f246a154c609d49d181701dcacb4a4b8cbe16c4325889711361fa42028dd305be0b6423384611d5e3a140188a4b0f663aaca058a2100d224dc6e7812694973f04419406595ce1dec3b1877515e6171c0f08ae50cbe192c5258bdb14fe01944f78f49112e226c9e282f70fd21014c4f87c70d8a15ac7418f7504ba0b8a4f7c64b146628e46f88aad0d22059cacb40658b8e2bcc0f08ae50cbe02d44f790c7016a3d2444d93c5308e0bdc202989f248a32dc258831f00ca0eba525caf310f6192c05a90c50ce1258e604893712c515d635783cb07a2297c1738343037e25d42ba47639816292c3b1877b0b8e02d418d920303da2a5c82d8c131c725ae49354c1389b2135c93587b32d72498c89987fd04021b2c0d4945e9817292c3b1877b15ce2bcc2e3864b016a1b0c5ae831b0a161a3454b905b2252336c44b87e917db1cc439984f91fc5292e3bd8ae715e621ec2e3864b063619c23bdcc1315ce2bcc2e38c0b20b62b9432f8bed14961dec43d864b05c2374c3f488971b2228ca609cbed016a60e45ed4c0b952e2fb457985c700c628cc2858f4497db171c5f681e1063629fa5f6c0b51be62b9405a983915ce2bcc3258bed0cbe28fc97f8a7897db2b9c5798ae51496171c18d8371155a16c43258aeb267628cc6028da494972b9c57985c7016a4f2c6f98bdb17c22fb45258ae497db07846658a7e949702d49e5864b0cbe4cec5198a39187237c491a8dbd076e28fc1b88a4a97c302d46f98aac97b72b9c5569205149112ee5258e0909762f1a4ddc0b51a6226ea5ecc0b5206d2f4e2e3831a979b18dc68a418b8242062a5decc4914c1) (ReplayFast.packedGroup 6 0x398cb7f85c703c22b943208ccd15e607145138a35246a0ffc13f8ae90f7e2b042519511134a262455684ef266253d42bb8b6283ff010c0318067012e02d473196ff0b8e07845728ccd10de07145139235076e2ba42d88ac11b9a4de20e2cae50c8216c404b85c71346174c2e88ae926121b743e0806d00ea242c178918e835f171c031804300ce078457286410b6202d46668e63012e08b457980fb020e1ecc2e68834820f19042d885c72606502c51389cf134617445749309093a1294251806d00ea2984c418ac881f75bfcb5c92f71c4234bc4e88b18813b1eaca09883880c7010c05a80fb035e03ec031809700860274083961d11fa296a083c10715ca19042d8809700c6010c07d809d038a289c4e789a3128e08140ff82251a76293a112c5b1177a06fc9ce8a4883ff19045428a7b147e296c35a81ff1f4108162d889a3139e242c6bc82e705e229ec51f8a5b0e9e2f440ffc1bd2475071603180fb087e025c021809d020e07141c38ae50c8216c41168af32bce4c0c91a87b304fe08140ff8225150a29ec51f8a5b0f7e004c14891de844b579c3bf932f044a0b9c4858a0111d2211451a89cb133e276c4ab91f505622ef20ffc6cb03fd0ac6b7f89e71ff235da112cd79253e154cc1642058086041c5729303246a09fc3d980630c82579c3bf85b101f6025c04e86ad03fe5c8cb7f89e7265e1abc35d8ac7149e29ac94f923b0aa6153c4c241ff816a1d743fe8b88838b2b9432085b1012e2a5c6d381c51bd2220c9818a8514f628fc52d83c507861efc25180130e9e2374c1691b912821b7c4929102838b369c54b8097008608b457980b5144e34844a9890b0fd23f8435681e70e264ffc4f34107812e018c2e38043045a2bcc34380b50c1a078482d875d19c62a5c6d3833f020e2bb40e28a27144234844a98c090fe21fcc92a8f44838b5ae40d3d38f14fd041e36587fd226638e451883bd27e22ec207dc0970b8e010c05a80fb034e041c57281e10d961d7467187fd1c720df48258457263253320d3c04314fe018c04b887b0b8e08b457985ff275630d40f096ff0292071457286af0b6219042ba88832076289c251830881f7018c021822d15e603ec2ff81a7150a29e49d58c35150e5e6c99f8a5a834f010c07d85ff00c65ae404b887b0b8e08b457993ab186a0784aad92f72dfe071457282e7178903ee03185c7016a041c57281e101f60df44a740d3816a3e92031c769016a010c439833f29b217fc2e3809700c62b940ff81a7045a2bcc53f8ac114ca2bac52482e703e215ec069892919da25320ffc043016a31047248106835f17fc6644063812e171c0f08063034f1b0c3ab80b503fd042e3618ba080c7010c2e3905b152e078404b822d15e6338c08587e900c62d2a085c6c30eae02d4a7b8fcf043634e2031ca3300c629fa083ca7f1492190403b80c3a1822ab204bc043016a466203cc203040a0af415f8f7880cb1484968405f803a4b0ca37404380be019402180b5316e01e4c498775003a3b1406182f71706397404b8ef702a64b341f088ab0f9e169cc5a87ff04c6158400693068187017c02180790eea3b14c4998b700ca2b9c0618a9681d3330c3ff80b526225224a4540c38c96030c51396e281873cccabb4097816a39745c18775291650f42d094de80f3010c02f85c7016a01e481e8769275901e6021805f316e021457280e9012e01e454b4097ad7216c404b407981d2010c02f80850b8e02d417b8b831cba01e43e788ab287a05347298e03206501e60218b8300be0bdc30898b7010a03a4b5c80652ab601e42e3850b15ca16c4573864b016a21ec4538f0d0b02041c0c68e0310a606bc0858b450fce460c2a290ab07660edc4428a271442273c4d180c3121624dc2e88ae914ca0bcc8448f6a821700ac1f090ab05f9041e0218b83016a229c786858100be0bdc07498b7010a2b9c083802f021601a4ab79693204220e2085c5c70c9621ec0618a272bcd041e0218b83016a229c786858102a6017c17b861101d25ae403c98b700ca0214573864b0b8e21ec5809183021601a408380c310a6289c36a888500160edc824410b83be017c17b80430c225ae42858ae70c9649e419583b706e622145568a2b1be236f4a404107810a171c43d806900b6030c0058a271c764122074c04300be62dc0428ae70c96171c05a887b19861ffc45581532916161c07487b30f9a3bb43e5810710ce3d7c6608770820f213c36986d12042021c8f48771244503a666185810b0e02d43ff88ab316e1ea43d686270da60a0ca2d8611160101e60328aea80bf01e407480650086021457285b115ce192c0838ae914fe373455682e71402480c4cf805e820f01e40328043010a2b942d88ae70c9629fc6e6984080f303a40328043010a2b942d88ae70c9602d436b8aeb14fe624c3b48dd1158256b45328079155903a653f8a4900ca010c0428ae50b622b9c32591771346289c5758d33155a03a447e91d9152e264c17391110d6e4f22074c043010a2b945248ae722ee192c4d18a271a662ab44128ae9008602145728a4915ce192c2d8806515d61abca0b4065808602145728ae70c96171c03280e9020e001c0858a7f155a5fdc6478ce71479042e3ae8007020e03a403285c70086021457285b1021626ec96a8edf067e2a5c6d39619044a069c5278a3f0d62)) (q (ReplayFast.packedGroup 6 0x5afc03d421d95c22b7c69f8aaa834f34fc53f41a18eb21b0c64a87c70341069643183fa8343068431384bd1c121d64361832f20ca17dc2fa95091a2206cc8e68c950f661f6464f81a5043a212c2a181a706320ebc1338af086330474502426784ce2bbc945868c834f150c3ac86c3192a1f6410e8859065e542442581a1193e069425e8e090c4e47343d9919f140a196c7a0909b0242098c2e08319152e2bc40d3850905c211ba0d3c5ed034d150e3ac86c3192a087442c884b193e44c40d08627097a382419790650bee47346888a052136135c65986932b76150c0a9919e8d274364a2886928bdb585c510421d8eb21b0c64a81a1193e189c10e84d72136281210ec1a10eb212f468886c3192a340c9488821043906960928a0483431d64361832f20ca17dca8484bd1a2244c42f681d3034606840d28cf52c9a1a4e2f590a12cb20eca31fc65b233e3e222f6c7590d86325464f832f097a464c7f245dd976620c221cc39d04c50cbe2ee884927f612f48e687591a2218fca72943f0fd210e44e38deb10a21b0c64a87b30fb2327c4e28cf51dfe17b42f790bf03da2a5c07783b3076a0edc2028af114460cba346c68d1f022a2c6488aa28bbb21249fd84bd239a1d64688863f29ca50fc3618c950bba12f464f8821011e445a346c8631e2e28441db8c39075a26c231fc4bd1bd6074c68842d586d20b52313c6c918d518163fe88368bff37ac2f185e709725aba2edcdeb2a89173600d8237230e07ec020857592fe035a1fec06f07fa2dbcabe83b5231640c2293c6c322b617ec87f450d85c211ac61592d7028a2eca280ccab21f513fe65792bb1b4d126631f8b8a86571914195448b90b220c2233c6cb10b2176a22bc01d0ede17d43f1440d816a1d74899894b1c721b2c8f3804517610ffe4e18a27146a2fac347887f1106420ca9b438f964e360c52b438d8bee2ca21bec4330862010440587c9071a2e5c2c3837d0f590e363e488470f560df61cd888a86f35e9c6b1433790fe220c998827f0aa64a7a195c9af144e4a1218dc1f5081a0cd204ac5a30b52452c5e38c2b028a05fc642809486133bb4779883322461404018852f0b210c066728ad285fb29545518adf15fa2a2c1a291d885ab0764a3d8707297e12c400f91a8859f0d84a7f42bd869a10445fb92a9197d0ac60258d8c8533212c57d429185be4eba142c76b097a17bc2d58ad5222d089650c8df1141e3024a03420585c260320ffc73f262a48b416a41e58eda0b8424592d6839b05946ea41c58c9e4afa0a4c22d15e6052455a80970be2073452f83430b8a2acc35789ab07a257aa0a4c0970be208b4579830310f607140f2897b0291079604b822d15e617c40d741cd812e17c418181e501a507162e28096835f104467c81cd00d216bc2f341078822165a04bc02b15a5019ea7a913511c1018e544807714a501166808d4a8087011419b402b80c6171c021822d15e602d403381e115ca16c4320802b274e1da404b8cdb07fe1fa476587e0812f018c021802b0ed202d443985c7012e520c9d394d9199a398c033822d0d5a213442786c50d8e041c0d781c503fe0814c5d9648840b60f40078c9f057a3cb4ab741ff808210ec6f7975d001e327c78e41c580760fc4a6f85a92a764b34a1980f91f220a14bb541af8086018c03380b500564e9c2e381e115ca19042d88a97155a312c513935f1215041e01586c5109e010c116806300ce02d43b485c7012e520c9d381e115ca19046668af300ba02b401d814f1ca62a5c55687e12e1d03ee12e97848057025c05a804300c633340e285c700ce07845728e63020e1ecc07d8871040a08942c9829910720b8c01590ac81f7010c1168af3012e018c03380b51cc633342e381e115ca041c3d981af0b6219040e280fb0da20ac40ff803f10060af441a853f2fc507160d785c700c6010c03381e115ca02d46668e63012e071436996b9020d07160d786ad00c602d463a85c70086019c0f08ae50c820db411685b11b4a28cc4278ccd1cc62bcc506806928161ecc0e28291144e077c6ac41af8b8e018c021806703c22b9432085b1016a3334731809710f608b457981af17d20db463a81070f665ae40e289af144e28d491a83b705223cd403482cf205a077c4cf832705ca37345004291805e0b7cac48291080a384c41c42cfb07a0edc1168af327d6063c54b817f071a11cc32d82ce8563010c116806300ce171c0f08ae50c8216c405a8ccd1cc6025c579887b1e6603ec08387b303fe0af41588a97155a60fc62542bd805e245a158c2f70b6202d47318af3259a50ccbe082572ade0b8c0348835205a1fa44cf8c0907fd06be0d78593040b018c0218067045a171c0f08ae5016a3334731809715e6041c0e28205146a0ffc3fb8aea835f06bc14c80630086019c11680b50b8e078457286410b623334731809715e603ec08387b301390a66031804300ce08b405a85c703c22b946668e63012e2bcc3f483ff020e071451a41af812e018c02180b51cc6019cb7f85c703c22b94320803b035e1fa477995e73046289a0d7c5c700c6010c03381e115ca02d46668e63012e06bc1b68c7505b20a4441c87b3020d0a4634f85a9302906be0d78225812e02d40218063199a171c03381e1045a580c14c8ae51cc6041c10281ff0b261a82102c043045a018c0338097016a) (ReplayFast.packedGroup 6 0x17d42ae84df0b22238c33e42ff84ba095c037935d0082161c8c5954f07564c92069c05b1ef202d406982ff1e7e01641da42ff81a6016c7bc8deb109e0bdc5b787b1090e178c2fc93552142205a069c05b1ef237ac05a85e70bd617d48138f0280b70bfc02d83a9016a0e9c79f80d31bd655f402c800f029628fc77687ad073610c694385ea873754f42c38ba685ff02d402d83a701a63cfc6f58cb700b20ea49b0880123ce3c0c2f540d3816a016c1d38f3f075242a436985bb215600b46db82ff016a42a4069842b0b762bcc02d90ab074e4d849098ae50b5e1b4c79f83a901c22edc28885210afa292c7c4862512be28ccc2340d380b60ea405a90a90b760e9c79f86d3029628fca2f8511198654f202dc0b513ea016c06990a904be4fac1cd965b28c24d8404c89728737034c9f5839b07ba3bb21cdc0d327d62dc43d983b704be1b4c00689f5080a0e6c21895b5102a1444661443195e2040c1d2d44b15e50e6e06989f504be1b4c006822d2a7a0bfca2f40d3813202d40698f3f074a1b441cd87b105fe1eba1cdc0d308aa37ac4fa8ae5080a121c29c95b50736178a1d9ca7f29da05221cdcaf315e217c42fc8103113628e46f88ae70c764272069c4551bd6016c4fa80b516de59041cd87a70766026406989730a7e161c661439b8f4610cc21880410b3e02d46f5964116de115402d88a90b020e6c1d982570f3a37ac05a89f1015a592484d80310ac60f9e2f08fa487371e8c7a984330b3e2dbc22a8deb00b60e6c3d683e7213627c445147a38b3e02d46f5964116de1154a9e80d30f4601040a7966321361f54bd8839b0f591e8e15c91cf16e21eb2069c45500b627d42028af101a62b940818ae70bda18ec53f8d331559034e2f889f101a5167e05a8deb2c822dbc22a805b13ea10143f487a3147e0ecc219814f2cc60edc579897f01322bc45118ae515ce18ec9a944559bd627d45728405016a3eb49b0842b15e22bcc52a9641146e1b2c1db94bb08aa14bc43a85f10cfa2b9c2cf863b290929569b080b51e7e1b4429c83a510021ec251bc42b13ea10a49b08deb016a2dbcb2083b30d96095c3ce87a70f4628dcb2480ad016a3ef251bd09b0062167c2c080b50ac61784aef867c8b3f02d48f3859f3051016e05a82f71e7e28dc1ec967927d6016ca774a3793ea2b9497c8af1016a101451b884d0b5e37ac9f583b7259a0f8c5b587e9175228fc0a2843315e622645198c3912be0fd496885210aae292c0818bb50c39292e2f886a287eb0fd45784a37816a0bdc79f90a922f23844a779649029e28dc51f8a4b04ae0e6c93c4a4b86421eb4a3f92cc947f3e0c90f4a378f4e0c8496685590bd527d605a80850b7601bc8548a37087627d415c8321259a14d4c264a379ff64d824fac0b50b7642a4042953d185218cc29e89f113ea288e2f880d293eb01bc33f49f19bd617e48bf49efa59a32c24f6ceab11022a0c1e58ab093cf3b9c01849d3a26a2dca4e8c02b2b4927162f194e90bd51e4e1ac91c8849324b44c6824923c61e4a4ddcf7905ee3a0c3e387390f521dcc62e49b187960d6469f88631e2e19443278a0f18ca1ef4604909316c21c5c2098916935f1f1c36287ab1c161ea47829514934b1b4c9bb4997a69e40a2021c0490085112669b97b90b6a3e8a028c40b254e11244828b6104da4202000cc5f05de01440008fa2931f102c5fb92a9217126161dd92ab18b12316462937292cb386c37c97448dc320fc3708cd484cf23648c788ef04cd2586125902a842f3e8423e80170892085a4a7c0912bd124fe3678cfc9253223c1db89b291171b1ca43437d8ffe1f24445837d11564af41f48847173a3d8248fced90e09245e46b8663168124563328f0b112d235e5088a0f1872302446b889691e3079c39e8b568f871ea4654877316e90f5613f8961133227b41ea8025022a044447887c291fb0f6417b832d06520da40ef48f18bb2128c23e48e78c9e1eec70b48b7916e54a2461c7bd07863c5a453d1f9169521de37e944c90df3a7c390814d023e0022433c665141e30245a98845a38e52aa33cc14d0cf102ee0ad80a3017520c69409024904f5ae498f4739a59a12fc38481d3064a1ce2255c745095501ae3a8854f0aa601aa412c9d30e352086009807e8f8b0cb419482f903b237acb6f45ff9bd61f142ff47e38b5628da3f0cdeb0f8a176a203c863045f286c4658a0f16a628444ad8407045d1f3e16b9574845f0bbc1dd8e671efa0e440f3822e8f1716ac3b5883a8f0b0d347e445978796165c173891e8ef70b8443b42a985ce471a09ec13d055241023bac5ab0ed620ca3b9c25d04ae3984020852f28a227d2216c5a30b5201045e38d99085a0b64b7b477185c20da4235476f8f7e2d820b6c12d02d91d8e42c92ad19ae2bec40c804089770da425d46df8122246442894ca8dbb37ac62385da8dab06042f9912b1bba2f1c615906100411a7e4788bc68d271abc912944c8d1b0b84c0545c183b20b3c8594543b15a62d2153d36505e20cd214dc36f0ee6209a107c11523bd04de1dc82e912e225bc4a3895b06220e44b0882a7026e011c0848c5a82570ee41748359146a28cc51d894718ca256c4658d47062221841c89611089a48bc225820f021e0a6c095893e8a131aec45d43fb893a1b8474b8a00865f2cfc5984319963e021457c42678baa))) (q (q (ReplayFast.packedGroup 6 0x2fc04b8715003e4844560843f0822048451a80bf00de025c02b96b915d636d402b889301862e6c02f40c38e922992037c02b15a62ba421f8411024228cc61c8b4900de030c51a8db514fe017e05f805705ee1c5407c805f24225d02037c02b112602fc02b80b51d9e5464a1d85c501f20bdc38a845318de2b942dd806f10a662e405686c72bc504860158893017e015c44c9651278a54642e2850a818700ac0618ad281a73a5c46c40c3946630e444083b7169229fc17b80c30bea034c1948ae901f3024c70d906681a702fc1b8857b14c9030e57492e30bb61b2417c809320cd02fe07c8121017e1ecc06180650eae02d40d08fc7096e1b0c42b8f230df60802061c0bf00ae5ae4ad240bf83a2030c09080f900ca16ec05f40c380ca03e4090825715ca026457881d100ca44c4061875703421b0c0b7812101f202d467194bb01a60cfc791894b1fc612dc37d8201031a29fc57982e715ce18ec7558c6f1bb228842f68951138228cc76e8937080a108c81a83b111ca03847fe861e83a30744572806501f204840b7820704af576cae9420780ca01bc5d985bb1d261d7407c80b523ce081c41d989d0afe2cf2103c06519c601bc2dd875d01f20b6422d8461170e0104adf8baa83a3015c090809915e2074443f8a27139e030c579816f01f20194103825681873b7c061425781322bc405a8b07150629a458197ad23ce1d3c562420780ae048404c8af103a221fc5158df11442302451389cf0eba03e4386865f1bb23b6c99a87e9040e2ba453293b3206a374c2c988c105be20cc4fe87e70ff215143eb874f2f5a29fa103c1210132074407c867083a318340b78099209d05bea76806482434be4003c00715e103e627980b51be601947f3809915e21d9405a88710be202240618af301df29fc55693991491034e32d881a818702d43ae88052526131478695cf29be4b5441d858b04421cd2032c0972b49015e04c8af10056015c569405b955618dc55840579ea6034c5788103018616ec572805b1bd61c8474f80e1076e21bc2d780570fd202d44568af3112e28cc61c895f07ea019431240d380b6030c6f587210b763a7c08f8009028221bc9f940c380ae02d485480c301a603e477940d3818602d479f86d10756034c3d78487213e030c05a8f3f07561b4406987af090e0bdc4e240d39dda015c06180ef1de5030e05a90a900ae016c0b78f3f05ee030c3cd879907620a5406984b3096e00c4ac681e3024a2ec44018823103e179c10388730a06402a069c5eb0bc60494a7440c3816a016c02b816f1e7e048406185eb0966034c01840c3816a42a402d805702de07440908f3f05ee01a49aa82570185074617f8b5e818702d479f82f714fe3d4c578904f03a24e0406141d195e602d479f82f703a23ef45564257816a3cfc17b822d01323ef41f34121816a016c02b816f0da242a41cd8125011e04841d883fd00c209743d2839f0bc2095c2c18041016a3bbc5fd439f816a016c02b816f1e7e21b42f1858d0be217d42708041101e0ea21cdc0b500b6015c0b7839b090e17aa1cdc0570ffe02d402d805702de1b442f385f121521ebc17f8ae51e7e0e7c3f48af31f12223c0938af102ae225c22a8a3884af1ffc33e81551de505be5b78dc12c81034e4278b6f090e55c202bc0d300ae0eac1cf8b6f109e02d402d8f7905fe097412b8deb02de1ea459c85330a7200c402085e30be217e40308b750cfa055409085ea82df015c5b7816f090a034c12e83a700820e6c1d5884f016a016c7bc82ff1bd617ac2f185f10bea17e427080610316055461f867c82df034c12e83a700821e7c3d9839b00ae0eac1cf8b6f05ee02d402d8f7905fe095c28d84b300620264578846302de1192231cae5016a3e942f885e10206049c0ab89ed145611566f88c8115cd0e9e1d3805716de016c7bc8deb08aa12142f54455874e034c3cf839b00ae0eac1cf82f7016a016c7bc82ff1bd656942318b7508a9118e05a85f129963e9222acaf315ca1ecc33e859113da164c5158df127662b9a1d3c09901a61e7c1cd805716de0bdc02d8069109e02d47b0808f074e162c45883e7819e2bca1d3c0b507ce146a1cdc0d300ae0eac5b782f7109e02d402d8f7905fe097412b8deb13260e6c33e83a70bea17e4030845500d217849aa812102aa010429c87a910da132c26d87c71be65bfc53f8aeb15d229946e68bd488ab016c7bc8deb0bd6016c7bc8deb01a6095c05a82ff00ae2dbc1cf82f70736264c33e8fad15e2040c1d5825d0966121c2428b390062049c0b880410b2220bc41586891ba62b9a1d3c5e30bce02d42598b39006249fc4168870873702d42f88bfb1f7a178c2f39355167220b493f4057816a016c7bc80d305fe097412b8deb1e7e240465b86cb0f4e0e6c1d784550bb6178c2f385ff25e2157402b84df013225cc4c983a708c6547433e44638b2205540204455813202d402d8f7912021b2c79f839b075e0edc6f58cb708c65924a778ec313261152231c5f115e2040c05a805b1ef2034c48086cb1e7e27c41cd83af076e37ac65b8257015a0544458845515e62ab4344898688ab2bcc578805b016a10fc5a68df314fe2bac57489ab14c90ea633e8154874f02d42318874873702d402d8f7912021b2c6f58f3f00b2034c12b800f0062097407c80410f4e0bfc59085eb0be2) (ReplayFast.packedGroup 6 0x25c21f8057152e01bc57980bf107e2bac5748ae7209e41c402f8a64817f001c032802b06da338c0378af3016a52e404c8af10a164e9c02b8a971b9a3eaa037c00700ca025c272802b06da338c037405f9c5a0ffc4e78db51ad64224bed989900ae2a5c87b91a716c2226c5a08a391be24f82015c02b00be02fc04b84e5000e338c78d8c7e8057017c04b84e5000e042c05f809915e200ac003805f0eba11fc52380970186298c0098a7d06b6015c54b804b124a139405a8ad9294e278c3a782131292079c5bd9133171a2b72061c09709ca001c02f875d08fe007c05a8c4101d502fe00380b51be629fc04c8af1017e017c20696b919c60cfc02b8a97271e289c4a38bd715d206fc53240bf94fe02fc04b84e500be001c05a87571bbe0cfc02b8c410d863c8c0f38a971fc206ac57940bf80ae2a5c4a8804b2b49017e0038057152e02d402f808503c237cc05f85c503d902fe05f800700be078405a8df3010a015c54b85f103d902fe02f81e10b76025c27280570bce5cbc2f1405f93a22b4c57580bf15e6025c272805e817f02fc5728057152e026457886c114fd02fe5738a7f13a2015c54b95a5009625441168af3000e02d45698fbd0be2292443a841b068a0ddcb10409781322bc404b8ac1016a479a051cfbf01f1001e05180bf25aa0cfc04c8af101d20214572863b0056001c02b8a97018629f4555804b192225444b781491cce3df41bd820b14c5030e04c8af101461d7405f95db20f2119c074808515ca18ec00380572d422a5c12b85152d72221451688cb14924dcc55640bf95e6026405f8af08147026457880a315e602fe00380bf00ae2a5c2858a7f01b64bb2051c06520f201be02f8aea800f02d4003837301323aa45788097000e02fc06f89310041001ead280070146030c00f921100de02fc02b8a970056142cb5c8aeb15a62ab402f93fd15e503be0428ae48147001c57580e9000e030c04c8af101460214572863b00be04fa051c099000e028c57840c381de2b944e880c281df001c05f80b502060932061c0b50186305456940c39e6618340038099018603ba0a4c0bf15e23c9c09fc0bf0056015c54b8aab189628ac6f880e9148e059c28586908207305404c80c395e241e4051c0bf0a16030a037c09901462bcc5788103017e01ba061caf300ae3cccc5f80c282430c74b6a4103816a0dcc717806481f3090431c862081df2bc401580bf00ae2a5cb5a9104800f026400340e9817e2b9a06dc04b146503260728394817f019402b8a972b4a08b457980b50be253b42e289c910e221d48cc873d067e02fc1b98d1f018625444a989cd187225c451a92ed18be196c0648ae515d22bac33486fd0d5e29945568ac1149235ac1dd81608187015cb1140bf87665692037caad14920d2c02b8a97155a0eec573810320f63f6c976405f80be08b40428ae500ae2a5c05a8ae714ca02646f998b712622bc45568a7f308a450c524405f80be08b428595a480bf017c03780a3845a015c074406f80be1dfc0f8820900ae2a5c0428ae5045a02d421f8fad27022bc45248ac115ce15ec1a7801301461ffca5b88ab27c610142b2962112a2255402588c713b629fc10a8213274e09d46e6976121e21c6202fd5a5045a2b9c0428ae503e2082402b8a97016a2bb4560857b0d6e017c53f80db14920d3c5058013155a4e9cb5c80bf014601bc12287ef2a4a5482051c2ef02ba028c20c80e50672254c09f406f91c2239449c806e817f1494a36898b13d501be55681f100ae2a5c17780b521d24e9c4928ae9139a280c98681b71ff9017e35b81f10412015c54b82ef00960d0c492895113ae4dac5bb8e672c465154c3981392702133c4708a491272004c8744057816a015c05f805f00de0b9c07780f901860264578802b0a1604845698aeb15da29948f38fbd03e215ec1a18ac11492004c4a68af32322264c3f4943d2b3e04a44ee89df131624ac4ab946d042a0fac109412181de2b9a07cc05f17c103be03780bf016a56940a4802b01de2b4c1bb910681df02fc57580b500de01945fd873d0be208b402b80ef0b5e29945cd8b6d2f7503be05a80bf00de01945fd873d045a2bcc173805701de556c47489db15da38cc53240ef816a1654032406f80be2ab40378a7f2b4a00ac05a94b915a501be0618a7f016a37cc04c8af1017e015c17b86111e620f641b68c75274e2fa457981b32cf2556cb5c97c10e7a2ba437589cb2cd2101423683b1028201ba061c05f155902260d18b7e80df032ca00405f80ca017c36b843f017e015c044809915e25ae4061850b15ce01bc9fb8a6515e61d0c8ac808515ca41e453f904f18de036c4e0909c80df01bc56080f920f22bca037c9310eee030c04c8af10a16015c02f86d72d72022405f8e51087e13943a0806f15e61044077966905ee067207cc09915e2030c285805700be1b5cb5c80b508222b04a258c15079629fa061c05f087e02fc02b822d0be225ec9fb8af2811302fc575405f817e2bac574805f15e6019483c8769207a17e4037c09915e210fc1168089098a021405f805715da413c84e86b7138627046da8c391a6629fcc5b87d114ca1fa42bd8d7680bf5694208843f024228d451d89471196025c02f8a7f06820f2c2cb8bc320e206ba02fc06f012e015cb5c80bf016a1c5402f8c1508ad017e02b806f2d72)) (q (ReplayFast.packedGroup 6 0x29ca05ac0e90ffe04744d286cb24c603cc42c80b5008a442c3b0820124f502d600380e9023a498c3ff89a501e61b2c42c8033087e3e340378085270a33d43af8f5b0202135cada928728a62dbc76888b127ca25cc2ab80b51f66051c111822115862bfc303813faf063aca022c0450e61047607480f30ffe1b2c3d58859010a04741de82b7035200bca2992a31c71047607480f30d9633d4885927a82174c7c7558a9a81d30214037802b0f663e340198af1209e0cba057c0070b6e16e42d88843087e5d3454592c119ce4efc68481b90382059c7fe8fd08067001c7c6803315dd02b63a584a31c1900ce5568033015201bc3ff80ad08564dbc05788471ef202145788aeb209e2ba463b873f1352385c1db87b30f8502be3ff936f108e2f042158f79015230cc47e8097023a3bb2019c06f15ce2ab454b80ad0152021457288930efe02bc42185b90b6e2bc45758ae91aea1cfc5088a17141e30e44ed8b531d5643dc60087bf04fe00ca057c0ad01522ba41778dcd30ea2baa056c06f0ffe21645ef91eb296e19fa019c8d516c223cc4fb88b303e63a9464685770ff654a40198edd067a0d4c052406f815e2ab47c68af100561ffc05480af1f1a02b40378c3f01d255cc1a6810b045e2a5a085c34d049e35cc16b873d1d16511a074c0072ae62c6c58e8ab5153e0d3420340ad815a03a46448aea81d302b43ff80af24462bac065c0850d96143c0a990fb190a0ae493d9069091a517a056c00715de1ffc05480af080a02b4ada8f8d019616ac074873d0e7e20cc41d8b15153a2acc3d982c5069a458a074c0ad2b6a2a5c05480af080a02b4ada8f8d019616ac0428af126be03a4b29830114ca4ad4a5190fa82071de49d440eb8ef2006c2fe92da81d35c3457840cb800e0214572889301be2bbc0659447180a03a42d7816315e22a5cb8182b114fd03a69af8b3a81bf00ac06dc34d1559032e065800710862bbc5788a97155a511c87f8865077628444d4895b0c2a0e4a065cae9000e1abc0628a0f1b662bba062d35f140102b600380af0ffe02a401e8675235a168c8c088a910961a8435380ad018a060c3049445005a17aca3490db166d03163ff86751152212c42380af230246b40be80c501963d8c7768f61012e14e4b2440ad807a17f405681832f6a511490996490a7213542c840af8ffe2bec057842f114a50a406d85a30d423fa418440dd953a293c53582ef10a9036e00380dd015e1d8ca1485a30ffe2bec45280a90efa036c41940dd815e50a42d187ff15f622941708c4f01b73fa477640af800e02a47d687ff15f6212442382990ec655940379573227e19d433b82d928e611bc19f80af19be1ec43d48f610d06096c3d98aeb07da49fc08f81e31b4e036c24b80dd0706304400f82370e7a00ac4328a11139a524c58a8a9d00962a1206ecfb529960a9206dc007067e224c2f5816301ba0e0c7da96ff01b62bba06ec375182202b427096cc815f1ffcab99565227e51cc19f82d908de19d403780a91f5a2bec4248763010a224c94380dd1dda1f2c3cf8aeb07da49fc29f96cb1b4e17ac006820302c60dd460880af288e036a06ec007067e0b6433b808511265a2441a95d70b5610b439e877d1b4e178c1ba8163015e036e4328a111b9a25d2057c00705fa2c9a054c7ff010a1b143e380db0f5202bc06e89b701525594ab985870cee5a24943842d143d02a63ff80af01ba2bec3e388a50151037605786c50ffe1f1c3d480db010a54542d1928701ba31f4020843321bd037600380af0ffe1f1c06d86c50f5202143ba80df00de037439e876d15de4774b6840af815e03ac06d825d0ffe1f1c36287a901d210cc020857d2a2903a600380af01d603a406d87ff0f8e269436287a90ee6040c81f87090ed61db4010975718ba0c7c1f18325232e26ec3014103815e03ac1be80db0ffe1f1c4d286c50f521dcc01580852cfe4a1c2ac8b6f0b0e534c86b83af076e2cb44318a11187259ac057837d067503ae06d87ff0f8e269436287a90ee6021421589b718665594bab85c281d302bc1be802b0dae0214449877f01d2058c7938bb91422305c61c8af115a62ab419b85d081d31ffc4d740af815e03a401586c50ffe1f1c3d480db010a037439e87550eda55942028f712c8903763e386c501b902be36287ff0f8e1ea406d8085015e1dac06ec7052c8e40fa057c6c50ffe1f1c3d480db1e0a3a4436287ff0f8e1ea478280e901b61db401080eb2aca5a2427d91232b0620e4940826108be1c2405780dd2c3e178406a40eb8ffe1b143e387a91e0a545406d40e98d8a1ffc3e387a901b602142c38869250e3d9a06fc8591a061d5402240db8f8e35b2061d6b913d902feaad824f142227943c88a6f162246c454440b59dbe5d7441b4099892e4d6204bc7ab0ee61ea2037ca2f17f901961a68abc80bf17442e98075231d015e003894f296900ae5778007816a00ac731800700ae2992003c065012e1394003802b2bf6292202bc09903e201bc02f80850056001c05a93a700ae2bcc54b841b06da338c1a78dcd1ab50266003802b06da338c575406f816a00ac7318a6500ca025c2728007005657ec524884300be02140328af300ae2a5c20d8007005602d4a5c809915e2142c491885480bf001c05a802b18ea2fa439e806529720264578850b06da338c73193a70606) (q (ReplayFast.packedGroup 6 0xb4ca19457faa8601022bdc76d05c205e464993ae8ad703c413a448d891a42d22b4c65b08c5091635f807081cb257451a8393072203940718783048a235444f866711c1158e24b8dfa8ab31db448f42bf85be0b6401890fb02fe1a9211bc2050eda0b844db801f103a0afc11b4557a7061cd229fce0b0eda0b842b487028a7b187485d86908a2b0ca419681d9034d12262448e1e84db0bf436188590eaa409418488050e06074c72b82011a0609b44b5883709ee3c621cecb6f00823bfc1ce851480a70b8402987228a771d6c361880903fa0b5c39a883705621c0a29cc76d0a610ec63b6883d103a20d416082bb07620eb407b884f1a360dfa29bcb6f0eaa1b0c1bf85311d0d14d60d091310eaa14b4a5d90250a6a10a42138bb3270638745d545358eaa14b45b790251da614b45b786c311f20ebc0078c4c8a631b2472f452d8d8e12dc381451b8eda146a293d24b24ad146e0ec8cb912ca1c2a28bc329064e60f4286451588c20ed2288c65f07fd063e0c782f88a1f148414c450d8642473c044450b8e2e0e5e62f8b4081f31ac412381b903e6237a051c95f13ca03e430d8615014503e64af895b072e1e2412380f88a070a64ad884668a034064725972708c513ee434846288133ff446c4395830636f40ce40a38f2e187412385b7014503263c180c923f109b640c8d030b16536a074c0e914ad056642c85011159032e4078859246e032c9304131881203941ca839308961134136824710860bd40ac81311a4e189214ec6b7053a547a1c6c6b70fda2ffa142c28506b30d6464f838c89e70f345b044e9a83a0102268c5b1231a48d21a4c34d0692068a267cc850bb9072690b84d9003616ac9f782dd0b9a0a4c0e4883712fe035c5d944c98e962b32262c17d0d450f9e3a183e689870bac83a41498ca205221d9c7610765129642091ba891f16c4816448b8eb6149a04bc9a5012d121e306868480131834004400b8c1a002a23fc60d0a7d11d6306867c88cf18cc57244638c5e2b92230d57d15c91166b638ae488af14dc57240f181e22b9207bc0f715c903f607e8ae488ab14c457244478ce62b92218c66f15c910be29d8ae4881b14b457244078a7a2b921fec53515c90fd68ed8ae487d716ec57240358c8200d21f3c00509a10d1e3618f2285530d1c15443b386d214321d5d03f11910ea601f8e6a874f21ecc2f424da97e09321cfc5b117010e6e2c0869886af0d5ca7140e9a56203a21c7c45900dd0e16242889c87071e840564381a3ca00aa137c5ef04dd0dfe3b6867a86970d9c68240bb869602ea053c767014d0df61b586d486f71d7c3f243778d8a195a1a0c341266d0dce17b873a86e32124247436d900e559a1adc6c317310d662fb8cd8869f1d6454c4345909e4f9a1a1c80727090cf61b48e7a84331d6410c433b8bde145a19cc5f30b490cde39e89fe865f1b2c409431d86de1702184c80509150c063e9856a85ff00cc57942fd8d86132215ccc7700550adea4f80e885631214a2742ab9f16068a14cc62d15c909d63188ae484c318d4572425b951a03a41ac8aba830b0614431825786a62942126c031010e2f24b1c81de800f001c1c741a5800e0692120c0070f890876003821c845f001c960422d800e5aca111c0072719084e0038f508417001c8644207800e52f2101c0072a91078e003962c83c3001cbbc41d1800e2f9a0e6c007212906be00394b48357001c69141a9800e180a0d3c0070709068e0038a70833b001c5844183800e2ae20b7c0070c0d0586003838082bb001c1bf4147800e0e0a074c007164d02d6003860a815f001c30440ad800e2b7a054c00715150216003885a80df001c5894057800e1df2029c23706ea007a019c0070efe02a40378f8d006602d402b8aef1126058c0428f2715ca2bc45698ae700a62ba432e80ad15d61cfc6ba96551c1a284450c83cf079a12947588df1220237e2029cd3f1906565c4e08a110d221a3c43184471106289c5108053134624dc47695110c3a26347cb84792009015e05a8f8d00de00cc054808500ae11d4015904f15e22ba4575808515ca224c3bf873f0d5e35d4b2a8a11079e0f3461c887f06be1efc4fd88d9069a3a5c0a34057800e02d47c6806f006602a40428aeb00ae02bc0748b27162629c45458f8119cd03a60ae833b2ad62bc2057c0070412015c0428ae5015201bc7c68033016a10fc0748b09164e2c4cba68f81110628b446580ae81d302140378f8d209e03a20aec8631aea0d6454240e980ae3e3401981a715e1015e054806f1f1a00cc05a8aeb01d21ffca5f80570056057431e894f288e0edc19d8c3c82bb0214572806f1f1a02a401980b515d600ac18185c7209e2bc45738ae91b9a292439f8d7506ca059c6419655142e286449986610cba0f3c1e689db11fe37c446c88d50d2e23bc470910100fe13a41554057800e015c5774149879e073202bc085209e2bc400394a1297e10fc0429655076e015c0a489a5284a5aca0a4c43f29425cfa02bd4bf0122015cbe087ab0f5a2134218852f0bd6539c26141478e7e21845078b53142e276c4ba831b1ffa07cc7528e710aee1fea08ec5b90b620b9c93e810183723ff449e937102ca059c68440af800e10fcba68883144e251c5458b1b0d5e4b0417393bd121606e40e080af1ffa05947e840f3800e2c9c5528b151f86) (ReplayFast.packedGroup 6 0x256c95d8d1f1b4e5bc47a487e90cb6048c5078b5314220ae444688890d7e454c2d78849199d048e0918a7e8bbb2a9c1bb901d181e2a3a0b5c16b26a11646228934d089916164e68c1712ea457c5e84501869a399a20bc447008108ae343920e82ab0d34822411d84be3b42080c643291903e61fa85dc81c72844574987b15d5028644487d9014102ce175944281472ebc50740a180562ba40aa80330a0202cc55a8caf014208bc0aa8a7f2576369c39f8861142227344a29497142e276c54886af12ea03bc7f589e512b6286c5588ab701f261cc44683b701c619743f685250f6e028a071c5b91862105a059c15500664aec6578da70a020284117815514fe03bc2e3955b0166038c4318a11128a1e4c07785b70b72171c50d88cb023a0ee46a38a070201047650d88cb128a1e4c54f873f01de16dc44683b724fa06fc08e40e3aab6526a059ca9b160e2c1434a83b90e7e447493e8861037228445078a1b12b625d47f68b53119658442dc88b30456352407188ed016653aa281c58508fd14060aa80a1257613a642c8c3f1a522f7a1f4c069134d05565798155195e02841f4802b217e08bc9a143e9805632bc050822f02aa218c5078c0907d21d043b28aad112a42e454b43e9995e08bc4318a1102aa283c604895b07d1137e20384ae87d33d2432d8a7f155a2a5c231840b174505560aa852300550556579802b0c3202840aa83e9195e08bc43189e9141d0fa6657865b08c603dc28192bd097218fa0aac02b0a4605520c5cb030e962b120aacaf30056062c0aa80a1195e08bc4318a0f1812347c3a0418b9f1a2bcc01580a102aa140405a8caf045e218c5078c09031617ac86d83a3a3860a620c5ccaf045e14042f0808f18e229fc54b82e91251061e65f8ab082ab028465781870f92223c95e83e900561bd423a8af3045e218c5078c090dea1d043b284050fd23de40c58b6f02aa179c2f580b521b615747818dad04ba0e8c26f96490b2213a20aacf7912fe05520c5c6d10a661ea20aac0b5031642849aa91250bc6055486d855d1e0636b412e84df2cd91bd61fe84670ce719cc07e8ef2830f00ac57981870c330284657822f040f218c5078c090e821d9444a95d4830f32bc050822f10c6283c2df8c710a0618642f385eb016a436c3ae929b0532061c07e846130f2196ca1e8c0900ba081c9e286298ec21da230cc0a10b7e140c1db8c71195e01a430c862921b61d7494d829901fa25fc32d8869008250f42c5822f10c6283c37a873d0ee63ab2314c22f0c511dce3b49447173e59a23b4c1fb0e691bd64318a11128a55546ce8b328c5358a453f4619816a42843ae85e28b7f03dc3ae85eb0bc6023c05a44ff90c6283c6048489955a2a5c5758b9b1c09048e5568a971fea0ee420591750c3218a2050c88d111231c40918055005602847c692bb152e32bc8978889111a391c3ef84ff076e29fc15c886314222ba480f84890b5e25d4aad86b1271629ba244cae90f6617aca3484970dea1224a52885915d5028605085f325762bcc54b8b670b7d06663f48bf72de104961f590dd053102867c692bb0056347c6578da70572218c5088a0f128a30245a98af31136317c32d8125149219a453f8aad15da2a5c15496ef27123fb41dc88e501420662092c3eb0d7d047e1f58125023e1d742f5450187d614042f346f198061bc239dc8510e7637aa3b3cbf70ecb225c32f8ae68ebb119c80c84628a0731c4447450187d6140c28085e28eb3210c3114743941e30243a147578866002a3a7cb0d1562114c09747498cbe2bca3a1c74115e517de1538ffc88af115c2fb4741985e2b9a22ec09108b91b7636e80308e770cb419481cb034d1c8e79f94ef06591c6655e836314e9117625c845c8e2b060c559934115510d261a491dd03051bee0c085f322551b566d488608d8354e43308b408c53369c1c98a96895f12bc31446bf9112223414a82991c6a118a353c42f053119b62d18f63176e484c2c386a6801b00347b18bb7005a11fa294c76d0cd9123e32093a5091d117e0bf845f281d08d63ca87910fe214a2119c233046a1de400f46bda97e3e64a124699909e1b4c368962a8d0b21447cc8dea8d070ff43d7467d85f20ca46f5939b297d18562338299029a38a2123c95b1fda19142dc861511b222ec12383988cf719049824675812e2d32339c0f70cde3d8c2304671971e2394a0f88f5014919be20386d10f5107d621087f703ea23ea32bc6cf1c31160e2c18a088c7310bc9b046358d8637fa319c6c30c5a1824c1a82988bff10bc96885fe8c63498c36589a50f5210bc20383fd26c20104a5d8ed08c071b2c40886028c5f1ea45e083fd006118b61f5852d0a621772310c897170a1a3a30dc6e90de21ad413d96c0810303dc9f5812707ea0204308c40708cd183664f817b07ba11b2305c0f108c518267b783f48c0f0b8496b8f1d2e3d180e21787a88bff0fd42fcc42f0bef10c414c45f587fa0a622f8c0f708cd17b61f5950886bb0c0c1ae82aa8bbb11842314543997216ac3b585428b9b0acc16088348b1b14b47cf4527944e28d4293451d8a3a163496d45c582f22eca2c4c5a30b123fa4aca45c38eaa494215dc2d9057620e22e0d61f16d116ee2238179044516962d184310d4d167e0a3846c848b1af412245978eaa2eaa2cac0f70b2751f423042838506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174424b909103664ef41db8bee80b7055415c800100f61dfc09180a103462aac558805b14f216c432f902f10c60b9c7e48a11141e08944ba81bd27ea1aec35c81428347055403d80010efe048c05082b910c628445078c090f2e53d42d881a30cbe18dc9fa8d810f35068e5a98c0905722a0c20882e7271222644ba87130d7d055603d806f0d8a000409180a1060632d41a481550306067457980ad03c6068c32f8637267616c451a8a331472254c4af8df10c3a0e5429091950ffa3bcc1058129073d055603d806f196a0d2400087c90efe048c0508155157a2b8c5868a750b62218c31b8a11142e286460b88c713b637c42e89277092e42446fd903f03662c7c39e876b03e22b445f1821109ce13b4163871d03fe1a3a0aac001024602840d5815515562ac402d8a910b621e441f282f71422512450741ab800201ec0378cb50692048c1c3974906ee1cf43aa8861141e55545a9865f18f50556000807b00de32d41a4812301c3218c5078c0908221d02037c00100f61f2409180a107ee03840aa8183033a2bcc056806f0cbe18dc6c085b11f5606ac5194155ae92055455e8743166105560aa83870f0a16c41a68ab11566197c3cc95550db23eaa0aac77f070e218c0c387850cbe16c45588b0305de05521fbc3f70306067457980ad00de02a499d865f0c6e16c451991bd0357257c35681ab214618721fbcaf305721dfc1fb818790c6283c60487972be2061c2d88ea10c6e08949fa43f785721dfc32f8ab115ae2c0c54185b105ce218c0aac4111422283c4ba86af0d7d0386000812301420c0c0aa8183033a2bcc05681e3152e197c31b85b126760f9417b8a35146628e44d1895f1be2187c1ca80e118a2473c21d81290ba60e7c034833f06510e7e51a8953134628cc2d8839f0ba606f40218d1682ab000409181551a3e2a9c5488a9b250630ba0aac7a100f5000603d80010d8a1f2409180a102aa0fdc21080a90572060c5798a9707724f1c3b685312d86407438183f51d0a06cc258837f1c8a11644a184631812482a210c0a100f600040aa83f70d8a1f24091822f152e07b43b685312d861c0c1fa8e8509620dfc22c84630cb610847e48abc8843028403d87c9000205541fb8123152e07b43b6853107ea5b0c362870309623a141bf845908c6196c21085dd17262cc2210c22f17ee4bb21c1c7870a764a020aac07b0f920554790807a8003000401541ff8af2110a0aac3fd0dea4b441fa400195e601ec3bf8123014216d41178863141e30245a981550842347c6d3800103fe2ac45598a7915222ad4357833522ea474c9cb949883ff08bc1c18da710c6283c5a98c0914225bc438b8c5f0efa07fc285897529320cd2210c1550142048c2da822f10c6283c604807b0ce22aac5588ab314f22ad417385f50842108c387c6af0e7e218c5078c0914224e5ca5991fd2d7919c603d85b5045e218c5078c09082217d63e4889911361fa432d866f134a03e20aac5b5045e218c03d877f0e1a17d468f81548beb01ec3e487fd0d961ea41fe866f0ce6498c4d28b6f257a0ebc63080f88b6b01ec09180a10f3a1e840008d1f0bea2ac45598a91156a1cfc6ba86af05de07d4aaa96bd141e198c33285b30b6a2d4ca4c867106a63f822fac07b0f422cc45088a0f18123d2409180a10f3a01ec3d080011a3e0e0c3bf877d03fe5bc428587c90cb60bbc4ba85af0bea383a285c7130e1e14045aa885e83ff2a741a68b310e7e1abc5088a0f143607d4aaa8c1718122d4c46586630cca142c0ff88e5201e113cb5e94992381113e421844e8efb2a7c598834d05de219c7e4438396062a6c582834d05de1cfc6ba81f5141e30245a991f5241d000656b8aab15b60e0c208834d1422283c50d8c0916a6232c54a979f1e8a39a420e91d30af20004470877c8f431f24616479d80f61f243fe86cb232a0ff470746498c924ada3cdc6370cbe30bc4e994f5120a06f44e08a110d22111443141bd8b62305c0de47998b6230bc31b8db08f0b2b5c5558a950cbe1e123cbcad726762aaa3c8c86317720cfca57822e8efb059c49c859080f744bc03d468b90c61d1cb8c8a1688932ac4582834d17ee353203dc07b0055026e35887b9013501ee03d8af2837b257c2e980ab224d01ee03d8aac813706f4375407b80f6026a1e3c2e729350ccea4c833280f71e445768ff501422b4c5748aad00f608bc4318a0f18123344556822f10c6286c4658a191be223fc5078b531422251460b89cd14fe199433187f3112a47e446d8b41127223dc3be874b0e9a0f1c2c8868b20a202946a9407b95d22ab406f8863237e198c33287f323f224e44768b41112a0c0c0508ad3155a218c5088a0f1432286c4e68c1716a637c4465877d0e9a16440b281670d16305c920807b08911df64cc8d5d0f2e403c46a877d1aaa166422684a327ad1e5e3dc922d0dd51e460918ae68f135f94c44477d9aaa403c34b477785da463c8af86ec8ee706fc2d886b110ca0bec50882eb05da273460b8e010dda190c8c7425984b22ba2321c5b10c866212091c12300551afe6048b5329ea2112091cf8d024505565078c0916a65bc462f8aad1b4e0ae40aa91c71a591a563b0809c824744bc091465d95ba1ac456c4619af6a118a27fc0fd088e118a091caf3195e0ae409192bb09fd048e5798caf0572218c5078c091422) (ReplayFast.packedGroup 6 0x5453f88631422305c61c89452c6a137c025914f0382032e41f86b5019507060008c3912ea5c5c54b85b110fe579c3d981ad8ffa18c2065c6b319e6032a0b8d3a314d1005600a802a82ab273460b8c39296625d48a7932f0eed033e01488d5133a22cc2cd849b099a13ba00ac01515a5029e1e989a9022e447200ac001014e005407780332ab6033c58a96b91af219ea067c0a7002a033c15c80ef006629fc2d882e706ed033e053801501de29fc0b88641019e528439f8c111a7e2ad2067c015006605c4b5c80a714fe03bc2d886411b5e34fc0d68155019e21945088c170c8650b20aac03314fe03bc5298a43182205543b98a3c835b00cc53f80ef1632294455a80cf18221dcc53641718002029c58e873f002a05c401980a72ab603bc2d886d514fd05c60008a7f04b630441ae401981ee3bb4339401595d21a1c0538a7f003211040d6801510be1abc2208a1102e20ae4a5940159592128c42f8015142220fc35a86b3139a305c61c84c921da453c03841ad800211043438acf20022c74357801590be36545088a17037e06e40e089cd182e16144c4884309ea400c01288cf133235f491f8119223e00520abc8611422273461c94b32f5e453c99788d520063ee2081c6af244a0306a86944c803329fc00c80cf0bfa16ac05384df01821cf4a50873f0036485c081851f0a3a3dfc26a84c7242a218c2b08ab50d46286c41b83cb02ae232c0d640cf845e0d7493a921713f21fd484540c190c22844a598aeb0d5e05c200cc4e514fe029c15c80190182528439f8a51163e01dc1738cf91a82447c55a8a1107a20f4c067955b088a2c62060c4e507e600660008a57163a01dc39f86af1b260b9c5088a190886071c4e68c17128a52cc92088ff0b66439480181bf038222ec4678019018223645ac97250bb10fce42f8a111872453c60b950f296605c441f88410d5e33cc8dc83f314a105c642f8a111872453c4e6950f2f5e235480196bd05da463c6cb9312819f50c417092150f663bb43f48ef302e2314a053c02b15a6033c053850b14fe0ae4644803301de16c428b8001162a35c45528bdd159d145e53f80ef0c8234fc28b87631565145e53f80ef0c8234fc2d8850b057232240198da70a2e28444da87631551145e025960512e9142e2fe85ab1a160f1e87d86a0814f2b4c574850b09be29fc15c80a70ffa033c579886318ca14241e3820529f60edc91c43c790c6284461c914f182e273475683c7296633cc5328ac1037e306c92980708a17137c53f80a7019e02c415c886309da31942738af30a1353e455640a78572029a276cd5110c5029e57484df14fe033c05384e92d723c5c1db83cb040a2ab2274d6b91d5a219450889cd0c56328451240a7ad72033c274921709b2029c275d6671e2d13a6b5c88631e2e28441e589cd1f6a2adc9738a5e894b1d2c55f444585ce30e44a2924112ea4b6493685b316b50fce22288d4819f033c01542ab87ba0aaa067cad315d2129417f800114fe129426f8a4900ee033c15c88631422305c4e687fd2466139c1f994fb0f66466c56044e78ffa1b2c3af85ab1d164ed451882d9006205fc7f485a5082d129653f8ad309be5ae415c8f1710c60f441e98a111872579c32988d515d22924222c8631422251460b807724da400c2ea84a50889137e0008af0891b236492988ba8907497c54843f39d5a055442f8a11078e0fca222c443291e0bac176918e888701dc3724421a6c201040bc846c877f06fc35889cd128a026c3768e45062612841df8fbb29d50fde828918e87cb29a45838a9b161a2e4458243c794ca06fc9db439f8cc61fc471140d1aab603421cad4a12ab62cea1bbd55b08822cea1a4c5b117990b1e41d81f92b8d0006687800085574d84237420b8bde147a0ffc4b708b1078e24685f0837b16c431b896283571a9c23180fd0081068e54e8a95116a2a4a0cecf572c91066e1f584de8307212c5b784d71a89055675382aa8287161450841338b622b4a096d10b05310006897800082471d1455f40a18cc204b434840018056000401980a081c73fac2848974819701c418980ab8db61b82050c0010142224c6578a7f0156058c11788631422556c7dc40ab815600042748001195e08bc42c80cb0d5a210461f8bdf080a56d415188f12d9d032e05080011126058c657822f078e29fa055c02b000200cc055955b195e000411788930142058c95d8da712ea038a055c00101de02ac2d880cb191232bc6d3822f27161f8c7568865142202b67fa8974815700046448caf1b4e224c050816301422b6400080cb15ba3224657822f05f64e2c53140a985ee069c28b40a5960e2c149e18a9a80f71cfc55a406f8c6e016e32f85b11422283c50c8225182e257c60493f51be219242e8861d266a44d423c9046809b16c432f8637009a102c6c08c572aaa1e64519854b09d6257c30e84790ace14ac5a88598809b18dc32f85b1009a28d45198a391346257c6f886490ba6174430e912724ee1a3c23c89910155013631b865f0b6253d46179335112e1e6c2228d2d0ae614f2000c001024602840aa82b900b6060c0ce8af3015a02a432f8637267616c417389a11a1a46f4519855b0336257c30e91270906013409988bd11ee029202dc155057201ec03780010246028402d8abd15c62c3454785b110c618dc5088c17128a)) (q (ReplayFast.packedGroup 6 0x3ab44d480a71f4d09e63fe80e280d71ff4301866f24c6269420b80f880232ba4008802514fe137c00a83eb10c628445078c39009630245a9914f00d622041e98279261623545b08edb0552238448b8c5f080a2a5c57681ad0f963bb42f880f7088509e657384df002a03cc1f98279053f1d2c560427987e60b843b086870b8e218470b8a11141e273461c8b53229e22046fe83b702aa09cc42085510de206cc02981e703fa2bb419a87fd080a31a2008c01115d103a65138c65071d02063d981ad2d71004600881ed087e009453f870d002a171c4318a11142e283c50c89cd1872231c6048df109be453c035887f11020464040874b01d209cc46a88dd13ee250453281bf2f5a440c14f8915002641ba074d30b23e629a2040c3bf10c6284461c888110fe04648a789cd14ca06fc8f9880d1d0101ae3d996b90ffa18c454b4011804a29fc00a85c702863ab44308a111872004402580e910fe21845088c39229e012c4e6868700d63c5c0aa83b704e61ab42a284a123e6289452e87fd178200c40bf85a50102550c0a3842081d300541f587b32d721b2c3fe87a90c62436c52e85eb1b4e0fa2035c861142230e48a7804b1bfa27345308acb152606fc8f987fd1dd218c47d38e3c802300044308a11139a25145078c09142e231c0a1843f14e6572c567925305d601ac52b80e91eda38dc00893652036455c45d84a104ee2362035c00103023f142d2865b088e49f47a28041076e550c55240119eda09e4035801085d749f408a8ca2859b18ec69f402595d22bcc43184df14fe31940128508856f3c143d44211956e1d2c6fe41e9a9f22aa208bcb491559009626f8a7f004a0b843b08117141e30243b28741112a2b9c0b2ca191be2283c6048a1118723aac31d87b30c41045e5088c39229e283c5a98c09022e1cf43a58ee1002a0b84079887f110219141db83f307be2d8446a82a92a1a2d042b2866726c2225c23787e923f205fc96b8eed1595045e3438a11009600542e38dfd0ec20b845768a970d961ff45e0837681e71d843d996b90ffa4b5a012cae9004a2bca059d1391422273461c91f3229e3b8445f890911b2257c4a284f1037e494c00980b30986269c1878ffd10fa47ba012ca7f004a137c1df80f2821f4b9452f4109a9ea0f5a079ca651c2e191c4308a110c8a30e48a788d516c2283c5a98c09142e231c4af8945037e46c414f883f234254346518b41008e199c8fb8e22804b29fc1088025077e1c344308c6529f221845078b531812297c15481e8804b00041088a7f002a171c15b8a732b962aec43080f31422283c50c8a1b070e27344a2895f181237c44658025021e11140848165022e4f02087c001157646ac98a4025804a154c2aa85490dda4b7441f86b50d6647bc3118907008e22ea084c861141e3024a7a8a1b119628444af8945139a0b3422283c9253a368c18786ed00920424087884305d61d64226861f08f2104c3338b42888b53d47fb88d507af47e4a15912c859b045c222421194fe1c3421f83bf10c2283c6048b5309be0aa453281e98f8221845088c391dc21efc46e8941059a23645b087b5141e2d4c6048a17118e06fc108927d2a1a07a443e8b411ffa199c9fa43bf8e9a2992008c001128a27342e38ff711ba236435889410dda440c24b801104162b3c929801301660f5c1df8a0084171d7c2d5820a822f045c08c8316888b307c32c41c98bde16ac1f587610036072428f84b92dd1110e3cf958c87ef101476043f380aa171490a4377a7ca20ec018835d8b4608be0bf82aa83ef21845078b53181228444e68b6123be2484177841b1fc2471c15381f6838f106c8fa88448383197c5f5407f802601fa0aac1190dd65c94b3e41438ebe17bc7da95ed003a2ecc1bd96951d1501fe50c88ff141e30245b088d9121e23bca97807e81c716ac3af8832819716c407140719816284200ac02b15a60ae40008015045e01c458a955116062a1456388631a7e28445078a19182e30e4b408c0916a637c4af3888310fe1dfc01983d1253e2c5c24f934f044a40d42ec807705524292038c015045e29fc06580ef006616c40a184e900e2055c0aa837682af1d8442c880505c2627441d85811151050e0008acf200235c43a581431369032e0008015045e29fc4318a11142e283c4e68c171312276c60480710382071c22084a301962cac58e8b0b0d5e4d6c2c2884309ea1c3c326822480e3218c5088c3900e2032c0c5874b0c9634cc55440718002218c50b89891422251460b89cd159e40045858abb0e961e24a5984f509923e742c288410d661e4c03840cb90c6284460b89451872453c0ab88410195096e5b091c7168108be15c822e84632df4303422f95a62ba40008015045e218c1188a10845f005453f84e50382071e0e380ef0066556c11796b90cf60556077803302aa08be00085b1163a2c2c591873f30f618dc50889cd182e4534700864307ee17420e3c001087e218c5088a0f1432305c61c8945181237c40e3914f265e055406581570e7e2c14b568b1f27464c2c1129035236e440403b89830d2d05560008863142230e4997914f182e210442182eb05da05548c7873f2d5a17420e3c00110c628646f88a0f1812285c4ed8a11128a27345958b1d16161cfc35794b326b60b9c3878975292e199492382252006153432688d48383) (ReplayFast.packedGroup 6 0x3f82000c001091d001e0008006843b000410e43e980023cea1f3c00123550f7e00093e887af000484243d380023b0a1e8c00122d50f260008688877300048c442038002080a1cdc0012b4d0e3e00095f886ef0004b8b436d80025a8a0e6c00103990d5e00096ac861f00048c1430580022c8a176c00115750bae0008a8c85d3000452b42cb80022b8215bc00116390a860008b0a84930004595421180022b3a102c0010805067e00087e682cb000458a4103800229ca07dc0011549033e3e0876e817f000458a8eab1605029e4308e231c2e2844307872480e70fac00c80730c72119a008c01115d101ce059801929760ebc3088b6e802b197c0b240118002004403980a701de005458e8b050c7600cc6834015800200542e38073014e03bc53f873f006621845088af118725ae47558dfd160d029e26f80bf14fe029c57940c18f7e193c70b40b38f961bd2053c73f10c2285c4ed8a0f1812284435789cd187207ac5a982e7014e040a039c01101662bac03984df006629fc4dc8c39155a353c5764073816600540088a7f09be2bac4dc80c1182200ccb5c8aeb0d5e03bc343804b15da2b0454b8073037e2922060c0332d722bac4dc89cd240d02ce26f80b3002a033c05f8af30e7e21845078c091422082434385c701820fac0898a79009637f45488ab709fe006423184670cb610c4203889b00822dbc07d41138e7e21845078c09142e276c9ad8a1123e21abc4e68c3903d6286c4658039248e105492188b90b2100e639f86af244a4d6c3498039079e250408989a881831cfc4308a0f1812285c4ed86af244a4d6c50891f1139a30e40f58b530306030453c40cf95e602fc39f819f01660b8426f801510c2284410283eb14fe012c0678a96840b1cfc35788611422273461c81eb141e302450b89db244a2d4c53f80c19dc203020f7c839141216a412e94bb195107ae3e0888104f61baa0f4c73f10c2283c6048a1713b628440e483c52db1072661c86fd0e7e1abc912944d0373106c92d40cf89fe0064779846308ce504421883fd2d5501ce39f89cd179e06e44f285251c0230e46b5952300e6285c17683051312033c323888480e725145018073081106fe10286fb2975067e26f8687002a171c05f873f10c2284439f8a7f1bfa2bb205fc01115d502ce57984df017e29fc008824f1422528450d88cb141e302450b89db002a02cc5758c39229e29940df819f0be63ba43498aad06ae29220cfc945139a06fc5578aac826b3bcc41988350b465a52059ca65049e2844a508a17118e283c60489cd15d647c435789db244a10fc0258c390efe171c0df8dc30f66148c54b813500ae2b0492981c9037e453c77088d516c2263449d852b0166440a09ac9cd037e2fcc24b91f11872453c4af85c709ca067c770869311aa2364334897d12f2226c1f39151026a3ff431241c989fe19cc7798463106a10c4b4a419f87d65f120c1c861141e302403388d5026f0f3cb6c40c3852e00c205fc4df00221a1c00a85c7018602fa08bc8d51a4e24b414740c3ad72556ca50824f236228446fe8a6e817f5ae400894a1151e2a1c5448a5b287621844ea8e23017e284450781ef03d6273461c89e51812524c4d68881175a22641c5857080d721644028c89127e1d846f58763187e22a498890fb0cee39641cd95ba802300440198001002203bc0358b1501862c0c087c63b1a0d030e0088033000201ac58a801114fe5ae40008b151912472c54e406b89be01ac061801080d7005400884df00d61d2c087803319125ae469a83df11023044b50406b8d0e01ac53f410f89be004408780c39a6a03bc01996b901863aac76f905c821f00440878ead0ec61f8a087c68709be004453f801500d7171c4308a11009637f40198c891541009640294fa80232bcc574810f0022009453f80150ec2137c0358117026e060c36587fd03361ecc275419b856e20ca0c1c387002a045c2e396b910c63c5c0cf8a11141e31941e583d107a607a44e68c3913ca30245a98ab70e964c349858b95073e0b9c8e3960d0372092446a413794fe347c4318a1118ca012c241411787d6218c508804b152e045c36587fd030604dc3d98eed1e2e17c407b83b7285d04de0cd87fd0d960fac1b6862f012e2694231909b095a5922095cab10822424a08bc863142230e4b5c811680d71d8400a83eb14fe04ac27f8bb3026e0724365806b1dda17c4217804522160104add952a83931a1c00a85c72d72067e4318f17142231941e5821103d104de00a83eb09fe1d840e485ef0b56014421885bc82571d8400a8a7f2d4204ac0cf87fd1a3e369c09b865b088e10c4a2587cf008104de1f5829921b626ca095c761039217bc2d58d1f00a2196c2238431289601043d994c52d7101461f586190d45009e20990128047000455d8aa52d220ba41dc812b1c0a42e462f81371426582422682a11cf224e41658023004e48bc83b8050821f0004008802514fe043c58a95d91e2e000458a809d00022c54b5c87b314d609e40358ead09e22a72087c011004a29fc08784df09d602763d996b90d961ff43d587a905521d7c78293df01390aa63d58a31106a0abc171410f8d0e29fc00a85c709be0aa4175874d021d0bae4308e171422273461c8b49229e220452f91f304e50aa600a86870b8e1eccb5c87c10f7e01acb508da704f2))) (q (q (ReplayFast.packedGroup 6 0x1b0c1bf83eb034200544318a0f181206ec0d585be8377218c5088c390826110a0b4c25111aa191443f40b783662efa04fc6410b6201c643180711a6d005657384df002200dc00a806f013e218c5088c39016e2b8c1e88a8f164a058c69b888310fe1eec183827f048a25d205bca7f10c60f4c576409f802a004401b8863142230e4037809f016e3aac3d98534827318ec50c8df1141e3024632865f112e4cd411290351a5a235c1ff40b783420fac29a85bf193d027e0088037002a01bc431960f016e5062037c787138e408a00ac03700de2bcc008886305c21d5400a809f15da0f4c53f409f8ffa1f1c3188383204501be1708011006e1d54361913103420dfc28988631422283c61c8b5300de2a3c17f804b154e52ec0838eab0f6614b42988b6f213614dc0078405013e5922083c1a10b7d01be4318105002206843aa801500de16fc4318a0f1812284461c80b714ee2a248e98b4b1186071480640b79422012c1e98aa080df1d5436187fd1e0d00de01582bd00de00dc1248b0d00ef0f445478d3f157900de037803700ee2c1454182a11562041c534407780221b5c15e803700de01dc26a83e7040501de10e8ad680df00dc15e80110dae10fc0378b1f15c6092458683d1151e29d4b0788630e8e543c5088a171432385c4d48c17118e276c6f8827f076e5a742748b2511ce280ca90825116c2400c804893b224101be57382bd006e02dc0088863142e276c03b839b05d60adc0818747060a1d1c431877f0d8a1f1c037801905ce594c20284c90e421fa41fa85691c4501de15e8037016e218c21f80110dae4e8c03b8a7f142230e43258883076e09fc60b8a191be21b5c77184e9087e1b5c22240cba54a28f203bc863142230e43258883274609fc5078c09143237c481a8225182e285c4ed88c703da2974c178a770e8e4a94771929f0aa64d3c2e885d9107e01dc1869273214902de21f8a7d05962b5c56d8a630e8e21845088a17141e286461c88c718122d4c6f88ee3272e5c74be7950d03764dac47088d52ec2243432782151c2e4d3c05b8168806f00ac15e80110dae133458f8ae304922c341e88a8f20aa218c8178d3f154e28445078a19157a305c61c89e52d022d4c6f883df110609fc1db969d09d22c9435b82511b36280c4b3898d2006032c2d981f3066a4dac09c8425006e1fbc12144e98efe4a7c2a785530d1e174432d85af0b62131a266c4cd09d204ae54182a10256218a274c011057a133436b821d09be13564318a191be2283c6048a111872305c00886d70c964e8c1128883206a09fc26a8a8714f24cc4990947511c24a7c4768553269e17442ec81670ad913565088c3924522ab210ec8631436232c5078c091422251461c8a7d05962b6c555821d2a823b8c9cb83cb13624c8438b864f11c24a7c4768a8104fa059c9d844cd95ce0af4431848f15a60b8421f80110eda1b5c26684df088a29fa266c863142228646f88a0f181230e43bf87c700de137c00c864b110618841db865b27d60fd426344c980321c843d587a90c5e19bc12e842f07ba3b52222ca111872359c325888304fe283c6048a191be240d41128c172d0211141e9864b253e154c9a797cf0bb201dc85244c780320984203842f16de4ce2247ca9714fe287426f410783e2041a15ec2bd0055025e3e386c5112e025c44d4403810a123a1e9ca11141e30e460483139dc6100a15ecaf307a60c4c0f68011057a218c5078ae7181206ac261caad082259a20d5c1ab1bd642fcc23412b98ca04aa256ca892b0e497c55b41ab935e1fa440188970cb6197c0d542bd81f65a845488a9f153629743a382bd13510f4e579831303da2b9c0088863152e283c60483d310c6128e50b89db093f2bac24cca65254a2bb21e9c3d300e50c167198304888b3b8c58c8403a1ce071420143d38cbe1f1c3628c2f112e025ec2384050fd22f0404b81dd11163da45b783dd075d0c4e53f88631422251461c831300221db42228249161a2af402583cb1a662d24553863b0f6618b41f585310a5a126423084670b0e19fc256815307a65922222c4df10c6283c6048a1118ca0c4c008804b088a0214095848f2cd22ab44d89586891f1db43e3848f0a5a2dba222d6f1088a1fa44d74445af4a5bc2221ca7915060bac53b96a1131e5c2a189c31314fd092e0f9824a86eb230c4738b608627137c17080110eda1084189808506ea12fc25b8b6f091e2bcc2228443193e0fac229448f8eda1f1c65b85311bd50dd6189801105c21db481f8af308860dd41f580b50bc50dd61ba876d207e218c507808508420b84221966907d61014c5c860d0a5a25fc2f544839d5618ec050871e88a703dc3ae444585c21db4c37431395e600442108863141e30245088945010a1db425e903f0c4e0b842218313109e1b1c1d584610dee18fc44d8897080a1fa41d788370b4e52ea221c863002a114c3b34313a7f612f43b6870710a606cc172831300d22812210c8631422104e0258a9686772f044f3405d83021beca5d80310672017423240558bde16ac02a95ed1f6a4ad40bf801d090e162c7768f3d06750d763fe82e10ec253ec41d835d1dd90cee2f792b50b560154af68fb51eaa05fc779801d067656520cdc7fd0d96498c3d4819b1e0a1a52008c0110055100e20188d4881347e478988e088073b6c91043f38e22) (ReplayFast.packedGroup 6 0x20bc0a98fe8825b06843aa852d204a13742ab40c3993e030a05cc0110046001c09491310d860dfc082802b10c6284426f807710c6283c26f8c09142230e40088023038a00dc04f87e929f61ecc78b8b6523f205a44618a96813f2d2c54b408f82f2068489887550d8617cc033851328b20dfa033c5f3007606843aa802100ce4e0c1b8834701ce27cc2968d250ae9019e2f987550d862efc35281510671001e00a8011004644c43aa86c3006e019c003809f297614d464f817f2a86023c020882f1fd2196c2c58ecd0b2e212c4a583ad080a585c50780b8813f001c0088023002a00dc033814700460054008809f0173218c015409f8eaa284461c84df24a21ecc64f888102fe0edc2368cf708e5001e00880230342005401b8067176644c43aa86c30a260b841bf94fb107605fc3d985a30082121c11781fd0d4a369c5d58053070a06cc2f58069013e0694003409f9422251468e8a7e80cf2ecc3aa8067109227cc073829680cf2ecc3aa86c30e623f142c584868047008c015405d850a06fc101802100b9008e01b80150d0e004436b8023025a137c53f80b9013e34fc3208aeb00ce2b8a05ccaf315d62ab42e386870dae019e1e588631a7e3c5c5088a17141e286c0b086450c8e25144c48c09119644d4990806712ee266446a859b04fa4d445608317017212aa0b0ca11141e286c61c8c0911963b846998b4929ea4c840338645121a05ac46a412d804600dc00a801114fe137c142809f27a604b204fc09f1555047e2a983cd253d025e35b8da880472bcc53f81bb006e005401184df023e218c508809703f22b4a04bc0110af6218c5078c09142e276c010805d093e15ec0bc809703de350a02ec1790df60a4402e411f806e137c08f816083af13b4569411f804606ec00a8011023e00444318a17141e276c604849f0d8a1f1c779809703ba1ea432d852f0b11047e3bd840305c252ec0eb817f193a047a0ebc77b193e00c40eb8236823f0b843b6877b0082047c2d18f1f1fd1080e2f981bf03021bec01094bb00ba550c3ee82df0b0601020fccc17181648ca0f7c42902f216a40f1d4bb0b3d0776779804126c20b641178c9f03dd058604f8ad28047137c00a8011037600dc0118015085200442bd81790ed604b44318a11187248d498183b70f6611bc3ba82df07e23a7c76881dd09621c2a096c28515a5008e575876b00460a14569864104061deca1882e1242a52ec3d98c9f0fd20fdc663411f993e1db41bf86c51039028e54f87451525023e0a3847280df1d540968734806f00ac0088037002a123c037808f014613fa047c01101fa111c3aa86c309fe09d442484911d0a1cac3e3827880df023c0f1806f01471d5442483f507d6346415e406f83c6007c5d980a30eaa1b0c0fc804105a60584109806f040a03dc2f8811f008a212c8e7421383fa5ce20fcc7550d86168c21882ab08c644c407b84930061078e3aa86c303c621241a182d683c716ac5d987550d86078c00e82191d0a01bc249803101ee17c4122846283c706845d98213008214ec0fc87c7193e1f6c0f14213a92a10c422b81fb01f1023e3aa808f042600ec10e84ff057b182415e421d82ee111c67d4213811e1d54109821d059a0b4c16bc8491dfe0fd2169cbb30d861d54020821d0146081407b85f1008a442c42587352b76252c1da42058eaa1b0c64f88350b9a25ac16982af109608141d642cd8eaa00fc21882bd05550a0e1468282857b1b0c4248fdc85571b0c231829901ee170210ec7550c12087402081fd0a762eac64f910b0be1087621887550c66118c07b8c9e84272ecc04780a30eaa1b0c2d585fd069e084c10e88491d0a124c0378031098a17c4122c4310a81087636183430439084e2fe85ab0eaa485c00d84d90a3e01040fe853b05ae1c0410940a381460aac121c5bb0eaa2ecc122817f04850aae3aa86c303023ed412280fd088e13fc0e88275109220a402242458eaa2ecc10a8243993e20cc41a85a92b0108561ee85a50afd028e89883eb042a028ca5d84ff26c22ecc02081e505b2051c235421d8eaa1b0c267839c811f44c41f585f301ce179c8129375011e43f210ac3eb0eaa3f14073844724a107163aa87870f8e3e4c4184037806e00aa0d5c9e50a1e1e3a01bcaf314fe00dc0d584de81d716ac075403795d6004400a81bb038a00dc101c863142e276c24c41ed94c61a2c56e41c58d8a1f1c00c85ff26c213243908ef307ea13fa0ddc48f005504ae3a3874514c1041e073853926e902de2108a7e81470fac2d184311fd20a6464f840d0b1101de553804b151d00de170877b29760ec464f817f0b4a0aaa011c7c7026900560158023161a005409540238046005401b8249151e0b3455e40378046005401b82ed0146218a01bc03700461c3431d88631422555c09c4023802a008c03b81bb09bd008e0118015002200dc3aa86c303420fac03784df03762a3c53a960f157a2b443a883cb24fa041c05b41bb802200dc011806f002a218c5088a0f18ca30e46048a7f062612b2011c015004606ec03bc077049106ee00a84df14fe06ae4318c650a11008e00a8011006e1b0c89883eb06fe008c1248a8f05fe2af41e58f1710c61ecc50886350096114c5534023802200dc89886c306fe0fac104801503560bac176802301ee118c431865b1b0906ae00880372262)) (q (ReplayFast.packedGroup 6 0x2f1c01881db060262b4385884f31861d7205bc097016d04365078b531422256c61c983720b20bbc20d8fe10732423412540e7a97e50945e4401189be2bcc0738011161e218cb4c8a9d156628445078a1b022a30e460488cb021a590a0aec8612d7628445078a1b022a30e460488cb021b4c7c92b93150aaa4a7a008c0e700222a7c55a95010776218c6318f17141e286c08a80cf1812232c953844a8023039c39f8861141e30243578a1713b661f450889cd187207ac50d88cb152e07a4008810c822b102c921410d955a2b9c1dd840b2c1208aa073c4df15d22bcc575815d15d6039c21f873f10c2283c08a86870219045639f8861141e302450b89db142227343578c3903d604540088ae681cf2bac073815d83d22a5a073caeb01ce1a1c39f8861141e04360ac8a96820f001c2f787e081cf001c1f5843f021a0da40738aeb10c6283c6048b4b142230e437e8a1713b60fac042873f0fd6041c0088b0682b3106c1778c0916a63d148e38c5f24a9054600382e1012a41fc0964147812e48d41079232825b1eccc0796b8822b025c4308a191be2283c6048a1713b6284461c8c17153e2a5454d836d153a61f46b39397135238fc1ea822511c1044600381d503961b72086c10d15e652841278a11141e2d4c6048a1713b6044458792b314d5044661c86fd02222c142f480c121ee474c177812c822330e437e8011256629a2086c0072942093c50889cd143237c447f8a0f1812285c4ed8a9f154e297454d8a9d25a607d40f8908901823b6c9cb89d5289a23843f481050ca2266477689a90cde0edc1e78111022a52fc548957f14820d2c23e41078efe21845088a0f16a630244ad8c39020e2c3c581841d272e474c1778fe11fae106c5a081f3211a24144978960820f001c3bf8861141e2d4c6048a111872171c37e8107076e0f1434c885305ca043458285e90182474c096c66304b504364308a1118721bf45078b531812285c4ed91f50d25041e4308a1118721bf45078b531812285c4ed895b135222042aa810721ee004446e85e913f6198c17791c70ff22d2a083cfa7021a39fa073ca91153e2a9c54d8a9d0d5e1cfc4308a11142e283c63289cd1872276c60481eb244a3b6ca2681050ca226a4af383b71dda070400383690d32039c4258f5d08020ff4b4d40e7800e0da434c82e110a61a04a5f8af7080e5a6c59a82328173025c58b8b03016f18ec28840978606001a03ec3db1dd501de32d81aa80e3491c9b440359c9a00d2033ceab26062b5a031c4ff0bf20102025d873071a120a003c2b9000d00560e483c524b9004661c90f723a61a4a003c02b00960054003880500221b0c3aa805d90b2056415188a8802b137c0038a7f006603bc00a813300e2218cacc8da8802b012c00380ef14fe0054008828500c600cc576810717fa211c4318a11187225145568b490f66156402e40638096001c00a8a7f016e2ff442485f310c628444a28aad0bce01a41a0404b802a001c53f80ef09be2ab45da8d3e806f18ec56b4023993e3bf401840158056137c00a80070ec600540038a7f006603bc0258023006e2bac099806300ee2992031cadd14a64bac537403795d603bc09980371f6a04ac04b8864806f00cc5764023809600540038a7f006603bc008876d182202e46d38067006e008cb12806280cf0b84845807d2851012e00a800714fe00cc0778011050a019c576804b00bb2bac0958865143223fc5078b53142e276c5088ac1149229941c682e730e607c48eb885500263fb4a6785b91cfa06d45a1404b80ce00540088285000e29fc02e8da701ce2a7c5648a6d00965bf2073c5f31a56039c37d82bf189e060402e8033050a2bb407786b7025650a423783b728b200c4bcc828714ce55cc16185e726ea079c034818d062225244a189db16a6280438d885d0b7216dc2bb8a97116e0e02033c01500220a140038a7f00ce02e4083c02315d502e63bd876d08562ff42bd94bb0c0e22840f2402395822a5c0118a48811f1d14560406785c21db469580e70461005626f8067002901de17391d6802b001c00a80ee80e31904038406789be001c53f80671dbe1082033c011000e03bc0198a7f15da10fc4498067084201dc04787b30147218c050ca1118723aac573408f8eda10ac019853f0c0e14e44278679145101de210838715d604ac5738865143237c45078b53142e276c5088c390c76239c6df8ee116c229944b482e730e602842128b7680cf29fc2108aeb0022001c077803314fe2bb435b88631422285c5078a1900ce30e44ed8b531be23b841738ae714ca1d1ca9081f11aee1c6c2bb848280cf189c215876b01de284461c8ae70c763aac44187b3076e181c2968ed080c72a7c35b8a9501464ae201bcaa115ba018c8a3402380962844a9140078056001c01b84df002b005405881d6802b04cc01584df14fe292456986413091001e0088023002a001c047815d00ee06840108066811f001c008802303421d5400a8513020e01de579802b1772319453f850909bd019e03b817700cd01de89887550d862ecc2f992e102fa327c5df8031051620d2003c023002244c400a800702f2023c03b857b0852078a03bc02b002200540118007011e02e40a388631422283c60484df025a1fa404f8076825b05e401d803d22621d54061812d0f663c5c1db847308da) (q (ReplayFast.packedGroup 6 0x286c4658d1f00224db43fe8835058a3dec55640a5800e0044062822710c628445078c3918122d4c54b8a49014a12ec07482ef15e62b9cb628aed1696244c8fc826481d31d7c3fe87870f8e40fc4a591a309ee20ca062c01103422a5c052c863141e2d4c6048a1118722bcc5738ae926be1bf48e9930b21ee106c8e38b61072d023e2d8896c802716ac2fe94a3078d004626f80c50022023c57540118022004c07480a5050a03bc4318a11187204565568a9728722b4a074c013002203bc5568863142230e4573863b303103160098011006603bc06288651422285c50d895b12be276c4658aeb152e2bb45608aad071a5aec1dd829d11861914323813116c503160088013018a02940778285152e2b4c32096bb1559031600880ef152e2ab45da96ba80c3542c0034013802601843a38aea80c3001c0528f8f14c9012e113800680272bac00380a51f1e10fc0088033009601845768865142e283c54b88c713b62d4c560838d149261cc1c08a65083207c400983f880c3004403080a5006603bc142813310ca284454b93c315d9018600380a51f1e00440198a9715ce21945078b53142230e487b8aed070229940f880608097001c008803300960df457688650d6e03a4507404b800e004401980ef044e2bb44328a11142e283c50c8a971872276c5a98df105de2b9c56090f70095029600880332d7202940ae811500665ae4062416ba63e0f5a0aec865002200ccb5c80a5027b284461c85e5152d045639f8a9f1b1e2ad2062ca9d1b1e2aca061d6b910c2385c508863b18722ac44138a9a814b0314a5080110882304405280c318390316432801100660294aad80ef018a283a074c01101de031609980c481bb001c1b481810d3e1a32061c0332d7203bc61c8066814b2bac0038097087e0044019955b2d7203bc06194a1049e08fc5088a0f0c76191432389cd18722d4c440802d0786236448d80e9014a0df406e8bcf286e4382074c9e5139a0e241c589751fd616e43098795162249bc53740c3800e004401996b901de030c220873f1822089c07480be8187001c04b82e106d2004421f80332ab65ae407788611c2e284450786450c8e273461c8b5311020edc2358405005a0f0c46c891b21c250dc5e78ae8814b273458185f7014900b604b8a9d03d6477a008c0070186092401682ed056e00440e68cb5071e5bc40978a350e8a31941088dab063a0ba2061caf3027a00b40088d1f022a2a7c55a80c307760bbc0ae8adb0c8248d4268970f1442256435f878d1e85057617783bb050a2b240ae8b1910c634f478b88c318ca1914072415d800e1dfc65a86bf14da283c6cf4115827a057408a8a9682bb00b4556411590c6102c5088a0f1436045461c8c0911964c7c62591350372107498a855516c504f6003802d0022057409e8b1f154e2af45718d1f05de594c53a8cb5164a05ac6398dab15a20a6c52c416b8d6e0bbc1dd8a11141e490c61c895b14062d4c98f83910b663e14128819728b904f6575802d1a3e06640b5813d033302140ae802d002206640c6c0070f8e1b1433787a9297e214c1fa81d3221e5684382416b97ea30245a996f12b561c4428097a4827b0634343802d00221b5c4308a17141e276c60495f502d61adc6b79257244a04f20b5d68f02d62a820c6c15d005a06345538abd07d2531c431418d805a057400880c3000e218c5088a0f187230247d496f10f661fa43f58aed0d8a32d43d587a9055254543b58f0482bb2bcc003802d031a00442f68863141e30242e3815d196a12220aec02d10c6286c4658a1118721a1c00886d70256057454f8ab52a0229b4c02931f022a0b24abd415d952e2ab4205815c831b001c0168011031a2c7c5538abd161a347c17788c52ca629642fd8a74831b00b400880c31a3e063439e81ab097a40fc4318a0f18125d620d5c007005a030c3a28337174a2fe20c6c02d0186347c00886d710c2283c604925711321fa44d797a502d7057455b40c3953e2ad4a808985160900b6003802d049203ec15b80111f1e425c081402d805a2bca030c861142e276c1ba96652b92567a016c007152e004436b8f8f00c200b409988631422283c60b8c3918122d4c0dc818d0c8243d498192350ba2154c0d2402d800e00444318a0f1812021404f87e9018600b41f6809305f237ac2f584b7297e2f2437c88528187001c0b584bf096e030ca5f86ff1792177c379416b800e327c234816b1c3617aa0b5c007193e11a4271870880c32a5c0308863141e30245a98b4b07e62baa030ca9710c2283c030810d8d0e0562073c00707d604340438c9f01ce17ac70d816a81cf001c25f84b70dfe039a0b5c00707d61c242f58481284a16a422a913a821b001c1f5817f07da024c09385eb05f207fa043c007193e3134296884f0d92386c2ed85eb0df22f2a030c007010a21845078c0900222a5c5a587e915d61fac0308aed0d8a1f1c33787a90f5652fc1fe885307ea0fac887825502d501860038aeb010a00447c78a970ed6089c08686c50f8e1c140308e0b03a60fd404341a587862354453929e810f001c36287c7060240fc742870509620d140b081d3010e1164b24412b82562b243a88a6c831b2b6c393921c82d7587c82984c0821b21845078c09083a2d4c5088c3907ca43dc8e99397168224144978375256604320b0c007193e) (ReplayFast.packedGroup 6 0x363c086caa90e962aca078c0f1038e341c0b980f10146071c0888ead10c228444e681d7087e30e40168a0f1a0e04340ac40d5800e0dac20f818105b20b7c2d2846d0082053c22380d503a20234bd441d781ea3d3a0acd6b910c2284461c888107860f144e68a0f18120fa4aa8967707721ac445a81e28223001c008876106d203c40e396b9014604444318f1714220edc61c95e702b20666aa8874b2ced044600380110ec20da410480f1087e071cb5c80a30e1a218450889cd187200b444083b7078a0f0c08881598d1a30ac3b8801f02f2436472d4111812e5ae44308a11187222044e68e1707720fa4aa896771e8e12840fb40f18146056475680f1087e071cb5c80110e1a218470b8a11141e191c32289cd187230245a9802d11020f0c46a8af3037206640884159800e004404581c72d723c5c1db83b281e303c40518ead038e5ae44328a11139a30e42e3843f1e2e00b457981c72d72056470b40f19a6a001c1b483eb038e5ae4051801111020edc0eb823b01220df4abf8b3526fa17aca5f90db0eba121430a8299043e03c4a1e41598786071cb5c8861141e2d4c604811900221c3408881e52d0a056476d87f10fe6193c5b141e5878621845078c091422273408c86b103c70554b9291d32ed100b6b5c95e7110204645508a9d0d625c9401641d7800e028c00f81c700220da43b082e12a3608f40f381b310c6284450789cd16a6075c58b8ad1284e2c920ebc1c70146075c7f081dd95261d2c54e41d79fc2073e550930d1539073650c8df1141e30243a0876515ce0ab409c863b0e2e40d469641c78efe0bfc0b58bf4831f2b8c09c8ad6806f190401b416b96a63024008870d02222a5a09ec7fd29f5045600387fd011653ea088c2ef038d041eb5c8763026103b60c7800681c70bd417d40a5800e0fd40e58f648147004405185ab01c602944028d0b0a1643ecab992b5086a051411140a58222001c008875f022a35a408380e3014609e407681a710c6284409e80a51bf6125c09981730391029661c96b9014a05acb3d413d800e038c00880ed10c6283c6048115034e007405182790b561d7c09e8af30d863a140e2821925963d2401883f508b215a2076c0110146038c13c875f01da04f40e2c0070d8662b2076c007014617f400880e3022a09e42d5875f027a1b0c7428dfb204a0d3c01881d301da07120e4c8631422305c61c85d12cad03b6003817d2f061a8c0e482e3106e2ecca0e80ed01b20c7c09341c9807e00ec24341c587ea06c622c875c827b5ae409e4115822a04463d9811082ef001c2d585fd063a0dbc00d8cff0a3e15840cf4115800e004417e81152d72044207fc3d70c8203fa088c0e30279035e00385ab0ebe17f41b7801b242e50241bd84d702225e0c06b4115820e038c05185ab00221d7c17f88631422283c61c8c091e92196c08a860505ba1ff436586030f561ea408883bd07fa44cc01888490c15041e00380e3014616ac008875f034217bc9f794bf03620714083830f02ee00740d3820b097243cc0cf4177800e05dc149829522e505de003845d0061041e00380110146038c0d881c503425ae42d5875f0bde4fbca5f8d1f020e00740d3820b22e20d6c25c8177106e1ca442985df27221cea0bbc0070b561d7c2f793ef297e073400385ab0ebe17bc9f781a103922bd2083c0070b561d7c2f793ef297e075c41b8bb302ee078c00385ef020e1a8c0e7865b03ba45ca0f1c00702ee17bc22e86a30062196c0a6846503bb0edc1d241d7800e02442d5875f0bde4fbca5f9693299607261718107109234620e2c1c5039209e20e6c28d051606ba0e4c0070ffa1b2c2d5875f0bde4fbc3e58eed27da2124899834308fe48f20e2c0070bde0fac9f68eed04f106c600880a301c62fdc0d887e90383001c2d5875f0bde4fbca5f81a1020e1b3c0fd86290cae212418a85e315ea13f491841b1ade22bca088cbb329860102028c0070b561d7c2f793ef297e24641f580510bce4fb408384472c0e044413781fb176606c416e8289106906fe2d5875f0bde4fbc3fe8107000e1b2ca5f81a103f6195c0e58849062a06c412a8af48377111c2b541b5ab6e2a9a09ec13d10c505ce3208ad2825317bc2d592b5215a1aac0b9848681c7028c0088763000e00440518227028616ac3af88631422283c61c8c0901c61b0c25d98ad1d0a0074018821902521ecc43f8fe90cb606ac3208ae30e4e226a0d5c0070ebe1b0cc568e85006205fc0a185bb0b4a2ecc02082d90f1504a6003875f0d8662b47428031178e334c0bf9251204a074c1918f9a81c7001c00880a3044e050c4318a111872283c60480e32d72579c78b8119076e057400e8a970786065c09485bb0c82191456e88d515c606668fc809e832f1d7c5d992511d160c3c16c82df006201042b0859c82bb001c90a85c51855038e0a187fd09ce038c3d98eed10fe05fc320822315c6482c54a4143800e050c0459430814b001c5508a5d153a1d34bdb40a3800e004405280ef0066028c09887b304da5ae2098c863021730ec03340a3814a00cc00881a12d72028c07740e99a6a03160858eab1561029600380110ebe029468f80c510c628445078a1b187230244658fa9152e1ecc09886c305fa62b474280e900622bcc5568aed020a317c1dd82512c121022098c863142230e47d487b3152e))))) (q (q (q (ReplayFast.packedGroup 6 0x23e0038f8f011e2bcc07fc007044e110442f80ff15cd023e008808f06a6290207fca0f18122bac9cb8a191be228444ad8c39087e02c454b90f7083a474c852899720de0bbc2c740e98256217c5738c65016d03265088a0f181230e487b91d32d8a0322072c35114d1032643f81a51105023e0c294e11422285c50789db1812023c051c3531499023e1a991d3187243dc5288a4f272e21da033c76b1d3501762d08801106d016e003836905b50126003875b05a9004600884de805b16c432f863710c61e0402d4011802200b4024806f100a1d54361805d009203bc03380e880df001c3d982fd2aa50126047806700de218c5088c39009203fc43f40498022028c016808f009201bc4318c6500ce1ecc6fd849701ca04cc0e4406f800e00b4051808f00221d54a41806707ea03244318a11141e30e46048b53036a5bc47a487e90cb601bc0f38fcc8193001c01680a3011e00443aa94830092019c3d98dfb2c3e218c5088a0f12b630245a98d1f01922a9c5928ae3157a230c1dd87bb05de35ec1c98157187243d20abc8bf311903261fa83a2818751ac2e5408f800e023c033802d00221d540e291310062024c0618d35000e031444083b705f237ac2f5904d0481030e0038011005a44c43aa81c50062024c082808f0146019c3d982fd0a5a52fc68f88631422283c4ad8c090b960904579816b152e0edc04f87bd019230e40b4408f800e0fac008802d01461d540e28049226200c404985eb096e218c5088c390362074c17c8e8d204901fe00385eb0bce1bfc25b843680cf00b4051801101ce019c061808f01c601fc3d98863142230e49818111957e1d44531407f800e0044051802d0eaa030ca41807f011e039c03381070d861c0c2e1803d007657f4100873510c61fa45078c09013d041e53a875115a1038e00380e3193e05fc1f680e7004203542dd85a500820b6423784050446196c4318a0f1812226c083408f800e0044051802d0eaa030ca41807f087e1b0c38688631422305c08880370262063c3d9808e8223001c05180c3002200b43aa948300fe218c5088c39022205b443f4111800e028c0618011005a1d54a41807f10c6283c5a98c091422256c0248aed15e61ef43dd81111a7a2a5c20d8fd716963d141e28c5f0fe604ec5b14111800e1d54a41807f0092055c1b64067800e004401680a30eaa030ca41807f00cd041e0038755290601fc57940e38eaa1b0c381961f020d01fe00380e70eaa1b0c42c80e280cf025c0038861141e30245088c390186004401680e70146012421f8111038e019c70b88811d56191c3208645076e2b7455f8ae3152a298c0dc83c300fe05a452391f906d606048218898838f0044051802d009204444308c650eaa030c36187b30e06125c07281331c1a2b4a072c5550c8221f456e8ae3152a1c9c3de82ef01c904464308a0f1812284461c802d0146004406180e70042044470b8881076e05b406a80af0b76170c64f817f0d4a1aac32d882f08de06ee202961482db001c01680a300221d54a4183f5141e2d4c60483e906da3f845a58f4503ce1fa432d806e822321845078b53181228444ad80c30022028c01680490eaa10fc36187b30e06125cb0f81070222055c4d483c515da2bcc5a5825108363f5c1778783120640aa0abc7b30eaa1b0c381961f020e0fa485b887d08362d2c17794f2822321845088c39152a2a841b692d90f7a03c2083c7550d861c0c0e285c3088e05e40dd917b006103c604b88611422305c4d4820f0bb1039e00387550d860bf416a81d91e223fbc64f40e38612080401d83a9085a41aa061c0070022028c0169131178e1d540e2803101260be46f586c3018617ac87184b72a05030e0039131178e1d540e2803101260be429694bf2962030c2e1817f0b19030e00387551bd607148988031012602d42f3406b800e44c45e38755038a00c404982f91bd6039c33e85e706d602d2024c755038a1ff43c39023207e0ef494096370e6900b6051806b1d5a030c03580a31d5a00b407880ef038e5ae44308e171422191c32289cd187222047368049263e0f0c5548ab314be23649868f47036e126c7fe80e31175012600381c7005a5ae40518ead10c2284461c88811cda0edc4e680f101de385c322864715222a4c54e8a5d039e0f347a381b3036e236424d8ffd11760bec1728049009e45cc05e8a4080d700b40e396b90146044403580c3805a071c051886103462842035c02d038e5ae40518111002203c401680ef038e01ac061402d805a03c407781c7020e0042056c76302ad00b600380a3002203c40ac8ead0b8e10fc07781c72d72218470b8a11141e2864323863b0c8a273461c8b5311fe00b444083c3076e236445f88ef12222b9c1be8d2b05de05b40f181e503d2101412380ac83d32014a6d95730d360e820f2cead0bce178c03484971e8e2b1c535834b149d078e04b8acb14a620845374159800e022c01240f1838e028c0788159183a068eb5c89cd1872220473681a307762aa45598aab0d6222d20d1ca9d0d62068a0acc0f1038e5ae4051811102b203c40e396b910c2385c5088a0f0c8e30e460488811cda17945538a9102120f340b4415981e2071cb5c80a310c63c5c5088e6d139a30e4af381592d92075e00383eb0b8e1ac47a38155092e1a1c0f0415983ba0eec086411183ba) (ReplayFast.packedGroup 6 0x104415396c1261902b60038001003202b4062c25f27d61b4c96687cb0d0502b600380010032005431e836f05ee0fd402291cf18ba318421d814504c2053c203813e813f001c31e8ad280ff554439f83568097001c00092cd01660002022c00710be284461c8001076e4b3405983a6802b001c000847b09be001c00a836b0002628c17b83d906520654bc184b5169e315405887db009637ec09580c9000e005400083d905ee2d3c1b598a306520654bc184b50fb637ec017832707de0fd404288528043305c61c8146802b005402281b5000e0004022847b002a31541ec80b100960084756807f083e035c7ff80d4808b011426f4083800e16c400083d905ee0bfc09e89630f6628849814045800e00041ec8083016231541b5868d008a01fc043c29f15d101fe42f8a1118ca01fa00ac4df000e000400a847b18aa0f64058804b00423ab44328a1118ca01fc20f80c901a901fe61c89cd087e00041c3804900223ffc0b68ae28093025caf383a72aa259dc08c90b70d6207ac6b591de802b001c0008c5506d60f6405880830d1a011400a84de808b001c17083d9186610acacd401595a608244318a11187200540cc80450881005600a8fff0021005604b8863142230e44e683a72d72579c9d195510caa194c50a861a8023001c00083d900322d349f58af3080a0fd4aaa865b098d0006008801504a6004400a91dd000e01242fd8011067e07641678015000203bc3b68cb902be2efc59787b31fde125c1db807f0c82221451389a3219d01fe00a95b30021012600a801123ba004400a807f012a057c00080330092001c03f8011002a057cb5c86df002200540af800101de03140ab8a2680ff001c008801502be0004077803300265ae431e80c5144204cc9af901680930054072402595b61cfc56c4015802a001c056802500923e3a012c001004a0044056961b01de01fc04f80870c8216c4019876318225ae412b8d2f06a62912012c007002202b4b0d800101de01fc04f80870c8200cc17096b92bce03cc513873d0e7e268c12b9233004a2014034830f1d8e0cf2056c0070106027c00080ef006602b406e8f8f01fe03ec0b282cb056e084415082ef069103fe220800101de5ae4079c10b10bd027e0038011013e122c7c7409f800205640008011067e00ccaad809f04ae01fcb0d873f2d72001c1708ef91b1602841db81b310a2212c3b882331e6e6092050c0071df24d146c5409f89be001c00080332d72020c220809f01de028442f40e782a22aaa06cca6306ce291a06bc35114c5031e218840d04e901263618048813f1b7c0034095869a0432029c0070ec25dfc06b8eed02ed000600880df000200568e880108003001c00a8011067e1d84170800100a6538403f809f003e025441d883d176603fc0458179015e44aa04fc0e701e6057490a83b70fd2027a029c00705c21d84041837d21161a345e385a91d8e2ecc0a981d0800300040e34045abce21fc3d9813c8003005407381c909be0b84008833f024e06a406c96b9008a00043f48bb300a6101471283b7074e289c5108c651812217c5a581dc80a722646638a3503323372000c001002a0b843b08ec6808b06c458b4001800e005407381c909be004419f812703520364b5c81a50ec22f1c0ba830f033e0cf40ea8cff00d25e0c0298f5d018e1b340fe846d087a01140a9814b04ea00045694175800e2f1c17088370b5a00fc86c826911d605ecbef803081b3001c1708761027a4f947768bc7011a05ecab48bbb01b20cbc7324127800e005407381c909be0b843b0808b022a073c41b87e91766001c30b812715e6001cb5c8175096607820bac007297e55fc1db809f9102331404f4127800e05d40488bc7067a38940a58126839f001c30b8091039e0cf42d6817b21b22eea0e7c0070aba07820e4c007044e071e0088353149106e69478006836b0d4408141b1964a2b4407a8b94834b1cb400341a3896a37ea0c2ca110303565c569416dab2e05ae05b8ad6802b005406f801082bf0d34176415798ca0d3438a415186c6298a096ca4f06ca2aca074c7a90f560aa41fe842f02be5452072c1a319c101fe1a982e8802b137c003801100fe00540728f710162089c1be812b01910396003801500fe004419f8f712d4a089c0c0802102560354c058471178e10142d48d432aa90356003837d05b2023c06a978703a1023e2188416802b001c0088f8f011e0394a7082572c361cfc54b885f1422285c5078c3913b6302400a40e5800e023c7c7807f0162089c1be844101933ffc569408f800e3e3c170807f00220cfc06494e101ca03a42d58779011e095c6ba961a81ff001c5e3914b18564364160941a81d3001c03f8f8f0192039400882e1067e110400f885f012a28444e68c3911020edc615877102f2436421e8c85058208cc22f81b32ab61bac57440e5800e0b843d99431003e02540a88447025903260038f8f05c201fc008833f044e0df4845868d080a0edc5e385a903a2196c223812d0749023e5088a0f1872302444083b710764c9c235408786a6291a03fc007087e00440478f712d4a089c0748007011e03fc36b80111ee2089c095885f142230e40728a191be25a94058843f152e283c60491d321ee2bac20e9397214a265c19f80c9000e0fac048800700fe19f41f6808681ff0044b5280ff1ee1)) (q (ReplayFast.packedGroup 6 0x507427d8dee8037001c3b58e85315a4b3401880f7011a0be4bb5401789be006c00a80b1000201940168ead23ba218450889cd01ca005c07a8ae31e9e3ffc031401781ca006c0168ead00ca02c40648ead002a47744308a11187200040608ead002a47744308a1b1196283c5a98c09142e26245088c39139a1a1c00080632d72220408c80c70ca6027c3868017156629ac56395f116220f34208812f11b200a446a8c5f130226748fc859b248e04ec269820d08a1005e04b8ead002a47744308a11139a000403196b90d0e30e444080c70ca604645078b531812279460b80b1019a1724055862b233a06dc13380172336104402140e580ca001c2f980e680f7001c1f59702805b019400d802d01d600548ee80e502e601ec6f040eb800e01942fe80e78122421a072d4a10162032206ed4a10c820f5c3228a6315b2039c56d856f13b2060a016c065003600b457940d5962e30e44e696b9164a3d3c2e486b1013639bc920918e805b00548ee8863142230e401684e5013e005c43f95e70f6609e200bc01523ba218c508809f0e1a283c50b88c713ca30e44e686870002018cb5c8f17002e033e1df8ae8802f0464b5c80c70ca62ba45a98c09002a477405880cd233a236401488d313fa005c20880531132317c53790f10ff103360298ab6813f47744318a111872000404f80c180c6579a04fd4a123ba218c50889cd141e30e400080631c425ae4aad97370b925c946c586e903d619541fd88d880ff4894293407b8f6609e4b5c406580360054058800100ca3ab403d807f01e63ffc3d996b9013e2b8a03fc07b0036019475680150002217c5088c3923ba01fc060863b013a2c32060c87f2bce1ecc0cd409d802a18ec0708ab080ff001c00d806500ae005403d91dd00020bdc5da8d3d076e45ccbe083ad28662244a9e887880f7006c0328ead002a01fc42f8a11142e283c50c89cd182e30e44f288c718122d4c6f8807b009a477406a809d1a0e0e9c85b80ad80a6554203dc01501622c5c53a8abd0e3201ea03fc0070002006c0328ead002a0bdc1f5885f1422283c4e68c39181247740f0807f092e436c04e829908ce220470b865b00323d3c04ad5f103ae5d2a03fc00700ae0fac04881e1010a436c429829908ce4bc4a3f814d0cfe16048ff406580ca2bca03dcb0d01820fa457183df110e26a499880cf11aa23444cd82170dce06dcbea40658036019400a91dd040d019600a801b005a4774026809d1e2e012c4318a11141e273461c89e518122d4c43f9551216e014c3a6817114c5014e04b86b110fe046400083871e8e5c940f5802911ba477c4ca8935082232fc0978547054e1fcc147404da3ba528401c80492d724e8c3a7404980020314022403990be28445078c09142e276c61c8aab14c62b640738ad715b61c5c4ec856f018202b4349402d800e0faca73401b89be0194016801b000e000417b8919002a02c401c80e5012a13b201cc0b11ffe001c00082f712322b4a012c10902d1006e003800105ee00b448c80650162006c01c8fff15c5006e00387790b5617f400d851f092e014c00082f7123200540128641219e305c508807a8073001c00082f71232014c10480150162217c5088a17141e286c61c89db1812232cacb8aab15b22b6ca7a919d069a00e2016c00700ca0dbc058800105ee01340168b17161a2b4431d874b2caa3ffc1db918515c500b60268065002a01fc02480950316039401693a280930134032807f002a0824058800101e601247ff87b3013f066c066407f800e0dbc00a800105ee4e548c28cef08ea072c1db807f012a12a40c5407f80020f24b2a404d80ca2bcc00380150c7a027c573865f009a5ae46378a332ba901363bf865f030e0134556406589be01fc032808701b903962528ad881bb001c00080632d720bdc48c868704123be442f8a11139a30e4af380c701a72ba4055c0970ca63be408c861b0b9218ac24e85cf015609ec06996bc818f2b6432e815480c7001c17b8019018a0fd4233806307fa0ad2032c007000201fc1b7801500361de402985fd0b56485c28f84cb090a031c7aa80f9039608e40f380dd162e0194738831881bb5ae4029825900a6556c3bc801b0bfa16ac28f8497242e132c42f8a11139a1ba4587955f180d031e003877906de006c67f977f0062014c00c80c701d501fe104801500fe037457980d5009202540cc8d068093025cb5c8001070e217c77c8a11141e273461c8b530092579c1e783cd2aa20ee41a68411054e1ac498697252d81035600080c5008a02540cc844110c6378c0cd40c5800e00640624045800e217c5078c090002006417b83f5008a0c848e78c5d080a318421d889904c2053c3f480d481bb001c1b7801500020bdc30b9185076e4b3405996b901af3be404a8f16819b110442f8a11141e302450b89db18722aac56c8abf15ae033456d919d2616541c38b935b289a02b6bee814880ff2bcc003877906de006c67f80150c7a000417b80ad013e012cb5c807f042650241319433076e037c78b407f80fe579c5138c6500f72cc403d8ab28097001c0008019018a001c000801905ee0fd40258321239e3174630843b04c2053c3d280d58f4e101c3cf81b90c5d02b60038097002a18f4104809f10be284450789cd18722d4c05696b92bce359caa886550ca60ee4558919d069a) (q (ReplayFast.packedGroup 6 0x7640d9822b02aa01ec3688f3f0a66125404280ef0396002c01e84e1062a217c50889cd18723aac05f8bcf1609029eaad8013162e2c44aaf812d014d02664308a110132178a089cab31a9a2c4203dd6b9006601ea058c19f03ed02461b2811280f7004c048807b04a50246104807b15d62ab4046caf302262ba203dd6b9000205e40f481d903ee0214090406587d60004009812f00c605e4059801902b206a401883af012656a2016c12f040207ca00bc1930329005609783eb10a5004e26f8001025e004c0168017002a01ec5fe8c89108e02340958064811b17f42d58225193e05f43554065802e000403d808d002a04bc009802d23ba0194077407b8002005c00a812f002600b48ee80ef0162218c5088181000204bc009802d002e024403d83091bb644c49c1816c80f72bac573801701de00040198015025e004c01691dd10c60d6457686b7025628646f88a1713b6284461c863b1d56239c44187bd14ca2ab4493807a815301bc09840078152001a04bc0970c3508ae3428006844f143400342258a86001a111c51b000d087e2348006843b14a400342198e46001a10bc675000d084e34c8006841f1af4003420d8a2a001a105c24d000d04860908006840b32d4003420392ca001a100c739000d07fe3f0800683f353bc00341f791fa001a0fac3b3000d07ce120800683df10b400341e985a2001a0c4c189000d079e140800683cb581c00341e390d6001a0f0c22d000d077617c800683b7334c00341d98782001a0eacf91000d074e1b9800683a30c0400341cf9c36001a0e5cc33000d072639b8006838f509400341c3989a001a0dad483000d06c619080068117022c00341af85fa001a0d4c401000d067e76480068337435c003419993de001a0cac0972d810636b538006830f025c8ef4185a6fa001a0bdd7b7000d05e6198800682ef07840034175aed6001a0b8d68b000d05b6ab7800682cb06bc003415f812e52720acd2cd000d055e967800682ab3dcc0034153941a001a0a8ce99000d053e62e8006829b32b400340938126001a048c091000d052e5a6800682930c9c0034145812e070a09fc32d000d04ee1948006825f0bdc003412787c2001a085c3e3000d03fe1ec800681f70c9400340f98646001a07ac1db000d03ae0e9800681bf075400340d783b2001a064c1cb000d02ae1b4800680f754846bb87ed0d81004e26f80171126000403d808d02c6322401980ef002a004c8ee809da9425ae4aad824f047e284450b86410c8a191c4e6897513b6298c56c8adb15ba5c749868f4d05e6323423b92708027001c00b8033000201ec0468c8901de02c41b780130882001c00082f710be3ffc5088ad92f6e2b72046c007263a2ff203dc4df002a005c01980ef2d7201ec06f813080f7001c00b80332d72005400080ef05ee01ec8ee8f1710c60edc5089173187206cc75580bf14d23c94583407b800e005400082f70c7a253c1db80d680370214030401789be2bcc003801b00020bdc00b802d002a02c403d873d0256071404e80f523ba520c4318a11030202341fa8dfb00c616543ae409d800e005c00082f7005a006c03d812b0d861cf40e2801501861ecc3ed808d31460cfc04e8de080f7000400b8015016201ec05580eb019203d600382f7012244c4966824081d7001c00b80ab0d861d54c56807b0036000417b802d002a030c3d987db31460cfc04e8e168157001c03d801b00020bdc00b802d002a47744308a1713b602ac04280e501d3141c57640e5800e0bdc36280792d4e2b0a055c01523ba21845078b531812285c4ed80ab1556298c55f8adb008e53d4be781f129522ddc42082f3104902ae0588ffe80f7001c00d800105ee005c016801501561b0c3aa98ad011a40946fd80c303a601ec1fa961f00c61d742f88592811b001c3e38c9f07c603dc04682f922b9018603080068157001c00b80150002217c50780850986018606283f51c21011e2088aaa805b001c1b781d9059e018200dc007002e00540588001063a0d6401685fd0b56006c072804714ea2b8c58f87471ffd011e0038001002a005c01685fd0b56039400d8359063a1b5c02380aa81cb001c3b5831d0d8607141a78e85259a00c404682f9001e03943fe976a81cb001c3618e85259a1dac0e280e72ed5011e00a91dd01624d1c06080e5008e218a073c0070f8e1b148e2830128e1011e04b86410b6200041c38a11141e319460b8c3912be30249819235266253d413f804681cb10449a340c194c61d1c56d40ab800e006c00b831d002a47741ac806581620614430404798be51d494f832b0aa615242eb91ef008e345a00dcaf3000e000400b802d015602142d585fd063a00548ee876b06b20bdc0328863141e30249a384111132226c3f4865b031a131400d8c9f0d8e1b2441b846105060b8c15982af076902ae3618063003501960038001002e00b42d585fd063a00548ee876b05ee21845078a1b1812232c0328015155901962088cbf1132196c3f484c5193e20dc162828308960edc6c3402d800e005c18e8015000247741ac80b1005a01942768ae280cb001c0008015002e00b418e91dd06b202c44318a11141e3024acb8796808729a43a38b04805b001c18e82f7005a1f1c36280c50032019c07483f52f061aa4779402d800e0bdc00d884d0d8e1b241b084612c92) (ReplayFast.packedGroup 6 0x10fc006885f1422273461c80112d72579c77c8119009e0154010864515b22b7401e8a6280ab004c0068011009e007400196b91df2217c5088c392bce04644e68a17118e10fc000838700aa1a1c2dd80c70ca6061c13b827b032e18ac5278a6b1eda2b1a02ac00d0022013c00996b91df2217c5088c392bce283c5a98c0913ca27341dc83e92aa23dc4029404f8026000cb5c8ef910be284461c95e70232000407f843f070e1d840558ad3034a0084329818704d605d4c1e80fd08c206145d986cd1e7210e439984db190a078a008c00d00021dfc008803500c500463bf800d087e017c008404582960dec9b0400d887e000c00696b9008a050c42f8ef9142230e4af3804f2d723be4000838710be28444e68c392bce0464322818704f62bb49868ae8809f217c50889cd009d0116001800d00725ae421f8001070e217c77c8a1118ca273461c95e70232011400680030072004c42f8a11141e30244e6801d000203fc09783eb00aa10149b0842700e602d40bb8125092e196caa640738ebe52541bd85a109b24e0c28c85e1027d015600080030072217c5088c392bce5ae44e68ef90296078cbe0894b009a013e57681d715d1013607e875f292a2eacb0084d708c101167558645008a02e4583803d8136061a01cc00101fe022c0fa400d8002000c00986cb0ffa2f0408a8f7110c2284461c80390f663bb404981f700e60034755866d15cd00e65e08217134a4d840fb80930675000e00180ef007a004c0198f71007204cc04e4039800600ccb5c803d002600047b8824f142230e444083b7143223fc50b89db118e2794077823f0c8e1914aad812f007210fc1e681a702ca2d84050813b0366293c5358b0f162201a4939852501762d0201cd6b9007a004c00080031ee2093c5088c391102285c46380ef047e191c322838700aa061c5358b0f03e24e1a001c04d2d7200f400980390006013c21f97a7012208fa027c0770071000e01c804d2ab65ae401e8013000204bc1c385c701660de405380d110ca08fc78b8d8b1422285c50786450c8e0edc1e681b3139a27944ed8c0911aa236409f86e912f201a403e8a75163e296459281b72a423ff408b83950006013c05e84a680fb01f40848b1880ef0134aad96b900020e1c42f8ef91422273461c89e52bce1914323808c80732bcc06c803d00ee027c01e801306f2219450889cd009a5ae411f83b92aa200e46ae8ad2807300f4009837910ca283c6048a1713b63194b5c8ef901a20f3411f955b077200e403f835681b300f40268077087e04b400980d915c607b456d407780020134aad96b9007a004c09783eb01660de44328a11141e302406e955b2d722c3c58b8b112abe01dc75140dd834e0282068c03d00260de402a8ab28167013401e8013087e3dc44328a1713b6034402ac8651422273461c955b2d7200f40008387047e3be40f597250232061a026c77f00aa013401ac03515a50136000806300220134579409181ba4f52026c055007a013202fc85f006a31940b58ae280ab0004009803d00aa0de41278a11141e30e46048057155a2bac02f8645012102663e5819881232bcc9908183233a2ba203ed4f50d25015e09783eb016600640ac80570361017e01e8013034e0de4000812f047e26a43d983b704264b14a198057af82059202ac013007a00047b8807b01fe04bc0428f3f00da3bcc0208055047e1ecc4d28deb038e08640a981f72f8201f43d6857d2b050156000807b025e021479f806d00823bcc02f863b15ce015402b81350cda4ed43e6820a80db03fc0e984290239017e000812f1e7e03fc00983eb0032031426381f90339011653a80b714d100f601e804500be004c036825301de556c10488651422283c4e68c3913ca5ae4af381131be900d62d8864100020e1c42f80212caa383450883cf079a305c61c895f246621fc2a98029117e265448491ef08f200d2036c0330089017e0008013025e03fc05581cb307a04ea00bc163002e2c5a022c0452ab65ae4090803d0412004c12995c11c2e284450789cd182e30e460488810132024408c85c919e607ac00bcd8b002e5af2022c77f024200f41048013008a57045088c171872024432085b1246a21fc13f9597004248cc867933100da154c94f805f05e246e2048c013148e2aac5718ad901222b6a022c001024200f41048013025e006403180c510be28445078a1b139a305c61c8b531196094c0228ae3162e2c7c52c8abd07d22c3444386af2f5e4cc4b2a816711b223741db844f12820ebc18d84050b21048601e843f15a60484096d55b2d7200041c3885f1df228444e68c3913ca579c32a86530119048601e8ad3087e217c5078c090162008642f8a1118721904010887e8163000400980ab01fe029400c84c70296196c0dd408d830e07ac1388b0f162e2c44aaf855e80f7109c12e81e2804316c43208001070e217cb2a8e0d142209fc2a98020807b0234077803d00f6082400980b12ab6094cae08e171422283c4e68c3913ca2ba4089c6470c8a1bac0f581950326064450086130f2a2bb2058c033011902665878113162d025e70b88810232171c00981eb012e1bac04c88d9032a02d44bc800509ca129a046c03d0412004c5568253011a2baa01ec0ab000204bc03d803d2ab60284574403d800204bc0d480ff015607a4058820f0966)))) (q (q (ReplayFast.packedGroup 6 0xc000877f00c61904acb90cf246a4c0c00285530dc609fc94f400984b2000e26f80010036002c00480ef000601bc64480f28013137c00480130002006c01f8253001603bc001812f10ca284450b8a191436305c61c89db11fe232c017820d00d260f4919814f15b6291c5558add2b6a61cc09b80730aca238403e402f8026006c004800b0002000c1db815902165bb45fe85a9108e3a1405790ac801700fc00480010036000c02b800b02b21f6c0178bfd108e0802017c0030002056425f806b109a00f2005c0010006006c00981a7005e03bc097820d02ca024c075800b044e1d5c02c400b81de04bc1d683af04c6016401d800a80d7000c0008159097e1f6c742821f02ed00fe019801a8013000400d842b03c6072c07f8003002604bc0198009307a077409f81711cee0224457803f05b2550c434869d045e327cb444009803600cc000842b03c6072c07780030026015408d81411d2a327c004800b03de0aec13181c702e1015607f812f08de550c16f8eaf011204fc0498f688037006c26f40358026090c000401b8036000c06d802d8002004c0a88f70803701ac03b8035005a2184001801b141e30245088c39182e1b5c02a813700422b8c3208e17219e1ecc2b1402180fe008456e405580aa2aaa035c07700d501fe084807d82d209449b3407780ee10fc01a805515a501de001801b00b70004097805b01fe1d5489881c50062024c0ee813f1bd614d438085ea806b00d4579406b800601ac00d4035806a006c001802d00d6000c4308a1911fe286c4658a0f181201dc3438027955a2bb40138013149201cc208920e80ef2ab45768ae710c2283c60480270026000c5088c3900021c5c1cf88e71682238403b8007076e3be4b2a865104a101de3aa86c301ae06bc5df87b3020a13cc440406b80260004097875500ae44c40e281a702b200c4049813a806b00d400d8003002601ac0d580e280d7006c01a843f005a2b9c57688e710c2000c5088c3900020e1c56983771ace1ecc3de8dfb092e03c201ac01b00060684035402d95e6000c00d800100ee00b43c38755040a1ff44a5903f01ce0ac439a402d8006218400d8077141e302455686c300021d543e380350392024c01640778006006c0008065825e016c36187870eaa1f1c3fe894b207e06b43d487351df62ce428140218c8248d4981811f219d006e00d802100fa2bcc430806515d62bb44308a0f1812009c5088c392662285c4ed86b724ae489420a807680fb0084009801b10c2284461c8c1700060004097808500be018203bc8e11682094470b8f170ca613ca039c013000204bc0ad840f017611341db8069041901965078c09142e276c5088ab5156e56ac35b8d6f244a108c199405fa46a0edc904820c8043006c4308a0f18120084023802110c2285c4ed80030002015c5758b9b2e8100be01780f502ad011e57180472ca1015e06b876d04460d5464f809302d900860018001040a00845694035a77226ba00dc861000600040a8801b15e6285c4ed80e8803700d4000843f0006006c02ac861142230e460b8001070e19042d892351ffe385c867948f00a7154c0af4035800600040a88861006a128c579405198ca02dc579404f87d6021400a8203007b073c2f5403595a6000c0008151004302140724017942e276c0098a5914a2032c52940058b620402001c4df000a03bc0018013000204bc0198c891dbe5ae4ae082531422283c70b89cd1872279431d80bf160e05ec35881a70412044a006c12f239e023c2314005801a0084b5c803d10be3be45088a0f18723024af38119000a19141eb8641079a2b8c56e810911a9001601096b9002600f442f8a11139a30e4af38ef9002e1a1c0638119001a00141bc803501aa29d201ad6b910be284461c89cd141e27945748ef916a630240274017801a004c002837900425ae401e8ef910be284461c95e7139a283c5a98c0913ca0ee405683e8800b0084b5c803d1df2217c5088c392bce27344f28209000a1a1c06380d30042004c01e885f142230e4af396b91df227344f28209000a1a1c0638653023200342728253006a0f346538051162e2c94358801680a35ae477c885f142230e4af38119139a194c1e688d5143223fc5078b5318122794009841118be013c5278b1100e21022027c05315d9001608c96b907720fa4aa8930d0d6209ecb9288d5032a26340028191046900f6000812f00420034009803d06f2218450881a715d205ec576403d80425ae4006803d10be28445078ef91872579c3238645155a0f3446a8af318120424576403d80061d842e380212d720034009800107d600f4343805110be13fc1298ef91422283c5d98e17006a273460483cd04e615447a780950cb60a64231910b0c521cd4024c46103fa115c020403d87d60824010800d2d72004cae08a11139a30e41298aed15d2385c7a386b10aa2025a01ac00d002657045078b53181228444f28c39139a094c01096b9157a0334559402180421dfc006803505fe000403180488043000400186cb0ffa2f0400680130042069c04c8013034e000409787a9134a07840ef81c70a66055a010c00d0022000c3bf870d0026082417f82532b82284450789cd18722ba40e681bf155a2b048ce841106be490c35f891d10820bc41798d6b028a1232008c00100ca015a006c001070e) (ReplayFast.packedGroup 6 0x79478b83b703fe17ac09d813f09f2086c6e4400b8016003c00880152d72004c1298bb91a0e3c5c5088a0f0c820f5c32383cd18723024571802515b90056008800f00160bfc0098253155a2b4c5248e75000a0052008c02100225ae400780130012002c104870d000613941298bb91a0e3c5c5088a0f143204644e688ff2d8a1a1c5698653155a0f340148ca7137a27843a98017164a058c3588e6f248206548c786ee802f004c6048411197e317c52480710cd50046025800f80162b4c00b80110c8200646838353001d00663208009000600041ae8083031500460558011002602ac05280010012007ca8d81a501fe04bc3658019027a131c0a581b11dda0a943cf8f570fea12540dc4017800200240058ad301fe10fc009812f02ba005c32080232bce341c51094e1037a028a011c6410b62004c000812f070e0bfc01180a3037a197c4cf8a21137e1a443249233246a0c2c43f402380121c34431813915cd005e00080ff00120574055800b01025b1443f8a21181202c4008c00101fe004c097814d027660f4113400b80160082007c0030026293c3a58a448017005c007800b0026094c0088d06802f003c00b8021810e000a00bc63b0016002400980150382201c09440158026094c55680e11619004600580130012094c17f81bf040d003e00580130022094c683800b00260004004801104a65ae41f585c70006005400f810d1e2e0edc08c83cd001e03f407b80170d0e3e9c2a2803105ba079c0fd8048802f0024000800b07d6004400780fd1766000c39e8013025e02d409288690cfe162c78f94330ed20b7413140158016004c12983eb0012000c39e8001025e3c5c1db800f01fa2ecc00a85e7027604fc2f58505045220ea00ac3eb001200040f28093002a005c06f80c90062118422a84ae802f002400080fd1766000c39e812f029201343978221058d003e09791cf029e3184231400b807200260018013000204bc004800b01de003c15b87470e8a040c108805701ae0b2c011813f002e60f431b91cf054243ec5fe85ab0311003e000800b01de000c009800f0066008401680c1000e190470a8bb8805b003c0018021002600040058f71025603bc004873d025e006c142820d0086218c1db8c368043002c001803302560004004873d002604bc07f81cb0856078c010983d027e07740b880891cee0b646cc8e8b10d100860098001050a3a5402a400f801603bc00786410b62002400081510026094c0978046802f002c07785b1001200040a8801304a6035c097802325d204fa007c001001600cc00480570026054406b80030e7a04bc555803f00462cc409f8a11307a30e48e7814f086656d4a22880b0b42003c43f87b30a6220dc16e9048801f03bc46680368017002400180130002002c17482b704921d1c0818151040a0bb41c783e7181a36aa005c00f0016002436b8003002600b41bc812b01824d1c01786410076005c4318d3d1422283c1e78c17187230240104017802e000a01dc0030e7a004c00086c503a21f1c742806702b200c40d381da805f003c001802d001604ac0098379001200bc0278001000603040958009025e218c5088c171872220c43f83b70f6600ec01e80030e7a004c000812f00d260f42ec8227092e0752027c00100061cf409786c503a21f1c00c80c500c23a1403391c507ea066c01882e3055206e478e8600805f000400180c10256004c1bc8009025e192c021806310c6284460b800d005e04fc0ee822701ee118464f803a805f16ac001873d0002056409387db31690036009800100c6000c39e812f00d260f4017800d044e16bc80881d4805f03ec011402d801e002c0048013000204bc016802f007e16c43208253008f2ee469b8a1100d230e48b2820c807f000c0918ada805f00b400480d7001e004c000812f0046094c09f8069005e48340058ad2805f00b40058172805b002400580030e7a00b40178609036a035c0098001025e00fc09f983d001900fe000820501ae000c39e815902161f6c5df821d0d8e11843ae402f8012002c000820501ae000c39e8013025e008c09f81d500d260f424b800f0016004c5dc8a11141e305c604804717ca1d72011c0030e7a0004093810b004500b6009800b0012081406b800f00061cf4000812f177228445078c1718723024023802d11060edc09f93bb03a900b6007800b00262ee45078c09008e0ee41f4864b0891005eb548b1e801f002c001800900020544095802f007e030432085b1001e00b421f838710c634dc508801700ea305c61c90cf11060106029887e807f000407f80130b7600fc64f80ed00760fd4230800c807f05fc10a402f8012002c007800300020544060812b005a10fc1c3804310c6192c5088c171872220c43f827f0f6600ec01790cf0aa6051a017c00101fe04bc017803d83ba04fc23080f502e900be00080ff002604bcc1e802f044e053201dc6c700cd00be001873d000204bc03480f90bb2125c1d5400f800600240008151025603fc39e86c500f6074403c87c71d0a0634033803103b601b400780410296116c02e400b80160024001873d0026000402b812b268e12f41428043003600bc31d874919062922017c3eb0bd5006e04981cf193e070a005c0090006004c000843f02a204ac1428043009e3dc40288862800b218c5088c39182e)) (q (ReplayFast.packedGroup 4 0x23fc50d88cb141e302401340178026002c7b88009001a00444318a111872001c001873d038a003c36180c30f665b1443f4011800e0054009800b1ee2003c004800d00020e1c21f88631422305c61c8011006a19042d8959724664c0c2e8923500ea014a00ac00f0016044400140118002003400480651dbe03fc21f800f00061cf400381b5038a004c00b83f502ea03dc2308c9f03460582003c0150022003400486c31d0a00040ac800f0016004c003401580061cf40068009038a1b0c7428031020a10fc00a800f0266004c0058f7100020e1c4318a11182e30e456986410ba2010491a40178026002c7b8800f001200343868131006e218c3d98a11031e37ec60b90d0802b000c39e800d001207143618e850062003c009800b003a000401a80f702de0112008c00d0016002400080650075003e006800b0012000c39e8013000204bc898801b02b204ec02d81a6801b002c06780028017002c00486c300061cf406b8bbf000206bc3ed816d00ae004cc1e810b040a071400694fd02e90036000800b02a200240d787b300262ee45088c3910fe305c06b87db02da01a402b96c515a6502c006400b8012000c0098001001603bc76f8c8900665ae41298131001e043c0c5400f800200240058edf002600cc12996b910b224fc0978deb10a6) (q (ReplayFast.packedGroup 1 0x3bc64480a88007004400380150026002c7b8800d000204bc4318a11182e30e402f80070006002c08380131ee200540068011002e001434388631432) (ReplayFast.packedGroup 0 0x2b09be003c006800b0012004c0008f710006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438535 : (runProg 6 (evenMask 217) (s2438535,get4 s2438535 0) p2438535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  intro h27 h43 h44 h56 h58 h59 h61 h64 h91 h107 h110 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438535 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2835 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z945 u67 67) u91 91),Z3833,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1532,Z2269⟩,⟨⟨Z448,(R (R (R Z3180 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨Z1079,Z4054,Z1079,Z1079⟩,(R u1 Z1656 1),(R Z2431 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1263 u91 91),Z4139,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1833,Z2586⟩,⟨⟨Z784,Z3645,Z784,Z784⟩,(R Z1424 u91 91),(R u71 Z1993 71),Z2703⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 Z2888 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z982,Z3873,Z982,Z982⟩,(R u27 Z1552 27),(R Z2300 u61 61)⟩,⟨⟨(R u27 Z477 27),Z3254,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨(R u70 Z670 70),Z3500,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1307,Z4159,Z1307,Z1307⟩,Z1852,Z2625⟩,⟨⟨(R u65 Z821 65),Z3708,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,(R u120 Z2043 120),Z2738⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2927 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1013,Z4018,Z1013,Z1013⟩,Z1589,Z2335⟩,⟨⟨(R Z553 u44 44),Z3328,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1156 71),(R (R Z4103 u43 43) u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1741 u66 66),Z2511⟩,⟨⟨(R u71 Z714 71),Z3550,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1376 27),(R Z1901 u69 69),Z2650⟩,⟨⟨Z863,Z3759,Z863,Z863⟩,Z1488,(R u121 Z2107 121),Z2771⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z4036,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1624,Z2386⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨(R u120 Z1207 120),Z4121,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R Z1797 u67 67) u107 107),Z2551⟩,⟨⟨Z751,Z3598,Z751,Z751⟩,Z1392,(R u70 Z1950 70),(R u120 Z2680 120)⟩,⟨⟨(R Z895 u66 66),Z3800,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1512,Z2158,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2839 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3840,Z951,Z951⟩,Z1537,(R Z2273 u107 107)⟩,⟨⟨Z454,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z454,Z454⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2437⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1277,Z4144,Z1277,Z1277⟩,Z1838,(R Z2592 u122 122)⟩,⟨⟨(R Z790 u72 72),Z3656,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1429,(R u71 Z2000 71),Z2710⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 Z2895 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z988,Z3877,Z988,Z988⟩,Z1563,Z2317⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z3258 u125 125) u128 128),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u7 Z1127 7),Z4090,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1716 u2 2),(R Z2486 u128 128)⟩,⟨⟨Z686,Z3512,Z686,Z686⟩,⟨(R Z1318 u122 122),Z4166,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1874 u5 5),Z2637⟩,⟨⟨(R u65 Z830 65),Z3715,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R u120 Z2051 120),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z2937 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),(R (R Z4022 u43 43) u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1601,Z2340⟩,⟨⟨Z565,Z3337,Z565,Z565⟩,⟨Z1174,Z4107,Z1174,Z1174⟩,(R Z1745 u66 66),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z723 71),Z3568,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1380 27),(R u6 Z1915 6),Z2657⟩,⟨⟨Z872,Z3771,Z872,Z872⟩,Z1493,Z2122,(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z421,Z3086,Z421,Z421⟩,⟨(R Z1056 u69 69),Z4040,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,Z2398⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1223 57),(R (R Z4125 u43 43) u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1806,(R Z2562 u58 58)⟩,⟨⟨(R Z760 u8 8),Z3608,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1412,(R u7 Z1965 7),(R u120 Z2684 120)⟩,⟨⟨(R u27 Z900 27),Z3806,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1517,(R Z2167 u122 122),Z2806⟩⟩⟩,⟨⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z973,Z3859,Z973,Z973⟩,(R u27 Z1541 27),Z2280⟩,⟨⟨Z463,(R (R (R Z3210 u110 110) u122 122) u128 128),Z463,Z463⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1684 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z4148,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1842,Z2601⟩,⟨⟨(R u1 Z798 1),Z3666,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1450 u61 61),Z2005,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u120 Z2904 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z997,Z3881,Z997,Z997⟩,Z1575,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z527,(R Z3263 u125 125),Z527,Z527⟩,⟨(R u71 Z1142 71),Z4094,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z695 7),Z3521,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1327 27),Z1883,Z2641⟩,⟨⟨Z840,Z3739,Z840,Z840⟩,(R Z1478 u125 125),(R u57 Z2070 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u121 Z2944 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4026,Z1034,Z1034⟩,(R Z1612 u64 64),Z2345⟩,⟨⟨Z569,Z3352,Z569,Z569⟩,⟨Z1191,Z4112,Z1191,Z1191⟩,(R (R Z1768 u3 3) u43 43),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z730 71),Z3574,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1384 27),(R u6 Z1923 6),Z2667⟩,⟨⟨Z878,Z3780,Z878,Z878⟩,Z1499,(R (R Z2138 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨Z431,(R (R Z3099 u122 122) u128 128),Z431,Z431⟩,⟨(R u6 Z1065 6),Z4045,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1638 u128 128),Z2411⟩,⟨⟨Z610,Z3417,Z610,Z610⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4130 u43 43) u107 107),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1823 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z768,Z3616,Z768,Z768⟩,Z1416,(R u7 Z1973 7),Z2688⟩,⟨⟨(R u27 Z907 27),Z3813,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1522,Z2261,Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2849,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3863,Z978,Z978⟩,(R u27 Z1546 27),Z2289⟩,⟨⟨(R Z471 u66 66),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1695,Z2466⟩,⟨⟨(R u6 Z653 6),Z3488,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1296,Z4153,Z1296,Z1296⟩,Z1848,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z806 1),Z3689,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1454 u61 61),(R (R Z2034 u8 8) u56 56),Z2729⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u120 Z2909 120) u128 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,Z3885,Z1001,Z1001⟩,(R Z1583 u91 91),Z2331⟩,⟨⟨Z538,Z3320,Z538,Z538⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3545,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u27 Z1346 27) u59 59),Z1890,Z2645⟩,⟨⟨Z854,Z3754,Z854,Z854⟩,Z1482,(R u57 Z2083 57),Z2760⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u121 Z3036 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,Z1616,Z2355⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨(R u120 Z1198 120),Z4116,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1778,Z2544⟩,⟨⟨Z742,Z3589,Z742,Z742⟩,Z1388,(R u70 Z1938 70),Z2676⟩,⟨⟨Z886,Z3787,Z886,Z886⟩,Z1508,(R (R Z2143 u44 44) u58 58),(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z440,(R (R Z3104 u122 122) u128 128),Z440,Z440⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨(R u121 Z1251 121),Z4134,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1827,Z2577⟩,⟨⟨Z775,Z3635,Z775,Z775⟩,Z1420,(R u7 Z1978 7),(R u120 Z2692 120)⟩,⟨⟨Z925,Z3823,Z925,Z925⟩,Z1528,Z2265,(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2836 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3835,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1533,(R Z2270 u107 107)⟩,⟨⟨Z450,(R (R (R Z3181 u58 58) u61 61) u64 64),Z450,Z450⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),(R Z2433 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4140,Z1269,Z1269⟩,Z1834,(R Z2588 u122 122)⟩,⟨⟨(R Z786 u72 72),Z3651,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1425 u91 91),(R u71 Z1994 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2889 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z983,Z3874,Z983,Z983⟩,(R u27 Z1553 27),(R Z2301 u61 61)⟩,⟨⟨(R u27 Z480 27),Z3255,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1122 7),Z4087,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,(R Z2483 u110 110)⟩,⟨⟨(R u70 Z673 70),Z3501,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1309,Z4160,Z1309,Z1309⟩,Z1860,Z2628⟩,⟨⟨(R u65 Z824 65),Z3710,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,(R u120 Z2045 120),Z2739⟩⟩,⟨⟨⟨Z368,(R u57 Z2928 57),Z368,Z368⟩,⟨Z1017,Z4019,Z1017,Z1017⟩,Z1590,Z2336⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨Z1158,Z4104,Z1158,Z1158⟩,(R Z1742 u66 66),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z717 71),Z3563,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1377 27),(R Z1902 u69 69),Z2651⟩,⟨⟨(R Z866 u2 2),Z3760,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1490,(R u121 Z2109 121),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z4037,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1625,Z2390⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨(R Z1210 u72 72),Z4122,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R Z1798 u67 67) u107 107),Z2553⟩,⟨⟨Z752,Z3602,Z752,Z752⟩,Z1393,(R Z1952 u110 110),Z2681⟩,⟨⟨(R Z896 u66 66),Z3801,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1513,(R (R Z2164 u110 110) u122 122),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2840 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3841,Z952,Z952⟩,Z1538,(R Z2274 u107 107)⟩,⟨⟨Z457,(R (R (R Z3206 u122 122) u125 125) u128 128),Z457,Z457⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2439⟩,⟨⟨(R u6 Z641 6),Z3463,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1281,Z4145,Z1281,Z1281⟩,Z1839,(R Z2593 u122 122)⟩,⟨⟨(R Z791 u72 72),Z3658,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1430,(R u71 Z2002 71),Z2712⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2897 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3878,Z990,Z990⟩,Z1564,Z2320⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R (R Z3259 u125 125) u128 128),(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1129 7),Z4091,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1718 u2 2),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R u7 Z688 7),Z3515,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1319 u122 122),Z4167,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1875 u5 5),Z2638⟩,⟨⟨(R u65 Z832 65),Z3733,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,(R u120 Z2054 120),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u121 Z2938 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),Z2341⟩,⟨⟨Z566,Z3339,Z566,Z566⟩,⟨(R (R Z1186 u8 8) u56 56),Z4108,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z726 71),Z3569,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1381 27),(R u6 Z1918 6),Z2661⟩,⟨⟨Z873,Z3775,Z873,Z873⟩,Z1494,Z2124,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z424,Z3087,Z424,Z424⟩,⟨Z1057,Z4041,Z1057,Z1057⟩,(R Z1635 u128 128),(R Z2404 u43 43)⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1225 57),(R (R Z4126 u43 43) u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1811,(R Z2563 u58 58)⟩,⟨⟨(R Z761 u8 8),Z3613,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1413,(R u7 Z1967 7),(R u120 Z2685 120)⟩,⟨⟨Z902,Z3808,Z902,Z902⟩,Z1518,(R (R Z2168 u110 110) u122 122),Z2817⟩⟩⟩,⟨⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨Z975,Z3860,Z975,Z975⟩,Z1543,Z2281⟩,⟨⟨Z466,Z3211,Z466,Z466⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1685 65),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3479,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z4150,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1843,Z2607⟩,⟨⟨(R u1 Z800 1),Z3668,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1451 u61 61),Z2011,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u120 Z2906 120) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3882,Z998,Z998⟩,Z1576,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z528,Z3317,Z528,Z528⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z697 7),Z3522,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1333 27),Z1884,Z2642⟩,⟨⟨Z845,Z3742,Z845,Z845⟩,(R Z1479 u125 125),(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4027,Z1035,Z1035⟩,(R Z1613 u64 64),Z2346⟩,⟨⟨Z570,Z3353,Z570,Z570⟩,⟨(R u120 Z1193 120),(R (R Z4113 u43 43) u107 107),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1772 u3 3) u43 43),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z732 71),Z3575,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1385 27),(R u6 Z1924 6),(R Z2670 u56 56)⟩,⟨⟨Z880,Z3783,Z880,Z880⟩,Z1500,(R (R Z2140 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨Z433,(R (R Z3100 u122 122) u128 128),Z433,Z433⟩,⟨(R u6 Z1067 6),Z4046,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1639 u128 128),Z2412⟩,⟨⟨Z612,Z3422,Z612,Z612⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z4131 u43 43) u107 107),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1824 u44 44),Z2570⟩,⟨⟨Z769,Z3619,Z769,Z769⟩,Z1417,(R u7 Z1974 7),Z2689⟩,⟨⟨(R u27 Z913 27),Z3816,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1523,Z2262,Z2821⟩⟩⟩,⟨⟨⟨⟨Z187,Z2850,Z187,Z187⟩,⟨Z979,Z3864,Z979,Z979⟩,(R u27 Z1547 27),Z2294⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1113 7),Z4082,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2468⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1297,Z4155,Z1297,Z1297⟩,Z1849,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3690,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,(R (R Z2035 u8 8) u56 56),Z2730⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u120 Z2910 120) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3886,Z1002,Z1002⟩,(R Z1585 u91 91),Z2332⟩,⟨⟨(R Z550 u44 44),Z3321,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1152 71),Z4100,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3546,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u27 Z1347 27) u59 59),Z1892,Z2646⟩,⟨⟨Z856,Z3756,Z856,Z856⟩,Z1485,(R u121 Z2096 121),Z2761⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z3050 u91 91) u107 107),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z4032,Z1043,Z1043⟩,Z1618,Z2382⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,Z1784,Z2545⟩,⟨⟨Z745,Z3591,Z745,Z745⟩,Z1389,(R u70 Z1941 70),Z2677⟩,⟨⟨Z889,Z3789,Z889,Z889⟩,Z1509,Z2145,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3158,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1649 1),Z2424⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,⟨(R u121 Z1252 121),Z4135,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1828,Z2579⟩,⟨⟨Z777,Z3641,Z777,Z777⟩,Z1421,Z1979,Z2693⟩,⟨⟨Z928,Z3824,Z928,Z928⟩,Z1529,Z2266,(R Z2830 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2837 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z949 u67 67) u91 91),Z3837,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1534,(R Z2271 u107 107)⟩,⟨⟨Z451,(R (R Z3183 u58 58) u61 61),Z451,Z451⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R Z2434 u107 107)⟩,⟨⟨Z633,Z3443,Z633,Z633⟩,⟨Z1274,Z4141,Z1274,Z1274⟩,Z1836,(R Z2589 u122 122)⟩,⟨⟨(R Z787 u72 72),Z3653,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1426 u91 91),(R u71 Z1997 71),Z2706⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2891 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3875,Z986,Z986⟩,Z1558,(R Z2302 u61 61)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3256,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1312,Z4161,Z1312,Z1312⟩,Z1866,Z2629⟩,⟨⟨(R u65 Z826 65),Z3712,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2048,Z2742⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4020,Z1019,Z1019⟩,Z1593,Z2337⟩,⟨⟨Z560,Z3333,Z560,Z560⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,(R Z1743 u66 66),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z720 71),Z3564,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1378 27),Z1905,Z2655⟩,⟨⟨(R Z868 u2 2),Z3762,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1491,(R Z2112 u107 107),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1054 u69 69),(R (R Z4038 u43 43) u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,Z2392⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨Z1216,(R (R Z4123 u43 43) u107 107),Z1216,Z1216⟩,Z1799,Z2557⟩,⟨⟨Z755,Z3603,Z755,Z755⟩,Z1394,Z1958,Z2682⟩,⟨⟨(R Z897 u66 66),Z3803,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1514,(R Z2165 u110 110),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2841 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,Z3854,Z957,Z957⟩,(R u27 Z1539 27),Z2276⟩,⟨⟨Z459,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),Z459,Z459⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2450⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1286,Z4146,Z1286,Z1286⟩,Z1840,Z2594⟩,⟨⟨Z792,Z3661,Z792,Z792⟩,Z1431,(R u71 Z2003 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2898 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3879,Z994,Z994⟩,Z1569,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R (R Z3260 u125 125) u128 128),(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1130 7),(R (R Z4092 u43 43) u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2488⟩,⟨⟨(R u7 Z691 7),Z3517,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1320 u122 122),Z1880,Z2639⟩,⟨⟨(R u65 Z834 65),Z3735,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),(R Z2059 u72 72),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u121 Z2942 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z4024,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1610 u64 64),Z2342⟩,⟨⟨Z567,Z3341,Z567,Z567⟩,⟨(R (R Z1187 u8 8) u56 56),Z4110,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1749,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z727 71),Z3570,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1382 27),(R u6 Z1920 6),Z2662⟩,⟨⟨Z875,Z3776,Z875,Z875⟩,Z1496,Z2126,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z425,Z3088,Z425,Z425⟩,⟨(R u6 Z1060 6),Z4042,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1636 u128 128),(R Z2408 u43 43)⟩,⟨⟨Z607,Z3412,Z607,Z607⟩,⟨(R u57 Z1226 57),(R (R Z4127 u43 43) u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1812,(R Z2565 u58 58)⟩,⟨⟨(R Z763 u8 8),Z3614,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1414,(R u7 Z1968 7),(R u120 Z2686 120)⟩,⟨⟨(R u27 Z903 27),Z3810,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1519,(R (R Z2169 u110 110) u122 122),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2846,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z976,Z3861,Z976,Z976⟩,Z1544,Z2283⟩,⟨⟨(R Z468 u66 66),Z3231,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1687,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3481,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z4151,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1846,Z2610⟩,⟨⟨(R u1 Z802 1),Z3670,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1452 u61 61),Z2016,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R u120 Z2907 120) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3883,Z999,Z999⟩,(R Z1581 u91 91),(R Z2328 u125 125)⟩,⟨⟨Z529,Z3318,Z529,Z529⟩,⟨(R u71 Z1146 71),Z4096,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3524,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u27 Z1344 27) u59 59),Z1886,Z2643⟩,⟨⟨Z847,Z3746,Z847,Z847⟩,(R Z1480 u125 125),(R u57 Z2074 57),Z2758⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u121 Z3026 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4029,Z1037,Z1037⟩,Z1614,Z2348⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨Z1194,Z4114,Z1194,Z1194⟩,Z1773,Z2537⟩,⟨⟨Z735,Z3577,Z735,Z735⟩,Z1386,(R u6 Z1925 6),(R u120 Z2674 120)⟩,⟨⟨Z882,Z3784,Z882,Z882⟩,Z1502,(R (R Z2141 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨Z434,(R (R Z3101 u122 122) u128 128),Z434,Z434⟩,⟨(R u6 Z1069 6),Z4047,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2416⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨(R u57 Z1235 57),Z4132,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1825 u44 44),Z2573⟩,⟨⟨Z771,Z3620,Z771,Z771⟩,Z1418,(R u7 Z1976 7),(R u120 Z2690 120)⟩,⟨⟨(R u27 Z916 27),Z3817,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1525,Z2263,Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2858,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z980,Z3866,Z980,Z980⟩,Z1549,(R Z2297 u61 61)⟩,⟨⟨(R Z473 u66 66),(R (R Z3236 u59 59) u64 64),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2470⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1303,Z4156,Z1303,Z1303⟩,Z1850,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3696,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1457,Z2038,Z2733⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R u120 Z2911 120) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,(R Z1586 u91 91),Z2333⟩,⟨⟨(R Z551 u44 44),Z3323,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1153 71),Z4101,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3547,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u27 Z1348 27) u59 59),Z1895,Z2647⟩,⟨⟨Z858,Z3757,Z858,Z858⟩,Z1486,(R u121 Z2098 121),Z2762⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3052,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,Z1619,Z2384⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨(R u120 Z1202 120),Z4118,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R Z1794 u67 67) u107 107),Z2547⟩,⟨⟨Z746,Z3593,Z746,Z746⟩,Z1390,(R u70 Z1944 70),(R u120 Z2678 120)⟩,⟨⟨(R Z892 u66 66),Z3791,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1510,Z2147,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3178,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1650 1),(R Z2429 u107 107)⟩,⟨⟨Z622,Z3434,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4137,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1829,Z2580⟩,⟨⟨Z778,Z3642,Z778,Z778⟩,(R Z1422 u91 91),(R u71 Z1988 71),Z2697⟩,⟨⟨Z931,Z3825,Z931,Z931⟩,Z1530,Z2267,(R u120 Z2833 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u120 Z2838 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z950 u67 67) u91 91),Z3839,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u27 Z1535 27),(R Z2272 u107 107)⟩,⟨⟨Z453,(R (R Z3184 u58 58) u64 64),Z453,Z453⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨(R u6 Z635 6),Z3445,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1275,Z4142,Z1275,Z1275⟩,Z1837,(R Z2591 u122 122)⟩,⟨⟨(R Z789 u72 72),Z3654,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1428,(R u71 Z1999 71),Z2707⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2892 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z3876,Z987,Z987⟩,Z1562,Z2315⟩,⟨⟨Z501,Z3257,Z501,Z501⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1715 u2 2),(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R Z682 u110 110),Z3510,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R Z1317 u122 122),Z4165,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1869,Z2630⟩,⟨⟨(R u65 Z828 65),Z3713,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,(R u120 Z2049 120),Z2745⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z2936 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4021,Z1022,Z1022⟩,Z1599,Z2339⟩,⟨⟨Z564,Z3335,Z564,Z564⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,(R Z1744 u66 66),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z721 71),Z3566,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1379 27),(R u6 Z1912 6),Z2656⟩,⟨⟨(R Z870 u2 2),Z3763,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1492,Z2117,(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z417,(R (R (R Z3078 u44 44) u58 58) u64 64),Z417,Z417⟩,⟨(R Z1055 u69 69),Z4039,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1630,Z2396⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R Z4124 u43 43) u107 107),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1803,Z2560⟩,⟨⟨Z758,Z3606,Z758,Z758⟩,Z1395,(R u7 Z1962 7),Z2683⟩,⟨⟨Z898,Z3805,Z898,Z898⟩,Z1516,(R (R Z2166 u110 110) u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2843,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z964,Z3858,Z964,Z964⟩,(R u27 Z1540 27),Z2278⟩,⟨⟨Z460,(R (R (R Z3209 u110 110) u122 122) u125 125),Z460,Z460⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),Z4147,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1841,Z2595⟩,⟨⟨(R u1 Z795 1),Z3663,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1434,(R u71 Z2004 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2901 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3880,Z995,Z995⟩,Z1570,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R (R Z3261 u125 125) u128 128),(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,⟨(R u71 Z1139 71),Z4093,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z694 7),Z3519,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1321 u122 122),Z1881,Z2640⟩,⟨⟨(R u65 Z837 65),Z3737,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1477 u125 125),Z2064,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u121 Z2943 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4025,Z1032,Z1032⟩,(R Z1611 u64 64),Z2343⟩,⟨⟨Z568,Z3351,Z568,Z568⟩,⟨Z1190,Z4111,Z1190,Z1190⟩,Z1752,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z729 71),Z3572,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1383 27),(R u6 Z1921 6),Z2663⟩,⟨⟨Z876,Z3778,Z876,Z876⟩,Z1497,Z2135,Z2784⟩⟩,⟨⟨⟨Z428,Z3098,Z428,Z428⟩,⟨(R u6 Z1063 6),Z4043,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1637 u128 128),Z2410⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z4129 u43 43) u107 107),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1820 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z766,Z3615,Z766,Z766⟩,Z1415,(R u7 Z1971 7),Z2687⟩,⟨⟨Z905,Z3811,Z905,Z905⟩,Z1520,Z2260,Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2847,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z977,Z3862,Z977,Z977⟩,(R u27 Z1545 27),Z2285⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1105,(R (R Z4080 u43 43) u107 107),Z1105,Z1105⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3486,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z4152,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1847,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3684,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u61 61),Z2022,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z2908 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3884,Z1000,Z1000⟩,(R Z1582 u91 91),Z2330⟩,⟨⟨Z532,Z3319,Z532,Z532⟩,⟨(R u71 Z1148 71),Z4097,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z701 7),Z3531,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u27 Z1345 27) u59 59),Z1889,Z2644⟩,⟨⟨Z849,Z3749,Z849,Z849⟩,Z1481,(R u57 Z2081 57),Z2759⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u121 Z3027 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4030,Z1039,Z1039⟩,Z1615,Z2351⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨(R u120 Z1196 120),Z4115,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1775,Z2541⟩,⟨⟨Z739,Z3579,Z739,Z739⟩,Z1387,(R u70 Z1935 70),Z2675⟩,⟨⟨Z884,Z3786,Z884,Z884⟩,Z1505,(R Z2142 u58 58),Z2788⟩⟩,⟨⟨⟨Z437,(R Z3102 u122 122),Z437,Z437⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),Z2418⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,⟨(R u121 Z1249 121),Z4133,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1826,Z2574⟩,⟨⟨Z772,Z3632,Z772,Z772⟩,Z1419,(R u7 Z1977 7),(R u120 Z2691 120)⟩,⟨⟨(R Z921 u3 3),Z3818,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1526,Z2264,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u120 Z2886 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z981,Z3868,Z981,Z981⟩,Z1550,(R Z2299 u61 61)⟩,⟨⟨Z474,(R (R Z3237 u59 59) u61 61),Z474,Z474⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2479⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1306,Z4157,Z1306,Z1306⟩,Z1851,(R Z2620 u59 59)⟩,⟨⟨Z814,Z3707,Z814,Z814⟩,Z1459,(R u120 Z2040 120),Z2736⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,Z1587,Z2334⟩,⟨⟨(R Z552 u44 44),Z3327,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨Z709,Z3548,Z709,Z709⟩,Z1375,(R Z1900 u69 69),Z2649⟩,⟨⟨Z860,Z3758,Z860,Z860⟩,Z1487,(R u121 Z2100 121),Z2770⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z4035,Z1048,Z1048⟩,Z1621,Z2385⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨(R u120 Z1204 120),Z4120,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R Z1796 u67 67) u107 107),Z2548⟩,⟨⟨Z749,Z3596,Z749,Z749⟩,Z1391,(R u70 Z1947 70),(R u120 Z2679 120)⟩,⟨⟨(R Z894 u66 66),Z3792,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1511,Z2152,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1077 6),(R (R Z4053 u43 43) u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),(R Z2430 u107 107)⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4138,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1830,Z2583⟩,⟨⟨Z781,Z3644,Z781,Z781⟩,(R Z1423 u91 91),(R u71 Z1991 71),Z2700⟩,⟨⟨Z937,Z3830,Z937,Z937⟩,Z1531,Z2268,(R u120 Z2834 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438535 ok2438535)
