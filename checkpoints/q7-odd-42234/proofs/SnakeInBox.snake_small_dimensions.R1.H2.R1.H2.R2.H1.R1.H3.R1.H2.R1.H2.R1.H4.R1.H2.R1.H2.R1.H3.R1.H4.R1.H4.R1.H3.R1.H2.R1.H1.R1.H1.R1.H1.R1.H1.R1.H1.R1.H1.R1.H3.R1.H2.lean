import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16980484285) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 131952670539816) (lf 31339370061833) (lf 31339370061833)) (lf 13624713411) (lf 6241820701)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 119311039013063) (lf 1876069)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 6376005711) (lf 1630363545496281162)) (node (node (lf 1335331) (lf 3342703) (lf 1335331) (lf 1335331)) (lf 11584834534455804051482) (lf 47834326425623) (lf 69826438324303))) (node (node (node (lf 13423149193) (lf 17114800369) (lf 13423149193) (lf 13423149193)) (node (lf 97318121808009) (lf 138550545711156) (lf 97318121808009) (lf 97318121808009)) (lf 11953940565911115702338) (lf 1135028616763637916)) (node (node (lf 47832447049751) (lf 3195173) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3375445) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835849238) (lf 8781650092566125297862) (lf 62129722712109)) (node (node (lf 55528357404707) (lf 3424633) (lf 55528357404707) (lf 55528357404707)) (lf 68723570860085) (lf 122060220711062) (lf 140203773485231))) (node (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 58827026571307) (lf 109963645616186) (lf 58827026571307) (lf 58827026571307)) (lf 56629748359235) (lf 69825364418639)) (node (node (lf 963870386419859607) (lf 3178801) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62125695688745) (lf 136354877866086) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 15503777959)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 131955422757064) (lf 139104396091627)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429913244) (lf 1794139) (lf 16175194349))) (node (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 1884262) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 6376005665)) (node (node (lf 119309428007061) (lf 3359035) (lf 119309428007061) (lf 119309428007061)) (lf 3959873587) (lf 6241755205) (lf 136904835899593)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 833265998702641304) (lf 1531274456545771588) (lf 9298240007368015970476)) (node (node (lf 127004935774371) (lf 128653061865496) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 122060556427418) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 100067638165556) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1663171) (lf 68725718556701)) (node (node (lf 810733705035423890) (lf 3162395) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906250925) (lf 128657088397396) (lf 15906250925) (lf 15906250925)) (lf 128106595147913) (lf 195719848296484)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (lf 103366442524820) (lf 6375989319) (lf 1630363545428901930)) (node (node (lf 2886000675) (lf 3457393) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 1540282755446358038) (lf 110620845065368920025317422))) (node (node (node (lf 147339658756124) (lf 17047716088) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447385737) (lf 109963377180726) (lf 128104447385737) (lf 128104447385737)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 100615582834835) (lf 3211559) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 131956025983066) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 196819964190790)) (node (node (lf 4093878293) (lf 3490133) (lf 4093878293) (lf 4093878293)) (lf 101717107859607) (lf 5436448841) (lf 68726792478797)) (node (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 136903762043081) (lf 9372026984762366017710))) (node (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 58827831861283) (lf 125356808634426) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 18143619751945) (lf 3375413) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 136355146301546) (lf 97318524526761) (lf 97318524526761)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 2214846491) (lf 3440993) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 5704933395) (lf 139104127639757)) (node (node (lf 1026919682631049378) (lf 3539327) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 34638576148527) (lf 51133398278171) (lf 16175177961))) (node (node (node (lf 29139004497941) (lf 3260687) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 2064508) (lf 1417261) (lf 1417261)) (lf 1035945575462789314) (lf 193520355377184)) (node (node (lf 7969822186296669536392) (lf 3178813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 13758980293) (lf 136905372803241)) (node (node (lf 14966579355) (lf 3359083) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 100617059360931) (lf 139648178307096) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 1810525) (lf 16711884985)))) (node (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 1237015) (lf 3490077) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 139652204838996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906181) (lf 15638241477)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 14027448519) (lf 16040943819)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 104466222637226) (lf 122610110881991) (lf 132507192090799))) (node (node (node (lf 13691617436) (lf 3162371) (lf 13691617436) (lf 13691617436)) (node (lf 6789194545579406164104) (lf 125356540198966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 8523604055)) (node (node (lf 118209782161559) (lf 3424553) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 1612349146650951718)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 12396716465226540220488) (lf 62129722662957)) (node (node (lf 95119098552483) (lf 3391869) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 119311307448473) (lf 9372022478413690945710))) (node (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 12027736550504854511682) (lf 140202699579551)) (node (node (lf 84122774184073) (lf 3506485) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318457409704) (lf 138554572243056) (lf 97318457409704) (lf 97318457409704)) (lf 1053962173398212802) (lf 132506789404873)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 6107586627) (lf 132507057823917)) (node (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 12765570287955624935450) (lf 16174948529))) (node (node (node (lf 10182836931263069331474) (lf 3522835) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703013) (lf 119860189937736) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154308) (lf 1876163)) (node (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (lf 33538661834773) (lf 14832771277) (lf 9150666052579048063144)) (node (node (lf 8191210140627843104918) (lf 3178861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 120960776315076) (lf 69826572574823)) (node (node (lf 1035923583082487970) (lf 1376296) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1144019320927797406) (lf 6241869853) (lf 68726792364093)))) (node (node (node (node (lf 145140367032329) (lf 17114587327) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 47830836387863) (lf 3277089) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (lf 128107132035209) (lf 15369543845)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 16040714443) (lf 1941613)) (node (node (lf 1400995) (lf 3539315) (lf 1400995) (lf 1400995)) (lf 104466155389082) (lf 122060287959238) (lf 140203907735759))) (node (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 136351656640566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026937276964839618) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3195179) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 3506557) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 977398781112287384) (lf 1657386792662171728))) (node (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (lf 118211393167559) (lf 1144036915530023070)) (node (node (lf 119307280507017) (lf 3424567) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691421747) (lf 139654889193596) (lf 3691421747) (lf 3691421747)) (lf 7315497035) (lf 128108608430249)) (node (node (lf 6375596055) (lf 3506533) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 10846928735012546469922) (lf 117657945423896) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 11732696719070832476190) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 117108257235091) (lf 3277077) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 114912455614661) (lf 1892515)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 15906611405) (lf 9150666052578913616040)) (node (node (lf 1297054836638056472) (lf 3162479) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 34638576115739) (lf 120960574849172) (lf 69826572574767)) (node (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 68725718605901) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548883) (lf 16980353213) (lf 548883) (lf 548883)) (node (lf 89462576903014139050622984) (lf 136350717116456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1614019) (lf 8389369933)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 119860995244116) (lf 15906218155) (lf 15906218155)) (lf 114912455614601) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 7449747535) (lf 1630363545496281130)) (node (node (lf 2617548835) (lf 3375473) (lf 2617548835) (lf 2617548835)) (lf 11584834534455803985946) (lf 52232641372183) (lf 69826438324271))) (node (node (node (lf 368669) (lf 16980582641) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 139650057355316) (lf 128104984289445) (lf 128104984289445)) (lf 117111478853827) (lf 1135028616360984732)) (node (node (lf 10256632915856673923090) (lf 3227941) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (lf 11437260579116744491030) (lf 1712209) (lf 68726792478821)) (node (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860077) (lf 119311441764553) (lf 140203773452495))) (node (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 963870386419851410) (lf 3211569) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 5839167571) (lf 132507057873101)) (node (node (lf 810742502202319010) (lf 3441023) (lf 810742502202319010) (lf 810742502202319010)) (lf 1135011022429847708) (lf 52233044189267) (lf 16175194345))) (node (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 1917034) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 193520355475536)) (node (node (lf 6789122479188201341064) (lf 3391803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 7315497029) (lf 136904835899561)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740264) (lf 1531274456545771540) (lf 9298226494919463764140)) (node (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 999920078253801626) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 210015244632158) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 102266661453876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 954848893111279762) (lf 3195163) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992677) (lf 131955623329876) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 1603340847750348836)) (node (node (lf 120409073901723) (lf 3424585) (lf 120409073901723) (lf 120409073901723)) (lf 101167217803412) (lf 7449731143) (lf 15906726091)) (node (node (lf 3422871587) (lf 3482023) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 1540278906820018198) (lf 110621361578709332567638062))) (node (node (node (lf 1417373) (lf 17047716080) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 116560447045686) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 8523604059)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 196819964190758)) (node (node (lf 6241361941) (lf 3539285) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 62127843418185) (lf 68726792478765)) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 11658617006051033448476) (lf 119311441666201) (lf 8855513644349823500462))) (node (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 126456320278586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 10330428900450345598996) (lf 3391797) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849709) (lf 138554169589866) (lf 132503030849709) (lf 132503030849709)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 2214846487) (lf 3473761) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 6107619411) (lf 139104127639725)) (node (node (lf 1368103) (lf 92369177608216) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 50033349713947) (lf 16175177905))) (node (node (node (lf 46731190542357) (lf 3293455) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 2080894) (lf 3288703019) (lf 3288703019)) (lf 1035945575865442498) (lf 193520221159456)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 14832738507) (lf 132506789159081)) (node (node (lf 12819095703) (lf 3391851) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 127005875298467) (lf 98967321215016) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196298414) (lf 6241869909) (lf 136904835801273)))) (node (node (node (node (lf 40134926082057) (lf 1720444884026638398) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 3178785) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 119310502109321) (lf 15638241445)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772796951) (lf 14966989007) (lf 16040943787)) (node (node (lf 1351843) (lf 3424627) (lf 1351843) (lf 1351843)) (lf 104466222637210) (lf 122610110881943) (lf 140203907735783))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 126456051843126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 954875284611965122) (lf 6376054815)) (node (node (lf 100615985488019) (lf 3457321) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 16040927463)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 114912858317001) (lf 68727060930637)) (node (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 136903762026649) (lf 1974385))) (node (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986883) (lf 1144036915530088654)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 131953275027628) (lf 139654083887216) (lf 131953275027628) (lf 131953275027628)) (lf 1679437) (lf 132506789404841)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 6107586579) (lf 139104396091597)) (node (node (lf 56628003266595) (lf 1245208) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672815) (lf 12765561280206010400794) (lf 8892402629997261095088))) (node (node (node (lf 10182981046451145187346) (lf 3178773) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094042157) (lf 125357748158536) (lf 4094042157) (lf 4094042157)) (lf 1477220814650114056) (lf 1876131)) (node (node (lf 32437539397651) (lf 3547567) (lf 32437539397651) (lf 32437539397651)) (lf 29140480991253) (lf 15906513101) (lf 8855486620552901755048)) (node (node (lf 1318945) (lf 3195245) (lf 1318945) (lf 1318945)) (lf 33539064487979) (lf 990910679573102740) (lf 62129856897103)) (node (node (lf 1035927981128999074) (lf 109962437656616) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1597507) (lf 51133398294605) (lf 208915598770268)))) (node (node (node (node (lf 110512261243017) (lf 140203706269886) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 128654940913716) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 1135028616763703500)) (node (node (lf 47832447000599) (lf 3391779) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 131955757547606) (lf 7449485359) (lf 7449485359)) (lf 128107668906121) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947558) (lf 14966972615) (lf 62129722712165)) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 999917878962077846) (lf 140203907735727))) (node (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 138550679928886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276964864197) (lf 69825364451415)) (node (node (lf 819742003801809042) (lf 3244331) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 114912791199944) (lf 110016382146554406048989228)) (node (node (lf 99517413531813) (lf 3539325) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 1117012018962530456) (lf 1657386792662171696))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 1753174) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 1144036915261587614)) (node (node (lf 119309428007063) (lf 3473719) (lf 119309428007063) (lf 119309428007063)) (lf 3959857203) (lf 5436448837) (lf 136905372803301)) (node (node (lf 6375858207) (lf 3539301) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 51132995624981) (lf 9298240007368016167116)) (node (node (lf 10847144912193109418018) (lf 119856968712216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 105015911309487) (lf 121510733373595) (lf 3080313))) (node (node (node (lf 99516339626131) (lf 3326229) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 119310502125765) (lf 1925315)) (node (node (lf 10404224882845128286226) (lf 3227973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 10805821596) (lf 3211631) (lf 10805821596) (lf 10805821596)) (lf 32439015923739) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 31339370061863) (lf 125355600674856) (lf 31339370061863) (lf 31339370061863)) (lf 5570617411) (lf 68725718605853) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548899) (lf 139104060407996) (lf 548899) (lf 548899)) (node (lf 10920724719606218145828) (lf 138549740404776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 8389369885)) (node (node (lf 117110136316053) (lf 3424537) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 125358553464916) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 195720318328900)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 2885984291) (lf 3408241) (lf 2885984291) (lf 2885984291)) (lf 11584825526706189451290) (lf 1540282755446358086) (lf 69826438291535))) (node (node (node (lf 630813) (lf 139654890193136) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 102266795671606) (lf 101716168319113) (lf 101716168319113)) (lf 117111747289283) (lf 1826911)) (node (node (lf 10256777031044749778962) (lf 3309861) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (lf 105015777091751) (lf 5436465225) (lf 59930565189709)) (node (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860061) (lf 136903762043093) (lf 140203773452463))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 32438747488291) (lf 117660227125306) (lf 32438747488291) (lf 32438747488291)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 1253401) (lf 3244337) (lf 1253401) (lf 1253401)) (node (lf 1369121227842879528) (lf 139653412798566) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3375457) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 6107603027) (lf 132507057873069)) (node (node (lf 1026915284316102818) (lf 3473791) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1135011022027194524) (lf 52233044189259) (lf 16175194321))) (node (node (node (lf 46731190509587) (lf 3211535) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944578930204834) (lf 1966192) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 963883583378350274) (lf 193520355475488)) (node (node (lf 7969714099905612644488) (lf 3440955) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 7315628109) (lf 128108474212521)) (node (node (lf 10671579287) (lf 3506535) (lf 10671579287) (lf 10671579287)) (lf 1116994424628740248) (lf 1531270608053633044) (lf 9298240007367613317292)) (node (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 120960977551514) (lf 16712016089)))) (node (node (node (node (lf 1597603) (lf 210015244632126) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 1474612) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 121510733455565)) (node (node (lf 954862087519248530) (lf 3244315) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 120409073868947) (lf 3457353) (lf 120409073868947) (lf 120409073868947)) (lf 103366241058964) (lf 7449862223) (lf 15906726059)) (node (node (lf 10699336765825203077155) (lf 3506545) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 103916399583387) (lf 1540282755446259734) (lf 140203907735787))) (node (node (node (lf 1679517) (lf 17047683312) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 117659958689846) (lf 128105521225897) (lf 128105521225897)) (lf 125907840344261) (lf 6376087583)) (node (node (lf 100615985504407) (lf 3309863) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 138553095848026) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 196819494158374)) (node (node (lf 6241624093) (lf 3359063) (lf 6241624093) (lf 6241624093)) (lf 104465954168998) (lf 7583965261) (lf 68727060930661)) (node (node (lf 10773132750418941878306) (lf 3219847) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 11658900734477227884572) (lf 136903762043033) (lf 9372026984762365821102))) (node (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027664488512367419458) (lf 140202699612319)) (node (node (lf 10330428896601853558792) (lf 3424565) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849705) (lf 139653681234026) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 4228128799) (lf 3490145) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 5839151171) (lf 139104396091621)) (node (node (lf 56627600613411) (lf 98966247473176) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 12765570287955625001034) (lf 16175145169))) (node (node (node (lf 46732801155093) (lf 3326223) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 116561655005256) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 1892581)) (node (node (lf 7969822190145161560200) (lf 3277119) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579221) (lf 15906480331) (lf 136904835670185)) (node (node (lf 14966579351) (lf 3441003) (lf 14966579351) (lf 14966579351)) (lf 34638710399027) (lf 119311307415701) (lf 62129856929871)) (node (node (lf 127005875364007) (lf 100066832859176) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298398) (lf 6241869901) (lf 136904768684216)))) (node (node (node (node (lf 145138219417609) (lf 17114718431) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716705222823) (lf 119858847760436) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 125358687682646) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 15906676933)) (node (node (lf 981886983818403986) (lf 3244363) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680295) (lf 13893198023) (lf 15772246187)) (node (node (lf 11476983971) (lf 3473779) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 119311441649815) (lf 132507192058063))) (node (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 128655075131446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026932878649893058) (lf 8523604047)) (node (node (lf 118208171532435) (lf 3522857) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 15638257863)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 125905424130211) (lf 3441021) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 136903761928345) (lf 62129856946257))) (node (node (node (lf 82814444134824463330082835) (lf 3293449) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 118210990497987) (lf 1004422578034032798)) (node (node (lf 119307280507029) (lf 3359031) (lf 119307280507029) (lf 119307280507029)) (node (lf 131953275027624) (lf 138555109113976) (lf 131953275027624) (lf 131953275027624)) (lf 5436448843) (lf 136904835915977)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 102157552558725185994768402) (lf 139104396091565)) (node (node (lf 56628540137507) (lf 109961363914776) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 12765570287405265141786) (lf 679987))) (node (node (node (lf 86321931657363) (lf 3195157) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 126457259802696) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154248) (lf 1925351)) (node (node (lf 50031738724379) (lf 3490115) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 14832738501) (lf 9150634525732254580904)) (node (node (lf 2214846489) (lf 3309933) (lf 2214846489) (lf 2214846489)) (lf 33539064487963) (lf 120960776315028) (lf 62129856897071)) (node (node (lf 1035927981531652258) (lf 116559507521576) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 4765294659) (lf 68725718605909) (lf 208915598770236)))) (node (node (node (node (lf 11275534473) (lf 17114833145) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402121) (lf 131953475846196) (lf 128104447402121) (lf 128104447402121)) (lf 11953868503918762827842) (lf 995415378645057692)) (node (node (lf 47830836371475) (lf 3522851) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 136353804124246) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835947542) (lf 16040714439) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 122060287959190) (lf 140203773485287))) (node (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 52232909938719)) (node (node (lf 963857191877664914) (lf 3260715) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8781505959783715651750) (lf 128658296356966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 16040911047)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 131955422773452) (lf 110016824881924623630434348)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 851282596235411612) (lf 1117012018962432152) (lf 1657386792661942320))) (node (node (node (lf 84672462880915) (lf 3260685) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167055019) (lf 1785946) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 6376104017)) (node (node (lf 101715094446217) (lf 3506487) (lf 101715094446217) (lf 101715094446217)) (lf 3557187619) (lf 6241787981) (lf 132506789388489)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 46734814781461) (lf 9298240007368016167084)) (node (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 122610245001371) (lf 25233924152))) (node (node (node (lf 117108525670547) (lf 3162391) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 128106595147973) (lf 1925283)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 1695823) (lf 61030211084363)) (node (node (lf 10805821592) (lf 3285391) (lf 10805821592) (lf 10805821592)) (lf 94902964506261946789871642) (lf 1761367) (lf 61030076833871)) (node (node (lf 31339370061861) (lf 126455112319016) (lf 31339370061861) (lf 31339370061861)) (lf 11880072519325024026691) (lf 6241820749) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446674) (lf 2089087) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724715757726105608) (lf 139649252048936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1630403) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 3490073) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 126458065109076) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 195720318328868)) (node (node (lf 102815008776339) (lf 3375433) (lf 102815008776339) (lf 102815008776339)) (lf 103366442524836) (lf 7449731147) (lf 1630362445917274154)) (node (node (lf 3422855203) (lf 3441009) (lf 3422855203) (lf 3422855203)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 69826438291503))) (node (node (node (lf 630829) (lf 139654890193136) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 1490998) (lf 128105521160357) (lf 128105521160357)) (lf 125907840311491) (lf 6376087639)) (node (node (lf 87421443301523) (lf 3326245) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3473749) (lf 6241394717) (lf 6241394717)) (lf 105015777091735) (lf 7583965263) (lf 59930565189677)) (node (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 119311441764505) (lf 9372026984762366017742))) (node (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369155862660497452) (lf 131957099724906) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 1302559) (lf 3408225) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 5704933443) (lf 139104127639781)) (node (node (lf 1026919682362613922) (lf 3506559) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 51133398278219) (lf 16175194289))) (node (node (node (lf 46732801122323) (lf 3244303) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064422562) (lf 2031736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1035941177416278210) (lf 1585318752055590944)) (node (node (lf 7969822190145161576596) (lf 3522875) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 14027432139) (lf 136905372803273)) (node (node (lf 12819095707) (lf 3539303) (lf 12819095707) (lf 12819095707)) (lf 1116994424628641944) (lf 1531274456545656852) (lf 1957999)) (node (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 122060489179290) (lf 16712016057)))) (node (node (node (node (lf 13020446866) (lf 210015244501054) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335525) (lf 109963242962996) (lf 101716168335525) (lf 101716168335525)) (lf 55530236715075) (lf 139103053766869)) (node (node (lf 954862087519273109) (lf 3277083) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906349229) (lf 138552693194836) (lf 15906349229) (lf 15906349229)) (lf 114912455598217) (lf 15906709733)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 14027448523) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 12617996332616565440534) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 16913465584) (lf 1679533) (lf 1679533)) (node (lf 128105521160329) (lf 119858981978166) (lf 128105521160329) (lf 128105521160329)) (lf 125908377215173) (lf 6376054863)) (node (node (lf 118208171548823) (lf 3408169) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 1612349146650951718)) (node (node (lf 85837127663781805736280084) (lf 3408215) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465954168982) (lf 7583965257) (lf 62129722662989)) (node (node (lf 10773348923201055662114) (lf 3375485) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665325) (lf 136903762026697) (lf 9372026984762097385646))) (node (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 131953878499386) (lf 96218878664867) (lf 96218878664867)) (lf 12027736546106405347394) (lf 140202699579599)) (node (node (lf 10330428900450345598984) (lf 3473717) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 136355548954736) (lf 132503030833321) (lf 132503030833321)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 6375612447) (lf 3514795) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 5839151123) (lf 132507057823949)) (node (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 12765570287955625000986) (lf 16175145137))) (node (node (node (lf 46732801187861) (lf 3490067) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 117661166649416) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 1925349)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 14027432133) (lf 9150666052579048063176)) (node (node (lf 14966841503) (lf 3457387) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 121510330671253) (lf 62129856929839)) (node (node (lf 819750800968704162) (lf 102265856147496) (lf 819750800968704162) (lf 819750800968704162)) (lf 1144019321196232862) (lf 8389369947) (lf 2072701)))) (node (node (node (node (lf 145140366901257) (lf 17114718399) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 30238650343447) (lf 3244321) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (lf 119311039013001) (lf 15906676901)) (node (node (lf 981886983952621714) (lf 3342667) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680279) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 1368227) (lf 3506547) (lf 1368227) (lf 1368227)) (lf 103366643761306) (lf 122609976533143) (lf 132507192058031))) (node (node (node (lf 148439304618014) (lf 3219847) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 131953610063926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276696404162) (lf 8523603999)) (node (node (lf 118209782145171) (lf 3162411) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 15638257831)) (node (node (lf 14832345243) (lf 3539287) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 99517413499043) (lf 3473789) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 1117012018962530504) (lf 62129856946225))) (node (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 1638472) (lf 129204227498147) (lf 129204227498147)) (lf 127007083520195) (lf 1144036915530088606)) (node (node (lf 101715094462601) (lf 3408183) (lf 101715094462601) (lf 101715094462601)) (node (lf 131953275011240) (lf 139654620758136) (lf 131953275011240) (lf 131953275011240)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 1744981) (lf 139104127590605)) (node (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (lf 11732412989545260630046) (lf 122610379350219) (lf 24830951474))) (node (node (node (lf 99516071190675) (lf 3227925) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 128656283091016) (lf 4094009381) (lf 4094009381)) (lf 1477224663142137864) (lf 1892547)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782372) (lf 15906480325) (lf 9150666052579047833768)) (node (node (lf 2214830105) (lf 3342701) (lf 2214830105) (lf 2214830105)) (lf 34638576115755) (lf 118761551593620) (lf 69826572574799)) (node (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 51133398294557) (lf 208915598639164)))) (node (node (node (node (lf 13423018121) (lf 17114833137) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222821) (lf 136351522422836) (lf 101716705222821) (lf 101716705222821)) (lf 11953940561512800755778) (lf 1135028616763703452)) (node (node (lf 47832446984211) (lf 3178789) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 138552827412566) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3195219) (lf 4093878299) (lf 4093878299)) (lf 11437233557518980268054) (lf 16040845519) (lf 62129722712141)) (node (node (lf 55528088969251) (lf 3408249) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504349) (lf 118761685827734) (lf 140203773485263))) (node (node (node (lf 13825851550) (lf 3326211) (lf 13825851550) (lf 13825851550)) (node (lf 32438747504683) (lf 1523770) (lf 32438747504683) (lf 32438747504683)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 963870386017198226) (lf 3309867) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 16040911015)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 131955422773448) (lf 110016824868412175078228012)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429913260) (lf 1117012018828214424) (lf 1657386792527724592))) (node (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 1867876) (lf 129205167022243) (lf 129205167022243)) (lf 118211393151171) (lf 6376103969)) (node (node (lf 119307280490633) (lf 3522871) (lf 119307280490633) (lf 119307280490633)) (lf 3557187603) (lf 7315529805) (lf 132506789388457)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 51132995510293) (lf 8855504637150434525356)) (node (node (lf 100616656707747) (lf 126454038577176) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 122060556427466) (lf 25233924152))) (node (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 110514274869385) (lf 1053968771944300706)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608667668) (lf 5436465223) (lf 61030211084331)) (node (node (lf 10805805208) (lf 3309935) (lf 10805805208) (lf 10805805208)) (lf 11584834534455804051498) (lf 52232641470535) (lf 61030076833839)) (node (node (lf 26940786647049) (lf 128654135607336) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 8389369941) (lf 16980484317))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33964d1896099c701b4670cc5d0fc1337e05880ea99bb048c3324cdb926a253c46e4cd98012002c33f4cd7925e26cc4c84bef8a86111c20c8585164215824d0cbef134130a66148cbe99ab06a417f4b238a862c8a669c92d1339334604d85889997332c17c4ccf8ece1f4a666c5430ac1332e49688c899931dac4054cc7887a128265bc71b196d33161e3880e99870d541984cc1988e2d5a65fc5430ac532f60ba86689977311c3434cb98fc62d043434cb78ed6202c426c9bd109a25443434cb5899e179a659c0570b4132c65b182fe995f111c656c77b0d5132ae3b58ca6995326d442289550d0d329e318880a994b150c2ff856317fe1fea651c2e106392bae575895499430d441834c9f8a5e1ee264ec52f0f7d326e22386ac99331dec3554c97882e1a1264ac54d1061324e3918c918bfe1fca647c40b0af1323638c880499171c8c3fa4c8983a21ab2643c601190b151c2a48b0e99071c9420d868499030b843eb4c7f8e361a1241ac9ad10692c6658c803698fb026c2c54c7b81360c7a60dcc1b08e131e6223852f0f72260c57fc9bf15fd31de16c831c98eb1c2438184d9096931ce03482f8978f01b45e34c7183961aaa42bc857005131be3fb8c6d97721f7a635caed134131a62a18c6780da158a632c4190d09318e1a487de98c30b7c4184833972e1a12418c8331061317e223858498bb269c5cc856298b701b417c4c598832315e34289570ac1315601b878910d6250c4bf4c53848609242e785cd01ea03e425984ad161d24464d58910878310042748438877f0f0401583be8653063c194830a98a3079c11c4c4f89ea10ca626c4f50871312e2f385df0b42016c30a810e985f167424085a0963b185458e48cb985e232a624c5a70b3d311e5a087da924715944918843188b267c3ed4c439606203a620cbdb0fb530fe4c5890c987b189c3324c3b879a2fda61ccb8d133d30de5c68566986b072c1984c33970626ba618c5ad0fd930be4d988ae985b111c3188bf718572dac2c24931934624c2614cb210b0924b64df892c984f2d644a84c25806e0f5c476c86912fa23b2611c4470d51308603f810d00b92fae43e89ab112521b62808bea908300dc420886c983f0e841c04c1d8a5e19a260dc95d137e241a60cc54b0c4e173a60bc10d0bcd2f9e5f38476982b248c4d9894698271f542b24c1187fe119a607c785101530361a887ec981704341cc48b58e9e00c2425c84b116922c64d188b098132e0c4a84c0782de301615b83ee98072e5c5ab4be58ea62f92600caeb11992ffe575892497fb1dc43544bfb8ee21aaa5fcc3df07252fde318880e96072c0c4de4bf590162fce5c1894497e30adc01f4bef908a2522424c9290fee21244dc4b1f963e26f25f6c6350cd22fae281880a91d323a41d64be99366232a5f3c90912a726cc4a94be58eaa00c25f1c9a7110f253c4434be18ef61ac25efc42b0ae12f763ee8bdb908a2682444c9ab11112f663768b8a97af203c286880c97ab00dc07e8865111726b44454bd38e5a1a1a5e8c5850a16202a5e7c84d137a203a5e6c3b307252f2e4d28b390d552f262188030978f150c2b248b386a20cba423c84711652f163228bc38992179a5e0c4250ae12efe3ac8030977b21344de880a97771fdc5dcc99f176f26cc4d84bb5908626c43fb4bb38b4a1fb25d8c6c90fd92ebe58388c8975b210c4af4bab8c56203a5d4c6250b392dc632485a091ab2dc446a4ba796c60bda5d2c2fb11a7212c4694ba3909a26f44064ba1933e1f7a5cfcb850fbd2e763f0899f1366232c17d4b9b869a0cc25ccc84912512e5e2b2895792ae262c4934b9585f62e4e4948b91929e23425c7c909171b26cc4914b8b86b61fb25c4cb2b119d2e1e0df8232970b26745c1c9bf13792e063548b7f96b226725becb410fc12dee4d089a3130d2de632385a096ef17bc3fb4b75888a1aa2455c99b11552dce1bf88e1909a23825b8c84d133a1f8a5b7c45d16c9243e424890e96db112c2c2850d0d512dae49889a313852da643389039336240a31cc54b0c72112c2c24b67887a1aa25b2c5a30b3d2d8e3f08b3f967e232a5b0c35106612d7e22e85a90b3d22f6447897d11792d7616d83a105ed2d6e16c833903a20bec35688c916b326fc4ae4b5788321a225aac07f0ae92d4e2d2859c96a30a541254b4f922226ac47b4b4d8e361c0a5a5c7230e012d264d78969937e25a25a3c2bb007d2d16276828300612d0e12883949683254c59fc9b3133d2cf6050809f15e52cee46d8b399316258a59bc05f0ac52cd61f1865110352cce0a1839296630e4c597c16f0bc12cb608685e09657211c4ab4b2981360c72593c4190ac12c960e8831a964716242b18b21925a2c7e4268920961b001c0d58b0c963b184c0184b1b876e2bf258cc865162f00a441bc83710b12c560f282bc96271da435548319062001a588c06f161f001c586c029106226ac42b4b0b8fc20c6c584c99d160f26fc46a4b019602218a582c92d160721344ce87da960326ac48c4aff92ba1aa257ec74b0e9200c257dc4c915f3192c2ef4af7879a203257ac45d0b312bce0ea81d715e3001c01b8835135a2192577c865006d2bb63f98aeb908a26d2574c0b10b3d2b9e03f857695cb02142bb4ae395be289c5708341037e27c2570c337060e2b7e5138add867a283256dc1330061) (ReplayFast.packedGroup 6 0x1b843f6493b84fe070a49cc1a70d0d23c61548e2a805323c4014400791e2001a453c8f1114d21ee478887a806f250c01b483d928620f242ac94310a921764be885c907f25f441f483b92fa20ea41cc99b1071228e4cd88a29103266c4404877933621da429c99b10a515564d68554926b26b44b94913935a244a45cc9ad117122864d688a090eb26b443a48b7935622da43ec9ab10f921c64d18870923f26cc6c8418d9366063247ac9b31275238e4d988e290df26fc43748f3937e24e2434c8f310d10156479805491cf23cc47343fd929e0ff2097c94f025d21864a78860913b253c49f489b929e24d23ebc9990fad22464cb87d690e3264c3eb486f931e1f5a435c9950fad155648f855487fb23d41fe418d91360632434c89d031904be448812e80ab21c402a486190de015201bc86b006d2176434803680532184014485b90b600a241fc85d0051001e41f8006907b20f4003483b9076001a41cc839000d0f663b883d899531cb46544ce38692338a718c7691845379e1af8de69c5f1b846794def84fe37ba5a8c26b16a136162748d849c5b06cc0dd82629c5709f41694e298286188c713c02f0789389623787b89c470c6c674880c9c2713242ef498b899214824b7c98b12dd31b66368c8a92d7006c076470f8e1e1792466c9a3119921964d9896a90b3385c3c0803710ca26b442c8e130e561ca40144e21885a1a8a4d8c7df1362267a70fc169072538763a187450061386e12c839090c7218c01b4e198506098a210c47508ee0fd42104e178c0a38561d487f69c271fd43f983a9074e180c0144e11854e0a9418d4e0f87aa383631b880e9c1701a41d482f89c1304ac17c485f8052250c42f4e078c76152c2c24e059882261a701c71d0fe926262f78a82929726244c5894a9c030b6404d833b063e336c2c64dff976e24ba485c9a3121611d245ac8b50f7137f6048831e9bf71b8c3f64835906a001a4c8c5ef1a5d20de1628029106e230a4b1c9a51316258c4cf89b313221aa43eb8df987f6113247dc99b11f537de12e83909beb017c17c48f9935a23e26f9c71b151137c602c8133011937be0c881c89bdb006c0714deb8a4610f42524de9832a0e424dec9bd0f75379e00d85b501d537962f787f29bc72dac6684de198661fd26efc39b136326cc4d887f49bbb16d43f64ddb84fe0e426ecc79d103523b60ea86aa87b31dcc3ba803711da0f626ebc62b1bab1dec4054dd3898a177a6e8c53116032c0401b4dcf8c56343a6e6c25f0721372e22a859e9b93102c3444dc78dda1fb26e2c6471035370e0e582309b8305cc3344dbf96fe1f6a6dec40b0a46127a68dc7b912bb346c4ae4dbb8dda33ca6dcc54b150536de3dd88b58fea2edc4c2475d8ea222d23adc75b005e1d7247fc9ab11fd36d60f3832c92c3268c4b086aa9b670b841e683809b632bdc5134daf83d60cd26d6c02d00561d7a1f6c16b02de2d4a1f5c3ed00720faa6d5c4470fb6334c2c64d63936a25243028d630fed36a61ea8643101d347668e8af69b4f357c4064da5856a098a6d1c6190c2e00c2112c227044a129a6d0c4ff0b09367e016802f0779366e1ab80b11b3603ac6cec4890b3d366e09c817b02c616726ccc16f07dd365e29787690e3a1ee26cac7dd16fe1ab26c9c30b060e04fc0454c578a8a315a6c8c9910fad363e2a28b269b1b1b6c3514d8b850e0ef26c4c2db05b228926c3c5a50ae92e260d48b8919fd335e0b585a09903320466b8cd0975b1f5c5d686a890c726ac4314b8997120bda6c2c401099d360e3548c270d0936063eb8cd70b0925e64d589789aff00dc051886912fa220a6bec2db05ed255e2b089570d1135ee59d831a9af310642388b8f0ac135de16c8b289aeb1c8c3f94aed83961ab24aac68515da25526b9c72d1ae524964d189249ae710646b8c56115da2492421c7b910862612654cca90fe535be4d18954910b268c4424d5f9abe27126b6c7150bcd35ae0c9867e9ad31cb45fe8d1f0fe5359e4d1890a9acb168c57a4d63824a19926b0c77b19dd237e47988de9abf2ce43544d5d8016016c65a4d5b8e2a0e626acc00b08c202ec2d04d578e5a31926aac4190acd354e02d83929aa306a417d4d4f888e35362c286a91a972ce44994d49970a202a6a3cbfd19ce203a6a2c72d18d524364c5890d08e5350e4e287bd1a83262c4c44d3f888e34f6297847098731f6c61c85609723111c6768d210b0924a64948b9105f134ee38d86869a731dc42238d379856202a433c867006d31ae63587da9a6b111c2c54d3397721f6a698c03710d225f444c8178929b253c4a64d2f8e3a1fca696c00b021a32d25a4cb490e05210e42189b10fe534ae21e8d2981221632693cd210cc934961d087f69a470e6c3fb4d21925a251268fcb59135d34763dc89bd937a346e4df89829a3302140764d1798661fda68acc331015344e63587dc9a231dc4687cb031015343633287f71a172edc4a34d0986ae03aa683c7690d51340602f8d009a0b01fc1864c4981623122681c363010a0d9a680c40b0aed33fe0d4868699fb1c4c1cc484592c2211467dc9c3101533e60fc87ba99ef1c643424b6996d200da4d0cced13421f6a67ac45d0daa16a42524cf38b521fb2678c06d05f533be0e886aa99db14bc3314ceb83a21f5c3558bad975a2642674c9c311b3268c46c4ce79386)) (q (ReplayFast.packedGroup 6 0x3cf63b58ac89d133cf40bc8e8884070b6c3ef899f17d20bec03680671db212ac4d3894d133a2e0c4d2884711c6203440786370c6a3d4c7a4886315de213c44988c110ae222c786817901fa19ac1c385290a5a062400b82c704053d5607785e09ea70a6c15282049e931f7c4cf8b8d1e913d3e3ef899d1706203c31a8637101a267c5f484ab11c6067416d8f4f05b617f47a8cf07123d3d3e7a18f4f0a8e247a7a7c83b1072223c43380fd05420e1a7a6c86315de215c786841b0acd3d2e3ef899f17d212ac4ce8b83171a202c40686370c6a0f3c7a4c86310ce2bbc42b8f0d08223d0c41c4f478fbe267c5f48ed90956269c4a68b8d05b620346d883cf10c6219c577889310ae3c342088f431072067417d806d1e8b274c0bc80b10cd6167429485ab14ad3d0e2a4806719c110462a384110ac13d065ed88e49e7f0c747088ea701493cf6449889510c63c3479dc86d0cc53ce65ed8f378fbe299a79ac52f14e53cce20c868c9e632f9457e8f289e5f1dc45304f2d94be3c0436d877114c93cae55a876b15653ca6531876b14c93c9e2d484a69e4b1eec3dc82c11ce13c8e2a185889e43026c4e549638a8621c2255c2db073e01bc17c41db951e281456a89630c6218d431b8625068e1f7c4cf8be91e16267458389a5108e0b6c255880903b53c7617c811d0701076e54f8a0515aa0d1c5478f1d1e462fa417d8a9f151e170477789e700c23c8454f8a8f0f06076c5778555800a155448f4f1d940a2b541a3819d1e3a3c8e51d831b03a219b45614f1d940a3c840edceef13ce0c443bd876b0f062b0c43180371aca23044568a7d058e076c009820889572a7c5028ad5151e0d1c3ef899f17d23c2c4d3894d133a2e0c4d28b39108e219447185c105b6203457b83cf14762bbc43180371dde230445689e71e460bdc17c819d00c201a478e8835162e12ac48f870107f6139438f84df0d520b1c33581db01920822791c80d079e2bbc5028ad517d23c2c432839f06de2c5c7348f218cde2b2a78fc461001d39a638184d90e11258e31886350c6e18945028ad5068e1f7c4cf8be91e16254c16d8ab903523c541cf89630e4a3bf456586751585258e54f899d170626944238d41101a2bdc1e78a3b15de218c4208b17118224147778f19058e279c7348a7d12c635945614f1d911622e41268385008a03f278dc01308ed3c66397852d0f713bf60d48cff0f0e3bf2392c7830e493c5e3a38d849e2b06a45b18d7c9e2706a43464f11805225043054bd585422f52761c0451d853c3e28b8d849393239c4e44f0d8c0217f458b4f0b868e3b6616d8ed89e130bec2ae86889e0f06740d28c84925717ac2a282db068a01b46338921125623cc46985cf06e20be25cac06d172a319a782c5470a9220c2781cced13c53c0652f86c914c13bfe2a988389dfb1a2457784e3162d3bee39e802912ed3be61fa84509def1c6c297876b0f713bd60d48ef09de711bc3314ef192a62fa43448d0105f53bbe2d38eed81621672775c551123d3ba60bc866a9dcf073c0e68af09dcb169c2b84ee38ef635266a487dc9dc317b476fc5290cc53b761a387de9db702c41974ed9873a069417b4ed791fe23da76ac5530aa203dc5784ed3958e14bc53b4ed18a863a8a767c9a7129a198a5fac77117ea33b2766cd2119d93b2e2a18d389d932dac4054ec79c920f3419c81d11d8b33a473f4ec381fa01cc43b888c9d830f3418e4ebf8ef6247c75ec9c110151c963438aef0e4a2c5a75dc3d1079e2c6275cc8391176093275bc0f9161d3ad643b885a9d67107c00388fc9d63157c17e4eaf91e625a462987029d1b3a3407d4ead8b12054448f80fb1d570b7441c888c9d53052c025811b01f53a9e44088669d4b3924751c91f13812fae0a580f501f205e45f580a29d4305e474fc83f11313a76282844f1d37001c4824e9985b6247a74bc5fd1d2b106c2b04e93942a189c5094e919506189c5404e8f912605e2746c88b15dd3a2e2a585889d1319945f685fd16313a1e4f8834714193a167428341068e2822742c9eb067a27b2740ce811d0718ac3188a929d032a843138aae9cff0b8418d4e7d84a61c5a73dc57707fe167a73cc64f1cef194401f4e758a26146c2524e73801e101c2cf4e718a5a149c58c448b891612443e94e6f81361632736ce6d13da0d2c4e74e6d86860d044e54e6b946a1c8c5184e698696004c1054e678bde2aba732ca3914a2392456b4e6393c6277c6cb89d49cc305b4060453f8a2614fa72fc51b08d539762f78aa69cb7395c51f4e59879a289a72bce49144d39367268e55959a1c8c55d4e539c9228dc6648a349ca31da43804e4f82d2043a726c6851575392e39186849c7738ec5638723156939261e6880e9c8f281c5628c891479391628f87af0caf00e432d46538cae00ec3294e4382da02f2720c423093d38fe0b680c29c7b064c1834e3b8e3a1cb45594e39821e179271bc5ef154538d633d8e338cfa003a715cd910c4215c26c8c577028215c24dfc0b7065d26ce04280e6932b00244ca49ad9a4a1fcc3968a1693570e843968997134730043fa499b805a043a4ccc1d1123e1ab42c0c581063d24ee0c8893a932f06a45ae499580fe264e1858309051607124c7c4cb098a175c21a857092fb16bc4b9c6d50fd9253e2d887ed0162366c5b280e908fe15da4a1c5af127f) (ReplayFast.packedGroup 6 0x28ec58383cd15ee3cfc18e8885809e247a3aac7550c5629742f48bd50c4a178407785df0c620dac44289f713961f7c77785a7133e27b42b8857511c636cc20084e9010601e41cd810f100a00ec57e84ce97ab0d1c76e899f17d238244ce8b07134a30fc47189531f2618942f485e101de197431886350c6e155c16d8fcf101a0e041c3839b05422014577886710ea22e458b890309c23f745ea876b049a00040ce807305f52f565ea8fdb1cfe3cfc23881d100061142704c2db1c111d563158a5d0c62189416d8755140a279c54f83471dba3bbc2d3899d14762c1c1e68fc08eab189430785e10bbe03bc31886350c6e189416d8fd9110a27dc4e587df1dde169c4cf899d134e27b42ba857111c62c1c4a68af71c2236cc04184e910ba0e6c1cf839d0062226440287551dd228027ecc3471dba267c4d3894d133a2c1c47189531f2618c431a86370c4a0b6c7ec880d07020e1c1cd839f05422014577885d162e22640bc8ee90cd614a47ed8fdd8e9a1d0452f8a6303521c927edcbd5153629e473f8d6503a22afa7ecc6311f9f18947a8c3cd1e9f289c4e98f4b9dde296a5eac9d3146e3bbc54d492b85b60be41c0837f00ce05545ea4203840639944f88f4b14b2203c4958fcf155618042fe8f4e9d1321c44a44e658c562972101ce65040627c47448f5114b13f463a388049ea318042fe8a671e9f01b41a282db18c6267c5f48f5105f53a267448a589c130e7c7044e898c02299c40783cf07a23e4c7444203840627c27a3ce870fbd3d167868aee84073d3c52c8a670c6a17047c98f0d1f96080a732c36b1e8a3f447248e6513da28ac7ec8f469fa30b6c31b86350c623f4450189f513da3a143ef83cd15ee3d0c4cf899d171a2fa45838f3f1cfe38440368c6715de0bec0c18f6c9fa33d3c52c85c114ce39641014f459e8a3f444f88fd994b23f3e40783cf07a23f3c5334fd7833a0bea7e7cc631f9e269c4a68f3a9fa327c47a7cf4f14b131ce16d839f18e53d3e2e08fd11e9e299a7eac2db033a3db47b78fd390de24827a7c06d068a0b6c631899f17d23d3c17d4fd1879e18d431b8fcf14cd104616d8b8d17d23e0476c82fb033a10427e7c06d068a0b6c6318f93133e2e345f482fb033a3dca7a2c9f11e8a3d2e52c8a671e8f203c1e783d11f263f3c744cedd134e25347444f4594b23d142e08a6704070d1c7a582029e8b3f447a38f449fa32f6c76e8a669e8f18c47e789e51e8e2a727e7c3470fbe2cfc2554f47878e3d1c76d4f4592923d145338f93868e3e4a7a2c6311e8a296a774ce711dd13d1e19b88090c6a18dc3128f4714cd3d161e786350c6e18947e58863162e224c7a24fcd87461fd4137837e9f970f441e78aee9f9321b428584749f8f1ce449c4ec185c23b027e2c07d02893f0e40783cf07a21fdc3f986631e760e8c26f8b189f830c74048859c9f7f139c29d4fbd818e19924c4c5ff13113eee79d86651d1f218c0918e8e9f6b18ac79d866315de2c5c41a84d50aa217327d8c13d01d93e5e2f7862b1a4a3c76619880e96e72bbc292844308e92d8e0ab814d019d232e0d28ed904ea232c105491b96c60be2442ce8506923ec44e54035806a054616d83a11e3900d616d83a11a4a1fd43018b731f6a203c4e189c1138e221446688e3129a35f417c838106fe2c5c42b883f033a01147cb891b116e21e4019803502a20524039824d0e3a19a406780130a613c7670b89b5135e23344708f1c9f73385c6008e0a9f6f18d431b82db07423ed44da89af119a23845c182f907020dfc406806117a93ed631a863705b60e8469287f50c062dcc58b885f15de25d47da880d1386270446688e31f2e0e027dac2db07421e0c150877906fe1cec47288cd132d2dce16d8b729f673ad40394edf8c063b7a051c58d0b0a013c0514fb18c4a18c477789f69f5f2bac3fa4fad8086153c2c44fa7962e3e9c5774fab834a0bf27d4c89515de05e429286689f4f18d479d886d0c063a843344fa5879e0f4442e8aef111e349430183a10fea385c1e882db162e09bc1c280fd00a621ba7d1c9b51f3d3ce679c89b49f4310bc3514f9f9386239469286031c2e0f3c1e882db074235f476c8f97033a2c5c42f838515de22fc31a824d10b2202a7ccc3cf07a23e627cec42f0ae13e6e6be8ed9033a2c3a025c54f009616227ccc7df133e2fa476c8b1715de18d47c84f9785b63b6417c883f008a3e5644780fc9f23270c4a488951f222bba7c9cb631e153e4643681790cd13e3e0a686649f1b0b6c7c5c87113692dce76c826f16e623227c4cf8514b53e1e03782fc9f0b16b47764f8385fa158c0ce8f6c9f03152403385629eff2ce44354bd18c822f427bec50b0b093dee3208c2b181d10462088f3b8c6a3cea208c86308222bba7bcca1b0ed628727bbc43d08e13dd64318aef1e1a3db467085610836104c42b806510693dce4318aef1e1a3dcc7b68ce09ee701ac031841190ae104441a4f718c623c8a7b7cf0d18ce3db62a3854910693dae4678b2b16ad3b160e88ec510193da60ca82609753235c4e0831d101e02445d44f679d3227027a5c7df133e2fa476c84ab134e25344ce8b83033a3d3c7a583d1079e20247444f6580de019c42b885b1062214c7b1c1cd002e081a7b0c54315413d7e07e83809ebb3d5c2d08f5b8c8a00fa7acc5ab08ba167a7abc463007d))) (q (q (ReplayFast.packedGroup 6 0x7e478086af088e10f45748a5a929f0d5c4a78fdb94b6152c4384f318b660d5c3f687711e5a29840d4897d0042295c2978dc100be020c17e8f311e2f0e6c40285e919d937066e080ec996f3c5c0ed442183b6208c0628f1714ca00747f68a5d0c5629941a289c3119a3b6463982db196e108452b4cb793820d1416d85af196e1b847f34cb794ca270c67289c1068a0b6c65b8a611fb63f9e77a8a5e9fb710bc5b384a2996f2974315866d14be06a465b8fce9f8305d458c4fab8a2214f278bc82314ba29943158edd99923f6c4054c8d94d23eac0ed82db1046183c7f3880d138627144e38d6f119a23646a0894d14ca3b744e985b30aea15c402f8f17144e0ce418d82fb05f207e41cd8c8d0f753c5e20585b306ae1fb47f98ff505fa0e6c40287190d363c4c52f4edd8b82155c16d836b068a31cc76c8f170b4a16bc52d8a570c6214bc6768edd0f713c5e1a280c50c1e15d42b88fc100be3e4417d82f90bca06a41cd851714be3c5c4024ff19c9e17927f3c1db10463fb45324fab83b63f9c4e189c5119a35047f88a69068a0f4416d88230c1e274c53285b30aea017c7f68fab1fea0bf41cd839f100a3c9638c8f249feb0cdc0fe81a90f7a297c297894314ad3eae16d839d1f553fc60ed8fe7138a35044e18d67119a29a41e783d105b6208c3078e5914ca3fc44e985b306ae15d42b887ed00be3fce17c82fb073606a4402869b14bd3fc63078ed905b631cc7388fed1e4a1c64402839b05f2017c2ba85790b5e102c78d8a569fdf16bc7ce4fed8ed63f6a7f3cfed1fce1894318880913a63d2c6d84fdd9fba202a7f6c0c51fce18943188a6914b6183c7f5cd871f2217827f4c60f14d13f9e4058a691fbb208c5328cc91fb71dc47ee4f998cea2982101c2030bbd076e0ed87ef10513e4e300806f197d3c1e78385590a5a198a788c5670aca17f478347558be21d526a8c6650cc6052c0bc852d1d3d10861a28557138e25344e18d67119a004c2978ee11e36198c42d840b0bd223ec2bc842100be354277ec51b0cb1049e2978ced024e19a276ec4e51e21076e0ed8b0314cd14ae295871f0f711d5607a85ce83b7299c0ed882888e7004c239455582d201721b8cf910bc9076e0ed89f0840705a42f241db8406076c2aa83710ea92fb63328f3b1a611d564078347079e0f4476e899f134e2f6c5f4894d0eaa3e645f6885d113205e426ec66909ba19925f6cfe710150dc61a3880f079e318c7c9899f134a269c5f488f5187e25346398fdb17da297477e8fcb162e17b433184d50b9a17441b88ed5033a35f277ec653101613f4607865902da3bf452b8b6f14c13bf60098fc897db203c63189a7129a0d1c4cf8be918e6269461f89531f260f3c1e8880b17da3f9c7e58b171dfa295c2948f1b09c2198a77ec60f0b463e7477e4fe7981e1e047eeca611f9f19d45314f518996003a5f6c60f18c6269c4a6899d125a267c5f48347101e202c16d8a5b1ea2142c3c08bed0b1a031c17c82fb073606a44028fcf0e82298a7e7cac71fa22ad27a8c60f18c60d1c4cf8be918e6269461f8f93018a3f2c58b8f5114ae16f4294857108163c6a7a8c60f068e318c4cf8be918e621944a98f93018a0f3c1e882db1dfa10bc2bc805f1f220be42f2839b06de12a44028fd10e323f743838ac68aab0d1c0ed880f04060b6c2aa8fcf1ea23f9652e8fe38fbe152c7f0c91f133d3f3e1a3880f1016318c7c9899f134a269c5f48c3f129a31cc52e8fcf14ae004c7e48ee11d753f3e724880f144e03141e38fcf14b6168c2cc859d08b2115405c80b71fbf003c1b4803f1fb307a41964fcf98c6267c704c2db0a96247a2aac34705b60dac30785df0bc21554631899f17d23f047ed8e49101e289c0628f910af213a42008c63134e25341a3899f17d231cc4ce892d134a30fc4a98f93079e0f4440582db1c1216f452d842f1dfa13f42858bed099e163406382f905f60e6c0d488050e822ad277ec03712fe3f3c55a81a91dfa1c943c44fcf868e3f7452f880507363c527c8c13300b20222704c5a314ae004c7e78fc91d7515561a3880f079e0f4440582db06d6274c3ef8f93133e26944d38bdb17d230fc4a68fc10b62295c3aa8f991f22155429488930cc6218c270850b08e11d5640783cf07a20b6c1cf8e091f760be22aacb1702f214a433441db94ce18ac10185570aaa076c556455593e21d541a487df133e269461f88470c56080c7c98fd9101a155452e4ef9802611d477c84768aab0d245f48c7311c6189416d836b0c1e3f042f080ef070e0e041cd88050542189430785df0bc2254c31886350c6e15545778fdd11722a6c3b58a99049a132c57e8181118f040c00745558542254c31886350c6e18ac2ab85a3118e1dac57788b9049a00042aa48c794ae004c1a486310c6a18dc3128aef10ce00dc7ee8b171206231c2948fcf058e11d423b8a3704120fd40e884509fb33e4c1a487df133e2fa44d28c3f0c5629741a48c730c4a0b6c1b58fc10c62296c2d18fd89fb71ecc4164fd98c4a183c2f083cd0c6a295c5138ebb1f9f0314009852908ea11dc21e840b0b4215e405b813301112c260e887dd161239fa7e0c60f0ae215d42f085df00be04cc02c810f080213a417c803b0736133c5eacafd10091d5631886350c6e189410182db0eaa28144f38a9f068e3b74777899f133a) (ReplayFast.packedGroup 6 0x1fb27e0c7ef10553eee7d28fb910ae180c39987f29f7318141d287f69f6f14bc6768edf0cd218147e048fb91f6216a7dac6051d753ea64a48d631dbe215a7d2c3a31f471cd43fa4f9f9262249479180c7197d33e65fd872d19f21a1a7cdcd0b0fe53e5e39587f49f1316ac7764f8783a239fa7c1c1cd0d553dbe2b88f65880213a421a4f4f8bc23cc67c8857898b7316c5064f2d8b5e1082792c44708e13c463bc84709db3198c0a7866a9d8714b427187b89abf15142b04d0181de0e1262dc03514d5300621f8b7297af10bc5dec5a30ae1265e02180a4929f169c2ba41fb8c1e15d20edc5b5127d00d601a89f082a314bc4f9403583f60e840ed82db006a05447cb8a590bfe34944d788e117060e044078bd7101a055416d89af11c20dfc1508381136a233442e8aef111e3e342a48f6d01fa06747c34451980234920a8c3a105b60f441e78a591cb217fc69289b5135e26e449288cd170625340a889d31e763f2c7c18fbb0c4a18c47c44151868a316a030cc0105f100d60fd83a10fde076c16d855710560184312862b0c6e18c4228894f132e054401a89b5135e233447082f91d860e024cbc3391e9d253e16d83451f7218ac7db44519cb2297452d85a51dde16645a989d31fd602dc1a285e90c22349404489b50aee23341ff8997001e19cc52f40618aae0e8416d806108a23e5c40789c3138223345db89d31a4a16cc2f480350aea0cdc02f82fd03521fb436d8a5e88a30e8416d83d1079e39644e985b306ae1fb436d86cf0dce297c5308a57035222c44318451136a35bc46686891a020bf2458c785088a357c60740618aae0d140308f97101e27045db803480c30b6c1a28fb907420f441e7806114ba17bc4588d24884310bc2bb4061868a0e8416d85c1177a018440589c3138223345db82f9132e349402f8a5f0bd2250c6c38a57129e296a030c2db068a3ee41d08f110fda16942d78a5b14ae10844da89b9119a24c44a682f91db23b7c0308ebb1f36142c5b9c54d0b0910860098345129e23244668b830841253e692860300260f3c1e883451f46253c6b38b729e230e8416d86cf1e5a29845c487390f0a1cdc75d4bbd87420b6c3f48bbd05f2265c02f8a5f0aea17a469289af0cda19bc783cb831dd32984763cdd514c52ef64648bbd0b820f3c1e888c911a623845c189bb10b23e945318c0f1f313ac66928d0b0cc537062f78d24916326d44d789b9119a23cc5c1894d05f22d7476c8061033a3ed23bcc92d120d11461d08d251c2e1fd4301873910ad108647289b51f3e233c4648c3f1f923e920fdc1fb13e10b0e07480eb027205ea0fdc1db084207ec53442018a8616120fec0b3065d07ee41182c308a229944e188d905b629644e981fb0c4a18c452d8f850b5a167472c8a2701220ce418e41fb93a6271c4a689c51a82270c67289311ace23344e082db1b8222c419b8339144e1de40fd8a570a5e33b43de87b90bd208040fe8719100a11dc1cd8eb083f70cdc23681fb12e6149c5308bfb1a8e073448f85430a8e3db4480844c8ef3274c3bb87790ee229844b9802114ae14bc67686690c0205cc698814b1e46296c05885ad01d525ce2da89729163271c4a689c51a82270447189c3119a0b6c76c84ab1fda22c452b852f19da19a43de87b90bd23c3416087191f5220140a488cb87360e02458c9c3119a3b644e28d4119ca23644588d6f05b6232c5138ec7063a29840488b5f1dbb3b4452d4d09816216b46844dc193a60b6c1e38e5906ae3702744cf6d123d07ee2da87ed0daa1ef453081fb17f537064e98edb14b62eb62a1891e9197274c1ab846d0b6a1fb437086d514be29840d48f1917fa0bec34483f51ec9114653284510c4a18dc31a863105b629644e98a5b1f0a16b472c8db1144e16743bc83390122218c5778ba9063a224c5f488dd1db212ac4a68f0d1dd1114616d836b101e202c72d83c707a20f3c5d6877714b2274c52b886306ae3b6c4498a5b0a863a242978669024e05e2161c2db068a299416189c3138a271c49288cd1a82253476c8c7314b201b417d819b033a06a47888f6f14be102c22886370c6a2bbc3bc82c11196295c646c52f0f79232e3708f250d4511460368345119a249417d8f111e0e21c2161cc8d0586203c5fb880d17ae18dc3bc877114b2295c4208aef002614bc48288cb119e30fc78d8475081a1142465c06d068a0b6c76c8fd505f510463ff85de85870f441e78a5914ae14bc465863510123f2c76e852f00da0d144a489870f7a0b0c786866b02ee104458b89091b81232e2978013068a202c3bb8fcb11963b764668d67129e370620a8f1a919714bc4a4898719da3c3416188cb0f7d323616d8bad101e2fdc40686250ee2296c5308af58b522bd25d6ce5914b23b7431286350c6220247e58a5b0b5216742cc80b7087a115422e800f14c206047b68bac884332342108a68996f23cc4a2494f868a31cc76c8b168843076c2108cb70aae208c4e188cd14ca271c4a689c51a82236416d8a5d13a618ac2d9894f1cb2289c19c831d06363b1c76c809114c237040108a570a5e3cc40fc8f170f793cc604882db05f635f402f8043073e0394039817310f2199c2f6883e9e2f1dac7e74dc193862dbc7ed494f8b6618ac67288cd06ae1fb4798894f0042295c29787bd0f72370438c805f1fce3c5c17e4fe78352)) (q (ReplayFast.packedGroup 6 0x458e19890d9065d4586005808aa2b70c2c183813f22b5457e183915d875e0ec4018515b851e00c24c0c84113014566318880b0b0a142c227515787c21e8440d51558dae2e2a830cb59125a2bfc2c2858d0f0a15342a79060a2a70d6c1ae801ca2a316e48a7c01d0941453638d8c64a297192408485e0a29316942b8514789f2050c0184eff8aa23bfa8a2cb6f228719dc055901e9d1b23d42e6900f101e141c0a98045023a0a9c42e8867111e20e407d82e7123d04862ea85cd02a6048474651418e6e325a89fcedf0cc619942928125163144f6338913b8ce6003a89ccd6516de05b405d473b805225dc39d51378fba2d0463f513580fe021c08851338a5a17f48845131827e0222897c769143544b6895831b063a074404d89dea2572a5c7c38a44a25312446274b7387ea2dca893c143026e0e521ecc33907b1417e82f8cbea24b13dc21a51238ed2353a60dc4471836341a890c63b1015447e27684cea23b3f843ed511b8b62022288cc5b101c9445e27484cca22b0a1c1695113826a043a888c2670521443e13f8260a21b04dc0884ba7867a0b645d3510b86120c341ad81c4a21318c43314b0d8836104c5865107a20a440c7a99106a2071a1c49c9102a20f3b9c577820504ea2c5a7a9c1cf1ea61aaa882c1a72207067c587510183460b7417d4b9780da2e5a228c45116b943fe0b280bca14718ec6644b9788322e5c85150fd888e43ee2a586270b0943e6324859ca1ef026431e8f22a1eb02e419a50f3875201a417f50f192623dc2874c54b21d143be3bd880ca1db103c34450eb8a46128261ac091186943a631d8588a1cf18ec40750e58a96189c2c450e38bfe333280cc6d7203143863cf864b1035437e0a6814f101d437615682d2a1b71f0c40d50d9856e07c26efc6ab0722377c4af50d7857207c286ac1cb0669434e16f891ea1a30b942a4891ea19f17fc3fb50cd81363c8a865c3b3061943262fa87f6a18f15142fa8562a18b0f841c850c38f1a20ba860c81d078942fe12e8398a17b142435450bb85760fc285cc25d07c20e6285bc263072d42d6050831ca1671dac40650b182be030a857c6d70fd942b62098838a1571c6438350a98c4e3342494c06d125231a27b5c06d1ed5429e0d48ca8a14b07442238e00a14706a45ab50a19eda2bba84fc78110c542761ea831d02b2203a84dc4e10fe5426615882629f470e9c7d1509787aa025c18e50958c56203c2e783c711d703bc1c943ad875a20fc47550938c0e1fca848c507211f0fdc25a508d91be0c7a7c7c6331f1d422e0508588a1132c1c18f4d458bfe35121d5c83f11d60eaa843c5a10b46119a842c64d0bbd420e7f087dca10307441a0907f97961f7283ec76919d538361e88e0ca0f704b40948cbe8eef16ac2ce46418c821dda83cc62719d9416e82d85e0a0ef183c2bc468385f61a0c2b3507582ee19aa65cc1a9197141ce0b78169072941c6048817301c541be782889f035941b6057817a9ed706a47b582faa0d724a42b350698bfe34924d1c9a305f1332e2a1806d19963342833c0ed01d2057c0bd4b918a862e42832cbf319d93eae2518fab094d418e20c81a912ad3e6e7cd8ceca0c31ab404c8ee6a0bf3e040d581a300de417620d8413161d2c862a18cd11642319a82dc5170bc941660b383e8a0af058c0bd505583561a1a829c35d20a302141844763805a00ac3b1504f8b1641366a586aca0971b9c2534779888e004c63e877908e94126224844b15e1411e1dc83bb0061411646f87d6a0870ffc23550418c5e39ba81fc39305020e621ecc2d919fe07444a88b59160e1aac18f831b02ae0f6281ec7b916f61f7281dc29d0312092a81cc393072e0acc70c5011a0221a1281bc95313093fde7fb8ffca06b0f7c1c8503389ae1072818cff70d0940be16e8870961b068c586502987ce02f26b4c3a719f31ce43fa490585ba247a14cc72d0ee233e440582990d5235a467289870cba1ee214cc77119f2203414c880b0e5a24144c389851ade2edc34386850fe61fd4270812d04ee40a2712c351065924163b88cf910161424712880d0532056c39687b9108224148178685165626dc32e87f2a05f14241fa8631089933e63b8872d138627044e28d6f19ca2edc6a086870d0a2fec67c87f30fea1eec13b84e1052e04b441b502b91860b12712c7710e5a40ac40589c3138a35bc6a08e250d0940b62d28598a0571dc43968c9f0ee21cb44c38985130635bc5db8b830d0e1a143f987f5101a09dc20b812d053240a658b901c85331dc439682a305322fec4ae87baa04f0e842fa8b9385f22e4c2b150258c9e1e8c40d502382ca02ea810c677203f19e4007501d8a12056c577501b863a0a8c18f443f8a9a10fc2c5501983ce0d5411b4bc98aea15dc0a18bc8a02f1b9400d84a2a02b10ac5de463f8c7e303a78ac3471e29404e2cf851b182140462058570a01f15142e7500d80ae022259fc06d18c62cfc17c4d37830a09b412647778eee110c69b500b9a661fd2472c8e513860dfc37f880ca013270c803c9311e4540164d788f30b99400e2a189f4a00311f41ff84349fff33946114ffd835234ea7fdc80b19921dc455e4ff998fe30246644ff7965621aa5dfc757177d3fd64c287b89fe7082c1038297058d3fb6014891c9e27106c3978f129fcf29846b28a5a9fab3d1c5334fc98d9e) (ReplayFast.packedGroup 6 0x4bee1a98edaa5f319dc00752f7851a0c3297ac64b25e7193401f52f18e46460a977c4f709f215e2976c5971cc14bae5ac8c88a5d32e7c87352e7a0a20c2c972c28b25c7050c1e152e1851e0a3418748958a86158c3328fad0246031c0bc807110ea225296fc6d5094212742da801ca5bb16642d085ab01754b6e0188b1d0982177a96cc51925af179c5bc85df1ea704dc9394e1f8b3a23a602b80ba91a70f841c882b51035212e0b78e1e84e70ce40e881a90d1225444ad8b59160e212c46986ab0d5a0c6c18f8f53040a0bdc17d850b02ae09cc094886311d14b560048b6106a2015c4c952d390224b4667386aaa3db1dc48f68bfaa59f18342f252cd8e2e19f4965c2b304c14b260a08308a58f0a3401852c5967227143b88ca69a97111c7188d4b0b1903ce0b6855480cb145420284cc80ab2c5c41a806501e60152961c0b706694b0600580bca57f1e9440d527382ca49ca95ec16f2577059c2f052b9820a0e5a95bc4590b314ad63bd8a1aa567149c3dc52b183a207540d652af803616ea7f0c54305c23f82956c0b5001d4aae4da892519994aa60b5805c9fdb17fc3188bef0a86270c4e089c7124a24c45db894d199a32fc2c287f30fee442420d812908961ce47f6422b84560072953c09b13994a961e682e106454a8e053800ea54304246d7800e9a2b34543f9529f98b6282a94ec5430a8a284c3238a149ce316a48bd481383c208da330c91f1382204a14acd151ae904be2ff8d75136e25bc5a68b4b135e23cc6a089b51ade26e4391895519061a1c3dc87bb082606141368527052a39c457788b912263db441a8b51096a03e40328755074a1984097529b85160e4294cc857116e092a94bc77b1b0531565c188f3101e202c2e682a70a0e315294ac3ff18994a4e2a18c58a523282c1708a08a51f208450e528d89d6133a945c6270cc54a265328a5f14b24a1e52d92858bfe1cb4941c54325033e2c3f9527f949e29244f78a4b07b2289293eca49035227ba93dc16b07d149e62f385df026e043a93bc02b0c4549d63968a64a4e7016c08752718fe649be532872d14bd34f620c8d3ca4db28745088d57141d44be50e912f143149ae0cd81cb057e08ca588c54703462c42934c6331dcd499e93285e70bbe04dc2788622a4cb143c273853ca4c70f042f385df026e13d43114f7f9efe341a930c1e30659497e0bd817d0272006c074525d827e0f1292dc355073206540f84f118a86111c20c852f1e22317a92cc4a3094a13bc21c5257855a08e292ac2b9007d494e05c859ca4a326243f9502781de0e621ecc72d07b13dae17592509d5b0d147b54d778a8a409a01ac2eb0069332e16c8cca8f530cec6bb47a78e4e415230fc7a7007a1ea230dc61b005a187a025c04b1d5949460fb8c5aa04f0b6c8134035900e00d265cc3471971332e19d8cca9d3b0fe474e503387ee40ca7b4c2b11ed145ee28a91d48d2b1a548bd510f8322443a811c05b2045493e2518511094d43fe02d90fea49b01e402e524b86ae076a924c42f0af1491e170891ea48b0f3473f5243801206e46c952419f723aea91fcd850bbd48f670287b8a47714bc3b48d1b1c6148e61ef832ca46f16345b58bf6a46b02c41a78330a46700240444f458eea3d12918cd93182600248b1522f8f6620ba916c3a1134548ae036833b05f148a6371921aa44f18d46075225810a488e1ac830aa44326d45ed8c62a43f0e843fa521d9b0e015c5a9521b8b6648661af87eca42f17bc63552158b023342846d08d12cd484e2a18d72a42306440e2520f87662012906c5b10ae9482e0428578a4130214186520783be0cb2902c009011941062259040a40700240c78d92a4030b6418f48d591aa0c7a8ffc4190bfe25528fec1830d0d47ee48f892ea3f31e1c8fbc80d05461aaa67cc3a319f147d62058684a3e70e6c8f8cd330fed47be0058088a3db339c40851eb9a2e20328f4c7e9065d479e2d98fc8a3cb139426f866aa3c718ac40551e18e46322c343839b23bf066c18351dd865a476e0c781c4a3b31cc442b496183a225828ebc23b0472063c0e451d5880a119a66dc6311652336c73751d385b20be28e8c54b0c76317a8e7c009021d473640791cb82ae16228e4c5431871471e30487f6a38b181c20a8560a3870d5c3f651c187be0cba830c44720c2241a8dfc195073146f604c86430b113df62868f7c97a324b45c18bd0a37706e418651b997fe431a8dbc5f51abd1406280850d0f7146d60cd8686a367132c2ef51b18e3632ea609c30b00ae364a59fc349167e01b460951af82ea19928d6c40708cd46ae19a821b065d46a63b4871b1b05469e3ed8b410d1136fe6df8e30a34b04341cb51a38e461a1a8d0c3a105f1467e39b87f28bf317e43f9519d816e16828cdc5cd0dfa202a8ccc0790b793fb67f6853092ab1cb44aa4d718bfe1c746b851978bea1fca6a7c5431a9d46563188844a32717fc6975191880610e28c7c10d0bc946366cb85ff130a2edc697518b8a5e10648c4c7b9230f40dc34251858bfe460e20c8954a303100c21a517f86722e228bec953125d45ee2019124a2f32edc6f251778a963a8c873517580be33827ebc2dd1fad45ce07680eb00ae030a8b8c7190fa545be0428574a2db129482184a6a2d7101c235516987660e428b3c71b0e0116063ea8580a2cb289452a8d611499)))) (q (q (q (ReplayFast.packedGroup 6 0x2b142238e4d22fa1632742ce850fb94fd679e940b20b60e2ca1193f4a857392c5314c0995922adc5608ad521de30247255429901a509e559877b1561508e82d8105007600343258af9097a145421a8491092a1bac2cc83df006205ec2ba8d0322e63e440db915ea8173cf4006940b0dce1b6c21b540b8ce60f04a0553fba7f6288aa05c5e50bbe0e2c32593f4a7f72b5c5038abb0352469a9fac80510514d3e40789c31ade2f6c3ed8ac91c962ada79ec6731e7a4fec33c905b07162014082838f27ea102c9a786250c8a19f4a1186ed0856502c018542583a22112a11cffb281150861ad9336a81329f4a048ad09ff738ec94b90371ff6270c6b78ce50d0a2acc54a8ab11c6229caa0fc35b060d40de53f8acd158a393481b8d96a52f38ec5698abf158e2ad454d93ff252d502e0c9940aa83b2ae45618a0514762884139c2d904e5506e0e892d2a82f5034a0b941995b218c454f5417a81e5056a088299282718c454a54118c622a5aa07ca0715762b1451183d91479503656986311535502e01e82d505214fee33993faa8132b6454f8acb15864b147185407953650165698abf158e4ffc3bd8d4c9cc7398c4f05403888e295a9ffcabf088e29e29fdd3f5078217941c58805105535c66b88ace9e7b19cc79e4d71959235c45464f3da7ea416c1c58f3d0a2a177400684bd086a12442cc84c9100a0f1c205867914ce29a471d94030fb6267c9ff895327f5500e5698a9b0c62500a9fec63115394fee9fe93f6a7f3280455a8acf1972287279ed3f920b60e2c4028105071e4fd4205867d0bbe18949f9842b00624fec1e386251c763cf4a0153ff933e26744a98b831ff6393279ece3b0c4a0f1c79e819b27fe39343468c43156d3cf614882bf27fe393440789c3138a2f6c6a087db1e7a1eeaa01cad3156a203ca00cc090d094ffe4a88b2b170626943ed8ac921662b5a9fcd3f5001a102c21c83c1086e00bc24a93f8a7fb18c472653f98cfa177c2f28645071619e4402862527f61bc40c983c70c4a4fe49fe803d032e38ec1698231066e297c3428b2b134a29843f1829915ad4ff65698abf156a2a6c7f6880ea7f72b4456c8acb1ff22ae29fcca8515222a247fc8a8aa7ef2a5454d8c7f15314fd6339864b269f4fd4417800920b60e3c1c581050bbe12f40c991810dda4d3a9fad3f5097a4cba9fac5e3071620129f9c6790ddd4fc65148a37146a365c51953ef85b22c2a9f6c7f327d717fc52c53e9943e282450e8a1b142e2b7489b53e7876e00c29f2caf306354ae68ae92b8a7c705ac0b28398a7c3059402d80c2a7bf1c6c818490f888e150c238890f11214f761e483cb15dd4f6e336859f0b3a4f6628d91aca7af05d43328159019d4f560e7877f0d552c465ab8f810ace2c442b05215925e235c90a53d3a0b636142f253d18af2017c48d53cf999a15842a28a92902706cc40953cd85d221ba9e5c05f01d94f262d3916ea78f169c9e180850aea13d46d19047278b06ec18753c3810a4c129e0c6c50cda1be29dfc0ab0b413ade07a8eb6a6d711749b553bd826a044a9ddc3c109414ee673c8d64a76f02ac02e53b581520da29d9c1690732212c14082628d871b0c73bc64f103239dc9c6c1ed27193d5e01f81ed25851b0e810919d0d860f941f38f568d87467440d86c325854ec644480faa75b4eb41cc53af8bd6319a9d6c2b106694eae2018570a7530e8470152b78b464ada9d3c1e306694e961f293a387ce00fa9d0c5771b2202229cfce79273b078c199539b8af203542b853998db24c329c7d19d0ca24e3a9cbc03f08be4d8a9cac3e701660cd2986c7a326194e4e1f39391815a0cca6bbc06d147e35dc534536581724d929c7d19d0c9e00fa9c6d2c3204143d61f390f4a7170f6c9c4c3dd007d3bc6778899ea70f02dc8104b478a3e05bc5a353858f2a1e5c01f53838ca202e436185a0a7030d346da537f869a4d429bec1ed26f73d5c2d053798f361e6401f5377807e0f9492a881aa6eb08e411b828505a54dce1a69260a6e329cc53e8c8b14ed4dbe6c9936d811600ac0e24be38696004c3f18be301994dae36c86c4a6d31444232536783da0f9419653658f461e9401f53639cf216829b0c0e326bf04c40bd535d87be206a9adc79126b30b343e95357964233c466585ff0c0217f40d583aca6ab150c6c053538e2e0664130509f8f06427a9a8c1e706614d3e01e803b00620444264934d05aa1d6c148534d8f9e1f24148534b8a8a17ac67053499b0e452409f84f700614d1e2f085df020a1314018534586ae0d5400e5343876a386a9a0c6ed0b5e0d543f6533f869a456a99ec9d306870d0c513533b87ca4afa99cc38707060b9c17483a507462c3a422c77b108a326299bc1b3060d4cd600e849ea6672c0c5d55331872e059c088532f900a4cb61db932b876a00c2994c4ad16314c9e1ef923910360cd41a98e42a64b0c1c681830ca647322c3918b48a64304440188167076a4c7e12a8390a63b0e3c965531b866e0c2c742478f8f1e1e4401f531980f2483298bc27b075544361cb839102ce443298ac54321054c4e2a3854915e52c2e0e88b0aa62306ac343827b05ed4c3e3688795261b116c362530b955a439c56c4cdf86a6337a984c7410e2d4c1e308860d00614c162d38576a6070214980c13d0ae94bfe1a792e7810a4b9a97ec28b0391) (ReplayFast.packedGroup 6 0x4642a66c03d07dd532654291c9156d51c64ac8b2b173226943ed8a8d199a2a72a35c2e1206150a61e08c4d281f002c5a3cb470bcd49be5478a9f23922b5271cc7f3136a26bc6b78b831c9a1a14a144c0992a62edc3f99436968f04dc0b3810e904f1a44413499ba2ba0c32413d471257a38e4a648827296a266c60494c51eca2d1ca5e4827a9921894a388e3906d6266c60483c708160aec1f082b307b619d4a3594bd021a13147b2839709224c641cd915d0aea01f401883b5104e1b9c376941d27f6203c4e08bb724de1fd29fdd40f15a5209e41386eb14ce515c4ce8b83101e4feaa65cb2d001d5326604899b1c72531e59691b3001d51c6a388e38a9871b9c36a87aea97b1c5c1c785e49c731a4471c54bba576384e709803e9c7352f44cd8e39257a52fca61800b007e416c28f946d287252eaa61cc09133638e495e94c3298b108c00754c39eca179408794c1805a4602a5dcf65297610d2a5fc5df0bc23d94a369438a97b30244cd8e39257a00f4a5c84031eca003c248847d0aea51b402b85e116ca206432d4e39878238e4a5c803f0bbe147c8c894bb805e4b32a5cc2bb1cfa4b32a5bcce721dd52d601f8517231d52ce596923f0bbd52c66c385a500ae167a9d4ca5115922b5456793a9143d11ce53b89ff157a2a6423989e0a95f43bc52582db0742239490f54ad959628ec5618d61140952ae3fb85ff1512380c54554a9959a2b645488a7f15a6463456254a78b4216642d69022a2cb292c8b289ee9ef33de451154a589d2100421954898b3a52242cc512b945a44ac4fb54a39fa633324cdc6911335528603f807d077e0a44018549f8db620aa239c44708e552766098330a93751bc5355499949a1c745275497a7ea291466889d0a92b298c52d8a5714c238c4532549381ca0c9c076549198b62952a37ca6321de2982a1dc03d07d1266e4cd8c0928de4f4a91fc401001d266e4cd92bd078e48fc40293d328da04d40fd927309221f947b285df0c4a20641f783eb056e0cc419b943aa06f2b6481b8ad2a91f49f450552b5a56a2862a46d46d0ae9522e7b285dea91302dca3ec45f001d511e531877b14c148fe95e947d07de48fc1e38625081629a452f9447285548fe01e923ea90f0ffc232548580b602f2a28c9a528a151f640c947ca90729cc5188ab315622a546a589dca90329345248a51226e293aa3fc359061151f64cd93d302ce51b42ef84e9080250e421a547b8f9e1bac0e383bf052151e60e38290a8ef1dec6a754759382203a5a0c7db1682392aa39c1d11625266e4cd9471878230242f2946f821a51ae201800ea877299c3ee943b1339500656f8a669337266c1e08e3907de0f0457c803e933700e41e085e52802177c40c899b092200f4657865b0b3e49cc09a8804a8030f042f285df28d65002a36c059288150061e085df103218941e3840b280135c65468ad5153a150c6b8546b8072266c3738819105138ee71d87f4a8d3316c51f546795762a4453f8ad91caa4612726ce4d15b1266e21b843b0016266aa27ca6b0c4a310a9a7c02d005e0f0a657c47d07fe10da604c6730cfa302465792bd007e0f849e9838b100a36142ef862506d60f6c1e3840b269e19e4a30944f0dd25006a338ab915b22b2c568880f0e365002a33ce3b14d6203c4e194659ade518e3428a5ea89f5074535880f289e270c6b79422a8c31f9c71e534f98124f4c1c58805195e36142ef92bd007e0f841e38a69081618949a78a6a981332bc95e803f0ce63022a2fca7d15962b0c54f8ad113ce352c51d50a5957e280453c8a3713c6429454d4d4b8136352aa2ec59108c9302633e803918120024a2e84910aea51049e9545d807200340048435005a043c9e9545b9c76516c55c4be780262f9aa2ac7f514920e8450b4c098ce63022a25c3e11fe30f8c01f4c099fe232bc00683c708160f0421b867d0bbe05bc01f83e107b619e460486ed0dce5154312944b289e203c4e18d6f0d0a38eca2dcacb0e362b42604c16f007e0f84a2a8c08a8b3299ca2bd33d0fb95156402838b0bc9302633e8625078e3024a29cc4314d551463ed8a66a89f27ec5588ab3146243bca26cce71ac1512e5038ad9158a2b345698a3d1c9a07444a88b5916253fc600680090d2210e41e0802d1fe2177aa24c80f101a50343b894109813302456b544792a250ee5c1880f14d538e60b781670bc532be6578e392876124401d800920b651042ba5445a87e510e62d8a551492292c14c8a4ea88304cc087543b8ce650eaa1aca191426288c50e92c5286950fe62d8a52a87b316c528543b807632bc0068009086a00b4087905aa87312442ba5437957250dc5684c1f85b6307aa1bcc7f1595306e2978c1a92bb38c44ae8d96a86b28645098a1b1c62283a71cc6731c7150ce07480eb02720232a18ca8b0a862a6aa17ca8b143a2f1c4f153f5948a150c52152eb892211f42cc4f3d8bfe2a1271cccaf00760f04004800d087200b471c4caf8ce63cf4006840b27ea1b9c21a84e915f2064c657517d94fe281c5668ad915762a845628a3d088e392c9758950995f177c32286250cfa416c1c58805032e1b3c37486e7007a00ec1e383f10fce0cc4183809122fa203c4e18d6f19ca50b4a118a7d153e2b2c6578ac2a85b2acc54a8ab1195e29caa11c6891c96502e50d81a913fd45f653f8ad91542)) (q (ReplayFast.packedGroup 6 0x556e01684390aea556603e800e9fbf209ca6490db0c9a1e3494884910dd62bec33e8fdf2aaa10ac2ba803128da1794aab871528f5555e03f800eaaab0f0401f87170bca0ac4aa9d27306693f7e01684390aea020c043807d1fbd4a4641394c90cea1e347b28435086e54cc37a87170bca4214016802f0c4a191c11e8f6901de393c939946d00820cd42ba85bd269e51fc53387db133e26745ed895317d2238c4969290aaa3317c525554f953e2b0c62f8a7ca5233624a928a2515ba4a42a92c38529da29a2948cd89149229045228a53144a282c5259525262230040ea88311f5136266c49290aa870f345155531835227b2a64d5312a5a54dcaa186d129925526535954914cd55369e981fb2a9705a4a3655498c4a551e3ed8f07133955162248584aa8754c4a9695370c4a53244138f65086a10dc2f2802d100a03bc72792730736367c02c95412a861b4c66c5543932a0cdc5358e5b138627045ed88e30fc629446d98a38aa83550437a834d29e6084c19955418d6e0cd2a9fc1ed066954f63228649137e54ee01f8fd9001d42c60768995216203a2726cabb159a2b647268aeb1ae954e63bd8af69cd728c47358684aa6f177ca9583c0aa6b3a1c53187dd133e254c52f8e4b14d154ce7b2843509ea177aa98d4c9105154be0d48a20aa5b183c626552b8bbe52fc01d8d84a993209ca6490db0c9a192ca94c67f033200fc0cb879b0f9e0af27a0ca49156e285c16d94ed0fb63d041c2552799b2043aa92ca511482291452584471b29543e53e8ac315aa2a7c223933d1b29532636887931eca10d421b881b005a00bc96787cf0c9a192c0878009007e530e13286b7057944a652f8d7514c5209e20188269eb73d6c3b8876b15793d6e55f877b158d3cde4e3894d1ad7299460bcced14ad209e3488d6b104e13d4a6495211e6e0dac2f483c70816400421c84350c1e4c1c24686ed0daa09647ad867d182e13242eb85db205a0e5c1cd915d271644a29fdc3db007d44a6a0e93fb1a2e512260bc7170576530c28f8c17001d3d6e1f083e32a1935ae3488d6a9c733d6c8164d6b904e13d4a64952122523cdc1b585e90816400421c84350ade183c98386ed0daa516ca878e3907be35aca0e84a90fe6548e4da89b71ade25bc3428ab3156a3944558550f933606dc33f4e39a8b60dac1e38c091382548c1ed950f289238e456c55239c7250726b5c3e105aa35ac33f825528960a44325838b0bcd548636d86e70869547e15982ad052150bea178a9aa9a3298c38e8a64a16f0f6c85b54c988065342a38d47129922a145458c7f15115326a3893f7299247245648c7f159d54768d38a5eaa37148401f55198dbe1bac21a55178c622a62a8ac3f129ab05bca6a54ff957a27fc9f78a34a9a3209ca6894e529fd544e33e94e0aa2300fc3c784c90e2d543e1ee8f5b0b31534634894d0aa0f2a7c5108a3b0f52279aa68c82729fe3cdc30883e302f60f7c1f093070c1e15bc89484f50bd20f1c2059001086a125424695052a1e0a2c13f94d10dd6541c184839706ce4f8488c550f87be0f8c1f083c71336541ca68d4d12a1b00fc4c5c64b0f3e262aa85c3972a130434007550786d61b44375941d2a0e09643c694fd0e2d541e7c38a670fb6267c4a9942314622ac44fd93ef142d54163238598aa07472452d5501946a1c7451b54ff904e1a4462654fd899200fa79bc6911e6d44a62b49128a9f70d045854b478016132c5a354f994da33b45455499a9f252643f954f99a4a28746978a1aa0d7294450f83a120d553de1868307069e022a835ca8d14a2280c4f28a1f00da0d1416d906aa9eb05040a1830ca9e70d3418554f1959629f454f8ac31c622b42a75ca4327ea30e2a67c2e120f9524e1a7830a9e6f524c4138f370bae52e40b783ef02de192c01f5429a91e469a79bc827281e50a43078f371056183c37388289e6f209ca49940f2852108c2b7848d092a1244a6784f520023cdca7594ef0c2219f43f394f129cf05aca7354f182f60fa407694b9001e03042ed805ca9df183c41754ed87422832a75c3e707ca53ac3cf803ea9d7262c01f4f37904e524ca07848d09ea40042f4840b0f1a100c21c856f0c1e4c1c4c5867d10424e9479b83e924f6539e0b394e180ba003a7c3ce8714cd3cde37586d1078e0acc33e800f28f6265419b8f87136a3cdc5298a3b15862b545848a049e6f1fdc1cd830d0336297c3448b2b134a3cda7c3c8d917b61f745288a0315823e1c51c54cfa926209ca67816f0bae1914a5c803ea99f209c27a9001299e12442cc54cf89ea10ec7b286110ad25382a49c8272926533c307882b104e13d4a7394e98dce4602a73d4cf2926209ca72c60f1051503e27a8f65281e10d2a71c6e7105553862cd94dfa4e6179aa49c8192925534ea2d87f328cb51944da4c47988e1a12a49c8272926002c2008b46a927533ca6a8827260e183c2b4856f0c2213d42058435092a11f42cc94d329be1b9c37686d507d205ec16a94930cfe33640cb8199032602f41488b61077d5346a688c451813516c60454df8bd220bc368867f0332064c3e782910736536ca6ecab715922b54a288b2b1c95536e3ed94d9933e2edca6bc7f714d1535601d81671b0a179aa69c827299e183c308803d007236142f3810f19b21b54368882ea9a32adc56a8955159d533e413919189ea) (ReplayFast.packedGroup 6 0x502494881faa81332bc348952d0446201482384e90fce10dc37692912bf14a5eadb80bca06f18c452d4caf844632bc348956f2c221ba481b94688caf00f432b50378dce548427a8f65269e584c2b687eb06113fee81b9409252e50547fd5613a52215d2b08d56f1055583e14c8a48ac1b07b4196560baaca458a722c9c31cb532be1118691086e1b543738491087200b465783c1189a55bc2ef85e51c8a3364727560983a227c2b03d3ff1535581694893d31b0a580e01d946cac030cfc66d55ff839657be531884514c155be11195ff2ade1b2436a8f65086a10dc27a95eeabff2074111527fa4fe282aaf7d2910fca15d2ab7ca69044657bc348956eabeb508c52f556f904257d42058a3f14ca283452f872d2add57d6afa8f65086a1bcc27a934f06b64a4418455f594d2102cafa85e914ca57f64aa8a5eabf70d44afcc30b2bef064c4c955f5892254ac2ba95f38cfa555a6a5ca411496352c52750a5a14a2872af8ca7728e627ca6a5ca4513a228946a58a4cabdf088c2058691189a10e421b83c1195e124437386ed2a0a579caf795f1150a2a3c4aa8a8aabe357c455c8a05153e28840d4854312ad57c6aee89b5124a333454a8955153557be9a7802f25220c34af6c193221557ae2ff8a68971f29045298a4b1486293c5c78a44abd3578c5434fdf9fbe2a7aaf3d3eb14d157962ff8ad0abc717fc56155e1861a0c1c1ae808a8d73541435c8dc4abbf267c5db95dca9b353643ee55ddab3a1fdaaedd5051b8a147423355d995862a7c5688d3f14f9575e5348d332bab53443f95503aa062962ae9c6c71059574652d854314b1573e6d88a3eab9b56c44054b7f98b62dfc74253fd95ee4ff440555cb81363b02ae4ca511592280c5608a390ef635846738af69a1f1dec6875563949a27fcab18a34ab8f0cb40698334ab8b511c6a455c38b3a56d628d84669ca7394cada8a4cab8349cc2f055bf949a326452555bd949e00d450e55bb80b6003a5bfcb7f22c956e652985ff148556de0b695b6a7fb18c45164ad7a7fa2b5aadbc1650bc53d867b08a90ab6b3324527556385c20d04ab155b38c622912ad8cf2f14c956be1a68306ab5b296453490e314b5088e3488222ab5717842f2864b1b0956a60a980fcab4f007c1b28230ab4b2a5c66889deab47162452d55a18f7a09d43dc559f870a0e0414f824c971f14bc22390e3171e11c2842c64d007642142f0955b1b095676a768a3ea8a3566c5648a7b15822a7456794511c61566e3ed9599934a2ce4a4a4f25945228b42978f24ab2f0d8c0715595888e32221e4c381070a0f241e5824915e1564e5148c5f14653c965148f25146556465438a8118be29b2a35cac3153e36ac53e4fdf8bfe2a027a0c923025630e24e4c71b28d5088e4e4882d1e8254b4111820307823d9424881fb007636143268fdeab1b46acaaac67d2ac9525e4ce9456a54f525c512422384463d04a9689c9104e563437786f10922125423e9555100a10ac0fd94bf0736411c02f946d027e20b41de905b0c8e205414382810cfa55948d58d8914ce003c98c803f267a0af43f181cb133e26745f48b07267a289c17c831f254e284aaaad52d08720f0401685df0bca4a4493986251c8a03bc3258647007e1e8438b9555100a08f41cd817b01ca299c3ed899d125a267c4718a27292e0e14ac7c2e1144d563633a8222ab170d349ce552786ce264a111cf412a5a54dc4e482230dde1244aa68439078200b4a9385e4a987332c4f253f3950a44dc54442238446272441642239e8254b4a9b89c9104e192c3238d852522530c40281fb092216f440a803f086a1be49f981e5005e367c1328359057a088c18554c3887210dc01f802f0db21e9416b86792985562619e8349139d39166268439078200b401785e5040649cc72780090b3e391432d95878e2e00f41305585a60e560e2eb803f2b031e8473e557f9462285c19e82f8aafb05ec88c557b9fbe15d23d7c0390f5d55e65278d25143955de01f95758212003aab9c72d243d514659c9450aae355b401f556f8d0a2bac90f5455a8b61f6c4cf8953176e50dc3429454aadb078c196833506a65212ab5c81b2a32177a6b8d45b081635c4a3887db133e254ca1b86851e7955a60dd8306aabf298452f8a692a830a64532552baa564f4caa58574aa3314646c254c985020c327a0c82f1393209ca648f412a5a207caaf95190dd600b427495330bca4a4410188050c4a03bc727805b0736367c3c795410e2e08f45358a3f1cb2395c4e48382aabf5324835847d09223d04a96881f100a1f0caaf842b208e51a2aafd52d08720f04016802f0bbe1794101955eaacf167cab2c057001d558e1e68b0aaabf1c5c727805b0cfa09842cf803d0cb5556e0848e32a76b0cd419693b5001d3d067a08828aa4b29ac6538a5aa8f7167ca14c0b71c654a462ef954b0bc941ae33a86f49ed33da419a4f41a9923d0427a9001086a12344c5878d189a4c1c835864d0bae39f401f506b904e436a7efc5e100b238ca7a0c8272992436c326878d25221bac7ef849114d211f4a8284950cfa556c82b955f06c645cc7a0842b0aea00c4a36947b0e2a17927a0c40b07821c5c2f2823d01de3d0454685ff20d53d067c387df133e238c6c48f412a4a50a2aafd55f2ac3555c2ba555f88720f04017934f0bca0714aaed46d0619))) (q (q (ReplayFast.packedGroup 6 0x1a4421c562f8bb240fc983408d88060232b13d627144158b62d9916ea85f516ca178ad0ac571914324803eac53147c3d6562794fa2a3c5028ab91d5a279ab0dc5ff145550be5658a7d151e50bc55c5607a2265572ae3c369065d552652f8a63226e299263dca2b18f6275aa6ec40b29ba102c3ed899f12a629a4a97d42b14bd548e38d942f8ed6462a995c805084a4caa23ec47d14ed46a65ff90e2a30f026c90050cd85560a4279acb831c77298c6648a649a8743344e94ba583c60af223eca89157a2a64239c54318bd10de5138273868227c2046c47d04460dac2398827081654bc5d2839b011a2cb42ef94b32c4212a42748679076a548434895330782516c24886ed0aea44c40cb95c72a465072046cba52a5e11f41118473104e102c3128f0f231e17941018105071a38ec1da881d0fca1f9c4118691001e19e40cb861f065a0234322803f057a0afc16b86ed04e610dc5628a7f15762b4c297871b0ed2461c3de443784e63d6c40589c51a8229944de87bd0e363cd2139cacd1da62b1c7ad8d43101502361da80310fde0dac20580c3235210dc04684950dda03a453082731eb6297c52c8a5b0a86202c4e18d6f124a24c467288710d0a50bc79186ab06321c6c51a51a9881610aca1b91a914c1530e54a8ab515764b14a1651a9a98629fc5508abb15a6111c8d454c39eb6202c4e18d6f19ca50b465686850e36581aa1bcabd159a29dc54c8ac71eb64c7e9628c229c77088c5d2952f1e1e17941c681050406463c23e8473104e586c33c931f0c9600fc348819710420dac71d8e27087138eea2d839b081650dc24886ed085615d40189131050e571c15e941d0ece38ec4da8d6f19ca1a149f9d3f31cd633bc4fd54379c4e10d298fc223174a54bc1cd961b0cf21894205931f0d22530c7ad880b138627046b78bb71c7650da98fd52f044611cc23e8ba51e1e17940828e272a412e96a978223104e2e94a59931f2c412e96787961103320e424adc95b05b20ce45d2552f844654bc111867d2c22209c6ad822288fb209c111847d2a9219f4b088d5b8bba356ab12c64d021a42e4a5a554988fa088ca97cb2d1c6535c63c6881a88fb54bc23e95491ae1588e3bd8a62ac3f077415e5535820a0f12a61cabb159a57e456c4d719ae2088cb0f869108e6209c20595332c421bac12a8391076a54d453353f39586508c5584d7188fa20b259fcf5b101511f623e82232c3e11cc4138b3f103e56ac08292f50f36096c1c883c50596065c15e4b3f904e55aa23ec2232b560414085961f00121a44a978473104e102c37886ef0922125423e95052c461894325803f04b60e441cd8d71076a00c40bd842b011a55c49f093e92802039459f8a8d1472530c54e4b3f8fba267c5c6942f27e62cfc4f0913713b935c6ad5810b2c46192c01f825b07220e6c0ee8105081635c4215803103620b2411883372c4a2b2456a95f9156d5896a2d89b114d1588e20585df2c4212a412a839107360ed4a2d8a692a47548c71d56218bbe178427481050061587e111961da966586e7879610a0d71b44369906aac330ed44025611a31e003aa97c6752a5d55ee5648ab3143627fc51a81a9174d54be11193d3021a407a4deccc90ed626f2a94c2d9146e3ff44f642739576281c511827314792d2638e8b491c05520e2248b0ea52f084c15e517daa5e2812830d5e51515376eac98a2c8d73097c1cc44738446209c35c847309ea15bc9838cafa2ba376c4cd4473995e1f9435c857500fe407c35c857500fe45bc1118caf0d22209cb088f65086a54cc967906108e6003a830c64508ce55ec811859e88e732bc20582230d72483c348916f104e15d4b0895330c4a3d94a41867d10561ba403f9297116645f40cc83910736297c52d84732bf228145619425147511ce53b8abd13c227fc8308472a9071894101857500fe45bcaed864b2af6003c907867d033254a41c8945f28b60e6ca419011165626dc71d5483a9062ad2b08c0870d2210ac8ae80310722095412c867e995f088c90786b9195e12442b696111eca54cc8c7901f0dea58640d9800eac331bd491185bd0c8e20a2b0bca5f2c2b1c8c53156118d3e56de218899a995f1ae42ba8caf00fe407a657c6b90aea01fc00782230d72209c907916f0aea021c03f8691195e13a4215801f0dea080cb0895b715f220a2b08d6110dde10ac6575611886232be8ae8031195e0e42adbc1b3007e096c0ee82cd07220c0c11846b98446209c35c84f5189a457434f839107260c340868adb195f095400746b98d72124434884368d73088c4138caf231e483c2058691087210dc01686b90dce003c33e95b70736516c52f8685165626dc71d8a68ab6f0e440c895e0a10b17fc54446b98d2210dc111920f210a1b444128691086e42143688223241e209c35c86751ae1421611190852b6d57e67258aeb191556de9078828a10b1a444138223195e463cadb800f0cfa2be48429528ab6f088c907882eaaf722cc1a895b72a7554b6085803ea82b2ce46b0540996262982657c4e90782457434f83910726266c0868adb04aa48fa111c8270816088cab78691195e1fbca9688050fca1f9ca048d9f087210d40fd952b0dda1b54948957b0a2e50545068c5b2a7b29244f78a4b04e62892a0ad53d0cb619f40b69162a813088c65786912a5a1f94402904709d2) (ReplayFast.packedGroup 6 0x21941b6836f123e1c2473483fb096a244c7e54be3933a2e0c4d28b391482292c526877b195a308c405843d148a189488848e5ab921f6c4cf89a5133a2f6c5db8b3917064594a1e8be3157a28cc17083cd253e23943fa529f957a26745c18a3315ee0b84a1e8341160e427484f899f11c62edc1e68fcd074a4a7c42b860329592f8eab18d610ef632b464c90ef1452308c222844107a228b477382e9123e1524024804f1c9a2f8c9e189ce8d371a6c111543d93fa27fca9c89eca53f2af4519872905c2427457b909f10ad3daeb3686df0dba5244a1f943d253e1f6c7b58c5b133a2e0c4d28b39133e2edc5ed8a41149627bc52695bf068e1deca578cad1a92308c21e8509088218940ad8a451dce0b7c2d0891f012202c40248be313a13dae74289a5133a2ce45c191651ed6286c50c8a091ac227aa7b5d6831ed627f2b41d5630ef62bdc7b589ec9af736245608ac91406287c51c8a51067235840e883cd1af55a067ad880cacff0a0c1c8567d9a82365ab3acb39162559b641287c92a2d52b64cf89a5176e2ce43f994aca8d74c1c82d53efa60e17826ffd0db0dba191c3128b0b0d2619cc33886df27de59b4b2094f72cea0e6ca84839904c60ac419a809128d62b545468a9d0bfe37faa35c7db133a24b4a358fdf2ce659e66d58f23150d59d633988270d3d53de015903f075e0434a7b566da1b6191c31285e92b8a17642eb839b22ba0ebc1cc92cf04c60ac419a809128d62b545468a9d1bff1fdc6ff8f22a8d71f6c4cf8bb70fee51aa9f7c6470c4a003c0868393073659b4b2093ef15822b545018a7b14722a3454e8447191217fc5dacbb512bd4fbe3ed93ef134a26747ef8b39125a59ccb3795e8ace759d453e566f888e317c35685431c9959b62f493ef15822b545018a7b14722a743fb8447136a339464453ef8fb6267cb368bb70fee59ba585c6730ce21b7436f9679078e0f7ca25864b001e04342f3917b2cfa299c74387e127de269450c89eb1426282459c9673161559f65bc80911f0e299c3f093ef133a28644f58a09160e59ee0e88320acf3436c3258671227a043481f8393078a00b40a19677899e463ab3ac5ff14d952d6a5a8b2cace70b64507959513d559c68358af8a7df29844f893ef144d5716ae28392acdf2b0c53e8447153d59b64d28b39133e2edc3fb8ac3140a322451d55c58bb2436aa8bc66f105a29ac533869310521b7436f9517241e0ecc8658307066e1f8c4ce8b832b8a18942ec8cc5179957163398671001e043403b8bcd0bce0d9c1e3917b233a2f3aa8bc8290dba1b7ca8b86251d0e5712a8bc6730ce2545ca6586131a5a44f2a8bc03b007a003c0868b2d0bce2c748bd903f078e0fc47a3919d133a2f3e5c18bcf282243bca8b566b87320af4a965669a41e070458e54ffa9fe286ab33ccad14c5599698385788d9704343658b2cacc755942bb56618bc2177c08284c10061597e2f484a90bbd59760868b2d207e0e4c2f393070286596e2758622acb319c40075657a60e446e2bc911b0ae134d62a18d34acab0f4c431529ba536070ab29d17b0b413e5e1d38f96ac974c5c3fb5649874e1fdab20c5710af202142de55d38f0e218aacbc009021a2cb403f86cb0c1a534e0e0899aa4ef18344cd5111a33a44f2163c86311820b1a835c4c7001d2c0e263803e904f043489e46cd805e49da365c5e709d6457434fc393072e0acc131443b960643ba21cc28b0789023604684f5044610ec36484392c92183c36785e9104e102c34f8dd929a629a234fc2230876023427a96490c1e1b3c415443b844610e404684f50bd2209c205906b1bb2436cacb860f0d3e10ec97594708d3f41ac21c88270446565c04688030c1e2c746ec881b2a321e8c86d92bf0d3e1b2c3668c4f05aa0034a6e9110ab2f209c21c906b21b620baa6ec03f0216179a835c223011a41ac30784f529ba10ec368882ca9bb574c111506b84461a44a6e906b1049528e6b78948a323296c2a194a28447088c34891910119433686681f0aadf396453554e98042565aa72c9f7152e33bc51654858a5e29b2a11d50314cd12362468a98a82f503485253f3a2ba57827fdd641136939364fa81d11455123656491c91511088e21c808d104e184411190db10361234ab7800b0802179c087803b007219ec3d5448da9ca10e404684f50d2240048168223104e206c3b387e721b6183c983856f0c2215a42f4840b06d632bc8c08495091a108c376903f021605ec0768e4d290a516c33f825507220e6c197941d0ffa26d46b78ce528464fca726c10b22ae5432604c1bb0615088e604840304453026a728439011a13d43489001205a53a430793070ade17a4413840b06d632bcb25861f1ff640fc7268c09091a108c376810d0bb6042c4e0800f0a422cfc12a803f282e0e440f482870579592e33d964aaca311a4a8d54e9a9d25392b27c19b2a39539604694ef104e539421c90daac9b267c5db9128ac974c1c33e9509207d3b8e3188ee2ac931b2436a843aac8f253460b564594022b4455a8a4f143a278c0d4834508a1502e559940b12ad590e7ad880b138659066729494ac7f0a0415e54e9811a13d436d94e8a19b0ac48664b43876a2d0ab1ec77b052958ee69995dcac73299cb1bc7db2c6b267cb19cbb72c6344a453454e5a9ca023221cc403011a209c11184f52c5e)) (q (ReplayFast.packedGroup 6 0x15247b680250a5247940d18477019201c281dc7410cf656fc1da82cf20755a6e22385e9260e09a4b4d89c31382271c4988ce5176e2534611858d0fee19943c3814b227d5a6e22388b11016203c7248e0d0f0e490442e892f128e220c76f8665014605dc75d524192a62edc8a09240ad231314b485699888e39bab4bc1e3007d4ede89f87f6a48333e49204aeb8f4e2bac6b451f780f24eda0aac41923c217fc8c2873923ee574c4da89af1ade249467288e102a947de20c89c3138235bc4928ce511c605565ab856120de151c0c181850d562024286933902aa0e1a588c4190c6a18dc8f085ff230a47dc39c89b51ade249458851f79ad2471c42b88630f0e5a544af89c123ed5a5620c8953171a2c42642c5670ac201bc642568b85b22ea2b43c7452d0d574e31a86371f72490442b95d3101940ee12c91a52d1509b64cf89a5133a254c4328b391706326465690ef0546142480e844102b6219c45c8913115631d40c481d9079a40ec393826d0d0d5a4e1d79568ad231f3427d4f95acc2003a1c3c7d50a9241bc0c181850d5620243c3838706fe217408f8f94ad1f35a442b4227828253d41138308ad1b540c52b841914b15a2e00782578362095c14852a9acba4aa401f5689a59200c295cd2b900615a1e1d782cf04b25a160dd8290ad07042cb36d03f27dd54e6086965d178a0e64a20c649197b097401f491d80522c5c48e8cbca8731e1422586a8997b2bbc2988cbc802f005c53353e78d5648460e5832ca3f33f1c39c909aa3c31cdc630909b95d63242622d307268d005e1fd86f5188a005c67b88290c1e1d04046880507ae15e409f8031076a51a2687d3071ed6021ca1c4cf78e86131429c842b0c1a13ea105c5e1236635ec2bc955b2881005e530801707f6311437a820b14be1d04046909b08da1ecc68789f50fb6267c4ce89a712a62e0c4a6880b181e1e1c48c85e90bfa18041eb8cf718b609a44f78031076e2012687c741011a343a8bec4ff0d51343e52c909b08da1f6c4ce8b8310161e1c3ed899f134e254c5f4894d1a1d426e3a084c50a72184c27d4d0f981e1d043d989190bd217f430083d719ee24e40d3827b0d12157c74382ff14192466332866321be218c48c85310836137c3424975898a25c629c84fa8cbf009c9a193e687af411c402420b802e0fec37a846d0f66082c5428ab91e7a1f6c4cf899d134e2f6c6b18bb71706253464887f71016303c331827b0f0e137c67b420b802e0fec37a846d0f66082c4fa8a050fb6267c4d2899d134e2f6c6b18bb721362ce45c1894d192247e4607873919ed082e00b83fb0dea11b43d9820b151e1f6c4cf89a5133a269c5ed895321362ce45c1894d1ac63f1cb328c0f19ed09d6510917d19fe4c44344841312e1082e3ed801704160d1c534899d1706267c4d3894d176e2f6c84d95388417005c1fd86f508da1f744ce892d133e35243c387851706203c1eb89a7129a2edc5ed8a692136343ca9c40cba2ba009e1c98391020a572200bc3fb0dea25d453089f1004e005c3ee402786820d2c7c4401794b2269459c9665133e254c4d38887108e2e3423691e10046009c49c81a704ea1a2410584130c6a18dc88388630a92213c00b80630ac6197c48f804d01953e263128a2713a618c47c48a5aa3c311b44d28b392cca267c5c686310c6a18dc8f0921110cd59960e787870d5549be547841b24de597e2728684ab93096401850d38cf6003a84dcbb712a61cdc84d86849a1f267c4a98c611f8e269459c8bb70352471c3448b1710ae216c20989011a1e3c148698838ab7f2c749a35563898a13ea8e3c3a9238d48464818d0ea33f180c8cf4cf780522c5c48e8aef0a62437c3344223881633dc11148ef84fe48421ebcf23262a150c0ab804d0b0a0c5c01b904911de0b9c1eb5539992217fc6b18fc32c9531166228a62a3c318dc7ba4d0f800a073422686ac98c3106c39b8684988b29841fd86f513e2343c622846d0fb626944ce8b391706318464c4df992a62edc8f04c61995a43bc3bd815b0a1221940e881cf006e219c477890307ae37e4630891e9bf314242bf8df898c30ba41bb8ee707f21c224bac3fb14bd25c61a3873d12e225d442f806f1fae318417d55178af216c47c854af8352468aa56c865176e35d4b2f8b4aa92302dc22a800ea67f4cfc9a795aea87f283490f8a6887f70fec5354d7b80fe15e2206c40d24d12dfe5638ed30f710fee1fd882c96cf25bc4e243fb8cde0fec533443ba06e3ba21fdc3fb0e9a545c5bf86dd0dbe10ec3ed899d17063ba43128d7b2822298c3bd8b669af72f8c8888673069e45ec8d685df2912183c2df4b67934a267459c8b831dd218943188b6714b510ee51f8a611cb210ecab14b7f87f61d34a8b86df0cde2dfc62d8a51149629347438f470ef626946a48b390c4a18c46568a45087a44425bfcb7f1af550f66998e029eab3d5460f529f8b622b928b2c0a9001d2d9e5b39110a103292c4f79081144944ae2d084850b393ed690f8a0c87f70fec4124f31a7de4c1c79843fb8cde0fea7b5c0872cc939a61d082db06fd239651683cd22550fee5358a691ed659b436e86df0d36239453387db0dba0fec5304be38ce219cc349960b06150fee5f1899d1706269459c899f14c62edc2e0877b195a43bc405850907f61fdc3fa84e50e563ed21fdc5090ef6) (ReplayFast.packedGroup 6 0x89c007807b020617842f2805d0c9a191c38a803f059a206415e937304263d440604227802e1bd4113801d2d4652f4007803f00f60f94a9342278056071437a801701025b8c4c9830d2926003c19b81350fb6178402e899f134a2674312809116722c1c4968a5b1e46162454389f514561f544cc4159827a02349798017103e22543ed899d125a2c1c4cf8bb7044e04f43c68b0915f61bac0dd82cf235a16fca82815921b61894326803f04a60af49b9829103964cf4953839b2a1e1fdc7ef961b0bfe0b8463d415984d252f401f829307ca547c1cd8a590fb64cf44ce892d134a2ce44cf8b8d29b6578cb398fdf088e34d461184730bfe1ab40ac850d1476279c0ea8f7296131bd400e80170f1a089c09e808d0cf62becb5194bd078e00fc1f28e6d16115a8e00b90db1b8a397c3e696e6a97b193495d4895844e04f400b881f112a52f401883c3098a4a44a3f54bd8cfa06ec7a8c3590cf65b94185489594b219f41138017103e1bd43ed89a7129a2674496899f171a0bac33d96e3001e01dc4c98337069e296c5848a69078e17fc86d8f8f0c4a22547914227827a005c3c68227005a00ac08280cb257242e41f194bd04be52d47a84227827a5a44b438226ad230234979d6910061089e09e808d0dea25d4018867d075e5b7a09ec017103e296400b96a30dea04f497982272dd15bae52b841914bd5ba6366867b0fb6267c5c685e90f1a188c33e84c5259a1c5c86d8dc504c217649b9800f1cc2017402f8cbf2d1a2a52979d2f3044f050c11352f38d9a1e34979413d86b25ba433d96eb0282050c09e830f036608a407680e30b6e5bb6055800eadd71b3433d83c30cfa5b94a3f56e9add205040a1947eadd30d64366878d0c4619f433d84c50e2e5ba4b729222add3084c1149239263a436c6e2864d20ae16dc8b956a38d9a1bacb5196e90f9a1bac00e86cd011a005c3c686230cfa19ec2628717263a436c6e28e5f2dcf16ec24f56a38dd65a8cb734b0994c2289c51f8b0913e15b9e36696e72dd319f40e294f4adcf1b3433d83c30cfa071418696e580ee003ab51c6eb0d9a5a8c00b878d29ea4bce311867d098a1c5c12e931d21c24bcc86d531d90324c742f356e38c8e003c055912aa41b020c90656e1967235043ba86ab052e1eea6a8cd511e453b663ba87b51db22bbab6fd6cd21a55b760338b0c9d373a6c22656db8e3621146ea89bd13860a5c1628d6f124a23048fe8f0518cd5b663438b0d0d095b5e2a18ebcadab15d4b688570ada73e442ba56d19f224f4ab67c5e12256016c88956cd84b24692b65c71b167e21144de89c303960afc6b791b504613af674c8ebcad93339c5fe56c78b6215c2b62c71b14c55b0e145828704615b06262932c8e1f041438792b8ad7f12f4260846aad7b2014a3f808115f9005e00b882cad773bb491a8edb0c8a19245f851f7821a47dab5cd2e1260d5ade45181ac98ef5a4c983433d867a31dab5ac13902760c22b59ca8b05322a3ab58ca9b05322a7ab57c2db07422d7417c81a31a6e0124acf95a91cd15ab60248072ad5716c48b756a990ae4f3678293cd10615a9e21e86acad4b1dfc94c56a383260712b4fc05f29255a7612a81b72699005e00b8a6aab1b072c83f503b8bce0504b2d4f0985b206a419c8d61070e257a773c2b30725321e16d886e986f150c6b7893119ca21c43428b6d237a3264174897788263b9a494c2db12510c8646f83208cbf09441c84529a7a615e21fdce1d0f2239f21c3c95317d23c2448f426d986e267a00bca6707f6297c00b8a6081930b6c0d19695190e247a00bc01703ee17041c380c90ef61f6c4ce8b8304da3752064c0c914c50e1e00b86eb14ad032653383871052005c1fd897714be298437580c90e82023429488050af21f3409f87db133a2e0c33d956300620ed44078e5b078e5632294c6eb0a5203243ed899d17061d04046880f078e5a4432f40c9963a183c2ec87db133a2e0c7af80c914c13d7e1da8259072d25de1c38829002e0fec52f8a610dd625dc81d85298df629643ed899d1706203c60787ef0f6628fc7e58875126a5a7452b40c9963a09a42f486fb0fde1ecc4078c0f14ae28fc7e58a5910ea24d406443878a52299a17ac80d138627046b7892519ca238c34485670ac21aac02487d50a8e0e1c0c1883b05ea01bc4478f5e8a530fec414801714be189429489778e82023430785e10bbe20148d98579098a2b6caad83b528d914a63758741011a5a7ca0886eb0a5225dab50ca4505b6284a8f2c63114dd25de3ed899d1706269459c86250e821bec3f787b30bbe25dc52b84c5101a1aa43558c2307ae29641518a13198240740d58875126a4792294c6eb0a515a7e31287412d3e183c2f085df0ae215e426285a707ae3e42b4fca610fb6269459c899f12a626745c18a5712ee203435486ab02b60a8c52c850908323304632818304f22bbc7b68f0d187125de3ed8a57133e254c37d87ef0f6614343c3863714b23304632827910ba21045778f0d10f225dc064569d8fb6267c4a98cc118ca09e48f2cf0d019114a63ed8a57134a2ce44ce8b830bd214a440686a90d56056c151850914b210646608c3903064282294c6fb0a1a1e1c31b8b1d04d217a43f787b310ba2104577887912ee2964064c7db134a267c4a989a7129a30fc5c684191982319461c85670e7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x596e1cd86710ce61a4c8d6800f19660c323e1c07b0dba005c9a687db134a2ce44cf8a57171a1f0c3e686df2c76296c2238c230d5a1dfc3be965b2dc70fa472681472dbf41ec58c565b87ce19c43498469007e53d4b2d8520ac77005c95383e9007e2f8c339834f0b7e52227aac7db133e58ec2f495b91eaa17fc5084f5591c63d529a6ca6900f61a6cb5793070bd21f249a6963b038247cca8f534d80f61a6cb57866f1a664d32b57c5e10af2059ca36534d8bd24c1caee87f703820e6c9a64ca3994617829a6d34d2d5319cc13341598f9209743cd83e102b21c5a848c953176e2194848569d875e5a728bfc2e1074245fab51d40f297d5a462a7863315e531862ff87f7136a35bc63089af11c2249420c8b57230a15842b387390faa151c1c0837f023a0614b54407b80f6299a7f0c5bd0aed0a865448a990fb629347f08a3484eb2a046498a9e80f709d403d80170b82207c15088190fb65a364cf8953176e21945318a6914be42466ba8e4b19161c8c8d184e1073604b413b839110ae08f4488870321221c1aa6dd4db14e557166118447180236ac3be8b3d0d594a6657986ac854309d403d87db14c6297c00b899f103e29a45db89531c9635d42708bb71aea17a46458953234609dc096872310ca0daca5685df09521c1c0c282a12531561659695838d9a1b2aabfc57913260c2c0db9306aa1f116466c92dcaa1b1ab418c886ea10b421456554db95622a142398a94a97b29b45378a0f0a86321aa5dca4b148a29049fa8c5ea72b1e6c01f531d950e2a046118a6ca5e70b841c052cb8a9e20d2953c64702d6059c3e785e684eb01ec00b881f22ae005c40f87db133e2edc534801704ea191c312807b0f9202343d991290bd24a5cb20857908da4a7c94887db0952267c4d3895310ca253452f8a3f14c61c8c72591a319162d2c38384e104ee0e9453089d3048e1df448e52978fb6585c105427580f6005c40f827522af1f6c834c99f1fe32edc5348f73a2523cf48428c9314b109d67f88275002e1f240468bbb0bc235ec7b9810e9fe317a403d8017103e58da13ac017103e1f24046807b0fb6267c5db82751fe229a489495b91e7a3ed43918a1b20d22a227f8c5e10af251b47b9c16721b53d463f896152afd34d660f8a3e8f9f44acb294275976e17a4b18407b8f9201ea105c99f176e03967da8a3e80f70394046807b002e1e3440f87cd04160efc13a86f51a6a192c32688190cfa3d4433d9563007e003c3e780311ae301f42bc47cf8f9e3dcc12992969a6b082c072808d1ae217a4105807b002e1f6c4cf881f1a6909d600b881f00f6082c1df80e5011a1bac13a864b0c9a19f40e38f510cf600fc67b800f1ee600c4081807d0ae605142d8817c9ee7094c9a64f518c9a192cac2427581ca082c04682751ae346cc2f0955b194751b42bc4275802e207c03d820b0dd617a47a8420b802e0394105881904ea589471a4275a60e176412c839884171e34622915704b21c5c6b884c91fe1039610582750dd601ec00b881f0fb6267c4ce8bb7125a295c07290db0c4a191c52d8ca31a1f4facaee4ca3958611cc54740e58cfa005c40c807b04ea1bac105881f0f9e3dcc8d987cd011a558c1e387db133e295c4ce8b0717d2254c1df94bd1946003c01e82b307ca119c2f094011b1237c40819273006205ec5bc829114b616dc0cd822901ca343cadc8b5d24df2ae45ab8a8e96bb2d745064d0f93a62ca46874f73878e1f6c4ce8b070f1a17a4366867d168e003c0e492cd2596131426485db0062050402e809102d654445f883e528023624ad3831d0156343eb468a308417005c40f807b002e082c6878f732d2204141cc825d25ea4d1a7b9ce29072209747b5d2f50cfa19ec6b6d65d001d343e1f083e3103219f433d8cbd296a003a65ece2918f7003c4bdc10d1ada46924bace4d150d09d600b881f002e01ec37a8cbd1a1e31ec0468975006219ec3c687b30f9e38cc08c88070082040c57d85e50bc219343238819007e1c547438f47133e296c14989a516722fa44a986fb0b820af40e58f512b72298435586ad0a161e2c224897b111622e441a82e71ed62ae45478a0524de09d27b5d5b911c62fa45db8f3d29da1fd448f93150e725abc5084d0f8bd201ec7a3899f176e32f46874f519e8e39b64cf8d35976e343eaee8a68997b005c40f807b18f634d4b488105002e343c326864b103232f41cc4d359c52005c3c68d35098a19f438b931d2b8934d600b8031020a343c40c80269a1f005c86d8bc3289531ee00b881f002e1b3463d83bf0cfa071c9a6825325ea328ea5d90da98f7005c105c78d04b21c5c264944b02b3356c86d407b8f9201ec04681590fb6082c5ddc02b1ed5082e375808d002e082c017860d2d21082e018968717765904323820a977706ecb43878d0cfa2674583881f0bd231ec1cd82810cf61c5c00785d70bb601fc02e8d71244653cc04883c7267a2eec51d8ca314a531ee0dd8b098cfa2666186822780fe434a0acc07b0dea33dc0ac8d0f0061056603d86f5011a33dc0ac82270af235ec9488895899638ca113c7cd002e19f4046822721c2436c3269582844f1bd494f8017103243645a3800f132a01fc1b38577272a0f94242950c82b34574b668e3480f71f2403d413d86b203b4114830e80f7056433d813d011a005c3c6867d15f6) (ReplayFast.packedGroup 6 0x254c4ce8a3f14c65c14b868a1714322844355841323621c6c0c1970f279a227ab86c7db133e2e34b895705a862321c50e5537963a4b643ff88030f560ad4157953705215bee895927300b600b496e8455099d54de0cd8a6329bf29948d88a5e893701ec37882570dde056400b970529be17842ef971d2e3612a43ed899f134a219459c849b147e298c7aa971f2e1a150ca9b891e854328fc3ed899f10ca0a847aa971f2e1a4c54a9bc2e114665bec518449b8bbe54dc3f885710af200e424d8a632e4220141828303222a08c40e5940914c95c7e54a8a9b2e3e459ab90c4a90e325bd6b7a8a64ae3f2a5c3b48a9aa9bf5c1403d86f102b22c741dc81bb2b5e09a430785e904ae005cb8494711eeb537c7ba570d950a5bec543517594864fd42b14f75a2ea1f6c4ce892d134a2ce44cf8b8d1492292c5278a43149a289452293f50e36104c3b488ed2dc22c4c5b68f75167a18cc2c45709963a371495387ff2e115c1603d82570dde056400b97052a6e1784a8b971b2e3a50046c4970cae2b3624b8a571d8bc244ac95392732d9e5c62b8dd71719b2444c08797199b5a2012b8ac7db133e2e34a3894012e265c62a1dc03b28755c160ac86150c26183c2f4807b04ae1bbc00b9705007a00e4b8394011aba5c52b89ca6514be2964b898a62ae33284498a8a129abb44ac65a85ab1aba02eab83c3e510355c160ac860f0bd201ec12b80172e0a00fcb8b9401254e51c42f4860f2e0d4a9e9538dc4ae2f0f9c40d5715ae0e51c2b89d71314b55c1e3ee899f171a5c1c5248a4f148629345058a452e27417c8d857118076002c263810f0bcd5c1603d825702b200ec30a8cd9021e179cb7ec4a90fb6267c4328a6314c2299452f96fb8ed2459a12bc07b04ae19bc3784bad851604d401842578cde2eb412b87110bbd545ea8b857084af005c5d687a10f3e01ec37781590bd2183c58e82572e020ee40dd867d147e22f48ba94df866e0c1a8bad70d0faa0b841869175145522f689590d3016a00fa341c8bd01f9095e0ac8b1d0e96183c2f48017175a1e843cf876700f61bbc40194df1b12500451f97070fba26946a0899f17d22e34895803f015e02d48698257057e299452f8a59141a274c34187baa9bf056400b88170c2a1c44a6f91aaadcf28ac5048c67139d597e270965e975b005c0ac96fb00f61bbc5d696e72e02206c57d93a4975b005c0ac807b0dde1f6c4ce8b072df62eb46c494012dfa5c1cb82570f942e06b4343570d94b25c2e98a8a5aae0b290c98a8a44adfb3624b824bad82b201ec37787db133e5becb7e8a3f14b2283452d82db17595c1e52c8a0d14b60b6c98a56e7ae0e5b9c2ef84c50e160f5ab73c017163a184c3ff88030376023433e970b007614f48b5867b001e0c341838077045e5b9ab85c1bb10365c26a8f83e8ae0f19ec8958dc50cfa49ec007805b0bc2179c3858b1d100606eca8f5705a256371404883c72e070c745135701963a200cb7fc1bb2b5d5bf633d942922555bee30785e10fe246ccaad56f9a69e133ab7bc6710ce64ed2b7ace5114c15bcea009598ade300ec01c87aaab3356643ee56df8f4200fa96cc51d25b157a62f490612bd242142ef871d2dbd5bbe02d8d5d0bce13ac2f056e98ce246b426792d6adc717a4aee56df89523942b54c4592a0942068408a4b149e1da452656798d260c1a718d0612ce63f7caf48e312109596e33796a9052158ee225958588922cf2a5fc16102d603aaa11d2750fe54d363988cbb04e21eea341c06d0d053d56a189247146d37fe3d5881a9adb183430885a3196b44aca82927308aa32d23f8d4bf19450e0e5298a8f153e28ec2a182e110dd0566417807b94ce01ec00b8383103e1fc4325864d1ada056401f4d6d802e207c34d88191bfd2c2e1f0803e8fe301ec1c1866f0fe2005c3388673161656140074c9b87c635b23f8c017103e1fc2573c7510eba04149f747f1802e19bc33886731616565c0074383802e207c00b838300f61b7432386250dbe206453487f10fb626944ce89a7167224b44a68a5714b659e40488ae72cde2982573ca5b14ae0cd40e58ae7193657a2573d42314c23bcc35647f180f6005c34d86df0dba0e0c32387db133e2edc57387f12c823d542f487f707364c923f8c99f176e3a1caee820b1b1217a43f893d114192b9e00b838300f61b74323869b10324d34b2092ff0ce219cc2de8ae7001d4d363ed899f176e57742f485790ae216f49cd80e1065d0e0e00b881f07054aee0ae803e8707005c1c190da9eab0704983964092eb04d41e147c389d6179a1c1ca69002e01ec36f934d0dba19bc3ed899d160e0f1c7aa8383007a0a4c1f287c32b72586c13982e1063617fc4ba47c38fb6267c5db8a57133a24b44d28b39171a29843fb87f304f6298c394965a87071f0c1e3934d002e01ec36f86dd0cde3d543ed899f176e295c4d28b3911c658ec52d96e3210a0e0c95d83e8870756e452d8a57078e5b7c1cd87f50bc203bc1c186ff184617fc54356e38fb6269459c899f176e2e3453087f70fe6111c1cd827b14c61ca461186ad0efe1df4b7196df87ce5576349955d0bc11f0e1e3934d002e01ec36f86dd0cde3d543ed899f176e295c4ce892d134a2ce45c685e914c21fdc3f9827b14c61ca43e1803d05260f94b2dd65b14b6111c611966f0d5a1df431996df1c99)) (q (ReplayFast.packedGroup 6 0x2a52630c8072d625acc14c95e514f250345f748e594c205644108a6b14d245d40ac88210dce1b6c4728cf914be1ba436d86e7147e008462d955d2162296c52b89f1088e39644e98c612c02289a858c08506ba16cc8584cf98b4a4f32630c4470faa0b847bd8631185a564c920892e864331f404d833f064224da601c41906120c1c02f819b180523960ac86db22ea208437387e5279a297c37386db0dd2259462d955d11c92c9e52c8a5b0bfe53aa4b2ca4514862904adc94ea91cb1b9c3d988e514da29bc8f28a291fda3922472c6e918c2259459389b511b224c4b7b89f7145a0cfc4724b278dd22c9c49796f4964f1ba47dc8cf912a62c9c8a090032dd25b3cb7989c30c6e3f7c498966e92cb257c4b28b3912a62edc44d894d138a4504b338fdf2c363e9e22386311cdd318637495d3136a26bc4dc8d6f126233945c1894d22823834b7b89f7150228b4b328fc7079a3e9c1d28c60aba71ba4ae9892f12be5bd64e096f51fbe5bde318966eadeb3ee467c87f30e6e5ba2ae9c6e912a62c9c8a090032ba63f7cb0d84471876339c64455d39f7233e4ae996f2a007400c4fb56f3add2271c4a689c312622364b6786370cca59bc0a58a2d03a24a92b74ce0d2d9e27b461d89f6ad9f5994b6796dd888a2c62ae9cfb912ca2ce44a689c51c1a20fc44c81792ba61992593cb8d123e0b84515961b164d5a5633e955d2dba45ec2f385df026e1b341e181c5060d4f369e6859caabb0d44aae4957a3f2478420c8b112d2a2d5c4ab88b1128e257c4e08d6f0faa1994b32880f1ac63ab40a68d30adbb19f42d094a70cf632d42f09565098a188c0a18308ad9f1aa43c28b18accf3ee467c965baba63f0aaaec67d2bf6458c33d9564a2eb298453487c9011a05643f291750db655742b885e914d6596c89489af17065496531877b2a49596e816843d225226d46729666a32b465461155999f0a48c2aaec1590db61b9caa1ca5914be295c53184190e46426e84d8e4aa9d718c45f74e4794ae297c53184190e46392c6c189510ef62d647235211801602ea827d211209d520eaa18a42a79b16648bd8cb4a6bf4ad4511531b94ee1dec53f52f3a84e2aea941ca890ef62a428bac82102b142066728f539846295a3ebc2e10a8621ac3eb90311672106c20986a90d5623b422581d7167a01545774d5da2ea15da65ac5df1ea6179a38fc71f10ad1a768d995750bc1121603796dc854325a44c1415982b2299a12bc5ff2505085e6438a0c82b3056400b807b04ae0a8434d82170ece5bc424d869d0dee12142f085df102e146492a8cb51aba4d7c2ef84a928da03bc09a92730d260cd498d908125e61f8c52c899f134a298c4328b390e1253941bb93149abb1784b67935e996b01ec12b82172de2005c24285df0a3249540ac82a1102e1a7437b869b09361d9c7a3899f10ca32d4b7b8d5c996b177c25496f12d9e201438c955c890b01ec34e86f7002e056412b82a10d36085cb78849b0ece2c743098615090a32d49e68d5d9d0e3a146c489a516723574a724cb582b2184c58e807b04ae085cb7882a1196a4f360e083b90ce20c34b3c9175a8da179a6aed31514b132d634e801702b201ec12b82a10d36085cb78849b0dee184c30a8b1d04d21d642428f47134a2ce46a0899f11c62e342f487670ce21a4cb3c85e701de043c0208cb51aba0aec15c96f69abb19cc16a81f12cb65bdc1cd83c7279932d65258a4f13de290c5268a0b148a53ac8ba8d071f063b0c0379482890b5bc496c8cb52e1e121488847cf94b2283467889d28d3b005c0ac807b04ae0a8434d82172de2126c3728d5d0bc2177c40b946d0a321eac92a82af0d3a55c4b7981bf24464cf4acc469d8dca005c2ef917b0bc21f3ca8292730b7e036c06c813504621a744024d5d802e01ec0ac825705421b9410b86131aba566ab3cc519099d357696c96e8842f056400b82a11aba085cb7d96f52cf14d7e4028bbf0d3a4d7ab7ac5e101de206c1e392bd28da4bcaaaed6f514c54bce349955d26360e6c3f1899f11c628fc9798a26acf33a144cf88e30bc203bc40d83c72cf15bee10b81591aba178407780170542177cb8b970710360f1c339868f100a444c02d803f22c612f419b90470fc6267c47196798d1e20141cd8a3f279b0e042cac2db1419085e0ac807b04ae0a8410b8594a6bf04cc18652a7837e53ca6aec07b02b2095c00b82a1042e2c742ca8d5d254e0ee40e086710ce659e418696e506cd4a9e00b807b02b2095c15082170b2a357474289a516723dd65328a611bdb27c4513947314c5357658e87592e0e0b5440186932cb51656372959a842f085c2f085df0f9e08b602d913c842f005c9538dc50c26185410b86f7225649cc2f3822d28763572116d707016e2c0c89d421790061ffc3098b1d1b8a1b940de97092a3e19ccb7491112cb6522411682170b2a0cc224dc60f19450a8603d825709365bc437886ef279a3dd42f085df28da12a428c96fb27c21fc41508337267a4d7c6f64f75a79a01ec12b849b2de21bc43778159002e17a43078b1d0c261854134970f28e25c541dc81bb1ee95c3e96c8d5ca79b01ec12b849b0ece4f342ef84a90fb65c364cf886514c62994a9bd16714bd4f3624d876700f61bc40fb825702b2005c2f4860f163a09a4a9b9471279a5c161dc96fea79b1f6c4d28b39133e) (ReplayFast.packedGroup 6 0x14bca568ff4825f2984534815904461a6c20688e50dc204bc33781592df21f942b885e91ff65772206ca6911ca056411186e10dc65be4206866f044705642ca82230b4a2d4c816883d2df24bac95b84550ae215dcaaa8d6c907b056409788e5288a05642ca8cf9044729a452f88e5025e056448486ed14ca1cb4111927f120e2832111c8e5025e16544848a65147e0564188872d0b5e11b42ab8fb514b626d44db8d6f19ca5b845e982230d0a15c42f48a0d05b633fc0d188710a9a153c41e8007115a23f40ec841d0d5a136c2bf8eb0921329a452f89ad02b2242447286f3025e318452d8a3f1b121cb47da89b5136e339443896e10a9a153c7a989b51ade2f4c4d788e10ece1da440d87e7078e302473481a303563ae2630c9ad0e5a05642ca890911ca1bcc0978c61148a29bc7da852f136a26dc6b78d410446365c3dc8a990ece206c3f283e507ce15dc01f946d178531861aa83110e5a3184520852f1952346c6114ca98ece1da440d8a4d0fca0f941f3803f2d4613246ae4c618e5a07dc7da89b5136e35bc67296e117a6302416d81a310e215342a7883511520764a0186ac981326d46b78bd3033626dc6a08ce51ace1cb4507852f193a111c23a82bf0d5a00446e149ad91ca2992484c8e512122b4453e8ad9153e111c9628bfc921323944848ab514e62aec54a971b263d24260ac859511ca1bcc0fb812f121230242f4930704d23184396829912aa26b45118aa114fe103c4da89b705b632a429788711a825b840d187bf0a9e20d48154c6195362b4c53c940d2d3530263f882031eca5bea2cac12f11ca056460485952df21bb45348b8f94be283493f8a650e5a241e7da89b51ade33fc4f84595825e3024472890714d2297c0ac86ed24fe29943968595148628444fa917f1455241e472890714be04bc472917518c2290c5c78a4098c3318452c517595364aac5454c09981204bc472917502b25be489585a9016e02e42cc845908aa00fc00787e707ca3f628baca691aaf297c52c8a65147e16563968fb5136a296c2a1859510e131863968fb5136a26bc6b78d57297930268ba815918121bb4b8b8c60a2eb23940ac8c090dda45d4b909722a2eb45d4a549061285e0a6479e4c6191ca056463097258bc2177c8bd94a6ae47056437688e518c25c568d985df22f619f48ce800e98c35c54483967320c2318479e91ff152156f6ade8ad2a5272a6c5458ab5252629e2b3ec45908aa133c65a54458dda51128bad45b295250bc3f99175136e2ad4539967d15655c86b8b8c08ae3b0adc0fa571b956a1dc455d47af80761ebab8bc1590dda17a447295d92e29561e33e8cb50b4246b428e9586a4db49b450b476589f21d92b8ad715120f2ae44838a8eae2b31845698a91157629fc9098aa0adeb1cb48bf56c3a19a52e419a4c09825e2394a22412f82b204bc604869b2df605643f3812f260e302433992e128c301fcb2c508199ca4204a7252e183820c2a604c12f02b22394a3086ed06b64b84b7d88e5025e5bd4a3081590dda0d6c9708c0917764c1c3f28ae5003e5c3c007970f2ad21024b6185e703ea00e4087570f9c7a065cb6155d39812434a970cf652a6602342ef84250eca15bc9705461825e155c0ac88e50b821bcc23685af2ba65c3c3ad808d17764a7c2b88577003a17a4306807f2e2a0e6cb8b9461001d5c5eb88853d22d6127ab8ad45b14d21fe44da89b719ca35044b78a6314ca297c4aa8d071ca21da478c83f70a0a40cc5a784b4ae1f19f4b87808d0856108c3b2828f051a5c4e682800eae1f19f42d782270aed5c267ad876915995bd60ac83512dea1b8c5f156fb8fca15c2b7ac15906a204bc472882b2ba65bd43ad8cd9011a2eecb7b867f032e064c5b08e2506160f9c04280bcadef5c4420493a5196a22cab7ac3510cfa557433d86ed2a66003c604cd7b00fe3024983412f94d2056409786e12dea5bdcb7cd5d902b15bde0ac86e30dc22394206495d951225745364321888e150c0e88320adeb19bc097440d881a298c52b918d12bb2574540440d949e2a6c5459431140229e483093ff2baa26d4492893119ca21c48718c5f16da1ab4174840cade728aca428d1cadd32d8445981cb078e52dc58956cf8a5e210aa02ca9b28625034a0256b399ca308c540559986a25662097c12f2ba70564ae9966f8dda57663f293ccaba7056447286f30b5244ac2cc8cb508b211543f392410cfa5be4a305241aaca264a8bad4a905325acc8c28a78917b106453f41f38de605642d4859908aa1164895955d0cfa32d445e81f32aca1c4438a83eb057a0b5c827c285050e0c327a2c8b30122413a484d17514a904be0978a68920f2a7c2a18ad114fa1064223852f1e2257646bc862f0c662424483895316b22d5c3428c2304f23d12097c8e52ba6516c9208a4f149a291452193f5149256e43b4812f0fe618cc4da89b9126225342c4814b0cc9490652f88e502b2574ca2d8f73136a35bc343819b2c020d44185830700be0e6cb338a592482296ab33ca9b194a2a2aae9c8e502b2574c3769666971f10645c7566794be0d6cb07d60f153629bc8ff8a80ac1f296492092ab94f2418420c92ab2845574e51f88e52ba65806ac79288aba755740ac52418bfe508c4da8d6f124a2f4c65f819b00be0c2a8bad60f149d31866308a73156a2a1479e94131722))) (q (q (ReplayFast.packedGroup 6 0x11aa2aec43d0a4612720acc33b13a501865348a5f02b201842ae835114b2454c0978d5724c6499c79389289aaf580451f455d94be018409787ed02b215742d685b52c1d2e3e2f386cd09d64b8c96486228abb29640ac812f0aba33cc494d26d14c915760ac8a590bfe508c4da892500c215743ea8e47175a158c02f830b05164b8c2f0455d82b24a22030c1591aae04bc494926324ce157452f892900c229622aec1591aae3e141af8b8e80c30cdc8ef85a9094e4d1450685ff147e3624a768d2500c226d43968871134615744aa492994be2964494835714ca36249434ff584ae296a494c5ff066e28fc5068a5b13a653b44944d579fea355a8efca5f0bfe477c4da957924db47fc52b51df8bfe35bc492917524d9355e6ab815990420564415468395b22a7ca0c96d680c3362450e8a3713c655e41d0833b00da01820acca6114d205648ef8a590bfe1a0a8efc33706a20d6c52c91df147d47862d490230b39477e53589659cb217fc52f8a2713e247e40e891e11cfe235c46e88d9176e25344e18fb92cb50566534896502b23fd60978a590fda17fc2d485ad23bd2596534815903e729642ff8ff482b329840ac896503e54796aa18a68a2ff295c9788a62975b40ac184830b269e2eb2825c28b0061259609787ed0b5a16a4825972483e729a40ac87b3025e1fb44b281f320971784815830b061257ec0dd897492cb16d44b28a6aa0570164099808a99670d443f685a920550566530812f19661fb42f4868302b204bc65987ed0b321b349719153279a1154626904b09e2188c0a095ed29e932ce0ac86cd25c617a43f485a90b5a32cc5218a53149229049789185149a1c648f2917f1415479633d867d06125594b299586996705642d685a90bd232cc8efca5f22fe2832659ca6b14be29a436692e302b21fa42d485ad2056296465981f702a9391e3ea8b37966e0c220aac2eb0b82295c0aa8e57138635bc8ef8b5699671b3497187e90b5216b481596950612391c0a0808b087a32ca815c3090282022c005919d016e26fc2338b61056e00ec1f7500784e21a1a7facff5147d05663d98159025e07cc3f6835106aa51a20f9ca3f200e29620acc12f0fd2056451f85b90bd2296481581f31feb283416d908114d107ce36692e306120c1c0a0808b0c460024005805709ea13c40e28b611166084415b84a107de00ec23541598b6a07cc2da85e914b240ac7fa87d505b605645098a17144653ac50741598b6a1b3497185e906120c1c02f80d500ee158c5b08921124a063c49689b5001e056433d8f728d07170451f8a59066e316c1aa868314d545fe52c8a692bba26d4492917594ae274c0368d54a10357744da887120e3150c52d4ff594b23fd48388965157141c652c8965153e5064831cbef14f91a0e5348e591b125774a7689b5135e23344388b8311c215248778e0d101a0dfc1c08a0d16ba1e1c69b84ab0d0540ae52c8a61200f29ac5348a5f144e296c7f68c3a9feb2aec7b08a7f164f1064604496594ae2c9c52f41f394aa25945244159a832553a097c159025e07cc30787e50aea17842b88133011a2bf4b0241f382b204bc40e81f29af3111c2978d789f131fac24f4f11942e1c6c50d4ecb801659e42f341f382b207cc37095d91ba53ae605b91629ba71b8ca3486e10db61b8c206866f14d629846aecf5b2102270c71d8db12b6533fe5118a7f140e3ab44f4490f921229aa472ccff151507ce0ac8d5d0dda576452f81591aba1bb447281f314c2242452a8a23154229fc54882db083214bc4874dc3948229bc8f296d69adb2a04962931c9abb07cca3448e583e6056447286ed0dd22a2c50e8a4f05b60564aec8cff953650349ff935491cb07cc0ac88e50dce56f2604cfd30ac12396097815910461bca41eca2314fe281c7b0906283e704bc0ac883d11ca07cc376835b181232a45258a87158a2ac45198a75152e50441e684190a5e150c5fb89c3138e24946b38931129a159423b95a51ee219a402f801120e132a60fb8c6083e707cc53048e5907a05640978823149e2afc0f986ed1812239241ec83d14c1318663082eb195229cc55d9413150a3b2c54a4ca994d61dc46548a45263e2902654c7711b62270c4988ce5263a1aa43558ca923ca29bc514963b1e4532a66b38d6f08322d5c792868504f2060c170906f10e131864118a4f11cb239453c4c0982b20d6c376812f2e4a184c58e90472ad123964118a8b1eaa2a6c497940d08e520f60ac81f30dda04bc41188e5107a3024b8494c3286e1c6c4848a7f23162a42604c83d03e6239452f812f02b25c041ad86ed1212302261bc6311e21302653f8f611522300c5f1cdd3208d26b6ab183d692131dc452b931f14b520f60f988e502b20d6c376812f104620f455a48e5acde056241ec159025e208c5458a792862300c82386130bbe1314a0241f382b204bc41186f303e6239441e912b0b5232d42cc84050a2a133c01686132b8123960f98159025e26b448488e4935b05641a8812f10461bccacc912b196a064c20492409213208c3798907018a0c445358a5b14b2298c7c4843b2dd2270c0489006920f28fc5358a5f14b629644f88a6313a610ec38d8c37138523960ac812f115b208c53241f382b204bc41181f32aba20f651f859594d6296c51389f12b623964318941a881b1b8c1a88be28447) (ReplayFast.packedGroup 6 0x26c7b849cf8fae35b44e785e10bbe40ac8c883512bf60c2c0d984090cfd46468f09724939f35b43eb89cf06a217842ef902b081219fc0c9830a939f530ca758a6b139e378e52293f5149e27445128a4d0c62378c65549cfa9d6530c5358f5b1b62270c4e2893114ca296452d854314be273ca088eddab4a28ca4e7cce517fa24c42a1844b089221c417082e705d2273c51a8835237a1c6cb708aee9adb1f5c03094eb1ada17842ef8cd91d7a00ac939810f0b3a168401d85a923a935b6a6180610fae53aca348a6b1eb635b41aa85e10bbe336475e802b24e6043c0b3832e9d3f292c52293f51d3d3af64878805026a0ef26b6ca6b1b1228fc52c8edd1b61243e276875e8faf0184a7594c3025e2c74401890f0fae0d746e18c311ada07041834d6d9ada28fa6e1c35d10062c74b8087ed060e0c240db80d522c535b65358f5b1b62270c52c8d6d152e28cc2a182e110e135b61ae8a6b1bba32ce6548d5c8faf243c03087ff10062c7430994eb025e1f5c0e086a30ce2507c183830d086600743f4902b0bce49946c2851509491f5e4878061100653aca61812f0fae32cc51f8a6b1eb6299452c8a611b62270c6728d6f14be298c8a6890797fa10f42cc85a914ad1f5e40186150bd21f5c6b68a3f1eb629944838a589adb0d441848cd90115241e52d8db1138e25344e18ce51262150c3188f7122121614293890719a2289a483c9df139e561435547d7963a09a455d8aa115222b1452a89e9159a3d8456997090e361f5c51e9701120d1f5e3eb86331901243e48780610ffe2c742f494c3025e55e46b64d798b521674a4885989adb28fc5068a5905b6316c0de86a308164642487c90f0bd2530ca75812f25063e141ab87ed0b6a50d46bc8f5b11ca35b46e194130a863af44848a4aa827242454b4ebd85b63af460484192825239652782db11c935e65488d7915a54a0ea6194692986018452f890f163a09a42f494eb025e07dc1aa87ed250616a45358f5b2b7b299452c952594c6561c52b528394be29645358a65141a274c5318a5b0c625b6c530490f80c22c743ff861329d6530c0979283121e51a41af81bd0d4619c40ed8432921f51a41af8c3114d628fc7ad946906be36246d889c3138221c47aa95250036243c6b655259eb636c44e08f5520e22a1c5408a89150a18c4b655283a98601843ff8b1d0bd253ac09792832a4a55e6abc81bd28d155e63518671189e16a42ce859908b2506a941c0610c2617a4a6194eb2a4a4a0c2ce85992cfa4f32941d4c329d6549452f957914c9243e2a1890f152d35e655d8aa1158a3d846bc8a7e9adb2a1c54892831ad9566655a8a1d13c629e47568a0099ff33fc55d55798b5229ac7ad95791486293452095878e36462aabcd4eb1eb629946d889c3138233944328a6117fa10f4a5385e70952459c53155259b1228fc52c956f14b6150c48f886f13822484a24856313d201b451154eb90460182a61c81d00c152f653594bb9eb628fc6d889c311b23b0451354a996761aba964ca3f14d63964513946f03e733a47604061a59207cc03087e9279901860f980610b5216742cc84590cde506eb77913c92c3007c3bc8a631cb21dec87789c3144e25844f852c9a83607cc09787ed0b5a4b22a0dc0610b822964a0d866f14d2298453585ff2bba26dc4d789b912de2e0c4a68f3b1dd2298c31b877b141a28fc5c1880d190e0f3c2a38aef288b244c7b6824918e9506e53481f300c2208452c8e2f283650bea1b8a60a83719bc03054199a46391aa02c1bf2b5d32562a78c94a5c31dc4b5951df9a4a2ffc6344b8f971e278274fca4d171f18c475f48e791ae1ea2190ca6114b2296c51389d314ae0c844f84779837e0d6c339823b046e0b340fa41f394d229843bc88e700c219bc0f98a4514aa18c4a928b6b297507ce097806111ce07cc337877923be0d443f685b914b2296c2ff86710ce62e3c97087f71d3e003a970c5ff136a50144928e47197e4d3c09a805f25c200c28efca590bfe19bc33886732832506c3fb800f06ba3a7e1cd897580ee0c223bcc8e700c204bc3bc8821285e0d443f685b90cde477c5c7946d29260c240e089748ef328fc52c88e710421de40628a5b0bfe299452b8a27172214bc170863312c625244da866b0fe63ee47d281790e663a7a3bcc12f285e239c2dc8b8b104229645328a5b13a6295c51389f10a8614bc3bc543794ca298c8c68a56a85f28fc4738061104219bca768ffb2955239e51f812f03e6239ca11c5b506ba1fb2473c1f311ce0d4496448e791ce2964a0dc9d314b6150c5138a6b0c623202a0cc9af280a2e0c1709525147950164da89af170654947b08870a1030d740ed48e7947e208403088e7280a296433794ed295626dc4b795e9141a0b6c840540586a2076c96448e7904201840978a5911ce24fc933931f22a619bc6c48a6514c6296c38e8256a63f129425390430a3a4c76a1d881a91cf01844108a590b6a1fa447392c9975a2e3e5c785e0a3bf00ecb78881b1377059c8ef48e7a9da239c1e3881b1376274c96490e12dbd4b26a5589b5136e24944b78a0d2bd231a452d49bb8cde5bc2473c8e71b1253b41c080ef2591239e47389bb25d717fcaee52c98bc217a4aee89b5124a283452d92ab98d2274a943c35f03b5477e2f085e709d6355e33884ce92530f0424e84050a2a)) (q (ReplayFast.packedGroup 6 0x13ac71486cd0c460e5c0a092a92c1e133c0068262ac1f132c12f800eabd35ac454a5541aa82297a752c2e11d4910ee21d8a669e8b06fc3398dd3847608dc15581f499674dcc1978fd90cf649022cac9250ac510ee5308a3f087629642ca8a5b1e8a57a403086571b32283445980910a8618942c48931138632a6ae68a6a971f27c4a398a268b2b2e3c21d8a591e8a57a42ca4b8f887629647a295e9141a2e3c1ad80610cae374c0df867303ea08cc88a8306971f10ec0308a591e8a57a4506960f0c4a2e3c6549579196629aa5c7cad3171e5732b07cf45105657a640e80610c9a192c7a286252bd2583c54f8a21007e2b442a183e526e6389445981cb012216244998b391626586c565560f80c218947a295e914b60184326864b0c4a583c506561b8cde5572b07c3510a8617fc01f83e5116602442c4892f28332e345db9419123d58161aa95ed9032498401f55e994d257a4af68a5aac03342c67655ed8a8657b41708a372c362e4451455eda8063602af4ca0d14b657641ae81db2c015766513854322e332044e94f4580c2208441186571b32189450695d9116605b401f85130a3e29a44598e2506a2296c2a1917114ae111c7a251718a86024437387ed0b6a1624609892f031e2edc0f88c91041a45c2aecc62514b6150c53595c19cae270cac78870ab4b4dccaae44b5a2ce320c25a539d86a64e7221dc43b14cd55f62398a7caa8b040c0a2443b94c210ec51f54eb903a294a21dd54514b253ac21d55798b6a006c3768e750cb605b40b18de6887729ac5328771087555b63b49586a9d753acaa6c81d14d15516a75952b904629a2a8bcf812db1544e279853ca9d728fc52c8a5b0a8630da2a6c54d0892360294ac4a5252a129aa61c06f0c02158aa52ce9720aa2c5c786949180de158a82ac73120a93a362a28e8c90b31e0c42c545d803655f2a24c80728914dde05c9376a64300249904eb980123ae2970c60f25c14b5e0b792d6a84719eca8953c786b24f1a8dec7b32379451e6429146a7cb0c74050809f27c924ae286892aa6af0cec9ab47258f021c9202acf6d00a90f2617083c8a6c351b49b05413aa5615c2387c70f00614aa608692a89b3716d46cd5321a64204527bdc44b1ef54ece3079516a69300e4ab652e1aa9a445a96bc039276532be0178caea58b15bcb02528b8bd64a2a941c64725ad48b616d922c9ebb07b47ae520d8c2248328eac34f2d750fee01583faa37b1a94b845191ac4a2cb25a3cb472365451e14793489faf15149d74347868e3f5a88bc60f0ae1423e17594009d3f146ca2e4de389ae423a6e1c401222d3216147914698c32c5c42b8aef03a620c261bc2db0bfe3e2c69249cf8a86319c331866b0c6605e2484c8571e9220c43199544920f3b0c20f48e5a40e077c1f2937483a71dd40e986aa89731dcc57743fd91360ff42c2862f097111de3bf82f583ae1aaa116c6311ba908ae7c595dc83ff5c2c5334061947e0184a61822d025e53ac115866f11ca24244e79725163a30dc6f1956f14b25c942f48a6114be1dc46d889c7129a27146a089c319ca359c6b782690b82241c5fe84190a5e2d5c676844508ee1ef431b81ff05e930dea758a64939f5574b809714921316a42ce87ed196a454c93283c1094d08ae51f8a61121253ac030822d025e530c472822b1bc629943378a5f18b629641aa8a570cf6273c1e38be3937e481c00749cf941a03263b8918b0e5e1cc440689c3138235bc0648b56921353ac030822d025e530c472822b1bc629943378a5f2e4a316c2f48b1d03ee09a45308d890ee236c44e18d6f124a33944388bfb14b2295c20c8b570d0a060c3978c8520dd08ae2d4859d0fda32d4932866f07823c9c9a280d706c2408c11582250bc22c7440187ff0e2a0a42472ca6129d6018411694c31bc6273c532812f0cde23944848c3718c2370caae8be32d79318653289090ee236c44e18d6719ca295c9708c6114be10646778f24986f53aca618de3139e29944728e9f232124265218a45148230dc52448e591ca242453048e591ca28724e7c12f139e508c4e78de3298653ac5328e9f147e4646ab78cb328922a1c54b94111466270c2a189312b493a7e030822d0cde0d44aae97010bc2177c81584c5208e0c22659ca5914b61dc46d889c31262274c6b68a26939f378ca758a6114ca28fc3b88a59141a10ee52d86312dad08b6a61812f045a10ec61887d786be0d74a34443b845a1f5c03094eb298604bc4e783570fda16d45358f5b08763a7c6598f6795622a1c55f8abd2b0e29d274fc6731d3e3d560df91631abb02a489e4cb394ca296c9629494939f298411689cf06ba32cc0ed8cb3025e0184a6194eb045a273c535835d0fae3a7c0df8d5c9d3f177ca5286a30eae456a659c12f00c253aca61822d139e29ac3eb8cb3125316d42ef926512512e3e7aa89c0939f530c6c48a6b1d3e296ca6194eb14d63d6c6d889c31b12258e4b18a58845b1f5c4e78b8f0bc2177c1168e718b3a39c42d04b8f939e1f5c03094eb025e2e3c7b3843b887628fa875c43d21d53d9e1a887ed0bc2177c815926506160c240df8699208e5afc8a8443b94b6378c52c854308763d9c5064de3a98629aa5c7d4eb29862e3c6f18a54971f296ca6194eb2ade29aca2489c3126229642a18a2705c235b45c789de9c43200471090469adb) (ReplayFast.packedGroup 6 0x884425816f01e60e6c6ad805f268d0886086897b12ba179a053c8931cc61f6421d968721a60434053865704ba179c26292b8814f1f6421d8893084e398c411947721a604341ad86e90cf6029c3c783f1007e52d4065965d072617a46268c850a6a189472f839b0fa62964110830b00be4542110c3050442017425080910a863c8c49794190e1f2b0c8318ab8814f1f6421d8893084e398c411947721a604341ad86e90fda5a1c01d80a70e1e42642dc941f1ba6457c02f853909260e6c3a192a92ac551de33d87d90876003ca3b83db2b4951dea3b878f06b619ec01f94b50992535ca0f830b190a559438b83891165535ea3b803f021a13242f385130f1e1ba41ad867b29ae4694184870d2aca1f4c1068b60a9af51dc01f810d0992179c28994b50f1e1ba464295110fa60e241068e24a8ef0f7405988b2a68f4aa48c74c298a8630a2954c5e914b2454665f8925136a535a387c10d0076029c84c8305234a212c3875099821a017473092a8814f01dc053805c9cc7109c3ec843b1cc620743b29694a02f5a6c01f4e638fb210ec449867b0cfa10b44154e3191de071414591a4885b0ecc21696cd001d2576262915c8e1f04349a3965d0bce0e242629688885b2c7490787490e1d109e213882108591d3e3268c9a885b109c3ec843b11262cbc33790990ce219cc718842d0dc2257489e9017227a19cc185830700be01dc1cd83af0e9e1b2c312945f2a02150c2ff8cbf1242249c4968d4119a2398a718ce3114b110b633986710fb210ec4498b2f227a51dc216901786ba405c01786cd231e2cb428b84ce885b19cc33887d908760c2c183915f0fda01dc1d785b90d9610b472f86a309e64542a3bc10d283e0d6c1d786cb0c96193440c803f07320aa415882329c6319cc84c87d90876224c213866f165e44f40e087d908760434365869f0c4a19341cd830500ba02440608f23210224bc4998bb7167253c471887f68e9f1d3c652926995a229f491d8acaa1331f6421d8893084e19bc1a883df247222cc3388673227a55940868caf21320e624aeca87151625745474f55a476295a3a7cca51585109e3ec843b11262cbc33792691eaa109c3a78673227a043480b903f0ea2070436683af257a547ca5a50178d960434730869f0606017256cd15d0062041434f474f884e224c33792690db61f6421d86730e9e00bc33887ed0b7256b42168539037e454472f86cb001d1d3e8ae915f06120704815869e884f296493487d90876224c80b874f0db60d74339866f1eaa2cbc2a19477158a2b6451e85ff2832257c21386a3037e4204503959514fd51de449866f210251dc5305669a8322702a3bc63114c651dc52b442789d2109a7aac6db0fb210ec1a886730fda19c47aa85b92b5a06fc0e08699003a458c87f913d0d3e1b2c8ae8e5f0a721282ad6d15f252b1d3c2168d8c9eab0d4433986711eaa19ccb729492884f109c27a9610a4d3224c3ec843b165e20aa80bc35d1e2745748af8309038202040184b2f876620743378f13165e1ffc3098615163a59a4af0915f021a46943f38bcd04a254543514b2f8766483c5df87570eb2041495c8bcd2072096c59783f09e2719bc1d983510ce60c1cb348bbf020a40e2449ca5b1126298248cc2dd1d65224e48c88931e2620843378a651ed71da45314f1394d61dec634c66f14c52606331850313021e2a449ca591232224c4da89c318d229a42ff8ca714d619bc53188211a5e2992638d0b91ed531a640e8ca714d52f1e81f82629127296448c892511b224c46728892939f33ec5134893941a150c34094a5112629ac3188f7118be161452b843d139e27c47c18bc713a6492c51382d9067202840e8809f06360f4c8244bc798d22f1c04a8f12939f295c3708091139e274cb5e85b51046405c20595ac939f024404d8a2718e2330a449d4a5141a207453495ad0bfe31a47c089d32d7e27c44108f8314ca20c444988f7139e111c23986af0c5e49a24e7cf81294a150ca618681252a241c296898d129a273ab5fd2871ea55af61af801b0b6a379c80b84a524be10b401d853ca94b112435452958d023acc7c188ed13e6492c4f650f186aa31c491c4f138bfa3aca67dc2d910e124665068a5f14b224648788a6114b629ac53295b10c624a544f88cfb0c62150c6a68449089635bc492893119ca415478994a529863dc4b328f8310b62bbc04e8838a52b296c530891914ca29648788a6b2b6218c42a18d4d0892112c94a8cfaad771804b59c1770cc94a564988ce51ee22fec0488b3d0396330c51349298dda006c2da929512515ac62238d3cad47254c5c694a4a1e320748788a0cad370f8cb375695a89659bcb3ec03f217338d408690b8acdf042c35c80390c9a594c64d565b8b6a48663769218aca7132ca6e47658c964384264879f15f2179c366876525130e3c38b50f194d2297c52d8a590a8624649448a6505be1cb49f689b51ade2494a6196d89f170b647c54919904628345348a5b104229ac52c8a5f0f661f6421d836b14c217fc48c8fed17ee3e3c0ab90f11291496e197925b066924662a185ff1ef63fb45fb8ca7054e2464612563b865e0cd41aa81f092332fdc3188bef0a863dec16c887110de0f4c4a48951123137763738ddc9cab2a447b08ad9147a39542ff82d9250158964108a6aac1f00e408585e10bce)))) (q (q (q (ReplayFast.packedGroup 6 0x18432486452a22164ca349525aa4a2d82a88d4b705ae51a41a8840d0de61fb2206c351081a1fb2a80d1d501620d5c75c9432a96f029ca5b85a929ed52de1aa94b7014e0b5c03086490c8a54042d68593003e54443719476aac72e6ca92cbf11165544601f81e324ae0ccaa80c355296e37eca3b54f786aa371aa5bc2d70cde52dcaae9468a96f029c16b80610c9219141aa94b729e3164cb4b8330a96f029c16b80610c4a29ac5328a610ee2202c4e18ce50d5210f433d947a85af0b5c415528d814e560cb924f6ba0462cbe2f3928d0bc10b5e7b58b2f014e336416b85a928ef51dc88fd11f152151de7ad9441ab7a297a9abd35714550b5e7b580a728ee0b5ca2086250c9202ec2cf843d14d63ba44e18ce514c22ff453254418b3a42b481180bb0bce178401d928c85af51dc5978f6b0c3e029ca2082d72c560f6c739859714d62964053962b0c4a0074a1294b70fce4962739ce7329af065c19a52598946100c92c54b787b657fc19642d78b32101c0078197033252dc22c938b2cd60e4414382d6a96f167437990630fda200c1938390a883029c5978f6b06aa1fb437692612c56166421e8407001e481c1e39441150e2a44a5b8a88a4c30f6c93054b7a96e32b2a3bca591ed62cbc05394772012297ca2094d714d6189480491b4a9af166422a800f29e2535c1d98e3ca9e30d74a6bca6b1e13289c5308a0d13e23c245315357a6ae28d2a3bcf6b165e029c1af8c310dda510688f94259eb64d1a9f9c80509f64cb29abca31146628dcab68a28a68f2994a928a5e9e233c4450e5293946228d438d8a36a23f2b1455d8ad314fe55b45664b2fa23e19cc3388b2f1ed6029c2d685a9001e4a4c3098615163a313c9968bbf234a1f9413f86a2a5270434596918f0c8a164c267805d005a023a934c1bd0d45447e3398671165e3dac053800f021a4a4c31286450c9200fc88f92692553043480480b707b601741c9813f011d447e0538f6b0ce219cc007810d25261914324803f0c4a2cbc3718dfb066e0d541af9347231e447c9545347963a200c12891a4a553463c6c286a3033629ac77489c325524ae651382d914194aa646687cea52716642ce96ef0a2a179a935cced2be229d2934ca6b236b289c8bfca6113e25094531515189824cb2856c5990b3a101484cd0230bcd418e2cc917b0bbd3dae7e08f6a855f0abc11c5061851e0f127b5c0a71ed629a2804cf8506ae3b6c322938a9ed738d40868e63178a0e5ca20897a9cc7200c99684c5231d38b61aa867b0cfa003c4df810d016e0f745e28ddf97e20cc269dc5ad1f0a02c432291ad0b3d34be7e98c66994b0b642a18cd1125e2fa49ab48939c9a2112426d0091ba9109e2ef85e7020a188a053c0a714b50c860df941e84af2494438856105ca0b8c85640a794b20c844108ca5084e224c1908823014e29845348543109a0d7452f85ff2c2a095c3f989b5135e35bc4928b8321c63a5c65f8413008e34bc50389e900d6440a697c22d14c53296190882114b2224c1908823014e0d6c213884d909a329453485ff0fe626d46b78925197e017c8da830a994b2134591d61514d121362a18abb15724bcc2ff9669194d0c8652c8a65164621340538321103a298453495eb14c634bc4da8ce5171d2c8e3ec843b11260c841a89239032e224c3ec843b06420f7c459809106a248e40e5884d014e109c40e945b132607c402f82b905624d7481a862507362c8cb338ad096472c8caf185430b122c8c4999675210924a66528ab8909b224c52c884d12525082601c3df240d21362a1889306b6029c21387d908760c8440e945b109a24a4a0f8309033606ec56c869f005a042c9f0902b02f6379c4248c0320c24a4a601c30900be300c2b18921124e2d645958bd329e1300e60196729093212455a49299126029c2138321103a516c1cd8a5f2bd62994530835b12521bb47b58a690ffa26d44db8d6f19ca35045e986ab24d61eea494d17f24d121363ec843b07be4dcc426826304fe53da426c7d908760d6c91c81cb07be22cc40e945b07324f8c66c957121fe192cb38935d24ce17a43b38929252621248c58a751bbe29f2424cab1157229cc8c68ab2864320ac19087d90876224c1d9884d109229aa426c0090c2a2c740db95e09093109c19088930fb210ec1d980a714be002490787191b5a57840cd819122d20f1c426884886430c84415470f860a0e5a190c0a7084e1f6421d88930766336433f84071c5a1c3c08581052bc223bc0e29169005e0a341e3920f0bd2296469d83f1007a14f4190899300be32fc4908b8316b221245628ad3159a28f4a398a06909318c4424432186ba454c3f487e7094a0c8269dc427014e38b43ec843b112633641d9870f020a57844779169078e29640e2828d241e17a40cd835122c657ec048805f1646503465f8921124e2cac7318abb1a762b32731cb832d0138b605384270cfe1f6421d889307660d6ca0f8309033606ec58e869f241e598481587190c4a195cabc8e2d14d645a47ad83c710222f3c4e1895112621a1ca6d48499eb62042387c69f072e00bc01588ef27e5029e731867d1042224c3ec843b21a6088432b8e630fb210ec44984271046029caae90d320c61e3c1108625021a0fc401f94b5207e0e4c28985e9190a0b441cd87d314b21b9c3f3870f1326017c4248cbea0c7) (ReplayFast.packedGroup 6 0x2f8216bc0c908de1b9c05385a910461fb43bc82d722a60d74213925908b211541108e5919b229a433f86250c9200fc0c98a050736457429c8f2708163c1c56695f915752816af0810516b5088633e800f021a088432492ed007e01741818b5a884f0d742d4866f0ce619c472c800f0c8a1924086803f16b64574180929485af1de423780c9014e16a437387ed10460b5c1b08a0518f629a453584270c4a364a213c5a90dce1fb441192630b3a166406b845908aa3c9c29c84cf084d31ee41185a915b21914324913d021a02ac01f805d00ea1d745ad8e290872463c6c28d8c96b73b9c1cb4ad9a0de1672502c0a708de16a406486e70fda1de416b8361104619bc33e8a050c4a1914324867b001e0434055859f00ba10f402f8ad9158a281c5118a3d157606a45ad4ad998f629a2502cd9d0b391de6053846f0b52032437387ed10460d449a28a050ef2496466c845908aa003c9c58199072239cc71485970bbe498c26784e71e4d1de633886730ef12816053867d0cf61de656c8d7888df29ac06488230ef2029c16b846f0e1e29a4aa1895d0c4a46d24aec673251a44f23bcc0a708de0324411866f0cfa19ec8f286450c9229a452c8a5714be003c01f91850f1e097438c91a512ba1c5a387d00906a23ae49188193001e19c4afd88ef20561c3a237ca6b08de28146e58a5905ae298451389f114c632f4a2687789b9711bc064882314b2029c5348a5714c617fc9788a5f0ce219cc0078ad9021a02dc73885e6940b11bc16b80a70b5a40245308a2713e2298c506877b05b20ce40e88cef22fe259c31288df1bfa1672237c2d7019211bc52c866f1046281465eca2714ae274c4f88a5f141a0b647564a05814e19ec33e8a0515b31924322803f2552003a502c0a70cf619f465e971492af2a3c4f3962714422ae45028a7d0faa2e5a237c0c91046029c33782d706d640242378a590bfe298452b89f114be28340d4895688df2a3c55c8a7d0832507216bca6b15b20b5c05380c90dd211bc2d4813d29ee208c72c862514d2364e52c85ff14c2297cb1e8a6295b3029c06486e908de16a45c5813d1c5a19f44118a6915b218943228649162231eea9c810d007e0f1c1598397101e0e6c4e08bb727d61fda588c00f0176372a56cd0ad001e2cb471490ad18f511be53580c90dd2208c16b80a708de2c445c5835b027a4b4c66c8d93037606cc56c867f005a1024203808b06120e6c53494250c4a3c1ea3e8f07135d51f63fb87f5210a1c8c79e5425a94e179a969c01f0cfa19ec6e991e50c8a19242c9800f007e043402e825d0e1d479633d867d0442003a588c46f05ae2c44064518394c6324c52f4b1194c2296405386e9027a208c53485ff1622270c4928a5f22ea2832588ca2714ae297c5068e0f230645d45888739124a203c60796551f5143be0e48dd2a13342641aa8cc30b4239c419781df0bce0f745f8810d28f942661aa92612c5511be05380c91c5a0b5c41191e485af29ac05380c90dd204f441182d708de11b42d48bd90cde39643128ee90d02271c4a689c1176e270c4928a5914d2274c5318a0d0bfe1fcc3fb96bb18ce01b41d387290a8e159c7b5c02911fa107a72cc5990b3a42b422c8f6a88df11bc53047798cde3962358c5990b3a45ec84c446f8192208c05382d70cde1ba409e801f0ef239644e189c7124a33944a686b12e4a1894af3962308dd1ac6b1185e908de18dc31a8a59144e274c5068c6726261aaa237c6650cc629645138a5713a628342928c6702ea01b4989856708de1ac272ccec70c4a03244118e59078e40eeb2e913c9cb343bc531440d8f8e08e216bc35524c219c4339800f021a02dc4df805d07ba4e2ca5a86452075032653580c9081a5094969801d014e0b5c03086490c8a189472d9469138627144e38d6f1a8225345328a610ee2393451f8e5914be47b46a3843d2906295c2d4859f28ee02ec47480090fce264aa41cf190a5e32346768b572b420a5c30081f9106d5096535942514c951de25284a309de14f2a12ca6105ae103406480610c4a396c4e1936d99ca19bc6f652d394d6029c2d680c9081a0b5c030862514ca396c4e18ce514c237b433e92d29c9b520c72691eca5a74db45fe511f86ba30c2837c0ab2279032620682d700c2189405380c90b521bb45328a6b1cb6270c46c8ce520de0cdc3f6506f94c22ff421e859f0122394e5138ec1147d2116376813d86be30c2064c82b081a0b5c0308625027a21140649476908b19bc42249ad8dc60d6c7a2484583ee29945358a591ca6271c4a689c51a823d6c53089d32d76298c52b852f0a56323442295a1052e20da064c2d70cde01840fb840d0c4a03245358a5914c22994175877114be28fc513906f14ad04f616b80610a7e103431280a70b5a0d7c6188dfb027a447c7ad9425150a2a2c5448a430e365bca09ec1f701920bac33e92d315222b4c53f8abb027a25246b3936d1a7904f62978ced0cd217a40b989ad15fa2004040813c935b02344d652d3947e29645308a65144e295cad88a5f20df395c72c84190a5e4b4c68e89c303aa1cc47528d6f20de1a229b6c43d0b3e367605590d2819329ac51f8a5914c2299452b8a5f141a3964064440d85ae029ca5b95110b523674a3483512462103475c95fb03264db26cec5a901620d5c6188d9d2a015446a5b80a705ae)) (q (ReplayFast.packedGroup 6 0x11742d492590b3e1fb406b801c811f0184838808f0d6e408416b88930c8a4fec961489380c2023c81082d720e2195ca5a80610cea1b543369021021a19e48388657178e0f1c2f486d717450b5e030808f2042043433a867920e21eb432b8b5b0736018436a866d0cea41c431282d70766018436a866d20421ad436b86750fca167c0558c4d1522224c5114c4d9e52510241ecb1d1c511eb61f88bc685af516ca05408f80c219b433a86790cee41c431287ad087a146c007803f0cb6043422e85970b222d6c02e87ed0736017c181813f066e023c16b835f14b229ac71d89c3268e3de47958d6f119a359c17c952923691eb6030866d0cea19e433b90710f5a00f432285130a3e003c362810d296a2f1c2f48c4d07e2079c718882b100620f23d6d4f117e21eb436254f1a9e200fc362800f2a030ac460554f1ac520ad4a5bcc0b001d522601c8bc69a2f345c4055483976e51f63f98a68a36b46d45445467953650c42c2540b94d2502c3fa4bc7978e0e62a05c9b5135e35bc5c18e3b15222b4c5668abb229a29fa976ca17152a28c43d489dc972f2e5c50e521394be484c52b4b97951650c455a89e314022e5c53c522ba4562a2a937d4650fed3cce8d18f329e573cac55d507180c241c441186790cea40840868b2d0f86179c366803d097a4bb23e1c10d0f862cb2713c02d1c4d395672a8a22a0e30184937803d0cee19e433a800f021a2cb42f384eb20e24bc636692ed8c46098c0a191a4a0e349bc03086790cee003c08685e70a2a1464932866d165a313427585e90cea00f401d92ed078e2c7499691a504fe0fc48ce883d0dae1b545d1c6b70fce4b5419880a914d62e8c52c93471ef201b44e9483d878e1b14195832503ce017418392df14b2017c41e8ba394b241c452c85631242249c5c18b2b25e22e8c7bc8f2b16ae10640d486852816513638d8a0097472e8c4904d2d84aa0e5a3e1c7c31a5949be937882aa84b121c11a526fa4de01823d6c2bb0f592d9e3808b6710194f2e8108060925324a454a51b5958e46d4559531b88b64b7a978ca6f14f232ac53b52ed80c219dc33c800f021a5974596903f16394b4e52f8a6325931c6c5324f339e6629da954c03d00762c0c2ef529585b2289a946ca1705b228c2937c67524de184c6969020a4df0184930cb2d204148ae3b58a889997296452d8a6b141a289c4e98631199547963f68487047147561aa8db4a36b34f453b518b8cda01828c2c519104f209c2f350f1a07600fa856d31b14e9426687f832ea0770d5493050098a2a12727cad66b07220e6414395349e8b41841c84f0985064692783c4c109f53b9e46c87a914193ab64e18e739262350a738cf0914bd38b64e18dfd9262378652c8d4394b6350c5134ddfa22a08ea6e5ca9514e62ac4518959513f536766f0880e9a770cd467fd0ff073120f641e8aba99e30b4413e8287072131ee14681c8984f026c4e94965850641841cb495d965a096c1288f9490932a3cabe8ac28ecb57a454b442785b248aa064d54114c1029e01c803b2ca5018605380c90c8e018421385a92a0a10f422c8455103a20844b0803f07c242e46e2965d0ece003c33988d328b60e6c52f8a610d52257c5db8a690ffa52b4842470f8fda035c25344278192208405380c90c8e018440e842712ba1d94424945b14b22984387918514ad1c3e5688a7d2ada2b2a213c0a70192191c030881d12c21c3cb92895d007e0f8485c8dc528b621243b382b51ece449c31184eb284a10f4354895f19ca261c5bf94ad084e2a3a4b0c03b166a0f8cb3796f08e1f029c064864700c220744ae935d0ece25843878965184e1d94ade8848984f191c9ae9255235a48e43f4950492cb00ecb074961814e032432380611a76007c9ae8767103a0f7cb2e895d06aa4264716920724c202e401f945b1ece59c4a4486cd0fca0b4c11d819b12c221264248a8492c31a1c61390f092bb029c064864700c219cc4b0866f014e03243238061103a5c94366896504c644f44ae8e292349259640e864707c240ea4b0c673103a191c1ef965d2cb1224e51e82d919fd1de6543889315111d8627c876088df0cec678442795722b448c58a7c85af02c41ab8ddf1db5055616681e30471032616b80610c4a0324053846f10461de40aa89650db619bc88f8a6118f60cdc4b085a9259202442cf843d14d6396c4e18ce5084d364e6748e5a98f738bc4b0ca3f14d61b6c4b0496598f61b9c0108a6b14ae29844b285ad06ba396c4e3894d138624945348a590bfe297c332841902e64f2c2b34c7ba23e2984535896594b229a451f8a2713a627c419f896482ab1de4064846f1046029c16b80610c4a1ba45c58a0506b616a400f8f4514d6396c0aa8ff11381055652c801f1e8a396c52b89c31ade19f46e9819b18f6298472d89c1176e07dc2ff8a3f14be1fdc1cd815498f72d5c55c4779819211bc41180a705ae018432486450c4a0d443bc8c7b1b263674918819b2a4a164c3f686e71b963ba4a334dcb938627046b78bb71ee649bc52b4d9d8b5a47526c9c3510db619cc3f6859322c531ee05380c905ae018432286492c361de63748b8b0b26558a237c2d700c21894064846f10461de2502c6e902791de65358a691cb627045db8d0e88df029c16b8061019251a432486450dd20d54a7887ec884f289c4f88a6303a2) (ReplayFast.packedGroup 6 0x31dc3f682af0cfa574c0fe42afaa6615a48d941fd87b2208440e8ad915d631dc00f88e51e6200bc2a0867b08d2262c9d282af03fa003a63bc6f3128204ba575c81d07b22b6441085b306ae1fb4379812f0c96193440c8815131e00fcb0981e328164c1a56cc3df18e125869e98d7a9283192c32695ec8ffb0f641a88cd90ffa065c00784091282078c2018bbb25ea5bdc63b85de928307c415c90d922c6390c40d47fd86a22d84814832c87b320745348941104220741ec857d0c8e16948168961087a3eec5758e59256e2b6422a89a323ee00fca2d800f07c2096c6e283910ece0e6c71384cf0bbe17a43fe89b519ca1aa47f34aeb92820f64323881d104225847dd85a50d62418c8fb85e9227a2baa7ddd0b90cfa31e401f4aeba8b629845328a5714c614bc3b4884287b3250441083d91f7616bc370842f1b6e192c89e810d0bce4994804474f90424fea1ecc941104220747dd8a6514b61d3c52f872d14c2289c2d7836b14c633643b4908d141a0f6416c8aeb13e248649d0840b084657e44aa8d832062003c1d486030892153c0c08b0ea11b1cb42d79541171e3fbc4af50119ade2f4a7f7c953176e40442f48d749f772504410881d27f61d3e33e874e98f3192c26485e7178719eca84474f8cf61d3a4ddc17b02724c023a7d0b90e9e003c01f810d17852506410881d128204bc4dd85b313461fb41af8a0d14d23eec5a98cf901a64c142178c789f7726ec4a0812f0b661fb41af8821103a268c5068a6918f23eec33793fa98f349fc5328a2714be5bd44f849bb928204bc410881d137616945a98cf9204632d472c85e10bd219bc53492650b4a1fb419b8a6514be1cb44aa840b0aee129c02f91532a6926ee40e8a69128204bc41089bb0b5e1fb419b8fbb18f2297caa08a65147e1cb45068fb523ea48b27ddc5af128204bc4108fef085e36dc3068577007650ec337913d28da3b2c40d4fb7ade2336493c951927413b9e9f793072da531e62d78941025e208400e908d263e49942ef860d0a7a50ec87049bb928204bc410801f14ca28fc5138a5705c214bc63c8a5f191226b44dd94ed10361d9c45a871d18d131e64108a6514c2295c51f8a2705c2296c4e9801f12821cb46448fb718f218cc31787670eea218c40d8fbb078e495c77389b4937750eca46866f13755236a1d83e917e2352c15687e9046a06f49f7930729190abe40d812f055e438428c954399b249e2157c03f24aa0aba92bc12f06b6352c01c816726ea4fbcb8781f49a9750ec1f48bf124ad2506410881d0c4a191c32589410b66268c5348a65147e289c5068401243227c419c89ab1a96297a200ca3f14ae14bc75885e90ae215d4b09840100f238cc962540b84a60b2415e4d4b8dc236da572c0790aed268e2d9916f010a0d74b5c85b306ba2b9404687ec9283191c3128821103a352c3378a6114ca28fc4e98a5b14d2289c52f82e10e5a3edc52b85af128227c4aa094ed141a3ed40ac89a323eb26d402f8d6f220747d42bb49419902153c170854d0136074419f9215063e1fcc7dc88d70c06254c881487b90f6250290ac9b5176e24c490a8e6e9a97192c3238625104220746a595630dc6502c6dbc5af1fde10bc306916b0a7a12726a5c81d10421894323864b2a863624326945b211a07dc6a585af0dda1fb419b8a6114ca28fc4e98a6314d2297c506803f29da1da44d18293116a36dc57580690a5a20daaa1d5432ac6550400f89acaac70074ab1940aaaf3298cab6c76914c1558e2d786e11fde45b4306853caa87516c8468f552a8316bc5ec508d94c2299451f89d314c6296c4f88a2705c2026c19f8b8f03a24232a9aca3f245a2832a88cf650d2a1c5aa82c67b2a0335ec0074f5594ca3d545314c8994c2274c52d8a5713e23224513545f8d2a02327fdd1310729352e31286471a96517c7fd8fb4a9e356ac2bc540ba8be4fee5328a630e3a3d565308f5514b53ede2238c791cde1dd43b9892f12622edc4a48fa51f6d4dbe3ad808c9787192c5e14c89888e074419f809b211a32228f2d36f13253de626592789e57298c7948b669c53179c2ef81372e2124a6030808f125219341f18dd90cf230a608583e3291124a60478821011e018449483df2796002c0868e290726192c01f881d26ce42e41a882d69253023c0308f2b0c4a191c3258c290dae1b2433c8f790016043401f8e3116b642e41cd881d0fce0b5c185805f00ee2964a2d892914d247945314f33a8b6297c7998b2b136e324a799d14d1e6627cc0d48a0e9853023c795864b0c8e189403086791ef2002c086803f16b61e941f090b90736302c40e82b105ae1b14336843d08ca4bc46148a58a5e30d744b94c29a8b60434060805d00be24a461491e514d130a654c9085185147966458e739ce626d2838c35b23c93de697c80609eaf5ad40bd4f2b80c24084714c061011e3134004810d165a00fc2f384c9097a20749784c4d87c24afa449cd7314ad023e03090710cf219d4047810b02de5222047c893011e208c03086cf0cea19e433b9071189a1914810803f07b63d5a626c65b0cae003c28d85130a3e0434a5a86c5178e1b340f382d1216e2e8e64287d29127023c41180610d9e19d433c867720e2408408687ad007a1e5c32b8b5b05ae224c3628bf12a01224e2cb859100ba0c0c3f642d79c4e38a4b3b40d78cda))) (q (q (ReplayFast.packedGroup 6 0x1e8c22d930d26ba19dc0f794cb001e486410c810d0182128c2b7805c88af1f0ca6285710c1a003c29e845709392b6613381fd0cf2088c2d7881925f20434b1793d30ae1088e0fe82230c8e2d4c816846308c22b6433a8c9b996a133c597802d24e52b660fe8647205a1184231867904ce1d3e3e1800e844707f433a822284cf19d40fe422383fa19b411182670e9e3d9456c474f8e9e099e41081fd19f215dc13382af80f24082133ccf90aee0abc13381fd1936430478093a11f22002c5974f0180fe408264dccf90ae217a488b86252061239e0f286c4855f20841118cf9222e15c42f488e713460d7c5348a65055e297a473cc9b19f215dc88b945b0446099c0fe8f0106b64e84b2e83c714d2296c5138a5f14c6274c5068fef11cd3c0633c836100fe4be267cc7e90445326e11187e91f6d2ec64cd83af04fe0e5a111c1fd0cda088c0fe882104ce3d9467c85b30ad215b41018bb10bbe192ca438821193619e4312881d0fca2054a2d86c50396264c7804bb1844620845d88cf98fda20749b74bb183fa19e47b28569231e4be2111c1fd0cda2ec40fe882104ce33e400f8fbb2182088c36b90af211a00e49ba86bf0afd40a66a0890b993e295a2bfc81b02ce19dc597422390423eec5d8857f2d5e206c40e876728b629945348a5f14ae088c531457f976220841338cf90bd2183ca2d8a65205228fc52d8a69144e295c4e989f122520b842978013250226d42bf890aa11b07f4133908d21831e8c98e508d807e1e9495f82b70fca410e362867708c93eee3128fbb222e15c42f4903194ca40a653491292c8e26e27ddc1fd19f2192c3268c9b0cf22ec47dd8995001e19dc0fe4fbb83fa192c32686790c4a4be4005803f08ca07f43d28267103a1f94a2d86c51f6b072c780ca3f14b629a451389d3141a3ed419d9214976307f43368cf9176207f4325864d193619e478082671cc219343258fbb021a00fc02e8b5b07c201f481f90c09f7740840fe4fb78ae23cc640c962e99371b5c8578815007e079436286771d3d2ec667c8c9b17613c064ca92f8993707f433c8267103a4be4005810d19360304596856b00b92ec60fe8fc9215e1fb45d88db7932a40825d8c5710bd2445c0fe86a5176133e60fe86a50b66268c7e490af0fda445c2b885e9176329a45328f01055f283485389f084cf07f433a81fd0cda0abc1338f650e9e2b668c0860d0fd2584a3fec6772a651d3e7b281fd0cf219dc1ecd1810c1a5842133c35106aa0d5c1ec87e903fa19e40e391170ae215dc9d0860d1f22015c133864b0c9a00fc200c3e52a7d099e0058b2f007a208413382d50eb652821ecc35106ae0f7c3f491170ae24e84b17965c855f07f433681fd055e0f642008f65258a1d3c2b493d30bbe43fc40c832e8e9f3f243f681fb26dd10060fe82af07b2007c200874f0c96193440c960d007d1d3e0fe867926761f9440e88210eb61ff416a874f17762654b7b800e8e9f0efc4728f30880307f43f685770e9e1004325864d1c8654949d042af83fa16cc5d882ae91cb099ca3c415196fe1ee45068a5f1ffa05423fec1e726e91d3e0fe87ed1b2215dc20093a12dee407a200c0570d6e0cc21ecc3df0cf20cbc9b390ff178d0abe0fe85b313463f243f6881d0eb602342b8857700f20abc1ec862514d229942008a0c8d7733b450743d9a6760f6440d83e70d6749e42a0cb03203d0f6699d87a30d764e4c01f42af83fa0f7cb1786b3103507f640e882107b207f43238f850b4a2d4c05b80b9055e4adc6bc93a526ee00fc339867d1b8a389415a945b1f6e3fac9d0903514d217a4205839b24dd0abe0fe8647205a16941ec8cf907be101caed41fd87b2208440e81fd0b5e4d0447287fd15b255743a7833706ae1f9c9a282af081636dc57d85e92c8a29a42a08a3f14be3b9e4d589f09b6f410ca3b42af87b21d3c9a287e706ae20840fe88e526821ff4aae867d038e16bc9d082af0946002c72f474f903a20841ec81fd11ca4d043fe955d0cfa2b642d787ed0e9e193440c89bb1b6e3b9c046870b2c2617a4b228a69081657f2773c5772742015c1974db795d6108c24a800f00f203b2575c57700f2434a472c5af127e1b842179345249e36da3fec3d903fa4d042d78821103a23941ab83510ffa102c2118aeb258a15d42f48d3bac8a31deafe8a6895d70f7c33f8199032e34ea4c5d0ff06692396410881d0eb60f640fe93410b5e1fb404685710e9e192c3268819007e58bc47287fd99b207f42d787fd274123962d787ed26821d6c04685711fb24c1c4d181c7077e4334196474f825e4d7491c819721ad07f640e8a6903fa19bc3a741fd87b21d3c33e881d15b207f419b83550fd20d440e383bf11ca192c326898f2c264c1c306867b2302003c2bb803f00be015cb6187192a6923961ec83510cfa0d540e387e915d60abc20195328a83255450b42af9dce20741ec8ad9077e20842bb8f910bce1c44385871510360a441f282d483fb1d3c57583d90cfa207456c882118ee1fb40fe862510322504aae82af1eca15a42f290ff22c50abe1df81c70cf6003c8b1832d0122015c2bc85e9260e433438c87f3136a24c45308a5b280616320fec82107b220743a78ad915d631dc3f6867d055e07f4aae8f31005e150433d84691316003c8b18cb501661c44b83803e83fb20841ec881d15b2) (ReplayFast.packedGroup 6 0x102c1ec81ef03fa01ec40f86470c9a192c31285c11cda4bd48c08695080619fc0cb879b07c213bc3e982cd166a54ec19a834f1c852cd63ed89a5133a24b459c899f12a6372c65c9091166a39aa736c10507b207bc0fe807b103e1934325803f102a3f8429d8e6d00613f862128e271f771ff40074c1b83fa191c60d8e858ce615e42b885bd00f25962736c2cb0fa62064830967e99732b0c54f8a7d1596571451d4c1b8c8e07f4b2083d903de01ec40f864d0c9615e42b885bd2736020c07080df14d247045138cb9006232e429d8adf0fbe269459c939518363566167823b051a1f4a65ccadf0fbe269459c802f1c4e1ff48778c1b9b962cd43918cb8966b2af454c8a772b2a27fa3fec03f04b6512c1c843d98c8e07bc1ec860f27f629a21eccc770ffa0f640fe864703de4b842de8b350816356453d8a9d15922b3c60d8ac09ab3191c5d1c1ef2b352cd62bc807922791ff663b83d90a7e191c0fe86730ffa3c3c21496108ffb15e42b885bd010601e47dd800e88af336488997191c9d0f660fe81ef0c8e566c5648acf156e1c6c53d8a9d15922b3c91d8ac0854339b43ed41ef8cea19b40f7422385421ee20f7c3d90c8e115c3c9919907b2191c0f784570f263714111940f0c1a4c1c2f4881f03fa1acc01f8bf10a761ff41f282ad0cee40843e98b2f00b20a3414793051a0a569c92b46b38c8e00f423190c1233a1aca3fec60d0cee1ad426792828447115c0f783d90f26371432385df1eca5aba0f7c45707b21e4c0fe881f0c8e31347f78b35007e118c2d085990b4e356481188e9017617849f780090bd218340f78bb10da6088a363c109165d115e363860f03fa516c3fe85e908ad1b1e36383d90c8e177c7b28ca3229640823fec6c707b2191c8cc86772a66126c63b46c787b2191c36387a30f864082363c647189a07f459a882f007e183c78444578ece2e8a1ecc6750cda115c3fe83d88a831e4c41743d983fa1b1c30785e907b21d9c3c98e8528b643321ecc6c70c1e17a40fe854108ae0f6440d91991fc2495c86b91f507ca1aca8fac67723e9435e00590d723e9495e533923dac6647de7438ba0a3eb206c1f490c1056e11943624fe188ae15048cc83d922a23f828ccc03b0afd454640d915107ca079c01f85150d893f8622b881b0a820f640fe8cb50bce059ca36915126a20d4c7f0515187d2430481846c783fa115c1ec85df09523d94b2091512d5e206c3b387930d8d45462ef8f650bc2207c24d8ebd007600bc33b84ce9fab3a1c48d4151a7f23f544cf89a512a635040a850438c1e31da5d1d0430fb62e8a2a0c66d08ae0f640fe8541103e436c3e4808d1e625aba86bd2ff00fe3f82866c7db2087267c4d28bb71a821fcc5688c9f14f915060fe94ef0a8122d6b57881a8d8f516c36387db14f62b3c56a8a51143e14bc1d088b48d8f267c4d288651a821c045bf44578cda1b1c40f81fd1e621b1c326864b0f26410c01f81fd0cf219dc23286c50556115c21a912509de1f4a821c6c7103e07f42a08f318bd258e22a0c6770a82449404645418cf219dc00781fd07b21504a0946c783fa189433686c70bd2183c79850318f4a3e6e0f290428d8f07f497a882f03fa0f6497085bd0c9619dc23286c70cf21e9400786c500f207940f6907729e200849f0840b0206415c07183372a92299a363c1fd0c4a1b1c2f4860f0cda3cc6a2d8f3114f62b3c7cd8ad49e631f6c4cf8bb70fe62b444d08a7c95b31c6c91e46c78cf20f640fe86770cda517ca09800f0a8346642bc43d98cea07f41ec8ad90f261b1c3698f31189a3fbc86d881f07c615042f493070c1a19dc33c90310bb6003c8668223ac6e088a866c07f176140c635a87cd2a3515062ef8b2d0a813cc67989030a11b0f84b1750318c9619e41ec8ad90cee4bd440f81fd001e1f24086918f011a2d6c26796411c4d3eee5df880522a24fca56cc3d928be07f433c94ef0cee003c08694f1140746642b842bf857e299c3ed89a51a82299464e8a5687b3280c33687fd14063c3c33c86770cda0f62501cad9189a3fbc7dd879310360f8c01f867714063c265968fb6940700fc983867903dd088e5648ab715aa280c67c8d75044626d20f7c00f021a179c28785150d8a07bc16787d3051e3c227f7cc4d26ba0f7c3d19683007d3eee56c8c4d18ee183c2f08b2d021600fc7dbc6792ce13a16a2d8ba394f62b3cb678ad495b307f4325864d0cf22b643c9803f10322e8c22b4d3b8a761f4a22bc5790ae2115c2de4b239646297a67ccac9156e1c8c56a4cb994ce297c5068cb913e12e8e983860d0bb20944165853b17460e5256ccc7715b2445a63bc1fd105d2b660fe85bd105e183c33c857908af01e497c4267956e268453942239ade2f6c3438e850352287a0fec1fd0446099c3238d6484cf07f433a826703fa088c4be86d515b2115c3d190c1261a0c9440d4457844607f42d7866d0daa2074410945b04ce25f422b840b258a15d42f48c7714c92d764668b5d147d2b6611181fd0cda1b5440e882128b6099c4be864b08ae108c80f85af0daa25f4336945b08ae4b142ba85d90bd2102c56c9341181a0d5c69d4ad98b5e15d42f4840b0cda516c02e8e6125e229a4a32949888af0cdc2d785710aee183402f853d094e454ca9a8a6884cf088c2d781fd0daa20844be867904ce2b6462684570076)) (q (ReplayFast.packedGroup 6 0x1f8c4d3894d133a24b44cf89530d0a2dcc26d88a689c3294c6438a2089b7138426d86629c9f26640278e4f2632418c205842b258a4f4c2ba81030922124c01894550c8e43fc0fe8f1507ca0cbc9a483689e2b515c99e836527d2267c4ce948112a62c1c9fb8a5f0d0a1c64949880507360a1c145828110323c5415e823b0396461c4e5506383fa002c32585792522133c276882f202f367c4024e4f9332193480b840b27a6393c8898dad100a515280bc04f03fa15e488d813f1b5a20144174fef8de2453a7ddc02d0856446a4ccc64d0c96266401f4c7980f215ce2d88572933307f44178c7907c2013c0fe920f100a0e6c99683b5076e10acb2b899920ee002466c93191816017cab281c911e20ac419a933d06ca515c4cf895317d2298c52f8dcb141a38a6a9482f89b971b641194c7987c2191c027846d0aae1c643ad8dad18f20bacb559169179a43fc128825b056204340188335001e134c1f9867714c6297c453ca61267a1f8c4d28b391a82267c4a986851976107447e88a7144e299469dc76916261eec13892b098f30f84326864b009e266463c84cf265a463c7dd4c79885613b49d985e49333002c211965727662d0a027c1fd009e299a0f7c1671035037e62290b918f2418c80b404f809e037c0f781fd1fde1e3403d8dcb133219bc69d49998076435c30893070c1a387433e853b0fa60a1c14289989a77372c7f7914b01be1e3402791c10c224c1c70e8d3b0cfa00f42648e29001e1c5c03f910f2991372e06f8fef0f1a013c40d80df1fde452c337919d009e207c0b38dcb0bc146768ce80df1fde452c3ed899f176e34ecb718afa9a773fbc8a581ef03fa01ec01f80df0f1a013c69d881aa38346cca998ca29a772d1c15695332d5e18443068e1d1a7546767f79199903e29a28a5c0df009e1e3463c944b103543be00787110212179a63cc67d18f1433629795a1191a41fc78c86a9052e5b727f7d0cd18ee013c06f860f1fde435e33e869ca19b037c0278c4518ee418e307874b2c313fbe307849b236619bca994fe9ab520e12027c1fd009e299a501cf65086a1c5c2778a02931f1f6c281c99f12a6518a027c5030816192c0f786470c9a1894530803f14ae1f6c4d28b3914b6111c6d5804f0122289c35683e521a9140e06f864b0a061e340f781fd00f63fa4323898e9fd31844983860d0bae387429d8fe18e2e09f43e9498f8cf619f44c7800e94070aa43e9498f940615e2281c1fd14ce07f441780df1cd62064323862503de07f42818fe10b7a19bc4c74fe181be07bc3128647103239ac28184cb1fc219bc7b24fe1a0ee3c9603c8e328a07295c307929120ee102c530850314b61f6c4d28b39088e36ac0488ecba1aa1ab2281c7db134a30fc7658a5b009f1f6c4ce892d134a2ce461f84471b56300462f847115fe013c050850325313b2e7928a369cd742e497a40e581ca2af206fc0df15cf07f4533420b8c1e177c2f0810516824d741ef91692a323e4483b40df81be082c3078ecb14d1082e06f860f0bd20a840fe80df0c1e183498385e9041607bc63b807b07b239ac7f08ae70ce634d4b2c4fe195be3d46b2687de87b30f7c1ec4ecb9a6639b2742c2cf037608ea736d3070bd244a43fb81c10ce619c41cd97129cd73fa406f4ccf8a46333a6e5c5e9054134d608687c31d96179c28787d304fa0a1c8d24cb9957a35d45584c1ba34a44ea5e5cadf168b58d43ef43d9a6ba40fc3cd87992a59039654c8c2314ed037e10581ef0bbe17848bd83d9168a037c83185a10b4e016c0b2803f20464de4b38935d194619cc7b240df81be07f410585df01ca4b147b28d850aea16f45e5956b28761a64a494bcb83fa037c072820b0bbe3d946c2850f09d254645a2881f03de01ec2f080ef2ad60f1c33996710d2a040c3e98031059e3a1c3ef899f14d228345d1c8e31a69039606f820b2d5e07f45a2881f2c8207bc06f8e850416178465185790ae2017c7c880e114d22e8c56f8d890fbe267c5db8be901ca44a25d1d3931036072c3b38a6117961f6a5a5cbe9176e3624534963301cb3d4407240df8416177c06f8f650ce652ca06fc20b165a44f40fe8b45103e590410585df07b217840858105165a0dac0f7807b09524de49ae8ba3078e00fc25e9671006206041348b4b059e06c42bc85711f22065c06f823496972b7c3ef89a51672267c4328bb712a6372c53496372cbe2984a7f8c8b0e462d2c383812d2d492e8e105881a968b0f640f7820b0bbe45ec2f081fd1746418c2d085a700b6059401f90232ce21464417935d0ce63d9424d4b41871a2d1440243d987b2082c2ef803d1b0a00e46518b358f360f8440d43d983fa20bc01e820b0bbe361401c85e103de41dc88b8ca3026601641f0895d22d202242d3959a841707f453383d903de07f403d864b0416183429d93070c2217a440f92f50f360b2c3e9875d2c6d082e0fe8a6707b207bc0fe807b166a207c3238b411d0a4b149e9842908621934325803f0c9614ec60d87190eba1a84081800f041604d4186420b94d2082c3ef83371d0e0774166823298371e6c3e982cb0062040c89e4b41966a0f6440f81fd0c8e18940f78e6b08164b1460d85750b7a32e452f8b4114c532e655c87db134a26748d38b39125a066ca498cb89cd7590460dd29714d12cd60fe8a6718363c3c9e9918f227a) (ReplayFast.packedGroup 6 0xf940f4833498ef29a4a2b899f12a654ba34ec49127a6013c211800f1e1e16c434e9612969716c471f87fd81ce446400d83628d3b013c2d880190f3619343258647103e07f41f087fd020a096c83083c520ae3e5404682cb03d207743e98363091e45ca248c64d0c9600fc89e804f0032124481081fd00f6191c40f864b1696299c81085e9247a1a746398e430f511a762f4869d2c6a515a639c353003605525d2d45d06c6039a34ec5b10aee017c34e801b22d6128a5a5d08d0921263e3d495c68d3b2d2c8fb44918c96013c88d8fbb0af204cc2f2837d8812133a066c2cd1749006602784910856006473580cd131e31dc004860f0d3a0df25b1c30903660d9a4c7c019009e124421580cd03fa1934735837d105d1fc6147828d1a090df603f804f0c1e0f5c823931902fa551457e401983fa20bc00c8e6b0012013c248842f081603340fe860f0bc21a748c893190fe20164709867503f61e8424997071d79033e00d916c803307f441780cd0c9639ac326803f21720024248804f03fa183c98c86750032299c6c4842f0c1e102c56f9457131e267c38c8be9100a02341cd8ebd141a124c17c805f03f500660fe8a671cd6192c326803f07ca07f432380cd092219d4027842f0c1e4c6485c82930012108c20586fb08da1f6c4cf89a512a62fa459c80cf1d0e0da49da832f0396024487f85e50e1620141cd8a610d5628fc52f8689003228340d48c73139500663ed89a7110e3a1c4cf88e312a6311c3448a0d03520b6c4e580191401033e0278491085e0334735864b0c9a00fc3d086750c8e183c98c83e5062242e414980410856102c37d846d0aae07dc3d495711282078c04885e5066e502c3858031100a04641cd8a61147e297c3ed89a51672269c443899f11c62fa44a98c470d1209e450681a3019e1aac0ec88a9162e20d439794a51535033e13c82db05f23ad4532801984f21cbc3b9885710b622dc43188531a6e00640678b6302920df275ac9e300e61cbc75a4ebd86ca299c3f78adf131e1c64402839b25fa374c506953d0fb6267c5f48d7d14be06a44f84e6b809e033424884231c65397e64292f6968316c45724491a0861242581c03b099249e2388c3650465124624880cd23661c444cc849183fa124441748cba45a28fa24dcbe909351ea61f293a68e2335ec719449b9b122b7c5068a3f234229a2248c64d0c96191c066804f03fa183c88b90770b6239ac94884c50cea12445dd8afd07ad12463378e5f24ca017c3128fef0922115e533845714c11246388870b100a04fc1de8819007e078ca0544578fb626744968b07133e2fa456f8a5f147e28348808a2714b6274c737844b0f52334422492cb27b9033622b80cd092207f4027842f0856126c41748a7aad653541f4449ba58a183c453445798ee124406684570c1e178424d81ef0c1e35ec810449183fa299c0fe882f009e2c0c21780cd08ae183c2f085df1b0a3af401d802b021e336458184570c1e177c6c29519009e033496281fb092211ec2f080ef085e102c0fe86c52ad643041e381e71d0e1f7ca40899f12a6238ca3187191e22201416d88ca880b14542028b2e9607410c22b89998a06013a0f7d6f103dd140eb638f4e819b115c06689992b2e44f2066cae7019a31da105cbb1133604340db800e819b266402780cd0856457420584570c1e483cb5596210e320a341058ae10a061f8a4aec3e10cbd03360668c7690ab257486240cd83fa115c4cc923b009e4a7c175836b08da183c2f083b3241e2ef483b820b0bbe042c99e8719121e0a0c146805f09521f8c1348391264a267c4d289a707c207dc43288871606298452f8a63168232ec0c081ad113e229445b88550032289c9378a9b019a278a937c7692dc2092c382523b83fa19e433b8b41105d47063d1803e9683183ca80499988ae2664027842f208647024ccc45713322d0463b51c18bc22cb4082911a968307f455b8a1f15922b3c38d804f0c1e17849d985df165a3eec082840b29663614a8c8b41265a13f495b935d07222a7433c8a39211e0f1c56082d90d0a1da44a88d83160e11249f2519d87c6042c81f4999a086115c0fe882f0bbe013c59685e1020a446ca8c935d08163eec9968adf100a1f7438c850288af2b9c22b85e90c1e575a22bc4571332013c21791879af644f28a5c71d2459355e1b78b28933331dc22b804f085e15e47ce85b11f22179432589991aae1d5c80b49998c9a192c01f8a6514c6013c22b8819085e2664158823d0af23e742d88f910bca19b4254914b00ae0cd4a2b899f10ca55b4384514fa25e1c228a5c457009e3e742d8842f0af23e442f284a90cda20644cc823d226220145fc871915be1f8c4cf88652ada1c12066c09b019926666058998914f0f5c453875ea0c70f9419a445788ae2b9a6f1cc0b231e043411e84a907261c1c1cd896f136e322a22bc81508ad2d3e8198b4f1bc53fee8ae87fc9c9f14146f149998ae215e42d88f911ff5115e821864d0c9600fc0278e4f08ae35ec03f840b08564f4c0818031114e516c4c748a787ae411c97b445783fa20bc4cc864d009e229c21193d3001e19e422b48a7809e393c40c96ab1332191c72185792522229c19a81e91e2b102400748a7ad564cf425482eb0c4a11b42ab87e3133e219452f8a6320425c7c96488a69cbf101472f48a7a67a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1c308828f03fa013c00c869d021e1d74735410f87b2013c147929f06fa4c1c0f481fd00321a74240810f0f261e6c3cc803f0f8a101471f916a880b1274250856b003a06eca79410f8032013cb83881b07ce00fc0878cd900fe4c3463c83252afd043e30897110a6e4a7c9839279021e003c2028491036e12842b594f3003912060fe8019103e013c147929f16ba0df21ecc04f051e4a7c1be860d260e07a40fe80190d3a207c8ae83d9233a257401f879922ba257401f85370902266c72f82850fa512062f4856b094e007416787d30e325164a41899e86fb0a3c0f481fd009e006434e85df0bc20df42178d8500761204962877f19b248fc889819306191dfe96285e1009e5aac2ef8d85256e43fc01e842f114e19e49bf930d2ad60c944c9448183fa0a3c02781e90bbe0df46c280190a6e207c2179519085612a4175869d06d652ccb10935d22ba3c240c081b704d20c1c992833703ee0b3c24087d286fb0a3c02796ab03d217842ef81fd0032207c6bd8bbd21fe0df43c9879b0f3254b4b57913d09522d2c19a8409032e19fa1bec1e9116a0a3c6bd913d03d20a3c1b5804f177635ecb5585df09520bac0fe80190d3a207c1be8537255212f47848515001e1284018915d030206dc12a801d04d255a4167829103ee0cdc240c71914ce1f7c4cf895310ca29a45318a5f14c252b4383877f0496468cb5b88ba86fb17840858b0b10350a3e027837d085e07f400c881f1e620df41478019103e013c217840b03fa07a42f080ef2ad60f1c5348a670fb6267c4a98ba31436392c50b428f86fa07a400c828f2a321e6c3cc94dc851f013c1be842b03fa00640f4869d26ba0a3c30893070ade266424087f126ba07f402785e9085e006440f8c7689034d7400c881f009e12041f0803f256e4f8406189651a6912069ae965d1b8a030a147c1e926ba0dac027837d085e102c0fe8019103e1a742ef85e1165a361428a8fb70a6e4adc2408f91051e0f1c5339457133e26744a98b0725da50aca83428fac4252cc12a8019009e0e441478287091615d2240c5b1094a006ca0e8a6715be1f744cf89532be90df61be81e903fa013c00c869d090218449838d0b0eba19cc3518671050a003c75a87990a6e1f4a75ac6c7007d38fe2d192529a1712042f481fd0032207cb1c4c7983ce4c325d2c4050bcd2d762f48c76966b098c81a499987c6206a248c53720110df60fe8019103e07a4027869d007a00e43cd84810bd2184498384912e0e0df400596ef165e51b43f88c770eba1a8c0cd81bd1f0e29a4aee8b5d13691fc60bd85b117490df624884810c1a00e401e81e906fa49e2248c01903d22cd2240c99903d307f402780190d3a07a4325864d007e12043cd8f0f09221fc471f85e9085e207c63c8c768fe310ac9e9918f2c26040c01882cb0fe2122a63cc1e9092201fc0fe8019103e013c240842f0c96193401f879b0c4a1a74b5585e9260e42341658e5f25ce1f4c19b8d0a892307f402780190d3a07a4325864d007e12042488e3f0bd210bc40f8c7918ed38fe00c93070596013c217879b07ca33640f686c5057a11e414187d298f3124400c881f03d20024325864d007e002c98384810bd2013c217879b03fa1a7433f9257059607945a086c5051a2d8e23c87d2968307944c7c01b04691a76368807a89230064325864d03d200fc027848108564f4c08180310596016c24881fd103e3c3c3cd86470c4a4c64b09848b0e320a0c40c82bd131e3ed2240c1e90032013c24086dd0d3a35ec03f93071cbe39aa34ec1fd009e07a424080190dba192c326803f0f36189440f869d0bd21844983908d0eba0b2c35187d3037a148c5a08ecf1e8d1a7600c804f0dba1e6c0058009092215e403e92910eba133c351802f0a724d640e144818032192c32681e9007e1e6c323804f0d3a35ec03f929f260e17642bb805d1cbe0b2c7308cd90da207b42408d569683287c5288eb115a91a7600c864b0c9a07a401f869d260e0b2c004800b0bd21e6c40f804f03fa2d0463b8cd907ca263c368936703da355cab28369057a15dc6f794248d3b192c0f4864d007e124434e498f87ca263a240c4810fa51a760fe8647009e07a463c864b0c9a00fc00c881f0af2015c94884a91696100466c44918016006440f810d231e0f841c98e27099d07a6326864b007e013c34e842b084610bc248864d0c96191c00c881f03fa1e6c0078ffb258a2d8c2f48611260e0b2c1278e5f03d202343e990571c7e123c88c8c7696c7192c326804f0856108c0078ffb258a191c0fe93d32d56390c709911316c6581a34ec64d0c961a7401f4e6b83821a8a6abc7930da21b1234ed13d0922013c94f86471c8607f432586250032207c34e85e9204201ec63b83e5065e1ea48b58337003a1284685c5231d9e1f7c56a86631a1644a234ec4910af2013c94f86471c8607f400c881f0b821a7494884a91696384c78a4b4b94be299ca2b933d133e26745db8865160e298c5348a3f0e46322c3838a2714b6274c1b98d568d3b0f8434e832f066a0c0c15883908d3b299cb46945689231934325803f009e1244211842f03fa006440f86470f36003c34e85e90c224c1c2b782cb049e07a482b8b4b18ef58cc4cf945883d30f940f482bc8d3b12440278423001e0064217840b03fa207c323869d1c86384c63b8a669c27) (ReplayFast.packedGroup 6 0x13c31281fd0fb6267449689a516720f841008f2304a702445308b13089611240e58b3d066a289a0fec01914b1043e8d881a30fb6267c4a9871b19061e9c63f836b133a24b44328b8d04023c8c2428f93161a215c04e88b712223d34125876d03f9013e533810f009e0064323866d0fb626741299431143a321c52742538c4a1f6c4ce892d133e1e9452c825314264a74791891f012210046c4425394c61f6c4ce892d04a61b640f286c5087a0afe1008a5a84a7297c4cf8953133a46c47fe927d2006321a087c66d14ce2994027810f04a6298a133c6d911cd094e00c86250c8e296430087db133a24b44cf895307c21e94129867925f2010460582b10d8a10f4133820127ed099e2ac8585057d094e12987db133e254c63f8a5e84a71b6400c8a590fb6267c5f4895307c2157c81080090016043435b93b516b60e6c5068e871faa38a4946410f8032189432387db134e25344ce892d133e21941f087a5105e07a4129867925f2302c8c7823d056212a4362843d04ce198c087820115310afe5098a95161a46c2133c9a7129a267c4328a89021e198a129c04f07c220bc31287db134e25344cf81e90db2198c81082530012002c08686b7276a2d6c1cd957a84a721941f090211816463c11e84a9021f1c1c3da8708809f0064323804f021e566c21d410f8032191c312810f0bd219b412987db28e226744d3892d129a198c769828f0596099c15f42cb94f23bcca3342678e36099a15fc7db133e254c16589a1057e283a165ca7918ca2ad215fc7db133e2e3413389a11976417c537428fa90a2a2a129ca7b15922b3c55b8a8d19da528c8a6410f905e043c40c8252821f19b4323864b206219343d280190c4a00842db867708ca1b140f68363051e45cc087428f82f604ecb8c42538cda192c33c87a5009e1be412981e5204219dc4028d9f099e179408183bd059258fa129c6f903ca1e9438c82bf057a082e1418264809f205402741fd8e0a393c342404f87c2191c41781e9009e51420f4cb1d0bb22d0a027c04f07c2192c32390210016302c23282b10d89043e53387db133a01f64968de0809f20bc02786790ce61bba027c3e10fde14fc00c86470c9618942e0804f011a4cbc01784d309f63c1c25485dd08ca003c1cc823d11e20ac45ad839b28a219b49e081c914ce1f6c4cf899d12a624b403e83350122298c5328a591e4629bc8a68a9480fb1f6c4cf8953133a24b402095a715be03140f4807d00be0174048810f0abe3c8c9fb410f825601cc43d860a80fb1f6c4cf8be912a601f4300810f03fa283c6328a1683fb246c17f87d5251a2c34419407d942201f451541e98fb6269c4a6899f10ca198c76987070e121ed4532410f9e224a4c03ec2d91235013e1f08801009e04341c9404f809e1a3c6d6404f977e408437740198032043c3c6867d0cf601f40278253001e556c03f805d01bf05ac40d404f84160064087878d0cfa19ec2f481e900fa07f4027881f01be094c0078a67103605841f3927b051e29a4aef9456851f16c403c87fc84a7043c0fe804f00321a740f4820b0f1a4c1c3088e1d007e14dc2648fe08417043c57d81e900fa435c01f41e980fa07f402780190d3a043c3c6881f007242e4b8381e90bd218449838e1d02f619ec1fd8253059619f433785db0fa6003c40d83c7051e082c03f805d01824a7c973840b14d20cdc53387df133e254c5db8a5f0d12066c6918d0484170efc148819b0416071a147c5a30b32167423c96628417082c2d88079249a25ac0488337051e1f7c50f8a5108a22b52147cd89133e26745db8b07063a28ec5048d251449082e53380c128ae01744cf805f093507a602781e9003201f42f0810f23661e3485c803928da33dc2ba828f020638ca0f4c10f217200e4651807d8c9a192c01f810f003207a403e804f2d5607f4323810f0526189400c8cf70f1a207c3d9846d103219f4105840b085e108c007807f0cea15d41478119020601740488e6119660cdc53387df133e26744d38953125a2984a318a6914be25348d382790e6e296c4e9858d08962472147ce1d00620b2c245420b8cfa541203ec10f00324bd403e81e9a60e175c1fd407d95ce19340278019021e01f4211828f02fa207c0f483bf04160f641be8e3287b3013c00c810f00fa207c0f483bf085e102c67b8e1d0062094cb278290851f4c64719420b99ee0b2c33e8031001e48340be837c80fb0064087807d260e175c1fd92f480fb1934325803f1032006440f81e9077e191c312804f021e33dc3c681fd04160a3c03e8e1d006219f412982910cea19bc0e38579019a017c22b437d82063f1203ec10f03d215e4948807d11290a3eb63804e84170b2c33e867b006235c400741e98c9a192cb3e810f851e07a40fe804f00321a741be93070c1a043c21784230ade082c1ec8e5f209e10143c995190f3219fc65a93a529ad101600c804f2e0e206c3e994d50a6e00fa1ecc37d009e043c0fe8019103e10bc2f48c7703d20a3c1be93070c1a013c08784230ade082c0fe8019103e15a41ec95190f361e642f38cb5257626cc19b8a691e7239b21ecc1e9051e0df4983860d009e043c211856f04164c740f4828f06fa4c1c306804f021e108c2b7820b03fa006434e83d929aa206a1ecc423193615bc983861102f600fc88c8e5f0596123c3e9410f86fa)) (q (ReplayFast.packedGroup 6 0x26740208953171a211c59c892d02620f9452d8a3f14c2297c1008f2308e6112c224809114ae0cbc3d4833713e21bc40ce8401141906762a18e971f2606748834401869e16ec00e925882630064312804f2172191c21d87db134e25344ce892d134a2ce44cf8b8d0526296c5328a2714c2297c2a182011e46112c098419d8fb626744968f230122267c5c68f930402112c2398543134e25344d2884717d20a4c0a5809909ba274c9ce89f11e162c5c4848851033a3d8a1c1c675009d0b5e791847d0cc9082e0488bb70a86464c5618b1321aa2b0c22b8a3a82633a5c202860119ba32fa027c04f1042191c52d820b0c8e0064098843b0c4a0b5c2008a590fb6267c4ce89a717b60afc496894d14c23c8c2258b8d0a860a4c48f83830bfe19946b18cbf08fb052c0638d3087070134048829314a60e0c17383e520920cbc04c834f13cd100600c82d70416191c098843b14b2150c23e82a1933e26745db92eb09c1085e10b8a3e8263299c3238a5b009e207c098820b00f6170415084010fb60f84b46448dabc632e2200c40122790a86150847d9e8e1f7c19b894115bd0a8600c8625009e1ecc52c813108da0a4c4cf899d134e2e34496894d04023c8c15085ff21c6198c33284db09fe14c40a58b008543466402741318c8e296c00c86250c8e082c098843b14b2150c3ed899d125a295c13acc5f14c104c6533864714b607f413a83e106d60064027881f05d6191c105807b0c9a18942a182a108fa1f7c19b8131181644f2098c3e105620aa491c9457170e04c223ec543133e26744d38bdb171a2edc496894d2a9e17fc8718d630fee0d8e3f984db262d0a863ed899f133a2edc496847d2a9e324ca6d42758c8e082c00c82750876296416b8a690bfe0a8216bc81f009d09d6325804f04ea0b5c89e427594ce0064027881f0416189432383e114b21e6c2e0836319b212347a3899f133a2edc496847d29b642444248274891b078c993436397962b7cb398fdf2bc61f7c6698472841719b400c8647009e1894105881f06c61a7433c92f908022964533848103da4d9c6ab8337087a1f7c15fc99d125a0afa240c4810fb60e0c4ce44018f360f840868c0b07260aa48ae85390fa63214276918e86c7013c40f80190c8e18941b18401156e2ae4240c7db17723dca200ca59091a1f6c4cf899d176e24b452d8f731e460244200838286c7297c00c8647009e0f8440f836303da48e419b820b08020d3c87f839307360f6424687df0902267c29f8a98891b29ec56a8cf90832426c56443d9951a2a245428c6d151d0d8e52f80190c4a191c325804f07b20f8440f83630ab229dc8428419091915663238a5b00321894323864b009e0f641f0881f06c6120453d8ad5083246a464944818a8618943ed899f133a2edc4968f2301224084086805d0726017c1cd892308324dc21b1ca8d15022a245428a6d13ea2a3c51582730fbe1c8c4cf899d134e2f6c4d88cbb12a624b46b1839b04ee067c8a08c0107263ea488280ef192a3eb404f82e510c1082e027864b0c8e00641b1869d0cf24be400582d7041612040f683e52769120652c8d8914ce296c7439314841719e43cd82cd03ca099c2408b41046a372c1b2848307ca033410587d289031e6c6f7881905790b5e0058019021a207c16b8b5a86c70064323804f0c9a192c33c83d906c6296440f8a6724ae3d1c7ef899f133a150c5db8f7309c10d8e1f0836303da19dc9da436394b20d8c65e8131804216dc8b9817b026204ec1c943d98da640c2027c04f09020f6453244818032462a1ecca63009e006403086470c96193449481fd07b20b2c312848125e228fcaec8a5a8a7f2edc13a4485a2e2289a240c2cb147e296c2a18a5714be289c20c89c887b31e9431284810daa121429f83d903da0f94362881d087a4d9c19a83370122157c2ac892f12a628344f885879ffa297a2afca13152a27dc4d58a9e8ab3150c2c343d994b6150c1ec453f8f4a1894133843d2c0a36249aa8a5a890b282c524871b090a49f43438b2b136e324ca754485948a1894b028a25194a596c4e84481903a295ca2d8a3f09022cac4db943e8903453450b8ab90a5e3cf475843d99b1228344f88ff714bd0b2e1a8936683d31b5c818404f87b2191c00c848108760f8402781e9090a44f20f4c625158200643238a9d151a150c5678ac90ed2353421e843b07c20b2c5db89531a9e29ec55b871b19261a143438ad50816066c0f444818c8e296c531848114c9126e3ed89a7129a26744968cd10142027c577887511f201c449184db083d12061ec862503fa1204248c5430fb6267449685890122269459c83e5066a072ca04448187b207f43128481144d12160868bcd105d12063ed899d125a08042a18589134a2ce4530845796da561458944058892028404f8c6120921cc40d08cba83d30f84325801907662f340f490cb19b20c1c40281050116038406e9513093d0f66533864714b6013c1ec81fd0c4a1f6c4ce892d133e150c791809108020fee5139247147d0f661f0882f179a0434810404f809e299a165c7690a863534224844b125e257c7918b130122072c59e83351471013e532864714b60b2c027801914b218943ed89a5133a2ce449682011e4602441ec912f14325294355844b03962cf48318a0887b3150c1becc87147d0b2e531864714b6) (ReplayFast.packedGroup 6 0x274a24dc1e7273103469bf81e729e656bc1a68c1301a24454118447388e6299a248c62f040111ce00c83e1035b29640d68a5a8877283c9f48419142d0f86336881f14ca299c0278a5f14c61f6c4cf88650e364084596810d1006179c1cb84a9047a1c1a1c1c41912450b5e16b8a6284a7105458c41e9951a2a24a428ad91509028600c80a100c219d4050804f03d200640308af5007224a495f8677103a20841f283c7007a326c5978b790b3a03bca36843d0fca16b43f4801f0cda19e46a5899312ae29947b989b5135e359c47083e1183e28320f4c0190142018433a803d0032028403087a5009e4afc15b89290cee19b440e882128b60f9464d8b2f03d21b54362843d04a6296415fca69144e0b847fa4253a7ea291452995b9144a4a047b98d89136a4bc44988c7d13a107a601c946d007a1e9495f866d103a20841f2867903d247d401087e726c2264c5328a5912ae3ccc53141838016060a050ca670fb62674583899f176e013c12982bf08761e84b8383830142296c6e283c703fa19d409782ad007a28fc5348c910e3219f4a5c87d308e63efc617809101564cf4ac7970288771f6c02783830f365c1c513838304a6013c21d812f0f36006405082bf14b63714156803d078e29645308a3f133e2edc15b848d14d2324438c87d305c253ec4f885ff2bba06fc3518235227a123c24d448d8fb60064834443b80320afc3369156870720bc15fc491009e00f4129881f07061e84b83843b057e37141e382b7055a0acc33e8473082252e4262849b009e04bc3ed899d160e298451382e129f627c426e8adf063a02445bc848d0b39137682383d72d0a2c7224dc019235a4f342df80ab16f112461298a3e891b16ac2438239046a0d940dd8b1d07ad11f61e0926508024abc24e44118e161042239c0391ef2003a21dc81f0cea0e0a202ca650fb6269461f8a5907fb295c69e8a5e87c3290c5248d3d14810e0e5328a630fb6094c15f8383134a2ce4027803d07c22984683843d28362de21f0c9a51672267c432804f007229843b48d07087a312c254953687070afc129803d009e006433b8c9b16f210f422e866d14ca29643ed89a5187e46d43ed899f12a60b5e52b914d14bd094e05083e104a61e6c6e28a5a84a720bc1f0804f01420a4c01c803d08e6207c0fe825305ae0c449ae876724aa0ad41c19239066a302c1db83b5066e4b6c00781810fbe267c4d28b3914b602c43398a6506d21aac0fb81d911523db452f96a314190b5e12981fd009e11cc40f90b9007a2b7c3ef89a516720afc3e1913d07c237143b3803d009e42e43e180390d5210f496e9346857f028452d4253809e3134530418388aa4b72050ca670032013c0c18a590a8602843cd9707033906b62a1819d8fb60fec4cf40a1814220ba0c1c04f07c2060c3cd881a8307006405082d721720f840fe81830d020a4c3ed899f171a2edc0ce908515962b1c3f987f7057e1ccc39a907b0c6618bc58c419d8fb6267c5db819d171a150c1b581ad15a2579448f87f7197e1fcc83d82f104171ca498b41ad8a861f6c4ce892d134a2ce45b687691b7e341ca5285430fb62674496899f134a2ce46a08457041616220cecabf1586464c55e418385261f6c4cf8bb7033a060c5658ac71a8a2aca0c1c7db133e2edc0c18ad119262ad20c1c7db133e269459c8bb70ed22c4c8c98183157106762468ac2821f18cc84540a1803215f414982d703fa150c40f810f08760284340866f14c228fc5328a630fb61da46df899f134a267448f8d41167224b417094a516da289c22b84908143207c53280190afa0b5c0fe8543021e10ec02787db133a24b44cf8b8d160e269459c8c3f134e04bc14980390b8206b437d87a12e0e298451f8a5f144e5ac474b82e116da295c12982eb10360f1ca7d89f1014218cc4208917033a0c7419b847d2679067631985430b06027c35683fd15e502860ce86010141094e51382e10a86283456f96a315de4f7485a41ad94c615f400c843b0fb6269459c8293035a2982087c04f05ae207c0fe85430526170485c83e108e629845338a6514c6043c3ed87691b7e1a044d2899d1a822ce44968b6d1a0e529412984571e45043e0878a6303f31f6c4d28b39035b1da45898a5f03071f6c4d28d41133e2e344a991b10e36320c0c187bb03f209c4162883711863e4c45081ac821f1f6c4cf8b8d12a62af45588a19080a043a23ec01b1a950ff620983fc88e70ecc1c144578c66210457788fd120e472432e95a11e19101655e8ab119062af45588a190c6618bc3d38f931631100693293ba870721544ae8b1c85af013c95f8c4d07ca07f42a18a3f14ce04c651382e1223902862a187db1342267c4d2899d134e30e45c68b39125a25345b984db197e3c8c1008cd11f5a1994050844b024634c409881d31d6504c604f844b0892028457987db134a2ce44cf8b8d0a863a5c20287750d55013e97a8019009e04c433a8060857f17fc4cf899d134e2f6c5c6892d129a358c65f82011e46198c33284ff08f906763ed899d125a08042248543134a2ce45b68f23080a126a098c0190c8e013c85c82930c4a0e0c21d813103fa29843ed8a690bfe296c4cf899d134e2f6c15f8b8d125a25346b1844b05ae32fa098c81f009e42e43238019070610ec325862503fa19bc33d867d22d61f6c007899f134a))) (q (q (ReplayFast.packedGroup 6 0x16fc81a87db08da08f412a899f0cfe21941f98a6314c20a842268901122631d206dc07b00aa013c01d80a101b64b641f48dc481b7029c03d803b00aa013c06d950f02a300642df86b081b701ec02a80db0b565aa206dc04f00aa207c053801926ae1f6c4d2899d187e2c1c0d68151078e07a45bc85990122036c06a833d08760ecc18441e9903e10f40fc415180f60154027881f014e00643ed89a516721bbc0508dc50ece146428e8f670d56177c5bc859919de072c58e80d901b60354657937502a227fca2689fa835b2a245438a8b0ed207a2053c07b00aa028423180a7271e4082053c055009e01ec2318b79012240941e3881f0076430405380bb204623a4a2b8b2d0bce267c4ce8b1d0c26200c2548865160e2ec41cb8a63047a289c19e8f110e0d029e231914316f101ee02780a1007e01ec05383c10032059c2f085e7098a188c0a0816702d6508a053c055009e028401f81ad02d601ec0538b4703fe2de423383fd07ce515c4d28b39087a07f4354844a83fb013c0508055007e06b41f381ff00f64af433e81fd014e2d1c0b58b7908ce0ff499e85e902ce201c0a3881f087a508c02f8ce10a8e003c0209457134e25344d28b390df6112c35682a508c228dc4c0850d15e5118602a804f014200fc0d6816b00f6029c5a381ff16f2119c1fe83e728ae4af42f48147267a07f40b3843d2846017c670844b134a2ce435687732626289a225c1ff14c106b603d804f00aa371405080a7007e06b494184cb089506b60ff80551b8a1d9c21e81ac889719f487743fd815e1dda0ffc67500f507e61fe8a64835b0a84530407b80aa013c050803f00f606b49418b710812326a0d6c019009e0154050803f03f206b40ff8a5909c246b422a8b2f021244ea150cb810fb507fe02a804f014200fc0fc81ad03fd07e60b58167174a2de20d6c0a100aa00fc6e2881f0f5606b49b2938316f236bc9618f1e835b028402a8dc5009e207c3d5807b035a326c35e8b78835b028402a8dc5103e1eac3b3807b007e11849418b71095202bca2b866d2e1901ee050804f03f1015653382a100f6013c02a81ad21c220bc208c4c90f3e00645818afb0bce1b340818e1d259906b602780a100f606b402a93a30783430c40d41ad80320a840d642f58eea0bd202ac07b0cde01ec15080550032150452c8a5b0fb6269c4a6899d125a269459c899f171a254c02780a1078213f42a1847314c2297c5068e9720aa3e4c5818afb008217a46668ce31aa2104c3198c6087831e7c264803b08222bec2f38717100651b4887830c80ab296c03d866f00aa11f440b807b009e028402a844b0fb6269459c82a108fa04bc26e867b08d612d43b3881f0032308c35581cb066a02b42dd8cb524ca0f0424e8a5689bb013c050844b14c111f602780a109b9112e9d18dd880ab01ec337807b103e11f43ce82a103fa1d9c51387db133e2e342a1899d125a269459c8d411352043c51f82e114ca298452f844b11da529435581d7167a3a5c577934d00a911f6150807b009e14fc5a381fd0a8211ac3378a270032013c40f87db134a30fc150812f014241642f383c714ca298452f8a3f2d620b8452b94fb08fa27c22a0c67500f514fe027881a854301ec02782a10992179c298c10d1c690a86a2582a118e201ea24dc79f09350a86150807a8937132424d44b5814200fa24dcaf92b7e1ffc240c2590e2d0a86050804f05421e7c053d44b007e029c08586b9001e398c4bd42a1809e02844cc881b007e132457c85e70ffe4a22115ca3505c2293203dc07b14cd07fe2a0881a80f7296c03d87da81a301dc953407b83fa150c11581ff009e12d409780d100f6267c150849b0bfe00645db8f73171a028402795d5197e33343fb87f30f32017c205839b0e32206c9538481061244f419386cd00ba0b4408187d30a6a188a24dc019176e3dcc050804f0ce219ccabb8b2e890344f42f085df020612f43ae8e6b006109ce33c899284570344534420b90360f9c24d915115f107fe03d80d10142013c9ae882f0f3207e601f8c2902160034597407b803203440fc84b514ca01ec1058a5b14b2150c2408a69144e28fc2ff82bf05c21c640ff8c09045609cc20584ff837e1a8a105ca5b144e03440fe84e106d602840278a6914c617fc105833715be4cf43398c29007e3c4c25e882684171f7c0ff899f05b22e345db87f70fe641ec10544e194d2298c52f8d33192512d60688a6303fa1f6c4cf8bb714d2324c22bc66d14bd07e691780d194ce11cc52d80d1009e07e422b80190142170453084e109fa07f42a187db133e26944ce895310ca350459c8a63147e1da46df94a510de0ba41738839000e20c448a88fd096a31d448382432a063d042fe885689c31ecc3d584dda746206a1f0c1bf1c4256ba0fcca5b0032028422b83df01a21ecc027935d0f56298452c8a6307c21f6c4d281f914be1c6cb70449184fe098a22bca6708ae11ce40f8a6488af115c531444b8896124222bc0d10032296c52c8a61144e1f6c4d28d410ed2150c4ce892d16722db4a528b131b7e267c08781d7167a2bbc79188a108ae1c6c8d896a31a750f868c2881a81a3207c5328a6708e60f8440f80190142296c531866d147e29642a18a5f23621f6c0cd899f133a254c5c6891f042e31fc64182e901a2104c4f891050c0232fc02f806b2926) (ReplayFast.packedGroup 6 0xc40fe921d016a00fc305880316b60faa0fed023012220742d2800f011215d4401867d1a5a29ac7ad8e5311b2270c0fe8ee88c174adc048881d0012487405a803f0ffe40fc535867f1cfa1d9c72988d9138657340fecdb103f91766048881d0b4a18940b688e9017619642ba803d10060fc46a98a6b1cb6270c2dbc8d91ca515fe2d285410afe160a055c8230dc61bb436b85b7103a02ac6d191491b0e102c041807900621094007867d0bb22b4c55d8a7f158a2b3429791bd0e3646222ecca651eb6295c311852f130e260c6b38b831dd218947bb902c815720742d285d90b3e166405586251c6a182c7ad8ee9138a350452b8a650c47297cb628c9e8c172b4c55d8a7f158a14bc56691bd0e361ee44c3898d1ade33944a686850d52102c77985dd8bd245222ecc02f103a169421e90010a62445c2ee85d915a62aec53f8ac5159a14bc8de86a90e36346a2eec67d080e003a2eccf5b14be1764732880a8bb3270c4e28ce51a821aa455f8a75157a14bc2ddc71b0f7116de36b87e70dda16942db91490bb215022dbc6d70fce1bb437185830afe16dc2dd85d99b46200cab445bb8b4a207437186ed0fce1b5c2c180b7017216ec2cc8d87010e176482385dbaad200c22ecc4f7084a0234907800f0cb2481c01e8d988b7740041ff8c11001e185c27b803d240e483c1f745b78b4a1b8c37686d70b0615fc2db85750c2e46022dbc0b7298202221b8c1fb0c1e0dc22c1c5a520262d4a2bfc5a50ab2157e01d816d182240b22acc8e9017615d40058617086915062bb93a100ae002c5a995b50b3d14fe89c8b6f1aca015c05a81fb0cb239d428f821926d514c62d98ae48a331cbc8ec42ff83360bfa222c441088a2bc2270c5f12d6513764c48aad0bd62a3a263c819273d12d6244802088fb17ac3138abf17de596c53c421386ae02142d992250fda084c114832d08fa03b224dd053010a200c823842b0af5123685781e726a21b5c06c937488fb52fc7ab446b82da1182225c53908961e5427b87d288a7115422984618caa006432d40178032005a202c45f080a158a22fc5450a862a4a225c45b0a66128221dcaa321ca2a521dfc627077d10464c487f6880b26242f58aac87d31d9455043c18366077c11b43bf933e26744d38b8d125a253466690fb0cc6102c875434b810e00b482387e906110afe043835d0b664c0c07642238a8a2aba10fc30922be021c963420d9cb630ccaee420b8a9642a20ffc79f0f3a119a0fec60f0c56291a0fcc14d02960c720c1c01914d5054654888bd157504be7fc8a5e81b7289c4e982e101b5040e0ac831a81431e84b83405d8e521cac42d405593e20d2c4e9404f8e66424a00cc01900aa018433a805500320184336815100320154030804f00ba040c050879328b61d9c57a812f00320154030804f00ba040c050879302a2516c57a81828207040c40b815100aa2084a2d805d003224a4030804f03f200ec33b8c9b25422cba0fcca59057e28fa0d6d4f52bc104be2f4820309524d1c09741838ece4d1c5478a8b051e210a081c05500ba013c050c03b003215fc030405d803201544948061014201740d6803e80bb060c0a88055003224a403080a1009e20841f4805d0daa00fc63c926324ce4c6a02ec01900aa24a4050818307d2205c410815100c2013c33b805d0bd219e4081405d8032296400c805500c202840a8804f0cee2084933892903060fa440b81f90cf2040c36692e3007e148400784bd0bb6188c0a0910b00ba0cac05486c514ca1b5c52d921312ad040e3ad8019125217842ef946d007e003c25e8103006207fcafd83bf03f907fe00c892900c21b5c10541fd85aa23920fcc01900aa24a40a8882103f20184050804f0cee060c1f48465174a1454a3692790bbe32d400486cd25c6442c0ff835706aa07f44ee8957152a477c50b41ff80aa006403086c1066107f619b835706aa2e5c4ab88930a86157a0fcd3f5149e29245298d731481060e02a801900c2028402791c11035054640e8054825f2a245458a85051e088c8b340db94b6411459440a7a70643d202ac05514cd01ee0858b2e80ab0154027807b014e036c0a8882f030604bc88841e98ea21f4a097c04f25b206b4097803b0142006422c851508be144493c85df0bce32d43668c4f02061d743e986a305a2087c10683308307036c027805500f64b646e280a7105e10442464151809e015403d815101b7060c3378183014e01ec02788270ce6131c06d418380f601540c185311789060e00c80a722ad036e050804f0032003c59686cd04c61b2c41e91a4814f029c337804f00aa01ec05380db030619cc01d80a103d2312c9c7906a83d3013c02a807b014e036c0c181ad087a1f6c4d28a611672298c6838472835b00ec3594183a30a4d7206dc0a700f6015402781510cde036a0a8d2d92876371206dc0a700f60154027881f00760284339866d01b62de42cc809102a2060c2d592dd2aca408c59685e7178e2c74309880309520f1c5d891a528ae08f44cf899d10ca2c1c5318a27067a453a0a8c055009e01ec05380db16f219b4837815081b7145441340a780f60154027881f0032029c264849b250610f422c8404814f01ec027881f0076029c06d96fd2a85036e02780db014e01ec02a801909fa15f42e0935d0ece146428e85df16f2166458e88030162)) (q (ReplayFast.packedGroup 6 0x19947478cbe8c6719b406a8675225110ee33680d51042208c206843b14d20bac4e98a5f144e29ac52c86330cca5aec7cf89b513861fcc3fb8fc30d671cdc98b4633928a2e0c4a38bb70fee2fdc1cd83c7060e36d471288b3031e1b3221dc3110afa0bac5358de10b6e297449889291c8910367e485a510421ac4411882114d229ac36780d51042208c7e491e70b4a1acc52d897d003e10ec74282eb0c661994331870513822edc3fb87f3024a137c513840d06d64c5a382c2eb1cb616dc52e9307204219d408689608c6703543368947176e297c6ba87f714c60e6c33d86328d6710ec8f3897d003e3f242d286cf10424e040f39351078e19d433b8239012243fc3e386c5087a3a7c5d28e8114d648dc52d45b78a9629a44e98a270d66334221dc66d1b6d035633685b706a2035421d8db68df3297436cc5ef14d110ee2db835101aa479c4be801f0d9e30342d28823104217a4336938103ce4d440aa8e8510260f1c0b586752042024402d83ef04c64e14a5a83970d8a3a041cd843d0db2397421d880f1ccd10ee4e189c112622edc645843a8db32a7c9858b6b0b1903562db8351104620843678c0d0bd219b426e86d901aa4d4435e805b2041035626e892906a23034afd80d5066222cc37c81ed02ce0fba37cc4dd12520d442f48331116607b46cc85e08db316dc1a8882309ba24a441086cf181a17a43368bad0d7a1b6436585930c923d7419846d98bd216dc1a8882309ba24a45d685e08d9b264c02b91e48d970d4432b8d991c4a22cc0f592410016390a35ed3510bc217942c9851708d516de36785b717161af42d293eb2a551af64118a690b6e1b3c5c586bd0b664faa35eca2710461af436585e914d217bc9308a5c8d9716dc41195e70d9e0d6c4109541003e10364e98a6b14b628fc318809b1876270c46c8931081a4a9235ec6cf0b6e20841ad88230c4a398453489d314d6296c2ff809b14b2550400f88130d7a197472d8a3f13860b8446c89310646103673781cb087a103436246bd8ca619dc610800e8b6f17a42db86bd1e0215d235ec5b70cda1fa46db46b1a06e29aa2dbc821052b208c049c09314d229ac26e866d14be289c52c8a5d0c56151433a8a6319260a543c189b5135e1e0412b8b831c1e219a049c6cf0cda16dc88f89292bce19d404989b52c61024e5348a3f14b223644928d6f0cba274c52f8a2713e20b8419f831d0122024c5af8a57083235545ab91410ac201ac2a391048b6f1af435889290cda208c74082eb14d2274c52f8a2714d6296452d8a5d25e2295c20c90e3124224945c185b68d7b1ac449488231d020bac0628a69144e29ac52d8a5d1bc21ace49889c30b6d1ac6ae8866d104629ac52d865d0c622fdc4e08bb70cea289c7b98ea514a51a7631d82008d1f3d8400c845e8c970f1c1c8865c81b7296c2a180da88bf192c22f8a808cbb55bc51f465594fa106455c464d810e15d2325c45f1b711556ab78e7e816b02d42aa859c8c8f1ba45c5463386b65084aab83088c1740fc92e8392827704ec0ae817a8b6f26d449e8e490bde152c2e785cd06e31fcc3fb84d9023e4c5a055c3710c4a2d4c04885b72bba17a46c3805f1ca62ebc05545b78b6e26d21b8c5a506e2017c2ba85e9041914fe2d2853f0aea15dc27a843500160ffc73d80bb02da166229fc5a50a7e18948168b5300ae4e8404483ff005a10d229fc02714d214fc46689b511a225344648b0717062fa45358f910b4a1fb419b8a0d144e5a2c51383d314be35a45138a5705b2427431993b68a7f009c2d287ed066e017c29f8f911056007c5358a0d14d2274c5138a5f05b2440417d82f91c16066c13b86330c1625244a38945176e2e0c3f9880f2c2e1cdc1e3885b10e2191c77f8a5c8c8f19f4a9c90d28c17295c0138a691dbe199442b81750c160f4c89f46338bd217bc8a4862f94ba3d942f2460b8b4a1fb419b880f1386236418e831b0122024c0e58b530b3e20c411a851b10e20b342a8803f0aff192452e453f94d60dc672d89c3119a29a4055cd89141a0be41d08a3e804f1694411881d01561fb409e8355004e14fc2bf83710bd2185c33a86770cf246042bb956516a618945358f371c7517663158cec86e315fc055813d103a16943f68355004e14fc00f8b8b104645246c38f6506e217642ac83ff08c610d4016802f0112487432c803905a61b0411a45598b3e16640b685588bb34604016802f011200240e4457f8cda009a0fed5590061009e2d280ab0fda0d5419b813d103a208c01381fd085e10a42c1857f1b0e157e2af88e88aff408c04888030ce619bc00780b5297a2d6c3d641fd815645246d187ff24d1009e2d280ab0fda0d545c5813d103a208c01391490aee4e846d18f910012002c02b956716a610f4312867f1ebe1762013c0ab027a16945c587ed06aa208c0fe857f16ca116440e8b53087a009c32c816907da10ac3058623a65a0e4a305cb530c4a15fc5b2843d0bb1009e312857f085620742d281fb06e219247c88f0f004e17665358e5b138633942ec8a4f17fa292a2ecd56f14c2351c5324027a65a009c5ad83f083fb169405587ed06aa2e2c09e81fd03f6183c7f5816d11d107f6055813d0b4a2e2c3f683550afe108c19b88230bb207f430c8d87243a44c4ab28619100a19f46d641fd8afe10ac2ec902d00ca4adc8118423103a) (ReplayFast.packedGroup 6 0x16c513880b1386270446c8bb71d8228fc3d6803d16b60e6c6458a69100619646c389289143006c77680b119be058c92f484390160a9c40747598a5e17bc421461d82fa05122b3c9c319ca37b453244f789ee15c21a5c03d07e101de03b834a885b16742d491ac811710644ea4077843e022c004842d00ee19bc3ac4077843e10b4450845f00ee20742b386a51d020ecc190801d0116208c0808059177e0c2490783510fce1fa42f4861d09e213d4253866f14d63ba4a0389c3138e24c4672894d24d6376a450c07707660c8400e842d043e022c004866f0eb2040402d8059177e0c24865920f0fce1fa434c861d09e2129c9ed475987660e5c34f802b005e0a0c30e920e8e8f0d441844567869619b4530442d81160ecc03f8d05061207043f48da30ae9087e045800b0012207404788a7165a463c6bd842d1e1d06b62a585ce81170d2c10f808b241e1d643a383b3035a01dc81586730d3d087e045920f0d2e432a0d6c08b241e0ecc1a58bbf0eae021c10f90cb0fd21a842bd408b903a01dc1d987ff114e44340458da304fe0c1c2b387e70d460d2a045c1ad032209fc007808b0ce22282045c00f011619c488548a78c1e023a450c02b0282442a3a4c3b3114d193640e8a6a80ef0d741d98307061201dc1a581b92cb1165625a859e8697208c40e83b314d629941a5835d20a20c244948a5900be29742f5862b0a8a22a46768a5725e256c4405859513850d2e4118a65103a29ac1d988a10696297447285e9241e1d2447383510fd2289c3268b55103a29ac3158afd204245fa473c3b3060e0c244ca88ef010e229e99891688e930ecc1ad94212ad20c2410f807f010e1d2481c81110072059c131916886970ecc40e8a6b10462994450860f241e1c641a5835b004e0c2410f807f0e9213dc81085710b5e3d521a5c3b3103a29ac4118a651142183c907871911ce296c31888a70fd20d2c2d7899515fa40847aa48a78c1e483c40e8a6b076607ec88b807f010e13dc8108afd043e45fc45348e7803a183c907881d14d6208c1d985a52292361c34a84f7010e234410f8afd06a2289c72c862522fd23961d9881d14d6208c53289d3114218ac47288a919da295c47c89c111ea173c47380ef14b60e5c5ad8393004e23bc1f6830706a20fc2473c9c3126216bc47394f70416289a47cc81d1fba29aa473c62b1386270449888f5041643a42e78a27012203bc1a88b6111660e5c4be819521b1239640e8a6b0c560ecc4118a651142152c2a9855114b6009c00e89f1116a270c4e38ce5129a305c52d8a6508da234453095b117fa2fec7c18cef087a072c41a8a27205a3894480884b07b6113427e803e91a3169422e86d51aca22f673a9476916b2994664880b14c619d4ad848a194be24a452c8a5d0bd618ac2a288a114ae22d43318523117a24845c188f3212922f62b085630816017c18491530fce1fa425348b58a8a17ac454c947128a23d45c19094914f0d4451348a18bd622566768c151b1d166e3968de4843b447c2d6870b246a02c410e84b50b35224e539871b14ed21ee6f98a84875b0bec17b812904f60eb243ac4db0ac121861a081d12489142660787850a121aba42ac7d519de2024a7d484985120b4a41ec5eb0a8a2e52419d0e90c763b22413c54b0c7634e2409c2d923f51ff65c2822c8fe30d6c19447c58fda1ba441547ab8b32167c324864520462d6c01f479d8aee13d46c346558caa357c556479ba77e40823bfc06b0ac51dde0f586cc8ecb3a34405429586520d4414a4733883214bc5f3914c81db16941ae82bf010a03a483680ec8e170d746848edb02c23d5a382c4190e36561c84d876b155a207455746b1a70e4dfa2b3c4f5061a53d42b7861c89bf0d546fd42f189621df43804047976e2e342a290c90fe6158413d812909c620fc43c804700e20bc448f4047808e247a21dcd870aee10c431040d589ea1882049d6250fde0ca41ad83510cda201c04984df0876035452f443b8d4a18943188fe681ab0ca41a88a27100e0ca41a8843b06b61fbc04984df0b5e454c1ae80d50d9e159c6ba8fce8b6f00ac3104567936a26e4498894d13a6296c8848deb1cdd10ee194835b06a21fbc403809309be454c1ae83370d9e33d46b2845d16de44e429b87c50d8a05b4a588bf10cb258bc21d44df8cda0354194835106b61fbc403809309be159c1ae902105d601fc33a8a5f14ba1fbc3158a632c2e35d44da85b714b635bc2d291028c67082c4ee45678cf2159c4e08bb70fee0e6c8108e311a09159e33a86790fde159c1e3961714c6297c810965d2c5e378a2b3c677101e1894a99901f00fe38c493b8d7a89bf0ca41ad83510fde201c0498337087718cc51f88070cba26bc5db8b8317ee563c403865d14b6289c2d28ba8881b39945354329904629a4194867501aa10343368fc90b52296489489b51ade297c52b8a630832392a194c8210d62103452c882114d603544118a6905d60ca44908b8d124a2e0c4a389b51ac6198c3f987f709be09ec7e183aa865310ec52d86cf0cda03547e48823081a29a42d496eb0ace0ca402f89c1176e1fdc1cd83088653447c2b085670a8a017c40783c70e0a396c4598db51c4a26fc19491e48e0b24a452e443b904629a44108a6b01aa103421d80c50c6626d44d789b9124a2e0c4a68f3b194e2fdc1538a591f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc0fa971d007a00e415884670cb21684a538091073252f2111c66d179622d401380610dc604f440e8a3d15222abc4f48223144617ac5494bcb903a29ac1aa847d03be003c4df83c70cde137c01388230cda3d6c4068bcb138111f6371847d181704f441183551b76007c11c9375055a3f645f9d2c3001d11f6371813d0cda22d423e8bf31b12009c03089d3141a29747eb85451fa530260ac8a0c980f201c5f34bfd8cda22d45f9866f1046009c32680611b760cdc2d48d892976298c048859d0c4a298475f854514b922d6371813d135a0d6c45a4bf3804e296223ec0270cda1b8c09e8a59004e018403b8a0d08fa29747eb89d288fb009c0308a5d10461934315847c97df277c55293af14312f9e4118a27179629ac51f89c11e522bda5e5c8230b52295c52c8bcb00c2298452e881d0bd629945bc8a6a9797254c2d48823178b299452c866d0cea0b5a5ddcd0f14d112c625893289773111c8268c5e950718ac5414a85954a15145434a7194e2151453649f59546151454249ef93f215144fa45598b32167c2ac816d11d215da4f5c9ef05b627aa079c0f320412ebe52a82db144502ce059800e8447088c5484bad86b60c225d1ca43150232045154a11941e45345084395976e23d43fb85cf073603bc1ca408b8116275a5caca131d2618c400c8a229723026c4194b878c4e2e42040c0811f612e0645e859896f318ac5fa4b718ce6070a5b6c081069e0c225aec80710552d5e28f846096ab18c4048923696971b5c09e415583ce1b4c6da935102d64e1481086790d8a02dc054815526d2007c6ac81c9046d05560f386d30d8a4c3c01f82cd02aa372c2418c7b0fa526661a99390885b1a642bc434ba9c61fb212fc45515d108761ab8edb246a301c10e42218ee645f43dc41c580760d2a099c1c50cea04ca0e2c03d04ba2d6c1c883db0576408c12f830d061219f411081c5139219ec2d2802f1cfa24a42664221807a19f42cf81c5139219ec110802f099a39f212fcb5b00b238d2099c25f060e0c244778391072e059c099803e84bf0d445aa88ef04be0c3433d800f2aca01641c98b4b007e05bc2168998969700ec5a583f096ab0e441cb8afb02ce408c01f8b4b8c9e1fa42ce413380b204cc81581110b4a1914aae8e1e968f45741818575168713d42bb4b4187b642fa59ec083028615d2590c5b306ba02140744b03807653324dececd21f9245619492f10dda4dfc9c081e7182605ac0dd83ef21ba0aec83886c48317104c20d8ce50a8a2fec3b88bfd10e2202c0c589c111ea219480785cd00a2141441c88bb122a12dc38d89bd169a314c5a84af98a8a2aa45568a7123fe2a8a206c9290c3601dc2068a0c916b36ec00f440d9252297449485e90c36208c52c840d103a29ac732854508fa123663389d288fb24845c188b4881b296423e89290c36207441185e906be21142d68dfb215e10344948a6b14ba15f424695cc945f2afc53a8895156112364e18925091a1c1653c8d8f156912362a289c111ea17344e3894d138633946768a7517fa2414438850507f20b7c74d447d9252186c40e882300ee17a423e8a6b141a29647408a5d14b612344e189252555123689090e7078e12341888ae6891b289c8ea95b088fb24a430d8077141a0d7c494861b103a3a0441185e908fa123457c89730e0a2a2c5408a9114da419465547059252186c40e845f1d02200c41185e9145e299416c866d160629c43828aa2960721c4604893d138642540a84ae595ca29ba517ca37145e28b451e8a29160633b257cc9290c36207441185e914b2596c7408af895f70e5c1c8816707e1123623e835f1252186c40e8e81104617a481d965b091a2bec5458ab7150d2bee7408b2115f62aa45698a79157e08b61168b6b23a12c8637d8e81154229bc59f8ae597e62b9257dcafb154a29d4562907916072fcc8514afb972229fc426809119860cbc0e583c723d92be652d8b0314c911f6494861b103a3a0441185e915f240ecb2d8afb091a11f4585ca5b1607295c5c88a6088fb24a430d882315522a6c563847d0cde2ad2246c35f09192c063b8912095f72a2c5448ab70cea2a1a57cca27125217a430d8823103a117c7408af9125e251c52d85890cca02440b98de71ad52be616c892908be247a573ca5b141a289c59089d295cb33b454d4adf98ce2e3456cc947182d2ae64a98b8d2a2d2ade5368a831502117c83c8d2118bd252e4a5866295270b646974a7d8c56345253dc61100c111be16c846e880b24c4492845f080a5642528d1b9232d292e1a89163007205ac0f88e2480af19cc185866d22c6015c89e4a4784be0e5a512c787079e2032505c5ef200a379224ec4230939272614681c4936716842ce845d0b7d26660b78cd69237152c48d40ff81fe17924cac0870af1263e6f78234931b006454949818fda4d1473a497b8c9e194422e8267007d1c464c7871092d74b3440d4965869e3b6a4b0c99d1706267c47a919a92af210c89f4941973e396a491d0e716d643a248dc63b1856439a484c1430c41241e02f90c714b121866b08b3b10c124060d1800122020bdc0948fb291f30d34b498da3241d239e53588e580322972454c8351eda0fd42b248a787ca0f9c63c803e816b117433a8a630cda297c33c8677001e201c36a8af50b5218943f695670b3e0cdc05a8091016e) (ReplayFast.packedGroup 6 0x3d9421a860d231e584a079c57700be3e443058a5f14c6283439188ca816b408433c805b003242bc1aa8a6922aa042410f862502de03cc5e392c50ae217a41068a6a815f16cc1af90ae811f018405a835f12e602d41af80610032023c05784650456040c1f78db488cb1b5c01e81e50d8a19dc5a58464845700640478061016a02a43f8805b1696395432e8ff1138205465fb8a5a815f02d40308019011e016c3b380a90fe24e1408181510b5a02bc87c41519caa573c4e08bb71ee60542081c35f015a4d4205ac0a900c208ac08180b515ea4dac3249384816b02d402d8a5f14d23dcc4da8925141a29642ff9174820700640478061016a08ac2dd865d1b12016c0e58a691ee626d446c8a27020628322ddc6d706aa36ec33c801f05af40646288285039108ae02d80b50032023c5348f73135e296452d8543042d087e005803b0d8d05465478a530d06288206dc7f1105502d603087f10153016c044c0191055016e02d8b1d165a02d41dc80890376507a044c089165a02d4054882300c2006404780db0daa08ac10f81510fca16742cc9023174908ae1a8867923ca1adc96a40db815200740448b2d016a208c0308019011e036c810822b2bf6303436592d5205616e436084010bcd08ae04488230032023c06d80a90cba299452c8a6b16be270c4e98a5b144e24c46b6421f8032296435e822b0b75036e411808901b62cb400c80a912c5054606d8089165a02d4054882300c2006404786490c8a00fc16b835103da4b5433c91e4816b02240308019011e087c36b8183016a36241aa81e70cee40846da935118162c0c23596ee816b208c044806100b602a42f48a5913a628347949441016a296c2a18d2e815302a402d8b1d011201840a883b912ea40822ddc019147e13b42a1865a89db29bc54a876b1531054627688230112018400c808f0e6629043368a6302a216ec532476baa462a6a0a8cacd0d1e2ebc0a8473389da208c04480610032023ca348b4b0cda2a4400c87328b771daca2040a98032022404787d680b7256c02d808900c20064047835700324084054832f0b760cc2520c35700c228ae2d68ae90d6a30c24adc08900c219b400c8089011e016c41184ed05af298c5328a2b05ae21ec4ad8a42945719744a88b83216629aa32dc65d0cb63a8c5af422b845628ac1708a43149e2924a918a40945728c45158a372a4628a2548cacd14aa1a3c51e82e102a305445694733947e2964399865b946e5034a188ea482a32aec0a893de89db02240308019011e4bc4b2d946881b7022403086d501ad016e411808900c20064047865b165a13b402d865d01b629ac5328a9101de01645bc839b17592a4600c8089011e208c030865b165a13b402d865d01b62a44535835b1b7629945af89c3126217843128de096f32d7c4e088e3147e36cc5134b5fa166298a548c08900c213b406d91550032023c32d8b2d00b62d7a06dc0891046018432d8b2d09da006402d8009011e036c3f287e9132640ac2f0862515222d7e5f385b89523035c5358e2d1c75036e00c8089011e1974411806112c61b5406b87ed066e296406d8a3e92c7299435e8a590e67298c3b593468d7b2a44566873315a5016e0048019011e0d444b186cd00b61b5c35e8b8a92c700644598b610b774af460244ed965a196c04480610032023c27685e50406177c02d89630b762d7c7ae8cc328d12d7e2dc946913030d5485745bb80321b545af85bb08c236648f4898092c71894411808900c20064047896314d62d7c5328a5f1c7627146a08a571dee298a4b1cd8914d6296c71d8963138513b600c8089011e196c005882300c212a42769679099e145c28a85e100b61684a3486d70d8a079c32e8b790736201438c8f2b14d52de60448019199513b62769016965b02248c5473393d229fc55d8733140d256e5458a91051e28ac9158d1c8cb702249e545bb8032195c2ef421f81120064097c08f28d1043609f828b060a0ef2044c0890c1e208c00c8a6514c629ac794810d258a07ec6c385af14b6295c655852f138627146728d41292a19b42dd8a5e821b0224411801914d63ca45318a650c1e445c8a490770b5e296c9488cab0952270c4e08ce510ca52548b384568113183c4118019043e29945318a6b12b6043452d8cab13863394097911720ee16cc2d780890cda5252097c60f14c6208c532801914d6256c52d863108164f4c082865b025d256e3078a631046299410f8a0d004e16948a48d8713e22de49e9805f0106042c0bd865b165a297c51381a912b63ff2596c0b116592de630796d4821b183c004810c811302248989718965b0d5c3f680eb092a517a32dc431177e4cba086c019021a2cb482d86570cb64af45e342c1941a0b644f8907d14c5094e16082531e35022e6338561011627721a2c9d3141a0d144f8448d891a2962588ca5913a628346bb8a5c955f1c743ac4a238f3e5b7a508ca1d1422285a23ec5eb16f1088e006800b1b7616a422a83550b32167c0b68b1083eb19c43378bcb08fa19b41118807144607d4339971c83eb19cc23e8dbb04321b8c5e5813d104616a45c08459004e19b403081f517fa00e415883990cb24782511cbcb08fa19b4339971d100e288c6fd866d179611f4013806103ea00f401c82b108ce1964a538399180d288e3368bcb08fa009c4118061066e)) (q (ReplayFast.packedGroup 6 0xd741a889f1144e07443f5915d147e0b8464485a527b6024418f88db16722ed45c78a6b1a33208453247eb990a00bc27a8bc90fd61a8a5daca6106a2289c1ad89f107362ed46b04d15873617a4a6c4d0f9a161d5e6d183b90ead342e6858bbf010e0eec2bc86a10619342e603857908620f5a216c42d0eaf368c0e08c07061910b69078bbf0eae021c216899a9a0b189c7de90e499f31cc43434cf78bde592259dcb3b164933d633880b699c747bc919956691d323a490884350aed171e43285c71ca112e63ba84b899bb17bc2a5928098f32ac49798a7318f22aea2eec953176e1a143f9840b0bb933665138cd78b660d5c8f387ed1bba20843748a5714c2298c535877b232a12d452d463d8a9618f404c858895a739e495b8ad288b70d6422d449d88aa1272669c4f523010a9635682a50d51332e1a79050997b16941ab83510a8114fe374822b140a14fa65cc2d90352142410248af862a247a026c6270bde267c4ce89a7176e24b44a687f704f623d42a58589115e199448f85cf0296013442b8375276117ee2fd8e14996b17a46374cb3aa125382653c39b11d5329633b80b699471b4c0f386c49937208462d432986a20ca2649c5f5008d3246171891e99070d4c63dc0b126a131066208d628c87190c8e64c79a32a2a5215fc0850b660afc8334c7785c20d048414b85970a2eaa638cc7102ca0022638d5bb02ca0442636c4f50869319e60787852179315e5db91c682af055c407497386ae25ca358cf3b184916ee35885ba989f02bc625d2f1018530d61a8897d015e16cc042802101d20afc68c80ad02f530ce4218c2498570d441968b6102d64b02614c16b017930862d991ee8e1716b43854b878bd62e1a60ac0b70b052dc621795130a7a1a8c0178b70981737544e1893119ca163461a8be098134a9c603c67328c130162f7872297ff160c2bb47238c4e349c87e41fb86aa1f12055c5a51046281432381090155062e31585eb0a8a2c044e18925031615820afc5b302be0d7c02d87230c1e445c0fd961315fa04341de808d050e19bc11d801b1ec92ff64d18060870f068c1c3890497e3079c19a4be78a5e327c3df85010536218a5e5c5a917b2007436a845d17012ebeaae805a8c1318240358ce0949318dc86f8664940718dc8d74047971a011c86348a186a616ac45043878faa0e1a4dfc6770cf255922e2ce510b8a1fca495c4ab12551c2e35e870a922b4d0448a429985323fb23c8c57d149119463c88a028aab0c442aa41ef82d207ba14ac0a9002d0456083948882031fc414a400f8202003a083c107001d02de05b800e80eb01d4007407980f2003a02cc059001d0106020800e8017002c08a41118016044205fc00b017d00260048110822f002408b40bb801202ea05ec0090179034606886510c9e2fc44df40d181a22ebc4dfc9bf22792ebe1f38bf081a3034422c911081a303445bcc0b722790346068801f007a00ec921859d26fa458c0df83070b7e20843f28dde81a32594058923507ce0f949cb8e7926fa19cc0f880d1001d06d60da823104661b9400f4b5f9c0a327a050c03d007211840504b5185b20744844497592ea27a2596c6d920f12c9e4e9820b14b52c8631d8a5c92eb27544ba8f0295b7017c8634ad387fa00fa566ca5d0a8a2962548cbff091929f65348a5b23523792527ce790b31292676e95930b12317c04d89d484eb24c413a8a5a9487274c4f8833f144d29062b08a58945724944da947c93b718ec52d498f8c5627e24bac62b13b51d268748a5a85ff00645ad8a472a29050640286a307360bfa03fc1411b46183c03f827f0e91258e144803081db15f431380ed2819256e198819722c522be092812d0cc9216616c8b268e1702c41ab80211d721c2ca194531812248020afc0830c2215d2076c0191551030e042835d00420afc06180ed216210c4828904b0615030e590835d0b6634640af85312786030a3ebc08529251f0e2d987ec8f2f17bc53e450985b20ce477a420583a222bc46b895f1382081484e96650a120b1a3cac0190bde2aa23b5cce9164912d6058835715d21ccc25a8c308e670cbc07580e9297e020c0bd47238b66016c30781fb01062f52365d1431eb11b1e337805a8d7b0d5c51546838bd6106462b465b804e20aa324c8f711fa22dc431883100522d4431685530ea911fe3f6805b0032527a232d3070ae215d49e9842b15b5116e042906685af16bc1a5422b8b4a191a06dcdd501b632b2081c05b1055036e312843d205902d602d801901b602d2079cfaf0d1902d604780af016a16bc00f805b003203cc3f48102843f4e1436241038dae040c41542198dae0d5416b40f3816a023c05781cb03ce283400c805b0b4a29a408480f3144e29ac53189d314b618c404d92152402216446c89c31b5104266048a26820708e411b8679059e0722079ca270b4a00645068a6b13a6296c04d8ca719d2480205ac08f00b60064079882b0f2e1e5405a40f3811e42bc02d86d70032040c07980b508b61b1410c84a50a6e20aa05ac0b5007d03ce081808f0dae42bc1aa833722aa02bc02d8019007a0794133936b204229a44158657059a1f0c1f580f3057a11fc4c741038dae023c0848103007a3e6a084d0af06aa455405786d7003214fa081c08f215e0d5419b805b22aa02bc00c8a690cee408405a83f101e6) (ReplayFast.packedGroup 6 0x53922aecccd0816198c2ae82009233271c4a689c312622494666913316e63e0448c8ed094833a0422f801d10162c7c40589c3138e24c44a68a5b0cc61614291843d0942102c520412f825e159e3638a6b00ee1b84337866d0ce6159c606835122c616a4048845f1d0257344e189312b45159e5358f292b9e159c5304a8f8aee129c7c885370c162d049c44a7d9b460ed412c867b072e19f402c8576945728ac2cd449f89e2127a515d011136928862ba857101062bf49954555810a1552474c5a5205a167c0b688e88a1314244af4a1180f215d2140c2810e2d258e9c58390914f0b6475f468380b6297434186c9a496295a341ca6b0cda18ac0fb8ee9138633945c78a6081bb1b842178bb301ba4c1204cc099012a2bc22c7c58f0116296a2c7c9590fde20ac36489630d06163c3b6801912b211b435294d114ba2844513476d914e47522c7c95929a23ca4532896301161a0c4ac89f10eda298c5108a6b0d1e1fbc00c8a5d0df249444b982ff14b226d44dc89d314fa2494498894d081632fc94586650a46031c2c792de94431fbc4be866d06a220ac52f8a0d00323ff452e8b2b136e37923b6cf2903062564341896314ba289c2a5846d0d4a1db2508c54b0ed9163e21e858e930300f401c8461189925665948a688d07022c52d8a6512c62b7440e80190d051db63138de519ba282c4da82e505c624c474e85848d07298c52e8a5714d21be483c8947176e35d422b41e59302079c0f285b901b2330a228c3570f85079680c81e706aa3144196828521b9022e4b1866d0d92022c5d98add0032207426e945b03ca2cac4db947c83cb1b244b1808b17661fb42d48bc48117258c336845115ba2ca400c81e509ba2aa453189630ece516c341876d12b228445158a5915f2022a4acc97b15e91db65948add003211445808a648d0713744ac8b2b173226dc3f98aad1442279c7eb8a8e88a3258c336835b15ba00645948aa914ca298c3b6876f12c62f2c34141e596522b74554833712c61b243b386770cda19e40f286c508ba2cc402f80592aca555c5a988190c1628fc2288a68966316946c38cd30aed079633c866d0b4a1b042cc95671cf2361c2bb81e509ea007446884349653207456ecf2914d52aa6794864d1e5229ac4b1835f06ba299400c89f10cda2b7246ad4af14011b2679486c88e0b17ac38246c994d6207436447e194f22afc55488d515351b260548a6312c61b2436b8a650fc22c064f88add8df2297c53490a714191f864b186c90fc21b5c3b6876f0d0727c4a2d8a690d0617bc52e468380421a9452f8a5d14ae1a0c2cd852f14b226d44dc82bf1ace25344e9907919da3be43168b68857f0d7415f4963aaf2299246ac54b1771227e60386910aed1f865328a630daa55b23eccf012bf51eae33d867d298e54245a085e520b600fc95e8d5a86530ca441545bb8cda16ea388c71116b617842f28517007d1c460858b308d272c1462f45819f22182a228ca6314ca452c5064277944e283416c827714ce19cc338866d0ae215dc6c8805f00f2559402c810908a2160435186e30dc24f6c64445818e32321427c8bbf006229a414183971195114613b8a670ce219cc2bb8079021201642b885e91b222834337819b0d261fb41b081bd1b4629a41e284510d3e28fa13bca270fb21eac50682d915ba19b453086730ce209dc3f085710aee364402f80792aca274c9ed8581039607444f8871103360bec5f4899f18c51c4637287110d4613e44b147e1944e1f643d58add141a19b453086730ce210bc34c869127b60244b7689d306ca007c6318dd3133a2d444f847ab9a1e301c2aa85770aea0cdc34c8cb5061909de52d866f14c619b45308a27141a2b7416c8277085e295c22387e1134a2ce46568a6b00323f9213bca27141a0b6456e866d14c219cc33886810aee364402f807900b2274c2c081d503a21f844cf899d17d22c1c17d82f916520e6c13b83c7035e0e4c44f8c95042d16065138a0d05b2274c084858114b6026c46a45818212338c21e8d948aab0c2c0e08bc906110a6e3dc87bf04e20a6c41b42ff8c4e18c447342558a964472119cb0119ce2fea099c42f0dc216bc25384a30a222dc2065c061003229ac2d780cb144e3034a7b86e10dce2ebcaaf40cb80c216bc530801914d60c4406589c311b233941198a5b1346550452189f103a2155451f82550dce1fb45a387ab087a2f84531866f0265095653095b119dd032e00c8a6b01960182119c01914d6018453088d9126208cc3188255253e274c7378cd12a820c444f88a4303a21602119c9311ade0c4400c8a6b00c2102c11985e90ade183c534863104aa10bc52f80cb13822edc3fb839b061a066c344425594c2295cb4c8bfd13a508ce530801914d60184b16863112620bfc67288d90622006453589d301365a6452b842b0b5e108c01885752aae09540db8a3f1a2a572c952830722b6290c0e58287011a08ca17fc01914d6021c30885750b6616bc4e98fa714ad0956188801914d6346c8ae8255020a0bfc1c94d1b9a3619f4b114255862245740189053284209544e989f11486192c04d967a9a3710ac7a940cb9dd2396c407867d078e032c262860d17872f0c2f24d15866e0d74ae589d28fd70c2c19b8a690fd632d668a8a66976b0e6c65a47eb8cda29843378a6306160cdc2f48f2d06b6))) (q (q (ReplayFast.packedGroup 6 0x262e1ef898b17f1307e01383611765252e297894b193d306e3f4857695471fa42ba421984324d0400f4633954618cc5184c0b8ffe22fa32fd51f0cbd037606e813292e3185c3a9842b12e12fbe4898aee97db02141ac81bf0615089621784f909e208947d049ad981226b25f0c1bf0dca3e825e4c6dd1f410276431809d10611ae6197881b066a0d3435f81f0840719c433996e482df080c01f407b8d7201ec006810b00722f240b78bc69793042c03d84090bcd2e96b158ba520591ae633d807a84070f745e340ff821600e481f8393178e03fc1e2407b8216080c2f0860f003220a408582030bc2183c9f78019207e01ec12c85c907360f1c2f48a6b07da29a43fb89af17060542101c07b02de05b4b1786b9040501ee01d807b02de042c1cc819902292f1616c95308d73042c1c9903f098a1ae407f8030977719cc3378114977319c460d428b84fe19ec145867d2a152b5e395872910ad2aae54e8ad70c4e00645554baf8baa174477f85f110b5162ea86858a972325342ae4b4794ba33444988b4706e12dee2f78b4714192dc62a5809b21ca24c41b84b5186760b644e189c1138e23645db894d212e33dc3fb913f07a638440eb8e22968f0b645a34aad92922ab25a3c54b22ee247c43883d5125e251c4e0820b15592cf6182830304750b1e0fb8b3d214909c613882c6967b1dc459e4371927a26d44e185cf0b9a39241b84a15942628548e88a0e954b2a5c5528b9113bd2cf60e892d11015032e0658b2185fe296a388cf910e212bee6768a6495770cc4614832c910b19dc33c92ac8a1b0b8457b8e49079a3b0484e850d110a3cfa2d5c5ab0b312ab64218d6317d926ee3ed899f176e433a460c673182922fe7d081bd1b4522962f78de50fee17342e7827b09b2047c39d48a38ce619c44fe4317925a3c8c5c1880f062e21ba446c5eb1501217e1f183931b9a19ec0834607903a299a2e4c0390076258c57d455b922e12da272c98f1252573a226c6071d2910fe3b4903c8823168c2178d9087431d5c2bc8431208e0c321c2c71b20790bf60df83068537008415f42798b663bbc68481631375015e1a8805684df108c2b841cd903a22f20c2cf83039a1ab4285844c82570e6c80540f184e20a6c16288c11222218c25b80f10c5a174206ac35f010a41448b789a30aee2cf406a40fd8c4a522c7a74053820220aa024c44701360cec583892d240231f421f969920825a42000c2eb0822316c09581f70092238c5db83a105b62ddc90f87f704f2139441f888f123e03f40298001030a3fa20d7c4450d5904ae5db8fb881fb2edc1d087f70092238c7348c1f030a1724029c049176e487c13c83a10fee139442f88bf10b6228c41f888f11c60b6c0d78c8b2b3e014c07e803302a62292039d5bb0b41012616d891f155a2fa416d83a105fa2edc3fb812b243e35f428f88e30ab6012455d872b04de3f341c281530b9203f4446887700e60d243378ac8957701242ad812b09ca20fc43c8aba955b2fa416d83a105fa2edc3fb812b1afa147c74c855b00922ab455dc0730692299a556cbb707421fdc90f84e50822238c16d887310f2222441f8d6904de3f3455d838507a2172407e48a59a6e39a2328c54b14b5104600c8650811b104404681828ca32c8452e451f811a2edc1d087ef03061be43fb424d964a0744a54408d96a2238c5db83a10fde0b6c70b921f0fee1c6427285e9011a1a04126819b04f23634337885f114a00d40fb81af0df2061468093d2849b2d440468bb707421fdc2f48b4717d20b6c6be82fd00be093436d83371766250c17585750b66042452d8a570cda18c45308261888e302a126cc69011b297c5db83a116ee29745db921f2c2e0e843fb85e90e322d445a38be905b60dac33d824d05fa017c2bc8d870aea02342d784351eca1944a99802d005e2ab496782030a3e473c1309510849b2edc90f83a10fee19ec6b486fb09ca385c5bb88e305b6068c42f883f117e223cacf867d008203f401983d1049a39a20f9c33b03e639225a8cbb716a255cc5324b51976e0e845328a5f1c0631a25a3cbb70fde0bac1b58bba88232edc1d0841096531fb42ba83371be92c865db8dc0889f107c76b844e963f48d486c8eda960316bc6e34af9a60e58bc81f902316a52bd621191ef0aed09b68238307061a0cdc02f826d0fbd149e29386290cc50256270809518c12b761cf959e817735945b7816d0175127e2d193c3177a15dc6c8801d2aae00c422a849e955b080c23085de954f1f6c5bd87be95131d5c9054a4185ce21ba4ffc5770cf610d207fc143027e03fc26594e093fb01e42bb49f9851604fc01849efaa121794b60871093db296c5908de0931f3a0c40548bd825e20aa341ca430acf19744f88a2714c256c4762412f94d6159c097866f13f222f4925866d141a1a0c4fe898f13da27bc45389fe8d072994236868314c522f671785a90dc219bc794801d06c219b45538a89150e290467288bc954f1b843378f290b5238bc00e866d06c22a9c4928ce5117a2a145f748bd8d5210f445e9110954f270c530880b0c562a9c520c9c31bae29724fcca6b0dc204bc3378f2913f2290452c8aa98bd629724fcc12f0cde11b45548a5914ca17ac4fc8683154d2aa63378a6b1e52492c2da812f1d021b845358e3b1386271c492893119ca253452c855d0cda) (ReplayFast.packedGroup 6 0x8141fb802911fa107c6768ef3157e32b4452420582b2270c49291b6832705644e3894d138624944e08545004a17fc2b085ff14d62edc3f9862b0a8a23d42e684d90fee09ec2e7811f0e32102c42b8d8d1112064c338887100820dd407d91af19250566535862b004a0dc43368024811b011408e80fa80cf28a46c78a30804b009452b8a5f23fe29ac2ab8025040a2974494865d00ce203c59095cf0bfe02344d788e1136a233451f8061144e299436781012b3a316c506892b027a0562102c06714d617fc2a2862b14be295c6c78921171a24944798947136a173c33287f30fee052413d895680cf17fc4e08bb7011a019c52e408d8aae1fdc03089292b3a040493840678bfe29ac4e08bb722521bec3fb87f304f6271c4a688f5138624942a2862b0b9a173c26c811f00ce363c52b406794e633b439d402594d6155c033806114ba18ac106844d004a395c52d8a610532297a012c0671f821ecc535855700c22974315854508da17fc51f808d136a26bc4dc8b8311e62534405880f108617342e7850702a62bbc438888b00a203ec012811b10da199a046c44d011a019c7e0855700c229742a290c90c961ecc5358a5f14c20814506835d1bb9192e2ab806700c2297453590c9073611342ff9129041a18ac4b48ead141a203c33e83c70c960e4c12c902b22151136106806714d6155c0308a5d0c5611347568370889b3f043738a6b0aae018452e862b0bfe16d452d8b9106e108360338fc10dce1ecc535855700c22974315820d0d02113488f83710c5615144e08bb711ea289c5308a0d114e2292226ca27041a02340338b0f14d6155c0308a5d0c56113451f8e5b0cba298417089c313a627c446c833e889b18ac2ff836b06e227045db87f32192270c492854519661584271931686e319bc774420d94be0234033820d14d6155c0308a5d0c5615142ff869d05d6289c4e989f106e247e4492844d0ac6095c035885a8d3b019c2ab806114ba2cac506420d9f821b9c3d98a6b0aae018452e911f14c2297c2a28a0d040a43244e789b4840b0e9c51389f105b20ce40d4891f0409019e33686d5011a155c06b846d0fde2c8441586a514d6155c2ff810114b6297c1068543125229743b2869d0cea585c8948a0b141a29444da8067205e3a72046cb47011a596c4b4408d8aae02344948a5d0a8a2d1c50289cf138528165488a6b0aae02344948a5d0c562d1cae68a05165715142ff8a929523155c046892914ba15145a38b2b0bfe1b2c33a8a91230502365a38b2b14d6155c51f808d13822dc4315808f14b92dc672d8a6a968f2cac2ab808f141a29ac52e862b2cb61bb42ff8b8b0b52274c5138b7114b52cae9438fc1161e29ac2ab85ff13a6289c506810100c222d422f8b21168e296a587c5570bfe462c52e85451527274c5498a2692d30bac2ff8b2115cd1fee3968921124e24944378b2b136a2f4c17787fa827304e40bf424392d221bc380870305ce12cc2568243161d2cee5318a65144e29844f882e116751d964978931171a270c666856308261d925c8c9c31722271a6b9c67512b132ce4e088f5138624942fb8563023a173a047c0610cea023a5aace1d04b2542438b8b4129f923162d286e7181a07ec00e8b59151e19ec3d5867d0ade02dc65942378a8219ec60a41c986aa15f455d8d39046e07245b08e25078e2d52436c86d1ba114262848cee858b23141624d719dda2ba4312843d2d92202a6b6d2a722c5357e26687169ab716d48e14d5992be261435488ed04423a6a133c45d104240b49dc88d1102a099c00e4d57831e07c2699cd3328b5354e2c78d338b4a34cc6a984f50a8215dc6aac67d044d354e00c91811a4d353e598867b1e4935364a5881a9a9712ac42b496d91722bba2e2c71d12da26d42e24d47826a31c26a2d2c12ac934ee33895092cd934b64318ad6813b1f6c4d3894d134a311cb7084db083a027447b498d91ee10723ddc6171b46183c99693211a59116e21788a287d30d4c8b283308103006c1ac808108b5059654f8a9515360fa42cd898c82bb3bc43ee40eb82ba059407546498ed239443818f190f7619248194d39846e0a1411c41639cea11ac230816301d534d612c910a971306a416c833905ee2e245f4873904092d662d7867b0cea51ec33e84591af202dc32c803907ba2d625c8c92512622e42699d1491b0e160c20195548abf45242af8d86843319e410c4d278b4a45246c886209a4b4b444064d23a49616b426f802104f21c2a690d3450945347649d929a9a3706fc371835b046e08ec155866d222a32846e94d158ce2337405b87e927b532de0fa882301ba22f25acc16924b5252e01e803908c1162e3ea8b59125a162a19fc33f164912c63aa8cb709c1091e123824309611f8638e894a81db03b43f04d098c4a178c740455f8abe160a67fccff116534062d28c8b09be339e3388cdd816e458a669d55714964b02251c42f0946129c288916a997b4e9440b88190a4115562d9835d0aa92fbe5f784b6996b1dc4326428185024b3259dcb3b28e50a6e14d849b8b5e126a072c71b01c9327e839865881bb009c411813301ba007264ad3450265322e64584291979322e4608cbc99133e0c4184c0b8dca302a45fc6e517ae10445df88be98fb02146d188031851314632792b68b6f00bc2db4c4d836653ca614c3592789)) (q (ReplayFast.packedGroup 6 0x17fc93a928080cf15142ff8067136a166c51b885914f1019e2a2892510e20b64033422191e6403a0c3c045008e006452e85450bfe29943968a2b178a4a020b2c06f0afa03a40228047003229745048a19142e4a3c046c5450bfe166c8ff872d145626d44db8bb7250225540c38ce51a825b8417284130836001c41a82211ab2245c57787690c5a12dc505406f81d20114023801914ba15142ff87ef16420a6406284570b761ecc0b2806f1412286450b859b0e5a4a144da89b7135e282c49882572dc2162c282810f10cd01be2a285ff00de26d44d789b9124a24c4479894d0ac6438c7c090e50b9e19945b9814b10e230dc755808c80df166c5588b8700dd05965168a131f16059222bca5b01d229845068299018a2c84023801914ba115c0238d190d020314023801914ba01be2a285ff00de2e345db88f518ae15847d1804f0b9a0fdc7b5406f8a8a17fc497894700de158c49289b51ac63e8c6a8406f8bfe251c497806f1aa20e9c1224457a1fa324c49741e58c662a5203ec07d124103a6336867503ca155c0748405964201142ff912906e337f44da4299964201142ff8ae681d30a6402380e9064316a422e8599102a25ea165ca57155e298a14cc04703ca007407486d50b5211744108b8083cb07943658b21008e079436a85b50cea006452e85450bfe19e433b866d14b644a44da89af13722494479894d197e438c2e7928b00be102c07785230e1e53820f2c04701d320843368594814f1b5c0f24045808e011405385ff104229940a489b71a8219d433689730b1e585c48540a7808a011c0748e770aae011c02280e90596040400c80a726ba0a62053c7a30f4a029c01f42cb859639e41908351020222cc71280d10eed0c869d28463270e16820a4d5d50cde49c2074c047008a03a4410801914ba29942cd845681d3011c68c85ff137225345908a5b0cc6148c3328047136a0114297801914ba15144928561081624c47cf820113aa10f436a876d25bd01161888047003229742a285ff01d22c84202882106420dc44da89b7135e26e4492893111e625342b185cf0cca296c5328527008a05247cf8f231afe277c4ee872d2dc10dc61908047104217fc93843218aba1fa420280e9008e006452e855709ae490c1b890c907360c241909163149635121b8c681008e20840748b21003229744da89b9124a253453283710489135e340855d0fd2011c07484050aae16e42368b21003229742ff84d7219257741cd83df21322fe226bc5450bfe26d44d78925126223cc2b185610b9a173c02284d707ee107c08e8eb311ee21c444482dd05ce273450990f701f510162ae85b5080a295a2ddcd19008d10160748b21008e006452e84050bfe2084864960114c910162ae85b501d22c84023801914ba15142ff85570fde0e6c4108a6519da25244a3840511ea017c2e7874701de2fe4ace42458a8a17fc8648d0d136a26bc4dc892511e625342b185610b9a173c29384db19da01141fb8149083e3acc47b88891222218c04684b70ede09145a4455d8aba011c074844d1642006452e85ff073616ec325959d14be2fe4077900f11e629944d7859a8c970e6c00c8a5d111632822ddc39b008e2c8400c8a5d0a8a17fc2dd894714ca0dc4676892111e6173c0778bf90c9656722ddcbb70cde57521b8c39b1642011c00c8a5d0a8a17fc5328ced06e23f5c36489d28abb113402380e91642006452e85450bfe43244da89af1372249449888f3129a173c5328ced0b7621bc028869d0c96157234ec6811642011c00c8a5d1fae0b7433390e316e6136c759466793b2492c537455d9426283c370855c8c970d4449f8a568b77011c00c8a5d089a16ec50683510a8a17fc86489b5124a158c02f888b061516ee023801914ba03a45908545089a0bac5328c37147e0f7c2dd832f012215142ff90c91a1a26d44d789b91ade24944988ce511e625342b08f81298643942e685cf0a4e136c1fb8a97152a052482a8c608b770d5434e40e9808e2084023864b01d216ec00c8a5d0aae199ca7b869d06a248c4445c19b0d7729945158a5e8d3b011c00c8a5d14ca297c50689f1035228aa333c5bb0b29192e2dd80470b5220842caca6524da297a14cc345053103a602385ad01620d5c2ab80e90e16131e2638eec81d30d5c61885ad0162596c6cd859501d116ee691844d008e006452e85bb1c5e0d4453289d3141a19bc7eb8a63124a26d48c945bb8cde50bc226c821008d0a662ab87ef1621040635e85ba811f202c33792b4808f3f042ab804714ba01844948101147e316c336808e808f29ac2ff85450c56011c1b58299170623cc40785cf06f221ba14cc0250bfe24844d787f72bba0e6c14c404794d618ac2a28025062217fc1068921135e1fdc1cd804706e3283414cc351166d011e2ff8a6b135e1fcc2ab87f704f62514490862b0a8a3f040128fd7091a385c1ab8ddd14ae471402386651382437c750420d970623cc407820d1015054e3158b8311e6203c42192270b9e054c612420d908617342e781530a0e3092102c7f7194e173a0c9c9c7129a33b45378919141d047e08f8a6a82b3280c431411f94ba29944ba862b1fae1aea012c557004a047c8c58a5c823f009433685ff14d605644e08bb70fe618ac2a288f50b9a13643fb827b0b9e047c4e3894d1386339401286810326) (ReplayFast.packedGroup 6 0x180c302855f1642296c22380492d32380466d88c91262075c1ea8b2913860e9c6078b1880fb00a452c8071104201f452e87ef03f6298417580e7011609da073ca2705b2295c0148a590dd2486c4e98a6b05d6042452f853f1642296c8ca844700921e1c66d89af128a0f546b493b6811700a452c8a2705b2295c03886e92436274c5308a6b05d604240458b2114b6111c0248e010cde336c4d7894503ae298c1ea87f71f2e44fa045c6e92436007c53580ab0abe160c337930720462be434c82cf174a0adc11a407d805229643f780710dd220840fd8a2714c229ac90d89d314ae0bac2f7862b16f62d4452d8ee90cde14fa038ca610fde29940388a6b0032297437c80e900fa297c35d859b0e5a25540d581a3035226d44db89af081627c446689311a8223cc0458a570a5e1d6464e8417081e365c3ba877301e1022e52e87ef0df200a452c94f71602596c513833713a60b64705820b2502296c77f8d2709a6216a03eca610fde29940388a6b0032297437c80e900522964175807d09be022c64a8942811729843f78a6500e229ac00c8a5d0df203a403e802914b20bac52b80e70116348c2a040e9805229642d785a514ae039e59089bd14b501f63f7807114d6006437c8a5d14ca29840148a5905d601f45908a5b137a295c046c42f04ed01f60388a6b00fa022e00c8a5d14ca00a452c842f14ae19bc531808b155d01f60148a5905d609da038c7ef16b9019e6c38eef201a2d4a027c02914b1011e33c86772dca09ca022ca5714b6209c5304029889a29940228029089a19bc2ca4045805211340748045286e2af2022c44d0b1e00a40748045008e006452e871d232626dc6a093f1009e1d6453a404f808e006452e9193136a3394014804f0afa019c0748045231a51cc0468a73116a27ca014c029009e15f4226806701d20114023801914ba16a45ec8a61144e27c404681d114be4204370801d170219bc21e858f14c61abc67285c4805301c4062804f01ce16a40338bd9003a011c014857d089a03a4022801914ba17fc5308a27011a297c3708b8108b2512c03e839301de403c9b6893c81cf11340748a61030e1652038c9d300ce011c027857d089a03a4022801914ba2984513808d14be42040c34029947e113403382eb008e006452e85450bfe155c01480c501ce33b433185270a5a04649288a0b136a26dc4d78d6f124a25bc47985630ac2173c3aa83f701f203dc038814910e621e4418883f03421a1a08cc5ff19da019c1ae872d14ae076c52f4029947e013c2268047003229742a285ff01ce33b433185270a5a04644da89b7135e24944b788f30ac217342e7875507ee03e407b81490e5a090404586fb096e245c0f28028848315142ff89af11e617344da89250ac20fdc3aa824110ae244475784b6848315142ff89af11e6173c07c85cd136a24942b083f70746079448b84b718a64c8a0f2c6810bfe15144d788f30b9a26d4492856107ee001c0d086ba82930fdc20f88f711fa24444318029096e1dbc12087350e0504662968523147e013c226806701d201142ff8a610fe63ee49388fa5144e295c3da8b17116a0b842d486e127ba007452189f1094a10f412640e7928e2edc0a4407d87360912027c07d008e006452e80451642013c51f8545023101f603e804700322974033844d164215142ff835d0b6a076c9388a5b136a26e44928931129a039a03ec0e9089a2c8403e8a64817f28a453a89f3299e29da027c44d14ca013c59080e900fb17fc585404f889a019c023836b16420bac022801914ba15142ff8557009e02fc840807d0ac2350c4978931176e25246b18363295502fe226858f008a03a45908067008e006452e85450bfe44a44da89b9124a24c4672894d017e16d41ae921929ca039e87285630cca024402f817301cd02fe2ff8e732251013e05f844d00ce011c0228b21003229742a285ff0aae19f4337804f053207942b1856100be102c184910b061a454c0178259051a1c5c93280651f1210020f2c44d008a011c00c8a5d1242249449689b503ca166c53240bf84ae19bc02382570f421e7c01f83e30aae019c33e80451642013c14c884b072202fc69a42998aae17fc1cd83710fed02fe09c902b02e202fcab2404f80ce19f422685b514ca0d7490c899300be019c023836b16420bac00c8a5d0a8a17fc2ab8563124a26d46b192512192013c98b4257889a1fbc0338047008a03a4590801914ba15142ab861b0bfe5bc412b85b521020d743ad91292c2e1fb47ab89b52502282c8b989250952125424c84fb22ba391a12bc44d00ce011c00c8a5d0a8a17fc03e856300be095c1ad830b033606fc35d4257808e006452e85450bfe019c03e856300be15842058b21003a205c6578257053219cc6d28395125e251c172c66314b6148c66382008533155c20242578aae01145908067008e006452e85450bfe1f9ca0c892f1bc101f62ab8b21008a01f208cc48514b5019e50680471042019a037c7a1149d019e08c806f00ce061e3379436823301bc0338045008e006452e85450bfe046454941659a5e274a08cca65250e19bc1608a2680df03a45304067808e006452e804501d201bc0b2844d14be15142ff8557030e019c37685a904ae0b6416f8a3714561fec4aa819b2dce2c341af801b0232374c902906684af011c00c8a5d0a8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc42c8397047a299452f8b4d14c5216652e80ef0222173c2e4854b047a2a6c54c8b4d1529212e4e1883b9ffe296a033c82314ca208c03b884b100a0edc41d806710b120ee411858f1075212e411858f109620ec42cc58f14d6448452d484ba29246042129124907740a44e247ed921629923dac7df133a2e0c0d181a913e21fb43da865d0ff72eac53547ed933a21bc4ce8b830aa2154c41a8a6b0f7718ac5d5880b14c21e147e58a3e8f6b26745c1899f0cea079c535862b1756210c40583c714c61e0448f86790cee152c77f833510ce02dc7068a448f4b0ed412c87768f47368c0fe44ad895a15d23bbc2cf05211db6297843e8d430cc49019162874315e41d084310d420f5a39ac7732565121682482df090907660ec8189000a31d2387c6750cf219dc08a80b726fa0cd2364cc070d3256da358c5a308411a9e3ab8431230d1a76339866d040645941a78d6c8c9319c4add4633869e0f7c5b68bf918e20cba30dc2a50f161aa2302c08528fd107626d841c8c0720141cd93d08bff252cb8345f3900a16ee1c882591b4516d616f88388b373e4c6a8459582460be22c5c7731db1160e19a867b016d01ce33e867b0e2a145c28a8073072d010e02188348abb180c3948d128a631cac1d189b088c717a42b884dc843f118c10f451fa06a4d7412e8e788a0718643dd426f826a00220fec26f03f903c637280f08a0301e4aab836889af09bcab044b7869e2f3481590ca895b288403c449992c6123e6a38398890b153c48f4483800251d222ecbc12ac102062d880812d55116e04b886288af0e441cc83b718e111366a38390882f20ec44c423787be1e645ab846b02d208da207c99d125a26946a08f7d0a02368481e44059f2227e41cb44018c4a3a04983850283fb15c42ba842b03f90fb64d3894d02b21ac21cac60f0cf627ba1b8cbdb02b22ab2121c91f05d2090a1b1d3d71a590a664cf8bb7051b01346f24277928616bc1b08c07084109ce41181330b5e10bc3ab857084af0d844be424d9ca20bc42598648848b16c422d424188622a2211bd2d7237e0cd20fdc2030615070e0e18fa083cb0b6480d41db8ce624ec0e18bb90b6d05062bc805f0281073e2f78d1283432b0c9108de4830f12b42f985cc82b3269c4a6899d170629220a9ccd900c105269138781157904662c0857502a615da078c1bd1f41039e111882b03f619bc33e81592e3a07141f6803f0f1e0b3412e81870dda4bf48a382350fa6120c24795670aed01f617580290fde29645308071009216bc37380e714b601f4b2d8223029217a437c80f1177a15d47f5867d2ace5564b1584791c3a4d6a03ec02914b201242d7807101ce296c5308119144e208403e414985d600a452c85af0232023451382d90fde208416b833714d60d8411180ab029219f40ac83c7038a0fb45d4803f176e09743fb839b030f542c5ad8c9f2b7616720acc5810aea15dc57c815389ea188409b8b328293289c16c802914b20bac531912914d626bc5db8b83175237546eb83c70c4a297457c8fea823300a452c882114d61fbc16b85af05d607ec1ab934518b628fc4628a6301e204645db80da823316bc37382eb0fde44a43f9842f0e3215dc6c8924f0ce63e847c8816f08722d6a078c5e90df22ef4b68857481cf00a452c87ef009201c441082d7066e298453586e70b5e11b43d9857d05fe039c07881fb06ae4d144f889d30946297c0d48119138627044e38d6f119a33945db894d1f8e43ccb329439233e247208cc311147e0bfc5308c0f1086203c6ea8c2514c6022c52e86f90a96280c0a9894481e300a452c80490b5e01c44108a6114d61fbc16b8337144e01f451382d905fe596c4e9809b0a9a03c44e188d91262425c9008cd12082153c57940f1acb6274c51382ff181e210c4058ec71c1e218c3378a5f01e22edc70b919f2d1d03c604d88d7125e48043538e6e81cf29ac3f782eb06d6316c28f81fb1382396a024ca61005229641758a57009216945908a5b088e039c53580f1147e316c28f892f1382163472d880f01220d541e3832e81e3039c0788a5d14d6295c530802914b201242d28a5b088e2c842d989d300e20464b4c8a270116298c3bd91948233274c53082eb126e24c446f89c3181e3754531808b144e042416c909d1c021534579854f1b0103c60738a6b0052296402485a514b62c842d989d314ae2984175854b21fa30145bd8c2d1ef624bc49881750a3e270c61940e7904201c2024c071104201244f88a5714c21fbc53580e714ba1be431580f114b6152c87e8c05185a24bc4998931029a2edc59c894919ee1fdcb32913e81e301243f78a6b14ae00840738a5d0df203c40148a5905d601f433e8a2704f208da078c62b14c227c40148a5914c645fcaf78dd70ef6289c0e789c1138e22c48ca8d17176e253452d83a91bca09e456b815913a5039e0248a6114d600d451f8a5713e20084038802914b20bac03e8a270116298c3bd919514b6036c13c89530a8252bc20188c114bd036e4af89c101b5022e03d867d0f1e1eac33d8a7b16aa4c1a03eca6114d627c403887b300522964045866f14be2e241d3807c811727c453081d1067229ac531917f1ac2189459089670b3a237c298407d867232e2024ca5700e200a452c8a6105d61fbc3748821243629ac0fd89d30212289c16c807d0bd2) (ReplayFast.packedGroup 6 0x15c408c854109e213ac1ee83db0ca611a41d843258fde083416880651c4e012c194867d0cf6023c02885a50b66194c234801f081a15e47c8858116820e5c1ee803f0e2a1c4c192440d809616cc2d2802f0cf613c4275856b081a53843f49163065e1ba48eb838f0f8e1c5a206d0ff01662d041d8c78f2a350196025820d0fde19f433d8a6b00a229741d88b2100ca0b44715840d0b66007c22985790c4204dc0a194e1072602441e3821f101d114e025867b2ab25594018916304b20b3c37484050475103602587e91c550b4602582d70b5e1b9c1ab9345151d0196025820d0fde0ca433d808f086a548416b93410b5e11449a2811907ba0f6c3c7803f0a6e12943e9806509020b421d8c04b0cf601443f78b59182a349a194c08f009619ec3f78a5d0e321d0c70e8de5135e2e0c1948b59224a349a194c67b14d62c8433e880f001e0f1c3868398841b023c3f7804b06a20b5c025867b00a219f4af9955d16622eb4329846922ba083405990f10f1e12fc192c5350a410836459838b29c1023e33787ef10561fbc028804b011e1b6c21789430b5e4d142518f270a72349a047ca6b14ba18ac36d80510096083460483551766023a106c04b0db6014410685a5181a0aa60248a0c841b29ac52e862b00961b6c2288051041a0d4433991630122334c87f8309076245743ae84310af213c410f880b101e1d9c1e387d319fe0aa45e3421f938624c48728a5a841b01445358a5d0c56023e0248a19011e2dac50a40518cda01420c9c9b512621d22028ca5d14d601440c987ef1bca26bc7e0831106d6087c59085ef14b6152c106421f80961b3c22885a502321b3c0258bb307ba0f6c192821f007d064e3f78328823f226452e40ed8bba036a028c6752c2d012e1728a5900a203b445688230b1e01dc025892914ba17ac08f881d14d63a044058a6117ea296c0c58919032622f450b411f81da24a440e84ed14d503b649480511046012c52e866f023e19d40768d5b103a29ac740801d14b256c443c40ed904624a452e80ed078e0f7c2068a6b1d0204f448d8f2f27fd03b6411804b00ee24a452e881d14d63a0409e845301da0cb41ab8f2f172d03b649481cb1e5e03b2229ca5d027a20cc048832f066a0d5c0e58b9704662982206c8231252117c52e83c707be29ac7408811027a270c48d893127fe536cac8818b14c104f654d8a951502223444a8a6e823f19d449480510096297433e881d0fce29ac4ad811f01220f1c4918a5a823f012c4948457065a09740f84051903a014403b804b0cda32dc3398d1481b315143158bf5141e2b7c4ea40518afa208c4948a5d01b211b406b811f0b1e2074535862b027a060452c85eb14c2151440589c31382339443888f5201e173402886a90a0a0fe474d413d81b2035c08f881d0b52012c4948d7925ae19fc229865908062ba42899334823f03642d480d7125219f433d8d79016e51ec22c811f00720f74083925a823f207432c40d981b2012c3858077104624a452e813d103a29ac3158b3f1386271c492894d023e05f62f58a58823f29ac52e862b023e53e209ec929027903660258675114a1fa406c413d903a29ac2768a5881b319f433d8cdc809724a41aa903b05ca208c03b840d0c3e207402588b50fca03640fa8dbb027a007c0a28bd5100a00ac42491d6828b0ed488a91d681b30b9430f8929103a012c33782e501b2596c0a290ff0122103430f8929103a012c45a87e514b201dc411903b06aa29740be83c7240e4d0c1c982d323ae4cb458d8493092e14cc9f9803f098602ca0beca6b2892248c4e189c715362a5c4a686ec828b0b9406c965b081a187c40e89291d02012c45a87e514ba29642a28a6b00ee208c81d8355065e0f1c1ee944921e205f44e189c1124a23d4337853315fa2c6c55485630b9e017c07781448a6720141da932d222a475c29984bf09264fca06cc2e50c3e20744948e81009622d43f28a5914d601dc411903b06aa16e406c866f114d036606c937506564d0c1698d5d23ad22d6172861f103a2964494804b14d6208c1aa8dfb29ee229474088a70122208c52e85eb145e22d41e3832d039623040768a9a918317ac5fa8771106629ba45ac5eb2892248c57248a794ba0d54661832f03960f1c2f58a6523da28ba452c67d0cf602dcae1947a8c3f0d544948a5d0cea04040f391d526a248e41e3809114d6248c2768a80890f117cac842e5809e29a2025ca6b104601dc30f804b0d02137c0fa86e30ce63a04329845f167e29644e3894d138223d44e18931124a40ec52e85eb14ca173c2e685610cc6064c07784a90816148c0b782e5090e1482025c04b14b1222e8fe824c809729ac52e862b10461fbc4ac807714c217ac40589c3138e24944a68a650dda012c08f85ad1ae11bb653585eb0c560d54b2d86ed19e6199452d8f9f03162772276c02914d2208c4ac8a5d0aae13b44b986d501ae3a04445835526a2024444cc83314b5222e0148a691046256400e887994b617ac89089c3138e2494498894d199a102c17240d78daa040406b44ed805229a4336882312b24d1a025c02914d2208c4ac807706d629742a28e8109da44844e189c11966249449888f50e0a17ac0c98ccd1b1e173c209804b141d21ce2018571184215e242cc05b103a3a044118a6b167e270443288f50b1e17a440186190a06)) (q (ReplayFast.packedGroup 6 0x360c55941518012016c534801900ce012c1a883570b5e119401580f3246615d42f49129135e2e0c9a28a6b078e4e2c1938e750b3a0542079c06706a20d5c02585af001211940158af5268a01ec33f95090daa40fc1ed8327007e538482d856f249d019e004805b0096006416b80510012012c03385a51766517c8a485771b224c1c07984070d6a46b428d8cdd052a3e14b4e923281e7012c004807b1c7240b41ed962e80cf012c004805100ce19cc336867112b611fcab280f30ad25872079c009009619cc338950900a2016c00c85790c1a18449838bb110561d746c6843903b5019e004805b14d22c84025801914d601ec03386790cee542407983c707b600fc82d81458bd2047e78e912881e758345e3406780a20024025807b12b6019c1e3832d032e19fc960845119ae0a52033c00900b629a400c8c791642585c0258a6b179e36744a889af07361a1c34291290336102c2f48ca10af24e6c38840518012016c534801914d6012c03d934106aa43c402883c700ce11445d9801f164220ac0799351179e26bc08f85e9260e296c1678a63047635d40de814514e5047e02883c700964d041aa800900ce2ecc00c8a6b00f643c4228801f01e64d445e789511986065c02d8a69164213f42e0855720b60414a84838b0ce221ccb0b95af0336047c3438a95028b2ac41308ab2823f42b45398a7716ce2d3c34540f3865643fc69c946a80cf1ba436b829480a340ec1aa8009009601ec18891d5240e0cbc5e39509080e02a471c815321fd002602883df00120d5481d8c03065e019c5e38c71016700ac09a8b3480cf29740338a6900a220841ef800906aa0cbc048804b18064d0433d866f00ca56ec8b2956516420e645fc801f11e20e6c08f85790aea102c3f2823b033602cc3ca8e370e5a03ca08fc39b14ba17a4059c7f7136a24c47458a5a80cf2074028400980a2207400480b300a20f7c2db80670286039471288b318e20e6415881f10cea2f1a033c3df206a2fe409b8c71066a0ac40f8867504c5002605980511042012c28185b70cfa19e403380e517f207bc09b800881cb050c1e2406780a20f7c7128067116502ce059867d00960144059867b103a0f7c10c86750cde55742c081191b0e15e42d780a1230207c4713898a816701441ef804b0166039408f80b70806452208fc11f2b7643fc201939a823f0e6481f8bc71b4a3532072c051009620741ef88b3065e0d5c3f481188167014441083df0cf202cc19a8e131bd2496c09a81ef001102ce028881d10420f7c0258067247238941ab85810166361c05e40b3ade205b49ae4067832a123c6f4405194ba012c535805114d2208c03b80e5016619d433b8959028a296c08f8219106602441488f9100ce20141cb8393050642da033c20d00a229a403b804b0166071c08f80e505aa19dc52e88230cea2564535814514b6086441980910522017c1a2912113862334329839b076a298c52f87a3141a019c66a944c85ab014453480e5009602cc33b820d00ee047c52e88230cea2564535814514b6086441980910522017c89089c3119a194c2d78a0d00ee012c0e383450cea019c38c880507360ca2148c04b0aea15e4a7085af0d2a1fa4402838b065d08662d98a10838f02bc10c411f80a229a4411804b016619d44ac814514b6368c13485e914d629741b5811e828b012c07280b30cee19d42d280b716a6167c96b8efc823f18ac2a59121138e22742e685cf129a20cc332866302363aa426a888910ad02ce10680e500a229a44118a5d14d6012c0e385a51d020a4405985e91006368c12c9343072e0f1c0779449138223d432885ce8167012c0288a6901ca08340e385a5052219ec16a80b317aa2014aac86950af102ce02581c70b4a014453480e5041a0b54148867b08d21f943f485b3003e194c535932d028a458c04890ff0166559408f8b41007e15e43b384bf09de14820a2c077104640ec0a24291809601dc411867f10b221cc1db9718838f08340288a69009603940e38027052219fc42c93aa8523012c0e3805114d2039410682d514d60a4430b918114f90a46025867b2076009c16a88230aea15c4aac956517aa58ec66183c70712072ca24951113861d9c67286ab14c1071e0288a6901ca083416a804b00ee208c53581c70de611441a283250cf60a444528da30aea017c7c895592aca2d045ea963b07360f1ca2489c3119a2834194ca5f19aa27c2192c04b00ee19fc201854110b215c216ac04b00ee208c9a085af038e1e8c01582910cfe21cc57a84b510b10a461da874b04b20a4432f82d4841b0144534804b00ee19b410680dd128616bc3708d20841b012c072866d1a020144534866d104619bc5358e812c8503963398679009601445348503104629745358325004e4d047408653041a29944e18ce50cfa29a44118a6b0096256403380e528590c965358a5d0c5601445348077104629ac10689c112a619f4168ca5f13e229945068ffd14c5083633e8b3e811f57bc53540658cf650a2028c7ef1056023c535805114ba01943158a5d14d6585c8bc89c110164bcc5318a5d0bde29ac6ba89af170637545304065811e01443f7804b0cf6083433e80651c4e0b442158f6509de30543298469064a0e441c9825d2b7658ea192c3dd07b60ec2168c065009608343f7867d0cf60144168832513fa) (ReplayFast.packedGroup 6 0x16940458577086a0ffc4744067801e019c33680b480cf19b4097800f0012289c5348a5d2c2e379403389b4825f01440138009144e2074535800f1046163c02d898f1386019e50682d91fb62972028ca59005229a440e80510012289c5358a59005229a403b8823125229742a2800f141a298c53289f102fa0b643158ff71c76297c4e3812f2c8d01460048a6b001e29640148a691046163c03b892914ba019c0fa84e51d0205f4028406794b200a45348009144e003c411858f00ee24a452e8545141a05f49a382d92cb60592007c06714d200a40078a5880cf003c494881d14d6002451380771046051403389c3141a0b645668870828b193400789291cc9019e33a95cc80a300244e3894d14ca29645738ced2cb6295a025c0771419003e03380510ece012c33e81450cf6003ca8481070e26288c1c881930bd20e6c5358e8103b6185c68b8a6883b74cb4310419380a219f40a2867b020e288c535878f0cea19bc0c980772abd064e33e867b0432051402c85750b5e007c033950900a2041c5118e810af2102c535804b0e260e4400486750f1e19bc3b38a2725fa1fa43f2898f154a374c4e182c7282e359c4fb8d3f13e5054e40589c502a335043f6414580a2012c67e406780a2012c33e80670cf6003c67e40678cfa014402580670062022c67e867b00b1019e33e804b04b205140338d86828b012c70d83b504b200bc33e81450c41030627c84f680a3012c33e805104b219ec33781530726064c06095610ae207f48c08e27009619f433a8009032619ec10c805104b203040fe855f08d215d4ab295590cde15c48c084ef02a61c540a8825d103a194c0bf8521035f05c401f40c18cfa064c0a98051001219d438a815114ba289c2d280c1104601dc40e8a6b1a12573450689c305b23f6a060c04b0cfa19ec0a980c1041a5382060c5a51642012c33e805102a2297433a80090b5e19ec0c9821900820244060816d028e206c5358009144e296c2a585890522248c49982e3062a0f4c5308b39035e295a0c9c04b02a60e4c1cd867d0cf601440a88a5d04b217a40a18da3006229a40ed826129c2022c048846b103629ac0c987f68523152c8fd858884c3014402582591b46054c33d820c83b7012c33e805104b2368c0a98393028600c433d80090076076c106d5f30c15076e07394e082a70144004867d0cea19bc33d815114ba0964513800f00b20e34018910b0116076c27a8b210aee16bc2d9815283b719f433a80090cf601640288259001e00c4045866f071a442c0a88a5d144e08642ba85af1642054e52d8a0d0a96204c3c8415184ba096403d8c45260e00fc28b8bc280a3012c33e8051028b19eca5b4051809619f402880678cf601641cc405180ce014427c84eb0e2d01460258067224e0142033c5750af216bc337951080a3012c018866f268618840a2404b8012012c1c781670cf619f4a848059001e19bc033814500a2207457e8617038a357a028c04b071e19f433d80590cde00240b38067028a003ca8480510c4212fc9778716828b15d42bc85af2a210146004804b071e19ec33e950900b2003c0b3806700a229a433a866f289603260648a6a80a3387438b8051099a370c275857880a320840e2404b8cfa19ec02883c700961c541cb8151028a0e6c33a8009144e208c40e932d100629ac2748219289215e408489c300be283446691d282a3012c38a8397028a4cb440184e92291012e33a80510096047e40e811e8097012c00481c5028a3d7c6d18151007e05aca11955915fa2f541c4871682a30acc5ad8b1b0e2d051633a8051023f29a4079c07d1419012e33a804b078e00243b3871300ce0e5c1f187af073629ac4118a6914ba17bc8f540e7811603042d98b430431022e2d2879c80a319ec004867d0cde57cca70816b00a2019c04582590712442a045c3970e2e4bbc8ae4067944642ea028c715072e457427584e90af1012e004801900f60fc402582b3072e457426292ce809719f403d8019078e00240e283f1217601442f085e50996086433a867d072a01ec00c800908c2157c2d2804a80a30064535867d072a29a400485e9260e19ec5ad8675073632143fb8e7d135e175c5c1880f164216945a985992dda45ec025c0e706c20b5a004c04b0012006402887ab0cea183c045882a80a30024025805b00ce0d441ab811f0b02014481f93070a510146004805b009603cc028806706ae0d4408f8581166243fc19a81972a12100c60d411f80ce0d44004805b14d20144079835700960064535807b078e0f6c01f811f1f222cc459081451545047e02d8a69003229ac5d2905b0bd22c8408f405181e6019c1a8800900b629a402580190cda322c0a8805100fa50d20a8c6710ce654245e3894b1a750146004801900b629a4025866d00a203cc0338351191619c4339950914d601ec1e383db064e2f3c01f94e1135e416c2b795590bd21d743fb8d8d0736076a079c067268a0d5c1a8800900b6012c2d7846500562bd407986730cda108437095090b02128c1ed8ba481e7019c07987e702a103ce004805b14d20064033804b06a20d5c2d78465005603cc91985750bd244a44db896f0aee102c0cc81970cf20604b0b826914d601ec1b583992c5e0cd41c890ff0b320e6c14392b7087a59ac01f87670526345c31b863515de22e41258703157a))) (q (q (ReplayFast.packedGroup 6 0x4dfc0f581ed07de00840b080e30cee5b92029c0190432081c02942198cea016a103c1fd040e19d405440e79262039a103c675040e082661a8c4e83b717bc0ed4207840e024410c937f041108661038c27144d081e52e90e5125e24c45db89c3040e1fc42c78a63224229ac40e8a65132229a2103c207041319b43ec420794ba0bfc0048a3f144e274c2a58c8083fb208c049c09314d1070e41180770b520d2a0c9c99319a6458a0c8c0270b4a1f120a8c0011381046e50680492a9903a603b8a6506a2298403b811b0032297440e86f914d20b940748bb3113e1bca0a1c58f0595046e52b8a6100ee29ac06d8bb30de6343c41540db94b2018423e8a5c80ef29844118a69009e036c36d8009147e20845d98c5b06a201da06dc82314d200a452c8a611046046c4108a6b0286054406d961b14c50546534961b2c2e177452f4143904201de03b8a268237002464d8a3e8197002451f8a2705c244b47608f2114b501de1888009147e01dc0658a4280ef002451f8a6b062201dc065c0c318b501de188855f0bd2274c3d98009147e0f341708a5713e2074419f80131c46236c46e87870f0a211c4a682070412280c13840678622019c52d80258b4a009403b855f0cde05142b78d550a8101de9148d4e80cf2074410805194d2163c00c8a5d14c6299438e8150804b19bc41086f31766353c0a28d5506c1003e52d8b2114c629845328a570a96448a004c06714d2003c02d8a5d004a296c2a5805114c2298c5908009144e01dc16c881d1d7e29aa033c06700ef009403b882314d22c840148051001e00245138a5b14c2283452c811b0032032c53589a314ae3b1c4e989c312625a6208dca0d00a229840078a63004a296c03b882314d22c841b58a5d0df2152c0a18a5721fa1c8c4978bb711ea45e42e787290236592a0a1c82314d200a452c805114c2003c531802510421b9c2d78a6b05ae1dec3cb91530946585a03bc02500a2003c0048a6514c62984506807714d200a438e8a591eaa55040658b8f028629720a9c1910921050e8bc895e81db25b412540c98b5e1b84251404b80525532012c02514be050c00780250096208c5349617104229ac06480ed14c503260288a608097050c2d2800f0b1e012c0288009144e0324534807702a62984506850913e1054e0128a5e8193003c025802500a2002451380c9003229740a98ab3156a27ec05a8ab082a7003c02880250286012cb0b80c9003229743f785a50b1e37944da8d6f0d0a102c8a485770b6e01f40c98c512896283400c849f0332070a064c02500a203220a1ca59005229a440e80510096009403b800f001239c4535404b82862834012804b004e054c00780a914ba29a42c796170b4a2f640a841c3873207bc89a41538286012c2d286471419050e025802714d2019e028807c809729644948a5d001e00940048a270a8a00a4534882300ee163c0258ab314362b1c16c85eb1a5e247c44889e1130a2e642d6921916fe363c449404b80a229840148a69103a0024513892914ba1514535804b05b218ac75f404b8052012c53440258286019c4948051001e00240a98823104229a4535802515061de20a9c92914ba01440078009144e163c1728077141a298416c8153151628042a28cea82a729642a282c08287019c060c1f505c902d64c88d1f28e5022eb7693da80f7208c0e640678ce219cc03385a5001e01ecab28575011600ac0a1869e811701ecab2808b0062534c03d9565011600c405a85a50aee5bb400486910b4a307c21d40b580f65bb4ab286b1003e16942ba85770116019c028800f00121a6c23f8af9174a2ec4b8e82ad0d3208d41b0407b80ce1694028800f00122d4c2cf94e10a36555caac807908ce250c37080dd00f60064232882b04ee1d44078407b9f3a16dc31082250182070a033c5a500a219cc02c95bb0d622ffa028c66d00a202d4033800f2c2e29a4411805b0b1e3c4452e881d14d618ac40589c31ade04bc53240518cda00240a988210d9e014400781fd14ba01ec33c821904462ecc23086770e9d088e0a986770012019c05a836100a21fa403d800f104219e410c803f104654245ad8b2f13fa389c32b91452301086601e86772a121eb20fec00f016a054c4118a6903fa1fcc4da8d6f00ce298c52f89f1295e28320fec15310461b620a9c1fd103a003c0fe805b02a6163c05a806714d63a0440589c31ade0b420fec08914ba054c53480b50012289c52d8de50a9626d467d8a0c82a7003c0a980a914b9054e028800f0b1e02d40338153103a29a46f289b5136e35bc6a081fd041b1b2c13341fd92162dfc50e88d51569054e02880b500ce00240a986cb04ad054e535800f0b1e18ac0a9412f93e2161c53140b580ee29a405a8093105502d6033800900a2312c03b8a6900322974410812f016a17bc007858f1642076e52b8a630fc22992097c0771042003c00c8a5d14d2002403380511896289c3368bcb2c2e45e44978b2681cf082c4e940bb9396082c4fb40b58cda3c040a2406780a2003c03380770cda55043f88a692c2e02d42c7815114b9019e02880af001e0024097806703b607f405d866d16de088c44280b5137e56ec07387ad1b0e24245ad41fd80a20024415866d0a7d076e0288067025e29a4057800f0032297441082670b1e19b40c9d61702a337940a889b6828b) (ReplayFast.packedGroup 6 0x298a05dc05314c100960298a6100a6001c0048a3f019629740648557005217ac2a28a691046163c012835101761a843668181240638941e3816b103a0fbc53582930c56573433089c105d2369c47a900f0b9a03dc1fc850515e102ee1a8802914d2208c52e80531b7620747408a6b2b9a270c4e3894d0dda2992012c00701962974064802914d2208c2c78545001228fc51382e110e2270c012835b1b7620749fe8a6a804b032c52e80c90a8a001c5138009147e0b84448889b10d62ce4437895110e2261c0148a691046163c00e802514c6299452f8f7f01761c6c3dc8685087a16a46de40cb800e014c0048a3f0032018402d8a6b2a820b5c19b8351144e19741708a630ef6582471140c9800e00242e080c9019629642d78c0d0dce02f440e8a6928b617bc32587f9136a35bc52f86870d0a066c2058ca1269e38aa05ec0070b1e0d442e08053001229ac31595cd1386339435586a9039610f45b08e25160605ac32c902d017a064a065d54114b103262e0800901920d6caa08dbb13ae117c7488ba2819327c451381d1001228fc17080070192197452f8a631042163c53286ab01961c6c4af85510aa6238c4329167169a0bc42e5836f079103265218009147e17040038053044e208459d40258fde208c4ac8cee800f001c52c8053000e018452e802501920b92065cceb13e103262a28009147e289c40e8a6b0c563a92012c007027a009402980070cde030c044c06114ba05f40308a5d14d618ac52c95cd1386271c492894d182e1c12012c00900a6001c0308a5d05ca208c012845f0cde557440e8a6b1d0257344e1892519ca087c0488b9b1166072c0f183ef02ce508c02f808914b6158c54382331515022652e85eb150e2fec545402580a60d446dd8e2f2ab9001e0a28053004a001caa0801d011203240738007004a5504521808900a60024411881d14d61974065944881cf29a40c5801914ba20842f78a5b01ce26d493840e781ce289a0c5cb210315022601285af2a82001c0298009147e19bc0a28a27148602244108a6b0cba089c33d867d2ac257cc98385770e8a413c12589c311b2091c530424b8dce002451f8e5b1b6218943b38b632059091e1708b2513e1089e004865d14d628fc51382e1148629743158a611cb61dac4f84145804a19bcaa080532ab9022601285af0cfa135c33d95f3028a089c04485b6844f0024971910a828b002451f8007004a55045218053103a159c5354025800e014c0128247004e19bc33e955d044e0512123c05314c2014c0128247104620741258a6b181219ec13088ad04cf095c52b42618c4a3a0ca9995f320ed095e3b8884b2b99092e0048a6b00a6197452b94491386299453087711075091e0048a3f004a20745358823000e014cb0d8682846b26f45324025800e014c012882b042608d40c88076846b296c0128a6b00a62c844158007003e08d44d682471386339449886e90393007c53089d314ae5a642238a2715da0722123c0530012396c4078a6114b6295c1e384471166389404881cb209a163211acb2100a6001cb0d818a845329740298a61044b270c4988a5b21fa295a0c5ca6b00121974521818a819733a4065421394d60024029833706b60d4403b865d1642062e6c980ca804b014c00c8a5d1042062c1a8802514ae299452d8b21165a152c13a89488317062c0cd88210032297433786bb14d1062e6aa830a800f00241ae800703160afc3e185b3010a155440e8209004208a4187934f13fd082604285b306ba1f0c15f8009092a414418592e50af5062e00380c3903a0b92049ca871d222ada003c0070aaa0b94003855514b2014c5358007210215548c5882314ca297431595cd138e25341044007801228fc53586fb00a6024c5fe965b14ba18ac0618a271cb6270c4e089c51262339447a8d410316208c53281c31d4a15442a9854514e227d4542828f0ee20bd447688b12b423c6476a80070ab6081a0e1cc7d2c59062e535805317fa2974315965b06ba29a43e280290b5a16cc24340c380a62ff452e965b00120874109845f018604f641182e4818729ac3158a652b9a04f44e189312b22536c2f5818b145d024e029955d06ba024c5348029105637740618a58812700245138053012628fc535829b00c2117c7408ea48127002451f8a6b06ba014c10e81c31056289c532829b00c2297431582351c9a2a1a029c0931046014c33a858e80a719b4029422394d62974315880b138e253452c85eb1ad5081e5d785ed0ba1014e049882314ca014c0498009147e081c11192f10d7a20745138a6b15ee27144e38d41129a242c33a8224846b1514752422580b621ec4498a5d0bd61762111c0930cea014c4118bcb040e5102104c5eb182d081e33a8093103a29ac029882304122f2c02d8a5d0c5607f479a898283fb242cb628a5e82c31c0c12387008127024c0b08a691056006452e81eb8cea050c5324161a5e2014c0fe8bca80a7296c10382e50cda208c532820714b2081c0f5857d02c200240298a5d08be0bfc2f58a5f0446454c00e881d14d624543b289ec8447014c52e864d0daa208c3f782ff0afa35cc43c41eb8afa081c0298a5d05fe29642f58c1712922494b7593ce82c3081c2be805308be0bfc0048a3f103a29acae0881d104619d453592f106ba00240298a5d0b1e20cc0488b611166)) (q (ReplayFast.packedGroup 6 0xd7c0148a571602030a014c019103a00940108a650a5e2c840038a0d001228fc53486f91d61009e02880270cda00a2022d07914b500a60048a3f0042001c0078a65144e28344f88a5f067226acaa6402794c2001c352811e804b001c0048a3f004a00a462d4025804a009c06040258052009c02286a5004a0084044404594c201140148050808b009c01280070012003c5138021147e00a40228a6903ea2d2c532810914be29645068a5713a610640368049124223248ba8565084e44042fe8f05073a352a024c00f14d6002451f8b831e2e36c2022c027009d00a60618027804a0084532802914c201140138a690cb6006452e8675028501160148a6100420094028801914ba014c0f58a68805300940038a0d0afa003c5138009147e1a94033804914d2009c62d4025804a0114106800f144e00a44f88007141a008453280450b5229840388a6901ba297c65a8508808b030c012402980420094403864d000e29a41908071141900960038009147e316c01280210cb50096012800f000e00840048a3f144e29ac62d8845021219742d48d890cea2ea448f8103159900960108009000e29940078a6b0cba36240308a5d0c56298452c87710a8a1982007c007001228fc00780290b5253dc62d804b004900a60128557008a018452e85eb001e001c0148a610e16016c06c811b14d500a6012802914d2003c0fa8355008a008440e80b4808b001c506800f0d7a274c012802914d2011410c8a5c808b002451f80070042009400786bd0202155c06b804500ee00a453485450bd62b7c315864c80ef287416d9598808b003c35e8101004a155c06b802914d200843638a5d14ca0084337858f000e28342f58545000e0d142ab8009147e0b6c4e9848d14ae27c4036883d15be249c2978b93034a18a43168d41187e1ef41cf8252804b296402d802514c2003c01086bd008a007446880070cea163c3368a0d03fa261c6b7812e80b7008453240258042299403b805b004a1a9452c800f08da01ec00c8a5d0042169401384df14d234cc6a9875880f70d5405885ad098d01de02d8355001e064452c405b800e002451f8c5b004a11b435280070235009652c80252682295a012c007004a1a9402d800914d25674010800f0b4a510c00c8a5d0bde2ddc4da8ce514ae31449d2807714be59144aa840b1b2215dc671900d087a3b2a03bc00f08a209e42448c4880b7008400785a5000e002451f84df1a460074099811b18b50096007802700a5003e0078009147e016c030845f004a0b6c010807714d63a0475195cc80ef003c061405b801e2964007805b0042012c053805080b7003c02d8a5d14b200a410c8a6880b7003c0be800f14b225cc00785c108be002451f802505b60592012c0071419003e0038a0d004229940048077004a01149a08021000e003c02d8a6b1056057c52e8e83044a573202dc025008a008440e807114d1003e012934100f601dc0128045268200840038a6b001e01f452e805b0c1e19bc52b80fd04ad01f653580210c56099a03dc009147e006452e881d14d22c842f7800115b101de0128a61008b001c0224057815e2982012c025000e283403e8a6900a720740284025804a01460048a3f000e316a012c021000e002451f802512e619b41a2881d14d2299452f8ee71419009640e86750042163c00c8a5d14d22c840ed40219042002451f800718b6208c534802914b200940038021008b19b40e3402194d600244118a6901560082012c82314d2001c0794021800e002451f8b21141a054472b400f800e29a49a082a8800f003c1ae8007104637745348021009d001e0078025000e126c1044007801e014c0038009147e018452e8a5900521514534881d14d618ac7528a27043a023c59f81cb13862d8449880911ee2296a012c0530042018452e817d00a600840308a5d001e2994012911f012600a4534881d008a29aa012c02105ca014c01286f30042018452e8007001e29940628009147e014453a8a6d14ee29c405f870b0cce0bfc32696e901222302028c02114ca014c53080db0c99009637180070042163ca204021801e0afc2d9802103860352007c00700a6009402b835b001e01ec03b80b50152009c02840a9800e01ec03b80a9004a297452b8a59159a05f45318a5f14ca1c6c62c40bb912629e205ac191011101ee0078057104608ac172400f80ae009400f800700a6003c5358b211dd2270c4988ce500f6191c37485b9135a072452d407b800e014c0078a6b16423ba44e18ce5004a525203bc057004a007c3398d1a801f0094003805300322974410800e80af02d44108053000e009403d8a69016a01dc5358213031600245908ee91382270c6728a6314c21dec11480610d5637e40e58c7916c238946158c0700ae43fc581874708d64b949a784cf0bc502d603d882b00a6298403d8a69003229740298029004a296405a802500a6001c074800e816b29a400c8a5d0bde289c03382ff046a295a03dc81d001228fc03d8a43000e014c411865d167501ee0298a61000e016c52e881d00f6208c68780bc80f7001c411858f00b60094411881d0445009601280bb016a0d444a1807b05c902ee01286e106b6550417e81bf1c420b9205ac025016a208c13b82e4816b02ec00e8025000e02d413981cc816b289c534882b0032297453289f1016a) (ReplayFast.packedGroup 6 0x26744d3892d129a01c429185370cd200fc0b980ad297e03ac0b8407180361bac03884a5007610f469482c2824b328c336840702a9047e28e92550f620aec19a411b8b4214446178466823302c41a9833080a35bb40284007800e1402084c0072801041e0038aaa8207001ca934101800e26ca07ec0071fdd005e003801681ef001ca7440f3800e4ea2074c0072649039e0038d0281bb001c1b340db800e0da206cc0071059035e0038ac881ab001c1b240cf800e28e2066c007159d032e00388248193001c41440c3800e2b52060c0070b7902fe0038a9c817b001c2df40b5800e287a059c00713c902be00386f68157001c56040a9800e1bba053c0070de1024e00386f4811f19d48d64089aaae55846368576809b01345d0407d8cfa00641a6867b016e57cca70832f0612059c9de407788b216aa026cbb700322974ace8b76809739e440c8df68067001c40f8a670cde006452e86fb0f6600cc52f8a690df201dc175867514c201f40258a5b00ea1f6c8f882ef009a32ea025c78d26ba147c73c839b00963a1c637407d800e006452e8807144e423c16c8c6f1a261f741d483a70e6e267c4d2899d10ae216c48f8b39160e25e477f81d511da1ab42858e110f1501ee20c8c3880ef19bc52f80330f1a3e6400c86f914d20dac52e807700f647cc28f407b803229a437c8a2718d6006452e836b14d21be403b8a0d0e6e1ce433e91f10fb60e6c1d5899f134a269c09481251882254c5c68b39129a1894314862d218e19ac40d8a590a46512c33d8c51008257cc0398a57061a14840cd843d21da4a6203bcb2123e21f6c4cf8bdb22f2358c359404d8e6e0132019c7b30cde3e6400c86f9147e29a452f8a5d0066289c03b854b0aa61544566807b0fba31bc68989a5073656741d283a30e6e211c59c8ccb0cf6215c58b89d32be623fc41888c306120c341a6819b13e206140098ff280ef28fc00c8a5d100e1bec03b8a5900f61f746378d13133e26944ce83a507461cdc47a891f1672290442b82e906ea25e441885d307f212bc30d407b866e47c41cd959d0cf657cc18440778fb630e44dd911d133e106c209837306ea0db44719338806728fc00c8a5d100e0b8488e8a5f147e0b8403a857d0df229a437d85510aa60b8418891f10fb60e941d1899f134a26745db8b39160e379439b8857162e21f44bc883103aa23b4356850b0f164f740198e1106460d0c052407584aa296a038c6eb019d01ae45b88311a6e43b2030c007267a299a02bd6171bc9014e00683df0032014c01c8057066a384c15881ed07220e6433f81350221015e029803d001a0f7c00c849905620ad412d923926ba0cdc02b80b70b26100c01084631689015e0298019007a0f7c24c82b500ed014e00c83df00a6015c0cc806080cf26744968e8a80af2f1c033844c80a700341ef8019066a015c0f381df178e014c0f7867f01660442029c3df001a0cbc1a6833503be01ac10a91ab00a64b5c73c823700e21182035c7631c323d12029c3df065e0cd40f38337001a006452e935d00a6585c6f289b517b61f7c010405380a62b0a02bc3df066a003400c806b0eb601d40ca8057073205a43e0935c80eb001c006806b0eb61d8c38c83df065e0cdc19a801914ba201c5e381f11c3203bc3c9839126ba1f243e590610736189496b8e7908c20d3c181915d003a4bbc225868f09ba0f642e7893d113a24944dc87f50ca901ae1ef8335032e07c435b86770d7e04549ae803f0a26013c67887d2801b01ac1ef8335001a37a481a82b11c32098c13e804f07be0cd403a91ab0ce22eec01f879926ba01c628987d2801b0f7c0358335001a0654158838d178d003602783df073204d4035833514d200643ae807100f601f403a8e79001a36bc0c7805721b61a8c01d85a10b3a11ec233407d800e29a40358071026a1d74077839b07be0cbc19a8019007a00e470982b9055607b4088935d00b21344312808900fa1b743e6869108ce167c047834f22ba16fc3f584fa811f001c00c8a5d06d231244c487f723e226bc1108a8c80fb1f4c35184ef00fa14ec23c859e81130c0468e407d89de122c29d407b87be0cd43398075057201de4a5935c80eb19b40f84071800e04d43ae80ef07360f7c197833500321ea40f3834d23560d4c10786a3078a102c038807501e216f408c40758032297440389890d1e1fdc4da89af124a23cc2b08e910b9d01c673c859d26ba168423d8799182101ae1ef801900d6123c1c8406b8ce60f7c00c8067056a4d7467a894a80cf2f1c131802b18e101869f1805680b72fe481591ba80af0e44137839880a7001c3b38ad5065e0cd419b958c80a301d4a70404f800e20ba025c25d07b60332024c5610ac601ac82e4029875e09441cb40278b62128a012c5b114b100860038a66801f0024a709509020e00fc1ed833503da1964843859c8013065c9c58334800f002451f8007001e289c0128a0d14b62c8401089d3013607cc535801914ba20748728a69000224ba010c02514b600845328007141a009c0078a27001228fc0148a6b187627040008a692cb6295c0248a5902be015c4138a5c8093003c513802514b6002451f802914d630ec4e3894d004229940138007141a2704b2d8a570a5e2c84334812711c6270c498865d018a36242a19133021e19047508d31073a08fc1bf4029804e)))) (q (q (q (ReplayFast.packedGroup 6 0x45a45e6902b06120c341a688ee846f2bbc489870918ea0fe46564029a41e19e40b281570cee00c40c2810900525b944df8101046b15fc0a8803e846709240d181d510d108ae300877e808f19dc02380b7020108a60b48112844f01c4aa5818e844b3c3c6c296030315088e78784e91eca54640c583d7091604d46c542218b622f7a10fcbc71296062a10ec70f0cf24e3433b8151030a05ba10cceff10b5084e1a7899f133a2e344968cbf0b12017c04894930662038c1088d56827b08341098a0d043204f2031c06320b9086638c804f25a6059e1f29373007200f447287a10cfa19ec05b8cdd066a0ac48b48717032600b42758113100a0c0ca70413d84260834506871925a602e673c88e5017219ec33e95f3016e538435c85a102ce4e941ef88170a2a044c015896a817304f4511881721ea02e4197834d0cfa07c209ece7910364e949ae867d0cf602dc2d0859d08b2145405e828112d604f4b728c288427207c0198b22841f2a6c54c871d153d083610686750cda207c96940478cf219dc1a7916526a2011a106c6750cda2c8a104c86511ea1f54383837b0ba5081662880170b4619f4a25932d0f461d2c2f941fd91ca314400b85a3274a1e8c40d874b1cf2560433d819283eb14bc60e85c30cd507ce3be8b7483d7267c121899c83b7152c34941d1a54600fa0e6c99f05321ca48bc40478cda011a0e4d235056e25920e3c2dd1201070e338869c834b170431041958b821962005c5c10015045e2e081168223170408841938b821332089c5c1022506462e08652831f179452e418b8bc229720c3d57514b90616a848a5c8307231c52e41658c2a2972082c10514b9042e0858a5c82c7183c52e415f898229720abc61314b905562648a5c82a3191452e414f897a29720a6c4cb14b9051e2628a5c800b00140c2408d8b4602320a2c7570741006600c8632828715140c3413d869e2c7a08cc3b3085904260178bb080ef193c03b40ff8b461272075c34d078102b62f58d8e802f185c80a40119d0e042419b8a0d0692274c0088a6103ce005c53287db133a2e0c63d8a5b015a29ac00c8a5d2472152c51f82db223902b663d8a5b19563f3a00bc1091d0e28340088a6103ce0d244e98337024a320c3c9938514b62c84535899901d6050c53440118022005c0568a5a804b3ba45354017802e295c3ed899d125a269459c90fd1846009452e8785030502b6506834913a63a1c08492fb02320f1c09e4025804a283400b8a570fb626744968b83134a2ce41a481090622111c6d590fd18be29742a78019054a29ac0ab8d7e8023005c35293d9004a0044506801714ae1f6c4ce8b830692274c743810906220cdc0568a69103e29ac07f8a3f101e38341e380a31db6296a07fc7db133a2e0c6ea8a630e82269c4a6892d06220dac33e80ff0cc61994292814514ba531c58e828b0f4905166e78bab0f0e053461240ff8bd2531c52e90fd1e9605f2056c025002228343ed899d1706267c1a481090fde000451f80ad14d60dc46ea85e90df2298c33e94c6815b00cc0294025941a1f6c4d28b390692274c08483370c4a2c8405885a1087a2bb41984011941a005c52b87db134e25344d28b39187e35044cf86a50692274c74381f7021229942978025016200443128eef0b42296421e917b1a7a341c2388475082a0054427885110a624d444b80ad0cd6053c0bc8be70046315c39f40ad8bd205f4038c5df14b900460848a0d0692274c00b8a5714ca0094058852f0fb6269c4a689a5187e1a947438337183a33b40b985e900e210f48bd84750022337c07185a70b2237c40be85e314b901c6506801714ae29943ed89a7129a0d246768025133a2e0c35289d3021231240be8a5d003232a2012c7db134e25344d28b3914b62c846d58c23024e30743ba8773029634c200bc6a5141a0d244e98e8702120cdc450801b14b62c8401280170dd61b9452e8a6514be152c3ed899f133a269c4a98b8d125a253482a8589012201c42d8873280e329640be859a804b3a1c0848a0d0692274c450833700e2078c07f8091015a00fc5908a5b0d4a00943ed899d125a051c87288e681ff283474381090692274c4508b2114b6006c19b80ff00760b0c2d88a59028a1f6c0a38a6b003229740be83be828b03fc5068e87021214dc1a489d31142296c00d8b210fb60cdc01d82c30b6229642a1899f133a2e344968201087a1284205856505da21ba07fc0711d0e04240f1803f141a0d244e988a116421a9419b80ff0fb626745c18145065d051e6888a64828b04249d28ca881ff3a1c084807103be28341a489d311422c8452d80eb14d21f6c4cf800101fe0f7451f40ff94d22edc47a8001147e03fc52e86f90a9608120a1c3c707ba120c51f4071941a0d244e9833702123a1c198814318e622843528091015a00fc012c537160a2c8452d8f23004a01c20a1c01b1a7208e44508b2114b64dd486e87db007a4e744ce8091125a3c8c2c68a59087a16c4a3b413d9d0e04240f180b10b4239e4b1587db14d62e1452e41338bce2972075ce8702120cdc1a489d3015a03ac9a88a6081d7207c35281090692274c056857d1642051c7438311066e29ac0518a5701d616c452c85430fb6267c74c8a3f07ba0cba051c7db088e26744968aff01461e143c38ea681d71bac639801b1142296c0b18b210fb6) (ReplayFast.packedGroup 6 0x40a03ecc5112ba512c73c93b91bfd019e2d184d700ce037471e4067903e168c26b867901bd002e2ab833700ce008413986170366015400588e5103e342c03e824104de099c780955708da0fcc33d92d301520f7c9d284fd14ca297c52d8a3f14c209dc03a82e716420272054c32f25825bc40b6881a80fb09cc30b833700ce00840d980550016342c40f802f002e1b0c03e8be326e619ec1698a630476066ca6f407d804206cc02a806704e6005c00f800b103e185c19b8d0b0d8602a407583df07ce0f9403e93750cfe0cac9cb402da66627a2005c1b304e6053c0058017003e019c19b802100aa185c01682611a16043406c875302d631342bc8425016e2f8ca7094e7022505fe3c7930882d70c140b5822f2aae102427d87cd0fa22cf20a7c02103660154139802d00ce08c447c400b866e019c01081b300aa09cc30b824104de00b40bf8279078e053c199958b03be555c138802d02be12ec0058191035d053e016809124e609dc113814f08d6062a13ccb2128a509de590827714b509be30b80c104ce1172120c26f018215d20d9c2730c2e019c19b87d7010a332c12081b30af210948b294e10276038c10883e884ef2c147454275885615ca120c2730482019c3eb8085066e57da139c02100ce0cdc8238ccb06120c1c04380310376015211dc01f015208ea138c97101b109be18485790856411a133c1df157504360b18067066e4f1c00f82610766411c0868579189a3d9421280b700e20cc40f18234821b0434113816b02be555a130c3370612096e402824f810e08c65f280d8807300e4088416b83be05ac903422f8ada109422e8be303be05ae198823102d60ab41f740678042018411793c716420cdc127826104b629ac52d824700ce2392131c3b9185109861308061045e4f1c5358a2711ca0c4c03a426180c208bc9e38337049e008412dc8070cba2c84621424f87664142123c7db004108be21b8020841f1dcc5ba41dd82b6472a0d8c62b1a9103fe3168aee817729cc05d868481cf297c969868481bf168c00b80d3208e06ec186801b80360202069c75f041d006e62880170a7a006c05380e701fe034c506824f0041034eaab90471c79006e00b85a30036091c82381bb01fe1154720822f060d020600b8c51103e14f42d18d650b3a166422a956501a6006c0d88081208e56bc70f96f101bd034e0108d65103e029c2d1859d0b321154ab2843d002e314429e80d305d6021482381b71c7a00740748337064e129c09e881b08161d9c3ee899f134a254c59c86850d522ac2069c24f1419006e015825b048e1674806956500362b4c06981b103ba0b24118425b88aa2bd400d8e40849f3d1c4cf8a6512a604ba123c8151cf20b244bd8247049e19fa123ce7910322054b0f897b0cfd083e0188da30aea04fc40241d79cf2168cac0867d0f4506967b2857883431b7c27f4107a66e555a079c67b0cfa0612072caf310ce4a9444080a481af0f4c3c381d71a49033e33d8185072d033647684450d5d032e4058ccf0cc5030e2a287db0bd6317205fc14700e102d6b70888a81671f6c8d88c47133e26940d181ab11ea21946a096e1049902ae082818e812b152c89088430c8645647be8b6880b3189c04a4027804e302c6858059013700440104059804e302c33992490ce255645df880507361b9421786a30336342c02f80591962283202cc027181619cc92486712ab22efc685866d00b21b9421780d7019a02d4083814111922e0c6648246804f026c01380ca813710bc5f08c070af2397c3b0402791ca19b402c8027141a030c0d2809b016602ac2a58a991536083c3ee899f0b8e344a059c66d00b2009c07240ab8136069450680ab144e014c0d0908281570b64841409b8cda016450680270186239406b80ab019a02cc05f854b01e6014c06782d90136247c438892f0b8a3a2a079c66d00b202fc2a580f2834b19b402c8a0d004e030c47281a50a96096c059833b144e014c079ca3f1f1a03ca12dca0d069256244f089e300a61c7451f8f8d243d069605f834913b1009e372866d0036009a0d0c2db147d030e47280c3153e279c2a5834921060b6416d80f19476014c52940e5957a2afc4ef871d0341016645f85a30ce61ac433895650b3a559c21e8059085e228c6038bbd00be104407286e501b223945068e79034a1ea401784f91c4e018434f86a31b12066c17d88cb119e2b2c5618ad11672341a072c8bf0b4619cc35886e50ce255942ce8c0700b2017c2178bbd0e32008407886a301ca066c06c8011141a1a7c73c87a91b122e7212bc1850315001e003960a84a302dc3d49362848f181c535411d8a8a173480784b3083e047447d4051a78610a42d393c322de13d40d294f5026e06e4028423d86120c340df80dc837b201c06c86df0ce6095c31282351baa0b344e08865048e08f40b28157100600c40de82510eed08f6402818f265a12a427387090fa608f415d839884af19cc12381338dbe062c099816502ae19c426796790062143c16781e882df19cc1238b5b02de08d4888813308b245ea076c29f01d9090e0b28242823304641d98309060e40ac11f41f187be19b4338867322ca0cbc19a835303e20ae42ff4255810a1b2498242538e421c7a125c66d19cd091e33881848487055c018423f872e2d6c0a940398072054c2e442398766)) (q (ReplayFast.packedGroup 6 0x3ba435586250396554c0c54045988651bc3128f01034a01c2012c3b3208e0ee401c80250ea6185c0748f01271a15e411a822300e100e63a98617028e19f433d8071016e15fc11a817f29723da2016c00f208e185c1d980210016030422e8181004a1f7c4ce8b83125a295c53589d3147e296c5908bab079e152c8728bd118020262012c6170036037c2ba401d801e411c010800b003a2394012801700fd00960079047004a007440f88e501d20ecc1cd802100161f8c4d3894d005a297c4e98a65144e295c51f82e1079619d4530911d007205dc0fa40398a5e1f8c4d28b391a82267c4a984d30072433425c87b7200e2c5a01cc4d3154e1ef43988b1709723e62016c7e3133a2c1c4d28d41133e238c4a986fb11ca134c5138a6514be295c51f852f1cfe0b841bf838103120a7407c80f500d6215c28c826b0f7d009600e881f001e411c30b80e90042009400b80dc804b297c969820b188e3c04647401d801e0ecc010801d14d619745c29456803b007400790470766197430b8021028e513c038401d801e0ecc82380210016007400b87df133a2e0c5358b211cb5007600783b30cba008400580bb0016008400783b3208e185c074801d01b21d4c1f583b90036009433c82651e0215e41118089084a01c40c38103046a4e141668b14804b1f7c4ce8b830cba526a00ec0c10fbe26745c1892d005a006e0228574801f008400580390036003c04285b1061a007447280250bd2368c30b87ff036e15dc211806700ee2b4c0c9958080cf23943f1899f133a23d44968a5b21ca0244a7080ef183100760078605010a051418688ef19960084005808f004a02ec0b1400f803600e40128da30c2e1d5c3ff80672dfe19d400e800f103e04340538b0904fe021c04080fd0ad21292040d16b0a2a0202043c53d24ca02063cf8716801f002c01080250036019c6d187dd133a2e0c4cf88f50ffe19f430c81630bd200e40078a5b14d6152c31d91e30b9a1d9c254871704fe2c22033c0250eae368c03381ba80ff289c3f1899d125a2c9a033cd550035009600d8bd5010e201438c8fd10042002c2bc840b061a066c52f8b7d0d19006e01c80211a1e006c04285b12412066c2bb840b2a39006e0128d0f103e008412780251a1e207c01c80671b46185c2b7856b00fe3c0400d80ea80ff207cb7f801d1e0201fa033c0251a1e207c01c88050152020403340a9804a201468780eb0152297c012881f0e323c04010800b0fc626946a0899f12a6269c4a6899d125a2ce4472868513a6296c5328b2114c209dc4f8863d0e6a136c5b9893900b102a64028f01103e0d34b8281070ebe243c20380a909e632f2075c025004203765139497125a2c9c472408f878e45a432e4025811e368c0b185e900720094010800b1cbe413c53587df133a2e0c06c816d0da226744d38b83129a2eac8f188090195023e0128d0f0042201438c81ae8113063c787818a80ff029c7d54025804a096a039c0d917ca2012022c227044a15c201cc021001603ac3ab8073103e00e46d1874b0c2e01fc06e87e3134e25340b185e914ae0114532407f80e600e40758da30e9619f43ab807f021a19ec060808880ff059c120407381d6368c01c86170c32058c010800b01b201cc0428ccb04764d0c12c81090b920714088819302fd01ce01c80eb01b2368c33e861902c6059c0d6807f061a19ec13f80b729c201cc01dc2290226168401d808e80e717244b1807302fd06b63ab8617018246042bb41679aaa00e203fc0eb007203643ab81630042002c03f823a817706b43ef403981d61d5c30b85e90042002c01c881f0366059c9e185a7081610d41ff85990c4a1f744cf89a712a6253457d80ba84c743ec52d426181de306452d41b381d61d5c01c881f004206cc127d2d3035f06bc186424181d61d5c0dd8da28417295c5318a6525a6082a0d9c021001603ac3ab8039103e059c0d992d3034f1b0c0d3420b94c21da45af41b38072059c075856b0042002c3ab881f0fc6269459c8559087a3c0453281b314c5059e01c8021001603ac40f87e3134e25342f48a651642305a01cc0eb0eae185c30c8da302c617a4010800b04160214665826302ce4f0c21a803904771f7432e81ad933a2e0c3fd4039933600e408441678fc6267c4ce88f51706059c32e8bab147a2a8452a8a070a9631da0b3c109195e03bc1e38bab1542059c0d6420b801603ac01087571b461f8c13481630bd2082c186819b14d608c64d3894d133a2e0c4cf89530c56056452f8a6310161c9427089d283770c340db81ba841703ac012c00b0042058c78087df133a2e0c012862b14d506ee18681bb0205059e313862b154100b632e8bab005a28f41058aa081d703ac0b3422f94e62a5487e8ab081d73f4433d80ea8367341c53041af833632ec52f416782ce201440f8d0f0042002c0d7840b2a9106be38c85791e02069e5318a5714ca1db4530416d8c563ba20b5c72713e2069c65d41678042002c6878a5f100a1c643ee899f12a61a14205824f0af1053e0428274821b19d405cc1670171003e2d1867b2be651ec05b8459001e5384114859c81d720145ea9125132903a635390468103005c62885a30ebe4e942ba84d705060a240408197102a0af473c40df828e089a06ed3c30b4e3d9421a83ff2b02293a03fc67d1006368cb4380e900fe) (ReplayFast.packedGroup 6 0x18943ef899d170600242bc8f65011202ac06c8be5265600b40c240098076002c0b1800f0c4a00443ef899d170628340048ee5010601cc996842500f200b633c8ee88013017c0058163001e189400887df133a2e0c40783c7133e2fa411a81511f2202240c785710952164c0048a5f220200b2004c21d274e00242048006805b298c00580110fbe26745c1880b0f02203c4cf886512a6058c1b587a7144e0b641ea860301da42aa007c02d031601c42d3800e807729ac01080d900761d0404080590016004450687df133e26744d38be9170624b44a691e31756295c52f82a710123b8402287b505ee0bec1cd8129100a17a46d18f3b02b209a458c40458faa5a8416d86752aa100ee04080590016155c0108011141a1f7c4cf899d134e254c5f48b83125a25344ed91e314c6210c3c08a5714be1e9c01d85e9008a03147708159038e219c77f8216808b210c4e98a5b0e92152c6008905013100ee02c800b0102008400887df133a2e0c506899f12a6297c8f1876713b6396c03380d900760112043c12d0e4901162ba85790182102c34481a9008a0d4c092403b8102002c010801100ce017c157803a8103021c0408a6a810f058c02c80d900161d044028d9f230215e42b88227018205347924081804201640b1801b0182036400580110fbe267c4ce8953170602042bc840b1eca022403881690c4a11845ab8ee91cb6146c6518a5f18b6523c3444081801600440b1801b0ada020c5f28081055e3ba2040c163172a56cc16d860280b329ac010805902c6368c1da85e9001600445cf8bab078e478c40487df133e23d452d854b11d6173a02cc0d9001601643a08805265a0edc010806b032200443ef899d125a020453f8aa121fa19d4562408180221f7c4ce8b8300d62eac8f183c70ece19f433d80810aea15e40608f6509de544433a825d071a11a4a70852103a1020633e8079018204e47c891ef201a15c40b88f6509de544433a825d2ca101ae0a380f3031d01660108a6b001600443ef899d125a2e0c4cf895300d606448f18bab0ece20241e380810aea15e4060840b1eca031404783110d2a20141cd932d084a13bc049822f00b20524043868905e6298c7f18dd7152d024e33c811522ca0cd40f686c12a35023e00580110fbe267c4a98a0d14be1a243428719100a0e6c04782f300e9020600580110fbe26745c1806b1756478c404805f0102031404180730736023c18882af0292021a040c05f001600443ef899d170601ac5d583c723c62024153892d133e23d45f4895306d603047c88571081602041c9839b265a0edc2129233201a2f1c020953f045e01640a4868514c60be437e87d502410206008807e80d7002c00887df133a03640358be500e64cb404085750af203047b28089265613bc038813b0716042c0c28e9f0c4a252c5ab80a30cf2029c67880930fa5029e1a9920681472e0c9f080f71dd21b4c051408180d601cc1cd800b00be020406280a91eca0224038810b0c4a252c01f84fd014e0c44157808780221f7c4ce892d1706267c5f48d4910864d7c53182f91baa1f5416f8a970c86021a054c08100221f7c4d28b39133a15c49cd80e101520abc5e783c70666072caf7941110121aaa054c05f014f004404740a383c21b12047c7df133e2fa4506929505f1021e6bf8588810303047c880890ae101ae08280890af215c404180c0807700ec52d40678fbe26745c189db1dd1016650d8a0f142608b450c404593ee27ac7f1403b80221f7c4ce892d1706267c5f4854b13a618ec8748bd114ae297c6008843141a440404c4039827e04d43178578805b3dbc03840258aea3e44012813f076a48cc3d1402597aa291c01587a2803b3e44044400f9f220692005c00b0042003c82383b90776185c074801d010a4f2401288e50fc6267c4ce8953125a00b43eb834f033600e404890e5152a37242bc4039865e0cc41f391db02f60844071402d8042002c00790470c2e00740a78025103e4f243f189a7129a26744968b07134a35044cf88f511ca031426983b3147e296c52b8a651642289c2a590fb0a5e1d5460e82e103f2110c6988ea11c225682012c00f208e185c010801d2792053c06280e907720ecc0058a6b147e296c52b87e3133a2e0c5908bf71c1a30ec72d80a3078e1f5c1a78a612702477200ec00f208e03a4010800b05d6007401288e5103e00b400b813d0072069a016c00f004a207c472904701d2134c1d980210016155c52f89d3147e296c5908a650fbe152c4d2899d134e29042588b39125a253487d90e50c7a00b433a8a610c7243f422480590e620272016c8e50fbe2674496863d133e21944a98a5f0a96290453292d314c6103c63f816116e61dbc04c4025801e411c1d980210016009400b802d14d6274c51f8a5b16421f7c97483cf0a96267c4ce8a4117a223d449690fb21ca02641fc886f06f21752016c00f208e009400b842b0c2e0ecc010800b0af2089c0a3815f2aae19e45358a6314b63b8c5304025803a003c82380e909a60ecc010800b005a00943ef899d134e2e0c4a6803914be29ac53189d3147e05b45d5862b03620f1c2708781270205ac75d403987760ecc33e867b2be602dc01d94e0804b007401680d9001e411c30b80e907760ee41d9802100161f7c4d2899d16722e0c01c8a6b008a0f1c012944714c2))) (q (q (ReplayFast.packedGroup 6 0x1674956803e801f19d400580070006006c3618025001e297a012c81f0005003e50688e50aae00446c4911d0aa615445328a6329be289c89b81a3001e20c4296852f1319006e52d800b00221f7c4ce800700062834472854b06f9001e0108003000e006c1028017265a168c40f807d01a5006e52f8003103e002c00887dd133e254c00d89a7129a269459c8007141a239452b8a6514c2082c297820f20aa00ac00489d3004a289c17a8037162e2bbc3168175183900de2f890748057169c33e84ad0c2e4604575402587be19f4032867b065e0cd406d81e304a239e40ff935c803b154c4338c611dfe01a4880401b94be000c00386c30016004440f8a0d11ca295c5328a270a5e19d4007c2d914ca1f744ce8b07133e254c53192d3236244747fe87a7070a2a9c0d18eff1c220b12003c02114b6297c001801b001600443ef899f001e28340038b2111ca267449690e50122152c2c289a7129a11b42ab8905003a00941ef83350cfa19ec0e5804114c218e4224809d20fe20d4418858b0be21462012c8e50a964ae448f401d800623942a5800b141a00443ef899f120a207c4a9899d125a439404889a7129a155c48f82d905be00741ef8335032e19fc1f9883111ee1074073401d946a4a4c0598a328037002c00880031642283400389810cea23943ef899d125a4394048854b0b0a267c47a846d120a006c94a911c80371a9447283df1b5e19dc5e3804101de3a742ea400f88e6000a003c007004100263978c96800f002c0088003103e1f744d3894d133a24b44cf8953141a239452d8a57164229942a590e503b6300460e8127120a024453080070cea0f7c19a81e7025d001e0a58a5b00fe289c062809f082e05e2001ca6b0042000c004800b0022003c0038a0d14be28fc16d85a30f6a0572003c01d0012003c005801100062e7c11a862502c62ef421185a30aea006c4078e5b078e51ec33a867d0b2e4e9c003401d8012003c0b185a30aea000c005818b28da0ff47c8400f8016004400187df133e003c5068a3f1c12296a007c00b00221f7c4cf8be9000626745c1816316422834496800f101e297c33a8a612b9a1d04402839b181e28fc52d82db1f96321c6be854d0a9e068c41a400f80162c84407880b1dd2396c1e38767147e296c7948c5b194634ac5f8400394d600840058011173e003c31580090006005c99685a300162eac1e3801d0b7600f4012401d802e4cb42d1800b003a0e440cc87a3005600dc33f825f15e900de6528b6e803b005c7748b6f228a408c3114003801e002c00887df133a2e0c5d591e3054e2024496899f11ea0dac004846d141a296c2a58e0703ba24145e8803712fe000c37d80d90f6612143c440039d8e298c2a58095000612cc090400f8012002c0b18039007a003c2d18bbd003a15d2007c0090016004400787df133a2e0c662803a807b16c41108575265a020c039403b8072058c005803b265a0edc21582210af23e44919821e8077058c0398105072500e60b180d90e822014035932c801f058c00586250316041403983b5265a10ac200400994d6008400780090076002c3f780110c5600e45068a5f147e295c12382db133e26744d38c4312a62fa45c1894d1dc200f437d86752b9a1eec3d987b5126a4c4439e8cba807b0f444ce8b83133e2fa44a981b1006a0b6c7748a630f6a320c3d38d7d010e08c201cc0110c562502007c0210016004401d80090fbe26745c18163001e00f40228625046a28fc6218c5b1a920f1c0f18767281619d4ae68741100a00e41de40458016004411a862502c6006c2c987df133a2e0c774880f078e54fa01ec0210016002401d8163001e189432e8c4280130024535402d8cf20162004c021005a002401d800b002200f42d3862b0fba26745c1867d101e12b41e388030b7500f60058011005a03643a087b30df600241b5803b0fde1f7c4cf899d134e2fa447a8b83129a0114421880f101619f41e387670be60e6c996880309a619ec020803d00ca0cd419780db0436085406587d30be2148c27786690af2297c86f805f141a440465881ab107e215c447886301f6141c103403d8022283452f89d30fbe269c4a6899f12a6138451382d9174e4f440d5840b1df61a12016c021001600445cf8009008a202c421800b0076004401680c50aae298c7748a0d14be295c3c087db133e269c4a98be9129a1e9c77081c7055e253c98285e90816056434288671dfe2582016c04500160044004803b0fbe26745c1880f078e019c016803d1f220c4400580110fbe26745c1880f10860dac5068079001600443ef899d1706203c1e3857500e2164c197833503ce036a01ec39903324b5c5e3803d032900b601d800b0012011400887df133a2e0c405880f078e019c188884306d61c3c9af802d00e201e62f483ec80e3002c00887df133a2e0c4059427101e0f1c4cf88f512a615e42058403234e1a1433f81a30356298c37e8199204e081a016cf91005a0e640cc8bc680cf00443ef89a7133a2e0c405880f108625344cf895314c6283452f8a570f023b843d389d3144e13841ea8b1880b31c3c33b83db07ba02dc9bd40458c560022016cf91007a0f6c5ad938d235a0edc80685a0801329ac01d800b02c6003c2bf8235005a0024010402d82c6097406c817f0e82051c99740098016004401d8163001e) (ReplayFast.packedGroup 6 0xa600580d90006009c0148a590cba289c51f8a610fb60b8406b8c43223a267431a86310c6e151c2a48b07262603941a19244800b00140cf8cc080531d0407983b3241e0e5c0b281572b91009e33a800b8016008200bc5fd10e9002e535801700161f6c4ce8b830cda05b200bca6314d6009c00580290cda005c00887df133a2e0c0158ee90c4a51a406c800b0e9a04cc36f866d005619cc3388b792222046c0c18187023e1f4c1678d8b0062055c402402b8ce619c45bc81850056095c11a83db275900ae401816e802f0364005866d0006070c5bc80170c4a08d477489c317b61f7c19b805503c60cc200bcb79038619cc3a685a10b3a02f436e801708f6092c35183010382090c4024029801619b45909546804f29ac00380d900161d340138029005600443ef899f134a267459c8b831dd2289c5068a6128de0b643bd865d123e06f442a89f08057002c00380270052289c530877b005628fcae78861138627c45ed81bf28ae080c911402b8ef6289c06c800b0e9a0ecc0de8ae313e21f7ca0a89a480532c845138a5b14c23ba42a1884d1386270448f831317b9009e336800a803b17a40b281570ac2158c018826900c5002e010800b14d5005601581c90469002e123800b002a03643d98003133e26744d38b8d11ea2e0c4a6884314b2298c52f817d028602b4331815910d9002e00a9547048e002c1888a5f14c6000c52c801501b21ecc4cf899d134e2e0c4a6880f1016210c1e38781001e296c016802900220072007cb83108624b45c685430c863dc4100891f1d2e2bbc61282e905ce003c6bf88a910da031c334400b94be00541238a2714c6000c52c80d9133e26745c1880b1086396c707878100162bbc52d80270022283416c891f070e3db2016c015101e0f1c016803a805300a4016d38d0469005631580030c6a18dc00a8a5914c629843bd87db0542267c4d2899d10ca2ce45c186ab28de0a8c80e802d184a08dc1bb82491d1100b698988ae805748d405881cb2d4e168200acb210c6e18d43188625000629645318a5f002a004450687df133e26744328b83160e00ac4068035144e00b401d82171f96151ca22403590ca2fa41e982d910ba2104577891f1106245c2a38f6d18ea068c880818908de265c18f402b94b200443ef899d160e267c5f48a0d14be298c31b86350c621894404878310ba2bbc441802b144e00b401d8217006a0b6c7b68c8303461f3a015c33d21a2024401580a4802b298c06c8003004e00a451f80151b62270c01bcbdb048d00565138a5f14b2427c427803706860d0403080150d961e6c123803914ad00de01b87de807700b451f4039887a269420c890c806f267c4ce8b83160e3b0428680910057031408040298cf2011a013c67900520ecc5f28105207100960ab80be803b283452c87db133a2e0c4cf8be91c1a00d416d84ab070e320c7a481ab0f9d0026004885a803715142fb9490802f1b941f0400f925a150c6008f2307062904021400b8a860c5a003ca5900070084001866f00160044001800f000e207c5328a0d0cda29843ee89a51672239453180271a0e2e3c21e8017147e0b6c03a867317ae168c5b28c49016e186457a401780160044001800f000e207c532866d14c21f744d28a63004e2ce4683843d1626072c5c7923901b631240f84007800631a452b800f000e23940058a0d00221f7c4ce8a61103e299429789a7129a269459c8d41133e2fa400b8a3f042e154c2a88769162607d421f8c8d0a56568414b801b04a6322441b401b85b60e7c2ca4017800e2984005800f141a004452b87df134a2ce40f988e5133a24b487e8a5b134e25346a0899f17d2000c40f8a650a5e1da45898d07087e323429595a1087a1c6414b80170bd2268433586250c5a166457785a7162e05dc4e94017903e201499684310af2180c0a082d9015e289c338867307be55948d5400f801629ac00880030fbe26745c1800f0cda19bc0b6400f801e28fc535800b141a00443ef899d170638344d28b39133e219401a81f7000619b45308a25244e219c57788ab122619bc531946f0ef632641e681d8801f29ac0058a0d000603643a6800714c2003c52b8245179219bc4e9801714c6318c3fe8a5a801f000c0038a6114d61f6c4ce8b83001e375c634400f800603640038a610fb626745c189a516721d34535800b141a00440b18039100a298ca37932d244e32646ea8cad0546056c21888670882003a00bc6b1002e22fc49d8404801f180c004c2dd0b69001e33680038042297c007800b0022001c0018a0d11ca155c0128a3f14c20b6c3ee8075133e26944d3881f12a62fa447188f510ca3bac48f8b39129a2994988802b0df6006c52b81f50012083c01b81d3038e05d400e403785b63bfc75b88bb15ba216a015ca65167235045308a6304164b4c0738b1308da02d200dc67d0b46006c0fe845500dd0096007800b0022001c0018a0d11ca155c6c48a61144e1f7403a899f134a26744d3895317d23bac48f8b39160e25349888025006619ec532801b05ea295c0fa8009041e07e400e8867038e3bfa012c00f14c2002c0088003141a001c6c487dd133e254c5f49311134a2ce46a08a3f11ca219447a89a9144e155c531823308ee207c5318a6114ca082c96980e708da093200dc8e5002e168c628867d03261e8c3a581d72b02)) (q (ReplayFast.packedGroup 6 0x19cc3388dd30082066c52b89d314c23bac41c81d5031a0c6c18f86ff053e025c0664049811a005201dcf47133e2edc5f48de50bf6289c16c805d123e21dc77f96ad068e27c201cc0050016283447280390013002452c4039802a09142d38039085200ea023c02f009900fe54c85ef0c4e152c3ef899f17b62edc47a91791ac633dc2e684d90e75004e009803e8003267c0008a4d039a2912022c39b21922962021cad70bf2215a01fc5ef06c6379201ec5310aba2c5a00ccde50bde0064696403b8ce6022a01cc5a7114500d60198026802b0054010400380060142017c00300a50036001800c805b000c972402b80064cfa014c003269d009e001804e8047000c54f401d80060f0a00dcbe9123e382c10c40178bde3d4200ac003002a1ecc02740118006004200ac00500161f744cf8bb714ca239401980568023267c4ce891f190e0b64078400b80060322004c7df2696267c0368c92800f1f6c649899e800b29a4001c021000a207c003800b000a283400880090d02239400187df133e26945c68d41167229640be8a6114ca1514a618f430ac231a448f87691a0e0b7476183f510623acc1298b5e800f001440f86a50016001400880090d0223943ef899f133a269c5c6892d129a001c2a280170d86299400a8a5a802f000c00288e50016283400887df133e2e340038545134e25344ce892d160e1a94004868102fa289c5328fd71e860b6400a852719223bac41a8017003318b40fc8664802f21fc57780a503c90026010800b0022001450688e500061fbc3ef899f133a254c5c68be9000e151400d817d14be3a5c7c08561003a2ae4586841314ca321c67c8009075900562f585270ac2189c87d907916e6005c227400f8c5203fa005c021001619bc3ed80050016003c011881f00320054472899f171a001c2a285eb0ac6017c339867116f253840f78113077604dc1868697100900961a681bf01a248d4a4e40238fb6269c4a6899d125a267c47a8b8d000e000c00288070d1e002c0078019062223942f58563147e2c8452d80271e450066002800307660f7c00c903517f2016c08c84b702a60ac43248334801f002c33787db001e00144728007133e15141fd400f802a001447280070a8a003c00583b3103e2b8c3ef8ce1134a017c59c90cb037e3dd200ac66d0017005401180050016239400780070a8a1f6c4cf8b8d0ac6017c0128675017220043ff874b15fa0c241868b6d069a476c4e490f5022e1872012c007000a23942a2800f001600543ed899f171a158c4d3894d133a24b447a80230622028433a80251642296c13b80278cca403c6828bea804b15144cf8b8d0ac6269c4a6899d125a29143138c3d1a0a05cc10989d0802b005400288e5000629642a2819c802b297c00580050766217c511803311ca001c2a2800f00f629945138a570fb630e4061899f133a017c4a98b8d160e432c184819b066e009402588d3103600fc1e3845919f2168403b809113a60c741718014804b0ecc0038005001600cc4728a650186017c1848337001e1f6c4d3894d0a4e267449689a516721514513807f1642296c33a80c50cca043c530812305ea34c2007c00511ca000c0be400b800a000c0078023103e297c53188e514b21f6c4cf899d125a254c2a292d3123e3194532817d147e002c3b4820914820ba45308e9d0d86098a011c00500060ecc1ef80190471003e002881f001d007640f8004801f003c52f40158456018a007c00511ca001c00785450261003e5318a3f000a239453280072362066c1d990cb15c2017c9a5400b8a8a267c4ce81eb12a62e3448f8a41004617dc34382e90092158c0cd969f13a500160108a6b000a036400586fb0f66000c52c817d0fb618ac2a2899f133a269c0ac8b8d11ea2e0c62a894d002e15842e688430c7e0fdc5f74005801619bc010800b0006009c0148a5914d6297c51f867514c21f6c4ce8b831c1a28940028011141a0b6c016400580060364005867514c21f6c4d28b3914d626745c18c67134e25344cf8a5906221ecc0028337003a0f1c012800f14b619ec00a8be300a900961e3880927cd007600283370016036433a8a610fb6269459c8a6b0e82310c3128b21004a00540b281571006176c02a400581b2002c0148a3f14d6000c33a8a610fb626745c18e0d144a269459c8c6710ce240c57789a7129a267c5c68a5906221ecc01a83c70056202c007876714b619ec00a867d13a602dcb5d832f066a0d340e589f10d5a001421e8f6d0b420074017402b878e2c84404802a806b000c06c800b005228fc33a8a610fb6269459c8a6b133a2e0c6338e0d14b21d044068c430ece1894590867b004a00542f4816502ae19f401880b7008216842ce811b087a02f46ca912b03961f4c5cd828513e225dc136402f8e820f5c0a3802f005200d49a982b1261100d61eb8147005e19ec9a9867d17e6252a015d07f039619f42c14025804a0f5a014c0f30052055c035402996824cb41c9839707ba096401f803102aa0594055402794d6000c01480110fbe26745c18b07004e00ac32e8d8914b2289c5068a3f14c20c6c6438e0d244e4c4a015c027000600a400887df133a2e0c0058a5914be289c5068a6105b200ac1e983d5005b1f7c4ce8b83133e489c1c390a1223900ae40786250cf619f412b816502ae00c49968259019d) (q (ReplayFast.packedGroup 5 0xa007c0030016003c017800700c2000c0048015002615e45da8000801f00d40054009800a003c0134007804e0014001800b006600bc0088009086e239406287df133e006c00588e5000600cc01780070022002421b87df133e23d45db85ef0fee0e6c00b8261047d000611e8000802f482400040158d920002009cc070001001e000800b11ca000c0088255000d0046002800f801600cc4729617242d00260008359037e07ea001c00100060cdc005801300aa01840028011254e501409f839b003a0a1c004866f14c60054007943d14c9003e00092a7280a04fc8b08029037e00ac36f81a1001e10ca00ad4610001004e005801311ca0014003ca59018a001a009c0010006004c00284370022002c00f8ccb041a04aa009c005000200445f681bf14b2000400588e50bea000c19b91f10fb60e6c4cf830f171a2b6a008c0050026299452f872d0021004e0058033000a585c008c005001623946f280371369000e00280030016239410681ce8007009c0018004801f00040df8c09254e50141a68c13005204fc1978031274a0b3c3cc853703d1000e00580330006002c47287dd133e2edc5318a5b0aba0a32001c003002e002c01988e50fba267c4d289a7176e2ce4443894d14c2003c0088015147e274c7dc8a6313e2004c52b4015800230240124011801623943ee899f176e29844d3894d133a2c1c4d28b39147e3ee45138a630022295a007c7dd134a2ce44cf88f5176e2e34340803311ca11b400a93ed0e3200640118a3f14b217d42a285630c1243242b0827b14c627c4271803d27aa003c08e4023800223940d0840b236e296200fc001069e1f5c6658085037200b48b1857908524592001c017001600cc47287dd133e26944ce8bb711ea2ce44968a610006007c52d85ef1bca152c31390e5144e298c48f85cd06321bf4355401f83860002001c001001623943ee899f018a000c00dcc9314b1006600389d6802707cc9ea801280230b840084017801600cc005801711c900560008c070d6100060008026802311dc0f98018801b19bc017400181360002004c1df0369000601080010cda0052000c00b141a00cc00a87b300121f7c00088e50046152c00840018fbe267c5db88e50d0200fc0008de50bf600343958a2700860b6400d8553123d006e16c8eeb106219446484009800a002c50688e50012002c506803311ca155c023801f14c61f7c4cf89a5133a2ce45838a61176e289c16c8de50bf62b5c394872b007611dc00d81d511da0c7c3be845a803f00e400a800b0066011c06a8a0d11ca1b7c024801f14c61f7c4cf89a5133a2edc59c8b071bca17ec513805d05b2) (ReplayFast.packedGroup 1 0x84002800f0016239400480070006515c4cf8b8d001a241c000400d8016001c0019457133e2edc007804511c9000e0058009001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h96 h105 h112 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3199 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z968,Z4044,Z968,Z968⟩,(R u65 Z1673 65),(R u48 Z2342 48)⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1830,Z2541⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,Z1306,(R u7 Z1967 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z792,Z3825,Z792,Z792⟩,(R Z1451 u61 61),Z2185,Z2820⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u128 Z3295 128),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z989,Z4061,Z989,Z989⟩,(R Z1718 u2 2),(R Z2379 u112 112)⟩,⟨⟨Z493,Z3489,Z493,Z493⟩,⟨(R u7 Z1126 7),Z4131,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,Z2586⟩,⟨⟨(R u6 Z642 6),Z3707,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1347 u59 59),Z2005,Z2757⟩,⟨⟨Z852,Z3860,Z852,Z852⟩,Z1488,(R (R Z2222 u105 105) u123 123),Z2847⟩⟩,⟨⟨⟨Z368,Z3328,Z368,Z368⟩,⟨Z1008,Z4078,Z1008,Z1008⟩,Z1749,Z2399⟩,⟨⟨(R Z525 u67 67),Z3545,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1170,Z4155,Z1170,Z1170⟩,Z1883,(R u113 Z2636 113)⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R (R Z2063 u72 72) u112 112),Z2781⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,(R Z1530 u96 96),Z2276,(R u128 Z2887 128)⟩⟩,⟨⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R Z1051 u69 69),(R (R Z4096 u32 32) u96 96),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R u48 Z2444 48)⟩,⟨⟨Z569,Z3589,Z569,Z569⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2687⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1422 u96 96),(R (R Z2138 u44 44) u58 58),Z2803⟩,⟨⟨Z928,Z4027,Z928,Z928⟩,Z1575,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z4048,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u113 (R u65 Z1685 65) 113),Z2348⟩,⟨⟨(R Z468 u66 66),Z3441,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1099 70),Z4118,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1835,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1976 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u1 Z804 1),Z3829,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R (R Z2193 u44 44) u59 59),Z2829⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z993,Z4065,Z993,Z993⟩,Z1727,(R u48 Z2384 48)⟩,⟨⟨Z503,Z3500,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4136,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3713,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1356,(R u48 Z2022 48),Z2761⟩,⟨⟨Z860,Z3864,Z860,Z860⟩,Z1500,Z2257,Z2854⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3337,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1022,Z4083,Z1022,Z1022⟩,Z1760,Z2421⟩,⟨⟨Z538,Z3563,Z538,Z538⟩,⟨Z1190,Z4159,Z1190,Z1190⟩,Z1892,Z2675⟩,⟨⟨(R u7 Z688 7),Z3760,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u57 Z2074 57),Z2787⟩,⟨⟨(R Z896 u66 66),Z3886,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1545,Z2283,(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z433,Z3386,Z433,Z433⟩,⟨Z1057,(R (R Z4100 u32 32) u96 96),Z1057,Z1057⟩,(R Z1796 u67 67),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z577,Z3598,Z577,Z577⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2691⟩,⟨⟨(R u71 Z727 71),Z3801,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u96 96),Z2154,Z2807⟩,⟨⟨Z935,Z4031,Z935,Z935⟩,(R Z1581 u96 96),Z2329,(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨Z980,Z4052,Z980,Z980⟩,Z1698,Z2362⟩,⟨⟨Z474,Z3456,Z474,Z474⟩,⟨Z1105,Z4122,Z1105,Z1105⟩,Z1839,(R u113 Z2570 113)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R u71 Z1991 71),(R u113 Z2738 113)⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1476 u89 89) u125 125),Z2201,Z2836⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3317,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z998,Z4070,Z998,Z998⟩,Z1736,(R u48 Z2388 48)⟩,⟨⟨Z510,Z3510,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R Z2034 u8 8),Z2766⟩,⟨⟨Z872,Z3874,Z872,Z872⟩,Z1513,Z2264,Z2858⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z4087,Z1032,Z1032⟩,(R Z1772 u3 3),Z2427⟩,⟨⟨Z555,Z3569,Z555,Z555⟩,⟨(R (R Z1210 u72 72) u96 96),Z4163,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R Z1904 u69 69),Z2679⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u57 Z2081 57),Z2792⟩,⟨⟨Z907,Z4018,Z907,Z907⟩,Z1550,(R Z2300 u61 61),(R u128 Z2905 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3410,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1069 6),Z4104,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1820 u44 44) u52 52),(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,Z1275,(R u70 Z1946 70),Z2695⟩,⟨⟨Z735,Z3810,Z735,Z735⟩,Z1431,(R (R Z2164 u105 105) u122 122),Z2811⟩,⟨⟨(R Z947 u67 67),(R (R Z4035 u32 32) u96 96),(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1585 u96 96),(R u48 Z2333 48),Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u128 Z3247 128),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z985,Z4057,Z985,Z985⟩,Z1707,Z2374⟩,⟨⟨Z481,Z3472,Z481,Z481⟩,⟨(R u7 Z1118 7),Z4127,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1844,(R u113 Z2577 113)⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,Z1336,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3841,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4074,Z1002,Z1002⟩,(R Z1744 u66 66),Z2393⟩,⟨⟨Z519,Z3519,Z519,Z519⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2626⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,Z2049,Z2771⟩,⟨⟨Z880,Z3878,Z880,Z880⟩,Z1525,(R Z2271 u112 112),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,(R (R Z4091 u32 32) u96 96),Z1039,Z1039⟩,Z1777,(R Z2432 u112 112)⟩,⟨⟨Z562,Z3575,Z562,Z562⟩,⟨(R u57 Z1220 57),Z4167,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1915 6),Z2683⟩,⟨⟨(R u7 Z704 7),Z3782,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2122,Z2797⟩,⟨⟨(R Z919 u3 3),Z4022,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1558 u32 32),Z2306,Z3052⟩⟩,⟨⟨⟨Z451,Z3417,Z451,Z451⟩,⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1826,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,(R Z1292 u58 58),(R u70 Z1951 70),Z2699⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3818,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1440,(R (R Z2168 u105 105) u122 122),Z2815⟩,⟨⟨Z952,Z4039,Z952,Z952⟩,(R u1 Z1653 1),Z2337,(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3200 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z972,Z4045,Z972,Z972⟩,(R u113 (R u65 Z1676 65) 113),(R u48 Z2343 48)⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨(R u70 Z1093 70),Z4114,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1832,Z2560⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,Z1307,(R u7 Z1968 7),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u1 Z795 1),Z3826,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1452 u61 61),Z2188,Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3301 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4062,Z990,Z990⟩,Z1721,(R Z2381 u112 112)⟩,⟨⟨(R Z495 u3 3),Z3491,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3708,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1348 u59 59),Z2011,Z2758⟩,⟨⟨Z854,Z3861,Z854,Z854⟩,Z1490,Z2251,Z2849⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z4079,Z1013,Z1013⟩,Z1751,Z2401⟩,⟨⟨(R Z526 u67 67),Z3546,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1176,Z4156,Z1176,Z1176⟩,Z1884,Z2639⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R u57 Z2067 57),Z2782⟩,⟨⟨(R Z892 u66 66),Z3883,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1531 u96 96),Z2277,(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R Z1053 u69 69),(R (R Z4097 u32 32) u96 96),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z574,Z3591,Z574,Z574⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2688⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u96 96),(R (R Z2140 u44 44) u58 58),Z2804⟩,⟨⟨Z929,Z4028,Z929,Z929⟩,Z1576,(R Z2326 u125 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z4049,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1693,Z2354⟩,⟨⟨(R Z469 u66 66),Z3443,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1100 70),Z4119,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z622,Z3654,Z622,Z622⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1977 7),(R u113 Z2732 113)⟩,⟨⟨(R u1 Z806 1),Z3830,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,(R (R Z2194 u44 44) u59 59),Z2830⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4066,Z994,Z994⟩,Z1730,(R u48 Z2385 48)⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨(R u71 Z1142 71),Z4137,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3715,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,Z2023,Z2762⟩,⟨⟨Z863,Z3866,Z863,Z863⟩,(R Z1502 u32 32),Z2258,Z2855⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z4084,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,Z2422⟩,⟨⟨(R Z550 u44 44),Z3564,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1193,Z4160,Z1193,Z1193⟩,Z1895,Z2676⟩,⟨⟨(R u7 Z691 7),Z3761,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u57 Z2076 57),Z2788⟩,⟨⟨Z898,Z4015,Z898,Z898⟩,Z1546,Z2294,(R u128 Z2900 128)⟩⟩,⟨⟨⟨Z434,Z3388,Z434,Z434⟩,⟨(R u6 Z1060 6),(R (R Z4101 u32 32) u96 96),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1798 u67 67),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,Z1269,(R u70 Z1940 70),Z2692⟩,⟨⟨(R u71 Z729 71),Z3803,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,Z2156,Z2808⟩,⟨⟨Z939,Z4032,Z939,Z939⟩,(R Z1582 u96 96),(R u48 Z2330 48),Z3098⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3237 u59 59) u61 61),Z161,Z161⟩,⟨Z981,Z4053,Z981,Z981⟩,Z1701,Z2363⟩,⟨⟨Z477,Z3469,Z477,Z477⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,Z1840,(R u113 Z2571 113)⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1325,(R u71 Z1993 71),(R u113 Z2739 113)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3837,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R (R Z1477 u89 89) u125 125),Z2203,Z2837⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4071,Z999,Z999⟩,(R Z1741 u66 66),(R u48 Z2389 48)⟩,⟨⟨Z512,Z3512,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u113 Z2621 113)⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),Z2038,Z2767⟩,⟨⟨Z873,Z3875,Z873,Z873⟩,Z1514,Z2265,Z2859⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z4088,Z1034,Z1034⟩,Z1773,(R Z2429 u112 112)⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨(R (R Z1213 u72 72) u96 96),Z4164,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,Z1905,Z2680⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R u57 Z2083 57),Z2793⟩,⟨⟨Z911,(R (R Z4019 u32 32) u96 96),Z911,Z911⟩,Z1552,(R Z2301 u61 61),Z2908⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3412,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1071 6),Z4106,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1823 u44 44) u52 52),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z586,Z3620,Z586,Z586⟩,Z1277,(R u70 Z1947 70),Z2696⟩,⟨⟨Z739,Z3811,Z739,Z739⟩,Z1433,(R Z2165 u105 105),Z2812⟩,⟨⟨(R Z948 u67 67),Z4036,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1640,Z2334,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3263 u123 123) u125 125),Z187,Z187⟩,⟨Z986,Z4058,Z986,Z986⟩,Z1710,(R Z2376 u112 112)⟩,⟨⟨Z484,Z3479,Z484,Z484⟩,⟨(R u7 Z1120 7),Z4128,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1845,Z2579⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1344 u59 59),(R u71 Z2002 71),Z2754⟩,⟨⟨Z845,Z3854,Z845,Z845⟩,Z1481,(R Z2218 u105 105),Z2841⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4075,Z1003,Z1003⟩,(R Z1745 u66 66),Z2394⟩,⟨⟨(R Z521 u67 67),Z3521,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2627⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,(R (R Z2059 u72 72) u112 112),Z2776⟩,⟨⟨Z882,Z3879,Z882,Z882⟩,Z1526,(R Z2272 u112 112),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,(R (R Z4092 u32 32) u96 96),Z1041,Z1041⟩,Z1778,(R Z2433 u112 112)⟩,⟨⟨Z563,Z3577,Z563,Z563⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2684⟩,⟨⟨(R u7 Z706 7),Z3783,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2124,Z2800⟩,⟨⟨(R Z924 u3 3),Z4023,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1571,Z2311,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z453,Z3420,Z453,Z453⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1827,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R Z601 u5 5),Z3635,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1293 u58 58),Z1952,Z2700⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3820,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1445,(R Z2169 u122 122),Z2817⟩,⟨⟨Z956,Z4041,Z956,Z956⟩,(R u1 Z1655 1),Z2339,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3209 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z973 u52 52),Z4046,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),(R u48 Z2345 48)⟩,⟨⟨Z463,Z3434,Z463,Z463⟩,⟨(R u70 Z1095 70),Z4116,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,Z1312,(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3827,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1453 u61 61),(R (R Z2191 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 (R Z3311 u112 112) 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,Z4063,Z991,Z991⟩,Z1724,Z2382⟩,⟨⟨(R Z496 u3 3),Z3495,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,Z2594⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1353,(R u48 Z2016 48),Z2759⟩,⟨⟨Z856,Z3862,Z856,Z856⟩,Z1491,Z2252,Z2850⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1015,Z4080,Z1015,Z1015⟩,Z1752,Z2419⟩,⟨⟨Z527,Z3547,Z527,Z527⟩,⟨(R (R Z1184 u8 8) u32 32),Z4157,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨Z682,Z3758,Z682,Z682⟩,Z1389,(R u57 Z2070 57),Z2783⟩,⟨⟨(R Z894 u66 66),Z3884,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1533 u96 96),Z2278,(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z428,Z3384,Z428,Z428⟩,⟨(R Z1055 u69 69),(R (R Z4098 u32 32) u96 96),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1794 u67 67),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z575,Z3593,Z575,Z575⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2689⟩,⟨⟨(R u71 Z723 71),Z3791,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u96 96),(R (R Z2141 u44 44) u58 58),Z2805⟩,⟨⟨Z931,Z4029,Z931,Z931⟩,Z1578,(R (R Z2327 u105 105) u125 125),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,(R (R Z4050 u32 32) u96 96),Z978,Z978⟩,Z1695,Z2360⟩,⟨⟨(R Z472 u66 66),Z3445,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z625,Z3656,Z625,Z625⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1978 7),(R u113 Z2733 113)⟩,⟨⟨(R Z814 u49 49),Z3831,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1462,(R (R Z2195 u44 44) u59 59),Z2834⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4067,Z995,Z995⟩,Z1731,(R u48 Z2386 48)⟩,⟨⟨Z506,Z3505,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4138,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3716,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1370 u89 89) u123 123),(R u48 Z2025 48),Z2764⟩,⟨⟨(R Z866 u2 2),Z3868,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1505 u32 32),Z2259,Z2856⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3341,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1768 u3 3),Z2424⟩,⟨⟨(R Z551 u44 44),Z3566,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1196,Z4161,Z1196,Z1196⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨(R u7 Z694 7),Z3762,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u57 Z2078 57),Z2790⟩,⟨⟨Z902,Z4016,Z902,Z902⟩,Z1547,(R Z2297 u61 61),(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z437,Z3390,Z437,Z437⟩,⟨(R u6 Z1063 6),Z4102,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z579,Z3610,Z579,Z579⟩,Z1272,(R u70 Z1941 70),Z2693⟩,⟨⟨(R u71 Z730 71),Z3805,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1429,Z2158,Z2809⟩,⟨⟨Z942,Z4033,Z942,Z942⟩,(R Z1583 u96 96),(R u48 Z2331 48),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u128 Z3245 128),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z982,Z4054,Z982,Z982⟩,Z1704,Z2365⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4125,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,(R u113 Z2573 113)⟩,⟨⟨(R Z631 u69 69),Z3665,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1333,(R u71 Z1997 71),(R u113 Z2745 113)⟩,⟨⟨(R u65 Z830 65),Z3839,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),Z2205,Z2838⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4072,Z1000,Z1000⟩,(R Z1742 u66 66),(R u48 Z2390 48)⟩,⟨⟨Z513,Z3515,Z513,Z513⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u113 Z2623 113)⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),Z2040,Z2768⟩,⟨⟨Z875,Z3876,Z875,Z875⟩,Z1516,Z2269,Z2862⟩⟩,⟨⟨⟨Z391,Z3357,Z391,Z391⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,Z1774,(R Z2430 u112 112)⟩,⟨⟨Z557,Z3572,Z557,Z557⟩,⟨(R (R Z1214 u72 72) u96 96),Z4165,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u6 Z1909 6),Z2681⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,Z2086,Z2794⟩,⟨⟨Z913,Z4020,Z913,Z913⟩,Z1553,(R Z2302 u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z448,Z3413,Z448,Z448⟩,⟨(R u6 Z1073 6),Z4107,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1824 u44 44) u52 52),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z590,Z3629,Z590,Z590⟩,Z1286,(R u70 Z1949 70),Z2697⟩,⟨⟨(R u48 Z746 48),Z3816,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2813⟩,⟨⟨(R Z950 u67 67),Z4037,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1644 1),Z2335,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u128 Z3291 128),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z987,Z4059,Z987,Z987⟩,(R Z1715 u2 2),(R Z2377 u112 112)⟩,⟨⟨Z487,Z3486,Z487,Z487⟩,⟨(R u7 Z1122 7),Z4129,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1846,Z2580⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1345 u59 59),(R u71 Z2003 71),Z2755⟩,⟨⟨Z847,Z3858,Z847,Z847⟩,Z1486,(R (R Z2219 u105 105) u123 123),Z2843⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4076,Z1004,Z1004⟩,Z1746,Z2395⟩,⟨⟨(R Z522 u67 67),Z3522,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1158,Z4153,Z1158,Z1158⟩,Z1880,(R u113 Z2632 113)⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,(R (R Z2061 u72 72) u112 112),Z2777⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,(R Z1528 u96 96),(R Z2274 u112 112),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3376,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1045,(R (R Z4093 u32 32) u96 96),Z1045,Z1045⟩,Z1780,(R u48 Z2437 48)⟩,⟨⟨Z567,Z3578,Z567,Z567⟩,(R u57 Z1225 57),(R u6 Z1920 6),Z2685⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2126,Z2801⟩,⟨⟨Z925,Z4025,Z925,Z925⟩,Z1572,Z2317,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z454,Z3422,Z454,Z454⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1828,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),Z1958,Z2703⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3823,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1449,Z2170,Z2818⟩,⟨⟨Z962,Z4042,Z962,Z962⟩,(R Z1661 u49 49),(R u48 Z2340 48),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3211,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z975 u52 52),Z4047,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u113 (R u65 Z1682 65) 113),Z2346⟩,⟨⟨Z466,Z3437,Z466,Z466⟩,⟨(R u70 Z1097 70),Z4117,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1974 7),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u1 Z800 1),Z3828,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1454 u61 61),(R Z2192 u44 44),Z2824⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R Z3312 u96 96) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,(R (R Z4064 u32 32) u96 96),Z992,Z992⟩,Z1725,(R u48 Z2383 48)⟩,⟨⟨Z501,Z3496,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4135,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,Z2613⟩,⟨⟨(R u6 Z648 6),Z3712,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1354,(R u48 Z2019 48),Z2760⟩,⟨⟨Z858,Z3863,Z858,Z858⟩,Z1499,Z2253,Z2853⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1019,Z4081,Z1019,Z1019⟩,Z1754,Z2420⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,⟨(R (R Z1187 u8 8) u32 32),Z4158,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1889,Z2674⟩,⟨⟨Z686,Z3759,Z686,Z686⟩,Z1390,(R u57 Z2072 57),Z2784⟩,⟨⟨(R Z895 u66 66),Z3885,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2281,(R u128 Z2894 128)⟩⟩,⟨⟨⟨Z431,Z3385,Z431,Z431⟩,⟨(R Z1056 u69 69),(R (R Z4099 u32 32) u96 96),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1795 u67 67),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z576,Z3596,Z576,Z576⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2690⟩,⟨⟨(R u71 Z726 71),Z3792,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1426 u96 96),(R (R Z2143 u44 44) u58 58),Z2806⟩,⟨⟨Z933,Z4030,Z933,Z933⟩,Z1579,(R (R Z2328 u105 105) u125 125),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z979,Z4051,Z979,Z979⟩,Z1696,Z2361⟩,⟨⟨(R Z473 u66 66),Z3446,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1103 70),Z4121,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1838,(R u113 Z2568 113)⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2736⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R Z2196 u59 59),Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z997,Z4068,Z997,Z997⟩,Z1733,(R u48 Z2387 48)⟩,⟨⟨Z507,Z3509,Z507,Z507⟩,⟨(R u71 Z1146 71),Z4139,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z656,Z3718,Z656,Z656⟩,(R (R Z1371 u89 89) u123 123),(R u48 Z2028 48),Z2765⟩,⟨⟨(R Z868 u2 2),Z3873,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1512,Z2263,Z2857⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z4086,Z1031,Z1031⟩,(R Z1769 u3 3),Z2425⟩,⟨⟨(R Z552 u44 44),Z3568,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1202,Z4162,Z1202,Z1202⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨(R u7 Z695 7),Z3763,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u57 Z2080 57),Z2791⟩,⟨⟨Z905,Z4017,Z905,Z905⟩,Z1549,(R Z2299 u61 61),(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z440,Z3408,Z440,Z440⟩,⟨(R u6 Z1067 6),Z4103,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,Z1274,(R u70 Z1944 70),Z2694⟩,⟨⟨(R u71 Z732 71),Z3806,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2161,Z2810⟩,⟨⟨(R Z945 u67 67),Z4034,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1584 u96 96),(R u48 Z2332 48),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u128 Z3246 128),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z984,Z4056,Z984,Z984⟩,Z1705,Z2372⟩,⟨⟨Z480,Z3471,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4126,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1843,(R u113 Z2574 113)⟩,⟨⟨(R Z632 u69 69),Z3670,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1334,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3840,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R (R Z1479 u89 89) u125 125),Z2214,Z2839⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3320,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,Z4073,Z1001,Z1001⟩,(R Z1743 u66 66),(R u48 Z2392 48)⟩,⟨⟨Z516,Z3517,Z516,Z516⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u113 Z2624 113)⟩,⟨⟨(R u70 Z668 70),Z3724,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,Z2043,Z2770⟩,⟨⟨Z876,Z3877,Z876,Z876⟩,Z1517,(R Z2270 u112 112),Z2863⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,(R (R Z4090 u32 32) u96 96),Z1037,Z1037⟩,Z1775,(R Z2431 u112 112)⟩,⟨⟨Z561,Z3574,Z561,Z561⟩,⟨(R (R Z1215 u72 72) u96 96),Z4166,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,Z2117,Z2796⟩,⟨⟨Z916,Z4021,Z916,Z916⟩,(R Z1555 u32 32),Z2304,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z450,Z3415,Z450,Z450⟩,⟨(R u6 Z1074 6),Z4108,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1825 u44 44) u52 52),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,(R Z1291 u58 58),(R u70 Z1950 70),Z2698⟩,⟨⟨(R u48 Z752 48),Z3817,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1439,(R (R Z2167 u105 105) u122 122),Z2814⟩,⟨⟨Z951,Z4038,Z951,Z951⟩,(R u1 Z1647 1),Z2336,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u128 Z3292 128),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z988,Z4060,Z988,Z988⟩,(R Z1716 u2 2),(R Z2378 u112 112)⟩,⟨⟨Z490,Z3488,Z490,Z490⟩,⟨(R u7 Z1124 7),Z4130,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,Z2583⟩,⟨⟨(R u6 Z641 6),Z3699,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1346 u59 59),(R u71 Z2004 71),Z2756⟩,⟨⟨Z849,Z3859,Z849,Z849⟩,Z1487,(R (R Z2220 u105 105) u123 123),Z2846⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3327,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1006,(R (R Z4077 u32 32) u96 96),Z1006,Z1006⟩,Z1748,Z2396⟩,⟨⟨(R Z524 u67 67),Z3524,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1163,Z4154,Z1163,Z1163⟩,Z1881,(R u113 Z2633 113)⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,(R (R Z2062 u72 72) u112 112),Z2778⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,(R Z1529 u96 96),(R Z2275 u112 112),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z421,Z3378,Z421,Z421⟩,⟨Z1048,(R (R Z4095 u32 32) u96 96),Z1048,Z1048⟩,Z1783,(R u48 Z2439 48)⟩,⟨⟨Z568,Z3579,Z568,Z568⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2686⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2135,Z2802⟩,⟨⟨Z926,Z4026,Z926,Z926⟩,Z1573,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1829,(R u113 Z2537 113)⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,(R Z1295 u58 58),(R u7 Z1965 7),Z2704⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3824,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R Z1450 u61 61),Z2181,Z2819⟩,⟨⟨Z963,Z4043,Z963,Z963⟩,(R u65 Z1670 65),(R u48 Z2341 48),(R u128 Z3198 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
