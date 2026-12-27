import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2464785 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1144046262788374734) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 3457387) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 139651399532616) (lf 139101174472877) (lf 139101174472877)) (lf 6376054855)) (node (node (lf 1433745) (lf 141304224653533) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 1089622) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 53332555767837)) (node (node (lf 84022336846697872777953286) (lf 3195149) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 12080783412) (lf 12282405043) (lf 12282405043)) (lf 128106595147973) (lf 1603340847750594628)) (node (node (lf 10805813397) (lf 3178813) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 100067638165556) (lf 66524279119913) (lf 66524279119913)) (lf 100949364644900102929465414) (lf 62129722712165))) (node (node (node (lf 73733) (lf 141303419347177) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 3252619) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216672815) (lf 16107044950) (lf 69823216672815) (lf 69823216672815)) (lf 6510256201)) (node (node (lf 1712273) (lf 141304358953199) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 16912523388) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 1135028616763703452)) (node (node (lf 101715094462613) (lf 3227927) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 1187936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 6375596055) (lf 3424585) (lf 6375596055) (lf 6375596055)) (node (lf 1116998273120764056) (lf 12886392886) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 62128917192781) (lf 110016382146554406048989228))) (node (node (node (lf 1630343) (lf 811059) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 3539325) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866551) (lf 16643981408) (lf 140200551866551) (lf 140200551866551)) (lf 52232909905995)) (node (node (lf 14161207443) (lf 141304359002305) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 12483354682) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 50031738707987) (lf 3309863) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 98966247473176) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 1117024664621449416)) (node (node (lf 10625473221738958618640) (lf 3178841) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399583387) (lf 12482953274) (lf 103916399583387) (lf 103916399583387)) (lf 5839151171) (lf 139104396091565))) (node (node (node (lf 1679505) (lf 141303956300009) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 10201636888) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197744825) (lf 138554169589866) (lf 141300197744825) (lf 141300197744825)) (lf 120410684874907)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 1106022) (lf 132504104607919) (lf 132504104607919)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 981886983818403986) (lf 3195187) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 135802505322663) (lf 12080021544) (lf 135802505322663) (lf 135802505322663)) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 6644129827) (lf 3195235) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 1572966) (lf 68723570810925) (lf 68723570810925)) (lf 6241820741) (lf 69826572574799)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144045712696787118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3285391) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 125358553464916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 47834326425623)) (node (node (lf 1695879) (lf 140754468831452) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 1089632) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 68725718556701)) (node (node (lf 100615985504407) (lf 3326221) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 12483436602) (lf 12550856883) (lf 12550856883)) (lf 114912455598217) (lf 1603340847750348836)) (node (node (lf 14832345237) (lf 3309887) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 116560312827956) (lf 136901614297269) (lf 136901614297269)) (lf 16040730831) (lf 68726792478821))) (node (node (node (lf 1122437) (lf 141303419347121) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 3449251) (lf 56628003266595) (lf 56628003266595)) (node (lf 11732696719070564040734) (lf 14630518874) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 5704851481)) (node (node (lf 5570207763) (lf 141304358756543) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 1187847) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 53332690034775)) (node (node (lf 101715094446217) (lf 3244315) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608667668) (lf 1187942) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 61029808365607)) (node (node (lf 12819112095) (lf 3293515) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487979) (lf 119858981978166) (lf 33539064487979) (lf 33539064487979)) (lf 132505178595533) (lf 139104396091627))) (node (node (node (lf 684626317392527492) (lf 2023635) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218145800) (lf 3441023) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 140200551833759) (lf 128658162139236) (lf 140200551833759) (lf 140200551833759)) (lf 12765570287955625000986)) (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 13422878792) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 139652943790238)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 109961363914776) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497035) (lf 136355549880520)) (node (node (lf 106113677893785) (lf 3440987) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816351084699) (lf 12483084346) (lf 102816351084699) (lf 102816351084699)) (lf 102157552558725185994768402) (lf 9298240007368016167084))) (node (node (node (lf 1417373) (lf 140754200477928) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 12080685108) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557171377) (lf 139654083887216) (lf 106115557171377) (lf 106115557171377)) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 3326211) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880016) (lf 16107233392) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 1946378261) (lf 3424565) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925142) (lf 13422362664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906611405) (lf 130307900334251)) (node (node (lf 12013838499) (lf 3424613) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187765) (lf 16913006716) (lf 106115557187765) (lf 106115557187765)) (lf 121510330785989) (lf 61030076833839)))) (node (node (node (node (lf 1204359) (lf 13577312605488510795824) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3457393) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 136353669906516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120885333)) (node (node (lf 927837191354318982) (lf 1153060608667254972) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 1089638) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 139103053766869)) (node (node (lf 819742003801809030) (lf 3260687) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550824083) (lf 13422960712) (lf 12550824083) (lf 12550824083)) (lf 1044945627757707400) (lf 130307497681093)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703129) (lf 125356405981236) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 68726792478765))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3187075) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200686117051) (lf 131956025983066) (lf 140200686117051) (lf 140200686117051)) (lf 8120967193)) (node (node (lf 5570256915) (lf 140203773386943) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 10201653272) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 69825498701903)) (node (node (lf 828746454143238280) (lf 3211553) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447573) (lf 16107315312) (lf 103916265447573) (lf 103916265447573)) (lf 129207314784459) (lf 1612349146651181094)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (node (lf 11584834534455804051482) (lf 128655075131446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1080978823360118928) (lf 130307900350669))) (node (node (node (lf 630801) (lf 1728691) (lf 630801) (lf 630801)) (node (lf 32438613270563) (lf 57349) (lf 32438613270563) (lf 32438613270563)) (node (lf 9371810785588751483038) (lf 139653278580836) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 122610379350227)) (node (node (lf 46732801122323) (lf 1157564759124410608) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 1106006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412634141899923931268) (lf 6510338129)) (node (node (lf 120409073885339) (lf 3244331) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091763) (lf 10201333784) (lf 105015777091763) (lf 105015777091763)) (lf 6241755205) (lf 59930565173291)) (node (node (lf 864779649611399312) (lf 3318163) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 846779546229620890) (lf 138550948364346) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569923) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 140754200363192) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 12483338298) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695665) (lf 53332555817037)) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 113263121064070) (lf 15369789635)) (node (node (lf 4093878293) (lf 3408183) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 786472) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 131407411765419)) (node (node (lf 15235080355) (lf 3408231) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665325) (lf 119860189937736) (lf 103916399665325) (lf 103916399665325)) (lf 120960574963908) (lf 69826438291503)))) (node (node (node (node (lf 1597587) (lf 141303419363565) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 3424627) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 34638576148511) (lf 786518) (lf 34638576148511) (lf 34638576148511)) (lf 6510272537)) (node (node (lf 663569) (lf 210015244632126) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 16107217008) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 139103053717709)) (node (node (lf 1677910037) (lf 3178773) (lf 1677910037) (lf 1677910037)) (node (lf 31339638579237) (lf 1187926) (lf 31339638579237) (lf 31339638579237)) (lf 58829040083011) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (node (lf 864792845495992472) (lf 136351522422836) (lf 864792845495992472) (lf 864792845495992472)) (lf 1712209) (lf 68727060930637))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 100067236438150) (lf 3416479) (lf 100067236438150) (lf 100067236438150)) (node (lf 140200686117039) (lf 15301640288) (lf 140200686117039) (lf 140200686117039)) (lf 52233044189259)) (node (node (lf 12013707411) (lf 1153061708313116862) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 12080701492) (lf 7449468967) (lf 7449468967)) (lf 97926681115943859833552900) (lf 69825364451359)) (node (node (lf 50029859676187) (lf 3309861) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163571348) (lf 16912621692) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314768067) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 139650191573046) (lf 105016045559979) (lf 105016045559979)) (lf 6107603027) (lf 139104396091621))) (node (node (node (lf 630829) (lf 17114783927) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 1187845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691421873) (lf 16912449638) (lf 106115691421873) (lf 106115691421873)) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 1157563659344281792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 1106016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1630279) (lf 1859683)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 131951596797976) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 3422855203) (lf 3440993) (lf 3422855203) (lf 3422855203)) (node (lf 33539064504349) (lf 1572950) (lf 33539064504349) (lf 33539064504349)) (lf 6241820755) (lf 62129856929871))) (node (node (node (lf 385055) (lf 208915598639164) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 13422862408) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 68725718605901)) (node (node (lf 30238650343447) (lf 3211529) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 10201735192) (lf 3691405331) (lf 3691405331)) (lf 4899528773) (lf 1053967672365564066)) (node (node (lf 10805813403) (lf 3359035) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 16107044904) (lf 31339772715033) (lf 31339772715033)) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3539303) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 128656283091016) (lf 139100906021021) (lf 139100906021021)) (lf 990909030104334484) (lf 140203907735759))))) (node (node (node (node (node (lf 286739) (lf 1144046262788374702) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472861) (lf 14227783764) (lf 139101174472861) (lf 139101174472861)) (lf 6376054807)) (node (node (lf 1695889) (lf 141304224653501) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 14630469637) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 84023517438318590189256710) (lf 3244301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 12214255633) (lf 12550840499) (lf 12550840499)) (lf 128107132035271) (lf 1603340847750594596)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 102266661453876) (lf 66524279021593) (lf 66524279021593)) (lf 14027448523) (lf 68727060930667))) (node (node (node (lf 172037) (lf 132507057856721) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 3375481) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672799) (lf 16643981398) (lf 69823216672799) (lf 69823216672799)) (lf 8120967253)) (node (node (lf 1204243) (lf 141304358953183) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 17046683653) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 1135028616763637916)) (node (node (lf 101715631349911) (lf 3277079) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782356) (lf 15301640209) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (lf 62128917192777) (lf 110016824881924623630434348))) (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145828) (lf 3359103) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 140200551866543) (lf 16912449632) (lf 140200551866543) (lf 140200551866543)) (lf 52232909840411)) (node (node (lf 12013756563) (lf 141304358969585) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 1572871) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 3375401) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 100065759117336) (lf 34638441930775) (lf 34638441930775)) (lf 5436448843) (lf 136355549880548)) (node (node (lf 88521357631641) (lf 3277145) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (lf 5839151123) (lf 139104127590605))) (node (node (node (lf 1286277) (lf 141303956299961) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 327685) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691323553) (lf 139653681234026) (lf 106115691323553) (lf 106115691323553)) (lf 999920078253867210)) (node (node (lf 117110136283283) (lf 3227907) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 15704342535) (lf 132504104607917) (lf 132504104607917)) (lf 56630687899719) (lf 7181492323)) (node (node (lf 981886983952621714) (lf 3277107) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135802505322647) (lf 12214255656) (lf 135802505322647) (lf 135802505322647)) (lf 15906513101) (lf 131407546245323)) (node (node (lf 87650737709102135901454371) (lf 3228003) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 15705047146) (lf 68723570810909) (lf 68723570810909)) (lf 6241820693) (lf 69826572574767)))) (node (node (node (node (lf 1204357) (lf 1974385) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 3375473) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 14227914836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12617996332616565440534)) (node (node (lf 1433759) (lf 140754468831420) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 15301640197) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 105180088500219139439820828)) (node (node (lf 100615985488019) (lf 3162383) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 1572881) (lf 12282388643) (lf 12282388643)) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 14832607389) (lf 3350935) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719513) (lf 12080300084) (lf 106115288719513) (lf 106115288719513)) (lf 13893198023) (lf 59930565189709))) (node (node (node (lf 1220741) (lf 132507057660081) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 3473785) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691405495) (lf 125358956118106) (lf 106115691405495) (lf 106115691405495)) (lf 8120868889)) (node (node (lf 1812127763) (lf 140204310388959) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1105937) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 69825498701915)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740181) (lf 15704342545) (lf 101716973740181) (lf 101716973740181)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115755) (lf 12214599734) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595529) (lf 132507057873101))) (node (node (node (lf 900799099506311300) (lf 2023603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920724719606218129416) (lf 3473791) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7084410014100092207262) (lf 131956697071716) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 12765570287955624935450)) (node (node (lf 29138736029715) (lf 141304224751809) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 14227767303) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 139652943691934)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 116558433779736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436448837) (lf 1925227)) (node (node (lf 725166411895472272) (lf 3490139) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 855787295844221098) (lf 128655343566906) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698586323) (lf 8855504637150434525356))) (node (node (node (lf 1679517) (lf 1153058410315186360) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 12214255621) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115557171361) (lf 138555109113976) (lf 106115557171361) (lf 106115557171361)) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 16643981319) (lf 1466419) (lf 1466419)) (lf 98531217785703672605851654) (lf 7181459491)) (node (node (lf 4093878299) (lf 3473717) (lf 4093878299) (lf 4093878299)) (node (lf 9076626847213796245654) (lf 14227767336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 15235063971) (lf 3457381) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 17047224446) (lf 106115557187757) (lf 106115557187757)) (lf 121510330785941) (lf 69826438324303)))) (node (node (node (node (lf 1335431) (lf 1657386792661942320) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 138552693194836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 5839167513)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 15704342533) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 819742003734659206) (lf 3293455) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 14227767313) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1044949476249747592) (lf 125909316706469)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 12080431156) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 68727060930661))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 3219847) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691372719) (lf 136354072559706) (lf 106115691372719) (lf 106115691372719)) (lf 8120770585)) (node (node (lf 82814444134824463330082835) (lf 1153061708850118878) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 327687) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 69825498701855)) (node (node (lf 828750302635278472) (lf 3277089) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973625493) (lf 16643981329) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 1612345298024710182)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 11584825526706189451290) (lf 131953610063926) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1080978823225868432) (lf 130307900350637))) (node (node (node (lf 237573) (lf 135255098540210) (lf 237573) (lf 237573)) (node (lf 58827831877675) (lf 1105925) (lf 58827831877675) (lf 58827831877675)) (node (lf 9371810785588483047582) (lf 15704342630) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 1157564759124410560) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (lf 8412670170696942895236) (lf 53332689952801)) (node (node (lf 102815008776339) (lf 3260715) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 125354526933016) (lf 105015777091751) (lf 105015777091751)) (lf 7315497029) (lf 59930564976683)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 139650460008506) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569875) (lf 1957999))) (node (node (node (lf 385041) (lf 2072701) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 1572869) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 68725987057755)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 113263053914246) (lf 15369789603)) (node (node (lf 6241361941) (lf 3424567) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 15301640232) (lf 31339772813353) (lf 31339772813353)) (lf 6376005711) (lf 129207851638955)) (node (node (lf 12013887651) (lf 3424615) (lf 12013887651) (lf 12013887651)) (node (lf 103916399665309) (lf 13422559304) (lf 103916399665309) (lf 103916399665309)) (lf 990909030104334484) (lf 140203907735787)))) (node (node (node (node (lf 1597603) (lf 132507192107185) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049348) (lf 3473779) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 69823216705591) (lf 15301640278) (lf 69823216705591) (lf 69823216705591)) (lf 8120885321)) (node (node (lf 1187977) (lf 210015244501054) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 16643981317) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 2214797333) (lf 3195157) (lf 2214797333) (lf 2214797333)) (node (lf 33538661834789) (lf 14630469649) (lf 33538661834789) (lf 33538661834789)) (lf 58829979623499) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3227975) (lf 4228112411) (lf 4228112411)) (node (lf 1116998273120780468) (lf 138550545711156) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 62127843434569) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117023) (lf 835680) (lf 140200686117023) (lf 140200686117023)) (lf 52233044189211)) (node (node (lf 14161191059) (lf 1148553160883421374) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 12214255623) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 3162407) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 17046683665) (lf 828761849185206420) (lf 828761849185206420)) (lf 981897982156300482) (lf 132506789388489)) (node (node (lf 1318945) (lf 3424599) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 12886425658) (lf 105016045559963) (lf 105016045559963)) (lf 5704933443) (lf 132507057823949))) (node (node (node (lf 9887797121271134814212) (lf 139654621749430) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 1089553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691421857) (lf 17046683750) (lf 106115691421857) (lf 106115691421857)) (lf 122610245066955)) (node (node (lf 99516071190675) (lf 3162371) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 15301640199) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 43435608825923) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802102669479) (lf 136349643374616) (lf 135802102669479) (lf 135802102669479)) (lf 14832738507) (lf 13355938164705535475754)) (node (node (lf 6644080675) (lf 3473761) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860085) (lf 14631305306) (lf 68723570860085) (lf 68723570860085)) (lf 5704933397) (lf 69826572574823))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 14227767301) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 68725718605853)) (node (node (lf 47832447000599) (lf 3227913) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 327697) (lf 3959840803) (lf 3959840803)) (lf 5436416071) (lf 1876069)) (node (node (lf 10537361557) (lf 3391803) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 16643981352) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 29139809902627) (lf 3359083) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138605) (lf 131954818023496) (lf 106115557138605) (lf 106115557138605)) (lf 120960574849172) (lf 140203907735727))))) (node (node (node (node (node (lf 548883) (lf 1080995317913600174) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 3309933) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 119860995244116) (lf 139100905971885) (lf 139100905971885)) (lf 5839052823)) (node (node (lf 1302663) (lf 141304224522429) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 14630821978) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 87421443301523) (lf 3260685) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 12215001142) (lf 12148170915) (lf 12148170915)) (lf 128106595147913) (lf 1603336999258325028)) (node (node (lf 14832378013) (lf 3309885) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 12886376500) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 62129722712141))) (node (node (node (lf 303109) (lf 132507057856689) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3408249) (lf 56628003282983) (lf 56628003282983)) (node (lf 11732412989545260630046) (lf 16912449622) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6510256153)) (node (node (lf 1543675923) (lf 141304358887647) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 17046741118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 1135028616360984732)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363446580124630417428) (lf 15302008932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399027) (lf 116560447045686) (lf 34638710399027) (lf 34638710399027)) (lf 101553310987325458780586000) (lf 110016824868412175078228012))) (node (node (node (lf 40134926082057) (lf 203416228479026) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920688686960707141640) (lf 3383707) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 140200551866527) (lf 17046683744) (lf 140200551866527) (lf 140200551866527)) (lf 50033349713947)) (node (node (lf 14161240211) (lf 141304358969537) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 1572999) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 139652943790286)) (node (node (lf 10404368998033204142098) (lf 3408169) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 102264782405656) (lf 31339772698647) (lf 31339772698647)) (lf 5167996997) (lf 131957033566408)) (node (node (lf 106113677910173) (lf 3359067) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276699) (lf 12483035194) (lf 105015911276699) (lf 105015911276699)) (lf 6107586627) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 136905775456441) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 1089576) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197744817) (lf 136355548954736) (lf 141300197744817) (lf 141300197744817)) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 3260675) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544912) (lf 15704580202) (lf 864788446912544912) (lf 864788446912544912)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 12482723880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738501) (lf 131407546245291)) (node (node (lf 11208532131) (lf 3375461) (lf 11208532131) (lf 11208532131)) (node (lf 11658617006051033448476) (lf 16107700336) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 5704818709) (lf 69826438324327)))) (node (node (node (node (lf 1335429) (lf 1657386792662171728) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3408241) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 128657088397396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510272597)) (node (node (lf 1695903) (lf 140754468700348) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 15301910628) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 105181121517887267174711324)) (node (node (lf 711652314142883974) (lf 3211535) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12282388627) (lf 1573009) (lf 12282388627) (lf 12282388627)) (lf 1044949476249747652) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 119858847760436) (lf 136902151184567) (lf 136902151184567)) (lf 14966972619) (lf 59930565189677))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 3506553) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405487) (lf 14630568026) (lf 106115691405487) (lf 106115691405487)) (lf 8120967241)) (node (node (lf 5570224147) (lf 140204310388927) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 1187975) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 720660063086346376) (lf 3490077) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996995733) (lf 15704662122) (lf 103915996995733) (lf 103915996995733)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 10671579287) (lf 3457359) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 125356540198966) (lf 34638576115739) (lf 34638576115739)) (lf 132505178579145) (lf 132507057873069))) (node (node (node (lf 237585) (lf 1859795) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 3506559) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548590) (lf 136354743648356) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 12765561280206010400794)) (node (node (lf 29139004465171) (lf 141304224686273) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 14228185172) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 6510338141)) (node (node (lf 102814874558611) (lf 3162411) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 10201251864) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241787981) (lf 61030211084331)) (node (node (lf 864779649745649808) (lf 3277149) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 855787295844221082) (lf 131953878499386) (lf 855787295844221082) (lf 855787295844221082)) (lf 14295916739) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 140754200477880) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 12214902838) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197728441) (lf 139654620758136) (lf 141300197728441) (lf 141300197728441)) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 16644104312) (lf 3691421747) (lf 3691421747)) (lf 113812943986883) (lf 106993846205060452603936802)) (node (node (lf 6241361947) (lf 3522869) (lf 6241361947) (lf 6241361947)) (node (lf 9076653869361651826838) (lf 704552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1695823) (lf 131407411962059)) (node (node (lf 11476983971) (lf 3539301) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187741) (lf 116561655005256) (lf 106115557187741) (lf 106115557187741)) (lf 117112149942421) (lf 69826438324271)))) (node (node (node (node (lf 1597575) (lf 1657386792527724592) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 3359091) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (lf 6510272585)) (node (node (lf 270353) (lf 69826438225983) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 15704563818) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 14228267092) (lf 1482805) (lf 1482805)) (lf 1044949476249731208) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280857) (lf 128654940913716) (lf 136901614280857) (lf 136901614280857)) (lf 16040845519) (lf 62129722662989))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 95668720124038) (lf 3375485) (lf 95668720124038) (lf 95668720124038)) (node (lf 106115691372703) (lf 138553095848026) (lf 106115691372703) (lf 106115691372703)) (lf 12691900401952093700120)) (node (node (lf 10134659219) (lf 1153061708850118846) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 1105960) (lf 7449468971) (lf 7449468971)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 828750302635262088) (lf 3391779) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 16644186232) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 14966579351) (lf 3227987) (lf 14966579351) (lf 14966579351)) (node (lf 11584834533905444192282) (lf 136351656640566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1728595) (lf 139104127639757))) (node (node (node (lf 368669) (lf 17114800375) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 1089543) (lf 58827831894059) (lf 58827831894059)) (node (lf 9371806279240076607646) (lf 16107044966) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 1157564759124345024) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 14630838362) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172895966150788) (lf 6510321745)) (node (node (lf 120407194820755) (lf 3309867) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 10201382936) (lf 105015777091735) (lf 105015777091735)) (lf 7315628109) (lf 61030076801099)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 13423345736) (lf 1548349) (lf 1548349)) (lf 981901281160872082) (lf 62129856929895))) (node (node (node (lf 647185) (lf 208915598770268) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 1572997) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 1646665) (lf 15772442819)) (node (node (lf 6241624093) (lf 3473719) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 835624) (lf 31339772813337) (lf 31339772813337)) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 15235113123) (lf 3457383) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021045) (lf 125357748158536) (lf 139100906021045) (lf 139100906021045)) (lf 120960574963860) (lf 132507192090831)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363561) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3506547) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 835670) (lf 69823216705583) (lf 69823216705583)) (lf 5839069209)) (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 16644087928) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 1135028616763703500)) (node (node (lf 88520954929301) (lf 3227925) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834773) (lf 14630920282) (lf 33538661834773) (lf 33538661834773)) (lf 50033081278531) (lf 1062977070778040516)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (node (lf 1116994424628740248) (lf 139650057355316) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 62128917192783) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 3473789) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911309487) (lf 15704342624) (lf 105015911309487) (lf 105015911309487)) (lf 51133398278171)) (node (node (lf 10403111059) (lf 141304359002361) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 12214919222) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 50029859659795) (lf 3211559) (lf 50029859659795) (lf 50029859659795)) (node (lf 846776247694688404) (lf 17046839422) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 53328528793625) (lf 3473751) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648939) (lf 109963645616186) (lf 103916399648939) (lf 103916399648939)) (lf 5704933395) (lf 132507057823917))) (node (node (node (lf 1286289) (lf 2039929) (lf 1286289) (lf 1286289)) (node (lf 10994736881380318609451) (lf 1187973) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 141300197744829) (lf 131957099724906) (lf 141300197744829) (lf 141300197744829)) (lf 122610245066907)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 15301927012) (lf 106114751783085) (lf 106114751783085)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 3260721) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 135802102669463) (lf 138548666662936) (lf 135802102669463) (lf 135802102669463)) (lf 15906480331) (lf 13355938164705535279146)) (node (node (lf 2886000675) (lf 3490145) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 1572960) (lf 68723570860077) (lf 68723570860077)) (lf 51132995624981) (lf 62129856897103))) (node (node (node (lf 9961593105864873607174) (lf 1711436585126035516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 14228168788) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 53332555767885)) (node (node (lf 47832446984211) (lf 3260681) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 1187880) (lf 3959840787) (lf 3959840787)) (lf 5436416069) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3440955) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 16912449576) (lf 66524279136281) (lf 66524279136281)) (lf 7449731143) (lf 1071985919098699946)) (node (node (lf 55528088969251) (lf 3391851) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 136352864600136) (lf 106115557138589) (lf 106115557138589)) (lf 5839151175) (lf 140203773485263))))) (node (node (node (node (node (lf 548899) (lf 1144046262788145326) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 3342701) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 14227865684) (lf 139100905971869) (lf 139100905971869)) (lf 52232641470535)) (node (node (lf 1433735) (lf 139104127525053) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 786437) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 68725718556749)) (node (node (lf 100615582834835) (lf 3293453) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 12482723857) (lf 12148170899) (lf 12148170899)) (lf 128107132035269) (lf 13134568224772871192612)) (node (node (lf 12684861589) (lf 3277119) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974297) (lf 109963242962996) (lf 101717107974297) (lf 101717107974297)) (lf 14966989007) (lf 62129722712109))) (node (node (node (lf 565253) (lf 141303419347153) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3424633) (lf 56628540153895) (lf 56628540153895)) (node (lf 11732696719070832476190) (lf 17046683734) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 8120868937)) (node (node (lf 1812111379) (lf 141304358887615) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 139271) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 1826911)) (node (node (lf 101715631349909) (lf 3195163) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464594523139899412) (lf 835601) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 10805829783) (lf 3244363) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 12214517814) (lf 34638710399003) (lf 34638710399003)) (lf 101553901283135817486237712) (lf 132507057873125))) (node (node (node (lf 79791760533807327459983364) (lf 2023651) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724715757726105608) (lf 3408255) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 140200551833775) (lf 15301656676) (lf 140200551833775) (lf 140200551833775)) (lf 12765570287955625001034)) (node (node (lf 7748434236364146507923) (lf 141304358904001) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 13422362631) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 122610177917086)) (node (node (lf 87421711769747) (lf 3424553) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 12886147096) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241755211) (lf 136355080077512)) (node (node (lf 106113677910169) (lf 3391835) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (lf 6107586579) (lf 9298240007368016167116))) (node (node (node (lf 1679493) (lf 141303956185273) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 12080021509) (lf 129204227498147) (lf 129204227498147)) (node (lf 141300197744801) (lf 138554572243056) (lf 141300197744801) (lf 141300197744801)) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328720) (lf 16107044871) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 2214830107) (lf 3391797) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925158) (lf 1572904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906480325) (lf 130307900334283)) (node (node (lf 11476967587) (lf 3391845) (lf 11476967587) (lf 11476967587)) (node (lf 11658900734477227884572) (lf 16644571256) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 12544200348022960848916) (lf 61030076833871)))) (node (node (node (node (lf 1597573) (lf 1657386792662171696) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3441009) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401632412) (lf 131955623329876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 5839167561)) (node (node (lf 1695919) (lf 139104060407996) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 835589) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 819738705199775878) (lf 3244303) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824099) (lf 13422362641) (lf 12550824099) (lf 12550824099)) (lf 936859236700815496) (lf 128108474425509)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 12080382004) (lf 136901614297241) (lf 136901614297241)) (lf 16040714443) (lf 68726792478797))) (node (node (node (lf 1613957) (lf 141303419314353) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 3539321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 128657491050586) (lf 106115691405471) (lf 106115691405471)) (lf 6510157849)) (node (node (lf 3422773267) (lf 140204310257855) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 10200743943) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 828750302635278484) (lf 3178785) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 99517816152213) (lf 16107044881) (lf 99517816152213) (lf 99517816152213)) (lf 129206375243971) (lf 1612349146651181126)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051498) (lf 12214648886) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 941365585509941392) (lf 139104127639781))) (node (node (node (lf 368657) (lf 1859763) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 3539327) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751548574) (lf 138553766936676) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 12765570287405265141786)) (node (node (lf 46731190509587) (lf 141303956250817) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 704519) (lf 16040583343) (lf 16040583343)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 120407060603027) (lf 3195179) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 119856968712216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315529805) (lf 59930565173323)) (node (node (lf 864779649745617040) (lf 3342685) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 855787295844155546) (lf 136351925076026) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916691) (lf 9298226494919463764140))) (node (node (node (lf 918828892453732484) (lf 136905708339384) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 12482723845) (lf 129205167055019) (lf 129205167055019)) (node (lf 141300197728417) (lf 139654889193596) (lf 141300197728417) (lf 141300197728417)) (lf 53332555817045)) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 109964519030918) (lf 15772459235)) (node (node (lf 2214830101) (lf 3359031) (lf 2214830101) (lf 2214830101)) (node (lf 9076653868811560468630) (lf 14630469672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5436465227) (lf 131407411962027)) (node (node (lf 12013854883) (lf 3359079) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472891) (lf 13422477384) (lf 139101174472891) (lf 139101174472891)) (lf 121510330671253) (lf 69826438291535)))) (node (node (node (node (lf 1335443) (lf 132507192107241) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 3391859) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576148527) (lf 14630469718) (lf 34638576148527) (lf 34638576148527)) (lf 8120967255)) (node (node (lf 401425) (lf 210015244632158) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 16107044869) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 139103053766813)) (node (node (lf 13745439023113) (lf 3522835) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538930286643) (lf 704529) (lf 33538930286643) (lf 33538930286643)) (lf 1663051) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3162439) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184537) (lf 131953475846196) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 62129722662957))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 100066766635142) (lf 3391869) (lf 100066766635142) (lf 100066766635142)) (node (lf 140200686117047) (lf 139652607492186) (lf 140200686117047) (lf 140200686117047)) (lf 1794139)) (node (node (lf 10403094675) (lf 1153061708849987774) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 12080021511) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 69825364451407)) (node (node (lf 1269787) (lf 3227941) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 16912449553) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 3424597) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559987) (lf 138550679928886) (lf 105016045559987) (lf 105016045559987)) (lf 5839167571) (lf 139104127639725))) (node (node (node (lf 630813) (lf 16712130743) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 1106053) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691421881) (lf 16643981414) (lf 106115691421881) (lf 106115691421881)) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 1157564758855909568) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 786439) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 120409073901723) (lf 3326251) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505339063) (lf 128653061865496) (lf 135802505339063) (lf 135802505339063)) (lf 14027432139) (lf 61030076801067)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 14228652116) (lf 33539064504365) (lf 33539064504365)) (lf 1744981) (lf 69826572574827))) (node (node (node (lf 253959) (lf 208915598770236) (lf 253959) (lf 253959)) (node (lf 1053944579064430763) (lf 13422362629) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 68725718605909)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 10200743953) (lf 3691405347) (lf 3691405347)) (lf 44535120453701) (lf 15772442787)) (node (node (lf 85837127663781805736280084) (lf 3522871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136309) (lf 15704342568) (lf 66524279136309) (lf 66524279136309)) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 8338730055520019054755) (lf 3506535) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021037) (lf 13422608456) (lf 139100906021037) (lf 139100906021037)) (lf 117112082825364) (lf 132507192090799)))) (node (node (node (node (lf 1089541) (lf 132507192074417) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 3539315) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705567) (lf 15704342614) (lf 69823216705567) (lf 69823216705567)) (lf 8120885273)) (node (node (lf 1450129) (lf 1720444884026638398) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 16912449541) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 995415378645057692)) (node (node (lf 84122774184073) (lf 3277077) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286629) (lf 786449) (lf 33538930286629) (lf 33538930286629)) (lf 58829979639883) (lf 1062977070778040484)) (node (node (lf 4228112407) (lf 3408201) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120780440) (lf 102266795671606) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 62127843418185) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 811091) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 3506557) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309471) (lf 16107044960) (lf 105015911309471) (lf 105015911309471)) (lf 51133398212635)) (node (node (lf 12013723795) (lf 141304359002353) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 12482723847) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 105784551419033653416149022)) (node (node (lf 50031738740763) (lf 3227943) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 10200875032) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173263995074) (lf 136905372803273)) (node (node (lf 53328528777241) (lf 3490135) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648923) (lf 116560715481146) (lf 103916399648923) (lf 103916399648923)) (lf 6107619411) (lf 139104396091597))) (node (node (node (lf 1417361) (lf 25233924152) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 10200743941) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115691389105) (lf 136355146301546) (lf 106115691389105) (lf 106115691389105)) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 3195139) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 835591) (lf 132503030849709) (lf 132503030849709)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 981886983952629915) (lf 3309873) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 139648178307096) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 3422871587) (lf 3514795) (lf 3422871587) (lf 3422871587)) (node (lf 68723570860061) (lf 15302393956) (lf 68723570860061) (lf 68723570860061)) (lf 46734814781461) (lf 62129856897071))) (node (node (node (lf 1302673) (lf 1711436585126035516) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 704517) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 68725987057749)) (node (node (lf 47832447049751) (lf 3178765) (lf 47832447049751) (lf 47832447049751)) (node (lf 92484965266054652776169490) (lf 12080021521) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 14832345243) (lf 3522875) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 17046683688) (lf 31339638497305) (lf 31339638497305)) (lf 7449862223) (lf 1941613)) (node (node (lf 55528894275619) (lf 3441003) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472885) (lf 138551887888456) (lf 139101174472885) (lf 139101174472885)) (lf 5839151127) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2464785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x227a4cfc37110d923c61b88870868b250c54d8d1f11e2215c42a8a6b14fe2a3c5518345068629cc4678a87152e36f43ed8a4911de27cc54786050e6923c61b880f5004e009401180211bca29cc46588cf150e2a7c54b8dff14d6361453782ef07b60c9c4b3896b11da23c44cf89eb1ae629dc2d184ff0c0a29fa6ffc37314c537ae6c088749bcb0dc44374d819aa228d268fc94306e236ec52f8a671b02296468f8a7e9b03250c1b88a9b14fe29cc46288cf150e2a8c6f58a969ae71cf46f24943953635cc4a18a67004a008c6ff88571b01380e3f98d009bff21b46dd8a5f1286299c0128023071e36065358a6305da0c944b388ed128a00940108dfe9ae72a6c53f8a871b02250c5338a73118a233c5518a970d5e35cc6f54e01947621d26f5c6af0c2a29dc6f5886e9ae70094011885714d62a3c17687db1ae537ae39e8a8b1bd62a3a6cbc8f5148636f26c0cdbb14be0e5c5394d29948a27924ddca291375250e53f8dbb14be365c53f8a73118a2a8c54386af1b76297c1ca80f50c1a185453d8a7714b221bc53189431b0234a45354d97872a21b4438885714b229ac5478a7b0c1e29dc6cb8d809bff34a41234d1f94f618345434a599096296400f80e91a3e0ce46fec29f0675378669089e49b031cf46c08a8f1bc22a2a6fdc07d084a261e4888a09130d37e63718df789c61cba6fac6ef10a536ce2b98db29be717bc19e4df186060fa419b49d393a6245603e88eb122937be42b886c9bdb0f6c1d84deb8fb637446ec88969bd316fc35486489ac7213c3bb4943918a2a8c42b80250042358c6968415043a226c52188f51286298a6f3c1590cd537965478dd11515378e1c4886e9b7736ec53f4de19b7237426efc15907a537763dd806e92970ffc44648f391e6252a6edc7ef112d251e51489469bb335444f24dd79b9221e26eac9e50e09250e4a182469ba71dfc43b4dd1804e00946a54dcf89961c726e6c7bf1b51372e42c84371ac5372664b89689b8f1f6c6e2c6db0e5d370e36d87329b831b6c3ed87309b0b10ac6c24dbf861211041e64dbd8d5e226a6ddc619150d36e64f389449b6f0b2c0484db5871221b26d9c575112d36c64c083e69b0300940108d809b5f0e4c4364d5b9ab6217a6d6ca3912cd36ae6cc889693cf28e44f34da98f8201ba6d3c7db1131369639f88689b47132c39047378fca1cda6d0c4c70be1367e4f28d4a9b3b23bc5134925946224926cdc8991b33290c47a8a2310bd365e1138a629b2b23bc513885e9b27226c2bf88989b2301f40a2890d124f28cc4934d8f86120fbc1e64d8d8f2634626c5cd531135362647a8a431135361e1fa83cc9b0b0c241b44d83866a1c8a6c0c24714c535fe52188f51416203a6beca2b19ce1cc26bdc4cd00dd35e642b830107120da24a4c8f1129135de29b866a9aeb1f140374d73864a259447a8a43112d35c634c8888946f28e451b4d6f872621aa6b6ccaf12c935ae2188ca89ad3279c3988d6791da27c26b2c6ab1135358e180838506d1358647a8a431131357e192896d91e625b26aec40100dd356e5128a3912ce0c926acc8cb10d9355e66c896a9aab22646a9ca231aa329145214d4f944e28a45074d4d8ce621e26a5c6db0e0924fe510893e9a930e344354d47875e25e647a89789a8b23044444d4385de35060128023064934fe1c6886c9a7b132c28a4d3b8f5e222a69cca29149134de1c988cf10d5266e510899a9a6b1b8c4224d3389b21cba698c66d0c8d33be67789669a5f0ffc23f4d2d8602215c1c4836a9a570ffc4454d29844e2a3a4a9ca0912a5349e17783db064134961768373044e0c943998d2392ca348652289ee9a3f212c42485f50bee0ce40c58d1d8aca01ba68dc4b10e09346636d87029a2f062c351855b0ad21dea68ac3fb00dd33e62ad8cf89a270aa412c4d11934628c44c74d0f8e421c7c2b387bd00dd340e2c98d029a1b09c43be4d0b8dba1e043ad4d098dba1e243ac4d07946a341652289fa9a070b3c0484d0190aa230c4594cff8dba1d8267ec55d052e01ba67dc9ef148a250a67cc55d111133de42883bf0cc933d6379885299e71fe445f88b299e3279c677ca39144933b607f80fd193d33ae1a3873119d325d4673ca1313e933960fc872299c703241924ce183160f3266fc3cd036e199266ec1590cc9336e21783cc99b323c44f54cd781f60d2266ac227068d334e3b288a5111533461e6884b1169333e4238774999b08543914cb78012081c65b4ccb8d2a01ba664c3f91959331e3bb877d054615740374cc590aa22f445b4cc3921a330602d88e191c2240265fc7d5187532f63ea873091b7236c0044cbb8dea14e43bd4cb9801232de02d88db146223fa65aca3111b532ce1a38cb1944632be522896e995b1edc3da806e995714dc360866299530c0c1f483cc994f106c44c4ca590be3102651c4ed194314cc2524c9f845608b464ec00900fa237c519890c9937243403e4c9990ea325e4778a3a992b211442f8a15148a288a649c499092a1dd2648c4c50bed323e07485f6991b31ec2f88c8b899632266438c190c5a2fba643c6170c362fca642cba30c362e9a641c371066e32065d08c7f86ee2e1263ecc1b0c2e30e263dcc7518f331dc6018617180d31de3118611183131d66088c230c1a3102639c15b001601ba638c02b016e05ec0ad807f00dd) (ReplayFast.packedGroup 6 0x2c04798886d071a2c141768e571136292451489731cc62c6272bc09f013a395a798cd2f1602215c5828b1916520bb4797c5bf1e5b1b6c3ed8d39908a225c69c8a189e57371c755889a9e533ca478cc05d00c21a8a74bc41506cd38fe1818df49c4f01740308e270d4534f639e8d3c9c4f3c347138b1d11ea3c845988e3f165a3c6459486e30faa2c84794886d11662ca459e86ab112e292451489f31d8a3a5c5824f2991962c32793ca1314213c7e30a8b189e33389c71f8b2d1e422cc458e885510ae2cf45948b0516321f5c37186b51d0e292451489f31d8b3a843984e918c2a2c4271fc08100be297404180610f5e1bbc3bb87750a76006c24a84a104e61c74666830307ea214c430888a9c4f23d404080831d8a3c7c77e8b351e3238fc403805f00ba020c45e8855111621b445b84571d2210241dc83b71c4e1dea78cc08101063c6278fc08101063c7a792c30710a53b1602e80610f723b143778f21166a2c8434f862d16223c8e39d8dce9e431ee4050809f11921ce441e4ec58f72028404f80810106202445f883d16421ce439d8ec516693c7e37788049e3b138c6e24f1b8f0239ea697c09f013a0e4c6974f198f5e20122eac01700361752676c34919da0d1a487c90f00f927d650989f50e5d3c5e4608e0493bb277c4ee4f158f0621d2789c01902b239e2788c50f16213c3e4628b0c9e1b3bf459a4f0b8c2e2c62784c69118f53c1e683875a9df7214429c8cbb079219aa71fc08301022012584c7930e0123d647a8b0c92df2c6430c8b2091eb3be477e8b351e122c1446288551df62ce458c866d1c7e10542188b0905ea23d4782887916020f541c98f0691eb28d447a896f10da398e1b883971cc60d2271fcb191df23bf459a8f09160a231404f809d08fa11ec1b88393072e2c0457e8af905da03ec7858a3511ea25bc71f4f0b87aa3bec59c866d10f13c26462809f013a10dc1c6847c9e0f027c04e8475115211fa782c3db10f13bf677e8b189e0722ac3ba4d3d8142026c69e4f0193de23d451a88749dff089c1a54efd8c2e2c8277dce95010601fc34886c6996b002465a892e9df3020c03f86ca9def217c3c98a269deb365443c4ef39d561cd2778c6db1c8d3bbe6908a349ddb21043984eeb901a290e5218ee9948a282a773c30307993b9607481349dc7360443c4ee190ea3b7e6c088969dbb289c42f4d959b2a28ea76dc73f0c5e2c4276cc5ef0a1d3b4e3ea86e30e5d343637b8d0c9a531b6c1b888bd071a115c582888b044e0bb43bf8ed31a523b2276bc30907953b5620a88b49d9b03247664ed392de27bc1a38731082a1f4c45a4ed181c60cf2767c39b01d20e7a766c4a70bed3b2e75188529d93081468c4ec79a5225ba762c62d16213b0e3b783d29d831f4c44b4ebf8fb6225a477c9f311de3af652488969d77201c3ba4eb98efe1c0275bc0d506493ad639e8b2515fa1b6c759c2270e61359e11388450e62359c50b4eb1868e3abe5248ead945225ca755ca491d5328a44f94d1b840a0c846ab8d1a9d4f2cc43ed8b289d4b0bb450ac8f5142a2112751c01700321be2750c22715f93a7e1ea88789d3b08141944e9b894e3a661028d4a9d2f0e345864e9596322c543068b209b6b215c6da4e93818a0572748c86d08ae020403f83f51b6a112a747c39316193a361ea83209d1707ac4294e8996623a1e3eb88969d0b174c0ad4e7d8dba1e0473e4e838fa622ca740c38d160923fe02d8523134623fa73fccf10e0539f63eb8e71112d39ee36e87029cf314f43354e77917e222a73ac8bf111139ce37c88529ce3290c47a8e6f93ca1c0a736c4e31cd71f943974e698fae399e35788969ccb325c7204e6381f62be2730c23b101d397e43e8c97992e27a272ec38906020cda72dc5a31019396627187329caf105420d847b07de2c2272ac7e50e61394e1c2847e9ca31f4c3984e4f895e1c02726c5c111b5392e33f88749c931dfc4474e47844e1cca722c5bb0b7a32e2721c6dd0f1612cc3804e418f1221da71fc34b044e2ca271ec85510a538ee36e8cc38f021c0249ec009127a237e51988de92af330c03e48eb92ae148c47589aa9c7303ec1a54e378ec21d6c2a485229c6b034c1914c9991fe016a513cc99144d38ce17988da9c63226446ec4150795236e46e88da9c5f1e2443a4e2d81aa0c8a715c4b11c531c0464c89e89c4f214c2508e190cae2222712c25304ae1924323813b0282148428d8cb8934728c44d1440d892a156426a440b881a01a4205435983ca0d6419d4e238b9619926b8c8cd1c4235743df8d709c432234445869b1b99387e36d8c569c3b21e451a88f51486329a6aec4031ab9386e2b1855f0e39386667c853a9c2f22cc45b843b1a0538562b284ce9c27159426a4e0f9c161f0c3e28e0e9c23382c3e087bf1c1f332c0378e0d88062232705c889111610046654e09834e06cc23d4ccb8d2e332a4fdc87d146a23d44fd8a150eb219044224e078ff216ac41d4e05886e22da6ffc3ff0671379642685f69b5328ac42f4d1f830a15a46d44a598c2229ea4b3c2a100dd23b6476896693d7132c2fd4943883636f2478c29f00dd23b64768603944a217a1a2c39510d90d0e54d8943068a0dc4478899f10ae29ac1a186031bfe299a301c85515462a3c53f8dbb14be296453d860f0c0629dc39f8d73152e27943ed88f51486)) (q (ReplayFast.packedGroup 6 0x26d42e44581935a160217fc96305fd24264b082fe83c724d40f14177925a05da059c917016501f6489807c920b244403e405b9212016a481c90300b523a6482805a801323a400448e791ce0022472c8e50011238e4718008884f1f6c2134de18db6378264fc037193d347e04e8d1e9d97030c7654f318ba63cc2789c5d31e25385e0208e169c2323347084c8d90ba32327f9c6ef1fe50d6618583589ed31f546fc47378dc61cda6c3c38b1ed116961818d86820700d408142db812e0b6a0e0c0950381036601180d885b3025c16c420b804a082a104c025041108be01b822e846300dc11844e9807213a2275c03909d512de01384b6896b009c25a44b9804e12e2023c0990b49008601080468b4f02642d3500991963eea803c3931be134be4658d2e9c2b00bc70a4f1790b23c5a709c02f1c2513ce02084f289df010427744f1808213c2269c02f09a5012e01d804a8b6702842d945af814216ba2d8c0a10b6103b601580ec81e300ac07840ef805603ba079c02b01e50b9e04f82e685cb027c17242e9813e0ba20e7c09d039d012601d804883a302740e84d1384fa344a0e5c09d0395340e0208d02821b00f40864111807a0442087c03d021d08e601f8238822700f408944cf805e133a10dc02d0435073604e81cc846f00fc11b4235807e08d226ac02f09a9134601784d089af00bc26b4217805a085a10cc02d0431085601682149f3b02747ce4fb980563ee27a8c5591ea11036017840ca00b062c352900380da104a800c5370cc53ffe29b877a9a6b18545f64a179472285c69a4ffd8f52222a7fdc5370ee93fe641a8589107913de27b880c9fef14dc2cb4ff586ea335a500ca13140125a6514896893fb28e44fe4fe382f211e2486c855116924067f287eb00fa243451989011fc61e443c7805a9fe71ec43ba85590e393fc60bf83cc9fdf06c41e64d1f9116347c4464fed8f561eb40374feb995a222a7f4c2690795242e485807c9fcf0a5c13a4fe58d0a0f8c43c4fe390ee21d41f183e10d06016a7f0c2bb05720d1a7efc4231fbb1acc44d4fdb81a60f8c1914fd982e60c8a483c05b13a2241a7ebc85107993f563bf87229fa71e0c43b4fd197da18b46034fcf8ce63012508c5a31dd6399a4edca111426276a7c6cf8d10193f367438fcb9b023c527e4cf81181d3f1e36d8c0891bf237c0044fc58ce63c52470c2d900b623844ad4d639ac60f2a7e1c05b096a240c4c9ca2113253f0615682ab068d3efe1ea83ca9f7b1f6c7334991946626427ddc3ef11153ee605b817b01e53ede2cc84d90a2507be0f781ed07953ed642786ef0de609d41e54fb38ce621d27d8cd8110ed3ebe14983ca9f5b1f4c45d4fab858a0f4a4c3c22b0dce1cc2213c7dd0fbe01f44c384269f531aac7d3c7e5112d3e9613483ce9f4709c41e54fa186060f2a7cfc3e908f13e5e26c8f969f3b06940bc81ca9f37300c30f8b4a9f33215c63d4f978b32143a774c80d13df3ba44f74f9597da18546034f938c32301a7c8c5bf18093e3e4078f8d90ee3e2e51b8a0c9f13132438e4f8787a60f2c0be8cc69bbb1ebc3bb47c98f7a37723e3c7c700da1f22765c0c51d95265e51889969f0b1c0c38486df09693e0e77787309f031f6c6054f7f85ea106c1d84f7d994e2e827bdc06b00d21f2a227c5cb0d222234711844d8cc60a8c0be8cf900dd0db6227808b08990d961b6884b06c93de621186bd11353dde42089f511313a4e184885307960f4421f8e929eeb0b2413a4cef99de0c827b9c69b0d3201ba7b8c46d08ba0d9a7b7c06b00da10227b6c5a30faa1e0c4064f6b86760cdc0c380ee9ed310d408483689ecf285c4224f65844e33aa74ac2271d2a1cba6dbc03f1b6d3d8e3fd844311693d86015802f0bed3d7e3108bd49ebb1ce43924f5b88ae21b27acc2ef05da2e7a7a9c2051ea63b227abcaed01213d5636d86dd18a5242e518890a9ea7355c1904f51892a14f26f0c72f1bc21c027a7c02b030e37327a6c02b005e17e27a5c1870be9248e45d88b308622362080c07d0202244450489229e930bbc1904f3f88820dba74acce9068d3a4645e8f3e92e725cc74886911d293d0e51d887c9e23215446188689d233c445988b191e862c847488f478e7e389a7a0c77f10e93c4659488f51e221f6c7a08f0f16793c4658c8b211d2219b458c8b2916723d0c69e8b250db61e4c7a38f11094e38a27a3cb390f262ca436d866d1e033c043974f118142026c26c84e31e212c2636d8b089e8b0c0419c4f4380ba01843524f418fa61f6c59e8f3f90aa22ca4dbca29136d27a651489e893eb27d45254f3d918a21b279dc39910dd3ce64678dae9e6f07ac37c4f358f263c046e349a194522682799c6e30fca3aca4bbc98d12ed3cc600c80bd1cf13ca63b983d29e33030c0ad4f0b8f5e3bea76dc30110a53b1618488529d1f105444c4973964225cc7858b349d0308141924e278142026c55680830a26145425e84f29a530c4c42949f38142027c3e987e510721ea459649739e32389c47a8f2912e62cf442a88b7165221544368b2515fa3a3c5808d29161925ce78c8b21163a1aac7948e27164a25cc5988e6316521b6c44b8a49145227cc7628b0510ae21b442b838f10d23b6c57c4e57813e027420a8e571d0211f2731c0a1013e1f4c41c87a916521f945964973963a1aac5928b0d1a5e) (ReplayFast.packedGroup 6 0x26b285ed0a9217a30546048c0518062e2444d85bf05de29248608916a17b42a486a8c1b184e305c5c5889b0b7242f452350f3872e21b286ad0d50c1a30e286ac5b70c1a43545c750c798f6431c878c855116d43be6098c4321db183461250eb92fe3414712875aa18f431c874cbc521cf2efc3068bc0a17342e40a150e5871e21aa863d0c721c72e24870cb8f0c1a2e2a863c2ef2152431c60a8c09180e301460185bf17ae18645a5839710da215c60590d31749437e444888d080632b2863d0c721bb30e43068c1aa1af1b9c2754101883a0402863d0d7218d436e36d8b74a1b30c2c11a50d78b720bbc85490d5184e30643128bd9169a0e5c4368857183a434c5d350d585de184c3068b51188a2f741cb886d10ae30ec5d590d38db6434682d90cf935a291a866c6db1875432e0e088e912654326004899ca17b0bbc85e50c7985243163068c16a1871b6c6b350c18db6302a4d3c8e3134d42fe51290bd935a1b6c60e50bb971a1aa45c550b78dbe42da85cc927193542de3708c9ca16b269429250b396ce0e045c250b194923674857c85f215b42b41bd8381170142b65b0837716c542a685490ab18521ad460c50ab8d561abc60b50a9988a309c3548c36a14f0bd41a350a584c61de2851cc410ce630ca850c5870b22144a84fc2711f0d42765b8909b8c2e2db284cc5a10b3a255a84bcc1f184230743ea875aa12b03ac1fe8338a127424c5b183831685424e1be837b167d424642485ef092a19a2847cbb10f122eb2846c1b102b901161c180450495422e5d1905b177942266228673186d421e0d581caa10b1f240379083899a1c8a840c2c9059a07da83fc2711fda1dda83ecfed0ee941ee047858d20f31df45558272a0ef2d645aa8f6d169141d60da8110a0e716442794e558dc63952838cc3d0ce630ba836d06d177541be20d8ba0a0db416c5d05063a0c641ae631878918a141a682d8bb31d0e2ec2833c7d50eb141960d8815aa0c7318c82e8c50a0c33d543c48700a0bf284c4e8905d8dba1c0281bd03718ba1e24625505b8836226a82ccb5f188a415e3178c009de331445bf8c5b1de22ee282ac08b100d414e2ca880701161b2a828c02d00560cea827c6f70d930c1442946c58d920234362504d81120214365504b903a20843ba50498b9a1bd44295047836a0432821d043208b4114316863316a141165f986311691410e6208b5b0c5e2ff2820c4c70a1d40fe25e850ea027407c809503d836a044a65fccbf187940ee182885303d60cda81cc339067e0c1410b404b8136012a81bc7830f26312281aca9d166a01ba819cc390c622d4a811d01520461e4c818cc390ce630aa817cbad15aa2e02816cc17205719cc60c501fa03e306430f8b50a0431bd437b801c94a7294c8108874a053409435185f0a04f00bc2628f66a04b17dc0c485f0959b0c1c2e7885291eb23d43478acca0474054810c87707b62e3c3398b8ca03f185c3188b4ca03b03a4097501b943a185c5195019938a19cc50e5017892a13045724ac9802e0c1c56450159e0a21d43c98b90a0273104808cc230c322d6a807cb8f1716185c5cc500d87b61e4c56a900b9b9221da7b3c313007a00fc1b24d8f80d6056a57ac6db15e3089c576c9ad0e662ba6304834a95cb1dd455587d095c32ed450d81ed06cd2b763918a5783ce295a56ccb41071e2e0256ac2051a4d2b463ba8aab0fa2159c2b485fa959b194c3498aab00dd2b260718ac586760ce414f82169583172c29c85310ca613442f84a5394a621d255ec20506412ae65d1830b061a282255ac6ef0b961314558c53909492ab639e886e95571dd414b877c94af0a4c10a4a53978a19cc5e14a45840634624edc6d713b6205200eca99003928ce5408a32946329f45184a2994ea28a2510ca6d1441287e5508a1e943b2a2450e4a1b953a286a50ccaa51431284e54a8a12941329e450449e394d2278a4f0ca6113c1277e54889de93a32a344e849cb94ca272a4e3ca71138d271654289c4947310ac6c7409194ba02424dfca5d137d26d652d89b4807700a401d403194aa00c24c5c01f1315012e014804a809300a40244021812600cc010409194ae024200ac0150121004e009809080230044048401d95d20072519cad1003928c6566801c94532b1400e4a21957a007250fcaf10039287656c801c94372bb400e4a1995ea0072509cae500392826564801c93c72ae400e49e1956200724efcae10039274656e801c93972ad400e49c7958200724e2cad5003926fe556801c936b2aac00e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c0310039262e529801c8113022400e403d807a007202dc98b00b500264c5800880fb274403e48e793a2239a4d4c9d113512416504890491d3282447448e5941223924aeca0912b923f650488fc9223288448845c994421722471ca2111c524de510893692432884490491d9442247247dca2111f51bb651986ec921328cc48449a5946626924a7ca33129d246e519891a929b28c44a6493b946224ea48bca29122d26b651c8f6683c728e40f1498d9472271a4bdca3912f525fe52289c4816726340594963931a25fa0bbc9df02ed25864ef89ca926b277c4df458194261602422ca1f108924b650e8844922f2864422491394362112376c9e10dd924464f186ec8b93))) (q (q (ReplayFast.packedGroup 6 0x46068b489ad22ff171c471517d8e0a326c2a98cc0a2f729d45868be31116223434d8caca2f3081436d916ca2ef42cc42f5175964e2b7c4ab517385b6092a885d10b175145c6102916ca2df217c512916d93ce36b43828ecd064945ae3168bf0a2d31ba48b3c5c51359459611282211939458e3168bfea2c31f14445515f8e421c741508214a2bb0f5c1008320a2af1ebc8ab8f73111144e68ad85a322722eca8adcbd5071a2e8a8accc5d0b462fe28abc7c50dde222c14f82950e461ddc3bd84c50b1e38628aac9170c8e192469c86e50a8615bc09d91538a4a34d64d18c988dd71ce489b85a318a9046608c86eb21de31ec69a9151988a453e613860d182945064be89c91c4a0eba69ad0a91a6a300c60b8b8b183216e4177914f2296450460f514f8e7a44063108bee9a6b34d48808b890c1a2e3a880d14b21520bbc8a785b70c1a44028a7cc05181630342df8d38a29b0e5c5ed514b8dde1ebc444888b0e3a15948a4c18b0d3d34d639e896792ce301c3078bf292cf183469a46eb823242a4375896718862e6c6128b7d18de18545ff873d228a44265db8ad998b22a1682d841b06e6089c8844967950a2a946228b3d184e18544b38c00950b42a41d18a8516c22e3c5c586150c322e1c5a0873d10e22e4c1b88397071e2b64113906d20de442675790a6950b42a41778a85185230642df910917b9449e39c871ea2132c8454490ff220330f469c8c3a950b0bbc8548a8516da449c5248ead1d522f6458c8a8121fe307c88088711a920dc45d38c1d08363352880c73d183a2fbc72a862f044e2c7688b8ba6950b185430c9101150a2c745f8896789961cf4434884710921c8438e90250f86259a880c2ef0b7e44241779117220229247568b6720de2e841b98347044e2f82884d1091a7244dc438839716a944de39e8bf6a21344dc884873d228f0e5c438514590ae21a28a1c37319a9352642b8d48a28334e460e513f828a036448e8928a27b106c1a44d398dc61f9469c513b948e225a89cc38d17c944de5fc8a79162243fa375d123201e1bac89acc6d22673114898c617184d44b62658c008dd742a43758c2316da0e046cc912796322a0444b8bd921fe42f686d8c1e8dd7449c854912d0dd629246ce90bd2243447462050bd8c2e2f9c88c86e318ad350e2e684c509491bae890898d1b5a42f43758a85163a2f6c87f8c2f0dc630b2375c3811a86226c20e841f112e20fc30b8ad7163e2a245908bdd21fe30f437486eb0eaa1fac327890f0282238a896d12d224f449c5b8512d85de44844d685bf1852185c6195121944a291c88e90bda242225a08cd0a90d8a0e8c85e8119189e2e446288c1b18560bbc2df912d1492245c5ef8a8d164a43fc897cc490dc6311a896ca8d164a225c5ef90ff21a731243f28c4682331b141d190bd0232434c891cc4318d6446e30b8c24a1a742a48698c231502309c5b68a7f16322c5c5678b8b0702447410282ef144a288c5ec89e71b5a354487f83211136225c60f83d907ae107c20e86dd0fd61c0c64d878b1981434e80790a905de434c88d9123186e2a0c5698b1b150a2dbc58e8c33040a0e0488e8bdb144a288c87f89e71b5a354461787030642226c44b87eb0f161e341ec912b883e10744ab512385de16fc50a8a23224631b4894d11d16fd448e89191278c2e2dea892c84f06d1448e17785bf135a291c44b8a1514464474890cbe72232447e3f28c56a23b0e0442f511ba236434a6cbcd971445446e88d861717cd446e36e861722332a7459a90ff18bd434e1778a8916422dc46148c410b7e0e045ee885f21fe289461e86dd135904662eb90a921a62a046138c2516da29fc58c8acf182e2e2c10282ef17b243fc60f86dd222a29244b48ead122e171c2e29119174e106c1b9834706923d24192821f07b2236c48c811901b144668818bd8a22b225c86dc7e51839434e2eb90d3186e2a0c5698a8516de2c745c68c35040a0bbc5ed90ff185e1b7486d8a4912d23ab448b85c10b86442c5d4841b06e60d1c1a48f49064a087c07d83d901b2239448f510b97b6440e42b8d3ea1b7225c3f28c2ca1a716fc86d8c43173631bc30c82ef222e2edc8698c58a1b716fc86d8b8f0c322d045c986db22262e745c0910105ea433a86dc5bf05de445430a861922062dfc86d89ad148e445c880510385de442c6008beb16be440c1cb9105222e244c4388bb919ce1cfc62d8227197a31a2885c2ef222e440452489170db62f84881c6dd2212442c879897310923d8488151019136416c44b91010fca2eba88bc85710da0e341c78b46a22b0bbc6228a8916422f7487f8c3d0dba26b452388970fca30ea889c857071e21b2885c6dd221643cc88451118fca2e4a887c141197144367438b78a2171b6c4248f4d1652440a884cb5715f2298487f5107923a240a882caa5167a318c87f8beaa203106c83791011761440e87f8f54a20329b458290ffa1be1a6c34c90f7995a431e6ae888aa17b431c20a90bd21ee43a287ecc3918361aa461550fb963a00540088013138943de63d841521ee43e686e8c08a1ef215487b8c07180618645a5886d072e2f5a87bc85521ee3064312886d169a0e5c5ec50f790aa16dc306861316e22e3c5a882ef10da43341b8838f135a2eac61d897119a943d64bb8346a1ab1b6c5c950bda1d242f463d50c185de) (ReplayFast.packedGroup 6 0x329c8f08e5723bd47867be91dd8c4a445a8ebd1bf0402081401280770d5e1acc5248a4b12d23c9c2278bd9155247148e68b192395473634b8e0ca38b1dfc52a8a5b151a1ee48e48a989553222c444840112e629e65408cca8323445c5d04077a37e0bbc44b8a4913d225a48ae8aa900ee3d2419283d5111a222c4b9877f238e474c3068c1b1502383a03bc41f112e29244b482ef148e25ec756820500ee064453c888d07aa0c8c1d880d503320d2488b8b05239d29e610288971492292c7938ea912e61a5c33ec77f0cfa383c3dc8029005e29e233ec77f151a38446568c4b1892203c11d8e55188d064620f8a4712f6292475682ef111622241ea8973076247348ee407783f6081403b8071149225a48ae844f05de350452689dd148e25ec4f48b0d17be475c8e387af0f7222345f18be507aa471419183b101a2064447189030cfa168436b51d7948e25ec5248ead05de222c8e883d517420ec48e6c19906912aa68df8897149225a422782ef1a822aa420d91d71cae47847a4832507aa223444586972399478610291dfa206473a8eeca4912d2222c44483d508020c8c66580d523b7445c53651d7883a225c5248969089e27a41778b0d20de475c7a483d5111a471c44551d795862c2c52489691a82292c793820517be47443bf87b917ca426440651d1949225a444583d50646035488b4aa98c6e46fc44b8a49148e25ec4b4844f05de35048eb83d51e920c8c1d8820503f603440a2892923b2100420191d1155225cc59288e3111247143d78b2ca3a308145248969089e0bbc6a08a4b1e4e476c0fd820503f229244b482ef1a8200bc52a8a8d11c616ec48b91d10db21c8a8edd1cb199622228ecc60d17b1475e8df8897149225a422782ef1a8227a4446888b12e61a5c8e391d1239a0c928eaca911c2147363bf8a4913d247348e9c5e50e1147465248969089e0bbc6a082052399473e5d68a6d1c1d47363bf8a4b1e4e472c014802f151a1ee453cca990c42203453c85990e7a14528e5c77f1b9a383c56d8b2318964726407880d05aa42628e3c77f0d2e29d46658cad0f8a2f8c5ef86dd040a1c0a8e2c5bb0dd2245a8dfd1bf23871abc5b651c18dee099c3bb51bfa3822d9c5328afd1c222de43eb91bea383225c5248a6515fa0bbc5b38e0f16e62dd436d8b6d0b6e245a8dfd0f716ed3be66f78b62889f0bbc1ec80d70645018608c8ef900c2113c63751bd835611ea8d8c015002200fa227d1ab089d45f619181690761458e5db8aa1868e089c62c4a2d8eb615243b0444f98262df4635917d189e304c5be838110be288c6a8889b083a107c44b8a251b5a462451689dd12f618dc59b8aef05de2a842278321064607ec8d8919d236e458c64d51b7924e253c12d83b3014e05128d8c89b083a107c44b8b3715de05cc0b4816f233a0ecc36b825b1b66253c64d444fa0b62edc44d841d083e0f541ec844e95431f4c2e58b39154207e419280c9233a31843778a570efa1ddc29887b30e3601bc34985f8889f225c22791639bb63162227cc130b962a7c59b8aef193633042a0844f236217c460984cb22c546c659c8aa10d2617bc037919d18c2467e37787b30e45113e2a08be91826172c2fa87d30b962ce4550869300de467463086ef0f661ddc148826304ce2aac59c86590a6e14e450f830d089d46763f28c58a2fb31ac2e5838110be2894177917918b101861d18061154a2cf45bf8c1518da172c3488381111a222422683d5054646ec6288e0f0f5e4674204406180c2467a886c7950b422032744c6dd0f161d6a73ec2050db63b243f8917c98e3070436b444f8022382406340618b961a447a6910d00c20e0459a8be7223211347078e110d4e313463282051cf901868868691111a222415183d50b963d341d191b11d121a9c2278e230cc601840418b3518e246ec2fc8b25236b1ebc7a84e89a21a1a4444683d51112172c7a683a3236a46dc8dd91bd1c1e1ebc3dc8e89165946f62e586911e9a2c9487f8e1118923a1c62551bb840a46e64768f48a36f172c3488f4d166a44647088e8718c946d6348888d11120a8c2e58f4b081146ce1028708a3631a4444683d50b960bbc8d7d1af14914436348888d07aa22242e58f4d05de0e8c57e8b7b089a443452491af216646662018d5d19f2159c33491990bf1443634885cb1e9a2bf422686a716ce43fc708910d16ed46be4b491ad8646442606485f49df3046477c8c6f221246ae3578c24a353319c8d3c7db18b144265be8c250c32445c884468d80b6273c3464ef987463be459e919b18293be677c919f96d6467c8d2c6af1805468e15a8d90a3430e3423b444d911a22242268664a33f29f458a919f1812383c5eb519f94fa2c541028bd71c22303c73e8c0d21ef437c34a869721ed3be617783a31df2466a8cec17d030e19a42fc91918b1a3d4277cc691111a222415183d50746017458c8ef90812388c72b81371b7a46441d8519b8d22223444482a30b963d342279197030e01bc67c8669233302dc83251978b961a442fa5195870236628c9c7d7194d46464b18a4ea31f1ce48c6cc3b0fb630fa8c5c62516bd1a06340867d198146261c0915d85de45722efc325107e177c38244b7891212da722c1fb040239128c3c5bb0b7a236a8c2c86d222e460c1cb8b43150a2d528c1cbe1150a2e8265accb50381)) (q (ReplayFast.packedGroup 6 0x323460d51f7898a17c28f9c72904854776177915d064623a4053892b0289093e1278b2d965a3112127c2ef00c20f6c8ee91f3150e2c7c1278079183216dc35e91fd113547a635e8c18849f473c5b88b21163e2a1c31b82ef07b647dc15391e906e60dfc5d58bdd16a2215c60c85b723fe22645248a47122e28dc4bd86d91e0a21dc1d883af0d0e1a243bf8751049a093c4748c3d197624ac3bb81450ef6028c2c78a1d0616361c00951e9963e2a1c17783db23fe47a444c51ff8fe230ea8fbd1cf16e22c7c543863705de0f6c60c85b723ee47f65248a47122e28dc4bd8f0510ee0ebc34386890ea20784141890712aa096a8fbcad7150e2c7c8fb8bdd06e62eac1ed88991b26241403e890b125625548fd8f0510ee1a1c3448c990f3e30e48c78d48a3f70bbc51d8a3512d2245c4bc83b1075e07843ab825b00aa08040a291f981a20c9a8fbc2ef07b647d46c991e99492291c4b48a3712f6113c8ae8f0507621a1c8f48925193147d617783db120a242c49591f51e0a21dc34386891932351e8ae82831a8e25928fac2ef147628d44b4897923d20ec28e7cb7105de0f6c6208381237630e46528a25144628dc4bd8d5110ee0ebc44c877f0e9a09343e991cf0eee30f28f9c2ef07b619fc7828a3512f235441d883af1132226c6de86b3013618945b68a3b0c6e0f6c8f98373163947ce15a896905de3d248ae832323d207ec2ed892b122e254c3ab825aa3e3035c19351e985de113c19180d102894776030841b013647748f48baaa3d7339c48951e9a2062f728eec41b23d247745b151e9a3d60dfc20d91e8a3d719fc7828a3b12d2106c17783db064603548f4c60d1639479e88b8b42a1c30e0417783db144a288c51b8dad12f63c1443b91891e92113c191855503f603442ee8c991206238c50a8925129a1ba40a2811984b60eca030c3a3023201845808b9b21c2466c5c451998d22222444685cb233211328f2c6af1715476e5cb91d78fb62e4a8eac88d11161f1466551d39702440c5c240778dc21b7c46f406182320e8c0308c43164201dc8cd8c0680ef2dc403b8bdca39f1bbc61d91c78fca30f2872c85721c901de5908a8905de383c61c82051c1643dc3bf8c3d0dba1c0c4f28a150b6e3062030c06100ee43b28e2c5bb0b7a237a8dfc6ef0e3d46860f682728203107c08051159b7a3092790c0fd11b53a9e4a2824280ef018403b81189cdf035c0688c991206236c47d82210042091a03bc0771659398e2db8c26965b18346134aa9942a39ba53cc30b061a2862049c093012e092a4b9cddb18ad19f662b87db18c90ae609b866483230abc15c824280ef01dc04dc5d718f501de17791bf00ee0dcc1bf8191239a026c33e86af16322a0470891c71c1519f68df837f06e619f488b8b048cfb0bbc8df809b06fe0dcc33e8973165a2aa44f28d510c1a47345408cad222a307a4b9c88b111210048f2467d86fe0dcc1028e62813747341bf837306e229e404d86a70d5e2c647318205155227946a88899082a2a046568c1f0dba28542da844d110e332c14e847681370dcc1bf8a790efe0dc444b8a49149627a44b48f270cfa22341ea8973064e0324753809b013a04d457c497386fe0dcc1028241101e398c5928f21166119f644b8a4b1e4e292475489e906e60dfc53c89730cfa3a9e5548e63a22e473a554c77f239a1c0c8ed8cad1ea919f64b991cd040a19f253cc88b111210044b991e480ef46fc03b8a79238a46843578aa923a6398c75351d39502473470891c7995a47c28d0d1c7165a46844b98e57111a226c1ea8a4912d23d228d0d1bf238e1dfc17791a1111a0f547a48f5312d633648e98a9121bd474e7aa8702a34346fc8e391d30c1a226c20a905b0efe479c4b58cd91d9247545408887113610548e68ccb195a0a748d09068a3a71dfc1778a4913d225a48e951c7911622241ea840112e63d2466589651aa2416c8818a6ca38b01dc8e883a323ea46fc53c91d7238e29248e2869723d647a45ef51eb911a0f548df877f05de3d4c5f051c594ea373465691c4a38f27a44b48f4907aa471c44651d78746222c1ea8f4912ca35448ee906c94f307e41028a79165a222c444840112e6332c0178a8d1eba2a643ed8a9094f329e410291d70d5e47cc8f551f580ba017c4b98409111947ce60d87af0f7247c661087d7183d47ae10287d30746222c444869708120a6c5ef91eb23df2f948f6c7db17c147ae39c8834a3af0e8c836885723ae21ac1c78625168d47a63d787b923bf2f8c7438be4a3af2f7c5f087390fb62f9253cc20514f2475c596d1e123be2c9473187af16621f5c59651e1951a1ebc3dc8a950fae2a628efd1cd1c1e38446568c4b0fae31228ebc60d155129e653c91d18d5e2f6253cc20517be29e43d787b9238b2f8c3eb8be494f30bbc8e8918280ef46fc03b86a70d661abc8eb91c51132329c20a91e11cae477c1778a790efe479c4b5896519b23b245488a79239a32b48f4844d0b6a285436e8c1ea3d3221c665829d08ee18948f151e785de3d2419283d501aa22348f18477053a47968ed8ccaa3c70e5c1c68b4294f3222c444840114f1472e39e8868a38b0bbc5248a4b13d225a47938d41089e45747a483d5111a222c4b98697238e478c8e291caa3c729244b48f4907aa222c3bf89e905de474e8e98324a3af46fc10291d71132) (q (ReplayFast.packedGroup 6 0x24468be8ab315f60bbc1ed86b30d6234fc51d8a3512d225e46a8832307620ebc44c80a72345172617783db122217241b8837307020dfc3ab889b1492291c4b4897b07620ebc51b824d026e172c17783db1e0a3f9443b866d0d060a0c913886d222e17d42f88847109642445a180c901ba388c3348327144248a62c681f90d9607dc0458238a44f172c54d8b3312062474611861517fa480c626820524230c9c05380d89253004c50d47578d5e2c7437645c99222172c31b82ef07b645f48d78a3b146a25a44bc8d511a823d248ae832307620ebc6de8899113607ec05382b50d660514494892b123a254c06c825b0fca1d5c48b85c900022c9c91151af85de0f6c782866d1a7e46bc44d517d85de0f6c8be520b8c6e0bbc1ed920b147628d44b489791aa235047a4915d06460ec41d78dbd1132226c0fd80a7056a1acc0a28929125624744a980d904b61d5c48b85c90002488c3188b32a4170bbc1ed8f0510ee19b43418d47241634fc44d8a49148e25a44bd8d4106462b541d888e90192029c48f80d90c62484269fc6cd1e09244690f8d3f06e60dfc4884d3f85de0f6c69f8ba5244e45f67f28a3b146a25a44bc917ca44f2c4c53d863705de0f6c8d2889b1492291c4b48ead146e25ec1a48f050762066434191dc9a7f215c69f8bd6a44b3f946e48fdaa4471ac435982ef07b6488451d8a3512d225e46a8832307620ebc44c80cb2345488635886b305de0f6c78288770d06351c66089071936281491088991492291c4b4897b23ba0ec2910c2ef07b61fb415a87e3075e1e844be896915a9351e1778d46a20f441c06c521f962629ec31b8c110702217c90ec2ef07b628945118a371b5a25ec6a88f051fca0ec444d86830d664772058c41b01622d8c5b3909b20c3440c5bd454f8e964182058c41b049e0184058837106fe153c8f9921d10da445c4388847175e2e9c90f86af0c2a28d45d18d510e7e225c3ed8bb2a43f1abc20d8b0314d6172c20e841f05de0f6c7828fe510ee19b4341877f0be217d4064921f112e29244b48ea9064e080411e8cc10e6a139c64d521f960629ac3e989010fb62ec45d9877519261ce439f853109a14876058837f0836244290dcc9710ed485639c8d488a9f018412780b106fe0e0420e841f05de0f6c6088a9b153a2cd45758b330dda485451d8a3d146a28fc4f489691e4e25e46a889dd112e4424336868f0d26153c0378c2300ae18545fe8973122a26544d99217040a0c9c0b786d70b4e48663c98f84a42f304462692110996032419381f9233e447a902c6ef0e45153e33683811822107420f854f240944262e58c230c2a2ff49018c4d040a442419352058dda2ccc5758b35153a2a6c347869300de09ec902454f8a8201641c08c1106fe1bb444b896916662bac59a8a9d083a107c20a863705de1a4c0378c230c2a2ff44b98905241e24cc19381c1040a1b5c2a79216a41f2414907891f0006036290bc38117ce0dc4626921101920c9c12092170dae20540dd8c6505c611f290bcb3315d62cd454e8a9b0b32426463287c90e760b8c41e511fa23e317a90acc110dda172c5998aeb1536107420f82ef07b63c147f288770cda1a0c611861517fa480c62682051c821e7c66088e91932326c48f894d12e62924523896912f60c9c06c8003014e0462845c201064d1bb63578c228163106c8fe80b11616440c58140b1a3fa107420d841f0c6e0bbc1ed80b112d235047a4915d06462b540fd80c90dda3f6c30c862f0236032c60185cb0bea19b47828a3d146a28fc50089791aa227746dd85190dae225c6d98c9b183a1f948db4dbb95862aec5638adb071a293e42b8aac8ddb0f6c17789690646032420d8637074647cc376874d146a354448885cb0bee445c8178b1d099618548454911a22e2e923a6c3db12d23d240fd8ad505de0c8c8ae8d41083a107c7828fe510ee1a0c8ee88e91206326448f894d1216036400280a9122e484c1d98963149e225c6ed890112211bb620d86af163902c631b897d147629243a68f0512d6259436689490dda18646dd8acf112e18dc0588ddb18391bb620d86ed083647cc44b86370162376c88b8bae8a33107420f82ef07b61ac444a890f1936238c66091b70a321e3c3748758a4271d4412d52078a6216ba058c41d083e241464d892b016147ce5618abb05122aba376ca5f14e629ac144c85721e502c6782868307b621dc7f2841d083e0bbc660890104020a0c3cf8289076605140588003000a28548f986ec8e9b28ec782868307b621dc7f28a4912fa107420f82ef1a823d248ae920723ba07ec64c83b3129a096c567874d1ccd47f61ed82ef23fa28ec4b4832301922b546ce885f2423304462685cb0bee132c5fe86151845483e4828c9b123e46dc06c80a9014e245c3ab83b2a3fb0bbc1ed8f050cda482c8fe89691b3a0c8c064885f182248362e585f4a4170f6c5998b132376172c591862d24062c3a904c1152025481e524897d1e0a1a0c7f2841d083e0bbc1ed8f4922ba47740fd8cc1120e0ecc64d89550d62096c4808896a3fb481c8fe5045a4064112903d209240e185c54d52098c2e2baa903ca490d5e3c14341866d07b621dc7f2841d083e31ec30b86150b962ff49018c4d0f3e481666089731935480e26585f0a4033d248ae81fb197147f6782866d07b6300c61185cb2376) (ReplayFast.packedGroup 6 0xf647ec50d795ce1f6c56f50b78c462e9277fc1fb064938d617783d91c692c063118b6a8cfb1f6c5ba45ff98d62f9c466867c80c301845ce8b8f16c22c0477f8a49148e3ab42ff509187ba21dc14183aea0c3107c20e8c9a8bff17fc7e7c619171517fe5c28b4122260e5c5c08b8b10e20bd420d8b93044e0d3c30a85ff170e26b439e86db17213bfe0308b9d16022e3c8f2905b23a532ce3cf8a44963b0bd489e4b0180c2403a3abc2271966217a144ca3b146a25fc324864702820eb42bc90b7122d04062ab85ae81632c0400880150026278a030c061016204045bf909116fe2cb460a90891e0a28ec7568969188a0bbc1ed832315aa0324628913118da0a245af863b8c32309a144ceff109243cc5f541018162018431d837102022dc45b7922f08362d8c84e8def16f5040631d80b100c20dcc1c0837f02021d5c1444ae1946e3c123abd22f0eae30ca080c63b06fe0e041b982890c760dfc1b9837101620bbc03081010eae19cc7828a3b222e2c7443885bf0c2a245c5d18baf0e7a1b6c5d647579752444c5a741018c760dcc1c0837f00c202c43ab841d083e0bbc61990a315362bac5998f05147628d44dd897f1aa2225c61185bf0c2a245c32386490af212440a08c9b121e040446f899b21ae182a497c67f1f9d18ee05880610c762dc45b7922f08362d8c5b3909d20c118ee05882ef00c20f6c4978c2915c2479c4b2896d12f2354452083b1113618ec78251e795c20f6c7a4915d03f6479c6148b1f150e2b5c17783db0746294c78285550cf6240c8548c19113616fc5248a47122e25ec1d8814111c648763728c3aa3cf28d46a890a9113536566148c411b2a0f6c1778f052216217a8c2c5f5109a1c7a885ca25144625ec6a883b10c76226a570c41b17562f7488189cd988223b46208d9507b63d240fd82ef0646457462091bb1852107420f8b1f150e2b5c1d18a531e0a155433d8cc1120e326c4aa8a050d6e180c4e6920122d21e843f08daa939b25ec4e6492f81620184570917d245e2a0c5698b1b243a217c619892f12ca25b46a88a412442226a497d22f16362b4c541917d125e0bbc1ed83a31e9245740fd910b169e488c44d8a49148e28dc4bd8a531e0a46bc1d883af0aaa16d448391dd122e255403c9212a21748bc8858a351aa236f460b510ba45e46bc424914d10d92b8620d8ae1230a25b45208f050ce6442a8c2c92f15c2107420d841f05de0f6c6a08f4922ba0c8c56a81fb246619cc3558f05147628d451f897f1aa227748c280cb0c3218bc08d8dbb0dae02646d98c9b183a237c2e29154a30b3c1451a8d51019221cc1d191e7222e4614836902f1092478c91852338836442a570c41b082a24bc17783db10e647d43398f05147628d44b48d9d12fe35441918ad50192217c626920917ce2ed435588970fa62d6c1c59231109a16d442488510b9e1734323891715c2145c3aa877d18bd48c62fa85f70aca132c351804b030a04d28facc330c2e305a497c2ef07b624bc9178a8315a62c6c602867f1e0a28d44bc8d51075e226444d8d93056a1acc8fa522f8ce61aac782922d9b02226a497c41b049e24bc6028ba517ae19cc3558f05147628d44b48d5115aa225c6048d490e723f22497c41d083e0bbc1ed867f1e0a28ec51a8a3f12d225fc6a889dd1a823d24227915d064607ec06880d5245a1aac2dc88970c8e245c2bc8755092224bc29289ab00b62a9c004492f80a2150c36b860d038224bc567890aa45b0354068867f1e0a28d44bc8a3d1402106c5698b1b1752146442b9184849f093c6028c11245719cc914cd951e09093e20e841f05de0f6c33f8f050c4628ec51a8c3315362bac599896912fe354435585b91e920c8c44b8647122e07ec068857909223272058c0b116fe093c848c37307020dfc5dc8c6d22262d7a055c199015605126a3c32301923c1433685f4849f093c0588c150b962dfc62282ef00c20f6c6c88c6d1a8e28ec4b48ead06462b540648c511dfe2d7c0648c150bee132c82b4eff96fe17dc88984cb1772012c5f583970262316c07a8efe9a8f30545bf85cb07b63c146a3896b19b219b460a909123ff3004896c615184d42462f884a72406314474c8c5a9a8f19b46a34ef9833647726c8cc1505de0f6c8dd8c511b2228ec4b48323019218b489685f69b230f6c8dd8c51182a3c14336862d240630026a3c2ef2359273605380a9076626b415992128163093c31b806101622dc44e689cf06e60e041bf8289975631041448bdc939f2c7c5438ad705de0f6c4e78a3b146a25a44bc8d5106460ec444c889b1b2605a405391ff033a36424e7c2ef07b63c1443b85551a8e1a2c0b6817307620c8c4b4897c939b106c5d58bdd139a0e041bf8c4105130a245a849cd97ba106c5d585c922063102345c68b11d227322e4cd9507b62c7c54382ef1e0a21dc2e48173122323b419145c98aaa1a2c4e7805b11da4572058c24f0c6e0bbc03083db016217245b5891106e2470c44d8a49148e25a451b897b1e0a0ec41d7866d026e093484d8b7b21222cfc1ba8ef8a123172c43685f50be2211c42588572122032406e8e230cd2272c9148326a44f004c4e5491194c62bec17783db22fa244444d8a49148e25a451b897b1e920c8c78283b1075e09fc0eb80a70d06240c48388e9126e25544958209028a39048d1c07904b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1e94724cbff0c2a30926ccc5cb05de0dfc8b18857071a32961bf89730f4b2ab462c9179189d05ce08d85cb01360bbc03088cb11921a440b988991492292c4f489691d5a3c9c5f287a5168e17d42f880c9194a2e841b98347064a0c8c11d83d51c92203a652c4a710ae0e3c4378ca51b320c9c1ea888f0efe1c5481ad1b317bd1e9617783a306fe045434885cb0bea17c491980c924760c941918669040a0f542c68bdf236a223a346d0650cd105ce030809b1192232c8f7411b8136018420a841f083610743d28a49149629344f489691e4e277408d903517d22edc467885718ce469c8d58d9506e2172c177868d07b20c9c064817302de17dc36b84a70b462ffc5568c591a96313a6cac371048208146ca88128d1b0dc48708a9f166e2bbc177868d2115438616b8813101e168c3cb8bff155a313a845c37f16ba2fa454f8b3715de0dc484c8c7110261b5c49882d3048206ec6608475221a0f546278327155a032402581348d1b172c31b85d70cda1a342fa80c9139940d620f85cb05de232c464869114e641bc5858ac317ca215c2fa80c923da27346cc832707aa0f64447877f239136661b88241040a204c5ef85a3155a2f524e6c2ef07ae422a08dc06101361e9452689dd14963c9c523897b149225a420d89cd17d2233c1278c672356106c5db885717d22cdc57782ef083a107c20a86370bae046c8d38d99206a0f641918f4902de081436b8d95989e168c6ca5035a2ba0bbc6a0909918e2472440986d712620b4c0dd8cc108ea1e141ea83231e9207ec8db4d99a2ba0bbc6a08fd90d1b1a348e4411b97d22cdc577915d05de350420e841f082a175c71a9099234e204c8e482d30d1a1b5c0dd811b08ea0f541914d95955a2ffa4e6c41f0b960bbc46588c90d2241bc5f28857139a2d1c1c785f50be221bc0648ca586460c941ea8205111e1c545ef49cd8b961a445618b0b22ba0bbc6a08e3523da47243bf888f07aa46b23d2c7a50d5e2f644658c2492e718bc5ff47a5912e1e945f488c923dd1e9646788cb235117fe9218662849f0e344658bb68137026c63a809b0bfe01844398b3315d62a6c62088d105de1bb41278c33214648bc782841f083a28d44bf8d511846225c2df8615142a191c1448bfd0db21d546268c5f09961cec2e4c7a70e39093e04d80610bfe21cc4698b7b049e0dfc2e48a47146e3c143368c2318821a0c1ed88771fca29244b485cb0bae2ccc54d82ef0c2a2ff49018c4d040a387c3cf8327135a240c054891d01b1172631b809b16f617fc030887311a6093c620837f0dda175c5998aeb11a2202c1ed82ef1136225c20f841d0b923c1451d8a35147e25a44bc89dd22121a3c3499035184609ec30a8bfd242e081419389731216483c4d7805702de169c36b45c981362dec2ff8c410dda226c1ed82ef0cda1a0c3428c230c2a2ff42e48a3b12d244222e4c5cb240631345998aeb153621dc3cf8cc112e64182127cc7516662bac54d8c4116f60f6c43982ef223a30cc85186ab245e3c1420d8a3b146a2ed44b4897f1aa2349c1918ad5112e07ec0648c4d24122d6c1c592310b6a28543238649092215e40a088df20c1026e2ff809b15ae2a1c58f8b710702172431b824f180e32948e7841f083a43822e4c9cd1b29093e2eb83810c6e172204dc09b0702426a04dcd99213617fc31187a5013648bc90f8c048137093c04d91fc8f4b17fc3d286ab23ea44762eb91fd22fa175c8fe920a8f4b175c44d91fd245647d22ffc5ff149236743d2912116e13a063918cb594ae1dea3d2c7a518f527ae2e9830d10a51e963d286ed0f4a44748e147a58bfe292c7938a4912d20bbc0308e81231a2dec6358a9d166a30cc9048c5717ce233463287a50fb609ec1eb820105ae3dcc1938813101e03242d1879717fa27ac62647a596662bac54d8c6b14963c9c523898d12f631943ed91551a7226b49108cb518be1b6c37386e50cda19c46268c99120e44c446d8a050f4a0f540a091c9083e0ec28aac5bf184532d652689dd148e263452489ad244219248aa86e70dca050409f8cb50dad488633a92208a3b330464c8c9b11b61f8428e8580a32b317c36e8c4ca31b426c88ed1950bfd3a062ff8a491b3a3a045be911d18d53a0603085ff231a2dec5f388cd18ca1a442e58a4b1e4e292475489e91846315c3ed8e81246a2ff42d184e3102608fc39a52358be2480c2538e9918993a062e58a4912d20bbc740861517f93a062fa920301923a04626468d8aaa1a328c6d195213517fe63d85ff188631048c68c43246a2dc2927c59f0f0a2032926c30b24971bdc4295249a47617d2923c227187548de1858cf4a31b46340305221827619222a3c6490a8e193a2ffc061246e225c91085fe89d7036400280a509d6182a922c98d0c9d4886910911aa48706c43344c71a13231c2920c1c1120a24ca910d23700c2488444b87db247f185c60e523d84660d9a91dc17b016e03b2910c617244148de91b86eca47305ec2fc52378d5e31ec91b8c249963089c42f8cb1214d48de8e192358702217c35382ef074628946d690a92467172c3488f4d0be217d47118663019205ec05b815b092a1564191808d00fe0f5429e8cad111d488661088cd17b13f661778fd8a31b225c5ee88cd2319479e3ed8c3a9f03303c7c08896a3a72de489ec67d112d44c63d7888e9fb3) (ReplayFast.packedGroup 6 0x351c0b3c90520c2270c4a789a50c6a059c92046358dae168c2d086350b7e245c32384910a49351e04c80950dad32967378c7197e22a9e30a8c1694a319cc73789c197e2268630a902c89ff0e8c7828fe514a61a0c339879b15062c6c89544eba3c60e5c20d922f169d05be030809b0236000402988cf15ce2d6461883970ce63c1451a8d511b31014e467837f00a640340b784eb148e28dc7828619205913ae1bf900d05de489444d905b112e1f6c48d8c70897319cc782416f919e0f6c17783a310ce0e340b78a49148e25a451b83231a4e3c145299023019207e4336877f230905be82d906917522eb437786731e0a28ec4b48d270c5e07e46d1915a80a70bbc1bf9225186219cc9178f05083628d45d98d5110ae0e3465288968003026c03088cf0bae046c1ed85cb1a8e05bc5248a47149627a44b489a113763aa451b897b1e4e3c147f288770cda1a0c275879b0f262704029803914a22a9c000803315b6240c9018993158e12e42d184fe80a70f6c43b87930f361e0c78286830cda3f942e582ef00a646bc1d783730bea03241938241206a1f6c36a8812a06b172c33685f501920c9c0fd8025123621bc81a908b102540d63f1825b12aa2c9c483405387b621dc3cd87830b963c143368fe505de107c20e805314fe17d484c80c906460c9c12088130fc21f6c81a4053883a106c20f85cb07b60bbc2fa80c906460c9c01282412132204c3f087db1236014a84cc099213127061b891e3083646ba275c2ef152e2cbc2fa80c9139a0c8c1938907047a081450287a11caa31520b7c8cf112e435c82d91e31136107420f88970b96233c42e8d991d0e1f843ed84eb206a28ec51a8a3f12d225e44ee8b27083a107c2eb83db20c2242c4a789c1222a1a14884816780aa0bbc0b78167064e44761d981fb04b5445648589c10bae490487091098dae168c31a50e18cda1a0c2fa8a7f01922734660508b8dd6311a81ac3db1e0a3f9443b86830f3629fc8ba491b90ae2eba275d05b23c6233c6cc863711363a1c44b87e10fb639bc81a40538c6e39bc2eb886f164e4184275899100a6015c30a913717ea081490c44eb90de18dc737841d083e175c1ed82ef20c2245448d899d0c2a44dc5fa82050f260c9c381883f09d540d644b87db1f0b18545fb4f2b951e45d2737c41d083e175c1ed82ef09ea2ebc5478b2710ae41844858aad1322311c10287931b2a28ec51a89e912d225e47c28703064e016402b86e1236d36666108d991c6b18545fd4d99a0b62ecc42b8b2f152e226c20e841f0bae0bbc27a8aad18aa312c6ed82050db6418448589911b2a28ec4f489171d921c142e0879d096936561ed8f051fca21dc341879f1931351e2e5811b07b60bbc1bf8d951492291c4b48a371a8d365604d811b00c2233c44b905b1b2a1f6c5d788971b2a1f6c1bf900d11360bbc9128857071a31c6638862f10de44dc5fa4d95912e416c44d82ef06fe48945d98857071a3296638862f17f531c65568ca515ce31c2652d00d0fb6311a638c3db05de2a5c5978c551896376c7a990610f3a1e7c660411b8236018404d8b7d11962d9a542cb690c2a2db20b9c5bf1359046e04d8061023605cc499d0ed1825093e2d187db101905ce46588c9049e05cc5f28bd723a224ca4cbc373069124ce52689dd14963c9c5248ea912d2251c4f48a4705de265c49983731742215c8f68f5f06e22b0c53984f5150a21bc2ce8be10e7a2f7c6e086db1e5608844d685b70b76471456cc99909d124ce8f68f5f149225a48ae8a4b1e4e3aa44a389e905de24cc8c14997968e2b0c5858a7305de107c20e906f10ae0e3c4cb91ed15b216742d18c9b17aa21bc39e8bdf17c2370436d8221238a26b256ccf5f150b21bc39e881317be2f8411f8dc0932f41bc20e841f15862c2c53982ef22ba113c34087e11ebe24ce5a3838f10ae2b0c5858a7309ea21bc39e8bdf17c2081436d910d1b8e0c9438284831cdd1a0664d89050d0224cc638417397ca47440b949738b46204a3d2c30d061628a2127c62517ad046e08d87a517d2046c3d28e4912e6292c7938a491d5227a4523809b02361e940308c35049e2d741cb88cf18ce1aac1778ad918b22a145db8857155a313c10286db122e1f6c4cb8d9495b330d420d8bb710ae2ab46128c59206a313a4b9c09b02361e940308e351869093e3558e351492291c4b982ef15b22edc1278857155a329462c8c4f0b6a366271ac8cf18ce1aac8d38896953f0dfc71a915d19811e9604d8061153e1e944658a4905de2f6c5a386ab2306232c8458aa195422f52845c857071e21bc39e8be117b22f7c81ac5bf1b331b6c48b4aa18c2a2f623d2c0610f4a026a54fc0610136232446581150f4a2c345f2804923da2a7c3178bd4953f291c1bf82ef153e1cf46cc8be0953f2f945258f2714923aa44f48a4706fe0bbc54f877f17c22a846cccbdf040a1b6c4d68d958b6a45b2550c4cb0e3a144436c8d32953f20342cc8515094e132c81a47a59192232c5ed8be50d5605ce8f688968237026c1778061023605cc88a8a49148e292c4f48ead1d523c9c5f488cf1b322d741cb87a5176e0dcc55047a598ce0bbc42b91ab0f4a46a46ca8e49132f2a7c57785d709ea2ab462c8c4f0db63cac8868dc1135a1c14241823f044212d4409898f0b3a265c46d85c309d11e9642b85cb05de)) (q (ReplayFast.packedGroup 6 0x291c4b48a3712f63c147f2887707620ebc848866d0d061dfc3c18793026e093448188e916ee2dcc49b892b0dde1ddc71186690b1e01540a28003014e08241934055831e1b2a011c001013601845b388cf0236470c5bc83db00463c1451a8d512279008e5bc841d083e2acc5318afb0d061a148e98a47149628dc79388770f3644ac84c89070fc2257c16c88128003046c1ed809b05de01840008055245e015c4678bd70cfe3c1451a89791aa20ec444d8dbd1b2622640ce802280af48bc1ed805704621acc35886af051219fc7828a351aa22264011cacf162e0bbc51a8979075e0ad41d88a3b12d2008c03e89051936255449591fb0b7a47140a281fb23e10a2602b91a504630f6c177889b1492291c5268969146e25ec4ee80231e0a3f9443b83b1075e42446a386830cfe24bc3bf824d1206303c48e87830f26303460486ef19761dec298816703f248420b3c71f0e461cf42674057a45e0f6c17782311136059c33f805704a33724782416786fe059c1779225245e29ec565922284630dfc0b382ef244a0f6c5248a4712d228dc4bd802300ae349c8ae8f0510ee0ec41d78c0f03f61a0c3c1890723ba25548d1405587b621cc177805511aa2f5c837867f1e0a28ec4b48057168e0e3c42b862117aa080639f886e80af0dfc71640558836233c02a86af00ae478c0e08c03162e2b3c20d86af18420bbc1ed8f05147625a451a8979147a28047938895040208c4128879b05ae1b44408425185de3c1451a897907b6107c06b86b120c2249c35580d1028a0ecc51d8969004628f4500851903c2176c48b4231864e090410286d10c42204c527420185de0f6c01186ab1a4e0c8c8ae844f03f6034428c41c18cfe300a02bc3db05de0dfc0b38057159619fc06a8f0502df372419141678c4a2c4a02bc2ef06fe489435583db00ae3c1451d8a3d146a25a450089790046349c191915d02dd015e177837f244a225435886830cfe1b3c53d84ff181d015620d83db13ea478c3a68a35147e35444ee88971a8e015433990d7146a354444b82ef147625a40118a3f13ba25fc4bc841d0836107c42e80570b7218849108289122e191c3408d9509221d5402c90b520c1015e44b8969083a107c1778c0f1d0e1f840b340558e9a28d46a8889721ae1d3451f89dd1a8e28d46a8889712f228ec4b48947083a106c20f83db05de015c02a8059040227340e08fc901a2188425b9061122a243c9208927136623ec49f86d7028a00842d383b30fb60b5c1288231048912de3f087ef18a9070633f8fc880af1d3451f89dd1a8e28d46a8889705de0f6c51d89690046106c69f8f810382015c06b832703f6081431084b71b2a418225bc9b71322471448b84b70bcd070644b82ef07b625a4011841d0836107c3108681040a0c9c06885db122e01dc4989061038215d436b46819b2a1a04527cbb31896293c5fd4d3f8d0a34fa6a3cb130cfe351a6cac7e10fde312c5fd891b155934fe341867f22561f84607474d883a106c20f83db1e0a3f9443b86830cfe19cc53d8b1315962e9460788570f361e4c84c912b18121f8444b8a4914963aa43a68f27155a204c5f6823f1816138439a49f587b60bbc1bf89f5147628d44b48d510646225c06a8fc893eb0bbc1bf9225083a0f6c78288770d0619fc3398a7b16262b2c60787830f3644ac48387e112aa225c5248a4712d225ec6938ef92239000608d88730136018400088d523a227d2652c5cb215127d61ed82ef09d627d4917889b1492291c4b48a3717b63c142e5866d235e17d41b8837301922e841938857040a21bc39c8bde93eb0f6c177841f083a41bc5398b0b15862d1c42b838f10de1ce439f8bdf17c22f5410286db12a6242c6ca8a3b13d225a448b8705064e129c06485b50bed254e3f784e113ea376a275c61917b1014e26585f68003026c08d8061000242a4467895309d6014c35786b10d661aac1ed82ef162e2b3c3668f05147628d44b489791aa20ec41d788990fc61f5c03e890512aa24ac541814500aa05a412d81fb064d2a0e00180a7139a096a275c6af0b960e8c20a841b112a478c6108acf09d63c1451d8a3d13d23c9c541877f0f061e4c2e58ba7183e306c42b86ef10a60c341858a33204e2b7465d4a838d5e20342d18ba717de215c5568c1d1d92306a528c2d70f36203a011c023004a0c9a4e0c799101913ae3578a7f0d9e1a143418b17112a1ac4830912b09d643824a9c6b30d56233c1ed82ef06fe489402989c11a7e28ec51a896912f20c8c693915d07620ebc06581fb028a24ac4a98d5111321f8c3eb825a93830dfc80682ef244a0f6c20d86cd1e0a28ec51e8a3512d23c9c50089791a820c8c693915d019607ec4e0862f1b75270644a841d0d661aac84c8519132f025c40944ffa0c244ac54f84eb85ae1e6c4b58f27102105be06581fb0a31014e3578c208003046c1ed809b05de01841d1800100a605bc27584ff1492291c7568a3712f63c147f28a5320461a0c339879b15062c6c64c892514a20ec405589c1132e2ea24e0c67313812946339841b1752270642b8aad1381270e30a8bf089ff046c00084ff007200d45698673159e3c142df8a3b0c6b26ec30544ff82de225c3ed87e11136107420f8e8720b6026c08d800100c2014c27585d707b6217417784ff147628d451f896912f225fc4ee8a51194a) (ReplayFast.packedGroup 6 0x292452589e91e4e13dc38044fb89c62c5c3ed8793206a13ec406503580721f6c36d8793141e283450589e9146e354468c87011ba221d443b8899051612bc0ba9027205b33047e450278fb61e4c15b82ad1b82408e4f7880e9fb70e446f84fc98af63e060d18c9a9e370d2415b834a9df3233c90a4d7b8bea17dc0c58d7a9a2b425468a4cbd8dc632f2766c7170e3215aa737c84f20f139860098015007938b635b8dda9b930e048dd4dbb805600bc2fd4da3894e17c26ccc6b7112d36562dc86488a8f151c8954d918fa636aa6bac2e3107135860eb827f04b5249e4938a3c8413076c1044d479ac228d269fc6e5122d2a7e3c9880c9507303c3088c20949f19e433d912a93eb28d44bf864693a7258c52049cf8dba245a4e6c5010926134235fc9d30d7d265e1028f1a92d7225c74387db18a5254e71d8dd91d0d24de3088b6a9263336448949279e4e2032482c033006e2b6c47bc205048d204604c89968eab2fe43138c0c883b10743a6c7e311311b463e18d748127024c1028b228d031f5c44c467d921623dc010463f91f2256c2eec0210bb7092c12382ab05b5082e1c0860282db0e045f340618b96480a02ac06100aa05b410588cf1709082e02a8b9d171e4794105459b891e15d464c86830f3221d22bac68507be21e227fc30b2479082e02a8b9d16c22e3c27f816d00c221cc46a8b970416147630a8b8a891f0f74122c79b10ed082e57f8ab714ce2e1c28e889b1492292c4f489471d5a3aa479391d714a215d45c082f51726136c11385810e6a1cc4853834f091e0de45c580ff01fa139c47388df127223e464d820b00420b5412245758a3a226c52491d714963c9c75489e910ae0e345c985750b0337043c98e611a31147657f8ab714ce107c20d8b8110ae0e348eb8897148e292c51b8f2714a2147434291c90f2615d65568b908a3b2ab480a4519851a21da27fc05500c22e6c0b688cb1709137e11390a689b71b9c1108730889f12540fdc55909a105b6807805580c2008c5bf805507b607ec6368beb119e31a40b68c510f2621dc51d89e91d92316a0b6cb7f03f631b40b6844e896f1884622416d988a0dcc5dc885706e205b2227cb7f188a113c628820515aa25ac4b68cd914823c1433690890cfe30542e585f1094e352c62d444f988a113c4b68a411e0a19b4844867f182a172c90191fe889f31148a78b7f03f631b469381f907b60bbc19180c904620ad6600912d18890a264ee86d684631cf42658de50e4107ee1c09229188a0e043118c152112172c6c8405580460184637805511962faa0f0c6910be105b655691fe820716842a9880c819b0294081405580460154636409b8b961a449014055a266008e030809b0002008c4678bdc80470004030809b0046310c5b888d5187e0154066816d23ce22620b6cc0707b62c7c54382ef1492291c4b48a3712f63c1443b83b1075e424433b86870d121dfc3c18793049a30a44748907187a30e449589550dde32ec3bd853102ce07e419380d10bba051448b80790237078490940cd87b62c7c5438ad705de03343538ca502da0dc41bf837316a22eac08d885710de42a460c86bd03f628ec51a89e912d225e46a883b1075e22643f187d7231e326c61c894f040a1e4c54180770e0507ee1ed83a31e0a21dc33682310bea10d406e80e702b6388a0b6c0cd0bae273c31b90a8819b175c1ed8b1f150e2b5c177889b1492291c51b897b1e0a21dc84883b1075e1e640b6868b1932050431e891703c2487446d405580c2026c000802311aa30fc6218b7108362eac1c680cd180e01541448a3b023625a460c8ad7150e2c7c603906108362eac42b83db05de16dc48b81fb18722ab44b3428987b62c7c5438ad71e0a21dc34386890f3644ac08dc6bb18310156000809b00c2008c621811b146a354402a41fb840a47e403b411b87b6106c5d5885710ee1e4c61c8aad0233259c60c40cd80c2026c000802311aa106c5d5838d10ae107461f8c4307b62dc458f8ad705de046444a8ca502363c1451d8a3d146a27a44b48ea91e4e25e48548c1914a218dc35d9061019a07ec61c82050f2646cc766832683f7253c5438ad705de2ab45f98c3b09c61cbc39a86e50dce1b8c11e88df04b60c9c05383b2819b294420d8bab10ae107c1ed8b1f150e2b5c177900d0646349c61c81fb155a2fcc61d828909c61cbc39a80cd0dca4592144c41d083e4184895924f236d046e652889508362eac42b841507b60bbc1d1866d02362d442fa90a9019208c443b8f8f147625a41918241064d08c63c18793187a08c461c411b88362eac42b837f201a30e45568bf30c3a306208cc09b0bae0184000802311aa106c5d5838d10ae107420a8c3f18860f6c5b88b1f150e2b5c17783a300aa29245238a4b12d228dc4bd8f0510ee19b43cc879b0f061e4c61e8c39155a2fcc08d8b5110de463c61d8231185219ec60c912b1932137c2cd8953129a1604373863f023108c637785cb0bea17c442980dd0616409a08dc41d083e0f6c177837f153e3f6c693832320c21a2c48181fb0196166c47184db0a3901568f388968047232c5ee40018136018408d800100462dac33f8f05146a35445b388cf16f2470c89e40238002046c04d8061004601545bc88cf16cd015691780550cfa226202bca3712e101565b785cb14c62bec1ed82ef1492))) (q (q (ReplayFast.packedGroup 6 0x29b452e924f1436414490488a31512231c00e920f13c6217c5128a371e9a271c9298a7d005600a432e8a81207a0f3430f846f08da4842929c85f144a28dc53e800f001a002c8fd8f15142637d477b8a8ca413002c006800f14ba493c50d88b510924822928c9770695493e42a88c51169490e005800f001a47e454088c110aa2a2430c90f314c148d652e9235001a002c007923d2486215450d9209a4122a02921d235116548f642488b2a46b0034005800f118a47e27a6ca89001e003400586231e0a28c433690190b963d32914ccaf0695488e474898307c9483e53e802b005a0cec236833c94bb2974006800f0016483c8fc521f8d86198a90ec66313894826017802b001e003400586112411483e21d800f001a002c42a88c5116e06d40d58a891502483c90cc61913c1483e015802919d70e5c0954c7394fa00ac016921e94bb29b452e87fb05921ffc6398cea9ec3339c6d44c738b6a003c006800b18e63d826beca15144533ae007800b001a277c54a921d24320072639c00f001a002c2db8a3294cb089c1bd8d7d10bd29763e98a6d00ca003c006800b01221fe42ca85930b1e16243fe89df04ea2974639800f001a002c4ef8a95241e4874007800b001a277c37187d3005e00b453288b7108e48a43904a658fa610545328227244633aa919c43124630fbc1e5522b94fa00ac01683ff0679414653e837106ee4142914c00f001600344ef802f0052272c113873113f225dc9118347082a22dc42a850f0e91488e53e837106e641468288a68a43f0e4c19d521d801e003400582f5245210c44e3520f952a003c006800b003a229c9154c7394da2a54371800f001a002c00e85b518e6230450f92231e2a28ec754920f0e6131ce53e806500c600bc033800b005a487c0ad8431116e0f2c42383ef0f9a1c8a52ec0910ffa2a54006800f0016277c3fc801d0b1e1654536806314ba2a7442a88c518e622dc90f843102b531ce4628855116e10c453882f52439297604887fd152a003c006800b0ff2007454689df00ca29b413a858f0b2a29746398a6d24574874914ca7d001e003400582f505da271c534922587d20f2a911c00f001a002c3368663203131ce2da8a7d00c600bc015800f001a002c54085b70b7e28c44e285f90d2219ac3368a1f02b63bdc1e5837707d229a252ec0910ffa1fe40338065001e003454a800b13be00742c7859514da2974031843114e231cc17a921d243f16d4007800d001619ac4e285bf1465487690b8a64a433272c90bc7d50dc6359a90ac2c305cd3f7620f8fdca427003c006800b241e39544ef521182562982907c00f001a002c8e989dea417296c007800d003e002c3e98899112e277c210899d1b8948262fb8a30a3fb09bc3bb51fb801e0034005866d0cfe3d3451851f9a036286a8c0d1810a4547d61028e7f9cfe217a8f8c1b703620f3a8f6c61114653d867b08a30a3cf1b7c37088daa3cb1f6c7c751e3a3c60072805d00b0645478e27b89dea3bb04d409891d7834e073253eca8110a23d8453e8a88a3a7089c4e551cf918a28a28e1c84b237710c48dbc8c5116d29f63068a7ca36b1e4c00e51af896612b465c51ad942a28d28d5c851039a06948d38664a353163433451a78356073273dc2071cf546963d987b100dd468e11386e5069603f4471518f872a46360748338a30b1cfc28a449d893a1614279518389ca139c64e517d880a101c0374d1d9116222420284071a3923c644588890e3e062c478517987ee0fe47b9806f0ace22228bad19b0d22223444483f707f2159c037514f82a219a2890d12118022fac61383970c3a2d7a890d121229e31442659150a2c7245c8aeca3b10ed453e89084a710ae309c1b8914ea2b7124c2795155947627a438051538b7e245a8a7cc5b0db61bec5dc82ed16762bcc5bf8227040a352c4f289ed1a4232bc4798ef10e620d2c12384e309ce3f8407f80fb0cf94486890839717d544ce4f88730a24321245af9121184e215c5dc80fb05da316c1b8913312ca32bc1a5822716fd44f642583cd07a60a54209513390ae2ee41768865108e0dc419281f90e4231441028b7ea25b0f3414a83d2a243032406a85f71829447617686db1d92089c4f28d21195e1cc41a58427868e067c2134d4f901a353c42f4d69844e35a288ac2b103ba0962884cee707a20b1c7f34da38db221346d18700a1c3279c50649318dba24c44cb50d793d225a438190b590820c82848c389070e404a845c441079541e62a284b4a06b24c4380502d9642004c0088a1c9e6b26344d686490c9a12443a786b70a92454a65bc6e105e2245a4d9c1ff196d1b3e224810c8b030f8427ec79f10ed13ee37082f1135913de3c986db0fb613ec44b84f70e5e378479a89f11d52009c2a889e7146e283c68c8877102220340ba828b00b636cc36789b309fa011a27bc7db09f6225c36d879309ee15ec2c08a0f141a27a451b870110ea120c81689990c0213a2816c5511322178425a502787120d9a4cec039205916063ed84fb112e15ec27b80391132409c0d186db0f262044406890b122a26bc4ce85810e02336451e88750a9a1b3c02345818af6120c2a584e90d5e011a27dc7db0db61e4c5248a47149627a47548a371e4e34643808dd11b82160443a88771022203c1458551055605d447044f78fb61b6c3c984fb112e) (ReplayFast.packedGroup 6 0xbd436e885f144a28ac51189e7135a3c9c65787030e02121c8538349047607f411180f9015a203c47187d9121d296e1ff91ed14b611fa8f6c3ff030a22328e9c3ff14b611da8c0c7c111153f9e0c0847a9a3f347c52dc39314360e4452d4f81830a072a718c17f02b9347e4df88cd07fe347c171888b000237343dc90390312223268fc001119a0ffc68f847e99df0ddc1768a9d99de217a2a5c5731f0109464d98a1304a20bac1808a210a961a6c34b8a31143a27142dc86ab1a72277a2a5c001142626fc3688dcd13a2007436e87d713be29944e542518002221c2b489b314261dfc4df8031136a262c54e86d11b9a01bc4e8801d05421b743eb833706e2217c6a78a251446279c4fe8d5120be1c0c68587591d0e22641288db30a96075c15984850346271c48a890f075626ac8c049b3936647e254ec69b151347b451849b3800226fc65684070f5e27443db803f007a021c0448d2d144226cc45e888d0d36332c0c48a31138a38642dc8a8105d60c0c73787d313be1b6c4d689f123a61cc2540c217067926ce00089bf195a26cc5144a61941228cc30e89e0936700042038085007e00f4043901b143634b41c988cb111a06140c4847906720c0c22a42518002021c7f38e30832312cc25689b280533464522802880cb08940c88730805307f465c400f83fe0bc4192400d94fa0da2005ca5b14350006032800f001a002c518800f001a002c80d8a810052000454e402f84a2349a014c00f001a002c80d802f153900060008a890c3229841c78028a3f706b408651e1835a05728d9c6b51d0d450627b801c8dbf08d416686de9f8310d408640638fca2262015c23506cd00a6031802b005247727a1c44111693c6e35a889a9b7722fc45b402f8002440c465802e98e723144354aa58cc62a662ca8774952b1ff436088ba832f06540cb889a95231f6c4ef4a8d9176207445b4a7d859608d253ac857071a3562536c2cd046929a646384371169296e06a89e094ab0fd419e4a2f8cee21e2000c00114e9267622183ca930b185c50d49818cfe3c124adc26f07a523762bd872e8dbf0b143bb4641859e114a2a6c26f08860f4a27dc27507a10f9e0d3811281ab187c51940d1873221b2000c00b001a003c0008c73153902ce3068a3280cf21e41ea8a5c805f018c017802b00ce17dc6dd85cb0d450196540860d151101161139132805b211c434401f919e1cfc4384001800229f4015802d003e29a41f4833c803f29b40328aa50002003c006800b1396011454680b3143e2a441bb885f144632bc6a88a2b19ce289451b82ed14b600bc007800d003e002c0168227068e39542108a130dde1c8c3bf87a710ea21dc00e83e307c21f6c6a788970e6a15344ce40b385da0ddc007800d0016272c02280b3151a217c5128a2b1446339c6a880d10efe0f9a068c9fd151a0fbc06883e713fa03544d643e7805e00b439186ef24262a5206ac5b5151a003c006800b0f5e47844408a950eb2225c28b86410d4e4872068ca8d14fa34ec4458a9523c21d6c44c824d11b902ce546802f001e0034005802d0db220fc39187b90f5e007454a9217152101161d1800f001a002c0228a1f07de02cc4c0820506ee0bb442f8a2513ce36b4192832102e20f9c1478ec9152102ce005800d001e287c102837705da296c52a801f10be28945118dad131a354465783250642068405991f5107e1b8436f88db014e03440528a311e363d0c544890b138a1aac44b85790c9d02ce0b8800b001a003c50f8a5b003e1dfc14783e7130a241c3ca8a99119a222a022c20506ee0bb41d18a5b003e217c5128a2b144628bc4f38a371b5a25246a88caf0b020c9419083e31e6a330464c890312b624944c981a109f603540658143016620fc8fa87050f26121c25a80451f820b6a0d0c4230692068444d4f358f3a46cc2f1c55110e913ee1bb820505da217c5128dad06420f8c19283a3124a13ec2f180a70285178e1bb885f144a28dc2c0801f05da36b419083e314b621d43ce8903123a288c6a88a2b19ce003c006800b0f12284c905877f07aa0c946578a7d005e00ac54486231462036405480a5135a3cd41a486d9138a10543ba85cb079a19642f944fb86ee0814176885f144a36b42f1832481670bb452a801f135a13ec36f88db01ee032c059424587c209127a6c42301f20d227a1c02f00561a44538c5cb0bf12976355889b0c92105409b83cc800301945388a5d001e00340058a1f001a002c007922b13c62a940008a8898e72a246398619146531ce530802b0052002c1cb81350262071c08945e3801e0034005866d0bc636ec5184a5d80ca2a945388a6d0836003c006800b151229744f1922f138a31cc7828a351aa236f45194c73801e0034005867f23f6172c5184a5d94fa00ac007800d001600b4639833b14360e44048c63113c101965368a7d00ca00ac007800d001600b452e92352486287c7a68415086210e421d827301223d0c53490198676115c19e4f438016003c00686c1138a2a042df90190b1a29c417a86a707b64504509907b0ef21b643bf89171e85450617a8a5b14aa007c8a089170dc62a42904c57920a312142914f4d801600340079243143e48d452e8a6d14fa018c9278a1b20a2482490789e310be289451b8f4d138e484484690191d3e0f32908d235001600340079243143e)) (q (ReplayFast.packedGroup 6 0x22f48798b0c9aaf355c7a4405d9e1a01fc59e8f0f1e1a25bc57c807f167a2c341cb805c9e37079c10b4da987ea223a04fc0e90bf10276138877680bf33646d4405d813e027402f805d1e3611fa52dc79314b53ade42a90129d6b1fcc4638ea1886222d272bc8551b5d389e460894a9a9f12f42f84d2f85da0d2a691c98d0c8d2ce633f8e2883ab1b840ea8702927b24f41174b3192162ca63f88899056e4b5258cc59d0fc2353a03fc07f1e1913f61ee84fc962b129c380407f80fe2c44582cf1f16412bf61768ff4814343cc6d780ec81070064076407f80fe2c545868b291e8e2cc427b87db1672232c72b9103160a2ca45908b191c4e1abc75a80819d56227203fcb29161a020403f80830142348c59c8d2f01623a841b8838d072e2bf2750c893010201fc5868d231672232c04f809d08fa11fc1f7910308a9348e0508b0d1642020403f808309ee19fc59888cf25ae0dc41c9838d072e02c457ecb0515fa2be417682051d423adc69192d4a5af027c04e847d08fe10541ea89f39dc62262050c6db161a2c84050809f0fa61f6c4f98b311672233c41c883b0efe1cfc7158b10a5ab1b6c39852d3843607da968c301204d4b3e3c486dd1c821c0c1ea81f9066d4b360f2821693e71f6c59888c913e54b269648b14a5971ea444452c98c1a2c62963c77f19c94b161768322a587056471152c18cf619e46605017898a405a95fc24512ad4af61c7886ea1b30da486c83649c0b216470252bb8ba2214a66ec5d319b94ae6108833c8aff03bc19e45738ae615fc40652b78a72198a24bc49710a54ad64038776a5670cec05a8f6aa563127c27952af8faa1e046f052ad99e21c12955c15907a14aa63c48702a54f1e7443a52a59362169a714c7931c514a8e33b8874a5431abc477529f87aa0ca294ec67f1e294a6e24c84d4a533056433452979eda19fc5068a371e2912c62d184b1101a43843804e2b8cfe38aa94ac49909a14a4e1b98f52a52312644df528f935a25c466b4f1b88fa10c42084eff8b7e433c78d40c1818202fc42948e585e23bfa17fc8e505fd4a3609a8133016a044a945c0e90be94a26382884106494a1e289915b0a294a163d884c30eea164c2525283870a0ce2940c3f51f4149fe3c0875895d3210c57441fb992607ea93ecb9f17a63ccc5e5400d801a0daa93dc1891c2a0064077527984e21dea938c33b066e061c938527786060cdc93ac3f107e601ba939c3050de60cec19b871f0e42061c2b39271854601ba937c30f06222882936c44304de1ffc45d926b908e1dda3a6c26f07960b3c3bb42ad855a1d32934c87510f21e641ef8c98a4cf212c1e683d303160a540375265872a0122931c961149949863798722a4bf174c2e88a20a4bb15a40c5806ea2ff17148bf525b8606463292cc3f71115495e446888907f2373292accad080e2232929c5f90e360cf2927c9e912d242d438241c5919e493c23c81c500dd493e46782e308ed490e58280130022005451052358de21bcc5104a07804e009438447a180b6281c3d0522b8dfa42d290ec85f19e238ea8d4c5cb2352388a90cc0c1208d484e57c8013002a00444f0521190a221241b3836b0366043224ec515093a1442078c0bb01e1483e0c380eca4171f545ca51d59a3a0d1c1a4822701f62d5268ecc1d09be2f02000c0011a3945d60009174a2f300048bc4d15800234528bec00122f939860008e608da3000436851a5800246927f5c0011fd543fe00090fe91e300044784d7b800235ea226c001089946c600091d4a1ef000487b4e0b8002382a8ccc0012361455e0009198a10b000484250df8002437a88ec00122ad41fe000907ea13f000484f40878002021a83ec00120f923d600088f4810b0004042403d800200f2044c001011100fe000803e808300040204f7380023dca3e4c0010f913e1e0008f869fdb00047f64f6b80023daa710c0011c4137360008dcc9ae300046b84e0f8002383a6aec0011ab938460008e10999700046654cfd800233f2687c0011a1d33360008ccc80df00040374cc78002331a656c001195933260008cc89f87062c0bf83ce94b70dcc88e49c5946e26b443a8fe5090e1a0c33f8fc2937f159c26842238002482c4e2822310a226fc2f8856709a248446e68cad14b6223490791f8a42321444e28a330bea039c0c389e1111a187c50d920f919628a2905c001138a088c42889bf0da228cc2fa80e723a7278430c8a1ca18f1ad444b4a5b854621446d087ca938b00041118881137e221c710801d0d22271451985bf0d363fac5098f730f8a274417589cb1262278c0568a288fb3287430a8a32844747e4519800114b61a6c04289bf0d32431c0e68a1d01121f642d88691007a010401d904d1412088c0969218a18f000446590c6a09b185450e4f678c2a282252dc88f1112296c5144ed98ab214ea68fc0012099296e00083ff08ba11b41f78f66931705f40ad47d9800226fc6b88a2884a309e415240ad815a232c8fc422383123b6434f40f9852609ca056c001015a347c1ff808711160a7417340ad87fe223400083ff015a11fc4df8a5b1fd6347c042888b0da215a43e582a1066e0cfc42581cb01d236bc63d40ad80020ffc4df8a5b1fd6284c8e984151a3e007401889b513160dc41c98391070a286c4e589e11442222c3bf86d104a2274450c8431138e) (q (ReplayFast.packedGroup 6 0xd9c2158bd8a76b0dc40f28df117b14ece1b8837d17b22d341f4925aa75b17c426385f510024eb425e89e301ce05840ad9065089a023404586631ea21bdc65682670eee4ecc5cc88c9117a201a9d9c85d201d4ec60ae806f035e0fdc9d7c26507954eb606281c4a75722d445b82c90b2a00429d4c3c726c14e9e1b8833b21594e963fa87f700214e8e9d186f50dee272a9d1c7750ef60b243fa9226838b03742fa405d80ba071292ec05d24b9499602e9264a4cf0174933527180ba49c293bc05d24ed495e02e9256a4e70174939400180ba00028bac05d22e945e602e91789a2b017468a517d80ba45f2730c05d1cc11b4602e86d0a34b01748d24feb80ba3faa87fc05d21fd23c602e88f09af701746bd444d80ba11328d8c05d2361466e02e919aa1ef017487b4e0b80ba382a8abc05d22ad421602e9084a1bf017486f511d80ba447283fc05d20fd427e02e909ea0fb017483e401380ba004a008c05d0021005602e80149ee701747b947c980ba1f227c3c05d1f0d3fb602e8fec9e9f01747a74e2180ba38826e6c05d1b9935c602e8d709c1f01747074e1780ba385a6aec05d1ab9384602e8e10999701746654cfd80ba33f2687c05d1a1d012602e80489a070174681406f80ba01ba663c05d198d32b602e8cac999301746644e3187a20f2c0d78e30a74316ec2de8c9ea73f0a3c190539d8f521de29cdc05d0d261a3c037539981d2060c0c2918d10a217d29cbc387272b03a49bf52a98dba4aa29c9c6f10de6286a9c8c05d22fa222c9c7c2a1067924a602e801512513d5e02e86c10d863d5a9c6c8b525c20dba9c5c05d1ee61f329c4c84d0ace15a42fc53878c22309a9c2cd21195e391c420834aa48f491c5d55383908e21249aa53819da633a41a4527580ba49d29bfc05d231a0cec68a937d853e062c207537b85460a8419f537981ca0e4481c53778cfe38ba9bac05d195a1dda913c05d002a489a9b9c17f26153fbe5d58623176936c60db8fee80cb0dcc11386db040a1c144f289ed1a4232bc479896d25aa1ccc1a3834b00ca090c19083250afa067c1438171121636c29b8c6a70d820204637489d913a4dbe75592d481031f6c0408dc0a6db1a3c334536b8ef61dd41648272a6d301740098011002a271a9b1c77526c61de29b3c847115a1dd29b2c05d0fe641f43bc88b526c71bdc9b0c2c704e54d7e02e86950d2e45f47f5525580ba4954444535d83120ce29adc05d119643da9acc05d0f723e2447853578c1a2e229aac05d0996480c38e8721204a15a4150806ea6a7339c5258fbc9e7b215479e53518b16126c29d534f803614d413a534d86220c3c4f1534b80320432985c1ad26154d260fc82a4a68f1e0c5ca534582a20f426bec85f0dba35f29a1c257134d4d06224844701614cfe3fc88b2a67b06cc063533b8b06040299cca47194d4cde20d82f5069d4cd60828084a66701545c1533189ee2e5a997c29105c9426605781428da709343ad427f935a291c44f41779dbe38ba067c67f1c5e28f45008d0b1a1228d44bf8f27147627a451f87890dba38a47218703101a203c25681d704fe167415490991936253c4d291c511be344c2918141019e48841ef86d302ed4cb614f83caa65732644a68258a65344445ce53278fca3782888d11117294c961c68366a647138c3c48de0a6430bd498b531f97060bd45c0531d8ab614f298dcbe117ba2f945ef8bd717b21b6c33f8793263316dc98bd1ad10e94c565e68bc716ca2f245838b9f157e296a989cbc7040a2d92817d02f16c54c460d9844aa61f19ac331817f02b54c3603486a4a61702f40ad53098f262f7a983cdc517254c1602e80111cc14c069808c0aa6071b6c3805301987618945aa52ff9816303c97ec6db1c51482e5cb920b17254bee6e28c38a5f324bc603867718514bde13583caa5eb160c2ab85b0a5e71034335866302fe159435252f1830e104a977c3d303da08d2976c1b525c14bae22392e6a5d31ff445952e78ffe22d2972c2cf10094b8e02e8013002a004450f52e1859a34f602e8d3ca5231e243c98c1f0fe63082942c92f10e939ee18a805480470c5401145278dea149a401c78d1cf5200602e817b00dd1a86400808f10051a7634e806b0d4149fe4498054832300940c851838072460a722c0251c89008e4498022a2cb00dc8b245278a4e4a128fac38123e9490604a9240a02f126480b52798dba49fa83dc59520f539ae3718e6a8a9702642a54fc980723f22890c6f724f141e62429078a1170c24845428390aa448208dc2830235350e3788d42a3430b148d047118e224a4207cc1e701f14b7e28885850a294b2602e8013002200544ef51fb80ba004c00880151451466605e91fa9dfb03740634db780ba36da69ec01323312cd642b8b25871e2ab2590c3ef11192c461c2843706cd2c1620d90a680bb2c14588805d164a2c8477e8b351a7a4b2296ec01704223daa96dc30f10a54b6646588889caf231472b52d78aea44aa959c5a30faa3ba47b444a1894214ea8a3c859061211041b34ff5802e03b27a3c3011ed64acc00b800c9e3f1ce469b47278e4e399a787c3db20153c363588dda9c570f6c43b4b3da4a227e2586c8c510d12be6467914692df215446290f280ff1b6c715405d80ba01fc59e8f0d10aa25bc57c8f0f0689017603f8b3d1e1a21544b78af900ba) (ReplayFast.packedGroup 6 0x354464acd651831293e20f84150e9e309c1d38c251f5a2f042e58c17149e2e2c9178c18949f420c5d385cf06e20e9c61285cb182e214435c9211231a0f5484646b986e2173c2e68a3310a2079419d8b6d01d20e0c5a6441fa1062e9c1b885cf0b9a28cc42888491c4d10763a78c27074e30947d68bc10b96305c58b8acf14fe107464a885e883b28945118a371aa2107435c841f0fc2366220fc41f091e293c48592688d73288c6a8841d144a28dc247889b1b261ae44858c9b258249a264ac74f184e3eb45e0837121062e9c64a8b1910a2173c908874f184e0e9c61285cd146603a419d8211183613dc60e4c9586e21d3c6138fad1782173c2e68a3310a207945b68023070632545c5474f8b9e1734519885110922f643a78a3b1b3a217c1b89083174e10dc713c36706d22db41c0838317162d3407483588e9f1d3c73f8c212106389c5d3508386f62db273fc74f06e22f641d38c251f5a2f042e785cd1466172c60b88511092213460c86731a9a3ecc78283d51716420c8c6843721251d3e5ec83a7184a172c60b8fad1782173c2e68a33109216d44268e7f1842231c60c86731a9a3ecc78283d50efe2e2c8418439086e10ec5d3801305ea217c3fc8a25247a26344d686a70b1a191c3ba874f183d420e3bf88c7116e22d42ca87fb2522004c60d81ab042211ec40f871e9cff0e9c61285cb182e3eb45e085cf0b9a28cc428884d183219cc6a68fb31e0a3bdc1ea877f1716306c10887230bda0cf2713cbd9074e30942e58c171f5a173c2e68a33277e2f044288793183630643398d4d1e0a0f545c5838504220cda36ac0490a1d151e1368012874f217442883a717b21b541ff85468dab2e2c9dc8fad17821b5460d85b5217e2e2a58cc0231715151e19e83d781d2404a1d3cbd91c4e3eb45e083a71ee61004150888b118201521d3ce27171607e486d8c210b96305c7d68bc1162e2b3c53f85b51cfe420c447888d0efe230460c90a9184e2c6442f8a25144636b44c68d511e9248846b283d7074e151a841cb8b03f2420a73fd3bb1c4f07e42e785cd1466172c428820d1ee62db45ec8e2707fe309c44790a91cfe0dc41c1918d169939fe3bf86d518363eb45e0885110be39fc51186dd1aa2307c82d8cad174e0e1484a50db9ae22f6285fc2ef217e217a85ec851041a101419e4c95867603a45a646d59f5a2f042e785cd14661b541088b8b16da0e040fc820f1ee616d464a888f21070f548dc4c9584222e2c1778b6d07021ebc60f8c1d19171b8c64a46d58b96305c7d68bc1162e2b3c53f85b520562e2c1778c8b21061dfc3dc87c30f8a30843d7938b183e223460e87d50dc6285448b8bd9141627244ff88c1101a1d6c60c90a90daa3892841c84d111e17a43914c8b9916100c5ec4c8b909a1b446458722a05740ac2028407210540ae428833d246617ac368888e9f5b4ecc5118d511f5a42f27dfc3d1035e05727d6d0db1f7e306c9d98a25131a173c2e68a330b96305c42888490b6a47847d693d900de4f1c1e583cd04d604dc0bf81492782004c61287f911761a9c8158648a4672144075833c9f5b4f1c1ea8fbf1836436c8f093b31456339c5128a370b9e17342e58c1710a221244268fad07f23094846d02b10f13eb651987c900de4f6c1078295183e07dc1e98c1d043a42343718fad0e6147862e785cd1466172c4288849109a01ac036908503f207940f3821127962e2c1ea8cef174e11041b791e107a5436e9d98a25146e172c60b9233184a4f1486d53d980d209949e5c3cb07a211140ae50db909221442e585cf0b9a28cc7df8c1b21b64f2c42687230e3e132c9ec53db84e21ddc89087fd0a754f6642e8748a7af0fb41f5806ea79707e40f281e704222e2c5ec843107960f4c1ea83ed02ba33bc0d6836f174d48ce86d8fbf183621449e59232a7ab213439184cd0bd24f4e44793d187f24f3e1fb806ea79b223444483f90da137764268ddca797173c2e68a3303ce09947b9908307f222344608bd8a1b730849d98a231aa2309c86d8c1f194a3a1a841c84d00de1b4484150db984e172c61093b3144635442e785cd10a2213486d8a3304e20f2c1e98f8702fa05749e4c08d20a9436e20a88990fb630727dfcfbf2766288c6a890bc96632c5c5678a7f1c8221dc43c8c1f0efe1e7c3ce867b0eee32643e98899112e30740d186b7166142f661385cb182e173c2e68a3310a2213460c90a91aca225c20a87d3213e42f27dfd0db10a23efc6129233a4662f627dfd0db2766289451b85cf0b9a28cc2e588511f7e30843c9887707aa0f2c9e3c43117b14f0e25385fa9f7f21449e187f90ff64a440098877088a3efa9e1cc17109a4f0c60f8777278b1dfc9df50dba766289451b85cf0b9a28cc2e58c1704e2307c86d8c2527871e249dfcfb31831436e86d8c270b9e17345198271183e099412693b3144a27f47b993c118424efc68553c1917e495a9dfc5cf0b9a28cc1388c1f0dba4ecc51185b5142a436c613885d0b9e17345198271183e079c42893bf08820ee42188ba705da2e2c19b8ecf06794efe3e98849116a22fc9decc210faa307286dc5cf0b9a28cc1388c1f2766288c6a890db1126329444b53b58dba39043c48f06a767217c9da8ba706ee4ecc5c553b5a76a4eee5c593b987022db29dbc42b06cd4ed61b885cf0b9a28cc4288849276a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31645be8bb7173601961768064a9033d5481b947312d6292452389e913fa1c2462487d70eb151fe6348c5518ba2de46258bb30fca51f6113889ca8f35194a3c947b98de30943578c42a8f351cca3bd47509ee513ea278c1aa8eb30ec3578c1ca8e72cec5798b7f18a2316c5ce8a5b177151966348c210d5e30faa16c08f011a0a94174845f08c610ac803928d01d90206a1c910b0036005c040873d0e32133ca16804b00d651948048da91112469c079886728e304d47c954658e7a012c00b9464a8df31bc6128c6118863164a36d3531ed151ae6348c5511de3172a34cbff184a18745ae5077a0ee2d5aa33cc5509c62fea9b8c857225f08e40fb4081a872442c187801b082a129c26a840d09a601ac036855f2242142c280945b0d4e4dc44268f55225e518c8048da9111e086c1dc81f7043a2faca338081189223bc623408181022f82a33cc5518ba312c3f2889ca8c7319c6378c2518c2313c62187810e0250a66ec8e68a25f3d5435394289eab3d5489753718d4e448418784150cd20eeca3381f903d6086c6d4885310ae518c6338c4f18b22df45db822726e1518e81b9151113629244f48ea90e12518aa33c017111e51967c9808f011a5194229903d200e0e5c0798130a8cb10ac46a9112a85340dc20a942922a2226c52489e91d521c04a31cc49188e2dcc7998baca85310aca14546183ee08e41b08852a8bf31bc63088ef18b150a6a149449148e51764b59150a8935124607545ba2421a842cb542da216006c267942d0ab24484350545998461abc62054578dba47d2a2acc7d1899514e6ec8700a8a3223c44483ef11ad513e3578c38a89b216c429544b8cfe30e2a24cc21288f183461f544598ce31bc6308953189d510e6048c15181a254c607543d9836308471d8c1ea2170c3c047801b08821b04a1c885522161bcc39e871910a608e42e581f7099e0f1c2ac8666a2171b04a1e943910aa10c41878017288646a42e583c70776054433188530a52163c0f5910b1165510e00d86c128722154220830f011e1354206806d0cc6199ca12884d078e229c11c81f7043650fe1a28f93a87e510c7c98b4aa8871834a20c61316a150fe60c8c030c4a2d32a1ed43b0a524f4aa1dc6670776223aa1cc743286f31eca1ac4cb0e9150ce5d18bb317622ebc7b68baaa8630bb43ab542f85da485aa16c01b099e15642af942b89de165aa14d037146e509e43a8bd70cfe2f72a12c6630b961354269855f0a02165aa11c151030e0f4206ac18503120054008803b260a04b406a9212993f327c1a35421a5c645068a089d0a83f01bc298907ca68b0c0c3bb87ab1fda49d49a2541d836606b41e9541b835a02f4089541998b219dc616441180d601b42084f619ec24b5295bc5d1256d505e11287e90e614f8e00993e2a82b332c2008697147210ac0ab847708f60e2c0e55181880a460252ac30314a9504e2e591a91ea219a2a08c6910b9646c444487af0da205f40c391a90cd23d442fc540f8fea1fdc982532f90720af4997540d80de42348f0540b8c222e9aa04c08b011a2012a03c617174d501625393eea807213c19d4429834615cc03e89890851443e09d910ea80306c418483d31b620a5413a53ff807e0dba9fec3db1c56274c1d853fb861602120a1cc99124a050a6a2cd4527f3223420186d0a7ef12642f853f587b63f4a9f9c447089200529f8c5f7204a03b29f7c66d0be14f9629c8774a7c34f849f253ed88560f329f5c2e3210e11ea9f4c2c110714f9e28b8646a7cb06dc2ca82cf27c7004400a8a18a7c316540db82cf00254f7e2c4850ea7bb10d46db8301070a10cc982836aa7b714e49b553d9802a00440098a32a797236445b42b98cda0ae29e3c7fd11754f1626685f0a77f28dc7d953bb85320b9a9dcc21106753b3619d8339158a3b3484653b391b222ca9c5c21324e21c8a960c44111754a462b488cb252211ec23b8185072e01bc14b8f9d079d4a462b4829d00de05fc7e183cd057a0c3c17387a904e948f63bc877503ea09ca919cf63116a1fe498251e181ca0ce28dcc6111835442e047808d00de057429b90bf05d21f1c15250bf905e2084152508d87fa0fec0374fe99fd21992841c5cb1c463fa633181510a6201ba676cead122e1b946764fad909a1df455591a09cff17442e989de9c4f0e3c0244d6587ee3fa264acb4706fa2e8235cce210d72325268ec73f1e21325644588890d3245f2598c29504ed293e1ff884b066e222c4a582a10ad21f2a477c7e511de39523a7c8cb21fd1ca644688890d731efc8be441f974e34745b6441d84221c8a1d3c5cb182e3eb45e083a7184a1d3c6138a4f083a420c20f8bd9174e105464a908d0d722e2a20eca4f144635445158ce7144a28dc20e8c210e9e309c1d38c251f5a2f042e785cd1466172c60b8851109a2f6439481ed03ca359420d8ba71cf62e2c1c28337212a0f541fd8b31210a306a6b2c5cb182e1d3c6138a4f1aca288a394ca4f144632bc6a88a250e9e309c7d68bc110a221242da8e7f192a2e9c17a841b068e26b43948c1c992b293c5118d510e9e309c2e58c171f5a2f0442888491c4e105464a508d944a28dc1ed82ef22163c1273fcc271132329c20a8ba71c4f0d9c1c28e7b1715293e527885e9b33292452389fd122e0ea43ad4a4f883e10543a78c270b96305c5278a351acb) (ReplayFast.packedGroup 6 0x31143188b5ea9473d54a86889b29462922a86cc010c36309aa80d0372a02313aa1fd43f29bb1bdca78543f81164b4c2e5801729ba504a969c081003650fc96986f30e3253dca85801302ae06dc3338f510a6209c426787770e76201aa85c30f059653f613581f6a9ef110c2228012a5a750fc18780810036105425384d5081a134c036912129ee06dc0098db704d6110c21e94fd0e7e4b4ca84c6a72a0f3d54a7294fb113629244f48701206e5406630878118cd53f60db8013087a110c216826b1b6e0c3ca7e92d39b52540496955059846184c5ad5503992a217aa80c84d29ff223c1dd8668a9fb10548908dd90d4e0c3ca7681f903ee213433483bb17d6226c5248d9d215e217c1b88336a9ef448418784152876199c3318157078e21340098db7085a110c21e81f703f231ec39f94e5298f3d54a7d870529ee279463094c718b153ee5b98c4718922eb403194f99d563ccaa7bc70513ca35445f084f700c63172a72cb7f18de316c6318c691772418c11389e51a4232f2a1fc01b002e50fc426870d09aa1034035868d0cc550fe04094e5287e1cf463d54f580aa42bc5e754f391362264a3287db28e953c616782c70eed53865bf8c6d173a0e045bf8c5b18da1d5c5dc543f81025394283801b09aa1034a71806b29c201b400b815b0cce50fc36554ef8e0a279466c8d51147a25ac6378c1518c64ddc6224dd99bb231b2a76cf550d4e53b438289e51aa2226c5f554ed9812306c62886111bb153ae4f28cd91aa228ac44d885f18d950fe00b815b0cce004c16082cf115222bc41c821b287e1d0aa74d03529cf0bd45d054e58036134c26786f30e3201ac2ac94e1a9c2538e0db81af0ccd538600b80131b6e056c163866910a207daa6fc449088e004aa6ed4d10be9536e0118bd116ca2f1ca4a8bcaa9b35334a6bc05517a653565e38bc909ee2f32a69c30b295603ac106806ea9a305ec0ad546d8e7201545de8bd317822f245e58bc528da2f32a67cb9317162e3c5ce8b9726a652faa66c05517a1532e64494c997fa308c30a8c40a98f35440314e59919e21b213bcc2718b63964600408184ee020404680172352056c0bd920ca987313ca618c66a98b0bbc6f654c39c763182a60cf6913df27bc7b654bf97262e2c5ca8f69170d518642981f710b208e213bc01b28c21bcc38c82770a525202a5ec1310266060407954bb8dc61cc2a5ccc0f0b6e3082a5bcc0d0dc6302aa5acc6b18ce31845be8bb718b252ce3ea94a58dc629929d9d24716e1116e42c8437276509dea3087190de60204047808d0036005ca52845508a20c2c63d8167071a01ac036815b0cce16543ba827703ee0d7c96c806b0e7a012c00b845b066e03cc098805529632ef45e0861d168952be60688ef181552b66ae888ea9574234a54c385066d529e5e085b7177d116e208845b02664b72a52d4610e321bcc040808d0036005c736815b00d652060b38c7aa8c30204047808d0036005c20a84a709aa1034269806b00da056c736845508a231ec39f86670d4e16549b191031eaa232ca31903722a2226c5248a4713d228dca25c70110ea5096a258c089d17223c22e88889cdb1b043334081811e0c3ca4091a90b960f1c04086f30e325182040d48123520eec44785cb01020c3c00d8415094e3a2c39f84d100da15642af9121284a198c3538e6d03f207ac10d8853231e215ca4fd385293e3d54a51c9e91d521c14a49538598022dfc6318c6f18a2309c62d8bb916be138c2a7822701f60de49c289e49cdb172c33185950d4e448439f91a90776223c18783a3082a39b4215900729060ad4a50d49d293f292444d549d93d23aa4a4d94929cdb3d5439f808f082a0b9441c8867066e0ad444d8a4913d23aa4a49949b17fe30946308e6d18b1526e7aa948aa927312460d8c4717ea138c735548b8e0a153c5ca820516ed3a2ea4091a90776524c2c68081291605441e391210b96129c3a384c71d1601baa4cc46108be20e2a4bc3912319524e040948123520eeca458151078e172c33185290a6e524aa47cf55221637648598f55291d52563c491f4a92701bc2538e8b911e0c3c20a85f5292610ac171885b1d160a92a49d1351eaa37641eb90b3201e31f442f8a2513ce1c14a48c20516cd376662f8c4d18ae31ac0318dd90a9d523e42f8a251446279c6a88705291b434c44c548ba35205442e5808d0036509429484d10a1611040378431039a17d4767928d2476083493b54818102006c63d873f0e72134aa3fcc6d270f4e1c60a510ba21631baa12c6c10ff25092a16c2e526e3234c41c436190a607dc1b0885aa21731b45bf8c5120d647d45ce4081861e023ca1c80812352172c1e3910b0de61c649b88852a2170c3ca1c80810b9646a41dd888f02a20f1c88583a3002e105425394810d4e163489094870a16131c2fa806f285a07e40f5820d10a6215ca41947f206e51cc4b58a4913d21c246248c4716e62eb4a44c22711dd521ea42946f97fe51bc63354859eaa40dc993948512d629244f48ea90e02312460d8c471ed22fd2a42cc451802318c62d906321c23db2993d03718d2315462e8c4b1842519c9935481861e50e404085cb23520eec4478151078e442c1d1801b002e105425386630a2e14a429b84d100de142c2fa942d03f207ac106885310ae520ca3c948128fd520e6278aef166e)) (q (ReplayFast.packedGroup 6 0x2f5c25b889b1492291c4dd8a3710f221dc2ec958d0f062fe43078c1eab1b3084a33860a896f12dc600558bab0e1a9ca8384152b1651fcabb889b149236748bb558baa0e0204095870d2af61144a928edb06d9562606f80c6ab0f55eca838451011e3d4404095250cc556166368c5f17fa308c62b806309c656067558e6aaaff2f2c3c18bccaad7318c3c18c68aa0f04ac38680812a0e13142e594132ad622bc42980c3145155aeab58859293d541eabd812b0e321c34040950711521b0445788891ea231ec39c873d2afe214c33480c32a6e4194035817d02ce4fcc189833f072a51a4ac0958398062fb430e8b4aab032f545f18be117ca4a5c5ee557f8ba2174c059ca3101662872abecbd917aa2f847b48be4aaf702347a894e2aaf351fcabb885f2adb288c6a8956caaef30445e78c5f1846315c5cc82ef0b6e55d637190cf00c555ce0968355026955c602a8bd2aadb2f8c0318be0aa0f0204a83956b0ba2174ca928085089555ae3328663035e3d44ab4c08f0895541e09587190e1a02042248859293e21442e885d3007e00ec01e956506d6199ca9b815b00d605f40bc8167067a04b41d0549f90a6199433180c32ac904ae040812b0b96544ca83941302b20eec0a883c5111e5594331949f086255a4a51c6a7094e1b2c68f85950b0e12f4260849900de39b46ba9486a93f04ac2e595070102504c0ac95650cc61a9c1dd888f078a05441e39513082a129cab5956d08a60b0404384bd098201bc15294a303f208648c7949eaadf1f9444f54a383f21a9ca518dd8aadb172c33184432a7a22bc00a8e72aad711042e5956910ae214c24c8d1eaad3347cab3c4bd299555967a884950111558e6138c010c3631b2ab0c3010675557e9898b82aabb27a475487012925556e7aa8dd9226a53cc52489e92a3e40dc3808c7caab331845db8b9b184a31645ae87e515fa3abc44f555797720ddc5ce5555870a2b12aa9c8cf220555462e5954aaa9f17d4696928b01c60432aa6c0e3010d552e2fa9537282555265fc8c3d0c5e2d5aaa3d5370be9551605e810ca33b4674630553f97ea306c30e8b52aa67141c2af85aeaa0f04aca0981af29ff54dc906543b905e231c82fc21908160a9222cc3ef111d04ae22c840d025650ec44488a90102417c2e894fea3c70864152505f881a3b36a9f866902b2347a095cecd08b2020420a84a720be04ac8f186a72a66541aaa0c011003954ce82f8c7b0612215caa085d12a65550e3108c18aa831be476285d31cfe287c8a08a189d8b215c76254a1807a00328f1c40d19ba198c2e88463943e28648f189d08257020422c8ecd18f6417c1d1840d29c650fc20a84a70e7e134c26b804b0ba2005424c806d0cd2198c2ca8217078a1a9c736883905ca118c21590072932506c7dc9483025652849c2552d943618449ec505f881a538c25384412a7a490c00a801125c6134c5188a1313a21e249ec905f13ca348430889290e7e007491392c929db089c65e4ecd88b210340408415059e10b422182c7058210f4a9286690cc605641dd8151078a021c4478ecca91f32045f34ecd893250fc2538ecd097601bc15281f92a121cfca764ecd9d9a1d12a1ecc6318d253746138c5b180227946908f689d9b20e47368dd917ae189e308862717dd39b6430885288b31034a71943f0102129ca1e8e6d1d9a1144aa08d8f2a76198c353859508b24b64661c41519851166466944308b22242766c40d29c654f46c7952d0ccd39b620694e3287e129c736845508a25504a47953718f60e3439f952729ae0c047665541881a19a433385d12a7f174c68f4e6d881a54f46c78e6caa7b1b04331953b8ba2174c0444e6d9cda54e600a8011146228cc306902c9b1f00540088d8f09a9549e6278c610dba518aa21c8cd107150f6045840d01025494a9386632a5a5462661d4431eaa54e444d8a4913d250f43088c4d18be330c6325539984e1844636552d91522222a93c40d0102549433195272a5954de05b94d0aa6b42bc626552d881a549433486632a5a022c047840d0d96198aa99c49910a554b6a928447087222bca968bd118c2304c62c8c67176e2df4612953185ea54be2db9216aa5b3b2ca958499010d54ae42982eb263554a661c860d1811549e04582c1059e023ca1f883911521b2aa92c5d10ba6021aa91cf5528c65194a90c4f728e9547e6278c611986319aa8ed03710ed546e0459519811e1b2aa8bc055177e2f14a8ac6251689543627b8c64a9d7304c3088c24a9bb418c637548f89a6135c00c8d8ea87f141c2af84d6a37346e460452d380d601b42074c7f8a02124c269408181024b4ca898013287e4d24a6e8c7ea6931bcc38c950a98ff50fc04092d32a26004c22194130776223c2e58f510cc61a9c0a883a3087a10b416082c7059e10542538c7f2692520c5f5889b29f629244f4949aa693006c6428c950e8a131c0378d8b841a0a9264ac73f1072157c2684c8590ce218481d4c7fa87e4b4ca0983bb111e172c0408f510cc61a9c0a89513002610f4221842d05820b1c20a84a71bb232549458c7f094e131c0379349291d31fe2538dd90d4e543444d8a49190a367463f885e992b32546c58c6e992b3254a8194eb144636248314d8b9b16540aa1fc08125a6544ca1f8012aa2706dc0d78e22aa2310cc1aa88d510d948761bb921caa1f) (ReplayFast.packedGroup 6 0x6409585d10cd553a6a8093e0a91b30343088c1ea7c33d5443a8a3b146a27a46a894dd0e0252326dbc0190256174433581b7115222c445786c1002a4fcc16084391eaa20e4a80952b17a2313c6098c250b6e53a20fdc9e7146e21d4a8f412b82fe06bc0ad4081810204ac0fd93e10e1a1c64a788db7098a544ca9695472a9f4a64ad95547aa5a53c466e90831c46022413483bb0eee0a9440f8806aa5b172ca9688b1115e1ddc1e18852aa5b172c8418e2304d20f143bb88ad1be936de09593e10e1a53c40fd80812a5a06dc94c8db70e7a12fc7454db7aa5a06dc0fd812b27c21c34a7892992b4e0204ac9957b0b2a005450495471b6d54b609593e10e1a53c438c81fb01024adc66e954f1f7254b2ad3d3e10e1a07ec09595a7116222bcabd87770cb60f0c6fa55a783f6111409593e10e1a53c438c8081256e3374aa7952d9462022429881672a5955e693a833ca7c356c4abc951303f6569cad69299025602049f084bd2b67022436553e1aa264a6435385cb082a113cabd86690fa616549f083c7002a1dec50486d92592227c5248ea91bee4f62ad8d5792a2607ecad395ad086256be36091faab5b569cabc951303f6023c22186caab5751cc63455a98c3e2d7aad3d5792a26172c0fd812b01024adc66e8e230cc6021c4e880890776113c44792e32b52286496484f7003a1cfcad38928ab53020409581fb19ba4adc2188a28aaf307ec0958081081a538c7cc954f2af255ec4588595002a134c0448e8b2b331cfc403557b8eea1de442683c70cd155e61678c93010d553e3318667109a0f1c3bd4db7802256620fdcdb72a2604ac0fd870d29e2020426284cb2b3641ec0088a091466185481655478e72201a6dbc12b03f61c34a7880812a8e06dc83d80151b6e1cf40db8011002a3a2aaa3c12b03f61c34a788081256e36dc39e8fb91d1640062e9900100213ee60d780850ba619926dbd5931f72133a0fdc12b010255eca89957903f6223c444959b08ba22a422841fbaaf20204095957b2a26172cacd81fb0022551c8d441fb810204acabd951303f6172c6db84bd1a3d36de227866902b601ac034929526d507eeabc8081025655eca8985cb19564b8c040812b2af6544cabc85cb1956005400889d11b6e4da4acd88b1115e22a40fd95a714361cfc436801d13960dc480680b12a9e0e4c22555a7802a555e008901a83f707ecaab84d0ab37172caa38664aaf30204095957b2a26172c04782cf0bb2324c29880870bea54dc71195790d9554366268c6d18d6543462b557981c60b0416384391152222410c9578aaf71034a7185d91b1e54ec331907b0b2a4a6caabc06d26c5363e2068d8f002a19a426a884d1f7301b49b545d9859e42949b1412b810204ac38c85d92aae55ec38684151f7213142e584cb282655dc0ac83c51412214c45795990e72215cad155998112286c30d93d89f73020409587190bb2555cabd870d082a31ec39c873d0096564c7cc95992b36114c80395a30ba255dc334903d078a3ee442988652b4b04c47c955a394422864509801d1396277caced4ed1d56018aacdc3090856215c42985d114515666218953d23f555de66e95650cc5555e04782c7058254947a88f990cd2021c1dd8151098655da94cc0110b1a3e662e992989d172a2450d45d98bb23a2cabd95511f314fd65e78c5f18d631949fa8b98aa0f31b4aab885ea93f4234768c3071da1345618083851a2a0cda7ccd5070bb255ec0958719010210547cc8455011e54947a8949f0e7256644258669026e54dc80c959aab335664a98d5312b395666abd8455011e3d44a9283932b3211746d755a198c22edc62c8f3316f9567e6318c6f182a30046348c5b252e311274ac3731d2956765e98c63182a31a45bf8b9d18b6309c5dc82ef2a5d566eacd9531ab3a54c45c5559d9eb2008c5e594a7173e2f245b29217179954c65cb8b8317022e545c48b612a622e4aacdcbd318de2e74ab593fd85de4ff2a4fd5071f32216ca4f553997a654e4637549f810204aca838f99293e55eca8c8454ab330cfca9b8668a93f55ec22a9525293d49f65e4927d16c953865e98bb905ea53827cccf990bb2541c095871918f61cf4a36838d06020cdc7a3845d2225565e2d98596ab0b4f643088a30a4ff2f3c93f8c6c9fa356143138fd0ab2b1ceca6544b7896e3052ac9c559092a133aa4fc70d293d5646a5583850ab25584a9b8666aa73318c63493f51739541e2ec957b02560204aa88439086e55ec38695392a0e215463d558f987e30ec61e958b975653b45b85587a11a0cf2a9cc5b50ba2174ca9d925f1426271c51882f52a721ce400e92c9242e489aa9cd3d90c2224a2a83d57b293e1b04a9c45d9aaf604ac38c870d01021054a83836d08a2023ca928f512b0e1a9c2ec8889111e19a41ea817d026e54dc0ad830d10a639b41ab9561232e51fc44d8a49148e36744bd9177179e2e6417783b08bb355eca8384510102549416082c702561c642ec84c5099a021c2fa957981c603842059577854a01ba2ecd57b2a0e11440478f51010254941b6812b0e3210542ec885706ae19a4a9b956128fe55e485995768bb3561c353957b2a0e1144165836d02561c6420a958b0e721cf42ec8bd7096e2c643078bd496332c645e045d99a5a0e2418080f5066e0f542ec958d982630943078bfe8bb3))) (q (q (ReplayFast.packedGroup 6 0x56c44294361860e4062048c08119860d840db86530bb202446498cb18b2a0052048ccc301020d8432985d9036e32c49cd8d970d2217bc34986550ca2159425384d10a16141c0488db70d96114468f85950ef203e4a4f94d89b6f1a440db866d11621b0447a801125c61b64ae489d0812306dc6cb873f01221b2c22a8d1f2b62031c0839012812306dc45488b10d8235d4048844a99631594709929b003641ec00a4361998602042b289cd1b6e142c283952b0b961a4c2f78691273612f4658836127ba1d0c7a2808d011606cc0d7959923820214063830729b13d161b6939b0b96115416794f12382211c7a2839721e6119c94653dd9ffe1d0c42b93dd059e56642288d970a6e56c41c68a7d0cd64c2c1b553dd90ae3fdc8e0948708a24b8c9ee94d6a90f215ca7885d9010e5444aee4fff811a022ca4388072381365e13380130dee3ffa1b0d39b0d22172c20a873f06c2216ca4c87f708aa06bc335876d2bc20154a7094f51782365c5e2549986da4e6c6ba949908ce55ce09a90129e8b578c22a43619e8a1fdc3fa8361086a4da400980552aab0c04aaa4361aba206a4a43957304ce0c2c37b8361041a01545e28b450c622f3a7a2cff72382521cae884331aea52649b4845d1e8a0152a43c1b3035e021418680c6996302046618db72a5612f49cd86910bde141c2858565139a19b42538cb1290e10ec21c95d70ffa004cae75487a7361a442e595d9290e2154af282cf114e112c988886d035206bc09683990cd6413c3b68acd0109579642a939b0d221a4c2e5866d082a470445988672bca06cc0d78085018e2b2442782eb0eee09345f48b85262a0f6c4e9cf0513a60ebaaf2c1cd089604d4af1d4f10bb2021c08895dd909e19640635487a7361a442e588d92bba0b3ca4355e1959a413c04255df87b62e12aeed1c11166211c425936729e2196422593112bb7031c04255d98cda112422395d70ffa537cae755d79fee4704ae7d2e300224b2400e92fd13a132c60408cc31b6e141c2858565139a19b425387f31926135434985ef0d224e6c7fb8cb12b97231c6ba4cb18fe634040488cb1290f112c98895cea50742cc5f34cb18fe6105416382c129e220e436c884f0dee021ca1d8ac906e2137c51d9283196151163ab8b6499632f445db8c5918d632c45be528390f20f5419e81f917be1c1466c8a2b1d6f217c5f344df9d5a367442f8bcf16f6315c26f8bb48123112422394df039a004481689292ae602426dbc5652b96135a661c0810cda10542538cc30bde1a449cd8eb71b6e1a9c0db94450d96023c2c3859508a21154aac838d22061174a4384bd2b620ce49415487894e521aaead08d067d51166db81b70d4e3adc0408cc30d224e6c2f7866d082a129ca2286cb011e161c2ca90132996114422a850b1aea119cab95445aa02511443a8a3b146a27a46a8889b29b9574622888d327d30b3c9f44db79d6e0204661939b0d2217bc2b2866d082a129c6db95d1097a1cfc94195d307264234564833f0672083418095a2aba70db446a8db4aba302042b28cc32b97172c22795cb09a14a0e02a8bcb178e2f443c493e09b6f330ca6584bd0a163adc04085cb094e1a4489a8db70bde10547aa8dd929b6574480792832a5a1152941c565211a55ecad89282aba311440d995cf8352573609690129b6f020466185cb011e3d446db95cb8032551aaadd3e128dd55664678d749b6f0204661808f2a663d4404585650b961a4c75b939b0d2217bc3368415094e13442858db70e7e556c1b695cb2b9a2194335815b26162b240989558ab9b43cc6d79558ab970db416082c70116105422e846708c20a949469559041a2b240435559a9ae310c6128c6f0d5e5562aadcf5505820b1c20a843311aa2fac6da94f30816535c52482a5189e27a40fc87049b6f0b3c045955b06da3d546db8d752932119cae2d28d2025556e16082cf082a10cc46988392ab556ce04784549d6f020466186910aca19b42538eb7036e22a445886c12a663d54ad995c5002a0044971801309a2274439f95c99c520072ae2cf55058210e441c95c4ab8f12f43a255c5894e2fa4ae1d50110ea28ec4f495c18e022f7aadfc8532b7e2b3405f95bcab7f021c08983052b7b04b41cc55b38d8222c445481b72b6656ee7ab95b9802a56de0099556ab670b0441c8db69d6f330c2e580811d6e0064a74c4952a8d3ade66185cb2a5a02049cd86910bde1a4c2b284a709a2142c2838eb72af653a442a873f2b662314459858f0cd656d6765815aab67112c0e682e92ae656c442986f91d4607c40fa81eb021a0a94696840aab630c2c1868088a9d319b4a7495a72b5b3d546dbd5011b6e31f43808cd9147a21d488dd11b188507eea8081faab4f231c3fc8d74a9d353a4225557baa5a3d440089547825619aaa96c08d035e3d4433554e9889210dca21c1cd2ae6404a75bc0811986142c2f786930b96023c04584391ea20734335815b017a04b475b8eca9b6f31346358e2918c9330e0408565094e1034a1f8e13253600642e8812b1b6e19ac0db94e919861b2c047845114ea1152661d4e9036e1a9c665952d002a11442ca8cc305c6510aa74c5d10036006445488af0d824fcc4458d29a2fa34a26dbc0810aca135c94d8e13287e10343368415094e36dc63d873f29d2549aa96c08f036e1b2aa95c40d1c26) (ReplayFast.packedGroup 6 0x5834afe8e6c89f71054665806f02a2062c33584fb2a11369e2e8960910aa581a542cd97012202042b2960f150a369c386871902ce172c9cd8f372bb9369e54280810aca365cb078091074619b420a84a7139a135426885cb0d224e6c28382691b4e577442786f71bce14dc32c83d107aa49d474a843f087a4f8c964801128413a56a4195ab1dc653ca6f3c779059e56642ca8de70111369e2218431088a3fdc8fd4a85810215946cb960f012210546d3870d0e321cf40b385cb0bde1a449cd952d2af23cdc762934908a60facb0a96170cb251bca6783d11d2a0994a7995a31492292c0638ead1d523c9c07a958f28660bb41a483731509585e2e584150d223b14b0a885310ca39b49cd845307d61cf42d9866d09de51bca6796170d4e19541e882650522568c23f80c7037603d474a94f31b12292451a89d514163ab475494332b1e0bb436b834f22b21bac1138f1516f13a5662d8c0118d22ee46138c6316fe1b8c27187d505da3a52b0bc6a10b2e3c4c00995a2ac2b0c4418795a2a69302446cb80810aca583c6d3870d0e32059c2e5939b1e6e4d22b08c85710a53cde221843110aa0ba412888529b4f02042b28d972c1e02441d1866d094e13542e585ef0d224e6ca8096111b4e110479b94830a2e21d4b09cf55147628f44f48a010e0231246259067188d584618192752af20ce410688651ce5369e7aa9501082a369a79bc4430862215417496112bfa3cdc42955fd860657f2b08c25110a61be413294f7054a1b041dd866aac1f1ce439f84d0ac1b0b1c16082a4ac031e0c5f248318ba219ac1e383bb054a20c4b0044fb887a0c2427d560b8cd605fc3524cb1893212542e8877b29e2324c1e3866b036e32c26d3d3e103f631646338c6f148e369ab04c4430d820052b03c66b078a214ab02cbad06ee2e426cbcc7b2ace365ab01c2690ef5580685f82a527d2207caffc597002955ce2218445002a1b043fc8596a86b307c3578c3c9b2f365c63d94352ae557ee229952d836e54b29a4c08f01164d243658f13010d55ce3a18d9798f654446cb5443811e54cc9f44d97810231ec34895732736024420a84a7288610b4217842b07d60b8c6cb83032bf3525c8094d978746520cafc82691b2e478aafccf551bb2442c85794fb144a279ca4d54438102159426885070a1655cc63d939b0d2217bc34985cb0122234c9f495f92886216c22981b302ae06dca9695db10a657ecafec30f0431576e42786f72bb557ee13488530eee207c1285443887e510aafcd39b060649d419c957905260f440ab909108a555ce63d95112ae557be6128b9b176e2bf45ae5573810231ec04884310d2611140e68441273617bc2b284d10a1657bc14f82932ae60c0c19c83d1073e506c09655efaaf257ba7fbc6c10ffa3fdaaf7c431088255ca4c2d3d9130a40b2ab9c39b2ae555e61819578abbb53c4134959d8eee1dec29b8806a03302244034fff98da317c5bd8c5718ca56745da49d397621e0c5d9445599960fdc8d8425187860edc152409181021594048870d0e320944a7889d32bde577439e81670b9617bc9cd8fff06da115480c95f780aa57d65e295f3977a57c630a8bc09fff172c39c94f110ae3ffc76d88531b2e29e4ad8830d138e008c05855ef80360d8483d81b7002957b62e58c7aabd71844af4cb19184d579e32987750b2a201a80cd5bf10964062af2c85b2b7d274e12880910e1a53c438c80810aca19b4af283612bba1ce40b388550b961a4c348939b10a60bacaf395e913a610ec6cb95d293a7105420582e9054a09345c28bbb17d2577c4e955e990aa56fc22588c51b5d579e21b87a4abcb194c4588774abc72f3c7828b98abc3004490986131461577604895d9aa2231eaae9c3131e3235dc00843618ba20d82adfc853209e0c1c042554790b23b6a1b0c0190a72551a128c0910e1a02041b0865104a212fcadf95d3036e1b2cad988571db651b2707c8cb1c1d575e3178b4aa31731148c58c14aba7024412884bf299557463108c40ab7f024412884c5003600641b080810ca21c643868565115222bc360885327e60c4c00086a50312062c19f8c7b2a570e547c9548197de306460f8c1d252e3082128c361036e020404887192902132c2f782512a561b2ca3695b307125582a95d52b290109460409481273617bc349809109960d840db86510e321c3445488af0d82532c436804b2b7e10e422b845f00260942adfc85306a206dc8d395bf089555feae7957f10e953a6043844a86c302041b080190ba253a2ae7cf05172e3c545ca55c9867a0cdc1c380eeaaf73044611860f17f93e2e80c908d01de0e4419b4cc38312062c19e436181221c6404085650cda520426585ef0d22330cabd95111f160db41b0946c9f17132c38c95c900aa2f2c5e88bc517922f345de8f8b1e29572668a95d2ab670234ad9557ba902024439c951099870204a4086930122172c386952d198654ac42a88531e3219ac7a8858f011e22cc462844aaa570244a88c4cb29953e2e7c58f6ca97f52fc5cb4f6998c22ffc6128c591ed2319aa82c2cf1165330e22388591985520604887190e1a52040404361882a40641b083052b4552ae18094aaa9c307dc0435499977e30540118b888c5718ac3088b4ca90f230470754818aca52029eec2f5242d3d16a828c109b6f0e1cab04cc3aaf6)) (q (ReplayFast.packedGroup 6 0x3d648368a49148e4a0c48b9421294d468698f84fb0e8e02048d084c70bea588c3e99626ac5701545e78bd32c5342cc6d55627aa1201545e78bc1178a2f4c85986af1b5558965f58bd91cce2f72b11c4a72b96588602a8bcf178e557c5e490b32c3f217cb0eccf11a95586e2fa95c50a6e1b2cacd56178eee572c2a3961704c65866ad892e2ac2f01bc13980e1010d572e07580e300de470451455c58cc62a1433451a189aa1034035806d0cc619a40d890651e324c2c00b93a526d61de442391a106dd4c7e27d87f3263e1594709939b09a2141cae584fb263e15944e684d10a0e3fdc3f98e13273647042f78be92b8a1b0c47a8653109e1de48528293052a0cf4ad855c589f615944e684d10a0e3fdc04087f31c264e6c8e085ef151a22e4423884b20961ddc32c826305260a5419e95b1010a031c0829012ab6300449139369125202c44e895df1b914c7e27d87f3010232aca658507263e231c45c88b51aea20e4361884705c21ddc0098272aa9742b48578a2513ce36b4aa58bc72abe352c5e4554b97be2d9c56a8b84a63f532c28384fb0fe64c7c42387750eee14c420685f52a1e228c997550f8cca566c40080b729eb4704042531f810213ec3f988b5263e213c8258777081a07cc2fa80b914514c7e04084fb151a1b0ca65931f0a16214c37b9349234e53d41cd95c4a9eb5424a6dc4d5081a01b49698669042e50eea9b833ca69301ac26a85f501c228a298fc4fb0fe6216453487a5263d39860088e6106dd4c7e04084fb10b22a3436187f3116a29a4a658cab10a61bdc98f9349098e17d403795370cd2536c3b9943aa9b74a2c071904727fd4d262068d8f0ef219a4162930b06dd4c7e03584d50bea039c07580e107424d227accf59263d13eeaf684faa6ff2144424836f06ce0e1c90c534986d20d9c01e82332609442e20d8ba489f713ec675953519d631ec6ecd413232e2a160d8953689f74d2435384fb0102129ca65850b0a0e3d54542950f29b6131c8858dd92b6253d442f928b01d20dc49bf8ac902620c1401e510bac1219b488554db894e1a9ca878f551c261354206910b00d619a46ec95b120ca4c2c42f80b706e204c2542cf550d4e129cb0c84c7226a536cb0d8a852a964e5c94554dba9b62f3c5f3838500a9536e7aa94db2c2d586e89a8a852a962b2468f904706ca079419d85ef01d64194a09561786e2217c5128a2313ce354444b90d322220e14b0b8be2ac333d5470984d5081a19a4035806d20ca4c2c0d880170d96023c2ca8235285a0d941c2954b2269442e636910b25164e1aa87d6192a1e31b2b0ccdd92b62424c42f56178fca153c62c55b1944a288c4f38d512b6a56c444d561588362ed2b03cbd108362edaad8d573083656c29a4c4fb26923d54aad850b094e4bccb0390050cda17bcb04954b20260e441f3c13515920f9c098560998a2318c63794dd192e38bab03d55b25e6131c89a8a852a9642341c290050bde0ce2adacbd118b231845db87e5194d56c6ad88bc6aae755cc5d655b18a9e2f2aab9cbb1211e4172aa5d00f00aa536c5e755358cc64014206542192f636b481795df1efd4d2627d84a725e63d54a9a8be9226a216c5f394db2a96403c94580e90cda4d244279420aa6b556c7aa92f3098e13ec89a8a8517ce536c80795352009556e22784d10aca198aaa5d0932a0628ac5118ce71aa232bc93e906d20de51d420f8dbd00c630f2a9ad3972025542694590129bb32f3c5da841b1bb113eeaf684faa74f08145cd44fb89f639d4675c6911c2513ee3a3850719d6020427d88c7274e510c3fd94a385c220e2a21c6c10d8656ea9d3c8c70a164bcc54688b9098e212c3fd87f9103e40147a886930bde19aca0d93a727c2069423e812d07394f86008815aa74f4234a4b8f9d08f513ee9f086c30d824e9c41784faa74f2fa4253884b18f64e9caa544fb97d2129c27d954b0cda09444298a3b13d23674a10949b2a695086566830523f14f865f484a725e62a344259005274f19b42f793499eaa094451d89e91b3a51542a7870518be07e49d3885ea00b198cacd8da7811a3d42675c08110b22a3436186c1105e33aa6cbd5b71ead20be37c81f5002607c43fd88b5105e0b42675c85910a62a16ad8830b061a286c04380852b7113ee70984d5081a487c334806b2b6909465ef80919c5e2f8a040c0810aca02446cb8a850ba2125424c8cb12a5a094438c84bf098a1ce47628da709f601a4675845320121a927afcbfb184218745ac4f379e6e1f6c3eb8c529e6f31543f28c5c99d710b4b06927507ee401227dc04b0ba2006420a8ccb00de05440c481850cd6567c353889b14923aa4ac784fb022633ac7c944fb9ebe2f5a128c091150a32c42e8952d093212546cb80810cda105425384fb0d2212f412895011b4e556a6f3c6a70cd509460488d97150a174424c808109f63b149cd85ef196254b424984950036379c79b845307d60944afe821910630e4c19c4251810213ec9cd80911b2e2a142e884991d8a32c4a9684950926379c79b845305c61a44349801b00320944a5188309e6f0b04a218e6d1d2b57f41284de7888655ccb048d010b12005227dc091150a32c42e8952d093212546cb80810aca129c26b873f003617446d384fb0cda10547628de729ca54047aa93e103f627c4ad04de79d8a40241fb84531116) (q (ReplayFast.packedGroup 6 0x30fc30a8c20ada344dc61d96cf8c2a3072b66d63729ea004418956cbad863c1451d8a3d1d523c9cac794332d8a5b2630a96c78c5e2d32b62cbf929da2da2b61cb87171618745a056c18b9617d4ae280b92c8a0c4c3ff8012ad7f0ba415256bd89f61cf4b5a56bb97aa2f64b5cc61d168d5adeaf88bc4ad6b2a845ee56b38c2a2f52b57c6151745104604084fb10aa129cb5684d509a601ac036873f25fe23146d788b7116a1044361921508ee11ec1cb81caa5ff5abc876d0ed18124bfc60950ed97ba43b43068c1b183a4bf461056b18c1a304ab57cbd717ba19fc5f456ad89f65aae39e954392ce2fbcaa18c02ac7758ec60541c183823092b54cc670cfe30fab1dd63b18b15a9e19e8337072a03bab52c8510cd217fc78c56a38d4e59ec9c356a1870236aab4fc1c707395a761c590871c095a6e43c9699abbe2eeab00c8752c022f8a49bc93716d95a5e51196959aa25a4e7be8bbaad2347bc44b55b5ab423aacada568f81f62c72b46cf331d56329ab39cbd318c6316c5bf8bb91cc60bd411386e32ce6244ab45c36702420dbab44cc0b0c4630eab43d68117c55a1669e930506c95a0e1c383b0ad031f945f0567f9c562e4ab33c783101d41a68349667179558565e796151ffd59f66348c6d18c6316c5bf94b3177159ee79b8daaacf32f643088bd6acef2f340118b96aceb02f401e5347a68e2e5ab39cce704ed59c642485feacdf2f445e2867f177d59a60da9668acdb5164636566b9cce2f12b34c1ad0ccd398e7318c14ac6b58d444b56679d0e2f32b32d66511a6598ab32c7f723f5598e9978776954b14dc552566185ba0a92ae5c2f506f6572aa70c54729c12a6629b8a98aa1f543ca9b55ebabd65262b2fc7752cbb414c3314a7994f2596e185830d138e008c4f154e18eee4b84a708806acb34b841b256578cca19a43608f50a40330ec6fb8bf29f37485c59f4f4591763824333462b8dca48021d8cf450c563e6a12dc3b307620acc12d5655829601bab29cbc103823c1290fc6c3011a02045468849243e19942ac8f510fe64d22b28c011029e593eb0f806eabb31fcc45c4a679a82299a27dd5d909f53f8e0be8fe2ac9b138c723564b90a22124119836e9f2b3e546015649987a32f461d4fe7830e3f9ab23c069029e021c13941c183823062781cf030cc559167a88e090d8222e2b21c2f51769590617a89acac7f03f48c1563d816a00f2b1dc67f187558e60ad85470b2a199ab1bc77505921deab1ad6330fb62ecc82d8bccac672f2482d8baea283004497192c9002645049f156319c261354206806b00da19a42ff9065002e414c3658779011e09cab17c013203558b63ff90a4ac572eb45c883770645588e0089622ac4f552c0435623a5c64b2400989d116120072a03d4071755543e04588072691415633185370bea566c82a950eac432f347828b96ac3f1ffc1318776ac37055404253fb861a4feab0bc7931c55579638094db992e38aaa53c8bb1c12198aa07cbad09ee2ecaa05c4f717c94c7e7158b8ea507502c5d25005a00a504c54285f49c13163c7a84d8f852a0cf227dc4fb0e85362e80294130bea1b0ca9b44fb89f6362c6758e091b1d4686ae291969c1321342e592cb081a412a6c7c4fb0e8e362c6758e7525963844447881d1b1e131c8cb917d2a1e061c20491c11a3e03748094d8f99d61354206806d0cc617fca534d8babda362a26fc4df1491362e27d8081094e4c7c8d08d8b0aca384c2f7939b05c6503c8468d8f2506207423d8e0908ee0694aed83852bc94a0ea07908d2382021418395f89b1f15948468e1327360b8c27d80811b1e207423d847707223e026c7c565211a384c9cd85ef2382363c29b92830eee213cafc5283a11a098c149801127c64b249b49587067e52ac50d89cb05d60dc4ae58a209b1f42943bc8e6f01f2561a6c5d1a1263e13ec2538d8f0bfe14c42069283103e1dc4a0785f501d6038c846806f1b160212941c4fb1b1e17fc298840d263e129c2fa940f01d6038c941540f80aa2f3c5e38b652abe2e0c5e483812c3d4e961ed83b29b1f4c7c27d808129b61f4c3fb93a50fea4b84a07801327c6272c50d8d8f2b361a9c6d5837106f60d9492154db89f64c7cb0d94daab97106c3ab554b8dee151c3bb54db89aa10340368663294f1dd43bc86f72a3209ca8d0d31f09f6129c8d085651c2617bc9cd84d10a0e529c04594db0fa6552c32c876d0ee25884adf835b109602140638ac5021604141cf435b860a08340fb833b06b608e2aa5d4f5010a055433586a7036a58ac18380c6a9eb1bdc133877aa9b7529c4699349238220e4042829105320a6c3bb884f2bb60cf4085805517d2552c5e754a791a6529c3fb93a50fea004c51454a7a38220e4148829905be0a6c3bb8779109e14dc19e9618a85b57142fa54218bfe14c404593491c4606d406394f528594d260a58155250753d403751a1a63e13ec3a3850b23424a0c9a487d30bfe10343b685f51d9e508435395e52c555086332817b016e4c2c0d2813310b656fc0765349a50613ec3a38507263e4d2426396230be94d2604584d500da50b2941c4fb25061fdc3fa91faa50713ec3a3931f23422fa40409283098e17d4ae285372b96585c37b8773269256c411b806f05be0b42941cbe909aa103403586630cd21dd435381371e321b6437b94db28fe) (ReplayFast.packedGroup 6 0x336451e951cab87038c07595910606131cae1927500de21541e5885304ca09a437c55c38606131c39f927500de4ebc231559186061c3438c84cd10a6219493b54fb86060fa4a4b4f6f97be1e245f14e15899a55e2005c4fb1672172c040928b0bea03ac071800b098e410a005c30324ea01bc1e5826500152ce627d8081167215947098e1524ea1cf439d8ee702b23dba59cc4fb01022ce47cc8da9094e53ec26a84d300d631ec39f80b3224256441ea83e92b6b3d54a808bdf0e02336451e951d17d1564618183cb03ce5a9a7a2c1570d863d12732ce650a9d548e00994b321020afc41c54fd9146214aa7dd6ab18f553be7548cbc9ed329245238ea9146e3da472a8fd318a952cea7e8012a95f2fdc30d8c1c8aff0c0c1f48fdb0afd46863f9941ea0ab44840448f7d8eea58dc4034f6f8e320c0c26492752af20f2c77381511002572413482651436272c50989df003a52cc5104b398606156420692750e320f2c773957902b2200413482652ac913ee25384fb082229e459c887319d62224447886110ce23244658f7d1ede13542e59197200a57140c390550b1a01bc8d08b8500aa2afc5838bc716ca2f240328b9ea343414c36591c127f606d40064f7d967229e4675888f22fa15647be85cb23413df659c8a7919d613ec447840722fa1564b5284051112232c464886710c2104404084d3295e3df473695c52daa500a7becbeb109a16d47be8f5523a241a45248ea9122e539c93e51d1a3a22f72a57d6a51af2409c985821d0cce19a435390531f5a3d54a3591511e6e52bc4b58a491d521cc4b2494d58c1a3072a42c05517754b4eb34810c967313ec59c8a7925a61cfcb078565089e50b297ed2fd2c4a2f8c83687e528e94b4e59c8a7925a65b62a3bd43d28de4c9ca3b9484a8a7514ca9f542d8b9650b2969ca7908225364a6a8b39098e13ec53c84110726423456492d30bde4e6c19f820d08c553562088a7929b213ec59c8a79094e4b4c33685ef273653745f494d51eaa570aa6acbe90b96129ca6a54dd90962194b75829f06715356b6586d9298f2f7c7148be4a8cf13dc5e352d39672172c2fa92d32aa14bf6ada8a4913d23aa493e8be30a9e4b62969cb39098e172c2fa80eb00de038c20890551a3e414c8e04cd799ae45b44b851abac7a003259cca79082213ec269873f167253627bec73f2c6e597c3ba936b0ef6174cacc808d2c712ce627d8a7909a61cfc28584d500d61034709841101022ce4423884d0cc619a4b188ecb20c92ce6253806d00d610347be91ab07262ce4b5292d306720cdcae281f9042e079c2da877b2a4e53547aa950125b2548c81a94ef05ea2eca96ccbad083653ea969c3d525a65404ada8f3710ee28ec51a89e91d523544ab98ca724f94b4e1c9965f2c6e1dec42485d301f25b047b54b3998a231bc62d8c69182a311436d8b38a3570e4c20684a71af2215c18090272cd208749669591066e1a9c82983d50eea549ca35951d147628d44f48d5112d653727bec06d00d64b4c46a8db525fa07e410b81e70ef63d545f595b5298e570c837966e94f3104427d870d0e7a012c53c96ad0b961a44a08888f099a39b496c886722fa17d4aa88187017201bc8d5822301da04cc18591c101ea2fac3e98bbb1efa29247568ba1266e2f841138b66a3a7519c6104a7989f61cf439c87190e1a1044b5684cd23a617bcaea8a792dd95bd67778f14ade73d645e88c5918ce2df45cd8bb72c0e089c3ed8ca706e63ac2b78c023172e2e4c5b08b411702089c3ed837908363ac465356edaae257a402a8bbd16ca2f145e48bcd173e138c9a982270fb61cd253cc5cb14f15756b7596ed07265752b76c66d2dda5bbea378beb1e6e58945238a372c015bb62e596caadd7212c432833aa3a713ec39e841123a657dab74cb611d662e02b6ed5b518dd55462e595c528263d44a87c08d2a6d29e642b8a7910a5474eb5684cd09f61c64a878393293e423419f833701d20c148e98a32aa1f5ab42e584fb0e721c34208950f2cbe172c2ff9550aa1f13ec208870d0e321ce4b5684cd2a1e3d440469550aa1f172c29b96cb109621942fa833701d6543c2078e23052a414c3bb56cb959a413c51456c187260d14237928d2cd204cab5ec73d28d94bf6b5296a7067a174cae24411882213ec45e919b1112222c2b28e1319960a7c38681668823020427d8855094e1044b5e96cb25fa3cf4462896f06e20e4c1c688b7116a1b0c36096c10cda4e6c32996dd2dcf310c61296e58c322d72b6ed6dd2dc74c545c156ddadba5b8662a8c4716ea40345c956ddadba312c5bc8b97040a00bab6ed015147627a44b48ea9205e5b74a4d96df989253b45b956dd8ffe53d400880b113a22b544e556c1916e1b0436188b50b9640142fa96c12b8a5b6e3b68852adb3172c22784d10aca50b297ecbe909f6020420896bd25f95796a4d8bdea5fb5b2c97e84a717762f845f28b8517be1b6c3c995e4ad97172c42a873f2c1e230c546844f00d64db445a86c30d821fec9f052fd97d2129cb65866d17c22f9497e8bdeadaf0c041c4956110a65b560f58ac4ad97172c42a90050bea413c0718a28ad7b13ec208873d2d7a25bca3496cb29615b3630e8b50ad9721544628daf010222d445b86c10d8625bc2e5870d10a61cf439c91032d8219b49cd86532d9a5b44b6596d397f6))))) (q (q (q (ReplayFast.packedGroup 6 0x744f1803f007a00c44da8a1f1ece2744b118669286e213c1b793a31441588e4e889b500620e8c32f83cd1b7e49bc9d1ca5b13953d9e39e8f66a5a7420404084fb1f464b4c9d1943f9f32118aa1bc77b0792214a9d1c65f079a0c4423152d3a102020427d8fa300ca1c34552965f0cbe0f3418880850d95420604084fb1f463af4760885511861fcc45a4ec19d7a1ce427d873f089e3e644e889cb13be129c00589e3040a352c4f688f313ca35440448087007a00fc032955b0d4e17fcb07806d00d6020450c8ec1112e211c42787d306de28848fd822706e6233c12182d319293af675e806509f6002c04084a7210250dcae193a3287e59247948f990cd217fc50d89e3010e02241e092d310be1de4512880713ce22944449622ac9351fc2ac95c31522487c8fc543f810213ec75e90812b8650fc75e808109f64204ae1865f079a508618891f8a7474e8c04084fb1d7a4204ae1943700ca002c3a385072841570e890865f105d50861ea9421108e213c7948f991436278c01f803d139627441b7820519de2882794c84f0cbe3ca2a10c4a728fe156420693d128421fcc90f877726e209a41f6806ea84351fc32f86a71b220f4c134826f0ee201bc1f6818726e2508494c53a39d7a13ec0408fa327453b068d0941f1d824f8a7d1c30f1f454e8ea1b87471d7a13ec04093a3109e0f2c1e6826902a2570a9d1d43721023af403284fb0016020425393a30fe6487c3ba93710cbe231c66853a38d4e4e8c32f83cd28730c4468f4a91a8fe197c4178aa50d4e4ad41e9826904de01bc0c38a9128724a62548ca1b1522278a95ac311077a021c95a561d8d4e3df432f83cd06224d3450d8a91803a28649698a90a7473e642ff87752746286c4f18a190fa65a826c8c31106120ef450d8a19215a36443bb55c99e9601baa3fc66907821dea417c30f105d50e60da80c6a43f1b0c18881590a9a4a62840d21f00163af427d80651fd209a433281570cc614dc04084a70e8642041e58d632bfa207c152508199ba33dc1f5829f26e21bdc84f908100254dc650d89e313a2277c4e59177040a587290fc4fb1d7a01947f4826919ba020490f83cb061e323450d521f9d7a13ec03286630a6e19940ab8fe904d21c343bb92e10e32337467b83eb016628a275ed43909f601949b891910cd2054490f943700161d1c44786a7094e0f541fb83ef00de131ca3f95c91732317c5bd8c4d1d7a315aae4d177144a279c7aa962917be4444382820516ea1f945bb545398a2318c7328c6ea87350dc00584fb00ca4dc48c8866902a2514c18780810e8e572425383d5287258c65ef963118be58e67328c6aa8734644334815107d6570a9b8d439243e13eca29830f286e0194040955b0cc652f42838e0904ca0f2c1fb829b07d64dc2b18d177144a279c7aa8bdf291623fc38255d598b2526c62355c987960994ae154fd947628d44f48d5120c6510e79b8896a43f50e427d806528a650dc00580810e8e141c90f8e752cae054418794430ff609ac1e594a308260b7c168883903e253f2a51c7fb118e528a90fc4fb061e019404094a7297a211c132932d243d570e03784c718f5564662f8c6b1cca3132a2dd6132a3950deaca9436a43f13ec032830f10a6487ca2d86c1114654cca91545b861e198ca5e945b1ea152f633186650ab20544037545b811e0994a30545380ca13ecabb9191287f3e648fc52d3807a00fc1b8837706ca28827d7c15707a53d1603284fb1fd235fe1fb888e95232a446d54c7f98be31245ca8b7717620814677465d9d0e1f5c6bf40b384ca07da032c4fb0746002c04084a7109a212442885cb0ba657b47d784d3081a1cfc05991212c6e278c01f803d13a200c44da8089010a39fc00e89cb06de490c52d806481673ebc2e584d5001657b4269850b00d610342e984fb0166402444488670cba59a4a5e8f928cbb03cc96940b38b9657b40598faf09aa01b400584d304361cfc0358c7f081a50fc2e98851109213ec04084631e8a21b4a2983cd02ae1972a29c413274f0e5c7c94f45894e172caf68faf09a61cfc05995270ba6118ca80800b09aa01b410d806b01e6142c63f840d287e214442484fb0102219c46a8f4502ae59a41e6866706d20f5435394e510ee3e7e79b8ede9e8b172c32e846f28e102ceaf685cb1f5e134c39f850b09aa01b4035884909f6002c0408f450436172c2e980f310a2212442680b31f3e219c46292d3839a51c27d7cfaf2bd9493e6348b7f285e2ee232ec851109a0f340f7865d28b652ca7d7c5cb2d553c1e3c18f071fa53e7e45b890d0d8242044024ebd840a05b43f2924f1d7923fe9d38b7c8dd328945158a3713fa3c9c7e98f150f0605d4407875b0eba0a1c37488fe96735aa46074a6193fa1d6a417c27107a5002e27d808106062ce400585650bde4e6c93a8faf2af1002e59c85cb0bea038c27d800b2b2236a404095c3089e556c4178d1f0016129c27d8b391b52172cac8928b010217d4ae1955b0d4e113c417912114c203ac84384d100da17fc071830325a61b2c6bc808f0b2a4e147cf81f503d60f2c80383d517be55247328b7d18b252245db4f9f8606214c7368865192a3e7c1724a619eaa50f4a808f3728a6225a417c5cb0bfe17d4071928b06062154360885314c221546d48303224207d441783cb28d254041ea953f1b46) (ReplayFast.packedGroup 6 0x11ecaaed2151169362eb2b906500d6362c26b5527897e1314aa1544b80560284032849509322ce488880812a36512aa8fcf552ab9512e35395c325a3129ca8f95270036512c42b823525a2535aa8fc01b046a12fca25946d0977215c968402b80ca12542e8866902a217fc05084991672020401591a72a3e1b0400a957d0975567e18188528977588c00c84a70e8a142c25d806f2b6a09841ea83cb21160c0ca0d80f3025a3e4aabec4c52b8d55ceabe8be2aa3f019424a80a109322ce488885d10d4e570ca8cc4991d8a512a015c065092a174433481510bfe0284888808100561b0446280152a46547c00d95728057019424a85d10bfe028424c8b3922220204aea9519005553965d5867f174900ae353801b28960c2442b838d0055512e253944b2b3e1cf4a72544b894e510c5248a4713d23aa451b95a12c4654047aa944aac4712fcaa155d580ca125405084991672570e25384c5097a51daab9c219239e12ec3a25549981e30843098b58aa470c0c1f4839307960af423b543f983e50fc606551f8e32130c8e7d3d7239e01baa7ec2e108f51a3642a94fc8143019424a80a12222174400c868ca9fb1b0436188b50ff60052a70cbeb25fa35e4a2dcbeb28b62fa2346c73f0e7250b426b806b0d19524e5e58e65178d028688880a111922222a3fcf9d08f10286888873f0142550aa31c30910ae4c92050c065092a17443348151098201bc24c91111d8a17fca3f8b390032020425385f50142518c5f5547f8d823d1400a546391260e8c39f87390d4e1b2ca2e830324ea39b41e582911d815176a41945ba93a292499140a180de233c9eb82e30142219423b54539fce0282a1fc60f0c262d22a1dc897279f1f945f153af931650ea71ccba51c722d2a888c0652222532a991d687112d4bde5c4820516d54b4e44784c1279d4abeb408daa857f0afc15251d3a4ea0f2a8e7c2612cc1444625e8c7a9d9b0dec5b34ec18b0e165441c4ebd8c22305267bca490dc632567548df6967317442ff8aa52c6e0052269c60d181d019675e806509f60e8c0058081094e3b0459c83d509a6337433186652aee52f467b85170ab23d441e083f7053e583c0478c95081a54042fa8ecd241e211c0f8968b28b6520a64ac70d1d99134e59c8ec11d7a019427d800b01021a9c8c88f990cd217fc0a883bf192a222445e886110ce23247368f690db2347c0f8836707ee01bc089911109a603cc28595a4a223129c2638e3d222244f28e1cc1b18963144a499353187144f661d8f85183944468888c01184e314463484e3255d444679b8897149227a475494931cd641743c091d29c7b314c6318bf9183e30f462e8f371a4b4d4c6fb4c9589f62ce40328ec1232219a41e083bf02a217fc7cc8ebd001602046928c9510aa1b040098f691c7a07c47aa8f452a020f541d184a7227a13540368413118a440c888890ca27b3d54a80885507aa129c3a284c70bea01bc907829b2d160b44888d4830fa6547451d89e91d521c04840d5d52ae63acc5b94f698e1a214a7a2c85511863d8a64ac4fb00ca3af459c8ec1232219a41df808107aa34941e085ff0d4e129c64a8f451eaa514c79b88971492291c4f48a372a3a547a7a2c70d0e3254647664d5fa8d62fac4b58f6917c53256760808109f6002c0328ebd16720f5469291910cd20f041df81510bfe3e6435383a3094e1ce439f960f09a6514c036855f0826086c4678d5f011e165464a84691d9a211c0f890f306ce520ca4e8a3b149221dc44b90d30f125522766cec5225d357e4679523108e43cc8404d25a3223e642538a130112287c69291910d4e3d146af4b399d823af403284fb001602044478b392aee52f418793ae9673129c8c88f990bfe2ce43608ecd061e4bdc0094ecd9426287c692ca331a4a3b32840c0ed0be93b360438805239e2432692c7390e7e230c4e88a0913be24343c484e30fa6378259cd1910cd2054435384a71a4a357c18783cb04ca01bc766950128ee3d54263946329fa21d4a128b39291627946a8945c9d9b01bc39e84cd2a85357e8c88f990d4e284c2318f9914321c347664d25a3221a9c1d184a70e721cfc2698f45061e0f2c0fa8ec5290617d40648d2516ea2e4c62395d5175e08144f682ed06e6357a692cd2517222e745c38b95171644449914d25856a52746928a491f4e2dda692cf55293a292444b90d30fca08145fc8bb1183e138c6924f458e723e6437c8a1314323b364ef89cb1d8a52245104ec19d7a019427d808121023b0466e86630cca3fa47a28cf702ae0f0414f8ecd10aa22dc45d876d1cd93b362ac960f0a6e3b3437b94e09d9b1564b078537010e201c3bb870d08c53b068408ebd09f60204ae18ec107f20fdc444806f117a15647664ec1810213ecae18ec121020f5475e84a7227a487c50e89df1466007450f8f6713a21b6c3c9921b0e0144f604084fb2b86470ca1f91c3010213ecae18065001615642c6865f1e5210349eb85f5256a061c89e8852a387020427d95c31d7a0194005870d0e7a2a94a3f9593256a156432f83d31bea4f5c134913d030e35ea760d0811d7a019427d87390e7e113c33483c10ef21fcc76050819d7a019427d80811f46420444792d319ba3fa4043808904d20f2c6b18807238628a2969d081010213ec7d18ebd00ca0e8c00592d310aa487c50e89df1466)) (q (ReplayFast.packedGroup 6 0x580c2e884930d4219ac2cb815700291d0600580a100561594040874100de05440c58fc3079a214418783110cd6559429c853704de021469246578b2e195c32c93ea9abf34940ab80650109349649480132b091d06005802b0aca4c32018c7190016028401585650e76564c26785d1092619ac0bf815700de00c41fb91b1105a20746c890be89f72dac1138ba48063002c39d959300561594267800b0056159405085d12c15002e050808100161d0442a8a8d09f600c482549cd9c92310a0fdc61517fd00c600580a10056159427d89cd0e82020442a88bb0fa643c44628867151a1a449cd85ef0d26172c33684a70746474c0fd850b0a0e12f469281590cb2055c0e6813500625514a808d5f1cda1be413283cb07aa0da47aa948310fe28ec4f48ea9293642026afd5fd061e0efc1e480872d7d00c60ab8159074649b47fb943729ea5a1491392e3259202c481089d1006226d452d8a209a4b0e8c032912d269a0c24188926f2906274400e89df006226d49d141fb894e113c94a866b286e3d540fd89f12ae513ee3a0800b10aa172c39e84c51ed213ec1878311146641345044741814200ac69287410d221a4c2e5866d094e357c27d8019092a126425e866b02b602347be8f5528de4c9c71491109abf028401585651a4a27343a08691273617bc2e5866d0102129c1d191d31abe1a847aa947727d658240fd8507097a056432c8157148e118c2cb9443061e09948a09479079608cc14d82d09abf4e6c97f826919753496005802b0e821a449cd86930b9602842b2866d01021c3438c873d098a16cc27d92b50d424fac0ac865902ae13bca378d250b2e021c8e78261061e52cc1e5821d07aa2f846af887928ca28eca778be29a4b1a84277859727c6004c964902d27b23cdc00e8a0914261b8c69247418016028401585650e72583c00c873f252a113c348939b0bde1a4c2e5866d0102129c33593cb270a4c2c0ad808d011654cc404955917d64bf46bc96870e814e1602583a31d8a055ca0d9421039a04b48e994392709474eabc83030526474aa1ccbdf17b2520ca4e945d14761abc7178c3ca843233c17193d708f611dc1cb8f9ca797002c39c873f089e172c050866b0056159494a960f273602046498cbb2c6e1fd440f8295002a069483296b4a6e33c745ef4741a99a5a6c6c09624801700ac34880a10aca19b404084a7001654449e58741097a13ecad6939b26e2213c37b912d02b247e29e5d567001602040508a8d10b200ac2b29511273617bc34984fb09a2499c285850702b2055ca0d93cb039a57329e5d4a32b4e56e449453718d224e6c13496030cb2499c20893caa5ff1a449cd92b5109e1bdc896815908c54ad6b0182690cb214dc032912d256a0f3a6c8c2612bfd002eab392ff00561a44a88939b0b96028404084a709f6002c6c893eb02b24dc4187826507960f54b1853eb8cd6019489683112ac936469cd82691b22213c37b912d02b24dc297fd5672a2200ac9cd86930aca020427d93d725fe0f341e5815904ca47e297fd5fd061e0c448e78089010a26128e1d3d704d23e8c10c90ec9b234e6c3bd865900ca44b41e783111b2228cc50e86af143143b617193d7054938f639c873f09ad34a614a877a8d1b2de462a8bb3044e51aa328cb7918ce312c5e68b9716b208141bf802e88234f5c1e7432f948e510a050c0a1005619442b2832f10aa1a346658691117a222c1fb84110032006c24c8d291b17444c7c9468d865e0204050868d0056159433684a71b161a940348185031638f4abe90ec9c7b0284b558d8b8d1a0cbc6c5802b2736020432a8e3d2097571c2084f678c2a30e271ec3a3225a0c0c184806506221d1425e934d144200c44da89cb003a287c4e88a5b13bd362e015939b0102028442a86550ca23da426284fb00ca0c4450e8f6714650cbe34680a1005619543288565010238f466586970d22362ca8d80190036126482584d70a16579c8e182791c16469c1749485000245f44338e6d054a0cbca3852d1a3b22f5a705c8cb1c15470e1fb912d0b4a0c2444580f3207a219cad2504b805638f434896ab014138f634680a100561a9c2b280812096546c71e84d525361a9400d80692bce09d47e192d0a0cb11ec43384749c7b00ac9cd8d8b097a412c34686a70cda129c82990651eaa51bca1e8e3d1e6e05dc888d1c3188d362e01586550102362a832c02b0ca6324c3bc826909f5412e34680a10056194c32886a70aca0204386873d20a6546c3ba904b099e5464968504b8056195404084c52736362e27d8065287244b2346c0a100561594040960f1b16230c3464d8b8056028439c85650e7e135c348939b0bde1a4cb07801b00324a5432a86510d4e0204253951b1b16412c13c906529ba5b5c81e8f3929c14196a2d821900aa0b8c15294cd07aa524a825c6a70cda0e8c7629267225a0c0cb04945d119e4f5c87993ea9b1700ac05087390aca1cfc26b939b252a583c3298081192632ec54c904b103e0a5436581ab08f65ad215fc2c5057d028663d95670056020427d8c7b0caa4e6c032942122590196187826507a500ae03280190ba2125424c9111014200ac33140a1911e222433485ff1cda0efc4c5402b8142019424a8499167244442e880190102129c015944b2cae1b0c832898b00d205e4a938d8b097a4bfcabec855118a) (q (ReplayFast.packedGroup 6 0x3cdc3508215053e46c433088d70a0602240428087139628744f183811b561abc9ec450394ae085414f86610ba2328c281842f085a00526c4d0b3255e2f8a548cd511b1251d403194348d4b0c3c1e982d102ae004a330c3112555196e6d482131995140e10a829f0532295c1e580a10612055ca1b40d58016565428186ef0d4a198406a874d14320c442e9815922522a647be85310cb653c40db93e28e9b17444d346618cc22a647be85310cbe14e450d83110e9a196e32d88eba4ea0f323a6d4f1036e4e8a352c6ef061e448413888eb0a6214dc3bb820f00de201c0a894f1105d198633085d10ba6286a330c9a72252286a06ac5030dde5654005866106061c8c10982112a22269c06a8a991efa14c432992750e9a36c4aa740d58dde269c8948fe920aa02240428087273614c406a86a48cc3140c37795950cc22a647be86530a72196ca7881b725924a64009801d0fb64f2a32dca991efa14e432f865b0ca614c44178a912c39198628186ef2b2a002c9028f070ba2174c82a85370cc23a64138882f246b1ddca7888069d3317442e990550a6e3a62783c00b2b2a140c90286ef134e44a482a8f070a6214dc138820f0eee3fa4037880729e23f0a894c31102b251dc66e866b2bba53c4298853700de4e140084f078016269c0448e99810e201c6c8ca570eed269e29c84a50eea164c7be48eba24209c40fb85370eee0b3440345038a0644d22a1ca252251140eaca86371e6e3c1c28186d911d61a9ca218a49148e292c75489fd1e4e364454d8aeb18ae31946358c5f272600c4477878301461d643ad880d0ade150c245852303ba269a6c8c6a7288629246ce870f06063cdc6d583711be20cec37886f32c7a0dc4423800d1d9a540c06d923491d721341818f3711d6526a544cdeb113123ae38786f30de2213418188eb06e237c493b806d29de28a2475cf37109a217c5118d5111321054a3b94708a073c1caca8f37074618dc6c886a7288629245238a4b1d5228dc4fe8f270a06315c5bd8c6518d6317c01884db0f061b8c32e87590eb62034689856f0a86122c4754503abda565400587230e920844109830310a6002c74c85f10a06056472483350763031c42d81070761140e181800b0a06392433494e124e9140e00581510cbe01bc2b58503094a2a2274cc3030cda19549cd8e491d3e53aa6c8cf0700161c8c108821306065654a578c6518d6317c3c18e991092174c6c84e9998d653bc50d948529de286c181866d1d32196443a84a5147613647548030a95f1d241088213295e54462e885cb0ba62a22a57d4ef295d53f69cd85f8a9df0c0c0ac8e9919b952bea5786650cc6054403794e18a5a155c020803b0a1d52be9cd8c7aa93b30f430b8c1ea93731946358c5f272651dc66e84150cda3f2c44c54938ba25216332866302a214b4037547998c23b4c63354318cda145c3314f07ab2a3cdca1c94310db2211c426884f0de651c40ac947707a644b41e686a7049a09d41ea9443058a29246ce947918ca31ac7838c5ea8f336ac857837106cd51c6a389392a8ef056466e912d079a19ac9cd818b0ab61a92a38c6f30de2213c42386d90102277c01f89cb06de299491a545d849a0f2aa18d5952872002ca1881570e46295c050830f07a550e679b8f6928362f9aa18d431001656543a4943928b731eca25c5cb287b4e6c2f8543994ae3cdc350806d05320a7c107926d17ce506c20883cb02b221441848a1b194650de11b82d1002949b67b483cb10a20c441848237215e0b445158ce71946005491392c924da490a651cca3011150c60058722a84328dc7e9541b882a10ac7ff4f69882a3da4858c899085642c2050ca57014208529f5c39128194f2e3538013002202c4b5089caa70b06cc9c253a3802224a29c2c189018d4d3639d8c88a64f0c2493751fd8fee47f2986c5370fea1dd23aac42d29f9189eabd862714461d54a574627926e217c313838117111d566a888970fca1d5297fc3e110f133de67b8e66a5fb0c0c2e5801702b233740718e990d1e084cabc52f3a25a4e6a94dc90b12b20b6a936cf33142544462998014a10305641e6504d80da4c32825cb71187a3ccc5d54ff78d5e28727b4d56d22ed3a66335855b24ea392677383d1058e09d271ecd7500dd36469c988530e4617441088a1a9abf07bc15f4cc5853e104a53cc9e31442277c50d89cb0a0f0deca1840a1853e0f3a040c6f10de600f2018cc571cd6317a015c5d1002a055c335400b8142020453c8507198a29e42838e0b0142002c0158565006213542e88e3d081a19ac34b8ccb0036006494d8081094e357c985815b011a022c7be82e904f252148be8d79054a07e45ef8f550e0a279469092d12b1d357e050800b0056159401884d709aa17442838a791c16103433586971996142c94d83f702ae3b1444581cd2836219c0998f929a4b315c5bd8c4d1d322e6253cc00b006200ac2b284d50ba202849794031801600c4b118a78857f0afc11a4741a0de2faa32bcb6d183a307c5d38227297500c638c870d001602840158565010200c4283873d02ce43c4ac985d1117a582a283c00b18f500c600596ab0061133e6038b71187a54bc5d5403180621c64386800b014200ac2b280810e82332c34b83f72362235c8e784cf0a02141c25f92b50d42195c25f8f131abd133eac984cf0b66) (ReplayFast.packedGroup 6 0x204c5238a3713fa3c547e987590cda0f546cc8517067216d4ae24813a8b2510a023ca9d176a315c1ae8c650fb60d5c5e78ca714923aa44c38a4b1e4e291c51b8ead18d62ccc5758a9b0e922dec27a822714a24cdc39887350dca308c27380ff01fa460c46f88db05aa26c42cd9269101e204c2aa8046953b2a7431392b4a58f041c01e52b598f64aae6479012a3570c04391833b108e1bc437991aaa4db1c5c3d89270a4bf039419f52058dca1cba7a0c9d306f62de43c18b76991f172c64745738ae615ec5078ea91cd53a2e5e48b65179652945cf4a9d86ae0d7402a8a9c9cff1b7c90282332b392a76b3b8bc90fb62d945c1838110be288c6a8966b16310ec66d68a371c564b1c69343638cda3d021aec3570c4e3a2c37787a706ba31b41b18723042608449b5853100de4abc9c3436398de2f4c3d386ef0c4e2e7417783db0e4631b45bf8b9d070207e454e435d9d161e9c37783570c4e49b4391821304224dac298853900de4abc1ae8a1b0ba60c1c0a780df0762214a1aec62724da3a2c3d386ef0e46084c1ab821126d614c403792af0e7639fc49b82110dde084c3d3936b0a6214e4180835d06e20e0c6aa85d30dde1e9c9b5853100de037c0a783011db6031c1b192aa9aab28a4a0689e086bb1bbc18082130f4e08449b5853100de14e442f8a231aa2497c6aa889b0fa61a9c3bb80f92c8e549404386651db6037c0c580c706ba0ce292fc6ef0f4e4dac29c930d082a497c2e992ab8dde1e9c9b5853100de4c3429c925f01be053c1808edb0b5e031c1ae810b06720ff4b32525f810a28a404383852d0939fe9b585392556216c92f8e7f2b96272c2e98f249cff39fc79289dea55f172c957525fa4be3c9451052af81d653f2955c9c70ba60c1ca26526d86ae4d3493f520583da1b7a8d1c3db05de0eba858c6e723453e2e6538e7b1701339667283249d171cecab1873b269a315c62f8bfd0fca308c6fc8ce71496516444b46278e2a002a2bfd0af1456339c93e8e7b172a2e4c5c08f3316c112461ed8e1c86af03543bf871706ae1ec48d281510c4e15fc1848a5913c612441ea8be722ee289451b887717d129669eb8d908c4f05441819275198612461e8876b092115fe06a8357234a05440b287b30f62189c385877f0afe2a6c5758b3318ae31946368c6b16f61f6c5f38d890cda21d47708c41147a1acc7938a51239115fe0a8877f215e288c6a8857f1b1229645f54d89a7ae12443b5853908220f443308415061e29e252cc1512d221a9c7f4866710a21d8c3b58f87082a53ca2bfc66d0d2642bc5128a3710ea53aa248cf990cd221442e885cb07a209c474543d786ee2eda1abc62701aa1c5c38a870b092215fc1ab856918f6172c1eb85f886af0c0c3e692752af249dc0348297070e19841e580ef06ae172c76d457f8922189c06a87170e2a1c2c52c857f1b122f9a2bfcf8b0f9a01ac2ae85691f3244a42bf4f8b87d20c0c0368069052e1ba433084151f1610bc21685cb047202ccad18ca3002936266c487cd0ad244a463d4d89860601b49c583f1052e0dc41e584152cfa217c6a9875c94b3189c3a4475d9e6e2262248c0d50e2a532c6c4870b0c4e1244184842b28b61ba61f5829707951246350877f2cfa50e479b92050f9a15042ae85692896124433186a70d1a510c5248ea91b3a42bc62b8c5f16f653b45da4491a96a18dc2da88510922315c6328c5f16f62e64a178bb489233cdc85690af1b5628945158a23216228dc4fe8ce7195e21dc32b83d502ea296435d83cb049a124457f8b970dd22e52248c3e109222cac5718c5316ee2ec4481898714ca0bb48d144918eba1d6c24886e30a462c9c69a520580da0fac14e82970cc20f2c2088851061e055c651823724da0b449d151298b9617c27e8c3771b55362631380d50e2a1c2c3bf874917d63cdc6c4944b17ce42cc42f8dab144a28dca13947a9b132faca1c829d052e0a8c1e583090d4259f4a1c8f3717ce0f3c1e58157061e49b2313c0d50e2e1e9c39d87bd0f761f24410882502a236249eb91291b22189cabc8fd11951364618493ec8c4f4f5c0a88d91036e10b431385cb273619a48d480150a79189e3538626a25305448408c7aa16328945158a3719ce21d4ad04d9188ee11ec0e4839c9b1305446c88d8924ea55e47738fd181d610547e84d898d4e3622313c627096d36265f38d8917d542069cd8e229b2305444f18e2318f5278e3498c7a8a0f111422084430022141a494c2270699196e0a884128a0f1054221844524864b2449492270a0e02c2281c6c1267d115630e921281ab002c06a85030dde1c8c32d845513c61d346c88ccb22620fe403785311f3241526c8c6ef053e577495a913093c71bbc40e8d9088ab1154444450393c61bcc28186f114320564aca80d528a2332c1fb91b111ae3c1e51c967c93c7140c06a800b0e46196caca8a572cfa0c24a288ccb053e46c41e5842b11ad140eaca80d50a06213c4f1939302b2514466583f7225a46c4a0d88d693c7140c38786f30de2213caca80d528a2332c1fb91b111ae278c0568df102b2118489649e39e6e278c20a90b093c7213c84094708a07278c06a800b0e46196caca86a10e92295ca288ccb053e083c8d8866111ae140c50d4e99887e10f400949e381aa002c39195950e92278c1078ccb28a1278e391865b14ae)))) (q (q (ReplayFast.packedGroup 6 0x26244cd8425091a13a4489848b07561d8212cce551cd608f430092a9184901664f38a37259d00163f2885f1ec236ac5128a2b1446279c6738d511ba239ac0028e111616018c3f28058800b217c5118d5100c628ac6738e6b144a279c6e88a370fca3d841108227044a36ac18a890905b6172c0028a9300b3068c2bd89fd044e089401b807d121e26244cd8425091a280c4d640058d4e18dc00286d3166d00160d1857b13fa28dc01b8fc9121e253c4cd848d135a2394002805904b23a22246c57b0c0e1234274490980c6068c2bd89e71ba228dc1108227044a1f947218909140a2a4e5818b3706020e149674a05834615ec4fe8221044e089401b8fc900fa47144c489ad084a280e17e83ab22ca122c67f4909806e0c5431b89091616326a484c9fd146e00dc8e289ad000a23961d28e4117d100164d2894f00090b6e42f8a25146e279c3f28c131626153c717855105b515fe0238b730fca035c8dc857f06f60e0c5ef8bad16a60c043d1d497191e1e2e8468567001515fea278daa81af011c7aa880b0afe21cc3c58b2b15c62a4c6248b9516ee47d410283810efe217c0058a2513ce36b438289090aa630342568be3119a035c13d918919962f2c1f7889081af0e043d18a03140a241c06b88e51c660c923c5c57f0f1626467088be092131a44538888f01924a7a3c5c57f1c221f942bf80472c521a9c3c585cb0d221134410878d801617c23c5d1771456339c72a8a231aa2018c3f296291cd6252451289fd13ce42cc7aa863723721e2c5c240059212001429187590ec21e3488a478b96ce200c15b857b012639ec8fa82050f1515fe023857f15de2cdc62c8c4f18c22df48ce8b9b0702217c6d58f611456288c112822719ce35447458e6a8aff011c3a38c7b0afe5272241c99509690b6e42f8a231aa228ac6738dab0e5e22647e48483132212d2125c9071206257c47d82db049618c4010457f9eaa354c2bf83410bae3d5427a86370fca3af43c48ecd13e2291c73588970c022db48fa8b8a9d9b279c51b89fd29164aa46e88e2f1c8234242a8828b02ea41e44c789951346016c03a9050938b1e244f38a371006522c9548e2f1c8215440ba831b138a1a2a75ec7e516462b6c5b98b910702217c6d58a2b1446339c6a88e6b282e3a2e031857b034639ec6fd4e7d8fde39f26a9cb7517265254623457fa15e15fc51289e71aa62dd45c98c471b3308149544d53a15e28ac6738a2513fa28dc8568f550fca36ac7b486a7153a39043c486d307aa1d6c428945c953b2dcc7598bac8f173f24382878b129e269424191150a4633fa369c9fd146e38bca188d088a870e042a1885e86af291c6cc942081ab01b49c5404786ae011c31386d30dde1ebc06a8723082e55c2369c357008e1b4c54e8e8b1c2259f254ec3572ae20d5c02386d31c22035436881511e0d1b4e1ab8bea88e3038c53844178da6354a1abc0470c4e0d5c20b86ef0f5e1c8c2388bcf17ce3af402a44718c4e011c20b87af0dde1c8caca835708e22a7475ec3ff1aa7084c6659130953b1ebc3778a570ef614c4a5686912bd511c63d78471053e332c54e46d3853e1ebc377821122fa14c49b544178da6011c20b8d531d160d5c93f4d5397ce1b4e20b80470da6354c745c301070a0ffc19b87170426332c4474d53882e1b4c18080470c4e354c36887c30e2e1f14957968324e1354eaca86d3008e11c48be8695153b235c44441e18b9607823abcc5d187a456440646d3ab2a0d5c0238749013657aa20bd59506ae105cb0a447191ae46c220bc4172b2a0d5c023862708e21b4438b87c5080e4abc3ab8f371d16217c6a986d28eaf0dc492f90928da73cdc6538fef174911c679b8471111e0ffcb4b8ba11d9a217a238c69519961a448be821323621c8c46b884d109e1bc43799587066e02b41b88471016e0a9413c808f0a7a5a8c3354417ab2a0d5c20b4419979a329c5d944179e6e42bc7458a231aa23e2a1abd595008e035436887c30e2e05441fc91b106ae49dc2d2846111ad0d7628b875886af011c06a86d107f21a5c0a895950f5e3cdc3e1877f06ae315c62f86e306ba0c241e883cd049a10543ad806307532804525435d98ae317c3718b7b18ca2ed47ff94ed082a2f9c4f8841113fa1b4a1abcf3706ae0c2451c83cd216610546cd4357a15a42bc5118d511e6e36ac3ae86a7082a3f5c3324047882e011c1ab835d18da0ea4ab88c2708320e1cad444198dde309c180862724da46ac109821126d614c403792af1d790ea65bf8c6f17a631a462d8c632ad610643ea830117d60e143ab8a371fa63c541ea866d07520ce23abc7d513e21d5ca5d43a98dc627f43ac875b0a2e0ea4ae285b5142d1d5e5068a252cce08fc42f45438762289220ccb9d2a7228dc2a1441786ae011c5e98bb905ea0d746368c6f18d2316c5798aa316762dfc1bd885f0eae289420c8417146e2a743ee890b0b36311254ecc5b044e0dec5e982f510be288c657834b1456339c3ab841708322a8c59d89870e6a58fc61349a78dde14e44d392b7102719ac0bf91a4808f011c1ab8a9d179e008c5cc8813070a2f9a409c047153a0d741ab8bcf00462e6418088130dde189c936874d2356084c108936b143614c403780df06720ff45f3481386ba2a74635804706ae2f3c0118b990602319462f878318ae1b8c3ed8be7070a) (ReplayFast.packedGroup 6 0x3aa46a889dd136208946ed8d1e9a4b065436b49af82a205943bf86db16662bac54d86a72102304462086b10d66392c12580d7147633047548225193511c6005847103c231ea238c005008e31346358471090f18dca2c803198ae317c3f28b33153605dc44b8eab006111c6002847124fe38cc0238747000a11c45bd8c4d173231ecb3686bf0bae31ac62b86db16662a6c27a93d7188226bc5248a4713d228dc6928cb31fca3cd402d8995096a121c48b82eb05da1fac2158bb49c6700145f34d93a746055c6c4d12d2101354e69a8a1b0dea4f9269ac6f7061e427a68fcc9b0b4e065e0cb86d699ff3eac11a4cf1a2423e8c29893d698eb0c44a3b447180164aac23847a38fde139c3974471800a31d206bccb30f3e035a125c79d07ca035e64b8e4a800b011c3a3800518f61afc06b8b7304961dfc3d487ad1fda313c9cd8a0517220e0442f8a25146e38ac5ef8ab1178d092e02380d716e631ec002874704962e4402a8381178e217c5118d5108e226bc5ef4471808e035c5b9824b17220e0442f8a231aa2001463d8055178e1d1c35f86a708e21e8c3e98899082a470c671d39b210511c602380d717bd092e06b804718f6002c647903281af001463d85cb01ae1a443d4878c81af011c3a3800518f61afc405847101ae1eb47f6939b140a01541258bc915622f82125c0470e8e281402a939b0efe1b6c5938ab1049645dc67885e0964f2e0c8fa8b64956305441f68d911b1128169cd86318b96178e07585f481af11c40238747000a31ec06b8b750bc601545c98bc90702217c5118d51135e2f822f1cc3b0016323c3188b5481af011c4058747000a31ec35f84710016092c06b8b710bc601545b293d7135e29246ce90af08560c243f549af912e226c3e984151409178e6478631167d035e0238747000a31ec238800b1526035c42f8381201d035e02a880b0d7e092c27a8a251456288c6d689491aa2035c44b889b0fa610545938a052abe2e0ca6683811456339c11286db0f1628944f38dd1129228dc2f18cb3135e3f9408a89071562240a502c6bf27ae1fac50291c31f46213c18890830eea14e468f4b27971e2f14102838127ae1fac50282eb19c629c2549c00b256926be4d78d3484972d9c27a8a9322ee42ccb148a2514561fc44f38a371292374406b8bdd170a2fa41028fe51e6a16041254ab192be23ec01091729527323c5498bdc88e3011c3a3800518f61afc23894748d7f1eac29885ad098e1a3c2b54471800a31ec35385cb08e21eb49cd90810c0f20042fa44718c0e002c2388a491b3a217c1c092b5201d11c60058047000a31ec238885f06e20e048e886bf256a4cca35fd3d70f461f4c40e881f1132105423b447180161b6c0238747000a31ec27a8637144a28ac51189e7146e339c6e8878b044a2ac45938471112a136c3978eb328f632cc2f186bf163e1abc58b46bf8af6068c03e890f1312266c212848d25ae285435f82fd230511c636d8a2b19ce1e2c51289e71ba2252451b889908e20154a6680d717062f146598fe50d6639f2238c8990fa628ac67382250db61e2c51289e71ba21a9c64784710cda4e6c13d947b19fe2c7c3188af699ff364c51b85e310f233fc3598c9b198215d469ac631168933fe5e283df198247a464d4b278d4e4f5c3d187d311323acc20a87eb06123bec93747a3a7ae1a9c3d18a0521060b8c13491c123c528169eb939b140a470c1718e94956328ac67382250db61e2c51289e71ba228dc0058c7b17d22f745858cb30bc61ac43598c9b19823f945c28c8f152718c45a344719c464adc2388a71269253423d1c6a724ea0c0c50292b72586420c8e08ff70f4528169cd8269140a1de2531c011244d28b62b8872e940b19641e84a03a2fa223a4d7ca251446279c51b85e31aa232cc2ba8ddb2256226a4ccc9af0b4d26467f68e3c930749d418187eb879a0f2c0a887ea929f1bd455849098c462c7a112c2250fe24b52472c5550e011fae134806e8f4709a48e08cbb1465178e51b89e70f3a178c981478b807200dc39940d795fe0e040494005808e3d5406b8005189252343d18b7717c6217c1b8837b07062ec45ab8301191e1e2c8c647a3944a279c2f08c8f16ae18c461e46cd8d064a9a2f0c4a71d72002a2bfc2931e350f96259879d0e01001606b8047000a2dd462394750afe0f944c88c588aff289442f8be106f60e0c5d78b5506021e8cb4443e5951e2b7c593831513ce28dc954854f1c5e390410184a70aa205d41f28a491b3a217c2f083831816323c5aa43e591d2260c44b889b0fd644ac1f2400581ae011c3a386370fca15fc0028a6315f6181c44b8a491d5239ac0bb8b7d1c222d9a0bbc897148e27f451b8a4913d205dc954854f1c8234242a8828b02ea15dc69a90508c0f2db43578b7084b3016442886d2800b1f947aa84f5000a0e0c12c8e11168e474444b88ef149208f44f4870517b2129c3088c8f17ad0b6e3578bdc84b30dec1b88f5505b609645818b37060201644f88e6b0c022c5a16dc3830fca225c4778a49047a27a4954870516ba129c64794ea84b30dec3f28f5509ea18dc30389f1148e39ac031825913ca336468282da8c0f18dc4f38a371ba251ec2a78cb31c5e39042a886cd0bc205d434542db8af6180416d82b319fe28b424584e90a4626944cc42db8af600e40d1807d121e)) (q (ReplayFast.packedGroup 6 0x1e2468492a91ba215441f1875f0fd207fc585932a9303216496046ff93021bfc9f6cf1b18f54f2e6798859011a023c3fc844b117139e69f080151cf139d673a8849089939d645988171ce94ea6888853c8dff1bfc63d5377888e22d237fd11b0b4e1bfc42f933f26ee45da37fc5cb0bae169c31b8a25146e094437f866d2516407a9bbd01f06e2002c2b380e926f61f3a99fd01f191e45da37fcf55299613d48bb90b3144a51546d689e729164cfc72995df0f121bfc7a48b94a67f279ca45802717062c1c4e28bcaa4d72f5c9bb8bdc93032604549c8211525260600288bf1042002c2d39177144a28dc935912929d60944b3794251ca61e245ca8c3d13023032935ca3713c719b42f1c25117d1169e00287f30b4e20844128fed0f56178c4f184311d6a4f5c42587ea93c700149c5926b0d82278cadc843918f64bae2e58fe70be949ae63d85f38d2617ca2f1c5e318f542fe2a6884b1ec5178e2d38fed0bc6054400287f30f5a172c3498ce3195619a4361921f0a7247ec593c4431a6a021a2f1c5a70f521dfc2f19177144a28dc5938e5317d13c0e42c92ea964f2f1c5e486db164d394eaef88768be7172c332814b2b35169e00287f3001631ec2d388c70be6394c21893cb225117ce2d38c7b0b96002c2f185f30be1372600893690162489c4e883db1b9126462e586652a6e17e22f9c005118e4f943f9938b09be1a4c9cd8991240e16ac2f9865311ea58b437a95568be74e2c70288b9082a10e41b093a88b4f31ec85f8f1b0b4e17ca729cce3116609a493545f3800a178c63d90bf1ca64cfc59c86c309be1b04005961909be086459c85cb010e3c0c2f991a09e07102c3f98f032c1a22d299fc6c309be1fcc348940c9ca7001485f93e50fe631ec2f18e53116622e4423885929e24d9c3bb948f0a724cfc42f866d27c542fea658005117e178c2d3840b18f6002c3f993ed0d821b0c26f8219281a2ce4b0c86bf0b96021c85f806f0be703842f950bf84c642faa06c6c30d824e6c32988f52c5a1bd4b0c53ed98f61afc2d385cb001600143f993ed256e19949a4953714e14fb600288bf0bc6169c336917727c7289451b93e2a7b702dc2fb53cba736195413493da8b4f31ec2e585e3000a4f2c9cd8fe9243e2ce465586c30b4d481e90386c10b5d4f96035806d2341481e3f988b31172211c9b3930d240d4e169c293e496731bd429c8b38a7cb332c73a53e3ad362fa29edc777109e0f4a9c2c0690fe6211c9ba82951ced3c0e3f991c100da211c4248f03261a1ddcb0f8be90a724cfc9c295b0a79700143f991c104d232ec3bb87790a6e4e4c20a8443088211149d4c01114f14e4e4238f291519178e63d85cb27263fb434985e2a55f01a49574a05940a01ba9c9cc7b0016323c80f535d90960ce28d0d1a126ba01ba9c5c43b270b1b0c45c494f8ba2253a9b2d425189d4cfe42488af10b24cfc332535f888a53dc00a801114614d76423853126c94d3645493a90cd54cfe9a483c708954cf6073920ca667339c79387df25aa0aac40752d79352148a961c6910b96223444483f522fa159c2ae92abab8a29c2953d0c909d126a64d4895ea53f32b434b926f99922232934d2f50b6216243ba513b8d2a4f4444550c1a18244ea91fc159011147a67548e54a3a314c49e84623995a223a023c623181d001602380050e85470e2d8850ea37b4d7c92a51b19556338a8c4d37b2735420e2e5928b01d2323c841939aa30713dc61f517384e207da8b2d23f1875060e0c081830671456660784f71825424e61084f7184902a605480d8820320e40808778800b001489a5083a6f6002a816c7ab049502ce18780b29fff075c9954ff79fda137a7f7c30f07a13f5e0db91bc9f930bb436d820506e63ccc2ef89f09f570b1c1e64f8b85de285240fc81f05c20b8c9d1806f0a52165a742c6631d0a199a7b4c26107953c6e3488e21259622246e68f4f02fa3c1ea098a709d9b34144f2435d9a0a0d7275ec01520593ae67f687f721493a569eb842d08f5177e4f38dad0bbe26b26eccdd922513a2e751831110a53a2648b85b7184539f61fb82692c06213c1e84e538f52002c2e586911c46198c44792b7111229c4298881d10024d241fb95369c872f041778b8a9c7b2f141778b8e94ef2fbc3578bf282ef29dc5878bf90fca225c0bb95809aa734d42e58d5314361eb47f685392736453a719c3090856347e9eb87ea956307fc12d44fd89fa4b5a4d8c803192e160226fc6f7261a137c00949af80361bd49ed45a7945247ec26fc7f72a95121e2da866488e31bd429c8aaa849714c489041bb862251dc99e801080634d740374005808e001462b8c4d16f611c43bf882100621ea43e087bf18be332c3f281bb112e29244f48ec9173245f444641bb800a59b2018c005008e313431b8c6b037659b401841bb800a121c5e78c6b008e11c441288210efe2dec6268c5716662a6c3a384f510161eb47f681652cda2f9c620805509be06ec1258a051821092e36d8e4b0cfe092c06b8a35147e33046a889dd13621b5c6ed85a689bf2f3c1fe8e5308fe11ec5da8371082a137c82d4487800a31ac0238c4d090e0014238880b0f5a3fb43d589af273628145588be6935f011c3a38c57189a2dec63589af02ca1dfc36d8b3315d62a6c27a8c111882392c33f824b01ae28ec51a8a3f1982) (q (ReplayFast.packedGroup 6 0x1422d8279296a482431381750e923d0413c94ea9e831bbc7a0427984f231ea2f0c84f0e1e0cda280c6ef0a0109e6002817508b64824313827911b222e445987e9108e19b471c960114763674975427984f24824002817508b6189c64485e11176211c9198a25146e172c3138f412582480a833c6e320cd4b06336936527353d062e592031c731a4c9cd91a5233e0a4c3bb45e18b961fa421d84390d261a3c2f08e7884f34824002817508b6189c04689910cda1a4c9cd8279117222cc20a85e1108e3d0451d8ead1d5238e430b958e9e8321d43bf8f4113a64cac3914279800a4824313808d13224e6c349866d02ea116c46c92c1011e09e445d8847267e4d9643a877f0e46084cabf533f8a6e2aaa13cc41508ca11742f088750efe3d044e982792657084cae78f59288a2f222f0d1a50bc1116e42c845b117509e68cf872304f20a92979cb9b191e2d72975c85f2a060dc4841948ea58328ec6ce9232a53314dc572440f998e0a54207529390ea1e4c5f249a993520b628dac011002646d44e8526ba97259045d9523390be4ad48078377280d487e21c843b25c548263a18175ab2a05d2903c8bf1e3546c63fd843911714686222808518eb174c63a50bf8f7a1f240a89080a1671bbc98642738dde1fcc3d393e5240e1ddcaa596631aea528c1394fff834a05e49f04d5387aa354c23d969f08ed169e37185a69ec7156c3354e61977e13ec8538ba49c73107c5b6837b174d357e60584fb1c71354e05883db26d126d618093968fd3388c53881af2a6d09e637982788bc31bbca7885018eee03e43914175800a14043f48175000a17847ab89b5118e14046a984431ec6212c63d8af11092357c37487cf1ba3159c2f84d5f800a14042f081751eae110c4da88c71ec6212c63d8af110921e326a9cd5310423fb40a890be9aa709bc3fd844323fa4e4c3bc4a699eae1fec2218d53243e27161888af08bc305d46358501189a315c00289b5118e10c42f0402793ce28dc4fe8026903f0834a3047478a6e46c2280c501000a22fc9f645f3917e1fcc3d49385116514062808c7a8bc32a3442485f28a0305d45e78005136a315c6268c6b118e308c2e585010be63d5c3fd828b176a0bd445a884b0db61d1c62f87890bc225c44f88b7b044e2bb43998b99103e0f54afc481f98ae089c62f8c6b189a1b6cac88e41094e28ec647891716b60de457445e182ea31343c480051eae315c36d89e7146e1784720887507aa19b46e84747800a231c3fd88b5108e0b8447a92eb1fda587c8d045f38db622e44e287f314d227c2280c17518d631344da8005087610e49d188c71eae17cc2818847153a317c3c48437176a2f3c62b86db0e8e2dec1138aed1732207c26c85010e66357c4f8481fa7461d1c2d58005118e140c4238a9d10961fe47ab85cb0b2e207c888852910721f3c67e82a128c2527c0444aed85ea0f6c9494a9d9fda4c32534cfff18bd271645c8a8d0fa621643988bb5044e2dea4dac17517cd1d7e4b18a4110f105d663d817528a91bfe184875e8b4f288c6578a2b19ce28941bd822705ea2bb2145c85914d105d600286ff118e39840ba8a2510be271485688591c0a0c2428186c30ebd05d637f80051cc22a744638f1b0b4e3d544f385e1223628dc4f3800508620e8c2e588c70f124aa42a78e2f1c82281c336855102ea0f541458fff0d821b0c6e89299002a004c91389b5040a488a7ffc6d30fa622e2730c0050dfe3984512885f203e0dc484188c7215e21647028a690a061b0c3fd95b89cc3001437f88c71e36446c00286ff118e169c7aa89e70bc228dc54e8e2f1c82357c33683d50d821b0cadc8dd1800a231c21c82e125d611dc23d9087024e29c26afca371c5e19b42e586d30fa64e2c4c84a9d8b4e5272549c38115a91bfe37f8c7a8ebf110442c923327191bfe37f875f138b172c80f92b5251603a4005856727360a84abc482d802600544e8475f8ebe31ea3f4d3c119961f041fb8e768ebf00143f486c30d82532c8bb8a23195e28ac6738a2509ea1d7c78d85d70dfe169c31b882d189e4b8c6e888591ec520b62d394cb0bae13d4a4e863717be45dc4e28a248fd345dc5158ce7000a1d7c78d85cb0dfe0e8c2d38f551ffe1f4c3fc8507151a21645f187e9153a311a3afc6ff152620b46af8c7a804f38bc2a78e410f124aa4013855107aa05d414583cb193209344d1875b24121d7a6afc303000a22a4410800b0b9617c4578c65525e520b663d80051526228c45488bf1042002c41686ff0b4e3d5431b85d7267e28945158a2313ce28dc6738caf299613d4859949d1abe2bc46e8d49d21664cac4e2c9e71eaa2f849548dd1201e27141028afa9abf515488d83090d861b0472092a91c5e0f540fc866d079a422c32f81510ad601bc6af82611cc12a4e54980050dfe20744c088bf0b4e2f8c7ff940d26ca00142d386ff117e20747ff8be322ee289451b926b17d13ffe4c08be322ee288c6578a2b19ce289485983a31eaa172c3f48af1988e2dcc60d8b91175a0bb457847e9a81a45dc5118caf1456339c51290b3265619b4331851722ee28944fe8a3713ce3d54a458be11c821e2495486d32582009c2a881750ebe0a2c3f48aff1ffd50368bb8a23195e28ac6738a2521662f7c51b8e2f265731645cd8c25176e2df41768af4a583200c5f0854f1c82) (ReplayFast.packedGroup 6 0x14dca1b95251e4a021aa1bc8070a0150d66038615180539fe377862710ae0e241808edb24da174c2e887231cfe084401e8d2ca6330a6414d833c924f249c43a5251a4a22f4a228c30110ae39fc6969027036653c4228526ba63243ba90fc855118a43c445987fd243d01165bc8bb324d60112a18c855118a43c4459843908761ff4416c01110594c6698c90e8a84318345e2531b90aa231487888b3087210ec3fe9368a63305dc98c823f22a2508472b931aa84f245c17a94258c1a2eaa98dd4e72635508611f931922a2505ca0dcbd917ae18345ee5417918a381298cc1771de14946a338bcc9f973f2c7344ef1a1f20d36849915909ee511a0bbc23f0e7e1ce402581771c060d345e48b7518b63bc42e5947500aa4b645d783e72c66106c17a8b5514920de475691d49de308fc1a6873f17ee302c3078c1c869b05dc11f8e030e7e012c39c834d18022f4c98c85cb184e138cab88c2716fe4b645dc83e71de20bd41138b5f13f20de407d9250a63308fc0bb8e03069a1cfc25b434d82ee08fc7019319069a172c39c873f2bea012c02a92d907ce5aea9b9d6b917a90f9e074839507cd0d3611f81772632380c39c88cf069a2f1c61c8c1b00aa4dcc257c61916a50d3611f88cf0e7e05dc98c85cb1c061ce42578b6917e62ef45f7805525b24dcc5d18b490836089c07d837912863abc1a644af895e5adaa06c615178912be11f88cf02ee4c642e58e030e72015496c9373095e4feeb638c18895f12bc9f6c61d167d12be36d861d09c62d442578b42a6e7172c87980e9251653749cd52d990ae09da01fc1e5007d3f063078bbc904318345f744af92863aac72342778712413c18096d710a6003437a963c82ef08fc0bb88cf17c208fc0bb88cf17d205dc410800b047e233c9b987392632172c2f8866d17d6094451a8d5117c61f94b124177847e1cfc89e823f0e7e273498c9373047e1ce47aa873f25b205dc631906b184e31145e98c012ae212bc1c48ac904ee2faa257c4e316762bcc5518b7f17723bc49f682f513e2339c25784a91226279c51b85c30aea00a213bc39310ae444c180805913e209dc10e8d2d1f82409a53bc25913e105de11f873f0e724dcc96c863702ee29dc60f8615187929de31b823f0e7e1ce49b992d91eaa05dc3f293fb2c4a292464a8bd882ef29dc0bb53fb8fca08fc39c937325b23d54a0687e500aa0e4c12c93fb13e23c7432b540d978237dc6738a4b2cd54fee42b87e5060209644f88a471caa018c10e8415204d4b666288bc725b236d402a53ed8f12153c6f089e50fca3484778510ba2162efa9f2cc270fca307a9cbcbf90fca3002869d0d318a14dce11f87390e7e230c42a90f10a0622cc3e987fb102e002c98c85cb0fd219b434786931cf2112421d81af0cd6145c5f09397184a4dcc32b53979eaa2fa49048a3b04a148267549208a6e727c44fe8be31a122f7a98cc23f25831cfcaa152099bee2f52226c5cb0d2211328f5d40927153d061b98b9884f347ac723423f82ea09e47a093192412189c9609409047d345633193730cd508fe5bd8c6518be315c5e78c2318f62644347939b17ce08fc64782131a2a2d6c5da80fb06f2089ca7682f5167908fe6328c5f18d61e0c3ea8bcf0dc64fd45cc8a3b05de0f6c4b48ea91f1e1cc411d823f06414b0613c8b7b02ea3d0498c92090c4e001462f8c57179e319461192c108b62ed411394ed05ea27c44fc8a3712ee4fd46478b5b272703ec995c37906954b066328c6b0f061b8c6088c6b1882116c960531984f2482498c80049e83482413c80051e824c66a438be69e8357b413c92090c4e001498c92b71956199433185311e821ffc9d1815502964caa7a0c1750e9248243138f4118f54c6698c82792412189c0029393179e31ac3fe87ff274610ec5bd8c7b0cda4e6c8cf81f9053e0a641098b99005e0dc41bf8475038e2d6a9c9d2090c4e1bbc71c8c7aa657286c037820f233d4c6613c8be6a5d74adcb0d8664a5832ed417a90d4a46710e421d93a2a1ab19fc98c4f318f8a083c3914279abda09e2784c58f0a7909e67848c8d2bda09e2472cc1b18424ef493c427991ca09e40028f092a6a11344608f30a03f0234ab44ffb90b2111c45d4a05811a0064299815b0cd5239613c800511ca57b45028f090cc61d8c0058f31a25259e2784cf0904f1239646090f68aa315444724d53a1aa2e42502c27918f6172c34886652b364adc331814b0a6232b49a442b985de28dc4bd957f057237b2456c5930b1e129404448a18ffa3fea13cc27918f5150e05e8f310cd6156c332427984f205d42a188ad100a0b3404592e50e92482431389910d1e16c4450853d0de2126c88d85cb258228ec6ce923310be407c1b885f70a1e047c1b248ad84f24824046858f18f6228631385cb0cd654dc2fb45438a8631ea409d2b7209a204a2a1d11b000a482431386ef04f21ff43ff932b02ea150c9c98859114222b49198a25146e4bac39180f90ef614c49dd8d53042628126a9c5cb1aa619b49014d53ad36354c43c53938ffa1ffc2a193850b961bbc42993fb2466289451b92eb0e4607a404280b90bed4e162e588130f66467c913c2931975150e377899126d200449cd9227233e150c10980b0a6cb594c5c5532b82ea1d22975c77f234a1d8c43a814b0cda199a409c539256e204c4d7427982ea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1054972866d0b1e19ac09b875f17822e7c5de84e323551d7e1ed875f1bd90ae64f785cb047e2f346108bfb17ca317446282b893df2e5c5c78b87297e27bc5ca51c3847e011425b91b701aa189c47385cb10aa1bbc42985cb0be217dc9cd80b9233e083c18947e98b96215446290f111661fa421c843b0ffa1a4c00995d2a36f08fc022873d139a08fc022862711ce05dc25b94170e7a215406a87a51f83172c2f8866d2d3628ec6fccea92ae50ae642a90f1116610543e982b913e237e23d2c5cb0dde4e143d2885299af0dcc1bf8b4292834f6400995e091cf08fcb558044896f08fc022873d0c4e03540bb84b70b9651b4b7695710dde4e1442b965b10a512de06a823f008a1cf4a4c95e911ce3f0439e8023096d239e3078b86808b08fc02285cb01aa05dca6c88e717a2319c6278b7d173623fc36d82ef12822edc5f48373243e45b463089f129d92506a0b8be891cf05dc06a823f2386536442a88e717be2314a188e1712de43c445987c725ca012400593de91cf05dc06a823f008a536466b879311ce5b8c4a08b851ca628ec4f48ec916cd25069148f590db608fc42a88c512de3cf487888b306e210548db87d30cda25041ed8f5310fa2d8c59f8a3b1d5a2bf24a0cf5916c22e04b748ce923a9239e11f817701aa01148e194d919ae505c5dd823f282e0d043c986db1ca62f6451d8a3d13d23aa49998d731b1a1e2c5c282ef1d9207fc48b85c10b86239c4a0822f0bfa1cca66bc6db0b962f346108b79172e08141778be5118a505c4b78f3d21e22ecc5ac8371082a335a904c6151885470e0bb8744a36f544cacd51ab918a25bc98d90f1168a2f2c20a80fb06ea4e027b3c615170d118e7b38c1a808b03548db8f5908c605dc11f804518ce313c6098b7d184a2e6c2db91ab243e2fa28d5c93118c1011611f8f59008a312c6048b73175a306c2db9217189250c45ef4045847e5b8c7ac8855008a1e4c8e191ab11661f4c90451ab918a46aa904c7930db64824914cb8b16da2bb45d352098b6e26b44f8873121aa4eca8e1cbbf17122dac5768ba4808b1b6c42a8bcd17ca01144628e82a36f118c11f80d502ee505c87790f917ae2f945dd91ab8f26394c51d8bd91e4b1b6c2db89170c1a38f2777c373201939feb3b8c689593319c3ed8c6e8e1715a43e846c98f262bb22ecc2bf0bb20dba231c0d502ee536206ace7f0b96118c31385f101aa118c313870b1cfe08fc0bb939b0426467c3648867072621ea364ce7f2736118c313823f0426467c347873d01aa172c42a86c9255e1c2c0bb8eef1e7a038c64286f1140a1c8c278877f1a86145c5f28be30dc6419c3ea89ff1d52482432b40d5847e39fc2318627255e1cf42e58177134e03541c993ef2ddd035623186271cfe172c564884710960352564c4631cfe189c2e585f1047e39fc2e584630d9205dc31392af0e7a269c3858ac9204e5b74347939b04263bbc071886d11aa423464285e1140a1c8c278877f1a86145c792906713fe27f47548a0d2b1e50cc7b696c49e4b318c5fc8c1f142230f2364c6f30d913bbe109940326f61c8a4d3c627234a269c7924c85810a02240438e7890f721548db44638e1639fc2e585d7047e05dc31b874509ea118c42a8eef0f8e002c9578c8f0be217dc024866d0d1e038c72b887b07aa46ac8118c85236f43c4459901f25c946ae50285b10a1e4ac424d88530cd604ac78c9409117521eea808f5517d221ec51d8a3d1d523c9c500958f17c62f945ef8e291da6419c3ea910d090a15dc83c8d110a453bbe42a85cb209e3bbc253800b098e12f4285877f0fa20a8c15083e71da228cc4e889cb13c2271c51086db0e020de407d82f5044e48a44f24eef90aa172c8278c8f0be217dc024866d0d1e038c8118361129e22ec26c87d3236e2fa45ef8dc51dde4a4a811c0410112470a231ce7f047e05dc38585cb065a1f1c00592af191e17c4347939b20460e4c84684631096218419b829908ee11fc0d481caa0472fac5ef8f3717d213dc96e44639cfe08fc2e581770e8a0cb43e3800b0bee038c2f8868f191e012495795011eaa1c2c43688d5211a40ec2318a050b62143c26c849b0cd63e74095906505a62b2481390230e5d409e79b87d518c52b26a32868c865b05dc3a285cb047e0cb400584c7097a1f4415182a11da2118c182904f10ca49c2196c177047e1d142e58c8f0be217dc024868f2736038c196884710962194564833724e20a54934874d0ef6143c29b84f295930a84106874d08c50cb62e585f701c617c49cd904f08c61bd482483610a721d34195832d0cd60a744368f9d08ea2352385ce7f0b9608fc1c483011592189c38580d581aa50f2385c70f0e1646aa564c301047e0e2442b8e7f0b9605dc5648853289a1f1c751800b255e516437c81f103d634b48139561089203a408654598602215c4298a0509464fcc68a8d7895930c041c488570b9651343e3800b191e17c42fb8db515921a3c46a94d3001a04341808857011610d411a9026a89b172c96c5437981a50dc5f6543980265502a1bcc072982300a96ecc5d16f22ecca7c8418a4d70c1496e4e7fa87249aa4d3c23f1cfe1bbc39e804b0c4e21244258865134e0354936872304224dac29b8531286e01bc04580870306037c0a7928d288b04440635439ad5608fa792c6ef0e461d34109821126d6) (ReplayFast.packedGroup 6 0x2ac2288357284201142f9941b015611441ab875f008a17cca0d80ab072611441ab8925288e3e4c08a85b718e61f6c9498a49148e3aa451b848f0c1a2a1c56b8b1f17560bd450b8917187a1b6437286e70b362ab44248813092228743448687014632e22cdcbf309c64ecc39a43578726121c60a8c0b181e1f6c6018c070d5e225ca1a8bed148e27f451b8acb162629ec5df89410b36215c5928ceb1aaa3034a5b87830eb6095c1ab8e4d8b8639326aac6ef1db531ce1089272869f1cac1a74941977e302c53d8b131596301c5d28c0f12861f6c5248a471d5a3aa451b859b16d613ec75984db266e1b947904925808a506c0558393090e4542248c84b10f221d41ea877f26ba0cdc38e80db042608442648d5488a3506c22880aa890f215463940aba83601140558857071a21ba079ce47167d02ae87790e9128249a40558c1d038230845d38b8b184e1f6c24840aba5a22504934863722a202ac2db860d150e2c7c5d58c3f171e1f6c20d8899148e25ec51b8a4907b638743448687242102ae31b8a7b1626301c5c48ba5181e442c1ed89430fb603cc5248a470cda1a1451b897b1c56166c7bf8925129a04dc24380aaa5a31d7c60552939cce329c5d55269a8360114586c85516192506a0d804512822be4a8b522992e22bf24a0c8cf10aa43c48d8886b0a0610ec1cb80151281487e1ca8870a42309147158c99124a25340554cb58dde1e9c38e871f2b2632d28eac6ef0f4e1c7438f9593042608449b551cd81b60ce28e1d63701f21dea8dbc395155946ae378871ca307215489b411b90ae21ba055cead05ea3dfc48b83af0156046c1169336a2b3215c1c4886a881b1034286849b0b1613ca89bc04510d124ce1ba8b468be701142f98855161a24ca68dcc091712303c8068b6a92672fa4499952b226d24ce49991371a360dc4b708bc89a372f745ef8bd70db6346c1c78be51eb21e4c86a8bd89e4b2f643098b469a371b6c33f8d1b172e2e0c5c590151e4a28ea68dc67f0c4a2d141778d1aa26f01142f990f790aa21ba499c5f3008a3c422f9c5f31266429e6218c391876460c6224933926641bea6a8c0a926724cc2f98ef19de245426b6d159181117ce6b685f317b93dae14f806e9adb17cc9684ceb8602174c2e89211007e3daa2f9c45119d60dc41c683970be6310c61c8bc5188a2e3c5b88bab27662b5420d8d6d214d33ae4678cea88a3233c2284f47816e05ec0774e7590ae378a68dd69b1476245c2db8bd899f730e46038c45171e2dc461e8fc9175521ee2b4887a99d70114438487b8ac220f2333d441183117cea4c80552a29114602282b9872621c211fc3fd03124d72079cc13177e305470e8ba4808b011407985cb0d2217d471185f102f6002c656955081e708fcb558045047e0ae407985f3117a114443d90f11d220b3c22581af19d622f474888890ec6199a675c23f008a0ae445e885510da0dc47a380f30be61144748874521e2407c43d87d30d2a0d842d884f319d6143c0218b8517c22f7c5d08b670db6089c102824719f63aca228c5f30572011411f8e91117a03cc3a290f110aa11248898d030092346c972858f0b12114434a8e17025619ac2e88ceb0a1d385e7658f089a3743c422482cf0ffa47ea2f9c0f30e8a0ae4022823f117a43c474888551c2e473487b92e50b1e1624228886d072e01242878e130ba22812079cf47008a08fc15c8e91117a43c416788550e7e17cc708881719e6012c73a8e770d2a1a5c1ea8d1b08964c440d481af1e1203ccade886c9e1300642e98f090cd5346e7aa934108924fcca6f8e79260a4da40088a3110a2003417789d11412272c1b88d1a9e8f011411f82b9117a09648de8e9121e24b942c7845120de21541a288e710f60e247a34451917a43c44448f7b08a141be34a8ccb22fa0a8444542b9847e5aac15c44b19016382c46590f70efe3d5479b84b09f832fcc3078c1885730ae4742d4991bdb0154a108bc08f4b50a44cb42b985720352228d4e31d090ae611f804504b20ae43d2845111cf096470588cb072647341ff894b149e332c1a282a126f6239c19b49a79e6e4b723d2c23f008a1e94a0d47e9981a307c3068c3c8f4b0c041c48e0b1196252c2b492710542332a15cc23f008a09648de935b10ce0ae4228cbbb08a22f7225bc60d174911465f58bdf17b22e845b391ef20de1abca3e42b9a6b646f412c830125b221342e985d108a226cc3da8cad110649c419c81e501ca484212cc8c92302332c3944045847e05dc0228bc918aa316415c8259134e189c39e8c1d096e2e4c1ed87a518a63f047e988c5282e25bc51d90f1175e2d54756841515f91e9642a85cb0dde214c3d287e917c11e9642a94170f49269e12c823f008a31640bb8c55179237b425bc045047e0964196ce5717c109660228bc918b60cb412c823f008a30ec89b817718b2316c62a84b718a63cdc3c18a11183912de12c862705724abc0bb89a684b3011462d8bc918760964196c023172509660228c59188e05dc62a8c5b047e0ae41968c531e6e2f841c98259148e12da6f6cc4717262dd45f0900d282e0dcc5d748e7817203ba3afc60d187512de7348c1c8573011406acc0b29aa30ea022c23f008a1cf44e680d5236e3d6411f80450c4e239c0bb873d096e470c4f782b91f8208fc2e58855118a47ac87888b31322)) (q (ReplayFast.packedGroup 6 0x4f6436088a10a6e1ff445987b326994a9e2a68a9523aa4f6279fd2a72a8534f669e8015260a490c9938f3ea84f21547a288c30a0646b48fd86c3116d4d36686877d2a764d32a07c54d152a47548fd540ba25a09d29dcc85706120d9a902c4e52409122627284890e5d4e9639c82b8a6bf1b0c22288b6a5df0bb45d552bb85da245a953cb351f25434642a8f451186140c868937b0d8643c2919cea313d544ee89d8888964f11148ea454d964e0c440ac854ca3ab055c41791a181161b0c8c391a0a35b110c22291faa30f14e40154b278ffe09bc59386f521bb14e43be504d8d822a5429b87fd1a1a54eca9e866b209a1c2c1e38778a1a3110c9af50c185da46b27f9c85706124bbc1b74ef1846a0dba70ec89b112e10543e98d349adb1bd495d4a99a7724dea307c73d10e117268498c1a8b37503c5db45019ada3052258d40b17bd017602e8c7a89230bd48684357918e0d5c2818f5724664e921abc8c7116e140c91942b98dde172202ec05d01a902ae3c186eb124d0176a0d84b10572430487784b128360ae4871805d1cae02ac82990c12a361b8c36c86a71de20d5c6138c210382307c3ed8ee10efe2a647be850119261ddc29880f902cd0d5e1ab80ab20a60e4c3068c3d0c1e2fcc39e8f931fe646dc846884b066e084c9f5405d8962506c15c90e300ba233c36d8393287a437202ece570db60e4c36c80ab296e30243d384170e721c7436591d5099206dc846805c869b30fc26792e71d790ae606a90e321d2239c72b82b9069a43bc18080ab20a6239ca8d83930d4e166c2488c27183230840e090930fb6306c44b8a47146e392c43c8f150efe0f5460f83370dde4a9a248ce1d2a861cf42484e1d8b36239c30690a68b37239c60a83571ad90d36473834d21dd0f769c08c12869b395c05582b920a6239ca8d86a7069a2c5c6138a7f159e300c61081c1174e424c3ed8e1d1dc20bd482d8c1b07ba0f7c3bf87990f06292464c8c1f122e461c28081d30016166a1a6ce5701560ae447386a7069a0d5c2db9151288e1f6c44b942714910d5e1ab873d1f290d368539151069a35b45d685b705ea433c4a1543d8e7221c215cd2c1119e0ae2a1ad3cb1f25239e707935b11cd50c67548656a85327c4723532585d64c947ac54218db62f7aa08cb6729da2e82a01c60d17ad50060fd8c42a75b215422393aca7df0b3445a44b1896231ea9b2c14f031916ee2dd88689203012494345bb850621c2258c901096203542dd90e8a54f03e43bb45bb9cf61b0436185bb28354306707935b1ea916f660f92e727b116ee42a88c50b761b8c36d85bd087222d43ff8f55187a18848e58bf88b7b004400a8ebd0026274431091cb141116eea5b92e726f515c63068ebc8963035448086a7062a506c9ef93ef28022f046138a7f159e300c60c8c210fb6225c8608a49148e292c2de85bb13d23aa451b8f2726ca30947078e0b18361dfc2588dc11b8e20340ea8571254d5006a00942127de39eaa00d3ef062a52629f7c96f1f254b9e21c92e6a7bf3e4caa193cb872e007a9dccebd0c1a4f629d8c85508724eb29bdc011002a4dea9d6c8c3274b1fec45a5391966a550a9c6c8bd222528260088015002628229c2c60d16e14e063068c42a6f7004c51853798faa30329b6c29b1071158e2b185b0a6d3004c18594df2c96214a480c0ab18f51e5e3cb82071a311fb63f68900a00b172c8025359912653ca99ec1552679058600b81609bb31a446ec5291836e4a42443c88720114d3e39d9358a4f70ff493d4e7d8f6e39f290fc6f5243d409e4059026a23b504488e4c9f869203fc07e8c9e8053281c01451c990224722802d0050be109ce20b8272837705640dd5341a06e584a1adc84706b5408e01d9022a67b2284b284161a762058298dd28b27594b7642c938ca537025c94d4e4986063922968c4732d39450600a9140a523022ca004887910e4a42949c06d272149ee0349378a2130c0c88451b5802a46d271cc6ef1c7149ce45f93caa4d310b4a914ca3aa76328a876c06d21d9474e03691d2a4bb17bcaa84fb9836e3ee290fc84d2bb5484618794b29e1f0bbc787514ba23a452a8f6c69326793ae60348eb8964f1ffc59351b185de4e921b0c361256d07162e781c49dfb173c77e51458b964db2859c46723d941fe37b907ea0a3231c8d84f318de63cc280cc315291d3dfe18293b89e43023c9a74edb8a8a414276cc5ef24f53a1624a8ed899f70a8c92e4ceba35a3c12592c7af237d269e3ee8c9a924b1abc7d344178f4e42ca206c0a704b509668d6969a8157550c492825924d202ac02289a7237a105c7c98395081a21bc66588851102211c425935d066e036c149820d19761ddc0439018934f49a474244178dde1ebc20b871e881b21bc424866325ea10324a0c55d0f95249605589251196506a492c045228a096493480451f26487ca98481398d2269c62a4259a4d202ac12c8e848be733ec61d45af907a3fe42d7448f97162e3c228c6191681046e5dd8e5314763ab41a48ba0815743bc02285f3283602ac1c9848708a231cc2478c1d03823084613859b02362e9a2cdc7db159e2c5c53f8bc11c3a329c1ee83df1492291c7548a371e2a21d460f877f0f321bbc38f890316da084c75984db135e1b9451980a311c5123e022941b0156123c248c3930235123e02285f32836) (ReplayFast.packedGroup 6 0x21544628431260a22dc2f9935f116a308436081c1184a4b842de86bb1e2a2e9c51d8ea9254d00c61a68c19183a300ca0d805d0062306c1258e11184a035c5c58303200e0fa41c983390376307c2bf878907a201fc7a393cb17dd06ee80381bb28b628cc2bf82170f5a32ea06bc34d1832309ca0d824b1c2230944058c1d0062306c36d8c03159e0f745d382ed16da081406b8373044e177c4a289f1148e090c96a82251fbe1fbc94d424b869a00c460d8c27183a300ca0d805d2126232c9ad8e0b11ce2c8460f8b8b19960a74a0a8ba71f922db2018c34d283601747078425200e0fa41c982110426092c39c8ef9119e3c7c9348847006239249a681590f7628cc261871c8063084c1088417274a1e9c9ec8cb100620212125c34d28360174212839306060fa419c9007042608446138e0f184a300c0e08c1d18421f6c1258c1f2902392478a8f4714762cd4a18424b96da309c9a2824b174e260c82a8415169a0de47764425869a3064a0d8e0f184a300c0e0805d171610944058ef9091a1a2235eceb1113105be0b788788d1330745d38b6d044e0dcc60f86e327ca0bb46138acf162e195c47789f113f21acc3588a37135a23cc4bb8e4b1fca0d1c3c787911c8a108494d8242891b1ce437784170f4e47f438f8cb527b2295ca2c842f02ae1042212cc19184e383c6128c1d159e2c5c53f83a318421a2460f86e30f064a5c78a8a3b147a28d47548a011aa2425c743935905661acc358890f00fa266c4c4842505da28549d0848d0e6d1a266138e0f184a4d141258ba70d12347c20a8b6d06e63bb2344c6ef184e307461087db10a20c3c1888a330a7251b43bf91a51dc205446f3434d869a4f7ca0d43ddaaa6506a1a6d41b00ba0f7480383e907260d34462843124d24eec23b434d869a506c1ee88e728b91a1e20a889c87bb0d34a0d805d07461a1c1ee8855118a10c445b91eb116a1b0497086bb0be61a243068c3b171e2b5c58f8c39187e310c5d58a5b16e11a261d18c0b16262b2c5c48c09181e304c5b58a5b174917ce21888c5099f221c59043dd87ba1a1c1a6941b00ba232c7058b2119960a74a0a85f3283601744658b211c16332c14e94150d0e18346058c0d099e3052343c34d283601749ad868710aa2314826854d26be519a343d41b26b60f76a2e834da8360d341c983dd0ae7233ca1e43dda8360d3472b941b069a0e4c02e830307d20ce480382130422383c3438e491e8e0f746058c07181a50dc60a8b35099f1abc27d88ee87bb506c707805d069a401c108821307d21a1c724815907ba4d34344860d150e2b5c58f8c3f188a32fc61e8b711e7e28743c192471756133c24086f10ba214b426188ef05f20bdc47184a50d7a15cc48784d908423dda518c6af28851a1e181824b0ae34fac7c945278a6e54ec334434da83601741a688cf0a4e215486893b10ae1149ea0d834d1df2017429386871816301c5c48c0d16d630545d284fb05da24941b986af149234e47568ea915d21cda343cef90b6e183461d8b8f188a30f45d582ed142e27c482545278e721bbc20b93a50f4e47f438f8cb514ae516425f93d70cc21a1c306937b0a4e28c2343cebd143a149e2178cf0869b506c707805d0a4e1a1c42a88c5086247ac45b88b50d824b8435d834d174a302c5c48c0f181a2daca1b82ed06e653b4a3b89f912ee357a1a6c75f00ba506c3438527118a47ac42a8431116a22dc36092e10d7618345c792ef06991aee1c691468d0f149ca0d8e0f00ba1a243438c07181a305435788ef043a13ec21594628d1330ec62a8c5b18a63164b1d8fca8d0f506c70785270c1a2e3c5438ad7163e30fc6228c3d18861a1c79f8baa8d0f1e0c37185b705da55d469c8917262e108c21086bb14761a1c34492be8a4f506c02e852710aa2314218854d26be2a54a33452780ba506c9a28527181629ec5898c071712303c5b58c15174a13ec3ed837305da399ca428a49084610847568ea91a5e136cb1f87348a4f1d7c8a8805d2836092c9eb85270fd60c444288fa327021bbc3068c3f143a1f6c29c946d0efe46940a886690cd619b43538ee08a4f454402e941b085a10bc20a85b7268a18349ac8b8f150e2b5c58f8bab16e23af452482ed06e615b4676424b8496149aa42ceb126b1149e37787b10a62149ca9d8f7ca8ef0e5c556424b8f62092a9c0d41b1c1e4e02a36c5391df6414c3ba53458dde215c2158309071a35b44f58d8506ce00f40f78cf107da4692982c855260940b642692d89963130c65889829ddb30741138c2126b21f6c5248ead1d523bb41a345718a064d7c2b84db199ba524c50941bb86061bdc138946d268a1fd4009815707a240b493a403182b2174c181808d28e206ec19a86611b6200c20ddc1590ba6031c83a81baa8e3036c08280c6a8db1fdc1379344a8cf3af4306937aa3ab153400994f723a95176853860d0a01516e2bf8217053e1982280c501181500c60ac85d306063fa463a866b077214c401854598f763e22a26c6f30de228a2a1bcc0b181e50dc6095447a5662f52a20c6ef060608448b94d0f80d2084c687534da4ea01bc0a88e48a0ab0e549a645278dde1ec429896371efa597caf385270cd6056482a534d860649d493b83390426039403753278e46002c38f53059e8a230c281935f27b14a9ea768b6c91431bbc2a692a7088a))) (q (q (ReplayFast.packedGroup 6 0xa940f582190df20d14024903f2a0203b65f280ed17c505de05c86c1230502e642a80b902ee201445986c3018647ea0bbc0c3284e3c4478d80b9018605dc299c6c323f50cce42a8d01116a1b0c22540b9818602e4198cd1d2d690cae5f08b4717b22f545b38b3d17410c4e2e593f08173030c42a85cb062622d42218447233602e44368345105a0dc47ac8b85019249745f485f10cda5a640b740b9888e030c42a85cb0172214c436882d06560e6205cc443088e02e48cd80c310aa492c3e3886d105a40141cc8331066658349cd40b9a336030c42a85cb0a66214c05c882c8a673a8c8e585328627030c42a87d3059e0b2445b89c70626272e8ba81e0862720b406e886d025203241b89113068a21a42e589cb10a60bac4f091cb2a021f1c5f4800b0be219b434786550b62143c26c907300360c4c1e783d517be21fc51d89691d520c8c98349e18b9613c43a286270be2194c6a18087061e07a45c2872317762fa43bf8f0e93974ac492587c70e8a002ca25850f00da16c2416c8690b96465c2fb882d1395271e16482cf10aa172c4e389e113de214c50e91cb10d221b43e3800b27e20cac2fb4a1d859e0b244e38a1c946713149f84a1d93c2030c29949ef859e0b244e389e101864ac42e58049289a1f1c29984c30016143c9d085f093c3172c34892c3111a45d490785f8938f21540618ddf138e2b344f580d0938f215475191cb0186466c299482d8b9621a431385f68a6751a422acbe517c61e0c076cbe117ba511c5ec40c3918a215406186c1237644da061c0ed0186271c22a93ff12de231442a801108724b9c45a93ab1d464b841618ddf239621a4a3485cb0c4e28cc0648fe701c6072c992847d08f60dc41ea85f10cda5b440b789ee81db4ffc46288550b9603b436091bb0a6503b607680c3138e11549ff896f118a2154a0b882d087222d402487d305864ac450e80870de627842619453146527863a289e0943b030c462885512de4ffc22a80ed282e20b421c88b7256222d43e989c70b961bc49d8941513c335bc870482d802620b24e3c8c50be6455a416c8c510aa00544029243116a10c487a82f5138d03b606193ff12de231442a86f70dea4b9c50e808913c218649ec40c3a7fe231442a85cb10a6030c00b830f01da004c36085339166163c98740ed90aa23149ff80c30a66172c429830f23360c1400b845512de10e445a82c31aee3f9c0764533a5ce004c36092e88187172c42a88c527fe14cc42980c3105a0c448cd80b908aa35de4348a338b9617dc31389cb8f8e002a416d2e700221b046bb4533a7fe21542e5882d0d82022429991bb261d20b642a85cb10a611549ff896f118a505ca1990ff25ce005496492e31396490c4b79213002a28cc07d82eb06f2089c1a5897113ce2c34416861d141120b639e882d236a395c76480b0a82f4ffc4628855282e10dc1c688b5208e5962a19c8550b96214c175845527fe25bc46290f50872021c45b88b50fa64ec427894151ade0c4c2f990e1098a457a870d4691ebe3d54a9f950121c22dc45ba8b7716d24acc5b650e1a86e27bca1e8ec921c250caa1bd43717ed50f675989ef13e2279c764543798a630ec5c994318b46265c870880ca82b172c3a28d430c4e194c2f853b192de12f472b93f0a1eb298c00a921325922014921801d142653b445a822706f227e420a90f488ab4ffc4b788c510aa140c68e93b108a9502e42a8437071a436259ec4e3044e0de407d8b3d1c8d4ffe46286c3087643c29efc5d10a724c3a792cf2517ad4e96335866302fe28129d0c5610b614e5e4678d48a703022c042831126f53b8e7718896a6f7502c1e9534d84d21eb43bb4f1382b23c4c66e500380d6400a7b1c26507a13c4e7b18f12a68b1d641d48898a663232c590531d97220bb45d652ef8cd605641e2924710a522b62c788e70cd6056492388aca5b74e5c5fb46a58b16143232dc30f0d4a0f2c1e9829b0cb54afe7768b5ca54f1b8c3ad529f844e1af294bc8870cc20c3c043526985da433a927c6f91d89492e37886f3010d491e37886f30111377e1888ddea3d71f6c35e518798362fd46238bad2c9a2dca89dc3d521a33ec444d50979096211c1378f86a1270dbc8cc83d2a09b0b94148829b07953f2e42492670cc93f261418b9c9d2b337413582612926021a16ec2dd1d2911569ec845514113eae3a288689f3f3ac438e855d00dd3dde631924f173917262e48c1c9ddb2d545ac84f716a512c62588be08103239c1848ec50de202049ff4eb18e420a8438e4e459772166c5d74e0f9c16055c63a882f0109382e045808d230d379e21888b69abf4054b104cf198b231bc5be8bb7189e2b24b03947c99db2e4c5ce8b9b26622e4265ac39310dd32c603580690fa12ba67cf8874959731645be8bb7044e517a4abca8b15b62c8c4ab47cd8ad21f32267c8cb099d262625f915e91cf1bcc96d48879f560f4226bc4d718891eee41e883305860b9235dc6bb09ae18a45a846bb89ae2fca344c789172916f6187924a89af135c5f686251691135e31095d68987144c288855f0b61123640685a317b9109658e8bba882f19ac98e866487bb3cdc8ef8a491d5237145f0434d83e20dba125cbe111de2f8a10bcbe116ce52245f141c1853e086a0ddc2a30825035e2b384d680ff4a7c89d403180ba506c1a68c1d0062) (ReplayFast.packedGroup 6 0x28dc2f148a19ca62eea3eccc4d18d62dec5e78bb51dde2e623c5d31f17891d9e07180c28d9f110c4e2808684470c3c11146c9a7361a3c348865504c2104446c465198be31343c48c6a8bb331946258c5d172e515c5bc44eb98822e3c8fa8b7084b308145cc41d5a05e2e7a08dcd150a7a105c035930a81870c0cabc83f105260f4205cd157251901fe364807f118622f406188550b9602e412c81d5152a09dc08d8371071e219c71384eb094e13fc655866d0ca22fa49078bbb17be40345b344ffa2b6130a275c6c90236389c03f8867071e215446180b904b2172c0ea8277249a08649f891370a220064839411b80fe22f442a88c30d9202e412c85cb03aa09dc9268a95018621bc08d86c10d8622a445291572d0a13ac2ec84bd0016021c4f586d90ece50b4336865117d2129c27f45d98bee4fc418680b506d113ae15f84bd0a16021c06e8134857f172c2f885f70d1e23d406e86f520450966556873d0996389c96f84ea83ab1b2405c807f118622f406185cb03aa0e3c1c48259094e12f415f925d0bea19b43288be91eaa13fe7148bde857f21542208ec506121be4153c1f503e2424a0eac07f118622f43e386c90172030c42a85cb10de002c2f8811b0d821b0c45486532d0a115412c81d517d1096642a86c92466172c36793f083ab540443785cb0f8e002c2f8866d04a228ec75489e909fe0a9c9cd85f71eaa0d044f780dd17be08642058be1010e35cc15f8bd909020d9c42782eb0f16129412c84d90b861cbc399920b03aa3b2449e445586122bc208dc04513023b148a381f114d902e603f88bd139a1b241a088550b96115492680b91aaa1bbc6d1885313d628cc3ec8ab88173172c42a86c908aa493403f88bd152a030c450837107120864205811b0d821b0c4528ac1285a4e6c34788f5109e1bd494a8a290bee004406480b50bb21dfc05c411b80fe22f436483890b9621549268219118634b454a8341018644dcaad9017256e1f4c336865117762f7489c8bdf2bbe046a907cd53227f38a45c851379aee030c2e5885500fe22f43648a950816230c2fb93f1247627ac335876d0ece1dcc45d82a5088e0ba2450c85500fe230c4504d2d90aa01fc36488c31a592a561a084410a9a16f454a91369b471b2403f88550b960e3c43786270be217dc06e8da3008a1b0436188a90ca613c4b428d4309fe021a6d1c85508820202696c38f11431d1443746cf8d9221542e583010712214c75186cf03e2228253ec6c10d860052450c235059a29f4006904711751b3e1c4830110aa34b436783668d9301fc45e86c901862fa2364c6c900fe230c2e58da311421cf4265935509d61b0492381590cd64bd435248a18b9621543648da311ce01fc45e84550a9a228489f8747066546ee30c8b4888ab01fc46180c308a946b660f861517f1368e364807f118622f406188550b962f946d185bd281e1d1c8d64da397be2f845d08b0b15860e8c5f18da3170a296c5b34da38f260c0c42994111b4627c23a3c5cb0e8d46d65ac8c3f0c3230828d0c9e91b19466e5ab91898c32307a6d1c9e7146e368c3368e2e8e8f1b043fe85370e8e19ac37a923ea30718545b851758022005401d5157839a06040c285f4a27f02348d05137a34234f287ac7d51f1943860ff8e4c9a072d2430c8bee938f2d5460e861d17ed1b264e3885500fe030c46188bd13de2e145f486c91a065ad2364d6e317ca2f845d08bdf0d922d9a6f9c6ef26a9340e681804500fe230c06188550b96480c26584eb26aa1a3c2fb808d203e1bbc92395371e1222ea6bbc5cb21024e6c9244d6f8c322d1a681c07f118622f406188550d82271c4f78be917ca2eec5ee8bd917422e14b598b6706e640345ef873d09d52ad606e85f6943b38d461049ef8b964a2c074839523120e54647800b10dd27865d18615174d271e0618100905b2c542fb47118c322e9a299c6151691140e30e8ba689d7172c90184cb26aa1a3c95885b10a190d465e08619168906669ec86191d79046e3c98f8c82032d1c2758bdc81732eec7878b8480ff02e442a807f06823c0c080935f08822a5469e41018b96215405c807f1e06030c08088b7152a14ca080c8551e06112408088b3008a1ff4435801106a25b6c9874101889256ba03fc8550172040403f80c3281e066408d88b283331ff48d6411b8d8246b2080c0b90186215438888550186140c43480450202466c5c28be91eb202e42eb8637082a22c441691cb10da4c545f28371073204545ef879327fa3c3c08d8169014e066489f482d8b9621a43a286271c7217c2281c0c301722154388850324ca21b2388c8b7116a2a5436187ff23f5140e2e580b910aa413c8cd81010186407c2818869008a1b0c458844b058e1c442f885f5202e5532388d39b0d1e194c47a85b10ef2213c958850f19f60a846f945038186407c2e580b910aa413c27885030dde2ad456695bf29d1140e08088551f5505de22781770ef1040642a80b91c061b0c68e850302023d149828333941209ce30a8ebc8203215405c87f3116a380c36185030186040422391fa820302e470186c31a3a09cc42a87f3116a140c06185cb06660b1c16081010f5a4e6c2f88177889e1c443be40b9818621542e580b9011a023c360850321e222cc68185890b1e198c335939b02ee4bbc1e283bb078e214c22687c705d2)) (q (ReplayFast.packedGroup 6 0x22e41e583eb11b11b262c9858925d113ae03f81030d221a3c03085cb100a248c015866b1f96105c2229110805719640ab802b2c5d122603081030d2201fc221848910b2116c18482cd2d151226081866d0d261a3c3488f552a021f1c22a8e0113d2367442f960519021c0c0fc91ce88ab3d54a808a3284c31d64683951c847b2e6c6778bb68207172c030866300fe44a42539577297a3d447048265011e26040818923108e54041878f55215e518451281f90382279c38383cb08622f7a081c5cb0cc62b048948e091eaa260425392c9089a4f44640888f10be1dfc7458a2480c32b0403f810309964ad4030411da0ce2dec4ff8ea929d9018603f811d18be01845e78c6502062b042e58b9905de0984336869118d64fd41ed8a3b12d23aa426585f718ae03243ea816f064e52ec11e8b7a84c3172c9018ac080c301fc560810309964ad403f811d1eae110c56081030996172c030939b0d1e195422a8af104c20c44208848927e104765608103099601fc95a807f202613ac03f80610d22194c347866d1582040c26585cb0bee0374282811d10be403c2d3c381213904765128a2b146e339cabf8c6118b251e408e84d91a5a350c04345058d861b0453e8013204513ae03086550d1e4e6c5608103099613ac218841115e20a4c14b884f0e4513ae03f901300c2115408186c30d821224adc445588821152244cac10996172c2fb80dd0ca61b0c03f844324962b849aa8d430a0a3b3c05c406195820184081411d984a31645db8b7d0b4e2f42081c07f023a317c6328c4d0dba122425384eb247e040a301ca031ef61f2c78c930489134c7c081c07f023a317c6268c650dba040c253848909d719b43488e2918d5122608191911582131c25e84a700fe04746268b9918be31943c086dd184631045758a9b0c6e12245e782ef18ae1c0481a87d51bc227944f385c30b82139c6828a0d20ce4a9c88693430a45122662686c30d823e6450d8a9507aa4f44b1c410380fe04746268b9918be1b746208ac109ea175c894866d0d2231ac7178a3b147a28d44f48ea91e4e12240818bce8913194c03f8f570b96110c3648af115c21f4c42784a51a66315a081c3db189a31943c086dd18462bac54d8c571cca1c0c3ea8103091212d4870898e823b1b0c360811d25850b0e83c8d111db5047603f8ac109d6229430188b111561b0c36085cb023a377c25384bd098e464490786690cda0b0c9af8a2510be0dc48099395060e0c1480d520f9d96021c182885303d64ebc839d2751529377e98f811c85870c0c578411d80fe13ac7aa82c305922b0445286032a021b0c36092e1116222ac3e9920f0cda1a3c2d8811d094e4c2a570c65527360194367411d8ca619b47aa86032a02172c6ef901328aa403c8b2930720e64c9442f837106ca0d9c42784a50bee136408e872f08fa27c45f48ae117754c9651289e7146e1c0cabf88fe9bbf194c32a868f273619b42e58ddf15e211542088065079e213c640808707aa217c2528a251456136451b8ce710fe1cbc62c520f80fe40142758f551582229430186c30d8244a425384bd098e4644043942d152a4f5c9078a2522ed483ea808e8b93ce5702301c6911112223490782a30f9513ae36186c1258613ac03f8e8b0d221954347866d0b961b249928017060e038c06393a120ea323c9ca84a706e2180c9afd50126bd4e8642c8447116a555446c53259d161a4436484eb2a024e6c3368ac1264a129c25e925d010e0c14106833b06e2217c512935f93ce28dc43a94c2a64b13ac98fc07f25694c5653e962e89d73a2c348807f09d54c2ea2a85d91c5228ca275d5011eaa515480791f509d54c1ea2a9501215a176477b909b14651b2632a868f00fe110c36492671169438636e90e11f154c16501917d271d4bbe0fa8852a137318436e8c4e89d7426c2754e6f9cde3162839d07325d31d0c2865005838a404a450ca3711413a2e7459004a5bf497490652c9898e44a2745c6c30d823a2c961ca7d2b6d3a2e745923f80fe467e2e595089d17110c8cf8e8b114648fc9eb92c302b23342745d19f0b9648fc74592c395821b0436193d7152a021c25e9128a47f48fc560519f80fe467ca80844311b222d442c8c8110be28944f38f552252129c3809454a47f01b491f519fa33e2b0444793d107ee48fe263944aa33f1f1c36186c11582467c907853d27a23e6454a8086a41f131c0f0519f897a07828bcd34d19c539be62a8b931792585c6234d8fa382172c0478537274a02243bc8e6f01c603e46c7515ba56e198c332853102963fb49a451398426467a89bc43b11b1424e0aa866a9e131bbc75847478ffa14dc68687469ddf306478e8c389b4738ac782877f0cda1dd495b86650a624d226bfc6910f6e35fa6c9c8c121fd34f63bc8291106d0d5e03f83571096231c828843111721fe46c94d0f888234f2128c68f27361a4c33685cb04a221e468782130de61bc41ea8ed1190919860ac8f131e1219ac2c1883705220a6c3304d3d868221641848981225a1fec3fc81571a7935ce379820f0e3d33f61e08cfd111d35561848f7121151136460844c9a5b216491b4ac180fe532a55ccc53183e2fe4b268b76952b0c3c009826b29ee0f2a536d179111928ce6278b9b23ea2df2514c155082d27162e58663011e022c7a88990927b22cc21c88d88bc7) (q (ReplayFast.packedGroup 6 0x39bc9819454915b15348ea898482b701fc56082230e8612f403085cb0d221994226815b02ae052c0428cad06ba223c7ac83d52492172c3488665241a4c6c064901912222f9a0adc5cb0e861a4433282231582131c030815b00d247b46bb415b80de35fc0ad474380fe2b041118061097a0afc3a191f90fb31b0c36086f700261ffc47a474380fe018411184a71582132c25e87d9115a1b0c36084c70b9647b4906806f01921d0c27f803b0dee004c1ae85052c3e42bc856877f144a279c51b8e6f26062e445e38f0f189d1d0e560822300fe132c3a1493d97322f3c6268c6b18ae536c98148ad8d8215348ea901b1ead1f6603f822320261a445608061097a1b0c36091ed195a222400588a509fe552c01d46d599f64e3a111d31f04451b263c986db1e01180e42c89ea844701fc2e582230b172ad480943618e8e2c9c00842238b96088c9f8435d90b24932189cc4b178e40546274223844644a418980610d221a3c9cd8ac100fe172c2fb835d008a37cc1b0854f811a14dc9874361808a16c4943850d023e04a426c84f32562006c29c8361046a2aac1b287d30a0a42bc515916528aa339c6e245058fb23192244cbc7189e0f6cb15435d80c22b043a391d5164e286a189c0610d1e2b04047854d0b620114189801906b9112e49e88ba86270184047808b0a9a0c4c0228ac10b9617dc28680dd27be13ca1aec4f30a19088e8948223057f01fc80942238d1e018456085cb0bee037428287ff11ea1bdc15f410380d601a457287d10a72589a030cac100fe172c03081030446112c62f8c650912129c26584c7189a3d543018c570f0231ac3ea8e290a9e19b44f2835d0cc5112e111810300c22b0403f85cb0912132c26386030b161b24225458b80fe2b0424484cb00c2040c11184c70c06129c425919f0cda4d7c512885f20260dc49ca444b9582132c26386030b96112c349858b1c12502470b930e88972b0426585cb0cc619944e294a71c120474765844b116655944c584612075180e92e85cb0d2219943318da70c05162e03f85cb116622ec46c846108ba10e421d903b1cf2281404486f9159914a66308c6720ce3162244d31f0447040c560807f0446129c265848918be319462686dd0f0214a48aa93f489132b0411184cb094e040c030807f0b9614a42c5866d1eaa122442c86c988b648cca048e09261d12269af8a2510be5404244960522aa55fa2c5c1030a522b0411184cb2a02129c030807f0b96198c28b8e0908b612249a0951d0f16403c30b83db178114a6111810309d749748cb422380c22b0411191290d1e4e6c08180451d621bcc34985cb0de232149ed866b09364bd4286422382062b0427a807f0bae18dc894866d0d2254041118c5f18ca31345cc8c6b179e4fd41ed8a3d1402315c3ea906721ea15bc2754223a252040c0308ac10b96011411192f50cb2143424dc58b0936105a111c0610b9619ac9ed85cb0206018403f91290d2219b4987940908b64c1a08ed409035e22ea081c061158201fc2e581030446132c97e92af115a1b5436486630a52145c62f8c6518ae31ac5da878302391b2656084cb06064e6c34783f108aa248c3648a95143514a6030822302062b0426592af115a1b5497e83030b96198c3328a7102ae14a403683f112461b249d4452982ae2004294855d133a0844930499da92636c4510808713be007437187d514ca298a456c6910da236a2111c10300c201fc7aa89d318ca313445684a7133a1f1c63582230cda38a24e9c10300c22b0445684bd098e274c3e38223273617bc061957902b2083480d42239582131c93a83030b9655dca5e822304ca08341e582a508620ba24e9c103133b01fc2e586912a11248e2218f68915b01fc95a810284473a544ce410380c22b0403f8103099644a433686910daa088c62f8c6518d6315c5da8f1514763aa4a768b7a8dab2b04265807f0b96216422d83090882214c456880518ea492a111c06102062b0426591292736172c2fb82230d92056406e866b25ea162c36a42239582040c26585cb0bee0324030912904461a3c78989230efe274c9a3837705da287c37986f12045287e39181f91ab5286e00a9022924701840818ac1099644a4111866d144e42ba364c08f1582132c2e592471946083c132830f28c1088e34885cb18c2319c62c86e30faa2df45328bb710b20c242208d2d10a631d43788a1e8207018456084f500fe172c2eb86370206317c6328c41189a1b743c0822318d6315c3ea86d3141a20342ce84eb0cda198c28b8d0913fe27a458a912889d71b7478a8e29147a28041618d08844701fc6268b9918be31943c086dd16662a6c56085cb0d22199422681e10cc633749648151094e12f47a88e0919fa4f44111856d13020f2c6118bb52032105462b82ed0e021f544f28de1195e139464f4455888a055c896410382061a449cd8061158201fc2e58455097a1b2427548ab82ae56e2364c8590612110442988b70df207c446c82651aa913ae03f81030d2211547aa84a72a0219b424485d9215e28944f38a370e023c54624448998c2319c6278b9b243a2eda22ac07f2026040c3488061158201fc2e585f701ba122422a845b0d92201222ac07f15820184081869108aa4e6c33684eb0d92248c4238ca328aa099445584311902024642f8a25146e0242455c9231096) (ReplayFast.packedGroup 6 0x22c047806500fe01840ba85cb261e14f42518f9f00fe018489480650cda414405fd20703aa2f9a013c06122524e6c03290510ff601fc0ba92070c6e110c4c088bb108e212c758892307aa009c5f3406580fe404c03280bf01c60c1c03f80611582097c26586c10d8600443fd81750b964a2c9cd82df0daa20d44518ea3159902fe12f80610d821b0c03280110ff601fc0ba85cb04661a4c9cd86550bde0b7c05f88c7087220d445a8cfb109611ec23b80c70246421a05fc07f202608cc34991a700c2481c03280170d821b0c00880190d9e4e6c16f825f0bde2b0426584a70ff601fc0ba85cb1eaa1be4301812f01ea02fc42988a3115e20ec41a85090efe0a5c94682d106e208745f38f59131504be263806f05be132c096812f0a1614241b888371eaa1dfc5f38a3305c2217a119c6c10d860194008825f04660f5a170c8a11449097e032807f0b96162a119c01900c2481c56081591f320c4422183cd0a7a16b42ae94a32005019636186c100fe56ec56082e1098e12f403286c30d82018403f87fb010e0c14839925d088e1a4c9cd82df041a097c36a95870466002c41b91a7207a1424ae644478d821b0c56084c7097a021c83983d7a32250b2170d31f00c908f63e48f22824f0b141e540658d861b0403f95bb1582049c25e84cb00fe018490387fb010e08f43368693273619542f782df04be08cc03282e1118e05d47aa88350efe0c4c5cc8bcf189a31ac5da8b7b15da315a189d0af144e28ca170d1a70626404a032c44300c908ce223823305a108f603087fb024e464456084c70996481c03f823d118e0b8421c8175116a20d442587cf0dd250b211ec07f047a404a1aec859088e08cc185836e847b049ca098ac1097a021c8c8823d28590c4e81e815a847b2b0403087fb0d861b04903807f08862a540a8826b0376104c8d3865b00160b7c11988370736142494641278d861b0403f8127262a3d5a093c0611582172c093873b24964d52093c0610ff601fc2e591290d264e6c16f81750446231c21c883519f611dc23d9087024e17da111c061225201fc9038be70cda07568bb85e31449056e1cd812e820b2e6463586512015040e5c8816f189d009e8bb8a2b129228947aa8c8118fe2f7c049802711fe08f2049caff01262bea030c061158201fc2e582230996131c082810303aa0c1c0ad850506260d741eb815528e2404a1ebc01120021ff46c7939a86bb2b0411184cb098e04140ea80610206056c189807f0ffe1d0c423844a86270c4c3e8415b802e172c34892eb02b5075656082230206041426384bd00c2172c0ea835d010a261437b830504ce207a1aec223020a040c0ea807f1582018425e84892c5e4e8a0eac061158212f426381d50912132c2e5808b0a9a1ffc043954b060a1f4415182a1275e0cf42f7866483ab01fc2e58691089a280c8be928b195a26cc075830506ba0e7c19c4103820a2b0411184c70996018403f85cb0d821b0c0818017060e038c00887ff02b64e840ea81c520ea031c32f814f00de4294189c2a305423b420ead39b0ca61b54852415b81c61a446c98a0322fa07140e793651959040e36186c11582088c25e807f020658bc7ab410380c22b0411184bd098e04140ad86c30d82132c03f85cb0ffe021caa586f7209e0c141ae87d90fa20a7415182a10206228c457927125160cf40e5847b1d9d056e2e58691140646f44d988a3209d04162a783d702b6018403f85cb03aa041422d86030ffa1db48498010820b075403f822307ae129c56084cb0a9e01840ad8505127a172c08287d30ffa00440aa86650cda42bc5128a2b13ce28dc67383131cdd04160ea854f00fe088c1eb815b202601842828ac1098e01fc2e591ed038a03740378105108e22ec45988d9087611842338011025e14dc68a41059582131c265806100fe4cfc57280110cb2041477e884b117644dc45941d580fe07548094743a67a587c84041d59582088c26580610ffe131c2a7807f07ae112c4238ae51096116c0ad8505002e172c8f681c501ba01bc32c82632c3e031c11b829d01ea0b440ea843917bd14162a6836083ab129c49e916503aa42bc9d98a250c2e279c6108b091849075628290ad10be3d645128a231b5a32bc1a581d5176d0f5e03f901300fe2b0411184cb0a9e0184360815b0d8600443ff854d098e129c8f681c500de19b432a865311ea098cb1686d9108e213c3bf8cfb053a0a8477e893d01ea041c7ac874308720b4410e88ad131658143808cd9147a403c71583d69317217c5128a2313ce32bc380834b175922b65e68bd11c522f1a3a1c8d9190622d442f8415144a288c4f38caf0e020d245d6454f80fe056c348900482b701843a1815b0913172c3a3854e82b701fc80985cb00c22b0411184bd115a02141ae815b164e1d0c03f8488927b31946268c6b0f2624f24c2d6552101122626584c7094e172c8f6806f0a0a42bc5128a2b13ce28dc6738e6f130a1f4c24480c9241a19b4189c3130db65ba438282052abe23fc80a8b78891342bc5128dad1eb2262c2448b90931742bc5158ce7144a279c8568f590db65ba438289112abe0f6c47f49858dee47043bf930317222f1c6d18c4e915b0afc5608223098e47b4037807f0996056c3a184bd094e01842e588ad008a13fc01d86f700260d74282961f215e1dfc51289e7146e))))) (q (q (q (ReplayFast.packedGroup 6 0x11e120804718f631ac348802703c2465c6ec941328a205ec368404784c630fc02382630482319c61f862d01362fea131c27d25061a9c131967b06f624da0cad02718b5064e0ca8193069109f612086a704fa31846218bb7004e31bc3eb862d1b562ffc1bb837d09964bca13ec2410d22172c64642418482317c0138c6d0d4e2ed431b8c4118ca1f5c6268e87148e27f4685927914963c9c5248ea90f02315c32e910d101a4ccc6e394ed04fa0b642ce848b25ad090635380270c6e0aa46378c6118ce090462742a985522a0c15491b905521a9c31b826304825232154c6a7004e172c34882a918d22ecc79b82bf1b550aa663e82a91e6e3d54353863704822ec46298a6516ed0aa6013913484831f5c74389530dba1e046d58a49148e292c32e89e913fa3c9c38192791a16203412082850ade3b6c15489a8857f0df41bb8b5925162e5a131c027270d097e14e82a308f50946109871e84670054a1c42238ffe3fea0eac24d254d071642c8441116d01fe00a80110026284a032c7fb00fd009e013803100c905d668d8bbe82b7330cb53415586ea05ba097c157082d04ae46395d8823709a43bc40bf90b211249f9801129410246149827480ff21649bb4065804e31ea030cc3d18722e3c4cb8b70804f018401387f300fe05d408d869327363fb403288c70121019608d939b00c2009c3f986931fda470423880bf00ca2b0435f92070b9604ac09781c5010a4d2418380e3018e06cc45d8847081e1ddc07c8ed0825f04ac5608061004e1fcc03f817502364e6c3498fed02aa470423880bf00ca1afc9038b2706c204bc8ba80410bde1442095c11b2736018401387f30d263fb48e084710cda02fc032807f240e04ac0e2808517ce075445d81a908924c4480980dd02b5075642c8c8127c6217a0e2c02700fe2b040308175017e046c3f9939b0d263fb408281558b5614dc69e412b80c21fcc03f874722f2211c28388ba8237172c0138cab00fe02fc03280610fe6456c082d5b9274502fe032807f1582018401386bf0fe6481c2e5808b0a9a41447fd81050cda1a4c9cd8fed017e11c475c826305be137c36c884f0dde1964043905f01c6031c0888c8f272a129c5f4837117ce217c51289e7146e2f7c38281f91d3e3b42082c5cb00ca1994013854d011653fa048c2e31069019636186c100fe56ec0138061020a48fc013806100ca0244082d39b0ca63ae2032cac100ca12f403f86c30d82365a05fcfed2c9d02460308ac100ca12f4361802700fe404c0e291ed1fee021a032c6c30d8201fc03080270fe6481c032912927361f6471c865308e23ae47ab8dc925c50196360807f00c2009c9038a690a9a47541b08a7d203500ae1918b60804f01849038ac100fe172c0ba8065004e00ac82888c7020a132c25e84c70122423405f86630cd61a4c9cd82e31c0e07547ff812b08f500ae013806500fe2b0403081750b9600ac349939b0d1e041426584bd0bde04bc08d88590602551c36a931902aa38243fc86f91a2a537c1a6415590b2018456085cb1ff622ec41b952d0b5639e208dc07f20260194013802b0d264e6c3478ac1020a12f42f7812f00fe018490381750b96046c70487fb0ff219ac68a8fff203a0dc45f482511476367475b411b80ca009c015869327361a3c5608105097a17bc097807f00c205d408d85ab203e22ec42586d5263220da08dc065004e00ac349939b0d1e2b0408284bd0bde04bc03f806102ea172c20b811b011654b40aa808511760c14106835b16620cf208dc5cb097a046c20b85ef0d1e4e6c34981cd1e3239e409686d505be142441b412f80c201fc18192751a1e55e40618455067208340ac81cd073e00ec01e812c820b4c7c013402b80fe172ca84802780ca01fc560806102ea481c2e58027099612f4263802b20a2231c04880bf0cc619ac349939b05c6381c9f08fff03aa54b404288b708f6211c4258b31053e5182081c9711a5d02fe4638e091ea216ac703883305c61f3a048c061118e41442e58357086222e4b2287f9115619aa015c027005619b456084cb017d00ae01392df004e0194030807f0b96024470487fb0ff2198c3358f1302ae00aa048c06513020e8c56080270996129c03f8061240e520c5f38c8110be28944f395e4804f019403f806102ea481c2e58027012204bc4638e0504461fe4894866d0d264e6c34782e31cf210ec45b88471d62172c8098f551eb2071c2fb847d08f603241b883d5020604141898c7f0f12446a111c061118e2b042e5938b13221a4c9cd868f05c6381c73c41d5945239e2097c2bf22521a3c9cd86930122019403f806102ea172c11187c91ae63ac455a86f1190902fe03f80bf00c1048e24d866a8123009c032807f158201840ba812f0122231c2188123117222dc3fc884b22524e6c1f58455152a00548ba80410a2104be03f8061158205d42e590bf22521c946e7939b0d1e0a4c14f820f109e1bc468786610796105453c412380c22b042e58f1302b2048c335409180ca0184560807f02ea009c097939b1a1e19b4903900f28aa40645f38091223500ae00a93a30056105a097c5cb0cc6199466e81572222048c009853d008245d42d69040824716ac352402780fe018403285cb011e022c3fd905122521a4c0138ffb024600642a184172a6e404c0e6815a8247009c894868f0d26) (ReplayFast.packedGroup 6 0x4bba1eec77f0f6e2f7c5f583dd1f2e125a2d2c88d111e46a4433877f0f6e42a45ef8beb07ba3edc24bd06d1e6e292c793880d17c906667b9806f1ba2223a0afc0872b66023c04480eb231e12f427685f11ee603bc19b93bb0542012423a888b0a2221848248813204e2facb498a4917c63aa4a0840ef897a021c1c992650a2240fc433859911163fac3bf8813204e2fac77596928113463c0438339067a465c2fa85f724ca3dcc34d84bd25260834433808509fe02340af9444810f0fd41818089119622f446480ef002e006424b8199010e173c071833915020e24932886700da17dc3b384d102a613fc2bdc08f08a5125e04380ef07ea173c0718ed104263dcc2fa4087810e3e4a0ccc0ef002e0c0c1fa85a5016e474c54040ef810e3e4c0778da903321b440758a550e3617ea0ccc1990111056e2f885f50ace2002077c089010e0c0c1fa888113a238c40778f7305260cdc4c588670e4a0662077c15b03ce0a4c04280ef03120ccc19c86f110ce218c24b871c81df0214077806f06722a042b28867235502261fa888d0af602244e8c691006115ee1fa888b111a15a40828303002e0ccc7f5806f221202dc949433380d20624540408987ea222c4468569020a0c0c71882971ee601bc0ad818903ce2a02043c30307ea0e5492d8337067200c407280db04660a4c0378087111615a4446408786060fd41ca833901ca496c01880db04660cdc0f38293119622f41998087011609d465680850dea01bc04688c90a5e3aea043c30302ba221c2298ee6810b02240438085002108ce18183f504650cce1ca83f524b63cfc0cc4273a18a30120efc57f2501066646488bd11960c0c1fa8bdd14e62b0c5ef8beb17ca06641ca925b066e00c45eb81f917b619bc35585b90c422f848f786db112e292452389e91d52245c4c687051b82371c0ef8d950c8e12b4306857709d202bc86442339f7e4a020ccc8cb0201041618183f51116223469d86d10f8a05fc66182111c9102c638b925e815b1e4c7d9407f880a222a020c37b044e2c1201dcddb0fde15ec39a40158f5e1bbc740401383fe45fc4d64011a3f606649098011046604149ec93cb066500460088a0904e64f62008c80b020a004c00a8011008200ec03f80ad10ce130a056c105101601fc05693d91d7a186490990f323f502b60828013002a0044020803b10ca130a03fc80b020a2a6400a80130022274c4e891fb14c63cf48a088cb015a272c87f9103016243ec03f924327b20bb42df893093a70d6c55649c580d209a49ba49b3919a3ff24d7c5f10ca612924d4c4e326a6371a4cecc150cfe31ba4c8c84b109203ac929498b8aca0cf466185ef0d3d23ae42588ea927b164c28947e78a3e1f9c3ac492399f6062c37a87230aca1254694806e91ff173426285f9115f33ec39148ad804e2ea45ed8c31185e1fcc14548ab9636009c59d48a58d5e1aa45dc80271751228e037855b0be122869508df69067435c8ae481f80d21a8a401c3d51dc51f6663786ab18691f468448c6e8f9f30646128673182d1d1ea728bb68e8719cc5ed47419cc6009c361471987a20f2c0d786408dab10541e586ce8d871b0c2258c028d9f1d045dd46cba11e2eda363d06b18dd1b0e2258f908d832fa433b8bd6828f0c1c0a395888d7f31bc564889689c3089c27087dd0e691a967878bba8d1744b497883cc8cc32eac3558ba88cbf221c229465b861e3d8a32ac49f1cd9180e2e78ab48bc7454c61b458b826a04c42fd818523ad109e62d8bb9044e0dcc1768b3b15e621d44938a3b1d5a109c5dc8c5b044e34ba2b7c1a7039d1546109806e8a9f12742fb454d83f20ca226ecf6d18b50e7626e84e119390a0e5dc8371062a2d7c024839d0506311482b8beb0a8631a42a68c5109961cf428885150b0a16c470d8561109a480a2a6c22717d6081408b8d8d0a9a232c637411785da27944f68caf11e625b46978247022e0c922a6c205132e36348828c6e8a87233c6d2450793d24c0c2538617074e17c2269cc3f18763afc622432fa5f230d4621866f182500fe2838c670ce61bec1978c5d06020e3c42b85bf0d52150c00b801b0dee134c8c7911301d20f5419d8879007e28d41b38f7112fe235432388a70a2e2b422a1c6fb06020e3c56280e909a5141e1808857068a38d42698505a31e03a4442917d098e17ea197c857065e0d1451b8301071e279c967850518cd0cbe1978c69271a319c33986fb0e96540436e8315068216fc3548a9715ce2cbc5bc8c551f664c5c51d8a3513d225fc38187011966191c32481fd0a8a121488780af05fd0cbe3a586a9065d14164658be489bf15fc19b449b836a116a244c06f0da23e22233c84f10a2129222dc6c7004e1b2a22ac5690d3d11366328c57197a317a002c0270009112e2dc85b7182d111e28090a70c1a103e2e48c2687af0064089435793ce4aa40ff8803146e1b747178e410aa20c6c1f189ad120645fc345423181d60d5c2658231204a08441cfc5cd0b9e28621bec0eb0712378cab083390e32062c2fd4361872642521adc73d27050d5e82c804b069b03ac1ca939902690d2617282bd05820f2a189c5b9186d0b861ff88cb11150b7e181833924ee03ac150806e85a32f0c7158b8c857f2f3c7878b988553229445381b884fb1bbc8d28723042608449b582638ab601ba120d227135d)) (q (ReplayFast.packedGroup 6 0x101c655492391960ffc86f82e11fd61edc49147b5971642ec35780271739059e3da8166816302c48d24d97a4c619226c7d2630c8d094639e91b7108e212c1288489080e28826c0c1b708b5351e4449149111534ce37982149a2b0c141838084931703941c3833884fb262c4474105820a1ebc92a8d3b0002062c13e42518f8a0942640c8bd158343c445a94091487165422d4a2d8aa20cda510c39523c127d637787a7224d25de23c847f05820b9a491c189072640e20b3c6ef0f5e34ec444818b00de0a7c49181668f6b1ed44448cf90aca00524baca43112d122639e848883e74a5c44381f306230c4404248198e2617e2141c2831be60ad2141c5cb062a206463789750f4e31a4424828310dd25d6377871d0e3e470c52b887f9d0a163c3bb48198dde1ebc592871d2386295c742858f1bb90e7e18a8fc90fba0e7c6998bea884f31143e88c010b46109a40bc17d105d1f7637785bd1bea457c1888763898a0212141c5d7101616ec43988d51a2a0e345bf828318b51d0e437886d0e7e23522f1c7f50fee00422bdc9f510e912ae3ee8a2d1019115e046857a87fb314462d8bb916fe0db61b9836c8737237c2558cc080831e9c3d58fed0f521dfc3e987f70eca1fd440c881b0ec61fcc00881af03520ff422b839b189e31640208be917362edc62c8c4f0352105423f837116fa0db61768ec91d8e3352020c6db176e31bc283836d17a22df47598ce708fe0e4c4ba804118d5141e18183d087371fcc3d48fed0f4e1d8c3fb87f500221eac1fe8457035206bc40d8819102e1d943e984150736314462d8bb90db6141c1b885e317a60bd47b28b7e8bc71fdc3f987f5002210bc5f5450798b6314436d877f08fe0db41e8884b060621ac5ce8c6d23ea2dfa1cdc7f30f523fb43d387630fee1fd400887ab07fa115c0d481b7035e206440b87650fa61dfc20a85070bc60db41e8885110960c0c335839b10d622645448a490cda36740c6832f2146039ca81439b909621a41cd469d8d3a06322f1c1a9103620643e9877f082a10bc23f85e31eb21d0c6a3877f10fe38ac5c8487f86e21f4c3bf887f0efe38ac5b0487f8db621fcb7483db1ea521fe4f889f91b5a25dc66a902e8e870dc45e38b9f1706366c5e7839726262d945a28ec9044e045a2f1c7d30efe105454481a9035e19b40c694e301d60cba283c1a9103620643e9841517c210bc23f83711a8e141c1c98d9b18ad141e5e4877f2cfd115e22b843f086a2eea22bc43517d22fac21a87d30efe105422b88991b02394a22bc1a9035e1f4c3bf8415151219b40c694e301d64be21fec819102e1f4c3bf841507aa33eca7183fd086a10fc205915908ae21dc6378c6b1886313c62c88990fb229242838a2088af28d46a8889922690ff61ea874307fa178c22b887087fb0fcc1fe836c8e870f5420a8743211a21fc43b8c6f186a31ac6218bb717361aac7e8474387aa10541b683f30e8621dc43fca3b146a36746a888992a0d1d0e6378c3518d6310c3558c811b55178e20a90a917ba2fa43a189f310fe2b046288b9d18b62ee451d86db05da178a6aac84d1a931ddc2c7877a9a7b1ddc3be855d0a7534ce2dd886f08c211b47d14d298aca17da4adc43d12b5346e9e888c90d32495a098c39501d204c268acc15072e31144e991fe9a230e5c6ac463b96be18ec6224d0f806242a2683cbfb17fe2fd427b8bf699fb0f441e581af08a533763ed90c699a7334c8f84cab9ef6222a651c4450886004264fc6ab1dc132763498030991b0f34374817f00dd321607080849907184c6054c7fa56e337404246bf8d7e316263ed06d17d531d642b83010712003404581b3046a12ea0c1c183039531761388fee966319cc4fa8fb2964f1b948b34439887610e40084b15a33204340d3818c96131c7c38e8213099a01ba582c52b0021106620c8c6895c31aac6034ad198a230e43558c2a9583309c7718c24956b281c5454a9990960cda54ac42f07952a0e9b082c714fb10bc0084a798ba617440424a698fae31920a5c14b0cd1299607585f894c74f5c217847a85a35404abf82d10ce61e2a519c027182d289e36d8b548c532d345f78629180528861978ee329d5287e6358ee318d9286e4628d4894330a441734a139c762f7a504c01927e1281639d935493bf4e6c945400f83fe000c007832102e2441a430cbeb004e2f6a3b3d39b25550aee44b82bb113519562d18673124d16965dc90c7174d143e37787af09ff222438e856511e1125ea10891683334de46074089a31e021c0448855117a395c445888d009215a47b992930bd617bc42980ef0b624ac428740efa03e22d42ca88b68113463c04380890b9a173c652808503320e4c0778497093f3dcc2f590bc892f0e4c02485cb0b9e021c446888f10ce32b424e80eb09fe02341eec163039e06320cccca51092021c19c8d5901d617ac31180ee82bf0e4c6ac40ef97d641b45248ea917ca50445f14089a31e021c04480eb01de02340e5953702bd03be04480eb033201b4071918f0b620f7404280ef066e0a84024888b250e195481f40ef8112038c075819900da16c41ee808524ca03bc943849f10ca214a1eed18f003608342798049066e143c28985ef10ce22320afc08901d60664071918f010e023c0af80850092083419b839305d2169434885ef21520f7444582a510c6) (ReplayFast.packedGroup 6 0x1a36013873909d61a346738ea91496283c518944328de2fbc7b694648d1b009c79b84eb2b421bac346878315d11bae35786568bc300c42e5886f0c4e17c49cd85f709d6009c436873911aa378c07183fb04263cdc2f083371cba37c43918305008a204c3bf80850d4e26bc83484d91492292c7548f272b1e20343ab8e6b0dd5378e01889ef004e41626cec5cb273617c42fa9413098e200268dcc3b238e31121abca87163e2b5c60c9201171e0d5c4f84ccba14e103ca808f5512d63cdc68388a114223152294c02709d6429ca808f550a51320e2f884a72a3d284e30c893292d7318c5098c688a53313c275802718de175c31b947b18ce31648ce8c6112d6254c5248a4714963aa44fe8f27095614a440685a3058528a690d870881eb03d45d048a5975622945d345d38b96174c335956527e1174e2e98019011a28a263ec47f08ee06a47c044eb89d600c2509cc012566316a275ca1309d60782509c1e10d224cc45f18bdd00022f940138beb17b239a452489e9094e504c0a88a13099a1b449e949cb939600c25f6c44500212d7e1e8888704e920169e68f730f8a496205ec3090882071445a85952812201496e82c921160f4c1fc80bd02b90b2e16582389697106c9174ae185c60a547eb4abd89622fa2499d2bf16bd23c65a388c9970a0dfc5b3487b8f061952435cbab16e230f4a178c3e8ff71ff43ff80108d7305241e944ff918a440a212cc3f187630f45c78b71285e2eaa201cb571f362d5207ac9331709000646480f522060002160c05516c900060008bd9119203d430e91168003000439f8bd481eb100c1608001084a1cfc02584ff01e9109643588c9084a1fec35c8c0a90d7109446486b9084a021c3fd80010e7e13fc6048bed16d62e945a58bbf0db60bd459e8c02907b2da49f68b6c90570da41b38d9d208d20260088109086a436205fd4df017d1fee000873f0f7d1fa62eb8f928f7f175caa147bb95c2301234fcc1d11de307a314d3fb17dd14263178c1881eb0f9c07a44d5908620fc2df8bf116de2d3c5d48b3d1859125e5d385bf175111a65f8861d169d118e61385bf186d117e8858c14884b03d4201cd7105810d265fa8615183503d6000873f17aa13fc2318bd917c22e846f182c101ea0d2427186db1c8e460a1a4c34907fb16fc5ed434999ce1b6c7ac891285834b0400040f59192346c710402ba2fe240a000c8c910d200046e688c9005622347a784030e52495c3d484ff109217d442b8f591eaa215436780310d86245c52480f517d5035e42485f4818f031c042402b80021f04464802b1036035c42a88b510d6117c16082e481af13fc00087a90f82332c7b9802b105637340c4817f19f61efc46483fd01ae40e4932839305ca023c943954281af42a436188690692035caa143499096499c1a4845f10e10ff642b88f0805723240158868875322d40db88b28667004422d87fb1a01042e616836d16dd00f6085803c86270c4c60a402b800237343e08f7309fe33ec3df884b00560ea41998a212a86006c02484d523090ea6464802b107600043e08f7319961b0c27f87a910aa42a442b884b1b9a06140bf8cfb0f7e1dfc1d483fd01ae023c2c983d104ea006c26a850c87531b0c7aa885710aa212c1d48809059e0b24443847b0daa3d642349672805700043e08f73199613fc3d48dcd0f7e232401584252a850ea63618f5510ae21541d4847f08ae499c7ac84972ce50ea6361885521523d5442b8fc907520e5c22b92671eb2125e3678469a19e03d21d4c8551f92215c4258629073250fc23d84152b660f4412683a919062d521d4c7e5113e0ea4953442580021f047b98ccb09fe1ea44258dcd02fe33ec3bf85ab07fa0ccc510801b009213cc28843fd8d86215485488571096035c1e683d1110e10541268011085e10941fe8b9c884b3d5442b885501ea292452389e9122e27f498e81cd084a0bb47648b62884b2e54994875a839b2e4c176891a81eb21548549687113d035e7aa8f59122e29247c993cb18f900b620d956e80571b0c42a90a910ae212c0c4818502fe33ec06b8e130a12006400d887106663f24a1a8399025a044c0d992670d9e125c524889f2d021fa2000c4ff1192222444583d5031600b4478885510ae00ac000856500de35749e8829505363d64367883d106a3fe43e984691e3617bc8548e8510e216bc3bd83711f921424404889f011629241cc81cd12d23ab40968abd01ea1092234c56500621a7a015c8c91112222c015806d10f6158446487bb08d221c2015c8f111922224445818b07aa01bc8be8d5d27a20a6c0154e01983a1ad461644979eb2125c5f0402b919220d43e9885710aa1b3c42484ff1bc61a7c85488710bee0dc47e480c9113e29244b48ead1eb22f8455e8cd500552af65c08bad157a2d8a6f1c8c91e3600c2478c8c910d113fe46487390f7223c427f884710d62224445818b053611a403785610f7513fe3dc8739119213fa478c7b90e72232441e8de31c3623c26f1c739005b23240164de190aa23147504ddf86060fd452a83d1016e05ec1194dd9887600426e4c73b28b1371e51b898d10f219241ea8137079d36c65bb878916e532362b48cfb191936ae52188b49b4f0f4c0f68da5858a08d26d1c30905ce0af41e54d9d802e08d24e7c9cf16ed366e1bc929e88ab223422a888a9957))) (q (q (ReplayFast.packedGroup 6 0x37e0588855072a2672058c0b10606037c1bec38924da39d20a3c6b517b103865f087db1132291c51b8be917b64a8c5eb40df8dde02c43d8927501be038482a814710923e4c566867c828f1ec4058905524ea0c0c8d28df5028e3b9c0bf89911f25051e05883031bea037c3d890550f5e49d407096e70f4e012400e91a50efe105422b856306fa09bc3b584530366051c042848d2af249dc075886513d64a1c82c448d8dde1c6c38b84a509e237cc7c9437d81be115c20a87b1016241543d786ef24ea5b9c3d38303009200743d991a50efe0f4438c817f10021df44c8957926a227ac38b84c320b1038618186ef04e208447d1950b19f9037e37780b106061ec482a92750f6646941b08393200e49b493583390e36037c400808507a20f343b58a8310de212425284ed2a8502c68d287b1016203ac070836107264234428833f0e364092070c0b101c246943d787a7091a0c041be448d84621dfc36788d523962f849ac8be514961f6c793848d17a902c63d7801d0f4e1dfc27d830101621b3c5f58be9065e107a058c4fb060203841c984d710de1ec484683930f5e1e9c058863089af1ec4846839309f60c0407087af003a1e9c3bf8cb50e7a02c426b832f10ea28d46a896350d761eea510cb710d562dba27dc0e10f5e00743d3877f09f62676936886e8c6331bc5e88c5916fa2d74b038bb705ea2b246cd44fb86e20e4c1c486cf17d62fa420f857109f619dc5ed44fb89f62efa2b8d4191815107e8f78a8881c31ebc00e91a50f4e1dfc424884b10ae03843368cfb0312330c19c871b07261b3c5f590250c622fa420f8a890fb63802070c84b109200743d991a50f621ebc3bf80e124e21c6c532884b0ae226724f5d359065e37aa4cec8570d9e2fac5f490a9083d18c60159548883f212c86883d514423c92070c85710920dc41ca839310ca1ebc3d38beb0d9e1dfcb7393591492291c7568a37083e2f745f086151c962f546f98e60803b469400e80e10062327431840e181c200720a7c99d1889038663d94cb09964ad202ecac918b100760138dd70f66469400e95eb2736172c8f69044803b009c3d787a71bae1ecc3bf86ef00ba319c6348c65179a2e5c0188e2b0b96384c51a8d5128ca58d442b8e0913d6007202ecdd7234a03848f6805c81c3009c3d787a71bae1ecc8d2877f1c36172c9cd8e130bea17c46bb920301c2189c3539043010a381c70496351492291c7568a372962053c710d6072bdd053e0a7967e9c37375c02e478b88364ff20a7c7db0b96480c0a78a47149628dc7938e2b0f16396c5c3414f8b96225c65386a71c46053c4528e090109385e0a78084977f2efc6078c1508be2e9460582f523d5384e2e58539098a1d9a704c857246d381e1418b9c9baf381c6eb80309c0f375c63d4de38efe14e43b5831107a60f4420a913a9baf46940a887b30b964e6c33485390ed60c441e894231af5371e013888718ba57ea188c30f062115361ea854c993f1aaca21423383123dcc34880e3052608ca54bc56908f211dc0c2829d00dd04c6354813128c928c6423884f06d607c40064a1d897e0212098c0271861044e074839500960d347728131034e287408983e7060e13348c68f6b0675287609883951dca069c30181128cfb1734042463581d236da2efc635149100ee227803a820f19cc64f403ba02e26fc3ba402b987e28745f28397005630c401380310b96274c01f803b1766215c6ac94d908560c24a3283671d8a041c10e902128d500ee5f2802b186200c41cb89d3189600fc5cb8c550b9600ec5bc81a185da1b6c1b9917080772f940158c31006200fc5cb82ed007500fe2e5839713be27bc07483fb26b900ee5f28397005630c401889d31896009c63484f518aa04545978ae716f2291c4f88971128a089c1b988f7044a00ec0d0867c80572f941cb8c5515ce00fc5d98dc705da3cf4634802b16f2183c1b98c4b18421b6c10285bf108a26b4375896d273e090a015cbe5072e00ac5188c4a80572f944658c67187e19cc6e38397022a315401f8bb31e7a31a41768b2f15ce2a5c36d8b7906e6081405a83e107c6090c4f38a371b5a26b42ef8f35001e00aa121c227128a25c44f88a4704860684112803b253523de113837311ed293e4918a4e9b8f2f941cb8a3117ca0e5c79e8c6918421ad401f8bb318aa2e5c5bc822718961b6ca35892318ce378c928830307d249ec31b8dc70afe47346eb4de385ea106c77f8c209baf0fa42838a9502b9371e7ed833b179a03a424885b9181d00fe5f28b35189625bc01f8b35062a2f941cb88571ab2319c6348c210b7e1ad461f94d70ce610ac1848367020e0874a359449209202140f68e1d1b8e291a518c9d3289100fe5cb8c3f007e30824d7d0830061041e00b81070019204e40983f719923dcc4444813911a1a6c7f546eb85da081455445e1886211e205acdd7064102ae4c78995129a242c46d805b1a261ab42e39220810300c443785cb09d6009c55687390c4e17c4336808118c631bc62d8c01188a31a43c185a3204e249a040c0310b9621bc31385f709d6009c436873911aa2ab42f080ab2d7a172c2158d85016a0202055c0310b96189c2f8866d0e7213ac0558c3f1876310c61e96f5209502ae01885cb0c4e17c405591ac8d1b185460f40ab8e723cdc33684eb0d1a1ce462c80ab18a9) (ReplayFast.packedGroup 6 0x448a111c08f0116116c111424f805646d20f4c7d90d7d068e1888df482f3015c058d6c717dd015e30c8532805f02c43d387af005e015c42b80e10efe235488991cb236a2f648f78bd514222f72058c7a70f624694017805702c602c43d981cf2bee0e342158a5927ae05e46d1847482c73cfc02b40f180562d62070c057005e02c45ce82b50e7a02944e9839f0505029659a918a80af1ebc00e802f01621e9c3bf80a501e2058c07081cf00ae1dfc3d3801d01621ebc01780f113d6038202bcc5b173a30dc5bf8bb9182a19dc176837310ea015c66a416381e200bc3d780b10f4e058c070cc6f173631645db8b7d159203820b1c02f0f5e1e9c078801d01621dfc02a81630346226c5248a4714963ab451b8f2703d22e3c61d8bab16e20bb48a141e99f6630c4616824f17e1068e00e90a882c7058c63740f1834607a420a80a5005e02c439e80f104da37b422f426d8f621bbc9eb8fa3060e09b44294307909646943d886ef27ae3e8c1e6915f029a2872136c989062103c60f480a5016200748d287af0dde2124a3b80f10e7a17548af84bf010a031439e8aad10d211cc236869c83d302940d181cf8e7a0d6c2658df328ee012424e41a3805e1ebc00e80b1234a05943d3877f039e55c4b798a53147a28d47938d512c6a19840d188951442106c20c8a5114de2afc8e48bc4839f1e9c8d2802f016200740b287af0efe073c6338c6f18b230d45648bff03d2310a0e7c3a302c6073c5cb8b8d23b62e1c5c781e98d5625d472d41cf83d22dc45bc81cf16d107a6b6981e918522b5c5438b1f18762eac5f987db0842108c1368679060e330464d8e2d1d561382183c2d707c24792136c42110ea249c7708a3d0b3e152c7938a51198107a60e78bf717e21f6c08341cf9342168c43a8927146a28fc3ed87e30fc222546a889dd15be2ebc36b8fdf0c5e49020b1cc69173a109c5bf40a5805e2fac3d3801d014a2f945f08bdb0fb62d9c5d08bd5044e2f6486384e31de503861768373253d02963d3802f0f5e02c400e877f04da073c2538be501c22fa45c28beb17c21f6c5ed8bd7158629cc5b38ba102c61b04951842105da089c1b98ee1262e249c51d86e70dca152c4db8ead11be179c0528d2e81c31e9c3d7802f04da2f9400e877f01c1073e3d38be50f4e1ebc058802f234a1dfc00e826d039e1bbc39e915f0e4207a40f38307082a205c36a43078efe1ebc00e80e181c22faa0e7c1cf1cfd09b61ad88d52395073e5f58be92d321b3ca4c8877083e506451a87db2d29058e5ed85b917ad00be0b1802f2d55058e017885510d22314a0d40df918a215497388b3116e1ff46ec402f81be21548d286ef005e214c9269025061a1d8a017c7a70f5e037c27f826d10aa02c400e91a50efe1bbc42885cf0b9a021401787150bd217b4437838f17b246d421d8163039e110484f41cf88162c540e7844907b9073e42888bb06de3eb42c68e84805f037c27f826d0096469401780e7071e162a017c5cd0b9e214406f84ff0f621e9c13685b3016200748d287af0efe1bbc01787170b9a13bc2e7808510a221544788bd9087646d40b181cf021a0d749b4848f082a1104b4c84a510da0d4c0fb824d094221dc51a89790c2a0c1a250cb8f178a38f425044a58b6a22a42cb851717ba12943548bda894b2cc44e1448f90aa22d443390d8839f21540458449116a22ec433882a82c71f4c3ff87fd29be00440b18bdd2d323e342d18bd482c70524417402f810a2154058801d234a1ec43d7877f0dde286c434872111e22f640fc81e503ce10ec01787ff0ffa229c008836f283a5a645ee845110ee28ec4b48f49177500be3be853b011a16340e789810816058c017866d031a03242478673171e3c3c5e2448f971a3c3c5e1443badca310a017d4692d8600bca58426d966a1cf42658049093a37ca06fc855016200748d287b10f4e1bbc06f88c504da1cf44e984cb1be60e648af87210b9a039c0f385fb19f605fc62e84a50a1a4d4427985930ef909b606f88c52d690306060810e81bf215400e91a50f5e1e9c3bf91cb0096037c87888b50fa61ff4521849b035627340968f5f04da306460b865517dd09b6025826d23762fca136c6150c3a2d44096c0e70259037e42a91cb009602c43d786ef082a0b2c06f826d08624b9c21d80110ffa22cc2c6877d049a51a47ac885523961dfca588f3d10d20dc438a84a1091d130e7e78b408943468c1ed897d12c625a4520832310fa032433685fa860f2e1c8d18bbc84db21548e5804b0596037c05880d081bf21548d286ef01ce25bc43487170e2a409430185fb10a217340428cfb02fe06140fb8c5d025a09b498840b181be0c14183808510a2469405880eb192102c605888551f2646dcaa1437d968e2d9c1bc8ba081bf02c442a87b10dde0df406f84a124ea130c31886ef0422510469a950b0471130e3ff87fd0eca004422283ca8943037c1be80b110aa130c936886707261ec400e86ef10a603bc25084fb0c6222d4459877d036e151a261c4c30726135cb5a44fb8dde1ffc3b2823909f618c62468f9289f708440fb44d789860e4c06f837d016221543d887a7094a135c80f890089af1e9c3d880b110aa0df42618393094a037c02484d721424a1a26bc0df009202c442a93c7250d130e87b80b0894b16c42c3901f278d123656690490109)) (q (ReplayFast.packedGroup 6 0x172c991906d1136387420a89830a621eac34786691672056240cd69117d51c6e42788ff1a29101e20385d19ee6101440c44078b3e256c36880eb080e17e438d84c50ba1256e2cf895b0be113ee37984fa92b7133450148198d363dcc368821310320cf44278d15122b131439148199ee6084c34d86d10bde245213ec805060620647b986911102084c13e833d122b1c8c79884fa90330c0c2cf8da90da21f0c07589912af2206442949018ce64bfa46ecce919a91c8639087250de61bc43e487bd07da05345af48a98c4a03c2453cbe117c65bd4a084895852e0f3a3f6c7df134d059e1ea83db0796073a062c0c51ce503ce0798b6d184a180c57640f38db613544898a1519ce25940798b6915aa2ffa079c4e30c3a03ca082c10502cd1f9e66b8b4106f22e023b3ca3b14923f7c3f64763aaa6140a38bcf55188e434c5fa871718a1140e5d68bb10dba1b045a1863500922eac5d7850317461cfc68e8bb90ec6279c51b870110ea129c336849d0be11d8e5238925174d1b2e3fc8bed21e11b0610086cb0d811cae4c790788d974f2c5d046c7948e2492360c20117622eb436e8ba3175e2e844b78bb917562e9c344c7e51141080642b838f2226554c10088c31eaa2f545f08be317ba2fac3f288a117b118d63018f6e8c230e1c8c646038fce21cc3d886510c6a40dc46791030d9636c43638763112a1a243958f5509c6187472386c113e243cc30186108d8f225434488730f62194431a8767206e1cac39f93cb1a3a150c9cb86c10d8e21243f386cb1b620e0c07d82271a5e25c475681a11492434c44b489590e61ec432890370726225400f8762912b40dc43987b10ca218d43f384f5100218743604801919e444c08946358c6a0fea3b3c76707f51f8e1768205048626b42da81a08ecf21cc3b386c70d5e1f9a3b3c7e310e61ec43b386508fc721cc3d8896f0ca11ec63f3861707f51d9e81b86c11a3a1d8c30e87e68e9b055c654472b988e1e2462947159d5e250a308c85d0c2118d63b3860d0fcd184643986510c220e5c5ef461190e6194430887e710aa434c43986c710ae0fec7338a491d523d5481b9187003e2f7a308d037188e3d54439886d0402230c3b186c721a61c541fdc3fb18710e0e3a683830fcd0fee3c48c3c87070dc41c1872b0e9a1ec43f186511b620dec36588010602186c30886170ec61d9c31a918d01d20f541fd908d259a131c1b385fb082a10dc33686c71a3627ca400c30110921f9c400918d01d242346438817898e17da400c7e70c221d9a3f3cc1f0f12306a3f1c7b10e560e0ca8093cb0f67554c08995428f631d3439595011b621a241c08651119e0dc41b98def0d951d9e606878918111d8e5fc878917e91d3639583712a022df43a68b9b06e60e04365865110ae39623a6cb7d0e560e0ca80874d0d960dec32893cb02265632219c433086a00423a6d50107061cac3a6911b0ca11d3646791128e573dbc5f4471798721c564508c1a869b03a41a691dc87071c5c7b787150d961c5c3608db107061944aa995008d131a245c847178e2a1b2ca808b7d16ba0dfc1c18b9b17d219444678db48e2b1c545be837916b91c566d883790d832d5c3c48b528d7f1afc0d680168d7f59d40d680188ae300c442a8c5b18b215c479b8e011dc11aee42485f08d3b211c892467d9bb61fbc46e467983fe1c12330c58d1b0117a60d9810c8b63413c04241cf839e43a21a8c73d1b9d073eafa81cf06a2166659a863109961cf40248e750a2a14442c28563104e4ac46e745638996158c2d88dcf0e4a01b469941cf979219845e683510cf22f4c3ed8bbb0bd2012433e863109961cf40e788cb0a2a2f2c93e8bd10b321e0c774467d977652c42f4c3510bd22f1233cc679118a2eea33cc351178218c4a068bbc8cc30d4439c8bbb119e2f0457c8b450c3a2ef4318c35b239513ee378808486a32f145dd84fb12de0d42301c849034113ee5e28631173e2f045e38bc92be22ef45b282270c063aa46e186190bfa2d1427d8bba8c0743a45e986030c6257c45de8b6517821abc5cf800117a2202c5e48bc7157e28ec524906d0a86007c424837107262e0c7ac955f0342160412146318c06215c5dd88cf21e6150ca584603979249445e8860317860c345dd4603979249445e88bd3179a1f6c8748bc50d562eec44b88cb220643fc5248ea924f917b609c891489f72f4c5e386db072e4f2c5e692510fb62f446ac88cb09f6444c5cf8f591ace2d922f4d0e7072e274caf945e790821cac1a545d19a2a0cf22e7d2d909d5167e815821102b9162e03b87030e0207fc1cd454b85964fbc11c4547917a2432299c15d10a509863a5826089f7000452740bd804e02f208bc379022d138642090b089571b6c25544d780023202252c0270e991286013965e891f172c3b3411d83620472239c6e30fcd117e0a99380889329e4abb443b9e160c42213c3011315108e2e589de883f174465044199df60c421eec30912b50e7e2e691f6861b4d6c275415d8b9a0c32071c30b02b902160718084829b0534042415382a6021206ec0dd0109036e06d808482b3056404240c5818a021205dc0bb01090c362e78084816f02dc042415d861a0212051c0a30109006600c815c821f00640874017802e0572086c01702190c1e8d28d5484db09b46aa42838c3e2d72136c7af005e) (q (ReplayFast.packedGroup 6 0x2cec579873325aa139c27287df13122ee44b58c3721521f440568b310c9238a451d8545015e27a429280290bda26aa4c4c6db18de4f2c63487931311118e61390d5142a305401f8462931331bc61391510bfa53ec01f81cf0fa24c824bec79318b6279451a93031f66129c61b8c8f006125ae42b82b50062172c2a192d90149258e2e685f50be2039c65692d28e3703a438d48a7844e0dcc10281a11d4d21ae06e85f48a47215c76283092092057413885711aaa148a2d2c1af002d1676181848d04e2331c62e45718eee1dec2c7853a8a47400c26ec3cb087e10f4008431389ba175c189857109ba0c4c05285d700624be461490ab0a4515c60188c3489bb13740a78c0689bb02940158195029e00c46098c05181a1e0c0834313814a0c4c26e452380562ba43c1897c89bb175c2dc80a50056065459a8c3d09ba310c3c186771e2a28d46a891b30a4615c45c585a50dc63a92291cb35005651dc45344dd987a00ac59a91b71886175c3c186771e2a15c451d8ea92b150c4e355897d00562cd4a218a49148e3aa451b929d2b410956275825511962f6c2eb939109d609544658313014a1aac8ef8a491d5250445f0425589d60954189cc2917e616e459a886b1875095612a873d10410956275825517e245343074255a1ca02940ca86ab112e292475480cf8c1a195a052c96318c631a46378523147a3c9c62280a509ba3002052cb7f019e2e746318c690a4628ec75489e9132e31440a78c69014a2ee4a768c5a829f0d6c318897528ee2352067c523146a25fc51e8a011e4e28ec4f48b3b15462bcc6318c69032a2dfc4b58c510f02342c93c896318de2fac954906303f207f410184850a8a401c0e78255188a2624b33880d0b3a033c2eb82c3015641e2067cc4518de1b743c08b3b15462bcc60a814f019e00c461b83130d5a43aa4c4c98918d125ae634896b1802148c51e8f2718c606544b18c6f0f06262672d8c4492d71cf45bf852314763aa46318c6918b653b473a8bb88a472cb460a896312d6148c82c89758c62274c46a83930092158a291cc6318d22cb44b18c6f0f06311460a8b3b1546065462880ad1c5e30dc33686850d06172c5bf85f1094e41744f289e71a0a28346848d0b14a2599c4068517120e016c2ce89551356148c0038d13074650b24b5cc6912c631bc631878312ea25ac6224975965a258c60a89750c621cf41ad819911a925d65968c1518c631a44b18c6f0f06311462887c7015a38bc61b866d0b964a2c2f88b9d17d6002c715839710de215cad5496b92d6309a4b1cc5b09d6118c5f58a7512c511de465839307fe11dc23f81a92166072a4b1cbb918c631a45bf8f7727ba021c0e7448798322eac6148b8f13222d420ccc39710dd06561278cbf12ea314c0ca8b550c324ef20cac24f1e6e06540cc8963072e121a4bac24f0faa3cdc0ca897512de2f8a4bac24f0faa2d5c1279189197d256e371931683333cdc19684eb0fa6256c45e88551d22151c1d4897508b6267462a8c53185a30745d785bf1342407c043920b05da26240cc89a713152626043920b18a631544028989134f24c45ba49a1933a3074196895b1876215445e861921e62d524cec32d12b621544b1824f197e1f5460f86191a222d5a4c8c5bf06ea0bb494749839ee633ec14e8c7c92eb260c4ad419992ea32fc83786210331262e39e8989988e31243ea8c4a93070cb43e98547086e258e5f18be50faa2f82346cbdb0ce62fa21a6c39506990cb6196896312ea260c3ea868d197d260e4ba96cf197d25d65fb87d517f1258e19680f117f618bc61f432d8fa61cf479b89632a020cb46258c6916f231544ba8bb317ca37840e78aed1cae2e5a4bac32d1e6e31a427f8be4865b1cf4a8089631e6e0cb46318975197d25f63068c1e92eb314c5bb873d1892009c61780ad147627a47648b951cae2f8a196c73d12c63cdc3ea8c5b188e2dd40138c2d197e02b451d89e91b320cb4905496398b2319c3ea8c6092b70654634492990ae0c246b685cb10ae3b149268c7f02b20f7433491a900223ee479448ff8b1a1df2430c861110e1994334858d002121860ab8cde8a330f8428c90b4903321442f846a5a4761a2a195cba1170a0bb440c8be70de61bc442686d90be217dc81280c901ba02dc07a88610d4a1c9439e832a8d4b213c3bf8cfb0ad21b440378be9052e0f443524861908e20645f386f10de621342fb80dd0e1e3cea40ccbd91032132c30d8bd490331bcc378884d0bee037430f8b468e371b541098d7b0bee0ce42628d148dab0cec38d833e855f203440a8285055e2382206c6a90d5e2182001c0d9000610322e7ccdd1d5637022b1c4cb0e7a145428885850ac50df601885cb004e2fac1be8ba11cea1cf439f85cf15790df61a086d514920df45ec46d5804e2fac01888ff10310df6018837d17ba323c6b7437d93d20d045f0802717d600c4253837d0cda17bc3488bdd17d21abc36a84cb097a2f7c55e8d1511fe291c51b887907aa0cf40fc8d4a8dab0d040188bd50c3a044c5a3437d97c200c42e5928b1d523ab41a085cb004e2fac5a3861d17aa12f42fa80850daa2eec1be968e8dab0c0c1a085cb004e2fac49492750daa05446e383cc9253159c2ac895b22424f3a36ac303068249d4037918f04ca2d1c5b3837d0daa03ec494495b898e13349b88bd491ff) (ReplayFast.packedGroup 6 0xc540018054828b1bbc99340138db6306a001c027017e36b451b83db10e60bbc43c866d065e428c00180130b4e0c8c6168a1701920512009c013004e28dc1ed88792062000c61786ef185202fc8518873065e169c1d884cb22d5000e01380bf146e0f6c43c90a3002640c4439832f0b4e0f6c51b8d4d150e2b5c43c867b0bae38ac2aa861b12f636b41778d2706460a34483890312aa24740eb89ad0db2076c1d884cb17e608243198002841325ec8b4875104b5075e31e917f03ae46c20a2c5b50be9004e0138a3707b621cc0a28013185221e410488c70d19082601381450df628dc0098c291c5618d43f983db10f224bc336877f12f60bbc19983af082a468c1268777108e08221d7c027116a22e4424858d0df90cce3bc8775049a211c76a83ae84b7443c1d94013804e051437d80bf0c3628dc1ed82ef1c5621e42c08d4d0c6a1554851867b150e1fcc4818bdd150e2b5c6d6828b17560ddc677922b0025051651b83db1c561e4c0a240bf84b6029c51b8e2b0c6a07dc4bd877f066602fc3c98c39097230aa104c20911650cce42a88c31c061fcc45a8415036e468c12687790b1a0cca12dc1f7004628dc1ed88730fa1082645a8415036e468c22d824d0b1a1de20fbc0231385074e45a940b0ffa126a0a2cc3f1a9a30c2053c023146e029401381450e72029c05fcc3f097230c2053c0a7146e0f6c01180a509fe21e43368873004e0cbc1cf80e31c5615543bf83a3062a102c42b861b12f636b41778fd3048a41c4377863b02ba088c0e980bf06e20e3c6a083231fb20ec40648907099a25542b8825b049a07b41338137075e01bc20a818d0ade0dba05fc15d0dde038c01381f71aaa15c405f84cd06ce079439141f7849a07b474b83ae828b029c01180a509fe009c42b8dad146e0f6c4378f1106e22f9471588791a4e3f4c3bf81f9237e41c2053cdad146e0f6c43982ef1212029c43783711c5621e469383230efe19b40fc80c90e3e21342fa8676814f029c0118a3707b621cc4ef88790d1a2f72053cdad07b60bbc0118909014a3cf41b883230192349c0fc8d41118a16ec013861b12f628dc4398e2b10f20a343368555065e3f6448388e90bf617d449c892b0e1a16d4428815d135a152c10481f7049a0ebc1d9819b014e05146a68ad70c5630ea484c02310aa02923f3c3150fce2d8c1ba8b3e8e4b08145b846fd9d0a17c233bc031065d186e58586771626186c5998dad0e4a233c37e8d2715f6081459187390c622be45878b170c3a2bda392c61b166619dc5898a37165e1c945818b2f1b5a28dc1ed8e2b1fa61dfc3c98b2b16461bbc4848d2703f24c9c58d8d4d163d24261b98afa8e4b0f6c58f8d4d1c5621e47e98b1b0efe1e4c3368b2b0b962c8c3778b390c751bf637e802316751bf64b78af706fe2bea30dcdad00a201340398075009e01c430d895715262bea30dc85d0cee2c4c6d68a3707b60bbc1d1861b1636172c71588790efe19b400285f501920c9c0fc93270e4a1bbc92e461b8c3616fc58b461b85de26b436c86fd0cee2c4c1d884cb0c351bf61c08afa8c372c3c30d8b168cef28dc78285d70cee2c6c48480311665082637e8208940712f404185f693d705641e849df804e029400249cd814a44d24e1c027014926de0528c6c889329e422491910cd1269e0ab8cda894b1bd425249a1860252a24ced1210429262e2ff845b0cc5027e2cf85d1013d22462cf84cb0ba217e427d80eb0da2360c4484989a4de22223e8c7d110f231ba0a5ca790316061c0a58539018d248e06e85f690ff006c37b85708c77038cb0844bf94f2056433491d110c103e607c889688c713dc61a4251a14e2b4412886ab0fb213dc616444799561152189c0cf088d09566078fcd1819094661886ab187d038639e802f0dde0382067c0cf1f25051e78a8c1e81f3051c5ed40cf819e1cf418986ef04a200bc018871f0e3a132425f90550ae2470c07c808f1d09094606783130dde1cf4017803101c31c7c38e8a57099212fc2b840cf9f26094439e80e10062118c052802b1e6e13d40678bd7187a09545c744638dde2c943d78a570e3a21fc3bd40cf966a00c48548251014a477c5248ea9019e2f5a128c251119640241f793310f8a1b440c282b5a74e25da128c0e1046301540e740e184a23e4a052c463056a1cf411880a50dde038438f871d097e13242d6863b14ae00c42b8463b856a118c11880a50dde1cf4070871d097e132438f8d15042618ec9f58bea81c3118c11880e1014916b6377873d029e1ebc6e74231856a118c39e8923173a454426589d3046249943e485151eba16b42a84923856a248c5f5497d93a6132c318873d1c4e144428a85ab104e4ac41a8446388c62faa2a7c3090a9e145491d85ab0d160f7421f801088c70ad48a88463173a248c052897d0e9e31ba4bec2b508c62e748a88923014a31a462d8b7f18a2081462287931b1a139466c8c37147a38ac0e7947312d738cc347892892471cfc46785ba8fbf215c68844e589ca02b22f6c31110a5118e2318bea89cf0e54018842301d237f48c644e5a34228ea231cc5118b61b6c15a8c4516fe18ec9e58c69014a248c637879312fa118c17584e5043a089c5dc885722263dc48c7915089cb311415a8c5118b61b6c31d93cb014a248c6378c690f2625f4231884312fe34843a58c2716fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c07580548f63212c423917904e2126c64284b88ea300d442b87470cde166c5d9850310aa029445288491fda1a4c4c58751039e05446f1475190ae2154337884b17420d8402a403590ae19bc2cd8bb30e8e140c42488470fea00d49868a9d267e14dc349815b0cd1024e00d89be806b013401988570cde166c5d987470a061fd42b6891b175a1b6c42a80a5175622945d388471752125c339803520fa1dd40b2877f10ea4c5c51a8d5112fe36f415d8649075a02bc0cd90b8806b00cc026885717562ea433984970cde166c5d987470a061fd42b68bad10aa02944528ba714d6212c42385170a6a14ac323857b131a25843ce8a47147e36f443c841509fa0f540e7934d006a024a3a3c85717561c363378ba706b65aba37ec08524ba19de42a88571096211c67e950b1f41166e337885710aa02945d3891b10e6202c2cd835b174618545d5466f90ae2e9ca128ba486470fa454a42ff80660bfa0f5c1eb03ce0c8c43f463b989a4aa462f4633a242156c43f462b90724fa4172461b9cbe4aa22f4c36b0bd20d9a2f2c1b114851786b218bce8b7758cc62d45b798da2f3c62b8c4d176a1b6c24845ad8efa163469e444798ca315c6268b7b18da2ed43ed822708362272211c02707fe2304223437b8f623b7203fc3ff12ee108c03f403980720dec2d68c788673231c013839107d20c0c6b584310b6e3f8c0e38019002e036c19c42bd857a28622dbc3e90bc116b60748391051a37fc2b7908d098e17dc0ae8f7f0bf633ec426833b29f6156c8e1866d0b6a0f5442f8a25146e16dc17a85ac8b6f28dc4d68879213516b61ea83e910f22f422b7c28d292d0dee2b78bb717560dec33686730e8e4a2c2e58ba886f72eac2b78bb700723bd41ea85ad06f515be5d5856f0b5b0a3485b456f87fe0dee5d59497216d00e601c837b280d00e601c8b71051a2c02211c47f053a25da146cd1510a203a4146403996c624dc1c880e929f6525c5b68dff06762d941ea829f211a2df417a8423098e2dbc2fb85fb0b7e21340ae866d0ad2156c108887923862dcc4e78a3a806f1ec47d9403395be00cc56740358fea34d2019c5ad15a616fc01b8035007215bc575803315de16dc30589b9137a26346738dc30e661cd456d86d90dc61f4c571802f0b75177e02686731f6621e43238649051e15240b587a08b772b5c3ba867327cd16de3548ad6806715bc57585ad15a616fc01980350072000457385df0b762b8c2db8ed28bbf000457385ad15a616fc01a8039117a2bcc85485df19b916ee2b78aeb0b5a2b4c2df8033006e00d401c850f15b6370c2dbc9f7126a21a430588550d6a2bca2d6c5ad0ade2baa2d6c02715e62b5c01886150c322b1c5578ac327960e5c1868ae713a62bbc27b8ada806715bc575803315ce1cfc2d6403395ae00e401b85b715b6370c6738a4b13ee24d40198ab70ade2bac01a85bb0c1618643548aaf15a60e544d745bb8b7e2b4c0138fbd15e516de2b78aeb0e7a16b2019c56f15d600dc01c8adb1b8627c44fc89e711e600ca2d6cad70c2a2b1a019c5ad15ce2b6c0198ab3120a3b241bf88f715861e4c5578abb0fbe2bba2d6cadb00662acc482837f11ee2b0c46791f28adf185c56b4555909a152e37986f1124512e653c8e17018d102e3da8b8e875f09c41348153029214bc03742d98116023426e8cfc855f1ea400088cd1a562e6416c82af11150b660008bfd0002233487f95d118210abe466800105b231341578b7a85b31bbc9a742af80020fbc5e7880b1c22026446690ff182216e417782af040a0b64193ca151ba90b661578001119a43fc1f783d5184600045e7820505de30442db8a1512ca179419342af8002387a04ccc31000230ca04bc1cf012e29245238ead017e388204bcca7114a225a026c04d15f502561f7884b164232344454093879a01d60a6806e80e71e0c87a407181c612f440c405186124eda027c85906022c42026cb1f009a0ebc599404d963e01341578b0e809b0b6459b840b167622f401388ab163e00045978097012a026402687d3032a151c74886a7009e2c4c33789db0efe222c6a3806d19f21de41dc9362809f0b6459b840b1676013400081951b262c2a026c2d9166e102c59d88bd163e01c4039804f00ea01340288f2b00022cbc4088a0f128e3aa425c89570db63acc581911315ee36d427f88c9012512e63188b130c1a2c5a205cb1f00e201cc0278075009a014479582d9166e000459788930fb620445058d5108162c8c067809b0b5a327c58d440b80e201cc0278075009a014479582d9166e000459787db1022282c6a88a0f1d5227a436d8dc11d660874581840b15fe008c7648b070efe4024585440b9d1e12ea16cc40b162e0b64597887300e201cc0278075009a01447958b1f09722c6c4558027006213dc0a78b228973025c04a80990ce61aa44ed877f0f061e4c5958b230dde0d443068b1288172c2c2058aff119e01c4039804f00ea01340288f2b2aa62c0c1b9822705b24f2c2a18af7162e212430980fb162634bc31889710342255a205cb0b07620b6616c8b0e87630e4c00f43af8c2e2c5a199cfe30d7d0c8e2ad877a85b32c7c157c615162d0a3625e85f68417075c1054285810a17d212dc6ef003a00146e7420982a2218209cc285055e0b644ac89a31216149409c86ad0c95076e29c831083af) (ReplayFast.packedGroup 6 0x2be405c43e78046533a1b0c0310112131406b8847264e083c109885502b208c20fdc0d70112211c993820f012600c442486bb2826131405b85f481af024c044803110924e6c35d9413099a181a04bcf511315024e044803110962124423801d028a024c9cd8b39154a262c298806f012e03ac10884b91c2e126c840409780620224424801d108e024c9cd8aa5131614c40a2806f10aa08541188ce302a236044174093811200740a288551096084c149820f053e32ec4f58230811300c442a885710962124423836103f6024c3fa84f1012e1eb4044898b2c061deca7a81cf23860a54025805507ce0cf476c894f010902261b081fb0126178c3e9808910aa029442588490ee2035c0ab83d307a210540db83d50cca19b44f98c59184a51ec6278bff112e3aac78e40d783f6024c3b8844f0a720d8404b87f70062215442481cf0bee015401888571096211c042820d225d025e1b081fb0126178c3e98089006200d442a80a510ae212c9cd96710a62113c3b880d700de261495780e728461a9c0e7809720b62e2c5c38b93074b107c524409383f60d840188849108e0d5c1d2939b092e262c3318775091e024c83d4497908e07ec1b083a5283e00c4424844f20490e964258849108e1eb4555877726760a4441c8e6d106d0d5e018884b1092211c8bc934d11ea507c0a88861030e035a0fdc0890062175c42a884b1eaa0e940fd8c4318762fcc61c8d1b187a3c741ab89f100b20e4c5ee43a58112215442b8849183a307c60d8c2527ca0e9435386d313e2195a1d2cc1d10aa00d4052869f044e2db20fdc089074a07ea20fcea90c3a3c745a943a590aa1c5c31a80a50d5e3d5401a83a5039e107c33688751dc228ec51a82171aa2128220fc63510aa029435780311092125c20f9322892f0134019863510aa02943578f55006a212c24b889b112e10542508a3b10ee0f541e5857f200e4ca425b89e51a422ae44928a8f0ecd12de02680330c6a1c0c55a82050ece2dda250c0a513d23aa43818ab903f224948038b75040a4ca224bc635006221540528849083f320c5244405a47621821d2c8550e2e02943578f55006a212c4a180551492291c10b89e91d5228dc1c992cf15710d860448855214e103c052818f8c2a341a0a1c03110aa2124423814300da14c48a28fe90942262c82985910ace3434538841f016d050e42a884b1092211c68f842d085e004494c85372cb902260188849108e0004275869103c2113c25086690f6e056a01ac857006a2edc044830d1741022642b8bab10ae00d45db8001174e21540528ba90d6a050c0e79635148e263424b891b0c2a48845d18361031e2e0425b8857006a2edc000891b10962124044840522fa3dcc6d0436190ae1c320a1c857174e2eacb578855014a246c42b8ba7006a2edc000814304122ea40438b8102ca2eac24b856b031f2ecc535818f175908261fc884b10922744104418f809a00cc36d87db19ba292452589e91d52245c65b8f270f2e4814179910d1971050e42b8035176e050c33693311741050e0198857006a2edc0438b81074600045d98ba714d6246c42a80a5031e0d845d4849702861ad466e8a4713fa0e945d88d390a420bcc17888e312a2140c8048ba08ad70d6c25b450397661f6c3bf92a71a2619721d2c857006a2edc0c78361092e2e9c42a80a517521ad448d800117663374523898d0c9204dc4238cad1cfa2eac3ba8f7d00de18542c48ba30c1a2e9434c84c70ad50d860008849108e13ac4e88cad0941063e42b8035176e00045d9891b10aa029428b8143006213ac29881499afe01ba0a1cba71752125c35a8d8f19b900d642b8ba7123621540528849108e19bc2cd8bb3175622943a38bad0a061b6c01a87511752125c33981430a2e3a1432389c9131a258448b8a47147e36f47338879074a1f4c0e7934d204a228a0a1c04d10ae2eac3a88ba90ce6125c01a891b0e8e2eb436d866f0b362ecc2818855014a22945d38a6b108e0d840e786b904d209bc008818f029241f403787d30a82399c7718a49148e245c51b898d1f6619243cf80af02d6050a0a4c03510ae19bc2cd8bb30e8e140c1b081cf0d7209bc008827104d22eac3a88ba90ce6212c0a487b110f20f541e68a8317411ec642b8bab0ea22ea4339849710aa0294337884b109228d46a8897f14ba062c7a546b99096211c3bd877d1fda010435c85e286c3215c5d58751175219cc3a3866f0b362ecc2818855114a212c4238ba100aa1ec41b08fed0ef51ec642a80a51096211c02a857f06c20e4c83e83370fa6200a3a8c03510ae1d1c5d6866f0b362ecc2818855014a2eac5d3891b1092211c3a887b10fa6399c5248ea91e3a2e8c3da898b0ef64e6c1348ba1039e007c1c980548f6b19bc42b87470f62166c5d985030bc6212c3b887b52a261f447d781ce8fa3215c3d88ba70fa62eac42a80a51cce291c42581d71702139c30c8b428f6b215c337859b17661d1c28187b10ee22e9c5d687d312362eac42a80a51cce29247548f1d1746291c51b884b0cda196443c83d507a2073c5d081d7003e0e4c5c047b18ea2215c3a3866f0b362ecc28188551096211c3bb87750a6214e43d8806f23820a4c14a8269039e1ed419e80548f6b073c04280548f63215c337859b17661d1c28188470ea21dd429c8777006a215434987b1039e)) (q (ReplayFast.packedGroup 6 0x73c248800b11960004273827f032a1d3c08288552152029442b84b90fb6302c11f85ba897300044398c550db612e211fc8cb0002139c13f81950e9e04140098613047d139e465803510aa029420a841b012a073a13fc855001642a4052827f113e139c11f86130c4a3062273c4e71eaa1d3c7e38c0a89cf232c00584e11f2a52dc39e914a89c31384244c6991ee635748b0423f919608fc270848918322d3431083970c1e2fba270d3f9111112262eb88cb0016211c2708d4700d601b4244860d0231138600080f1119600d4368802f0f8a061427083970805138667d8976847f232c01a8f5521be004c27083931a5608fc65644e189c2354a009c013183913869c28a491d5a0dcc66a875e89ab083c04944b99896000462744b78396024a13cc4d509c64fb430e82790dc62d5a252c6db10920684a14446998362e2c5a6803506ea1b6c42a880b014a123c5b6413998b2313c61a8b9b0db616fc95d40f786b6215400580a5107a04e407b439d96ea13dc5b941398d6a11a207bc35b006a2154052804d0fb63d7a026c227112e29247568ea90e62261c39a8841009a29fc5f78b4d06f21af47a685e7084203dc1ce404d844e138c5a48605265500ce019804d0271128602687a0892f0134865448f80661f8a232c033009a1fb2055c033009a02aa214c04d0066162a121c0330485107e019804d1bf50e6e02680330735003e026800e873b00cc026839c882f00cc02691ae881b00cc7264405809a23821f3c04d006613f21d8c04d24450df6019804d08510db6019804d221d0d8601991e686af00cc8bf4191806601340c84029809a00cc014433780661382196c033009a296a16ec033238901de019807685b700cc026906085830134019912a801300cc00442a18066237a14cc03311c5083e01988da841300cc0268c9a83f700cc026890e83970134019890a80fb00cc026807c829301344744143809a241a02dc04d00b5048e0268902817301346604093809a3262044c033009a3892005c0890126002c059c0d706f9025e8538a13081d002e049803101120d6c42a80a5012e1a4455e8031012e4e6c00588550d2201540e78269193a19b404980a510ae212c42488471fda4d3435c91fd19761f4c2f187190ca6196411c941d07aa331470780b3082a031c06e89f32dcd025e04980310112025c005835b10aa029442b80b9157a048c3679359170a00d442a8849148e2f845ef81a10581048e0188209029102e642480310bea024c00588551096000402a81cf06ae178c0ab95130d15024e0188089012e002c1ad885510962124186809300aa073c9eb80b90bea050c43093cb247502e600580310112025c049830d06b6215402a81cf27ae212c4d387eb085a004429b8415006a0294423866d193a4e6c54e933f2c0633b43e9877f15123164627836d16f9025e424868f1b41024e42a80a5061a00c4044835b0726007c20790a70d5e212c27389330016215c04b81cf19e200d442a80a501262924756968f014f0de45ba8b7309ee2de204bc0310726007c186835b10960fa48038143106215fc9cd85ef07a20a8410684a502b1024e42a80a50d5e215c425884726b258d47338415200e1f4c2bf8f868017022400580970762022404b803106b6024c42a80a5014e19b409140a78062367403688490be217d4a0984bd24ba02dc93a8265041a19da04bc03101120d6c049800b1b3a21540528849014e4f2c02a8bbb0172048c33680970be1048e31a887517b228d46a882db264502e639f803110aa215c4258847011e16ac22b8239209a44b405c850d097a0564132932d016502e62d584ed0b26056441b82a10165029e044800b0e7e00c46ce806900da215442580a705c6233c0248055039e4f5c4d381cb05ba00442d5893d1075029e018808906b6024c31a800b0e7e3d5442a80a51092029c51d8a3513d2354499186a7289e02e441640d797ba10345ec40b99b3a01a44248a032476388c3358417024617bc2c1850c814f212c424887510ee19b41ea9699080a17d2049c08909d600c41ad803510aa0294425884918b251ec627919d112e291c0498b9b03422df2049c4e72dcd002e018808906b614a442a80a509d600c4044835b214e103c3579443148e28dc524896913d21f1ca8081951b3a01b47aa8035109621240498ced29b212c4770887705da4f5c33685f10bea2184253800b097a032491d80b7072e0994438816708ca0a940fc83250e0e0dcc5b9409390aa13ac018835b081e212c2738a12811300c442a884b108e022404984eb01ae02e43bf87bd05460a5c150946f014e0cdc19e886507263ac426286fc814f065401a8855014a212ca6781fb07a2073c65380a7148d07ee42a94cf006a029409b81fb0f16073a0fdc855032a0294425884907961054544866d249221540528a910eba29247548195151219b45058849108e00ac2fa839f016e02cc10e8757197a44f205cc0d7012613ac0448031006a2154052884b1092211c99381f904260a4c14f81fb0cda02e438e8739065a5af4a67946f0bee0f441e582ed019248ec20a802b15222a244b28783064a0dcc5bb40b983f6035c0448847264e012c14f820f05260a64109806d012600c442a80a510ae212c4248627098a17bc1b083d1018e073c1f385af10c602e483a85d3022102e642b8849266a) (ReplayFast.packedGroup 6 0x172c313952d098a375c1888d73018d099e0ab81b71c4642042e585ef047f00140e6c08d1d623c24378812e83271bc437989ea82730dac1b4821d0d0d04663ff87fd17d9040e53c81590cd103fe3c8878f012503de6208c232cda1aa40138c3281e3298450640958c9e192c1ab8675024501e68568b7b1e822ed2033c5cb10c100d646084310129007e0e68035003e2fa201ac01f17ba019c00f94030016007c0e6868d17c2019c42a8035014a212403c8b8505da185413f8bd510160d6c5ef8b67040a0dcc45381a104860a1c05a407980f20734005885710962124945918f01d2062c2fb8113098e1a8a03cc01f00ce01e400f8b4680f318645ee406797b2007e42a81cd00ce306407f840f003e300c31080cf17dd007e42a800b039a02940338c25183242a460e801f022a03fc07887db112e29344ee8a4b1e4e2924756840f01ee28dc1cb87cf182e29fc01a835b08fe2fbc5c585a312e60bb47f282450caa1b5c3cc849700f2064c1b9840481ff007c03393cb2a8620045c580f7003e019c60e803510922be439c8b6d0342306a07bc01f072e04540e68067184a2154052800b0f9e307460b90a9006a21244238a4720b6226c7d38897039e105460f87d30fb603c446780f707aa4f5c1f6887920fa28d428b85590ab625fc32385f10d8503de42588471f0e09a484b83cd08f23f8c0e3907d160a01ba00fc06710aa029400590a9006a03dc5c5839301fe233c00f8a4720b6226c0e7841507d251fc77340ff969a073442a8c19081e18bc5f78975019d007e51b88cf00ce03dc5c58393039a309442a80a500161f3c60e90a9006a212c423801f10e22db439c8227009a1a7c3e9887510f21dfc1ea84df0eed03de0338b4d039a309442a8c190016307460b8035062a0dd407b80ff146e18944808c0306b611a420740ff80ce307442a80a5001607346128c192152291c44b87db1842305c01a8b4b039e1f4c44d84151096211c7d38c1f1f0e0bb418a87cf16da295c4fa8c1b040a02d41f0824281ef18a4033c1cd00ce310c07b831510aa002c01a920917fe03fc5ae93cb03d2292409c835b2d6103fe0e686191885019e07b8855001642a4248803505da029408c85bf1a72040c11f885d04ce019c1a180ff01fa181416182bb19ba376c0fd88fb069e03c430a802109420d6c39c8af91691128601a8849094a4f2c59f84a116a512964248b6917ea128647b81a112890d3e42a800b215200d45a884d315f22dc439c84a518710b0e5248a47122e28dc4c68b270dce21d443c864705320f8c1f085490245019e07b8855001642a4248803505da029408c85bf1a72099c1a7837316e216fc01a82ed10aa02944258b4b039e0b0c4d6892d122e291c4b08a3b00cd0b0e2df8855001642a405282c31372291c393860a858716fc42a800b215200d4052884b146e263443c864907aa04dc52e83cd1492105475689bb05850d3e07b8855001642a4248803505da029408c85bf1a72099c18a884b09422d2c0e784b9146e36b44c689ad1fca3ecc43c890114ce1924323854907aa024c09b8a5d079a292420a834e897325c44dc8a470696182c3968e66894303dc42a800b2152124401a82ed014a04642df8d3904ce08fc42b84a10db626b44b893b3069512865438855001642a401a82ed014a16fc69c8c3906b62fcc271860b137226ec51b8dad131a26b4524887510f214643238cdd0a920f8c25042678206124411f80f7023216fc01a82ed00162124423866d20e219cc2fa85f116a2039c25384b9187200bc1cf84cd0ae20374133806e89731b6c50a87251b3d040e07b803506ea03ec248823f023216fc17688570c3218745f9835b18721b6c9d989ad0205124661d861910aa029461d81190ce608fc2df800b039a42a4424884716aa18545fb835b2796311c01587931dc215ec57487d30a2e1dd45558ae50e16374211fc967286a073442a823f0df6517211fc855019e54a208cc00b185204640058c2918e207340058c35185221540528c2d06b630ac27b8c31279618645a741198c1a301207bc23f039a215408c839301ee310c30a861917fe2d7423f831281ef21540e68119092203dc30c861d214e053c5f944918626550a07bc1cd10aa0e4c052847f1dda03dc5aa447f9096212494594fb01d234a49ca43fd829e033a08cc393003e0ff45f9861d023220045a843fd8c2a18643d98b48847f2e3c11f8f672796114211fc855039a2e3c6768615170e053c9ab41cd90aa002c8548035014a215c000823f10820bb417a81cf010e07348ed889714923aa4b74423f80022154005823f07fa112e05290a92d22292436189172a86033c5ef86db17c10ff6000823f17b209fe42a800b21520294b488a4904fe245c5f08bdd0db618545ef835b17a90d3e4dd8ead0dce1b9410780fd05870d3c305427f87fa2f6211fc00110aa002c8548035014a232c273823f08961b0c3a784e1032a227c5248a47149627a475489fd1e4e093c13f8a7f1832305c60e8c1b183e2c9c2e3898712a61e04472820f1cb61caa13fc24f032a112c41f827f0b7e30a46168c2f13521e0482e92790f460b0a173cb8b0b7e2e3213fd6df188d08fe27388cb0002002c42a80a5108e09fc3e981950e9e437c11f83ef099e2714216845505ce0614127847f0fb60e5c980423f90aa002c8548035014a))) (q (q (ReplayFast.packedGroup 6 0x118a168c8c5003e35ac6f385e51bc1059e0018195185e30c42518c2b0f26118c4398c2916de007c18a899717b6279466c88c51a0a28f468582d11fa64a14005824d08620f540b390f30cda0f3c428924880072f6c1a28b8d000230d423188c31016007c2888b4f182e13c461788ad1d6a1fcc0e788b50006105491444f1868a2e345b78511169e0dfc2518c2b040a000461a846311861b746cc89e513da34844b68d27039e13c46f084e3185a1f4c7598ba88a2325bc23143458a221cfc5f884631186007c60b861d068a2d3a288cf1108c7118c6144505840a0bb41b983211ea636b43cf82428a0701b4171826910fe478a199c01f071a361421583331b2112de3418685096d129600f8f3888c72f6c231801f1862233c8798b4f0a861292231c0a5094630ac231801f17b6232c04c81cf1b5e015203fc00111960e4c1ff807f24aa061422a409990ba232c04c446388c630b226fd36f1131128e28184df17b630a446788c5019e128a281c4df17b630a446588c5119e053c63844fd8e7a11a2278c01f039e139e7a286cb1165138e220890d0b2a4eb437f81b503623fca270c8b50cc21dd20e9c01f25ce10dc0e944df89be2fc45538c2889bf007c8e544b9a2062ea2252c62f17e1128e5f886211809042e3c09430813330cc04c80870be62e3405284cf082a10ac5d4810b185e1a045248ead1866007c6888b4f15fa305a085d009099e10ac5d484150efe021c5c68105021630aa082d11d020912862338310893f0c0c912425f811e022c22d408991822234445877f093e097c21884370bc22f3c62f8c6518ae1f543718027186619b454d80f7184616fc489891714022724044425f91822a5c620825f17320e44808425f91822a5c0138c3318be15a4632825f189a1b443e2869b030a304423d85b909422164aae44a198ae2ed4176921716f5097e62f8c6518ae1f54371877f0df63dec3e5825f25a22ed45bd8d691d91127e46090ff18f512760fd893f045d00b6a7c802c892f106c2024491933607ea185c30b0bd111fe1e982c526f511de0428c75269511a626585110a2a1614958849d26a9117e00f830304e214ca224c01f158110761ca82aa8297052c292440591ba53b2044c089254d0fc600f8345051a1412159c01f119643cc159412f8996274c901873d093a04bc2fd437b9c4e158a1bac01f09ae22f400081ab25ca0ea21b5c15d0bf10d6e24f815c869f1bc49638a30858701b440f4145803a0512159c47712960a747b942ad86021842155c0e90e363dfc0ae413182623082148c36d0c910a1e2fc84cd211909fe2668d5c839b58347b441ab803e116c008950521e106362fd85f71ee63cc40ae414b934a0822097c129009104862a894aa81e3213420e815c81871bbc8e187228143039c0c640978dc61f6c04b8a4b0d020ab415980f12ccd025e3ed8f2719ce203c1558e54808f065413f40058b96022c0ab80a1000a006c04b812f008e0c0c9bd81b71c464204335866d0d221a3c1f884a30186141c42980e90526007c54c83712dce0dec5f34047825e001400d81570b960484439869109d617fc71184490a5a4a4402381cd27a21f044474121825e025c002801b0142055c2e58121050e1a9c0d58a47146e278c0a5428782ae04bc09080970142388c3368be9001628d46a880d70357009c99180a482430484097c0050b96382c29c86f50bfe4e6c1349603054647c2090c0270142025c00285cb01ae2f9c88d8121264644d2090ca47146e002ca65866d1a9d025e002801b02ae10bc3a68097025e04840e385d2824310bc3a68157025e388c347841121020a4404b808d0b9619ac7a883eb000a006c0dc84750ba604842fb412f812e001400d81570b9604bc0a5c4490be104be002801b012e4a440d5842f02ae1d34050866d0d224e6c349868f04f60fac208829114c606ac23a86a706e2172c013812f072e233c5018cca825f3d5401388d110162b2c3018edd18da2ed46268c571732123c5bd4097885e00140ab85cb0a7217fc8a2939b04d21042005c63510e900160ab814b21020c448968005087e002c013885a800b055c0a58e230d220c44840912d085e009c00588d3025e09a416c829b19f606cc2e5866b014216f442980c70eda03740028835012d002e0ab814b1c461a448408027062244b4217812f04d20b641ea81b3082a19b42e5800b014a16f406380dd2dce21e451a8d5101ae226a0a5c12f0622172c0db81b515e2052c2ff412f8b960c44046812f036e2bc42e58157282617c213fca6918bd08fe6358e41189902860ab808d0b96028411f8287062209fc89683d3108e4e6c84085ff036a052c29e845f0aba079c993414b82ae0f348968531105e052c0374287850e375c65d8b3904d24e6a143c4c50de2006c050823f02ae022c9bd8303050e07348404287800a3ac20e6c01b0116172c9cd82750bfe17e48f8852d27a2061c9eb84128143055c04585cb0016239c050939b210217fc0db81cd0bf209fc296853900de09d40c391f084ff239c0d1845e839b172c26281a32825028600581570b9602842628311034654b489640a18b96002c4738157039a44b4427830301421c8c1518894839b009c05281570b9610540db842f1c46073439e8739279238e43ae82679bf2292211fc157036e42042e58267047e055c0db90810366) (ReplayFast.packedGroup 6 0x2a1c64484f518ee21044218e3d0e061c143bf87930f2a129c88d817103c21214614885f144a263403090a91a625142030c85d18f6010c30b8021187e427401c86fb201e0e0402f8061040a210438187932236364c5ee402190ba00e4807909d0086185c5438c8909ea404c63b8c7b0042120425e85cd01b201c461c85f7019205820b8c84105e20bcc382800909050586102838110be04a4512884105e20bcc4f391f50e0a083c2a9898f0969036642e8c7b0042173464484bd204a1dfc84e885d0072403c02186170f923fb461c94571879008642e8c7b00c6008406c911b0efe19b401c900f213a0e0476e40d98d363732010c0630cda217401c900f213a0e040218617202631ec644802105d6210471e80711872081406c869b019a0574491885f094e4ab206cd09d10ba00e480780430c2e30e4102880b07022a1c8098115191213d488d8ef51dba217c1f183e10f3a28ac0a180b91292257c47c85dc819b1a647b9869127a2058432d407189961554791402180c6202c84e885d0072403c0218617150e404c08a8c8909ea31dc63d8071019a30f406c911b004230e42658de51e45008636e8d9913ca27b450a896d0b86008206cc3810d2230a42df80d90bee21347918d7d1871036625384cb1872081436e8326819b2174021861718f603346b88bdc819b018c84e885d0072403c0218617202631dc63d8c89223603340ae80d91872132c2a58a0481b3028c4058381150e045427a88ed004308141c08325064205c41f080d91232247c1b0895d11fa0524010879d0bb636e438140cd87021bdc7918c39040a23b41908ad507aa2f1462e8fa3224205fc32c85a480e3217401c900f213a010c30b901318f6322406480e700e20372031c85d202631ec06680dd10ba404c63d80e70192427401c900f0086185c644806317560bb4038c071025208f461c4129870204a2038c3810db221343798c39040a45ba031c85d0072403c84e83810086185c63d8c891876217c51289e7033e018c42686f300e1067e424920300e317c474d8c3880c7217401c900f213a0e0402186171912404c63d80711876217c51280e70192018c0138c290b7e067c71e8bc5142e24441ed8c3d07aa188c88d419f9912217463d807100c6009c01c900f213a0e04809885f144a36b451b80c908824f04b45911b03de0f54194887710f208143bf8f232061018e42e8039201e42741c080430c2e32248098c3b10be288c6a88a2b19ce31ec073913500aa2f1403184152d16087472a8c3d1fda41fc70e8f230fa6180497d406380c6226461e87d320fd033642e80430c2e31ec64485fb099630e4866909d10ba00e480780430c2e31ec64485fb099630e410284a7070203320a3c84d0be904ce85484d2823f05742fa403990ba31ec80980e919120a340218617007242443088db7028e0aac56283d503f2172c61c811f0bf619b467d835b03d6446c1fd861b1879047e021861710ba31ec64490130072051c2e59091055630e42e6884d01d236dc2bf81f9051a18441ea84a7098e45f488d811f145100e642e90131912010c30b803917b9047e3bf857107f5033602f8704808721748098c7b1912010c066900f00722f62066c115174e0bb41bb811f16da306c0998c1b183a004c11380cc82cf309460d8c21081e02b451940cd86ee217c5118caf1456339c17687331ec20d1c6978fe10afa067c066892103f504ce5b68129840a356a08fc3a70996480c2fb90250cda03242a593550e76308442f8a25146e36b40998ce48087217463d83a72026045464484f5028e403c021816709961cec2fb938326aa11a442786f30252047c006416790162db486d8c1b040a0e041d38a7f1832309442f8a251456279c51b8949183a004c6598d4b22da0bc41798fe5073618fa021c04317b1051e945909105560a34074918d1b6e2b142fb818b041a131c037404390ba31ec1d390131912010c807856f01d2205c8464043828e306c42e804318422db463d83a70702081442f8a2513ce36b40b3866d0bea17c406484a72511059e5b6838110be28944f38997183e36b41028167094e352c60e4167862a0e9c2fb902501920c941948e4307aa3bdc2158d911f4630940f08019016d051e42e90130716010c6108b6d18f60e9c64484cb24060aac2fb90250cda403c064838110be289451b8dad0266051c04d8f731e6203741a780190e4628e40fc8e430649051e51b866d0996309478a8c1f04b61bbc161872303d60852099c6d1234a051c612404396da217463d83a7202632240848bd90716071c21a8133203a0d9434e8043201e08741c0885f14562524124824705a607e410284751836132c45792028157124427440998012265203fc7d520ce4a9c886880f015641e2001cbdb08c6059c61a8c290006364c139400396de128c61584630006059c61a807f171a081404c81cf117a30c400f8c2f132e27944f68d2112da074c6888b4f06fe3d241ea888b111a260c1c68ba929da30b20e9c46302ce30d445e80030946074c1ea888b1ef611520e9c4a31856000c618846302ce30d403f8b8d16de30bc4cb89ed12da02640e782ef040a22f41908373097101fe17082b300fe108a0b3c16708c62f6c06f88c5000630c45b784a31856007c8798b4f1cae2e341bf900d185a074c1968ba882cf2f6c0b38b8d1cae)) (q (ReplayFast.packedGroup 6 0x12141b682fe84b7090413984ff062a096a13fc60d002509ce12088c30bae362a130cbe517be13945f0425b8482009c001823d17ca2f7c5f08b8516ce0814272420d91860832124cd5112fe226c124889684a71aac6a8897f11360aec78686490336107a124c2bb0c8e19240cd8579083d091e0ca8edf00150906120823d0c422082120c2470bae50d41204247a3b208f2120c5d710e60c4a11ec2411f8208f42eb80cf004e000c2dc82471f82090439e823d01c2109450d8bdc81c3009c070424784823f0400f91b70ccd0906120823d10e6429c72b8bdc8483175c01880030b7230e461d86db25f208f443990a716e230fc3c98b8f04821bac5d54241847a30fc3c98b8f048e28ec43e8bdd07b60902123cb8f13d23b245b842418466073a11ecfc10fd24f2c5ee42339bc2231400f838d038a01446c2859525d9083627181c48417272c1f7833283d709fc2f841e99716307c6108ba716da30743f3849683b7148428d825309a905163c08997126227942df85c50b8e34846828dc509b611cc0a2405d80ba43ba0d0cfed04d205643bc83dd0a6e00420cfcdb303962662099c7151639049e0f8812704690176b7381330342444c02e88d50342309400f92bd0e7e500202ec1a11886554c00f9113071e067c627813318de316402e81db29b227bc18080e9231a1f645628f7106b204e20edcc592aa6319c00f838f033e313c0998c6f00a20874612947b0b9e517c4b58c3483432df40cf8c4f026631bc00f8bb718b2089c5f490f31886233c6338dc113e2339c52581e90b9627bc0d08b9a833f3094a00801f2dce51dc5f4418d803e150c1fe41738a761de20b0c9f1141a37144c384ab028b0a8456c413397d2310c6128f3d072e5b92098c1e5046904ae2208d348253097c45d88b9003e2362079c305257102fe05f8d0f0252009c00180f30262102a094c0bf0252224c687412981ae233c05f801d02e6007c35380a50e82009c0ed92f9033e073c37181291e3e3be42058f5919d504a605f80a5004e007c06b801d02e6063497c90fd001628ec4f48d991e72102a05fc01d02e6035c00f86a7017e0e4c09588cf1e3e06340cf8763026604a405241338d4e224ca2787e51e6629dc854412b817e035c353813321520294652812b0726007c437801f008a401c387959e826702fc079ce5701ad02fe20580d7003e1a9c0a290a9118a379c0e782ef07b6000c00e8173017e18d487e86dd01e604cc130863913f503ce0a290fd0816035c00f86a7215223146f381cf05de25bc00e88730a861d8c1a0819f0fce03ca05fc40b01ae007c3538145215223146f381cf017e27c44b882ef12de00740b9818d02c23be40cf88a50fce1b8c1138cd5082a394445c4161828a42a420580030263035c00f86a7118a379c0e783db003a05cc0988fd3146a25e451e8a010f0604cc0c680bf141a27c4449819f1f1e53b483382d506fa190ca624145831a102c0138055039e0514452837305da035c00e85cb014a05cc00f86a728ea1f9411386bd082a0584a2788e703a614cc18884c503d60e5c50441eb804e0294353801d02e6172c0c68055039e51d43f28145114a089c0b0944f003e02020e9c84f03a5058637186d3226505162e580d7003e1a9c1c6842b1d8a0c2402881f1046a0b141e983cb02b20fac9cd9492825707aca27401d81ae007c35380df2152029410585cb025600740a286ef02c2090442981cf1a2a0152105c6a701ae037c687412ba89e04ac0e788932152035c00f86a728ea011427b94651a6e0152095c8932152035c00f86a7006251d427b9465119e150c09541ebaa4204c60988c3e83c305f435f41df9832139461041db803e139a0e9c6f102b236220cfcc3b02e230720c6cb7102e22db20b9cc3d183e05c635786a9014a009c0014161803e00c42e584191be904ce00f8e82825700142e58ce30b7a178c3d6826908e210643bc89eb26764db2094c8b711661fe421c40d98fe604ac9b388b281372fcc7778c3a80cf111c5e7406187fe364c87f874f1ae20c0c02f806128a23dcc1348d651bbe11841198dfe80c30c0c87f87af195a4254075846103be295202fc5cb0d22188c0a8914f03b6019a021c5a317ed00e63a794ca804321746448c7b2026010c30b8039201e42741c08021187e017c61c84cb00c2063442f8a25144636b46a8809b1852132c06480e70da230ec66e8c4501b221342f587230a9a223a06cc4cb2406152c7b98723053e07e452b832505da38f48458baa80c3217463d8c890086185c02f8c390996008461f909d0072403c1c090132236082c42f8bc5144a288c51b8dad1aa2018409482ed1756058433680d91dea3c5452b83d5187a422c12d813282c3039c06484cb073e480c06e884d1092172c0b0877f0e4607e452b832907aa3a4a0b0c87717ba0f541c5842b03de0142094c4cb00c2039c064885f144a36b419281f901b2480c42685b50e46469461d8c8b1879036633685eb1dba152c7ea406190be289451b85fb0bee19b442685cb02ba3b7478a877f187a07ac391405f8086185c0108c3f213a217401c900f070231ec102805f00c2036488d87931dee04a4384866d01924f0a06cc0430c2e217401c900f213a0e0442f8a2500c231ec09480c9232e30a4866817280c3010c30b8021187e427401c885d18f6403c1c0805f040a) (q (ReplayFast.packedGroup 6 0x107c29186f7109a007c184904905ca248c2f8825b0ac2156c21f843d0d8a13bc213c5e30b2e004208dc16705be21cc20f8523109a046c81442e582ce007c3a1873f071e389c2a7411b82ce0b7c439841f0a46213400f830920920cbc268960f0e864af4713825b087e10f42f180110b56144c41b935102360b9220fc0030efe3fb41938a351aa2059c00f83092092029406b8e1d113614cc0a684150ed20f4a16fc32f02ce0e24816841f0f5649d416f441f82ce0c2400f853310a6117c6aa8e99065635e2197c87302ce0cbc0a796b4865f059c4be96b4864f3ecc5ee4255864e201a0b3c01f00620954213832f083e0174004830917ae0e340288d8502ce4b1c37a81d90dbe233c017850082cf007c20f805d00122f5c1c68d8500a200c412a84272332059a197c41f00ba00241974255883e01740048255065f08cc5eb4255874600c420f805d001202943dd86c300060cbc12a8009068209245eb8a351df2002a193c43d064d109e2ea924c88473fc422a441f8416506a20cc6f50ed205341e843fd917a262405e420b9196082a0b0c001032a13ac184888f0efe0584126875b17c505860b083ca85b3007c00d85cd27ee14ca14bc4eb017a42a4000885d136e0a5ca218a4713fa263446581950612007c33688850d36033429986f905b20f441268be517be342c5f142d9800604dc00c864905b216fc1268c21183e342c60d4297817a13ac184801f04160ff47b9869b019a0fdc299888b0df20a5c1e882d900310ff600091130612021c4448a6d1ef60ff205ec001003e22f405e440b85da3bfa1fec5fb003e3fd404186f90a650d6e35393cd06b626dc355800301ee007c01884eb194a10ec6fa435b86b622f45f343fb839e2f3a1f2c5210a3613521d7cf73060908be05c92a483bb1e9c37787771e461dd499d932e813b1bdc04e4007845e07740038e36873f2074403439b870e0c048be842714590e6627d87131c290e063798847258e0e1c006437f8de224521bec25f1ff50dde409888106ed0dee44783779ac609a47b94375916a33e4667427f8fe622fc3d48e7704fe22d49e883f9108e33e483e42f385e60a6201ac8cd07de10c401a8dbb116a290c7eb881b1f750d961f788c1086200d46f388b519a6290a1b1c8c10f5e34ec6ae8cf90992030a1b0c8c109120d6e4608d4486a316844e0434f87d20c0c540434787fe26ca066c69b01990d167d1882f03620cce0be8016842349d4266872304220cd41b5430582ba353c182432b861213740f0c1e107a506de16781b70b2a004203ac26f04d20ebc008852b1e4201d2194c42d14f9069e3ce80b883070e14180843308ea060c0d3808b02620d9218fc703063e21da193c30905920b341ee83cb03c20dba192c1e10795000e001802118650c86187917286271dec3bb93c90b1e4b82182c15d0be217d42638c8500dd0a160ae828485c3001459c831102b20f4c8d4826f0021017e409869100be0c4425f42d59a2a1232169c0ef06e90b2e0008563099617442cf85f080bf1a4402f8883167109865d58261003e2e845d582d3119e25bc16588671ab2391455689e08597007c165886e85a7007c8798ba085970e5c5d0407fa0ce11cc290807e813f133404f42b390b236ac702429f9d8249ca13fc445088600443fc87a9053e33cc2c6827f0ef10a7e3d488470eee09fe1dc888a83271bcc4278a57042a064c161427388ea20a423c425b8d4a17d412d85f684c31c445a1424184822f6212dc5650d4605fc670424190e65ad400f82411a3a1d0c5ee825b071e35ba12dc00917ae5ad41208d1d17c202945ee81711cf6073c439801f0e860dc418a8ba105da2d9c1cc825b287638740ae821684b700245eb8be11492291c7568ea9146e2bd45ef812f06c601c20d0c309000a172c00f85bd0bc624a48248c9d03424e6a10bcbe1014a008c0e78b670482202c0048bd7062a085c1308bdf0a0a0f8412d4261803e1ce43ee4217814a02fc10b425b86e61b6c247424197ba09045f580270006096c5ef949104c1096e0048bd7062a007c12d96b506f62ab212dc87317ba00245eb831517b218545ea812f09961cf419583511d6200bc3e6424190e600245eb8bdd11262af40a78aa0847b09c47d1900310fd08de64881a283bf08dc11c82cb059a34d20ecc01f071a10ac199836906ce0fb435f882f02cf0f7411a41618b4a0f42009c8c5003e037c01786ef09c2290c45881c704b500263df8167003e00248db87e880131fa4120802702c2077c001823d005618345d38c1d14fe306c009800882c3090468e87be801316e433f80ad0c421e4c2728a3b147a28dc98b8e2903b23aa4793933305f212b42598009054212ac0b089ab04121f5435685251661059e0ef8241004e000c2dc823d10e609fc139880b0c1a2e9c5c5816700264302139c7e9047a00ac1398bd92796440213fc2730fd22f6411e801f28ee4402139c60d0479096e1cb847d08f20a6c90a41df83be090427f8273017e009c001823d0cfe0f5412d827f2d322f7c6df81371b2a25fc1278a35015909fe1ea8027000639740fc826083bf077c12dc23d0c4218943068b4d166a2fba0efc23d04e622a413f8241004e000c05f85b9047a19fc1398a2f146a25fc3248a15015e096c3238a3b13d20d043068c1d14fe306c0ef879326060f945b6820303fa) (ReplayFast.packedGroup 6 0x27ca093c01f026a049c22e8f5a826b10c4052874f00ba0ca402f8003003e412437a853507861df43bd87d30fea1dfc017812b820e429a093c05104c210c402f874f085e0ca40ae80bb003e0c440d185ed07a21b6413487730ede049c063812900de044400f839710de072481481350a161342094c15d022234a408d41278006105464280dd00de1b1405e8ced1266264420740bd803e150c2d4942a8177007c1819049017a0fa44188c5d017616c205ec05f0006021c02e801f0606412420a8051017a21342da815d08be31741ea927507e616743e982cf01ae023422280a5113229245238ea9146e263409386332242084428b85590aae0074323867309e6026cacc850c824f374c02e40bd803e0c0c82480510b7a567c71f85b1018e06cc05e80d7024e09a41dc8a80824f141c3bc938924e9035e3fd8640817b1dcc28392750ab615642fc405f803e172c2de805f0b960ca429385370d1e4e6c33593d704d206dc1e8884f267d017e0028027082a014422b84530c82017c711800508b5017e01380a5003e172c2de805f00ba19b49cd847103e60f5443c8a351aa2049a028c01f0612059c05e80270b96029402889291bea1a4434781a100ba38cc2584051817a059c18484eb00a20e241c6838f01ae1a94094912d27363c1a094c0bd09d60c240b3801f0b96214c028838d071e0e2406b86a523320dbc0f88159093217da06bc051071202f4275805d01ae0e3c0b385cb004e02940028415087a0044095923b017e17d43368128825713ac02e8027014a46a433680bf025348b400540d781ae01441c68389017a13ac02e830902ce007c2e58853004e04ac0948241299d04ae37886f302b24dec12f81d2825302f401384eb00ba059c184801f0b96214c02883890de21bcc0ac80a5000a105421e8355152200440638a35235217bc642866d0f9221e47ae83d50325035e0288e2702ce13f409480bd00a2059c1c780d70612007c2e582a710a504a605e84eb00ba009c028816707120e3c6ce806901ae3fd4184801f0b96214c0a3866d001628d46a880a5082a049e05f889a81af01441c4838f02ce02f42e58d9d00d2280c9274051817a13ac1848167003e172c429802701ae36740368743085601449eb812681af02f400f8081017a0c240b3801f0b96214c0028a3101ae10549dc81f10df24d2c95e82010e89035e05e84eb00ba009c38b86350612059c00f85cb10a61b640528a9113ca28d43809405001502f606b8167025222f440980bc825304ac09480d7088208cc184801f058604e40c581c1097635e435f8cfe82731104184908b1b7e05fc35f8da506dd04ae09480d7041a110411981670612007c06682c3025604e40e08dbf023a05fc00b41c18316104a09cc0d708820c2425d812f1af104ae7d186f704e2345a094c0d7088208cc18483fd025204e40958fa3105e09c43fd817d283a35e40b0c1bb047904e60b380d7003e0c24094904907fa1104119815d023637d413b825a8253035c1fe820d088208cc0b38309003e04e4299816102ba04a49fb967482530f4c896937b1eea04a20b0c0d702ce007c184815d07fa11041198d7906d20e3c12d413981ae08342208309003e04e41b7835d03de3fcc0be811d002d04e606b820d08820c240979147071e0434a0481b5130104be0f681e103dd046e0ae886a81af035c02e811b025e05840b3815d0416021c00080a50612007c10c8745257a23c40e0904902723dcc2fa80c924763214b1e83dd0c4610b41ea841526b229244b496c317be3a745b341c182ce007c184853302ba1be424c82970be105860b3801f061214cc1058087000208641d781390df20a5c16c413987ee1edc13482a5039a0ba2097c1670b32035c02e8167003e0c2408d800102ba37d410580a5215204e208dc0d700ba082c00081670612007c066811b19ea3294097816104e209b412a8ddc82c3017400080a50273099ca21411b81ae017410580a500062f74355811b01ae01741058087000202940b08a470272279c0e081d917be2d9c5f28b85132e2f8a0ecc6f7064104e652389fd02ce0c240668087111e04e43db86f704360c820b0ce1d288504e67aa8167061203341058001111e3dec0b0411b81ae01741058001000602940b38309003e08740f881ed10a616d4652811b03b238741898a47199226347d18c5d06be0d4c09b864f0a2e1df43e98be102722f7a0ecc24b0149046e06b81670612007c02e81f110a61b140f681e5019a006c00093cd03b204bc9ea86a109de220c3e184dd0b6614fc2cb40d781ae0e3408d8573003e01440ec801f071a3614028842b02ce0c2412485330de259d423f424983da07bc1e9941d07da005a0ecc1670612007c01786ef0a6609c4189411b81ae059c184834102361d8c46781d88237035c4398003014a09448538673003e0e346c2842b10e602940b3830906820e8c2e482470b7e41241248a3510f20f547d196751b21035e43980a5065e035c85388d522263bb430c85c881af0cbc1a0811b0d8218d400180d705bf291c51b832681af035c43980a5003e225c68d82df07121d0cb6492da85bf029444b82412651046e197887302ce0c2400f904905be107c29186f70236400c17284c7089e157c36284ef084e0f2c1e6826f2cea10b600f8ef0884f10fc21e842685cb046c0b382df10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x57402880d7002200ec24980a10a8e0ddc65686c50bf2258c0c080c10371028605b83110076124c020884f003e00bc69a800502ba031a01dc04104de035c008876b017a02dc1e483bd06220c0c427801f005e34d4002826902ba01446a18467097a130403780dd00ba00ec05081850192030406881b911861b12064c15d04c2007c025812d036a22ec10b8b84814303240e180a08193007c06080d10bea230c0c080c881bb02dc18880410ed609a423384c100de09bc06b801107920ef4427801f005e34d4002815d00a2151c1bb86c512c603040dc81810be9035e05e80b70622035c27696b481af01043b580b707920ef4188884f003e00bc69a80051a86119c25e84c101ae21cc01d80dd1186334206ec01f0d8a165c413882310d1035e02e80010a8e1b14acb40bd808202dc1de8311109e007c0178d35000a09a40ae874f003e031c2609017192602f403788cf0bea0614434882520c9031e2f890290ad2156c3ba40bd8e9e007c2609017192601bc4678fe7104a21a205bc01f005e34d4020800504de09a40ae90490a6637d43b980b7079a02f414285f10bea0c1494a855f2c7a13bc06e90031bc2031c36280d681bb007c0178d350a6602f4824811b008209a418284ef02ba17d4b1e8c851bea17c494a855f016e1dcc002826f0a8e1d3c36281d101af165c0dc8010817b00bc05b83cd1a6a05740208269031601bc2b285f7008209bc05e8011003e00bc69a800504d23dcc05b83cd02ba41242d8963d0d16378406380c98d8a06e2063c01f08d611bc43640bd803e00bc69a8041000a09a47b9805d016e0f340c5806f0cda0f54299877302ba37d4824805104c2023406380c90b6203743458de10d8a02f4676893305da0552063c15d0252031a05bc041003e00bc69a815d209209a40a680b700de34a400f802f1a6a14cc824805f816e051a002c26f04d20014671939b002216348d48103079235b2020c02f1a6a007c020805f109e4374188405fa09205641e94041805e34d400f804100be412405b83d280bf017c0178d3502ba213c188877d017712542f8405f808200bc7e180bb00be32b4351405f9a6a358c3bb927527a24f5c42786f5016e1a2a020c05f008202ee2b4855b0ef10106017805f1f86010202fc02f1a6a047a020c02f1a6a057400f806f008217b49ba934d202e17da020c02f00de213c6b286a3028d00be028801f00be0f141e381af209200bc0ac80b70a66053402080d7028e02ec0d08cad0d32115c0b940bb80be0f1c017801f078a412405b853300a206bc02080d7028e05340ac80bb0d4614ac9c4877881770104028805f078e007c1e29049005e05740ac80b7029a06bc06b80bb00ba37d465184b1014902ee7f68779017614ec742855b0bf102ee22b858d1a01010600f805f078a00bc29986d920920564001815d1bea053405b83c70776105402882610e9e0ca42188831008202ec2a18fed02ee140c3bc82630bf102ee0528ced0816103a020c74f014a000c20a87d30fea09442078ced113e16fc934402f803e017c1e29049078e16f437b85cb0b4a01ac2b880bb0e9e03d4020802e81eb007c2de80bb0862172c052805f000616d409b8d0d0a2e42a4327898d148e387205dc05f078e007c2de85cb078a412437b85a500d615c40d7805101ae34f42d684571c060684017405f803e017c05d80f50b7a1bdc1388c5d024e21fc04e94f11aaa0ca4a7b90030002201a093c05f01ea317413886f7003e16f4001877f19920174093832908620fb418380a5198e3fb43e9812a824f03d462e8cc90efe0f5413886f7003602ec02f84150376049ca7b87fd0b5a380c017c02f1961049e02e801d21a20292088c27119f618ca07ac01f01ea41241e183b70dea049c0ae805f082a0144088800110260684854824f08ae04d409c8881246904e600f81a1014a226c5258f2720921bd4311888f00d21dfc0508bdd02721df43e983af1cb6340a09cc495103104d60d491568223007c07a904907861bd4093805f0006014402e81110efa1dec3e980d70efe111405282df01f1044607a815d00be14bc24a902881eb049c0ae80bb00be000c20a8051003e0c440d185ed0db204d43b983d101ea017409c9003088a14ec2c68e03022103d61ea801f02ba17b436c805104c2000440981a127a22214052855902364d642fc80f5090e292406484c312d24b1209ac01f02ba17b436c81a30622049c05d805f000610540288193088a068402e813511860446088866d0ce6046c243411180ba1b6408880dd02cd044602e86d902ba031c12781111246129c120913e826b064c0d0805d088a110c0088135003e05742f686d903460c4409380bb00a222cc2c381b307a209a43b481b70cda073406381111246129c31594c6839b007c06e80d0836f007c08d80d08367064c0d08445026a0c44093815d017601441dc8779037633ec642811b0222031a0d0c8bd1025064e09a801f02ba17b4188812700a2115c09c8e7d1ee6064c00881b3243e3214656862307721de20c9c2c7110e33243bc4139824e014400f815d0bda1b6405d805f082a017409c8167890e090426141398622057402880dd0236031c16181b30382197a09ac01f02ba17b436c8311024e02ec02f841500a21f4c3b780d707a211140d9921f27920f5405280dd0002017400184870ce6) (ReplayFast.packedGroup 6 0x2cc4f79372805f2f745c28bd9003a000cb59800100ba00245eb8bdd17c200145f1801f1a3a1cfc05287430fca041c93284690c6900760028051005e2f945f18be1170a2f74043805d0f0603b40599411003a000a017c01f005e021c5c58b8f1a221142017c029005e017400280bf00520294a218a47146e0104009c009000a00c4606801318090106028805d017e00140148195014a510c5248ea90cae563c1c994fb0082274c5094041800a06540288261107a01344e3403b83ce0242017c05d001200146768b89029e533a014c005118a10c4224401da77e27c2009cc0f1f8a301a007c5cb003e1e340cc4005800a00c4001805104c20e8c00f801d00ba002453d8c0700522dac01d8013181200bc36d8b8925ee0bb41b9832d181e3ad4052850507c60f8412189e7146e36b459389ad1a961b342e3809300b6083c4ca800f0c5e12d2009c03b003a017400480050052007c37781630026029402087d30fb61ddc04e8c0f04d23c7c10a89f48027007402e8009000a00a400f82d11d6a038400995828083007402e8009000a00c43a587bb112e291c51b898d00121eec44986fb180e29ec00186c31f2a177c40580ce8077007402e8009000a302a017c005005200c418183e9200e20c42bf850707960c8c7a3817b0032169406d4029803a0174004800517ad0076002801d2012506a00ec005008226243d78001010e007466487b7195a010c336818500a205fc018805f0846007c42985b507a21d9401d8ca30ada3a44353824f02ca1dfc001874b04c20354017848121f200a436d82f9122e244c81a89c926661924323813d0a8a052a017c05104c20014000808700822624336801d199232b4021801f00be214c3d787b7030a05fc01884230b6a0f443b2803b1d221a9c06a81650efe000c0518029a1f21b6c01489e9122e2ad49818d1905da0bdc97b8b61148a105a014c9c90c8e00bc36d8a15206a279424285451a3200a497b819116c100ee018805104c2020c194803a81070ad422b405f800a017c6568041131205fc6648765079e046417581850f6e00c400082b50895017e1758cad008226240bf8005003a332402180010062017c2258cd11d220f0c47f8ca280bf0c4426783c3065214d43be4043909e1062020c005119622f4043800100620144130803b889600be17690e2803b0014018801f0baa16f2002c02f00761f4c00285b50b96000c0ae8fa3105e05f409b801d0e9e068465680a5194a448407c8517248a291a00ec02f000a057441785cb1f4604dc1ea8345000616d401d805d003a010c02080df014a020c02f912081071dfc7d88e1c80bf029400e87d30a2e020c3274043805e00140ae8fa324ea172c088884d00a2010c2b385fb066a077c1904043805e00140ae882f0b9644847d1817d002e0234742884d0222022c02885fb066a08e41904041905e3e8c0be8160800b00ec3e9802f003e16f40218005062217b40a6815902a61dbc3fd83cb008219b41ea80a52152017c34c8ee300b9017e9e886a28083007c2de8043000a017c2f64005808600bc00f90490dea0f24020877b092a00147e19238800b010c00f904907921bd4020877b092a14bc28b85bd000a04dc2f8800300761f4c33686a303420294854864b0107498c44b4041805e010c00f9049079201047e18cad0ad21dfc01d87d300ba19b400e86a31dc2270a020c5f10efe010c00f9049077e0c0c2de803b005e130425e84c5008232b47f6806f053a17d404180b70136066483281a50142006204dc303008604dc01d805d0fa6007446a802700060c9c51d8a351d5225fc04d86730c92090417340b7803e3eaa050ca4318fd010602183c9005e0102021c01f007600bc05b80430eca0f3c1518cfb0be21304ae44043803e00bc01d80b72092010c05d85f70982028403740bb803e16f4017803b016e0014001804320920c0c17586f509021f4c02880830182017400e80bd017609a4137877100de150426084a10be2333426c866d018e1fcc4b7802b04822e443648b92818f164c26c87d3003e031c0cc839f21e5031e05282610b7e017442e88971492291c7708ee31376245c4c6828f17be182c32486e1068603f40b584d481771bd41e7877b1a2e02ea002c005197502f600f904906062e2c01780c100ba02f44b782408183204c4b188851f4a3dca05ec003014a42a460c801f20920c0c37a803b0fa600bc02e87cf1dc62f6444b83d5033243cc52383cf103a28dc134802b015a01bc60d84c11999010e00f802f007602dc37a85bd00a2010c0c3818901ce0604170888f0182409425e84c5017a017400e87d3014a1b140dc85e3112e271c20783a51a0d010e00f802f007602dc02184950ee23f0c2fc4043803e16f4017803b016e1bd43bd800500d240942fa8237094e12f47b98185008602f405286c50372178c207818f214d02f600f87fb0fe60aa47d5404380ba000c37a803b0fa601441eb810f011a06d405e80df0fe6093c06380431475031e9848326808727a4754809b018e28f47938349153e1e4c9818042818f02b45ef40bd803e02f4436886f103a3df205ec3972d6902de1888ec30bd902864278311092a580a020c0691f86056a01dc041016e0c44427802f1a6a09a40ae803b0eea324c297902500dd00ee02080b707920ef4188884f003e00bc69a800504de)) (q (ReplayFast.packedGroup 6 0xac0138003046a3d540f681ef003a0f4c1ea81b113021f4c01b8c5f18ae3e0c11f40379eaa217c5128a2b146e339c3988c59006e30ea015c44106122164015836f007e07bc6d2908a807f0c24220885900560dbc01f81ed058a0f049bd403f807e0c2422083d310b200ac1b78045023a4b8422d8980808b11041848027011a023c00e8234807f0c2422083d302fa00ac3e48859061211041b78045046a0b3401f404590b20c2422083d306de009c37981e5003a06c4546871e805711041848027005607841e5402b804e0c24220802b00620106164803f84be2602018d37b04ea01a435f402b88820c24013802f04d600aa017d41d003900ae1848441004e04bc8a3802b13020714000901318f6532c1c5812508d2207446c402b80020c240138441025e451c42c81b50022290c086838b024a0034a65873b2141007e0009122803b0f2c19983d2801f1ddc03a8774801b000446c88b4801321647a1400580022a6c5e78c5f028204ec1f24001801200142848000800b002430e8001801200045a8861516990006006800f0002002427a8005003e066420e8744801b001400f8f3900030034004801d0a3a00040fb81ce803b003400081cf03ee2e3a007c00909ea550a006c00d001213d4002885d001e26dc4b78178801f0034004861500022c62006c003001a001400081cf1196233c462805d171e30ec60c8c3f014a075c5238cdc801b0024002801f183243ccb66400980120034aa14009800a003c72b800d001e0074015873f000a231400f802f001234447c9402f803e267a004c00100120172015cb0d000900260048174803b0014006801f28ee3e4a007c00d000a00040e7801f001e033c78f8054801f00340028001039e007c0078f3900a9003e0028001039e007c007815f00a9003e02e80090a010036006800f003a029400f80050a8600bc0af802a805f00140c6840e805700047218005039e007c3a78d1114ea07a200ec01f000a150c00081cf09fe23144b78e571e7a09843188371171630845a68b6d183630741138205201a045c02e89970e9e307a007cbef001b00345f9801f000a150c007838d07260e5c130804909fa007401380030b7e30fc61d8b7118724ecc5c78b51084a081408b874f1b1a017200ec005003e150c007838d00020e4c7ac8397039e5bc4052400f800a007c5568f3d1ab2429a006c005003e003c1c6802f0a862ab453a84ff00ba02940068003006200ac00e839c8063001453a838d003e2ab427f80a500ba150c30c8eec801b00141c6801f155a00040e784ff22060154180886f007e0114006825f10560c2c0f2845d1cb9007602e81710002073c2df8673003a1f6c3f08a8f188e1e4c05693bf146a291c4bf8dbd0c920b6c0a083ad00ee4c5a00ece67020e292452387930f361e64754898d1516311c90284db003900be002800f14ea001400081cf003e015c4b790f3014a233c0118d07083a2e1a00ec1710002073c2df86730521003e0b880050002073c00f8261001e25bc68880a500ba106c44d8a47146e075c00e8113170d0076002801f21e6233c688805d12de0004a3b94d70ade27bc1ea8d4d0005003e002801f0092015c2a1800f061a1d3c165815f032a000c1308001039e0bd412784512336186459f8a5f16a605145aa400f803e00142a1804904c200040e782f500ba13f400780270006395c2df86731abe28ec48b8619144e12ba007c05d0002073c052893301f6029c0994005805e2f8400e800f006209840008027000600747ac801f117a001407781ab07521f4c5ec8b6717be16fc861400f80ba09045c240058062003c0024031a83600c4020911280870db40094041803a00040e78b850482017445e8054806300c400e8001039e01244788bd917c22e145b38be505de090402e802f004e000cb5a88bd0b7e13f45ef86db12620814422917b12da3a32018c331005f00740008230803b0404017941b07e20072017d5430202012c1a64029804e000a00ec0e9072a007c437834d00020a34285918d06764df42fd4013812a19c4325400d8602007c56284770019003e45e8104800b000400f88bd05a5000600f802f0002233c00780050a8643cc0584005801e00bc000801f000a150c7c24005801e00bc00088cf003a014413082ed000a007c2a190f300262d5c5a486e304f2009c34480a480271864007c02f0002233c0288261003a0bb4002801f183230ec61e8b710dc6150c8798bf3167a2d42000c00100ba02fc0178051000a065401480a528862924754824f0cae563c000805d005e00a400280a5017e510c5238a37003a3f940098a4b1e4e007c018866d0d0619cc001800f029e186483b83970101003e000805d000a00bc01480a5017e510c5238a37003a09140098a491d5a25a4028826105da3d543e3839d122e003c1b985c30b8224cc6a080fb02460d2c10f82988063000402e8005005e00a405280bf2886291c51b8013048e18547e6814f17f10006017805104c200741768005003e000427588cb0be6133c0ca8003014a42a420a824f113e29247568ea90cae16fc57e90f3080500be0288261003a0bb4002801f17b22f8c5f0824117ba2d9c02e837300022f94a08840519ce105452584d71cd2029200ec01d003e00bc46784a50a8643ccb61402f803a000402e8009003e2f645c28bd7005e) (q (ReplayFast.packedGroup 6 0x228402b409f81f6036a00bc08f016200c43bf811b00a20344097814705d6027c42c802908820534429815d27aa03340f281e7111e0dbc1e983f90212005a0a6c8590de21bcc963836f046a0b341be412f8056046c028812f016200c43bf8071022e020402f8805112202820a5c087028b185402e409f87f60bbc026809f0735034608d8051016200c43bf806b01820bb402680d1028d04e617683fb001201aa097c02f011e02c4018877f025e04e44478146827302c4018808f025e0514a7d804d05da01ac0638139010e0f541f7805f001219cc4db80010175051617583fb01820bbc1c5804d231a03a48468f7f099a0daa09cc12f016200c404782eb012e04e41fd80c105de0e2c026918d01d20a1a09cc12f011e1dfc09c845900bd04e605880310efe0512097c08f05d602c4018877f027203d4080814b29f6013409782ed00d5052e1fd80c1136a0bbc0264139811e02c4018813907f60304177838b0556013209cc08f016200c43bf94fb009a0bb403581391472051e02f8145822e04f6038809c8273023ca7d804d05da01ac06380570cda210c058803100ee04dc324898d148e04e41b089b7236635c40344139826e19b40438009027104ee08080fd00de084c87682652af20dfc0424139936e00040964135870a42549e281208267145c086412f8856040407e93d714b201bc1e5829304ca0dfc081412d90861aac6cb889681b703bc03740198032005c06d412b8a0e221c01d4129911622240778d5c824f189402241258c1a015a009c98d13fa004c322863d0085004e4c6897b07661d4c12b8012820b17d404b811f020a17c208fc10d150a000a082d1911ea2543c082409b8136022a08ac115011d04762df80568233210c32283b480871d8432382570b8a010a058c6fb023202c408d80511ae2012208dc5d7005d046603b80690f0200c208bc0770f0601a2089c36506c500960128814804f210c01340cf8de2033a088c6370d45005e31b8016803318dc00c410f8c6e1752001c669000504363318002820b1994001410382b2000a080c68f000503f6349800281f71a5c00140f982a2000a07bc157000503d6348800281df1a5400140ed8a6e000a073c539000503862988002819329e400140978b96000a039c7830faa168c4068a0d13fa21ec01489cd012e282c6a888970d663c3406492a700e60a0425b89268067216421883091b4e0dba012c0250065037e15c872081bb281c21440d98d9a0f9a06bc437056503561c5880881a30fd413e40cf9a2a0e0203ac27100e9033618780cc819318b404140018002447a03cc00100f1031e00080f68113000404440c5800208fa033c00100cd030600085e0817f00042db40bd8002465205dc001143d02de000844c8167000415f40b180021942053c0011d110296000950c81470004af140a1800249fa04ec0012995026e000816c812b000437640918002403a047c001202502360009118811700045bd408780023102041c0011535020600088d680ef000462f406b80022ed2034c00118c9018e00088d280bf0004635405d80022ff202bc001184501460008c10809b00045cc404580022d6a020c00110b500fe0008748806f000462b403180023132017c00118f5009e323864d033a4262007c5bf262d0036000800d005e1fcc013800300422f9c6358c4d05162ed46118c570b7e1b6c018877f006e003c5cc86eb16f500de00090a30bc24c5a018c001001a00bc0108c4d17ce315c36d80270006308c2df87f30516231c62080370bc200c44968d7512c2185400e8bfd0a2e16ac75c80d90ef22b840084037800200340178021189a2f9c62b86db004e000c61185bf01ee1fcc1458bb518d6428c75a800f108e2e643ba82ed0a2e24b44b0864680630004006802f004231345f38c570db6009c0018c230b7e1fcc14588c70bc224b44b0801d0a2e036412f923c805f1fcc13f88bf0f524b2c73b8031080200bc6ae4031917e4b2c01887a904fe1fcc013818b08120a6c14a829f26ea1bd470c939c80631ea445f827f0fe64604445925522fa00be1ba855b26c5003e3f98eb5108e4d342188d35001a35ac1a7800f02f63fb2006c0210002404c000802b001a31ea015c0012991007600080270006308c2df80f718d6428c323400d8f4e01c2004c02b08820c2442c80270012022c006836f06ba0b141e583d3018a05f400c400d8012009c047844100820caa004c01d001a00240e281b5148500360008309088201341e683d5003a009c0188859005e07d4429824d025e00ac0068c6b189a19445bd803f10ee1f4c51d898113d218ec9bf8258801b0c240138441003a00c40979147009a0f341ea8859005e07d4429824d005600341c3921913021f4c02285d4801b0004184802708820074018812f228e01341e6846d06e2216401781f5049a079c132801b03820e840849211006e018c006404d8612009c220801d006204bc8a3837110b200bc0fa8853049a079c0d686bf242201ac0bd9579006e260490c838b00970084024c00117cd00de000802b004e000c3e987f92a02176401b8f5510be28944fe875b16ee31248fa8b94808b0e9c14190330c3e4ed45ab403f800231ac62f93b5189900c69bd8031064900de0008c6b18be31345bd8c4117323f1464b8d98803b000442c830908820da41b8836f043a) (ReplayFast.packedGroup 6 0x20cc51d8a351ac2245c4bc91b102d202a2040c3db05de1e7c03a8fe50d0a28d40b780b512f205a455840678022017c02683fb07b6020c033807510ee02cc4198a3b0196081c4f480dc80eb1e7c0d3406787b60bbc34280d302dd000e04b801500ca036c0014065807e00549eb8411079a09a4188806f01ce03f40014061807e005452c40478b8a19cc292864a807f04043d58146807319cc1294035994e1d6c14083b080670f8410390d6805b00441778138802b03e47f68118802300840638015005e00cc025802d1ae200840308011080e019a016c015005e101c00a802f0066012c1ff802d013e03d404b802100d2252c447800700ee00c405e89b7020a1f5c181803502ae07e45238df113fa1184040875a8067012c6b88112805b008403b80bd0062001c043808b136e1aac01680691d0e19745248e711d5208ec05b402d802a0044035808b00660fec0168086806b39c43818ecd01d900ce0258347119a04aa00ac011009601e4010808b009a00bc00a88c106c235c401a808d006201a404483fb040a265c1ea8d56802b00bc0108087136e00e401987af0dde005435580570b7e00fc0504033807200844db802f010e022c008806b00ee00cc034804700ca3a1c05886ab01e9019609d8a488067022c019809f07f600b6355802d006d00e601089b7005e0134008806b05da012c0188039055e01a40508057018e01947978036807f019402583ef111e05343368f73148e03bcb014039804201340458031040a26dc0178087000e01dc05e80f700d2011c4cb810b1ce227947348d211a0a02aa01ac04b07de00d40444033809623343dc80328023049c00840339f76012a008c0330022101c0174033802200fc0108057004226dc0198077000e011c04380691cd2291c4fe80a1061201d412692a7006d00ce01080a10042015c00887af010e012c1f7842b061235944478f730c1a0142008c0210116012c018801111823c5c089804d040a00e400380bd0e06279402b8859086e22d42ca80290b7e035c24d8f8b036200cc1fd403980963c5c42c88c1086e22d42ca80871e06364c06a80a680230044180804b07fe00bca4b808e8023008402b8021009a26dc0188087011601a400887a500ed004601080310072008405089b7010e01a401b80110b7e012c1f7842b1f460c246b286af147204dc3ed8f2d0c1a04b4028866d0609049e0258d71005d027e02588cd013d044e010804b07fe022201cc02100ae012c01c80510c1a021a07bcd710095027e09487c11b9a027c70640a7824e014201fc04b118210dc42c80d7116a50242878113007d005607a804b2262357426680e1002901d6025842b2461004602583ef085628e41848fa31aca48c4137807501ee03e408180c9002232b403786f50eea1654053410581ea0412076c6810fae10540408d0a80cb03d402583ef00ca188c0a980c880cb012c1f7888f0c46019407380ed0ed60c44194923082af3a1c34086a7082a0434374894082571ca41fa830302ae3734661817f025503be28b8d22814f03bc053415787ea222a0aac6b70aee191a0a9c0f918b9054617882f2829f1e54727414d9136225c20a87d306f5051e07080030233046407b85e2820b025c082413da09216c419e413b9d5253b401b413190860eb4324412f8e96001c041875903b61d6a055c00700ee26dc01b80011f4e1b8ca5d8e6b0cfa1d6495386b30562122c055411b81c21dea08cc0f9023241fc081411981ce1bd43ba411588421fc411684de821308ac0f140ff83ae4ce207dc84f0dea040c1e840db81da0ca2068c3571a7e0a62007c00f00ad033e4f38a37063d03363e481c907da09ca058d193112e0d6c1fd40a781c20432032c0f90005010e04b9202807b07e41ea80b48047325402e401782621c8a003c0b10062001c4db8017022e017c01783610091005e00b802e80272164463884f0de21bcc06b8065046a004a00bc0b100621dfc04380570c2a0174038808e802700f41b7400780ee005c0038051006e1b8c0538a490199001e0588031010e01dc3bf801300be045c00383fb0002010c791805d0046015a021c043006d03360638fa68087224c045805500865a340354043819e023a011ccf7006d001e009805f022e008c0588031002e021c03b877f006e0004021809700ae031c4928a491d5a001ca7d813b008a022c04a8303026a01aa04ac2272725001e4928a4713fa28dc5248ea9010601347f28d3901fe24ec4d1840d012a1b8c72a89870f4608a40034095924a292475482210bfa1cda040c24d093d010e01b80871f52291c08e8a168027008c03b8017010e1dfc00983ef111e03d43558037023a34e2009c0370086008c05880310efe004c04b81eb111d004e04386ab00ee1f94371804307f6008c00b80830efe35c4447806928860f543c387851a72004c523404387f6008c058803100ee005c01b808701ea1aac7b9827b0ba2013433680830dc61f946b880690f0a3a1c523897b131a27f402189ad0ea6147c009811907b20b02011c0b100ee033408a80370002021c04a8a491d521b8c022805f0062224c3bf802307f62014040807100ba37dc02b402380be00c406885d100460132068c05f0062224c3bf8889027a0202066c117016200c43bf8115019a011204ac0951f4d0336038805d010e01dc01b80010dc6)))) (q (q (ReplayFast.packedGroup 6 0xa053c01105fd028e4d0800281430ce4001409f89f6000a04dc2ad000502666b5800281272c24001409191d6000a02cc059000502369368002810b53ec0014081a516000a03fd579000501f6aa3800280f352ac0014073a11a000a038d497000501b6639800280cf42540014065a09e000a030c3850005017e075800280b70c040014055867a000a029c303000501361f480028097084c0014019800600640648e3e8033000c00a827118ba1bdc93a87ab0235005e001839107d200a46b58431093e15fc15e833f08ea03940e380188027000c02784370602425409087c9099a004c00b4027804e000a021c003012e03a436a821300b617d201ec0031fda03848e1811f2ac1009633d80248073000c26580e900a617ec0ae80f119f603ca013c04f1b96000c07483592aa900961ef887c8047000c1c28301012e425409081010269006e0018301249a4124042955480230c54001c0210092000c0108027006e021c02f80290ce6015c2df8025002201e41b8808f04461bbc42c843701aa008c3fe93c720f6163400d8d2d01c63eb41b340038042021c02f8027005200dc001801100d2013401886db015a139451a831900ae16fc50a4027804200dc04380030112009c016c12500a1009e001802100d226dc3ed808700ae031c30a805d0042017c02689b700ae399c52381d707f628dc04784cb002201e4010805f007215540214011802200ba012c04d00be000c0124011804e00a4010805f010e19cc0018037009a015c2df8011004b045c03b802d12b500460128021010e012c02b80550042009c043802900be19cc02b861500ba10c4026802300d6077c176801102ba3e8c01e81d880231bbc2659203204a00448d2806d0ab6267439140558c320112025c025004e00a4010805f010e19cc001803700d2013404183fb01460bbc0eb8a3b146a28344bf8057018e00742df86151bd2488428b891700ba04fc0a086e50dc61b9c26580d1054201dc06184650efe203c1a8808b05ae048a023c6a70095009e0138021010e000c4db8069009a020c02f80370fb6022c0508057018e1854733805d1492291c525860d1d5a3aa451b8f2700a2136c9028fe5048a0d442658093024610340a889170db20cdc03580390087008402f808d10ea0f543bf8add006500e633686730085008e21b88590716002418491470446361c11a87fb1a69000e01180790006003400480910052169c0324003811e00840268023013602740018021004601e41b8805507f610ac0668071005d000e0108037013a031c02b804d0046026c27a80310db600bc04389b7009a020c02f802300f201541fd8003013e01dc06786c680071b6c1a0880b00c2000c33985bf00721e743cf8a351fca011c43c807d062e245a011c02301220084014805f010e19cc006800700ee00b401b86e3001d019602f803700ae00b403b800707f616fc37183db22c5012e51b89fd10ea1d643368132804700bc01080490042009402a83fb006e021c4db805f00ae019403b80070002249437181071492012c01140658dde1e9c791814480970194020873b0096211c032c73b0996025c473915f109e1bc406f810314ae08541f583d080b703f4080806e8097373c6e487c901f22962019c42b1dad00960108031009a012c0348027005e00dc02f8793010e00a40568a3b006628d44bf8a3d14023c9c4f480830bae4ccc6c6930303fe009403b807300fd009602f8087005202b451d89e91b1a07fc7548a3d1e4e1e4c2558ec926064ccc36d8a3512fe19cc04185d70e96009402b801d0b7e37a483c8485122e02bc04c40258b46053c254802480970084013800d017a021c006800700be01340148673005a003a013c0270095011e2c086cd1fca02e2013c0210112008402b80c7136e021c018802f009a017c04185d7006e1b6c02d83a3004e000c03b8001124a041c5238097146e0202001c3a3000628d46a8889b1c3a10540ae80650ce616fc98b82ed04a5000e43a8fb30cda000a013c3a30db6017c0418007004e28d46a8889b1c3a10540ae804700ca1a142df8ea504a5009e02f879d0f3e1e2400383a30db6020c7f28093129a009c03582ed022a09740338a49148e245c20681ff0211019e7868f790395009e7f280750f3a1e7c1d1880b0bae01843398615004e21e2030c09700c1011e3c483a3101638740ae80650c2a011a02dc04d00be0fec03387890fca016a03dc07b037a08bc36b404780ea1aac339879d0f3e3c3415d822f008e08244ea819680fb27645248f0d057601f2008c01102210076008801c8013004400440a58022031204fc0110705023600880ba803f004400f408980220292031c01100c5017e008805e8103041c4d886db0d9a38bc7f2866d028602e44aa80810d4e1ac4359810d0412145c9a28d09056e47a44ff40819f4e23bc523911514c1016e36d82ef03ae0f6c07f8f5313e2291c419867d1caa2ca47ee81ff0939011e3558d51113625fc3ce879f0ce6016c03a89ab04123f7c0cd804704a5009e0a4892b02461aac36d802713ae27c4523867d165201f644d822f1a4a0822013c9930db6279c0138b27135a12d433c8356804f26346d689e7004e0c7418d90792511019e00886db009a017c04183fb05de075c1ed89f1148e19f45948fdd03f601f4104891d12aa019c04088770166) (ReplayFast.packedGroup 5 0xdc00680770dc6022c00580050142023a002c01f004200a4043867300ae16fc00380c1122e2aa44e4820303fa37a4002801c80170004013808e800300bc00f8021002226dc00080210016015c01086ef0f4e3c8c0a54001800e00040838086802300bc010801f0022015c00589b7006e025c00d801500ee001c371802300ba37dc4f88ce71496011a011c73b099600ec01f40158016004405a809701620054020401b8042002c00880b5003626da008c0210022012200dc7d30002018c0ee40118042008c01b801b00ee26dc000800707f600440434023804226dc00d80010016022c1fd8037004601ac060841b044e1af4010837106f2010c022401b805e002c3d386ef0046025c02080650172131407380ab26d50046010804b003e1b8c028867f1c962a2451e8a35140235443ad8f0d04ae0eac16d82dd262d002e0108049001600bc042808e801700bc01089b70016021c355880b0022047405f40118042007c04583fb136e021c3558673006e00c436d8011008a026c02b83d50b7e353451d8a35122e35444bf81311b790046010801f009600c41fd86ab0ce61b6c00d8107112e3b8c3cf879d1492291c1ea83df13d23aa44c680a30246089426d872f03f20d5c0aa8d4b09f2004200dc021003e0fec35586730fde1fc400d862f0021006e010801f00961fc43f780310d5619cc36d8fb3277e28ec51a8a4713d225fc7ee889b1a3204c403f81fa8023008400f804b00621e7c3ce8011148e293451b89dd0aea01ec03a4011803e012c3ce879f1fba226c0cf80d9058228fc0df828880170084043802d0042006c04389b7006e00cc035808b006a01dc7998ea914920084025801f006228ec36689ff006e1b6c03b80070002002c05286850021006e010801b00d60fec0438031136e00dc045822700ae031c4a180bf14923ab475493370c12370a00dc02f004226dc01b80210062025c02d806100ce021c026805700a601dc00d8fed108e00f4039807900de15fc1718d49016500f604b81010079014e00f80590d8d013604b807101020404039404b8042020a01fc097009500ee02f809f0f92024a00ccf9d009a014c23d875505c63ed401d805500be421200ac097002a006401f806303ba024421f85e2816b025c0118041017a02d404f804b809617e203fc1fd06ae2852023c0471f4d00d604b8053009a00cc02080bd017615fc01a407580ea0822019c04d006615fc051404b820203f403f804b00dd02f6029809710a500d637b80fa8023004401a400381e2000a05dc13d000502e616a8002816b0e6400140b38306000a058ce3f000502ae89c80028153127c001404f809e)) (q (ReplayFast.packedGroup 3 0x7c010800100ae00c43c98029010e19cc30c800f008a005c06040038042002c014805b00c2013c043800d0dde01f402b82230c2a08d402e806d021e02342658002801b001c010801f0096002c01480870ce60d0401b803109ca1e4c05686db146a38a44bf808b040607f402b801d0b7e37a42a28485262e0db405780a680170084015802f004200040448039011d001e000802100d100160478039005d00060108049005e00840008007000a022c463800d00ee00dc005806b0022030405080990862006405440118052008402b85bf142e02744b88039012a0112005c0610025001e12f9050800b00bc01080010062) (q (ReplayFast.packedGroup 2 0x1400f8001004201dc08b802901160474003802100d61f5437192171d6603044f88431015227f40ea4005800e000400f8021001600a402b85bf006e000c03b87d50dc6045c004804f07f6087405b89f1146e27f450b802505fa0bec09740038042000c02b80050295000e01080370006002c01886db000e) (ReplayFast.packedGroup 0 0x210092008401b800b0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464785 : (runProg 6 (evenMask 217) (s2464785,get4 s2464785 0) p2464785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h64 h84 h107 h112 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464785 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z2853 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z3806,Z856,Z856⟩,⟨Z1522,Z4112,Z1522,Z1522⟩,(R u44 Z2175 44)⟩,⟨⟨(R u71 Z302 71),Z3198,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),(R Z3920 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2342⟩,⟨⟨Z495,Z3373,Z495,Z495⟩,⟨(R u121 Z1246 121),Z3984,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1828,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z670 70),Z3598,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4048,Z1390,Z1390⟩,Z1979,Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2896,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3854,Z902,Z902⟩,⟨Z1552,(R Z4128 u107 107),Z1552,Z1552⟩,(R u44 Z2234 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3242,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z3936,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),(R Z2378 u112 112)⟩,⟨⟨Z556,Z3425,Z556,Z556⟩,⟨(R Z1291 u58 58),(R Z4000 u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3654,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1427 u84 84),(R Z4064 u32 32),(R Z1427 u84 84),(R Z1427 u84 84)⟩,Z2025,Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3879,Z962,Z962⟩,⟨Z1573,(R Z4144 u112 112),Z1573,Z1573⟩,Z2287⟩,⟨⟨(R u65 Z409 65),Z3294,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1144 71),Z3952,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,Z2422⟩,⟨⟨Z599,Z3505,Z599,Z599⟩,⟨Z1322,Z4016,Z1322,Z1322⟩,Z1905,(R Z2694 u115 115)⟩,⟨⟨(R Z760 u32 32),Z3725,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1462,(R Z4080 u107 107),Z1462,Z1462⟩,(R u57 Z2078 57),Z2794⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3083,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z3904,Z1032,Z1032⟩,⟨Z1620,Z4160,Z1620,Z1620⟩,Z2320⟩,⟨⟨Z454,Z3320,Z454,Z454⟩,⟨Z1198,(R Z3968 u115 115),Z1198,Z1198⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R Z631 u69 69),Z3555,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1366,(R Z4032 u84 84),Z1366,Z1366⟩,(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3767,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,(R (R Z4096 u32 32) u115 115),Z1499,Z1499⟩,(R u44 Z2128 44),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2858 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3823,Z868,Z868⟩,⟨Z1528,Z4116,Z1528,Z1528⟩,Z2185⟩,⟨⟨(R u71 Z310 71),(R (R Z3205 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),(R Z3924 u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2348⟩,⟨⟨Z506,Z3380,Z506,Z506⟩,⟨(R u121 Z1255 121),Z3988,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1838,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3611,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,Z4052,Z1405,Z1405⟩,(R u71 Z1994 71),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2900,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z3861,Z911,Z911⟩,⟨(R Z1559 u32 32),(R Z4132 u112 112),(R Z1559 u32 32),(R Z1559 u32 32)⟩,(R u44 Z2238 44)⟩,⟨⟨(R u1 Z377 1),Z3247,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z3940,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2383⟩,⟨⟨Z567,Z3445,Z567,Z567⟩,⟨(R Z1295 u58 58),(R Z4004 u115 115),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2607⟩,⟨⟨(R u71 Z720 71),Z3668,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1433,Z4068,Z1433,Z1433⟩,Z2040,Z2781⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u121 Z2937 121),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z976 u52 52),Z3883,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1579,Z4148,Z1579,Z1579⟩,(R Z2299 u61 61)⟩,⟨⟨Z421,Z3301,Z421,Z421⟩,⟨(R u71 Z1152 71),Z3956,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z609,Z3512,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4020,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1915 6),(R (R Z2698 u84 84) u115 115)⟩,⟨⟨Z777,Z3737,Z777,Z777⟩,⟨Z1471,(R Z4084 u115 115),Z1471,Z1471⟩,Z2086,Z2801⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3099 u108 108) u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z3908,Z1039,Z1039⟩,⟨Z1624,Z4164,Z1624,Z1624⟩,(R Z2327 u125 125)⟩,⟨⟨Z463,Z3327,Z463,Z463⟩,⟨(R Z1214 u84 84),Z3972,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1768,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3566,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1371,(R Z4036 u84 84),Z1371,Z1371⟩,(R u70 Z1951 70),Z2733⟩,⟨⟨(R u65 Z826 65),Z3778,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1508,(R Z4100 u32 32),Z1508,Z1508⟩,Z2148,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2883 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3829,Z880,Z880⟩,⟨Z1532,Z4120,Z1532,Z1532⟩,(R u44 Z2226 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3210 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),(R Z3928 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2361⟩,⟨⟨(R Z525 u107 107),Z3386,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1261 121),Z3992,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1849 u108 108),Z2573⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1413,Z4056,Z1413,Z1413⟩,(R u71 Z2002 71),Z2762⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z924,Z3866,Z924,Z924⟩,⟨Z1564,Z4136,Z1564,Z1564⟩,(R u44 Z2242 44)⟩,⟨⟨(R u1 Z386 1),Z3257,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z3944,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,Z2390⟩,⟨⟨(R Z577 u108 108),Z3470,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1307,Z4008,Z1307,Z1307⟩,Z1886,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1451 u61 61),Z4072,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2061 u112 112),Z2785⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2944 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1009,Z3895,Z1009,Z1009⟩,⟨Z1584,Z4152,Z1584,Z1584⟩,Z2303⟩,⟨⟨Z431,(R Z3311 u112 112),Z431,Z431⟩,⟨Z1158,(R Z3960 u107 107),Z1158,Z1158⟩,Z1742,(R u44 Z2440 44)⟩,⟨⟨Z616,Z3521,Z616,Z616⟩,⟨Z1349,(R Z4024 u112 112),Z1349,Z1349⟩,(R u6 Z1923 6),Z2707⟩,⟨⟨(R Z791 u112 112),Z3756,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨(R Z1479 u125 125),Z4088,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2107 121),Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3104 u108 108) u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z3912,Z1048,Z1048⟩,Z1631,Z2331⟩,⟨⟨Z471,Z3335,Z471,Z471⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1797 u107 107) u115 115),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z650 6),Z3574,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,(R (R Z4040 u84 84) u112 112),Z1375,Z1375⟩,(R u7 Z1965 7),Z2742⟩,⟨⟨(R u65 Z834 65),Z3786,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1512,Z4104,Z1512,Z1512⟩,(R (R Z2164 u108 108) u122 122),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z895 u84 84),Z3837,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1546,(R (R Z4124 u107 107) u112 112),Z1546,Z1546⟩,(R u44 Z2230 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z3932,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2372⟩,⟨⟨(R u44 Z531 44),Z3412,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1271,(R Z3996 u107 107),Z1271,Z1271⟩,Z1858,Z2583⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1422 u84 84),Z4060,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2011,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z949 u84 84) u115 115),Z3875,(R (R Z949 u84 84) u115 115),(R (R Z949 u84 84) u115 115)⟩,⟨Z1569,(R Z4140 u112 112),Z1569,Z1569⟩,Z2278⟩,⟨⟨(R u65 Z402 65),(R Z3261 u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),Z3948,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1718,Z2398⟩,⟨⟨Z584,Z3495,Z584,Z584⟩,⟨(R Z1318 u122 122),Z4012,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1895,Z2684⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1456,Z4076,Z1456,Z1456⟩,(R u57 Z2070 57),Z2790⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z3038 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z3900,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1615,(R Z4156 u115 115),Z1615,Z1615⟩,Z2311⟩,⟨⟨Z443,(R Z3316 u112 112),Z443,Z443⟩,⟨(R Z1184 u32 32),(R Z3964 u112 112),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1746,Z2488⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,⟨Z1356,Z4028,Z1356,Z1356⟩,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3760,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1487,(R (R Z4092 u32 32) u107 107),Z1487,Z1487⟩,(R u44 Z2118 44),Z2809⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z3916,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,Z2337⟩,⟨⟨Z480,Z3352,Z480,Z480⟩,⟨(R u57 Z1232 57),Z3980,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u44 Z1801 44),(R Z2537 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3589,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,(R Z4044 u84 84),Z1383,Z1383⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨Z845,Z3792,Z845,Z845⟩,⟨Z1517,Z4108,Z1517,Z1517⟩,(R Z2168 u122 122),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2854 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3810,Z858,Z858⟩,⟨Z1523,(R Z4113 u107 107),Z1523,Z1523⟩,(R u44 Z2177 44)⟩,⟨⟨(R u71 Z303 71),Z3199,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z3921,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨Z496,Z3375,Z496,Z496⟩,⟨(R u121 Z1249 121),Z3985,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1831,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4049,Z1395,Z1395⟩,(R u71 Z1988 71),Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3858,Z903,Z903⟩,⟨Z1553,(R Z4129 u107 107),Z1553,Z1553⟩,(R u44 Z2235 44)⟩,⟨⟨Z368,Z3243,Z368,Z368⟩,⟨(R u70 Z1103 70),Z3937,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),(R Z2379 u112 112)⟩,⟨⟨Z559,Z3427,Z559,Z559⟩,⟨(R Z1292 u58 58),Z4001,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4065,Z1428,Z1428⟩,Z2028,Z2777⟩⟩,⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨(R Z973 u52 52),Z3880,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1575,(R Z4145 u112 112),Z1575,Z1575⟩,Z2291⟩,⟨⟨(R u65 Z411 65),Z3295,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),(R Z3953 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,Z2424⟩,⟨⟨(R Z601 u5 5),Z3508,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z4017,Z1328,Z1328⟩,(R u6 Z1909 6),(R (R Z2695 u84 84) u115 115)⟩,⟨⟨Z766,Z3729,Z766,Z766⟩,⟨Z1465,Z4081,Z1465,Z1465⟩,(R u57 Z2080 57),Z2796⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3085,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,(R Z3905 u84 84),Z1034,Z1034⟩,⟨Z1621,Z4161,Z1621,Z1621⟩,(R Z2323 u125 125)⟩,⟨⟨Z457,Z3321,Z457,Z457⟩,⟨Z1204,Z3969,Z1204,Z1204⟩,Z1754,(R u57 Z2499 57)⟩,⟨⟨(R Z632 u69 69),Z3559,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1367,(R Z4033 u84 84),Z1367,Z1367⟩,(R u70 Z1947 70),Z2729⟩,⟨⟨Z814,Z3769,Z814,Z814⟩,⟨Z1500,(R Z4097 u32 32),Z1500,Z1500⟩,(R u44 Z2130 44),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3826,Z870,Z870⟩,⟨Z1529,(R Z4117 u115 115),Z1529,Z1529⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z311 71),(R (R Z3206 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z3925,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2351⟩,⟨⟨Z512,Z3382,Z512,Z512⟩,⟨(R u121 Z1257 121),(R Z3989 u32 32),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1841,Z2568⟩,⟨⟨(R u70 Z679 70),Z3613,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1407,(R Z4053 u107 107),Z1407,Z1407⟩,(R u71 Z1997 71),Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3862,Z913,Z913⟩,⟨Z1561,Z4133,Z1561,Z1561⟩,(R u44 Z2239 44)⟩,⟨⟨(R u1 Z379 1),Z3254,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3941,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,Z2385⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨Z1298,Z4005,Z1298,Z1298⟩,Z1881,Z2610⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1439,(R Z4069 u112 112),Z1439,Z1439⟩,Z2043,Z2782⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u121 Z2938 121),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z977 u52 52),Z3884,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1581,Z4149,Z1581,Z1581⟩,(R Z2300 u61 61)⟩,⟨⟨Z424,Z3303,Z424,Z424⟩,⟨(R u71 Z1153 71),Z3957,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4021,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1918 6),Z2700⟩,⟨⟨(R Z787 u112 112),Z3739,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨(R Z1476 u125 125),Z4085,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2096 121),Z2802⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3100 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3909,Z1041,Z1041⟩,⟨Z1625,Z4165,Z1625,Z1625⟩,(R Z2328 u125 125)⟩,⟨⟨Z466,Z3328,Z466,Z466⟩,⟨Z1216,Z3973,Z1216,Z1216⟩,Z1769,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z641 6),Z3568,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1372,(R Z4037 u84 84),Z1372,Z1372⟩,Z1952,Z2736⟩,⟨⟨(R u65 Z828 65),Z3780,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1509,(R Z4101 u32 32),Z1509,Z1509⟩,Z2150,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2884 u52 52) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3830,Z889,Z889⟩,⟨Z1533,Z4121,Z1533,Z1533⟩,(R u44 Z2227 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z3929,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨(R Z526 u107 107),Z3388,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1263,Z3993,Z1263,Z1263⟩,(R Z1850 u108 108),Z2577⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1414,(R Z4057 u115 115),Z1414,Z1414⟩,(R u71 Z2003 71),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z3868,Z935,Z935⟩,⟨Z1565,Z4137,Z1565,Z1565⟩,(R u44 Z2243 44)⟩,⟨⟨Z391,(R Z3258 u125 125),Z391,Z391⟩,⟨(R u7 Z1124 7),(R Z3945 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,Z2392⟩,⟨⟨(R Z578 u108 108),Z3472,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1309,Z4009,Z1309,Z1309⟩,Z1889,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1453 u61 61),Z4073,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2063 u112 112),Z2786⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1013,Z3896,Z1013,Z1013⟩,⟨Z1585,(R Z4153 u115 115),Z1585,Z1585⟩,Z2304⟩,⟨⟨Z433,(R Z3313 u112 112),Z433,Z433⟩,⟨Z1163,Z3961,Z1163,Z1163⟩,Z1743,Z2444⟩,⟨⟨Z618,Z3522,Z618,Z618⟩,⟨Z1353,Z4025,Z1353,Z1353⟩,(R u6 Z1924 6),Z2710⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,⟨(R Z1480 u125 125),Z4089,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2109 121),Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3158,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),(R Z3913 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,Z2332⟩,⟨⟨Z472,Z3339,Z472,Z472⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1798 u107 107) u115 115),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z651 6),Z3575,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,(R Z4041 u84 84),Z1377,Z1377⟩,(R u7 Z1967 7),Z2745⟩,⟨⟨(R u65 Z835 65),Z3787,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1513,(R Z4105 u112 112),Z1513,Z1513⟩,(R Z2165 u108 108),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2889,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u84 84),Z3839,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1547,(R Z4125 u107 107),Z1547,Z1547⟩,(R u44 Z2231 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z3933,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R u44 Z540 44),Z3413,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1274,Z3997,Z1274,Z1274⟩,Z1860,Z2586⟩,⟨⟨(R u7 Z700 7),Z3645,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1423 u84 84),Z4061,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2017,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3876,Z952,Z952⟩,⟨Z1570,(R (R Z4141 u112 112) u115 115),Z1570,Z1570⟩,Z2280⟩,⟨⟨(R u65 Z403 65),(R Z3263 u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1130 7),Z3949,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2399⟩,⟨⟨Z590,Z3498,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4013,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1900 u69 69),Z2685⟩,⟨⟨Z739,Z3719,Z739,Z739⟩,⟨Z1457,(R Z4077 u32 32),Z1457,Z1457⟩,(R u57 Z2072 57),Z2791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3050 u107 107) u115 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z3901,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1616,(R Z4157 u115 115),Z1616,Z1616⟩,Z2313⟩,⟨⟨Z450,Z3317,Z450,Z450⟩,⟨(R Z1187 u32 32),Z3965,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1747,(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1357,Z4029,Z1357,Z1357⟩,(R u70 Z1940 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3761,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1488,(R Z4093 u32 32),Z1488,Z1488⟩,(R u44 Z2121 44),Z2811⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3182 u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z3917,Z1057,Z1057⟩,Z1637,Z2339⟩,⟨⟨Z484,Z3353,Z484,Z484⟩,⟨(R u57 Z1234 57),(R Z3981 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u44 Z1804 44),Z2541⟩,⟨⟨(R u70 Z664 70),Z3591,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,(R Z4045 u84 84),Z1384,Z1384⟩,(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨Z847,Z3801,Z847,Z847⟩,⟨Z1518,Z4109,Z1518,Z1518⟩,(R (R Z2169 u108 108) u122 122),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2855 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3816,Z860,Z860⟩,⟨Z1525,Z4114,Z1525,Z1525⟩,(R u44 Z2179 44)⟩,⟨⟨(R u71 Z308 71),Z3200,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z3922,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨Z501,Z3376,Z501,Z501⟩,⟨(R u121 Z1251 121),Z3986,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1835,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3603,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,(R Z4050 u32 32),Z1402,Z1402⟩,(R u71 Z1991 71),Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2898,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3859,Z905,Z905⟩,⟨(R Z1555 u32 32),(R Z4130 u107 107),(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R u44 Z2236 44)⟩,⟨⟨(R u1 Z370 1),Z3245,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z3938,Z1105,Z1105⟩,Z1687,(R Z2381 u112 112)⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨(R Z1293 u58 58),Z4002,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1429,Z4066,Z1429,Z1429⟩,Z2033,Z2778⟩⟩,⟨⟨⟨Z161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z161,Z161⟩,⟨(R Z974 u52 52),Z3881,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1576,(R Z4146 u112 112),Z1576,Z1576⟩,Z2294⟩,⟨⟨(R u65 Z412 65),Z3297,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1148 71),(R Z3954 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R Z602 u5 5),Z3509,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4018,Z1330,Z1330⟩,(R u6 Z1912 6),(R (R Z2696 u84 84) u115 115)⟩,⟨⟨Z768,Z3733,Z768,Z768⟩,⟨Z1466,(R Z4082 u112 112),Z1466,Z1466⟩,(R u57 Z2081 57),Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3087,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,(R Z3906 u84 84),Z1035,Z1035⟩,⟨Z1622,Z4162,Z1622,Z1622⟩,(R Z2325 u125 125)⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨(R Z1210 u84 84),Z3970,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z633,Z3563,Z633,Z633⟩,⟨Z1369,(R Z4034 u84 84),Z1369,Z1369⟩,(R u70 Z1949 70),Z2730⟩,⟨⟨(R u65 Z821 65),Z3775,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1502 u32 32),(R Z4098 u32 32),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u44 Z2132 44),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2880 u52 52) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3827,Z876,Z876⟩,⟨Z1530,Z4118,Z1530,Z1530⟩,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z312 71),(R (R Z3207 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z3926,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),Z2354⟩,⟨⟨(R Z522 u107 107),Z3384,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1258 121),(R Z3990 u32 32),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1846 u108 108),Z2570⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,⟨Z1408,Z4054,Z1408,Z1408⟩,(R u71 Z1999 71),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3863,Z916,Z916⟩,⟨Z1562,(R Z4134 u115 115),Z1562,Z1562⟩,(R u44 Z2240 44)⟩,⟨⟨(R u1 Z383 1),Z3255,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z3942,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,Z2386⟩,⟨⟨(R Z575 u108 108),Z3456,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1301,Z4006,Z1301,Z1301⟩,Z1883,Z2613⟩,⟨⟨(R u71 Z723 71),Z3684,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1440,Z4070,Z1440,Z1440⟩,Z2049,Z2783⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2942 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3885,Z1004,Z1004⟩,⟨Z1582,Z4150,Z1582,Z1582⟩,(R Z2301 u61 61)⟩,⟨⟨Z427,Z3305,Z427,Z427⟩,⟨(R u71 Z1155 71),Z3958,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R u44 Z2436 44)⟩,⟨⟨Z612,Z3517,Z612,Z612⟩,⟨(R Z1347 u59 59),(R Z4022 u107 107),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1920 6),Z2704⟩,⟨⟨(R Z789 u112 112),Z3746,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1477 u125 125),Z4086,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2098 121),Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3101 u108 108) u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3910,Z1043,Z1043⟩,⟨Z1626,Z4166,Z1626,Z1626⟩,Z2329⟩,⟨⟨Z468,Z3331,Z468,Z468⟩,⟨(R u57 Z1220 57),Z3974,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1773,Z2511⟩,⟨⟨(R u6 Z642 6),Z3570,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1373,(R (R Z4038 u84 84) u107 107),Z1373,Z1373⟩,Z1958,Z2738⟩,⟨⟨(R u65 Z830 65),Z3783,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1510,Z4102,Z1510,Z1510⟩,Z2152,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2885 u52 52) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u84 84),Z3833,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1534,Z4122,Z1534,Z1534⟩,(R u44 Z2228 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3231,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z3930,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨Z1269,Z3994,Z1269,Z1269⟩,(R Z1851 u108 108),Z2579⟩,⟨⟨(R u7 Z694 7),Z3641,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1417,Z4058,Z1417,Z1417⟩,(R u71 Z2004 71),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z947 u84 84) u115 115),Z3873,(R (R Z947 u84 84) u115 115),(R (R Z947 u84 84) u115 115)⟩,⟨Z1566,Z4138,Z1566,Z1566⟩,(R u44 Z2247 44)⟩,⟨⟨(R u65 Z396 65),(R Z3259 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z3946 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1715,Z2394⟩,⟨⟨(R Z579 u108 108),Z3479,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1312,Z4010,Z1312,Z1312⟩,Z1890,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3701,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1454 u61 61),Z4074,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2064,Z2787⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z3026 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z3897,Z1019,Z1019⟩,⟨Z1586,(R Z4154 u115 115),Z1586,Z1586⟩,Z2306⟩,⟨⟨Z437,(R Z3314 u112 112),Z437,Z437⟩,⟨Z1170,Z3962,Z1170,Z1170⟩,Z1744,(R u44 Z2446 44)⟩,⟨⟨Z619,Z3524,Z619,Z619⟩,⟨Z1354,(R Z4026 u115 115),Z1354,Z1354⟩,(R u6 Z1925 6),Z2712⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,(R Z4090 u32 32),Z1481,Z1481⟩,(R Z2112 u107 107),Z2807⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),(R Z3914 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2333⟩,⟨⟨Z474,Z3341,Z474,Z474⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1799,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z653 6),Z3577,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,(R (R Z4042 u84 84) u115 115),Z1378,Z1378⟩,(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3789,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1514,Z4106,Z1514,Z1514⟩,(R (R Z2166 u108 108) u122 122),Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2890,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3840,Z898,Z898⟩,⟨Z1549,(R (R Z4126 u107 107) u115 115),Z1549,Z1549⟩,(R u44 Z2232 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z3934,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),(R Z2376 u112 112)⟩,⟨⟨Z554,Z3415,Z554,Z554⟩,⟨Z1275,Z3998,Z1275,Z1275⟩,Z1863,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3651,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1425 u84 84),Z4062,(R Z1425 u84 84),(R Z1425 u84 84)⟩,Z2019,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3877,Z953,Z953⟩,⟨Z1571,(R Z4142 u112 112),Z1571,Z1571⟩,Z2283⟩,⟨⟨(R u65 Z405 65),Z3291,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z3950,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,Z2401⟩,⟨⟨Z593,Z3500,Z593,Z593⟩,⟨(R Z1320 u122 122),Z4014,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1901 u69 69),Z2687⟩,⟨⟨Z746,Z3721,Z746,Z746⟩,⟨Z1459,Z4078,Z1459,Z1459⟩,(R u57 Z2074 57),Z2792⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3052,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1028 u5 5),Z3902,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1617,Z4158,Z1617,Z1617⟩,Z2315⟩,⟨⟨Z451,Z3318,Z451,Z451⟩,⟨Z1191,Z3966,Z1191,Z1191⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z3548,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1358,Z4030,Z1358,Z1358⟩,(R u70 Z1941 70),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3762,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1490,(R (R Z4094 u32 32) u112 112),Z1490,Z1490⟩,Z2124,Z2812⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3918,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2340⟩,⟨⟨Z490,Z3355,Z490,Z490⟩,⟨(R u57 Z1235 57),(R Z3982 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u44 Z1810 44),Z2548⟩,⟨⟨(R u70 Z667 70),Z3593,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,(R Z4046 u84 84),Z1385,Z1385⟩,(R u7 Z1977 7),(R Z2752 u125 125)⟩,⟨⟨Z849,Z3803,Z849,Z849⟩,⟨Z1519,Z4110,Z1519,Z1519⟩,(R u44 Z2172 44),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2857 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3817,Z863,Z863⟩,⟨Z1526,(R Z4115 u112 112),Z1526,Z1526⟩,Z2181⟩,⟨⟨(R u71 Z309 71),Z3204,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),(R Z3923 u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),Z2346⟩,⟨⟨Z503,Z3378,Z503,Z503⟩,⟨(R u121 Z1252 121),Z3987,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1837,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3610,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1404,Z4051,Z1404,Z1404⟩,(R u71 Z1993 71),Z2757⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2899,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3860,Z907,Z907⟩,⟨(R Z1558 u32 32),(R Z4131 u107 107),(R Z1558 u32 32),(R Z1558 u32 32)⟩,(R u44 Z2237 44)⟩,⟨⟨(R u1 Z373 1),Z3246,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z3939,Z1110,Z1110⟩,Z1693,Z2382⟩,⟨⟨Z565,Z3443,Z565,Z565⟩,⟨(R Z1294 u58 58),(R Z4003 u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,Z2606⟩,⟨⟨(R u71 Z717 71),Z3665,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1431,(R Z4067 u107 107),Z1431,Z1431⟩,Z2034,Z2780⟩⟩,⟨⟨⟨Z163,(R u121 Z2936 121),Z163,Z163⟩,⟨(R Z975 u52 52),Z3882,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1578,(R Z4147 u115 115),Z1578,Z1578⟩,(R Z2297 u61 61)⟩,⟨⟨Z417,Z3299,Z417,Z417⟩,⟨(R u71 Z1150 71),Z3955,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z607,Z3510,Z607,Z607⟩,⟨(R Z1344 u59 59),(R Z4019 u32 32),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1914 6),(R (R Z2697 u84 84) u115 115)⟩,⟨⟨Z771,Z3735,Z771,Z771⟩,⟨Z1468,Z4083,Z1468,Z1468⟩,(R u57 Z2083 57),Z2800⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3096,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z3907,Z1037,Z1037⟩,⟨Z1623,Z4163,Z1623,Z1623⟩,(R Z2326 u125 125)⟩,⟨⟨Z460,Z3325,Z460,Z460⟩,⟨(R Z1212 u84 84),Z3971,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3564,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1370,(R (R Z4035 u32 32) u84 84),Z1370,Z1370⟩,(R u70 Z1950 70),Z2732⟩,⟨⟨(R u65 Z824 65),Z3776,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1505 u32 32),(R Z4099 u32 32),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2142 u58 58),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2881 u52 52) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3828,Z878,Z878⟩,⟨Z1531,Z4119,Z1531,Z1531⟩,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z313 71),(R (R Z3209 u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),(R Z3927 u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨(R Z524 u107 107),Z3385,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u121 Z1260 121),Z3991,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1847 u108 108),Z2571⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,⟨Z1411,(R Z4055 u112 112),Z1411,Z1411⟩,(R u71 Z2000 71),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3864,Z919,Z919⟩,⟨Z1563,Z4135,Z1563,Z1563⟩,(R u44 Z2241 44)⟩,⟨⟨(R u1 Z385 1),Z3256,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z3943,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,Z2388⟩,⟨⟨(R Z576 u108 108),Z3469,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1303,Z4007,Z1303,Z1303⟩,Z1884,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1450 u61 61),(R Z4071 u115 115),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2059 u112 112),Z2784⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2943 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,Z3886,Z1006,Z1006⟩,⟨Z1583,Z4151,Z1583,Z1583⟩,(R Z2302 u61 61)⟩,⟨⟨Z428,Z3308,Z428,Z428⟩,⟨(R u71 Z1156 71),(R Z3959 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1741,Z2437⟩,⟨⟨Z613,Z3519,Z613,Z613⟩,⟨(R Z1348 u59 59),Z4023,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1921 6),Z2706⟩,⟨⟨(R Z790 u112 112),Z3749,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨(R Z1478 u125 125),Z4087,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2100 121),Z2804⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3102 u108 108) u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z3911,Z1045,Z1045⟩,⟨Z1629,Z4167,Z1629,Z1629⟩,Z2330⟩,⟨⟨Z469,Z3333,Z469,Z469⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1796 u107 107) u115 115),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z644 6),Z3572,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1374,(R Z4039 u84 84),Z1374,Z1374⟩,(R u7 Z1962 7),Z2739⟩,⟨⟨(R u65 Z832 65),Z3784,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1511,(R Z4103 u107 107),Z1511,Z1511⟩,Z2161,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z894 u84 84),Z3835,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1545,(R Z4123 u107 107),Z1545,Z1545⟩,(R u44 Z2229 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z3931,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2365⟩,⟨⟨Z529,Z3410,Z529,Z529⟩,⟨Z1270,(R Z3995 u107 107),Z1270,Z1270⟩,Z1852,Z2580⟩,⟨⟨(R u7 Z695 7),Z3642,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1420,Z4059,Z1420,Z1420⟩,Z2005,Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z948 u84 84) u115 115),Z3874,(R (R Z948 u84 84) u115 115),(R (R Z948 u84 84) u115 115)⟩,⟨Z1567,Z4139,Z1567,Z1567⟩,Z2276⟩,⟨⟨(R u65 Z399 65),(R Z3260 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z3947,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,Z2396⟩,⟨⟨Z580,Z3491,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4011,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3710,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1455,Z4075,Z1455,Z1455⟩,(R u57 Z2067 57),Z2788⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z3029 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z3898,Z1022,Z1022⟩,⟨Z1614,(R Z4155 u115 115),Z1614,Z1614⟩,Z2307⟩,⟨⟨Z440,(R Z3315 u112 112),Z440,Z440⟩,⟨Z1176,(R Z3963 u112 112),Z1176,Z1176⟩,Z1745,(R Z2459 u64 64)⟩,⟨⟨Z622,Z3525,Z622,Z622⟩,⟨Z1355,Z4027,Z1355,Z1355⟩,(R u70 Z1935 70),Z2713⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1486,(R Z4091 u32 32),Z1486,Z1486⟩,Z2117,Z2808⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1054 u69 69),Z3915,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,Z2335⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨(R u57 Z1231 57),Z3979,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1800,(R u121 Z2532 121)⟩,⟨⟨Z656,Z3579,Z656,Z656⟩,⟨Z1379,(R Z4043 u84 84),Z1379,Z1379⟩,(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨Z840,Z3791,Z840,Z840⟩,⟨Z1516,(R Z4107 u115 115),Z1516,Z1516⟩,(R (R Z2167 u108 108) u122 122),Z2836⟩⟩⟩,⟨⟨⟨⟨Z35,Z2892,Z35,Z35⟩,⟨Z900,Z3841,Z900,Z900⟩,⟨Z1550,(R Z4127 u107 107),Z1550,Z1550⟩,(R u44 Z2233 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z3935,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),(R Z2377 u112 112)⟩,⟨⟨Z555,Z3417,Z555,Z555⟩,⟨Z1280,(R Z3999 u112 112),Z1280,Z1280⟩,Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3653,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1426 u84 84),Z4063,(R Z1426 u84 84),(R Z1426 u84 84)⟩,Z2023,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z3878,Z956,Z956⟩,⟨Z1572,(R Z4143 u112 112),Z1572,Z1572⟩,Z2285⟩,⟨⟨(R u65 Z408 65),Z3292,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),Z3951,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,Z2404⟩,⟨⟨Z596,Z3501,Z596,Z596⟩,⟨(R Z1321 u122 122),(R Z4015 u84 84),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1903 u69 69),Z2690⟩,⟨⟨Z752,Z3722,Z752,Z752⟩,⟨Z1460,Z4079,Z1460,Z1460⟩,(R u57 Z2076 57),Z2793⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z3903,Z1031,Z1031⟩,⟨Z1618,Z4159,Z1618,Z1618⟩,Z2317⟩,⟨⟨Z453,Z3319,Z453,Z453⟩,⟨Z1193,(R Z3967 u115 115),Z1193,Z1193⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨(R Z630 u69 69),Z3550,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z4031,Z1365,Z1365⟩,(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3763,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1491,(R Z4095 u32 32),Z1491,Z1491⟩,Z2126,Z2813⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3184 u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),(R Z3919 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2341⟩,⟨⟨Z493,Z3372,Z493,Z493⟩,⟨Z1237,Z3983,Z1237,Z1237⟩,(R Z1822 u52 52),Z2560⟩,⟨⟨(R u70 Z668 70),Z3596,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,(R Z4047 u84 84),Z1389,Z1389⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z854,Z3805,Z854,Z854⟩,⟨Z1520,Z4111,Z1520,Z1520⟩,(R u44 Z2174 44),Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464785 ok2464785)
