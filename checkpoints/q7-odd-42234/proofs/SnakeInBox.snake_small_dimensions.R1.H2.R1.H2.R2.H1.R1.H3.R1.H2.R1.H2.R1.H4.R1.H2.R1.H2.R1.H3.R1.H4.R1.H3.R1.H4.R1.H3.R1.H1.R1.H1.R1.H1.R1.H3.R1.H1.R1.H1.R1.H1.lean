import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136904835801273) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 109962437656616) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779568176) (lf 9150593986187843240088)) (node (node (lf 954848893111279762) (lf 3244301) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 1026937276964864197) (lf 123710025162911)) (node (node (lf 50029725442067) (lf 3359031) (lf 50029725442067) (lf 50029725442067)) (lf 855784546461073558) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 10625756950164884652056) (lf 3514795) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855787295844221098) (lf 14698586323) (lf 7584211051))) (node (node (node (lf 630829) (lf 8523735103) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 125356405981236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197630113) (lf 999920078253867162)) (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 123159932829786) (lf 132503030833321) (lf 132503030833321)) (lf 117661570236615) (lf 53332555735073)) (node (node (lf 981886983952629915) (lf 3473729) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279119913) (lf 14832738501) (lf 136904835670185)) (node (node (lf 1306066984232058915) (lf 3178861) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557187741) (lf 121510599237829) (lf 132507192090799))) (node (node (node (lf 10134659219) (lf 141304358904033) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161600707) (lf 121510733455517)) (node (node (lf 31337759301653) (lf 3277089) (lf 31337759301653) (lf 31337759301653)) (node (lf 1387141674337476644) (lf 131957099724906) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 119310502125705) (lf 141302345474257)) (node (node (lf 14832378013) (lf 3424585) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 16040730831) (lf 131407411962059)) (node (node (lf 125906229469349) (lf 3449251) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 119311441748119) (lf 132507192107241))) (node (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 123158187999296) (lf 3154468903) (lf 3154468903)) (lf 11953940561512800755778) (lf 69825498701903)) (node (node (lf 88520954912905) (lf 3506473) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 58829040083011) (lf 59930162274341)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 12396644407632502292552) (lf 62129722662957)) (node (node (lf 12215189671) (lf 100065759117336) (lf 12215189671) (lf 12215189671)) (lf 140200686117047) (lf 123709622509721) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 128654135607336) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421881) (lf 6376104027)) (node (node (lf 1237015) (lf 3162383) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 10404369013426501156891) (lf 3506487) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813337) (lf 6241787981) (lf 196819963920422)) (node (node (lf 123708011454623) (lf 3424613) (lf 123708011454623) (lf 123708011454623)) (lf 855786745484361882) (lf 14430134467) (lf 7584211023))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 1474612) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 1810525)) (node (node (lf 100615985488019) (lf 3375385) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328744) (lf 139652607492186) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 40136939708425) (lf 1585320401457250336)) (node (node (lf 2214830101) (lf 3391811) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 1695823) (lf 1117020815994978472)) (node (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 990910679573217476) (lf 140203773485231))) (node (node (node (lf 10403111059) (lf 141303956250817) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 8338874188302428700867) (lf 1008927827197329564)) (node (node (lf 10330428896601853558792) (lf 3178789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608667668) (lf 1966192) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107668906181) (lf 141302345375905)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 14966972615) (lf 1071986469458690250)) (node (node (lf 125356406538405) (lf 3187075) (lf 125356406538405) (lf 125356406538405)) (lf 34638576148527) (lf 999917878962176198) (lf 141303419363537))) (node (node (node (lf 10182836931263069331474) (lf 3416479) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 91277957943850287122169894) (lf 136352327729216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973103861798) (lf 113813212455107) (lf 130307766132963)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (lf 11584834534455803985946) (lf 123709085573321) (lf 132507057873101)) (node (node (lf 10920724719606218145828) (lf 116558433779736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 105015911309471) (lf 123709622493385) (lf 1859763)))) (node (node (node (node (lf 145138219417609) (lf 1040475) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 122610379350219)) (node (node (lf 47832447000599) (lf 3293455) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795126824) (lf 119861129461846) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5839118407) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023607) (lf 7315628109) (lf 132506789388489)) (node (node (lf 123708011454617) (lf 3359079) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 8043744303020015894674) (lf 8523735147))) (node (node (node (lf 1695903) (lf 140754603065566) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 819742003801809042) (lf 3490073) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12282405043) (lf 136354475212896) (lf 12282405043) (lf 12282405043)) (lf 1477224663142137864) (lf 123710025179345)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (lf 101717107974297) (lf 5302214727) (lf 7315742763)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (lf 851282596235411612) (lf 990909030104334484) (lf 1974385))) (node (node (node (lf 14161240211) (lf 1157564758855909568) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 1826911)) (node (node (lf 84122774184073) (lf 3162407) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 2080894) (lf 99517816152213) (lf 99517816152213)) (lf 128107668906121) (lf 9445746397716005126304)) (node (node (lf 6375612447) (lf 3342673) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 1712209) (lf 1071985919098699946)) (node (node (lf 3154452519) (lf 3416479) (lf 3154452519) (lf 3154452519)) (lf 96114251527134608856825886) (lf 999917878962077846) (lf 141303419347121))) (node (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 117661166649416) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 105785658228184424395685918)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973036613654) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 1318945) (lf 3211615) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 97318121824421) (lf 131951596797976) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 119311307448473) (lf 3080313)))) (node (node (node (node (lf 11275534473) (lf 745531) (lf 11275534473) (lf 11275534473)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 121510733373595)) (node (node (lf 47832447049751) (lf 3424531) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 15906480331) (lf 128108474212521)) (node (node (lf 1008911880453079192) (lf 3506535) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11658630518499585654812) (lf 186923151433748) (lf 8523735087))) (node (node (node (lf 1543675923) (lf 140203706269886) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 128655075131446) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 123709890978005)) (node (node (lf 963870386419851410) (lf 3277083) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (lf 110514274869385) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (lf 136902151184567) (lf 7449862223) (lf 131407546245291)) (node (node (lf 10773132750418941878306) (lf 3252619) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356244527) (lf 188022797295686) (lf 1657386792662171728))) (node (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 53332690034719)) (node (node (lf 119307817394327) (lf 3375401) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 8560262138234951729288) (lf 15369789635)) (node (node (lf 6375858207) (lf 3473749) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594008) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 3691372583) (lf 3473791) (lf 3691372583) (lf 3691372583)) (lf 106115691405471) (lf 136903762043093) (lf 132506789224625))) (node (node (node (lf 117108525703317) (lf 3227913) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (lf 954875284611965122) (lf 140202833862875)) (node (node (lf 7969822190145161576584) (lf 3424565) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530086) (lf 129207314800843) (lf 1062977070778040516)) (node (node (lf 53328528777241) (lf 3408225) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 1080978823360118984) (lf 1080994218401956012)) (node (node (lf 101716705222823) (lf 98967321215016) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 136904298930329) (lf 25233924152))))) (node (node (node (node (node (lf 548883) (lf 140754200363224) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 116559507521576) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568160) (lf 9150593986187843141784)) (node (node (lf 954862087250813074) (lf 3260685) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 62125695688745) (lf 123159530176596) (lf 62125695688745) (lf 62125695688745)) (lf 1630279) (lf 140202833862863)) (node (node (lf 50029859659795) (lf 3408183) (lf 50029859659795) (lf 50029859659795)) (lf 1515577) (lf 5436448843) (lf 7449665575)) (node (node (lf 88521357631641) (lf 3539297) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844221082) (lf 14295916739) (lf 69826572574827))) (node (node (node (lf 147339658756124) (lf 8523604031) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 999920078253801626)) (node (node (lf 100615985504407) (lf 3162391) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607917) (lf 131956025983066) (lf 132504104607917) (lf 132504104607917)) (lf 117661570228418) (lf 1585320401457348688)) (node (node (lf 981886983952621714) (lf 3506497) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119897) (lf 15906480325) (lf 1117024664621449416)) (node (node (lf 1351717) (lf 3309933) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 121510599237781) (lf 140203907735759))) (node (node (node (lf 10403094675) (lf 141304358904001) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 123709890928845)) (node (node (lf 18143619768329) (lf 3359011) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387141674337476628) (lf 136355146301546) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128106595147913) (lf 141302345474209)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 13893198023) (lf 131407411962027)) (node (node (lf 125906229502117) (lf 3473785) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 122610110881991) (lf 141303419363561))) (node (node (node (lf 46731190542357) (lf 3260675) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (lf 11953940565911115702338) (lf 69825498701855)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 12175256455500821782594) (lf 195720318328900)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (lf 4228358203) (lf 12396716465226540220488) (lf 13429734148749316948012)) (node (node (lf 12215238823) (lf 102264782405656) (lf 12215238823) (lf 12215238823)) (lf 140200686117039) (lf 136903762043081) (lf 9445818464106941382832)))) (node (node (node (node (lf 1589394) (lf 1153058409375531192) (lf 1589394) (lf 1589394)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (lf 106115691421857) (lf 6376087579)) (node (node (lf 47830433718291) (lf 3211535) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (lf 5302198343) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3522871) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 7315529805) (lf 24025546790)) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 14430134419) (lf 7584210991))) (node (node (node (lf 13691617436) (lf 141304358887615) (lf 13691617436) (lf 13691617436)) (node (lf 102266259734699) (lf 139650057355316) (lf 102266259734699) (lf 102266259734699)) (lf 9445602264933327044768) (lf 53332555817045)) (node (node (lf 118208171532435) (lf 3408153) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080969475564880044) (lf 125359358771296) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1477224663142154308) (lf 1585320401323032608)) (node (node (lf 4093911069) (lf 3457347) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 5436465223) (lf 1117024664621220008)) (node (node (lf 29140078338083) (lf 3342703) (lf 29140078338083) (lf 29140078338083)) (lf 864795044787683500) (lf 8117540287063797563540) (lf 1080995317913600174))) (node (node (node (lf 12013723795) (lf 141303956119745) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 1008927827197264028)) (node (node (lf 10330428900450345598984) (lf 3195173) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (lf 119310502109321) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 16040714439) (lf 1071986469458690218)) (node (node (lf 125356406571173) (lf 3195259) (lf 125356406571173) (lf 125356406571173)) (lf 34638576148511) (lf 8191327264458147414166) (lf 141303419363505))) (node (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 1572928) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 101715631349897) (lf 3391789) (lf 101715631349897) (lf 101715631349897)) (lf 1396149973103861782) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 10920724715757726105608) (lf 117657945423896) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866551) (lf 136904298930389) (lf 1728691)))) (node (node (node (node (lf 145140366901257) (lf 1040443) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 122610379350171)) (node (node (lf 30238650327059) (lf 3326223) (lf 30238650327059) (lf 30238650327059)) (node (lf 97318524526761) (lf 123159664394326) (lf 97318524526761) (lf 97318524526761)) (lf 12027664488512367419458) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3211583) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 14027432139) (lf 132506789388457)) (node (node (lf 864779649745649816) (lf 3408231) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504349) (lf 1744981) (lf 7449960527))) (node (node (node (lf 1695919) (lf 140754603065534) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 116560447045686) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 53332555767885)) (node (node (lf 963857191877664914) (lf 3522841) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12550840499) (lf 1835104) (lf 12550840499) (lf 12550840499)) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 6241624093) (lf 3342661) (lf 6241624093) (lf 6241624093)) (lf 136901614297269) (lf 6375989323) (lf 7449960491)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (lf 864795044384964764) (lf 990910679573102740) (lf 62129856946257))) (node (node (node (lf 7748434236364146507923) (lf 1157564758855778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 119307280507029) (lf 3211559) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447589) (lf 8560262142083443769540) (lf 9445746397715736690848)) (node (node (lf 2080595991) (lf 3375445) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 53331750412361) (lf 1941613)) (node (node (lf 3691323431) (lf 3359103) (lf 3691323431) (lf 3691323431)) (lf 96114251522628260181950494) (lf 999917328870719638) (lf 132507057660081))) (node (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 105785658223678075989245982)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957911) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648923) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 101716168335525) (lf 136349643374616) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 136903762026649) (lf 25233924152)))) (node (node (node (node (lf 13423018121) (lf 1702429935492874298) (lf 13423018121) (lf 13423018121)) (node (lf 25841543503907) (lf 116560312827956) (lf 25841543503907) (lf 25841543503907)) (lf 106115557105825) (lf 122610245066955)) (node (node (lf 10256632915856673923090) (lf 3522835) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 118211393151171) (lf 1843297)) (node (node (lf 120409073868947) (lf 3375425) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 14027432133) (lf 136905372803273)) (node (node (lf 1008911880453062808) (lf 3539303) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11658617006051033448476) (lf 186922681532436) (lf 110621361578709332567638062))) (node (node (node (lf 1812111379) (lf 141304358969585) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 123709890977997)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (lf 119311039013063) (lf 123709890961617)) (node (node (lf 14832345243) (lf 3342663) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 14027448523) (lf 130307900334283)) (node (node (lf 10773348923201055662114) (lf 3375481) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244511) (lf 188022797295638) (lf 1657386792662171696))) (node (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 53332690001999)) (node (node (lf 101715094462601) (lf 3408169) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571364) (lf 8560262142083443769480) (lf 15772442819)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (lf 9150418326558640242840) (lf 62127843418185) (lf 59930565189709)) (node (node (lf 10846928735012546469922) (lf 3506559) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200686117051) (lf 119311441764505) (lf 9445818464107210014928))) (node (node (node (lf 117110136316053) (lf 3326217) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 1638472) (lf 16040452263) (lf 16040452263)) (lf 1026932878649893058) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 3473717) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530070) (lf 129207314768067) (lf 1062977070778040484)) (node (node (lf 53330676293661) (lf 3440993) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 1080987069898670284) (lf 1067481769849749676)) (node (node (lf 128105521160359) (lf 100066832859176) (lf 128105521160359) (lf 128105521160359)) (lf 1581121) (lf 136903761928345) (lf 141303956185305))))) (node (node (node (node (node (lf 548899) (lf 140754200363192) (lf 548899) (lf 548899)) (node (lf 128105521160357) (lf 117659019165736) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238511067168) (lf 9150593986187708924056)) (node (node (lf 954862087519248530) (lf 3293453) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62126769446959) (lf 125358553464916) (lf 62126769446959) (lf 62126769446959)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 10404224882845128286226) (lf 3424567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558581) (lf 5167996997) (lf 24025874502)) (node (node (lf 106113677910169) (lf 3375461) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 14295916691) (lf 62129856929871))) (node (node (node (lf 1417373) (lf 69826438225983) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 990912328639266970)) (node (node (lf 118208171548823) (lf 3227927) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607913) (lf 136354072559706) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 1585320401457348640)) (node (node (lf 1286173) (lf 3522881) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 15906611405) (lf 1117024664621449384)) (node (node (lf 24741763391523) (lf 3342701) (lf 24741763391523) (lf 24741763391523)) (lf 103916399665309) (lf 119311307415701) (lf 140203907735727))) (node (node (node (lf 12013707411) (lf 141304358772929) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 123709890928797)) (node (node (lf 31338296188937) (lf 3391779) (lf 31338296188937) (lf 31338296188937)) (node (lf 1387139475112755220) (lf 1917034) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119311039013061) (lf 123709622460577)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 14966972619) (lf 131407411765419)) (node (node (lf 98967590600869) (lf 3506553) (lf 98967590600869) (lf 98967590600869)) (lf 69823350956079) (lf 122609976631495) (lf 132507192074449))) (node (node (node (lf 46732801155093) (lf 3326211) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 128655746220096) (lf 7449468967) (lf 7449468967)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 12175328513094859710530) (lf 195720318328868)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (lf 4094124075) (lf 114912858317001) (lf 13429720636300764741676)) (node (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 119311441666201) (lf 9445818463007429755056)))) (node (node (node (node (lf 1122313) (lf 1153058409375531192) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 12765570287955624935450)) (node (node (lf 30238650343447) (lf 3244303) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446953) (lf 1736788) (lf 62126769446953) (lf 62126769446953)) (lf 5839069255) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3391803) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 6241755205) (lf 196819963920422)) (node (node (lf 123705863938201) (lf 3506533) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 14698569923) (lf 69826572574799))) (node (node (node (lf 148439304618014) (lf 141304358756543) (lf 148439304618014) (lf 148439304618014)) (node (lf 128654538801323) (lf 102266795671606) (lf 128654538801323) (lf 128654538801323)) (lf 9445602263833815416992) (lf 53332555817037)) (node (node (lf 118209782145171) (lf 3424537) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080969475564880040) (lf 128657893703776) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1477220814650114056) (lf 123710025212121)) (node (node (lf 6241394717) (lf 3490115) (lf 6241394717) (lf 6241394717)) (lf 106115288719541) (lf 6376005711) (lf 1925227)) (node (node (lf 55528357404707) (lf 3375473) (lf 55528357404707) (lf 55528357404707)) (lf 864795044787683484) (lf 990910679573217428) (lf 1144046262788145326))) (node (node (node (lf 14161207443) (lf 141303419248833) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 46734143692867) (lf 995415378645057692)) (node (node (lf 10330428900450345582600) (lf 3227941) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101716973740181) (lf 2031736) (lf 101716973740181) (lf 101716973740181)) (lf 128106595131529) (lf 8302034753247350751392)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 999917878962176150) (lf 141303419347177))) (node (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 119307817394313) (lf 3440943) (lf 119307817394313) (lf 119307817394313)) (lf 1396146674501730326) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 10920724719606218145800) (lf 125354526933016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551866543) (lf 123709622493337) (lf 15168323762)))) (node (node (node (node (lf 145140367032329) (lf 876635) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 121510733439179)) (node (node (lf 47830836371475) (lf 3358995) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783085) (lf 125358687682646) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 13758980293) (lf 136904835899593)) (node (node (lf 1008894837821505688) (lf 3424615) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738221977645) (lf 51132995510293) (lf 7449960495))) (node (node (node (lf 13825851550) (lf 140754602934462) (lf 13825851550) (lf 13825851550)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (lf 1450199766641705027) (lf 53332555767837)) (node (node (lf 963870386017198226) (lf 3162395) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (lf 119310502125765) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3162439) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 6375989319) (lf 13355938164705535279146)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 1761367) (lf 62129856946225))) (node (node (node (lf 1220629) (lf 1157564758318907584) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 1523770) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 88520954929289) (lf 3227943) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447573) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 4228112407) (lf 3391829) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 62127843434569) (lf 62129722712165)) (node (node (lf 3154436131) (lf 3383707) (lf 3154436131) (lf 3154436131)) (lf 106115691405495) (lf 123709622509781) (lf 141303419314385))) (node (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 7969822190145161576596) (lf 3375413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 53330676293663) (lf 3342687) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 132506252353737) (lf 1080994218402152652)) (node (node (lf 92919941079177) (lf 1245208) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 136904298930377) (lf 25233924152)))) (node (node (node (node (lf 13423149193) (lf 2089087) (lf 13423149193) (lf 13423149193)) (node (lf 58826892337187) (lf 117659824472116) (lf 58826892337187) (lf 58826892337187)) (lf 141300197728417) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 3178773) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607919) (lf 1753174) (lf 132504104607919) (lf 132504104607919)) (lf 113263121064130) (lf 53332690051153)) (node (node (lf 837756402579759250) (lf 3408193) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 14832771277) (lf 136905372803241)) (node (node (lf 2617548835) (lf 3391851) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 1531274456545656852) (lf 140203907735787))) (node (node (node (lf 1812127763) (lf 141304358969569) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 123709890977949)) (node (node (lf 18143619768341) (lf 3211553) (lf 18143619768341) (lf 18143619768341)) (node (lf 837769598330101906) (lf 1867876) (lf 837769598330101906) (lf 837769598330101906)) (lf 114912455614601) (lf 141302345474265)) (node (node (lf 10805813397) (lf 3375433) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 14027448519) (lf 130307900334251)) (node (node (lf 99517413531813) (lf 3408249) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 188022327394326) (lf 1657386792661942320))) (node (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 69825498701911)) (node (node (lf 119307280507017) (lf 3424553) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571348) (lf 8560262142083443753096) (lf 128658163130562)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 62128917192781) (lf 59930565189677)) (node (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 123709622509769) (lf 9445818464107210014896))) (node (node (node (lf 117110136348821) (lf 3178765) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (lf 1026937276696404162) (lf 123710025162959)) (node (node (lf 1269787) (lf 3506485) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 981897982156300482) (lf 1044961022799544484)) (node (node (lf 53330676293657) (lf 3473761) (lf 53330676293657) (lf 53330676293657)) (lf 102816351084699) (lf 1080987069898653896) (lf 1080994217999302828)) (node (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260913) (lf 9150593986187843240136) (lf 141303956185273))))) (node (node (node (node (node (lf 141841429446674) (lf 140754200232120) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447385737) (lf 119858042454056) (lf 128104447385737) (lf 128104447385737)) (lf 11806208974138999439392) (lf 1794139)) (node (node (lf 954862087519273109) (lf 3326221) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 35737416605737) (lf 128657088397396) (lf 35737416605737) (lf 35737416605737)) (lf 4899528771) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3473719) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 5436448837) (lf 24025874470)) (node (node (lf 123705863954585) (lf 3391845) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 14698602707) (lf 8523751535))) (node (node (node (lf 1679517) (lf 1720444884026638398) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 136351522422836) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 999919527894007962)) (node (node (lf 118209782161559) (lf 3277079) (lf 118209782161559) (lf 118209782161559)) (node (lf 864788446912544936) (lf 1785946) (lf 864788446912544936) (lf 864788446912544936)) (lf 44535120453701) (lf 12986944728738600452128)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 8707854109071898132676) (lf 1080992018976014504)) (node (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 121510330671253) (lf 140203773485263))) (node (node (node (lf 14161191059) (lf 141303956250849) (lf 14161191059) (lf 14161191059)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 1008927827197329612)) (node (node (lf 10330428900450345598996) (lf 3522851) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1387141674136010772) (lf 139653681234026) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 128107132035269) (lf 141302345441441)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 16040714443) (lf 129207851638955)) (node (node (lf 125355869667493) (lf 3539321) (lf 125355869667493) (lf 125355869667493)) (lf 69823350956063) (lf 122609976533143) (lf 132507192074417))) (node (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 119307280490633) (lf 3195179) (lf 119307280490633) (lf 119307280490633)) (lf 34638307581975) (lf 12175328519692063703115) (lf 195719848296484)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (lf 4228341803) (lf 132505178595533) (lf 132507057873125)) (node (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 136903762043033) (lf 1859795)))) (node (node (node (node (lf 40134926082057) (lf 1040491) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 1376296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 122610379350227)) (node (node (lf 47830836387863) (lf 3260687) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215908654132681343016) (lf 139652204838996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 5839052867) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 7315497029) (lf 136905372803301)) (node (node (lf 123708011454621) (lf 3539301) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026797) (lf 14698569875) (lf 69826572574767))) (node (node (node (lf 1433759) (lf 140203773386943) (lf 1433759) (lf 1433759)) (node (lf 128655344107691) (lf 105565330604086) (lf 128655344107691) (lf 128655344107691)) (lf 1597507) (lf 53332555816989)) (node (node (lf 118209782210711) (lf 3473689) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080969475564863656) (lf 131956428636256) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1477224663142154248) (lf 141302345490653)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (lf 101717107974313) (lf 7449747535) (lf 7449976939)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (lf 864795044787617948) (lf 972894631594852500) (lf 1144045712696787118))) (node (node (node (lf 12013756563) (lf 1157564758855909600) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 1008927826794610844)) (node (node (lf 88520954929301) (lf 3326245) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996995733) (lf 139654620758136) (lf 103915996995733) (lf 103915996995733)) (lf 128107668971721) (lf 9445746397716005191840)) (node (node (lf 4228128799) (lf 3211601) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 8781650092566125297862) (lf 1062978719843958954)) (node (node (lf 2751782947) (lf 3309947) (lf 2751782947) (lf 2751782947)) (lf 69823216672815) (lf 972895731106496662) (lf 132507057856721))) (node (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 105785658228184424664121374)) (node (node (lf 119309428072601) (lf 3178801) (lf 119309428072601) (lf 119309428072601)) (lf 11437260579666835849238) (lf 120410282221763) (lf 130307497681093)) (node (node (lf 8191210140627843104918) (lf 3342685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 10920724719606218129416) (lf 128653061865496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866527) (lf 136903762026697) (lf 2039929)))) (node (node (node (node (lf 110512261243017) (lf 876603) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 121510733439131)) (node (node (lf 47832446984211) (lf 3391763) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849709) (lf 128657222615126) (lf 132503030849709) (lf 132503030849709)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 14832738507) (lf 136904835899561)) (node (node (lf 1008911880453079196) (lf 3457383) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738221977629) (lf 186923151433796) (lf 8523735119))) (node (node (node (lf 1204243) (lf 1153061708313116862) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 125356540198966) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 12839366271999406604316)) (node (node (lf 963870386419859607) (lf 3195163) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12550856883) (lf 128658162139236) (lf 12550856883) (lf 12550856883)) (lf 128106595147973) (lf 141302345490641)) (node (node (lf 10537361557) (lf 3211591) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 7449731143) (lf 131407546245323)) (node (node (lf 55528894341157) (lf 3506545) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 52232641372183) (lf 62129856716849))) (node (node (node (lf 29138736029715) (lf 1157561459784024256) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 101715631349911) (lf 3309863) (lf 101715631349911) (lf 101715631349911)) (lf 101716973625493) (lf 8560226109437932765320) (lf 15772459235)) (node (node (lf 6375596055) (lf 3424597) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594024) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 3691307043) (lf 3441023) (lf 3691307043) (lf 3691307043)) (lf 106115691405487) (lf 119311441764553) (lf 141303419314353))) (node (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 7969822186296669536392) (lf 3391797) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 35736342732825) (lf 3375457) (lf 35736342732825) (lf 35736342732825)) (lf 105015911276715) (lf 1008921229322191048) (lf 1080994218402152620)) (node (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 123709622395033) (lf 25233924152)))) (node (node (node (node (lf 368669) (lf 8523735135) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 123157382692916) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695649) (lf 999920078253867210)) (node (node (lf 100615582834835) (lf 3195157) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766697) (lf 139652339056726) (lf 106114751766697) (lf 106114751766697)) (lf 117661167575234) (lf 53332690051105)) (node (node (lf 981871590655615122) (lf 3440961) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 15906513101) (lf 132506789159081)) (node (node (lf 2886000675) (lf 3441003) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 1531274456545656852) (lf 132507192090831))) (node (node (node (lf 1234000593027235859) (lf 141304358969537) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315365933) (lf 1490998) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 13745439023113) (lf 3244321) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 128107668906183) (lf 123709890961569)) (node (node (lf 12684894365) (lf 3408201) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 14966989007) (lf 130307900137643)) (node (node (lf 125905692598437) (lf 3424633) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 1540282755446259734) (lf 1657386792527724592))) (node (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (lf 11953868503918762827842) (lf 53332690001951)) (node (node (lf 119309428007063) (lf 3457321) (lf 119309428007063) (lf 119309428007063)) (lf 828761849185206420) (lf 1663051) (lf 1876069)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 11678318759) (lf 98966247473176) (lf 11678318759) (lf 11678318759)) (lf 106115691372703) (lf 136904298930391) (lf 8892402629997261095088))) (node (node (node (lf 810733705035423890) (lf 3195149) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8781505959783715651750) (lf 117661971955796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964839618) (lf 140202833862871)) (node (node (lf 32437539397651) (lf 3522869) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552431766) (lf 1053955576194228418) (lf 1062975421309026468)) (node (node (lf 10625612834976808796184) (lf 3490145) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 7010609527555859234970) (lf 14430150867) (lf 1957999)) (node (node (lf 97318121808009) (lf 105564391079976) (lf 97318121808009) (lf 97318121808009)) (lf 35738356162593) (lf 8265118743802991411352) (lf 141303956054201))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ea669c09100ca16ec66982c299b70a343dd4cd98abe335e32986a299ab1dfc3824cd3987623d2668c58f0239333e24184d6999b1dfc4184ccb867a0bf2664cc5b16e5331e1a48804998b05cc3544cc398b61b92660c7f9169e1b9265fc4ff0c4d32f619487f6924b1b743f6487190e2249265dc33305620b6a65cc55f0f7132de2af87be996b0cb42164cb3889e12142564cb1812232be1db82ea995b074c3854cab876e2bfe3fb8aff05d532a63ad845d0dc5329e48089d5115132963aa86e280c305dc03080c690bb273442e488b911600b2582c023160a2342651c0910b79328611d8235080d327e04882ec993b1ee457989ac99370f0404c82ea99331dfc3844c9782ea0f042024c958692085a649c1cd1919324603082c2991f01942cd4c8d8e0e2bde57b899099170e342014c89839a1c1a643c31d190b0e341604c8383461d4c3724c818eaa31e243ec87d004531fe32886d098fb06d45b94c7b80ca166263cc45b0dc531de62d86e298eb0c8c3fa485b975a1b8a42cc85b10b131ce24685b898e31fc403289c5175e1662637c0650585262e22d86e31316165a5e9c58717a52e7e5cf86e4928f27244a343ad8872145423f43ab875a00941d54c6d8b021882607c573181d31ae02580b098d3147c28d86f898cf0cd417c4c658a4211e2631c52108fd318618f800f0199317e1f08834987f0d340c880f891ef30fc47b4c5d863a1fd262dcb4f0fe121a643489790d4931662cd8c5792aa21a462ac9bd0fe1314e5f587f0928726d44a14c51895a250c43689c30fe1313e3a986f8989b194c3524c4b974a26f2624c34b100d311e1a58804988b073417e4c438bce2022620c79d16c530fe4e888da92c727044b14c3d964616e261dc9d512bd30e65ba8984986f223c4d38914986b12343824c338dae1fb2618c0750236014a617c5a705c12ef61a08bbc985b0a642114c2b85660e7416d489392ea219e0168867112530a63db86a8984f26444ea893c984b1fa43a54c238236189a5f9c58717e53086181880697fb2ff42cf4c1f92aa27444bc4c1d8d4212c260dc3331011306621b849c982f046c1c44c158ee200aa471c87111c523764e088dc98272eb45b94c118cc2209a607c7710fc930361f08bc298171234604c7870e09301e246870a980b1e1c3834c0387aa2f82600c2b707d60e0a4e9caf713a52ffe13c803497fb255c355886b90d625ea5fdc333100d2fe65fa891c90df21bc4e287f4921f243c1cc4bf7868a201a5fac9d111ed2fce33a85cc930f27444c34bf185d22bf446c48b1930222c25f7c71b10052fb648089d512352fae43589be91df23bc45ac9c911692fa64df89c1123d2f9e3908ba297cb05b41fb48b7939a22da5f1c2b705f610641c14be1856e0bea5efcb470e152f763d1856d0fc12f6e4e18bd9968e1c1a5ebc47700552f56158833305f5237e43688de97a71a1c5e8c4f90c4d2f3e4258802979b17644044bcb868a20125e4c5e310052f1e57e88f4978b0f6c5774bc385620cb417d4bc18afe175433f85cc977f1a2c2e94bbd854a10b25dbc581176d2eee5be82c0977313ec3134bb78c72188247fc87111fd2ed64aa8869137a1fd25d9c7f7137a274447b82c497630ac419782fc975f21bc4ad4bad8b36262e4c589b512b12eae162895b1753260447e4ba7927e2e964e8895497470d244044ba18dce2e7e59988fa973b27544e94b9b8e0a2e665ba89ba972f26fc4e089b0972b1a242e948d5937223525c9c33910092e4643989bb0fed2e3e19c8806971b270c3fb4b8b938a12b44a2c86f12892e262f78802970f12442dc85390e092e161a2884910092e0e4468939937224e2332c665092216e25c0c4830e092dfe2bf85d70b9d2df63fb8b4d969a23da5bdc2b106660bf25bcc84710052dde18381d3058a1c2c47a8b7593aa26425b9c45b0dcd2dc641e85f9100d2dbe1d3802a96db15fc2ec85cc96d71bf437d85230ee600aa5b4c6fd0df6148c23c4b678a962d9613e803496c720ec4184b618a3209240154b5f8a3218925aec305051a074c0da870716b707a45acc99113aa23625abc7eb06e618825aac22307092d4e1f78b5187da00d25a7c987169b27444de4b4b8132025c5754b49920e2d1e4da8996968b014c5a1c0550b312d060d186fe967f012c3f64b3d87de1a4c41c4b3b8b0a1fb259cc38302da188259bc11b0c412cd61ec8382966721b44c54b3181220baa597c45b0b2d2cb60e982e89657024403285bb0b322c8e591895e965314943a44b2790d223dc1614b2580be1662591c87312a52c8637f86f90e2e0712579c87315e52c1e00381b7160d2c7e15d800a963b1d2c3a88255163714640154b198be216ba58bc7a9162b1e9c01a488b911621fe011885f90be21fa589c7810e0d2c4642d805f10b321640034b0f8db613ec3a74b0d8db6002a585c0671613001c583c02310b22c164e4887c96071fdc580c2e915ff26ec57ec9d512012bd657a888895f716e457cc95f15ef21cc4dd87f095eb27244a64af393221c12578c4f90d1a187a577c2b3073a0e0a576c49509ea1122575c1d703b22ba6003802d10ba27344454ae7911600b2572c43d08721d22571c33b01f12b86241870a95bf16242c5800a95bb01ec2d74adb86221fd256cc31d145d2b5e18182db15ab2b4c517831d14252b4e1858311142d) (q (ReplayFast.packedGroup 6 0x25cc0164883934e220a432c9a710c9218e4d3886290c326e443048cd93722332452c9b9114922864dc88a090f326e443c481b939a206a486c9cd1291239e4e688e691972734465489f939a227a472c9c911c923464e488d09147272445148919382224244dc9d1113509064e88240834327440d0403f93a200fa476c9d112d923ae4e8890c912b275444a488793aa221a463c9d512d5225e4938896911f249c44748b3924e22ca44cc981113123164c08966886b26d421a481b9396206a461c9cf103510d64958434913724a421a4899925a10d2134c8ed04d109064758240834323140d04897918e068244ac8c3034100fe44b803e9123226401f488f913600fa443c895007d00b6448802c9107223c0164023910e008a440c881004521964418022800f2194003486390c6001a430c861000d30de3c38c369a27013c6894cbf8b1e32fa69bc58f1a6d387636b8e1c80c30c6c0304e4b8f0230d25f1c3eb17c5202e1a9880a9c931c5c7124df986a637e26d7c3371b5d391e38a8d049c8b09140e54e43868a30aa6edc3411bb5363628a8d8c9c831c5c4044e3f84860aaa71ec17d0636100a71dc1470c9e38e601483b29c6f005c07c4e3589f2187a719c56509a938c62a6853f0fc538be3ee85410fc938b600b84da9c5713e42a74e298b0e1722713c309166138961a788049c47005c07d4e218e7e189247cc9c111f126764e8899c9c3f04d42134e1d8eda1d2428a86f89c37059c1c14e198ed21dac0154889911200b270bc2490459385633f883488c712bc258843108c5384e133826505d122160118973110938463f583829c1f1b143f24e0d8fba147c3f14e0b81120bb242ec85d000d2f6e5ed87f290bf0a3c011885f11e1309661283809c13097412d82e89c0f08a41c04e058efe1eea498c9cd1261380e39088049c032d2c2dd480b8e4217ec4054dff8e4237ca6fec043026e02126fdc01701e137e600b85fb01f137de04889e89beb005c26e4df38bf620226f8c77f107137be6e287f09bdb07341764deb8ea61c026f4c80f150d30de3c4878b005a30dc1e84de78a321de26f2c7210bc6202a57ac56315ea00b26f1c54d0069378624b85ce9bbf0acc1c04ddd8e4220226edc1c11855357615d8d5c9bb3125c2e44dd78d1220e26eac44b1b97120c6e54dd382b604d40ca4dd18312373e08c816e9b9b2bdc3854dcb8aa213526e4c717100926b63dc8991935a26426e3c65d0b75371666e89ba9b8711cc37c4dc187120e0409c8b1c982b00b444488748eef1dcc60a47758eea00a43bb4d1380a2344a49ac9c9126936fe0b4816d16d936f624687f119ca16fa6ddc2770459080e102820309b936e632d86a90a5616e26dbc419081a0be26dac83b100536ce3f98b990e1536c616f82db028602026d7c3df01460bea6d6c51f0aed36ae1868da9876e0ba26d3c71d198d369625386a29b47288c40b8a1490db074c4364da18f4a0fb44194d9f8bc62fba6cec70f0e01366e40a8a089b3315fc2ec85ac9b2b00d45a98d949b2f0fcc6cac6931069364e0b485d29b231884311844509fd22264e488889b1f12346c54d8d887213fa6c5c70518721b8a6c4c8171499361e41c883107b6215a6c2c02d0136223c4d388a69b07355c2dc4d8183a60c1c436c86d0e192e9e22d84ab174e165a6bfc7610dc935f630b87ec9af70a343df4d79856e0c024abc9c112ad26264e08988915b27044564d77836a2dda6bac83f100d35ce4248bf69ae31d1c3134941938225025c8c7911a0124065c889009217249c4854d6f89062e6a6b6c31105d532fe0048049197d35ae3a383889ad3013c08e4d678b0e1fb26b2c2b10fd9358e15b87ec9ac31dfc3a54d5f869a108a6aec0490705356e1da82ea9ab30ed42024d57968e25926aac2bd0fd9354e4d9892090df21bc2dc4d518f7a26ce4da89b29a9f12342af84aa9a9b0acc3f64d4b8fe2312e62585969a93194c4394ba98afe17224adc95b17520b0a5dacbb50b2d351e048830f19c20f0c67a82ea9a8b2bf44a94d43871a0b0a6a0c2eb16960ba2446c88d005934fe24685bc97372e6c3f84d3d891a265e2dc8965136a265c3824d3b862e1fe24afc95f06222e4269cc6ab12ff26044bf4d378012046c65f4d358f3a20e2699c7550dc934c63f584fb161e0df43134d2f891a16e45efcbdf12c934b61f588329a5730ec4bb49ad93aa26b2694c2b30705349e03d80fa9a4b200c404833910a9348e19f80f89a431e043824d1d9a3a101268fc3b5106533562418cd49a2b015468a4d1d876a346e3bf88329a3301d41704d1786ae01ec1ae4d15889616ba689c9550fd934460da86e490db265c436890705d1343e3a183889a1b179c6244d0b8f5a1d22684c7530dc5341e3828b7512a52e0e5c1802c90d733fc43587f09a0b178c4044d0380ca0b12680c1d30e0d33fe2af86a2920b27044824cfd8e0e275c4cac9c1132933ee02a859c99f304a43524cf783ae1c1a439c48d0abe16e44af887312ee1a8a67ac967130224224aac0090db921a6434895499e7123422d8b238b722c8c2cb4cf1888610f426b49bf865205f43fa86a510d721ac4df4c3d987a1662677c28d03d933b624184d499d702440be85bb19d3257c43989770d49339e0be86a499cb30ec4dd4ce3976a1662670c0910b75337e2dd886f90de259a66ec87312be) (ReplayFast.packedGroup 6 0x9c012877a97bf2f7c2de4fcd984e12ba7e5c1d3012212340078ca312ca25a446f88b3121607b406583ff05dd3f2638d84dc9f8f110429e84a29f8b123c2488ae89f8718ac63d4fc1822618927dfc437094539e632d8e78964f2c9c4814fbd8706091c1c44b978f7209865cb87f2833f09840cf82209f77070437d4fb999b63ede4c389ae9f6b0bac7cf83c111113ece2c08f810c723ca43108fb1936a18927d7c16103253eb61f58380960f06bc5834fab87e602ca7d4c33305f13e8643f8fa09f4f26443dd4fa5908a38527d1c16301613e8629a815915cd3e7e175826305d93e7602b82c29f37113c5844f1d90923c725ebc5ad0b5e051c5eb4f999cf62dba7cbc7191f2b005c26c4e6f8fd239ba7c9c7f315993e462e7854918313e3e02a8b7c9f1b0a8c3f04b4d80ca31d45a682c29f17017c4304f8981963e1e45989689f0b212c5c74ec9866e3b22637c31b18dd3e0e25b843708f53e062c086390b593dfe36786d50a7e15e2699c1b51a653df64258ee78bea3b9a7bdc9b30f713de622b84aa9eef22247bac87500253dce01189509ee30e347594f6f8bd218e42c08f169edb11d437c4f6b864a05f42024f698b0e179475e4f678ec21eea7b2c1cf0e0d3d8e21c8f618a2a11ea7afcf290b613d7643c88809e9b3d342554f5b8d4605443554f598aba143c3dc4485890a16e27abc17b02621a927aac0550b613d4e2bf85d70b513d462fd896a91e723cc14787bc9e9f1bec37f871508f13d3661d893c9de70c6c7794f4b81520bea691c0a70bce348a7a4c55f0f793a8e1c68ea29e8f120c2244f4585d628fa7a1c5ef1e2d3d066cc8f2918d93cb6796861e9e7f1d9c37c4f3d925a1d3a79dc6351e73019c2cc4f378b1e0ae43f64e8d8d4a1a8c0a6817f0aba3a3279ac38d1c793cce2af8cff025a1aa2798c55b0eae1ee2256c00f09593cbe0b380529e5b059c31248c182fe220c4604f2b8d5214243524f29826e010c03f4f279d9e2b9a648c43f0a8612721c9c39319213c9600884ae9e47161c75e4f2180e60522581c1d31605154e289857682a715fc2d7403d82a600f408344898aa612242574b7d96fa0b0a451c8a301353c7e01c85ba9e3b1c3c5c94f1b8aa61aa278cc4750e013c5e23a85a89d5f0b0475781a716113c5623785a89e2723ec788c8df03d13c3e0bf8db89e1b161c2f38ebc9e17201c784c7150bfd3c1e29b85b89dff222477f8ae69e0b22245738ecf19c6165c22e845510fa017442e4f0388b6352a780c88915ce3b3c671806300b23bfe43e845110b93bf64098ad09df73b3c63d4c1d91fa22c45d788fb12860194007845b165e30746304ef991122b9c446886110fa3b3c2284ef7802607aa77ac6290896352a779c38d1dc53bc62fd8ee69ddf256c2cc4eed8572002a12fc25f04ca07a2775c7f5137a2e94775459f91122b9c43e8ecf08ba167a775c889111a2b9c43e8ecf08a2218402f8ce288a311442cb4ee988b6167a773c71510053b461a88ed09dcb178c26e42838f761ee41418e809dc7019471e8bf905853b861c68edf82ea100a76ec06705853b6e0b084289db31b5c3b786fe9daf003c2584ed58ebe15743dc4ed38a8a3632768c5e7100d3b3e31a863310fd3b361908eae978f2f1c4d34ecb80ca2eac63d4ec9814e03d2763c08916d926963b1802313493b1655487f29d8717644014ec1836a34564c38bf50dce34541624ebf8afe176c75ec0a70b993aee0e881cf15d13ae631685590d453ade37e86f904a6071275acc690aed3ace14684009d63029c17d4eaf87223ab60d882c09d570a344a44ea9983e165a753c55311153a9638786fa9d470a3418c84009d430d444064e9f8b0611bc2244e9d8fd20bea74dc5f31d330cfc4034e938be63a4a74bc5fb100d24ae146892a9d2b1184003c00712653a4e1a88806824f053401e812702093a4619f88049d1f1d7449348a5914a2232746c86511813a2e319845d0b2d2f664e18ab583a62f62554caa9064e0c744fc4aa993fe0c8450b4aa18fe62a4654883150642284a548c9f9061627ea4d3c38d134d199e5548a911542199c5494a918cae19745484aa9956a2a7c3298aa89d1308943a64e878b5e10dc2e74e858d221a4c01a4e838a7e152426d4e818aba155c4454e7f8b7627bc0488a389cfb131426487de9cf701f41d482dc9cf302442df4e779cee27ec19589e09cef0c5c18a89dc9ceb05840ca4e739c321d22738c0330a8a39be3a88967045539b62a48545089139ae0b580b69cd315242514e6782ce0472732c55f001e12ba731c54d0d2e00bc3d64e618a9a1eb472fc02f0d3139762c18e5b8db61fb272cc16b0165395e2dd8e5599ea0bb2729c16b017139460e382e29c9f393c4fd830f13b9393e192830d13c1393613980349c7f16bc0a285a896770ad459d49cb8c7e272a4eac0ad05f5274621c846b139d272615a89c8939f1d244b3877c939b24b437f49cb8c2219044b3802a939301d44e0c2df05ba09440e349b990fa053444449b58b0213ec279861108f616a24d3c319036a0b024c0c6d70b0211bc4b9c4fb089125b62f7896b8e2a20224b3c74904921d424a4c17d064a101a496c245038924ae1db830d03a60ba45f6840092530c340e981ed19c2004a493c1b30dc924661358e3e8047246401140079232001a467c919119d21ee48c887a805b))) (q (ReplayFast.packedGroup 6 0x21962fd8726873721941cd51858be216b28c1c05505c5460604b82ec972b161c5ca517f974a165a461c885118533963f88ce520e145f61a385f100f6388a8bdc01110ee3b3c2cb4e799112124473c51798f3a45de421917587b620ca8b9c441094540c63bf90310d5145c63158ce2a2df06743724c6787c2319a8b6c7550f7545ae3aa8cc2a2d3112c63b5167801201fa8b2c45d1a95458e11c823f080d45861588fa8a2bf0adc6b3515d864e1fca8adc76110f9456618681d30e0e455e4cd890b200145562c587eca2a7176c2e65151823631b24e8c46f13a1453e19f8808a29b0a14865514b83be0bfa5f0c3eb17c1452637c86ff040a1caa337c86712ea19ba886c08f0cda16ea783c5391e0d2cde2c78b369127224c8864c4f8896313a296c52d0a721ee28a3c3c31661451627d861ea2870a34203514195fa2cc289fc2df008236c289ec443093944ee22184a2a27308e42005137860207ec17d51358fe22d3c373513382360e1a62bcc570b3144c60748086a25f1fa419a82fa9ee73dcc2b1512d90e23aaa895c7ff042944a621e847ea24f046c312512583c608427dbc55f08b61ee47db86e2a24725fc67f5121887a11ea88fc43d21852cfe0268b3e8f1f0f3c3c78826a23b03ec07c80410171446e32e89bea23301ec2d6511789b63efc26e51158eda11b43a4854b0891444e1ea9113026e2bba889c32d05b92e7e0da8b9f134d444638e910f867a201277bc9bb15fa0bb404b809105d205544e18b4711be1c1c2468e131f8a22240d488751ded4436411866e9ec32b947b0508ba1160bf2883c2df05b6050c883510b85660b6c884c3a3074a00aa883c255005526ae43389aaa20b0fb43d48838a2070d241a58018a2030e840898148a1ff17fc87ec01909ad43e62bf90f8a1f7163c34581170c4143e62ec85a8a1ef163c87ac58d001543ce2928147005543c61598fd0a1df04d408f50ed8aea17a436550eb806a1a4c874c3e51069439e36c800aa1cb29ac52a8da9147d438e278874ea1c315d442686d4a1bf1fcc5a78ca49fbb16047ee8c6c983f019c86b8c1f0b3143760268e58a1b70c1417450d98aba18cc85150d782f618d43524fc789ba3f1c26c50d5808e020a869c14300fd43463c08a22a19f20d472c8300a19b132463250cb8516222a864c4310b71431e1c584069df701940be9087019a3bec43b8014a18b051c09d838495ef2bdc72550c38a4611ea860c5f100fd42fe4c386e2a17b112c37150bb8be203ca85cc51509f942de12682aaa16b0ca47fd50b382720472858c245045542be09e8428a15b05040ca50ab86162eea854c2dd05c20d240e350a78cba351a852c66d078e209a851c65d0d452c1e22e8455160d42860c986d0a13f2e1c24784e711312c26584909b04be427a29ac5bd0a6a16ea84fcebb15ce07a411c887e84bf074412f8706a13b023c2dd8151018d31fe2dd8c7f018d426e3728b09836606a45845099836a0b1284bc1af058942561f09093866a0bfa848c091018d423e38d908d8bea200a845d05f05f52eb60328baca1131c744064c7d82c602ca5d6c45b175a31f2843c395036e0b22842c48d2107194c2dc50818d16173283fc08f0cd216ea81ac679206941f614381b303d141ee4d98cdaa0f30ed441a5023891a408a81fc1df04f640fa83bc55109ad31160448c44a0eb05f4063507383be0be2838c6530b7541be27c879f0e9141b630f906b8a9a1d22834c7a70d1a20e2833c8390f8620d2832c0a70bc22fca831c3eb1071418618083370165417e13c81dea0bb09ec0ef505b83be0c0282bc84307c220ca131c26320ad41660ce82c0960b2c140ed505784b6100282ac32f05f131fe0b88c7ea0a70a347a44ead872a3ab2828c3ed0701413e1ca82c1209b08d4200504b80be223a824c39702f62fa2823c79d10ad054e2ed8152a08b08a41c450439eba0042820c881119a06ea81fc2730e9540f61148750a07709f41fb503984520fb41c450378172394c0b4883499370c1464d4edd872e3b7281ac84110612fa63fa8be9080540ce0b880f299170c141db8c8aa0631944418502f82ba02e2816c65319c13c6e32d8f1a92b701944ad8c7aa057201c401871706a930760328c1ca0530bb44bbcafd12ed409e424871b10194096139822ca0471fd4810cce50b7924462c085b087330e64432c86512212bfe0448afe886710cc271501f92160bb280ec4910e09406e04c85baa0332bf4176501787ca21143428834971b2d1c5c6501583a60c545ed5013873a0e02808c27105513b861da8651107130461dd8ee0969b0c8c5a6478d8f1a3042095c40502561002807c5070a12165a806d00d080604b40948598a01b04cc0978598a01717942e65009850a384c3dd50078cf220d2802c1dd07ba0bfa801c2290e9540061e182e89fff06d46604ffd82da059c1c24ffb82fa100c48f8beb19793fe64258bf69fef25144914c1d836a30741624fa7851a074c7d387069feb0d4c4034ff3851a07a27f8c1d303d13fbe6358fed806212727f5c9b112ae16627f4c6d10ff61b327f3c0fb01ee05740cb4ea988b63aa467f4fe582fa21a463d4fe387b63f8641f88349fbf117422a8b089fbb15143124fdb82ca0fd27ecc49d0ba51ad60cd81930d6a057c41a4fd782c2065a7eac1b70dc93f4e3b7876d00553f4603d82dc9f9f) (q (ReplayFast.packedGroup 6 0x3d563148f54a467175c919530383ba0c02980c1af10b14bfe1f98034a5fb16bc71f807ea5f7077417f52f98b62034c2d452f786764bc297ac03509364b2a979c3f301520c02978c3f301460bfa977c4fb0e914bb649c8880a5d70f541c152e99cea10a2973c26f0fc14b960b6854d16c94b8e056858b0ba54b861ef83dd00694b7e3f187db049e0a9a466c8cd11014b7627d9258a5b7215c41a52d9842a084c12582aaa5af1e9c41c52d585620cbc8f952d39b62020401281c6a5a3092c15446438bda190c2d652cf90ae20c2966c1c3220e1bfa965ce850b12174a964c4990ba11b1e00e80f701e21b1c2fe523d8cf648f2963c7a105361f7a962c34d032203d2961c2b50015334e59580911a06334c31a863320ea06dc1cc52c186161fda7bcd00f1ef1408681087f0a57f368441992bd8f4600d295dc07705b94ae63eb87cd04ad2dbe1d48b6ea56f366487c81430a4600aa623cc470c414ad62c08c6d188f187c08984f300552196623886518912fe62008bf905814ace19f833d00314ac62ec8ba8a55f1c842f7833d10114ab695689e506222782956c329062e28ba7d7c6d51f5e1b2a955c5ef0e3636d27b5c28d1ed54aa60b88402a54f1a5441c52a58faa1b3a951c3a1073e00aa950c2db1a2e0b8294fc78115314a761ea82f8a27308fc89c504d8476413294dc833106a09dc6f1529986f6492a94bc79f0f4200d294ac06f23094a4e558862b15494a4616082c50dce04bc2878880a51f06dc372823f05814a364088ad0a517190431f802aa513160c943c58500154a1603d813f02823f443f585aca50709440e5528184a60b8293fc68d24fb1a3c01a527b90664734180527983823eec37e8523220d49de2e38e6aa4eb1b3c369851d0af149ce2c580b0917b051c1d7417f84aa094c17140bd8b321a9478f8129017a05fc034889f117949c63518f571ee549be2e485d30bca02c2936c54724d7161c3138b950c3e49a609d91fca4cf49942e6857f0b160202932c0410161386e1f6838104ee20e24c7c16d1c35243e18381d3036a1b9c4c2898f16ea2bf447188ff0e0e1c2c17482ed04be07a416082c50a6e055411b83fd025e22244874bf1801211fc01481ca8c87190c322802a82570a347b589f5069610041c581d30256295415982db03462fc40f4412b992e100409582e9071e241c4d98b470e161c1c29b878b1d022b9c3df875f10fd33f667e8826a4c718fc31252618786209a92fd0f724bb2b4492dc811154d49663a7874904ee08aa92bd01513f93d9e1458f66a4ab492c3a65253876e49461888d40a49f1e743a6924d9066492e13a822aa493294440c8aa2a48f051416e524588ea3c5c37c86fd1c7e1494129802aa4872664462865d18e542261a78849211116fe2468e4b1aae16fa797c7e90fce05ac79752418a8610fc27e523f89ee08b291ec4f3005618f40868620a47721fc42e805d01fe223a91cc0ad060147f60b191fca46f116c255523582260e1a919c4990b9148c618b8a12a45f0fcc916c3f1006948ae0e981d70371156e2ad8459095548a643e90091111489e0c886d2a44b1e8c41852238112337a910c3e5243f0f8c01a521d8156002a90dc16900a548661a98e22a42f027400552158af21b2a909c7dd04860a9a35cc6b9031e38643f052118bc63242907c5df0b91483622d8d8aa41709441c0520986720d441a78a1313be27e40e98ce11aae1c1a7e4c71b0aea17d481386cb06a20d3c00c8fc909b610dc631520788b6363a902c51709fd480e0b483f4a403189c30f813b023947fe012864ea3fb012408e51d1906a474441850d1a1a228928fdd1f70c4e187c09d91f98a3a193a8fbc53b0a2615ea8fac3ad0c4e187c09d85210c9d47ce0ee82f8a0eb019418d9074a3e3065c0cc813d002e03da8f7c143076547b619e81de9ee3269c5fc8f70a3d70fc48f151e987ca0fbc535838d14a9479e34891e58f4e20c28f1c7a91065478640c8aa69e9b123422d855f1e9a31ca40ac815154d477e13e87aaa3bb0c14048806502fa2cc465380c6a3b7205c52a4c7f812201941848b31120624245d288b1118a16643148c7e964f2c9c59851d9903229528ebc8151589475626c84db0a3611fa8e9c26f042947460b48b66a39f005c10b51cd84f600d28e5c0af0b99307618f8c1c89d31b6c2745147861e451a88ac75d1fa9275615c89d48c9304dc01546478c8e009c3244fcb861a3f2a274c4e922293ffe1908ffe99a70c2466949d1887a2742743c5831d0d3ab618c8eac9ce315347385005866a40127d6c2b71f593a7e36c8e9ea23f09cc11546ef8dde447a7d1c0491f45472626c853d09b931f60248c7ca38f01bc02951c595a2371c54e51c3818e4706459895ca37f0cfc7a851bd8cb616e28ddc3cd05d146e6056908aa36f015416e4c45915a23740658c4503d546d618282c0a3670f0c0e990daa36315fc3f651af8abe2e5a8d6c7b918a7314c4d851ab988e17fa4d6c55f0f0226b472551a9888a13f28d3c2b707d60be28d2c9c3168e32b28d1c0a72115468615880a706620bf2793c78b1e4d467e158913f211546763878b84a337019418482c2a33311bc2d851978e2e46428cac34705bd32560e08c94a3270d0416d51918be6463e1a98808a31b0f0c86d518b847608dc0f4501f8e1a407c4cd518990923a828c3c83f1d25) (ReplayFast.packedGroup 6 0x189c3a0941ea84f20c43fe800b1392509652a8a6b1452508e1c6892aa84318e42c083b510ae20c413e83f52406057c0b280f30c4e1d04a0e941f9676002aa0eca55156629ac5668a2913ea0e3485a541b80a6002aa0cc3f307e2505e58a8e2b006950561d68c63001216349f4540f95764dec7cc84c7099a13242908f830f3a2b9423f85a7251638aca0788431f19503e3ce8b630e3e0ed4917940f07ea480c0af80f306ba002c4e49413a81a50465548e4f14d1503e38f879d076a09d413787e100164eb44e48303281b28fc5668b03141d2fae4828beb0fe628345968a3c9f3314842408f6308f61604320862700123e62a05cb6f05b94b9e13e92e6a81321247c6540780660fe2495ca55147e29ac564892b141d4fa69f48626a80b00c40b294039b1a189a9f9ca8d1a962b329f4c13b1f33059408e4abb9f322aec9f486eb27124fcc237939327f34fd49d3800aa7e73e649f486eb27122aec9fc816d274e4fcca00c46900154fce9fc8abb1f324f6c9f953ff86ee30ca9f6d10905c14fa69f4939315764fe49f693a71f324f947b193f2a7fb1a3401a53eda7f24fa49c9858115760d847cc844b006609f41eb83ed04ea0f9c9c493ed27de1fa408d84f31ec60e1c26484b7098e4a5488485ad24ca01cc5bf86991f5e4ff4390890ea7fb21449fdc71f121d4fe655d8f9927ef45149facb3700154fa655d8f99075a4fa49f9d2e527dd4fc638d87aca7df1d243a687e706f618929f6c27d15ca002a9f4c61f0c461f9c1bd874e95773e6455d86eb27124fa40b693eb9ce200d29f4cf9915761bac9c4914527cf4f5c0058e358b1e38d401a53d782ca002c2c786209ec34f6c9f1847895772aec7cc93e7272616049a393d7001200d47ee854d273e4dfc7b053d79f324f9c9c9858127ae4f96233800aa7af3d8c312811d004e009489092589ec33d849f2847aa68f160430f86211ec64e7c9bf4abb9f324f9c2c0844b04fa4f845728f6109e6002c26484b70b5a01045bf938100ea160494a826f04ea0ed41f883e327ae068c0e4872126c22aec51386e7130e4d1a9f3c3ad270a4f8401a90f70c3e39c42a6912927cb00a492a53e3805249629f0c27d1d1249529efc11b00153e669bd8f9926a54f3e59b93c70c3d4e9e01a8545224f163c8934f9987da49fc1f693cf166e4f1c9d34d19856a34625c5c2b1065a3e6416d4acf959e29f45088a2b153e27dc2468c75001e2e2a9eaca7714122a5c9ea89eea7bb174c2e485e71f454f6e28a843908f14efe2e693bf1c514f665b782e0a7af01d403983ab04ae00aa9eac48d09594f4e158913f05f94c1e9838a7aa7a3297452c8e4b14cd4f3e0188d8d27090bd607982f501f5295e77e8a56a79b28a41c68b4ca79700cc1fa53c990a61f8439153c78872002a9e2c2b105bd4f0e19689c0a7831a1c01a53bf815a4ef624d800aa77701d400553b98d621acc3f053b79b1a187a9dac04901654ece3c88ac4a7630d1c16e53af898e146c2bb53ad8fae1c7c42181c90756095a9d5c1c904ad4ea69b58a76a74f4e8401a53a583a62c4a9d1cedd13492b6656c8a3d060a29a256ccad315b14e8634690f70c3d4e7e0219382a73b163c005539b94aa28a453589a7141d4e66263851b09014e5e0138029075d16fe53d8ac5153a2b244fa8a3f012216fa9caca7b158a2a7457b8ac8a72705b40b28c6ca7232154403538f8616437a9c6cabd158a1d54564538ba55a1fca9c4c27d04ea1d2a9c3ca11159e28ac1908a11159e2c0c5205363a6c62b3a9c2c16d02ca188a9c1c13702394e0677e8a54a6ff13242d6537d957a2b246528ac498a31234628537b94aa205c562537994a6205c561537781ee03e409e8084a6eb29445338a25155e3bcc4f85373959a2b245628a0f147e1e0480a537187c24b3a9b7c81314a94db626484b70b914dae6398a96a6d31a34311536786863f429b2c8410d954d8e4078ac2a6c344d455e535994f64d64564535f86920b6a487cabd141e28fc4878a28a6bb2b4454e865d15654d6e5658a990cba2aba9accad1153a2b1455992431c9529e62468a78a6af203c55b535585b60b841a38080a6a72b449a8c80f158937a66f48a8ea69f2a5454c8ca5152d4d365648acd153a29ec57b8ac4a6970c745815349893e153a9a3c903137a1fc451e89f31c4e2a6a9a1d343144d4d165648a6b158a2af418e90dea687284c5128a2314422b4c86f5341898a146c23c533f8226050c1c3533d805613cc739533b85661d2c3b48e19246b442491a533982d2058c1c4533784f20fda99ac163009202e2999c6411b314cc6013802907614cbe07d8e41003907ae0da831903d54cb64269226a6571c447b6532985760e228a2c58d22894c9e1e483cb15cd4c960e0834105c54c8e3f385cf0b9a152489e4ef783a21e543834b8383a6270c5a387070a6e26ec57e8ef705da0ba4709849302aa2e0a990c96119c14c7e2c08fdd1b1a189298ecf8f0b614c6e3f087db04d6090c38982a6a633119426b851308914c5e0158b6f25754c5601780310f554c4e2908b6ea6234b0c3f64c4f8fd20b7a2c5c58b0156174a255c9b312861ee462784aaa08706f4171491782f605f482148c7918e26ea1e9c91707a54c3e03d81529d670c9c759530d875a135a985c3f30d0a20e2984cd330eaa3ee2983ca0f260b27d45648e651565)))) (q (q (ReplayFast.packedGroup 6 0x2b4c56c8a12879b29541e68a3ea05f03ec4e4902f01ed511e7b1847b0a42187a1deca55077a29aa9f8c1b514513fb614e87e0957718e4631492594aa2b345078a3f14d60c541db940c8f2329ec5668a9d091a4ab46d942f58f0e1e44560420b84163fb417a436b8cee153a17ac2f504162aec290940f124a4fc437586f50e2e3d3c2c0928b06d64ffa9f8c9251576148417a940f04160d842258f8308fe11ec2c0928b098e1c84113944727fe1fa49f884f90c320e1c884890f28970fa4a24c3e700694fc63a6827d27e21534611cc230015511e1f683ef2839249655d852105ea503c10589250dd61bd438b8f4f0b024a2c1b59352a7834f04958436b87da0f6c156836a924b2aec29082f504160d84225847f08f61604390892526a60fac487492585662492a21c2b30391503e387871b08f50dae1b587eca687446c415854e85eb0bd41058fed8b1a4d0c9ea843d08723fb49a9540584ea09bc12b4fed8b1a446c7f654038c4e04ec3275343887a10e42c6874f27122b941bd8de38c4e05b46f1511b87da4ff27f6c62706f21fb2567ca3706162882506c2270e9d0bd61058abb0a4228349459343159e3fb417a86eb281d0bd655d8a0d268614845678fed0b4e43341058f8308f6133417a928b073e4d4c11393ff0fd24fea17ac639251619042c082f526a64ffc3f4911b28060fdc0b481192835500e1da9353005e09f4744800b032e18640298089016e388c9b1c3031f2626ec57e8f44a2374a2ca25827d1d1218445d442f58c72190431483e907ce51240cb82f515a22b345598a9d14d6446c4fa4fed8e261c7c23d4acf959e28347f69362a7ab05b4a025363959e1c927f6c4750e552b3e55d8a0d26864a2c10594430dea2b3c1cf82a304ae089c9a94acf95762834290820b0b4e510c37a8beb08ea1bac31c9343251619042c090cd0896214ca238fed159e0fdc018811902da5144a014acf803a0fa40cb82f5159e4d8c1138a470e9d4d8e9b187f11386250c40793d49fdb457ca258fed07ed511e01993af25cd510e55d8a0d2516169c10585210896511c1ea839f289e0acca21544f86c2243a9d5c2272755511e55d852108f6131c9a18a0d2516169c31c85810416214c9739447289e0fdc0b4811902da5014a2981c928a1514e3f4941aa8a3089c3f6874b0f8e0daaa27c3e926a6089ca26c035252e13e43a6544ba8920fdc0b4816d0ba151261f493c11c51511e945944585664424a21cbeb048a4fee9ef8386a6872aec5068639219a082c29083ed07b60fbc9a1847527f61c4c2be8857287a127ca0e934ca883270ca1fcb47284150f634493ed16ce20c29fdc20b07d62aec8668a0d07de4d0c3758475003a18e41ed8641032e169c29086f517d60d5c07d93fb159a082c1f583b5154250ee4dd943995fa50d654e8a29147e389c4fa53fb8b021a248d88c6b0b994d0e55d8a0d0c72082c1ed864107de065c1f583ed2516169c866852108963e0c23d84cd098e4fb4a1a8251048a4fec9a1824504a20acc0de9438a7f71c7c9fd82b328730b741c3835d266a42eaa1ac3eb07de0f6c1f68beb27f64d0e9a1941d806a4d1634687a71c554d0e9a1934515994fee1b093faa7db1a247144beb85664fb2506cabb0416318c63286eb0e2228345f5540fa6a64ffe9c482270e961d3c27c87ac97d7318c225939d17d64e248f493ff09f21d3c1bd8626a7ff4e243d693ff0e9537a60b4803497d718a49b18d4b1bd1283655d8c6318ca1c4438c86f50dd6082c29083ed07b60ab4a078a0d0c7a00ac113836b0e9e18546194a0d941a43dc1f783ed0c9e044c5f5540f87d64dca1b5c37706d6095a8f4c6110e9215343d650cd8b424332105d38126f6503c37593890dea2aec2908a0d1896082c38787171e9e160432087ed1dda4c448f483e5282947a61fa8a2923d224aaa09cb2d27d32fb47b55375907e2fda506c611105e1d22105d37b281e1bac55d8c4b041618f431c8c65219a133438c939d076a4c44a1b8a0d02d2057c1f2835701f2504a506d3892839082e55d937b1896503c3759389141a160423a86410b4e16849459375286e4fa410583e5283b1fb4a0acd6917d5082e1da83f5240650740af80f3041603d29f4d37b281e1bac9c483b50e5600743ce87490e9613e412193af0fc2210ca0e8357240603da9bacabb26f6312c506940f0b021bac9884c4b8b1a4fa2506d37b281e1bac9c486f5157614843148c65219a133438c8711286a312c30a87490f4e48bc9108a0c98974e242908629286e28341f2864f02762fae3138a4789f200d2506c3b508960d5c1fa920302be03e4a088beb123e28345238a031512296c7518a1a941b50445f5891f26ea312c5508a53282a2832a1bceed0fd950d698887eb2852193aa19c315160550c6025800aa7d3002427d93e8a85f18f4015542d8fe226f45d28597151950ae17082db06620202a14c145028e0b82a03c031280d509e19793c4a8432b1453d8a9d1c962b22a0ccb6f2649505e13e8830a82b29a47518a26881f103c20886d2a44f21149134c7f951a2a7451f8a2918fe27d2a07d37b1576503c30893e1270205b49fe540fa81e4e029e1c2b12785503e55d937b1f32505423385a7098e133426485211f06503ca0c83e507c6505aa0cc58128325084390942704fa20ac1fa9203100e057c0b280f306aa) (q (ReplayFast.packedGroup 6 0x401e2c094991ec611ec39380270a424e5c1a4900728a20b72a4ccdab09921c8452a8abd15662b245078a6b2932169c86694db947e3144a50c3b7061a241448f812aa9331604a3450cd85620ccc4e04bf7883e4cc42c0820b0dd61bd4387871508ee1fb4a50883f230e20d4328868f0d121a345fb90cd171e536c30894e90b7d433641f90cd100252648038e1f0c4953a6a3d8034a9b716042d6804505792fde5fb834516de169417154a1883e4cc42c086eb0fda1c5c387941f14aa28a47769422a9331fec41a883329425262998c20b083e36ac22594e918c611fc23e83ad004e00a4264871b0e42536c41f8bf7106a20cc998868f2022109421483510329536e52a94db17432af45078a6b145206d45d089a6a9b74e5c01390070052536c3f394512151536e01487ed0b1e071ca6d54e9883e1bac37a87151e9e31949ed8027200e539e87b87eca9c353844ac5423a84629aaa6dc029004e50dc9cb883f068a2fdc41982df1b620394808842aa86f0b8416d834b0101401e3f586251e5a35a26d5c83d200d107e9c0841f159931460e98daa883f082c62890cd083e536ca6e847529ca4a2c2c086eb29ce1c4c3f8943713862d1ca74877f296153a64218f8d106e14fc9d754e784163144866841f29b6537423a94e50896538aa72d3ed1bae152c24e54e38fe2270ca70c94329bf2a745648ab31a9e29eaa6ec44b285b2b34314942ca9b7314456686390c52112ca1654d98b0e19d430f54d782aa2b9aa6ac5ed2231534e2a4849ca3272dbc8c954d180aa0b82a67c04900152efe2c38bbea99b05aca664ed792863b5aa66c1630c45532e98d874aa99319ec311815b0da141b627c906ca98f0a5412b506b89f241aa536ca2b063a29b2a62c2b1065e0b6aa61c69d0f7931466289380a98313e433b861ea97f473417f54bd94a2205c56054bb890e2baaa5cc01b06b20832a5bca4b102e2ab2a5ac7bd04721ee2a59c9e914063aac52d4c51a73a3142a58ca9d295f30d453d54ad821a00aa628cc510d1e3d86a38862098a3107c3758f610b0211dc628867918da4dec57894a9801600d408894a3a82a00aa726c79d106d3146a548f610b024dec578841f08ea1bd4375820b08961fb4a55885729461a24414874b0e56002c02280351c9a16b41358603069a08340068acd153a314453d54a38b022bc4a5154ab906a528441954a9a6f6107c375879d1ec21604389820b1066210ca1bd4371249387e09c8e1ea94b31cc5184f61a1ee3d8433c841f0dd6187c31093db0992131c36681351ad21fb27b0d0f71ec1527e54e8dbd14f542be0a190aea93704440054f61883e1bac9bd8af11ec211cc26684c92936112c3f6949f10ae002c0228035056a012ca0a802b294a2b345468a2913ea529e0328c58a94b062c07954a3a93a20e2a4fc20b1066527ca50c7a924fd527e578820b106e52763d48034a9371bac3888f60a9333634a3f868d106d525e89a86e30ec2233646681b8a92b31640988d4aa9270764a45c0971f894f8e5208ce113ed3fee67089e4883f4dec9f1841f1ff64e02a3dc74904ee1d3a9d6c30b064627827fdcabb0cf2511c30f86210992131c1d686cd02b64d1a20fc41f27012fc64098a50883f4deca3d93ad0e4612dc20f868f098e4d14266820b17e22b347fd87e929164a2ca0a8034a9174eb49bd947b0e46132420f84b7098e4d1410584cd17e22b34238868f0b5a51a4a454ffba75a4deca3d87230416133420f84b7098e4d145f8868f1ff65246945948f8c2200d4a46c7a91d113fee9d6937b28f61c8c26484b7098e4d1420f868f041613345f884711ff616b4a45c05528c600ac62a820b17ea00d43d48293044a09fc0fb81dd04ae0e2c51f8a2906160b0a7fdd4690b4e3fec9455469a77616b25f8c68f0896318c23f83ad004e00a431294511cce35a401a87a90e9a447c94d826b10ae2b343f889bd174a51a45f8820d069a52265468a29191e27d2a34c34129120b7a20fc41f27013fee0de94271ff54f6685d80f7069a065a20fd3ad26f651ec39191f5098e12dc266820b089651a4320841f25153fee0de82e105be4f641c58303068e29545358ab3147e27d41db8ffaa82b1ea4112874a883f4d1441c87a9083e1d0431394710069107e41a8857053e20e43d48acd0fda50540058eed0096013c0f1816f083e0834a44c1a326c151a69d68723099247d4a3485aca90f00d49dac1dd05f20c0419d93b4a90b112c56687f1137a261c9be5483837a0b6aa40c675175151fe2a38d8ca8fb091c170547ba75a1c92a3cc9f50b76024451f547791d60da29d6d37b275a4f8e3f3858108fe0eb49f153ada75a4e02a3ac041001551cea388c6d02d6506aa38c117001551be0e98bdaa8db518c01554518c3e514431253ada6f64eb42908f8308f6131c9a2820b18c64a2ca35c79d20ce1a3c3088e8900694eb69bd879d04164eb44218832a8d31884a33c04300155186022800aa75b518438f93ad124951969cf82e0a75b3bb4105937b20ce1a3c3ce883328c2132457887ed28ca519c23885ad00564e7c31293bb0e8e4eb2a33c3ad006a1d34312827323fa0c02a32c02708fe16b4a31c07300155186a23945f8ca21a24a2ecacd28b71fc4a2cc9bb1876515e54e8c7314f551561db8a3ea1bb1fac18082f906624372a28c167273d513e24785b895a7) (ReplayFast.packedGroup 6 0xb7aa76c11d006253b2a8fcbeb05660914a8f552da8ba4a2c2c093af041654cca98872308ce2e849ef952caa6b1e745725533a9fe517431c85a1275e1484105844b0dd611d423794e5174254c4a8286392516089c506861929f64b6aa98c20b29fe4ebc83354f3a6a653cc506552f941a4d4aa7fd45d251653fc9a9843d087228349c054ffa8ba082c5d094ff26a554b63138fbd05764f1aa7fd28b044e53fc3f493df1f79526611381c9293153fe945874f29e71864a39549985464a8c12b54658e1e1c6c240540f848e1d3a9d7d3af28ba1844290940f29321a24343946529e61c5489494eca9e75194a4c86870d12503ca2e86110a42120437594eca9df2d246285465a8ba184c105928b28ca119ca775465a8ba4ebca4c86890c221484a7f8f8322425194a79552b8abe29eaa7dd2a3070935466a8897ca9335264347868d04164ebc6d5940f28ba1844290844b2a56193c0128141028e54b489484810e4200d4808947b29f554b6a2e820b275e52646d5868f0d1a503c308844b0dd61c5401a947b2a0954aea07949929fe517494585a70c8216849d7868f0d1a082c6d586130c221484a958035291a4deaa95cfbd0fd22834a958467163d54ae7de82bb056e394c3288727006a088c1c292a31fae16fc1a980f4a9ff517430794f9a9fe11bc58f8ba0a933503ca2e8521293253e472f952b225247a49a9552ba9f25174945952d08ce503c730952b26b154b6a2e8613041653baa95d45d0c222b943a68227174153e6a4c945d0c222aec21e9465298d5266a07945d0c221baca4c8e610e924d4aa77d47317415266375940f28ba1844a77540fa75e082ca07883b2931503e9a9945d275e1c3c290871b09024a2ca07952d161d4ebe9d794dda9ba5172a16c0f306b94ebea1693af26f550464df89f4a75f54ac23784670e4651742d0952b285a10dc9d793ed26a54ebe105945d0c264a2c7de82b7056654ac23786390b4e19042d084670012112c729952f0d1a49fc9d787a51fda0a5c1118fd704fe0734a0881fb03fa03ec3c85411803a03cca0894f9159954be9a9942da8ba112ca16952b28ba184421e947b20d600d43478b0f251654b61139380aa5751741058ba10a42183ca92847f163e53faa92c613251651ce58f8fbca8bb51cc2c6843928ba187a60ecc1d1451532642394c8a9c7336c5075011907e10a48088832a8bb5174a39843929c5548e04089c08f074e343c18ac8aa2f1a1c3458034a9e71a2c9e054c78cee19ec01a545da9e651cc21c9523087a41b4a2e844b298e545c34495252a56112ca7d4c1d94f62a345078abd156630744fa552b889611a4a8253d1a7a22992a63d4f328e610e42c6862502263cb4a91843d20da5174105844b2a2e1a34344883f006a54a4a6395258e425412a63d525298d1e0e5628a7b151a2af43c18ab2a98f0724a6384650e4d54a6159839d068a549aa79d473087210f483694f2aa4f0e041358424aa4b1bd423694c7a546531c0155523a8e610e421e906d26f65174a398439087a41b42c68f2d26a61a34a858034a9e7082ca79945ca8cb51ec9a9545da8e610e42c6945d0c3d42ce8599464a54b4a94366435f86be0beaa90c25725721f64368545da8e610e4a2e94e3887a41b49bd54858532108c0fd827e8f071e0c7db545da8e610e421e906d0b1a18940898f2d2a2e1a343448679006a538ca4294730b1a10e431281132a2e1a2433c8f2d0d1a517401a54f98fe226ec57e9507152a28dc64f89eca887510c95c545da9c6194421e844b29f2068ca90846528b954860158223052e095c1b987eca9c7112c234846d0056538c11186f5052e095c1b994feaa3f44241c05443a8860e02a63c223298d54660ee827ea6d729dc57c936aaa2f51cc21c843d20da4d4aa74c53f0a9a1f82836c58d1e5a41b4a745511a48630d2a85c83b1b410df63a7837d0fd951cea8f820b1742542ca889517273a51cca758d6b8fd218746b55473aa3214541d695190c3a2c7c1c48227045200ac0a1800b28e64e9aa8fd5111742082ca8f5515aa32187458f8389044e08a40158143001654549d3551daa3a1eb2a8fd4eb2a3b187458f8382aa372c7c61955198c4a0dd43a755178dd64e74a848ba0aa2b05ac02955138d1e0aec08d9039274d54469fa8ba0aa1f0a9c3f04fed8f4a210c7f6550d8c3e188428a81130055542e9ce8ba1279e3b4ca755509963e1fb2a83d3f122695416a6f8c272841540e0fb827ea7e34fc450751c38122470aa80cac114ca450c50454ff8dd61fb2a7ec2b3073a4d9aa7dd38d157a1b8c4c389af141e2b245628a6b0f02336aa7ccabd226a2b32a7bc1190cf6188aa7ac05518b1539e15994e6a9e736ac9a953658cf24d92a78c79d267953be33b94eda6a61eb63a4947b0f5953ae893800aa9c7538c5665331959a31645465321a99a02ca72fc0331cbd401e2c094510b59399e5648a0f14d628fc3c391589a1751d48454bf793f234045094ba1883e4e02264d47b20da342a20fc20b083e4cc42c08bf71cce132425b872117424fb46ba883f230e0c0c1a28339106a194455e8a0f153a28a451f89f5036a34549904e678b023d8c23d9447004e1484931868f0d1a514473380350b5a344c3d487fb10652e865fb820b083e4cc4a75900708961c845d08a54a9d720ec833949990661a3c34687a50069))) (q (q (ReplayFast.packedGroup 6 0x54de307936ea70f056475d4c0b8b0218e4a6a4a9f8b0e54dc6b24a6d8de2082a307c60f0ea61ba4379957326a61db47e9876f02264e1c60592eb14da1c645668ec515a2270c4d98a0f14d62b2414687870f7529b608992eb22be4e1c3a99579159a4e1cac18a7d14da2a7c3f989bb187655ecac4c65118e54bae95192eaab0728a45358ac90f0e50bc62e55798226051c9758acd2af21fc4536942f0f0e2b229c3c11305664424a1491af870e1cfcac14c0b8c1e4d4c7e9876f0eda55cc6058719159a044c9c391af2b0f4a8cac1873f09f65526899800aa70f051c9d7884f235e561c9c383b52a92431413582a8ab0f283c51f8ac90f0e40528d7cad1147e4d2c1e18a6a9817302c5664f7b8abe3dea605c1130ea6302c95191af2b02560c39f84f929f63ff4ac2c3d70069560e92f8624ab03311c31187eb0e7e0e1a8d7d3af15a246bcabfca29061628fa605cc0b15a155ee92f8c4698171d4c56995790fe626ec5ce89c3168e21440898c0b0e7e13e42bc957d0ca255eaabecac9147e29ac3c39260aaf7044c62387eb070e04fc36891ae981718942c38ac914f6302c54e5579a75e2b448d7ca7b15922acc3c391aeaaef09241c05575968e2c4aab9c60f0ece4d4a975c2b725d55526212842903160d6aa4fd28b18d936ee83386790e221a24328956f0dda1b643f487e70e2655246dd953b28564f7ca4f542b804a3ef41d1811b285536ee83386890ca236ec30983a3293f0e24116827306020224a4f8accaa931a2456695490fe155be389956f076a0fac1ed934aaadf419c346868f2ade55c64219568aadf1b643f490e702363ef41c183b3004e051cab6c4ff224d53a6224800a9afb4e9c59b4ba1a9e600d24e6d4e704161bfc6be8713038a1c4c496860f049609448998fad03c253cc5a989cd20ce53a40b38829174155ae1f78034a9e753cc9d054e9939a419c0b394e92ad3368401a55658d1a48926ddd565070535f6307820b0dfe35f4a738dbaaa935524ab3ca7b091a2a72aa4c9c3168e283c95eccad147d36ee38981c50e2624b4420825123fe559c8998581105a0fb41f7800b0fda00d41bc84f50c4d35f610586ff0e26183caa481c31afa44241ce851d1b7655a41f683ef054e4af43f0556985660e243098119106e1e9495e4d7d856635f4a6e55498e26183caa481c50e2624b4307824b04a247fc899956707da0fbc00580350f4613d43f0853d1d3d559e4e695658c26419aaa4c679275e092c83383ed07de2f7401a551d925a1d2a8abc58f0fd92e460e99157172144ce15d9132aa2b1634ab1460fa6a61b5c307954920d654549c4816d0069545683587ad09f6186c30884f32a2a5472aa4d3530c1e082c92f86d72ac6002c15d811b2aa62cdc31393ff271213cc27c802b2a9200d2ab1c4fb08921d24ab0c54b0f59557e94585b0a9db0acc08d94ed166d557624b8448aab751d42d755598b1a555e310861f022613bc0155555958a3484564555382362cdc7de83830c4e4a2c9d781470a2e193aaa8c581251616c486085a8aa9b4ebc5484ba184fe00d2576caed00152a4636884cf0d9d27364968ba10389183e54893530dae1c4c10589cd05661bfc0e1954d131e0e94884933d09e61f14293860f0fd94c5e1a19316939b1b5c801906f139a2c3c3a7861d006a05b458f838895232a44566554982d25522548d3531522553e15990f71865553636b900320de00d2aa4c14500a52a469a987110e26082c54886d70fe2552437f554ba75e311aaa4c92d0e96551e3bf942eaa8b1fac1c4542f93862d1ca5850038f42400a703d3891c0d4ebe31d942e95231fc44dd8afd0e221c4c10585870dae41bc9d786ff1522068c496874b141e28a451f87a103a642ac01a82e9071604641da8384aa87174c0528604a417482c0e255419922174aa9fc6390b5154f619589f4aa7716a42d8807b0c0554e6159858102362cdc03a94ed0c7e070c5f553afa2be1b649d79537a5c6439aa99cfbd251554be0d381cf112953ce27a800aa63713d401a51ff805247fa6ddcdbb263553b6313851722125376694838704ea08b2a2ecf8d00554d2e5078acd14d628fc9a58a28a80709441d953af9922308a894c5870c4e046c111800b093611fa5d0c25107091bd61a289c088ff163420fc0350232189a105d45d0a42107c37a847f0b1a4ebc10594dd174236ac8fa4ba19742107ca2e85210dea5374a32847f0b1a002489483ad275e47d4313863d29d92e86a2e8521083e1bd423f858d275e47d431e802b075a44a4a9746f5a9ba1bd45d084390b1a107c9d7945d0a42082ca798dab280553cea2e8521275e107c37a8ba10b1a10e4a6e946500121bac313813b29d93d3e09d86268deb1bd4375841f275e5174290820b29e6537438a8f4f1b564f6c2c69402a9bb107ca6e552d9c2a1af49f654ffa2120acca1b54f3a75e5174290820b29e600ac089814707061fac15d93c70c4d53e627d800aa9e7082ca2e86eb29f211a4a7954f9883e1bac9ed952e95872b0c6a58a86a8e715b41b5441fa75e5174290820b089618e4a9694ff20ce20e43bf94f91f064ac4a39841f08ce2a7453d8c35184e537aa39d52d275e517429094f91f064ac4a7f820b10721dfc833928b0b0254cc23393df28e554ce2258f632242189c1be938d153a29ec6c78abca9f31604a7c5531837a) (ReplayFast.packedGroup 6 0x4a2c95a41338db613ecaae412f8c1e1ca49a98189103e1ec41cd812f0ed61f343e78e19251607443078729047e3bf494587530d720ef40998ec5169e56a235cca151ffe27f21dec1132b0d08fe94585812abe01f49bf41d18bd21b5409e8f80825f4d4c0c4882104160e6c3078729103e1ec409983fb26de204c50781d114524fc41908fff0fe626f44c38bf50dce4a3c16282c10a1e04bc1cc41d1ab1a54f435c41338e5a2acc5078a6b22ba270c5a381d1026628a49f889a08267283c535915d138e21c44e2897f064e0afc1de958d13ea26fc0be8f2b080604cc11f4f698566442433548218416183ca9f87288737183c394935303120e6c40fc76909e615c4238863f0a4d0e6e9a981890ca20e6c3b5928b293e192462d95a912210e6e307872926a606243288f6926de207c507929114d620843cf87a1006a0f6408c839b2932527a948d15d13863e2c8a8cb471701208695186511042454495a82a327554546a4c928aa1db31b48a29597122251c49c14f8b8ca256749ae48218ca24424159882122a256dc95a4821a516089c410874c9ed316042f48639176e43b495291450f9a213409a815b0416064c2d58af580de002a4d0cfff064e45744de898717ea0b0475686e7072e143c4d248258a561c12410c619070d08e627985710a4d06263078abd141e2a3411c81890c1e4d4c394936f15661fc453589bd130e2e94ad48e8b10420c0c18a8321147e28a4add8029038e30aa410c9c3168e26f45fa89870e5a12943d88763073a1ae4014876909e615c42938629038e338c6a5805508aa0b8c1968a3f0f8f2e0c656476394524fc4688928f0ec51ae61cd95bb076a2c0c51f4239831208e430793530e5245744de89872b522a348ae89c3168e07444de89c512fe2e9419383fb0e5a12943d88ab3252228a486b8e8b047e0f1c41083bd0e0a1da427985710a4e18a4351852b15e908fe4dd8b9d1026271c4388827104a1e5c76f41898c1e4d4c3948575065608fc1938321031219ec33b86b883131fc44e18b470aea0cac5358189145108fe9a9860f0e5215d4195823f0cf619dc3e386b8924f3864a2e439b96de0acc1cd8aee8d734dbc5358035109a4a8c3d0829d07ae1ae421447c78f622a341fd872d26de4a4401a8a290452442415983bd07022c0c1f38a3e847f183c9a98729047208fc54687f313862d1c2ba832b14d60624aa68a290efe3e2a335c38307370e0408995b8847f2a341fd87f30aea0cac39687b1047e19ac412423f8fe626ec5ce881307f6270c5a381d1137a261c4e3887118762e942ba832b0e5a1ec49488a29077a209c5818797147e08fc54e95bf0b7640341cd887f08060534573466b877a4a44514432b8ed2082cad942398472283a11fc5dd2b5508e63f8866b2b62194430793530e5208e418a832b26ba28fc7b489f48473270c5a381d1137a261c4e288b111be2fd45d2872d094a1ec411f8a8d14d62acc33086630f8e222400f8021124e06cc11c88750dce07bc0f48455002607340e989a1161228fc514805905620cb42cc82fd0d3e570e04480c6ab830cb424c849725c2275400549738db625caad5c5871c52173424b959f815a002a3e3c9c3168e07444de8ba50cba19843318f052b56223211fc9c3168e07444de8987138e21c446f8ba5094a2a345598661047e207c4128f651e0919ae3f8860f0e5215d4ad8865126a626f44e18987168e56a4acf95b303a2062453583bd064e19aa0c4c84d16de55343bf87c70f3e1e846808035147e062465a41d183a21e6438343bd876a0ef4159910907020e0c11381c70c920b82335c9c3168e26f44c389c710e22e9441295c3153a19acae055c38ca217747148483103e1c12ae0ca8d153a56fc336900d111520964e38871137a261c41255bf951a11749f995bd8a221b8aaa6c575109a55343b58f8caa9b00ac0c7954cab772dbc15883d522260e04adcc227005556de11395b5961e002aad9c76909e618ec293559f93862d1c4de898711be2fd4328872d0f6228a454693f106423e2c9488fff04be1b9c3bf879714d6143cacf89a10cda2a72ad8c60f157956be2798526ab5b22d442c8109209556ae49c81ceab3f21342ba85dd2b3e1b2c3b593aeaa7f16042f4953eab53112c684820a9dbf21fc1cd8edf15cd44e612281c6904b44e4493423f864e198c3308825078a3d94782888d124e06cc11c823f10f207bc4a480129e0b198c78241cf800a073c249870aab4f3b3c9d1c17b0d5514ce29984328ec70c843b189a3110a019c1624f8b836a0c843f989bd130e1b9c22a89c3168e2fd47ff8f65251e3e2a948c1b506421fcc4de89870dce3ffc28789c3168e237c12f89c710e22fd4948879713420f1c89c93a293430c8444489a1251e1d8a948c1b506421fcc4de89870dce11544e18b4717ea3ffc7b28ead1f174a447c582c4ab4b056cad1c1350325568631c90ecab3f21342ba85dd0cea3e349d786caab3b175c714559b8baa16a2accc49700154b3601492ccab2f01d44885595806219ec6c855938b0e19d42ee85caab231b5c27d9563228a563e313813b1fa556362f88adcab17027c0054d0b85621bfc16f86d91a15560e379876d220d55e603b82e295bb160456e55378ba612fc2e64f2590f23c927afd49f25163d7a307c60f2a6e295aab9c48d2041557e2c0807d2abd)) (q (ReplayFast.packedGroup 6 0x64400b80fb09aa01dc2a8856f0f7a00ac14091ae926f0d042c3881314aa555c615485186160baa2e5c12f0c1e2b34391872510a224dc55e84a503ca2b245358ab30f0e172c514831d18ba2f6c4de89c3137627140e6898717ea26cc5a38b9d116225fcad48ed518124dbc2419351251e3e2cabe8827076a0f1c1e28f9b153a37bc1de808911120bfc43a887d067600547ab817b019a27d27cdc58118b704cc7cd45cb8fe22b243c38a6b137a270c4dd8987168e2e74ad48c09180a4dbcac68483039a0acc9a885cb0ca23ebc41345cb856616040c4802927560e8c1138f69065e0e1c8998165016255f49ae85d70b9524de3078abd0c1e04bc3928723159a214462d8a8d0fe226f44e189bb130e2e945fa89b3168e2e74ad4936f1592302455987871daa29ac514831d17b64d4476e928f10fa24dc9ae8a9d104e0ef485283c5111124de0e68787094a16d42c38133126e55f441382b7076a48e400549378f0e3b543308663111224dc14294c298b7316c3288ac914d61fc43c389c313762d1c5ce8c0526de209c0e682b31f5d316e55e8a8d159229ac3f88ab30f0e26f44e189bb130e2e944d98b47173a30ecad48c09180a4dbc0e69055238a4d74044957d104e0cbc62d50558566073456487871daa12942da85871f5e209c3c6866326a204cc49b893b8c524fd249bc5991a9611542498937127624d4433828503aa1eec42e876100ba21f27d7c3b50786415451f4851825e21443078acd0e4653447d78abd14d628a462e95bb937a261cad4953e9f5f17a431c858118163e042d4807d098e3ebaa68c12f0c1e2b3439294d10ca219d433b867b2b762af45468a9d0fe226f44e189bb130e2fd45a38b9d077a2b243c38a6b2b7e28a401a90a5063a09649478edd111556ee5668a9d0fe2270c4dd8b47173a30ecabe85bb065e0224564936f180a00d40e683e705fd53463078abd26de5344097860f0e462a34add8b372b624d42addcacd0c524ebc11895bb153a1fc46a589bd138626ec22e8455174a2d1c5ce8599077a2b243c38c0514d628a48528b2500ce21f442c81d5111156ee56687f10bba270c5a38ac91812120c714482390460baaa68d4d126dd56ce09e813f05b937666ec92c2a9a3183c0978acd0e4a1fc44de8ba5151a53449fb9352ab63451400554d1856618a431d93af0b3244240de94d0aaaf06f49d7955727e956ae31d856f0d952c263f085530e9904be0978ad083a317c488c41cf90fa21fc584893510b2253c0e8865f039d3b6e0b68edaab3b09d41c1558789d6561c2934cd18c3e334431155878f82153a177c90b05dd55ee1118380a793261cad453b99c321e8474453a7a5460f5c21451af868206f410650fb92aa0aec3f64fc1863a4c72662c38d063a1002097d353025e2b324d0c5811342002c3b58e1909f64a2c7e04c5b876a0bfa097c60f157a04bc9b749d38c7216042d4891100fa386401590ed05424ee2097c9d318b646bc097871f0fe226f44e189bb130e2d1c61d95a92b3a515c6628f9b9042002a662d57b2b0e46bc3f889bb187604bc38f8c5b198a26f44c395a913862d1cace9457138a25fc57e8bf514520ed4413877f2792002c59b90fb274e0f9c1eb8ad314d6214c94783b5006e046c59b90fb224e2f4c9d384f30aee0f9c9738a3f0ea6386486d86e322de049422c8f9aa7932acc38f860f0c524a2c351876b0542089c2a8800b0fc24f242069132ab3b160427d8cd5022619043124cc598b604bc159901d198a4a2c27991272b373974005558798b646bc307812f0e3e160431c958728b618e42c0959aab0f082c7b18fc11c31331680e8cc4aaf704bc38f8a7aaabb0adc1ea9553a54619aa662d28b1ed248d4015837b2abe33141054c5b98b62b32195c5730655316e396860f025e1c7c3d88abd14f62a3462d845b19921fc411e89bd174a2cbca4a8511134946be8d78acca03b1dac80e51afa35e4d4a9d5c3a3037a0acc16d4c5b98b64eaa9aacb37004a0acc1d181bd26a946be8d7936eaa9b0514a14820505b9460e0d19182a5bb1b6c96e4cd58db613ec2248cd51ce554f636d84fb12cd526615a804305c146be328860f025e1c7c8d787530ed606243f889bd130e517655e93ab94f631e4546538382264ebcac0813f0da146be30791af15794a962799271828a00aa8d7c12f0e3e46bc9388651031240741508227005216049bf800b02360aecaa991330c4e0e7c12884f910a615dc3f092e7252e486c1f4806f03c652e2938c65126fe18e49fa51af8ca246bc93892a5188e161c9ae52a58ca24dfc952822924be4e0c32784f318454e0e0a281130c4e13e4005921b8576554c90d8034a54b19449bf9383254a193a9c1c1472a914dfe36d84fb20de400c23f52ef805644240a282e2a56b044c31352a589e61d343a7879f0f424a443f38626a523046401a5235856648d40155271a3fe4fda8d7c651025e1c7c8d793af2af546be3288227161e4fd43148f028c2b1f9c30a8a0c9e0729ec7818a8ca2bb15ccad9501d87460a8411381bd04ad33161599109235d2d3e351887f0a56253c0e84a158b2a49c2097c12f1599268600586db25dd20862c3811b0576554c35ccbd307121a2c11480348d4f0aecaa9439b804621fc4a8839a877b1e5c80e439b95ce158c66241d195ce158c0ba86a6825f183c0978abc8313) (ReplayFast.packedGroup 6 0x2d143ce8f00968b00941a18077031639423ecc79104162d0c394823916de007c421879d124e1f642b58b451e0125ce2c689729e03210c82b88331cee0ed4a064b45868610b42128185243d1e465a1801f168a1e4401292dd0fe226ec61d800b00e2526c00590f7056a188402986510d1202242dd8a9c8f232d145a1820b003e1e4401584f32b5e1f549274791803e40d484f8b430f3a4a743f386db25322bc438f81bd054244f430293ed1e02419c3478035044a09fc96a81cd0f213c0611883b527de00d412c83f1280a0e2c7808a8314b642d44f44f018fe24ab44dd8c3b13862d1c4de8ba514f62a742468d3f186a31cc38581570a7228fc4fa8ab303ae3c02597ca7b165e2af294ec79d25394a663948019003e1e7481a8b4304161f9c36d8af125324fbc1da803507e239dca065299803e419c4198dd71cd21f5494c53ef8d1e4f5a84fcb451686007c84f918529e200ac1d787e70fd213cca2893b0a30b1e740de93ef20de1d2c3a49415048e46129f7c3470db648e4627509f803e1e741058b430e5208e40158b45213e4a76837874b0e9250541238245230b13ec005858f293200d43478620a13f1fa436d800b00da27041988924968b2d0c00f879d05662d1401381131ed240e41f793ef1afa53e25a2cb43003e425c80e8b44a12f082c3ce802b09e656bc9f787d510652d165a1820b0e5208e4015822707463714ada4b43a06a007c3ce8b4323fe210c5a29097028e05045de929d0e961d24308924b106d39464218bbd1ca1425e8ff92ef0c9d2d161ed88370c262bba5a1ca8d206a47fc00f909f0e521fc44de8ba51686425c96e8b45028e002c15a954c968b47fc96e87f1137a2e94314879d29e2193c3f387e909e649543a690671bae08ac30992d5001639ac5a250978566425c0a3954ca12f47fc3ce94f10c9e1f9c279874d0452425c1f790932aca00d25a1d1ff068e2d0c96e9185028a051c0a082e3040e03ec07885fd262702840055185a3fe4b74a7883af0fd248e49d84b4385662d0c0a2814727612d0e159834723fe18a43ce94f10c9e1f9c279851d0e9a46145a19194a30b08040fb82070fc2469c84990671bae1a3c7eb85fd2239427e81a91ff003e1e7438f909f230a4c4c94e874b0e9218449259066a62747fc00f864f26264bbe279924ea30b1c7c8ff801f038e461498980270276051c9778c0106b94c4e3ea871f003247fc105801f0f3a53c432787e70db613cc3a6909320ce375c73492998c02135284fc71f206a007c84f91ff25ba4a640a28147038e4b0c170529d8fd2071ca145299a3fe4b74a7883af0fd2071c170923980da002a84fc01f206a1c7c8ff81c7213e4616159942923fe1e7432785711b42543a84fc71f206a47fc0e382b3003e1e74a1494f10c9e1f9c279874d0452424c84bd06924fa419a849c82d2532189a81ac01f0f3a40d282ad47106f60fd2479c07911e53ebe5a389b30f161c1c12d87ba9f370e4c43e4f8ba13e21627adc2c50dc2166a791c1d50e0d3c163c587b31eb62b9a468c8d11112326c0ed4ebd80be2c1a714d451122138863728b070dc521ee43d89329b973ca42d64dc5844e44ca62dc9d7104d30ae2c089378be216a2479c5812309208e3c386e5130a261c5ba89af0e0a372c3dc460f8226388491a401f803e2b422e5c967031104be0bf928a803f183c00f8abc810b00b474088f2803f02142e5812f0c1e2b34392801f15921fc44dd8b9d13862d1c9ae8a9d0f0e30146e2866d8cda209a00fc12f010a172c3078acd0e461c9449b87f1003e2b244118787156627d4514832318ea26f44e18bf5168e30242418f8b151a019462c8d0318e21b8434e8b96926f183c09787250e462b342e58085003e179451489370fe60c2c51f8f23014e1a1c3459005006924de307812f0e4a1c8c56685cb010a007c564893710471e1c2c38822926f17942c386511d7a2acc5148a3f0f0e19841858bdb0fe607640eb89bd1386261c5d28bf5168e4a3c6048f0509063e2c546401f803e24da4b7d3ab251524de56485870f0e1fc4411c9bd1376261c5ce95a9104e4d449b783b518b504b6987812d08ce4b0a00fc82315920d0415f85870b6a12940f28787156627d433086630fe226f44e18987174a26cc5a395a91daa302460281cd1f3628fc409801f14aa2a342eb93ab251616a200fc31719ee0764780888d003e24e4a4b84550925208e32885870bca005c6ec812d0bca19442c38ac90fe226f44e18987168e56a460491fb19d904b698781d126264d9a042c60f157a172c097860f159a1c8c39280850fe22b243c389c313762d1c5ce8c3b181230144138483025a2a742dd866d876a073404482e7212628fa096c5870cea17742e44085825e183c5668723010a56ec3f840c78d9a131ca9f4085959a1fc40978a8d15921e1c2e5860f159a1c8c252872503ca181c4de89c3137627144e38987174a2fd44d98b4715fa22c4ad48c09180a120c4118a29126e2a74adf866d0b6e123c04289f500ca0c8c63d80c70192425c0968015102656b443a40858d360d340c885f7002e03ec07c84d500aa010404285510b320494a5a8637804625bc31b49378ca217747144823839a120c3288ac90f0e2b3449b8a9d0b6e30ac4fa88231f5d30ae2fb8c2a9f5f0d040e68a3f1f370ac494e936e90470c5c4114c2b8682))))) (q (q (q (ReplayFast.packedGroup 6 0x12343858c350f2626ec61d89bd130e1cbc69f86e3089e2d2a21ac8410f86418c8338ad3076a0fb41f78ac5157a29ac5598a7b006a28fc5148a9d091a41242948c9b21b607646a08889089e10d4270887c847318fc94586410e52007c59e8dd720c60ed41f68239261e06f45f585a324cd08e656987f313762bf400f8581147e0bac044823925ea308a642cc731529309601880330f460fd441b4b45a63613fa548c58716891ad62ba867915224d942fb95650d6a009c09a8d9097bb16045a2c6891ca2559483387a513a700d4493c68902d2059411c862691df081c9bd4763951a2e1c55e8ca914f65174a2b848d186a116c3ae865f0e160994a4a888a899f05f48484239aa6e5502103c01f0f3a081c3e68239003e1f64418868d249908e600f82070f9a08e46d0879d24fe20c211cc207003e1e743e68e512aca20c4328868f28b61c7c11c892485234d1c3074239a3d600d2103c23921da007c3ce823910861f641038581041637f41488af10c1e19e43b180351fda133c2d44763803e210c3ce87291c520a943f0460f8b0216ae310939f0b610a4600f88431bfa1e743ec86390c824a2c4938e290ad6523c3ec8c248473183c00f8239040e0a443b18bdd0d1e19e43468dfd0f3a082c477871f006a07241d585fd0b02002c4e985ab1689274e1d5879d280a20ca477c7290aee1f843c8c29b00691d8e00f89d30523081c1058239003e1e743ea860f07561d8c39482910d1a1a3c4168bdd0bfa56bc01a800b0f2200ac03989108f231f5c7a282252a050a4630782070b02082c3c8860f0ec608e400f88410fe2270c5a389bd17ea1ca40f283ab0faa081c2c0820b0f62181c320928b0462321469a8a6b14aa28a4559838d063a321c66a81a300164ae401b821920ce052c4e3887113762bf44de88eb076a0fcc200840306d228fc704817b020e23bc1484d358fe2271c43889c3168e16043ce872d0f62207401a8529268a13e483784830886002c3a686271cde012483490550e0a1c2c132879b039a26a417e830314d629545148ab3182200b2642c2072516183c11c801f0fe226f45fa83ab1e8a068c69a83f115a629ac52a8c8514511d8e00f82390c1e0eac420820704161c7c3b1868d0d1e07245ee85fd006a207c2c0800b1e8a00ac2d5c11100e616ac0a485f103313d1611292b897bb1a3c34694908ec7081c307858104161d8c3c8d1450c4251c49cf89108ec7007c83382072516007c11c860f07561c7c0e492b9044a1f54625800b0ec642d401a47638b02082c9a284f9097e189c02185ae8c1f081c2c0801f0f224a2c62395130bfa002a103c01f0f3a1d8c38f860f040e210c15287e11bfa2f74714c9d30d1a15da6fec02700522d125eec79d10861f6433c8bdd184b487c41b4207803e1e741038e510ec61c7c3f889bb18762a7453d958913a71e7441842078ec61c7c00f87f1137630ec53d820720ce19443448c73153917f636d84fb20d9081e00f882d04721d8c38f860f10821f5c61291450faa082cad783b50fe226ec57e83ab27de274c005803321ee09d41f8849d0c422b4c6fe811123fa00ac0cb8b9504ae2a742fe820701e627d45988a3e984b0ed43f889bb15fa1e748ff8c4b00164954925858f09e618643a5802b0fd20514029808902d251341f88ad31e89183e00f91790472007c3ce8e290f3a21043079035184a425c089924f1e0130963ce8e3b184a493e114927f20cd40d642083ed07de20b49bf93f91c76002c2c782bb0fda35c63f3811b1ae244ca3b1c01f0ec61e744219034a49b487c41950eda2f2007a3b1c2390f621d8a85ac3f312491d8e5548ec5137a2fd44c3872d157a2a3450795bf0ec53c063a587e9071138a6ab28b5310652ef687b862693a745149f390668f23007c307c79d044e1d2c3a684f916a608fe6b590668473007c3ce82390b021e443e68e190ed61da43208f8d047e183c3778f631e011e4600f82390f3a082c3c887f11f1a38a442187d913a64a2c84b8b4493a70d047c68029203a06f41d389d3177a0b8c03d81949f1b0094aaf4e298e3e082c2c0801f1f1a00a4279863f212e38a27c6c5810f3a00ac80e89d31f1a54ec34490ec9f1b0a840de901d0f3a26ec57e85811f1a091c5878b1d0e9a002c3f486110c3201d40298d35232a509c04483b5255a3d127c6c1bd298a095c11281e31f1a0b8415a94f91cdd3e3603d80750036002c10682cd1cb91e461058239003e1e74394881f2a7e563484f80250f22210c3ec8b6f05463e340ca856b243e10a284fc23f00551e4600f82390e52082c40f879d0f22493484f88312aca42d2926c581230b16c4acb94f928a1427e3ea801f0416427c834946aa16b1a3ca47509f8e5256342c0801f105a417c625800b139201d41ae85af056a4bcc1f884bf28391e468848dc52b6d08e600f82390f9a1e443ce90358fb220ccab2921e8f2308e43f889bd130e1d4c3c8871f28b92d0e92587508f23007c11c87cd0f222d0a780d24d0ea13946344883096871e7449291eb1066559497f47c788aa1f1a3c8c7690ed6386415983a5022630040e3910705c201dc1ae4239a06a007c3ce8b430f22210c11c871f054a1f8472880270aee43dc5784e518f3a210c3ec9179168a0e9c8c2819517792d16977802a8fb30f9434788368473007c3c8820b16861ca411c8b6f0fb2) (q (ReplayFast.packedGroup 6 0x73e6288b49195906260e7801f11de0624346868f047e1f344e6423f847e00d24e6d569003d1f3600f8a6d0f9a20b46dd89cc8313073c477801f1c1206245a88dfd139a1f045a988369bfb2d4400f86d91b4237f25a8c01f14da1f344e686d91b7633245a84189803e073c4778e092aca062400f87cd108227343f386d92ade41540054e098ece44149bf8bb11bfb00d4664c3ef17bb002c353c58f0d4d062600f8c8503122f744e64c858ee61ddc089949e97bb007c0c486d92ade54e400541898dae1e743b3874b044e06225d8c6d720dd23be00f88ef039e1c44344865128b523be00f9067039e29b400f88ef26f52b0e09c83ae94ef055c33749a18a2e189a477c79d0ece1f3a3eacc6d122205949cf47cf8dae4e243e3c74b21621bfa3b1c39d29fa4ba211fc23f0f9a368211fc2290f4a0fb4801823f0e991ca693f87a507da2684a8982bb0eb51ad627c82c91e9e2bc22e5c4f90b95073e0e78acc89c3197c57542c99c3241ba103c3151705073e0e7801f11de0f6c1038843141e1fc44e18b4705921a3434795688593317c41b8a3f04731dfc6804207803e073c4218a910e3e1fc44e18b4711de0f6c53d8a9d1a3630d20e7cabd003e23bc0e7867914ee08e4270820705921ca425286b50c521fc44e18b4714d62a345078a3f0f8e4fca164c2c9039e1a6c27086070e3e2b0a0e7c01f11de08e42708a910fe226f44e189bb138a261c5a38c3b12fe1d8c38f82c9039e1a3c53a8abd0ca22a745358a8d1566283cadf8a3f0b76435c77b8e8f170e026444541cf85921d8c38f84e10472073c15f88ef157a007c53b8a9106c21fc44e38871137630ec4e18b47137a2e944c38a9d14d62a345598a0f2b7e28fc1938ef71d1e34045c3877f106e0ed48068ede8ec7081c00f8239152213843f889c3128626ec61d8bdd168e26f44c3876289c3073c11c88ef003e160427086790c722edcad094d50c3e0464089872903261b443e787c50a2620dc884802b06f606f4a9044e1803e08e447781cf05662a4416487d50ca21a3c270871f190a29d61f592be89c31ca43f889bd138626ec4e28987168e30ec45884e114ea2a5461a848d1b7a12143c9870b01122d2c0e68bb1146d1f5600f823911de073c1598a910faa1c7c53b8c85957a1fc44de89c5130e22c4ad4958d06ba39dc81a47d58e521fc44de89c5130e22c455e84e18b0256a4a9d928b0c7e37f2164c2071589073e00f82391522081c3d882c909c219e43ea84a50e3e073a270c01f11de081c3ea871f09c129de1f59066839f2b1455e8ec5138a25fc4dd8c3b13862d1c46f89bd17ea261c554950714d62a345598a29153a283cadf8455222a3bdc84c8b8700be165403381ce8fab0b2400f82391522081c30387d50d3629dc55e8ac394f61fc44de8e09130e2a34a2e95bf08b61d74a4a863694ef2adc5118a8714ee2a5c3f88cc908b612344de89c3036e2b0ca4a8ba512863de431b4bdd956e2ab45438a77152e4ea4246845b246e1a7456147d585921fc44dd8c3b13862d1c4de8987003e08e454882071e890b2600f82c90d1e1a3411c956911dd0b26164871f003e23bc10384e189c21e8c5a990668593007c11c8bdd0fe20b243289458886b0adc93d42c9803e08e45ee87f113862d1c4778207158a2af45358a7b14522a7461a831d0efe418c21a423991de0d84103801f108208e4328868905920afc3ea87f1137a270c4dd89c5138e261c5a38c3b12fe21c4642871f158a2af45358a8d15662a74adf8a0f21ae16ec1938ef7170e3a3c43f94d71dbd32163f889bb1876270c5a389bd130e1d8c9b54a15990a29d23eac2b3003e20b4344868f0d1a1f3410587d5108216043f686dd088e00d43ad953b0a4e1c7c84f91090446510a3adc6132a650b2600f82390d12194442082070f620b243f889bd138626ec4e2898717ea2d1c61d897f28b6129438f8aa9158a2af45358a8d156628a454e95bf141e541c84c9115170e2852164c01f04721a243288841040e1fc44de89bb138a261c5fa8c3b12fe516438f8ac5094a164c55e8aa90d1219445358ab314522a7450793f1222a3ffc9b0875b2192117c4998023072e3d5c1644ad3986a12342428dbd0f261f0e5a5870a8473007c3e1884111de081c11c8ad31e061fc48368abd003e270c5a3871f094a1f0c8318a6b153a28fc507831103a61c2c2478b828f8f0c443e3506da0c6161c59e8dd707da00d424c926f20ab2cdc824d1ff29d93c0e159871f0f86418c3e6820b108216043f8958d138a0d7473b88b113923c0c81acd3513813c0e8318b3d016254da569c01f040e23bc3e182390e3e13868318ac51d8a270c5a38abd145228fc5078d010e5e3ffa11cc01f11de1f0c3e6820b1082081c394823909c22b4c3f89355137a270c4dd8987168e30ec7818f45958a1d8e54e876315653c0e2c38b3d1bae188430f83ed06f600d4275923495a7007c2c08f032a75138611c801f11de1f0c831820715a62b142708f03966e2cf46eb83ed174138a656284e1957a10d627087f2847318a411c84349c132a3453d845b27e510d67818abc84731ca43e6820b0f86007c42088ef040e4a2c31f823104721fc44e288b1086a37f60de910927562faca628303068e34d602a8cd594d62acc51f8a9d099e27d221ac9bb15fa10d44e144e194f628fc54e89c3168e) (ReplayFast.packedGroup 6 0x211449247c78f4e13e44b393af16a106960428719031202f436b8a6d003e181c0d293af228a1f1c24e8ced159229ec54e87f1091a270c4dd902113662bf461d945702ae1f3c3d48035273a4ebc91e861e8f9f1a6c40e8e8f1072419c53583b50f9e28fc3a9831105d20764296866e9eaf04343114ceda75e45142c385d3197f50c43f647c78dae29b401880330f4e530427c87c71c6a1fac41887510c4620e43798845043203f41da90b314aa1fc45148a6b137a0e34a3b4b038a9649b205ec0bd26f50d9e0248cbf0c4e145c31040bd817a1dfc04283670e32283c7ab87f113862d1c7b289bb15fa007c3d387a9006a052c52a8a6d19da2a7490f8a3f062a074c58182ed0e1a0f24a45521fa1ee43b636b87ed1dda427e8a291ff079533b62c3813319da54da7abc08506ce1c6405e86d70efe29b42c0889713a7283c3f68eed202a28fa44bc58107961dbc76c8245161d0d9e00f808514da062439583670fe2270c5a380bd0f521e9c3bf81a52962007c2c38035124e0f2c24e954329c90f2e27d91452b1e4b721b3c581034a4a2ca4f89110c3e13cc32441a5837e3b6205ed37b010a29b40c489d30e563d5c00f81891bfa28fc4e98a0f062a074c3958a5515662a343f890ed124a2c0c4de89c3137627144e38a9d07f60f2c1e48ba5168e2bf461d897f05da025c5c3870b264e3f141b380bd112e069476740bd83a60c5457e82ed012e30ec1e483cb195a0d9c7e285b72a5e02f27abc6d720da427c30749d3803e06246fe8a3f010a29b438c90b513a612847ab8a7b153a12345598a8d0fe240844e189bb0132025c4a18b471876537c639844d0cb62bac3854f578dae41b46368f570c1d47f624c93eca20b1fa437682daa1db161c4e9849923f638aa3e3c6d70f8d274e00f85871062274c42b50b58dae00cc27c896704561d4284fc58120da3c5c63684bf1ead41b6320928b1fa63b64122874a9eaf2604a3849d393a6375a4b3c4f912cd37f69b88838818f3b649bd4085803e207430380c7010a1a6c418877f065e1fc454e89c313762d1c61d8b870e0e1c141b5848f212e28fc0ec8b4b26f616ec3d48035029619ba042c0c70312007c5648abd14aa2acc0428a8d0fe2270c4dd89c713662d1c61d88310efe3b54383870506d6425c51f8cf703b20cbc54e8491091e2d2c2dd865f1eae2b9a197c32f1069021652a81891592031c39281e50e46007c6fe877f06d6425c51f87f10b262af455984a5137a270c4dd898713662d1c57e95a91daa1c1c382848320da2a74248848f24a62d2c0ec8085079635044288317145256344fa4085957a02144448761125e117c3715097906a09f497f506d8bae4fb26fec0c71062007a4e7c4f9139d35b62478b4a86d71e9c9bd432f84fa161c4938b6724da00d2063c7f1157a007c6fe884514d6031c546818906d61c9439189bd138626ec4e38987174a2fd45a38afd187621c4ad48d6d153a56fc5c3884514d6295456481e50c0e41b43bf882b0e0a1c1c241848f039a494c51f937b0f5225cc01a92f71dda27d417c832f279941b634d8839076a419c51f831124a2403400284551a96525c9478636a0cf4c2c9164d6d93762bf44e18b470b0e17749f685cd09060224382877f10720ed4493803507e235b451f5055806a028c1589136a06b2c7412383ae9e07057c0b480f89bfb4dec0c4885706d61c8c392801f1bfa1dfc3d4882b0fe226f44e18987168e2af401a87070e0a56a47814f57a4761d846618f4f846a1eea781c48312e63c0c54e8491091e07340a58edf147e2bac7a2c03700153c0e2c381331def162c0054dfd8312215c1b58e8f003d2ca61a0940a81ff13cc59440c7a6f6062439180c701fd36ee4e18c5c818f17a45db86391b76056c0634dbb8c720a4207fc5810b260dac0c48723094a1c940f2801f10ae0fec6dd8ac914aa1fc44e18b47244203fc8a28c6d0c3e13cc41c877f0f521c1c01a81cd0296043476f802b147e08c404240ffa44236ec3f889c3168e295456483fb0b02164c25281e5251608c414f8e8f0efe1ea43838035039a052c0428a3f1bfa3b7c12a8247161d021654e8ab30fe2270c5a38abd0e0a123c24889b31daa1c1c4dd8cf703b22d2c5758085111203fc464892f110e117c02d81b926c13b7e19a8eed05f13a3e91088389cef0a7c2114e09a8e231b26fec335084605740ad82fb0c4e13ec7764dbb8b0254dc9b6813313a6375c3d48ceda43a00d24e9c3e313a50dae1b5937a96a315a4018854f26d2334425f81350d99273600b8cec881b2b2455e916b15890dae0188189003e1e9c27c840d06d62d244e7877d0fce2bc44e6884523fd273600f84f90f4e0624018836b1692273c41c840d0e46215c2b49345097e130c24a89cc9693009c2928cd0939b00cc01883f51dda215c27c87e715e2189c31493af0c7a1b0c8fe939f04aa094c07982e111dd0dae0c4840d09f2007c3d3803300621c8c3a4874d0fce1fa4858822b048e2bc431380250c5247fc36091fd273e0dac35e86c305c2130c07988ef8fe226f45d287cd93ea13465468c7b1451103627c801f0f4e00cc01887230e4a160457886270c7219049458d69273e215c14f883926e2104420681e305ba1f34129820d09a213342d747cd8b02082c3a685af1c8a1344106423f8f4a0f8c41b41cf891a073a0c4c1891599))) (q (ReplayFast.packedGroup 6 0x16049e58a6b071a4d2461a8fcd132626644ca898717ea25144bf89b12b52537c2ad87b9296a1b8448b82c71eaa1aaa9a4d39d159202145e3924317f61dfc3c08839158a0fc41f99393006a18fc62584f90afa4d229c9d3930521502e4c9899b130e242c9fcc6e327cf113c6a05243810a2f1c9ce8ac9157a29ec5688a9d091a30244c99243130e2accad493ee97f7160431c93ef05223d8c7964bc7818e4e74042938117f62f1c2c389270e4254dc2f185c923a24d6641f9424a643508c52a49278b0e249c0424bc7818e2fec9c0808526421c8452a8abd141e28fc514830703a64dec9e68a6b178e4392990d381010a4e743038ac9157a2a3453d8a9d127e1a6c41e8ccd1b1d2fee9c08085018e4e7430393cb1eee0f3434d883d10622fec3908a55157a283c5148a6b212e2e7c3d3938c97f71dfc5fd4f77810a161c7bb95370bc63f8605695990b913dde04293f925de1fec41a91eb23ce4bfa1e6c3cd094a1c8452a8ac9157a283c5598a9d14524fc453589a706320a341c688fb11ea2fd45fc88df168e30ec48e83bb077207bc5c389491eed2fc62c386210c3e32449ee4acb97e22b2a6e9cac9157a29ec54e8d0b1b1d1e0e3c18ad09a172b243c38ad097f72b2455e8a8d14f6363c54e48238a4a1df21e6cabd127e2a32167cabd15a24fc441140c7810a0f342c082cf14da342c5fd83cd25160b3c53681c3018d342e9ce82cf079a29b47c6937b14da3f4c9f34bfb8b521f543fd8834859f0b3c1e6937b010a0d243908581273a2fec7b194470416187c235877d0b4e05fa5fdc0850e42328c1a485811f1a13bc00586edab2e0ad403a9531251513be4b9811d09410b3e27783cd010a4e7439382cf0dda4dea5b2c835106248dc8ef46ed8dda16042f7958d0b5216bc03a800b189625cc41c84830efe3f8452a8a0f13ea29ac51f8313076e21b2167c3cd059e4dea563c2f50f022b1a167d39d0e4e0b3c376c20b08e2119c3be825504a61ba668c800a859f4e7404287270bde56342c085af00ea16a494593ef00161b6c72e8c4b09f6545416682cf0c4e093c4038dd308462152277c3cd0b02021419982b116ca29b438b8f8d0dd24b34945802b21f2565c2d485f32116002c27793208dd31bb43748d0a96cb0ac404283cd0b024e745b287ed17f61dd41058f8d0dba3ea615887ed023a111c917926917a92fee1588581268e3974390944717161fec9dd85ae971720d441891eb0f4e4bfa5b2c2b106662d943ba820b27de2e2c2f792af2b1a2fec4e4885521163ea405995c125613ea6158802f07be077c7d44b8b96ca1dd410593ef0e4e2e2c9ac53ef8b0218e42f585a89717176487c8bfb0c7e4a2c42a81bd17152d9615883330b024d1c72e8721288e002cacb8075251606f49e243cd810a4e745b287150e2e0f3452a8ac914f64fbc9fc8a9d284212344cc88c50b7a0224a0281cf107e0d143ec8835106248842a3940b0fce1bb4313939f189d502e2a390f72742189c3f6813b1ad1501619982b121154fbe38b8a0f0e2a29ec53693cd0dae29ac14692e9147e074c628830d120e26cc46f81e903da068c00786ff13ea1d4c7e98cb727dd4fe604292ef0ff64b72177c48d03a60bba7e6cfcd0e090f369bd808516ca1c5c38a8a6d273a4ba49fa93e715922a7453d8a0f15a228fc7e98787091a074c1e6870d05de490c4fa93efa7de2aca9fac6d70b0e564498853f398d6174a9f7c34b0bf201dc0c6932ea7cf1b5ca8a90f726214ba636b8ba7a1ee35925b2cba72702161c042939d25d21c84493d2ef0ff620d496e8831124e479c5b252e98b0e02149ce87270bc654dc2e48dd9092e47443fe8ff9a8ea27025d3d39d010a181c5d3869b14aa2b2455e8a8d153a4e0441e88310efe363c53d87210bea283c7fc8bfb14d628fc793d4ef1a01363e22d8c351b1e264c3b0875f25d12e9e9ce8085157a2a3449f872127ce4dea49fcab3153a2b2453d845b091a157c7a694df174e196c32f893f127a261c5ba8b730dc630d411e8f26a7cf2acc55e939d159229540428a0f27024f34535936129b54f3641f883510621e9c91053cb907e317a9cec08526db4dec6209380a6d72fb4628502f80f60d2c2f9902e9947176497742ef9946024418982ef12d14d962fc8e98a6c343dc9a35355832217e407c911d02d2109a609c45b05ba0b6c02a81a318254bbe2c392ef0b994d1e19982b1219a1fb484586db28e94c9e0be80cca5d32e949748596a5ef002405852e9a5d2166a977c5c9192249a2668c031004e18ec2758cd0839f295453d8a0f14d6073c51f52dd90624b7441a52e9826218da3ecd3150fb14b7658191dea4d3187c9348626a57f166495cc0671d794a7646781b8810b021456652999446321c532526d8a8e13fa927caad02fa27ba926c1c1284d355636c8d54a47b477c41a44cf9496290c5168a49099e278a91bc031279548b61f88838823b00c400484f5023a189a8b6ca2121a245b4512521f84a204e40154f57815600d2747c48312e533b65198a1318f627824e9c50d2b791f3e19880b2810b02149bd47c78a96151ca74472b908a317a0d2c25505c102f62f080b0810b021405e87cf003e1b5c0c481a50e561f1c3d4803516a229b437f90b1161e1dfc87b89d296a33f4c39b863d1ead1f3e00f80bd010a1b5c0c481a50e561f1c418883920ce) (q (ReplayFast.packedGroup 6 0x4514a2d8b69141e068c186828d18a2074c7888906992b2b245598a9d14d6295490f8a3f24862e9e1db817d01220c3c6588909120a22c448f80cb1ed610140068a0f0502325245ec7c7114a432c0428ccf00930ccc5d387e70dae1b6445e800b0086012462781c12809333e3e388a521962b240428ccf151a29ac52a8a3f26f652441a5945b141e24ac186828d18a2074c1c58903120e2e9446f8599230607a2a2dc6d728b5524653d8a9d13ea17fc7e58ba3141d333e5358a9d15662a3452a921f147e31a46679243a84627d2667c17d01220c3c658890312122e9445888c50b2e032c2de844b001a333a865cb630f4a1e8c1658034914b4e045358a5514522a3454e8ab30f8e02149218ac915862024a4b82e511ea27d42fd8a7b26f61b5c4528629228a3cdc00548a58dae157c47a808510e6196c32f88a512f626c4355817b2922112c22b86f90ea61ee465b878b21952296246895712c6265459285bd186a026c3c588a491eb0e340be806506363bcc6378eef07760ee447a88fd17ea30ec4bf891d1b72101c573828b1d9d525e3e38085151a28a45598a6b24862b0c4048ac914aa2a7451f83b723ba27d42fd8a7b26f6523c36b8a9d151a2954514937b0c52451451f83b7060a0e345b481a3236a2fe447d88f505160a145a38afd18763b3c5c38c9b15cd523e1db8305071a3bbc43980670cb6197ca47891f08020a2c1428ae710fe115ca48d4e10b2d523e4ab89050b2e11346a052598dae1d9c37c86fb27b6070c92c54778dae1d9c37c86fb27b606fc92c546b9b6a20ec74885fea35736d441d91aaa8bb1e2c460545b838249e47dd8b690fd60f2e3b783caa8b351eca21d0b10e9d508e1a58f50a43f0ccc1588f51243e43dc45e941d8dae3592634d1fb0fce31a42bd8541246e20e2a06c08527aa22f490f87e9056a35a4013802502761de4a06861e917b188431391ff0a2e193c45e8779028a0b743f482b5281b4f1c37c53d580624c5441c816527aa188431391ff0a2e1de427f86d90df1502e0af8198a7cf0d4c7a853a58dae427c98842cb907620d4042880516c61e8c62090f702ca4f5431086270a2e13fc36c87ed05961bf26aac6210c4e145c27f855b1aa9363e5f68cb08f8f1f1c9ce8d8e96ef28fc50793f116ed4e769c9938097f72fec9c04d8f953a4e0455e8a8d0f8e1a6c0428607107a20c43bf88030bea29ec6c7924315914e4e2c3936d8bbe1734907883d23a13a8642585f91d414dae41e8802a6930ccc4024abb8d822aec26e4cb1861e32c255dc4db086e2aea5efc09103a62f7a8a1c2a5042a078c13d82790fc61b142154ff7860a0c244f247c7a7022fec9b68a55151a2acc5358ac90f8e2b0c514833306920d2c51f8a0f13ea0edc9b58f6a95872b245358ab314aa0e3456189f506a60cfc4954ac3871a0c0c0be8ef300ca0edc1618a3f17ea0cf448e9143141d1f1e5358abd151a4e0452a936d010a202474789f50f8e3fdc9238ac3147d3fde9c0936d14d602144048a8d157a3a3c4fa87c7156605f45648d051fee29ec31491ff0abe116c45e86ab17fa25ec02a898905c6068c5b95247861e0edc559817d15922a7449f8b31012212944818909120a2e94458891f1d16032c0958403201a00541c78f5c9d1f179c2fd893e8f8f2954514838d15922acc5468ef300ca05f418d83b5076e0b0c41c8a3f11f623f45fa877f168e22c448e9075080e022414682fb05fe283c3f487eb057207340ee91f50f8e002c3848e8f0f552b0e15890f71586487c31391ff0a2e22f4923864ea60b161c2f1803502ca05a4aa08626a48731049bd521f9f320b7416f9397243d42d6128802a9fef021440485e70bc6161c5f88ac3856218843f68f99189e0b7486681bd15853e66021813701013dde9ae8a6b1d333f944fa4d8199e629ea68ad35d28ad249e51087551445156e004858f24da189a148c5fb1d31031e4098a10810b4e7404282910e2a4e044938717018e156c6d5883d076a20c43bf8d1514f6283c54e8a29147e12346c04f55860e0c7c4f04d15907a2e2c9bd455b818e4e74042829127021c5c2ad8a2926422fee9e6937a8ab74dec9ce808505221c549c08927279629ec38b8a0f14d62a7424680c7145229541c68bc70ab62e2a5e3cac9051a2acc4fa93051fee25222adc0850e2e0cfc2ad87a910561e9c8a580a30069156e41c90b5245d0b1e87693528523031c9ce8085178e0a445b692b127023ddc49391d10e424d62148c085178e1604063939d058e17bc3908291270229545648abd141e28a49f8855b147e4c8418393cd1a2a2b144c993a48ab72acc55e8ac9279629ac4d38319173e0a341c68bf911f62fd49c683b511be24748348835107207a44a487fd0f5207344fa92f100690a4631c953f098e3fa45db815b05210b1e5e380c7273a02149218bfb14aa2b2455e8a7b153a28a4559855f058e28fc2ad8a6b071a3d5461a8993133226545fa8945136246d4a6f86e10f713d560638a29058e28fc042939d178e490c52a855b14d60c141c683b714f62a745fd8abd159216043bf8789106220e43fd93931f3216bc02a82c311f623d44a18afd27ce537a2adca9d14f62af441f93cd230e20d4418938d23be50844fa83b50a520c24a0542c794f64e745648085178e490c5fd8ab30abe2a7452a80c71452123455e872703ca) (ReplayFast.packedGroup 6 0x3f12a48c33b25f5523e1a7872110190f361e68a54a903113444d53b58e42200a1e6d3b5079a51de33c8efca8b717d42ba90890032445a9dfc29b277d001e230808b000d36b63f18dad0fb90f369da83cd14aa514c77e51e387c6478aa29c68f0d1a20fc01a922110661ea49bd502786a217ec813544f87c62c2641d8ac38f4a20ca1e6c3cd14a9206e40d8ae6879b0f3477e48f58bf6005c3908e830d3205ac0b08df8879b4ed45848a8d0ca21a3447a83cd15390d9e3c08366879b29ac1e68ac3237e1284a2b896526f6250c36b94df1e6e112ca06c97300152b0e1c682bf15662b245618a3f1ea20c1453d9457291e25844b28bf512860b0c2ca94de879b0afca06833f157a0f347478808a81b0e3415f8ab315922b0c55e892b1e9a3a3c6ee8a7a91eb2c2447a8a8ca80b0c6c4f048f5956629ac54e8ac911ea27d29fac3531b9132763c087551939443e390910e96132c2452a4d098dae1d9c9c44b099dfa4ed4546868d0d1e20ec584870f1b6a201454e93f50bf60d4c19f81ce96134ed441d868f0d1a2a34328940527b22a7401a8abd14f61e9422d8c7310662584137827526f6261c6848b08a80b20ec347868d27eb2acc53589f5006a0e3477187a51a3d4f6638d85fb1b690af600482bca7af147c2bd53bf8e3a1f72585c629275e1664592823116154ee62fb81870d9d38b62fb85751c593ce67458fd510fe3b3c79c4fd58ec23f529dac049159904ae186812aa68713d49a153a5802e4e9282ad2d520a94e763b3939ca4b31b6c92c4ac78f622b1a979c2b925e548668659218a2270e948894efb86363bea669c30919a524a663989289bcf1b646f35209868a482290dc11b24354d0e1f79342a74b17c49ec4ee386363b8a9c1c02527054e7636b94ca95771af455d51b9857246e25c8c31917214e4e1eb9526a65f0acca6e5305805e4ed296ed0f7277d4ade7a8932e9f9321247e44c1f8c6a307a836c6d720d91ad634686b49dbf0f7c76f529587ae54a2576d0f715d949ae014951ea4c705b49eb52598fce514a66bc62b19ad490e344926a9bb31fac6ec48f38c8223ca91fc025277104b62bf812ca35f0a7c8d741338b1a04ca90fc5d52901312e6259144a23705b488d521984aa4ada908c5852529473e2bf9232a38f16148e351838b02498a889c2b1222522f61fd88bca1e719d49c9423f908608fa299c5050a652b6615f8ad8a1df00cc91f44338a0a10ca876c15b21dd42e621c90b8a1970954879509f90fe21f45738f2310b141de1a691cea03f21f477588590cbe513a7f0cf5908c13f6603386351ddd3e2e32f8f3d82ea1a92791c78b1e45098e3c582630e0d22663c48ae689cf231444c85b90cb6139a788d04f1dd53af602f8e8b251e06bc75e802310fa252c7c543c5878a1e6441347958f2a3b960ec870697631d9c5d84df7871a2d345664c958b9a48442e94c69890641da5f6ca1f13be284c0488dc694af0ccc15890f70fda0b744aa80808f8f178c7f085cc86cf1d547db404f9e6a2fb4713404b9bee29fa024c049273a01242c3808500960c0c0278339069e0d9c3e388030b9a1724424808909062b2c52b8efd0f0e28b44fe81d3203d1f1e025804f06721f1c0248367069e0d142c380850bc64d4c36b909f17e22da48ff81c486cf021441f8803197e3252027c04b0092161c3e3808506ce0ccc881804f0ffe17342e48f1110aa31a497792691dca376424c8c331b193c46027883b2701013e1b38049010a200c2f1804f192a4dec02583330092161c78887c6992b20c496e883523ce1ea4982404f810a1f1c1b380491006178c027436780960d9c561ca8d158628a21b3c0850f8e0d9c64a4cbf906220d4ab287a526090d9e02485870f8e02142f185cd0b92126424b9269197e0d9c6c684ff21ce2fea65fc6d7197d012e02593809bcf1be46f384489e23427c5f88c6527e93bce0e0821704260a640f142c7947e3144507404fa4b24dea025c04b00921f1c04288090bce20142c3883f10764e94a06404ba6f601243e380851de62d9472385870dae427c3f6804b058e0af2025c587009e012c5e98fd89de701243e38085100a391c7798855192b32549bd4ef3951a01243e38085100a20242f38e470036161c41d8a55156629ac5148ac913ea29ec1c68ef300ca05f42af8c6f076a0edc47d88fd107228fc4d988b10efe2c0c78887bd18c24f541408a0f239a0852788c7c70092161c8764bfb8a321be25b2c83f100918dea44850d0c6d2c9e0328309164d01265fd804896a3559491048a58bf64862165c84921120a9426287e480931f1c0248a55114a0b2c77e48a594d62a3452a8049010a28a41c688a516a22d944fa8c6f11f62d1c9c0883d1716200c2fa942096a31f1c5a89380914b01243e38085108e229488888030bea333c9bd48a580921f1c4529380992b51dc6674c258bf23252452c8471b5620c46208c2504fa2292177ca5d145e279452c82ef13fd35562fc834b10190b2e0428dab107a20c49a4827d16a20b2c1fa4b658bf2453a311c6d12b46188a5a8c085107a200c2fa8dab106209f45b283f50dae2d4437c86fb27b6510a667c6d70ece1be437d93db1e7932561a9880c917b3fdc18789de914b0fd40b290f71aa901269c080850f8e22948658c95159229ac45e8629199e012451f4ccf94aa52449bd834b0dae)))) (q (q (ReplayFast.packedGroup 6 0x197450848b590f63d9474a466393ee277432e86628a67265461a87ef079a000454680070a6626544b188b5237e29f47dc8dc6916b000454680070fde0f3429988b52a1e28c245ac99519ee4f9c53e88918cba0f0c7bb4109932a33dc7ca859508c23a544978097112222d4084453383ca265445689570dbe14cc032831b02fa31ec64780cd0c663e5461a887b802a21ec2304533932a258c48289f70cba371c2dc80890922123c2998f3913c1001e0038a2897ef46fc5fb4e65891a399269cc859125e3a547f0855d1a7226da003c7ef079a00045468ab3120a1b7ca988a0f0632001ca578a3f2746074c8c054af932a46fca574007932a3d94456895713ea1f34a44806502fa41d43198f9518c2001aa98c995115a443c9f394aea21f2acc4fa8065063641d466a8089056e0fac19e82fa94031b7c74a8f6519ee27ee50091bf13f53e56247870499130cf464491a697c32f8451d4f8794523e1c000910f1f29470e3878efc9f2b3e1c0008957159252243878f949f0f1fbc1e68f87132a470c56493d9295d4e8e4ca8f65120a074c64d870d21b60efc7e251c38fde0f345468ab3115a2b244fa950b00ca0c6c83a8cd501120fac8f6510f92c62414568935d1a2a16e48df8491091e14cc51f4fb981123ce27cac44b1dfa4d4a7c3d50314493d9e34783ef106935462ae8d511e553ce664483c69aa71eec6a984069df743dc6b14e21aaca276e5a980350d1e20d2331c28d183e255c47c8963132a16e47b2866313b2276c4d9897f0f76436475688851346203c3b24663892242941e28fc515ce2c947568ece82f305e4352466192f626c43de828507fe198c3308ae72b4e45321ffc9d7136225ec1ff86a8999705d435443ff904e0ffc3de4bf9a74621fa4cfc987174a3ce249dc3e91af923a683a8f870b750f1e15b8cca877b05f4795839a84bf1e1c47387610ebe0a3418c898911ba2654373825f18120ef4218845f125e24cc4448023078e0e5c5fc48e79f723442299c3c3060a3502271c3c11d0113860be8f8b1d02018c8e18598852302444c488ad12c62654371909119c214d4383845500b213820cfc9551e6d019e4ab88ad11f23bea000ca2912761fbc1e680011566215454e8a8d14d6342c55e8ac915a24d7460f893f132e3d9c248848f11f2258c4ca91c5180a02245a581cd147e0adc148910f05fa27d49f883031a05000649d87ef079a0d843038a9d15662a345358abd159224fca948ac5271a3e543c0899f13623b543dd87b905160a142ab80670cbe307c4cb88850046123c474894b09c61cd4110819f00021c1c61c8e2080cf155c3c08ae71d02239c4868067183e3cec42d853312a61cd45ba819f162554a69d09520aa4f544c01a4f95932a23e445689571312129455e8ac915662b149be8d331a42112c5078efb09061c844fa8e8f1f295486a89951f806a5266a4c82bb023640e2a89c02f0d1e11fc664550f8bf6463e390918e88ff13ec23f54998f5208a400586db09f61d429d0c68d20d213e43d390f72742189c8ff882306f61d32468c7050e0e525c24888d1125d525e61a87051daa123c22f4f67932e12444bd89b113ae43641e290a511123d9c43e4cf3a3fe208a49dca29127600cc018950f0fde0f345688a8d157a4d4427c925f19e618a46be86250016044c6f9c6db059133ce9ae8a6b15662b4454e87b11be633cc51f54939e7e002a49dca290fde0f34a87893b1cbe1a640b3816b02da47b432887b1153a2b445598a8d14d62af451f935119e618a492f8f2d09f6002c15d898f1f7a47bc02951ed856e0bec8f68300927728a4a8787ef079a2a745688ab3151a29ac55e935d26a2524c51f82b71be63cfc49d54938f6233cc31493f69eef0c1448289631936436c17594930b7133ce18283c319e63ddc4bd89d70d463e2c1e288270f2e22244a68563201e254c57e9499000635027bbc957120a258c5928c9b21b616e40ec94969be74d745598a9d1eee33cc19f8a7b0e3637caa87c7ef079a540ea85883b2aca49f441d950b29e355ac41a52b589f24ad416454ef805e046431086270a2e38ec8ff864f070e051490d94f9045953862fa871510195376216826f084d51dea3b8a54a9ab17d44b55477a8ee0122561c84316a2559493f922115852d464218b511069514e0e08212879b0f345664213842e084c13681e2994f05f41878cb1194e42427fcd2d505620bec7fc8f3fa1ee396a77ec6d71e7d0f361e6938128a601221e6c3cd14a93056346868f29a90f361e68a8d182a3bf2701c3491c0553465a58b1299eb338467a8cb0982b0124347868d29a2194460a8a9d145200d456483f125aa45845ea90f7039a02242dd8965168e2c4c5629247a83a4d1a60aca9d156629ac5148035159228fc12c94dd141e491ca2b8a7b12ca25a44b1848d0abe250c485897b132e12bc3548cb10f1200440ba8c14a9bb0a34628830d120e242448288df168e231448f8b8729b724a464b8c14a48f2acc54e8ac90e422f9c2fd89f5174e491c55e54d1a9a23bf26a3cd4713e9534641d80490d1e1a343288a291b4e5354a6854d78ea61f72a6ac03516130fc458454d1a9a2073e0e78a9ca9a320ec9ec871b100a0c0c54e8a0f147e27d4a65c1d32987024472b54c183be070489f54b1a5aa4d1a1e6c3cd1599526657e8c3b1936436c2dc949783ae) (q (ReplayFast.packedGroup 6 0x26b632885be93571b643f387ef079a000487389ab135a23a61a588e9005247fc8938b370a8a13fa4d6c6d90fce1fbc1e682b3189e0b6c885880900da0e8c2ff94ed08e639a4380851f21fd26ae08d82b326be0d246e483a329da1a34347882d006a0e241358273041d268e4ad87e712761fbc1e6800107fe09a487381c30fde0f34159811b29da4cbc328868f05b2014c04480b70b76508ca1f896492b71fbc1e694e7000125165648a7b135a2b1249dc7ef079a00041ff826905660ccc1f591a717aa24ec36c90e728ea046c9359025071124ee3f78efb079923d636b8efa91d30acca76811b1cd64cbc16a8052919f00940e18b6a916b44240158113265d22ae3b884731b390ffe1ff9352910b3c2c40243ff80021fbc1e682b307fd206e1a580068cbb1b5c3b684f328f61eb426491e909d2308a0d8c717069249e2003c2b32212442c16e81c300ee00aa000ca9d156629ac3f783cd0002001c54681b10cb914be351852f0e6326ac3cd41b18efe06c4564950b10762d8cab2927c836328a440e877f06c2181c3c0878b0f122b1436b8731147e06c44828c9b103506c656286d70e6228fc40e83610c0e25ec0d88f8b10351d961ca8e808363247c514876513ea0c14319863511562214507828d03a6325c5738ecf1d5a06c4789488592f607940dd855f110922ae328865f0d3e20e48a68d58910b123463986a912ca05d44a18f2511191d9604891dd1dc223a2398c2b71e6e524a32ec7ef079a0004003877f1a162b449ae870f2766387436b91c30ece2ec480186fb15ca1d243a5803508f224b4a7c858f0576358ca778a3f11ea351a003c00714d509a636b810916a61a343d3896709f220c43a890f721250426a4c90692a4d001e0038ab281373ef4116400794521fbc1e680010212026c00389b104d21974182848d141e3f2c0e9905313ea1c34564899913361c3c6da950b107623144859565100a31cc174803501be03bc32883b51b9d19762528a0f147e414c45a8ac884d30004084809b000e2a3432e82e50dbe283c53d871504d22b2441d93d90d430d544024269860a26c448f8cdb051a325c3de86a104d2256c45542698aba0a340e98395072e221474089a3077e1d9439882689157155c2ae8305051a325c7ec8401077e22244558e808d4318d43509163017e3a0232ec0010212026c00389b1123e1fbc32e83cc916b1c3ca35465d941e29ec51f887b0e2a0fac4fa865d159220ec41a868f14e919761468cdb12921d4c1c58c011f5a046c49690e70df5042651488b502110ffe92f8c3282132a3404d800713ae00043f783cd0a66275c43d8ad1021219744139351159228fc4fa83b50dae1d9c80188e9011247b2084c9d7136225ec0848ad113ae25ec48f865d214a0f1486c83ff183e283c4fa8557229a3a041ca894882131b7c05d89fb02120c6466d828d0cba203c85283c521b21ef460f8557005a22244d1876511573ab447b88a68137026c51440bf877e0a14202409b80022a3400389d713621fbc1e6809b115622d405f8c34916b544456848ab891a1fbc1e6835311564fd441d8d07091a3cec45a8c351332266c4a288c512163de46398c9b0cb6198c56448b59e76123461a8999128a23147bc8c730b7a196c32f808917c2198e2af8662915754444558533148122ae3f783cd056e43dc619935281371fbc1e68001151a001c4bd89b113ae06ec04d4891856e0be243dca3f237e29ea331d14d0f7914ce568935d24c106ee9f38a7a8137079404d853300ca0c6c0be81bb12a625745ba88b311fe3e5483a80cd0116005443a88590e0e067468141bb8a6605f418d806503ca1b7c0dd896512d22d1c4598f950cc514ce4fb865d101e209c4f783c30dae3bec4f041bb83ca1b7c4fa8065063605f463d8c8f0c5218cc22585331b7206ec4cc88b1019a005443d887721923b3c34e94b526b506ee0be831b00ca079436f8f9510f6118406689331156233c5fa81bb11220adc19e8efb0e0e073417c90e707ce24ea448ca410cba44341e288668a67470c9a941bb863633dc6378d03072a06ea04dc09b0a6625a204dc09b12ba14ce459910e8137026c05fc9991162443a04dd5030dbe3e5464489f5063605f46478ac9221e28fc6dc8fe1115202444978afd1f69001e5358a8d00021fbc1e68f87000e026c5158963143e19746398a190f62265436f853313f202fc5fb89de817f26547b2828d12c619742dc848f092231cc6e388dd12ae05f4192808b221a354475d8e9503da02fc2cd453392c6287c32e8c7314321c542dc84831b8e02244ca85331e722fb2331cc7b191e0334319887a8a670d4c00b85fb1bf23e5c26d91f108e600c42bd410994fa46fc520409b956626545468f87000e00043f783cd06c2181c2998c350dbe22d433189571e7626547ca88dd021227ec04d8319051a3d943198891114e2c442cd48a790ea21f400981b103dd22464ca88f90dbe3e5423089331d5a008a04dc99513f63d94146831912c6255c46e86df0b2e2c947ca8d3910b2218c0ba8875114e004c04d81ed0a6a3aea084c9571e76265448286df193633dc4db86330212166c02f93a3112228424dbc6df116a198c4ab89950b2e2c947ca8a010aba3d649d189b7142225fc85148b592c6255c4ca88ad00ca0c6c0be8c7b20ea323c066863301163e5445a8c7318c2) (ReplayFast.packedGroup 6 0x4b421d0c29100020d143f783cd05660e740dd8e430fb2444c1ea83a114ae0e043c18dff22711f66000829103762a341a287ef079a0acc1ce82dd1c862af4568935d147e342c49f87d91bfe44e4507838103a60ed467e47d99f3227d45778ce1076a258c62d43a1868a0acc1ce82dd07aa2f5479f9474852306ec00087ef079a2214148883f07b620d43ec88330d1a47343d58a3304e22a34559883f07b620d4328883f07b620cc3bf836107420d4455e9209112328fc49d89f4874320fc1ed8d75084a10ac1d08a01032922160dd87ef079a54a4148c1bb151a2acc00087ef079a0d845148abd15a24d745648d0b1e9a29ec4428a3f127627d41a882911122283a49dcce112c225a45fa88b319a522463908a8d14022022442cad107aa0ce46018891011207348e28d57180906ee00081bb233a00040dd83450fde0f34159839d05ba390c0e18ddb127620fc9ba83db20220394442493b80021fbc1e681bb1c86070c1a282b3073a0b749a9839d05661974335802b0c920f641eb8145006a23d627c82cba1ee18920ddc7ef079a06eca81800103761fbc1e693530e1e1b5c5d891c30ece1bec1658ccf125a24ec23492a32a910b2e424870f054a0b2c75a87e4837700040dd883f0fde0f341ed88350ca220cc3bf88f494670ce48d348f59c9228a45078d3d14f61c5439e8b9313ea3d54a658a3e83774d4c00087ef079a06ec41f83db29323d9c453d069006906ee0dd8a8c914b044c7e9465da1ee197239ec3511ea109a6089864e83772acc3f783cd11ea28fc6858ac926ba2b4451486d70522283c13487eb0576002c27d873d1fa6044c3128629165621cc0dd89f48e7b13ec6988e610e910a4618381d31cae1c1c69e8997012202644c9899913362d1c2488ba512fe238c4ec8f3b21b21e3c44488a7051221f2134c00126ba2b443f783cd0e2e09a47e9876d0742044c3358387076a1cfc413925f0c4a275c31481450282255c4b187cd114a3452134c6d70df606fc92f865d254600ac3358e0702260f6401a84f920d6189a000ca9d00021fbc1e695030e79012e41d8da680030a440258269000223a6564938d11d12866532924f2a0123a651f8ac50f0229ac7d38a0e800300043f783cd0e7a0fac5ea80890666469c0e682910096077c13d90630ca22b242dd89652aea2b12148ca8d00020d2402582690fde0f3439e82b311d20a449af82dd037a22d4997802702324cd47cc81971bf227de55e84e3982629ea148cab30002012c134938d07162af42718ac9128a2f9c2fd82910f022b124d5cb3709c35564005429194d628fc4fa830f02fa354c1488285051625ec27086aa89c72b245628781240e29ec5f385fb156618d45358a3f13ea0c3c0be8d5305220a14145891f1362100c27187b891d31fbc1e682b307d64b54474822d048a50aa474c7ef079a0fac5ea938d05660e2499c948718fa1a34831877f2a1e1e6655e920714f51cf602593528a6729aca718ac883ff0b641c3404b8fde0f3450c950300021fbc1e682b31622524c0f88e5f14321fbc1e68001056609a458887e700964d1ca4987b103fe4a5c0f8865102360fdc01a8d7d1f7a0e0c29f862921960a9c3ef8a8d0e361cf20ffc1f10ca2046c3f382b3029602744c7816d1e5e44246b580550a02449c3148a8d0a66123461e41f182361f9c6b889f70c4d012e58887e7000228643f783cd05664074a49811b0096397c114862709e648d2025c7ef079a0004159826914322c440f8949302360d2438e88090db61f9c3d8804b252e0fdc01a8d7d1ed21a9c1c1862918c6432c28085670ca239a43ef8a8d03fe084c62788e90036015425285990a66254c61d93e30b76443404c89e083ff07fc26b873d9b022af2025c7ef079a0004159826914322c440f8949302360d2438e8809203a1f9c3d88031029602744d58b5f0bfe084c8858055094a15c4265800d0a021da427995af0c4e18a4328853314b62a3c519804b13d20f0c187914111520322299c533187a166429b8953174a30ec4bc93e30f3222244a6856321462aca0f8c6db0fce1fbc1e6800b03e20f9ca5841f197ee4a5c1a486db056600d46be84f903e24d7c62790cb28ea1d341b68bd483e32fdc01a811b0fce13e4313853f252e1c741a486db0566308c89982dd0e7a51d43ef81f116f5308e5fb8035023613e4313853f1afa4a5c38e90cb289a1f7c1b681f122c12fde1f480a917a92c4600087ef079a0acc8ab8b1097db29ac5688a0f22b228fa299c59912a62e742994be182360fdc01a8d7d0706432c83749ab8236163c1598031013a2d7c16c9133131e26aa5afc11b0b1e014c735921a813b01b404e805296231fbc1e680010566524a572c7a104524cea299ca6b0a6628fa50cc2690fde0f34a9482690002215450c936113f529f689c81c704a244ca50cca8d0692380c40385ff14033a3c55e49fb9cce2b424fbc4f3221126de3be882316bd26ae08d858f0566311c353862706da13cc93882dc91d301b406e805287ff163427d84c92ac651ec8f491f484d31fbc1e6800105660ffc134870f2a1620ec8d5956511d2256c36c803513471a3c664495b919e22d449dc7711b8523a641d870f1b6a3cfc8e1879d26824e72134c3ff0fde0f3400082691276256c3f386d9134626ac38a90e711d2439c3f382b3189e0b6c03683a329da))) (q (q (ReplayFast.packedGroup 6 0x308c345868700ce4a8c01a822900160e1427d86130521308e0008587189e2fc25f0c06700020d3c5f08ddb1a0e1f649a98c2319292f865f08c2326a534e65148a3f13ea0c261848d029847000403387d90d161a1c1a78d07151a308c68acab3006a0f5c114882100161b6c27d8b0f0ea21d4c3bf8c8f957a2b247db8a7a98470004033834f1a0e22ac72087171846179c32e801b2546084c0df802b0226545c1eb822907092f865f0935298b7078c10a4be18002019c455834f1a0e2fc48ff8be118b6006c64a871d191d341e2f18ddc992b00042c391f51156019c5f88cf3192a002c67ec82102360f641eb8bd300693256448951498b700042c38067069e22ac7248c331c8e212415d8bf10cba313e327811329f2189a5f0c0010b0e019c1a788ab0bce02b472085cd17c247d4050800b17e2224467995149157019c1ea82b7067200044ea800b1e7e4d4a3c1c29b0743077410a42c794aa0b1c535406780ce4e02056c71d17a9019e1d087830e3600042f18587101202b403382b322060d2c3f688ab136e126424b81f126a5311e159943702262afa0f8c58705661fb4005811b03e21a2c93b803500a60b5455f48ab86960acc2f186d70db2280400586870d16046c01a8abf22120b4c455406780ce4d4a55fd59d070d2a3e5148a6b141e46cc51f4a418b9a1724515c0a12b31019e00087830bc60e8438d8809015a019c1aa83030f62161c6278be117da002c15d811b0142173c029848300aa2a3c5088a2b148235dc55f4a8f8e5a0d845474bed8db613eca8b87a120792f862c391f50b9a04cc9894a8f951a28a45358a0f147e243c55e81d308ba4004481898717ea344476e8ead134902b600087830bc60e8438d880900ce161c8af833325662a3c05689b721f65662056c2b70b0e1b640564a8f856e00042c38f3f015b1f1c00580ad2a2d1e0e3c193529123111c2218cd290b72a3c87347838002019c42d81ff05660e8479f8c950d0e1a2c5f6800b006a1dfc114913322121da4279874c83ff161c15987ed0f060ccc8dc919f00161b6486691391f3207fa42dd35300ce0e84000837d183a0e84000837d00ce0d843c18797951a2af453d845b121d019e5689353188e00041d0871d10b6178c5d184a503ca2f5417e806715650f1600580b11bc1019e3d88a8d13ea28a455e8a6b147e0f0c0338ee312f6275c1c58395072e224432883c5104e1e5c1de48918b0e1734448800b0156208415d8d7117c209d4899485b95a20e8438e800110b60d245ea8c5b26a5334e2c393dd0c4d316e00d858705661fb479f8c5a992b0acc79f858718c31fb40f8800a98b7002c410811b03e22f4c3458bff006a0a6c10a485b98c2311c1d09353151a000438e8bd515661cb43d889f514522af45358a3f14f6316c03283c308b618cc31a8ee3072a269442d4c8f8396084a62dc9f514522af45358a3f14f6019422d817d07863ba45fe8ee312b215641ca83971666269437143c798b60cf415b8587078e174c64a82fb0c4e0fa45ff811b2779318600082fd26a5316e19e893b2a2d311e00083a10b0e311c62793529403161c2e485cd112212645004c4fa38630cc2348b1e987b161c61e4c47874200041be9352987b17242e68c9111090df62c386d723861d9c9ed900306fa545c3134c239b921c745ea801b0dae470c3b393db20061d240f187cb0429304e26d84d90a3615ea5fbc34b18852f561a98c42970b1c5c1a4945296bf2aac5578a7319022ab21d0c3a127012c4619e8ddc87430e849a94a8f8002161c8248bf094af08b41c24a33867a3722500cfa313ef189c902862093b32b145148a6b15924c2450749b789b210f48ea493b856e0f9c8f948a5860a0baa056c11b0b0e1e0c05683e700a60e0c0a180869123161c2e485cd087e22167d18626874300042c383a1056630cc3f68f3f0016208408d81f117a61a2ca258035207608a48999109074613cc4db874c87430e8454647ad8b0e1724648861e8cc309c410a45c384aa0eca1ffc52309010e861d080010b862acc55e8a6b14522b4456489fb141e342c18c88e70ea61e0c4fa80650cc229ec1ff86db0f590ffe00083ff0f5b161c00587c72a2e0f9c4104783856e029c19f908a8b870e8400085c31566215455e8a6b14522b4456489f51a16019418d866114f6178c9da46618abe3edc3af87610cc2255c47c8f5a85fb0adc19e8f3f0016275408d80ad07d22f4c5ff82fc8b87079405d835310aa2af45358ad1159237946858a7b1566116c2af8fb70ebe1d843308957128245ec25844c98bce161c78680a722be1a1c89e85ce87432a3442a80010dae457c2c38c3305761974535800b15662b4456484fb1a160a44314864f0226189c5e9865107421eb4abe93f50ea6276483d8a0e874328a4535902b13ea178c032817d14f6157c5fe844b0b861122148c6d709922294312400180022a720ddd1390701000654683a100021fbc1e6829103760d14159839d13ee1c6c5c243a185221fbc1e6950326a62a345598291074206ec00087ef079a0d843c147d990921c747124783909228a455e935d1122409c53d8d1508b625844878d3d130e0a9438e877f29ae1b8a1d0c7ef079a000415b83d506720bec4248b93171e3cfc38d800b013e17fa148c0010fde0f341488e43073a0d141d0883f07b62d9494a84250402) (ReplayFast.packedGroup 6 0xacc96f857322120e1c9098249275e56043bd408180020a4442386ad1aaa0acc0e581ff0d4e188c3f2837d006a15b4717879f10b63f3c9d7808124d51f961598e0d0fba44247b4877b1f9e094ca1b46ad83fe072c3568799951a2af453d8a29141e2eb44fa46bb953a1e6454646ad85222dac0004623854e090c126838086fb00c45f887ae83970a4400088470e3a309400d837d0cee19ec01a829b03960d2440682150d6209ec3f141cb85220004423871d184a0df433b867b006a006c0ff829b0cf619dc38e884710061ac43f187e5239a084412981ca86fb000414888470e3a309400d91110c4600bc14d86ad0692085410b9337037a0df2356c2910c460a6c0178001108e1c74612801b222207fc35d83b520764cdc9df8e0d0422094c9d7802b0ef6044c35646bb8522188c00088470e3a309400d88030d76044c5aa8e1926a52d560008847277e1afe3d093528d771aec35f93af21962d5235fcd572a8a188235dc29b0e3a211c9df87e504ee1afc35d8b5707091afe017803304ee47341c483810422044ca01462380020a444238da700020a44423871d184a006c888862307ee00d42b6885b275e0a8471782532249188e148871d0002211c01881190c46057c35f87af16f2311c36887db0fc6093c9d74c478ae61aecaca4b798e3a2de2593c2490b860e1a35fc0010522188c1da8119108e1c7461291110d7e1dac9d786ad8d5a560235fc0010522188c23f80010522211c38e88030d7e0a849d792628d7f000423f88470fca1aec93146ad871628fc350ca9d151a28a459389f48c47046401888470e3a309488886a717e202d43d7816f10061afc36294c92b2a14643ed41ff852200040ff867b0cee00d49a987670dae400a0ffc1ff05221c3c00088470d5a188c019856d07ee1a9c6238c6510b618ec31e93af19fa1a82623c56d0e1e211c612885b0c7a4ebc3bb82a11c5d216e36895a50326188409f8e108c47000414886ad0c4607fc42d8c65197e00d4623863b0c7a4ebc69b8cfc988f211c59b8d53188e070c2704d57966e088c2704d53a2120e942b990a0997f319438788470d4131963878b6b908e17e4401485b8002188c3878847184a006c01a829b181e216c31e81131b21216e14d870f0eee00ac9df81bf239a0842311c84723861d9c9ed937f18ca11e42b986cb0bf2188a356c70f0002211c018802f10061ab442d87af0c7a1aec3bb87da8d5b470c23f8bf127b631949c241ff85221c3c000884714664d244018805199e2dac33b867b0d5a00d41f390f7191207fc6ae88aa83ff0adc6b18c890db2046c0ff912696d70004148884714664d9438784c9197e00cc2b692df0a8e188c31d863d275e1ddc3f2824b1b3a2dac6a3c43d08f132fe00084c928921a9c87b8c8885230004148947697bb212c1a893548523000434d8607197e000414893af17ba18f43088d15a6a6334e36b82271fa61d3a148c29119a600020ffc4ff1f7a07fa148d35321ee30cc14882bb29f12c6e61c8b1b0df133f60e194fe97bb00045ee8cd38c0e1a6c65fcdd31519325615b8f3f0016046c353862709f2512a5eecbdd26a532268738d6297bb000436b93f70c7a4ebc7e98a0d27fe13ec5ee4c398dfa094c37c4bfb953a29ec4fa8a0f1f9628fa5f8cbdd08ff00bc018847e90b70464a7b86212b2a4f6c3f38bfa8ef30d4c72044c982320adc1f48fbd06fb1a9c9d784e083ff009c1d940018002161c0998689009207fc2f193ed0b9a126424b91d110760aac01a83ed17b907fe00081330d1201247f181ff10762a4465f880285fb0f6c41a41ff800204cc34480490b0e0df40ff82fd274243ec26482b30fda224400544c9800204cc344804903fe0aac17e858706fa4e8487d877909920d843cb477986fa0004099868900920bf49d081ff0b0e43ec1558d150bce1fec0588e510a962e52264c03317aa0f1e05892f500150bf600081330d120124155837d006a0fb4a4c8dd7271a1dfc5598c8f15190aae0188b3d2a264c520ffc00102661a24024837d09920aac0ff8c1c8557000409986890092132400d90630efe0fac353883506fa0cf41e382fd127602bc01a938d29e64b748ff87fb0556085c0d18abd0dca30e4644437d800204cc3448049192a2fc48ff8cd319fa0df46a3952686fb0004099868900922fc48ff8cfd06fa08b43bc90e710b6354671d91329a8f161c619906906f22f4a68ac6890b0e4fb461e85cd09364c4a67ec68907da5264353837d21ce1de2669c00102661a240248c950b0e1c5c5ea8c3d003633f468a803303c64b643ff8e510a8e152c6694d158d1200d41f68dd7106a4734138912a99fb00c4a8993d4992b161c3448c4f87d6358c35390e6984727043f6895525a504ce099938097db009c012877c97c309ec3a848ab8576046c01a8053157e050c898413382664d4a3bcc5870fda0acc0e286fb14da2c821bec5250ef104ce000806717c20df432e8c230d16178c45583610b0e002c1e28f3f02661cf4159844b121d19762f185870b92173424c84970b0e002ca3a882107ae486a1bec8ab00ce00041be865d17da002c611c68b0d0e5614410465d800233f4611876926fe002a1bec37d00ce0004546865d0d0e1a2c68a465d992a0df600088ab0b0e0df432e8c330576308c345868700ce561400088ab0b0e0df432e8c330576)) (q (ReplayFast.packedGroup 6 0x20433a80490b0e177c2e6920f03fe2a3451482910932125c20790fb0015103e0448587192a002ca3a8a3f10420aec08d80a124363fdc1da8abf05d60e2c4818bf5059f466c4fa4291a6a6000404086750092161c9078c910c4e046c2ef87ad275e44a40ff8a8d090632540058891161e1d443a9877f14f6483455e41ff8b0e19d490785df03fe290424b87c72a3628020ffc5870cea483c2ef87ad192218f468a93ae81030004a3b800101020a440ff90270e36516c33b8f7d1f9107fe0008291109602042fa948f03fe0acc721839d068a4a5496894e1085a0b7489c81911f320e1a0ffc0010522212c04085f503fe0f641eb80350cee15a4207880683ff0a4400080810bea212ca47847d03fe4e3416741ff8522000442580810bea523c23e81ff090219dc01a822909921d4c167cf8506c2201c1a882ce8993072cada44818002020414885f51f0a212ca47847d06c21a9cad595530016201c69883510ea60b3e00c8ac9121e112c167447d80020a444258ee701010a4600080810bea0a444238bee85230a4423e89fa852311f41488001010217d4199896b26c24d4a23ec291000202042fa8be685231204148837d95a228fc5478a0f1a162ad448342918c0e000434d8291076a1204040847d153a2b445358a3f145227d41be8e27072e0e544818ba50c6e1f3223ec5f5002e0d4c78183f7006611f2240c00105220f9c1f480350cee4d4c87b8c9486572af45648a6b1452239c507429195a24d44148832b147e2b4454e84810ca255f44eb896319c227d2240c32b0d4e0a4451f8a9d001645143148a6b13ea1f346a2914688fb17d43908017184a0d4c88b86c922390df653583c30d410cae148808113f600042fa918e85230004040829126a60adc1148f3f27be0e22148c2910bea2c4415b833f20e50a46148832b0d4e19dc01a432b852202cc8f642918cf61322136ca5d1ff628ba0ffc67b17e1072e15d8c168377078c96c4087a16e085a040c00128ee00041488847010206ec1598e43073a0d1416e81cb07aa46740ff801b1f320e1c89c871d010d07fe7508bdd0e3a00720e5c39d15de109c0c88f98837702041488001108e06ec1ec83d7006a531c2b693530f3e1ab40ff856d0cee1f8c1518413275e1b420ddc29103761afc14880810376072c00080330942120414e88471c1a1f8c9d386c51005072e14e8001108e1c3c60793a7031e1ddc707880283770a4400081bb298e0df401a879f26a506ee1488001010206ec0e5935283ff15b4423940904164ebcaac86d1093e063cac3802a83970cacaa987e90fd6531c95a8bf1006906ee00081bb108e3a845c994c70d4e072c05a8dd1006a15b43f187db05464ebc3bd955909d61f920e5d4c717e200d42b686ad0fb506ee00088471e3a1c3c750801b010e333c0dd857303fe1f740e582a3038907fe2b992a30ee61ddc3e993af031e044c857814883971c3c6ce8d470df506ee3f187db05461dc43bb93af2546063c08981490da21b5421395950106499486a86771155021e423834f22864222040c29101021afc0008291108e07fc0e58087010206ec137827504da4d4c572832b0db64424aa4426d9c1a1f748849235226600943cc41bb806612840008481000209b48848573037509b61598d290702044c08d9139286d06ee01984a10002211c3f187db04d609b49a9408781020a4435f8081039607fc1b081bb010e020401984a1052200040ff884708fa1ac4240880288fb020401984a1052200040ff884708fa12069a98229065609b4a328f010236503223ec7e30fb609ac14b826d1f9e1dec2e185190a460e0489987e90fd653a2136c7691c32120408993292819021e04081cb03fe0d8404381bb87ce1e5a043c087010200cc25081cb052200040ff86a703764e64a069352837700bc423880d275e088c14b87e104fe432c1c082b703c1021e04081cb052200040ff83610f2e00bc42382b726ca0f9c35380b3060209cc136838107121f7408985c28103072c0ff82910002211ca638081010e0acc23e86150f8a185c1fb86a7101a18ec31e9109037653fa30bc7c104161f14018837d09421ebc0af832b12e63fa4884800b1b8a4eba30ac0010522211c0ff81cb010e11f4a6380810c2a15cc2b6803522120acc08c885b070e18f49d79139044e34dca1b46158566211c30a861707ee1a9c311880d0fc218ec31e93af0f33094ca7f46178566211c018861702be3fa4369863b0c7a17e44008d372a45185e08c82b30c4634a47de83890fc20e949d78b6129ed185619586ad22121f849bf82a71b8a002a23ec2b300024d949b0833321ee308a043c0010522531c040884708fa185c3e287c10f320fdc018815f0f5e3fa4369847f0c7a4ebc2fc80870c2a486c005479980020a440ff81cb108e4d943cc461780020a440ff81cb298e02041b086170f2d216e08c8b3729ee53e4aca46178002211c15b9365099200d42b6885b0fc20a9c12680250486185a42dc56d0992211c9b282b70d5a3f3c70b85c30c2f064c1c38fe90c32185ca398d630886127a23ec001052207fc0e594c706c211f43cb480d90b617e436547e5893e51ca356d3831c3111f600086a7108e0adc9b284c90166416a040c1cb03fe0a4400088470d5a4d2404083f7006204643f287af08fe11f4931800b22ba4ebc8848dc48fcb) (ReplayFast.packedGroup 6 0x1d5c3ac8781116225fc48589b113463f348298a29122e283c1828c9b0d563c6c8cb8cd50262198a4fdc71508ea49142df868d21ce046c31391f70521268e2c08049056604bc3f686d91346439c05b8c308b97160434687a709f2172c4f6c62713b71b6c9ef49d98f5e52640ddc581037600d436d868d0f4e172a455c197027a05042d647af8062544a0ddd4991346002c01a811b0f5d01260d2883b06d622ac04280490be604bc4048353284901264558085034a20ec41e836b037617645b692b1194620240448483060629545648a6b156628fc4fa83b702fa0bac4838905168e247c3858f6b191610140e68a0f14520a0402449918dae49120ddc8ab010a069441d883d06d6160452a8ac914d62acc51f89f5153a0edc0be830f196202440278909120a2e9c458891f157a032c095800d141e26440dd49ad8b02527c9458dca934348dc83441bb810a0d240dd86619072021433090690a8e189c68992008cc300d48e68660932302141a48991037700bc0dd4991a46e0fd45ff91d29157069441d883d06d61a24346868f105a20a4455812f0be628a45648ab3153a00d499083530ef2463c4048abd14f6157c2468c9d158a26d4803864125163f5c4c081fd22392606112829304fd239e03785ae825f17cc2c0911900f60d2c09785f306962b74105880891570dac328868914d6295451f89f519ea2a722dfc5810bde3d0c23a92450c7e44ec2bd84d2859b295451f83b7009d073e2f78be6834b0b340e785bf034a47ac19e880524fe02122dfc2cd021216fc166432f9a561aa20d2c1cf11ce0dac19781a5115620d404283b5100617ac02748ab859a1a3434788ab039e239c1da836b0cf20694197804f94aa29ac5598a3f13ea28a40278a9c9277160430989cb0b461fa436d941a834b0cbc0e782cd1c060d2466388071b920214346868f09420694455d49d1065073e16681cf23d622ac41a906924f922ae8f583f311562c5441848ab87e64ff20e7c2cd039e04242dfc5bf223620c22dfc7a716a5073e0e785eb0cf2021440141cf86d616fc0e794248b7f0cbc16694ab115616fc8818e9700310cbe7618689065e20c2455c581059a073c1b592370b7e17bc40180850d1e20bc1fa8275115616a42d689d1277522ae945863f0c22272c2bd874d0fd244ec26a90cb04a630ba2dfc36b246e0b3425085bf0dae2604a0f45bf839e0b341b585810e4e200c0d2883118961ea4a2383f524061f5498881650b4649620d2c36b0d1e20bc1fa8275034a1e447b185bf0e991e464b98773ab2e002a0d2d28b0c22272c2d1874d0fd2094c0d241cf859a5594955879d18821a3c33c81cf0e3a1e446d641cfaa060b346208c1525561dcc1b581ce8b7f3d8c3778750859b0dac2c082cd006200cc3469565106a20c45b385472782187c313928b0c724dec1f58379271a23a445585bf11cf17cc7fa45bf9e5216fc2f78ab3128a2a72455c349275522464c890528ee72a4476142cd859a276c9bd42cd8ee60b346d0937a90b72aac4f68a37149a329c54a47c58dde082a3b9c5810c724fbc33c93b6859b0b3441983ed26f50b361b5877f04fa20d434482cd0be616fc0378c4910063fd43b98ef10c2d1dce2c084a10e4e29b42d486110d8b3a7c00545bf900616042d787730f890b3613b827d0b021f9436287ed0b7e17bc3f08803100e1dd410592fd059a16ba2dfc5810d8a1fb413e85bf056e4dea2dfc5bf1069203686983848d8b00bc13e91cd04ee1f9441a86890fd2433c3628799005e09f48e682770fca20d434487e9219e16fe32886890b7d1b1689d85810032439c3ba89ad0bde304c10584d50d8a16a23ccc5ef27691dce2c0880314da16ba1b5c83f0ee61a347f1836b10611dce3cc8773107e00d41f191e325361f960e5937a8fc31c545c447d3a15e01fa3e2c77504151ebe3468bd08f331dcc2c087990d1a002c27a8fe324011e663b99187107e1ebc3cc91e300691f063bf8c348f5f1dcc41f93cb07c20ce434488331cb252fa3ccc5810f321dcc8c3883f006a0f8c00588350ca21a242df918708ce17bc9ba92fc8f331dcc41f9565289e00d23cbc3e10672452a3bdc48d17bd1dce41f868f21d111e65b48eb7038a00a423c46158c4e187c09d811c813704641f7868f005e00c44d1809b0b1a0acc310861523fe295a024c34900911dc6ad981968da72a0ca598a888d9329ac5078bc714f51b1628e857a8d7f21245c946bb8ae638ecab646b184e6072a356c02f00160aec04d46a194d60f0c51f465d9452463453546378b722a62311c61d0891026e04d83888c2f276455e456d823615b459b46159c7636442b9c0271c7115b64d08d3689032afc90d419b816a066c0b741ff806600c42c6931b0c3d03ae8fb84d6809320242608214800307fc0008679009236ac1f7883d10622d9c7f184810bea200c40387150e362d4c2b487a70d961b4c3ba863d0416064c07584d4890300040ff86790092540c00081ff0cf20124240883d1b5643cc33c88310efe2d4c3d3938d0d7513ae45e940489930d2c5b84481800207fc33c80491b5620f44188b530a8e43dc1bcc62702360de423ed0e70fd9103e01a833d12750a462a184d283ff000404086750bbe01240ff884b1da23e1461e865d140107fe00080810cea01242c3920f03fe0acc3f6844326a60acc63041ff8002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xacc884926b06d62fac16e83ef07d64cd40de8197003a50b22adc0e9068e4a2c5698add076a0fac56a8b550fea11bc4dd8afd15c914ee08d856d0ab6189c29d87df048609348994ae5953a29ac51f8a290016389c45282bb023627d404491c695bb12143538b0d0dba2d52569cad307d62b72569c04910ae2b4a1a3c04901d218fc9458641272a062457283eb16ae442415983470fea4e2c18190f0868f270c5a38a9d14f629ac51f848d062232b46d98a0f039a0a84a4181bd04220d1c00d4b57809206242428b55190a30e438086d928060914aa44b5595aa38a2572c049031212145868ae505664424935838100f6088c1228243003644949504b0d856e418c7de87a50f464a42572cad50fea551c41c4add95aa51043fa4ad3890a20d2074c0e926f515662c093ce81d3160424280e90c42046459b8ba081d31604242861f19221884019802f0ab20f8c07487ad0ba6176c6eb88351f46473413b937b0f5f0adc6db8fac81d34dec24285590b02187c0198d8d009254ec310856d07c624442d48f2901d203943d784e08ab31564242937b15571e94301c3ed1071156601984850092215c91e8830890b01245668aab0092062433c868d0d1e12143018034890b19e4242928b046218a4344865124fe09642ac87f0890b4dec02484851599180e3d28843053a36b2242caab0d1e1a34ab884851da64c7c89386030dbb11bc00546038b02180c15987ed087a1b72301c113155601240c486790d1e1a3430182b714ea00d44148add0aee2b4c0154add88d6002a301c6890ca22b543fa89c313762d1c61d860295a70a5c6d687df105a170cabb4603953a29ec5628ad3147d121633c868900921604a9d868f0d1a194448885a90c064be407484848f270a8410b82530fbd121654e8a7b158a29ac01a8a290fe212346de83ed063a26ec5798db318761e4c0e6848505fe2d2c51f4ab5868e49e2555c04915231a249a64a57871a3f02526c9bb0f022bca520cab314aa29ac79a8a2893f72af45148fff141d277614f842303e6095a4d6ca9d14d632c451f49a390620f8c42b4559938a25fc53d8ab3153a29ac35286a31f1605ec2ac8ea6931b2fd49cd8abc930b2b24559896f90d629ea4b5c75523592516419948510ad23a603a836a912f0fb4a9247af873e0a5421145bfa51618fc309822329f6215a275c1851abd13362bb87de855b2acc51f8a9d141e295415689f4859b0b34535436b85662fac1d18245070d0ab66c78f6a834b160400482bb0236332405b8b370b46014a0cdc3ef0232066a098c8ab223904262c085a925fa1d6c35340498b02012408486890f8e042434492b10bb201242c08ca307d6358c22194e4821301240d2883b107a0dac2c084eb0bde4abc2df813102124d1c26683030ffa4acc15684ef20d20ed456486ed94d6283c55e8a551ee228a2277cfbf18250ab602484cd256606943fe833f107a20ec27585bf255e16040989347039217bc97e82ad09b2002473444cd834a20f441d804909d616fc2c092af02624d1c08485ef06d62024277868f105a20a445584cd0f5e082c3a986ec8f5f16bc97e82b900820bea266c77908ce1334005806f01f51de62c085a90b5e272c331c06f161916fe2f7896b0e2a11d495991c90b7d04c602484eb0b02198c19f813108ce1b249bd46ed94d6283c55e8a55173e28a2364c6dd1ac51b1663e83008cc7069441d8775009213ac95785ef0b02202410585a909de20b4330937a826301240cf84eb0bde160409892fc8cc30adc3ad44ef810a418c82e91a689d701240d2883b107a0dac2c08a6b153a29ec246866113b22954277941d0dae13ac5148f37071a002c364846f112e0cf422344ef834a19844ec8a55107a2a7453d848d009220ec1b585810ef2198c19e844709dd198e53593470d920e345144661834a20f4559883b159229ec2af8a9d091a0dac5358049158a50844a295050f0226549c6844b1f9a26c4275800d20a63d2450782810e2e0cf4223821703821b12156c9ad06d616040d2804902120eac41d85af25fa3ca479b86270e821cec3a3883904ae0fc415644ef834a20ec02481090ef21ebc404866109de0ac4376959a8cc31604a2385a1228913be02481a5107616040848779003620f43318029004a15f4277849f268a48bc3308eed1e96002a3d7c727088e02123bcc1a50092042441d85f3067e202439380850d1a1a3c4168829136a00d480381dd13024a2a084c3eb02111d6618c89dc8d8b198c0df8217049e1c02331c5811ebd13ae02485810be60cfc4048a6d0b5216bc0378c89010a1a3430884a10d89111e346868f105a00d40ee82ff05f20ae472c41318092160415883330fda2554098800b088e13ac0ee843d1f1a49fc7d4896f0c3d13ae0ef827b20be422c72c883882630ccc1588b7b1f560be2024c1a5107620f41b58581009229ac55989d902621a242ec92b1090613ac5208a0089d72b24562878114f630f42af8d21132a26c43dc9053271a1de45074131834a01244ec883b107a0dac2c081310bde27ec2f78a9d15922b143c08a3f14d64e3487d8abd11d2073c8c78a2909d64bf44fa844b26fa362c4c2898d091e12445ba8afd11621c1c64d8cd500ae2baa0ddc7af037504c60d2883d156620ec5648a7b0abe2a742468a3f06d629aca108945158a26644cd8995271a) (q (ReplayFast.packedGroup 6 0x1a3423895971222396402a849f15de187429385510aa72b14266cac9157a1e044b5449f8fe22714458885724f64ab466a439397ea127c51442ab8726160415590fb01be002c233938d07da1a2432885810b520d1c2f881130fe2189497594fb137a26ec26f8219133a30ec2668e7f152d133639a9479253d0aae15580de893f4eb416142ab88e200a4013858105550e4e02483ed10ae20ca1a3c5810b52430448842aba1f65542132ca3513c24c9c51742398f022c4c3dd82352455037e0248acd01be0aac11c8639228a2edca3882390b020aac31c861f176e099406f8af109e6451436b94a929363f4a132c0df047218e41559145176e51c415582390b0218e41a3849f01bd08e615580df009208e43ce818904ca13341c986d70ece2ec477e88cf1c3a54d4a54949e899b1604018876b0c824a2c31f8e190aee1f7c121824d04962c3c374439384ca08e41c980df0f3a0aac2668641251638642a982a18b0200cc27c861500161d347378075216251f2132c239072601240c480df0f3a0aac30782651bae312c3cd849d054205a45ca479b8f3a160457884f90c824a2c9218e190a7a0542150c0df05561e746eb82a100691dae8a28f608c1f1b5c3b38bb11d6a1bec3a587df21620a6c496455384720e4c0248189006a037c3ce82ab054220e2266c581093f4514a23860e85431604625826f288e1f54320863f1c321332132ca7b153a12343f889c3168e099411c804903121c2c24f81cd0062037c155879d0b02189c15084fb141e002c0e992f3147d127e11c80df05561e74244c16510710a862c08627293e154c3b582a10fbd099602480df055608e43f889c512fe26ec57e89c3168e250c4de8bf50726295455981890f3a16041328abd0dae1d9c5d88eb50df61d2c01a92c71259099653d848d0f621cb440e8c350e1607341328489006a14a4578879b0c5226a4ab2802d10863e2c535448994f628a411f8a6b190e068c9f8829b0422083c006801b067632cc24483fda4a628fa1c9c0df05560d763ce85cb16a620e21a3c9d901bd08e61a3839306ba0ff43f889c3138a2d1c4bf80df0556160497785db003627d45598a7b1592157c4b88031093e1f2c314928b147e078c355817d14d648848d78dd70472283a4b8c0df055616049778049006a479c5788bd30f4e13e430a90690016215c320863f0b42168c6b4906d08222ca44e4488581220c5c7cf8e788f970aac06f80490b0237f41588e5d2622002c3a0872f822e189a1cfc6d718710e4e1a382ab01be0d7404283fd25de176c1cf877f0f4e00d43f889bd13862fd44d98b470725127e8a28621093a058c5ca44858b02188479489108727052c5148ab314f62b2452a89f50abe0c8c1c987b90ea6096c55e86d70df230642378ef684b7157ca5a8f4917b63b54382825b10fa122c444439f87fa0d7415592ef0bb6006c1cf8085068e037c0248dfd1bae20c41f28415082200d43f884f91386490c4a1848303c6085498343fd87fa1dfc227d42f0fe10ff61ae83fd00920aac1a380df1bfa1fc401a89c3128626ec61d8b4709422acc53d8a9d1592537c51f848d089625cc704862920da21ac55e865b089e11663858b4b1a7d0ff615580df0b022bc427c86150c7e127c2be9344873f0d7415580df0092215c1cf87a707fa116441a8c4b02d212745df445994f60e7c3f889c3168e1dfc61a8a9c87fb0d1c06f8b15073f012442b82ab10610d7606f834706ba1e9ca93435d855601246c34347868e0aac06f87a907c620e21a3c0490556037c3d492ce85570124a2f40c38fe227144bf89c3168e250c5598a7b153a2b2461a848d1b7a3ccc2af8789095e1aa40a680c3118105463a682430fbd03a619882fa81bf12142c080df0c72187c648921f00922b3424280df14f62a749ca88410fe2270c5a38ccd1869037e0248acd26f6037c1a380e90c7e4a2c32084850566442470d815107b6156ca7e8dd724d60aac3d585a325ba499a0a8c34701be0acc8d880e90c7e44249458485009222140c4867307fa44849878c3d0b462fac16e81bd06b9037e1a380e9251608c4314848501be0e7c97785db156629ec5628a2914aa27d463a8323137a270c4e28bf513662d1c4bf839302a22d4456441518abe1e044358f311e92348458986ab10fe096c245815115cd0e7e06f804901d20d1c9458629090a0f6c1cf855b1bae1a9c3bf8ab314f62b14564855f0fe225ac4e189c5157a26cc4bf8f490f721aac00582810ea605c436c846f2292108a06fc0df26f50ff62c08c850a76002c36c846f1871037e24280e925160d1c4428673009218a45598ac514d628a418e87f7137a270c4dd8bf511be2d1c57e8a3f01be11640d18abd236a06fc9a58a0f07fa3fc2339c3eb161911665358a29063a29ec3fb89c512fe26ec57e89c3168e26f45fa89870b6a08c440e8607147e037c0d191b50dce330c1cb845910fe21f44b8872f0e0a122c6d28fb502ae19ca06fca3f145229ac02481890b02037c1da934b21b6214415081cd0112454ca5c40df947e01242c08dd7106a1dfc3e587050e0e340424181cd141e174c2e494b901be083a442c0490b02215c6c382ab106a0fac8ef8b67287a151c2e985db11092b4e15081bd042d0d1e9bd8485068e4e542adc3db06d7210c41a434781d218fc945864100920d1c2d085a70ab6) (ReplayFast.packedGroup 6 0x1b240dd928b04621dfc3d380350296045c31387411e6e1f9242dc049008a160406f86cb0ef237f4406c04910720ed456687f113762bf454e89f5145228fc1918b308ef317c447346cb821201243bc877f0d96120ca0647e5959a1e6e3f889bd138626ec5fa89b315fa30ec5648ab3157a295454e89f5145228fc4428ed506463e6a3bcc35b02124a2ca9e800a8ee71fc44dd8afd153a27d45148a3f0646327a3b1c03109f24802374c77f0d972e6c56646c982121986024860f8f52268c41c44cf86b2083a1adc045021245143b98045052704c406f404582121a34347835b008a18442678293006a0424308928b0f5252344e590cb04a61b6c37444cfa516190436b906d1fa63b643d4944285270a4c024868d008a18fc2bd861125160d6c34786890212037c856927f0f520894a4689cb21961fa489d8615026a39ac26784d3128a0ed41f1804e89c32b6456a8a26899f1ea449d42938212037c2f8927f0f521de2022c35b021216048c28044826b07748f58c6710ad011693f810906b61604488945109f6011436b94610fd9011608487a90d120d6c2c0891128a21f548fb84f309f6015406f85a90be201243288615001601cc02280411cea00ac3f682250e76099456687f1137630ec09a426587e24c0a09ac293026a0f8c13f89dd071609949d6923113bd099698e89df04ca2872244cad519a90d6e347868d2a3e04220c9c1351562294c5348a3d1536329c4f941358fe2271445889bb18762b54267813514ae09b209aca1f13be284c50e835b142d042606f8581021218e433c85e9176e3dbc30f87750912363410580310ad2150c36586cd09b6211409a819301c23e02244c1092a7e037a242c85b14c50e8e2a1843f13ed0426084937a84934c5424441bf869a38da098c581126e1212084c131021206fca9c84e105664a2c1d1840d097e092401a44e1826206fc08495390566160430f8621023226ac01483a3097e09245a241bf809206fc5664443876a45020dfc1090262037c0df846708e2110c94585a72889110e06f847108ce01242c084e10c3d06fe08481bf251618fc221811b11d1110e08482b3037e4a2c1d184bf081a18fc024813101be56342c0803524662bb400584430fe2361c4e28541116218540de93ab23262faca6283031a6912fe1f6957a837f012409881090566160430f8621023206fc01483a3097e4c6c270d26d1b0d12fe6ab9050837f565c270410980922b34098810901be11d40df84be834b037c2eb85f10349092606f847521ce2bb20dfd28b01be11d42c08ac515921e040df8a0f202a313c51f41bf837e1c6461c87010db2432c1249548821301240848acc897f16043108b3702260d1a206c3ef02323ef2084c0df0b02042422584670d922b145648abd14524e3c51f4109897e18fc09880df00921604307840d1bfa0adc1f5819f106a4c543f6810910ae175c95180b31c360c0489781de881b183c06f84a50b264e345628ac915662af451489f5147e1e049d68c7517b62e5c86f89c3137627140ec85570aba2d1c61d88b12aaa10c422f892f126a1034444849300ae4272307c60f0092037c09885f10cc2361c2a585410f35198602481310f56361a307c0df097e18fc2f880330af61fc44e18b47271a27ec4e69554898728a48558a3e897f160409886210226187c59b80df00920d1ca3f8d8686b705f4187909082630124566835b026212fc9bd42ab93ea0aac55944bf8c264a2c15983a3157e49fa098c13126f50aae4df8a6a82630d6c309863f2516037c155847502620f6ca7d875b048a09243f486fe82630d6c94580df055611d4347868d0b0204c401a83ed0446072c97e86112516037c23a90e7112e30e425f8e9e82630d6c098847d87d61982098c35b05561a3c346803501be11d42c085f10b5e01bc308868f0d1201248738897248a3a7c38c84c31a2e04c21add37b055616041ad80df08ea565c159847c87274ab49c589c5116233521add37b0556160406f847512223c5c2f88f290c4a49fc34487d500920154347868d07da1f941ad82bb00822afc1c5839317c649ea1c9c39318a90d6e23a876304d6088c48885811e2e17c479483470c1e434c005813d25d6108c6f3871906b51f96024885701be11d41f6876304ee20ca132cce1142503269c589c5116226f45fa8ad50e32083c10a81a3001a09941628a1d13be0244064476383962032298cca71479127e1f8830085570aac0248acc85571a3c346803501be0aac41785810a62127c2338ed30fca1d8c31247e59a26002a24fc531055620bc24f8763a6f616fe159875a893f14c4344804901be0aac414868f1f1a5634138882f0d1a2444acb80551cb24dec1598763093d14c6155827701be20bc3bf85310fca119c2df47e5a6f61844309863f0b02072c3ad866129f61fa456a800b0fe611248a889c28a630aac13b882f0fca037c9f289a926f510ce298843293530aac13b80df105e20362c085a9122217c4794880c92e30fc496a88332786215a467c009006a16fe44b937a85571a3c346803505564dec02483ed0b7e20ca3eac43f1cd11f2e28685070d451e6e26984d5002e1c92206c40d157a4c0451442ab85564dea30ac72521f9183e0138471068d0aae93f83ed05560acc30791090702088c45a460f80921a242c080df03a20acc3ba83ed0d1e))) (q (ReplayFast.packedGroup 6 0x2fac364824b0fbd027602a809c849f032406f85810c3e188412784751a264f1a127c58101921884022824f0f4a1e8c948937a849f4dec06490630212244402a858101be3d4c0e880490139042608481bb958601120d2c017217504269bd8109019201142c081a528fe1e943d1841e834b037c084847100920114064818920c606ec320928b0b4e0d1c148824f053620e41da81a515990a46831804501be160414883ed006a48cc99a80b905762c9c29d4291a0c61a9c6eb80b8837703242ac8108834b50ec9c5419b8bae472a098c3a30c4d04269bd80c9008a04c42ad81088263012402280df0312160464281311eda4a2c31f86d90a76002a084c1bb01920124022818905560424320928b0ce60a6c0d282910f46066c01a42918092037c0228189019204249458673034a0aac0dd83470599069602280df0b02069414842cd86b24a2c0c48581006a15ac1ab82cd25f90d5e00c84d7092a002a166c56b0f2613042a7931b00150aae064804901be01140c485810be20a44155811907de0d1c313883507461f2426942918ada046c14886268557032402280df009206240dd85f105564a2c33986410b020b321a3c3ef10710b362f88197006a15ac26e84d3002e120c166923306ae015405c80f4859b2af45bb8a288557160430f8621023200d4148c56b052106ee0dd937a8537037c2eb8a00849f065c2f8824e85271f949c541bb808a0324555410985260326064810901be06ec23a89551675042608480c90d1a1a3c467422f802e08420ddc0c9008a037c117871103760ad4acb807525161b24077422f81921a2406f858103760ad4acb80752b1a184c029819f1cd506ee022868d0d1e032401a87a501be01242c081090c824a2c14b81bb10860f8c0c487dd219610a43bc8e7483771a3434780c9006a042400488970c52194406f80490b021de40dd413587e204d2084c68d01921a3c01a937b0012011406f811b224e0aec1f6838309fe15c428c8fed0ae5032606f93e50d1e1a34064803481df070c38040c981923e3434780df2b1a06540248651008a03bc314928b052e04240dd884307c60e9c21441bb85564de2084c3ed0b7d03be0648f8d0d1e037cac68195008a24440778843053a0f8c21582d5085103be064891101be56343448e5900924dec02a83ed0566027417d830105aa09cc1c040c983760322071c0f52176005c1ab40c98d1e1a3401a804501be1604071871121ce491437e8c390be24a2c48890d3038a0a6c064884307c61f4a064d28b12224dec022829b1e520154024868901be0fb4600838506b209cc0648acc81c701143d280490b020424320928b052e0624117884307c61f748658425085239d407780e30b5d08be08486411fae08bc9bd42a18676005c3c1424fa74a0d5c07a422f808a042494582970c22184c3d2868901be01242c083ed08fa088c3ad88971ca60e1413f87e90892432c0e6818909061f7c25d84bd25fa03e41818db3159904d6132835e82130114344865101be01242c085a9068e24442f8802500aa434c09b8109045e04d4421829d07c642ba09acacd0f4a064c1f881171d8a26344de411785365462084c5811222015406f85a90be201143d2804907da30044198843013b0e4c5664045808a19e406f8bb70bd202740218f80813b042402286790c7256c2022c10901be01242c0804508ea11c409a824f06b60ad403a89d9010a0b341cf82a10062045c2e58621013a014c2d080ab09de221400c42a1806a38d43d382a125150e7e084824f0cc10b36166877c849f04d406f804508e211d408480490b021a24346868f06b60ad403a80350f5225c412792111cd6014c30e811100563a24166c25504a63462127d28b0c221b247444135826a0d6c08480df0092160412792330bae1734055860f0069093e09a835b021201242c0824f059a37f479b87a70e821cbc01a42cd849e012402281350896037c23a810906b62764566808508e21604166877f0f4e00d40a581170b96188411885a109de0e7c00b879a859b093c09a835b101a04244ec80df009216042f8806f107220c442b83e50822105c01a80f509f249a2127c049026a183c084413582121a341ad868f006a037c022847508960124566824f057204d4a838abc849f011422580df08ea0424346868f006a52640248689049e2b343d482cd07c62af463b86cb0ea64a2c308948c8d971fc416689bd130e1604ad4844b226a068c51481b5141e0a6436581cd0ee51b2e238846713020844a3686ca849f012406f804508ea0424346835b0d1e00d43d48471089623cc908802b0c2618444e58225291a1fa43a990cb049e094c8e38acd0112027c47483e304fe073449b8c77159d24de3f989bd1376261c57e86e305da28da474c85715ae20cc3f983b5137a26ec4c38afd0dc60bac51b46cb899616b22e5d4ad293d0e7e55089bd130e2af49f886e686b701140ddd3e501bd011608480df00921604022835b251618fc0dd958d0d96002415a80750b5e175c2e58085073e1b2444288e90f4e0a82474c57b09461852442c075056a06f459494270fca216e3f88acc8fcb26ec57e89f5135a2952364d0cb2501172e2c094990b96486a0ddc04506b61b24084928b01be160436581bb010a0e7c3f292330bae3d5c2e647e590b60124084804506b6160406f86cb0ef2) (q (ReplayFast.packedGroup 6 0x2ac071cb8729a1037e3f889c3168e26cc4de898715062a1c52d8a89150a1d548b58ca50f022c4ca4b8cdb0f7645bc499828b2539013e3f889c512fe26ec61d89c3168e26cc4de898700924f4450a93a9009e16e42dd90d719522e1c53c848f0eaa1e045898cdb0f7645bc5a5828b160901be56686891522129402286510c0e01bc06f8aaf15322b045338a2518ba26f44e189bb138a2d1c57e8c3b102e25fc2dc85bb01c62942077c1091f8a2b9c10e80ee81c70fb487b80890d122a642478491008a2a2412c865101c628ec5a581090e661c1a071c2b701c61fb2084c491174a307c64d80971f8a2b9c0d081ab01df3b3c43f900f0d45037e9bd80df1589038e87386b10601037e3448a9d0fe226ec61d86510b7602242dc89c3168e0fb4347868d162612442478b4b0157215c21a8a3e80e70e2c7c7406f84b201bca5e8da30fe227144dd8c3b13862d1c4de8bf5174a261c0398a87155a2a5c5328ab7149e4a6479d831d071a027675e8b7c80e71fc44dd8afd13862d1c4d989bd130e02746c487f113862d1c4de8bf5174a261c4dd916b194a34cc88a80731492297495c831d1a8501ce0d78c3b0b764afca5b8f3b1d9e2c1c469809703b62c4a037c7f1138a25fc4dd8c3b15fa270c5a389bd17ea2e944c3825907da01bc5448aaf15322b045338a25157218dc79d8e8b0b762e1c18e9115169e0e6c044887d00e627c44448a0b2922326c51d406f8fe227144bf89bb1876270c5a389b3137a261c0378a1b1446287c8688927142e288450e916d0e0e3b547ca8af321ae12442dd828b229a45bc43e809510b101be1b087f1137a2e944c3881d00de2a1c5568ab71e763f5474588c280df1fc44dd8c3b15fa270c5a389b3137a261c04e806f152a16e42dd8b130922123c0448b4b039a35e451b406f8fe227144bf89c3168e26f44c38ca5222a32a422a806f15264a7c52e8d2112d6435c2ab887d126a124a037d16b035e1fc44de89870eaa32a488a8ca506c226ec61d899d174a16e42dd92b915663cec583887d012a23944a3859f04421e14037409d950629fc52d8a85063a1d54688916b21be1e040d788d080e706d484c8595226901be39a84330dc5013e53f8a891c9629ba024cb5f1505011606f8045009219e442095a08093011404e879d0092062408486412516386402788430239013e084928b008a02743ce953d00e616040278151001651c415a807500a605a441c404f82124a2c022809d0f3a54f407780730092037c2c0813502a2002c02785d701561732027c839076a057c1f99203009e17c403780e282a3027402480df008a062407781090f3a4a2c3208e19006a15ac27c8150826b0d7402241098b02027457880ef00e61dac01a40ef80e6012406f80450312027440f879d0b0200bca4c823f245a0424320928b1c32065c077953d247e089414b87e90dae18643ef800b10720ed40c9813500ea014c05b917d124904d61d58257026a07220c9c5d70b921734259955a826b04d42f8806f238e388c0449362826b2b3405b938b00a6271402a88b10911042606f8109008a16040398621013a45143ce9499005e4e7c40f85810b5a526c0c94109813a526401785810b5601ce024804503120274039810924fd047615187dc8213011442180df103e1e742c0829d07c604243f18641215e244426285ac80e749fc04e8045023a0274039804901be01140c4881f0f3a160409a810900fa3e342d684c50fc609bc41941358d1e160403980df03a206640248689013a01140c4881f0f3a20b409a847508ce002c15a8075167616b42628193033604441c5862500a61cec73592c71cfa3fe41408303159a1fd44e38871156629ac4fa8949141d064e70c802b052e39f209ac58129321a242d887910faa5142039c09d008a49fc039811da516184491f41099c3200ac14b87dc81df3864a514073808a03bc1d580df00e6119c3478689013a0124084811d0332064c5588a531536067c06f804508ce047402489f314d2207c3ce85811c3200ac73e9415001616b43f48055008204d429841938d1e037c022809d00e6119c08e819901de0eac0848193033f066c005419380921a2406f8045013a01cc233811d01de0eac23a844b103e1e742c08e19005639f41129415001616b412b87e900aa01040d18135226a121208ed2110015042640f82970056002c4798199033501ce022809d00e64a2c308923f24fd01ce347868d006a01cc07786890ca2012404e8581023a47ac0c985b080e71a3c3468035105a011407783ab0d12194406f809d103e1e740248581021204740398e1900560894a0a82570dae07242d88117032701540c9419b82223c82039c09d01de16042d8945100e653e208ecc2b01bd04262c087d1052e17f4015800b00e616c2077c0450e520272064c1cd06062f6a04ec1bb0212093c945863f01be027423385a7288a4dea04ec24f251619040848049008a062404e877701dd027604e80df02125634127928b0192012402281890b020a446b2811d0f4a1e8c01a83f3106a1f240cf819b2275067e26984d70b4600640de9426823b48b441c83f3006a067c3208581023a002a148c049013a037c084958d01920a6c1499378813b037c084958d049e18fc94580c9009201140c482b3221219cc20684bf053600d43d182b3221212fc01a856b013a) (ReplayFast.packedGroup 6 0x28fc535865b0cbe1cc40a840ef809e038c307937a81c7013c1f680e30f4a20e2071c04f29320fb403781ad0dbe096455980e3158252643f889bb1876270c5a389b30dbe013c1f68259170e180c3bf8f95186a065c07740e395921fc44dd8c3b13862d1c5c3878115ee34847ca87f1137630ec4e18b471366065c07185ba835b096455981c907f62b1456487f113862d1c3c08b13035a2af20e4c3ed25b506e632f901a8357197c2db80970e1606ac57541ad8fe2270c4d989bd174a261c8b58755195206743dd81e7046a0a3c42f88f11e76232c0dc41ab88aa139a0cfc7f1137630ec57e89c3168e292c0cf85b920422e1c53b419b85620be43e78300832f197c4338ae712663f846a5869d296a3b3a0a8c3110ff2270c4dd8b4715fa3e549294135a3ee4c32094c48f0922380208ec38f080208cc1b4404f8d1e1a34027803481bf1fc443589bd138626ec4e28d4b174a2d1c61d897f21921f2c2cc85bb0b72338478f86a50132124409488c101be3c8c74a40df812e1244247809915d61fc44e18b47137a2e94745811d0f161c1a027c04500021a2454e8651009e0114344813529320f3403780df15661ea482b83fb04b22b2452a87f1137a26ec4e28ba517ea30ec4bf85b90b76120c248848f0112303480281c91452283c79d83211d9a05443198eaf203e0d94a97415189a23a3206fc689153a01bc02794990d1201141e6813507c60fec3d482590ca22acc06f8843053a062470687dd0fc606b42a8830303361fca06fc3fb04b2030e5648a55147e1fc44de89c3137627140618ba5168e2bf461d897f094a16e42dd8b87091e2d2c04b8099032e3f14444855d03560afc06f87f1137630ec2dc848f13862d1c5c385bb023a05420d5ca3f14520c2c79d82e910fa0d8c0d584c2826b29ac3448a9d008a1a240279499079a1fc402286510d12013ca4c83cd043e08740378a550f6226f44e189bb138a271c09a8987174a237c61d897f10e2120c248848f0b7643dc1f881c91566435c044872d03964b54158941d141e0c0455e8327039a3a2c83e89a52135072e04482e504b228a40e58df71822361210fc85723d608763f889bb026a2bf454e8491091e29ac1fe8a5483970c0c97d8aa883931fc44dd8c3b006e3c7c0058c590377112c4b9419f946a124424792528327180400c91d4809f01140008acd0d122a74022804f07c6096432881930f4a210c14e818920ae38343ee87e30aa22a340d68303033e1fd20d6c42508564a8c5b78255027e0ec20cfc3fb033726ec4e28c3b12fe16ec2dc8197956628fc24886a30d52338404c86351181064e02783e30ca22b24077cac50fe2270c4dd8b47187616ec2dc937b01c7022458980ab039a35e2055c0ab147d037e31a8cf90b3101be0228a8c809f0114000937b159a1a2454e8045009e517c25281890f62194403780df0fe20fb41598a8d137a270c4dd89c5130e237c61d897f0b7216ec0448259158a29ac5598abd21ae124465480e3147e099417d8301141e0c0c19881cd20fa0e6c4fa40e38922025c04c8ae71f8a21fc3ae80e281bf037c873895a80df013ca2f868903121a3c0378ec50fea0c0c56a8a750542111a037c04f008a19443d88a8d137a2e944dd8c3b0b7227144bf8ab30b7602242418afd130e517c2528259158a28a45358c1f0922123c0cb8abd00de28fc04b8099169603ba037c68d03260fb487b82b700de0c04005827308d2188c1c4419799524454011887f12a22b9c2b18cca832701bc8734135937630ec2dc8a9c81bf1e941f6811b039634a413591090ae21f7c8658519224d01be004804502360aec35d8abe809f01140008acd0d122a74037804f0dbe0afc02282590ca2037c54387f115822ab453289c3137627144e388df168e30ec4bf88710b7616e463990d701121244247815114720ac41f890f71aca0bec180826521ce0c0c19881cd141200dc50c89ef249e462c0478f2b213d037e02786df00de0afc02282590d1e1a3432880df15122abc53387f1137a270c4dd89c5138e237c5a38c3b12fe21c45c385bb0b7231cc86b8089091e054451d82b107e20bec09a830104ca0c0c1988a51039a282c4f8817d077a087c8c59163050e328412041518fe227144bf89bb1876338404c809715ce227c498806918b21f2c23040df80de194406f87f1137630ec2dd808913862d1c15883f10602073458940df8ca2013c03780df102e28b41f6868f056643dc3f690e70396215c94d40df8fe226ec61d85b90b76270c5a380ab970e35b4589404f8d12011432887f1137a270c4e2898713662d1c4bf804f14fe2a4c54b8a99253e297454a934f06ce435c690896b1daa1d5422a85570f76124c14592ec809f011432886890fe227144bf89bb1876270c5a389bd174a01bc15f82590d1a013c06f85b90b76120c04480ab15822ab45328ab721ae2e1c745811d14720ac41f882fb25aa0cc439286010032304a09ac3ed0566215c93d411d891e026404b909f1f8a1d84071c1ad198502ae56487f1137630ec328806f0b7602242dc89c3168e02ac5c3848f16262d2c0e68a370562127a055c0450d121fc44dd8c3b0ca201bc15f80df0b7602242dc8483137a096402789c3168e261c652844b08aa02ac07182b107e20bec13283310e4a180400c84d881c7205c0718a2c81571a3c34683ed0112)))) (q (q (ReplayFast.packedGroup 6 0xde427a80c2809300f4001804500922f4c83493a10226046c1bd800b1c322c3a024c003009e161c06c803d0062011487d926f03261dfc3d180488327000c027858701b200f487d8dd71b0e20c4022800b29e613d49a186270ace09a206cc03d0006161c2a5849b1bae0f6c061c0d9009e01140058b3723fe08b4a768d50813b2c0c91b8dd6807b000c06c8035007a02bc5ca848307e61ba46eb403d809e000c01e80d9006a544c04e858b29f2490a04ec00301b200d404e83e51bae1dfc6b7409d8006013c2c380d9006a00f408481692a26312c5ca849d013601149c581650c4227d431384f30c9e05144e3887102ca05a492c8c4b076a161c9888a4081370294805403d807a4dea024cac9271a1fc44de89c3130e26cc024952b0f7101be2c3816902ca04c45ca403d8006036402780452ad6375c41a87ab1086026a001c045041a0f3410680030e5a011406c804f0c0e00f43d390691062312c03783e110ae3bb45d881510fce030c54e8a8d156629ac52a8abd013a28a20a8c4f90f4e01143b18af10c4e47fc0888e1924a9030e27c87a700621d4435a82c92162163ca14819e813b1fc44dd8c3b13862d1c4de8bf5174a261c4e2831d071a0272037ca9d0006083401e804f13420fec3d390691062104420a8843009e021406c87a720d20ed427c85290e5a01143038a8d147e50cc507806f157a1b5c4b387512162447c107406f956628fc56487f1137630ec0dc8afd13862d1c4d989bd174a261c4e389c514aa3a2c0e480c310ce2b9c4a581ab20420bc42478703048100f6022820d00060364027806f007a05441f081ad10721dfc54e8a8d010a2acc52a803515921fc44de89c3174a2fd45a3819725d2064a0cbcf650e0e1c1450781cd0906047476f419394523cec4d9814b0dae1b7c0c986290c6645147768daf13ea52241918065169a340c22582330722068c6f58282832728a45a38f9513661b7c6a58b251eb23a542af848d0955054602780d90006093c01eca9d0006083401e806f009e011454683fb244206b4027808515661fc44dd8c3b043e2bf44e18b47147e1b5c36f88390efe3e540c994331a82283c185815114521fac7dd83cb2621064e56487f113862d1c7ca8ab3137630ec10f89b3147e29541e48c35032e030a01ec045041a181c54e8a8d156600f4535406f841a000c02280d9009e01bc12b83e1035a20e43bf8a8d010a1fc44e18b47006a2af4382893f0e0e120c0e6811d1dbe3bb46d7819284af013c06c800300de093e97f81099072411c41a406f808a083440e86070212488454e8045009e000c303881d041a04240d6806f07f608343f889bd174a2acc52a89bb1876087c4e18b471366261c4e389c5009e000c3968607159228fc55e81b91d160724061886715ce252c0d59021091e37c4120ccf724761d847a786e483931e2c77241ad90863932084ca9d021229ac546803d94aa00f41888a3e807b1fd44de89bb138e2e944758afd187621c451f821f03720edc6d4900d05d607640eb8ae7012e22dc01e8ef88213042451a409d9e760274643419fa1664da208ed1451dea25ca084c7f113762bf453081c9033e0c44084410785d6025c43181ad1172041c08e420d8006013c10687a709f2361c87b89ed0d69083610683ef01b200d211cc0ff0c9d0836027800317e203644534003959a4dec001820d009e317c42183e110724c543538239039a1dfc6464239856e0f8483091a6841b4dec54e804500062a341ed804f15662b14106836b159106b6440887d10c206b404b8f9e84672df416283912081000e0018acc844301b49264003a6f6000c02280d9009e418c1f5883510ae1e8c04d4003a6f62a7451f822100de29ac0018ac8821307641744003958a08cc18887f5156626f45d2804f04720ed400185990c522cdca79400386221fd44de8ba5138e21c480689bb1876087c0dc89c3168e1e54573889f15fa494459880031f2a042403442398f4620e2119c0d9008a026e04d803484432a740228a8d158a2acc106c20d147d04263fa89bb1876087c0dc89bd174a271c43889c512fe2bf44e18b4717ea3cec07787330212075c1738f1082131c2c2db8108843f12448de421d83b20efc174420d8fe2270c4d98781137630ec5a38b871f2a2c4c57b89bd037207645a58ae70b76232c0cb875522d6267c11c41cb8f761ee4807914c81d30ac405180e8835b222442c80970a690366022800101b22b32071c009035903660e5820d0f52038c54e8dd71a121fc402780d9039608340718a9d13762bf44de89870f52375c0428c4b04de09e41da8587047e48b40198a3f157a29ac492831105d602245ca85cd093a130425d821119064b1a106c04f0c1e072e06c937a8393292c51a83b714c1036607183ed01b21e946eb8a9c81b30fb4071802f0066013c54e8dd7106a473413b88570f5e2b24559804f07da01140719499153a20d442b8dd704e200cc01791cd0efe161c3538a8d03920364562415982b252ea06cc7f113862d1c2c386a71a424dcc2418ddb172a172405880dd069a0364106842303460e2c26141c98fe2270c5a3938d0e0a120c9378c8e835b125c93740e381c62b3201ec03d0239054618a830b062e283c5148ab513e903be810870305d9038e02780e30b6a096440e80ef0f621e9411f922d26f61cb410e8ab314aa) (q (ReplayFast.packedGroup 6 0xaa10bcacd151a2a745598aa70fe218ac329821684e309c400185e50bee17ec044885b137630ec54e8ab304f741c45534277a49a1c6477942718bca17dc2fd808904d32acc56687f1137630ec8e242578c562a9a127c249042a108c17b81e2849300cc0178299042a2ffc2114241869a005c71184db09b2062c28d823996de410c015422d83c600cc017822c84672b348108a9c845b128c10fc0090171085e4de89bb138a2e9461d897f0b2e420c351844b18d1083623a92891c7d06b62d985ad08de4a1a0d5c07d069617cc94280fa833f0c340e98b5b1a01066e4ac8ba5128625e425889170d55065e000925c83271fac33f936c82b320a4415816e823b000c3a88e6f249600cc01792a6822350c42e741078f4e1272055c0ab14222b1c80a40ab85ea204c92b4085829e0534175406f80064d4a022c1751852325a001c04500022b3403780030cf202ac8f2806f020e000c33c8085159248840d64085800619e403780ab2a42021408381110d3620743038ac91716295454e8a6b147e24943ce8311106e1fd462589c31376128c5a38afd187632c465790e513ea02640ec8b871c5a19bca2b410780de02ac0018679020e29ac91088348223000c33c85871c2a044401a816902ca0472083d52107f6000c33c869b008a20743038b8b147e041c0ac85871c2a04440448fdb023b2fcc5ca86270bba3242055c00310822b2403780ab023904c62b48df48157000c09884f9032602ac35e94d88327064c001884514d600cc09880310cf21e9c83483f519a213e44208303063a0ca451489f525d2273c3f3920124d2187c03686c30d7a03d20c9c045000621140198131006219e483483f514d61fc44e38871137630ec4e18b47137a2fd45d28a9d010a295454683b5201a064c51492e90006011454686790262334427c87a70a5200c44208abd139e1f9c900861f006e18a49d786c1176a08c49a2845d08aa120c84f902102ae16e20c9c38d18de0b047518cc513ea068c50782810676085c1078017039a301c53d413189f21e9c001867921ee552c313953d27bd04760378131000619e40a880350fe2270c5a3800326161dfc0228a8d0cf21c1c5cd81cd09064bcc08e800a82a31ea49164131800621040378ac9147e000c4228a6b0c0e011400188452a4204c40a8808902b30c446558a5482a3000c33c8bf3172a177435e9145093904c634d881d020f28fc54e8a6b151a29543f883b7062226f44e189bb138e2e9447589b3168e2bf461d8871201a439417581d903ae026404b8fc50b7219bc783852d1f2a041c28785111769035e6a084010f6a3e52061ccfb05bd01be0378acc817b0fac41a40ab800619e48fe92ee80df02ac0018679017a030c2c38e15106201bc01a8b670a8e50f45818b950c4e17841f58fa281874dec05580bd1c42000c33c82fd01ad02f605580030cf2210442280d70186092401a937b000619e4124811b017a0fac83185470a9654b4a6c40d7958a476c5648ac50f0201143f889c3168e1c1c0e68a6b136626ec61d8afd137a2e9454e8a8d1736123c9ca80030cf21a6c3038131147e0fac83182b7234e1a9c3d59315060215040cd80b314520cec2fb80d7141e14cc3668f650eae2c2a098c707091e12443ca812924a20f044494111a82e3852055d37b0156000c33c83ed106902ae0558acc8187161c00186790c4204c435e85c881574dec06180ab000619e4916827b04ee1dfc4208fad234e0e2c181800320ca161c33c8045151a2b1456489f50fe626f45cd8987090617242ee8a7b19022af454f8b4d1451030e061937a81b31c145cc8ada8187000c42088450cf200bc05583ed0d4e02f605e8483158a28fc5358ac9149a2b6a05ec587000619e45ca80bd0b9102ae9bd80030cf202ac916827b04ee1dfc1f88845108200bc15b86a71f5a469c180838903360e2c181808901fa4c145668045151a2a745358ac91452283c3fa89c31376271c5cd8b47187621c48258491091e1c1c2dd93871d6502ae566937b153a28fc001867907da1a9c303869b1082211402280d90efe2a3405590e704b2207453587f1173643dc4e189bb092235345a38afd187628a43838c9b0cde04a2055ca3f0fe226f44dd8c3b15fa270c5a38987158a29ac5648abd099a1c146408b87062232a405580c281b3000c1f686791071030e2b08fb51299027618592c1137a26ec4c38ba517ea30ec9478f3b1d16087c0dc888a800701140008002809f2954a2a82ac8007000c56640499122340201ec11913ed000e024804f000600f45818dd7013a161c6fe815126f50276027803d000601245818587008a02740618bd315e21b5c3b18111047102760278003007a01245818831013a210c6eb8587008a030c27c8af123fe208c92a40c3a6f60126022803d0006161c027804907d6418c41a87a30a8e152c2a088570c3e189c5ca85c90c52044c053864f0c0a14840618a9f008a23ba061d0630efe0adc30a8c8d039a319a024c03d009e012406187a71762361a061c03d0006030c1ed8dd70f462b2402480d90006161c01e8031009e030c1ed86a724de375c3d180450a8e187c3148a8d21ce35343f88b950112189c07e8a29138e412c4dd8afd13862d1c3bf8529156628fc53d95550e0e21440ac886a8187000c0278049007a030c6eb88350f46215a061c587009e) (ReplayFast.packedGroup 6 0x15fc2d792fd008200245b694d30b9d09262f9858511cd09063af915a847324f461d90848467121c2458ae8845b21245f741798c5e05e210bc7b90e0a155c2af84310925079e37287bb22de08d40f388cc842b2a9c559862b1519084e33e92c88267447c5f040e582d6028204fc7e90fd61122036c06d00aa0d3404f81330bf617dc2f885e5002e09dc6fd8171042603940d18abd159a2a3455982170fe2000c4e2913526ba25fc2ca86a48427007c5598acd0fe227144bf81bd951a2a74553862b1899039604f834d1bf60b8c20d907680db027c00b834d01ca05c4078806d026617c42fd85e50bee084c2418215037a2a345668ab30fe226f44e189bb174a2d1c5ce8c3b0b322b2434f8ad11a1647143368c04837b090438f81bc842b04cc2f885f70bf6000c12b421381ca04cc2f285f10bee17ec5468acd153a2acc3f889bd13762e9461d85990d3e16e2072c1330bca17c42fb85fb01ca120c1198003026b2b3454e87f1137630ec9ae85b881cb04cc12480e500da090411c8135006617942f885f70bf6027c00b8215045a084c83b8c0d05b206f44278cb48493090411c8135006604cc2f285f10bee17ec04f834d002e37ec10a822d04262f0c158840b05b9090604f834d00ee062c6fd4239813e005c1a6818501e200bc09985e50be217dc2fd8215045a41dc10982d907be13aa116c21505020a941198003151a2b343f889c318b226cc22584d71592154468587bc84270d3400b8c5a826b04cc2f285f10bee17ec1a68017042601b401a827704720a6409a8215803e08ca09ac035014208545ff91cd04e604d42b887df0a46135a09ac233026a1a9c9bd8b490e99084e09985fb042608b400f8035013e005c1a680f10532092416c9076845b04cc2f285f10bee17ec11941bd869a005c56981bd0055084e00b834d026617942f885f70bf6039413b8239046617dc2f280a10be217ec00b801f037a04d400590f708ca187c28e84d6837b005c2b8824109ad04ce04f834d002e03dc61f827b037e015403d806d02e208b41348271037a084c0018133003e09e2109c21304f3445c26c8c130a362b4c01541bd813e005c1a680f700da08b40df826904e205c403d805504f630fc0058441087e09e40de82138e4208ca0dec09f037e005c1a680f700da30fc13d807b045a09a40c282710016110421f827921da00d48028299222e084c10a81bd05b20b445ff91cd04e600ac1bf851f0e9a4dea13cc0030266007c30f91f9222d09c6acc85d084d308b404f92c9002e0d3404f80f700f6015413d8c3f04d2000c099801f04e20a7c0158565051e1372138c09f002e30fc1a680f700f6000c099801f00da09ec83b800b038206f487b8495136e4c6401542698066027c0df834d002e09a43908b111016108462d4269813e06fc0b88017069a03dc03d8055187e08ce559826904661fc2134ca8b154a2a6c949824f0ca621a2116c09f002e0d3407b807b00aa30fc1168e830e42007c12bcab310b608ce4de8ba504d108b604f81bf030a005c1a680f700da30fc0509599002e027c0df8185187e08b400b834d013e48e407b422d814216242e740a18d2a000c34c409f84660a4404f80a5014208b4390801f04e209ec08f80a7002e0a5c149829b04f246bc015800b08ca13c424b825708910a6e01a83f909320e741598387044e00ac00584651c650a4e0508292852f0f8c01a8499050e0a4e2c4800a852308cc1168721003e49741ed937a850f1a442e4427b869a01dc0c58e2284af027c2c48497014a029c1168721003e09c400b87e9087a038c26a853f006a2ffc1f191af0d2e15bc98b4233845a1c8404f871901421c7c13880170466002c24b858909aa154412b851308921b6c2a98acc84af09c41a682571c46062c11c4257869a01dc06782868467027c050834d0466033c0c5823904831194005423384e20d347118077050e1194a3a409f845a1c841a6825701460ac4148827b00aa01dc067809f048208cc147c44b266109062b4856f006a0f741434233802e09c41168721011208cc26a409f84f6033c03b805504ae0ac4148809f045a1c8400f827101120d3400b828f04820f842a8800b20aa0a1c232849509a909ee12b82b1052208b4390801f04e202241a6827b1c450a46138807b251216bc594852103a1095e138825722fa01ec94481850b5e074405c8521056a2ca212bc22d0e42007c1388089069a005c12b911d04f705c40c88ab304f629fc5458ce5150109ee559827b154a2a6c949865319d241c213dca9d0fe226ec61d827a851f2b3454e86671bdd007e001801e84af08b4390827101120d3400b81851c4601dc12b8233890608ca134c24f1519095e0b4828700aa1c84044947508ca13542a8856f0a3a144ca668241956609043f889bd13762e9461d824f14fe41c4540424f84ae1662120ca8b154a2a6c8388d2b19ad08b6138834d045a06147118077014a028c00b8031222e058c0b49475049e084c26c82d1037a0b6489d843f0056147c1c1945926f508b61388089069a005c1478e23048206445f3822d006a126474184950a96002c04f81e3042a1084209883704d108b61388241069a005c14c821503ba28ac116428f84e20d3400b806d00ee033ca3a824f09b2125424b803501720a641d0424fa8ea11945b7802b053e093a143cb6f1cee))) (q (q (ReplayFast.packedGroup 6 0x45d229ad275004e050490a453183222134216451b98be405c28d452f832217dc36a452d9aca054456f90dc8a371a0c01a4511a3ce47ac6cb80348a1f177c9b5439b87363f4a27fc3a1182617242e8803124e513d65258a4313c627f45228e4f05ed139e0b680a089cb1c5c66344d1a07e0c02038c2b500e20b82223c683088d133e41a8833262a13362a680a089971c3c9a444c393d2296c541817d0da62154491800312fe2a0410a8c4c898312f4038810f05ba34a40a48345281512f61a592ba89771b5c3b38ea489731c5ca298e410dfa132c00d44b3884e10b413782a88913068c62244478d0a00d221ecb1f157d10a62f7899085771b5c6198eb705761b721fbc809100e1c6c42a43b18bea21521d1c789104a1ee21b4c031076107c62f18adf0b99059642e845310fd010e0b282b3006608a455f838107ce09f47d1804305c20b741b487ed03e2071c22386db0bb200a4744800109f90da63f385890b0e1d2c3a8851909f907c601982b30fda173c0e384470db607c401484fd1d11010e1598abf0086566c7cc416585660da416d82dd22720e041c38165087a00d21b4c36905660ccc244913905c22b7c3f686db001651d4021838307ee00d40b683a308510fde01883f70d22479c3ff85cc89130e041c3848902ca3e8c01a86910f4e479c3ff85cd0ba21f9c2a18750887b010c09b8f99023e15fc2ec8687268e499a1b4c2b31c860e741a2913905ba0e0421e838707aa0f5c01a8043026e3e647d1811f0afe17641b485ce89630cd4601449f87ce411224dc5f3069601ec07b44958be60d4440441e79faa1d840f3449385764552245cd07003512261c3838102ca0fda1c9c55f0725121e320800081670ccc0e080d30562422c60d80b30b823592069c2b10666422c017816903be4582020c2b1278a422c069804128ea44fc873848588de1bf223ec58d177111762c1800a88b30574366444784a6071a21fc2530ef910f61ec8380886b0f6401a4433804e00941d48077264a1df2214c16d1b2509ce1a08e7b16de09ca210c5130e9104360868624883f06442fb81be883720fc5c9441790124acc741422f845e133a121c243055110561988eb0882717a478b41d1a5160742206c003081a1d2c3a4924b00524902206c0030eda1dbc9208b428817000c13a93890ea21db492043fd93ea2bac04683c105d50fd638b8b6487bb1c647b643cda02e20f48f183cb806a1a0c8f243c9a46e20cc2a68834877b048c0cc8148876300cc1fb43a38b9a178c89e43a19d06304a1cfc62b1d510e6e3799578872705f435541278f16049a1c8c62b1d950a3e3f5828e871f1994246845886ff360c38643798ca633aa1b5c5ef04590d9e482891f08090a3e1ed8382824f27144bf86a30d4a26f4476852f15ce157445b890d024e1394306424d8bba1742058cc97017e1d94203407f849a201a03ac19700ea01fc1a4828f272101fe03f8ab3054229ac51f8ad1078628a49c0902b10aa02c448288a501124d4c387857f2386264413840b1945227d451f83c3123e38f4408880f07162a9c5628367016101fe03f83531fea0936404871d10a901fe5358ab315a227d4150817d270201fc0e6925d26a615fc55e8a3f145229ac18283c306ce02c41c585732506100c48f898911f2241416188a500aa02242d793330b9e09c4ad484b90056093410843679b7e1a2c5f840b18afe0d9c1b48035045244cc97e83c5016209c21b4c549093230f203fca6b147e28a455982a1270215fc4fa8ad1078619744838905168e247c6028e3d1022203c564838b154e2b1438e807f06ce125c0059133104208a46df83f686cf17242e7868b0d0e3e8c01a8c6b157d01d655982a10bb227d451f8a6b15a2283c0e9807514520d54547837d1012241c38d870f11be29ec55e800f03d501d651f8a0f03a62acc15085d90afe29ac4fa817d061e2b441e1935326de0ba415989051866397448f800b08060e2c03a42a185422a721b2c83110661a0c83343638ca219fca2b435f856249e2153cdad054e4b7a0afc34b0562348c758815f0ee10d760e086f7003213721adc33d1c810d5e42585f5291d0d1e86581470db6148421c940f00550bf62c1846f0b62432c37f42398472399217cc83f23c6479c87542f7851a157c007817d0d5625ec4be88dd128226cc67784af0e063d2217aca6d27dd0bc62bf85f3035604bc98791190a42192a166c5eb1f010a9e2bb8029054d01d615980750b0a0b342d785ad21521484168c0250c950b3653e8d18855b2b4432b8aa6854327d453582a1147d0aae2a280e48543429c568429f93ea283c5598a6b147e2a9c53d8a9d02fa40b400780911f110a6e2cd829794f6116c55e4293908e177c4014291a3820332147c71d174507760ee8c6684f73ef48f7838284f34424238930e80ff17642bf807f0b5a16bc290847b001210dc74380b102d6172203fc5d90afe09e432892b116da010497e807f086e009c23d42799e521764404834f04f223f44bf827a84f31764404834f14d617644048303069e01541478ad114523ca400d8ab313ea28fc0be83c3058a10140d1828104220734800890912fe09e2147c92312fe3ca413dca6b04f317642bf8ab313ea05f4352925d26a618a47d88f4084ef09a49324273a90600aa138c5d90afe3e445b64269806205ac60c92b084af) (ReplayFast.packedGroup 6 0x10b43b3804f05f209b69248a3f14d606c65078a55156627d416383b727d1057651f8a6b141e492438a821509ea3144484897f072504ce72789e513fe0c4c517404f809e20fc9ba8f091795013e564804f14d502ce54e8ab30ca62a9a038c42d02363f4c3b687670ea61b5c0d887ed016604cc00c8071221204f4170853b05de1c5456f8481097a191c10a88310982002c21d84411f8e135c3ff855105ba01545598a9d04da05743298a071502297c7f58d7a84db2acc351897b04da255c2cc8a8884db25ec4be895712c626cc2cc826d1af6280a25ec76d2212263c38a86d70fda046c7e98adf0902028432385490a7e1304a0084d685df01c4216876d22120b8429d813d026602cc36b87ed0362046c3b7876705de34a441c864915be120432882dd042a0c0c25e852d15322a4c4f58a0505ee2972296cac910e62aca25eca7314e2279c52c8ceb14610bbe177876d0ece10b4038813d0afa442417086d70fda046c7e983ef07da20b401a84810c8e13040058441088a153a177c42d00e21db488482e10a7604cc05986d70fda06c441983b515be0b5a170c7a90f4e1ce401a83ef070104f641e835d07de0fb41e54071826602cc36b81b1085a3f4c3b6876700e21c54379958310021ff4a148303068a167424d813f027a0b82038c13301661b5c0d8811b097a0c0c1a2807105de14b43f6459d8dae1fb408d852d95be0a7a177c071097a04cc05986d7085a06c428782ef06bb20f441a88330f52111a177c345076a0b5e5fd82ee80e310b403885f526d501c625e83450dae06c40998019016610b43f6811b1fa61db43b3852d05ae48dc1ae85e300e21bdc8b984d686bb006488b835d09ba46c422582150b1e2a342ce805501a60b822c7c95315fa0b1a16bc7670eda10b405984bd068a14b436b81b1026600643f6811b1fa6181416b87ff1d06163a16bc34510061f8441985e30c8e13340b3816100e20b4c16b814880e31bf4234800b01a601c2302c6d7036204cc00c842d0fda20d496b858f8ffe2b7c88b44bd8dae06c40998019016610b43f6876d0ece441c4048b65100a1bdc56f883d090217fc29684d70882128c73484bc8a5b15ec29f84bda46e4b5a240cb3b2b3504ce05986d703621dbc7e9876d0ece206c98b84bd01a70e2c49540b38dae10b43f681b10ede1db41999583220e034c845804d0166002c40d844509020fc4099852c890308ac01a87a70ea110b608d925c873317642bf8ec30de238fa184c349038212e42fc8e40859710b4303842684772b445598d0b153a544453d419d8756052208dc04500a7000c9c04045808a014c00040458236011433d86771fa6044c3b793af006a0b2c27d8b1f04521db421e92a3267e127c30d86752a9e19445148acd15b2506c9118a9c80a73f4c089876f00a50116aa7876702363f4c089876f0eda1b5c5648ab3159a011454680538b024a2c31284fb2a3501160018ad114521944092819d00a628fc18587f5137a26ec4e289c717ea2e7457e897f10e21e3c18486290c6608ec1e1839524c21e34767804515cd08ee1b0812514d6120411d8398890328a451f830b1a720b1402a860486131a9435180850aae3a041ca823b06122302029c1130ca2014a0cec6510226067451f8053a5d60adc2408a6b21ee2f4c47a831d153a18a40a28cdf176a21ac044844b14f6014c576419d80062b44092830b033a2d343fa8a6b13ea26f44dd89c517ea2e7457e897f05861e3c02a86050c521a9435180850aae2302240c113056e127c01a898f07d2051c1c4873f021a449c87a419d863a1fd44e3887113762bf45ce89bd17ea0f0c8da878f21b61e34201904f033a05d4775411b9fa6044c23e8b1f0ede4fdc08d800b219605142c7848082374fdc87b84f90c4e04ec08d802b09d2002a307c343000d084e2ee821282bb16d434d865302ba4d6a1e7c3cf1c26209a303c26f25a118160c5910082bf029c19f801d2372057c9bb449b8d9e1b54341857885e301e432085ac82bb000c55140b980f60d2c2f9801d0356349c24d815d0c0a0bc405c902f056a11dc7e890b505bd0bc62bf82f11a19181624d834b0be6349c0ae8249261e02e2301cf6313a2430c3a444a98c96145c29287492ac212a22e5c3071d8109e615982791fa1170618c8ead11ee41f22dfc3db084d0bc61a585e722320bc43618d2687530ea421145ab80f63f9a2d3c6390bd619d45ea8ba31e8116862ec8ec30b3f20241a7885485430a8455945598ab22784509831b145d16562c385e7014a42022c5c06f0aed16163548d2b19c115de40a8ac4860b0a340e98305036a2d740f4877f11b220cc57e83b5165915b64d889b3120a382c4ac897d0b321aac02a9032863f0c7c4f2875913bd0c7e2b6831f063627fa2b6ca17064a27e22b3c691244915964fa8c7b15190e4e5648a6b13ea2acc1c98a7a819b2b2453589f514522acc5468c1d14f6019406644ab975e2382254c5c90b9e05ac73186970a8a1d221e2c5890012341c2f18497067a17242e7816b078903360be855f07262ff44bd897d115a12ac25480cc8ab701549264559917a3fdc50b448b8e2e2f545c2834909150f7e01a80a307be452a2a9c065175507ae4838b4711be240c4c381d3195a06d40f584a90dcd152e01a80a10f4a2d8a054c0a9001515061a482dc80cf000c033453b907e)) (q (ReplayFast.packedGroup 6 0x5c7cb80f3089653d2027c669203500de08d925d0ece046c02780370106037406987170eda4dac41e83cd06ba04f42fa85f914660ed491b857918fd034e10a80d315922a345598a2901f629ac05993e71d31037604180370e2e013c08d8fd3024a1d9c5ea80dd042a2b245148aa7151a2acc4fa8fc312ba2e94459887112f2497417c8a6b023a0e4c18d90751fca1aac2f18b1102ae19542ae8a3f229a02c206ec0370e2e046c287925c810700dc38b804f0dae020c94480dd17aa176412b835b08de09c48d88fef0221037601b9197006e1c5c08d80dd0bd64dac92e40dd806e1c5c08d80dd0266106c92e4133806e020c08d876715922acc54e8aa70ca605f44bd896328ad037601b808302361d9c0998ac915662a74553865301ba258c4bd817d94f60576329855f023a1aa2099c11b006e034e1a783f524b9020e38b9289085101c60c78f7e806f046c01b925c809b1a845684037809e1d9c0268083006e01c49ac880280e300dc041804d009e1dbc3b386d70e2a509441f91e31aea4f3417c82a90ca205f42048133106500de041804d023601c4069804f0ece1d4c01b815d05f21c5410a8199159200745148a8d147e283c5598a7b14d60c1c0d64199842a0c7c5648a0f156629ec53582f713e9057601b80d300e2046c3b38715033900de041804d01a601c4027811b0ece1d4c36b880910060c0c41f8ac902ba1fb40cc81e10dfa112c234821f0b2200dc535822b042a28a45468aa7147e283c5598a9d034e165c4a9895915fa30ec4d98c9b210640247e2422b842a2a345358a3f141e074c1468597095607a210fcadf0fd907863b781c483331b5c0ae87ed009e034c0cc41ad83a60a342af856d196d066623c843b1d6d05763b3804f009a020c564811b00e2034c36b87eb163e3adc21b846903c20664066ce850b91020e026811b00e2034c02787670dae020c0d685e715be1fb417c815d0ff607841368b1f019a31ac97a40cd8dae0be418f87670236085459e877f0199078636b87a908f23adc15e84392079057608d807101a61d9c02781ad0bce0be402683550ede0abc8f3880502ba07846ca83ed0f5206c6114827e835b020c069807102361d9c0cecac90333085407dcaa715662a746a48a7a810701340698071009e046c3b7876d0ece1b5c38a85fb0bc6020c41f91e3055203ec9e6817d071606642258eb683330854546859712ba23fc51482cf147d05f68f18edb27d503ee41f8fe30a764a8c76d84cc8107034c2f185fb0e2a013408d8071042a013c7e987670dae0d5454e8ac9100a020c75b844b098a12d4234800b163e043c07d83830716130c2cb8ba5156625e408e81bc81f70ed4415882d16a6153c39f83870716130c2cb943912a5020e10a858f14d606c4676404d823601c40698647009e3f4c36b80fb010646fc38a841b1d6e11a400582b90fda4354028804d21161ffc8f581df06024bcc1f581990339020e07d811b00e2034c323804f1fa61b5c0be85110bce2b7c41f87ff1ac646e41d5808282fb03ec17280d300e2046c3b38a9d15922acc2ff8215035a2a9a07dc2e5023601c406982150ece03ec0be8ac9154e2acc54e81ad9a9221ea0bec07101f61d9c08d8019153a06b407d817d0e2a01c4027876f0ece1b5c75b84ef00661e9c738822b10721d4420691f709b505f638a80fb00e2013c3b386d707d63adc277841725ad03ee56f80fa823b2acc535817d13e903ee288821f023601c40698647009e3f4c36b8d630fda0eac15c800b01f63adc38a87fd02be020e04183bd005e0fcc057914a81f71bc421b880905e6173a069cfd30dae034c07d91b10afe176412440fba51209d406980fb00e2013c3b786d71ac61fb415c800b08de3adc3fd811d0f4e1cdc2508e9e823b047441984f7245d09d60698fd30dae4a243f682499c7e0ae436e421f907e2e3a0d6cac9154e283c5598a7b047227d207dd1bf0e2a17bc23a80191f8e10a2069c04f0dae034c38a84751d6d034e7e986d701a646c42bf85d91c7e09c4237943081a71d9c7e9804f01a620fc0ac85f300f200740d680fb0ffa509494482ba835b3f4c069883f02b217cc03c81410359064e59f80b482b32fec53541338efe28fc5078a9d14f612340e9837e81a73f4c1cc87e101a603b651f8a0f153a27d43bd8a7a81bb52942dd8c730122279a069cfd30be6200c3788e3f04921172038c83d06ba01c48f583f3079501c609e835d079a20f408d8fd30eda1d9c36b83c900e206342fc8ef1003a14d424d867f088e1a14417814504ea1d44079821f09f901c6027835d076a0f3441e902b0bbe034a027c6d7085a01c4158804f06120f34264835d03260ed4069936b0e2a0b5a069c5f505ad013e03882b3056210b43b78fd30dae013c1a48b85038212e472093e709ca1c5c24580ed01ba039c17191970dfa04e49ed811d00fb1ea43d381590069013e03882b500160ac43f5842d02361dbc7e98767009e01f423785af0b6217cc2f785d9219605040698133053d034e1a2883f0965013e03882b5056210b408d8fd30ece013c1a59423003a0b841778b6505620acc00e80770c8e034c1cd817115660b1c4bb81bc8737052499a80f081a70ac415980d285df0b841a58fd300ee0e6c09f92b701e21fec81b42e186963f4c03b85e7188603ec09f839a809f046c03882b30562) (ReplayFast.packedGroup 6 0x13e3b38037159a00141fd85b51592046c5538fd3024a1db43a98a8d009e2acc3f88215137a270c4e28ba513662d1c4bf925d020a0ed40758df10ca21a940a780f881d7352c1fd87b90f76155c12e81270d4a053c4608e8101d60a2450741278f7609743dc85570cb2223449c8216820b1d9c5648acd0fe227144bf89bb15fa270c4d989bd174a2a34559811b042a2a9c7e981250eda1d4c082817103161a944fa86510cb203ac50781270f760a24141410582362a9c5668ab30ece3f4c0828c71145204ce08d8aa70dae2b7c40c8d4d14a9049e3bf8acd1be24dc4a198a3e820b166402a83fb159204943a989f5020a29ec67f855f197214e432c945d0d5504162f28ec9147e04145148851011250cc0df8a0e820b10cca198a0e809f001408d804f01e7211492e40f186820ea2075cc710b3228a402a9418811f18c42838d4a809f49747d291e72441001604a8a9d006e2b3400289f502362a9c3b38ac91fa61d4c42d89bd138626ec5d289b315fa20445688c3b0cca013c51f831719c2024481186510cd216f453d808f14d6211407980eb01e103ce3bf8443106d03c60c789c3136626f45d287530f722f642a88a0f0da218a48658145264a1f32047c9f50122049407582ed151a1c0c0e5404f8ece2b2408d8aa7006e2a747e9885b10222b444e189b3137a2e9404a81250ea6199404785bb1a7e19443348a7b0e5629ac075804f151903ae32292890825023e08d8aa7011e03cc92e408f806e2b343f88a9d000a27d4045808f0112046c5538665012a1a6c3b38ac91fa604943a989bd138623b44d98b4710222b4407887b90f76041461a87050b6e03aa082c259050a111c3958a6a81d72b9c43388b712a203aa078c6650d361dfc3c58df106ca2b9c4338651088e0d8c42286b30d6e22dc4a88c730b7229ac24180eb1af6283c38c826509a60ae4a0040eb8ac2140c284860d1032041204aca9d006e2b3400289f502362a9c3b38ac91fa604943a98ab30166025442b8a6b023a0ca465e89bf138626ec4e3862d136630ec438925d0cca41c4047914d1a3a1eea04ac11b01662acc3b38037153a00144fa8aa70dae216c4de89bb174a30ec92e908320e2515c6708483011228fc60683e101a628a47e18a8d012a416c15b91d8812b11d41f0833525121c6484a82fb0dfa0ae400581f501d61122002ca9d0ece2b2401b8acd02362a9c7e98005156602cc04a80f107f6062c09987f1153a26ec61d90830cca41c4a2b848f01122d2c093413395662a3410a80de824f27144bf89c311be01e42f88475034a42ec07a85b3141e0034181862917b207b43db86a281e3025401b8acd000a046c0598ab30ece2a9c54e8ac91fa604943a9872d14d60c443fc89bb15fa30ec40890830cca41c4a2b81b9091e494c07885f1041903c65598aa7137630ec841848f0cca270c4d989bd174a2a3410a81270395025601b8acd000a046c0598ab30ece02ec5538a9d15921b7c51f809514d603c454687f1042a26f44dd89c51a9621ac5d28c3b12fe1f2c8648461049e41c478f8f8b114624ba078c005006e1d9c04a88570ea63f4c08d80b324ba2a9c03c80f10efe20cc079c3eb23b103c65358ac9159a03c49268a290fe20c744dd8b9718762bcc2a89457090617c423a871909a503c65358a0f0a660c9c1304095806e2b34002876702363f4c092818b012a497403c818b07c2034c07892d7006a028c6d7816f0fd63bb409d919881e3034c36b80f10a92151474f8eed250e1fb2078c337014203941ef92f11b5e03c40fa81fd090a3bb2069c033005e02840a84095866e0fec0598ab301762a745538a8d0fe208544de89bb138a26145d28c3b12fe093c92e866520e206f402a83e1011205344608dfb04b2452a002ca9d02362a9c01b8acd0ece1dbc7e9876d0ea6001404a80d30bda17dc0798a3f10222b44077c84501dd03ce54687f1153a29ec4de89c313762e945a38c3b071e515c22686090b2d034e04483fb031a2b24069841f141e03cc07a8303066e1fdc51f89bb0132074c5ec8afd05d203e640c8c3681e7022420f8a0f159201dc51483210fee270c4d9814510222b44422852f0aa215a43df9221050242ba069c18d01a64b140a28071108a4a32069ca7b091a283c00e80f906060cdc3fb91a5147d025654e8acd01a617dc04a40efa3d6146a069cfd3031a2a74566811b154e034c07787f1137630ec40885bb15a2194442292270d9e15a48659221084d03be1818337069a1fdc51f8a0f1376074c80c40d3953a2b3404ad57314f500160c681250ea6001403c92890c850016535869b01762a7456486df151a1fc44de89c31376271c5d289b3187621c4332881115a2001451f80d30b7631cca2b85b9011217dc2478133141e14cc6bd878b201e1584077894f02aa053404a80f28267005c57140fb8c62352c282860c81e724c444f887f08c20a2c62c8405063a01a2077c5bb15ce36144988f1f18b21664318846081a728fc3328ba50ca219a4027c1cb0efe418c8ec4005953a1fc44dd8c3b0cca271c4388afd13862d1c4d989bd174a2a3434d80bb0622013c0e5878b111a222443c88bb0302034c0778c3b0cca025c2db87c3000a1c2c17386090806101411b8efe81a70c443f889bb1876270c46f8a8d01762a742dd8c7328ae16e404480130bee120c0948cef141e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c3a7854709f90b1ea258380857b211c84742b98fc20ae439e885485731f844b68855068a0d3c00c814c856b0e2c75542afa472506a154c091061e3ed443e42a3867e048a0fac57f0bb236640fa85ae853f0d145b241ab869617cc0d585aa85231bac2d741e18bd60784404428b856e3cfc2c08d6327ee4f7c04786251fba00d49318d6a85130adc8d1428385062afc3108625050b151401a428382322ce2140c5d90e2a095a13ac27503862f5c2d782dd08de4b0a13ac2df04ea0b8a0a6c4750e2a17bc26e84d90a7a053213ac7e905fa4b0a136c83110660fb47424265888e53c2130d26525ee11ec2d7425d8bbe04f492e86750f5a18e40004235870208d41c242498f16226211bc79d0b1508d60048b1e845729ac51f8f27141d088613e8de8842f33d44fa413d800604f4553420d906620c41f68446827b162c40c813d14a907d6290912083db20eca8585671b29079e2ec833f0666095a0f0c20b27dd07462ec8d72837f21046d08447106106b65d2824e834f0a8c015419d888e20da0ccd113065a0f546018aef031f533c0b1800883031e243d98bf91e0905f62a284e682e717ac5e7415f8bce057a0abc55b0b3103de2cc805501ed05463158d4881ef0d2c95b80f702e2022481486aa829f567c138414d88ea4f5c2bd870100520712099c35f249a04c636c93ba824f20ec888407f867a01fa091c5f31011047e4e99164822b30ec0dc411188b61d84145917f135e32da087c0552835041e02f8c58820b4a243f640fb8522166207ccab30abe2b22010c02103cd02ae3d880aa81e3000ca8a40cd8b120332071c58901c503ae03886ac818b160417840b58b020742040c0030101029e56f87c6811f0adc24f40878b063c52005c10f001501c608a800a80d701ac005405180a2002a023c04700150026004811e809f0024091401b801202d2008cadf00221a4c3488bff009d004656f80110036013e4ea90e71ac900ee1928ff280470c9417b401b87e62ffa008c011056200cc00d849925c6008c6d8401b8066004415894c10035008e0e081de8037004400d8033039a0ac456f8c0d0b9a174c241908b03820b6c0118dc900961fec04340239b9a2b32008c2b1082a029c8d083f307e24bd40ef8221001500167e98037159a013c5358023000a01c4062811b154e2a343b385b515921d4c3f889bd138627145d289b312fe00443188451011e03ac6a585991af61efc3dc8a7b0896283c142877f1a161e243c3871901e203e441888570d3600ec07d81050296219c4ba8670820b1b5c01a8adf0816172207dc5690932134a01dc7f1138a25fc3188d4b01f20ed422580eb14f626ec57e89bd11da03ec40c803b14aa2cf483183ed147e00d4174813107f903e6328867f0f962aca078cd0b0efe03e2008c767159200dc5668071151a013c3f889c313660014062811b0ea6497400887bb0efe03c41da80f99be220cc33f885681e31d9c5648037159a270c4d98753009e1eec3c4878b0efe271c43889bb15fa3f4c5358023000a0494202840101e228fc07c8a29072a26e445240f982660012078c767159a29ac36b851110ae19fc8318a55198a28a456f8d6480470c9c1948311063a283c4fa8a3f145201dc92640118ece3f4c092811b159a29ac56487f1138626ec92e8afd12862a9c146828b110221e401187890f6e453407886510cb237c40088ab281e31d9c56487b714d60a343f889c512fe26ec57e89c31286046c55380f9156619fc6f88011876a19fc0a5877f1032295483183ed147e00d418882eb05d202240468703042600442578a7a80473f4c0928a6b0ece2b24145802312a21d4c08d8acd0fe2270c4d9925d138a25fc55387b901e245345cd8483020a03e4559867f15be1722082c6590c1215842538d4a81f318ac79e40f18fe2270c4d987b90a562e6a062c11b24ba1d9c5648acd0fe227144bf89c3136629ac08d8aa71fa604943a980c50bba1794559821510ae27d408e89bf0d56194432c86550aba20c48a68e04818b1d9c5648acd151a1fc44e2897f138626cc535811b154e3f4c092875314f603ac07880c50ca219fc559821519fd03c63bf87a90f4e1ee43dd80350aaa052c8a640c58ece20c441c88570bc20312075c63108ae352a062c11b154e1b5c8ec83eb167a0fb424983c680e3013c5358767006e2b340028ac902361d4c03885db0baa175c4fa811d1566215c53d83290abe1fe44e189c5136625fc65c903124b901c6002857f02363f4c36b8e3f08ea11bc92e91b10222546c24e8107024d013e002811b1fa61db43b3804f0afe031432285d5082603cc03840c5800a013c2bf85930ece00dc564811b154e3f4c09287530dae1b7c55981050efe342c3c5878901d646c4314862d029a176c2eb89f510b629ec4de89c3138a157c5fa89b3128625fc3df828101f2194434886a9244205c40b98ae7126221fc2318289046a08dc0628a0f058203c451440f98ece342c3bf8df126e2361c1f280f927e5053636b91b10afe3c5c78a81112a361274093c0f90d224b5a082cab30afe2b340828e3f08ea29ec6298cb8820b2acc2eb885b14f63dec4e140eb8afe1d9c5648fd30dae1dfc68591b101d619446f893711b0e0f9407c8ba90ba6176c63540f98dae1032075cab30afe2b340758e3f08ea25ba075cab30bae216c53d91231389) (q (ReplayFast.packedGroup 6 0xb2c26c8abb075a5362029c343000e0094034839b073a014a034c1910bca0a74870405381e606442f2812d00da0d0c1968132809f17946ec835c804b014c012839d07350096003834300d2009424b8076804b0d0c03482e3009e009400385e50b9e03440378077a5860b6a037c46509aa144c04f82da80d3013c0128029000e179451f831500da0d0c0e38069092e1b643f989bb15fa173c6a6808914aa0bb40e980c680d34b0c121404f95be001a012c00715be014c00385e5009e026c0378077004a061434b8e8301aa173a012c06f000e17942e7807700de001c029804f013604b432385e500da0d0c05286971d0614fc2a680d109a60b8c012802b038e052423494ce804b0d0c1718053000e28fc0368025049605fc122818f08461f7c0348387280d01de037800700a6013c04d812d0bca0c541a18dd901c2174405282dd05b64c5c03b80d10346091412981c30496063c26c8423070e112c1d687f307f24f844de8ad1130e1b9c9ab406f800e014c027809b0bca1fbc24b849900de0d0c34b85c7030a05b407a8427084601dc0d3884e81370d0c04d8e850d260f8c067818b00560a54212884301c6125c2e392c3097e048491c92c32835038e2f285cf01aa0e82067ce8507c61a442f2806d0686109c2118843052a15ec015807701ea0b8c2e384d3038e11a405a409b8bca026c071806fa6261732027c0070bca28fc18a806d06861fbc027818b030a00ac0c4806f0b92045424c823e80df062c015806d06861fbc742829507c6109442188290fe626ec57e806f092e12dc39292c3019d01be14a83430bca01bc2e78245011237b413f418980a6497208ac5e51bb2038425b8725019f4414966406f85c6033c2e7404f800e17941a1804f092e02d2027c053000e04b42f28a3f062a01b41a187f313762bf40278dd90ba2022416d93170496356c211404f8c8e0d0c3f7925d1d0a1a4c1f1842300de0a54015807702921c94307804f016901be21387d70845014e00385e5000601bc0298b6f015604541a180b503120f2c01a41898bca04b43438dd903fe4c5a08ac0a50d161742055c003000e125c9619381061202aa029c06f0fde000c03683430052014c42784b3073a4e0205ad239262603d2029c029000e161c2f283430fde06242b88053073a0acc18483c90156545c26985212a1901be03780070fde062405a805281c317946ec85d1019e0b7205ac1850b0e02ac0709517006a15ac05a40e185660e741a183d7157e377c1118229116a0b749ef857101c233c498c40ab85660e7424b8499006a4f7c55f406f830a001c2c380030bca04b41a187ef109e02ac6ec91fb016a1264029806f006902d62f285d1003e035426d40ab800e545c00187ef109e0d0c029839d05664e4a037c39d272501a62f287e90fd60acc9618dd9092e173c05286971ce202ac5654007862a001c034800300da0d0c05a81150736210c0018343073a0acc5e283db00de387c0c28009048748e416e41158fea27144bf8003042a478408a8a55073a0acc1ed83810486108c0b886a51565090e1358242822b000c05940b580060d0c0c88845073601be1ce85be80d3000c1a185f100f653f41a082df078e2dbc23885af0b661f9c865851728b215da003d25d000e17c405a83a7078d001e92e8007147e0c54036834301762b44034839d26dd01a654684a507f61fd44e2897f137630ec57e8b9d137a2e944c382bf00de2a74559936f26ba283c8e286330c6a04541e78097079a01a42cd90c907be2224460892f129a21f43548461036635fc2b143df85660c242948db9006a05c41e443cd913a228444488bf1e1d01be9b78ce3056646da003d25d2702064403785f7079a01b418a8c0b077a2dbc1ef80350ad21b343148343000e0f9402a83f199c62a321f2c2b305c603d489c9335070d0f7e5b7938105660c221e6c06f068606442fb83bd16de0f2e1e4938080df19dc33d803500de2b444098a55073a0f5c1148dde87930f5c6ef826b08450f1e1a09366877b15bc31d86cc86bb17dc0c8834305b60b740e19239262e2b7c36c8465092e15bc22485170d990c561de8315147d0d0696187eb00f60d72196c32d096504ce0c883430d9e04cc297867d0ade00d45b794dc853b15d4996829d0cfa0d021dec06d141d031e06383610006281c6cd86d90eda13c4a2c423f847e00d2099c6812771004638b8bd509160d240e0813300224f4a1d8c7e707571b6417e43a9a1ee526ca0d439ba3c229521ccc22700e2042c278802a872b0c0417d833b207d0e3e10a8a9d01662a3414b8b2286ff2acc5538a6b147e27d41bc8a9c86cb3d7400a4265908206fc6d087a304c90d8e005802a82c315fc2f98ebf1a460584455435f95c2173a020c3330082306a1aec4670b5d0d3636d84fb0bfa28349d741338e2e04ca1a0c68100690cde41987970f4e0392148c7e705210a7614e884d032214c421590cb25cd0cb601480250c990c9e23391670b5d07fe8ff81fe8613046459a410da1ee051c0a1810d09f6506a183c639023219ec63642fd95ea16ba112c7a10e96089499e42f38dae0bca17bd3490762306a179c6fb0df224b42398469059d0bc638a8bc885730ae40cb42efaaba18fc14542e181220c4c72b427580f609d20e8c5d903a2095a130c57f0bb24ac42e7816b04c10b5e2e58992859f) (ReplayFast.packedGroup 6 0x1fec38d8ac9051a04f4559832b0ec2008c52a86ed071a269c1dd83b911f62fd44d9891d0f7a101c0bd8e8080470a3414491a7003207347f988db11b223744c38b7513621b9c3848dd50f79007600e85110b150076008871b0e4204f400e8a5507d60adc05e8833099e014c2a687390e860394268401d80064782008c13d003a2a7400180b3002220ec01180290096515cab38805024e25a44cb835312161dfc68f94348053008c014801d002220ec40286bf06a203b2014c023027a29ec00e8a9d000602cc008945712ca2d1c014815916121f040e14029803a004441d8a0f2ace3a4495e4023827a29ec00e8a9d000602cc008883b0e3a283cab38d2f132e074c3bf8a3f16c60a541cd401d802208dc008883b000609b41cd40118022020c55e8ac914f604f455989f501f2000c553857707360074535811d0052008c3bf826d00920e7c3548a8d12f609c448281851046021c742882d045243143a685170c95021e3bf8df120c62db41da8a3f01120c3c175404980461dfc001813d14f603e400889f50106007408e802914d60e6c55386510c1237c48318393076a28fc4bd830f12ae241459782eb1d8e2a32011c003027a29ec07c8ab3002227d45648083157a007408e802914d6008c5078aa7009219443048393010e25ec546899517024ac2024c003073615dc553839f0d522a344bd85d90afe2654382848325620a1c2e786931d0a103c7d18c6b207100a655980b304ea2a7200ec003073615dc09e883f05f20f6c0598a9d1a3634f2008c003154e00445359187151a29ec09e8ab3107e2b247688151153900465648a7b027a2acc0018029042a2a340248011157a2cbc4c58111174a1d7c4bc8180802301243bf858b14f604f45598ac900062a9c0148a8d02a22a742f3821507f603e4008815f0dae0374507801d147e1d2c3a4828d061a074c9ed86ff034624b40f484ab01ed012653d813d15662b240018aa700522a340a88a9d042a03e4024808794f62af45978297131604444ac875f1366414c0cd404994f60fec09e8049156500a6014858a809300440af8a0f009228fa014c0fb010e00a433181f4805300a430181ff162d00a609e800302c243e4014851710461d24a3d87a71d0a00d40528b6c810f03ec2f983fb027a000c008815f02661b5c06e8a2923624c8458f846f010e061459040fb8be629ec564813d15660fec07c8003154e02cc54e956704ea42140bd817512c225944b189871366250c5a3897b1a9e12bc66c8eb90896003431481ab0b5228a43f380fb0022025437f8a0f125a358482940fb957a1c147ea824881070044507813d13ea020c535811d00470c9409e8ab314f62b2407c8003154e008c11c8629042a2a740e390f9115e112c76b4083827a2acc53d89f50022283c5648003154e08e40a98a9c80231c5c07d8bd513ea020c546813d000608541228a6b15662a9c0088a291f8625745d288ff12f20e4c09381ed147e29541c6919a81f7000c0418a7b027a2acc10a80b328ae25844b18ba512f633fc564804b10764fd43e6408380062a9c0ae8a9d027a02cc53d871723220914535945712c625ec07d8a33147e085c52a808323ad057609e8717232209145e68ec3067a20ec0ae83930c5208fa0aec13d0e2e2f341a48a29067a28fc1229191023a29ac4c1887119162954041858a81f704f45598003154e20ec0ae8ac880cb0c6c0f284a5027a2acc0018aa7042a2a347f280651f8602cc32a865901f62574683801510e20cf443a8a3f017e22220c7c6d90b12353209cc139031d0b6e0008581248d0b4623a83b126550a0619081b5176509c687c8d9904e22744a3a423f847e43e2124c87f049105862bf85d921f238fc325415385f2162a082c6d70afe3534a8d808708de12a40a281530501020e36b871701061be42378b1f0209057e8df85e706b600740b0815e8597065c38a85ef08ea080c26e86c121f10a9e496920a853b0c3ca09429587d62c2453a816b23d905f6419817d0e9109de17c91e3027a0f8419b4275865e31ca135cadf0ba5027e04f8b1e84d30acc8094253806600bc050424b911a23540ed4245869e0fd2121c83b099508fe6cc827704e1088e776959f2115080e23a84d909ba14f489d8fc7248907fe134827083cf14847c18260838f366487c80552b8609c20e1c83b16c60a9c29f92de826717cc1a58132834f4a247a14191832211bc0f34191829e079a0c5d2890b61062634891ce830b00a4168417f87d61b146004133a51209d2096c0911caa40b2090c4750a4a14741018f18822b200c4238db500e903d653d8a9d2ace30d461384ac81e7149c01540eb953a175455940e380660cd49708c2c807b000c9a9803d0b0211fc27d86db1e5a4a2c1138a0d04aa3ff2070c22729f500f608c803d18da0c1c58f949f1f7a0f6400183e902d21604a0d85a315ea1734150403d807a2c7c2c0816d02d61d6c06a8f2c807b1604018803d02da03aa06ac11907063ef4279810d0055034667b8fc50e09033e8e18ac4818f172c48140ab88b62dcc371823d1199026e9d9806e810348ac3734077a52e39ca037ca0f147e559c43640698c720202029c8330712059c266404f900a201c2f18726804b1c7c26940078686001c012806903221794096806d0fde014c33a801f077a37645b7804f0156564c16e82db01a2))) (q (ReplayFast.packedGroup 6 0x14c20d8ac9001a1e2c3c4877f0b16129409e8ab3007617bc9578c1b003200a452a82b720c6397474184a3074100ee09e8ab30022004c01c805313ea2a740018aa70b16034c059841b023a29ac564800d0f122af410a8a8d037a3f944bd89831452255c4b1887126920ccc158824f1d1616ec83f804900aa018c8a680c1218e150201cc011027a000c51f803913ea00ec2f185ef0166016454e403b807227d4564800d0efe162c009801100062a9c09e8803101220fc1818a6b023a00ec5d18a2900ca012c021839a8097047453589f5147e2acc0598a9d06fe40b4317858512d21edc43880b0808704f400183c503122cf458f803507da08a402590388077004c401883f14d6202401c89f5147e2af4564858b002204f45598003154e283c00c804f06aa074c27f80b50906010c385838b225a266a01cc013002204f401c400d8026004409e803b001a27d401cc5fb2a1e200c404883f069600e2025c38128ce002c2b9864b1b310036564803b00f602ec09e858b05f204740088ab3157a020c53580131a0a0d24514806503ca0c0c51f8003154e00342418705132626644cd8995130e22c44bf887113623f5405f804b1daa194432a865903e22b9c044806110fd012e51f813d1566000c55381790d523a040468f2b009500362f180bb027a2ea45bf84ff0d263a140448fa318d6003481c80cb14aa22a457e8cae80f728fc55e813d1566000c55380b3153a40b4048896112ca25a44b1898713662d1c459897b1daa34040bc804b00b308540118a8c8097283c05d8abd0022129409e8799039e20fc5148559023a3f541b280ca80772af4564858b0026004409e8003154e106c535803b0ec21d7c02580b3153a014c4fa80590bde4abc4cb8c1b00320c7c2418c1307424b5c1da83eb0dd9016654e80b31566085454689970922123c673897b12ae258c4ca824f20fe018c02c909e80a717ec8a7404b8026106c5358abd1592004409e80031a0a0c0c19f833d066627d45078a2927e20a340258215151a154c2b2404b9a0a4acc18185e3027a06249178c13014e120c24b85c71dda0c040e681e916b21c2201dc013083629ac56480110096178c01d404b8026106c0088b1118360caa01dca9d027a000c059801115662a9c2f785fb132e085454689f50922339c4bd897d12ae258c4d9824f20fe018c0e54023802604f45598003154e0de45958a6b053e28a200ec0030026004409e81d3100620142f185fb060602cc54e94c313e9004e2c580110e42283c00e8a3f03a61c6c5648715157a04f45598003154e008c535830d007602cc54e804b00062a9c01d8a9d027a02cc02980110e42283c00e8a3f004629ac186871b15920a340e98715157a2acc01c80b50566021c3c4878b01861c2c2478013123e246c46e89631fe624a40d181a910ea21dc16f885d111201540498103110d004e008871b159204f45598715157a1c84507801d147e008c5358003007602cc54e8039010e1e2c3c480b5056602ec029830d051a074c2528c97111221d44e0801300aa01ec6778a8d035a236a061c30d1332266c46288e310e2536a043c30d051a34044cc899b132a23144718871136224a40958c970f7a21d41df8557111100ee02980110e42283c38d8ac9004629ac146801d147e1c5455e813d1566000c2f1803b007202d41598279010e0854546877f1a023e9c0cf89930dc2068c5d280c2816b28fc535830d03a62954a5090e4810f2cf4159877115be02d436d8d4c8073283c51f8a6b061a2b2414681d3157a2acc51493f12642067c7f983610b821e2446d88d911be243c4c38bf516ea2bf44908d11236a0b1438582ed192e1d7c1cb84310072427a01dc0110bc6014c3908a0f003a28fc0118a6b061a1c6c564828d03a61c5455e813d1566000c55389f5023a020c3bf80bd010e28a49f8803b0722236c546857f0b9502f65358a3f14aa43941db8366810f010c1598b3d0716101c48f8adf13822654932835e810727d45078a6b051a28fc55e8d010456067c4cd8a5527e221c415a804280a700443908a0f003a28fc0118a6b061a1c6c564828d03a61c5455e813d15661ff4029808310ca27d408e80870f520a747429078810f29ac419826d076a0d9c8724083941e2b24535828d147e28a49f89321033e1dfc13640538ffa00443908a0f003a28fc0118a6b0e361c5455e8ac900062a9c09e804f06960c14514404f953a02cc5078a3f14d60c340e98ab3009727d408e837f205a1614317850912ca25a42ab88df121641f4154402380221c84507801d147e074c09e8ab300062a9c41f82f901662a740118d7518420d4409689f4804700443908a0f003a28fc0e985fb05c227d200ec0110e361c8438a801d107e0ce4027802304ee4f32011c3e1107e04f4267401d8b1600440118003003a1ff4390839b027a034c0294049a68e012c024805383be469a025d3470fce44e40ef916110561d443a58519087d01263f382b1000632ec16f8143272e40d41d791070f4e091c8d4874e8047162c00887210e2a008c56f9346804700743fe80110e362b243908715094a04f455980230f121e2c0148a55056e2b7c72d8222805329ac5078a2906322af49f8828d06c20e344d386ed11f62fd41dd88df123a22240f78eab1ee9008e53580110e42283c51483190e2a2af49f8801d0ffa) (q (ReplayFast.packedGroup 6 0x342c5688001002229ec00c93ef08ce112c31c82cd27764e04409828b121d0066166800f001a2b440e78357255e1c847948a6b009a28fc2d38bb7286a194448289d724c100460008abd001a342c00789f5094a0044559825d27de559c22580f5141e362c9f785eb0ea64e341058ba31f650046252800f0002003434d823b0bb2004400c87271a4900662ec85a100fe00640a7820b03fe11ac7c1921917da065407193c08033176487c82570c7e0ac41394011801a129434d823b0bb2003c564855f00022b4411f86290c7e09842418c09133225fc35186511879003e00685f3001e543c8c8871d0032004411d857f003a162c72e8d670f8a0bf200cc00d24ba003c8c8871d2a1e29ec0008019001a08ec55987eb0fd22af46858ac90be62b442c5859500461c142418ba9278226d4a3d8753102632e452a89b1013e2624ad440239592264c4ca8987136256a44098cb914aa1d4c07895088033000455e800f001a464438e8d0b2a1e29ec12e8a9d24ba30d49f793c913250046006800f06a6543c92e858103c24fbc37787ec801f0004006800f067e3a6c0088019003a008c42a8d0b06561d4c0f04023801e008c15b801d0b02358c15185f3001a2b4438d87c5101e2b1472e82fc80330034097925c8023003c0069381001a2b44408935305de2a9a007ca0f0be6000455e800d15a228fc0e9800f1d2621245648c05132649742c0812f0b9628a2007c00f001a2b4400880b90e36399a008ca6b141e28fc0e9800d15a2000455e8a2906fa463438d81eb14f5003e51f8123069628a400085f30606003424a804d141e2af45688811154e16040638b2c8003004c0068ad1001e000492d400f806e1b5c006800f0022007403485810bfa1fb458f938080272b14006880f15a1004600c800f001a2b4400882a1002600742c08023056e30cc9a8401d801a4972008c01d002228fc15180128023003400e80290022283c8c8819680530034099819680230064535830d03ca003456883c305ca003c008823b00de026c3bf86d7012a547425d4019801a49740008019003a12540078011001a08ec78e87d901d900760078011001a1c3c11d401985ea05ca007c029141e00643878293001a2b4400785e717ee310c8c48a29067e29ac51f8b9110222b1455386d70ece2ec403380c50b2a089401a400f801a0064387800f10923b0c0cb400f93ea00643878293002229ac08e801d001e019c0c88bcc801f00643878029001a2b4400785d90afe306c4098a5505764d42007c0190e1e0a4c559800d055a00a45078325002229ec0078a8d042a339c7f2897b14520ac40208333091100a600c870f05262acc00680ad0fb227d4535801d067a2f345468001042a0ab46738fe512f628a44ab8156803b003408a85d9032d006600681970022097400680110bb200642bf8ad1003a2f347618495068a106420880290fda008c58f846f04ad00a63f486d926464dbca678382803b1764008801d0db24c8ca3a8290803b0074011c00d2701007600693530afe1fb458f846f0bb2041408d80f0803315fc2ec800d15a2006442a8803102629544078ac524ba1b5ca8d811b041603c200cc01104b9004e0068196802300340cb80110bc61c542bf89910b150046006801100260ce44b681968027004438a800d002653542fa92b30596200a009ca6b002246fc4fa8715001a2b44559935d023a004c2f78001151a06f40148fe512f628a44ab82f70b2e203c22580ce802700349ae8ab314d600448df89f50e2a0fdc60d92b31452080c0008a8d00523f92008c00d15a200442fd950f28461cf41be82bd10222a9c03380c50eee0b42008c00d0022004c2f7819680271c54009822d0571004e425908c8023003415081971ede4972006c003027a2acc008800d004628fc00c80b3153a00a400993e7048a27d46758a6a8027000c09e8011001a00640148023147e004c507801d107e0dfca11858b012a0bca014c629034e085200cc023001a004c008813d00060bc468285e3107e00642bf8475248a3c5c0b085af0756048409883548033003400882f1107e29ac41d8ac90bc6008c09e8019231e122c4fa811d00ca28a200cc00d0022004c00180192846162c06e82f28033003400882f1107e29ac41d8ac9141e0a340118a3f03a604f400182150026341418185e3156627d408e801906aa02f427f82b30906126401486510b8a1a94619897b132a5552014c00d031e0acc00882f110762b2441f8a6b027a2acc56f81f118664874aaa80351336386c43882b4804700340098011027a2acc00191bf083627d453580230052341419e92b3066628a40a68215151a3f9432880a68053004400691bf002600a42f792af0032080a014c13d1566004400691bf13ea2a7400180b30026106c08e8a6b042a2a340de8fe512f628a44ab896306660ac412785bb00aa0224926908a8047004c20d8a6b002200348df89f5027a2acc001883b2556367c1218215151a02cc7f28a28801b004c008813d0006162c006883b27b24aac6cf8c410f3a20cc4fa8215151a02cc54e825302da008c2a58a3f0ad6106c09392de801b162c0098011094a04f45598003159200343bf87890f1600e420d803b1a0a178c19e92b3066600a452a82b720c63a1474183a1045240e424b8fad001615cc2e184fd0e9900ee00880130072) (ReplayFast.packedGroup 6 0x4e040a3813b157e004401a407780064e0436d84fb00ee000403c8a9d0b1a13ec36d862900064e04566847d0ca2024c01e816d151a02541c183470892120c57d409388fa1b6c0019381013654f44e593af0126028204dc4cd275e531c1a6822704aa09f41c2407989f61b6c00193810136009423e868b2a2e08a4047947b0ea2432c03c8384813713ec36d8003270201de08980758232011403b8074808b0464089858d09f61b6c0228cd328f600ac274803480eb0004564800309f61b6c9c08ad1159a2af43f889bd1386261c5a3806d12e6112c29086e300561d4c506406d89063022012c003270200940368075006101b687b88f50c4a012427984fb163e554a018c001151a022487b800327022b34314803100da01241ea83d909f22f4c0088a3f016e189c54e8ac90ca219dc66f8ab3061621ac514800714f501b6000800327022c7c04490f7159a2bbc1c183892aa628a41c582290a2e2d3431389f50ca2545cac58a9d147e0c2c66f403180064e0436d84fb08fa024c0b58049013600d2012c003270201b403a8031004901d694580750c7e0382018c00100aa18a45668c571519009687b8003270200c40368629151a000c9c086db09f611f40498049004a026ca8b80951539026e114947b0a4a53ea012c003270201b4049804908fa1ae4012409580022b3415982b7163e28a451f847d061619444378bb5090606ea012c00100da43dc54e800327022b34a0d847d012601241c1834715f20092049c47d0db6000c008867720d6046c679404380022a340218acc80db000487b800327022b3431284f309f62c7ca0d828300aa0e2c951910914d628a418e8b7c80632c7ca0d4025a1ee194430885b9090625cc04f941a8023000492e90f727022b449a887b1159a00cc294879f176213e404d88f500222af43138a9d0c52283c328867715661fc44de89bb138a261c5d28c3b12fe16ec3518089004a0b2483789cb024a1d4c5468cc318f2047c0d98f72804b000456687e90db6506c02a859905022a349dd8a28802300045668ad126a24e0492e8033013643dc27c86270cee14fc3288a9d176223d40498a3f00621fa436d80950fe2559c4dd8c3b0b76338404489f5283600446318024806300045689351012628fc92e8acd270200cc04d90f709f2189c33b8ab30a9200c43288a9d17622af447a82c920de03fc4e581470ea62a34056866b014e2f9404480b71b8e337c4b0830b130e28a463c806d14f502b60008acd22d2027a053c001151a4974568935111ea0b240a08145028e41bc0498a3f003e00cc87b84f90c4e18a49c08bb1159a19aca0d8be51cda0a9422583ff1c622ed420883171bf627d2049d25d2702024c94b808d006a13e487b80a7015a19dc31340ad80024e0492e8093252e023401a80a711ea026c54e8acd17622af415b935d012a1fc42419567137a26ec2b58987187638ac2dd8089015a41bc4e58753217a0092056c00124ba43dc9c082b7003e1b6c258941b10a6051470c87da814f044c6f993de813743dca8b8bd313b64ad204ac0010269024e00082b7159a00bc1f4803d02322fc41c18fbd0ca219ec0b5951721ee03540868a9d1e5a386401585210a3a009443785b90606259417f8e9d168e073464c8748804b000487b801f0906559c4b9802509ae506c0738600811b08a41f381168117000456687b113ea29ac1948a9d00062a9c0468ab3023a02cc3fa89bf137627144e3862f0c5a30ec4bf887120fe16ec6dc90830d52022c639848f1ee6158c650894d111221640ea821b1129023600182650735021e0b28ae6810711ac041802a810b2c7c687950881071fa458f8439141901fe29285170e9901ee27e90b90a2e16c203ccb17207501d62c0804911ea13e431f928b0c4e4a8c11392e5070e1fa44b3406f828e0eca01dc85f007501a63f889c3168e072404e4067856630ca032cfad20c608a474240638b32421c2cd850d1dba21f2030d10908ee1bfc16c818a80b30adc16381390711014eadc82ce809f08a41138399006a13b487783628097147c210404987ae10d2021c05518ad01062238856807700ec3de87050a562b9a01dc7bd0f7608f4285887e807305ac22c4037a51251a2014c02d07a5008e5668a3f1a7627d200ec5671b42365200cc9c710e226ec57e83c1010a100a009c7a91d09004601e8079103e4a5c015953d15e9003e523874c801b01c41c14001801a065c000800d001e0044009802314f600642ec825d047e007403a40238026004400785ef06d61c6c08a401d8bb221240e881e7100500660098a3f001e27d454e80190ef6283a00cc0130022003c00687d90e3a04542f582a0802700340088ad10b164dbc92d82b7051600f479f848725164a5c70c822727be1d340478a468023003492e800d002229ec2f7801900261e64390859e80270064559800d0002004453d85ef0b022af45648d0b141e004c51493f12702007451f858b056e00f42c0800d001e27d42c98001157a2b441458d63251618fc36d82272aba4f7c9fd8a6b011e0e2c01a8eab17a6247c12f8a9c803b0b5c6804013941e00640068ad10002004453d85ef1a16003c4fa801305b628fc03a831303a634044cd890b237629541598e5d27761bd200cc00d15a200040088a7b1a164fbc00c801d0eea082c0f081731cce0ccc30b401d801a)))) (q (q (ReplayFast.packedGroup 6 0x7c15986ff0df20104389892c803f0004001925d0736002436b874b04523a1422387490a8a02841f790b901ca2acc328801d14d6013c56683830716007c51483a522122c6c37f851703820b641698061042a26fc0be804113ea1c44363401f80022b34535831d003d0076001839b00121b5c3a5822924ba009c742801c804f000c92e839b07b620e200ec00100062a9c54e8acd0736497400486d70e961d240278bc5145208a400e8a3f06160f6c22385451566028485c87f5137630ec81689f5004e0dc437f86f9125a080427540278dae263c1c5801f96822eea00ed0631a5a03bc5f18e850555002600280010ea6000c566839b24ba2af400e8bed003e0adc1f590631a5a009c0208857006600bc114808f0cfe1adc35786b31f5a370402c8009290e09541d9913b1d3a00dc0158331151a148c63b8615052d009e000800324ba0e6c15b8aa7159a03bc0cc8ab313f607742588e8501122be4018401f8002000c566801d15922af43a9839b147e0124036804d006a019400f830306160c5c51489f5056653f418a839d09c62a3200fc001159a1fcc4de89870dc6000c4dd8c3b15fa270c0a58001168e26cc1fd8aa7153a2b3440c925b1f5e0e8c441891507a20ba41758b312866007c044802713ea283c20f8a7a80cb01340018064809b00040018753003a28fc024806d153a01345668bed157a0e6c92e802f045220cc41c865104a6211435786b314d60c4456d8cc1137a26ec0d1898718761b8c67089f5046a2c7412a83b30fd21b6c01b9239151a31cc8ca845510de2e0c507406d800201345648003154e2b3440c839b24ba09b459e8839006a19fc114885704d20fec51489fb06160a643f9827f1376073457e8bdb05da0ba40aa8c3680931d4c00e8003147e013492e803300923a1441c404980021d4c5668abd18ee00043a98003147e2b3455e839b00da1b9459989c30fe60c44185831714d628a44fa94fd000e0122036c0330ea600740018a3f009a49740368073108a0672039c00100062a9c54e8a3f159a2b2455e8ab30fe2270c4dd8b47187640b484181b920e227d40008a9d147e2b340e495672916001c0d78a2880db000c01980658ea6007451f804d24ba01060008833008220e2026c00100062b345648abd073649741da83ed07de0f6c01a8a6b0a520c4456d89bd1376261c57e86e305d60224026804515390136000839b24ba09b442b8bc10426012614b8a8c808b00045669433141e0c4456d89bb15fa0bac0448cc1138e21c482689c3136640244de89870dc6003c59892510132007c4fa842f08aa114c4448a7b151a48a44648af5245606941cb92a8803f1fdc4de89bb130e2bf49fc401d80021da470c8003154e1d4c566839b24ba007415b83eb20c6415c0df8ab3003e0234742808b0fe20cec4dd82fb18760224018401f80020adc56689fb221230047d68065026e08a416e81df066205fa00eca3f157a007c0008003159a1ec41cd925d24b61cb48bb8a6b06222b6c1df83c1137630ec00e8db317b614dc398401d80060e6c92e83b504ca2acc55381cd05ce0074018d0711539007e0008003159a28fc70c81250ea60e6c92e801f22ee29ac1888adb001e26f44e189bb138e07640eb8987168e2bf461d88710dca1b8c175904d011200c41f683ef006a14a40228a9d0132025c0434045824a2b7c97a8b1f1e8a002ca0d8fdf28c62a32018c003073649741328027003b007441c87d103623a12013ca9d01664324012ca9d170e2d2a00fc001000628fc566839b24ba07348bc8a6b001f0c445808ada8007000c9c0800f27be000c56880032702003c0228abd0b1a13ec36d8113003e17f43a98e19159200444de89c3130e2d1c371844b00da1122008c00110b5003e013800327022c7c018800f07060e1c11390f70506004487b816d02d2189c952941a801f00040019381163e2b340128a6b001e0ca418e831113ea28a451f804d21ee0aba007c00100060094566803127022c7c007910909e6460ca758a8d21ee18a4313801119c605ac087400f8062000c9c08b1f0092023c87b804d2836050c13d85c306da0fa4007404d80064e04018808f015200d400888f4809329ac5148003009a28fc01e8001159a000c9c08b1f21ee506c021c0891202229201ec001145201cc56640318002000c9c08b1f006213cc27c87410e8a1cdc1c483872712012411092e50716442401a803d07d2138487b86210c52506c02a8a291dde2a32018cbbd00064e0458f80310a9a43dca758629275e4a2c97283890452545c0728043283500c61138fbd070e09f412a874f0fce378a013c4fb0b1a01dc312401f80064e04089861927be1b6c03a40198fe60adcabf401180ee000c9c093df0002000c9c08077163e18a45668011004e051c31e81450c822afc3358ab3075200c401a836914d62f4cac5935d282100460008003270201dc58f8629159a43dc0128a6b002213e45e98627153a194433b8ab3137e27d400c941b0112562c2dd895f147d006657a8042802300040128a6b00ee3d14001801127022c7c566803504b208a4047843d00fe0e2451f838b163a44245ff826f06221b5c514940306fa1fd45dd8d0b003e2af40d7822f003203641198a7a80230004001938100ee2c7c03c8e1927be0094008803504523c0400f826f0fba1f7c360885280f3) (q (ReplayFast.packedGroup 6 0x7e00080431599001e00086df00064974004839b162e0fbc3d48acd070603f40b1810b02b64b2c0158023147e007c514801d06060c4418b8a6b13ea109c9b38007108a559c1c7401d800214040018a9d085e4974004879d15922c5c0a5877f159a0074ab3849108ca11242c18a8d004e2f6c4de89c31376271c0ec8b4b15d6261c4d98afd187616ec175888f00ba00847d0402380021dfc56682fb01920c0200fc00100062a74217925d00122c5c0a5877f159a0c2c00e9567092211942248583151a009c5ed89c71696412c575401d80121dfc3828b471386009a007c0010016000c0048acd0efe0e6c15982b7013e28a451f830b002e003c5c68704802f00040018acd07360adc51f82b314520c2c22587eb24ba00243ce8ac9162e052c3d4877f0b6a004c96585c9014a27d401194a713862a344d98b470bae03ac0418a7b024a096a007c0010dbe000c92e8009154e2064225890f0f52078c51f8e4514521e745648b17159a2a74ab38467151a01a45599017123208ba005c001000649740048acd07362c5c1f7814b0f4e1dfc3a290b9088a002c1c083851f5a3ff415980fd02c628fc2e98a29153a0c2c0138bdb1386271c0eb81d9168e1c1406895672916412c4478057151a015458c89f480170004278844500121d1436f800324ba2b343ce8ac9162e052c3d4877f07360e2c951910914d642dc5149283063a31745ed89bd1386271c0e68bf5168e21c416090590e0a098c9f881b500164ce49658a9d2ace124411782e50495002e000820f04220adc11783592ace036c00985d28013000456687f10002003c004800324ba0e6c00b86db0e9608a4742844702fa19445538acd153a26ec61d85bb1566420c57e89c3168e26f43a4854501420fbc0a580e5088a0864217800b003a2af45c3801f147e025c5a587070fda0acc514830b1c263f140d781a0803f000415b8be3072a022c42b40178002002c007865100060024566839b24ba2c7c81c84471d0a2a7400b87490fce1fc44dd8c3b0b76007c0448a3f28360fac6968c0117c60bec16a827a803f000454e8acd07362c7c2dd8ce1011227d4a0d805515ea48e410a8a2906160fc200bc001000649741cd8009001e002c58f801f154e40e47428a9d159a111c5598651003a2af43a38545217213f405080e500960fbc0198011137630ec8418483005e515c842848f147e33844fa8207141e005c26a84d70be21c7c5468215159201041fd80de806720cc92e401fa0720e243a683ef0509002e000800f0ca2000c5538009159a0e6c92e80fd003e1f9c36d946700161a44742867f04521d3426f807b042a1fc4463860c801700040018acd0736002400f86db001e194454e800b1bdd007e3a5804f0e91002e000800f02ce194400e800900062b341cd925d00a2519c00580a1006a099410686b307da08a435b86af0b5a1d343ea87f1075a26ec61d945709aa134c392820903fa09fa005c00128ce000c1cd800b163e022454e800f02ce194400e8abd00122b3492e80330a52151429f86830e9a0dec1ba88330fe226ec61d9457005e28fc00f830306160b74514402f80020bec18081df096244dc0fc87df10ad007e0008ab3154e2b344dd8c3b2106123c8428afd011233846a08b83169627d45078bdb27624e941338a29013a2a32007c0010006007455e8009159a0e6c92e9063147e00bc3f486db107220c47a283b507da0fbc1ed9433006a29ac50785290622003c56d81d703b226f44e189bb138e2d1c57e8c3b10e20bac01e800b06de0deca33874d09be150c276801f00562a741189251166200dc04c948b113627d457393b102ca0e5c514403d8002000c92e839b20c628fc0178839076a2b341ed8a6b0622007455e8adb13762bf41758089137a2fd45d2800f03b20fb41f780350a521b6c3f487e70012506c02a8045145200f41c382270e8e011c54e943501322bd444480631519011e02a85d30b9a126429e829b151a518c2d185a501e50116000805500062a9c92e839b20c628fc0178839076a2b341ed8a6b0622007456d89bb15fa0bac04489bd174a0fb41f780350db648e49dd89f5151a02448b8829b153a084c559404386220c2c5358bc5145100be001802f1072497201bcaa724ba0ba417581d703b2026404b948b01a2420c5598841108a2b24535878901ae0112017c001000600243a4839b0e9608a492e83ef006a13b427b805320c628fc56683db14d60c442a1852906ee0ed402784df003a2af400f8a9d004e26f44dd8afd05d20bac5988089013227d4035941b043a49440eb948b2512226c22a8a8c804f00047c9401f95be2bfc2e9401d800200240018acd0736497436b874b0e9208a400e8a6b003e418c51f8311004e2b7c59e883900ce00d41da8a290a86010c2e940278006497400f88390002000c00486d70e920e6c3a5801d003e009c1b683b50a2a10e40298b1f089629ac566925d20c628fc188804f18664a240238a8d27b650cc3fa8bb5141e26f431482150e322e940a48fbb031a5222013c0010006002436b874907361d2c114925d004e0fbc01a852906ee0ed454e801f20c628fc00e8a6b09be2b3437c8c3325122a343f89433137a26ec5078afd0e32494453d95672901009e001925d1072007e00e80030736002436b874b04521d2492e84470a8a3a1405090b907de) (ReplayFast.packedGroup 6 0x1c55e8acd0efe0e748848a6b08da13c47a380d8801b000c92e800907362c5c1f7800b000e2af400287a9163e00341c1800f002e28fc00a801315be20d40b780672836107413d4017963e0c0417d81df03f607cc37d40158002000c54e839b24ba002458b83ef001a3d1458f8383159a052c3bf8033171a0046383870519ee07647e2400f80060e6c92e8009162e0fbc0059217243a02a40c9400d80060e6c92e800900e22c5a005c7e70db601c4042400780064974004839b162e0fbc003873900160e240388003073649740048b1707de001c39c800b07024ce41c48023147e00cc3ce86df17da095401580fd0e6e00443d492cb0039002e00487370ea60044001839b0032027c4de844b217d001e00080110dbe000c92e8009159a1e74564839b162e0fbc0a587a90efe002c3918725003600340038a6b003e1fac15982b7003228a42708a3f137a270c4e38bdb01b22d1c0eb81d9004e042400a8745070a03f40b1810b02b64b2c54e948b001e412c01f8a8d00aa17a40d28326802b0004001839b0036007c15b8a3f000e0acc2708a2924ba00243ce8b1707de003436f801100161c8c566809f0896005c2338015020e2a3200fc003073649740048b1707de00340088024800f000c1cd925d00122c5c1f7801b001a004400f8a290566001c134400d963e003200fc01f0036000c92e800900220e6c58b83ef0f5210bc9658021004b0e04003c2270e8a001a010c00100062a9c92e8009159a2c5c3bf839b056e006480b8a3f138626ec559830b168e30ec018802517b5007e00d800324ba0024008839b162e0fbc553808902c600bc1c28383051e1d1400c8449202e26ec00b8ab3187600c200dc00100064974004879d0dbe0044005872503ca2a9c5668ac907362c5c0a5877f1032496c1c5801f004200a401b8089005e10bc3f98bdb1376075c0ec8afd05d6006c1fd92a3073a0f442808a29122600ec42e401b8002000c92e8009159a1e7400f839b162e0fbc008802f02d64ce43a2822702c600841c586df0e461ea40169109145201bc13d8b7d021200f4000802f05ca000c92e80090f3a1b7c3918b17003600542fb805f00722a3426385b2805b0004017800324ba002458b816b004200441cd83ef005a042201dc7f317b62df485589c303b2016c0db89b3168e00ea01bc0010022002c00f8021000649740048acd07362c5c1f7877f006e4a8c3f989c3168e1c140138835083a01f41ba90e300e100de000801f0042000c92e80090f3a1b7c39184a500222a9c5668ac907362c5c1f7814b0efe29ac3f98bdb01b226f44e189b3168e009c08480370d360afc88485010082093454e4041930e07640eb800f291612442478867111224cc4a888c90ac21ee4a5a82410102040422f805d007d009e001925d0012004c54e848f004d00de000838b000649740048acd0f3a007c5148b7d07362c5c1f787f313862d1c4de8bf500421dfc5ed81d90dbe1c9439180110296042401b80d104d62a7201bc0551f3a017c4fa8a8d030e0692014c0010022002c00f80210716000c92e80090f3a1b7c3918ac907362c5c1f7814b0f521e9c3bf87eb05662c7c1b88373003228a4217874f137a270c85c84f117ea2d1c95182c3006e4b2c54e8027001e05bc0848f9d005100de000801100064974004879d15920e6c58b83ef02961ea43bf816b021200dc01ec5dd019900de02a82e5153a006c00785f700be16bc546402180060e6c51f82b70041007e000800324ba00243ce86df0e4a0e6c58b83ef006628fc15b913702c6007a019c001006e2b3200cc00100062b341cd82b300310046004877f09061c145a389c30021002e001925d0736002458b83ef00162c7c0068001001600bc001839b163e49740048b1707de2b340198023147e00de188830b14d60e7451440338016000c1cd8b1f0066008201ac2c1145100ce017800324ba00247a28015002609aa00ac001000649740048acd0f3a2b2458b814b0efe0052017c00100060e6c58f925d00122b343ce8ac9162e0fbc0a5877f02c60e0c00f8f45243a008400aca9d0fee270c5a3800f83920342005c00100062a9c566839b00161d3c506800f000e0dd400f8021002a02243f989bb187600bc559821f006100be0008003159a4974004877f0f3a0e6c58b800b202a283c3d482e503c61b7c80b90b7005a4424722822f041e084406d94b8805b00040018aa724ba002458b9017159a1dfc3f989c3168e1c144dd8c3b137a261c5ed81d7202a15cc15f802d08922b7c54e801d0c1604a2016c0010a022b34225846b08ca2a3453d949501550056217800324ba0e6c0048b1707de1ea4965802702de00040b8842f004e000c5538a9d24ba0024566839b162e0fbc0a5877f1032496c80a87f317b6270c4dd89c503b22d1c57e88b101a21c1461a809709220bac4418889122a21d41e8801507f6032c0848029830e27d2013c001153a0024566877f0ca21fdc4cb8bdb137612445a58cdc8043000c92e800907362c5c1f78a3f00460004001925d154e28fc1c58009159a1e745648b1702961e9c3bf881924b605ac05180af212e27d454e802717b626f44e189bb138e07344c38b47187621c46db8b8714d6098c444802d0052235c5f48eb303b605dc120916e803f0004001925d00122b341cd877f0606007c51f8c93234d))) (q (q (ReplayFast.packedGroup 4 0x1dfc0088a0f054e2f6400c40118346004200acb1707de002c3d4877f0fe6270c5a3870509061124965874502c60e12008c001159a0c2c3fb800100062a74566830b24ba00241cd8b1707de002c0038abd000a052c3bf89bd13862fd45a382c50e0a0044ab3805f07ba2a32009c001001a000c92e800907362c5c1f7800b000e2af40028acd0efe1fac56f843b0dfe1be41538719089d003e0008003147e003492e800907362c5c1f7800b000e2af40028acd0efe0e2c019800f08761bfc0d187f728de26f45078bf5038200d2007c00100060e6c51f838b24ba00243d481e3162e0fbc0058007157a2b343ce877f001e28a40098015002e4a8c85b90152156283c0d18719045d005e00680030736002492e8b1707de002c3bf84f10ae6112480b8483092e2a740598996802b00040018a3f001e28a4009839b001a002492e8b1707de002c566877f002a4a8c2788d6f08910056000800314520e2c92e80090f5200340f18a3f159a1e7458b877f14d642dc80a90ab01b2283c0d184832ace52e405292ca80270004006800324ba00241cd8b1707de002c0038abd000a2b343ce87a70efe112c85c846908de11b41a38a0d151a4a8c0158579294e29ac09f89f51a96036410a95670d0a1784366400f80020034001839b0012497458b83ef0016) (ReplayFast.packedGroup 3 0xc92e839b00122c5c1f7800b000e2af4002800d001e004412881c50df207dc10291a680230adc1f7818f1aca03a421d86ff038240fc8d382d302fd003e000800d00064974004839b162e0fbc0058007157a00143bf8acd147e003c00882b31a520e040858227005611b437f81c1202a283a008c001001e000c51f800d24ba00241cd8b1707de002c0038abd000a2b343d38a290616004422590b908de11b45068a8d0056529c08589f50fee060c4de8ba50b2e166c314805502910046000800f0026000c5668a3f14520c2c006925d00120e6c58b83ef0016001c55e8005002a1bfc0018a2924ba00241cd8b1707de)) (q (ReplayFast.packedGroup 2 0x2c0038abd000a003400782b7002228a4009830105f607340ef83350e0e29ac5a38dba80270004001925d0736002458b83ef0016001c55e8005001a003c0088a29159a0adc00a89f5064602240b180af07062a74009902308d229ea00ac0a30729004e001925d0736002458b83ef0016001c55e80050dfe) (ReplayFast.packedGroup 0 0x2c58001000649741cd8acd00121dfc58b87a907de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h62 h64 h81 h115 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u51 := (R (R (R Z4156 u62 62) u115 115) u126 126)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3098,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4036,Z990,Z990⟩,(R Z1609 u64 64),Z2272⟩,⟨⟨(R Z469 u66 66),Z3375,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,(R Z1745 u66 66),Z2415⟩,⟨⟨Z587,Z3572,Z587,Z587⟩,(R Z1374 u123 123),Z1905,(R Z2593 u122 122)⟩,⟨⟨(R Z761 u8 8),Z3763,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1476 u125 125),(R u121 Z2096 121),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 Z3226 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4056,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1633,(R Z2325 u125 125)⟩,⟨⟨Z504,Z3415,Z504,Z504⟩,⟨Z1202,Z4132,Z1202,Z1202⟩,(R (R Z1797 u67 67) u115 115),Z2450⟩,⟨⟨(R Z630 u69 69),Z3617,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1390,(R u70 Z1949 70),Z2693⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3810,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1510,Z2154,Z2836⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3298,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z4076,Z1079,Z1079⟩,(R u65 Z1681 65),Z2362⟩,⟨⟨Z530,Z3472,Z530,Z530⟩,⟨(R (R Z1291 u25 25) u58 58),Z4158,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1834,Z2475⟩,⟨⟨(R u70 Z674 70),Z3654,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R u71 Z1994 71),Z2738⟩,⟨⟨Z886,Z3861,Z886,Z886⟩,Z1540,Z2200,Z2886⟩⟩,⟨⟨⟨Z433,Z3321,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4094,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1716 u2 2),Z2390⟩,⟨⟨Z564,Z3514,Z564,Z564⟩,(R Z1320 u122 122),Z1858,Z2560⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R Z2033 u8 8),Z2766⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u115 115),Z4017,(R (R (R Z948 u67 67) u81 81) u115 115),(R (R (R Z948 u67 67) u81 81) u115 115)⟩,Z1567,Z2256,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z4043,Z996,Z996⟩,Z1614,(R u61 Z2279 61)⟩,⟨⟨Z474,Z3382,Z474,Z474⟩,⟨Z1176,Z4119,Z1176,Z1176⟩,Z1751,Z2420⟩,⟨⟨(R Z604 u5 5),Z3578,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1378,(R u6 Z1920 6),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨Z775,Z3778,Z775,Z775⟩,(R Z1480 u125 125),(R u121 Z2104 121),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,(R (R Z4061 u62 62) u126 126),Z1045,Z1045⟩,Z1637,Z2329⟩,⟨⟨Z512,Z3432,Z512,Z512⟩,⟨(R Z1212 u72 72),Z4139,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1803,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3623,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,Z1958,(R Z2697 u115 115)⟩,⟨⟨Z849,Z3824,Z849,Z849⟩,Z1519,(R Z2164 u122 122),Z2847⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3308,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1687,(R Z2378 u126 126)⟩,⟨⟨(R Z551 u44 44),Z3488,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1295 u58 58),(R (R Z4163 u62 62) u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1839,Z2481⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,Z1416,(R u71 Z2002 71),(R Z2747 u125 125)⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3866,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1545,(R Z2217 u123 123),Z2893⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3331,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1132,Z4099,Z1132,Z1132⟩,Z1722,Z2395⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,(R (R Z1344 u25 25) u59 59),Z1879,Z2568⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1449 u25 25),Z2042,Z2782⟩,⟨⟨(R Z973 u52 52),Z4021,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1572,Z2260,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u61 (R u57 Z3117 57) 61),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,Z1620,Z2304⟩,⟨⟨Z484,Z3388,Z484,Z484⟩,⟨(R Z1186 u8 8),Z4123,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u51 Z1763 51),Z2425⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,Z1382,(R u6 Z1925 6),Z2685⟩,⟨⟨Z784,Z3784,Z784,Z784⟩,Z1486,Z2112,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3258 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4065,Z1057,Z1057⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨(R Z521 u67 67),Z3437,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u121 Z1246 121),Z4144,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R Z1825 u44 44) u52 52),Z2466⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1404,(R u7 Z1971 7),(R u61 Z2709 61)⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,(R Z1532 u126 126),(R Z2168 u122 122),Z2859⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z3312 u126 126),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2382⟩,⟨⟨Z555,Z3498,Z555,Z555⟩,⟨Z1303,(R (R Z4167 u62 62) u126 126),Z1303,Z1303⟩,Z1845,Z2485⟩,⟨⟨(R u7 Z695 7),Z3696,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,Z2011,(R Z2752 u125 125)⟩,⟨⟨(R u51 Z905 51),Z3875,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1558,(R Z2221 u123 123),Z2900⟩⟩,⟨⟨⟨Z453,Z3339,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4103,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2407⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,(R (R Z1348 u25 25) u59 59),Z1884,Z2579⟩,⟨⟨Z739,Z3752,Z739,Z739⟩,Z1459,Z2049,Z2791⟩,⟨⟨Z978,Z4028,Z978,Z978⟩,Z1578,Z2264,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u61 (R u57 Z3124 57) 61),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4051,Z1004,Z1004⟩,Z1626,Z2311⟩,⟨⟨Z493,Z3405,Z493,Z493⟩,⟨Z1194,Z4128,Z1194,Z1194⟩,Z1777,Z2433⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,Z1386,(R u70 Z1941 70),Z2689⟩,⟨⟨(R Z790 u72 72),Z3791,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1505 u62 62),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3263 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4072,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2356⟩,⟨⟨(R Z526 u67 67),Z3446,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u121 Z1258 121),Z4149,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1829,Z2470⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1408,(R u7 Z1978 7),Z2730⟩,⟨⟨(R Z866 u2 2),Z3854,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1536,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z425,Z3317,Z425,Z425⟩,⟨Z1110,Z4090,Z1110,Z1110⟩,Z1705,Z2386⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,Z1312,Z1849,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z706 7),Z3712,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1424,Z2022,Z2757⟩,⟨⟨(R u51 Z916 51),Z3884,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1563,Z2252,Z2904⟩⟩,⟨⟨⟨Z460,Z3353,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4109,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1741 u66 66),Z2411⟩,⟨⟨Z578,Z3566,Z578,Z578⟩,(R Z1370 u123 123),Z1892,(R Z2588 u122 122)⟩,⟨⟨Z752,Z3759,Z752,Z752⟩,Z1466,(R Z2060 u72 72),(R Z2803 u126 126)⟩,⟨⟨Z982,Z4032,Z982,Z982⟩,Z1586,Z2268,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3099 u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z991,Z4037,Z991,Z991⟩,(R Z1610 u64 64),Z2274⟩,⟨⟨(R Z471 u66 66),Z3376,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1170,Z4115,Z1170,Z1170⟩,Z1746,Z2416⟩,⟨⟨Z593,Z3574,Z593,Z593⟩,Z1375,(R u6 Z1909 6),(R u51 Z2613 51)⟩,⟨⟨Z766,Z3764,Z766,Z766⟩,(R Z1477 u125 125),(R u121 Z2098 121),Z2808⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u61 Z3227 61),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,Z1634,(R Z2326 u125 125)⟩,⟨⟨Z506,Z3422,Z506,Z506⟩,⟨Z1204,Z4136,Z1204,Z1204⟩,(R (R Z1798 u67 67) u115 115),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3618,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1391,(R u70 Z1950 70),(R Z2694 u115 115)⟩,⟨⟨Z845,Z3816,Z845,Z845⟩,Z1512,Z2156,Z2840⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3299,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),Z2366⟩,⟨⟨Z532,Z3477,Z532,Z532⟩,⟨(R (R Z1292 u25 25) u58 58),Z4159,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1835,Z2477⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u71 Z1997 71),Z2739⟩,⟨⟨Z889,Z3862,Z889,Z889⟩,Z1541,Z2201,Z2890⟩⟩,⟨⟨⟨Z434,Z3323,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4095,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1718 u2 2),Z2392⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,(R Z1321 u122 122),(R Z1874 u5 5),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u61 Z1432 61),(R Z2034 u8 8),(R Z2777 u62 62)⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u115 115),Z4018,(R (R (R Z950 u67 67) u81 81) u115 115),(R (R (R Z950 u67 67) u81 81) u115 115)⟩,Z1569,Z2257,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R Z3103 u123 123),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨Z997,Z4044,Z997,Z997⟩,Z1616,(R u61 Z2292 61)⟩,⟨⟨Z478,Z3384,Z478,Z478⟩,⟨Z1178,Z4120,Z1178,Z1178⟩,(R u51 Z1752 51),Z2421⟩,⟨⟨Z609,Z3579,Z609,Z609⟩,Z1379,(R u6 Z1921 6),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z777,Z3780,Z777,Z777⟩,Z1481,(R u121 Z2106 121),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3246,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4062,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1638,Z2330⟩,⟨⟨Z513,Z3433,Z513,Z513⟩,⟨(R Z1213 u72 72),Z4140,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3627,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u7 Z1965 7),(R Z2698 u115 115)⟩,⟨⟨Z850,Z3825,Z850,Z850⟩,(R Z1529 u126 126),Z2165,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3309,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,(R Z2379 u126 126)⟩,⟨⟨(R Z552 u44 44),Z3489,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1297,Z4164,Z1297,Z1297⟩,Z1840,Z2482⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,Z1417,(R u71 Z2003 71),(R Z2748 u125 125)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3867,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1546,Z2218,Z2894⟩⟩,⟨⟨⟨Z448,Z3333,Z448,Z448⟩,⟨(R u71 Z1139 71),(R (R Z4100 u62 62) u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2399⟩,⟨⟨Z570,Z3528,Z570,Z570⟩,(R (R Z1345 u25 25) u59 59),Z1880,Z2570⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,Z2043,Z2783⟩,⟨⟨(R Z975 u52 52),Z4022,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1573,Z2261,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u61 (R u57 Z3118 57) 61),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4048,Z1001,Z1001⟩,Z1621,Z2306⟩,⟨⟨Z486,Z3390,Z486,Z486⟩,⟨Z1190,Z4124,Z1190,Z1190⟩,(R Z1768 u3 3),Z2427⟩,⟨⟨Z616,Z3608,Z616,Z616⟩,Z1383,(R u70 Z1935 70),Z2686⟩,⟨⟨(R Z786 u72 72),Z3786,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1487,Z2117,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3259 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4066,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2340⟩,⟨⟨(R Z522 u67 67),Z3439,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u121 Z1249 121),(R (R Z4145 u62 62) u126 126),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1826,Z2467⟩,⟨⟨(R u6 Z653 6),Z3641,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1405,(R u7 Z1973 7),(R u61 Z2715 61)⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,(R Z1533 u126 126),(R Z2169 u122 122),Z2862⟩⟩,⟨⟨⟨Z417,(R Z3313 u126 126),Z417,Z417⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1699,Z2383⟩,⟨⟨Z557,Z3500,Z557,Z557⟩,Z1306,Z1846,Z2486⟩,⟨⟨(R u7 Z697 7),Z3707,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2016,Z2753⟩,⟨⟨(R u51 Z907 51),Z3880,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1560,(R Z2222 u123 123),Z2901⟩⟩,⟨⟨⟨Z454,Z3341,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2408⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,Z1351,Z1886,Z2580⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,Z1460,Z2051,Z2792⟩,⟨⟨Z979,Z4029,Z979,Z979⟩,Z1579,Z2265,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R u61 Z3129 61) u62 62),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1005,Z4052,Z1005,Z1005⟩,Z1627,Z2313⟩,⟨⟨(R Z495 u3 3),Z3410,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,Z1783,Z2435⟩,⟨⟨Z625,Z3614,Z625,Z625⟩,Z1387,(R u70 Z1944 70),Z2690⟩,⟨⟨(R Z791 u72 72),Z3792,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1506 u62 62),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2830⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3295,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2357⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨(R u121 Z1261 121),Z4150,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1830,Z2472⟩,⟨⟨(R u70 Z668 70),Z3651,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R u71 Z1988 71),Z2732⟩,⟨⟨(R Z868 u2 2),Z3858,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1537,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z427,Z3318,Z427,Z427⟩,⟨(R u7 Z1116 7),Z4091,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2387⟩,⟨⟨Z561,Z3509,Z561,Z561⟩,(R Z1317 u122 122),Z1850,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1425,Z2023,Z2759⟩,⟨⟨(R Z919 u3 3),Z3885,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1564,Z2253,Z2906⟩⟩,⟨⟨⟨Z463,Z3359,Z463,Z463⟩,⟨(R u71 Z1155 71),(R (R Z4111 u62 62) u126 126),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1742 u66 66),Z2412⟩,⟨⟨Z579,Z3568,Z579,Z579⟩,(R Z1371 u123 123),Z1895,(R Z2589 u122 122)⟩,⟨⟨Z755,Z3760,Z755,Z755⟩,Z1468,(R Z2061 u72 72),(R Z2804 u126 126)⟩,⟨⟨Z986,Z4033,Z986,Z986⟩,Z1587,Z2269,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3100 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z992,Z4038,Z992,Z992⟩,(R Z1612 u64 64),Z2275⟩,⟨⟨(R Z472 u66 66),Z3378,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1172,Z4116,Z1172,Z1172⟩,Z1748,Z2418⟩,⟨⟨(R Z601 u5 5),Z3575,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1376,(R u6 Z1912 6),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z771,Z3775,Z771,Z771⟩,(R Z1478 u125 125),(R u121 Z2100 121),Z2809⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3231,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,Z1635,(R Z2327 u125 125)⟩,⟨⟨Z507,Z3425,Z507,Z507⟩,⟨Z1207,Z4137,Z1207,Z1207⟩,Z1799,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z633,Z3619,Z633,Z633⟩,Z1392,(R u70 Z1951 70),(R Z2695 u115 115)⟩,⟨⟨Z846,Z3817,Z846,Z846⟩,Z1513,Z2158,Z2841⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3300,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),Z2368⟩,⟨⟨Z544,Z3479,Z544,Z544⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z4160 u62 62) u126 126),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1836,Z2479⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u71 Z1999 71),Z2742⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3863,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1543,Z2207,Z2891⟩⟩,⟨⟨⟨Z437,Z3327,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4097,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1720,Z2393⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,Z1322,(R Z1875 u5 5),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u61 Z1437 61),Z2038,(R Z2778 u62 62)⟩,⟨⟨Z951,Z4019,Z951,Z951⟩,Z1570,Z2258,Z2911⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3104 u122 122),Z141,Z141⟩,⟨Z998,Z4045,Z998,Z998⟩,Z1617,(R Z2298 u41 41)⟩,⟨⟨Z480,Z3385,Z480,Z480⟩,⟨Z1181,(R (R Z4121 u62 62) u126 126),Z1181,Z1181⟩,(R u51 Z1754 51),Z2422⟩,⟨⟨Z610,Z3591,Z610,Z610⟩,Z1380,(R u6 Z1923 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z778,Z3782,Z778,Z778⟩,Z1482,(R u121 Z2107 121),Z2814⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3247,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4063,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1639,Z2331⟩,⟨⟨Z516,Z3434,Z516,Z516⟩,⟨(R Z1214 u72 72),Z4142,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R (R Z1823 u44 44) u52 52),Z2462⟩,⟨⟨(R u6 Z648 6),Z3629,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1402,(R u7 Z1967 7),Z2700⟩,⟨⟨Z852,Z3826,Z852,Z852⟩,(R Z1530 u126 126),(R Z2166 u122 122),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3310,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1695,(R Z2380 u126 126)⟩,⟨⟨(R Z553 u44 44),Z3491,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1298,(R (R Z4165 u62 62) u126 126),Z1298,Z1298⟩,Z1841,Z2483⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨Z898,Z3868,Z898,Z898⟩,Z1547,(R Z2219 u123 123),Z2896⟩⟩,⟨⟨⟨Z450,Z3335,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2401⟩,⟨⟨Z571,Z3539,Z571,Z571⟩,(R (R Z1346 u25 25) u59 59),Z1881,Z2571⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2045,Z2785⟩,⟨⟨(R Z976 u52 52),Z4025,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1575,Z2262,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u61 (R u57 Z3122 57) 61),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1002,Z4049,Z1002,Z1002⟩,Z1622,Z2307⟩,⟨⟨Z487,Z3401,Z487,Z487⟩,⟨Z1191,Z4125,Z1191,Z1191⟩,Z1773,Z2430⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,Z1384,(R u70 Z1938 70),Z2687⟩,⟨⟨(R Z787 u72 72),Z3787,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1492,Z2135,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3260 u123 123) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1069 6),Z4069,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1661 u41 41) u49 49),Z2342⟩,⟨⟨(R Z524 u67 67),Z3441,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u121 Z1252 121),Z4146,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1827,Z2468⟩,⟨⟨(R u70 Z661 70),Z3642,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R u7 Z1976 7),(R Z2723 u49 49)⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,Z1534,Z2170,Z2863⟩⟩,⟨⟨⟨Z421,(R Z3314 u126 126),Z421,Z421⟩,⟨(R u70 Z1103 70),(R (R Z4088 u62 62) u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2384⟩,⟨⟨Z558,Z3501,Z558,Z558⟩,Z1307,Z1847,Z2487⟩,⟨⟨(R u7 Z703 7),Z3708,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,Z2017,Z2754⟩,⟨⟨(R u51 Z911 51),Z3881,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1561,Z2250,Z2902⟩⟩,⟨⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2409⟩,⟨⟨Z576,Z3563,Z576,Z576⟩,Z1354,Z1889,Z2583⟩,⟨⟨Z749,Z3757,Z749,Z749⟩,Z1462,Z2054,(R Z2800 u126 126)⟩,⟨⟨Z980,(R (R Z4030 u62 62) u126 126),Z980,Z980⟩,Z1581,Z2266,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3211,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1011,Z4053,Z1011,Z1011⟩,Z1629,Z2317⟩,⟨⟨Z501,Z3412,Z501,Z501⟩,⟨Z1198,(R (R Z4130 u62 62) u126 126),Z1198,Z1198⟩,(R (R Z1795 u67 67) u115 115),Z2437⟩,⟨⟨(R Z627 u69 69),Z3615,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,(R u70 Z1946 70),Z2691⟩,⟨⟨(R u1 Z795 1),Z3803,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R (R Z2142 u41 41) u58 58),Z2834⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3296,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2359⟩,⟨⟨Z528,Z3470,Z528,Z528⟩,⟨(R Z1263 u81 81),(R (R Z4151 u62 62) u126 126),(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1832,Z2473⟩,⟨⟨(R u70 Z670 70),Z3652,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u71 Z1991 71),Z2733⟩,⟨⟨Z882,Z3859,Z882,Z882⟩,Z1538,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z428,Z3319,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4092,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,Z2388⟩,⟨⟨Z562,Z3510,Z562,Z562⟩,(R Z1318 u122 122),Z1851,(R (R Z2537 u81 81) u115 115)⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1426,Z2025,Z2760⟩,⟨⟨Z929,Z4015,Z929,Z929⟩,Z1565,Z2254,Z2907⟩⟩,⟨⟨⟨Z466,Z3372,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4112,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1743 u66 66),Z2413⟩,⟨⟨Z580,Z3569,Z580,Z580⟩,(R Z1372 u123 123),(R Z1900 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z758,Z3761,Z758,Z758⟩,Z1471,(R Z2063 u72 72),(R Z2805 u126 126)⟩,⟨⟨Z987,Z4034,Z987,Z987⟩,Z1589,Z2270,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3101 u122 122) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z993,Z4039,Z993,Z993⟩,(R Z1613 u64 64),Z2276⟩,⟨⟨(R Z473 u66 66),Z3380,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1174,Z4118,Z1174,Z1174⟩,(R u51 Z1749 51),Z2419⟩,⟨⟨(R Z602 u5 5),Z3577,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,(R u6 Z1918 6),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z772,Z3776,Z772,Z772⟩,(R Z1479 u125 125),(R u121 Z2102 121),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3236 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4060,Z1039,Z1039⟩,Z1636,(R Z2328 u125 125)⟩,⟨⟨Z510,Z3427,Z510,Z510⟩,⟨(R Z1210 u72 72),(R (R Z4138 u62 62) u126 126),(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1800,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z1952,(R Z2696 u115 115)⟩,⟨⟨Z847,Z3823,Z847,Z847⟩,Z1518,Z2161,Z2846⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3307,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),(R Z2376 u126 126)⟩,⟨⟨(R Z550 u44 44),Z3486,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4161,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1837,Z2480⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u71 Z2000 71),Z2745⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3864,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1544,Z2214,Z2892⟩⟩,⟨⟨⟨Z440,Z3328,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4098,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1721,Z2394⟩,⟨⟨Z568,Z3519,Z568,Z568⟩,Z1339,(R Z1876 u5 5),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u61 Z1443 61),Z2040,Z2780⟩,⟨⟨Z952,Z4020,Z952,Z952⟩,Z1571,Z2259,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u61 (R u57 Z3116 57) 61),Z161,Z161⟩,⟨Z999,(R (R Z4046 u62 62) u126 126),Z999,Z999⟩,Z1619,Z2303⟩,⟨⟨Z481,Z3386,Z481,Z481⟩,⟨(R Z1184 u8 8),Z4122,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u51 Z1760 51),Z2424⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,Z1381,(R u6 Z1924 6),Z2684⟩,⟨⟨Z781,Z3783,Z781,Z781⟩,Z1483,(R u121 Z2109 121),Z2815⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3257,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4064,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1640,Z2333⟩,⟨⟨Z519,Z3436,Z519,Z519⟩,⟨(R Z1215 u72 72),Z4143,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R (R Z1824 u44 44) u52 52),Z2464⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1403,(R u7 Z1968 7),(R u61 Z2702 61)⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,(R Z1531 u126 126),(R Z2167 u122 122),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3311 u126 126),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,(R Z2381 u126 126)⟩,⟨⟨Z554,Z3496,Z554,Z554⟩,⟨Z1301,Z4166,Z1301,Z1301⟩,Z1842,Z2484⟩,⟨⟨(R u7 Z694 7),Z3690,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,Z2005,(R Z2751 u125 125)⟩,⟨⟨(R u51 Z902 51),Z3871,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1552,(R Z2220 u123 123),Z2897⟩⟩,⟨⟨⟨Z451,Z3337,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2406⟩,⟨⟨Z572,Z3545,Z572,Z572⟩,(R Z1347 u59 59),Z1883,Z2573⟩,⟨⟨Z735,Z3749,Z735,Z735⟩,Z1457,Z2048,Z2786⟩,⟨⟨(R Z977 u52 52),Z4027,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1576,Z2263,Z3052⟩⟩⟩,⟨⟨⟨⟨Z187,(R u61 (R u57 Z3123 57) 61),Z187,Z187⟩,⟨Z1003,Z4050,Z1003,Z1003⟩,Z1623,Z2309⟩,⟨⟨Z490,Z3403,Z490,Z490⟩,⟨Z1193,Z4127,Z1193,Z1193⟩,Z1774,Z2432⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,Z1385,(R u70 Z1940 70),Z2688⟩,⟨⟨(R Z789 u72 72),Z3789,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1493,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z368,(R Z3261 u125 125),Z368,Z368⟩,⟨(R u6 Z1071 6),Z4070,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R Z2353 u62 62)⟩,⟨⟨(R Z525 u67 67),Z3443,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u121 Z1255 121),Z4148,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1828,Z2469⟩,⟨⟨(R u70 Z664 70),Z3644,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,(R u7 Z1977 7),Z2729⟩,⟨⟨Z863,Z3831,Z863,Z863⟩,Z1535,Z2188,Z2869⟩⟩,⟨⟨⟨Z424,(R Z3316 u126 126),Z424,Z424⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1704,Z2385⟩,⟨⟨Z559,Z3505,Z559,Z559⟩,Z1309,Z1848,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z704 7),Z3710,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1423,Z2019,Z2756⟩,⟨⟨(R u51 Z913 51),Z3883,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1562,Z2251,Z2903⟩⟩,⟨⟨⟨Z459,Z3352,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4108,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2410⟩,⟨⟨Z577,Z3564,Z577,Z577⟩,Z1365,Z1890,Z2586⟩,⟨⟨Z751,Z3758,Z751,Z751⟩,Z1465,(R Z2059 u72 72),(R Z2801 u126 126)⟩,⟨⟨Z981,Z4031,Z981,Z981⟩,Z1585,Z2267,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u61 Z3225 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4055,Z1013,Z1013⟩,Z1632,(R Z2323 u125 125)⟩,⟨⟨Z503,Z3413,Z503,Z503⟩,⟨Z1200,Z4131,Z1200,Z1200⟩,(R (R Z1796 u67 67) u115 115),Z2439⟩,⟨⟨(R Z628 u69 69),Z3616,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R u70 Z1947 70),Z2692⟩,⟨⟨(R u1 Z804 1),Z3805,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,(R (R Z2143 u44 44) u58 58),Z2835⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3297,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1077 6),(R (R Z4075 u62 62) u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z529,Z3471,Z529,Z529⟩,⟨Z1269,Z4152,Z1269,Z1269⟩,Z1833,Z2474⟩,⟨⟨(R u70 Z673 70),Z3653,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u71 Z1993 71),Z2736⟩,⟨⟨Z884,Z3860,Z884,Z884⟩,Z1539,(R (R Z2195 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4093,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1715 u2 2),Z2389⟩,⟨⟨Z563,Z3512,Z563,Z563⟩,(R Z1319 u122 122),Z1852,Z2541⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,Z2028,Z2765⟩,⟨⟨(R (R (R Z947 u67 67) u81 81) u115 115),Z4016,(R (R (R Z947 u67 67) u81 81) u115 115),(R (R (R Z947 u67 67) u81 81) u115 115)⟩,Z1566,Z2255,Z2908⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3373,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1158,Z4113,Z1158,Z1158⟩,(R Z1744 u66 66),Z2414⟩,⟨⟨Z586,Z3570,Z586,Z586⟩,(R Z1373 u123 123),(R Z1901 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R Z760 u8 8),Z3762,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1475,(R u121 Z2093 121),Z2806⟩,⟨⟨Z989,Z4035,Z989,Z989⟩,Z1595,Z2271,Z3097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
