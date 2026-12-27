import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14227767301) (lf 286739) (lf 286739)) (lf 1044931881915957384) (lf 14027432133) (lf 15906726093)) (node (node (lf 1187857) (lf 13422960712) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 188022797295686) (lf 17181909224)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 69825498701915) (lf 3211535)) (node (node (lf 1008894837687255184) (lf 136354743648356) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8412670172896167501956) (lf 130307766132963) (lf 3342685))) (node (node (node (lf 1122437) (lf 16644087928) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 16040714443) (lf 69826572574799)) (node (node (lf 14161191059) (lf 16107315312) (lf 14161191059) (lf 14161191059)) (lf 105015642742935) (lf 119311441764553) (lf 1933500)) (node (node (lf 102814874558611) (lf 12483084346) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 123710025162959) (lf 3326245)) (node (lf 55528357404707) (lf 963883583378350214) (lf 1612349146650951718) (lf 3424615))) (node (node (node (lf 110512261243017) (lf 13422362631) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 132505178579145) (lf 1144046262788145326)) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (lf 434217) (lf 123709622395033) (lf 17249067233)) (node (node (lf 12684861595) (lf 119860995244116) (lf 12684861595) (lf 12684861595)) (lf 5033730115) (lf 9371954918370892693662) (lf 3227973)) (node (lf 8412490009117514285188) (lf 128107132035209) (lf 1925227) (lf 3252619))) (node (node (node (lf 1679533) (lf 16107233392) (lf 1679533) (lf 1679533)) (lf 7583703081) (lf 14698569875) (lf 141303419347121)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559963) (lf 122060489244826) (lf 3416479)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (lf 97926090784102505085681668) (lf 1013431976446263456) (lf 3244369)) (node (lf 819747502366670982) (lf 129206509461699) (lf 1071985919098699946) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 14630469637) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 1695823) (lf 16175177933)) (node (node (lf 663569) (lf 14362484822) (lf 663569) (lf 663569)) (lf 103915996995733) (lf 122610110882003) (lf 1040491)) (node (node (lf 119307280507017) (lf 125356540198966) (lf 119307280507017) (lf 119307280507017)) (lf 12685058221) (lf 53332690001951) (lf 3326223)) (node (node (lf 1306066984232058915) (lf 16643981414) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 47834058006599) (lf 130307766132933) (lf 3408225))) (node (node (node (lf 73735) (lf 1105937) (lf 73735) (lf 73735)) (lf 11611234469) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 12013756563) (lf 17046839422) (lf 12013756563) (lf 12013756563)) (lf 104465886920854) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 140202833862815) (lf 3162411)) (node (lf 88253503491431971867082756) (lf 1477220814650114056) (lf 136904835899593) (lf 3391851))) (node (node (node (lf 237585) (lf 14362001415) (lf 237585) (lf 237585)) (lf 12819243183) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 117110136283283) (lf 100066832859176) (lf 117110136283283) (lf 117110136283283)) (lf 8120606761) (lf 8265118743802991411352) (lf 17249018097)) (node (node (lf 846764701413228692) (lf 128657088397396) (lf 846764701413228692) (lf 846764701413228692)) (lf 15235326147) (lf 1585320401457348688) (lf 3227975)) (node (lf 56627600613411) (lf 8560262138234951729288) (lf 131407546245291) (lf 3449251))) (node (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (lf 1080961229026328720) (lf 186923151433748) (lf 8892402629997261095088)) (node (node (lf 84022336846697872777953286) (lf 116560312827956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911276715) (lf 53332555817045) (lf 3547567)) (node (node (lf 14966841503) (lf 131956025983066) (lf 14966841503) (lf 14966841503)) (lf 125907571876035) (lf 15772459235) (lf 3391829)) (node (lf 2751782949) (lf 1053955576194228418) (lf 62129722712109) (lf 1187973)))) (node (node (node (node (lf 1335443) (lf 15301640197) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 6375989323) (lf 8855504637150434525356)) (node (node (lf 1712273) (lf 15033573472) (lf 1712273) (lf 1712273)) (lf 99517749035156) (lf 122609976631447) (lf 876603)) (node (node (lf 972861642219094152) (lf 136351656640566) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341815) (lf 69825364418639) (lf 3162391)) (node (node (lf 15235063971) (lf 139653681234026) (lf 15235063971) (lf 15235063971)) (lf 56630687948871) (lf 1062977070778040516) (lf 3514795))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 53331750395977) (lf 132507192090799)) (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (lf 3691421721) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019321196232862) (lf 140202699612367) (lf 3178809)) (node (lf 99517413499043) (lf 128107668906183) (lf 136905372803241) (lf 3285391))) (node (node (node (lf 9887797121271134814212) (lf 15033491552) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 14430150867) (lf 1657386792661942320)) (node (node (lf 117110136348821) (lf 117659019165736) (lf 117110136348821) (lf 117110136348821)) (lf 991257) (lf 1794139) (lf 1157564758855909600)) (node (node (lf 4228112407) (lf 119861129461846) (lf 4228112407) (lf 4228112407)) (lf 14161633475) (lf 1585320401323032608) (lf 3424585)) (node (lf 56628540137507) (lf 12175256455500821782594) (lf 131407411962059) (lf 3187075))) (node (node (node (lf 1695889) (lf 11275477032) (lf 1695889) (lf 1695889)) (lf 12148170915) (lf 119311307530389) (lf 1859795)) (node (node (lf 118208171548823) (lf 125356405981236) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844221098) (lf 51133398294557) (lf 3227913)) (node (node (lf 53328528777241) (lf 15033221216) (lf 53328528777241) (lf 53328528777241)) (lf 117111747322053) (lf 15772442787) (lf 3359063)) (node (lf 128104447402149) (lf 5436448837) (lf 62129722662957) (lf 11275378728)))) (node (node (node (node (lf 73733) (lf 15704563818) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 14966989007) (lf 62129856929871)) (node (node (lf 1234000593027235859) (lf 1187942) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 3691307031) (lf 972895731106496662) (lf 2097388)) (node (node (lf 32437539397651) (lf 117660227125306) (lf 32437539397651) (lf 32437539397651)) (lf 8523341871) (lf 123710025195735) (lf 3391779)) (node (lf 12013887651) (lf 118211393167559) (lf 1062977070777794724) (lf 3457381))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 101553310987325458780586000) (lf 140203773485231)) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (lf 991287) (lf 136903762026697) (lf 1153061708313116862)) (node (node (lf 6241394717) (lf 131954818023496) (lf 6241394717) (lf 6241394717)) (lf 401441) (lf 9371954918371161194702) (lf 3522881)) (node (lf 125905692598437) (lf 128107668906181) (lf 1117024664621449384) (lf 3441009))) (node (node (node (lf 1286277) (lf 1106022) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 14698602707) (lf 132507192074449)) (node (node (lf 7822230220957683957892) (lf 11275124776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341803) (lf 122610245066907) (lf 3219847)) (node (node (lf 10805829783) (lf 128657222615126) (lf 10805829783) (lf 10805829783)) (lf 55531042021443) (lf 141302345490593) (lf 3195211)) (node (lf 100616656707747) (lf 120410282221763) (lf 1071986469458690250) (lf 3416479))) (node (node (node (lf 1433759) (lf 12215001142) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 972894631594852500) (lf 2039929)) (node (node (lf 118209782210711) (lf 136351522422836) (lf 118209782210711) (lf 118209782210711)) (lf 855786745484361882) (lf 12839352759550854397980) (lf 3260685)) (node (node (lf 123705863938201) (lf 139653010145376) (lf 123705863938201) (lf 123705863938201)) (lf 7822338331541218279556) (lf 195720318328900) (lf 3490135)) (node (lf 792726454291169416) (lf 7315628109) (lf 132507057873069) (lf 12482723845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228168788) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915941000) (lf 15906513101) (lf 15906726061)) (node (node (lf 139273) (lf 14227767313) (lf 139273) (lf 139273)) (lf 3557072917) (lf 188022797295638) (lf 17181909208)) (node (node (lf 18143619768341) (lf 117659958689846) (lf 18143619768341) (lf 18143619768341)) (lf 12685107381) (lf 53332690034719) (lf 3244303)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 128108474425541) (lf 3277151))) (node (node (node (lf 1220741) (lf 17046683653) (lf 1220741) (lf 1220741)) (lf 7315267629) (lf 14966972615) (lf 69826572574767)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 104465887019174) (lf 136903762043093) (lf 2089087)) (node (node (lf 120407060603027) (lf 128655343566906) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866543) (lf 140202833862871) (lf 3162407)) (node (lf 55528894275619) (lf 963883583311200390) (lf 136905372803301) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 13422878792) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 132506252353741) (lf 1144045712696787118)) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (lf 434201) (lf 136904298930329) (lf 141304358969585)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (lf 13356277955) (lf 9371950412022486253726) (lf 3342661)) (node (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 13355938164705535279146) (lf 3375481))) (node (node (node (lf 918828892453732484) (lf 16643981319) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318524526761) (lf 8043744303020015894674) (lf 141303419314385)) (node (node (lf 47830836371475) (lf 100067638165556) (lf 47830836371475) (lf 47830836371475)) (lf 103916399648939) (lf 122060489179290) (lf 3449251)) (node (node (lf 14966579355) (lf 125358956118106) (lf 14966579355) (lf 14966579355)) (lf 97926681079912863791333380) (lf 1153045214564909216) (lf 3260753)) (node (lf 819750800968704134) (lf 129207314800843) (lf 1941613) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 5436465223) (lf 16175177901)) (node (node (lf 1187977) (lf 14630469649) (lf 1187977) (lf 1187977)) (lf 103915996881045) (lf 119311441748119) (lf 1040475)) (node (node (lf 88520954912905) (lf 12214648886) (lf 88520954912905) (lf 88520954912905)) (lf 12685058205) (lf 69825498701903) (lf 3391763)) (node (node (lf 11208532131) (lf 17046683750) (lf 11208532131) (lf 11208532131)) (lf 56630151028807) (lf 130307766132901) (lf 3440993))) (node (node (node (lf 188423) (lf 1187975) (lf 188423) (lf 188423)) (lf 12684992683) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (lf 855784546461073558) (lf 123709622509721) (lf 141304358887647)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 860289795624386718) (lf 122610245099727) (lf 3195179)) (node (lf 95119098552483) (lf 1477224663142154248) (lf 136904835899561) (lf 3441003))) (node (node (node (lf 368657) (lf 14362402902) (lf 368657) (lf 368657)) (lf 16040468655) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 99516339658901) (lf 102265856147496) (lf 99516339658901) (lf 99516339658901)) (lf 8120606745) (lf 9150593986187843240088) (lf 17249018081)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 1585320401457348640) (lf 3342663)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 130307900334283) (lf 3473785))) (node (node (node (lf 9961593105864873607174) (lf 10200743953) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080961228892078224) (lf 186922681532436) (lf 9445818464107209818288)) (node (node (lf 100615582834835) (lf 117659824472116) (lf 100615582834835) (lf 100615582834835)) (lf 105015911276699) (lf 53332555817037) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 136354072559706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 117111747289283) (lf 15369789635) (lf 3424597)) (node (lf 26940786663433) (lf 1679437) (lf 59930565189709) (lf 10200743941)))) (node (node (node (node (lf 1597587) (lf 15301910628) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 6375989319) (lf 1957999)) (node (node (lf 1204243) (lf 15301640209) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 122609976533143) (lf 745531)) (node (node (lf 972865490711134344) (lf 139650191573046) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341791) (lf 69825364418591) (lf 3277079)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (lf 98530627489893313900199942) (lf 1062977070778040484) (lf 3375461))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (lf 8120623157) (lf 123709622493385) (lf 140754603065566)) (node (node (lf 981886983952629915) (lf 125357748158536) (lf 981886983952629915) (lf 981886983952629915)) (lf 1144019320927797406) (lf 140202699612319) (lf 3359035)) (node (lf 125905692565667) (lf 119310502125705) (lf 132506789159081) (lf 3342703))) (node (node (node (lf 1286289) (lf 15301640199) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 14698586323) (lf 1657386792527724592)) (node (node (lf 6641530511650192507012) (lf 119858042454056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120508441) (lf 6376104027) (lf 3162371)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (lf 15235375299) (lf 141302345490649) (lf 3457353)) (node (lf 56628540203047) (lf 12175328513094859710530) (lf 131407411962027) (lf 3195259))) (node (node (node (lf 1302663) (lf 12080021521) (lf 1302663) (lf 1302663)) (lf 12148170899) (lf 119311307415701) (lf 1859763)) (node (node (lf 118209782161559) (lf 12080431156) (lf 118209782161559) (lf 118209782161559)) (lf 855787295844221082) (lf 53332555767885) (lf 3178765)) (node (node (lf 6509830173) (lf 128657893703776) (lf 6509830173) (lf 6509830173)) (lf 125907840344261) (lf 1053967672365564066) (lf 3408215)) (node (lf 128104447402121) (lf 6241787981) (lf 13429734148749316948012) (lf 12080021509)))) (node (node (node (node (lf 172037) (lf 16107044869) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 16040730831) (lf 69826572574823)) (node (node (lf 10134659219) (lf 15704342545) (lf 10134659219) (lf 10134659219)) (lf 105015642841255) (lf 999917878962077846) (lf 17181802684)) (node (node (lf 10404369013426501156891) (lf 119859250413626) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8523341855) (lf 123710025195727) (lf 3195173)) (node (lf 15235113123) (lf 118211393151171) (lf 196819964190790) (lf 3506533))) (node (node (node (lf 40134926082057) (lf 12214919222) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 114912858317001) (lf 1144046262788374734)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 3691323417) (lf 119311307448473) (lf 140203706269886)) (node (node (lf 6241361941) (lf 136352864600136) (lf 6241361941) (lf 6241361941)) (lf 1441185969645944864) (lf 8265145767599913156766) (lf 3547567)) (node (lf 125906229469349) (lf 119310502109321) (lf 1080992018976014504) (lf 3457393))) (node (node (node (lf 1417349) (lf 15704342535) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 14430134467) (lf 141303419347177)) (node (node (lf 7822230220957885309060) (lf 128654135607336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11584834534455803985946) (lf 122610245001371) (lf 3227907)) (node (node (lf 12819112095) (lf 131955757547606) (lf 12819112095) (lf 12819112095)) (lf 55530505183301) (lf 141302345441489) (lf 3342667)) (node (lf 100617059377319) (lf 129206375243971) (lf 1071986469458690218) (lf 3359103))) (node (node (node (lf 1695903) (lf 12482723857) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 117112082825364) (lf 3080313)) (node (node (lf 6715326495144419672198) (lf 139650057355316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548349) (lf 1826911) (lf 3293453)) (node (node (lf 725166411895472272) (lf 15301656676) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412634141899923931268) (lf 195720318328868) (lf 3539287)) (node (lf 1044931881915957412) (lf 14027432139) (lf 15906726117) (lf 12483338298))))) (node (node (node (node (node (lf 1204357) (lf 14362001413) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 15906480325) (lf 16175177957)) (node (node (lf 270353) (lf 14228267092) (lf 270353) (lf 270353)) (lf 1387141674136010772) (lf 188022327394326) (lf 16712007896)) (node (node (lf 10330320810210796666888) (lf 119858981978166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107373) (lf 53332690001999) (lf 3260687)) (node (node (lf 2617548835) (lf 15704342630) (lf 2617548835) (lf 2617548835)) (lf 47833655337027) (lf 128108474425509) (lf 3318163))) (node (node (node (lf 1351813) (lf 17046741118) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 16040714439) (lf 69826438324327)) (node (node (lf 12013723795) (lf 16644186232) (lf 12013723795) (lf 12013723795)) (lf 104465887019158) (lf 119311441764505) (lf 8523735135)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 123710025162911) (lf 3227943)) (node (lf 55528894308389) (lf 1646665) (lf 132506789388489) (lf 3506535))) (node (node (node (lf 7379382255801213173892) (lf 14227767303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 132506252353737) (lf 1974385)) (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (lf 991285) (lf 136903761928345) (lf 141304358969569)) (node (node (lf 12684894365) (lf 125358553464916) (lf 12684894365) (lf 12684894365)) (lf 13624713411) (lf 1843297) (lf 3162439)) (node (lf 8412526040113757855876) (lf 7969930299079227113608) (lf 131407546245347) (lf 3408249))) (node (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (lf 132503030849705) (lf 1744981) (lf 141303419314353)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 103916399648923) (lf 120410617757850) (lf 3482023)) (node (node (lf 12819095703) (lf 14630568026) (lf 12819095703) (lf 12819095703)) (lf 112713432342723) (lf 1153045214564843680) (lf 3342673)) (node (lf 819750800901554310) (lf 129207314768067) (lf 62129722712165) (lf 1187845)))) (node (node (node (node (lf 1335431) (lf 15033171973) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 7449747535) (lf 15906676941)) (node (node (lf 1319057) (lf 14630920282) (lf 1319057) (lf 1319057)) (lf 103366241173668) (lf 122610110881943) (lf 1040443)) (node (node (lf 720660063086346376) (lf 128655075131446) (lf 720660063086346376) (lf 720660063086346376)) (lf 851282596235411612) (lf 69825498701855) (lf 3522835)) (node (node (lf 11476967587) (lf 131957099724906) (lf 11476967587) (lf 11476967587)) (lf 56630687899719) (lf 128108474179749) (lf 3473761))) (node (node (node (lf 319495) (lf 10200743943) (lf 319495) (lf 319495)) (lf 15906218155) (lf 53331750412361) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 450613) (lf 136903762043081) (lf 141304358887615)) (node (node (lf 120409073868947) (lf 117661166649416) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196298414) (lf 140202699612375) (lf 3309867)) (node (lf 99517145063587) (lf 1477224663142137864) (lf 128108474212521) (lf 3506539))) (node (node (node (lf 630801) (lf 14630838362) (lf 630801) (lf 630801)) (lf 11745452199) (lf 8855446076609906933904) (lf 1657386792662171728)) (node (node (lf 117108525703317) (lf 109962437656616) (lf 117108525703317) (lf 117108525703317)) (lf 335897) (lf 9150593986187843141784) (lf 17248952545)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 14161600707) (lf 12986944728738600452128) (lf 3375433)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 130307900334251) (lf 3506553))) (node (node (node (lf 1302673) (lf 10201735192) (lf 1302673) (lf 1302673)) (lf 12282405043) (lf 1531274456545656852) (lf 9445818464106941382832)) (node (node (lf 118207768879251) (lf 119858847760436) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 53332555816989) (lf 3178761)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (lf 125907840311491) (lf 15369789603) (lf 3473749)) (node (lf 2751782921) (lf 5436448843) (lf 59930565189677) (lf 10201636888)))) (node (node (node (node (lf 1597603) (lf 835589) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 7449862223) (lf 62129856929895)) (node (node (lf 1543675923) (lf 15302008932) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 999917878962176198) (lf 1702429935492874298)) (node (node (lf 972865490711117960) (lf 109963645616186) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341883) (lf 105785658228184424395685918) (lf 3522841)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 98531217785703672605851654) (lf 1044961022799544484) (lf 3391845))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 450601) (lf 136904298930389) (lf 140754603065534)) (node (node (lf 981886983818403986) (lf 13422608456) (lf 981886983818403986) (lf 981886983818403986)) (lf 516145) (lf 140202699579599) (lf 3391803)) (node (lf 125906229436579) (lf 119311039013061) (lf 136904835670185) (lf 3375473))) (node (node (node (lf 1417361) (lf 15301927012) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 14295916739) (lf 132507192107241)) (node (node (lf 7822122132367603810436) (lf 123156577386536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11511308763640348606488) (lf 12765570287955624935450) (lf 3187075)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (lf 8338874188302428700867) (lf 123710025179297) (lf 3490121)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 131407411765419) (lf 3219847))) (node (node (node (lf 1433735) (lf 12080783412) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 118761551708356) (lf 1728691)) (node (node (lf 118208171532435) (lf 128654940913716) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844155546) (lf 53332555767837) (lf 3195149)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (lf 125908377215173) (lf 1876069) (lf 3424599)) (node (lf 128104984289445) (lf 6241755205) (lf 16175177963) (lf 12080685108)))) (node (node (node (node (lf 303109) (lf 16107217008) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 13893198023) (lf 62129856897103)) (node (node (lf 10403094675) (lf 15704662122) (lf 10403094675) (lf 10403094675)) (lf 105015642841239) (lf 999917328870719638) (lf 2097340)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309487) (lf 140202833862875) (lf 3227941)) (node (lf 8338730055520019054755) (lf 927851487757353094) (lf 196819964190758) (lf 3359079))) (node (node (node (lf 79790579942186610048679940) (lf 12482723847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 123709085573321) (lf 1144046262788374702)) (node (node (lf 83417800140907063963435012) (lf 10201382936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120623145) (lf 136903762026649) (lf 17249067257)) (node (node (lf 10805813403) (lf 139651399532616) (lf 10805813403) (lf 10805813403)) (lf 1597507) (lf 9371954918371161194654) (lf 3178821)) (node (lf 125906229502117) (lf 128106595131529) (lf 1117020815994978472) (lf 3482023))) (node (node (node (lf 1417373) (lf 15704580202) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 14430134419) (lf 132507057856721)) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (lf 105016045559987) (lf 120410684874907) (lf 3326211)) (node (node (lf 14966595743) (lf 136353804124246) (lf 14966595743) (lf 14966595743)) (lf 55531042054213) (lf 141302345441441) (lf 3178833)) (node (lf 100617059360931) (lf 129207314784459) (lf 1071986469458493610) (lf 3383707))) (node (node (node (lf 1695919) (lf 12483436602) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 7895918115861830975622) (lf 102266795671606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094074909) (lf 53332690034775) (lf 3326221)) (node (node (lf 1008894837821505680) (lf 128658162139236) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412670170696942895236) (lf 195719848296484) (lf 3440987)) (node (lf 8560081976655523119240) (lf 13758980293) (lf 130307900350669) (lf 13422362629))))) (node (node (node (node (node (lf 1335429) (lf 14362386518) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 1062963875027697860) (lf 132507057823949)) (node (node (lf 401425) (lf 14362001425) (lf 401425) (lf 401425)) (lf 103915996995749) (lf 1540282755446259734) (lf 140754200363224)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (lf 12685107357) (lf 69825498701911) (lf 3293455)) (node (node (lf 2886000675) (lf 16107044966) (lf 2886000675) (lf 2886000675)) (lf 56629748359235) (lf 130307497681093) (lf 3375457))) (node (node (node (lf 1613957) (lf 1187847) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 16040845519) (lf 69826438291535)) (node (node (lf 14161207443) (lf 17046683665) (lf 14161207443) (lf 14161207443)) (lf 100617260679318) (lf 123709622509769) (lf 8523735103)) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833775) (lf 140202833862863) (lf 3309863)) (node (lf 55528894341157) (lf 1477224663142154308) (lf 132506789388457) (lf 3359083))) (node (node (node (lf 7379454313395251101828) (lf 14228185172) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 8265082710607389065360) (lf 62129856946257)) (node (node (lf 117108525670547) (lf 98967321215016) (lf 117108525670547) (lf 117108525670547)) (lf 3557105689) (lf 9150593986187843240136) (lf 141304358904033)) (node (node (lf 12684861589) (lf 14227914836) (lf 12684861589) (lf 12684861589)) (lf 14161584323) (lf 53332690051153) (lf 3211591)) (node (lf 1368103) (lf 8560226109437932765320) (lf 131407546245323) (lf 3424633))) (node (node (node (lf 385041) (lf 17046683655) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 186923151433796) (lf 9445818464107210014896)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 103916399583387) (lf 999919527894007962) (lf 3514795)) (node (node (lf 14966579351) (lf 128657491050586) (lf 14966579351) (lf 14966579351)) (lf 117111478853827) (lf 1153045214162190496) (lf 3375445)) (node (lf 1384489) (lf 981897982156300482) (lf 62129722712141) (lf 1089553)))) (node (node (node (node (lf 1597575) (lf 15033475168) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 5302214727) (lf 15906676909)) (node (node (lf 1450129) (lf 15033171985) (lf 1450129) (lf 1450129)) (lf 103366241173652) (lf 119311441649815) (lf 876635)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 69825364451415) (lf 3195157)) (node (node (lf 12013838499) (lf 136355146301546) (lf 12013838499) (lf 12013838499)) (lf 56630687883331) (lf 130307497435301) (lf 3490145))) (node (node (node (lf 581639) (lf 10201653272) (lf 581639) (lf 581639)) (lf 11879686309) (lf 62128917192783) (lf 132507192090831)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 3691421737) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 837756402579759250) (lf 119860189937736) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196298398) (lf 122610245099679) (lf 3391797)) (node (lf 125905424130211) (lf 128106595147973) (lf 136905372803273) (lf 3342701))) (node (node (node (lf 630813) (lf 15033171975) (lf 630813) (lf 630813)) (lf 12819226795) (lf 8855446076609772716176) (lf 1657386792662171696)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 991273) (lf 9150593986187708924056) (lf 141303956250849)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 15235342531) (lf 1585320401457250336) (lf 3408201)) (node (lf 56628003266595) (lf 1663051) (lf 130307900137643) (lf 3539321))) (node (node (node (lf 1433745) (lf 11274616849) (lf 1433745) (lf 1433745)) (lf 12550840499) (lf 119311307530437) (lf 9445818463007429755056)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 51133398294605) (lf 3211529)) (node (node (lf 6509830175) (lf 125359358771296) (lf 6509830175) (lf 6509830175)) (lf 125908377182403) (lf 15772442819) (lf 3490133)) (node (lf 92919941079177) (lf 5167996997) (lf 62129722662989) (lf 11274616837)))) (node (node (node (node (lf 873787397950718084) (lf 1089638) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 14027448523) (lf 69826572574827)) (node (node (lf 1812127763) (lf 835601) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 999917878962176150) (lf 17248919741)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 8523341879) (lf 105785658223678075989245982) (lf 3277083)) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (lf 118210990497987) (lf 1062975421309026468) (lf 3424613))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 450585) (lf 123709622493337) (lf 140754602934462)) (node (node (lf 1286173) (lf 128656283091016) (lf 1286173) (lf 1286173)) (lf 4228259873) (lf 140202699579551) (lf 3350935)) (node (lf 99517413531813) (lf 128107132035269) (lf 1117024664621449416) (lf 3408241))) (node (node (node (lf 1679505) (lf 835591) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 14295916691) (lf 141303419363561)) (node (node (lf 7822230218758660702340) (lf 125355600674856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1531963) (lf 122610245066955) (lf 3195139)) (node (node (lf 10805829787) (lf 14362132566) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 141302345490641) (lf 3162443)) (node (lf 96218610196643) (lf 129206509478091) (lf 129207851638955) (lf 3277179))) (node (node (node (lf 1695879) (lf 12214255633) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 118761551708308) (lf 15168323762)) (node (node (lf 118209782145171) (lf 131953475846196) (lf 118209782145171) (lf 118209782145171)) (lf 846779546229620890) (lf 12839366271999406604316) (lf 3244301)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (lf 125908377247941) (lf 59930162274341) (lf 3473751)) (node (lf 128104447385737) (lf 7315497029) (lf 132507057873101) (lf 12214902838)))) (node (node (node (node (lf 565253) (lf 16643981317) (lf 565253) (lf 565253)) (lf 1053944579064430763) (lf 14966972619) (lf 62129856897071)) (node (node (lf 12013707411) (lf 16107044881) (lf 12013707411) (lf 12013707411)) (lf 100617327796375) (lf 123709622509781) (lf 17181802684)) (node (node (lf 120407194837147) (lf 125356808634426) (lf 120407194837147) (lf 120407194837147)) (lf 105015911309471) (lf 123710025195679) (lf 3309861)) (node (lf 1351717) (lf 963880284776317062) (lf 196819494158374) (lf 3408231))) (node (node (node (lf 79791760605864921497911300) (lf 12483354682) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 86321931657363) (lf 128653061865496) (lf 86321931657363) (lf 86321931657363)) (lf 8120623129) (lf 136904298930377) (lf 17249067249)) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (lf 4765294659) (lf 9371954918371161129118) (lf 3195205)) (node (lf 6641602578041397330052) (lf 128107668971721) (lf 1117024664621220008) (lf 3506545))) (node (node (node (lf 1679517) (lf 16107044871) (lf 1679517) (lf 1679517)) (lf 7583703085) (lf 14698569923) (lf 141303419347153)) (node (node (lf 47830836387863) (lf 136350717116456) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559979) (lf 122060489244874) (lf 3350935)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 55531042086981) (lf 1153045214564909264) (lf 3211601)) (node (lf 783718705347707014) (lf 120410416439491) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 927837191354318982) (lf 13422362641) (lf 927837191354318982) (lf 927837191354318982)) (lf 6863008549520194945170) (lf 1761367) (lf 140754200363224)) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665325) (lf 53332690034767) (lf 3162383)) (node (node (lf 1008894837821472912) (lf 131956697071716) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8412670172895966150788) (lf 1603340847750348836) (lf 3277149)) (node (lf 1044928033423917192) (lf 15906480331) (lf 130307900350637) (lf 13422862408))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8434e43ed8c260ba44b9868912f21a3c4b08891101e223c4fc8409136e1084319894312e2137c27189750cea116409286b712a61af44bb89b90f861bac3ce859b071e275435082f1040a08b41f680630c1a25ba503c3ff0d31281633a82e509c127e617489730d1225e435b86bd12ee275417489730d1e2584448885113f20bc41798251025601fa4fcc2e912e61a3c4b086750d420fac27049f584120bd24e2c325064601fa1f6c5e50f861f143e386eb0dc21b8c3d387950f72170c2bc864d07da0f441ae89c493e315b433b49eb8c66279e35f86b293af1e543ec87c4936b039c07289b48bab1ef43d142e985d217544bc42e985d2275c10b821911222144407868b13ce25841f283e313c6005c03f812d04fa1d7a2eac89110a2275c10b82e90422203c4f5830700c60f5c03f830311de0b7c17185d50d76059c4fc49eb93ae0ba42e786a08ebf0bcc0b484e08da704b427042e993ae0864428880f13d60ba433a89e312c21a2c4bc86d305e60c84483868b0ebe25e24e1c7cb0af226a637287988ebf270c34e474586ba119a37ac4c50d051b664f887708da7203c42889d704320ba44f189610ce228142ec85f512ea17ec4b78891137a04dc2f1868b12f226a44a9867513d6085c447884f101a0bb4055811d027e1aec00b89f500fe13ec19e845512ee10244a1867b0f861f143e386eb0dc21b8c3b887950f72120424185790af60d741af819f052623bc0d181a700a21bcc37a86d50db21b4c37f87450ebe000c1ca843901c6193430f806a940b275c4f585c90d41280e2ec842709bd0ba64eb82e905de27ac50242e993ae27ac50184e712c21a2c4bc82e90d42172435d42e985d2281635085cd0ced280e4f584e512c21a2c4bc8a030d5e1a72501c9eb05e609d41378907055a23ba4f6c5330a6201fa4f5c9ed12f22244407830313f627ac47749fd816a11a24fcc2ad054a241a4f8c6eb0ecd27be2cb85910b5606fa4dfc6eb137d273e00181a7139d27b64eb82e704322144407868b12c213944f1c46108be005a4ebc9d713da19c44f789e312f21a2c272896093c727bc4eb89ed0ce60bdc17c889110a2203c19289e313f617724f7c9d713da19cc17b82f91122214440789e712f20c94191807f07ae27ba4f6c9d71122214440789ed12f227e44f185e113fa0bdc17a827b04fa27c400b49fd90a222444f6897913f2278c2ed880f13f527e64f6897913ae2244428880f064a0bd417c827b04fa005c4fc85df13f70c1c4de49f99122203c1ed89ef860e0c1403149ed93ae2244428880f0d1625844f683e513ce0bdc13d827d002d279e18389e693db177c4de830705ee279633a84e493af2244428880f13de05044f6812b025a275c4fb89e312f2279c4de89e493ef176c2f0823907fe018a4f6c9ef0282224440789bd13d927be448880f13de04844fd49ef9122214440789d713ee04944fc801704f60bc44f789bd0bb527de4fb8977101e21444b0868b12f227f400b827b05e2280619089ff8572241a4fec9fd13ee25dc407885113ae27fc17889ef13e217824ffc27504de241c15988ee93fb203c448811d13f726f435049f7901e21444fb827b002e27d44fcc891101e04944de89d893ef203c42889d711220bc40b089ef0bb617841ff89f1002e27d409283e300c601fc11b8253033927d64b0868b12f227ce35e869c93e3224442883e507c2258403f868b064625e24f7c16111222144407825700fe18dc210897913ca1a2c4b08125137927b618188ef12c21a2c4bc89eb8d3227a635e82c512ed279e448880f0d16258418283dd00c527964488851101e177c2ee856f0ae2005c096812712c21a2c4bc89e38c7218dc03f47018e02278602886d90de9277e30a897093bb18542ce49db8da6000a4ecc56f07ca177a4ebc56f0ae2005a4eac30313a70b1447749d18006273e02886d30fa21bca1f5c68912f20494096812b1122214440783eb00fe14c426f83df08420f5400b806304f608341788321120e0ae44bb89c78d7a1aca1f5c68912f20494448880f06460fac1ff8063045a0bc413a869d120e270e35e82b912ed0fae34489790646049409684d11122214440784df09f614b44a983eb05e219cc13d869d002e1af435589770cf61f0c3e286eb0dc21dc43ce87950902270c1c18063080a0d521f5c3230bc62244428880f040a0824128821300c6005c1f5860912ea271c4bb89cd8d7a1ad24e3c9530cf2271c240877113971bac4e4c7c30cf5271e19e8953111e25c430a8391071a26e43e187c70dd61b8c3d387b90b8619341e889c588721d5c3e8875c9387178c307823312de09642bc81c706ae0d541c1859f12e12706375838d137f1e742cd49b788a62244428880f137e0f8c20f83df07aa25cc27086890d2225e448e812d024a005c031827b041a0c14178869d0d420c8435e8237120e26dc4bb49bf88a6224440784e509be14c421389790d1a1a2448e8973024a26f435082e70bb926f6301860100c526ee1f1853109bd26e633d8976936f0acc14688ee936b07440e989b3800601ac36b87d50e0126c6380806a935f1a4c48e49ad86920d142ec49ab893a0e0c2cf49a988b6117400b49a781e612624d2c0cf08f1268e06782909343266c4ce82b90376267e16788c8933b0a344cdc2b9058a238a4ccc023013a04fc097806d00c5) (ReplayFast.packedGroup 6 0x2ccc37587930af6178c58f4b33871a1b0c3b8879d0902166c27d87958c261aca39cc6c915611b8614d889d015e1ce44368795110a1b84262888116630d745334b2f953e282a370c8a5113a0a6c3704795897a2294370c67b0f8a1b843ca857b0bc617944508b2d963e2afa595c64d0c2a2262594ca9f0af51ce639c8b2513e62c9e16888a4963b11a458e876c964b2afc44e4b2382ea29da590c29b0af51a6e35f869a963f1afc34c4b1d8dca1e642bd4b1b95760d745174b198ae619da39cc10116311ba6374873896332274038805700a61fa4348868f10fa223418180db01a611c4009809d07d2139258bc7db0dd61e4c2bd4b158c8619b2588c37f07460f1a577c6250b350a6e44e819f05361b843cf8a2b114a2c4443881a515de21d2589c30305252c46047808b03f2080c0e385b11142277444c4b0f912210dc3264b0d886e194a585c08f0116080a515ca2b05352c26312859c960f167444c4b058d9a1a62581c08d011601b441580cf05220434139826d01fd2c062f186a095ff09c413980168bd717ac57ec35f0af12bee1ae846a95f3014c3f4828d052a09cc06a4af7815e0a42558c091011e178c2f28ab095eb0e3444c429b853621c40d28875033e2274577caed15dd2bce1538677032e077a578c6c90d312bbe146830315892bb61378ac495d71af434c429b85362262574c4ad094622041ae888495cf17942bc46d78faa1b5a572c1730e031c040354adb81c2121214dc89d053622842f2861515b52b8e53a83a695b71e540cf808f011615e456d88a50cf61f0c375879d0b3a2b860e381f895b72b6c440835d110a128c25a888911222b7e1c6843715bb19344df87b495b7023c04585b504050a6e44e829b0d121afc454429b85362b662f1869895a3119c4424acf817211aa14dc795033e023c0458579159e22041ae888515a222940fc81c7053616744e5c9cb0f390a6e44e86130c4a22a414d8ad7857221e214dc6b505360b141688875134621b256ac6b309f605d42a74ad386061a72568c08f011616c41014acf811e022c2d98202959b071c2ce4acb833e178c2bd4ac98d122272563c5e515752b16348887c9587190c33546f38de60142560c1a514152afe34488a8956f13ec2808ab6957b02e42344abb86ba15e255cca9f0af12ade26f888c93b728bc2bc46d58daa276a55ac6eb0ee22264559c38d09012ac633788a0955f0d742bc8a2d08cd28fe22c8a3e8eaf1f443ab4aad868a0ff41bf4aab83160a42554c60d0d312a9e50383e6954b00cc01b849d10952a8e4af84a3129d2a8622c84de946b129451a4a9f93ae19ea54ec6e10f12152a54dc1d9054d2a66400801f00362a5e2358a958ed228ae37087c50cf51d4e3a98a2b08d52a4e525867a95231ef43a94a8f8f9619ea546c4fd0a952a2e51387c49513167c543c1c7054d2a16375877109012a0e258868487db18b41f647758f921dd2540c7dd0ee129fe506879294fb12c40678a7b88a211da53cc38d0b351c262b486768dbf01ac36f870894ef10dc2a74a758f3a1f743a64a7394ca204252aca5508d929c63b487d90f1129be21b83ac94db0d0c1ce4a6b86061a82534c12d05f1299e5178a0a94cb007c00e857c8c1718243054a63871a298630d859a94bf0e342cf4a5d8c36167252dc27506420bca52cc9cb0fb51dbe35a876f0d6d295e129807e94ab1dac2a886e38dc61e2a397c7d90e5d294e3ec87948c17182c0314a51941a1e1a527c5af0cfd29361b8847494971b8c3e34a498b6a1a12523c30305e529161458596948717542cf4a4184da0a9251fc52b07c6139a51ec36b08e928ee30780629473128c3414a37803e006c2354a3588a21262519c4ad0cfd28c622984e08edf14dc31a807e8dcf1b9c3b74a2f88d628b63cc8a2b8f7a1db2514c74f144f1f643b44a258fba1f6a511c59b141a1f0a510c7c70f921ee250fc52d093928763a987bd0f951c963e087248e671bac3994a1b86ea0f323aac6e70ea928661c88481082a166a50bc7750f921f7a3a4c7c10e9128561c8848094270e0c2cd4a1188a2128424c4a0f84da0a9a506c7dd0f39282e1ae857c94131b14500c4c30d0527e622884a3092d27b63ab87d10e7927a62ca8593080a0de2358c4250d61278e10c85e093ab067c14946b184ae01fa1f6c6c30d650fae1ff822d00c50ba617489730d1225e41f583ed0d621a7435e897714021aea358c3eb07da0ba44b9868912f21a3c4b0889110a2203c183830500c61ac427183d5138a1aea358c2e912e60fac1f6868912f20b8435d43eb85d225cc34789610d1225e4428889113da0c8c1f686b505d225cc1f5830311de1a244f4897887d70ba44b9868f12c21ac426c83eb0d411ac617489730d1225e442888910d1e25844f68323101e1ac433a89e30f4f084c17c46b185d225cc344897911221a3c4b083ed10a227b419186b50d7a25dc27286b113aa1a82358c3cf05d225cc34489790d7e25d435e868f12c225dc33d87c30dd61e9c428889113da0c8c2f1869705ea08144ef85c287db0ba44b9868912f21a3c4b08891101e0fb4355869d060e0c14031869907fe1ac433a82e509c91ac617489730d1225e442888910d1e25841f689ed0d561ac434e830311de095415189b9855a241a1f6c2e912e61a244bc868f12c2224442883ed0d5a271421084e3136f)) (q (ReplayFast.packedGroup 6 0x285e50b8b3e984f13143424c25964a19ea611c689129128ce2da8a32984308641784c1f84de0bc260ec3970929306e29686ba9833096c5704c17959a0aa260ac38d1827272c2cf4c118b561a023eec64d0f3b1f743ce4c0f8d162502606c3e106a9301e2838482964b2c943e14c0586e616425ffc2f905e205044fb4bf980d61bfc3764b6b81562daa579c61b128d2a9e02f805d0c21293e229869d14620cbe26f82390282281c031432d865e01e419649e980be0184186476f82d20cc2335c291051a051c06a466793d2009c2ca4447888e00cc01a8667106e283c41d86c317660ad44194447981a2bcc361876f181a1b0c5278af3154e18d412486b30a46111c2d8866a954b0c2c34e466b8d862bcc5278c0d154a2a9c31a8249064e1acc291844717fe19ac2fa8bf9121a1a3c4824bf98d862bcc5278c0d154a2a9c31a82490d66148c2238bff0cd60ad45fc4c018d26259a5fcc5f518092ece2d88680954f2bcc3618c0d00fe14dc3598c010d312a966068af30d8611fc29684590d6e1acc552863500fe27160b084e08ccf30343618a4f15e611fc14086670a5a116435b86b3154a271431a807f065205945d94a578c0a1a62333c66717f11a6e01a8a568ccf303457986c30bea18b434d86b50cce0b7c4e285dd001e2a9a5fccc0d0d862bcc6038bf9181718d419186b497f3302c5fc4c0d8a6a27aa605c84d0d1e2172527c4ad149d2f860d2835d17c130262d18598980f1b0c3338c01163d19b6347897c8ccf1b0c6038680888f199c3368609088d301e3618af30d6a1acc29a85370a5a16c45ff8c07064e01fc1608832980f0cac124866b0bea0b04602c8d30d1e236a601c451094611da5ffc65d0d312bce361805300aa023c0488b1f0d3a2ffc60186b30d6a19b42d8830d00de01b4415868306561234244826d15e5300e3618c0097ff1b0c34e8b1f060621d45ff8c018caa1a025ffc6c30d6a0c845fec2ad10f12fe603f89c517f12fee1948bf98a6e1ada5fbc69112b12fd6432807e97e7059424e4bb3976612725f8c4e109c60d441f44bef828213925f6c69112411bfe3e886fe97cf0e345f34beb868a0fa25f4c96b097224ba5f3c59b14fe15e25f2c023028e182a5f1c023004e11ea5f0c467145a15f25efc321055528a61ae83a71452119a5eec5f10af52f6e1308652970f02440458383071a2e1a5ecc275055527064e0876695ff1fa44158afe8ed71f243b54bd7945a15e25eac6bd157d1e5e3e4879697a717d43204bd18bae139a3a8c7c90ea12f3e346887c979b0e0c5c84bcb90da03cc43c4bc98bae0be25e3c06d00a62f16054812e978719ec5e0ca1d074d2efe22c8676977b09b433b4bbb84ea19da59ccb390bb52ee63f4882b15fe19da5dbc5d50eed2ed6048808b105601c41e583cd06ce0e8a5d9c39d002600541a7827f0ced2ec6048808f0c26189433585f511392ebe181832a975b21c42da83ca975721b45c1887497530e0c5308898943702440458a1a974f1ef43dd4ba5871a2e8e21b83a6974304544364b9780de01c45cb4a8b8cf62a2c2334b9f89fa1baa5cec2730ced2e6e3028091011e1b242d1866e9733114424a4b978ad218fa5cac011002a118a515ca2b11391c0e381806a97270e342424b91944619ea5c7c899171b0e343d1c4810eee1ef43d1859a97171a2c454478f8f221e3a5c4c06d1056033c06480fa970f0f144404a2b94562e162f2857a9707023404584bd16ed2e0606e848696ff0e342408a4394861dda5bec0dd09052dee54087868fb71f6c3eec7dd0f692de613782f296ef033c08a4b75811a022c5a64b73913a2dc630a859a93c715c44f14b6f87062ce25b6c08d01160ae4168887910da03cc252811296d72a7433b4b69834a15ea5b3c68f11392d96258886c96c712c43414b618c8217625afc5e30af12d765ab86e38dc619ea5adc4ad0d092d660e6859c96af10dc2a44b558b3a2d4e3ef8b518f921e825a7c61b11312d3607981128ee307442ce46eb871a10dc24087710dd61e1c2a44b4b80aa1fa40c781be953b004400985728ed32a743b44b49871a0d7436cc4810db2119a588c091011601c441580570fd22c423e3c08d01160b44089886c8dc71b8c3e34b4787060f125a2c0e102ea120c3b886eb0f0e152a5a1ca810f852d060368053015604c259fc0e109052cf6036882b014e03f259dc0530fd2028406c4b258dd61dc42414aed8122023c31687998bea19aa39cc89d05361e6439c857b0f261bac3ce8b250dca15d4048808f0116015c3f486c30cda2264309859b07060e3444084b9098a0f1c442886d06fe0d1c05c834910ea2bb433b47398bca1ce44504b3384c2193a3ccc89d0f322afa561c51d0ac91e6614d889d0f3215ec2f288a10b5e22045058ac311091e663c986eb0f3216bc4408b3311311e6633e857500ae01543cc4b31886e2ac627e85488dcb15d402b805516621b9433e85af0f33184434c46e5964a1af459884b9110a0a6c44e85750122023c045805700aa2ac42bd87930f321bac372879d0eda11ac1ab83c707061a64308866d11322ce6309859a966f11840974b319662220259ac2e5025d2cc644e829b166222142ba805700aa2b0c3088aeb157d2b0e25a889105362cd44548507158615ec55a879295872274048808f00e201bc2f187390cfa2b0a59ac29b1132) (ReplayFast.packedGroup 6 0xd741d44cd18ad2164a667c193043533363468ccb85822382664c357151533162628cc4998f09dc13c87d296eb21e44368b75111115fe1ae857e88db0d742364cc58b5219fa661c571041e176a660c00f001600d265fc5690bfe165a65ec5ef086a19325f7c5fb15912f8e0d2857e865f1a7434c832f09c1293e34e86990472114c5f18a4f17de17ec30680630282051c272847b1977107c5f54bef8d3a1a6411c845317c6293c5f7814700c6281c272809d18cd2fbe11c845317c611dc23d84b9080a0dec031834517dd1ebe27a84f313c110c627984308be717cc02887ae9973128c33f4cb7912e215c3804cb588a21294659c0f3092d32c60e581c9136510c62188548995f16542c88237037d32b607982a4995709843284ca9931a10dc49b4ca794e2119a652c5fb0d31328e33982a4994312f43414c9f81ba0a9264ec089010a153a446c88d001e002c006873a80070d8c001874299371a3464cc69312d9325e279835f08cd325647684fd11d5324e274846899230b3c647c2c5118d323664682bd0592238a646c8c705662322645c68d19131a2c48d4c87990e32244b0850f12a53226280850712a1321e4bc895f09fa25b2642c20b0bb9320e29a8537001d106620c842307952ffe10c8bfe990310d4217870098ff31fc46482d3115d31fe15f82bd115531f60b1813098f70ddc2cb4c7984a209540ce45f9843217e42ed4c778bf2176263ac07d083e31ce2f0880b043531c6211841f06a931be03980770a7531b601b8033093131ae20c844c98d3108c1d14c6782c604ba632c6e11129318e2bc877898c310dc01d83aa98bf01e43204c2f884e19044efc0790a8121a60128023052114f62b882710ced14e629e807b0a71219603b80730a81218632b865b0bb1217622a88598ade19da42ac16701f921461b883c4909b059c07f484b93be25ca423c2710cee06441464843851e0a5413881c0808f022c023483f907e232415b88aa907f0b3415a88ae907703dc1524833802209cc419483780be04ba401c18d100520ce064882f85220a3c11a81c0905723fc13b82790f8120a61f28354903312e440bc5a90d09202e2ec822d0bc1200e11481be8a9b15343dd8652802f207400b47e9900e20aa3f3c80310511f663fb87d88faf203c3eb47d590421f523e9c8250fa51f4640c87d08f831ffc3e047b18fea1ec23c8c7ed0f211e1640b87848ef3204c3bc47638fe21d8a3acc7fb0eb11cee405873a8e6f1fa439b47358fce1cd2018c0210061089e0128c2e80ff091411340478042011a021c021008501160108044807b020c01e403f810600fa01ec029007900fe014803e801f003c03f400d801a01fa005c00b00fd005e43080169057212c00b4829908e005a3ecc83b002d1f5e42880168fab219400b47d390d2005a3e8c85d002d1f0642180168f6320dc00b4791905e005a3c2c859002d1de642a80168ec720cc00b4759907e005a39dc84d002d1cde41580168e6b20a400b407580ea005a039c073002d00de01b8016806b00d400b40318062005a03bc077002d00ce019801680a31cdc02840038e6e000a390c7370e4101ae3c2806a8df31ec437c46dd8f621b72395c7b10ec51b6e3e086da8e3b1f0438e46f18f821bc2382c7d50e091ca63ea87588e471f54395471b8faa1c6a387c7d50e1d1c663e887288e2b1f4439147118fa21c420c4c7d9031102663ec80988e1b1f6439a46fd8e761bf2385c73b0e291c1e3c887788d2b1f5c34a47058fa61a520c4c7190311026638580988dfb1c3404c406b8e0e01aa37cc70500d5014637e80508def1bdc02846dd8df20142001c6dd00051b6e36d8002936b00ac4da4b6b81522daa621c56918852aae13b8aaa98bb185453c4a4784de291a0d4c01d035103a601580e883ab00b40ea4393805e0e4a1cac02f07290d8e00f836286c3007c1b04439811210e201ec019007900fe00c803e817b006c05e4c5b8b522d6a617c229185d089e047822696eb12c45ba4a6d806e29b2576c6bf15d91136048844c874700dc1d1439f806e0e7a1d0c03707410e7601b839c86fb009c1be40478062011a227c091089d112e048844a8893024422440d38046034a06bc02301ad035601180d481b3008c06c426b811e09aa0bdc08d02f505fe046817e808700c40214181811a0602022c03100891ac601b86b081f700cc07d40fd806603f20f1c03503c503fe01980fe86f3009c1bc40db8046036a134c08f04d1071601281c482fb02340be41e1806a07820f2c03503c9077e01a81de86ff009c1bf437b804e0dea1c0c0270701070e01281c2838300940e041bf804a06fa618c02318612fae1fe8bea955b009c5564c598b561a1262bc4a90d0531560d681b70439089e113826898a70f8c26f4c5187c61762627c5fb0d41313602083ca9897116424a4c4980820452623c5cf09c91ea63ec87a8988b0dcc2cc4c438bfa17641fe85909883058c17945f98bee17e40314c3f84220bc237fc6ff00d530f6116821c8f93148c35b46fb80a21e1437d47bd94f2251a3d0c38d0f921e842cd47bb8f761ef43c64c3b8d6e184c61cc4fb171930de54883aa8daf1b5c00147418f821d0261ac21705e11cfe3ea873e986716d434046878b6a13143434c31813a04fc06c4c2f831a070a616c041021930ae0ca819305e130a602084c50225))) (q (q (ReplayFast.packedGroup 6 0x144e289831b0d51273e283854890d31b0434c482586be0d644e74821897e19fa40ecde705491ffe05c87fe881b103421c48138d7e1ad2403c15f01f91ffe1ae8a2f15811fee1c687f589fa12023f8c0f905551fb612a86b480b7077c12a8dca80b310ac1e340278a1e120a012c35d1b35008e25a80218d8a1a0a004c6bf0d6d001e27e8482800b0024003800500421f9c0118dd90fa9008e0048007000a375c3d88c09097a3542010c009000e00146eb87b11812016c41287ff0f3e1dcc6ed8821004e001c00280091bae1ec43fa80590046008416087f11b160092013c007000a00246eb87b10fea1fec15282a301ba03cc0e3880705821fc43c2802714ba16c440e405b8ffe1dcc00380050012376c4108dd70f620b0416187f10fda1e1402d88691b3a16d43e0405b8fea0164011802106520094150810d10260442012c05b004200940fc81ff0b6237b26cec7f50ff60a9415180dd01e6071c6f04d8b85420434088815b1027130c0be47ff800e00140048dd70f62378c6ed88210ffe204c6ce480f87c618bc2ec4027804e00840048007000a301c242880f07060e343e084bf079121a63fd87f5054a03746c5880710d21b0c6ce4d8b8fea1fec1528007000a00246eb87b101e63026161879090d3362c24148138d921a023ffcc09102600240028007144e294c3fd85b50ffe0d7450588690f620a0e141846a9bdf18dc29886ba9bdb09241344de98d76195c35b4de586421aea604c027004a376c4108de5103a18146044de58012001400386451bca36746f487629bd72edc2424de9800e00140048dd705821ec26f3c25303bd37960048005000e376c4108dd70f6216ac6f1c2c10ec537864038ddf871a290a6eec4d707cd376e0038005001237666eb8cef858a1ec23fbc56919dd1fd63fb87f51baf1fec4344dd587f2119a6e9c2611a25374619182f099cf12946734dcf842e0be26e6cd2b0079372e12685da9b93095c1994dc7842e0c8c17c4dc5843a0bda6a9c5111aa5370e5a18ab29b831b0434e4dbf82b203fa216c50508590fce1ad83f3074d36f65a184849b77114c23d4db986820f426dbc3910b3536d607384829b67188428886a89b631b043594daf87e20fcc2334dad895e125a6d5c2e3043536a628e86b682a727840a989b09b27090c11287008ff7002400380050ff61f5416282b91b25369e10b85da9b4b05c42a84da38d1e1cea6d0c52713d5367e0b6810c9b3b016c010802503fe080c12382689abb09840e68d5d0b39366e56c85789b33159433e85609b2f0454088815902f93656345873a8ed305d43b48abc9b271f6413687f49b1713ec35b49d186be0d644e847fb9b1620940048007000a1fec6c987b08ff709bc3fd4d939b261fde15687f69b27362c41282750ff71a343fd4d8f883e13926c5c05b00b21af434e8d8b04da09d41864d8b8012001c00287f71b1609bc15687b09b1701640048007000a362c6c787909b2309bc3ac4d8f856e1fda2aac39d093906060c0817b0aaa056c35b4d8b8d7a1a0c0118021000a28246c584b1109a04346c6c15d02f9362e4e386b704ae0cac0b2815b021929ee24f8a7a9b13069c2bd45ff8bfe17f40314d87819e0a3a521ca43090929d653a83aa93670e3c1c889b29b0b0c2418580629b071a3c4c84d81949e1a746bfc699060a0c1c20280629afb13a455e4d7b824a13926bcc343074535de22285669aeb08b417b4d7385e608ac17c424182ae15820c3c241030e081a61ecb7905ee093c61e4d718376164a6b7c6170af235b65998d6b94a61eda6b4c55f0ace05740bd4d67941e0a8c04d831f01f9359619082f09ac70fbc1b049af85d226ba6b0c2e91239357e448800d00161f5a4e7c1a3139d35763ce864e9ab7057c07d4d598b5a01041e44d578b1616342034c738ce631ca6aac00d001e00ca6a9c38909013546011802708f9353e24c842314d93386044808319c1353604d80d29a971b3434e4d49875e0d0c1bd4d47834a2e126a2c75d0871350e29285211981346e0448d1a9a83023404885649477183451d4d3f811a02442b34d3d805e00ac2424d3b887201443b24be386be17bc5f144ef89de119a67bc27719ed34e61ba85909a6f17c432741c98392167269ac4751a670d14698c3fd06f534be67a847a9a5b0e341d34d2b8de21bda694c437071a120468ccd19074d0fde21a83f70c990e161c284809a4f1a444c844a188a2128423a4d25894a11da691c45308ed205e26288169a430fe43264d1f87fa139268ec5930b2e16a41bc4cb5996a221a68dc0870ca132060448c809a332a043a64cb7902a32da68bc1110226050c0be4d1581e612c40894d13886e1942688cc6709c9343e25c8cde9a1b10741f44cfb99f6137a685c4f51a1302ec2344d0788c209e433b4139886e2d5c09c854e9a0b10cc2f3864c9a0709dc680c5710ced33fe01d83a899fb33d42724cfb82c6139267cc54f07e6152a67bc1dd054533d609f809d01a533ce3d789b099e30d2c20e839c99df17ec2cb41eb83d61682676c03d075533ae22c8cb299d321d4005800f001a1ec2658ccb10b39339e228847899cb00343b14ce3801a1f5204ac095090510b6216854e99c30eb443f4cdf86ea11d204bc097090533761b7847499b711642588cb2999b333466cc68d11f5335e1af870099ab23dc30d88f299a7) (ReplayFast.packedGroup 6 0x361605d8d5514e329c42344d81814e21526bfc86d001a003c0058790939f10d427989ce9aab05cc27a854a9a8719d415182a702ca03f2687c14701a52ebe30a88f4961f1adc42a82aa8913231c15a88e28143071c2d58895113216d444085b111422c3c33e85b100aa015c2d586110d3a07c444a85b5110201bc03889c70d6a028423181e5002a06542b881930bc2377433b446380aa014c190830c8143178c037806d00aa0c0c5d781d904da086c14880af014215bc39b80c916362212050c5e10cee0d44050847109ae12242314b0f8bc6184c2ce879f16a2294c3dc857906ba22140118b0e9983023c04581f88a871b042a14c7784be1c02637c33f090100160028d8098db00146bf4bff800a3612561c0051a8529460028d549477001451d45ff800a17fa197c005065d28d60028cc08bf300142fc4a11800a2ffa03ac00500e92196002886493f7001463b4073800a01ca019c005006501de0028076806b001401a49f7800a31b201bc005006d19ae002866a8c17001430543eb800a0faa4f7c00513dd018e0028062937b00144fb4661800a26f232fc00513f5150e048808d158507f60028675006e00c439b8dd70bc6150c3bc8c6f1a1e07f425c87d50cc2005c33d87c514a637d423d83c717ca197c34e4661800a150c3bc80371a1e31bc0fe84b90faa375c2f180311be619ec3e28a531bea0f1c2018a1083fb1e1463787c1146a1a740fe87d51bb612f425a86c90d7a1fa43c887d7002e1f4c1c6843702ea141c5308a510a9d07f60028a350d3a19d46eb85431bfe11ec01a8d0f0ef2178c03a80310cf61f14529857b033e364402e80d10f622da43b181fd0cc209a26c8c0050f0a31bc51a869d0a861de433d87cb174e1f046eb85e30e6e182c4de80170fa2365430a85531bf2193251ac0050cea375c2a18dff08f61f0401b878518de00cc39b8d91028e0a2400b89bd01a61f4451a84bd0fd21f544e5c9cb18b9343e63785431bae19d468784b9097a19f46ff8de30d39343e0028c6f0a86375c33a87371a1e1a7470083b908f62f940a389bd1be13806687869d0a86375c39b8d910b6d378e23d81471bc537fe202837a9b2319d43048be506f611ea687cc6f0faa150c6eb865b0b6e12ec6f04c6f800a150c3bc8dd70cea1cdc23b847506ae10141bd8c6f0c1626f400b8df10fa21a7468787d5153e2b9a687c00500e600cc01886bd0d9605f43e981130d1a36440694c6f800a375c33a8475080a150c1bd835708ee1de42f18037006203340a387910d3a28441e5857913521f2c33d87d50b6a0b343b14a11800a150c3bc8dd700ee197c00b844b0d96155c6ca87d48a8700146eb867500ee1cdc30285fb1476183400b87d107d228443ea8ddb1a1e1fa43e0844918de11dc2a1814309be158439d87d70f0a13f46e5c615171931be002867514221f5468787c11bb61fa46eb85fb0fa2181400b87371476183c01a8075006212d43eb843718de11ec1ab87851b470e345718b7098df19cc23980d1028e1a7433e8269040232ba508c00500ee375c2fd860d07d21cdc51d8675006600dc6d185431b9628441ba84b308f631bc09f84e48a87001403b8dd70bf618341f48737147619d40398c6d08ee04fc0a384e50d3a31bc36085429b971f046eb8605002e17ec3e885e30cf61f2c5d385d51b961e1462e86150fd2193453d8df9886e1f5a6e5c0051bae181400b867b0f9a1e3c6d186790e6e28ec06681470d3a154c3eb8dcb0999368e0028dd70c1a01dc2fd83e90fa219d426f8da29b2b00142ba86751bae1cdc6fc8dff137a18041bd847b08ea00140198675006e127433c8147019a04fc34e84cd09c21b046ca4dff800a19d403b87d10d1e1cec26f83ff07d137e62ba86750c8a375c2f18df90fa22a9c33d87c514a6318c34883570eb211d423d826f1bf712ec0694df9800a19d46eb8737181226f43d88dfb08ee03346fc4dfd94a615e26fdcdd718121ec425d8df985961e426fac3570af137ce00285750c8a375c33a803500ea00c439b869d047237c460489bd0f62070c6fb81471be611ec16483b903fa1d8a6f8c2390cea1844553837108ea11ec25d8de38512034a6edc0050cea37c26ebc6991bb61cec6f186bd1bad378e00280750d4236ac6ed8de3002e19d433980770faa37d423d83570cf61f143e587cd14a617543c78df90fd237ec2ef87d115ce1de41ba87c118ba1e126fdc3fd07cd37e653d8dcb0fad36ae1158daa9bef08c41344df38cea37d423b4ddb800a1a6435080731bb637cc36585530faa37d46914df3800a01cc3508ddb0d32378c33a87371be61af43ea8df508f637e46fb8d8506160ff46884df9800a19d418282e5060e13941fe80629bef33bc3ea4df5851233ba6f9c0050cea01cc03b86d10a8237c62518c6c9bc700140398033006e01dc58286990d422c7c36487d51b2a376c2a08a351bc30b443c84ddb8cea13845028dd9828204ba6cacd950fa5375e34587d29b97001433a8033006e127451a8a1109f61e4459187c09b3b08a410d4c09800a1cdc4de830b18121f546ce82d1051e032c3c84d9d98121f5413682b90fb130260028737137a0c2c4f98c089b171a4c3ac4c09800a00cc01a8a0f0e6e26f4185807300ea1f4c1998d8b051e04fc5238c089b171f4c1378c089aa316d42644c098d1a1d62517c6890fa1)) (q (ReplayFast.packedGroup 6 0x1b425488890d9e0e343d185530d8a137c70b88a88dcb17145cd88948b8b2e1c339806f00da01c402b85750dca22842e28ba918ca15c42b787370192026c6748ad50f3216c4438881d055e21e256ac07100de01b42e28057170e15d45d48c650ae215bc39b80c919d2027444c84b91102128c444838d096a224470e86710b962bec2728793111a2a043fa47998122023c58545c58dca22842ba8b870122022c02b8e2f0b8a220425685af15a9171637288a1170e171439c8889113a1b944508447157d171637288a10b8a2e1c33e8091011e1e6437288a10b8a2e1c33e86550d311b3e048808d0952159461c88888b8b226437288a1170e02440478ae911121ce41c68b110c2618b42e287a3115219bc28386cf11212c46048808f16292ba637288a10122023c5748b11162b17d43344b118dca2284048808f0b8a2c2e364866e95d31b944508091011e01bc03886c9088e2c5256acb11069e0f1a372c89915aa1b9443a86450aea2e1c3398671011a022c037806d00aa01c402b8ae90d321a742f186110b96171418185710ade302458588a9138e1ad427d832b1c3614ec34084e501460274086881d17523542585c6e510ea2ba434e8af586062f3a574cad5111222642ba8b870122022c02b867d0d961af444888a9169e141c70487df16a2298453c8383110212e471783c695ab22645c384ad110212a4448843709462214258886d0dca21d4574879b0f1e2bd47198e230c26186c56a88a895d32e1c57486e510ea15e457ac5e30d321a8435e8303179e22a2372c575170e023c045805505021b94585857115ea070c57485790afa178c0d288710d3219f41014b0b913a0a6c5c24af59112226437282810aea015c2b78af5110238741c68afb00aa014c34c86a10d961af444888a9061a2d3c530850716a638b257dc57100aa0a042ba81c3170e19c4037806d00e2178c2e5857916d20d744388885198212f423d8cf5161613940508b8b11192bd62ba8b8709722c442da867d10e22b645b446e58aea2e1c02b8afb1752221457a8881095a1314444886d01721b942b78b110b6a0b1c4384af580ae2e1c2ba8afb175222143cd875506ba2eb443684b109862224448843715ea0e9a5d6c057170e15d457d8ba9110a0d743cd86e7159d2ea633884b91c3a11ea57dc79b0eaa1b9c3c98a0d050215d45c3805500a631942b8889903862ea44408afb094612f425a888910da22441c684370b3e0eac0e3803b198221c257dc05305022ea444080af15f622125d4c4c50972036a5c3c0570ce22e1c44284750692389c1bd88951752228423b83570d060244045806f00da01c444c8e350ae21cdc0648ce90d7a22a455b8e090fbe1e5c5a8857d14c206945d64e358d062f565ea889c975b0e0c5d64ba98d921a0a5c3c683170e1b244504b879c4e22543418b871752220444c8e339c661b2c4484e339c46186c7184ba980ae11947138e2f0d062ea4718c6bd11512ea655b8ba90baa1f847044e2f86920dfa5d4c09101162ea41e24e09969e1a2444e868d1c5a21f255bc67101220234037806d00e2015c27d8e090ac222244488495092e140455b834f111a0fa4270857101461cda5c3ce27112a1194341867100de01b403880570bca227436586bd0ae215bc44888a911321cdc1bf8b4f170e29842ea87e10d1a21f471684fb0a021b4c4464e2d8ae215bc39b86730ce201bc03680710d521a2c187888d025a2f242724b878ce20e0c5c38889093203dc07688791c570adc4364ab78ce22ada714c12d09c9389e34186bd115238962b48ac89c4710dc1ae8e218c9a387e6b585789c3b0d241bd4e1b896a12fc70a88851c3322041c6835d090215e452987729bff0d246ff4e178a1e223270ac8890a463502708c08d011601b44cc4d53811a022c0894cb19502354a4ccc1150226026c07f41519132209c048808b01021f94704867b0f8a1f2c3e18a270baa289454089991c2a22047088885090612041c1838f07222e1c1e583570b5a169423588711142025430d86a902a232c270aca811565384623f8bb50b4a0dd44508b870c3626fa704c5071122023427d80910ac1266644a8e091122141c44a8e09011a022c4cc886d184a03740894e099c1234fa4ccc8950cf61f0c54087c5144e1a8c23f806d00e222442a08e131c2226641ab8b8709012666080867b0f8a294c037806d00e215e42f1868b111a015402b86a1146226641818cf49c2701bc036807100ae22142408b8706ae0dfc5568467068e13a426f888c9c2311dc037806d00e2114c707c68b1119383606784769c1319ec33c8e089c170f2c6bc83cc9c131f0c51287cb0baa1f145298091011a022c3668561114213ec30d8a5d14c21aa41c1838d170e0c5c4408357079615f40c287c3144a1f2c2ea8575104e024404680810d9a158445085b909f6186c52e8a6103ce1aa42898391063201ac39381d4983f0c0c60f4d31935a34c240ec81d054d381e10c85de9c030a4414681471c013816137828d06030bfc18080629c0709c42b68291051a164c2ca8147080a380611c80629bf309ec13e87d89beb04940a44df188a237c26f9c56d0b2d37c625184749bc7118422f87d89bbb09bc6c34ddb8d3a1a64183860a954b2a943304dd790f20034005800f0fb136562b5856d0fb1364606480d10261363e2298d8f1461) (q (ReplayFast.packedGroup 6 0x21a43668a1a82a7009c32188950b8a229433788850ce201c433d87c514a6054c4408415141612640cf849301e62b423a3cb1f1151192615c88a489271714452866f0ce621b4165887502ab0a4404d866a82a71714452866f0c8619ec3e585d502a6009c02b8e2f0ce6024404583c50706124c2cf81c71aa621b4153815482a7054c32185c5114a009c3388495070619bc048867b0f9617542cf859b00ae38bc0458071082a0f341a78497196603b443c8737039a15c4438889d0b661854450441389d222320a6c4fb004e190c44a85c5114a19bc442867100e219ec3e28a53029a22045058415092a104c28bc4ab15d110561a7839c8827009c3378643112a1714038829b099e15c42b786e50e6d053632188950b8a229433788850cf61f2c2ea87c514a60e9420a819f029a15e41ac84130a2e184c337864309f6009c2e280571c5e19c4048808f01160f3455b849711522bec35986bf15a9145e56280268a2b172c26f441389f6009c23f8643112a19c441387e50b3616741c184130726061424a874705361b5c2b8856f01261cda0a6c4150c8622542e288a50cf61f2c2ea84fb004e19c40a6859b0706127424a84af053621b42b8856f0e6e03dc0aac2bf10f105363218415112a15dc2e288a50cde221433d87c5144e37542e288a50cf61f3c37487cd0f1e1f2c2ea87c5144e13ec0138671029a055220ac5c5114a19ec3e585d509f6009c338841502ab05542cf44158c8617144528895165219bc44289d706be19ec3e786e90f9a1e3c3e585d50f8a289c27d80270ce205342cd815587062b1424a415390da1714593414d8486054c0aa814d082a22a455b850d094e224220ac5e30d420bec58f88a10c920cea0a9c4150bc611fc3378885104e0234045808113621be43c18ac5156e22a428a8517163e13a4450846902a602bc5d04ac58b8a22941f9c4af15d1054e33788850c86225404087e50c8e17c43d78da513c1009e32188950b8a22943378885104e02043f288890cf61f143e587c314a6289c54885d515022864013888114162aec1ae838d15660894233846b0b36167c24283f30276090c0a9402780e22b5c32188950b8a229433788890cf61f0c54087c514a6015c71786710122022c037806d078e0f1456280dd090613ec58288a1145615c4013856f0e6e2234585c0a309c1009e24184fb0122023427e8027112222a43608564960b190c44a85c5114a19ec3e28a53160a1a642f185f516412c1635f86cd1152141c4484afb80de071c0cb859d03be079430985b30542228435d8a5d11512b5e1a783a2958b190c44a85c5114a19ec3e28a530ce602340458ad1054e0a940cb8de70b662284515856f0e6e0b44162886d158a21d2568c5c515ae2292562c0c1021919be2e288a50ce201bc03680710cde0d24562847715a215c439b80c3019219a44364ad195a222242e28b6d11492b46562866f06920d5c2e288a50c8622540a888a915a215cc0c8819715f62c7c2f18ab895f7190c2e2808f01162b560fc85b895a32b1423f80570c8619bc5da8e1c93af19ec4eb857c958b190c2e288a50cde015c70e84bb15d11b862fa8b048cdf190c338847b112a11d437085710ade1cdc061886d0b8a2294038806f00da0324334c2cb19d1190e02b80710ad215ac1f4889d1132171445286710122022c037806d0cd22bec26f888d1616190c450866f11120e8c4e58881078e0dd42c388850d3213a456888908cdf15a45858643114201b403780710ce2015c2b583e90cd22bec26f888d158a1f7c2e288a508fe19bc56a889095f715a444e88990b8a2294596888916ca160458a88a115f6272c43885ad11012d962b58071165a0e8c44484fb158a1f7c2e288a51132015c2b483e90ada1cdc44e867101220234045806d0c86228470488a9139622041e383cb06ea161c434853b0996139404e80a302192cb627d8669158a1f7c2e288a50ad201bc036807108fe2c2c32188a11c1219bc45488910a5a223456ac4e916da221250dcad5114119a656287df0ad22c2c32188a10cd219bc44888890f161714452809101162cb427d8b5705a2220443684af14360f346648884965b19a444485c5114a15b42b587370ce22cb424b80ed15d12cb633488890b8a22942b6856b0e6e01c43728ae985a221b2337c569113a19bc6a08e1515d12b462b4889d0cdf1b0455f46698ad601c423f83a30ad22c2c32188a10b8a229444c889d0122022c33d87c50f96289c2ea8c5d11020f1c1ab837515a1190e048808f00de01c430286690cde1afc3214b0b8b022c2c4508b158ad22cb444e4b0b91321714452867b0f9617542b4889d0c2a16740e38585011e022c57d81f910e12bee2e282cf11492ba627d8ad59c1222a2562ca4b0b8a19ec4524a95825a0bda3ccca9508d11b9633884af01da1552367cdc30cf51716338806d00e2015c5c385c5112a15a42b5856d113a0fa439b86cf110212b425f86e50a7613940968ac48dcb171444a8569113a15ac038867100ae0fa4037806d09be1a3c44646cf8b8a22543728b970f3222a436784fb138d1b3e3cc88a90dca22843678891086e171444a88990ad2227430a8b870d7a1a642f1864d0f721efc5a8878f18ba153c444817516c91e662e28e2511291b3e2e28895113215a444e86e51142185402b80710ad60fa45c3867100de) (ReplayFast.packedGroup 6 0x229433d87c514a61a84565828c965b06340e04a1394260f12593cbf900792c8625d8476962b033c23d4b038432176a50fc459143d00964528025110201c4037806d16060ce2588ca2708cd2c1e0ec82a2960705444488ae910da009c046806f00da01c434e82cf10e22c0c44282b910f209b433b8b07185a0a4406e80f3035a22243e3888d0cf62d0c0034b0782a22244047808b00de01b403880af051607e433d81d90f8a1f1c5138c9311192c161368493052206b43e34b038976033c6244025914a01bc03680710672009444286990bc62ba4436808d0116033c08a84a5104e2c0a012ca9f00492bee01e86ef0f5e119a574c2d115d2229257cc08f01161a0434180a103f12ba60a688a90d7a1a6435e8101004e1a0434182c3059a0adc43a887110f20284507826d0cee122c59e4ad7804e01bc02a807100ae1a842ed85d90606086c00a853d08b20f9a39bc45d08b61cda209c41311092b560c2857a95a317943274ac58bca2ca2413c19f16510a6e5a986a8829b0a6c0a68827113105360a88891029a222428388a5113219ec14d861b1142184c312889d16221f0c5408481071a22042d984dd859e21c20a9c35f151505360a88891114a19ec3e6878f029a21b40ba8ac509b905364528153029a03cc45284af094a2204442835d0cf61f14513846b011a022c057810c90fb06944eb44dd829a1a34568887c85370a6c18a887d029a0c3c13a80270cee09d4351802700de01b4038868b0d12223444e87c704320be426e85df17a6278a55bc1c503390a6e0a8889111322adc452829b1112141c35487df0f2e1dac3ba8b5114f2166c2ce8383038e22040a886a300e201b42a08889113202440458ad5110a12e45da83c50b6a0d5c438857d034a0b345d54ad5910205444488507029a15d4037806d00e2119460380dd1c26283c2628ce9058621b214dc29b02992b460138bba959309b41514ac582a22244037806d00e21164228888d110a1404274854a8537009c037806d00e21a3414d4ab7829a0544448802700de01b4038867b0f862894354868d0d16141c43e888d11122ad613a8bbe950b062c0e04a1b8be21bca413c61b11421b245d8414d90f2053415a88708f8f118422f87368f07117433b414d90f219240a688a10d122274372c6c90cdf17d434c414d90f21924322815111221a8c2ba8027011e0234045806f00aa01c43728885029a1e0c43684b1022a19bc52488811132190430d8e230bc6179444e85db0d420a2c1818ccf03f11e0e15b8878829b21e471585750dca22140a888911112141c0f380810fca040470884c5110210dc1ae87830ece1e1c3da874d08ce153c1d6814d007a17c43d786ee8f070544448850715691b9643c86d30dca0adc43684bd1c211b96047808b00de015402b8df108a2128c601837b002a0d0c24c8b89038607940fc46d389722922121c243136119be046808b00a60454089809b01b119a612e8c768c870e34542874c8a87283c199451788be19da287c4610da5124e01384e10cee09bc5e343f384f61cda0a8c5430d9a1b2c45286c1011a02440a884fb0ac20fcc28b888887e7023404885430d96229436086cd02a213ec2b088a91142009c037806d00e2015c287888d0926225433d87c514a628ac1f98885096e28c4259845309be0f941bd847b177233d21f9c5430d962294360806d00de01c445486430d421a341f9887c8c87150c36588a5011a024436086cd02a213ec2b0806d00de01c424988950bc61a5c32184c110da119433d87c514a615ec0cf8af90cd1190e45286430cf517161f284de8a8734fc34c85c5114a150c45482d110da130425b8881110a19ec2f187c514a62aec5f788948c871f144408a531575150e34c806d00de01c42a1888d0c8622542fd8b668c8717144528d3f0c8612dc57446439132385434c85e3012202342b284fb1a7e221432184c11c31190e2e28ae91149171634c85e3012202342b284fb1a7e12a425f88891102171444c8ab30eee17543218e1b1129190e1c68b9b0bf62dcc45045c59a7e12d444284a91112130c43684bf11021a642f18091011a159427d869d0b8a22541ae857900de01b43c9879b15021b9c2418b3f08d6037443c80b910ea0c0c1988a408b8b22a44408889173617ec450889d0c2e2e3a249c8a9159222a45e78c4f00de01b403883f386060ce61628ce882a322a4450867b0f8628940a88879062e0ce20a8c67b0f8628940a883f3111219ec3e18a810f96175424180dd062a21f418786a704ea0aac0e38b0687e7228419ccb4f0d51054628b8150853721f413a868b177e22320a8c091011a01bc03680710ac2054444485191c1d054e15c87c705a22f2a013c0271131053619c8b0c804f17144528ae902a617144528643112a19bc442867b0f8a294c14d88a907e6178c58f88a1145615c42b78737092622440a6802700de01b403884af0dca2204296841316b90fce32188950b8a2294337888502a619ec3e28a53004e2aec1f9429b8b8a2294337888502a619ec3e18a25029a382424988910f9a1e3c0138d5505360fce1f988808537124c4488643112a1714452866f110a054c33d87cd0f1e1f14529814d01021f945058abb08620a6c11285c10be5124e32188950b8a2294337888502a619ec3e18a250f8a294c0a68027094e220455d85e30d32))))) (q (q (q (ReplayFast.packedGroup 6 0x5462c38dfe814306646d54091831a3672047c0a31ab501c6012800d0016003c3c2406f8146201a036c0250d3501560068a34804f06fc2cb402580e201bc036805519d20b1416188a510da009c4408025102e2252045c5050901015602a88a509ba009c4408025112a023c04581bb0b5a080a02bc0f7103901560128895004e22040488871102e0b34436403b802206d43354027804e0a243a38027051200ec57a86a08077009444a802717361cdc452402780ae028445481511122228421b803b06ae226430d802708a2014c44440279142028445488990c3601c41d2803b14da054401288950926015c34c86d10d420dbc448843706ae014c44484a3004e300a029c38d074e26fc3a64027804e015402984990cee2ee404d83f3061907ae13d867680af00ec02b83a506f20d141a3801302a2224444280a11152124c450843706ae009c037806d00e207ac44686a10cee01b40298b3513c907ae28084e9194e1522050c49301422bac45240a183d6124c050889d0f8e00ec1d2802700de015c1bc8015068e0d142ef8dab0ced1f1e24986a083d722644508151112210dc01d8357004a2254013836f0f8e07ac44487dd871a2f0a3e3c07100de01b457f83388143124c35088a109262bac45280a111310a1e0b78ae4814305444488025112a10dc01d8357004e015402986151b46222433d87cb174e1754655859d038e0a1c1b781eb15fe0282143c87100760e94047808b00ae0de41a3828703f1124e4508493114a1f9444e85e302a2224421b867b0f962e9c59544938fca2f5401288950076162434040a181420c32209c46f0ced07ae2288676807722640138025112a00ec2c88289114207ac4528151112210dc3f2889d0bc6185415ec64d15261ee20f5c027004a225401d85910fca227455f814d8d7a1a02046c4370c2a1f7462e403b804a2254013814d11120af445285a30b5622844388899071a023443a8597036a124c2408025112a124c1c68151112210dc037806d00aa01c43bb877515022a442ea878b075631740f58b570076227410d886d04de1c245c187c70825124e0a8889100de01b403884fb09fa22343e3849290eb054444888a1086e178c3f2889d18ba2d443dc8bda811b0af4452814d1112009444a85a3114216ac438889910ea22a41c6802700de01c404685970fca227431f8615138e13ec3d1408d804a22542d188a10b5622641c680270b16200c0468a0d18ba2ce444e408d82a22244012889511320e342d188a10b5621c4038806f00da2d2c2c58055037e00444018437004e023404580530e9a0eac01d886d03d61e943838481090a13f406e888d0cee114c06c810c83d70544448838d086e1d341d587b5004e317444e85db0c2607ac3284875871a054444884370c361ce64df87b519550af60a68889004a22540138899057a228439c89c9141a317444e85970fcb00942fd88948e730af433c83a50b7e009444a81bb0e6f01c4037806d06710b4e13a832105450af601288950b4e13720a6c025112a009c0a688a10b46169c452887105120b2416982bd10ea21b443c826d01e619242cb818b10391926136857f81e60a9a231c01101a50a260128605112905360a688a5004a22542d58871056a21c423f82cd16e90556136866b02aa004440e414d9526054433c8645029a178c14484478da21a62144c14d0bc6009444a802700de01b402a805300e21a842cb82870cea116439b8b41036a0634674830d05660be42318878850f009c037806d00aa014c0388677050e33a418682b3177621e20a6c7b902a2224421b864d004a2254309802700aa014c44c8615113a17ec2ed8c4f0b2e2b5c0c6830d05c61cdc33b4091804a22542d5808f01160242050c27d07e502460dd8202810312f43424025829a22a401286bd004a05344548081088e222457687390d0502060128289004e19dc45080810142024434140a19142020405080250aea2ba443684718d061a0426285ba8143053445480250d320a2401386770d3a2ba4436808d011601b43418681021a12c405080a701fe118c1514081851200942388ae910da054444880810fca2e0c3418885098a22041ae84370c920a440cf857f0f36294c37387550f6e119c1d68bdb161a13cc27a803d04be34aa324c15111220094574886d029a22a434184c5110210dc5c1888506ba1a6434e8471015e0a2c2358af90eda21c45d38bda88e3178c2388698851328ac3248289160205344548025160a2c6e35e8682960b28ac32480af15d221b40128b83110a131458d88808c932ba44368025145609cc324808d011601b40868115096203fa515c07100de01b46748bfd0c930154029826d04ea0c3434e8471804a05347184025914a01c4037806d004a0ce2048c471167500960a688a90c9221e445280250cf61f0c54087c5144e294c35f88a115d221b40a88891004e01bc036805500e209b433b8b3d0d2e0c0c5828291015e033c442846b08d20d5c1ae84e91102223422c88890122354c15282a714561ab466785da8123024404580dd020e2d1c2424b05967a0534454864910f2009c136867715d221b445280250cf61f0c54086bf0aea05444488091011a022c037806d00e2015c145810d022a03740798889000e1214241888d070613ec229845f160a131c1bf85b9078d2cf6324887904da) (ReplayFast.packedGroup 6 0x25f23e3c29b11b21f1c4c24b55930e26343128b549d2f238474ac2c111f53a4e73984e49d0f39fc7438e749d230fcc31d84289d1f3a3473f801506f239ec1fe83f30c753a362c6856d04f601f400a84591776137c27083d505da0de40ce85ad03c53a2e4ae850712ed3a267398d8e9d0f146c2234e858a0e25ba741cc23129d3a064aa895b15ce256273fc5311ceb39d473ece7309c539ee00a837907fa10041cf84289cf31f1433d89110562230a5fccbf911f139de26f845306fe0df420083af085139d61ea8cc89ce70b843504e71860e018a737c51f02b615821dac3b508020de2736c2b3054e375a735c06307ba27ea582c301160939a60b2815f05f1399e12983329ccb057c05180fe9cc7045462c80468b8b117c2e24e618ce2126424b8423082938ae0068e2a962709bc5894e5f88a6363c5f584e49cbb114c34e86990bf628ec0a081471b1e13945f5847a9cb701e403d863e9cb319cc1484e57826a39562528e0c9ca706dc14a4e5182e605d46e64ce7819e339a727c1410265393655683c69c9314dc7244e4b8d7e354a724c53500a9391e6a385e51ad9391613b80729c8704ac03848138c6a204a720c1db055538fe1938329001d38f60ed82a89c7711ec08384749c73154c23a4e378a4e36c2719ce250a6e38ca71ac00f07362ee2719ce250a6a002a3f8c3290fe138c63a486f69c5b1a646a88d4a9c57002c00787d29c4f109c0b482570019389607b845d09391c7638e86f69c370f945a74e19828a05ea70bc00f001600343f44e15840207fc11782689c2709b444a4e1180c60ddc23a4e0f896e11da704c1b50521381e19382a297732ee422d849c9c0b0444086813d02fa157435941198a3e04620cdc5dd0bb2066c10d4e038c4a2e326decdbd0cf5302e60586b50c662282700c30314d60a3c065860a9bb7376c2704dff88a628c46edc4df024a0f740314dd58ce2178440581989b87117c23087849733128c5cc4c3f860a30fa6d5c4b90d09369613680249b3b0b4415c88ae9adf0b4445f4d678d221a3c48d4d659a86076401a4ca789d20d746538ab09ac70674146821f8456087a6adc1ad0519354e34e86991aa318245e14d4180860f1210ac215001933960ec85be98f73394184830b18f533966728d3f94761a8269bc2f702c204c268cc2a70665339633a80d10525338e31f86ba999f19c42cb837719931a84660c30719270c140314c838d3a1a641838a3a98eb31d44a84c7b8ce2018c63bca3b18f531d6345895e98db01ec62f4c658d7e2f3a620c95b0c2a255a61cc6cd179d04d6228813517ff0ae4481413588a204d45fec2c511d504d6228845708aa1fa433a8bfd054e350c0678bb102692ff60ec8135859e2342055c4bb08ea0dc423b863d01560d9c3d880cd026a04bc633832f00f601e426f8beb0ae2198410785db17fa23e436486bd0c812ff62b8867704ee2fe615c88e297eb0c1410682f096732ce447a40ab81562f525f7c29119192f96317863100152f560618b20804b00947004bd3804a3812552c02515492f3e0128dda979700947014005804a00125e3c02518d92f0e0128bfe958700945614a51804a294251dc025147517fe01285fe865f00941974a4f804a293a2fcc0250bf128460128a1093f700944fd400d804a0032005c0250015003e012800e977300946414bb5804a2f92305c0250c150fae01283ea808700940214045804a0112358c0250d61018e0128062937b00944de4661804a198232fc0250cbd2ec633a845508ae0a440d68032975f033c0a28d870cea11da5d6c56b0ada1f525d5c23705252ea6012800f19c52e8e01285310a662fd25d0c6b5100e0aaa5cdc025037635c42ca84051c012e5e18b8994860300941804b8f804a19842ed4b8b892a127425780fa9713009422f806307b2137a5c3c025060e0c14170806307ba138a5c2c025001e33925c1c42115412dd604d80fa96e705a46204b6d9a3212125b3c47708f612cc1bd4b5596aa1aa214dc61b053629725b2c3170d512d4e012800b001e30225a7c5df0bb2094410d4b4b84be34da5a3c025001a002c0078758968717642ee85711683093c10d4b3d924a1a4c4b446fd804a2a9434c46d78f4a1c1c2838ab2890f0e3462e8bb7090d0f8600a83e10439046601283dd00c6047c27040b393c21b5c05981190df92cee07b82aa9367057c4d94b398d1223ea59ac16913892cae1ae83a6960b049417b4b018d1223d257fc69311c92be634888f495eb0ca41938ce8886707340e881a886b710cc1ad83a695db01042654ae98c661aca572cccd11c92b5e2568cf0957f08d41784a938d1a239251acbb70b3928ae1ae8be693cb247c0d288ca93930ab416088c89367028c097483b804a1adc41d86b2915324d4452c35d17452286012800b14a1227612785e0913323dc5d788f287f7105c1fd844a912b076c151489182fa05fc0a18041022122061938880911314d4442c6370d65220631c86b490f30e341ae84371a322aca43ac2570c7d21c61e483cb08020dfa436c249040120ee0b286b0904b0104101480784aa01523f2c0f9092d015601280548f8f17946b745ed8bda36223a3c279107518f6012813f00c518ee31d807d0c791cde00e88248d3700bc4d944dd84ea359a249c42718e90fce2b88e0686830d046b1428984ea35920ccc24d199d)) (q (ReplayFast.packedGroup 6 0x3b1464288371de2137c24984271c5e01845a14837955a20dc00784e506fe19c473ec061169d321612b8c85168539ce0f18e730b1a3c547498f190d321a841708305060e397c03183fd06e60db473e84fb0d5e3ca41994f2f945e1f4a796c50f1e1a137a78cc07d049e09247618beb1c52139403a82e1024a0db478c4f2b8016107c7144f298b062ad478d8f271c5311847144f278fa61fa43e887c11c061e12792c991127a26544c589cb12bd3c8e4cb88fb0596231267fc93711b626144ac8cff117d3c8624e84950962023a78fc9271e3b1a344cb4f1b87fa0d141bc4e939d26349a78cc23b00c53c5e346891899ff0e3467f4e939d923a4a243c949127e24044958947116a121c4a54f1580f62fac7624f13999a24a2749c1e31d263c4c22f84611d8601cc1954f1389c2137c0b08beb1e2301f41954e939ce6160c0f18e930cea117c2308f0f806a3c2e01982a69d2719dc27084df01523c32739ce931ce63c2a786cbeb068a01da785ce931dce114c72f86991d7e348c1dc8d3309be1abc6934f0584da0a424f2c9e511c93bee5f3898a9def14ac007800b13ed3ba648f868d13053b2e499890912fa25ec4aa848711753a4e0f18aad1d9639f434c86af1dd21b2c7494ee99d962ab477b81e306ae3c1473e86990d5e3b14368851b1df63ba2782cecb155a39f434c86af03c61b34749cf0508be3a4a784ca811e0f1a24750c9371d422612782caad06fa0ee4781845908c22192781c4e5025a3c064fb88649dff002c00b4efd8066207277dc00f001628ba77cc1cd13b93bde7658aad03c63b0c7494ef5858a3bbe15689109d97078c7778d27155a3b1477988371d953bce29884df1de3117c2308076906f003c005883706fd3bbe55681e31d86137c7648d269dd3265c54f8ee89ddb05044d94d279a4e1a34775c6891245349e69389289dd3260c4c88ae713293b960cf81f89d7f027475f4ec388be118403a4e7b8932150255bc3b708020e02319c3af06860df20f1c63303c63b9c0068ee5156e078c739ce731cbd2ade31981e31dce00341278257156e15b42c685db17d6397c73d8ec2890f03842434ee782d205845184ab7956e3b962b88ed2956f01e40f18453002a004472f812f1d7e017c75d837a83c718cc00a81e3156e15b42c68edb1dca0034095816909c62fac1ee821906f2176c2d286409dcb09ec1298ee38426067276dc323064a003255bc1e304f618cc00a837f155a0df402f806107720ef473e8169001a01b41098edb0b6a29ac7688ab69db705a4006831d0646084c036827b002229ac06c8ed1033a07142d98edb01fe0444770cd9d1dbf244476ec2b711853b6e22c851909ca1b44170869e9da319c47494ecd8572244a763c689131939be48082b5119d344616788e083c7005400881e30ce2160c1bf8aad00be344426f41e38c663b1c1db83bd07720d5c766858d0b5a0dcc2d485a51da22fac769800d1cde05a4769800d02c213840f184469db33334646892683c719d4769800d02b6059476081e3033a083c03186a11786051c76bc489021e39e45138c91129a2b3c4614ed5924e0b2c4584ed384ae093c2ed4ed19d863b440b4800d00da093c0ce86751cf61392768c4e3023e0034036824f033a19d426f4ecd8c663b1c1dc801506fe2ab4762805f1d86004409784e31d9a139422c85411da21b2c3414ed18d421a6436685b9035a27a2767ce9f132d3b36008812f1d97138c764c6af0d313b1e00a837d06f215b42c6805f07fa3b0e7618ec582d205842714ec380220034036812f049e139433a819c9d830ca4193800c9d7f04fc0974ebd8ada09dc33b4e75835a067252fc95f1316297c49e46339cea18cc03d80111d12363a75dc3b908ed3ac62bc891e9b4710dc6d14e9b91e623ac47a8c5d11cd39d6319807d00f6005473a856d0b1a3a6c1ea83e31a3a0de41dc83bd0b5a3ac275ccbf712313ade4938eb58d22263a758c0110d422f0c1958277043e06741508eb11d670444089814301b13ac66488eaf91863ab616188f89d570b0446d4ea991e63a9e16188bc9d4b23dc16188c09d3718cc03e807b1d360cc2751c3b9075e1252750cab312b13a6e319807b00222bbc744c12f1cf705043504e758c6601f403d8aad002200541bf805f025e0cc4577c53109c51f1e4be895512f624cc1c68aee8c673a243e380150c6616bc2d1837c8c671f1c00a8e750b4a169c1bc83fd07e618cc5358e7b1d1b324474f4e7b9922265a73bc67b131118ce2d285310c663a3473d4e758f8e00541ab837f155a0df402f806107e60ee41de85b31d2619c473b8e750a363a6c53581c49d3701f4350827b05be06740f182a11b1a044c5358e9b10f93a7e344898e9d371a24747c8f5058622fa43ec87d11f539de29886331ced21f64cb88e110fa260a3e3ce890f8d3a1674289549d0f25c428389569cff26544ad850712e91f1e7438e7f04f6005418787c70ada16a42c683791d1e0ff427d852b07e61a8416f819d038e3a6c74f8b550c361aa43ef8b511612168449b838d12b12d565aa895e9d3f262c74ec68913093a6e4ad8995130e263474886250f453a464c3838d12712d5649e89951322372c4c547c79d0e39fc13d8015061e0d5c1bf8aad06fa018420083f3075e16d474884fb1d2619c453586a1038a0b7c0ce81c71d2e2d543e38e998d12) (q (ReplayFast.packedGroup 6 0xede348897286231aec74484e285b7114c120858d0b06078c6f783b70b5a0b6c2ec84d70d750b6e23086751a62201c0068b8505463d5a08bc24110d2116422984610cea1a8417d8b1f0b1a160c0f1835700f214cc7cd80731bee3e941bc85bf1e3627a42ef84e3040a064c08b8f750e1a249c49d8977131225744c98911086e0e3418883a705b61ccc3a6470d8cf61f143e5870d15223e6414880af03f22a5c01c892b14de252a7ccc91d1f32241a7d2c6a10b5a0dcc5e18c911f47237c7d0c2c111f1088e32882230c993e7e45a82cd119d2b8e49d8977131225744c98437071a168657185a09f3714cc03c807b19c53e5e00581231f02018a7c5c8ff121e242c48689cb12052f0621b838d178134b647f8907120610dc6964a23871a288a7c1c8ff1566242a696c8ff1a5a242a7abc2b51bc53b565e286769cf719d40ee82aa9b1f251c49f8ab3125534c633a8c791d8520de64e888e876f3c6c4d68f8f00190ebe76a88e484830ebc03c82410ce2114c55683b70bbe0244230807303260df41de86a11cf616e46fb81f88e3b1c740d44559952e04ec54543b7875e39ec693807900f6078c2998ce2875f0904229837f00c2017c55684610ce20ebc2ec85df1f222d3a1d7c24108a62ab4230837f00be04bc2718f971a4e09042298aad08c20dfc02f812f09c613ec1be83bd0772116433a8e7b03c60d5c298817d1d6e0ebc06a8f5f13310ebe33d87c50f86294c5408e810906037408782a51b39090673d83af19f634cc1dc83b70d321564368851f048213822acc3af19f62ab469983b91a4601ec5f583dd0d420ef45e1853309c2055c0af811319e90ebe73d81e31eae0ebc7c585590d421a6469885530a36348c7b7814707ba34cc0318bc3077a08c411a822b0b7220dc7bc8b8f1ece19cc1528f831e3d20de40381f88ab30ebc73d81e306fe0df4556805f07720ef426f84e51ede16e45e289b30a361a6452885591f350ebe7ab8e7b03c616dc1dc83bd075e20dc35083711a461a646988bc31d7e051c368830d1b1e1aac1158f79171e19cc7b382a51f063e7677a88f89f0733bc5ea8d9c9ecf026c019483786fe2ab402f84df09ca3dbc5e2812f13663e0c0088531106e18e47b3817d1f37043c7704f9986220b6a7cbc51d1a4d3d5e7ab8e7b0b6e0ee47ae837f155a017c2728f9596d604ba7c9c68912193e460978215084e138a7c7c5d904a2177a7c6c68d123d3e2e28e8f4f09be13841dc83b7155a15840ab8d309f131a344924f878d1a24827c2c20b1eda01d27c1c37f155a017c03084e519f626cc6338011093230bc2a085dd00fa086a7b6c1d70339317e26f83e308ee34c462f8f6c9f0318e410585da9eff04a40394e4584f239127bdccc300c5294644a8a509ec71aec74484de9eb306dc1464f4b9dea2fe27a0cf4b1cbe3d6c23b4e8988422faa73dc1e31ec62c7c76c8e7b1e8216cc02f806107fa0df47a784e51ede33ec350811718ce028c691866f05f627a45f28f590aa6066c2ee807d040a15042528f7b0d1a3a227bdc929132e244c33d83110f8a1c3416d4ed98ce2114c3378aad10c139ee7b185bd075e0ee40f18b1f0cde1a8432b86cd1cf60dc46918bc31ede3db40a3830d07c6330c1158b8f0ce63dec2a0807902ce077c1558ed89cf70dfc556805f00c2137c2728cfb0336319c051807d1cf53df634689269ef7126404d89f69ef315c410a85da9eef15c410785de9ed7047c0948f6b00c53dd60af81290556064c0394f73856a375a7b8c4990cee03dc2b880329edf137c7ad84e49edb1384698863d013a3dae66180729ed33afc1494f67955a20dc2ee84e5049a26cc1554f65922a246455989209ec72c7c6934f618cea0a8a7afc2a5054600cc0ee88a09ebb397c6918f5b82c63afa7acc5bd1e0a07c41544f5789be3d2c5564a518016294402a82aa9eab14ac29784990e8e228467b89f69ea70ae477a88e29b7f04544198dbf02213d4618a891e9e9f34cc26f4f4d801604ba7a5c4df1a623d2603d8bea8c2f3d2430d861713093d264c3862513193d1e28d84289b8b0c7413a8dc49e8b0c8c298800e9e8708442ef4f418b4e16cc1bd4f3f92b2141c4b94cff9d9e19ec3e58a910d1233fa79ec52d189538be1378e2e9e773b4c1088f398bb6177c79bc3e30c813cd60b288a09e6724ec4c4899312ba25dc21b80529e6319dc29e827300e53ca61d78c4a9e3325e44a788fb0ed2231278ac27104e627da77bc68d12293a6e74d88f69dcf095c3594ec98d1a253a744c8fd11620afc4934e7382ca058403982790159347e29e807285bf09dc13c807683c739cc0f18d1f0b06313c182830705be018c1fe85de9c5f0c041494d1f83c638bc22986a1060a0c1c1708d1f00c538be0f18e73155a3b442ef82df0d41124e2d7864085db17642ee867105da13920f1ce730926160c76981e31dce38bc7698a311d263a220f1ce730926160c76981e302d238be71786989d77116477b41e39ce6124c2c18ed303c617144d685ad06e616a473e8e930faa313c5e18c909d271184629800a9cfb0584039846109c126b678d8e7d06f1124e73981e309263b9c4d686991a6238be35783309a63114c26f84e11a663afc75d49ad83c639cc2498ee708a6095c7698c85135a34c43398075077211dc75f8a311d92114c23b809b04a60a9c1964493955a) (ReplayFast.packedGroup 6 0x28408781e31e5a32ec71487d51f92160e43e87b083e7043c050858303d607ca55bc4df09c20ff409280628f230c5c48641f3821e02847968cbb1c521f443c88c6503e51e46050810f1e5a32ec71487d10f2207ca43ec033006a0acc15487d88f23043c0508f2d014a14b409681250fd21f5400b87850fa2272c3e0837306fe018a319c10f0142376c1bfc3050d4107ce34487d2839b08340ce410f81423f240f186710cea114c230810f039a0df455685b503e60fcc7c787b1006a00cc03b80730ec60aac1578dd683e70734229837f1f92043c1be85b5077a0ee402f8aad08c2116433a81e303e61a6436587911f4e18ca3c8c0d902fa045407e8633854a168434488f511b60abc48645a191c223ec157891283e72bac08741cd88a6043c23084590cea19c405081e306ae168c2d585a91e3607cc1f985d9135a00d43e080331b861fa400b87630c2636a4155838d0fae378c21b81cd0b4107ce338810f08a6163468e805f08b216a478d85ab0b46118433a8fc903c60d5c34c86bd0cfa1b2c0f98937130a25644c889731952185c02941f381b218cc7d381f28c6705f473180fd03e70a943448fd4821f114c7e48357021e0df40f98b1f1db216cc0facc911d3e21f20f9c0a10d421a64229810f155a118433881f30bb2177c4d686ab18bd07ce08785b90142114c3198aad156e118433a8fc903c61e445cb84470c763d547a381f3001a089c0fa81f104b12e5e7e4867508c2043c0508791172e0b4c7a54b978b7207647a547918faa1ec401a803300ea01dc0398e6c876b2e5c487410f8142114c08783b91e36116426383b50b1a11641cf8f5508c219c461c88690f21317e17384e286f324dc4c28a7912b1043e2298fe506f2100422c839f1e36163423086710142043c61c88691eaa1e462df89ad0c763d1c0f987d50f823f746e143119fb6005a0f9c6750ce23b8a087c4531f9211847f2837900be03641ab81f30faa00c43f387b1006601cc54b80b902fa043c3c841f388b2114c05086991f9211847f2837900be03642008f1b0b1a0d5c1f981f3163e169c32b8047062213ec6c68c5f021e037467f87c3192239dc49d895d132e380c4c74cff89f62a0424189590d12257a62fccff1e452b8e7c189028623011c22c845308c203641cf86750ce2138c214812b1f1605f407f810f107d07ce2298f1b01420fcc22c86a11f9211841bc805f01b219d433881e306ae16fc223831118be05f417c819d09b2071c0f986bb022a184c571867b0f96175474d859d1fcf0b2c45e4fe581423f8e1b98cc89fc3086417c4ecb9d9625fa7efc5830ced3f7600b87e91fb7272c3e84ee3801a075c7714fc994d60282188c12b0a660c427c5c00d03ba3b8a7aac12b0a3e138a62fc2e704260c445778c5e9e8310dc1c68b6c9dc73b8c0064c5f8a6600324d6c3f300ee124e2ec8f8f0c8112267c589108143078c0508fc9135a1a64350867d0d921b2c24989e91a920dfc1bd84531a463d042da8f6f028e317c20f80631eaa12227ddc8cb055e23f27aacf55185e15046618e4502ce2072249c0a10d3219f43508bc307fa3f5c4d680a10d420c2c5e183fd1f720c247e4837d0b6a124c33b8f6f1f763962249c6710926349a4efc07d13bd3f6610d85dc9faf114c7b784769f233d9c40e44938b5e3e3c7e585d9169e177c230849300f63e424d6cfc90142160c2d589ad08a6397435083770cee19f45e18477013e07f413b848989123f5434682ad11f926b605085a90b46160c7e489ad1a4d3f564708fd3856a244a7e8c4531ede397c5f5807b1d7d3f3e4868fcd856a236a7e5cf8f14062d827e4caeb01413f1e46c82c111e53f161368f050cee3eee0c8882e9f7319d42728cfb178936a63628da884831a444a440a18142349c12080a10d423eec2c18fb90b4e26b41bb8f1f0d422f0c7e1cf331f831a347dfc2c511c93ee634c86a11f76160c2df886107fa3ee27dec2c311613eee2d683731f732f0c6488f1e9f6f116428c84de9f6b1a3448e4fb3896e3832793c00d00163c9a7d8c05511420aa27d7c9b309c11cce23087329f5b028c0194c31924624544908c3112493e9e0b38fa69f573a2c4cb4fa98d1a245a792cf25132d3e9e0af84e29f4b147c27181570ac93e6e09e8bc49f33033423b4a0387c6280a7a6c91d0a0e2462799c2c511f53b5e136828c935b3c6c1bc89ad0bb2177c7c7805f00223e4403d86409dab05045e2411787c6146c26f40a18482160c0f186a1163e045c0508f9b014a050476a4d29924a1a444c64c3198ba2462052c4e109ca14c45f540a1822e0904350869910d22c7c2c18357137630c427d85330a5a1aac33b8f790bb2176c1fe822b01422f0c0318075028e051413c80a51dae34a47a989929a533d4c49d8977131234a44ae4ed786ae0ee41de83750b5a3b5a618c117137609043508869163e160c1ab84e109be05041fe89b300c62f0c7c0822b1e9a2e3c0ab86130cee3914618839d143e3d4c7994c3186ae0ee41de83750b5a30c476b4e7b91be2bde15a891085b70ad4455411784822c7c350858d03c60d5c33a845308b2118408b82db1bb20c4427d8e7b06f227a457b898f127626244ae8dcb13252bde33d87c31502363c57b8a969eaf255c59f88bc9cf716b41b98bc319223ada537c69112311cce33a82ab00aa39ec01a470d923a)))) (q (q (ReplayFast.packedGroup 6 0x40065e186a09c870bcc1788125200130d62fa8ddb04220c144ec8a950f0a15c413d880f186a390c17b4fff8d1a232a6b0c68d1ac117de2fb80391ffd20a62b78828a00b072c314859ca0070fe42bc50018422018a7ffc5f71ff13ff6017802d0b3d3fee2fa8ddb04220c144ec8a950ef215c413d8c21101e369c17b816100193fe61ee84069fef3fbc3448d530cb61a3453589229feb114c259847496bf0d5c5af8038965b08a45964ff38f5e05cc2a84e2d8d9a38b2208c4111b713fc620280389fdf1a247f6c2c511e93fae6dd84bb19e93e4646b8b591211189616782d1115507ce49086251245043e0f9899715d23e442b485fb021e165c79c8f329f233e446934fe1819236ea7c8cfe11f2206ec0f98997060609bc76b89a09fc307cc7f04fdf85a223127c8c1f31a393ce67c88c4e83e707cc7be8ae91e7217ec2b4859703e63f7c0dd8fc09fbf2ba479c85fb0ad2165c0f98fa18bf61a846488f91846a17ec2b481b517860f745a74f3983e6349a767c58b0d413a364c6897319521932731c2c51d3531fe79c8c7e94471a3473141f3821e18342c58bd303e5181603d851f17e107ce08781f30bf6185c2c086050b5a3a3455a8ecf0d12261449b867b14462562746ce9f0d1223d4159890c8c0b043c2fd8e8c83e72ba4302810f03e63e442b48597037a06d45a78c4f07ba2f0a7c8c605021e349a0f9c605021e2ba469386050ad2165c0f98698934b12ec4d24f6381d600ca79fc26d0b2e0a442b5856d1f213ce60658294934b114c4d24d1980b634640ee8f38876312741d8849699db1bc46764f2788b22ef2783c4531e0d3c8e6f18b9d0fb13c1e068847a9da3048c270418f88b215a42cb86771006063c13c89d90fa934660c9805a95d3162401c4a2f9bb6138c33a85cf05ed169e795850e8aaf3c8c77942dd8a622ba2087c039021e15a42cb8a6b0d3207cc7ed82c9189e0c1c03183dd1c5226b2164c235189d07ce2b485a70cae200c2ed410f9fbe043c164856b0ada1f4c0f985ad088e143c27d851916a90b2608789971fbe29ac47d81f30b5a3c9455a82b3122507ce087899711c229ac16488fa821f3a7c7ef84471e7e16b40f9856b0ce229ac3508307060a018c16e82e11da22cd427083d509f61464793831d021d0b7633982dd0a1e13ec28c810f1ec60a9216ec56d0ad628ba0f9cfdf0c2e00e42cb82dd131234642d681af037224ec34c84470d420c1c03185570faa143c27d851903e5346616e88df14d63e822c1c31f063a003216ec0390b2e29ac7ef86171e7e16b40d781b903e21a6422386a1060e018c2ab8583061e0b7468c84fb0a321aa43ef87751e0d34662878e7d00ea00cc68c45838b0609f47f4c4610ced3d8e06e8c251aaf1a244ac455788be3d8c1ec85571aad3f9616788da9fbf169c7ef8fe191c20b3c4cb4fdf9d3e169c79fca6b19213c2678486891e7d3f7613d82f904b204ac0064a9584fa2a527edc45f07ca0d542ec842509253f2612a86409f170e5c1aa4f6988be3d8e27084df024a0f640314dfb88a611ec6fd8474877f15941df85629753002c5d44df984ea37e26d3c6311b4d30d67698c34957f2afc0df4f4799e212722aac00f11421552796c47508f6033c2664f2387be01da781c3df001d3c065bc82f7049e0872771c56b0ada00ca76cc45f001e04ac2734e77927a25e468989949cdb3a644c14e6392461a244944e0391a2255c5ac89029b5301d431f4cff928610dc4954c9384de0a321cfc63b073e10a4715800d00e2357c70b861717ea1f025c6c0370066126a501c8cf1292251472388e893eb233415a88fe933f0c144fa40398072004c22f834506921ffe35084e519f619dc1728dd88fb714ac297800e8b43243c15888c0877b24dc46d88f512921ffc45f41f59bb23da20f9cb8d12b9078e350836b1925043e7a98ece81b30ae44cf40a188be33ec5018f8f001d00e608780a10d4200e41828ab680731a840fa81f3021e02847e481e306ae13ec65d8e2909ca33ec09282e505ce0c1434c86bd0cfa1b2436586771fbe363478081970c760a8c01c852b001a096412d826b0b6a0ba41de86891316036449e43bd93222434654898d0c2e19443ed8b6481b3260c4ca84370bca185470f865080730c1403180ff00720df406c83bd0b6a04442d086890c6623d201cc3571a460dc46878999007233fc6d48689127a257c6e589948f8f255449989830f8e1b5c4b74da9930e262c4b88935086e3c243a683ac99ff26144c8893712b225cc30b8bf58dae29e2319c90d056222fa0fac6330d4207cc08780a103c633fc18383050d32018c35e867d0d960ff478141f38d42078c05081f303ea33fc0878fc917e933fe1f984db0cc92fd65fa8673179238a43ea87b1006a00cc15582b30fb12f2633984db1791308613d8c2097eb2fd462fc3fd19812fd6272887d85ce177a332c27b1fc107d631981f399fe317c43e810f01423f240f18bf509f632ec2728cfb03e616cc3508bc705ce195c33281f5001a14ac68e8ecf0cf63c243e14d1d9e66265a0fac1d704b107ce62f81f31f920d5c0fa4bf5814221f413d810f03c62fd267fc0a1021e078c7e481f310fa317c67f8cbb19f616e413d84470a362e5a67fc27b17eb2fd455b4c5f963e028408780a5025621f413d81f31f92078c2dc8f630a622e5e5288f4a90fb) (ReplayFast.packedGroup 6 0x2ea410b82f70cea09ec27283e500e926664cc8f851426178c32f8c191f0d2c862298b209833043c0d585b70b72209c33d861b00821f2c5d385d50c9e306452e4a138356284c2234ae18a0e2d92509cf8513322b842f1865f14252b8608781ab0b6e13047c289990b72010435280391aca33047c38ae1061a05e40a3811495c319ec11882350f9617545708a5c9f0b1a940d58f289e6f0f74660499983562664795c6d10d392666352810f035616dc2dc8f291e2a1a842f1899914273e1c08781ab0b6e13042dc8041142619ea721c0cd1a45284e30d87c50f96294c5d385d50c9a10ac509499982f2017402f84c10082049451785190a36147c4cc4a138c362d7c5094999822626644508275063a390a794c2c511ed3c5633086a0988f180c03f8263171e177c2108640971b116460e46a58d4a3a7c35281ab021e16dc37e86d11b4e39ac7be4a238dfa1b446248da68fb704946238b048d4b06ac5c686a514460c0c69346a5821e1f6c0d585b90b6e1a946d3805f2002178c413830b1dae3b82745c30b051939ae02f90010616017413781251ce22c14517824f0432146c28f8b528d4b31246d38a2317863fc45e1843f0606312402084c1078a39ac20385e30d2e209c3528c6908be3ee47b782909cd70f541ec83a294471a842f18827051a09bc5114da78cc200e46c7cd8f0d41312626080cb02f231226c7c6fd17861a5c6b2c43f1ff1323e64786a09abf09bc661c30314d6323e1478c4b819619823edc10f035616dc2dc87db03562e3636886fd15a6349a3edc7db094e14647948ff48fb711642538519166e3edc55687db171a2efc6258a9d069e15cc0c8866a971b11642538519166e13847db8f8b07ba2f0c80086030cc218f40918293035a2e324eac3dd178640042f18603165218f44ea47db88b2129c28c8b3709c23edc3ed8d27060629ac092828d07fe06dc03147db88b2129c28c8b3709c23edc1ee8bc30fb618f41474c3580a21e0427b4c1d88be11846b24be5843206725dac57103392e1e16288ac8287050c0a2828e966f307478a49fb8d1a22c23edc1b708b23e2c78a9019004a00442b88f7719863e1479b46a5887e157a331c4bb1c190bb60e08191031a401a0d5c1ab132e3ccc33182ed1a4d198e32d81ab132e0c0c799465b8d3a196c35041cd84f6073232ec27b05ed196632e90170c1517ce12782f28b7b137c59b84e288871a7433786990c162ed40a08e5f1b7508ee0078d5e835706ac11d8e9e87f32a7413e8676847706ac6938bcf0cb629ac7f741ab835608ec7be42ed8bea00e480086fd0cc63fe211dc5f50072402c7fc86630d3106ae35285bd021e06ac11d8f8d0bea00e4805805f00c20f747fc8e2907e619643bc856f1cd508ee11d8f870bea29ac171c2c511e508ee2fa803904761a8434c8dbb0cc6051c7fc900100c60c147e0423b8b8216cc322823b0d1a1fe443d8915122e19ec1ae8b2f0f8a15645458a5307f22aea11dc5f50072110c33d87c50f961f0c3e68a53144e1754540878f106e17cc6c784590a5e27ec11d82e30c622f943ed87e68477017c1ee823b1c521f9a171c2e31ce20bb41f287e71e56085c6608a948be7110c6b08a650b82191464b85f30bea1a7e535901c8be71d1455d8a0b09ea17ca171c6730bb60b8c35044438bea1b342218cc10d3d195e18282111e8619cc17b41ab8d4a16f42d9810f035625ec499867b0f862a045598da712a906ae0d58f870bea30d43388dc30d32086432b85da835716cc64785c10c8a1b8433d87c50f861f345298a810f1e299441b868d1ac206ac48a891706ba2aec5978431204106ae2d98c8f0bea1a643508657170e17140d5850f142211643f48ab30f811a963528ffb0dc23a2a7fdc6a509f617d42de85b308b2171427084df07ba33c433786571ed627ec3ea80a309391a9608785bd0d4a3fec7428443201d3fee27d8da788b23fec7c646a589f61a94647c5f50072114c51884df0d42171434c8dbb07ba195c31e8f6b060a3afa352c5b30bea00e464786a50dc23a1a352c67b0f96175454887c5144e294c2e085b30c8a29943708da701061a946b08a79127e0d745978abb192e40862ac85f29b4f24b42838930991f13ec2fa8459191e28c426f84751b760f74252900119e9323e27d867b0f8a289c52984590b82191453281ab0d1a245448b887b06ba2cbc3a28abb0ab20fe61fc85f3844a17ca133c089010a15420d5c5f51b4e376c1828267042206ac6478a950fcd407e13b8b06810702240418887071a0eaa80ec2c511cd406e22984748bef076c02a4443888617da649c2ff036e324a70dc07707d127ee2b8880f13f600325b7c0150ade386a4fdc6311ef108ee2b783e506aa2dbc4fd41ab8356083c11d5019971a3c540608290a02f05142b2501587ba0fca803cb051f470f742ef4da78ade0f944078da71db12c161378b0500c5323e11d8a95033e06ac59787c08b7b323c2de85f51d3d16f66478e9f191e043c2de8039200e40047d150138582237a6dbc52f042e002a508c57104f62842313c6271b6d404618f831d17513e2e2b783e51f153fde2208371080d323e0878ff7191e16f2807c68d123e402e66085f50d41323e2fa8039200e0b3c8058c8e970b002c5c2500d858a23a2805c5f520014026205859aa00f17d41ee8441080d39c67218c3f1ce1)) (q (ReplayFast.packedGroup 6 0x3764051881c9cc72f1416f805f07d10a5616788ca83ef0264270865b0332406409e82950b5a398c0fb86baa05b04fc14941f78b5a2ba432d829d1e5a131c0dd8e65166a3afc1488ed503ee3672771c97302ea22fa731cee51d7e0a7469dc1bb1e090a7633d87cb0baa398a14ac099183634ec27084df1d7e306414e89b301463c4402f81411dc60fa43508677002a162c14a827e853b306c7a980f7053a3c0c4f88032a0331b046d88e5b2032118434e86b71bb240c443a50198d820cba09ec65b0b72066404c813d08c219d4338902d1cb6288c6d481ad203140c621084e29b53118422f8ef11b5140b6230845f144640b46b1cf531ac63fae0198035141d358e33a8671035a07646b14a2394463efa09ec65b03323fac72d85b90b6e40cc27084df1d7e10848188e651b3a30b409e817ca067196c0cc8feb1cb616e427084df084221d431f88951daa3e845e250278d223efa184c309204d40c61d889b30146017c5c5839707d140be48f8ac512493fae32d8199013213847f5902da0521a44815c2b9121940a615c88fca04b198c6ce50038d2224327f5cee516d637640978fa1954e1a82788c07b1e213d4e19386ba9a7734ec60d4ee586521aea568c8f111322b4447b41998cb606642dc85fb0ad22ba47d0859696a7313c27082350282018a0ccc19915d217ec2b48cbf0b2e2dbc0dd81af189e0c340a084e108c233ba0ebc5c710d1066604c81d70c7218dc32d85b71dca19c433a845f08c23d4c5a98073035a3a2c330828d007240041848df707ba3fe42ef83c1033207e25a9c00d16a61a84800830b1f170f742de4f538132075c772846108be19d47a98b078c6e2c1c33085c709c6047c0a08a510d5a1a72583c6990d5a0a9458380329dcb075c27085c509be17441ee85c70cee1a8480080a91bb239147a9421b9fd6406a07ac3b1043603d4450421b9f1600cc1d841d78132196c2db81d70ce219d422f84610d76086c73a8661181206b47454e75a0020f742ec421b84363d4a4eac3f52005086e33883270652086c2f186031bda19ec3e28a5308c2116422f8c1d00820b1447887b10af60764772421b8d42176c62882150456086a0ebc09913aa3d4c27085c51376137c1ee90010cc2172c2e7811f0246302400681d71ce9275604c86bb064e0ca4812853d04da19dc2b784e109be3a4c4ea8778a04f06dc76b50258d7626ec811c2c515e94086230867508423bc427181b503e940660fa8d3109c6108431f5017884a10841aa80769a83248449289151232272c4914c518c6e314208cc11909bd132e2658d40997f06e465f500f87323cf27dcc5691f713e5e7bc8f9700e9401e1f1880a9f8317fc7e04ffb871e26d27facfb11fe303bc5204e7584e239d27f7c05f0b793f9e35f84429f8315a47698fb98bb602442cb465b8132319432d4f858646204a32dc65b01321afc4938f358cde3ad2316c6bf0c5937a6194832705ba2ea26d3c691168d302e13a8c0a8107225c041887e98170c846058ba0963f003400787788cb70264632865a8e2b14b438a8da68e972c7c499465b81321d2c2d9865b1921288e3488fec8e2b116438a83b105ba37a431a8f348e970264511867b0f862a043a58da71f0a13ec6a8cfb91d412c7e4bd8ab312a9196e58f8d510cb53ee63488f649f0b026451186549d3f25ec4998a7912a939ae4a3893f14f224aa32ac6b30caa2c7a6d3c4590a5a1c5416e8de90c6a34ec2aa4d65864e1ad269dc52d02ca05842738c1987623d1a3a5c5f50e952f461918a1100e92c8622984e11d7e11ea316c62d0d65288e35f8098814315bc1f280a0905319c40968bd115291d2e58f809883ef07dc0884737822a07de0fb82948e2b14b4359465f88be20a211fc0cd1641073e2ea8ba70c3e167411f864e8357073c2ce410f8e2a0ab40ea4099821e02640d589970cbe3ccc4cb8d27060609bc352c991132a260c146819f1589197e04c89971e66043c0d585b70132265c2dc8a231fbd0b2e229869d0d320c0c5e1840507fe3dbc6dd4099821e026474c8099021e06ac2db898105961b44346891f034e111a165ce990596102e16288f08597369c7358f8c834f197c34e40bf8af61cdc2bc409981321a9447c80bf02370b0c461409981321a9405f8fe711e5026635280bf1832043c0d585b90b6e0e9435280bf0236178c0f384d10cc204dc69d82cb0cf6186c3e287cb0816294c5d385d514ca15ec2bc8d1b0c9e19341fb8ffd14c229740d181a7047e10bc02886fb0dee0cfc64087430e961c9c36d850d06c20e4c0ea80b501310b2e16581ab02363e2432f8f2a859706ac08785b70d4a02fc08d85e30cc204dc69d83a50a8a0b2c33d840b8c361f143e58a53174e1754532857b0af2346c3268a61034e0fc420542cb8596230269dc2d11159102e2058d3a823702fc352811b18332c041658689117d046e08781ab0b6e1a9405f803902363594223411b8d42330408d471787f6112c20d85d8829f084454a411b8d1a0eba04cc35f0d1a294c2bd81a70e6e1b7407280990e2e301c08d8775029e1f7c3544a2f8d1225ca05fc0bf1d3e1a9405f8fee942712ec23a499983b207e205fc10f035616dc4cc80bf14261b447be865f0d31284e509865f1ef9284e01c8d6519823df205fc1ab13323cac35086610c063df40bc8125145e052428d851f017e) (q (ReplayFast.packedGroup 6 0xee2d58ae904da1604230845f1dfa09b40da803b1c123cfc0658a3a804b04f401285af0d961a7434c8659047227a4186861102820514271856507c60efc22445af8b5e04f477b90071a953bde2d7813d1a9616d42d88c7f0cb740e474545af827a352c2da865b027a352c2da8fdb0b5d3ba64788a87858622ea2d7cee9027a352c2da85af18fe1344029895f127a253c4bc838d06ba10dc4528b6d0e9a349c06e8a0d0b8a297c6638a8680a7186c7b5902d1dee0d7421b80531e2d40b6406888f1262063c4a94f6b925624fc4a186d71cd5352e0128a66983b33344904a6795ca333416088ca8b5f04f42d785b11d15196e365865b183916be0128fc70b5e04f466d80250f8f333457288cb058e22c22d7c13d0f8e16bc74547c7827a16ec36487c71a96196434c47c7827a16ec36480251e26333448c8915123a19bc1c6850703e61e8a012c13d1f4a299c7b580250b6a40b463f80f581ea1f1a533ca6718fd3fbe346898a9f4b1b2c34e869917860ffc2018fa51fdd1f1e81b87c681eb03d437e86cb20733ba481bd03712be24f44a7897912260d741c68437114a2db43a68a0d0532297a81bc61b0d1a246448a8bf5123940b609e90078b6a3a8a533ca671a4d30765008c1d065d299e7b58025200e3ba409e86fd0d9616d4533868d1232245c48a891d0a0e21e2533c6fd0d9609b44af893d129e25e41ae838d086e2db453380dd17860c2c52083dd0b7940867fc9000a00f04f42da8fdb88b2162c7d7c67d065d16f676285bc9eff0fa402f8fae804b00946934d6b932217945998d6b0af53dae09e80f59aa63a2a012c13d1aa603d40128cf31dcb232c15a88fc91ab235415a890699e71a347ea40258dfa354c13687170ce2118422f8cf3181218043308697004a0a3c0c580cb1a85354e3648d528b0316ac2c08bbc9dab33644724ea388b2138426f8cf11e4138962e2845909be19dc6788571093a38940194e8b9f1226526dfc97f0c36260a6b1c6b70d663c4443a45858c2e18544c845818b0a160479f4d1988a612d423a4a7594ea166a5cec27100752cde2b485971fb606f40da8b4f07c62cdc7618b9d00e92cde3208fb88baf2d4453c893e87633d9c417422f8d1a26520f0c35d127903d62dd8459027a12b424a839707322cdc1d88ea30e2e14f433b84df01ea07847b385d10bae0cb412c826b045e08c4149418f86ba29e45f3879f0be217bc0c74d058652201c4508a0e8233017c03083dd023216f2679c26d1a32283c15181651da60cc258fc00b163d32fe0cf80af1e0931fe7c3898a97df033c25e8dbe94cf0d74147828d015e067c53349b3831600d238bc53d04da3f1433b881d0ade3d9a0c7ca2708ce063c235465b8952162e22c849519e2137a265c453065d0f064f58ba8831f04ec61a413d827a063c75b4199886e262430a88a310c6207c4ae8a79071a1e945a887a30eaa1e3c3dc85090a0a0eac3288d050446394412e8cf30aa1063e0cc8ae9027a196c04c85690bf631442cb8f39078216fc46f8803056a27642ed85df122218e41ee818f17520e8c1948e450d6e19dc360845308c21c5c3ea84cb031603bc15543c18ad217ec2cb8cbf035e2dbc3ea8b4f08c20f745a94199827a3adc09e81990cb616dc2dc80990c72162c338867508be11843ea89b3035a3a2c330828d007240046fb83dd1ff2177c1e0819303f126ce47c8b071de9162e09e8199013218e431b8ba90b1614f4390c5c51efe13822c5c13d0332026447c86390c6e2ea42e284e1166a057c77a84c79c8a0a920ccc13d124e066475a41f78d22249a0d4c7210351066632d85b70b7204f404c81f70ce219d422f84610faa066473a81ad1d1619820ccc8f90586230c02084c703323bd2263c67100fa0f8c80382690bc2375404881f883ef026426f83dd09c226ec2e2865b0b7204f419781f7098e198434b81230faa162c09f8271035a0a4a2c5c13d013226ec0cc8f9c898f3dac7cb8ba883ef04f404c819907ba172c8008f9c83333b947a98ba8827b196c04c8199203204f40fb86710b16396c6d484c7204206d4698863e8b1707dc22c84530cea026432d8199203204f457486b30d76131c4d985bf17de28ec2c5860d0d2e40b414984e317e2032c1fd841d09952fbe230845f0cea19c42cb81b51cfa3b0c019881d065526ce33886b30d76118422f86751ac606ec78885970c1a1a5c8168bf0898f32440fb80990cb6066480c8459027a16b414e41f78132196c0cc9019027a07dc72d84c7065e138426f86ad0842201c81b89b30d4240b451d858b04da31fa4d9cebf1daa05044d982ab17dd40de2638c90a06b249459988ca9f7b3a3c79ec69118313b3e34888da98333ef447244c78132196c0cc9019027a2ba40fb8e5b1642184c2d6832f09c2137c3568ebf084218fc403824b1832131c767829d03760a4476a8f9b0e6e3672767ca510cf63b543e58d410d422e9c2f186911d1930662d6809909be33c42708c191e7a26cc267810902823b3c0fc4e6388420fa20fbc0990cb6066480c813d03ee398c81a8c8ca05b1a8451d858b205929166dd8f0714762914350503589c21aec59a8ebf17de3b545e286a10b1631fa819c90f056a23725f7c6770b0a2fba818ca3b0d42165c11a830c9cc707dc27080990cb6066480c813d09be3b947a98f031cc627c433b85810d42) (ReplayFast.packedGroup 6 0x414c67f892b07420e3456e89490d3218041c0865f20aa22040059057801a1f9a82ac2ad12012b7630a85e515b9414e343904a9f7730cc26486829d9f0a0c7678fbb20a5366e5298d9a9f7714c42998b4710260c9c7ed8fba9d9f3b3c829c6e51a4d414616088d69d9f1b0c5d9866f05823b3a827c2c3209b0b044554bb38d862eca825c2c1119d3f6e3648bb29efb27f405f4283850615544938f7d130207dc4c785fb10d23c727bec2830aaa249c2a2895d129a2624451881f09a23f6c4c981f7131e3df44cb84110d82184c31c8637031e2ea449d811b209313040bb85629b1317143ea84610e413136260844518992b5e64b8a1713c21ebc6844a178be23622141c55513122574493828115ae24ec1c68977129a00948248993142e412c1ae88a50e9e294c51382831415412e5188980a09315544938f1d0c5a285a7face131fe9168e22c85a280af004402b4f759c8a3dd275dc52f1d7539460428e508caf180c32b45858c8a161259dc27916752aa600c8aa89c0b3afc70247db8fb6018a055c6630155015e13c80569e0309bc7804f5d9eba406a7bac1611ee9394600c8e509c0309bc7004d8589ea361261ec26f1879341612b8d049cfb05a473e473388be1cca72ac4511ca92ac62748ab0a06f14b45505007896e390a5e8c63917a13d160b48f449f3709c46ad4bd588ae2f5272bc47f1cad17e62b885f8882314746d843ef87de1042698c6711a610f8603e83e09b730fbc6dc4d8182ae3e6a248c4911b0106ae4f086f3136206ac36a4fdb8d221a344c7862d132d0fde1fb83629f4b16642ca8a3b0ce215ac2b68ed10fa133462fd8cd095af2b5c2aa813d11f23c7416188c3142e23e41608ef511be01047898f8d04f203ac1528329064e3a4a7c6c5c50fa93c4e80f81d9064e3852776c5091c4b05bc2a541ab8c3e06aa6f4c61d13612d6e4c988a310c626042f280be95af155456b8b5a8c530c6431486a895af155456b862d1e3a0b1466c4ad78aaa2b5c5adcfbf124d2b5e57c82c5142f155475a465b8d7e37a40044555827a401c7ed8a170cb615545ad8ea304da38922aac13d200e3f6c50b865b08b22d6c2c58a3109623ba42aa8ea51e26248448b891d122a186c71185e309be13843508eed15ad3c4e34685558aaa04f48038fdb142e196c5ad858b096240ea6c9c08f09c1285e3658fa50d3a1a644f486610282051433f84e30aca12fc1f184488cb7401c7ed85550cb6285c268813d14623a2c7c3805380a63e32518c5690bf616445188592942f04f46138d930cb6401c7c48f130d1a248448e8919116223f430d8507142e2d92789cfdb04da168c27084df065e0f745e1828e9b2704f4613865b18331a3460c4af58586239232dc5551fb6401c09e895f129e262c4118867114e25e44ca865b198e260c57a9037127a13d4279838d10f20d7445285050a121d3c3a68a53141a282c2bc8a5f1b2629e257ac13d1fb6196c6638c2715e9331e2b485fb1e72164a57ac555118a3f6c32d9007151209b42d1867709be0fec55685cb20412a2615b89128cb715547ed813d1e2640ec613865b0ad217ec57a465b8aaa25e48038995027a3f6c81d8c27127a10dc4af898b071a253c4c1865b06ba22945b6874d0b8a03745068cc7151141164bd894712e2261c4c2902d12693c2e33a846108be41144d981af1e15411e4af898b10ce229c4c88979132a24f430a838d18ba10dc5aa8a7516a2141428487b91cee098412e8b26a08b19c422f866695af125c56b849c80b30e0c02c4c458d2e31145e1504391de22b447180e1180d3d5e7ab890aa08341043508141061941061ff8610a07f22f4457903d9ff6167281bc94f206e265281dc8c520730b0c47d50379306257c4c58979145224f2816c5e51c45401e364866f1fb5295e3648a569fb715546934f4791620adc47e48b5858622d2731ce63168d155609e814c85bb1acc35b82dd0c6a155279fcfb512f13c5e1ff85909dfb06ec76b4bcb836a2f2a2ebc61b0bad3bde1948ec11c7e2d1c0058e638d221f426a1c5e30c992c1e346895e95eb16442c98f1b037206bc5a74aa997b6097c7284a319e3622de7c780910bbd19ae2b48bbc8aef15dc142455588b212b42aa816102ca3d1c27345bd846a018a2d1c26d08c2117c6a189b30cd50cbe04e813f01a904f609e802508a6293c33e8477146211d409f80390cc23f42012c13d004a16f42d186bd15521a7435b89c7065e1a6422f85fb1476398c43a814115dd1ce616188b68b7b1ce409e8025138e1af435b82570b7a16c45838af494530e3421b8a28960f04f42d886bd138e0cbc34c869d0cea118422f89e904722c1c3084d639242195634889848b7b04f401289c70d7a1adc12b86550b7a2bd66b1832b02c21af44e386990b8e138a2dec025027a271c35e86550b761ce435b86f515ea16f2704c95511d6234472389589a9723c42f288f4983b2ccc4634af58d6e0ca412b863715ea2cde1618d7e8cab04f401286bd0ca91ce6012813d0d7a1adc4e38d530dfa16f643a84210d7a1adc34c8aa70b79009609e80250e721b2c34e8aa90d3217ec51d8141028a2fc427184170ac91ce609e80250b523f6c2d7c5a30b5616a42d78e8b183a3c4c30d8ccd1232232c48a891d071a10dc39c4659937e1ed432845af8b462ba469385fb166d0efe34e8aa91785)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c73d89111326262412a80af056e230c06586610caa010449d838d06ba1d4c45245a381ea091447c89270d22263c37e87ed109603d412288f905070a0c2d147ed81ea25344c0895d048a23e44938e4b132625dc4c4887912761a444c786fd12220adc4618af711be1fb4298853317461aac42680c1019619847bc80a10fa92136020884d191e0a441858bc3035a36341ee8ec3185a3994272484d8cea09cc138884d0faa04341f28d8109c91fb64a68989004a0adc461899310f224ec12a80410196198432ac6a105161fb410180791bed168e42c86551d7e1fb427086a11896168a42cc6fd04da3c14417828f165a15c45e186971f45095612a827304e23e32425c6af17460ec6709826d054a33dc1d88ec310b11fb61858f8b178519561368d89065214f415280ef0b450a0e2e2826d04aa0a0c75f84e109c611841f187d51d823d7a141cd890652407a12ac291051e06b41858bc31b123e2a07ac24501ea24847f7892111e61af437e865481eb155412280f51232239448e82831aa6249412a89df12521dbc30d8ac91482071c06e8a35180d09562aa85310a662d1c1938ac904aa2732141c919123a21ec3fc855509f623f46a98925050624a430d83170d521f7c3ba8b51180e12041c8903c8507354c49288fd0aaa13ec14188cb0fda247c35e83be8fdb1af437e89230c2a16be2f28d5c8507247414182db8d7a3042141c9251232245c48f8879122a08be35e8c3281eb091414182db01ea2c1c2aa82db13be1dbc3f68c2f045e33345648a4103be00440cb8193155621540658b8f1a4d08be16d855513be1dbc80f8cd9159229040e3816711423bc406e84fb09061ddc2ea868d14be059c4ef88a1083e2fdc03784e481eb03d4122828305b633ca07ac24505061fb416d8cd901ea15544ef85af03762f2c0f281fb1bee09a414682330ce635c207ac2450aaa0a0c3f682db19b208bc07a8bf70d1a0ede54488c485b71fb42aa84fb0a6214cc35e82db076e1af44758e17155220361938e12876f13ec29885330d7a0b6c26883b70dfa0efc5548c3314ce24c44e4880d111e212c0c7896e95530efc37e826d08e2168c33b8fc50d3a2a740a380d494cf1af46198fbb13923fd41938a66876f13ec29885330d7a0b6c674888115f10b6e16d88eb12a6256c48186fd077e25644aa861513ea17944968d5d1866234216dc2db11de1bf41db42db95521bf41df8c7f08e2400c15b82da98ff1a042da89c90756415256ec9b513b92aa647b88e3056a231c15b88ad0d0e3044473887911e11fb63f68d5319b11fb63618d530cde2be2141c24511d23b242aa85310a6626e46a986bd12961bf41df8949128a18542f2828315520c9c3f68ac8955324043408d5d0b6a233a141c93f125633fc1c68adc848b0a0c0298927048a147478e424580a6249c1418f1d0a6214cc5d182450d22263c31c85690bf63de47c08b6f0faa341c7774a6399a21ed601c8596848b014c4a6897712ba249c141898905023c743da89930586230c27d8ba3130221e449d8691131e18e41608ef511be0c9c02081db203e0aa415180eb0ce61f541f2880b0bc2070c12281f88f6b1afc79a41f3930617ec4c8414982460522029c28300a6147463f828300a6147428d851f09f62aa448c8b47047a24a448b82810d961a6434e8239061a04dc0a287b5122a2acc3bb85d503e6298c49241f38bc6245c52b85f5123e07cc51547b58bc61b2c494887b0ff220f425f8d770ace2494215861b1a4e17ec48f864d0f721ed43cb8b51144a15e450b86270a26335a554c28300a6147428d86cb0d321a7411c828113d20c340a28ecf1f9e11242b384c315513f3e36584bf0d1a0b044708f478b6a19fa767c6cb0d3239be2fa8d269aef12fc6bb4cc5858623125dbc5fb19a202442ed40538506014c4908fef0a6614c449086bd00e21a444c28881055a242a533c00b001e00346cd88790ef126e6005800f20ad014e14182811d9e26e46628bb700a616bc40b8a311a4d014e494892509a2014c5fb8a66976f13ec29885330d7a2d1c15688fd0dea22047b28bb718611c1638289b0998b0a046628c2f1e8e299c49489df171a39bc5a38331083e407c272806f054a31cc7754e6f82d2059c67d82a51c8a0f947754cc591621af47dd82cd119526e61418ecf1cde13ec14089b9199a2aa45fb8b07155204043468979132a24f48238879130616bc5184bf7898a01042da84190a82059c0ae8c2895530a04346903a93730a0c7678e6f09f614c4299904f1372256c70b86bd1552304446882b5120622045fb4aa98d7a385c4a98955055a240c44086f512b224b44fac615205926e64dc89f5102e1af46089053071a1e8c30986b5064e0b045c249f58d7a3314608903313ea0e343d186130c2a1ad47e785fb065615a476949b993721af437a89c920a60e343d186130d6a0c9c11d83ab95661dd43c5877715222e9c1c68879086e1bac44984f30d320eac2a785e315522c32829cd9b110241526cdc00b001e00343e049c992fe24e41ae8ab31b361dca4dcc6bd20a6272434389b9055a242443c88fea0ab1a4449b5053855a243a827c6bd1f76413a7dcc2c111b939be4a58ec9127e1af445a9053198a33fc495838d1822233c73782610d022ba432c86130c2a1ad44a483270bf63ee2829c8b50d7a14cc298893f128a) (ReplayFast.packedGroup 6 0x231460380dd055a10d445746ef871a3182376c81711991b6e1c7859a8c47143405f86230eea295c73f8ab3102e24e2311c0bf14ae3a92310c0dd0869143605f8679070a0092121c533064a1ada0f4c0bf0cf200944a382430a1a1ee43ef862103d1175e284854e83d3090c0f488cf04c2194467f88171f3d07a64a181e90bad188630d85d7870a253a0f4c5070d1207a44a4450d817e19e4012894704860e144a785d7125623a440b88b4886b2b343cd43ab971a2eea1c2c6bd1905090e52b894a817f19e40128753017e090c43988350fe623cc47588e911de23c447b88fb19aa141c3d183850f1635543da4385871e0e443f988730eea2d446038a5d01ba071c4da879b11c5090e3a980bf0cf20094121898312f63a146df9051070a1f7c3448b650d5225f4484830f04ea39c480f8517054a0a8c1ee87791f4e1fba1c2c7750e9616d434284c5150d072628387a3071e0e443cb876b0eea2d4450b8be315ae342c603900503921bdc4d880e30db505c60b8854a848710d43a980bf04862014443884912ae254c4af895b0c360e1421b8e230bde17c4285879715820eaa285c78b0f72194412e83370a1a142c4d88ff30cd10cde3ef87b90f160cdc2a743ab86ba10dc3b58751075a119c3d786ef058600f21c2c24307090ea61ee90151c521fa21c2c385058223421c2c92d0b6a309c39c4243886a02fc1d48243075625c44c585071b0a215c40a81e70f5610dc1c2878b0f721f7c4e7854f02de0cdc3118621196e097c2f88b0c866f1aa419b8650870b0d743cb876b0ea21dd4567846b075a0e1405a803d0dda1b540d18a0a8f5724d44268ea6848719e401282e9075210d405f8679004a299c121881b1996141c30d8d850f561e2c41b87b4903728dc5168a648f572d4452e81c70eea301c06e82ad05821e6c4644243886a0ea453380bf0cf200943d5881b0f16090c283861b1b0a21e441b87fd0f69090e5338823114e24f443c87eb0a0a14243a7874d14a6289c5068ad714be090c53c481b8f2e1d443ba8b5114ca020c50c87eb127a301c5308a5d01ba0e3c0e389b50f3623fa3f5c38d11491eae21a83a914ce02fc3d5878b109a3314283861b1b0a20dc3da82c30fd51eee5298a2715ad1eae33c80250f2e1dd4532884d198a141c603861b01ba1dd45a88a190b3616740e3879b0f5632743dd8d1a8f572d44161903e8f3709d415343a98ea60ea47dc43b5861e0ed413a8e710a2e18041ee90151c52005a1d4c753017e10d44ba8e7f1b0a261c44f881b03ce1eac3c5879b1d2224e4240835d08621dcc3bb8a53144e2a442bc8a0b159e0ea41128dcc8f371d4c3cd47ef83b6169a3d5c775156624e43cdc2c30b6a309c46044358ea602fc4a3894f1296186c7b5843520951ca66b68b68886b16d434284c5116907a65b286a912020c3c13a8e710a2e0a9480f83dd1c5200ca05fc7530cf2009435e86990bc6069c05f897d12f625544b7897f0c2a0234499822f11ae2ccc3dc8b510b3a10d47c840bf8cf2009435e8699034e178c3a980bf113223cc47588e911ee1ca44638c1d0f721e5c5a8857b03d21672394c8f3113228ac61988e6817f19e401286bd0d32069c2f1875309a202fa21ac1c704ea0c8437a8b0f030f2a7468340bf85d2216435e80bf12ae256c4ac89f5188224b46198e08817f216416b88dd0f161eac3dc89c9017e26140c383ab858223620c3c6bd045e24d4816835d158e184c3cd86b50eaa0c841568d2c817f1af41d58729017e280c46689370c2a391a05fc9db085e10d40448a670a8e13d475586151c8e193c3d187ef04be0e3c02886fb0eb61cb41e885c3030e16743cf8a5304ba081c00080be94071bd451a49db97b6193430a88da8e531af45018c330ffa24dc394861504ba193a1d5c6bd13b60eaa394c4f509e6299c43f89370c2a193c326825f085e151c3944a67805e00ac0168a42940728a47768a350d0e1ff4420887f140624da51aceed146a1d9c3b68a0d1352073c7fe8a65142e0b0c43588bf0c2a1c8c3264a35946e2af443588bf105a280e30a864f0c9a097c12e872293931af44c389c918663ee24e4c6bd139224e44edc4fb1456184c4e348dd8d7a1e5c5a888dd13b626146a38ac711b224d416186871179276e35e857906ba276c49b89dd038e0ab416988fe93b72da461982c30dea22aa46ec79716d223742bc835d058624e434388c090b31af44a3894b1292185442c8a030f7219346198cfe90b32d4449f894918ba18544958c3314051ca63d186fb00a20e3c396875b07a2170c10381870002167453f80be8e4710bc30a89b119021c8c39480bb1b0a342c4ed83ef0ece170c506818713b91fb63f6827d025a371a426c4c51491212e1f28ed88fdb18e410b8bd10ade1cf61f285e0821f16741b0810f0e790d8653c859b197a0e3c1b047b58f460e443c587b90fbe273c31485130dfe2d2c37947538cf2009432ac6c9179d145e2b7851681eb03d432a88e481eb03d432ac5550a3a1b2c2d1c6fd1a4d03d62aa851d19b1009607a8927004a3c7212ac1bb1796091a122c5fb1e721ed4663402581ea091447c892704aa0efc01286ab0d22263c2b485fb1ce9009607a824511f2249c12a8025198e3ad2141c1991275091e10181ff048e079212ac0f5048a23e44a689271c9625dc4ae89810d22263c2d184fb004a)) (q (ReplayFast.packedGroup 6 0xfbc0d881a7834e1a620d8c0bf0c7606c422c82470ce615bc2b883a9095a27dc0968741152a20a417982170a5e0cca3a0ccc107ba38a21d4c0bf0362091c2b7804506fa15c42b786730c7611641d4812d147e11343a08a9510520bcc113807f0a5e399c0fc474199821a5c7fc43a993ee00d403a867d1c29091e31d84590cee09ec1d4867d095a01141238227038601743018f43188e2e3c1f18fc9040118ee13a8ab50a2e15c47878747025a03dc18f8a3f00da0a9a2fec35d086e388c2f785f10a161dac3a88afb07590fbe25884590d0a16d41d48bbf0a2e15c44fb80ed025a126451f839c8753116413d827d13ee0e7e1f280a11af619821c2c4b108b2336c0798ab50a56105424c41b183620bb62fd8cc8836306c42b485fd07ba0e147788492836317f480a40bf8cf2009405f839f0362257c6ab81b1017e19e40128d5307520bb43a9856f07dd0bb61d48d530ae20bb21f7c7e908c2150a0d8c0bf1aa606c21e8c3d107de28520d8c679004a02fc0d8839f860627ca0d8c39f0f5619e401280bf06063e6c0d88a6b0c76178c4c58995122623842c28d5c8c771d041cf80bf0cf200941818f9b036223543d58e6d04de29ac2f1828d033e063460f830f162e1ec20d8c39f017e19e401283030f5618ec1378847051a06c40c6818b160a307c17b8a0f14d60ffc187858309b203742018429070612143bb87750baa1f7c3ed898b132a2dc44c847db8c2e1ce42cd8e86873f1d0433c8025017e09bc181839f0ecd1ec62838738873f1eac3a0839f0ae619e401280bf060609bc146828f033e06dc7808a6b1ed20cbc2f184fb13be2fdc0808c55208e307c30b830f0d523c243ef87930eea15ec3a5439f8cf2009405f826f1fd219e401280bf06061eac3a0826f073e1d9e14681c1046e29aa39cc6170d510e7e33c8025060609bc146828f036e1ce47808a6b080a0ffc095832f08060e7c26f876710c90e7e33c80250256117c76184d9109a0e7a3d5c0bf1aa602fc3d586bd0df91eae33c8025017e1eac338856f0ae2150e13783030f62053c61f803500ea01cc01985428f6329ac30087da8f571d0433c8025017e1eac176c21904de0c0c60f8f9b05ee0494330828d1e760bb23d5c679004a1d4c05f476798e215023a9c26f06060a3413787530ece070411b8f3b187d1d9e181826f036e0a3c6af8a6b065e18043ed8a4708be3b0c73e83328ea7341c28b8fea8e8319e4012803b017d181e3038c048e730c0403181251e011be671487d28ddb11041e3460f9df21e7459943858ad217f41ee8fca80770e141d4803b060629ac51d860d0c1e04945828a47187a084c199816900f62fc201dc3a9060600ec5e58a6b1476049461e43a98bf629aa0f4c5970072164a05fc679004a02fc1c281e912be02fc33c80251aae17ec62780a1075233020f4c0bf0cf200940f488f3070a19e4012898b14ae0ab448586ed04ea18ec2b485fb0a2e341c4d683dd19911bb648582751d3a15a42fd87090bb608646e141e98cf2009405f843503d1188e02a800f1142375c6fc8bde8a1b2a446768702886b184c52b83850a1a265430b85690bf610d2286c3850c2615d430a861b0b0a07cc2b48435886a17642ed8f1b042208644f744358bf615a42d483b59fc616420f4c1e90ea50eae6b9821c83d319e401280bf070a10d43ef80bf0cf200940f488fb0a0e1a243548ae111ea0c3c47185690bf609d46838e710a2e40543d841e9817e07a421a87df0f7219e401283ab076a10dc5fa865104c223821d5c1e9086a1f7c05f8679004a0ed415686ed07561434283862191c2175e16688c48a1b0b0c3ef87b9115623144578b330d121aa419b82750bc622fc187842b1ce20dcc7fc43ab858223320f4c0bf0cf200940f483ab070a239c5fa88fa875702fc33c8025070a07a421a87df017e19e401288fb0a0e1a2435488f5062e15a442683ab11c50ed652b89951cfe1a2435483b5131907a605f81e9086a1f7c3dc878b0cf200943108623070a2fd428689c102ea10b41d28d0b157a13cc52b89950df210dc2eb46238cf200941c28bf50c461c4e15689128df3229c4338823132a19a473b462382020e942d58679004a09d4785870914ae411a310c0bf03ce10d43ef878b0cf200943108101070a188c3b38a0d15021eac69e8507180e144c2408c9d0c521aa41c883170fdd188e33c8025017e07a421a878b0fbe18841c286230f56141c354830f0df21ddc2ea859d038e1c4c40b88fe8e2709d415146f98cf200941c287ab0a0e18a428981010aea34f440d87a50eaa1ce4603848107220e3c37c87030e261d0407480b513fa11ac2798362903734f408081e70c461eac2838c070a26120464e862907221fbe03586f90b3a1c9c38981d5000203a2311c81715c224f2310c3850586143646285070d121aa445f83170ad20eac4574435817e19e401286230a1a188447d877511de141c55988e70c8a10d446382cd102e22b221ac77511de141c55988e70b5212041c18c0701ba2d443f7843520851fbe02084c5185235641e5889106e601ec22547ab902e24f2310c6210ea719e417480248c432d4405f862114f20b0c376904c8e73205c04146ed85821bb2310cb5114f219e401280bf0a1a1ce45a887750ea6205c49e8621180d1d4e2868679004a1ce4156884d11fd1ce61618b510eea) (q (ReplayFast.packedGroup 6 0xef613e8a68848f32bc1b4807483cb38540f281af185637dc10140f5807619e402980f5187200ea104c50f042608247b4807481eb00ec33c824700a7014c07a4247889613ec3588b55077a159401d86cb0d3a0c0c5008ecb0b421f7c12345a1890e1e5c5a88e9b0c66168456388ff056222ca1dec6b10896159401d86cb0d3a1a645008cc107fe0ef2248c2750f3601b415243bd860613ec5aa82750076147c28d849109ca0b845288e990d120ef2358c03b0cd71b2c0d3449188be118424887330b063cba2b2c03b0d96320a225c0bf00750b7616e859107fe018a16ec595046e16420bdc07900f6212a05fc6cb0d3a1a641838cc10806281c2b2855f1eaa130c0bd403b817e00ec296844b0d861c5416e867e889702fc01d852d0aaa14b435e89c7034e1adc121832110ea1ac4210844a8cab204442988930e0117f601b80330939150e1988fb084cb09940ed8200807700ec2a18d2680771b9401d41eb8ada07aa2f9c5f305ed150e32a803a8897116479084e6880309ec68043a988b2125424b8cf10a85036e1e583c90802112a01dc3a901b63f541d480db00761a3477245f78ad209122d7c5bb15050ea605f83a9091f12b4524448d8af615f42f18357204110562d58254875300ec693803b1e7e00ec24683a90aaa079c06d84fb082a0eda246c5ab14610ea601d855518d6036c27d80bf09622a0c3418c590752349a21ac96f12ea24c45638972875304040f38459075214f421a894f12f2265449e8983091a1e2c3cb875116be22941c184990cbe03b43e9448d886e153c0b6848d0cc21a5c0658736891b00e481044359f6a10567c38fa91f121a3430d8915123e23f41ae843716ca0cdc71187e30ea217bc2f8878f082a0eb21d4c7131ac23ea47c38f890d1a0ea220ace510a9d0ea630d87f9107a21ec48a85fd123d06c6507806d148103ee02a8e1481b700ec69380bf08b2036c2568a490076155429580fb0e2e14bc3b381b11dd2015c1d48bbf04ee27dc1f284930bc63a5c7528ea90c362b946668729119506c6256845901e612640d88057072e077401a40fb88b215a42fd8bbf1a0e124c13b83e513ed036e01d80bf08b2036c07d87170b762a0c3e342c9919607ce16688b081f702fc01d85550a5e14ac07d848d0bee06c615382a90ce609dc13c8331049e095c39e807481f702fc01d85550a5611643b381db01f606c429e826d141e145c07b8f0e8363306481d40fb81e638f424c824f04ae33c420a85e081b7116433585690bf628c45df8ae904ee165c16489ee807706c405f845900760fe407d84ad01b607cc05f84ad096210d427d82470fc61e3c24741f3836200ec05f845907f203ec25680db096207cc3d5448f8d1225cc7718ca90a9d10d621a80be81b7036c4a74385870a24020f9c45917760fbc24781f30a5614bc24680550f35123e256848f082a0d3c3cd81d900ed07ce1f78459177612c42568045093a03e445084df06a601dc0ec8faf1c2903ee0d8803b017e11640f987910ffe13ec29780fb09320e0c40d8e6d0b5e185c12387df0fc22d445d3859b0fde261240dc81b129e292406d481b8c2e091c3ef8b510d0a16d42cd90448fff11646c984968f2307cc01d81b10f221eac4c58983132a23844c885851c8e35ac47d819f02a91eae34488bf059a236a3c8c0bf0d0a16d41f7858b0ecf14ac297800d1d750fbe13a831d112907ce0d88e83036200ec05f81f307de39b43b385af9316265448988e1132216142d7476787de11643c8826f06061eac3b347ef930e23642f28b328f2339b430b87910d123f323d5c303108d1e46471890d121e391c46443858f5624320f9c1b1007602fc22c8a830b6a0e1406d879104de0c0c423828f051a27dc06581b7171229ac27d81f28f2306c401d80bf150616d41c287908f631a842038cc08f23036c3c8858a8f5724244858907121e27d447f479189f6035e06b860f055a1d4e6a588f68c1f242448685e5121d07ce2f180d681b7262c4c18979132a24f44fa899081af185c12387e1174e1a24746403b83e6035c2b6856b0ce600ec0d880bf09623cbc09684590a1e38a4295848d07d202b402f80da83e7035c2b6856b0ce600ec05f845913ee07cc295852f001631643078753107d1c4e38988fa8ea715ac22c856d13ee03b462d8e608c1f04b422c83ef01ee0c7405682f3028e036a123c7390d121e420f9c4591616125a06bc0bf08b219dc13e8bbb00761d4c0f984b101ae10d4297817f048e1ec43f74435895a3a8a0f9c753017e116433b827d04f606c43d584fb08b219dc13e827b13ee2eec01d85750fde178c3ff898b132a244c47081f3086a183a3ffc6171f261ffc7dc88f68fff2d943f08ba716660ab446347ef8ffe1a843edc3d919811eae22c89f7092a0d2c26f4753817e116433b827d177600ec2d58c59096212b406b87531d4614bc0bf87ab0f6328ec1838df48f571644350836d19811d4e02285ab04fa09ec01a80751c29150e04784e6836302fc22c81b104de14f428b8542838b08d40e2424b8496080231dc31d1c290e7e0798a9a870310141c041b1817e06c41cf43ef84ea336c0798cad0a56160c40e439f873e19cc1d4812d0e8228fc17b8db710510ea62b8856f0ce600d43b18077006601d403982a71ee50e7e22c8677073e091e13e827b1bf20ad43b141b1817e) (ReplayFast.packedGroup 6 0x25dc21b8139013a114c26f84cb1e9e2574796838d11f218ac30985c715be29e43cf87a50e5e1d546dd86a1074e02bc17d85768c5704e422985a709c10a1e2468139027a0a1c04e45e7827221922d3c1610d75129609c809d08a61294246813d0a7a114c390828689f304a427344a5891a1292265c5c509c20e740af8a1e85df114c17784e0894b04e409e809d08a60a1c3908d031335123604e8139085b37fc1bfc60306fd0a1e2298b211e9e0ddc5a98cd082733f9c221852d0a3a14c41d084fb013a04e449d8ba312ee26244ae89930fda18e41c684370c860e9c1ab84531b76406c32f8f6f099a0f7406180cd00ea19847bd4139813a114c09c8e5d0d321a743308141028e13946998dba8273147463584430a5a14cc29884fb013a170422984650d4613443558259085a3cb41ab84a51a6604e47b7867b0f8a294c14389330af212342f1819f1cb21762143c67b0f962a4404187cd0f1e1f1452986cf100a21244a98e1712b625545ab823d086e15e424689d5074e153c112838b050d04e642b8897126a255c4b8898700e208f409c44a595d2331a09cc43716ba19ec3e587cd174e2a443c783a70272153c1c4816f0dbe1e043d984f90c563482216c4fb0a5a407417186cf17f9096635586af0a66114c3f685a708021ffc0fe86771ce22f2430085dd09ca0b9c350409d84b2219404e41b38f2a29e204ec09d04b2110c22984cb0d7e138426f8cf10366162c24e84a5011e057c05183eb164234cc75e8f0c87d7114c26f84e1024a0fac6f28321183e3a24177ccf51b7506ce49d89891326263c30a8977086e228c431845312ba22541c68c5d0bd2179c53a87a516a21d543c787b9074e344c6e9835704ba39447968dbb0a9e10b467a850902022c9a04ecfe7013905462b681b30b25027604e845304b2137c67884e102a2162c24e84a50146057c450808f0aae3c0c21082df1bca27c46998b2082a3110c229825909be054409e82ef0f821e12188ca3b00c61a8411a859285df34cc177415184b2110c04e845309c2137c287812502563c0c42c83eb0fd20b8419086770d42054418847e99e060bc466083d500e221d470b43eb85ce0fac350409d9fce02723eec3230d75027603e845304b2137c5f5807909c236ec80d8b21027e02741918209183e034c252829c8fb719ec3e58a9101061f343c78ba70f8a294c40a8857126a26144b8898712f610dc2f28b5d02720af4329854f13aa18643ebc16f0cd109667f382588f0b114c7968dbb08ea3dbc26680cd01860b742b5856d19dd15ce2988125028e13942f987ff07d1084e13d800d04263b6c17842598ae60964221852d0a3a3d74266878506ae1f5c49d895d131e25dc4c98da313111f5e221852d0a3a09642b98f5d099a1e143e0c3571a821a444c28959126e25cc65487dc8f0b114c7968dbb1ede03340619031147615ac2b686a113d2386a2b9c2590a3a31ac296844308a6397435781eb0ae60d5c65d836f1c521f4400b87d70fd21f046d187848ae7114c6dd8475099a03340618a3b0fb61ec442c807509b60eaa12cc2590a6615cc457ce5f16d622ae6ec8fa118cd15ce28e852d0886114c177cf2d04d70a7443e425988860bbc12c8673115622bc1a4857304260bc40cb8e1d00c214cc2988c1f178e1aac7ee8b9704d522be12c844305de1474296845308ea133471d8673054a0c4443e48ab8a6614c43ff800d0ae521f64c789931302179444a43119e5a266a12cc44305de0964355831110db2f1c34e4311888621b4177c5330a6214b47a283231db62e8c0388e1700160c446cd425990da397c0928cbb1c520d5c221852d0a3a114c33b885903c60bbc3ff836b0bc618441198259038e21f444ac93b12ba263c4bb8993011a262243ec67b0f8a1f2c52985d50af225ec4bf89dd12f921d66cd800d062121b629685310742147422184530cee36ec80d83f9099a216406687ff06aa136c1ec899f00c5219636084ca857b179415e485984f607f23edca3b0d421f6c3d841a584c206943dc8b0d203a24ea0d2c7970af632340d288f890973dfc26f48299bae0adc6bf42ff84de38bc17f822905ed110e35e8442903735e406d48118a6214cc3578fb103b60aa4151827910a91ffe2988533001d1fbe005800f00611f8e7b98b848fc3004c00a827f10b9092e07d88070495098e788832b00da21b2105c20b04c6096223cc0c308f11f4e25e84531c191f1e5bd854e8887110c3cec1a7149d1e6e69985dd1a6605442f04443888614c4265473d8f3a374a221c73d088618fc35985330f36002c3b347ab91760adc484473d8e7a1ad41918a4e8e7b1cf43cdc4bd000b001480d473d84a2095c39e87668f23343c17a476788a60b2c34e80051a1e11ea39ec3bd149d1cde25c8f468e2b184c53c47138d9619fa0a1c14302f91c065038e288dcb09341de46b18902240a1d5c3ab05f10ac648482b11175155610682f68923003c00685fc876b0ed433a8e710c020f74350887d09c50ed633b8ddb140a180c35040bf817e049451d83b4817f138c5f883fd1e2d014e029803b0a3a02fa175c4e7025a0bac225867681eb0fbc450849080a700ec0298519017f02fc2aa4053807619e407a80528c670f6420340f5807603d42d084bf0d961a741838cc1087e35a22d0c6cb140115962b5856d00e9112e2b5856d00ed)))) (q (q (ReplayFast.packedGroup 6 0xffc1fc85990332200a094c32302fe04bc094417f8cea13643d38ec2825f14b429883230d6a31ac01a853309f61344339856510fa19ec3e287cb0f861f3452987a915221754540878f025e020c74d8ea10e961f6c0bf8d55039e330434b81fd0f6218cc26d87a700e907f61a4837c839f29942f685eb0de61d5c38c82d70d42084c2f180750af215ec55d833d034624b449c83d1039d04a60fe84e50cee14b413d827500ea0f6466485e3025107f62968531074200d426d81250cee09ec17280750d420d5451d838083ef00d429685bf0333079c14e893b131e264c4bb8199129905fe49f894b125631744a3414992e224c45598952825f10d44a141299336225201acfe7006902ae19286ba813b0c9c0ee8277055501be0208264806b01bc01a809d02520dc4055817f025e00442298721029105fe055809d02520dc401a8533025e0526064809d20022f0c5ea817f02921982097c0ab013a04a41b88367006a114c800853d181102ae09780ab0022027401a844308a61c845ea8e930c723d4c10541958082382a097c0ab013a110c5ea820b088602ac04e8bd51d5e324404e8035015614c4299800b0a5a2f5440888808157110c04e812903ee0dc41b3803508a61384097812b023e01cc09e80630cc215c468186a1046208d433b8195015607ec41f40ab88a6138477a80aa825f114c0fb84e1025202741b8836706ea0d5c01a8443025e08fc0a086a10bc60c0411088f903fa2602110c67b0f8a294c2bc82b111e104be031837f025d07de221809d006a04a41b383750a6614c41ab8453044207dc180825908ee0eec15f863904961f8a12ccd0f0f561a842f18258857f0d9c1ba8357057d0c066818de10fa90afe4cd88f913021f547bc85e303fb37f473c41f7888604a4110803503ee02741ba83670a6614c41ab845300720ee42dc85e31a463f5c0fe87ab04b32ae476f4221813a00d41b385330a6214b425d823f0cc21a6401c86ab10363de4018412984b200d404e84531376171427082210cc63c1c7f082bf0252347c5904129888604ac0948ba8857f01e43f6812e84430964110809c84ff0c9c72042598a6614c42968035013a110c229901b1b7612ec0fb8f6f07ca0f7412c8f070cc2400212cc2590ad240c40a38c4e84b30fc41fd828703fa082e4cd8ede83fb340c0fe86770ba2172c3508699028e343c18686af0016076c10541fd813e07f20fbc259034d01be28e8864806b027413f8375006a01bc15f83711fa2114c27084df1e9207da13fc06f006a114c270827f16410afe04e82bf06ea01bc01a845309c2137c5f5904100f601747ca42bf813a00d4110427f9cb6169a110c45314260bba10dc1b51be5081651d8a6a80df01bc01a8205013a110c229866311860fac2f3420580de02741028371060209bc01a845314d6198c55b823707d62672104c2091ba1081601a806f013a26941f58d9c839f18540e782070b8501be01a806f088623e404e845309c2086c26f8e891bca3bd204dc2050b8501be01a845309be027428784e1024a37ec7448de5133500d603780350886026c47c809d00de114c2078cde813701bc01a809a825335fc15f8622806b14b404e845319be12ec1ba8fe110aa14cc2988e5d148a1abc339856d0ad6159401a82ab1051026e229806f013a0dd46dd8cdf097633d4272852d0a623974357809b04420fa400980150ad619dc13f87ff0252076c64842218c1a1232094c45306ea36ec66f84bb19ea139404f822110aa0fa400a82a904fd026e0378e5d0d5e02741ba8dbb08a6337c25d8cf50a6614c40f5809b0ffe002c42c83aa813702740378e5d0d5e0dd4094824d1b7610cc13e809b0556266a219c45300de027466f84bb06ea36ec67a8d0f14b6266a094c3bd025101be2bb806e83ef40045538611178a0fd2037c43300de110c4c781f7088614b404e89a51fc22154461826f08862e8c1918c1f049a0aac2f3c2b7122110ce2198577997602741b88367088601bc4c781f70a6614c471487d51982084a252c327055510ce037844311f2027480d840f8976046a1a0c34113da36e2165c40f1b7104a622984751b7612ec67a879080df14cc298812900de1ffc0058123801a398a037c09d00de0b2c1398fe101920dc472f812300c60fd68008bc317550b2e0948533115e114c04e806f05961abc33181290a5a21546dd8f6f204a09b4155867703ba0d4c01a43f1869631a2054c3f507e21522037c129013a10cc5ea84a51cbe02a4296806f1b3a15ce19382a4894b004c29884531b763dbc1f483ff091b27a43504433825214cc21988ab1cbd10ce04e8dbb1bf6051c7d042878b72010c1e3422180be0dc46fd41298a6614c429684fb013a114c09487ff0016003470b8b1f0c46005c3e885e50cf61f143e18a531502318c1108663167e35fa110c3570a6614c400587ff013a114c42c8dbb1bf6017c2b94129825202742298a6b0d423304183837107f237ea094c3230a5a02742298aa70252198c1378c1f148e01bc12682ab1b3904e630a89dd0c9e088421941298a6614c404e812902720fa46608e29042601d209cc45306e20ffc10d84e48253004c1b38dfa813b027409c862d0bce110c252848d027204f404e8453050e15dc2e284df09c20f7408f812900c617fc0a887d48aef110c252898913020a1c03d893b1326) (ReplayFast.packedGroup 6 0x82e191807900fa082c4038251183e0b4c4cd4213913625cc4c6897d11ea142456b89b084170c8c0fec0030d75043e001810f033318d44f3410f806a0664001813d129a043c0fe80350c72331c7a988e9056624020fec03503ed043e01a894d000608f408786391ea603920d4c3fb1c99066611e8035128e253400187ed064606a408780350fda252419181a9129601f44e5892b0fba09441de8565017e0b3c46740bf8b5a02fa087c9471292252c30a894d1286251433d8199158a17943e58e4703462ae45d385d5021d06a631a86bf0d71039e7688b8e800700d40298003174614c429980e7052e188c5a3800d0ffe002c45080550d221f441628ce90dfa09b435782aa8343283c67440e78a6214cc052c2b91bad000e00180350a5a029433985690ae215bc03a80e7064e1fb401281a1058a0ec447541a1800600d429680a50ae215bc03a87ed004a19ec3e18a810ce6039c19384fb193e120a073c0350a5a000c3f680250cf61f0c5408bff006a13ec29680030fda0094299848301ba266c15c8f83059e36740a188c9018230b2052c00301ce029401a84fb0fda14b40128bfd064e19ec3e18a810906037471e8c90825f17ec53140e7825e039a0bfc2b9121d04be1c180350a5a000c3f680250cf61f1452986390a6614c415c899b048a242473a85e30af20d5c32f8f230a7a085426b85e081d70ae448540e7806a13ec29680030fda009433d87c315020ae435840a5864e18e473a826d014a341c28b81dd1811039615c8900817b1afc33740a59ec22ef2001c52d006a029401280030c6a1afc7258d65133502a6348891c814b3e14001c03500a614b401a8003004a0c8c0bf80a5015209bc33b8213175902a627d8989006a14b44ae8993131e0094191812914a626042f281a90af5000e29680a5006a13ec0d080bd12ae20144438849127e254c4ac895b188219ec3e587cd174e17543c789dd16e2071c07283bf0d5e2b2449689570cf61f343c787cb0baa256442488050aea240c7018771037616b4073835701520cfc2ca800301261592073ca97015e2c4c53740e59aaa10dc2188d13071603aa05ec0a5034215d41408035047a13ec07289490cf6216c44d8973130a1f0c3e68a810f1e120c2408ab31aaa03741c8838f017a0882072c1a10aea02941408035047a13ec097894b113e217c4ba89870cf61f2c3e187cd0baa2a043c78a19090612045598d5501ba0e3c05e820b121d02f633d87cd0f1e1f0c5408b3f01ce03944d8870f0e7e02f454b80a906c504be05284fb025e052633d87c31502120c06e820a825f14b40fe84fb0cf61f0c54087cd0f1e20dc3e28a27146e1f2c2ea8ba70342029411e812f02921a4447e832304de05fc33b8d95042704b452341498cf61f0c540848109061f145138a370f96175410983a50cf61f343c787c315021f2c5d3828112e23d5c6aa8149085e1864655865111b2096c0dd85ad1049052633d87c31502120c07280e7167e34f424089b10e061c3c3a480bd072a31bc54b412f9a7a120424181490912039c097821394323fec4ee412f9aaa24d42188389025e17a465b41fd814a00d427d89470c2a2e441c8838f0cf6220c40087cb0f86175454089dd038e120c06e89b5042624020d0c52d006a13ec33d87c50f961f345298ba70baa1e3c41b81a112ae201449f895312b2256c62089551d0227d46aa8b71057a32f42f28359085e193c1c9825f1c61068601a84fb0cf61f343c788370f862a043e585d50f8a289c0528281047a066451b8481090634f406e81fd131a25cc4c2897d1aaa286464b81a10443082c48641a1871e039c07281ab0d3617c40d08b2883fb02940fe82210d222492110c97f14d6178c59481a9833e06a20fec0350cf61f0c54084fb014a0a040cc848301ba12043e28a27146e1f343c788370f9617540fe897b14320e3c4ee89b5038e2424109c26d094907f601a867b0f862a0427d80a50502066424180dd0f8a289c51b87cd0f1e20dc3e585d514a62b14573819f06b207f4103820b84da15ca103c691039f24840e788fc83fb06a405241cf94322b720d4c26f06060a320ccc67b0f9617545d387c514a6250c4a4894b128e25142f28ac515ce18544ee83611666193c56a874304be06a2097c43707122c34075c7d70a9d029601a852d014a073c4c7897711f20094191817f05ae264c4c48615006a253427d852d12ba361411e84d10f460e0c09487a900020b0c46182ad122204bc0cc867701d61592094c6150f460e3c1c888a3103e1dcc3cf848313ba03740e389b517b22442000c993130217944c486151146207c52987a916b617b42f5800100a21bec3ad872d040e04a20ccc275033219da0e7c1cf144507de1208916839f0c8c29684fb0cf61f2c3e187cd0baa2a043c78837058a1fcc44c88f311d61b6c4df859d0722120c0e389b501ba2f6447141998aca1b94155412f82fe19cc6fc836906aa0f3c26d83d91982332417a85e30135038e794867b0f9a1e3c41b87c315021f2c2ea8ba70f8a294c16288e911ea20d43f988ef1132352c47988f111d62b442ce8cbd0db626fc6aa83910906097c3348ad50de6038c36a40a5806a14b427d80a5004a19ec3e18a811aa1029629680a50d56320c13541298b860b2c2bc40a5864605fc01a852d0a6207dc0948013025a0ef471483e9014a)) (q (ReplayFast.packedGroup 6 0x43c20d84210c26264c13a894d12ba26244bb84d1000204e43388da909c6049451d87b10d420d5c5748cc10b260dcc0c5893b05560e3421b80dd16d900064c983211312263c4ae8977130200042f2825d0c9e1ee45a8820a830f02a40198003030e08fc4c6800913d60ca47608e3f00161f4211fc0a9030e000c11f89eb048234a2121c557035a076476b8df703f509060c380a9000608fc4f580330642064c794423f800600cc111823f00120ca46d3423f8246338a111cde5064207de004863e830f088c75c80a90446358c0018033027a090411f8fed04da061c1678d6f1796236c5cd85570376030472c41878152000c111813d1ac600cc120870d03ee08fc33d87cb152225f40c387eb048624da123c0411c29090e32282cf1ade236c0208f130aad08fe33d87c50f9617545298003027a191430a8b7113ba0e0c0e386911a82409c12183bf047e0a52121c645006a247c817818715ce0af40cf835708563b5c7828a0f07860c2c08380d483ef00d411181f68483191431f8ef70d7508fe0dd8c451dad088e05480330642064c7f680a900660c840c982e30cf61f2c2ea820b93ba071c16941398cee04e427341938606307c5648ed703260696114821c815300d40548025034a31944c9420984860f020d2c035015200944888033000619140878ef5056e0ad447c88c311be09bc181828f01820a340d68556827304b4225410f8c7e02ac5d440a9a056043c05482b918ca243a054c0a92055022e1c8808a815300d40d28a6f01ca00ac0548bed02721a4447e41398cf61f2c5d386151a361f0c54085d514321b6c4ee89cb0f8a289c51b80e303a626d44d884830e36088c2f28ac50f7604e2103c25f0bd2193a0d2c99b034a0c0c13789a0834b266c322830304de0ae44ce860f104e24220a4cd1b146e193c3268daf0cd1048e1948ec11c7e3bfa015c02f005636f442440eb8016003c09140e79ca20eb205fc35d165e2a5c0cf80af162502761ae8a96808724ec1ae8980806700d402980eb0292000c0cc80bf12ba116401a807900fa00cc7a983270c72201c09e8b3b09be02741fd8beb0696287c24a80f31186133c1e380431c263ab2019c0bf01d625741038639183600cc2b485fb1da500ce05f80eb12ba081c001845900f200cc0d28aa1092a2e2c1ee84af01ce230c28a82c3200223e20d2c0330006066407580bf12ba0524488813d08b200d40d284df07f62ab41e68af711be010476e41a58066052400180eb017e2574103813d0c72306c1248253047e39ea019c0eb1302000c4bb80bf12ba06644c98149040e04f401a863918361714359807900fa162c1ce84cf143e042407681070066098c7bc88df0bc6180c34b88430349081e0758eb7029303ac00180bf12ba01e403e832304121aec47c8807029209d415580f302350526075800304123e7204ec07d1096027403a40eb8006082c0cc80eb0c723d4c1038c1b08b209040a480e70a2a32141ee900113350906001863908b23d4c29e899a847f0ecc1004213806a0392103c003033203ac31c8f53017e2ffa0e7caad07f606a457683c281cf18e435d824f01cd05262e2807481d701f403c800301d611640a483271ea6201c59d84df17d60fec33d87cb039e175410385651e4e3fb2103c9851ea6184c1938459006a166c1c18a1f092a03cc74784cf1c260a1a0e7c07d0006082c075845902920c9c7a984df17d60fec309813d006a1f2c2ea8bed0b360e0c50f849501e6133c1e380431c263cf20a4d02b0416043e348902881d7082c05f8eb881c714246da40bf8006066400180bf027a038c08780eb1a51043e03c807d0c7215a42fd8c431ef23e045b78f971d861382075c03508fe02fc01280e301d6000c09e8d63021e1a440a48fed03763f920a4c07d00063e945f584df0ce219d47618d310d76094c127819c821f00d423f810f004a19ec3e18a811a7a1f145138a370f9617545d38575000604f411e887b1862248c1d2861513ba286436d81c70446120c06e81cf02920c9c04e82ab0ce609e471e824681d711fc01a8025000604f43868cc713a5038e23f8035017e009400180e30c723d4c075817e82530ae443b40eb806a11fc08780bf000604f401280e30c723d4c4ff80eb0cf61f2c5488079057224243f588ff0d760b3c6ce88c90082098a071c0bf1a5200d423f810f017e009403c807d0006358c09480e320563d4c40383271591038e23f867b0f9617543e18a81143234f43e28a27146e294c11e821301c504a6087803508fe02fc012867b0f9617543e18a811ac6286469e87c5174e294c11e861513ba346c38681290502081c284806b0e3e1c9c348891f205e179456a82cf02720752103c67b0f962e9c30a8d1b0baa2dc41c787c5144e28dc3e18a8109060524103412988fe19ec3e58ba70c2a346c2ea87c31502286469e87c5144e28dc11e80e30a1226c4348891f0f76239205fc10f047a000c26887ed0646082c4bb8993131e082447c80010fba094419183bd0aca082447c87ed08fe01f4809898f03ce02fc14140019312264c30a88a310c6207c16b89810bca0004284850513621eec3db8cbd0c9a193c12f86690e46342c37387ac800326244c9861505ae1e8c0008128841309bc18182088003289c68580008447142436f89b10e860fdc545854704461eba110c2ad11e9) (q (ReplayFast.packedGroup 6 0x1540d040e38c723d4a055c3210d6d0296007800b001a1f42019c025014a00cc000851d015640646d080ea8157000420880ab18ca18fa055c0010a3a1adc2088421136e2bba052c0010a3a1adc0b08ec5140e1812048c0010a3a104412b86b6811f3b9c3e440338066000428e8199203100ce01280010a3a0c8c35b40258d820002001c6351ac9000601a80530002116404889bb0122023c0128977000200cc0018ba9014a287c81b80f102ca0f9446180ab1835029609e8ba9006a11640528cc7146223e40a7811a814b0e0c4c48ba90c5a264c01a894d08b2260405286130b361e943aa88a51276053c1cb88c3015705ec75640a59752116459a8c1a8123009475b808f804a00040198003011e379422c80ab0122088a047c025122225dc00084590066000c055898f01c6264c05281eb020e061c50f89890c2a023c1ea83df1982386c7b38a95025a087417f82ad11f1023e22c81eb1312061c24a8a1f00f6264c48884e705d604e4096808f183619cc5c58109202e24ec57481e511be1cf45ac4107800600cc01280e30156043a071c6bf04110296055898f130200d44a684591326038c052898913ea048c49d40a588b20292071c9930156263c01a894d1312043c4fa83991275029609584e0804b009400084590006314c0018001004a038c08384591d7a00cc0528aa11c660f541ef8e1a814b000c00080a50049041e01280010006041c5c18f111835041e07180250002000c03d8459030e041c2878b8a820f00040018459004a038c0c38a1f03d6041c0768556830f1164212841d05d6306a071c025000211644dd8035004a000400189eb08b200cc0718187027a137c20e8417155a287c24a8e3301e6133c14382431f79061e00180e3004a000422c80911bc9038e0128001000601ec01980e317060cac60d40e3804a01ec00084590006038c083839902470fe45c54107806a133c1d440e3804a000407184af201d038e0018025000227ac01a8459070a038c50f8495020e0acc5fc811f860609bc14740e38006029622c841d09bd024621084de804b000c019800108b2029459a8003006600040128091027a116401a8c1b0246038c2b48cd1146216441b98b5281c70004001803308b2029408f80f9143e038c1cb84c681c7000c0198001004a306c309862d08b2029408f80f9143e0e0c01a867b0f9617540718a91030e2e444c388a912f5061e5c88970823f000c000803308b2029408f814f1b3905ee22c8f310a7a174427c85fc829f03c46d6411f823e0092091c5c709bd047e00080030066116426580a481c7166c4a340258002000c0198459014a009422c89c4814b002c248409188b2376c3018211060a2a544ec8091184217f2048c3251db6003c2fe4025800200cc00181f71835000601a80a500020092015c0af18590006000802b012215a42fd8c508123000c0198001014a00ac0488035201a2ff40018033012218b44e98f290c5a18dc1f186bb012219ec17187cb152204f4788807b058a23c43f588e705a2324445680411e26385477882a11c0a139a048c6370d763c442e282df012219c44dd409187c618dc03d85e11a0e02440fa8aee805700ac00080030066038c4ab867b0f96175470b83290d76184c2ce81c70246117c2b78bbd17f9038e5ff802b8002000c052802b01c6047c2fd86990d5a00d42b4813d19a217ec518859106e6341c1b489b31ec22d4a08fc001014a00ac071811f0d5a1bf4811411f8002000c316802b0cf605ec3e585d515220294071813d023e053c2e283a3030e3914309859d038e0a8a0c3c2970066000c01a88a1001601540068b1f0e660aac3f780170fd6137c0d4882a829f00040018033005619ec3e585d5014a038c309811f029e08ea08fc003006601c42e2811f0ce215c4390411f823e0f742e381872002407c7e341879a0e01ca08fc4e3023e3dd433085de82f700d40008003006600ac33d87cb0baa029407186131372251c194814f8b3a071c2e281239c8a0a8a071c003006604f431680350d7617140918ec106520e8c038867b0f962a44071814f0476002c4dc87ef0ef206a43f58d9a81c7137c33885e110162d02015c001014a00ac2b48245133500ae00080030c5a038c01980a50cf61f0c54087cb0baa04f430982b9120e242c6eb808b14f2167447f81c70b360e0c01581cb1192091c6ce402b800600042e2814b10ee00ac3818725059e00d446481d5039e060c0398de309f1038e05280010066000c0fe85c5042604f41d180e3029f15a45db40e3814a000c09e800100660cac762862d006a19ec3e58a910572241c485890f12121fac47f81cf01b10296000803300060294055c187175205ec192814f0155029600080330006038c0c380a51c2e0c940c941878c6e061a0c9cdef0d76385c0bd814f825619941da80730ba60ef2071c297064209d46f78e710c460f7409584e2814b000405286370c2600cc16b85c10d46134433d802b0f961f0c2ea8a81029e0c940718070829f000c01982d70b821a8c268814f0326038e11d8dd70016003c006808b01c61cd42ce81d30e09053e038817b025619946e180731bb61d040a740a5800602ac0008033030e02920c9c17b025619942878072830f0f8c4f18ef281530ca471f800b1e1d00060c38035006602a401280031bca196c190819311f2) (ReplayFast.packedGroup 6 0x31d464381cb0342244c4a7896d038623120d0c1a10d1624120d0c2b70d1622e207dc6a90d16186c4b4409194d617ec018805315a61af403fc2131b0625b2038c98b0d162592018ca6b060600c43068090806301c4535826f060603ec03f803100ab018c068828e8063101480d803100a901fe56986c900fe00dc13783030cfa12e41468091008a06345968601043a093410040fb95a629ac2f186c90d7a1b2c01b826f0606307c17b830f02c20a3c0488d910c020ffc202845309be37c480d84fb13be12e419984dd038e03ec4bc89951322262c4af808d127903ee30b87391e121f7c3c38b510b3a22f44c38971164624d2075c47508ee101431e407194d60c0c0308090806f0c0c34e826f06060a3c0658ddd00a6030401b828d031a08a435e807101d601e410e8661014a15bc031807b0d920f6c5b040eb84de04c42f9833316f1029603b807500e6005a01bc26f060600da047c437194d01c61378303051e032c1468ddd00a603040478229031a01c459683ef191e0872047c26f0606307c17b831f026101c61378303051e032c102405584de0c0c146828f10662cb406880379a6e307a018c26f06063e6c7ac828f012203240688601187a04c403c8161043a307a010c8b90d2622c2007c1750aa10036291808e8017005c5d4800f001a002c15c82c501d61f6200bc0171c5600dc11d800f001a002c344868d014a19ac3ac4017806e08ec01084c31afe0b0c01b823b004212fc6cd84c31afe0034007800b096a1f9c4508ce90362375c14a80fb1c2e22840d88dd701c20034005800f050e005c018841500e21de41c6835d15b62db43b9877714a617542bc864714f1008601b8021047500de1318d9b0a8a0a1c006800f001600dc018829d01b60a0c000888d001a003c00582631b3612e43f384e9098a35fc07d8e1709fa228402a8b4503410a761318d9b0b6a2e1414180fb0a8a04f414386bd138e18fc37e82c119d106863b481a0850703ec7158545027a003c006800b0d161a24346873b014a1d642168052834306843ec426381f6385c006800b001e0a1c00b807104c6092c7154263801a002c0078287002e01c421b80fb0a8a04f470b8001111a1fec3bb8ba70d7a271c34c86131a8503ee13180fb095208ec006800b001e0a1c00b84ad1b3610dc14187e700a62234274829d0ec616ac3bc835d05632abc14fc4670be217bc087429d84c60a746eb84b1057635fa07dc29d1bae098c2588d7f01f60aec5c240fb801a003c0058287006203ea14ec8a100aa283c674826309622cda131cb1b001e002c00689f708b2098a14ac2b517090a1e7ed8b85050e3dca141c4a305050a1e143800f001a002c00086c31816362c4464287801e00340058f0f04ea150a141c45113ed098e131888c84d7370411c886884cb10fc42842638d1638aa12cc4b319bd09561e984d484970e3436b8a60844f089c03f81f882b709b45cd414384da3454656815b0285091e4b6897912be321c3e387fa848b028437c42439116000445342418a0e13f448980011209074e0e986ee847f12d4691422382c20cc20facc0f129d070e2748b4482fb0bdc17881611b91055e23784731ce503c60a2815702f9034e25180d30d09035e4928a611241034e51c81f5094611442d585b501a6395406b80ed81e607dc23a40d78d961af4251845101ae37c46018357019a030c031840506d600e44fb80ed042626544bc8983127a262c4c884370b0a179471040ed8802123206bc6bd0d96128c22882230932125407680f109f6070c06b899512f2260c49e823f1315070e02e8661038600e480d41c380ba198463e853f083e195c0e1423f886e26442c285e50c9a1ee43cb857906ae37c2111c0611a9237c2109c6890d16259a105c27b0aa907f66458166838711443f08f7713ed059e64c892881a737c42da81f702ce034c251845114721af42d585b503ee03dc07c81c3092a09b43658c0301a207f45e182099eb2018a0fec26d080a0dac01c8a6b1e1e14fc80f807d0edd070e6a4834314da00dc202807d203e29ac19840d38b6a07dc2d5816701ee070c5cc8d4900be034c60141c388a2128c2d585b51a6607f40fb816701f228e436586bd03ea14fc03e847701ee0114069805f00ba0dec70e8269002a070c0fc829f0ced07f667e8d2283ef128c2288d4f13f1059e251845103ee01ec0b38a6d173107de5ba847683eb16c43648cb883d7114423a41e5897a115c23c41e18bde286a0ebc7fb12d9074e3a68a810ff506f60de806282e313b40b841cf867e0e4a0e5c9af12c106a634589688333361c067819397860dc423e41878d1626520bdccbf08d5053e0b3813c827f018c51d8c04827b14ec00085408133000404c40598cf613a427e8058827306b40ec81fe80b31f143e187cd144e2a043c784670fea15241ab805882471a642018566822b034425e8baf0229046e2a2895f190e1baa087c76d144e2a443c483ad1ca21542084c6cb0d31041e52486d3097e12b4029894f12f2257c558896c812309bc1478bd301a208dc031403588e604fc67a8661204100ce02085ad04a900964a781e11305000601a8053000200cc01286370821009604880250002147401986b30d6e18e40838ba8812300cc000851d004a221401980250002147437e80910d6e0ce4083c0010822075c76240eb9142))))) (q (q (q (ReplayFast.packedGroup 6 0x24e04980728027004c0984011802204c207ec01101f901b6194806c87770e64257849a872f0c841cb438b8d26249a1b6c4e91c49038e03e8079027a038a191c37508f90bbe346891a8287050c46040e19eae3e0c2418ab301c222ca083c8810652041a16bc6c505220c94191810685231b1435b86b50c720d6a145c747203e01ca13ec1af1ed909ce13d827c83cb19cc1538197103906a60578d9e828706a414589390286130c258805312d2261c34589950d7a252c4ba895b12d213a427e8b4912fe061e652808c828706a402989691636061a02bc0f3008e015c0a18eb282b3158c2b38527089103fe06784bd008e04545bb82d702b2079453e80ff17de09cc1bb8d870b7a0a420f2c2d7097a2ddc0ac81e519ce03fa0d4c33705de12f44ca901b03510cde35e8ca085f3033c78242ef897a1a1465086bd132a1a2c4b482470d2e00e2174cacb03390a2e37a86bd1d161bd435e899503521314029901b048e0dc466042518616210a123c4bd011a348c0668f148483033c6cb4151920e090448140ab828e08d4145830c811b02ac0008d27073a00c4029846508a6094436582e9048e128c25e867d09720be434489951546262c5aa893d09f6023426f850f05de178c7868d3302a22ada17cc98d132225644c289371952185c28382898f420cda123c0ab0002349c0188b3904a21b2c174805308a60e7423a8d231cbe33d414480d3048e1a244c68959130a092c524893685132ce47558b390d12332a128c053000a1a7425e8cc10e021d9a110c4a912a102ae110839d071601fc35e80a312ce02ac4824221871601fc35e839d01461a3c486838b00620882055c36d0715028e13a832101561ad42138e5b0c7e2e84128828905f20c1c051813086db1a3c01882ad11d90d8e4fd88c486030b0c45c421585fe085418043458c6e18e400542bf92de25cc2f2897483eb0afc4a740d58b5607d42b5848f01aa17ec668859106da0d141b140d581a603544a4868918221af44a740d58b562a0c069805303ea15ac02283bb01aa22e41dcc2c311d903560fa856b0b562a0c02283bb01aa034c029868f07710eee2d5815b08290ace0578d3a83eb16ac0fa80d300a60acc518838a8567034c1dd8053191507d606980530b562a0c06a82b30ad2320c35e81f501a6014c01883b90d7a1a3c109896c877b1a244b643bb94661af40c043b9873a3b8c4b988bf12ce23d42748d7d0ed2289c28087891322154435e8a3319510ace06985ab056601cc0d7848f0ccd0ed648d8917116235f447243959b4202941ca43b38d26245a1d8c69311f902a676080a887571a4c4b243a9872e349a1d0cda1072a000c05240ad815a01ca1cecaf10d922f3c73786c9179e2bc42fa839780020e2a1cac81306b600221c9c6b502d21aca1c5cd671802248a1c4c5a50c0d0e16444888117f6002a1c0c8eb192a141c00088fa84e309c4139807286ff37041858a3b10d10df6065828e86b7149c1ad4369884e04f20dec1bd05190d8e2b482ed116d0d8600a8351169d0d6e294800a84fb09f4039433f8c5e18c4005433d8c3a4024326433984de0bda199c6710657176c21085de860319c422d84590bb617841ff83e685ff117422d807285eb05a400542eb863a373a16bc4bd019e0442123c99512f2060449e898b048e253c08dc05302360afe274896c848f257c0c0893d13160e344ca8979086e229c4338823097a1a1462c8983057e406c4b68c87048e1fec0b781730f461dcc3bb861f0c3a294c54889b1142e0d6c4f042bf93160e341ab83a70e9e1d345298a8116be1fd44b641818b6a06046d5894e83031194029848f0b6a0b5c0c08c87057d0b7e25c82ca85af0b5c369894e85af00c449484650597014c64d42bf88ca014c2da8181109a0afa06dc4c5008216d47598c290026224403d83a301b50afe4b6897909d2119478c41818d962082010c5b10b5619f416586fd098600844bf893312f622ec4be8909071a31740708dea804311fc25a8053098619f401882bf1a4e21a434e85e3154e2f0c01081810806366427d848706ba15e43c98a81167e2b8a15fc2bf125d0b2e2d5867d059600c42d142cb8b620b2c2938529101a005a165c109098636c435b8d050c6e106c55381811b310afe018869312290ace13e8782853f3714179429d8c3610dc1ae829f1c450a6e17b82f102c20cca14aca53144e3df2143c53700150a0e347898c84c725e44ca800f886e003a126c68912cd08ee25a8e1108ee3374063c0c700e508a62e2850f00e5087625884a3173a09b40aa881d0b1a122c2c0420584321972100c46108be01ca03bc16917e501d64b18967158a25a2039c07300ee01d400541c38d1a1a4c4af800112a106c65a186ba8343010465980f3169a0574448411f8b5a34e2083c00b0a4e221207ac68d11f903562548712818b1a4c49740a58652002a048c2c111a500de78886b5084e1ada018c30304de00c401b80c9051d00de0188011006e047c19780c501221984535409184de0c0c17b8f01045a29aa038c06107e900c656986c90d7a1b2c01b826f060629ac018805301220a3414780af01aa0cbc02f8aa705ee2de42e685c90432173c596830f014a068418f80f51776116c1a684dd0a7210a40e3842b089e01c464381b1129e25e44b6810709d229c20d8c29b03510686029867708b6) (ReplayFast.packedGroup 6 0xa1e066847c84bf09d40798cad103a079410c85830776389c20f85e0848f091c2f984e109ca107c005424782561d7a11fc67508e908c6136828e821315b4084410389fa001c081854a804f0184306802683870e7c1e941b38c3e37a2083c6fd0119031636280c50d05038671b83931aca002a062c231004612a40e186c5018a041c04640c5818a1b140c340c589861eac1ce8231004600041d58001098612fc25a823100462cf43628545047e038427d80c514a6299434986b3111624bc4a08613031d0316118802300021b1426184bf167a08fc07084fb0f3e06cc062423f896a12fc3b9877714a62a442ea823f120223fc1ae838d14f20e9c3238578847f08c401184c300021a4c15b88b884630b5c04641f3987627320e9c041027211142608c4d079a0d0c0608f63022106fe29287e4829b14d4143412f8a5e14ac00540fd81fa057c00840fd9f5a057c00940d78956269a04ac16501f9023e29e80728077062c0df4023804600ec2d480d700a6322c0a689288077035c029891b122e008c04784e9123a04bc01d408f873a249404a891501ae014c48d891700462484006891d03d624640e9808f00af12c402b41d3922e22c400782cd0f16232c3b583b5056611a2097c37f07d5025647e8095001a247448a80d7122e014c48d8921025e24a41ce892503a607ac48c86bd16c507ae2748b9e83a7008c0228415107d04be06b80531911035e00680d6820f041c14840d783e604bc011839d01ae11442518ebd03d60dbc0fb40d7924a07cc48a891d025e035c4658023124224640e9823f1251074e000891b03a60cdc45841f781ee07da0f9c819004504be77280d7873a04bc01185ab18b2035c49481f30ce603241b785910bf63baa0f9c92900461a2449185fb0ad2104c2c841098ad601ca06bc2db004500e65bd87fa80472484084803901ae1af45d989250da62454011891d0002246c65086831162128c48c84fd1b96248c37e8af4825f23f4047812e81af091c1ce88cb0072000448d81091242249406b89150b761af433f8cb9097a24640e988b081af042425c86830d7a00e61ce89290212247c49283eb1236114c046803903e6246406984a31be20f447eb835713ca0f942be83c10f260e0c50680d683e7248401c810908a602346818a4f0d962474125891509721b4c80d8d2311960d9c06181f2807323f47728039025f0adc458410980a604bc084839d0d7a30cc23882c88213014c48d8917123e24541ce8925046204242748247801a2472084c8b1122e0d7455784670bc6289c3c48109001e2472118c39d124a2454029891b122e247c4908a09123a091c1188918848f13a45144231873a16bc047c00d123a00e448d892504621af44268b631942304448a8919122e023c48f42319252322c01cc05304be12f4721808d048e406c6918fd70cc202ac18680390462334410180411a65097e3e980528077014c1ce8925124204bc35e8c11194a248c0068615123a1a642f190350f721dac1da803b16c6245456f8918847f322c08cc08d0bf6114c05080c90e1100ee2a2803b023204be645892882331af437a400d87520034494811910d1003608c8c8b0d4204bc472800d0bee247a006cc8b02320424493823f0d9a00d4350812f11ca40041ee8917001a2a2c1ab835d080e10fc48a412f850227a4097423f8d32046608c83c71252322c11f89270d96293c029423f8232180433082c511ca2f0c1be83f4823323f408c82b9124d046633086cb0d3a051c08c82911252322c11f805282330cb41e388fd0dfa025615688e4801b19e41f48095023224641ab835d122a19ec3e58ba704be0ebc25383f7191624a43608523001a22248248b4687ef1464675899a87d32a7c4ea41198ff221ec2a28119165e19ec2ac87c514a615e42f18225186a1a2c43489288233025448c84650aea0b1447286fd0d8224a464584590a323edc08c8aad2002097c2f18e1e812b1fe443d883d0a8a19ec3e287c314a62a041fb8559152e15f42bc8225186a1bcc34584d31252120404a83e911ca068c36a838f12410fde33d87cb174e0d5c1ae8fbf04bf24543fc887b0a8a1bf471686c1124a24a4645868b04be04dc3308d8e84bf30d427b85f104be1dfc329864f0e5610320a9c9d502a50fc60648676825f1a3408483f9124d00d634686a31a4e322c22983f1123a0fdc3508699006a0fec2b4812f06ee2d4c055855308ed0fee34c80a108a60fec7b783dd07f30b141fc43fb88a62d9c23b855302310fe680088e4806b114c6dd901b1c7212dc2ad803509c10fde330900707eb0b4445843f199161a343518d270cf215141f88dbb088e19840a38f2a87e3349c33c83570cf61f1452984470bc617ec75843ef86ba17c412f8b110f6e2c32149c27105250fae345892887d3000448d8a8b0dfa13a4360891c87a70bfc32483c303b62b0a1e8c71701190f3e63d81b50261068625781a0878f1b04083888106b61ada1e1c4ab196506ae7fe81aa8147000405140e188fe0382122c00104890f060648f70847704c411d439f84ee0e7a1bec26d06f90bae13a82ea877f09b4656427988aa3372098c45504f1032613b813080e703240394121824201ca093c12700e503de07b80728187030c03940c1818201ca096c12d00e5027e04f807284f3115c039413184f201ca053c0a700e5)) (q (ReplayFast.packedGroup 6 0x228c029888b021e220c44380890286223c2748a711561050e03688a300a6050a087c06d1146001443780d303a6223c03688a3000a21bc44180531116075c43f810f01aa224a0ebc06d11460014247886e83a7074c03686cb1145074e03688a300ca019c025806900920134002886f1466304451c887f0caa220c029888b021e315c447410f86ba012c0268005011213a40878744830311ec1bb836f17860a4a090c12100c5059e44784fd106d021e11680ea810b13f42838242810708ec7d9406d857221dc0b388a7010e227c162887305a221ac0418887077e1924193806d1c9227aa041c1670486020c4478085011213f40eb41678106223c042808902ce07a4443416780ca019c025806900920134002886f057221dc168886b058a21cc3248cb7073e0bfc0ed81c7077e1a8c041888f010a022454785d51612226c33d87cd0f1e1a2c2a7888b09f608a411184e0810f19ec15c887705a221ac041888f010a02243e6878f0a9e099c27d8087048613a427e8166810f021c3e541298f1a021e5d38180810704a404182d110d5020e04182c510e5020e002886f038609b433c808700d2019c032804d0092022402581d30ce208ec11880830982091432a82630b66227c04c837b11161794345823e84c7010409c80c1068e0d341e442458b5a056a11dc9a3035a04c20e9c00510de070c0e98083810619ea0e9c00510de3ecc11880af1106021c034806700ca0134024808900961304020867b152e1f2c1ab8ba7047619540e985b3113e32dc1bd8d1b0c36179411fc8a7078e226a0e9c00510de130402080870112074c1e6889f087e0dec2f19000847716b415781bb1b4a1662118c00510de070c443806900ce01940268049009634ec32a823b04623c1211dc88310fe19ec1ae83c0846306dc0d684c100823124088806301ba3d8c21f8365076a0f120fbcc6904c907d60648367047d07a628381d78dc6153a0c0c06500ce012c0348049009a32dc04380890c361942002c005059e228a0b3ccb5110500160328067009601a4024804d196e0e7444f816710fe001444180531116060445380c50d7a223c0f582cd110e2d8c43541b98d2621ea08ac0311915001608a888f0d9612d40028143911603140a141158a8a059c0f381b9022a0b344354115808e04520b3c181114e1af41218167111e0e7444f8087010a02240eb8613138e13ec0f4888309d22b642a641e98302229c35e81e883af060445386bd0486059c447839d113e346c3df878f03ae220c0f4c4b90d05075e042808909d215420c0c18103730b04439418180621a3443d4167897e031445386cb000a1a2c44541438d16229a08dc36708e9046666885fb0b2222dc1fe900081db2934031401781da060400b41178d961a0200bc01700a60464046866b02cd005e08c82d7002e260c14880ed0232045c0f4808c822f06bc0dc823a802f046468c8453096a15d40468d33022e3f5c67d8fb7002e257c19685e307e6091208cc143011a046c07681d7130616ac2fd85690b2616440d781b906de0ddc098811900c5075e0fa898b02860e74046811b01da079c2ba8181127a07dc229901b1a66137c2728fd7185e04944f181d7025907de4af838d132a25e421b8867114e25b464381f70ff61e8c0b781750eee187c30e850c83eb050c06980ec82870e744ca811b12f203b40f3894f00a607d462c8983030224f401284370561046e08d84bd118a050c81c41f783ee25e20a1c979023612f44628175131612e449e84651546128c1ce814303ef25b464387fb16f60d520a1c11b073a023437e867d097200c425e8453198e14f41db826d10ba01cc1188dbb0d2e07da08dc0ed030225e40a1878b0ed6046c26480ed01aa00941d583a68237050c3c58775127a25e4258811b12bd050e49e897904c60404258895f00a625b40fa8b31073a050a131c93d118a25e402981f5073a098a1e9c3e504e50f46292800a83d315a40f44083943a020a1e0c7cb152233821ddc26d0c92379c65643b5870636f21d7c42f09fe15221d3c467129d0dee33d8a210ca50db65e5856b01810cde1e78b1485bf140c1b642cb9a3a0b2c36886fd07510af6217861905790b2e3688997058a2b4c47d42c988a601fa159c201025a139479b8246855f10fc1b983cc838b00c4159419984ea1a8423a81c5060e19c40988219137a0ccc1644119818e11da076c8e101da3a5207fc2730ced03b6076826d1fa903b6076803100460b7c47080ed01fe06642eb40ff80620b2c01140ed8c42046448980ed01fe23ec15788e084c3115423b8475019a075e33081e28237262c02981d682330464076c94f01da24f419b8979073a265408d898a82330e740238337022a02044bc893d01da257c4708995011a10dc130898b0b7617ec1c681190ad225b43fd86590eee184c54885db074e200c1ab87f681db1884258837b129e11440768fd48757014c0fa437b8c42238419b846500ae3f4a1aac97914ee265219bc08d11c21b2c37e8e94845708ac2ee417d848205f2196c3570aea24f410b879b0c263bea186c38307b60d5216dcc9b00450b5e04680c5193619ac00642c998f21902002c00500a50ace3468022852317ec046424185e20c7c18e800a82f7294c513817b0af9045625e8115048107de2298d03000234cc1bd8f4f03ee018461789df1fb1) (q (ReplayFast.packedGroup 6 0x3c46983a5058e015c45c40218a8a321c4a8801712ca19e401c800f11a602444b18809006e186c6c2818f0371003e33c8039004225040488965007a003c2a280c50e2612fc2548017016224ba007c961001e24bc1178017125e213445c82c3006f0454476400f8cf200e40108941001e13cc27a803d0122258c4b281e7101210dc01b86bd002e092c30d89511c462a0c2f888b903921e5c5a88a0b14ba061405b403d8cf200e4048896312ca00844a0800f03ce20242da892f06ba0b5c4b0843709ea13cc01b86bd002e186c71185f1039202543cb875116a21bc450583ad14ba061401e80b7858606ca058c9510c360552010c0b11172008465040b18042041c1dc402192ca034c4a8839d12d2099c010824b0161008616b8960801f003c4a080b7194222e401083b8816f0e74007894112d21b2c06986bd12c2254400b80b104962592058c679125e2fa45244021801e2504069839d020e1b2c4a8896912ca003c4a086d3125e2584083824b04cd003e0108961001e22e40f386790072213449780b10d7a005c4b28091053a258a058c00f117221344978679007200844b0809112c62d8c4b28a2912a1008600785a11171003e16188ed001e2584365811718661a0c0108220801f0b0c47680310046061c16188ed01be2544247892f016213ec01886790072079c35e89c70c2610dc048896306ba25944048175001e29544fa8e230f1602dc4b385ef0f2e2d440f981b30b3a074448240df816225942a28679007202444b1847f1452321c117892e8163259416188ed0062008c33c80390122258c0588951145224bc61986bd030d02c64b280b10f1619e401c848f16ae24ba058c679007202444b182c311da1e5c3b580b112a2123c4978a0b08da067c0578f05056e2412058cb510eea1dac3cb880908ce11a459f8483192e28641ac80af016202dc48280df1e0a06ac0cf8bdc830f1a3400b4091830e0244133c6bd002d03564018abe81230454476826701aa0242133c96511da0c0433c80390c36254435181870d96321c4b08817125e10dc14440378cf200da0f9c3ed069900de4b5808d034e25ac1338037120a00e44b0808d0dfa23b41ce8c8b002e0e144a8896503e6250465088b902ea0d3427d80910e6e24bc21b82da869b220435982770d6d0b6e3e38ab283e700e44b5808d04ce32944b18037120a322c00b8965070a254444089610dfa23b41ce82c311721bd4497887903e613ec13b86b284cf023406281a705b500de4b5808d034e25ac14b8c8b002e00dc56c896b011a1bf44768ca512c60b044698965069a250416188b916c61a1c4a88267125e0e4c3098a2a869b25ac4b289610072034c39b895104ce24bc1c9861315bd0cb603e807902790ac6000838b12d5043e087872503a909de1588637014901a613b8068864b032407b881c8577029435686af085108ae1158b42856331b419842af88a2349214dc1ad1e090a561368d86852701cc23b42919f321982133c13d00163b9c35b4111819e12ec020866317620442132c6091fed098e33a823a814b0c9c052424781b63512122c3710941090e33a82d1059e22ec11d88d6847f328c5de42318ad615b406042298b5a0db4122422384322ed210ec97712ba3eac27e800112d5074e2298246824f1a2c00b4085824e02120d9c35d141615e411281d282ab20240aa89628053036c0424005805200140d941e1800a07820f4c029000a0a520ebc029000a27420e9c0050e3905260148148835700140d541c9800a00a428541b9805200143da418f805200140e44167805200143344155800a063a0a1c005186902ce0148005016504a600287ae824f00a436a411d805200144d8410f8052001438140db800a00a437f406b8052001403540b9800a1b72028c00500a1025600286f6811300144f04085800a1bca034c2a7012a0a8a033c27101820a3a032c6fd042500be3498928805b14841e8402990ae02140328ffd00d2214c3d2875500ce00b4533884914662104533884900ce00b4014802f011102167fe806910a61e943aa8a671092019c0168029005e02145198841011328e46698844810b019c41a8ffd00d2214c3cf8a53005a299c4248831010a20e43418089147212b40cf884514162102042c02d14ce21240338b63057620b2034c069010a20d2044cb6314720552042c02d14ce21240338b63105a304441882bb0d021a0c10e883880d301a4033400380060532036c521078500b60338a67109200b4017808510a61af4433806d073a217c52e87a50d961d5442782c11062034c422848f114a2102036c06d10690216036883500d301a4032406d8d7a00c4433868d107901a653380d51091019e431802d005e304a032c2c1106101361c088ee80970c94179811d1e29012610c8211024e04741ed8062807f01e403d8241053500e64b4839d12d5006600280191a5600fa002c10f110e01b4451800511160224046879d0d96223c0428243073a227c0948836800b0224087888700ca019c02580690092013465b806d11460014437868b114e031435e888f0e6e21fc01c8166811301b445180531116022443980310371022603688a300a6222c441839d113e0194033804b00d201240268cb7021e221c002886f01120a040e980b910d6050c4478085156207ac3c5887f0eea2df406d41d380da) (ReplayFast.packedGroup 6 0x10e01180428477008c80840998046026211cc0231e5908c60118ef4845f008c78f422980463c92111c02319c9088601188de842f008c4bb42138046207a104c0230da107f6011898e83ef008c48841f38046264a0f8c0231275077e01184cc83a7008c4ae41d18046133a0e5c0231299072601188f8834b008c4614199804616fa0cac0231311063601185b68313008c4c04181804616e20b4c4510a7a0004136885d01ee023c05682a5051e058472741298b660652093c0231dc1046e2b583470b2d037e0f882d28167176c02485d8811b0004002405380ba032c128402380a6008c33c868d001e000400280530d26008a040c18d0349014e04681a700a6020435e81a68103037c2298401010102a62b881988117114413a885d080203da029c053000a1af4093407f8d16001203ac357080d01960118926802f04240c0400f802e265a002c1cb001e25ac0b4806500fe003c4b58075128220240e4826d1e0a34ec4b2819f051e258c181867b13ae0d7c48d83a90f8a1f2c3e783590dfa294c2ea86bf12d22f74045830f05b20c4c15282a301ba071c2ce818901660012045c00f12d6046c4b080650392259403a894100fe34ec4b1867b0f8a294c782819f04da0a3c18183a90dfa1afc4b48bdd0f9e1ba43e6878f0f862a043e585d5174e275c1ab8b2f125e0d7c0898bc305f62ca40db829b10120b4445c811512a2022c054833b0c96153c0948550815305b40b78173185a02247b180050b3615bc1b0830c80cb003c08d806480ff003c08d80a900cb25b40fe807f00ca1b440d9c5f514d502a6007896b01520742089c303178618041d440a9801e25ac0d980a911a6003c167896a815309b40ef8677022609b40ef8677001e25ac08d896112ca01d44a08e4b12d219ec3e18a810f9617545d380af03a620244a88b95143203041a880a901ba2e4c241892f025208a44b140a984da283c13f82a5064202a41d486371ba9077e007896b023625844b280751282392c4b4867b0f862a043e585d5174e02bc54b826d03a62024118896306ba24bc08a8951143204a424180dd141e0a940ec8321018215bc1d4412989ea13cc2a3850902ce194c32885f1025200120e9c00f12d601d43cc894080eb003c4b5807512a2395c0d94075801e25ac03a80cf03670b4445c40758236258403a847b06ae06040e98a6b200207f41b88e4b125e25a40d98bc112c9074e4b185e3138606ca0c0c47b03020ddc2c79000838b15c458141bd84da2f0c1be8208831f09b45e1837d037903f6137832106fa296c07e82a480eb01d409840fb8f8628943e585d50c3603ec592830f01ba305a04dc219066501d60c78967077a06cc3e28a53001e25ac08d81350cea19c40c7896708ca25840e98969038a23b41e7896300ea179415e8ae7033e25943e585d50f8a1ea430a859d18ba071c1a0809b0339074e72581ca831f003c4b5818f0cea0b3c16282d111a623b411d88b8831f14f40e54169859e234a0aec5e314d5046e007896b02360714476818f0cf61f1416888b9057224140ae85e314a6258c0b4857b1576067c4978ed71b4a130434b84030abd05760e288ed10d205720c7c1c511da0dfc4b6868912ce17ec0aeca6b03f9046e08d8940824721a46e0815d06060ea208dc00f12d60b1409140c78262046c063416982d225b40c78c39191505a6007896b03a2063c363835b02d235920c7c1c9031e25b41ad81690d8235944b641c98392241201ecdc110d212cc01e8476831f003c4b582b9120a1a8c0fe8275031d048e09188ec831f003c4b582cf058a0b4446988ed11720c0c146819f0376323c03a4169884e05a40c7896d06b6003c4b582cf11a607144768e1303a30ae448241cb838a23b20c7c18f1915072600782b912d5063e0c781a70499063e007896b0d5625b40fe821305720b14168890511da22e413a8cc282d3095c17a412184ae05a4213800a8093085c108804900160f5c1f0812082b704c451e818e8247003c4b582cf05720b444698905117209b404140338b5a06ec091815b0065028e36083c70145071600782c512d5002600489eb014906ce007867b12d5068612a8694833309ec5f240c7826211d423b8371018e018a0c7c131052502060d38081030f09cc1594177879e060423981090b2d05763608aa481431f0c5408ae28103020434b80a082ab09e423b8475018603341bb856d0621053e1bb8336827b319415841238462396208bc287147504560d08113873e0bfa06fc0df002d041e0bb80ef0225037e345800e81a70d7c27740c583b2088a05bc43900a21d9205ac18b03bd02c61908a10810b02d405d8084812b2cac3238aba812319d43388a79071a184c2cf85db038e0ba2040c4531e2a04946bd83d303a5015e1cd8c0c807b1a5c0a3823900c6048c201855f02ba101423a84551c32157c0a38063021607da01cc001039500de338847680633d8c15340218832053c09e815d0225003e04680210d7a1a7400788d3006218045e182c111d900c657580218042258400b808d0cd6322a010c017001e234c04889630cf200844a0808d191600e401888ed12ca0ad430d89050e52178c01b82cd117100de018839d097a02042dd819906e23322010c00f0042241415a88d28043005c0e2802111da00dc4978301002e003c177868904be259a01bc4650a8a)))) (q (q (ReplayFast.packedGroup 6 0xa6c14580f702ae04cc0564151801e03ae3458071801e11fc0dc807101a2033c0d282cd044203ac0a882150d1207f478a82411785054606881b90606324c535869d04e2018c1ff836b1c720162075c0cf0372077c11c8d33042a001464980eb14d501c60dc847f001e0284136828f00e211dc23d8303178634cc202800500b21a640b1855306d20cb40cd8250814302840a8834b001d05460508299024e036472a811103e2074c1318fb3042e033c23d835702a2392c241817f0eee2a445d281948533049c06c8e550222098c7d98151014207dc0e981f105322dfc0ca40a1824e036472a82631f660544088867b057202821a5c127069603d4093834b027903d615c80f482a3087415c815086970c0c6ee434783720d0467a800505120ff471c4341837211dc23d855307fa016219dc6110675027e04f8b188677018c23b81470d410cde05c877e865f099c02c427184e2356c0394325824a0c942fc812c864b093c2b785d884f73e3c1f9800b040209ec02c430184ce0fcc180430d861a07ca189c5d90482018a015c4e9090611a406e802a86231a4c032430d8c360652180c20104ce0bee13c805885eb090402c42ef8c26066a174c1d700b10b8e092800485b3330417942d7825a0a22165c68b03710b1e17f81d2827704ec0a142bf85e619d414442bd86963432159c11f05650ad634781fc8507080402c418b8262333c00a80218316008213ec14f031d097e0fe807702e5020619c85f3010101e603c8081007d08fe1818a47065e0a3a115c27d04be002a10fc251001d085602c8f5b0009074625d8a4c82e71a24007416f84ea0c0c6c3402982e605bc014407780ee07f20a6c38f06b21b6207cc26d0f8a1f0c5138a8108d2120c05780dd1e0a0a9c08681ef01690306001800901820ad42f18869057e087c136867b011a1f0c540800701ba0e5c15240c185060232001c003001203042f1807d043e094c1938e130c4901f61938e1300f201f413686391ef2085433b856f0649030600180090bc6023404780c1029a03e20d8c061200103e610f80f90cd905362f183bf0d5a1a62060c14d0bc6023c06040f980fe0b442f288c0818337941d4408f829a09b404683850182114442e8d03011e03dc056823f093a058405283210d5a1074099805d036103061c2826d01820d1435680f9054903061e3814d0d76029406086710bb20f5c80040c18d7602946f2826d1a0619dc2b780f7093a125c1cc841d03a208ac0d883bb0182394a10fc1fd03e617940c4419d843e067215ac9590bca2552010c069014e0a9a004c2b5039209341e3802080071afc0018008856f16442cb85ad10050ad603b88f481b303640fb82b3856a0882129c64904a60efa0bcc1790ac10ac62608041078a356421f843d044e33040d440fd8a0e03f2059c1c501650046268801080271344009429d89a22e52149c4d107cd04ce2688132800b1394002428989c20012096c12d00090a1e1ef8004824b0494002412b8256001213fc3d9000909f6297800484f7147c00242798a36001213bc5190009099e1f1800484bf14ac002425587aa0012127c3e5000909061ee80048403080400241d788b200120dcc453000903f630d81b881db095c13b4085896603b2000c00101f9006e00d808480630324018401f803e075a062c27b0189028e61c80a280af15bc02b41198ad204620d4c2750481061e2b6827c80930864024417f82fe07ca070c6c101c104be54c821282531afc1d0412185c6065207dd02b03f90266799800e80ff35bc0fe407b9922088203bc0010d1e0012037c2c50041016626f8004809b138c00240219922093416888ad00ee23ac026806f00f6239c02080591e660b8c01088f70cf6309407d868d01ba0264472863b0551016603b824d11d601bc026867b0f862a0424180dd00b20a9a03dc07700f623aa03bc2d1115a3244126811500ee071c16888ad05c601fc1c18c1280ff324412681db01e60e7c17f849d1c9204bc03f8f3280ef093464882d1115a03cc1cf82ff0afe0aa413a80c9024204a403b8ed5064e38d2094c24d019209d43398c9105a222b41cf839b19e20294799868911ea22746394121849a324416888ad01e60e7c17f82e30c2604845e6849c80f711fc02686cf11e501be0e382e300de3054473406f85c6071c16888ad004219ec03787cb1e66175466a859c80df0004002824d19220b44456804111de19ec3e287c30f9a289c540878f000e037402c82a50652345c25d88e909d211a40d48a8c80b30004002827515fd00861268c910b6601bc02080590042041c2228c4d0d9a33a4211855e804309346488059030e3ccc02085b311de04541c088eb00423b54127867b0f862a0434488f50bea0954474825f02520f3403d862f06ce345c0e28f6284bf1104664425588ca1a2c240800507061714438424f849e2c020c3c5b300de01041ca81150042002202ccc91008216cc26084af097623bc47588e9030e23ec00080590009061e58084af11d61304026824d192216cc0378a930cf61a2c3e180051502120c06e82550ae215bc0c3425584ea17d4407800b063e0a92127c5f50ad20e24664402d81e60e7c17f83c301ae00b40ed8e3d0afe093c12b867301920d2c2f042518d1207f209ec68d00c9008e011813c849b008c7a5421d80460872125c0230595) (ReplayFast.packedGroup 6 0x27e25b809e81570214048800700e201542fd8c4f060a330418383771c2203a423d4071990601f462786a100e202860928a3a812302840dc867b0f8a1f2c52985d5005e04d409881b901220b22050c0dd096e001c70784751a66028407582148143037425b84751a66383c05580550522098405040ab81ba12dc23a886d010a34cc00380ab000a09e40438cc10d2e0dac0528046810f1a8404381a8805f00d401740dd81ba03de00380f1806a0262048c2190d1624f44c180911315037600380dd010603ae345809881d3069c2ae855b0aa61a841838cc119ea11cc6a682eb0f620f5c005831f02d5020e0d3807d01063c5206ec007008f0b1459c403f84ea00fc030840508f633d4231829e807f09d4031822d05ee06a401f8cf516ce004c023401788a2127c291801681a31a4c00640cf99060ea2060c2af09420d9c06180cd048a018c22884b7015a19842b8820f0bbe176c195829304ee0a246368ebe815b07441488cc8815706e469a8058814b09041a080a187e6030a04fc47502aa0ddc2c48cc881273304139833b1aea1a8202eccf500ba051c1828463018d017678a820500ba031a047c6e118720ea2042c0070499020e0dc82e3024a34cc71c828880e306e414480711c7101f60dc8cc1068e281c5e38d2f000901ce0dc8a7b04ee33d41444071800a32ec1444069841a082c01f801080a7185c3448378808f0a1c17d40459572260a01ec07d011d00de345800e80330c440464017892e20ec24a4007814209b40038037007a18940348071011a005c023805300e62174347807e802f00640508007007a1894034807104da19dc00b8e4b00c20a040018245008a384c13480eb033e2ca416888ba808b001c01e862501420064122804500e2392c034826d0cee005c0c68139011a0c84194832702d2020c70a809f054238d2041c06900be09b414d847b06d603dc14580ad1ce604ca038c071003200dc02f830314d61a74305820880e3001c01e82d106c5011e04181df08ed00f600c8037014209b417c80cf052a00f403481ad08f60dac7b180ad01e204340f78030807b001c050816f007a392c68882cf1ffd00f600c814f01420be413680cf105e064433b80a10032053c13682f900c22a145968007006e067c02f81b905461a2c12580a5007a1984199403d850203045948242806f006400380a11c5a00f4181804705f2033c25b8fb31cae00dc23e81b907fa10141b888b710d201563458228808f001c02a82d1008d015600c805f00c20284003862500d2021401e8e2d00aa18340bb8e1080ab01140c680eb03fe076c6fb4047800e02843128069007a0c0c0cf80ab037611ec45d835713ad00f6716801900be001c050826d052a0a3478a819f00fe18940dd82d111822b1445d4019800e02841368bc3052a0a3c14680d100c606dc312400781420064136800701ba00f417c8295046a011c54282a6808f00f406780a1052a0be415781d306162f0c0b781010032001c06e826d052e0a040f3811100d206b416a847b0e620dac3888093015a03a40a58133011a01c201ec0a104da06941668221061200f45e18054807b02840d282cd044201a41368047010611ec23b8405007a0234434815703bd011e05081a5059a08840348019000e0374136804704e21a8402f8f1503fa0ffc20181730cee1a74152834f0575011e05081a5059a088400c800701ba09b4089804708e62a6c0ad40eb808a0634101404781420694166822100d211d400c800701ba09b40238ca3054e1a640ed81d900e621741a7835303fa101c2ad8689001e02945dc843b0471011e05081a5059a088413680690ced00f616682210142006401e81d302ca058a01ec00f014203ac00cc27d034a0b341108d3b03763bf408480d118ee2f0a003c0a1008e001c11082cd034a033c14a84bb0325001e0508047000e003c184811104da01a404180d1010a018c122805300e61a2c13f8265042a08245694007861209b4034808301a2018c122826d00d2020c05781951c9607cc0468111034a079c1d281d300a600f410b821d000e05d43bb877b0eea2e9c385878b02e233e4039810510ba00640fe8615040d020e147847b06e22f0a023c0a104da07c40a88e4b03e6011c11080690336033c72a808308f6074c10b819506ae3d020cdc0a102a2011c1108e4b011a09b4022819b02ae0634789807310ba0ad20cdc047044207c40e9819b038e377c0ca419b814201141368e4b1c0e063470a406988a204c4131805383b201a2023ce4b03e602340f880a104da079c1668047034a0be4067829500a608d40e08157178606440e98677032a0e340cd847d096e290c242821703da1ddc21b8c36833711bc20288691b2d0546050826d02a2074c22881650cee058c11081e5059a03cc0d2416388a202841368e55008a066c1818bc302c611ec14d8d3306d603dc02c82a703b608aa0b1c26d015608540b1827f00e5066e22880a104da19dc14782710d3a1a8406883490c1611d424f820882cb1144050826d02ae034406781a5008a0b341108165060629ac423828d1e2a09c461e807900250596050815701a2059478a83a882cb02840ab80cf034a0b34110800f04da02ac0b180730d1221740fe416383b2407c15381f902ca0924198415788a209b4147830317860c2c157847708f606941b582cd0442)) (q (ReplayFast.packedGroup 6 0x6a00ec25f058a1d4a00dc047043d006610f8a6b060609bc352800d000e0e947638d570c2e178c00c867b0f962e9c19a864e8033185c2a28c230cf61f143e587c3144e2e9c512864d0c9e144c6d98daf04ba091a006c00d001e01b40068019001e015c00d800d001e0064345868d00ca00740eb8029010609dc144832f049e0c14108812b001604b413982f104ae3de200ec6030109006e003800d039607c40e98189008607cc00782130a8a065430d868b14f228ac3cf85f10bde289c233813b08d5003600e801900360034627805312521a4c2b485fb000e075c014827700920a2478d81412061014e627830301310076006895f000e24f433d87cb0032006c4c585690bf6175400e8f1b0e2a176200ec00d0032006c2b485fb0fee16440cc81bb0131006e006801b1252001c4c1894f132a24f4349867b0f8a289c52985450039012601480458482400200dc007001a00944a78995003201244c18995127a19ec3e585d5131601142cd859d0be217bc5978387033e061404e80af00362c4c47d4049927a001c4a789830cf61f2c5488613004a1f145298ecd009201142f18095038a0e0c17f80d71fbd012600380251306253c49e867b0f962a444af898b008a0e343238b2a801b01b400c8057001a0c5402e80190a8a001c0248917123e245433d87c514a6289c0344049861e0c5c02480530cf61f145298a2700fa09d461f80858d16020e13b81d700520a24120812500c501f618b8545121201a447f4053800e2404041900c80930c5c18c831506360c3c33d87c50f961f0c5138ba70baa1a9c024807d123e24643fc8053122901f6003807d11fe4074041c275060608fc1be8f1480fb1f145298a270f96175474f854500d31a2c00e405386ba32c42ac80db03c20522024c0071cd5003600c800d00ae01b2006c01900d2003433d87cb0f861754512868d0d52247c34584fb00923a7a006c01900ba01a4029807d0cf61f0c512868d0d521a2c00684fb0093075c0148289065e09041278049024a04b466082730cc205f40e2407d8a8a19ec3e287cb0f86294c5138ba7144a1a343458153001a00743fe892d1b66144c03981370cc21a7a039c14902ce17c405b8650803b054c1ae874515762cbc2ac84f70be2007419b405380e629640038fa90d521a2c27d805280e7001c495893f0cf61f2c2ea87bc80e30154036406980ba186c4bd805d000e2bcc30d806880db1a3400640698cf61f145138a53126a1a2c2a2835d025e119c0a98b2f00d22aea02cc6610625005602c8241049e33040318015024a081202ec05d1f1101a62ac82250285017600c817f04ea0b4416288c1198623da02cc9e30505015e34585690bf60c04350827b0482330202ac68b04ee014e0eb8029051209040928cc11e29006600c83a8805309dc1744019843e00640038053132201544be868b005101560298fed000e014c4a480bf126d00a613b81d700520a2417081251a7d00a664181d700521a8402c828919820c1c17282e71e3604ac12a827f001600542b6818703320b72029c0530d120262029c68f04de0c0c00c827703ae29ac02c828907fe005c3088237051900a651d8697024a0afa00cc21f045219ec3e585d500a5005e0508a6a802b080416b400780aa023400b8029000e005403b85fb0ad20dd415b85db068a329408f87f70c7202d435682b303ee01741884015805201a402a8007002a005c01180190ad217ec036845101fe0dbc02b844d0f62313c1ed8cc080db06540f881f3042e074c10e8ab30eee2a445d283570b22165c0cc80df0499017613a8e69055500a602a808d0052005c1884029800e01540148675026201a41268321016219941a2815f054900a602a802900d2005c003800900ba0ab40fb4069802e01dc02a405d86422eec0458ca2805301540038029002e002412682c305a609d41908677034a065c25d8077187e031a014c05518ca001c004808d002a005c10981f10312085c0e981f3043a065421b87fb071a2e7c16d87730f4613ac529861f0c3a285c01440558156015400b813c80ab001c04c82cb000e026400a80550d16069c10485f50d4200bc6604055802e094201fc56f07b61762017c241000a0086192812b067d005e003806f002b001c042802f02523704051826b10d2038436083c7002e27a40318611028e051401f801509660c8a00ac131002a19d433889e902b212dc23780210b2a31e4111819c807f11ec1b7858707e100be0478085005e00fc24f845108ea269c1a180c9037e01b40058a7b01860774151831d14da03041d4403f800e00bc039800701d500d61688b86805f00bc00382cb013100be042802f000e00d41178007010a00bc0788035896611d41b3837108ee09640fa8cc10d4200d405680cd0186024c19d808700d208dc119843d04f201642b082bd02160f2c4cc8180806b11d41b3837100ba33d4049402f805e003c1658007005e003c042813d001e00d404f868b00e100d60e981f3001e07c40c48035096e383c23a80cd06ae21b40ca861b17ce178c12f868b0d42078c0528cc0806b003c345807d01061a84553803e805f03dc01784b7006a02440428007192204c433a867103b206bc1518ccf039a37b408b858903f500be01a81b90122021401781b90cea062c2fd8054806b00d4055c007013100d601a80910156) (q (ReplayFast.packedGroup 6 0x4c08a81f1086e00542a84013842e13a41d782df032a005c10981d3043a2acc0a68d850a9607c40b6825f005600742e0876d0efa26a450b8051017206ac3ad80970d260682008c003000a000400482c3034a001c04681890016085c0f9824d039613a45298a27142e004c4fe846703d2007c2f1825f03061a4c032827506420a940778f63068a15bc01f8010802f17bc1af8bd701a500561ae8be1086e0fbc073400b800a0234005800f800a000c03b400b81a21b040d3400380020014162800880030054002808d0622006c0008005011a001c00a81cb05020624005821709d2003c0018077070a00f434b826d051e005c76b400f800a023400a8311001e357c0934001800a023400a801900020c4200ec76b0eea00aa00dc303189e003a00cc01503a6002c10b8005011a001c0e584e903ee08745a281a5001e357c1884017815e067c58e4015802a09b4002800f002e006433d87c5144e11a4057801b070a00f434b828e8037006c00c8005011a005c0078015001619ec00080e30d261f1451384690f9a1e3c3e18a81123213f4546810302da03e445840178016001404680170033001c002808d002a00041d94015802a001404682b90761005600a801904de0c0c33d87c5144e11a4057828e8037002c01c800480330054002800b011a005e27489ae802b001c072400f801e0ea4000c26d000a001c1818321000208fa007c005011a1a3c07d400b824600160058037001e0012008c27501660b62007c00b0d26002c1f5801103660062005c015045e004400c800b002a003c002c00500dd003e2b485f50dfa046402288608017002c007813d002b004400c85f5004a0064805801080170014037800b0022006400e867b1a220b4400d88c509f600540de400b8022006400e800b000a001c0108f5100de002c18a89170bea248433d87c50f961f0c2ea8a81059e0b4446588b1037a005c1208f4d1eca05ec22080748043001403780210022006400e8005059e0b44346800b0bea232c458867b037a1f2c3e18061048200542ea8a2509f6005c354832d05dd00860088019003a002c7c34015848217d400a804d067e05847f84015a002017c17a86710029002e2fa802100160096120802f07e60802005c2eb04ea330410282f305ee080418f82110016018c13382e2803b3b34002806f002200640d980f48033006410f401b8f862a043e585d50f8a001c4a789830022344416882b9118a244c0de898b002e257c0bd848106ae00941c185b300821bb200bc1d7002e094c1154019803200141d4806f00220b4470088c480331a247f683a90d120044700807e802f192407981c71355004600b822f0022001410481a6802f00140378011000a082437e4011800a092c1288011000a082406740118cf6001412580110c2e1f2c2ea8689130a16740e3806f01f6192403f4011800a092c76387c514a629cc3e6878f14960044517868912b225f44c285071aaa03f2008c0050036092a002c0110dc20012009c4f11a1100461d48c39000900362b48cc1060e0dcc01380110cc90016009800500da003a002c00d000a006400983a91f8615a42fd80170c4a063c02f843f06e6086c203805b07b63d8c15480ed1f81005e2d68d3b03763bf40a38c4514761a62009c005001a004c2fd802914d601ec64882c10391004e10f8019000a011c13a8303003a0a3c1468625019602040da807900ce004c00b40298ad217ec2d68c0505d900761818efc8037001c6114019800a0034126812700660362002c005003a003a002c00500320b4400d80711a2200b4462401b85720064002800d1226093400d86610d16012200ec06d000a015400c4005803200340038005001e253c4c1867b0f8a026468882d10572231448984c1008206f421f860102f60d5c20383c507b60f5c1d14005800a01b200dc1271892036200ac66103620162002c019001a006c0f981d3003a00540e480050fbe1e5c5a881950b3629741c181c7055a07dc0e48189000e0b0c16081a504420104158822706ae2ab42be8579033e178c05485df0ade00c2002c1c9000e072c0c481f3042600340ca82c304620b040d282210982010408380050812144431383910476002c3d28e3d0e0e2e02002c00d00321a2c11884c10082041c01a82c1055a144c1d28545000e00a43cf859b14ba0e0c0e3810f0562060c5568201050600141718279025a19842b784928053144c3458a530e5e00a201ac4c1047a18a400584fb087a099c0bc832f0506198404d4029942e0ab403580db00521c9c3ae804f05fa02ec21c8285033e068c06281d5040229745a887b90ca2096c19a81f90d52076c27d832f001500a608e80db0112078457e401d861a006e00a840b002a00a400e801b0cf61f143e587c3174e17545fe8a25144e294c00683a50a8a001c097851302a600d4090824d1922166c3138a5d070601cc0e3855906ae0ac2014c007002a403200ec01b002a186c090401b9e52005600c868b060629ac00a8f150b92049419c4015860609bc5358f150c06049400a85f316e609e400540198752006c04c801b001e006468882d1057223140e18912803700a400e801a8053057400dc00d0032185c763825108fe0e942a280070d1225244be89850cf61f143e58a53174e17542bc864d14c20cf41af81cf08721d243b040198032) (ReplayFast.packedGroup 3 0xa023400180110006001404680150016085c0078311032a00242b485fb000a07cc00381cb011a09d41908709187e005c18380010b2204fc78d81f107e607ac1634001800a00242fd8569002e0c8413a8c3f0e12004c000808d000e037c0cc80d5001a00ec3f8829c802f09d452d804b068a02ca00ac0010499004e00487f70ad217ec0028275064219dc08d80131842317c1f94013814e0a92008c0bd0569002600180050046000c0c48005011a002c10b8007039613a400080090d4607cc126801705820b0c03d81a500221d3c3b987890f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3917,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1002 u92 92),(R u70 Z1944 70),(R u126 Z2787 126)⟩,⟨⟨Z315,Z3992,Z315,Z315⟩,Z1269,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z527,Z4066,Z527,Z527⟩,Z1513,Z2385,Z3384⟩,⟨⟨(R Z791 u96 96),Z4150,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1745,Z2568,Z3749⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3934,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R u71 Z2000 71),Z2814⟩,⟨⟨(R u65 Z403 65),Z4008,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1365,Z2251,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z612,(R Z4084 u115 115),Z612,Z612⟩,Z1573,Z2413,Z3496⟩,⟨Z852,(R Z1797 u115 115),(R (R Z2619 u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R u7 Z1122 7),Z2049,(R Z2857 u115 115)⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,(R u32 (R u28 Z1386 28) 32),Z2267,(R u126 Z3293 126)⟩,⟨⟨(R u70 Z667 70),Z4114,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1647 1),Z2433,Z3635⟩,⟨Z894,Z1844,Z2700,Z3854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3972,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1181 32),(R u121 Z2109 121),Z2900⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1457,(R (R Z2325 u110 110) u125 125),Z3331⟩,⟨⟨(R u71 Z726 71),Z4132,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1715,(R Z2483 u110 110),Z3691⟩,⟨(R Z948 u115 115),Z1890,(R Z2752 u125 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z1958,(R u126 Z2793 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3996,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1301,Z2197,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z562,Z4070,Z562,Z562⟩,(R u126 Z1525 126),Z2389,Z3390⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4155 u115 115),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1751,Z2579,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),Z2005,Z2824⟩,⟨⟨(R u65 Z411 65),Z4014,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1373 u92 92) u123 123),Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z619,Z4089,Z619,Z619⟩,Z1579,Z2418,Z3517⟩,⟨Z866,(R (R Z1823 u44 44) u52 52),Z2687,Z3803⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3959,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z2060,Z2863⟩,⟨⟨Z457,Z4033,Z457,Z457⟩,(R u28 Z1390 28),Z2271,(R u126 Z3301 126)⟩,⟨⟨(R Z682 u110 110),Z4118,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u65 Z1676 65),(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨Z902,Z1849,Z2730,Z3861⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3978,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1213 u96 96),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2908⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,Z1465,Z2330,Z3339⟩,⟨⟨(R u71 Z732 71),Z4136,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1722,(R u121 Z2519 121),Z3708⟩,⟨(R u28 Z953 28),(R Z1901 u69 69),Z2757,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u7 Z1973 7),Z2802⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4000,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1319 u92 92) u122 122),Z2209,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z577 u92 92),Z4074,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u32 Z1535 32),Z2399,Z3422⟩,⟨⟨(R u65 Z828 65),Z4161,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1763,(R Z2588 u122 122),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),Z2022,Z2836⟩,⟨⟨Z425,Z4018,Z425,Z425⟩,(R u28 Z1378 28),Z2259,Z3257⟩,⟨⟨(R Z628 u69 69),Z4105,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1584 u96 96),Z2422,Z3581⟩,⟨Z876,Z1833,Z2691,Z3823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3964,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u121 Z2093 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z466,Z4038,Z466,Z466⟩,(R u32 (R u28 Z1394 28) 32),Z2276,(R Z3315 u96 96)⟩,⟨⟨(R u7 Z703 7),Z4123,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1684 65),(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨Z913,(R Z1874 u5 5),Z2738,Z3866⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3982,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1251 121),Z2147,(R u121 Z2942 121)⟩,⟨⟨Z507,Z4056,Z507,Z507⟩,(R Z1476 u125 125),Z2336,Z3353⟩,⟨⟨Z752,(R Z4141 u115 115),Z752,Z752⟩,Z1730,(R u121 Z2532 121),Z3716⟩,⟨Z981,(R u6 Z1918 6),Z2766,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3930,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,(R u71 Z1993 71),Z2809⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4004 u115 115),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u28 Z1330 28),(R Z2220 u123 123),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z586,Z4080,Z586,Z586⟩,(R u32 Z1543 32),Z2409,Z3479⟩,⟨(R u65 Z835 65),Z1777,(R Z2593 u122 122),Z3780⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R u70 Z1103 70),Z2033,Z2847⟩,⟨⟨Z437,Z4023,Z437,Z437⟩,(R u32 (R u28 Z1382 28) 32),Z2263,(R Z3261 u125 125)⟩,⟨⟨(R u6 Z648 6),Z4109,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 (R u28 Z1604 28) 32),Z2429,Z3619⟩,⟨Z884,Z1839,(R Z2695 u115 115),Z3828⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3968 u115 115),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,(R u121 Z2102 121),Z2891⟩,⟨⟨Z472,(R Z4042 u115 115),Z472,Z472⟩,(R u61 Z1443 61),Z2315,Z3320⟩,⟨⟨(R u71 Z717 71),Z4127,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1701,Z2471,Z3663⟩,⟨Z926,Z1883,(R Z2747 u125 125),Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3986,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),(R Z2167 u122 122),Z3052⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,(R Z1480 u125 125),(R Z2354 u62 62),Z3376⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,Z1741,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3722⟩,⟨(R Z998 u92 92),(R u6 Z1925 6),Z2783,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1003 u92 92),(R u70 Z1947 70),(R u126 Z2788 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3993,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1283 28),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z528,Z4067,Z528,Z528⟩,(R u126 Z1514 126),Z2386,Z3385⟩,⟨⟨Z792,Z4152,Z792,Z792⟩,Z1746,Z2570,Z3754⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3937,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1073 6),(R u71 Z2002 71),Z2815⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1370 u92 92) u123 123),Z2252,Z3211⟩,⟨⟨Z613,Z4085,Z613,Z613⟩,Z1575,Z2414,Z3498⟩,⟨Z854,(R Z1798 u115 115),Z2684,Z3789⟩⟩,⟨⟨⟨Z188,Z3956,Z188,Z188⟩,(R u7 Z1129 7),Z2051,(R Z2858 u115 115)⟩,⟨⟨Z451,Z4029,Z451,Z451⟩,(R u32 (R u28 Z1387 28) 32),Z2268,Z3295⟩,⟨⟨(R u70 Z670 70),Z4115,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1670 65),Z2434,Z3641⟩,⟨Z896,Z1846,(R Z2723 u49 49),Z3858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3973,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1190,Z2112,Z2902⟩,⟨⟨Z487,Z4048,Z487,Z487⟩,Z1459,(R (R Z2326 u110 110) u125 125),Z3333⟩,⟨⟨(R u71 Z727 71),Z4133,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1716,(R Z2484 u110 110),Z3692⟩,⟨(R Z949 u115 115),Z1892,Z2753,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u7 Z1965 7),(R u126 Z2794 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3997,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1312,Z2200,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z564,(R Z4071 u115 115),Z564,Z564⟩,(R u126 Z1526 126),Z2390,Z3403⟩,⟨⟨(R u65 Z821 65),(R Z4157 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1752,Z2580,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),Z2011,Z2832⟩,⟨⟨(R u65 Z412 65),Z4015,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1374 u123 123),Z2256,Z3245⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,(R Z1581 u96 96),Z2419,Z3519⟩,⟨Z872,(R (R Z1824 u44 44) u52 52),Z2688,Z3805⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3960,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),Z2061,Z2875⟩,⟨⟨Z459,Z4034,Z459,Z459⟩,(R u28 Z1391 28),Z2272,(R u126 Z3302 126)⟩,⟨⟨Z686,Z4119,Z686,Z686⟩,(R u65 Z1679 65),(R (R Z2458 u44 44) u64 64),Z3651⟩,⟨Z905,Z1850,Z2732,Z3862⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3979,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1215 u96 96),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2909⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,Z1466,Z2331,Z3341⟩,⟨⟨Z735,Z4137,Z735,Z735⟩,Z1724,(R u121 Z2522 121),Z3710⟩,⟨Z957,Z1905,Z2759,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u7 Z1976 7),Z2806⟩,⟨⟨Z368,Z4001,Z368,Z368⟩,(R Z1320 u122 122),Z2214,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z578 u92 92),Z4076,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 Z1537 32),Z2401,Z3427⟩,⟨⟨(R u65 Z830 65),Z4162,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1768,(R Z2589 u122 122),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),Z2023,Z2840⟩,⟨⟨Z428,Z4020,Z428,Z428⟩,(R u28 Z1379 28),Z2260,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z630 u69 69),Z4106,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1585 u96 96),Z2424,Z3589⟩,⟨Z878,Z1834,Z2692,Z3825⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3965,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u121 Z2096 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z468,Z4039,Z468,Z468⟩,(R u28 Z1395 28),(R u61 Z2279 61),Z3317⟩,⟨⟨(R u7 Z704 7),Z4124,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1685 65),Z2467,Z3656⟩,⟨Z916,(R Z1875 u5 5),Z2739,Z3867⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3983,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1252 121),Z2158,(R u121 Z2943 121)⟩,⟨⟨Z510,(R Z4057 u115 115),Z510,Z510⟩,(R Z1477 u125 125),Z2340,Z3372⟩,⟨⟨(R u32 Z755 32),Z4142,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1731,(R Z2537 u115 115),Z3718⟩,⟨Z987,(R u6 Z1920 6),(R Z2777 u62 62),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3931,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),(R u71 Z1994 71),Z2811⟩,⟨⟨(R u65 Z396 65),Z4005,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1359,(R Z2221 u123 123),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R Z604 u5 5),Z4081,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1544 32),Z2410,Z3489⟩,⟨(R u65 Z837 65),Z1783,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3782⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z1105,Z2038,(R Z2853 u115 115)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,(R u28 Z1383 28),Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4110,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u32 Z1611 32) u64 64),Z2430,Z3620⟩,⟨Z886,Z1840,(R Z2696 u115 115),Z3829⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3969,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,(R u121 Z2104 121),Z2896⟩,⟨⟨Z473,Z4043,Z473,Z473⟩,(R Z1449 u25 25),Z2317,Z3321⟩,⟨⟨(R u71 Z720 71),Z4128,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1705,Z2478,Z3670⟩,⟨Z929,Z1884,(R Z2748 u125 125),Z3880⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3987,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),(R (R Z2168 u110 110) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z521,Z4062,Z521,Z521⟩,Z1481,Z2382,Z3378⟩,⟨⟨(R Z786 u96 96),(R Z4147 u115 115),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1742,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3724⟩,⟨(R Z999 u92 92),(R u70 Z1935 70),(R u126 Z2784 126),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,(R u70 Z1950 70),(R u126 Z2790 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3994,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1294 u25 25) u58 58),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z549 u44 44),Z4068,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u126 Z1516 126),Z2387,Z3386⟩,⟨⟨(R u1 Z795 1),(R Z4153 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1748,Z2571,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3938,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),(R u71 Z2003 71),Z2817⟩,⟨⟨(R u65 Z408 65),Z4010,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1371 u92 92) u123 123),Z2253,(R u61 Z3225 61)⟩,⟨⟨Z616,Z4086,Z616,Z616⟩,Z1576,Z2415,Z3501⟩,⟨Z860,Z1799,Z2685,Z3791⟩⟩,⟨⟨⟨Z189,Z3957,Z189,Z189⟩,(R u71 Z1139 71),Z2054,Z2859⟩,⟨⟨Z453,Z4031,Z453,Z453⟩,(R u32 (R u28 Z1388 28) 32),Z2269,Z3296⟩,⟨⟨(R u70 Z673 70),Z4116,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u65 Z1673 65),Z2435,Z3642⟩,⟨Z897,Z1847,Z2727,Z3859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3974,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1196,Z2117,Z2903⟩,⟨⟨Z490,Z4049,Z490,Z490⟩,Z1460,(R (R Z2327 u110 110) u125 125),Z3335⟩,⟨⟨(R u71 Z729 71),(R Z4134 u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1720,(R Z2485 u110 110),Z3696⟩,⟨(R Z950 u115 115),Z1895,Z2754,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u7 Z1968 7),(R u126 Z2796 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3998,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1317 u92 92) u122 122),Z2203,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z574 u92 92),Z4072,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1528 u96 96),Z2392,Z3410⟩,⟨⟨(R u65 Z824 65),Z4158,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1754,Z2583,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),Z2016,Z2834⟩,⟨⟨Z417,Z4016,Z417,Z417⟩,(R u32 (R u28 Z1376 28) 32),Z2257,Z3246⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,(R Z1582 u96 96),Z2420,Z3524⟩,⟨Z873,(R (R Z1825 u44 44) u52 52),Z2689,Z3808⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3962,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z2062,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,(R u32 (R u28 Z1392 28) 32),Z2274,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z695 7),Z4120,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1681 65),(R Z2459 u64 64),Z3652⟩,⟨Z907,Z1851,Z2733,Z3863⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3980,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1246 121),(R (R Z2143 u44 44) u58 58),Z2910⟩,⟨⟨Z504,Z4054,Z504,Z504⟩,Z1468,Z2333,Z3351⟩,⟨⟨Z739,Z4139,Z739,Z739⟩,Z1725,(R u121 Z2523 121),Z3712⟩,⟨(R u28 Z959 28),(R u6 Z1909 6),Z2760,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3927 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u7 Z1978 7),Z2807⟩,⟨⟨(R u1 Z370 1),Z4002,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1321 u92 92) u122 122),(R Z2217 u123 123),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R Z579 u92 92),Z4078,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1538 32),Z2407,Z3439⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1769,(R Z2591 u122 122),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),Z2025,Z2841⟩,⟨⟨Z431,Z4021,Z431,Z431⟩,(R u32 (R u28 Z1380 28) 32),Z2261,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z631 u69 69),(R Z4107 u115 115),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 (R u28 Z1592 28) 32),Z2425,Z3591⟩,⟨Z880,Z1836,Z2693,Z3826⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3966,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R u121 Z2098 121),Z2886⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,(R u28 Z1399 28),(R Z2298 u41 41),Z3318⟩,⟨⟨(R u7 Z706 7),Z4125,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1687,Z2468,Z3658⟩,⟨Z919,Z1880,Z2742,Z3868⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3984,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1255 121),(R (R Z2164 u110 110) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,(R Z1478 u125 125),Z2342,Z3373⟩,⟨⟨(R u32 Z758 32),Z4143,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1733,Z2541,Z3719⟩,⟨Z990,(R u6 Z1923 6),(R u126 Z2781 126),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3932,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),(R u71 Z1997 71),Z2812⟩,⟨⟨(R u65 Z399 65),Z4006,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1360,(R Z2222 u123 123),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z609,Z4082,Z609,Z609⟩,Z1571,Z2411,Z3491⟩,⟨Z840,(R Z1795 u115 115),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3784⟩⟩,⟨⟨⟨Z162,Z3951,Z162,Z162⟩,Z1110,Z2042,(R Z2854 u115 115)⟩,⟨⟨Z442,(R Z4026 u115 115),Z442,Z442⟩,(R u28 Z1384 28),Z2265,(R u126 Z3291 126)⟩,⟨⟨(R u70 Z661 70),Z4112,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1640,Z2431,Z3632⟩,⟨Z889,Z1841,(R Z2697 u115 115),Z3830⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3970,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1172 32),(R u121 Z2106 121),Z2897⟩,⟨⟨Z474,Z4044,Z474,Z474⟩,Z1455,Z2320,Z3327⟩,⟨⟨(R u71 Z721 71),Z4129,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1707,Z2480,Z3689⟩,⟨Z935,Z1886,(R Z2750 u125 125),Z3881⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3988,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R (R Z2169 u110 110) u122 122),Z3095⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R u32 Z1493 32),Z2383,Z3380⟩,⟨⟨(R Z789 u96 96),Z4148,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1743,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3737⟩,⟨Z1000,(R u70 Z1938 70),Z2785,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),(R Z1952 u110 110),Z2791⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3995,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1300,(R (R Z2195 u44 44) u59 59),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z557,Z4069,Z557,Z557⟩,(R u126 Z1517 126),Z2388,Z3388⟩,⟨⟨(R u1 Z804 1),(R Z4154 u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1749,Z2573,Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3940,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),(R u71 Z2004 71),Z2823⟩,⟨⟨(R u65 Z409 65),Z4013,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1372 u92 92) u123 123),Z2254,(R u61 Z3226 61)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,Z1578,Z2416,Z3505⟩,⟨Z863,(R (R Z1820 u44 44) u52 52),Z2686,Z3801⟩⟩,⟨⟨⟨Z190,Z3958,Z190,Z190⟩,(R u71 Z1142 71),Z2059,Z2862⟩,⟨⟨Z454,Z4032,Z454,Z454⟩,(R u28 Z1389 28),Z2270,Z3298⟩,⟨⟨(R u70 Z676 70),(R Z4117 u115 115),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1675 65),Z2437,Z3644⟩,⟨Z898,Z1848,Z2729,Z3860⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3977,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1202,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2907⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,Z1462,(R Z2328 u125 125),Z3337⟩,⟨⟨(R u71 Z730 71),Z4135,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1721,(R Z2487 u110 110),Z3707⟩,⟨Z951,(R Z1900 u69 69),Z2756,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3924,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u7 Z1971 7),(R u126 Z2797 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3999,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1318 u92 92) u122 122),Z2205,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z575,Z4073,Z575,Z575⟩,Z1534,Z2394,Z3413⟩,⟨⟨(R u65 Z826 65),Z4159,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1760,Z2586,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),Z2019,Z2835⟩,⟨⟨Z421,Z4017,Z421,Z421⟩,(R u28 Z1377 28),Z2258,Z3247⟩,⟨⟨(R Z627 u69 69),Z4104,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1583 u96 96),Z2421,Z3564⟩,⟨Z875,Z1828,Z2690,Z3817⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3963,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1150 71),Z2063,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z463,Z4037,Z463,Z463⟩,(R u32 (R u28 Z1393 28) 32),Z2275,Z3307⟩,⟨⟨(R u7 Z700 7),Z4122,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1682 65),(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z911,Z1852,Z2736,Z3864⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3981,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1249 121),Z2145,Z2911⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,Z1471,Z2334,Z3352⟩,⟨⟨(R u32 Z749 32),Z4140,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1727,(R u121 Z2531 121),Z3713⟩,⟨Z980,(R u6 Z1912 6),Z2765,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3928 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u71 Z1988 71),Z2808⟩,⟨⟨(R u1 Z379 1),(R Z4003 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1322,(R Z2219 u123 123),(R u126 Z3199 126)⟩,⟨⟨Z580,Z4079,Z580,Z580⟩,(R u32 Z1541 32),Z2408,Z3446⟩,⟨⟨(R u65 Z834 65),Z4166,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1774,(R Z2592 u122 122),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),Z2028,Z2846⟩,⟨⟨Z434,Z4022,Z434,Z434⟩,(R u32 (R u28 Z1381 28) 32),Z2262,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,(R u32 Z1595 32),Z2427,Z3613⟩,⟨Z882,Z1837,(R Z2694 u115 115),Z3827⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3967 u115 115),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R u121 Z2100 121),Z2890⟩,⟨⟨Z471,Z4041,Z471,Z471⟩,Z1428,Z2313,Z3319⟩,⟨⟨(R u71 Z714 71),(R Z4126 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1693,Z2469,Z3661⟩,⟨Z925,Z1881,Z2745,Z3870⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3985,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1257 121),(R (R Z2166 u110 110) u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,(R Z1479 u125 125),(R Z2353 u62 62),Z3375⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,Z1736,Z2560,Z3721⟩,⟨Z993,(R u6 Z1924 6),Z2782,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3933,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1054 u69 69),(R u71 Z1999 71),Z2813⟩,⟨⟨(R u65 Z402 65),Z4007,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1362,Z2250,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z610,Z4083,Z610,Z610⟩,Z1572,Z2412,Z3495⟩,⟨Z845,(R Z1796 u115 115),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3786⟩⟩,⟨⟨⟨Z164,Z3952,Z164,Z164⟩,(R u7 Z1116 7),Z2048,(R Z2855 u115 115)⟩,⟨⟨Z448,Z4027,Z448,Z448⟩,(R u28 Z1385 28),Z2266,(R u126 Z3292 126)⟩,⟨⟨(R u70 Z664 70),Z4113,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1644 1),Z2432,Z3633⟩,⟨Z892,Z1842,(R Z2698 u115 115),Z3831⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3971,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1178 32),(R u121 Z2107 121),Z2899⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,Z1456,(R (R Z2323 u110 110) u125 125),Z3328⟩,⟨⟨(R u71 Z723 71),Z4131,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1710,(R Z2482 u110 110),Z3690⟩,⟨(R Z947 u115 115),Z1889,(R Z2751 u125 125),Z3883⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3991,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1263,Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,Z1512,Z2384,Z3382⟩,⟨⟨(R Z790 u96 96),Z4149,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1744,(R (R Z2567 u52 52) u58 58),Z3746⟩,⟨(R Z1001 u92 92),(R u70 Z1941 70),Z2786,Z3916⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
