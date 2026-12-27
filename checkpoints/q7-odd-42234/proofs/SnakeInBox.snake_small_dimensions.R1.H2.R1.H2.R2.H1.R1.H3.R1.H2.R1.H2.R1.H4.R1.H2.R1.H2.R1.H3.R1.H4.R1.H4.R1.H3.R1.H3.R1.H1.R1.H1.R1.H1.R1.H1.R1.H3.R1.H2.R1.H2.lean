import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2457822 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (lf 128105521160359) (lf 55531042021443) (lf 1062977070777794724)) (node (node (lf 401425) (lf 15301927012) (lf 401425) (lf 401425)) (lf 1450157) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 88520954912905) (lf 128654135607336) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136281) (lf 999917878962176150) (lf 1153052362061512880)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (lf 16980091053) (lf 8523604059) (lf 1153060608667254972))) (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 56630687899719) (lf 1044962122311188646)) (node (node (lf 12013756563) (lf 12080783412) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 16040714443) (lf 139104127590605)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 5973385241) (lf 15168323762)) (node (node (lf 55528894308389) (lf 139654620758136) (lf 55528894308389) (lf 55528894308389)) (lf 12819292335) (lf 1004422578034032798) (lf 141304359002361))) (node (node (node (lf 756683911430455428) (lf 15301640197) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 57729796874311) (lf 128108608659625)) (node (node (lf 810733704834072708) (lf 15436226662) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916265447573) (lf 6107619411) (lf 16040911055)) (node (node (lf 12684894365) (lf 126456320278586) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 122610379350219) (lf 66527433523256)) (node (lf 30239321546787) (lf 17248542909) (lf 6913024035) (lf 3350935))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 11745452199) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 118209782145171) (lf 119856968712216) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 52232641470535) (lf 16040927441)) (node (node (lf 14966595743) (lf 15301640276) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 68725718605909) (lf 8255266907)) (node (lf 6715398561535624495238) (lf 1153024871049330848) (lf 486445941139456068) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 55531042086981) (lf 4353900032388126785574)) (node (node (lf 1450129) (lf 15704580202) (lf 1450129) (lf 1450129)) (lf 3959857203) (lf 1695823) (lf 15906726093)) (node (node (lf 7969714099905612644488) (lf 100067638165556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 1777753) (lf 974931)) (node (node (lf 15235063971) (lf 128658162139236) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 8523603999) (lf 572024230804963390))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 98531217785703672605851654) (lf 66527500755045)) (node (node (lf 29138736029715) (lf 12483436602) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 981871590655615122) (lf 119858981978166) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 8120901705) (lf 8121147447)) (node (lf 125905692565667) (lf 17114325151) (lf 6376104025) (lf 17249067257))) (node (node (node (lf 9887797121271134814212) (lf 15704342533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 3837319128084159971336) (lf 16712016101)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 14430134467) (lf 140203773485287)) (node (node (lf 14832607389) (lf 139650460008506) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 122610245066955) (lf 140754200363224)) (node (lf 56628540153895) (lf 17248542897) (lf 15504023779) (lf 3260685))) (node (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 1679437) (lf 131407411765419)) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642742935) (lf 4353827965996922093590) (lf 15906709713)) (node (node (lf 12819095703) (lf 16912449620) (lf 12819095703) (lf 12819095703)) (lf 12685107381) (lf 8389369933) (lf 68726792364093)) (node (lf 1384489) (lf 13356277955) (lf 486445941139210276) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 1026932878448541828) (lf 131407277777063)) (node (node (lf 3422740499) (lf 16912539772) (lf 3422740499) (lf 3422740499)) (lf 3691405347) (lf 6375989319) (lf 130307900350637)) (node (node (lf 7969822190145161560200) (lf 117659824472116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297269) (lf 48934106603545) (lf 1007667)) (node (node (lf 12013887651) (lf 128658296356966) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 122610245099727) (lf 141304358887615))) (node (node (node (lf 319495) (lf 589829) (lf 319495) (lf 319495)) (lf 1417261) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 46732801155093) (lf 1187924) (lf 46732801155093) (lf 46732801155093)) (lf 31339638464533) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 136903762043033) (lf 7986798679)) (node (lf 125906229469349) (lf 140200551866543) (lf 51682952740896) (lf 2105597))) (node (node (node (lf 1286277) (lf 16912449541) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 120410416455883) (lf 1117020816129425576)) (node (node (lf 84023517438318590189256710) (lf 17046839422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638441930775) (lf 981902380672499858) (lf 140203773485231)) (node (node (lf 4228128799) (lf 15301640264) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 999920078253867162) (lf 1153058409375531192)) (node (lf 127004935774371) (lf 17248526521) (lf 15772475619) (lf 3211535))) (node (node (node (lf 1695879) (lf 1105992) (lf 1695879) (lf 1695879)) (lf 1369121227842879504) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 119311441748119) (lf 15906513073)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 139103053766861) (lf 563017030879117372)) (node (lf 3837174991453258285064) (lf 13624729795) (lf 130307766132933) (lf 3277119)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 1630279) (lf 127008828350631)) (node (node (lf 14161191059) (lf 10201735192) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14966989007) (lf 15906676941)) (node (node (lf 102814874558611) (lf 128654940913716) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 66526426882121) (lf 549504032302579762)) (node (node (lf 29139809902627) (lf 136355146301546) (lf 29139809902627) (lf 29139809902627)) (lf 12819325111) (lf 140202699612319) (lf 140754603065534))) (node (node (node (lf 1368199) (lf 14362001413) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 14630920282) (lf 99516071190675) (lf 99516071190675)) (lf 270245118056103956) (lf 5839167571) (lf 17114718443)) (node (node (lf 10537361557) (lf 12482936890) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 136354006220952) (lf 66528373178456)) (node (lf 8412526037914533249156) (lf 9371806279240076607646) (lf 7181475939) (lf 3195139))) (node (node (node (lf 1679517) (lf 1187847) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 129207314784459) (lf 4501501009324950700074)) (node (node (lf 118208171548823) (lf 102264782405656) (lf 118208171548823) (lf 118208171548823)) (lf 4353683833214512447510) (lf 396363501956268052) (lf 16040960233)) (node (node (lf 6375858207) (lf 16912449608) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 1810525) (lf 8389615675)) (node (lf 100617059360931) (lf 1153025970829459632) (lf 15772442787) (lf 3326223))) (node (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702697) (lf 15906480331) (lf 68726792478797)) (node (node (lf 3246879176145877762056) (lf 117659019165736) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 31339772813337) (lf 122609976631447) (lf 1153052362330144976)) (node (node (lf 10805829789) (lf 139652339056726) (lf 10805829789) (lf 10805829789)) (lf 139100906021021) (lf 138553297944732) (lf 140754468831452)) (node (lf 101716168335525) (lf 15235375299) (lf 1062977070778040516) (lf 3211591))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 101716705222821) (lf 46734412161093) (lf 1892455)) (node (node (lf 663569) (lf 15435874311) (lf 663569) (lf 663569)) (lf 1450153) (lf 15906480325) (lf 13429788191944442740780)) (node (node (lf 119309428007061) (lf 136350717116456) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 972895731106496662) (lf 1153051262549885104)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 16980091037) (lf 8523604055) (lf 2089087))) (node (node (node (lf 565253) (lf 11274616837) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 56630687883331) (lf 1071984270166769830)) (node (node (lf 14161240211) (lf 12214255633) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 14966972615) (lf 139104127590573)) (node (node (lf 120409073901723) (lf 12214403126) (lf 120409073901723) (lf 120409073901723)) (lf 16711622837) (lf 66526426865737) (lf 8523817079)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 12819292319) (lf 1144036915530088606) (lf 17249067261))) (node (node (node (lf 237585) (lf 15301910628) (lf 237585) (lf 237585)) (lf 15906250925) (lf 44535120453641) (lf 16712016103)) (node (node (lf 810733705035423876) (lf 15704342545) (lf 810733705035423876) (lf 810733705035423876)) (lf 103915996881045) (lf 6107586627) (lf 16040911023)) (node (node (lf 14832378013) (lf 128655343566906) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 122610379350171) (lf 141303956185305)) (node (lf 56627600613411) (lf 12819308721) (lf 7181459523) (lf 3178765))) (node (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 12819226795) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 4353854988144777773126) (lf 16040927409)) (node (node (lf 10671579287) (lf 15435874388) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 6241820749) (lf 8255266875)) (node (lf 8486285992611741450374) (lf 1597507) (lf 486445941139456036) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 97926681079912863791333380) (lf 4353927054535982366758)) (node (node (lf 1712273) (lf 16643981319) (lf 1712273) (lf 1712273)) (lf 3557187619) (lf 5436465223) (lf 15906726061)) (node (node (lf 7969822190145161576596) (lf 102266661453876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639157) (lf 5973401685) (lf 974899)) (node (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 69825364451415) (lf 572022031244836926))) (node (node (node (lf 1613957) (lf 12214255621) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 118211393151171) (lf 57731273498697)) (node (node (lf 46732801122323) (lf 589841) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 1712209) (lf 61030076833839)) (node (node (lf 981886983952629915) (lf 125356540198966) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416524441) (lf 5973286937) (lf 8523800679)) (node (lf 125906229436579) (lf 105015911309487) (lf 51683221241936) (lf 2105599))) (node (node (node (lf 1286289) (lf 15704563818) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 3837319128084159954952) (lf 15638241449)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 14430134419) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 688200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 122610245066907) (lf 140754200363192)) (node (lf 56628540137507) (lf 17248542881) (lf 15772459235) (lf 3293453))) (node (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 7315497035) (lf 1071986469458690250)) (node (node (lf 7896026205551489900678) (lf 138548666662936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530086) (lf 4353854988144777674774) (lf 15906709681)) (node (node (lf 14966579351) (lf 17046683732) (lf 14966579351) (lf 14966579351)) (lf 12685107373) (lf 8389369885) (lf 68727664902236)) (node (lf 57728185999399) (lf 13624713411) (lf 130307766132963) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 125357547602052) (lf 128108608413863)) (node (node (lf 5570224147) (lf 17046683655) (lf 5570224147) (lf 5570224147)) (lf 3691405331) (lf 7449731143) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 119858847760436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639145) (lf 5973401673) (lf 811091)) (node (node (lf 15235113123) (lf 136354877866086) (lf 15235113123) (lf 15235113123)) (lf 69823216672815) (lf 140202699612375) (lf 141304358756543))) (node (node (node (lf 581639) (lf 1089608) (lf 581639) (lf 581639)) (lf 4094009387) (lf 963883583311200390) (lf 57731273269289)) (node (node (lf 46732801187861) (lf 14362001425) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524986916) (lf 14027448525) (lf 69826438291503)) (node (node (lf 6241394717) (lf 138550679928886) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 16644776150) (lf 7986798647)) (node (lf 125906229502117) (lf 140200551866527) (lf 50583441113120) (lf 2105593))) (node (node (node (lf 1417349) (lf 16912523388) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 129206509478091) (lf 1925227)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 31339772698647) (lf 51132995510293) (lf 140203773452495)) (node (node (lf 6375612447) (lf 15435874376) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 999920078253801626) (lf 8523849851)) (node (lf 100617059377319) (lf 17248526513) (lf 15504007363) (lf 3244303))) (node (node (node (lf 1433759) (lf 688135) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 122610110881991) (lf 17248886993)) (node (node (lf 2214846489) (lf 128657222615126) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 139103053766813) (lf 68726725247036)) (node (lf 3837174995301750325256) (lf 14161600707) (lf 130307766132901) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 47833655337027) (lf 131407143297191)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 16040730831) (lf 15906676909)) (node (node (lf 120407060603027) (lf 136351522422836) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 48934106505241) (lf 1859795)) (node (node (lf 55528894275619) (lf 138554169589866) (lf 55528894275619) (lf 55528894275619)) (lf 12819325103) (lf 140202699579599) (lf 140754602934462))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 48933166964805) (lf 66527500509225)) (node (node (lf 99516339626131) (lf 15301640209) (lf 99516339626131) (lf 99516339626131)) (lf 270246767524872212) (lf 6107603027) (lf 16040943823)) (node (node (lf 12684861595) (lf 117660227125306) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 16644776088) (lf 66528373178424)) (node (lf 8412526040113556504708) (lf 12819341497) (lf 6778806339) (lf 3219847))) (node (node (node (lf 1679533) (lf 1187975) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 120410416439491) (lf 4501501008774590709802)) (node (node (lf 118209782161559) (lf 10201137176) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091763) (lf 414377900465750036) (lf 17248936173)) (node (node (lf 10805829787) (lf 17046683720) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 6241869909) (lf 8523833451)) (node (lf 127005338427555) (lf 1153025970829459616) (lf 8634112179769926238370) (lf 3277077))) (node (node (node (lf 1187857) (lf 14630469639) (lf 1187857) (lf 1187857)) (lf 1450159) (lf 14027432133) (lf 68726792478765)) (node (node (lf 119307280507029) (lf 119858042454056) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 118211661586583) (lf 1153052362330144944)) (node (node (lf 10805829785) (lf 125358956118106) (lf 10805829785) (lf 10805829785)) (lf 12685058221) (lf 138553297830044) (lf 140754468831420)) (node (lf 92919941079177) (lf 8338874188302428700867) (lf 1062977070778040484) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 55530505183301) (lf 4353927054535982596166)) (node (node (lf 1187977) (lf 15436144742) (lf 1187977) (lf 1187977)) (lf 1466419) (lf 15906611405) (lf 15906726117)) (node (node (lf 119307817394313) (lf 138549740404776) (lf 119307817394313) (lf 119307817394313)) (lf 66524279119913) (lf 999917878962077846) (lf 1007735)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 6376054815) (lf 572024230805094494))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 56630687948871) (lf 1071983720075411622)) (node (node (lf 7748434236364146507923) (lf 12215001142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 120409073868947) (lf 12214501430) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 48933972287513) (lf 8121147495)) (node (lf 99517145063587) (lf 17114325175) (lf 1144036915530023070) (lf 17249067261))) (node (node (node (lf 368657) (lf 15435874309) (lf 368657) (lf 368657)) (lf 12684992677) (lf 3837319128084159971396) (lf 15638257833)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 6107586579) (lf 17114718415)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 121510733439131) (lf 141303956054201)) (node (lf 30239724216359) (lf 17248542905) (lf 7181459491) (lf 3195149))) (node (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 6715326495144419672198) (lf 126454038577176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841239) (lf 3468384250458863616022) (lf 17248936145)) (node (node (lf 12819095707) (lf 15704342612) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 8389369941) (lf 8255135803)) (node (lf 8486322021408760414342) (lf 5570617411) (lf 468429893160960036) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 125907840311491) (lf 4353927053985891008550)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 6376005711) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 12080185396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 48934106603593) (lf 1007715)) (node (node (lf 12013854883) (lf 138553766936676) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 69825364418639) (lf 4686022498755334094910))) (node (node (node (lf 73735) (lf 12214902838) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 127007486173379) (lf 57731273498665)) (node (node (lf 29139004497941) (lf 1187912) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 5436465225) (lf 69826438324303)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 8120901657) (lf 8523800663)) (node (lf 99517413531813) (lf 105015911309471) (lf 51683221241888) (lf 17249050873))) (node (node (node (lf 1417361) (lf 16643981317) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 47832447049751) (lf 16912621692) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 14698569923) (lf 131407411994799)) (node (node (lf 1302559) (lf 14362001480) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 122610245001371) (lf 140754200232120)) (node (lf 56628540203047) (lf 12685090993) (lf 15369789635) (lf 3326221))) (node (node (node (lf 1302663) (lf 12483354682) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 7896026205551422750854) (lf 139648178307096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530070) (lf 4353854987594686316566) (lf 17248919761)) (node (node (lf 14966841503) (lf 119861129461846) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 68725718556749) (lf 68727664902204)) (node (lf 3837174995301750325284) (lf 14161584323) (lf 128108474425541) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 1089543) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 1026932878448541828) (lf 131407143526599)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 14027448523) (lf 139104127639725)) (node (node (lf 102815008792731) (lf 125356405981236) (lf 102815008792731) (lf 102815008792731)) (lf 12416639129) (lf 8120901719) (lf 811059)) (node (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 122610245099679) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 688133) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 1035941177349128326) (lf 66527500738633)) (node (node (lf 83418980732527781374738436) (lf 14362484822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 270246767524986900) (lf 114912791199888) (lf 13503516619794991923246)) (node (node (lf 4093878293) (lf 139650191573046) (lf 4093878293) (lf 4093878293)) (lf 4501284810151336230954) (lf 14564376728) (lf 7986667575)) (node (lf 6641602578041397330052) (lf 140200551833775) (lf 1859683) (lf 3162371))) (node (node (node (lf 1679493) (lf 17046683653) (lf 1679493) (lf 1679493)) (lf 7449468967) (lf 120410282221763) (lf 61030211084387)) (node (node (lf 118207768879251) (lf 98966247473176) (lf 118207768879251) (lf 118207768879251)) (lf 4353710855362368127014) (lf 414379549934633028) (lf 140203773452463)) (node (node (lf 4228112407) (lf 15704342600) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 990912328639266970) (lf 8389615723)) (node (lf 127005338443943) (lf 17248526497) (lf 15504007331) (lf 3260687))) (node (node (node (lf 1695903) (lf 1106004) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 13758980293) (lf 1941613)) (node (node (lf 3246879172297385738248) (lf 11274879016) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1515577) (lf 122610110881943) (lf 17248886961)) (node (node (lf 2214830105) (lf 136353804124246) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 138553297944780) (lf 141304224653533)) (node (lf 3837174995301750308872) (lf 15235342531) (lf 128108474179749) (lf 3178821)))) (node (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 47834058006599) (lf 1071984270166999238)) (node (node (lf 12013723795) (lf 11275477032) (lf 12013723795) (lf 12013723795)) (lf 12148170915) (lf 13893198023) (lf 16980484301)) (node (node (lf 120409073885339) (lf 138550545711156) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 5973385289) (lf 1859763)) (node (node (lf 29140078370853) (lf 139653681234026) (lf 29140078370853) (lf 29140078370853)) (lf 12819325087) (lf 140202699579551) (lf 1153061708313116862))) (node (node (node (lf 40134926082057) (lf 14630469637) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 57729259987013) (lf 15638257893)) (node (node (lf 99516339658901) (lf 15302008932) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 5704933443) (lf 16040943791)) (node (node (lf 14832345243) (lf 119859250413626) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 1794139) (lf 66528373047352)) (node (lf 8412526040113757855876) (lf 12819341489) (lf 6778806307) (lf 3227907))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 129206509461699) (lf 131407546245347)) (node (node (lf 100615985488019) (lf 10201235480) (lf 100615985488019) (lf 100615985488019)) (lf 101717107957927) (lf 414379549934518292) (lf 16040960177)) (node (node (lf 10805829783) (lf 14362001492) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 8389369947) (lf 8523833435)) (node (lf 127005875298467) (lf 1153025970829394080) (lf 1876069) (lf 3211543))) (node (node (node (lf 139273) (lf 14630838362) (lf 139273) (lf 139273)) (lf 11879686313) (lf 14832771277) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 125355600674856) (lf 119307817394327) (lf 119307817394327)) (lf 31339772715033) (lf 122609976533143) (lf 1071986469257216176)) (node (node (lf 10805813401) (lf 126458467762266) (lf 10805813401) (lf 10805813401)) (lf 12685058205) (lf 1826911) (lf 140754468700348)) (node (lf 101716705222823) (lf 1613893) (lf 1044961022799544484) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 55531042054213) (lf 4353927054535982596134)) (node (node (lf 1319057) (lf 15704342535) (lf 1319057) (lf 1319057)) (lf 3691421747) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 999917328870719638) (lf 974947)) (node (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 8523604047) (lf 572024230805094462))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 98530627489893313900199942) (lf 1908841)) (node (node (lf 1220629) (lf 12482723857) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 16040845519) (lf 1957999)) (node (node (lf 837756402579759250) (lf 117659958689846) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 66526426865689) (lf 8121147479)) (node (lf 125905424130211) (lf 17114325167) (lf 1144036915261587614) (lf 17249067257))) (node (node (node (lf 630801) (lf 15436128358) (lf 630801) (lf 630801)) (lf 15906218149) (lf 3837319124235667931144) (lf 136904835915945)) (node (node (lf 30238650343447) (lf 16643981329) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 14698602707) (lf 17114718383)) (node (node (lf 14832345237) (lf 138550948364346) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 121510733373595) (lf 136904835801273)) (node (lf 56628003282983) (lf 12819243169) (lf 106993846205060452603936802) (lf 3244301))) (node (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 1053962173263995074) (lf 131407411962059)) (node (node (lf 7895918115861830975622) (lf 128653061865496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 4353854988144777773078) (lf 17248919785)) (node (node (lf 14966579355) (lf 16643981396) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 6241820701) (lf 2072701)) (node (lf 8486322024707295297670) (lf 6644359235) (lf 486444291670442020) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 112163408068740) (lf 128108608643271)) (node (node (lf 5570207763) (lf 16912449543) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 7449747535) (lf 130307900350669)) (node (node (lf 7969822190145161576584) (lf 12080283700) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 66526426882133) (lf 1007699)) (node (node (lf 15235080355) (lf 139653278580836) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 69825364418591) (lf 141304358887647))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 127008023044291) (lf 66527500755017)) (node (node (lf 46731190542357) (lf 688145) (lf 46731190542357) (lf 46731190542357)) (lf 33538930286613) (lf 5436448841) (lf 69826438324271)) (node (node (lf 2214830101) (lf 128655075131446) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 66526426767385) (lf 8523800631)) (node (lf 125905692598437) (lf 140200551866551) (lf 51683221176352) (lf 17249050873))) (node (node (node (lf 1679505) (lf 16644087928) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 113813212455107) (lf 16712016041)) (node (node (lf 84022336846697872777953286) (lf 17046683665) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 14698569875) (lf 140203773485263)) (node (node (lf 2214846487) (lf 14630469704) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 999920078253867210) (lf 136904768684216)) (node (lf 100616656707747) (lf 12685090977) (lf 15369789603) (lf 3162383))) (node (node (node (lf 1433735) (lf 589831) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 119311441748167) (lf 17248919729)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091067) (lf 68725718556701) (lf 68727664771132)) (node (lf 3837138962656239321096) (lf 15235326147) (lf 128108474425509) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 1106053) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 125358017388676) (lf 131407143526567)) (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 14027448519) (lf 16980484325)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (lf 16711622839) (lf 5973401625) (lf 679987)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 11732412989545260630046) (lf 140202699612367) (lf 140754603065566))) (node (node (node (lf 1237127) (lf 1089620) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 1035945575395639430) (lf 66527500738601)) (node (node (lf 86321931657363) (lf 14630469649) (lf 86321931657363) (lf 86321931657363)) (lf 252230719546621972) (lf 1728595) (lf 16040943847)) (node (node (lf 10805813403) (lf 12482838586) (lf 10805813403) (lf 10805813403)) (lf 4501275802401721630746) (lf 136354006220952) (lf 2039929)) (node (lf 8412490009117514285188) (lf 140200551833759) (lf 6913040483) (lf 3187075))) (node (node (node (lf 1417373) (lf 17046741118) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 4353710855362368126998) (lf 414379549934632980) (lf 9372022478413690945710)) (node (node (lf 6375596055) (lf 16643981384) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 999919527894007962) (lf 8389615707)) (node (lf 127005875314855) (lf 855787295642878112) (lf 15772442819) (lf 3293455))) (node (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 11879702697) (lf 14832738507) (lf 68726792478821)) (node (node (lf 3246879176145877778440) (lf 11274977320) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 31339772813353) (lf 119311441649815) (lf 15638077617)) (node (node (lf 10625473221738958618640) (lf 138552827412566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021037) (lf 121510666272924) (lf 139104127525053)) (node (lf 97318121824421) (lf 14161633475) (lf 130307497435301) (lf 3162439)))) (node (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 56630151028807) (lf 1071984270166999206)) (node (node (lf 14161207443) (lf 12080021521) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14966972619) (lf 16980484269)) (node (node (lf 102815008776339) (lf 139650057355316) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 8120901717) (lf 1728691)) (node (node (lf 55528357437477) (lf 138555109113976) (lf 55528357437477) (lf 55528357437477)) (lf 17114325179) (lf 1144036915530088654) (lf 140203706269886))) (node (node (node (lf 684626317392527492) (lf 14630821978) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 48933703852103) (lf 136904835916005)) (node (node (lf 702645114753925252) (lf 15435874321) (lf 702645114753925252) (lf 702645114753925252)) (lf 103915996995733) (lf 5704933395) (lf 17114718439)) (node (node (lf 10805813397) (lf 125356808634426) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 122610379350227) (lf 545000433077911608)) (node (lf 1368103) (lf 12819341473) (lf 7181492323) (lf 3326211))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 16040468655) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 1761367) (lf 17248936169)) (node (node (lf 12819112095) (lf 14630469716) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 6241869853) (lf 8523833403)) (node (lf 127005875364007) (lf 1153025970560958624) (lf 59930162274341) (lf 3227927))) (node (node (node (lf 270353) (lf 15301640199) (lf 270353) (lf 270353)) (lf 11879686313) (lf 15906513101) (lf 68726792429613)) (node (node (lf 119309428007063) (lf 126455112319016) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 999917878962176198) (lf 1153052362329948336)) (node (node (lf 725166411895472272) (lf 128657491050586) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091061) (lf 6376087639) (lf 139104060407996)) (node (lf 128104984289447) (lf 46734412128323) (lf 1062975421309026468) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2457822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x295a597c47f08f617e2596c6c303b6187a595c31305d52ca63cb879b0752284a577c43115dd2c9e240840e964b13242178b230c3a141c36186c101c601e2591c017085e187431086c303c12c863618700963f00dc01d850710f12c76026804f01161a943814b1b92b618e44c74b13961e1a843518b1296332c643138b150112022c45687030c721a5c45e4b198c4e00a401588330c6618e44238843162f17242fe4b15961e1a7c34e8b1393c60174588c3830ef92c3e3bc877b0702278a586c303007a03e2585cb0b12a618e447f4b0b8c5618b447a4b09898e155c2a78507013615cc09349e38ae6278a583c4a1092a1c02582c3a70d8e1e72581c3a50f352c061bf82c695ff1ca439f4afd86ae1c741634a198d862862560c51915812bee3ae8788938f050c24289c695f30a0c1ec4af7839e0bba57ac71f05d92bce3928af18c5e1ce2577c6c10c392bb6313873a95d71a9c3c24ae98c5e1cea571c5090e812b4e0ee82ee953f1ca439d4a81871a2a3a53fc24500b929b6284873c90a318dc39d481f86521d2a010c5d10c390076426801d14da214440f802115a5292e298874e804314242988a7f107100764268a6d10a2207c00e8827149620e40108a810e992a5e35c8a109497214440f853114961d32540c50914fd29b64268a9f106a14744184a4b90a2207c00e88270043008400f831d14da20aa411c6490e95007600e8a7f003a144c41847f186521d3200ec83910a2207c19485310e9e0314411882b146606fc3138021003a1fc454048238fe2208c3138021003a2a5c0f847f18c4e292a1cbc065072e1f5440587f0955306c432585fa95331a7c1c2877a948b172c390485190a2213454c8aa9060e2b7c010801f14892b7e183873c955321444268adf105603144138a65074a215414c830b05de2a6457183091046075c4228aa915cf1c8c39c4ae58b961a142fd4ae390a2213456f882b018a209c53283a510aa2a64247c7230e791236246848e95c30c7c5454a63863e298a56fc851109a0c0454c8a9295bb0a6c1b482c495b70c7c14183d68fb30c0454947c180ca1f043ec4a4b8c8e292a56cc38b151d2b5e38e866c95ab0e2c3c44a89824a155a428ca9915122a7c17a874b0c4e21444138303104629dc525c64d14962112428c8350046007c26e85590aca2b1c4284a4b94962102569c2f50e992a7e41a8023003e1eb454f4a8995321ecc41a8023003e1374010801f0ab21594428877d06ae0dfc5444ad187d210d254fca9f10a12b0e3958ac2959f0dd43bf4acd824a0d52565c69900b92b26318873a958f0dfc3be4ac58e461e22561c6b10f09292e011802114952b063938738957f1a744e34abd874a299255dc5b70c092ae62108ab78b6e182253fca7f10692a1e1cc8a86956b075c30f4ab385420ebc1a74ab1894a1c02557c59b155b1b4c3cb4aab8d661e1a554c62f106129560eb8a5494b31e6452c879a954f099c03c4aa58c861d22551c3110e99123e247878495430c8c3a64a9f8aca137254ec6a90c192a6e14782d4953314ac4184a978c86193c42281c910452a562be878895271ca439e4a9185420dbc1a74a8f8b061cb43c44a8d85420bb41e8834e95170a0c1ef4a898576209a543c2a105d92a16393873c9507162c3c44a8183e2208a53fc023003e12e426c4a7d85320c441764a7b8b22117c2ab4a798d46017253bc64714eb0cb43a54a738d7e1e62538c42f0a0d29be191874a94db0a1c15b4a6b873e270a534c5810f11299e2be850094cb0a6418582ec94c70a0c1f04a6188c2155a52fc32d14bb0a0c1064a5b8d7e1e5a52cc59d0d8e01e252bc38100b9295614c830d05dd294e3d7874c94a3008400f82b6949f0c7c0d88206949b164c2834a4b8b6e1792524c2a505460062523c3170e95291638582b694870c5c3a64a418c7e1d2251fc68d0ef528f61918a3b8f661d2a51cc30b146928de35f8700946b0dfc1f04a3385320c441774a318f4a28be1bf877a945b0a241ae82b294570a1c17b82b69453101c2f24a278b6e178a512c761144712ec38c447988ee11e2510c5fd0bf6120c34d805c943f17f42fd8483081d284e2528a12943b089c3394a1b83a2191c3104a198d8201e250bc6b70ce528563918786942709ac03c4a118f4e1e5a507c5d500312836110835494170724303447988f21de2504c71f06821542503c7a30f3528161d983b100f1280e2ea87209403173c39049ff8f4627f63628796937326e400249fb814e135a4fcc7a30f3127de1a7816d0aa127d6092855093e7032416b49f183920b524f7c0c909cd27b6242866a93d71a1c33546618cc21e3c3bd49e98b32165c03c49e78ba21c824f2c50d09a9278e2b8805c93c30a9c154801893bf19b4339824908f201724eec7a30ef5276e343866c93b31ae433649d78f461de24eac7d113a701243ddc7bb0f891ed63da800493a3175c2308670939f19cc4e6c5d70bb200624e5c00500921ed440887c293931e843cb49c78d3e017234ac6950d2601724e2c45f0b2e153a4e1c29b06d20d3a4e0c71d135526fe397838d0f0d26f639886049377116c1fd49b980ca1ee440987d0936f1f4403249b5851e1c624d9c3ef07d619aa4d8c4c9099600624d7c1d10c4126b606d85029357075c31049a7934e26a628f851512b9269e4b3850b12e92696093800700b9) (ReplayFast.packedGroup 6 0x2a140448087010a0bd408382bf0f4a0f825ebc8c90a16228454282f50f4a2d925b3c8b10ab2021c042806710b6012c40e87a116ce2f5c009829d054603040768be5820e14d25ebc7a10e9622d428584b917ce22f45f28be90d922f5c4604be98e3a01a402687990ce60d141144be7916a18fc46088ad17c31cc45a24b678e3a22c445a850b09721d1c29a881f066222b45b38bdf117a2f842fe4bdf89722f3a5b3c04d103a061c0da42c197be019c03585a10a862d0c2be82c116cd2f7608180ff01492d9e46088b1116a142c2be8bd693cf004c00a85da85831c8445888b50a1612e44f385c9141e22f416080a5018a2d9c5ee8be58c4e2d625f1c1c911392f861fe84d497af22b45e9c73109722d125ccc7a10c4e18b43a5889d06620c9c5cc889901622282507c85b103a174c5074b4d8e021c0c35f8697118218a445e4b4397c222c445a8bd71192143c5a6855900d6019c2d38bd311322a14044808705ea0c045a14bd38a1e021c0428bd297c301ac033804f0096169c5edc7a50af52f5e0358067009e012c5eb85a70f4215ea5ebcbd70e992f660d082b693df1cd44f74bd7969a22c445a84b90afa15640358067009e012c2d3857b0a161e845ec88a115462f5c19488a513de22625ecc8b10a16021c0428bd517b12d3645a88b10afa15640358067009e012c2d3857b0a162f6c46487a117c222845a68087010a012c40e8be301a60c74060811097c7021c042806710b603b404a832f02212f86043808500ce216c5f08bdb11922a8c075832902212f6e0628bdb11692f8606288b500ce216c04a80ed154623245edc50f09722f6a5efc04f009614fc2bb4bdd91922f6e39384e697b322645e9cbd302112f5e393873511920c444524bd58a222d2a5e9c0a717750266025881d013203025e8c08b01121ae434386fe979f101c26a4bcd8d4e1bf25e5c35705652f2633b85e296b32d644564bc7897213525b9c089010a0c6c5984b718ab22eea5accb77118a16e45ac85e3118a022c044806b00d219d45e087430c861b5c37f4b5996e617745b88b77118a022c04487a70e96190c4608421144e19d437f86a716b12dce5bb88c50b721d143a38b730bc52f1618b88a497870c6c1774bc18cee2dcc3d688cc8583142405382c1113222c45e08b938a622e4c45a4bc1919223145bb88b10b7222b431a8a28977f15943b54bbd864e1d2a5ddc4b909ad2ee61478bb789721c625dac1dd0c492ece0ee8620976318e44564baf809e012c2bb42c1918a16e45bb82c116d6179a5d6c55b09ad2eae31a88ac8583231433b88cd0f620b025d3c4650aad0b061608675118a19dc3bd88cc858323141608677119a0dfc5d388c906ae029c5bb8baa85832e9c4648357014e2ddc1608bab91420c1c15d42c1918a16e416182c10bc62ea604480850c4e18dc107889c974f03bc5bb88c50b72012c40e8b6b018602fc15f8013002a02642f385dd118a022c04486750cee23343d687030c862e962ed8720974711942aa4ba18d5218125cfc5830f092e7625c8b9b8aca135a5ccc50911622e4e45684b91703101c26c4b77970223245bb832d064622740d088a096ef2e044648b770c4e28ea5bbcb81119228ec0cb8b8111922e4c44e81a1114217740448087009e01343a183e107be0dfc3528643170223243a1889d16ee23142dc808b011201ac03488c10dfe1a9c36b8607074a07244524b9381120214327820e96ef2e044648197118a0224043808517262ddc45081a1113a0cb410787430c8e0f7c460872b0e6623441d288a496ef16e41918b99116a14c45b58b7706fe2ce44664b998112021c39a872d114a23441d287a907bd2e5e188829905892e5604480850636083a5c9cb811192065c2ee8089010a189c45686390c562274460820f16ce0c6c468872f11492e463928b90970314245c04b918c521ce25c7c089010a075c1024b8d87160e345c5c3dd06de22a25c3c6a90c0d2e0e18583e09703065c5c188b5170e22740d0863717022284391872911a2229455e80db11322e261848740970f02240428b870e4a1ca446088a503ae0c4c1024b878112021439c8627041e2e1617a873c9707022404287271702227439c862716a2083a5c0c6370e712dee3aa8b7a96ff10142f04b7d8afa153a5bdc6770ed92de625e84bf13952dde025881d058a0b3414f80be96eb190c3d6874a96e7022c04486750e052dc6396873111a223043218b6696df1eb43bc4b6d8ec626d25b5c8ad080e22c23dcc8130f7127564ea806496d315f42d64b6781160224027804d0d7e28dc32dc6a50df911ae06482d8889b196c32c846b08992d96044808705f62d0a5b1c0ad05692d86392873e946f022c04487a3146d2d7e25d8b5d8ab613523e1c7c300912d6e17d8a9296b316e404580890cea1c0c35f86270c0a23023dbc57d0b021eda5abc089010e0bd417d83d7073222925aac3570edd2d4e1ae876e96a30bd45424b4f873e0f725a6c899169712e45a4c0b109ad2d1e31a880c8f6f153c45c47b58f6e1ed25a2c42109c52d0e45283a507bd2d0605882b494f719dc406c4070bc11f5e2638a7a8d6b019435a87d71006203259fc70b167b02c40d08303056d2cee2dc8b398cee178220ac3eb08ea105259bc5b70b72264c35b8998966b1d4c3b7409d813a0392599c3131663075c1064a578706)) (q (ReplayFast.packedGroup 6 0x234435386b70b062fec4624c2385822324611809c99371c9c60447e180ca033c3ea880b0fc13266160809d09be23244d38b911179325e14482b294731e9451c4c95875e0bca5d3c73109c52e665cc8b5885830b044588c59117a027425c850b0ab22e9a649c28713e5323e3d38748990b1d546474c7d8ea62e7a63cc7530ed530ee460862b11592f7e15082f2975f12e45d3cbcf11592c2635b861c939b0d2c39046158a262f7a170c2a10e4102765d782bf00ce216c45a84c7190a232417085310c2a141c4e68721013a0b9c58488c10c861882584cbaf058222d464288c905c214c426389cd0e42216c15f86150a0e019c04e881d161223142df8c3b117a2ddc5d34c3b8582321462c88c8974f22b45b5862b0bc9273645a82bf190a23245d784c70c2a141c17088ad0b6a31e446089cd174e173463e49cd857e2ebc45a84c70582321446486150a0e31e4460871d0b6a031417088ad0a622264458881d10b627342e580e1012a22f4452862b18761ccc51481971926228414382f905ad324e1608c8386fe0b2a5d3c4c70a0e31e446085b5115a14c4033885b00d6013c5d380e5190631f645e8b6b0c562ddc2f24c7980d6013c50785d1174d185645a82c110b601ac63c83f50c2931e65d788b5098e0afc3908c790aae31f41a38341190a23241608089010e1eb41ee4c79916a0b0442d806b07e2185630a843494931d7c4df42e1990a23241608baf116a131c15f806710b601ac027850114921e843cd879705c21d32524cbaf116a131c15f8c85119213fc20c8501103a216c4688c9301c2292439085b5139a23145078c7911821d2439586a90c4e181263ccc8511921eb41604a4998f232545244c93857e2ebc45a8c8511920b042638501192622c264ac3f10aad1116203844499272294033885b00d6013c3d78c510e9a2284197832d1132039404e889d01622e9c39085cb117a28ae0d08a2a85c30b8419783bb01ca02743bd8ba70cba1c82648c755117a323e33b876a991b1ecc5524c8b8f662a825c5c5b70c5a2e2a642cc850581321e04580890cea1bfc38186b70c7a231433b88bc946b02240438a34990b22c428f8c8511a202240438c87114a123c51ac2f505f622843d88a3499132e444604615975e131c15f8069009a207442d806b009e10bc30a872113c231f42ab84650d0e1adc33681910451321e5d788b5098e0afc6438507191210bc52487210c2b183c30a8c0499132ebc26382bf10b601ac21a83f507e21c8463c8556990f22d464280db11321ec4458851f11a21c8c29b873c990b0afc16087a3169a31a445888c10e4a3022641c81d10b600645248a00974f005404d8ba699031d6c3c34c3b8e3a2ebc034804d103a216c1c58c3b11a20e34454836f069e0d340928193139a08aa61dc38b057e30ea63fc1b1040931f6033804b18f702840934a49903a216c5244c7980ce012c15082a5024d2c26263850701c20a841518b0908c2006263bc5c9188531d6364879698e71c9439c4c7186560f5a637c0e5013a026c1a74c6d8a521d02635c5290e7131a63d18a5a97c710d400a801707ea0aac3904bc58c4e193c5f14b8d8112021c1c58b8d178a0f7a633c08b01121a9c37f8c030d0e230435488c4971b02240438b8c95f7160457d4c658ed6318e04580890cea19dc37e86b71189318631f861e98bf14bc3a04be397c6181a62ec29b0e41316e14f872098b31a5c04580890f5a315e324870298ab16043c24c538b9206c432085fc98a3022404383231469313e009801709a131362dc85e294730bd45b28a3911411f4e3e9806498970e2c3c64c498c7a17e229bc301060e229429b88a0988f1a5c4ee4b4d811602243138b4c988b13042734c4385321c82620c6a90f0930fe1c68788946f189c3178a37118130f63d28b0298772f6c3cd4c39898215fc2734c319862230261bc015024a2e9a5edc04f00962f6a61ac6b90f3d30ce28f873c9863172445e4c2f8eaa1dba616c4c113dd30ae3ab876e98531d5c3b54c278f52022404383a5062e0f7a612c75916a5308e39387390a3222b2610c759183f0d743b84c1d918a1ae437f4c1b834207c260cc03d03e1305e14d834e982b19d43b54c13873222a2608c087010a036c607c31d021d30361518720980f16fc3024bff8a5222b25fec6290e751e2e0d08a26857f013c02582bf0f16164c2bb478b85820afc458857d11a22ffc6038687011602245fe86ff0d4e1e2a5c5c1a10bc91e2e04480870f161e141c5875f1715302e29887f097fb301c5fe86270f5a2324604c51f0e712ff6343808b01122ff25ffc8d1180e2ffc4624c0781160224391872f0e56232445288c10f5a190c3a4874b0e062dcc29883110d2e227444c88a1167e22f25ffc8d10eb61e1435386a91182300c5ff88c8980b022c04487010eea1bf2601c08b01121eb4600c6430e012ffe28f87390c4e2ffc5d588bc97ff022c044869717fb1ec43814bfb8eb61e125fcc6750bc12fde05882b697eb02c45f9c52517e3101c26e4bef850e1c625f6c52509a92fae0d082b297d3101c2f44be7834217a25ebc5b70e312d9e2e8866a9687149c39f4a398112021c17a8a348a6f02240438a388583013c025857a857f01ac03385a7009e012c2bd806700d616842a088b1116a142c5a1857d10b60b045b388c90a6e2f5c14c829f01da) (q (ReplayFast.packedGroup 6 0xb52689c395100716243c440ad815a0d9415a47cb8092200c3e54d118982138a687ccdd124a1ca4635894a9a1b15744af4cfb91ba00fc17c8cfa88ff1bec23f870099eb05841ef4cf382e216c2673c32d19cd31be298874c93c3083467983d703aa1c7438f89e118de10bc30e850702c233d2685c64d0e9d342653b89629a0f1d4c3b647ed8b6e25823dcc7b900091eee02487bb0fd92b5e56b834c9a0b0dbc3bd4d03812e04e40604d01830a06ea67fc18d03160d3267ec7570aba1daa67dc28719e2083a67cc3570ed933de113834c99eb129c03c4cf3869e056c1eb4cf1832e0aca637c15d07aa31ba677c5930f3d33b6263872082b7056c09b817e95e314645784ceb934e1ce2674c7b312cd33761898cdd12ce339e3d98ce58c9e1d2a671c64d0e9533761898a870e6e33744d380db0a5a2372670c45d07f5337e260895e99bb0c4c15082eb03ae258c639862f1295336e4878cd983622b7266bc355069a04ec4ef4acb8d362b2a3fbc8110fed33560eb82ea99a7334c397873512f1334e493872d126933463938729124d333e4cb872d12e133360ee82f299970e542c78788976717545d9451b8192146c2744cc98866125c25286fc998309941154cbb87a20f041754cb98a162f1a65bc2c9058a051405f4caf8746035c1764ca18e6629662df8718943f287c502c02b0bf926c601481a71361203623f84b487ef16dc406409d8f4e027465083f7140a296401b8039102e219c5198b6d06fe1df44ee86870d3e2afc0a38697102e003c44081b705960a1465c4be38b7e181a5b6c64f17792966664809d0f4e29641d38b6c887710ec21c85aa97bf101c4a74b6d813a33241d48078967f101c5ae4b1f851e1ccc4f84a05999202743d384df0b26131c3cd8797152e2c7c363807902ca05a42a885570a0e15c45b643f7994233243d3809d09be0ab41fb8593098e1e6c3cb8b1f140a1b1c03c83b702d22f8a1fbc2ad19421e9c5ef8b3f195e003c00888171102192434b874b0ef227740a48b2707ee0ddc2bb8cad08fa06d41018702995f332404e87a714b232845ef8b3f19921e9c04e8a0519820fdc28485310efa27742ac869712f6258447184bb16913286664809d0f4e1afc6348aa50c861e642ce84f30c462a9e01c8aa697bf1a1c35c8cb713b92cfe66487a7013a2cfc65a8caf194200dc01c83af17bd32d636383b10f31328665a8cb9195d2cfe66487a7013a33041fb8b3f0a121df44ee864f0ab212143a584b5063632ec6504cc98b3627fa650ccbf1972329c15680790b3a1e6c0b48be3096e33245e78ca0999332fc49c895f12c624943b28cc38e661c62650c953129e248c25d8733194132e6653888510fa222443a8cb910d532ee13c86c70e012cfe66085310f4e0fdc4ee86870cea027459f86bf18d2190c3cc84f30e96187431185d50072099c16f81e0967f329c6638cc30f3627fc65a8b3f16160edc65d4cc78d8e33161d38798998716742cd8ca7196a2cfe03c887d10c6222443a885f167e2892660c7a707ee277434b877d0ab202743a486d90f2e1e642c9859b0b3a0e9c03c887110fa220465988749977329c6518cba997b24e449b893d1967147453ac4bb179d0fde65b86c70d8a1ae404e87a709be0fdc53a8593098e15c43cd8b1f00f205940b485570a0e2db61f8846494eb0fdc0a48a7500b615da53ac3f70eee156453a8cb70d8e1b14156809d16da167403c800f102e21c443e81b514ae120443a851d097632b45e78880995b19243004b6d8f4e027436286c7196a0d5c3cd8c3d07760ea43a580790c9221ac431888105ee2faa1fbc7a7013a32dc36286c7196a1d9c39b89d704921a5c34e86d907ee1d2c3a482f50a1214c45b68cc1197a32b44408cb29983164c263879b0aa2059409d89a494eb1e9c3278a74996b0a141448287196932f639b876707ee142435c86bf16da3304656898712f632f44c44cad8d7e101c6568b5f12f9330639b876707ee1afc4958cad125932de04e87a70f2e1e642cd859d196d03e605880f8997f0a241438920997b1ccc2df8a24997723c465388ff11f6240447b8cb98e66289265bc3a707020e0c1de8079102e2afc02e877916d711f437f409d8f4e137c044808b013a31645e889d7117a19d45b58c030e022304313864f113a31443c588a096d719d446285b90f4e1b643a48b6b16ee179a65accb5195e00dc01c8c9510d532be03c8a05195d32d64368921196701e4658c3b7195f16743cd4cad8f46275c36c874b05ea19d435f86b9194e2db4611c62b10192db61ab8b4111b50fde611896107ee2db2655c88d00f132a60b4850696db1afc35c8ca7055a1b1c362895d12ca21d441b896300f2275c2ce8abf0f360de41db8169127224943998b6d096e2f8e5f1850687ef1afc35c8961194e1b1c362896510ea20dc4b1873113ae1a7455f8379027624e4144876307ee257c4f4c4c10e310fde4f485510aa60fdc2324ca78b6e16e44c84ca58e6a2db2651c1a10bc51f3e40887ce9943255449b8761193f0a2438c4c9d87d6119264cc027028a2afa5d3c4210afe2e9a611c7a30f4e267a5edcbdb18453196287873897b7230463288d10116022431386bf17b61c02632cc050582232446088bd013a1c9c2ac85150e7223343a9862718c9301616088c9013a1c9c15f8c991182308c3138c69180a) (ReplayFast.packedGroup 6 0x11841fd4a918cd608f43394895847206d2448c55d1279223628b89ee833f067c51348898f6234aa442c72515e122062e98b2490fb174c59148798a1a2f4a43ac2c116dd21b63958a9c803320ec00c486b906e21b2433c82d10d5214e429886690c7213c431485f90ae217a42dc84b10b5204e4198812902320a4408480f9042203a405c8471015201e4218806900b209440247fd905e1ff23f9c83f0fe521c61cc8a9080f3207403c47e9903a1fa201ac0250069205e0148d0080830094020403f804a00fa03cc81700f100460088078801f003c03c400d801a01e200cc879003121b643a801890d721ac00c486791220062431c88d0031217e44a801890b7222400c481390e20062408c8670031203e42f80189017221400c480791020062402c86300311ff643680188fe721f400c47e990b60062037c06f003101b60368018807700ec00c40398072006201ac035003101c60388018806f00dc00c40498fe60122002c7f30009019640580648f7f202c3df47bd901e1ef23efc80f0fbd1f9e40988068fab204c3fe47cd90261fa23e4c8110fcd171e40285c680cb1f5403240498f9a01223e3c7c700911efe3e48048800b1efc00247bd8f7a001250ec5d91439350e2dc8a24978b1ccc5e243f78c560fda592c01116492c663d88b189647004459149c7810e271a664c03b19912d0e1838b42986f133c61b4b2980762ca258ac7b11629344e3978d1299971cbc6654d238b96348a28dc7350a3531f63968c7c963b022458e4d418ebe2a02546c3af15192a762df8a9c9a7f1c8c39d4ccd85463332657c315195d1e2e316878a969b1e8c5a64d3d8f562c12596c5d516592d9617a8b6481a300bc0684271810209c250bc5d1142d05de03f8176816b007c05a40cf805e033a213c033084d10a601984288817008c2054a1b8baa286a258c0830961340611c8d009a131ebc6824d0386462b7266cc31f19b131463d78c50901b022c4064c118a623042568c03b15a12f463d18bd0964f00ac5934b738c8e2dca219c03b086510de01d8436886b00ec21a44138056104a020c035008112d604584b4817f009c05f40c1804e030201fc035007d05fe043817e942700ec50940e5806e0392073c03701cd03ae01b80ea81d300dc07441e180720782076c03701d9103e015840e8187009c06141bd805206f20f2c03903c9079e01c81e683c700e40f144118056104220bc02b082d06ee01481ba836f00a40db41b9805206e20dac0290369056e043815a993b009c6814ae988ea327220ac02b082928661508cd4939f0e2c3c347d18fa20e64492839f12d61cbc43a88b107360e7403c8ae9139e0a0c50c86450e02125c4a5861d0b9229dc4b08d0912cd34de2188624939f1f441cc8925073e25ac39789cf05ea0cb41958d3712cd34c6343877a939f0a0c57488b1106e273c4b48d2b86de271c1f04d2788be19aa4e7c7d1073224941cf896b0e5e0e2c3a989cf0f0d34560be83e0939f258c3e88399124a0e7c4b5872f10ea22c41cd839d00f21a9c3548965071621d441b8a8f0f1225742c089ce9a1f129c24c870089371bec24d870295d32ba4687896095d31f441cf896b0f6225a43a98ae90c8a21d4458839b073a01e41c585c91a29343e3d98d0f12cd34565778cda9a1f1f441cf896b07322494397894b1a1318d46354ce988be1744365866a99b72a3c4ae4ae98fa20e64492839f12d61cbc4b187b312ce33a44b08cdb15d2252a4e7c95f08be1f5c1a48125139d33ee22f84a899d3258c3d989670fa20e64492839f12d6252c314872f18d533761c589e18ea628524d8c7530f0d1f46141894b1a1e33744928ce912ce1ca431a896119b61f441958d1511b91f463e8894b1a7a258c6878ce912ce1afc4b58cdd124a18d44b088b110ea286439489e11a4e189c41b83d907be0dbc0b0815d02f625a4695803f0a76083c4d8850099d327844a58d3d1a1127864a58d0f19ba2494674896113c2259c3948d3093c3252c6878ce912c2349c3138cdd124a0cb43d787a919b225a44b5890f0e5e27841ab8d2b0e9e21d445888370a6233ea4f0c7af12d21ea44b58d0f12960cb466e89250e5e189c3a78d3d12c6349c43a88b1106e34ac1968531007e2782674c63519d134f6687862f0c56259c4b08d3b865a1ecc6714d39828615da69bcd2511b91f466938d0f0c4e337449288b10fa2252c69b89630f3225ac3978a7712ce18d44b082830df61724380869712d234ac577880c9a6f343c31388b1106e18bc315896712c20a0c37d832d15960db41ec4d358b161e12699c32d19c534c6294873d19b70bd417d8cda9a5f14b456f4d2d835e17ea695cc7d12b9349e1418d269a5304dc1ed4d279a1e1f4435386271a4e0db4458883706d611fc02e4d278fa2337449283d905ea0cb4195896711ba1ca44a58d158a5e1cf23e8c7ab12d61ecc4b38cdd124a1cbc4a58529170a34a23e2c7531a2e1ab403287d110261f146938d149a53343c3d98967129618d44b085290f5625ac66e89250e5e336448782fb0e79349e33d867900913496296873c9a471a3c33584750bf134860b3834e938f1dec4e3877c9a3f1a24345805c9a3b10c425447cf8f9e019268dc23d0455301e2108c069a1f339c68789669a3305c42d94d178ad60d943b74d158eda1dac1b283630ad2012212ac25704aa)))) (q (q (ReplayFast.packedGroup 6 0x20044be49c99ad624ca45cc31d0e9920fe3c286a90c86245a400c6430e951fde041807f0b6110ee343877881e716e438c401d8d2a295c3bd400581e60e2c41f8005127a24ec2bf89390a1612ec2ad84e3126e10ec26a4005800a36e4245801d134e36fc269857f12ea36a447c448b92de15fc4bd401d9b7e327c3fb8289071612e42bf883d10f622dc47d898303420072002c0050eca1d8c4af88fb1226260c4b6897f0a16122c4e4826b0d9e0ea41f3c8b90022003400787f2800b0f9c4d38005131623f46d48914800b269c00288f7121e36a44b34005800a17064ba88f91b522442002c00511de36b448d4005800a134e47d848b9b522602002c28909721c640028cbd0f2d00166d480048817264c6d488fe87cf0f9c2848c9f0b8225721f3c4d312c224544b7897b09720a2427187190ab616ac43f884107ce122c26b84d5015610e4236840a89a7134c4af895d121e25a4260828913921c642db85b912c61b244b244d389a61fde4b684bb0fed134e1c584b9100220f443d88b711f6244c4c181a1051200764e48daf09a613541d28401003a24a26d7c5b70b7225f4364897e900320042ad84b91a731354203890c997b16dc2dc88ff0d92240200ec2f705aa070400e44d38ab21de43be867506ae179c26982b8907f369465e8429107e1e246dd4cbd9b4a25246d38788907f3694214883f0f1225aa41fc4291b4a20fc3c48978907f10a441f8789130920fe41f8789131d20fe28588010f12247a400c737000903ce6d7879b01e61f0649f8939127a156c65e40f381e6200441f87c112d61cb44ae47c18f82327e285851d129920fe4c2872d12d920064c7872d12dd1f0638487c10fef156c26a87f5880e25323e0c7090e5a156c26a814f880e256a079c4291b4a03cc48f8913121e244428584bb0ab6227c43284e70b5a1e246b5814f071e200448444298ebe1d944c240f39b4a03cc4b5895d12d210a428485c18a2e1f1c46e44438ef21df41c186948853257c26088371162138c2738d6b083203143e0892481e7369422188fd131e25bc079897a8817102c3fa87f70f6a17042144469871e1f82079c50b0982156c45d887f09ce16b43c48d6b018a05c40a7838f125604bc18b83df060603cc3a582f104de189c0df81f2888736942218469120e23e4285855b10c2226c25d84e70b5a1e246b5814f071e23c4400c12f062e03bc29a874c8ff70a8c0f1446988d21424285852111be1f1e197874c88d3369439b800508d11f0618b82ed0e3a1c7c15182a51a921f0452b877d1a720f6a3e0c47907f6120c2408778803b0a2415b8c97016602ac1ab83590f7a1df43e385591b81001625d855b09c6139c2d5801d091612ec3e085bd0b7616dc01984d51776101c05580048f8312ec64f449382ee1efc3f24005885200143fd4469834225e445988770ab635ac3c4892707220e3c18b8db6888736944c288fb130625b428584b908860bd43a5894f09c61084321897c888712e40d0850b117220fc45b887b09c6139c6b587890f0a03144948391071e124c18b87c10e960bc44008627037e07b40f8826f07be0f640b88a570b6211a422184b09b87158c6e0c40909a936be3cd8dae9b7f244c2bf89109b73257c2bf895c9b5f269c6d28dbb1b4e36bc4b38903131626044ba891b128a0a240d088c71116362c6dc82f5062a2fdc4744daf9b761c8c6d289a7170a36ba6dec85d112e04bc4704dbb934225e46c98c9b12d536be4d38da71b5e259c481888b118e262c4c0894512ea246c6dcc72d0ab606843c48391071e36de6da8303025f12ec2ad85ab0b5a123403287e502ee04bc26b4db58b5a05c41ed8db386ae325a6d7cda7091e36bc48288f711f636c62ad8825113a1c8c3c286a70e72189c2d585ad095605c437c83db07062afa6d7c723060a243c48a8dad8c6e30226d5cdab05fe0c144844dab91de0bec4784da9860a1cf26d3c75f0eba24f26d2cda50b02160c4b64da592f215fc4c24da3843219ba6d0c59b0b3a00426cfcd7b07ea140a6cec22719ad366e6cd88f10612235a6cdc30105fe234a6ccc92f0cee24aa6cbc52911e9365639c87230e5224d26c9c98f0c6e241a6c8c16102fd363e1328269032936360ed86249b1724c44a28d6b13412dee4c58b7b133136261138d1f0cd9361e68f866a9b0b01dc24f8d838ce62a441144d818eb21d544a14d7f99a21ce26bec4a3093e0fea6bdc03b006e140a075c16b01d535e66b588d69aef1d5c3aa897e970f16fc3958b869ae335c46bac99d0cee263a6b9c167024d35c64ce8d6d131d2ce66538b389adf216c4038d6d8b721782502c029140935ae3978c3e9ad300a401382c89acf17642d1c29d0e41167e2d180750b3d3596038806d0b4d358e36f86e70cd535863ac87531291357e0b580e69a9f353c294852d11b5353e474852b12ad352e6a78d4a9abb05ac0764d5b8ba618726acc2c7059a0a740db4041810a01026aac00700120aaa448cd53112235543b54d5781c20bb26aac76d06ba15744894d538eae1d6449e4d51846e19b26a7c5150a5a237a6a6c5150031352e4ba851711d13526155803700720bc26a3c059024d35160148027059934ae01d80390c4934062ff8895830a2252614c5cb0cda17ec0c88894964b06845164b2392560c744714af185920b1c12281b691232244614893c953b) (ReplayFast.packedGroup 6 0x25dc2c18649148e272234acc97120a30cc34a899e94cf0b5c3c480c514cd1a561ab875f0f8e25dc2c18789065e0e2c1c683d907b624cc1378a43148e03f431382f1037e07b2158c443000a0ac43af8763133a234442b801c85630ac434a4b19897225e234ac90711a2215c5898e0b161e263c33a869503422c64626899c9bc70a8c152885e85630ac46f14e018b063772158ce1305620c147004e19898e38540ee85070b2236d270ac1dd086236d2709c2b118663802704c07d010207d2700c8c9109e2c52633c51d12ad0ffe25e83ff09a92e7e24685aa8563378c63382f706062e7c70985831822381c70082b11c122c3a709ce131bc62e7c18182f7056238647048e149c331dec3bc83810ab2278c41688331c0e291c30a8e178c92210a707c51d179d0ac618182f703420ac470a8e010ef2142c5b84b9f86060bdc5cf87850b06304470081a11c1130464528899182222d2700ce011c1e290a704c6751c162c642f485e3080e16e4419869512a936ce4b987c711cd2e7e3bd877907020b044f180070012002c41087c7173e0062633cde31c12385c6d9858318ce0a2458a883b0f8e2fdc4104db39b66384e5c687889b67384c6d9877c9c2738643c4838b1ad615643bb8e130a1612e46fb8e1107b6386e0b885ac9c271e241c58d6b1c2538666d9877a9c2f065c0d08e150ef61de41c082c113c600ac65688429c2b38346338b149c1b1a5c4214e098f0a160c706878714920e2c5c682891c12384e1448c97056e0d5c058877d1c220f6412189e3107620b42e088209c230cbc18b88d69c1b1e142c18de3051206843c38a4907162e347008317148e1d347048e0d0efa0d5c5a08e0f9c0a2c4c41d8531104138363bb86eb07b1382e2b98b109c131dec3bc835707020b0415a89e30162381e41d87c71041381647187c712dd380e1ac819d192d3806495882d162508762ec821d0cd9378e412889d1629377625c84e69b970a241ad80b3056936f60b083dc9b6b0044006803898df17243428c6e8d23172c34885fe993f1724637c63d0bf5110e0028969106e22c458a401d888615c42b9801c88531a543bd42bb893e2ba2002c429000a247c48788ef123a0aec48d883f981218ec48642bb921e31bc48789130576245448985811bba20fc6f1878498df1424290874d065e235215dc55b097634e2002c0050576241c4b5898518de327c4d04c6f92d6156c25d8c6e9b630fa42834c6f9bee1f1c47642bb800a10a46d882bb1b620c146198c6e993f0c146194c6f9b6220f6182873b0c76252a15dc429057625a44c1899f0b0235ac6ff893311d6170618b8c6e857710a464f85810b12161c4af883d10f622dc4c08db512f636f44db87cf0b8223846e58df701620c0c2b385630f860d640ce82ba9b97160425e84bf1b95170629885c09b9721ec41e87b9033235e26dec38f0f0e1a9c3578dcb12fd2de60cc819d16f135e61448d789b6b16041448b3d0f8e23826bcc30317ed327e14484291ad61e143538d7912be26044948317193e1d344bf85311b96238459e897a9b1702c45ec4d7988521e241c7839107160ccc6bc8967109e222c4638d8b1bfe23a406d831505da0bc438f82a3054a00e46da8509025d36d62818501085e10ac2d2807303c535e62148789071e0e446da8dff1af214242988dbc9bff156c6fac4bb1bed36d63c286a71ad622c441b8925148e0c5c3a685090a6223741818df512ca110c2ac8db51b9625826dac789071606846da4df58d5237d26fec4bd097e1ed23e3c5310f8d37ee31c8a289af31d34521832f1af137d632189629b63241447b88fb1bea240c2c087890716147c5c28db09beb23ec47b855b097637d43a6832f1bf3234c6fbc521169137d6284853109ae02c44694df39b561cea6f8c8bf110627526f7c63b12a137b6182873a9bd7036c28041c3838e070c4dc4de78a5218ec39c44af895e16aa6f2c5fd0bf2091c0da4de1965e12d26edc315168b036c17645c18c921d22205c1c9170d00162148da5000a102c4b4891d12ee24144d1850b1ad624cc2698da9133d134e3248a4688172d144d3840b1342241c6d4891e88172d144d385c1168a269c6d284291bc2376c20589191ad61e1448486a70d52245c34b86fb0b923792205c4291b4a2d144d38de11bb6134c214840b188224044cc83051509102e2148d6b0f0a1a9c2058de70ab61a5c37c8de9895616aa6f3c5c9124a1a5c37d8de58c3e17ec14081dd0369378e48c86a71b95378631387851bc21a9c6208dcb0e7226626f0c6270c7a377e39c89929b97172c346866b0ef232f63bd84791bad2d166d28cbd12f225ac4c2891f0a1612e45a2897912d6156c285874b065e2d2c4764cbd9b4a10a46e586491bb632f44b94dcb8c92372a6eecd6b148e24226e5cdd31bb636942148dcb193e25fa6e5cddb1b4a10a46e58c411ad6291c4974ddb8b961a343bc877b0bf212046ebc1490aed372e6d284291b96375a6ecc0170306287a6ebcd6b148e24b26eac4b909c5374e285851312952d1631f8997168a256a6e8c6490bf5373e17b89f09b9b12942194dcb8982138c20c8aeb1b93172431f861c9b8f18ec5734dc58c4e2b9a6ddc5c90bf136de24b84b4800b167c19980049b5f0e441c789d49b5b1c741764cbd9ad61e1449386a9062e20044b84c9f9ad61e1449486a9062e)) (q (ReplayFast.packedGroup 6 0xfdc42d88470d96360a729c00b00aa119c3468bcf1085394638f859f0b4e127c2aa4e4f804e00940bd80d7020d39363d08e4d187a0c5c1d28a430f32129c29a8e4f01ae03f403c825f07bd393e013802505e2041c134817b00f139363d08e4b8efa3926004800706fe0dbc15549f38e6a27ca723c05900ae1a92722c73109d1390e3988e42884b108428d4423884610944dc4385870a0e1c02e4a7f8ef61de42fd814914fd390e2108e418c66182271fc11d0aa9343625c85111a192f2e5e5877a9c7b04f41a94e3b869e08ec1aa4e39982e0d4c1318d1a9c6f06c42fd4e35875e0d32584c5d1161138ce1b1867f0ed938c618882ea9c5f0d7415a4add86422b72716c7a90f8d38ae0b180e49c53174c2ea885a9c4f075c18d820a89a71ecc2694e258be617d42434d838e3a360a711c00f002200da710c6b70c3d387e041807d089622aa70ec58b12dd384e05880f49bcf18ec69f4c1b805a00c460d887e94f31a8453c4d799c12068445d4ba18b7e2e82686c0b109b1325e00087b3192d336e2b583610edd1f6e15187da81e337740788bba992f023448d88ef1bce2432614c1c915352d061818b40811b02343d98000981f036c2988c0e96c716d438c41779ae61552097c1770a9d0236097808d0886259a10ac6850bf10236097808d060a110c47b408d811a30cc10a4af58bfe224644a8670907f18f42e486970bf5209e4cc85b913151f962ec872082ef059c2aa406582ee01943f247e383be18923edc1d905d51f2e06d8af51bd5171e346877e86b70a241ad8b62825f000409787b1120904be000812f0f6225a2097c12f0b8d1f26041807f0b65171e6d487b1133d04be28f8c66800b0e441c789b68003000400283331ac2247c097890e833f19fc0cf412f91de171c489812f1236244c2c08565113e219441383331ad61e24484838b07220e3c448876f0f9208d43e5836111aa274c29082b1136d1f2618b889f10ca209c19988910ede08d43e5835706c20f6c1ec89d304f605ec4db8489107904be0978309186504be2c08789071e0e4428f889f10ca04ba2e3c8ef0fc6171c17e8909107e246c3e487db0f11171e41f8c2912120e3448d85650f0e1e243b7876b06be0d842e34c2991aa246c3e48a8f0f1224442be8e0a907f20fc47747e39866246c3e487e30f1120f6450800d0022003c40847e39866246c2b2876f06c20d7c3b587c90f0e171e2c18911098e161c2c48675113e219441386a70b8e26dc4e9867d0cf2245448c86490b9630a439047db8b0624442c385890aca1dac33a876f06c20d7c44f8865104e1f2c4e989b70f0e171e35386b30d5e245c48c85d10c86171a3e4c38d12120c5c1c783910716159444f8865104e1dbc3b5835706be0d841ed81710f9214843e589d3136e161c2d647cb8cfa134c48a47c98aca23543e389110b06142c2d645c78cd61be457785c68caf14544bc44af8aca3432000c001095e00122d4c529129d12be221895f0927157461240019af200044b542518b6e18b42f240019af20014000825111ed0cde007880484a30ccc6b0825084df003c4314251842a094418188dd0f8e336a128c873115e20d468b87890b0e162461285691c06274c12889b6842b20f44b340019af2000447b40cf8ad212ba049c4eb09c6024c067408d9b2e1cf2000cd79066600146b0808d00020c0c46e87c7042a257205ac9d3016a26da10ac583071a2494457883510e60e3c1c8835d184a345c3b685690cea08544e989b7115e20d43c287c50b51085633f84d312c1023e3548992811b00141998d611af20004182896680030e34000808d0a12023c52188a2811f0004046808f0a56252a046c8af071a0e2c29e808f011a00bc016803110d203dc18b817107be1d2c137862703e502361ae8289015a380c64b8a51071e0e446128569011a0cdc52880ad0ad21f0c3e785870f9206647098214811f14f404740b58b0e0ac42468569092616c2047c35d192e066414482b51c0629441c78391184a345c3b68569011a1f0c3df87c90fb602d40478719066e195c10a45c788b212d22d4c9650d4e122456189630ba2190c37c866b066b11cc25a400381b60432000c38f07220a241ae8c251a2e15a419a8a51192e380c15a8b2503321f2c3df87db0fc616a44b3852d016a000c0478719000234fc31885c71c271f143c247e38e7a259a19ac8c70e7a044e29488aa811b0a2470182b50f7e02343f1811284a31e1c144835d04a20cd2705c4c70a6237aa6bcc44300092e7e2c68ac295bf19fc33e89ca8887159461242b18b0e2e7a157c7cf056226da002c005055e110c48e49c98d4e2922223c77d0ef61a8c4f14443914220a458a43ff880e111a158c7c307fe1ee2157c443056224144d182af11d61a544cf80b106060a2415a80b10a421d7c1ab8d7915be27240d0898d0c92065c3af87870d4e31344ca86a915ca266a626c5c91b9210bc50f4b818806137256fc38b071a24cc18b83db02e22c344ac46958a422b7a234c18b04510abe482869505ea0bdc182899f055e24cc077875f1196223c14487c70e9a291c4bb85090b0612e44ac8649131a068415c80ab09c6139c20e8a8f072211a2157c9050d2a0c144cf82f712660bd415787c70e9a291c4bb8509097225643248b811319272654789768d2b2414619899f0ebe1a540d0898d0f8e) (q (ReplayFast.packedGroup 6 0x1c19c88631cae149439c82f51949351628f886a97fb08943364a058016002400382db8aca21aa029c05300160024003833910c61c8c3d5885680a7002c00480070672218c0298bfd140a1c8c394885710ce0b6c3cc4a0580a60bd40058009000e0ce4431871d0e76189c50288430c6a204a5fec05305ea002c00480070672218c5fe88570e4635142924bfd80a60bd40058009000e0ce4431871d005600a435f880b0e4a398c2ff8bfd1085398e005800700121afc405833910c61c9438e86d9140a210c314873f1caf002c0048007067235144314d558c6e1cfa6a2c51f106d14960058009000e0ce439e886280a70024005800710d61494731885700a635143cc879b0d8e1b1436e8cf500f135161cf83a51aa9014e73188571cae35140294e5780160024003833910c61ca43928867108e39261d28a729a8b014402a89dd0ef2392472b83a5187a1e6436385770b3201e2029ce6310ae3514004800700161494408833910c6014c0288e67060a0bec412886705060a841d2838907b1399e652800b0012001c19c873f10c5398e0058009000e0ce443187230a4a398c4084e65804a00a45334ca580160024003833910c61c7401280290c4e281442186371949398e0058009000e0ce44318c3300160024003833910c6009c0128029060a0bec183882510ce2084141820f040a189c17387390a12043272cc16d02ce0d4272bc05100aa39644ff4d458016002400383390a3e218a292c00b0012001c292886a994b2094533c283041d14960058009000e149442b829b105e1d7c6a2837f10a60d5c3b7800b0012001c6a2837f0aca214a292c52514ce166c2ce8cc700f1299e292800b0e3e1e6c3cb86bf0d8e1b1403c8169109710d428345258a4a1e6c3cb86c70d8a0ea403c45259076149414c882d1a8a009c01280071aba212c5338821020e0efc3cc8c2d8d8e395a533c00b0012001c19c88630e520a14064830105ad212e2be883b00160024003833910c6009c012859902c235343f981071859149614c882d053620bc0058009000e0e2c1c688570f321e6c35f86c70d8a1ae44058079109616742cc85bf10761fcc2608ca486730ce4292882905360a64417882d0f66299c1c5838d10ae1e643cd86c70d8a167403c4a6794ce14944148299105a0a6c417833900160024003874b0e9a2db43218531100a202c4078e6185fa2c7a72ec61d1c2f188436181e094cf14941918828903b1cbc53345e9903a210a292c00b0012001c2f488530f5a001c004800b067220dc38e8525140a1d243a588430a620bd440780b11c2e0cb44124e17850a2f62292c5251c2d39361ab82b48ed3072439986068a4b20cc31380070012002c2f48853067220dc26f84071c0e02c43b48303104a191c40585b70a492f2e0058009000e190c327880b171620123b4c833067220dc2038627000e002400585e910a61da4323880b0b6e2f2c40780b10a4b14942f086750ef2156426e4bcb8a62272e198874c8ed320cc41b8627000e002400585e910a620140d08407050a2f9c33a8bca8bd3002c004800710261ecc19c88371cc6210c2038e611c9a189c26f800b0012001c3a689cb1c0e0cb40588525100a2fc40d087690bd1272e73188431cba393414289ca9cc719247264e619c9a0ce441b800b0012001c28485311066203c058856517e2385a72fc7990b3a166c1d380789cbb397417a87b30e99000e0138025000539767268339001600240038531101e0c0c32788249c9b20cc19c88371c9a02c44108e5b8a620cbc3a74e4d8e3a28144218837080e159428e84dc903b2f644024339801600240038e4d10a639745298e5d1076001c004800b1c9a214c19c85590a1220dc40e87ad0e96396c42186151065397641d8339106e142c25c881d0ab2002c0048007065e203c72e8df71021397614c89ef1059396e41b84b90bba39544194c2d985a203a72cc5970aed0b8e17186249caf1b1403c481d80160024003857d0b0615fc42b881d0fe5394e2508556903b1e9c40e4e51873e1ea43cd4e4d8672014402a87670af526f631585b7084226f240ec71f001601545088a970f361b1c362846500f205942ab4339801600240038837103a214c2b2833905320a844088c25105d392e2b2876e97470c5c51d49cb80160024003864f17d620124d2c4090802272a19cc7b3106e001c004800b103a214c4d28357067220a42b2829b105e2cd63ac876e867320dc00380090016207442989a506ae20b441d82ad05560d0419c8b3510ae1e6c5d1857d065e360c4074b358aca2cd25d1c82d0e3e20dc41d8027004a002c02a80070f361e642be8d5d094e360c410810702f601e42d086d117452696416883b004e00940058009000e392c40882ab134a215c1cf879b0f3215f46ae84a71b062084197810707b205ec12f80789c970c8c6a249a59076160c4168009000e0ab41558d8310420cbc4d280ed02ba0e741ed4d838a1612e44f749a58b0615942858027004a0cbc70d8106903b20743d78e4a903b1ebc52185350f5e1de433a8a47062e393442b82a10e3e20dc0048007001620ec2c1872d0a1612e4142871d103a014c02880551066393c4d28e510aa21fcc2ad8e531caa350c1fb8d8310b6211c21980790d9a1f8a72ac00b0012001c421863f17c2202a6c1c077050a002c00480071a86) (ReplayFast.packedGroup 6 0x240038025109e20844088003101e0c0c40a400380a2215c012884f05ea006c0058009000e014c1c58399105e1d7c54780190a62000a029c2f50036014c17680c501b620b441d405185ea0094427801b00a60e943d482ed018a014472780db107634946ee8731108e13443cc405180360bd402983a505d60bb43d48009000e002c410881100a2203c18188251a9a07fc1ef815d02fd35762b28bc69a9b0bd46a2c7a70e9534962be879a905b1cb4700482180a635a2014c6471c4d009617a87f31086006c01280291722211c410882503ae1914105482190421fcc421801b0c6e1ce4391882c9043006c3f988431722211c17a8053001600240038cd505da201431b83090e72208439380db003132b625c84e89907153c616c4a70cd5054e36785970f3d05460a881530f111db61ae876c97e31e7c36f879a97030c545b8c0db150d2a162878a8495f31cac64b4a6d84ce078a3f9c7f3109e134c00d4a2b84d2078a3f9c833001600240038a2b100a1fcc5368c6c95bf1d643b648378f5620da536c05305ea0c147344a2b80360c4c3258e64906f0e943cc482d874a215a414c56118551ef625d856109ad17a6322861e8b1b08941aa45258ec21c62268c6d30a491076112867286b308941d883548303163420e84e280f3191c3a7405588021ef2013c26506a9006e0c080070012002c00d885306de009c42787af0efa34240148d03102201e442b882d09a20d6440782f9050e014c028800b0012015400388370aee02c440d8019098e1d343a48721065a17ac2f444d186de1ebc3be85591a120024003800b0052340c408828700a6014402a850909a2006470382f9106e15dc41980b1098e1c84414874b065a20146c58e0c905317ac5f8884289a314241b787af10522084197883709a220ca414c00b0012001c40d886a80370024003800b003621aa015c51d1025006e013884f0036210c03c88570ea6159401580290ed619d4656481b8b06360a00dc009000e002c0148181004e213c6818811105a28ac410832f1066006c40ac8291049006e20382871036205400d82f7034218e45148bd917ce16f42dd80b301562b7a515c82d0012001c00580290302009c4278d0310221854412832d1053193c7324615816228aa013c18100a6009c014861510520da41654a058d5a1f3a3f9c02b0052189c3188e7a8fdf1cbc1ca82d702ae1e2230ac07910ae20b40058009000e351417d872f0e790f463d88af8830320b403c882f07a2060430a88210016002400388630fde214a20dc41b13711fbe00480070016320c40882fb10ae0e34147872f004e0094046832b05ae0314536810c8c2b002c004800710c6214c42b872f001600240038c831a5e20420c0c82d00f2215c003800900160f444298c8310221ebc417875f051e1cbc41b818105f20bdc7038825097229dc40587191a6616dc4214181800e002400583d110a61ebc416807910ae20dc6418811105e1d7c1c6818101622a3c70344d18efa15643a584b90b06185472a4359804e0094003832f0f8e0444086817b01d906063d788570302381c00480070016320c408828f1c9a1ebc3f78b710ef906063d787ef0012001c0058c8310220e34147872f056a0d5c3be85591bee0a3c15a8359056e372c419828f1036205400d82d5030237f45c087c287a320bc0058009000e0f444088a0518490f4603c8857105a1cbc02980270016002400380291cce0b2443182f5064234944074079905a014c013800b0012001c01483d11a9a13444298d5d07161e4c1cf83a7075201e43f9882916c70b241dd82ca8fe7001c00580090b2e1fcc2cd883b09821cd4251882f0eb20a3c6168e5f10b62d8c6c24e5f851e1c6416a85b50b7e06fc31288469caf0bec6194d5d8f560f443cc44d187a21e943cc8d4d000e0f4472f8d5d105a1344736884f0012002c641881105f2208473a87a51cd6209453b82f5004a00a41d381e7078e0812268c82d07a2353472f80071aba1e9400580091cf2218c72b8799074e0ea403c859709a139e600480070016320c40882871cbe20ec3d2805100aa1e641c583a7075201e42cb89f3104239d42bb83bf0ef9397e3d28e5e9caf20b46a683d10012001c0058c8310221ca414387a500a61c843cc85b5073e0e9c1d4882f00f2166c2cb883b0fe61d944f44d4d87a22232616c2f505f60bdc4278ce5104922363d587968fdf142c2908e068f7f033427343d1905a30b472b8e7900160024003888d10c60f446a687291cda1cf21e8c829075216741e8879a86cf1efc3f7836687a3014c013802905920f441654e79801600240038c2d075239e400c859d1ce539e60058009000e20b46168e57111a218c0398025005239e431386bf1016079c31888250506082273dcb17108d39e6004800b000e223443184df1a9a39de17d8afe911b0ea40058009000e1ea43cd857d0b3a05ac0b0883b1cea22344074e75804e009419781069c5f02c47174e6780a6009c0148e669caf30b472b83a91ce71eac3cd4e578016002400385990b3a395a738c4b70e4139be1b7834c9907014c0138029190539b602982f505f639a2735c05305ea0bdc734cd691051399e19182c89cc70e7c3cd4e578fe6130441d48038ebe0e444014ca5867e08a213bc1d504ee09b2292c6d500f10ce60e983a105e1014e029800b0012))))) (q (q (q (ReplayFast.packedGroup 6 0x159429c80a7070a232445e8bab09ae1c2439c4539870a232438e88b10aca185c44c853905ea0c1c45082c706d20d5c59a88a88a7322c41c288c90a722a1445a46a5880e22b229cc3851192196c29c871b1162147c280873d15261c9445288c101c2283a30bc0870a7222c41c288c90a3e0214088810905ea185c507883b1181185e29c8385119203540698b51116914e632d871b00d2019c035804f0a12185c2e585cd08ca153c1f38539116222642e685cf0fd20e1446485c911821c94352873d0112021c042806905ea041c06988a503ce0bfc17d889d17962282352c0a70f7914e6352838501de14e2352c06b0cb6185c2e683851192172446087250b9e1fa428486a511321cf42e685cf0fd217241c288c90e3601ac18088a501c2212a30bc509070a232445e86170ba23222352c71b01aa212a081c1030185185e3b38617117a16d44628b771791185e45e83851192022c0448085009a189c3148637118222742ea86a50dfa185c1068209063e06ea32dc385119222b432d862f0c6a30c232dc8ad0cb630ec4684c59915a0e1429488c898770e14464872318d5196e3b3865b0d4a300e4608bf997f222b2352c04d009e17442e486a497f30e144648bc58c5e14a4639465b8cb622b45e28bf9118217442e48c9111892fe61c288c90a52189c6394bc5915a196c313838511922f1456088b4978b01a4033806b0b2615741f347b78a322f8232dc08b01121bf43c78702870b0e1445e85c90b96192432d8675118a316446687550e8b2efc45846678d5231f232ec81f0a69196e045808900d201ac37e87030f4e1b5a1c2c8b1115a0e145e285b50cb62ddc514465b8cba2f143a18407070a16d404580890cb62fe437f465b8cba2f143a1865b11820b0435386b90db2199c46887790e5623343a987b70f09197632d88c1011602243a2865d0dfa2f0633a83f68cbb022c044865d0f661c0a3a2c65b118223145e083f68cb70e145e285b50ba2190c4628b771782178a1c2cc3b0c4e17745e28089010a17442ea865b0c2e2ec444e83850e8a083232dc08b011201340278c030cb53ab61fb88ac9d571de44664ea98dae1bf25e2c7b317891ede38d87b69d4f19d4752c56518f13a8e0928554978b1d2432488bd0e92189c3a685b501160224552864f1182227445688b1080e0fdc33a86ff0d4e17940d088a106222f144524c1d8116022433a867718393a861f78410969f02240438b4e97333a84460809d116a31645cc88bc9d431afc6014385809a2db40dd83849d3f18bc39f4e9b87be0e7c1c44c13850e0a2460988a496a3145426f8b511d353a7604f80ec9d37021c04280670222043c04a80ec8d1f1a3c206866b094a0fea74cc3991d2e04e44e14e9786160b1a74ac2830df53a4e327831b0e953a461778a6d05d93a3e3958c809d1b005405f4e8b844e19c2741c2c9058a05147414e8985360b14743c37106e60172742c29d0b9e0b2416285fb0bfa05142418e8384920172572c62715c93a0615382a910cd39fe2e785fe9cfb133c26688669cf712140a4805c9cf30ddc3bd4e758c8a39b60ea861e96ff19f45bf4e6b8f6639ac1ed817900b939ae3d98e6985020f62067c0cf0b5616b4256813113a9399e2ce8e6587521e6a72fc7a5198b1b546624e558f5229da727c8a5001e003400888669c9b1ec414187029abf027c6af4e279132003c008800d101d2f5e143873517ad388e4868be112212c7e4b88b1f12750e16044808504121d1c102400380060e1270cc0031c4529e60018a788853000c2144a7f800629fa223c003088d0076001801c961f000c5874e15800638526dac0031b6938360018e189b13000c6c44d9d80063672037c00300dd35960018d649b0f000c6c3406d800601b201bc003006d35260018d4880e3000c0384039800600e26bdc0031af500ee001803a9a57000c6954d9f8006367a4e3c003138d222600188889597000c5654cd78006335a68fc0031a3d32de0018cb6957f000c55f4b1380062c4a52bc00314ad2c560018b1493c7000c4f14a218006288202ec00300b9277e00189de857f1c7c2aa82bf0aad381e0a4813d06a12e9e2608ba69a6b1d7469a4e0188ea118a652c23b1949372e09d81269ad308e41144d558e520bfc39e4d4d86fe050c3be4bd997b20c2c433832310c61ca4190880f063e201417a87b106fe14b43bd86971aaa201a692c14302fd31fe09e812897b31fa43d8837f17b20a0c140877b00062afc34b8d59028e1df25ecc0030f620dfc4e383e097970c7c63f4a838ba21b243124327858e0b2c19381b690af160c2d5484789d21244273484386260e6450c42b783360a2c15b402b874a002e18982f0801302c441740078c9e1d42001c00300160024003802b108d1fce2e886cd17f901460b180e68037191455a40038fe6210c02880030036002c0048007062e0c4c4318805109f18dc3a0482f8c7220ba423c00b0012001c435483b8e4a1cf2410c0e305e50146001800b0012001c028862710421d04431483387b61bd41eb482589822092410c0511066002c004800710d60024003800b104220443f98843080e2f2a417c1a117b21c54514405180a228ec42748258b16139a40ac6270e8113462b28cb883ff0ebc3cc40538eba2a0a028c0030fe6210c41980258c6a1d02001c00b0012001c43582f50016) (ReplayFast.packedGroup 6 0x1341978107057e0b94150838907ad0afe02580c1010e021403388c4809f22c42b2804f00961d9c2bd8099117a193450787e9057e1daa5a3c28501622fdc15c82f906ba229415088a8918b300c5ff8106857f01ac03480670e3e026445e80010ea61d543ab875911a223141f388a908c20a8415f854f114a0d2c2be85930ce622d43c78d8319c60cc444c4a0f813222f40448085034e063410447a18b0e2b0a29bc2ff0e750b060c681e08133283c5b988d10f4e02644668a0f0f420b0429b88990fe30cbc60147a1941e14dc44c85090a6222c42b28baf116902665b988d1141e14dc44c8bd101321fc45cc88b08133283c5b988d1013a22d45c688c117a21e8400087210a6e2264043808500ce02645a3889d0c5a2d6445c8e9d021102663d0800101321c825a3ca0f0a6e226440fc33119c90b063d08a0f058214dc44c8329103e22c431388ad168e0b240cb8be8968f283c29b889917261fc2160ca0f058219d45b28b471d552d965078b730f4e23423d0c7a116e62344507853711322d943d487f096cb2d945c9c0a70a6e226450788b10a122e4a5b2c5371132283c3d08329053e2d94043808500ce041c0888bff8a6203b23d0cb7311a2283c1608537113201a4033806b107a2ffc3d087790cea0cbc458874b0c4e22b42038be719ca22725ffca0f16e623443d38a0f0a6e22645b988d1065e2ec25b2ca0f16e62d3661388d0963b145461c4aff830a06da56fc0a70599283e5b988d10f56283a54fc2270cd9283e4648b7311a2283c3138b4d1639283e464853711322dcc4688089010e2bfc4668b47153e283c1908ade949b131c5264a9f96e62344035806900ce20f45b2853711322ec418a8a9e97630224043804d00963a6c1f04b61839e0baa54fca9f11492d3e00980c095ff23245a788c116e6234445685290d7e1e642ee8c05176201a4033806b107a0e945b28aff11492d3e5ff8c72968f2dcc60e88d0941f0da45a748758d721eac352c39f0f3114de458852116e6234450787a3168e23042db86a5119214dc3148b608d4b2dcc4688bd110ea2e6433a86a5191d283e4588b47118216dc5b988d1119a283c3d38c1d163a1a9631386a50bc12c765b988d10bba022c04487010d722c72507c8b10a422d1c50788c095bf0f84454835715bd2ec63d28ac6968f2d1c4564ba9850e0b625a3cb7311a21eac5b988d1171a232435f852b011602243808645113a0c24044808b16e6234435f86ff0cea2e344648ba917622d1c4584bb196e623445c688c90e0e1cfa5d4cb7311a218d44648b8d8f4e30025c2c3a516552dce035806900ce2dcc41e8b8d11921c8c6978899170a30244584b8596e62e3446485dd009a189c31b889d06562ec45d44b7391622e34464851f0e4631444668565009e012c2bd8089010e2dcc1b48b85171a2324391875300d2019c035838b13c22a3c3c486a7116a15f42c083e7098e15441a4800118f2321433a866d11892dce62888cd171a232428f872318c622945b9873898c71d4c2b287830112021c0348067059e0ee463182f516aa0f5a631cb8d1192147c2474b85970a0f5a628c5dd180a20ea5c6cb8d1161304e3a98cf89823290c3e380e4971b2e344608c11119a318c7524c11971a23043d78a77113a01ac034806718a220f43c18089010e362c1ef83e118260d5c1b788a90772325c167872d17d60c0c6084d8b83420bd418b832f114a22645d5c28717ed2e36034806700d63ab44668c51107a2e3417a8317065a0cbc6c54b8d9d5a23343d78b8d17561cac044808707c20dbc454875f0f0d3ab65d5872b00d2019c03587b31d5a0bd41918317065a0cbc41e8d8b914a227444c82871b153ab63a98089010e273c1ef4bab8116022435387b30dfe19d47564b958e5a160c6ea4b738c4e17740268ec3175623245b988c10c5a227418d8b9517633aec0dd4b73975623245b98bb111393b0e3138089010a3b0c46486370c522274460830d16613b0e456862b0c7223045b9889c8c0f16dc3034e31853238c2760c4c705c1318e3218c62905b142c4164ebf830606da75ec721099e13343f44ebb81120214107818304193ae6107820d030606ea75bc3f108693ad626587209d671eb421d4eb18b162f82757c72319113aa63c48c9182aa139a644c089010a01a4033806b0e721cf4313862f0c6a18ec17a88c1117a2274599820f114a06c417d883c98b315bc3b74c3b8ada100c26a4c318ea61e22601c087010a012c088810f012a03023fdc2ed0ff60bc2600c08b01121afc6004bf98c7e1d2a5edc6a714292f2e0628a7c971f062c1aa4b77899a1c825a8c31319a927d626789f4946b133c26680bf0fd226ae0d582ca8cb711842a745398c8226aa1c2c3ed0e410006458865b117a0e144648bab0a3e1d041c288c90a72233451a88a505ea2fe446085d50cb630140448087009a28e43d8883b07be23440dd83990e462e3c00088a8966b18d439c4a938592025465b4a0f97222322450c3f5086920ee3d88ac684030bcc10082ec8cb70e1446485c911821c9432d86271075196e1c288c90b922304392865b1077316439c465b8b92172c29c88cd070a2324045808900d201ac5a686971d5114e629c8c030c0617245ed4617824a0d4a29ccc59116214e4053865b0e3601a4033806b009e185c2e585cd08ca153c3de83e68c2f)) (q (ReplayFast.packedGroup 6 0xbd439d4edb9db6175c2ec88049db719ac33882650d760cda76cced911fa18c44c34ed98c5218dc47f4ed7931a18dc4824e6b8ab62602000c0011cd539ee0008e7a9d0700047414e8980023a22742c0011d09000e00080029c33000470c4a79800229e2214c001085129fe0008a7e888f0004223401d80020072587c001161d38560008e149c1b00047064d89800236226cec0011b39361e0008d86801f0004007400d80020032008c001002136860008da0911300044444acb80022b2a66bc00119ad347e0008d1e9933000464c48818002220255fc001157d2c4e0008b12965300045944a578002295a58ac0011629278e00089e294430004510403f800200fa509c00114250176000805c93bf00044ef4ed5846a0d9a63fc353069a059463f4ac98e4a2b22769c0010e8a0034008800f0076188a768c6870cdd2f262dc8bc89d9f09140dd420580020812766c31916893b2e00080030ef6091c165426f800200441374cab8002165c2cc8caa9d9319dc1fb4ec7800206c471b85fd09063a0a075c4fd01d53a1e0008e869d8b02f41908d589d87174c2ea8804866f000400883369733000417786211732187a75ec4a1098e155c526854f189b04f46264d2182da3482256c41f095a112275dc51317c13ade75b89a30eae261275bc7530eba260a757c6710cd6099411440e981d205ba756c001001e003400887fc9d5719ac755866e840b00fc1024eab8bb23a7613182289d3700043ad875f0ea60e646d38947003a250a747c0010f5e0072720c1c91c81001e19687b3000d3a2e24e83f108c5117600b845d045539d607082f29b1f069c6c74e7185520a9c4084e57802a039a71ac6d50f3d31360b18c4c9c5f18f430f44458a4618d42224e2b823a0d4a714c6a9123137c6180890893c3278448e4de987520e9c41e4db581be01b26cfc67518f136366f487009b17125419a4d85992e242a6b5c1d3165503c607885ac9ad3147426a4d57880e18e42f04d2f83be187a672c38d0f192e562858b9499c7128c3b94cdb8aca321255dc4210d522aea652c8791219324e2b08c7899130c5c1754c878ea61e12639c90b051e2422232c47708c9318e49f81a111e5315e2ab854f027a049a628c0570af5313604d8126984f00040068e18983b10542ab854f027a3016240857a9807074c1754c0189722f5a5ffc31b06aa062c0f14be98eca2f5a5e8c3b5175d2ec62cd86cf0f2d2ebe3688798974300040078011001a214a5ccc16914252e4e2ad8df6971b09a43a2c0010e892de6000859d1b42003c0068e4f007200dc179451183d21442046c2ad01192dce395868e889f175c2274b658c7e313259cc653167128e617c8a3896b31cac5d04b57854a355a2bcc001027201722bac57500b215e205ac753016914463c18c96884700cc21140f18a2203c2046c78301191a3e3ad8c40838700c40e1444f889e1a3a59ac52316692d361448e2e96970c14428406580fe01925a3c8451be12a9e391878494731cd46494a378e52395a0c0c72d030128d63ac8cda941f129c6c248d18e36367a0cfc62d033d23363548e8e91931b0c73a48c58a1e2eea029c72d00a520963968824918317546c648bd8ebe35aa45ac5d91d150ce6189833891630a8471a446984c211a2456c49d1d6d22a60c88ca4914b06146b4489d813638aa44cc5d11c512166000800f001a004440540518136014240cc001001a00440078d2a8fe3240c0eb89928fd30c7418c88f90e4e240a3b9c001154d1d160078db48e0b06d42ff440386de1df204cc51f0e81022e1858089874a0baa000c0011159021e00981ab196d013615387208003000402687b30002026445e808b0112315a042c1c90b7e390a000c087119a000446480850a521eac64388c10e4a3222043c085010e232215fc37f02131ec43bd40ad8b0215742d540878a5228dc51c8740810b23242948eaf11a101ae15083af05d501a614c80db061e0bba033c0db062a1fea026c099117a19d434b804c809f0a6465b8a9300263a42026c0011199012e3248a3c8003021c027804d116215940258099117a0004034806700d61dac67e87730e0a0f9c1ab8085186623241948a350e41021604c88bd00020212043c04f009a22c42b28099117a0004034806700d60bd467e877307ce0d5c042c2c503563af2027c04f010a0bd445885650ece31e446887a917610216035806900ce20f446488b10aca30943b988a906ae2d5a027c04f0e0a1d12027c8b1009e148428580ad1169013e02788c900d601a4033883d009a22c42b28001080622d45a58bbb1972226405383fd02121c8445a88b1010e0214267832f057e041c062882d1699042645a8099117a0004043808500d2019c03583e718720314083810906621d1c6f2876d989e1c82201c06b00d2019c41e804d1162159400080ad1ce237da056c04f1192226429887f0809f22c42b2876b11621c14619404d916201a4033806b009a232428f804f107a02b445482a116b62292056c06b00d2019c027807b1079013e4588565009d01ee3ac876c809b22c42b2806900ce01ac02682a9053e22a4610883c809b22c42b2804d009f0a6c45487590ed50136027889d116201a4033806b107a013444c830301621484142856510b201ec40c8df709ba2d1c0568b79080622b2026c767009603040448087010a) (q (ReplayFast.packedGroup 6 0x18ec6364f2f9e763d025d9cb8d0c4114e62e4853896a3190431042e78e461c944cb872712f21cdc5a88bb303be0b9c7978f4715de1d1465780e30a76140a7a3c7230e4a265c5d981d7120e2d4439389790c4e256c7a385090a5e140c06d88ec9e8f02243918f4b123d3cbe0448723123e1c944cb8bb303ae241c18281dd16a21c9c4bc85d30b92217c6c980e115c50b9e3918725132e2ecc0eb8b5101121c9c4bc82e70a06142439189071e621c8c7a6891e97672d440448723123e1c944cb872712f22ecc38e82a30c42189431386450d821b0c4838f3f060a038c571cae30a052ece5a887230e4a265c39389791bc63d447978f3f07421b0c7a38bb305e53cbe3918725132e2d4439389791e5e0c5447682f50d823d3c3114f518baa189436086c3001d378e07183a305e52d463918089123e1c944cb872712f210bc6f1895b1e662d4448383050c763d4c79783151ea13cce21883a307423cca7a9c7230e4a265c393897912b618ec044891f060a10bc6f181df1c2a32bc7a8cc5f11d93d3e4ad862718bd3d364838f4b860a1d027a4c42f0c493d1e15281df074239d27a2c3131de53d0e1cc834e9e5f0bbc17580e307423cbc2188c269e7b075c18986451e2d3cae0708d4a9e2f2e645a84ab38c8218660d38a1e85bf097437f40898e4a1c8c3938089156623b44bc89970c320b7c27e8a551e2e241a16fcab30e461c944cb82df1e4a241c0448f2a9e7304fc0bf4b898c762e22795c8ed1e2f0c2479542df8e46022455988ed0e4e25e430c816d1e7214b41748725132e077c706898503ae0b7c79e8f4105321c2478b861d0b922bc40538bad12d53c5e39188ed0a5a3c5c4834f398e462acc30c8f3d1e821c944cb872712f2022447682990c4a188c2e9862710be038417782f51e713d060b684a704d63cfe006801110bd3cf630c87230e4a2acc4cb872712f207742ea8f3d14aa3c9427e8f3b0c493cf639187251566265c2ea81dd0c321c9c4bc8299120e3cc44ad8f3d086213f4179816d001e098c0ca81970356263c3838a2912d53cf62ea81dd0c4a3cec666816b1e593cee253816d04d6003a798c63b12b518663918ab30c321c9c4bc8725132e3cc42188f348a0b2b8c2824f3998be256a798c7270e462acc4bc86190e4a265c14c830b07463cc25c4c52f17113cde07084cb0a0d3cd61d1877305320c2c1d08c2705dd3cce0078f229e633cbc28382ef099613240ee885e9e5f03841748f2d1767352c31246198e461c9455989970e4e25e404488ed0532186479780e11a961c840708f25120e0c24264896b10be149c40a8bb29e5f33342838eb58996132442f4619853210bc79782f3199a186475a885e9e5f0a6407084fb1a961c82795cf2b12b53cb636086c3184d3c5e3138b8895673c5c55980e315793cae31d8c5e9e531afc4fc479d8d7e1eac3ce4f2788c23aba792c299061a3352791c42f0862003401d4f2183ba175400786d31a6d3c7e008800d001e006278eced31032183c38d85069e2f3c5c55e4f1b83be38542834f198d8a2e3278bc3a515660384044829906160bac3d58f0d0f3a166c613825b07b20f7c78ac37d02fd3c4e0a380be9e1b1b1c3628e189e130a641868c029c4b12bc3b74d4b8baa174c01b4b5d996e02fc02b81b695670224393872512e2237c14c873716ba0e945a888f906122aca5aec94d0c4e0a6431a863b12de23e42e4830d1d8d2ace6a5874086e3125c219408985321c9c187837115662d7478480d701b63c2c7868e191c4a01c40ee85d50c3e189431384a3129a0224787895c9e2306ac1644f0f8a461d02712cf0901ae2acc14c830f06e22d747868e191e16036c2e9842d1c4a189405382e90f3e1c9c4ae87370e12165c4d38bad12d93c360ef83b505d538965ae85d306e23c2406b8f0b0c4a075c7124f0b8da61b546134e2596ba174c78483710c4a0ba43cf830f06e22d7478480d71ab6174c31281df156638642cb849f09320a6458080170aea0b241638af11c4a3bc2784cabd06e13c1e6d084c90a0d2d76392872712e20dc41878299074a2d12559c37101a62af21b8c371061e0a6439287230e4e25e44cb8b4500d2036c0ef81d703ba2acc01c84cb017202940208165020e38340be812a95671c8c392899703be1c9c4bc80db0e12174c21784c90a06141c4b5850902da1dcc7068d7d16ba26121b8c7250e461c9c1b88ab312f12d761fe8b5c95670c3c14c839916890dc61878299075e01ac1768b4501ae034c4b881df19aa07743a28037085a1b4c2e98f050f32356c2cb849f15660dc41b9812906aa358c1154ab3861e22c4559812900ae02f411582cd0cd617cc0db4f05875e1e7a781c29f053a217a780c4b90e5a1c62121c4850f5e090c1ee83d902860cbc02e823d02b60d42121c4850486017409e8e07069e0964153868704553bfe337866b032608a277ec63b0e7d28163578a049df70c545434ef98c8a393277bc3a90f313bd605e82c69de7075c17746f58dea1b9c1254ef186fa0dec02e4eef8aa2153c08e845900b93bb654884689dd71334267880a9dd31c94394892c9dcf1d8c3b0893c81130bd477380890e3a0a9415188190c4a10b400c4ee7876a38d2534c76514d1088e111800e9dcb1b543cc4ee386da0dac02e4dcd8c3e37343104ee18e361b4c3cf84a30c493b7e1cc82ea9dbb) (ReplayFast.packedGroup 6 0x3027c0c0251f0225d27c4c9650b7e258a7c3c4c709fd13ee7a3864909f53e167788f8386160b127bbc93b097224e227dc07509f63e0c7a385cf002e004c1c586270c7a2c54207805900b6049c2a9857d0b22129c66789a71e0e3dda7c1c4fb00ea005c0098f7b024e01642074f81804a1cc44c94f7f8aca25827bec77f07821de27bdc5970aa53dde7bb86129ef32e2c7ad8f739ee63dd27bbcf710f113dce6538f729eeb26244b7898712a210845ac4f738bca2ce448c81a112013d6e6b889a2999f3d6c66789789ee31d4c3ad899a878b0f141e186fe9edb266446689928caf268432b8f6e811f023c4cc4f6393121aa44c344fb802e13ec7acc649082513ee00b86271e8e173c31e840f08ea22d47b984fb0afa164458a89a7054e0e2c1cc8cd30e4212dc3098f6d1ee2267c4ac87b712ed184e39c89a089f73d1c7b98017081e11d445a80590c7a17d42e782a70026189c7ac85530c260d2419e86a7032a3dac0df84fb199e3d8c7b644fb934213ec4b54f738b2e1b147ac86129ee33d7c3c44f6f804a1ce27b6c99312c6326c4b84f6b85962b7405f4b8b931a26544828b8b12393da64d1858312ed3d9e2c1896e9ecb160c4b84f63970e182c4aa842112e5333e3958cce994f329c4c485bf130d3d864b5850b12f13d767ae89789ebf1d4c3aa899c9ebb13444b54f5b8e62333a7acc5cf054e33b27abc98d123a24145a5c02516953d4e2c189749e9f09f412546578cae26827a5c5d500993d1e00b84129e7f3cfc285851711b93cfe4ae852111bd3c8679087350e6625c2790c9270e6224b2309c5f50b9e0a9c00b840f08ea11ec2a984a9069210dc30981949e3b0094498873512e93c2e23d840e9e0f017422c8d869c570a6c33686891a3e3a1c7154ef582d2058c1aa4ee980b2016c1c444fb923e28dc49a81dd039e265c483863109f5196e266865a9d6b06c418f82cc9d3f00941838e9e82af05cc2d6815701ed30ce0128c329c93003c79f4e3587420f7a70cc2830c8a08326d0c9e3070215cc438839902460f641ee831502fd352602e8ef11de93346364879e975b1c8414e829f00752e6e38e82c896a317240e88b509653172430e86250c820782559c5c91565296e14f829d1e9927e60d682cc8e53035428347238b92190430f40258e461ca4012893519a23ba435f87ab155e1e6477b83a71c9d208613381e085cf16742cd8744804b0b9c01287e98d7e20da3c8c6bf11191e3e0b382a106aa348411d822a85d30ba42ce859b1c921e4c3c7872716f21c7440c47278b3a166c39381df0f221c741518f4d0c491e460ef82f30e8213f44604727854a00340ef8e7485d31c9c1748a5a8e4f004c79b8727076a0edc79147279e6e0a943cf861b1ce90ba6174879f1c6a3d1c6668f4d0a0e3c1c38f803905e50ba61da83b70f223c84791872700e2174c7aa82e90c491c9e70c8f1c8e4b0a8c03645e993ae1df41c18a788a0b036c18a82f089f70c1404c40898d8e27e2012c7250112245c01288ff060a31b44a940258e4a009427d896283a7074c17944fb85ce009427d872712b913ee0eb850509f617a42ea8f21076a1b54666862509fa38d22f4c1d70a0a0e943a0450583ae1c7415282a31e9a189436a82a3054a1c740eb86251e8e3c1c435402585ce022439287270e6e0094488891703ae17a43f485d50a0a1d023f4c2e701120094392891703ae3d3a2f4c089004a1c9c4888725122e0a941518811085e3d2a012c2e701121c9c01282f5060e1fa40eb882111be0e940158b2b1ea61c7478585e89043075c03583a516562d5c1518f4b085e35223f4c025060e0bd417380890e4a1c9c4b888e5074a036c77d8b571d9a0ce41518d491e0e36843d58b28804b0b9c3928727004a25c43f480db11ca149c5d68821132a02c4293870917352eb605887090b262eb44be4821987a0b9a3f4c7270e4a00944b882e7104200543f48eb5086a3d5c2cd89ff13293ad679b859d1d693d5e392802505ce1c9c4b888210aca005421a859b094a3c14612894090431c94012872712e20b9c39b8821076e16747ab880b099214047ac8ecd0a753d66393872512e20b9c2ce83b7054225042218a0713293d5e15181cf09f5208601287270e4a25c417387370e12208440584c91eaa0ed40e982f10632239429d85010b2637dc2ad897c9eab00442158f069043073c01547e9854a0ed40e98e748a0b0edc1da8f211e463ad438e8820804b075c1738f55004a0edc17980dd1a963d3a012c5050e4e25347aa81d703d20b9c01282f305d63c2c3f480e7002a1914311843309461e7a012c7270a46075c17383b51e3e1b4c7ab85c9004a25ba7abc523102a187a7aac1d705ce1c747a74f53876e3d4606b82f09e9f1afc2f44f4188c219aa282c5051e820a947a58f4d885e00ea7a5c64513813d1e0718f0a9e83075c173873709f61d041da8f231d6a208432286209d6b3cdc2cd800c9043174c38d81d71a9635ec17783190a751d0627d82f31cea3c2c6a58f49006d14160eb82e70546175427d8f21076a3b3436a861f0c4e1d04293852311b513ee1db882085cf1c94391872712f2265c173871f1d6a077427d82f31e661c8c39289970e4e25e41738eb503ba1c7c27d82ef05ea0bcc38d86210c4a189c797850489f71c8c39289970e4e25e407182e71d6a077427d8f5098db)))) (q (q (ReplayFast.packedGroup 6 0x5b429f8c77200b3a842d3500382da16443b9801104d618923c9cfed19da05b43c9859700223f1416f500187722c4c52b83c904c6092a7ffc969097225da7bec06f1ef933b60508fed002a13346764ffd927225ac046890e9ff7259c4ba89570a1a259c5e389749f6b02c426e4f6d9f923db47fd80bf061e0b145aa8fb49ff70b2417a8ff99f921cea7fbc14702920b2a7f9c949184a247a750c0751d413fc618682c8942b3f246c08c97128625044a289490d5228527f6cb2701413e1614c8f849fbf129c00842df84d60b7a7d7c1d70c493a8603b83b89adf0044007800d1add33b61f5812695d314544bb4a959316266459c899e8b8f01d40b28ae90aad152605084fb8902105a1bcc7af0f8d0d161408fce85cb33b41728502824f049c2ab433d92d225dc632899e824f04f40b281268143028419e8faf0bda0d142e3837706f20cec02e84750ce10d16750816d067a02847d785ed1f3a0d1427d838b1fde3f7c2538f2f00222e843a9864915290d167d785ed067a028475087951fbe19b42a4834514893a8619e80a11fde3a827f2ce8705953ebe19e80a109f610547c88ea31d423ebc7ef84a70022104a7efc66b0cde1c6c1a485549f5f09ac4d9806e9d43153c2a9871b069219c254ac00d04de009454a433d81420cf42f68f9d09f63a840b68a0f0022351a6bdc4c71af53df6006826f004a164c6754ea181420cf42f684fb0cb6351a6d1c16500da133c2a84d479fde368c207433d89f6028420a8f91067a351c7e8854f141e129c750805b1d55351e20a8d4700221554208871b1b47016c757433d84d6368c75540a181420cf47bdc36f0efd2a5654a885e867b3dec32484fb1ef617d40508faf1fca17b41c586271efa3e5c1cc8f471fbe15f47c78fdd1fda1334206855506920cf408e805d0502092a7f6c78910bd3f7e7a38fdf13ea3f4c2668feb90c621ac63280189fbf3e5c2638fd30afa16443c48e489fa727d47ee854e9f5f01dc131825d1f7a2ba4751855500de0cf408e840d1fd53e3e006849f1d47133c7514f7d87620ebc7be85931956269c78e87389efb0ebc1d88fe513ea3f7c7ee8f1d1fa600441378f1f18ca21aa050cf7d014132867a389a11fb21cea050cf7b0c92028244ec50709fe14c444e40a199423fb47bd84fb071602847d7857d1b02192c31e8f8e9f5f32847f28fed077201dc57484fb1f7a09ac7bd85f51f5e3fc47e283c49fe30b347c6855481433f941dc8fbd0bda02827a3c0251e8e26827f6cf7b0c9232847f28f7b0bea13ec1c586271fda3fc47e18ff31fee33ac7b64ff79f86189c3208ff599d614464a289a10a22240a7f9c2991e6a0c2c16284a709320ef41e086fe9fe30e8431384c70b2235ec006826f0a123dba7f6cca11fca3dec2fa84fb1fe21c7c26684c7099e3fb47e1886310d600e401b881105de1a5418a880e9fe33dec2f684fb01413fbe23a83eb081d3fb67c2830b08ea0b247c6855299433dec27d83a7074a3f942f68ca11fd92c7e4938b1f11f132866c084b7099a131c2678fd11cfa3c7c42d87fd10d61cd41478fef0c7e328442c4fef9e3e189c632826e9fdb3f941fe80a10b2e164c008800d17423c7c268886a9fd7092c02e4fe9804a1cea7f3c4cd099e1ce44314fe580ea2ba47c84fe393461cac4ca4fe19f921ce27efc4c701431c842a8854f01423f72721c1c91c853f7657483eb00e10b2614c82c898c7318c4854e299c52245a55dc98b1332255c4ba8abb13253f6e51c88ea9fb324d417d891e8e7b009439e4fd78f66290a6bdc591002200346bd4fd587d210ca7e2c47b0969377e39c8ddf12ce255c5e989749f6735ec6b24f7b9ef6105420984cd07de15541a387209adf216c40386771add3ec639d8f6c9f5725ac60489a09ef710547c88fb109f63f147bd8fab1faa351c7e8854f094e3eca7e3c29916013ece3d88fcf077a1e027d5c4151f223f4c6a38fc70aa53dee20a8f911f56189c7bd8fb31fab10542aa8553099a131c2678d649ef710547e983fd1a8e3dea7e9c5970a9e3f4626684cf00e13dee7bd85550aa60044006877317421c6c3ca885b100e189459c4d47802200346a384109f9f1ec437f4fcd9b961dfa7e5cfcb0ebe1d6c4a14fcb92921d8c4ce4fc3804a3f0c4d04fc9804a264c39589a09f8f1e4c3bc4fc580e6105427d8fbd1f6615527c6c0971f193f0e39689749f830fbc3904fbf92de27cc4714d819b02251c3b1899a9f7b1334267806e9f77256c4cb887912f13ee6385872b12c623fc4c38917167a23927dbc98f12d6256c4d189971aea0fda7dac96918ca25da7d9c413082e00546a34fb188f6105a7d7c25d04d63bc41e08fad88f61bfa7d5c3e908253e567ca89350e66265a7d4c78913413e3e7c78f989f4f13cc2194f8f8f123d1e012872f126113ee27d80171f1e3d1c2e785f51f4e003c091816d0aa62ba422c840e9f4f0a9c1338fa5844206527d1c3b10766003a7d0c987119a26227cbcf5f1f2d3e3e27d8f8e9f3f35843af89469f3b09ac131866c9f371e247ccc9071342247c1828907132e2b244d04f979ee2268a7cac72b0e5e24b27c9c51f12d53db67b689a09f1f005c209840f0b9e17d402c84751f1e3e460b681650aa53e3e009800f0ee6049c13185550e3e06527c6c139024d30362e78c0c89f7005c27d8451081d3e2e086810f027e) (q (ReplayFast.packedGroup 6 0x11ec17089cd0d861bfc12d8624939b005c00881e1204909d61f788a904ea11d412548a98022152c11b834d05420b0481245ed9f9206541f584cd0aaa04bc1f78411082a3e5c2be83fd0c4e19447ad85ed00223f1413c8fda8bdb3f24576454b8932129c37f4475842e09947d6805c882b047426686270bea18f42068fc900ba2bb4008821704ea092c1a08fe4882313340978c83202e004215dc7a7196906567ac8194845f27343384195814240bc15d822f0a9610543138195082211d47e9454b916a15342094359854e33da0cad0410ca2192c2fa85ed045e0aec820854b205e1054050862711520d64153822719fe06521accc8306b23f24504854d15ae0d3a504cea3025e3b6c4318ded10210d6635c85990b260d648078f811fd522a62f6822f057641042a5902f082a028431388a91f9228242a68413148a2b5e15482a1201528262aa83430ce122a62a585ed190640bc35c859906b219b4807806f11522912209c2a71fcd0d662cc82a9024a0d647c7422f8a96153c23a841108260aec817854b1dde087c050836b069a2b5c1178a08882740bc15d854b1dde087c2f6866d0bea104c504c6e30495104e15d902f0a96282452242bb8576104a2a4c6c70f5615227e9cea310c6204401290450e750aee2a5902f0bda013415d4aed8afa16446ef42bba05e152c7e982bb1d46218c01280a1082a20445769045806e00e417a82fb05e2219a821c12306a9410631e8412a05b0aa43905029804a37b2812c4a3094e18920edc1db001d402e6f988628a97104c324854b08253e6e7cd89048a97152c26385328a9718f426389a71f02189c8148fef0e3e152a7f3c22706a93f7620589329f4b1ce459d4415964e10542094f6d8aca25927b5c025181133b62638c428af33e9400744158bea40bc05084151d46103c02c8578941b3f24816454b81423db47c089a70a9515e614d83691ed5152e80585ed205e3a8c05087210c4e3f9c5f885970a9628348124415853611d420a8e870bea0d3460b8ced024a15e410f821b1fb940fe0ef82eaa07b40647484fa192560e347d04b4186ba2d02164c29906220b24390818915e140d66128916a05f104c111c6490445374e6e9894d0a3a2572194c32912c5407e80f8976865315944ca42cb85960b1419480be9efb35843b74223964e088a7b6cf6d19de129421a4c6581ae309a5bec8f918ca23da111cb15206a104c325863d04463df4313902f207640e481d8fef098e3f246c08b7d202631044808793125d40ee4d08997120e1e4c49a5039933240de4818993081624c281acf7d082640bc05085f50c7a192c7e48627206a325c4a288f31bda242a81ac30b05322d140275033981225aa818c9a1120e37b448f4f5392b625e428c8f52a05f3df4209863d1f92189c816c9a72053377c39c8c3e9bbf269c6ef500d8e8a309c178409b813600da7a9cfc90c25351e4a38565127130fe7a989a096332c644b54223882618f47be85ed0142189c7f78d470cd619c40c586bb04460644806812f098e3f2461f500da01a40a41794c8388be320a139c273049540ae01b8039001540a60b58552985b117c6164fe1934e3f82813c299061a0b1261fc9a70c263e7c6ca8c3e98f704ec63d50238e3e0bcc3a2902300713df68058f7ca03b24ec80f8c24a01716648054d29827634a27bec0a11efa4072812c73904dd3df62678f7d17e1408e38f81d905e53df631385971efa003c36387ab0f3140864b1895d1d76252a7fdc9670aca3fea80ed01d0825407e2b2895c9efb165c7be501d8bda3fbc207855500b231ec390501b851e24c2460c819118234aa80cc095006d30fe4a28f53187e24c280bc66b04ca19c280ac2fb060e235a809c941117a24b2090c12100d91c961528724a023189c39c500f8bb2088c3365009822e0484804805ca01b058c09082f3031601b2805c0a117e1402610e806c997f25dc4ca8be112b131ce65f8c72a00f0bb4175803703b2309a7fac38d12493fb60b38f8c9fb72bac37f4f9d928e0e344994b3b9316266459d899e9f37068448e454984f61bfa050c0a10c9215222e3c323058d08be14d8fda81432c542a4863d014212041178fed07d60fa42668f9d0b8e3fd47e48f970c9617d41c5857b023a051c2ab8ced0afa3e6a7fac4cd07623fd400884991fbf155c09e857a9f3b0fbc1f584cd0ce23e744d983490aae05b47ef50058a52248a801c92b05f62452800c4a900213fd61d883b30022165c36284a88823192c20845c782da171a7f2c5ed0e413f6e15381b89f533f6c4994cfb8b2e1b3c67d4f6d8b263e1a676c29b1fc908be05085490bda08bc7ce8fed002e049c507816d00212b263d48aa0942b2514612891a824f1334093479385fe2b22093c01508c2049a117c5490c9208ba1e4c7af16250b9664b8948845f1e4c2a48fed002e33b40b680a10bea12047fa82e5142a278c2d38077045e2c4c52b83c9049528567e580150716189c3258fa91eda28527d4c16d20093db62ac82991fee3db2172c7931fea3f247e585491fda0fa4676816d014214fc2be85f50bda12041c586272006278c80082e50a121ce47d450038f263fd42a4838b2006192c50a5003814215247f6848119da15ec0a4814702da1644008826b1f8a17d41e282cc9feb1e4c2a48fed07d2028467685ed0c4e19048018fc31fea) (ReplayFast.packedGroup 6 0x17ce7e48d3f0e7236141828d968bd70dac11e834c835306a42f985eb0c4e1a14325869915961b9c3758d210e7528361508f428e773b8c08e8fc90e763a244e182f507163ec239dc11d1ae61cec7608a0c9ae715442638a0c8e773f240a183e105ea3e6439d90389a4315f47cb8fc90c4e35cc0ca4d0188422f8430484b918212b5e2b2894a9153165c4fe434780220d1c22d85568dc3189c30bc02511511536267872083532c540d4453f8552185a29bc5590ed5121e26685510a9e047422a805c86ef04944fa834f0aae052423b857a83530ddc2e58bfd1b96192c05081a90a6e09bc091816d082614fc14d8c171c76121a29fc16d0bfe13ee44a84fb036914de0d483770b96192c05086270a9a0a6c2ff81b3035614dc690848786e63a1c78384590dc2121c29f87208a6f172c5fe8dcb1f92004400688051db6172c76085371c9d17d61908d488a9b172c5fe8dcb1f9234044e886710a9a17d40b6841315ae0d522fac00f001a20f46f6880483530ddc2e58bfd1b96192c05085f504de06a414d85ff03563bf20d4c5cb1b962ff413785ff024622544e881a9036a0e7420941a9848a06a41a982a910c509be006826e8beb0ddc2e580a10c4e37cc2ff81ab0536172c5fe8dcb1f9217d477e8edb9db61ce277eca45099a133c03645f5898e17d44198d949ddf148c77e4df386ee3f243138df31fc13b6e0078011001a3c7c28c88129d030a847404df38b96192c05090110a1234042638dcb13a210d427f4bfd8d7a2ff26efc8ad0a0d212e0088c271095372e22f86bb0cd50dde1bb8195832a26820bbc39b02ed0dde3138fc91f2e0ddc2be8d739152264c620899899ef1acc3e745f59d8217342e785f519d73cdc54447eb8f9e1fac13843778c4e28347e486271f56192c3138c511326240c4cc840b12620e644cc899306ee2e1c20c81bf1f0e141429d4c518c4e3f244544c2d88b600425d5c05b18a120ce28f8832951311ec28346f5982e0d4c131822a8de70bdc5d545f5915a2a2401d44fb848a0d4223dc5cd0b9e00da1bbc99316b22662111c32315e104de26680110246155a050c0a109f604da050cb1506ee088c1f584cd014204dc2408fde888f23e44b88973124e07245f143778bea028409b84811fde103c26683e90aae04f4091805d185a0ddc22386f30dbe11ec37a4c2d826e12047f780a1081e13347ef4c1191ee07244924b0f8b7e18224d9c52912a911ee10b9000847708ec33844159dc60d421f7c95513222f4c4b2433d8f5e2c3a050c0a1026e120416ec649082d028658a80a0832b3f243139032814304dc2408417082a0cf40ca8b7b026e12042bd81490286015c1f780170a8614fc05086270c9618f423d822d05b911ee2c98c171d8211ec4cc9037134111ee7e48df2882b04dc24081950afa11ec2cb8599082911ee20b86270c7a11ea309cd9705fe401219ec19507de005c09b85410902189c4d989d1185a405c3538b7b00220cf47578057047615ec6b1877a867b269c2cc8fc30afa087c4f18613190e0cf20cacb27026f065426683eb026e153a604c94712ee24cc4b4828f1e012f265b7891c95db329c5764b7b8b2216540084b6f92d224144c68b3d11d52cee2b2892495db17847ba4743869a09641ec417784f60f7209bc19507d61d0c09b8649099a005420b805902ed2aee4a38fe3192d1d0e09b8b6f026e190c3278649032a0fbc1f584cd01420ff42aa812f08222aec576872105360d045c587470e86189c7db8f730a62056c1ed4aed826e190c324819507d60fbc20884cd025e2aec3278017082e016c0db83e9002a0ff431387b31a063de460885029577165c15d8010952b2584780896e826f06541f584cd026e153a504c28306260f5a13acb7b133d04de0ca83eb099a005413a81370aaa04bc7e649cd85fe2492454c739181220ce294894a88f73f246ef446b924a11ac46e4137826e065426683eb0b2609d400a85551ae6016420b83fd0c4e18f44d38f810e723fec4cf413787fa02840ca8275099a0fac09783ef0822155400a8dcb1ae604dc23d88330c4e2cec17a8fe88a930f7413d801088f7005c00a83eb099a15546b98057045a04dc0978dcb0c4e18f47e48aed00220b76325863d04f60f741eb86df04da079416e8fe484eb09d40ca83ef07d613342aa847b0efd11d648781a111ed09d60ca84cd07d609d40978597082b00447e2854884e70dac10b827284eb06541f583ef08221334097855504ea10541f584cd0aaa0d047e04415882a191431e86df023a0fbc1f480170142189c23a829b069a22a402d822b04c21892454c3ef099a0ff402e821700220b842c88f47134e3e9223ac3ef099a0b8423a891b133e26644c589030bdb06845e444759e8e37ca20ac11d082a0d042f683690c4e0ff41f784750ca117b62668fe4882b10541fe8627152a105431386511f9230243e8447588ea3f243e885a71d8217b44cf899912ae264c764898a8bdb1cec2f682fb125e24cc59c892a8bdb245448e8b39123111d67e486270b22195c6758aba882b3f2431385f5081a2bb402e8011042e1bd213ac19507d60fbc20884cd0aaa047409780a10bda191413a829b06d20fbc1a6841504b211d220ac017115208aa13ac5ed032a13341f5812f0aaa04741f784150c8a028413a847b86821c8213ac01703720fbc1f4827500ba))) (q (ReplayFast.packedGroup 6 0xa245b7468f832a192453d864f0c4e3a6c67b884110fe263c45d8989127e3a9433c8ea50cf61cac676868e99ef189c0ca864f14f63a6c67b8cdb12a933de31381950c92193c53d8aed1d36329c2038d710e56137c67b89431202325c55083230a6236cc730892f1ff7316c0274e61871a39826b8c1950c9229ec3138d709d3724e44b288f712d63f843958c970646102c5c38925037e3a6a576cfeb15da25544a88ad719092bb66e98aed131e25bc7b38bd295db101c7ae8aed12e63fe62c1887895db19dc5764feb92ba25ac7f08c7c888f3e547f584469feb3fd449c4ff189fe22b46264feb92f21aa44b94fe79c52247a7f2c9550d52256a7f1cf63131d3f864b286a912d529ee0ca87a70f2e1b1c3cd88a90c92189c1d48fad14f6003c00680111026201c42d8ec910d529ee6538991132a261c4b18a7b12a53f7e17b891a989b153c6268556849706bc1254fdb874e0ea41374fd39f022edc4ba4fcd83623fc27e0c13b00b900763d2801c9a4f1b3c6934ebd894a3af2548c45f15213d0e7a1879a9f63057c0b4810e93db11644f64fad874e0ea45d04fab876601b469fc4cf1a7d3e962e58dca9f4726a47b74f8f88ee155a73cc93918222a6c492446b92c630442354bf1804a4042370c9e30d3e39e20cac6e1032a1eac7c78bf119563e6636387989f1f1b840ca83a9074e09bc3d588a89f0f347c6e54f79936a24c27bbc8bf165622aa7bac00f0022201a7b9cf5b12a13db67b6899a9eb7261c4b08bd312dd3d664a0893b126e3ddc5f04f53876a1e627a1c6c7076e2e827a0c16902ca377c2ab4f3786560f7a208c5d708c2104254ec4cd15393c9e1d98fa3002200344354f0981aa00da781c90b060e23623bac9e30eea09f41ec4efd84c2062c0f34eeb824a01c274dc29905d60e2c74d87869dbb04fc0a082c6866b1bfc19a866e9d831ec43c083e102fa2afa71fc96b178e25e26dec30711d935ce3448dae83531df4373877e832b06a40ca4d4f854e0d4a690c16d1b7931ae131834e98cf1a7c1c0878098b7065c5144c599dc60e6c1ee49e793ce40b2628c9530d1e25520d4cb15035131061898b6116ae40aa39cc583129906a67e48c5b03521ce46b9899e936731044aa47398352316c3138fc918d6189c7e48f970f0a1aa44d9873896c30a8c5b04b2b810601f445984210891218e71f8d1e8ca3269c5a28d4e8bc33b8c2f041a998b606a43288fc918a2264c4c5899f12ce1d4c595891b0f0a1e24353886308862512431c38b12ce255c28e83f717a619d44ba837710c52cae4cf875312ce255c62c894518ce2f4c3c488bd12ea0e2c4988d21053208045958f0901c6073c01c83f70e8a175c33a8dca98b3267c3a989570f0a1e24353838b18b21a2428e886317a60ddc4ba47ff86be1ffa62dc1a90c4e31444ab8c5b1d82259a76dc29905d53b064cc898b133e33de2038b388ad315a433e8c7898b7314462d894512ce267c4ab81a91316264c463888b109a3f2431385b708120fdc33f8cec98b731444b3899f0352262c4c988c7111621347e4862718b6246c2db85870b1210243a98e3306ca1f0c3e782538d66181c129878698b731444b389570352262c4c98bc118a2255c0d4898b12ce267c4c985b71f92189c20483f70cfe316a676c7530b0e162451a87ff0f8633dc3c34c5b8afa367461f85870b12131c62d845919da155a1afc67f06be341a6f9c5d91b9637cc0074adf832e2b7a73ec0170bae3c9a6f9c6bd201d37b62eb8461152136be22c88b49b4311640a3805c98d731ac4a94d9d8bae11846e58bfd026d365e08e85569b2b278c1408da09ae7264c4cc86a9190d218e6a488630bae3d021bbc4c7024a0aa41bb87d706aa1654112800c9a9317641538d9c9a7f0aa41bb4d218f1222f41c5893106162d5a678c3ad075609ba676c8b5024a218a62dc99f0ea631644e788c71116213435386b3136e274c096805d0af608744fa88628ca306a43284c5985363a1c2f04aff801a0cda3ffca351b5d12c63ff84b08bc30d3c1a6811d0bc12a762eb8a9c8c13071c35986068bc3087c02e44e1806600c4304436586ca3162213c23915fd1026204867d0bc10f9624884e107ca109a614c0c505dd301e79a82ec96fb2504354894283532c540d4473b81a600da2f9c0bd059917be48682fb1245153648782fb124906a60d485f10bde172c34285f30e7617fc0d981ab1d5e1184781854d10bd1cee4d1864b13421a142f88907123e25241ae82890b9617fc1828cf08be717bc34285cb035217c42f985ff036606ac75784610e76316c431473b8be217cc2f786850b9617fc0d981a90356192c7e486270e7633b45be81ab0b9606cc3428eaf08b2118414c8ff905ea0c2460384cf0b96310a603cd49101d1cee75784611f92189c39d8c071a4230a44028c5b899e316a614c38d05fe30a2690ceeb18b6202a603ce7d18b6219a39dcd211a7d17ce0d4864b1f9214440d4864b0c4e17ca054c0a90385184e182830911a917be39d864b1f92189c30989a120763d4c32586271dba17ba309c73b0c963f2431386131ae6264c4cc89570d52301c18585ee9ae7192c3138d3f0e720bd44d485ef8532131c62185cd0b9e17bc81e8b9a8c2740e46ca86131a7d348647982ff124117c62f880a08e77189c0d4864b0e75301e60389748e773f248188fc90a22) (q (ReplayFast.packedGroup 6 0x413e43c895aa09b0034008800f1025412e007886a9eb324ec49c850b1eb13f1e3af8f00903f1eb440f42ab802a005c1554fa78df620343804bb78eb20a245db4eef866e259c77789449eb705ec1ef4eef88862c544cf47c58d5e1f12765c0131d9535ee2ca8d7a8e4f0ed4393477782da1dda121c2431a113a7e1be8e9e8c131cac3044e99804a3bba57dc02515f539d61528e7486e70dcc74c4e7b8e6a2eda067c7f7019d302673d8c08867b1ebc19e4ae583622b92765c2a51eb536ce1858db28fd702043f5474387361d0a37ac29b0de91c9e36a87268f1f0094046477780e61e3a121c77704853b1602d8eca96f3166c5bc4e9f80ae3b1271cc29b1c71182631686089b4705b46d14579854e15e2559c017156514be2978e9e9c831ccc7204b35804a2cd2706c1df1c192d0e0128b4299d71c6c6754a898e362a221a2c69f0689049e093865a8d2b009434a4bb58baa2ed26c7c5cf1b1d2e9e2898ba69d330a6474c4851804a21426a6c3cb1a9938560ef8e149b5300946d44d898bb236227cfc0250e7d319e3d88c669e5f0c2c7e34f1189463e9a63dc29d1e21117603b845c86830d0463d4e7b8f063e7a3cac7951e5d39c614d8e709abf13e46af4e0187d63802355c2491cf5073635581cd17c5407e34b87789f4b1a147d24e058bf2407c2fd45db87f2176a5bec0fb1d2128ee2e68b268eeb1dd44c742418482282a19bcb15066d282e381849b09690cde51d8317066e38147a0832d0646107c172d02f1f2a3a6c1728c97128624dc5be892111e616fc3198a0a9e831ea43cb879b11521b1c7a05049971a083221ac43514993a160d58e849c0b107c51e8e04a08f12042fc4e05866e134c7028337083e411c4d18f9f205e26544cd85bf1811411e3d9879b11523eb2820d04112d540ee3a59037865e14d2702c337083e40dc817903b1c0941066a08924a077107c81b903b127625243338942a07b160c5b9503b883e0cdc81b8f2120751b5e13586d6a07734ec64b5039865e1d2a81bc7b30f362c143a588a907520cbc0088de91e3e003c0068e2705b62f54435502fa05e2242819ce85041e082c13c81e69123172c34285f90bf63fbc448503186621d42757c5cb0d0a17e42fd8fef036606ac757502f8b961a142fc85fb1fde06bc0d38eaea05b06ac50f501f9fde404680b88a50ce1403e3ac87189eeb245c472895311fe2f261818008964b25844878b2511ed0cde5e4841f0f4e28443cd88a90d8e1d2c17a8323065a3eb41d48de9001a0044756800f066e2c944034f41898e3d044254e3f8aca37da5e4c41f0f663dd451d832d062e0cbc7ca8e9b18e61d247fe85091792159471f4a3b883e28ea805c097027202fa803c2850e2e27ec16350059ed221e44ac50019266241473088ea9ff7382c4c746058c0a25227fcc93512463fe44934ff1890a11f43814fdd993a041a7bac41f14793d9e31988fc97cb2f943a64f5b81c23a4271fce7d1c7d1dd648f8907167a23b219ec9e30ae615c418d833d14ae09f43ba83e1074605fa74dcc971281107e58a841e9cfb325c680893911e624dc46c8407167a1c5c26a4e3f927e2454046898e9c17256c58c8bce9c0b25044cb892d1a8225c26e5c7ad1532278c5634d71932a25041948c2497970e2c5e54d5d85ee0c0c46b4d0192162be448f4a39871628e267bc07b123d316e3c588f6983b131c2a8854f115a22725f5c26703cd168e2e785a2810f0a740434b6fa0322bc2374c00d1ee91a3e3d48b02883f107c0ca86490d1e2a5c4cb89410c9e1ba45b78d71192e14c47dc4b6f928206543278ccf192d2d063af87188dd3107c4ca868f032a193c3248c1d12c606544a9851d0c92261c2038d5d12e1107e0ca86490d1e2a5c20f898f12b625ac20389a31292193c48385650dd2247c144835d167a2fac65c88ed05ee25e470589348dd306543478a97083e25ac4d1856512b61474324898f080e193c60e8e3e883f107c0ca8649131a16dc4a3868f152e1cac3278c97032a19243478a971f3e193c3d98c1d0dd2302256fc289168128d62038a2915be136241ccc5b05891ce60c18038883f06543d98b6f0e5606543478a970c9e33dc3028c97032a2dbc67b86050d1e1ba420f4605927624e47fc8936883f107c39c88bd1245107e32785b71ba6189c302901f083d181639585831a01107e51a835f18f219f420f8023107232e441a441f8e56200c20f88f11a8223e220fc72b0b6e138430486050842107c45989d48dd30c8c327864914860a6453d85350e36133c2668caf086e36cc22f86bb1b961ba42544db385323cd48034d71898e3fc42804a7b862229ea67bc1950c921a3c54b872b0c9e189c60e8c971272318c49b8c4d8b6e28a260ec4c70646359c53d8c1d115a155c2a7813d1756347c0db8e7d1d5e00ec04b8b9a983b131c6b38c1d0a0e227454e8c4d0aa2406422c8bab0af605246ac46058e561384720860511461ac44ea4b6f832a19243478a970e56193c4a88961127e147464b8b6f1ece3d6a5b7c19509be131c47e893f0e560c8c7028a7b12560e340e482fd153529ee6b3829905921c8474885d720311a3e0ca87b3032a192434789871322258c66d89948d1f29ec0ca8649194e193c313868f128e266c4b489590a3a2dbc7b48ced97a625da5b7c90513463f744c6895912d20c5c3e38ffb123a) (ReplayFast.packedGroup 6 0x336c4b943c984aa25e458a89770ea625c4194896f199e21dc6d7892719ce23e40d0862d033e0bdc0e481ed0c0e182468986b10fd50ca6025825512e2134c7938d3b11f20ca4319894c8653111c4b842558e6e0b6c1e482550536340c1b48329073e38ac213834c86530954191873705b60a6c1b482c7014e2c542ed89630652142c5dd45db84aa1cdc16d829b06d2340c58a83c90bb61f444b4896b084e1d4c56c834c8bb7095439b82db0792142c191829b06d20b1c0538b15173a26344ac85b70c5620e212ac7b30e6e0b6c12a839f16824144454879b17fe21642be8f5884ab0f2458a82550bb6095458a83c90e6e0b6c33386b50fa225844b288f712d630443168b868d6b31447bc86b51aea0fdc4ad46b58b063002333c25507921cdc16d8399062e33b40df86670fa225844b2896b16162e1a333c73705b60a841cc831705da031458a82550a1612e4722842112aa2564333895a84ab333c58a86531b5e382c44188bf12c6245c4cb8995065224b42858753050e20b41588c7d1a262a3c16882550d69382e6d783c90e6e0b6c70587d112c223dc49285b71c86252a705cdaf07922c542858c510aca3de460085831c15300643c8ff9121a256c3a98c009ef3142c4c785831ee536be39b82db05420e642f086891b5e0c5c1768ced0f663a4c5218ac903c601bc06985349eb718b43b44c95873e1ea4121c2430805314680289948793012c1e44bc398222e1a52cc45f1fa215521e4c73705b619243d983c9073e2d048288d4511521e6c5ff832f0afa32546c18e2687930f247938d3b17863e5c2698a5918a2211444188bf122e265c4c8892d18fa332c3e24c5189a629647ad84d31e4212e46288583133a241c042895a98a33aec628895a9eb7134c49786671269296625c8f971e42265448e899b12660a1c52c4f278c92172c7d2868511221ecc32482831bc21c0a751c2bb0f4e22a45ff8f1e80ab1c6426a8293052201525e1c96312d63f845e14e2b8f4e2db22edc987132e26444ca83290cee31e21a1c22b06863ef42aa85db0e4135ce14d85d9044e3a8c71586bb001e048c1a98d731d0d3a8e35e82251c553a2621381b7048a14fa740c0570366288271dcea310bd388e14d8e871d120b1c0d980bd00b9372e2ff80a10bf532563a28011184e393c7408c949ae338ec1154ced85420baa604c64904292ffe2cc8bcb87661e6a5e1cc7d12d12d0615d87a711522d0482585990f3505d60ba85ac97730a845e14bb78766048c20980730b323eac5bbc461026d2d061d88f268dc31eb4370840296730a841768bff05e52bb63c4878507161a9c6a44ac98bae2dda540c45f1b2e3e1a3accb7313111c1e3ac875f13450b6e16d870712ea30fc4b38d7113251c1e16d86d18f561b444548cab1fb63e62368c7ab0f3622a47ed4605836240ca1f7cf79128908562e5821485b70b6c19b857d0c0a1c343838aed07de258c4b88fc7132e20b48098bcb0f110fbe16d860515da0fbc2db85b5066e1ecc54086d109a60a647498a43194e14d474f8caf1f0e169a540c04b127d1b4616d860515da0fbc2db870d009625bc4958a81131d0fbe2df83370b2e16643d48bb715920cdc2cb85990f521b44284857d10f20fbc5d7904c95db181438383371f12242a302c3370afa181448b8fc7132e404c14c8dcb132a258c3d984d31d26291c52189870c4e254c29a84071d3e32bc59c85a7201e2642302ce23177218143d98bb91b960cdc2be8f5b1efa169c5a084d3148e290c74986270a1214d474f900f15da33b44ac4b41866e2ee42be8c09168225e2604cdcb177230247ad875909722ee466789b51ff13df67ad87b31772372c191833702da05ac0b08a7d07b60d5c7be8c099812268a7bec5651ef93d6e3d98bb9199e372c19b896912d61d6480685a71eb6134c5218e930a6a3fac74f900f94f61c6c7c34f5b92d21d644b58ccf066e15f47ad500d8afa05b40b58a7d1eb73fd43c44bb9866e16642cb8b1520823d6c806905117423c8478f8e4f0eb22ee2711c3371222388c4874c89850a32246394f89a01e325c3278f88a01f165c2cc905110793abe3248eae9c4712e42be850b1c4540368298c270e8a28ca777c759177d0b6e16d896712ea3bbc4c9857d1ae321e44ab4b41917a249a16dceef168240346b882ad0b6e16fc16d893f1286192481742db8e0e0b6c2db857d055a403c3248f89192d403e6e98f729f131ecc19682831a1e169c0b68cf485b716fc2cb85990f523e2416d900d87923a3c6534f8992862ebc75646d192e62ebc78f42db8f5216fc16d83a70f321b444cd8f6d18490b6e0068011001e2e8416d8c24976f3e245d7904a901b203437d4b419dde2edc4b18971128212e41448fc7132e333c5a04fc78b2e16648288858976f2edc7774f5990f241325d7c3a7175d2ede3d98bb7199e1cc4454859920a23c7a5dbc57d176e3d627adc5970b3241447564bb7855a2c54144900d1eb6403c80e8289176e3f1a807cf5b162a165c2cc90511e3e2e8425c900e9eb70cbc3d99041192e0a0c3278d0f0b4e05b47ad50418b2e1664828904aa01b0ab458a900d2082407414484431f8f3f1c4d1501da03a25da820c7b312ba41047498c96a01b15f42cb859920a23c7c713904b1b06393c18b83a5201941461d39050a0970034008904aa0a70ed4828c7a71f31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc5778f4b026d03a63708d3f0032190c17280e90d82212c30e842d092e01c467f87b30e020f343a542e58ba617542e4889910d6214c66d880681d31b8469f80190c861ecc09b82a7165a003c091834f148e1d2c19783cf01d104de3d986e11a7e006432182e5007213344608bab026e004413d86c31f4d00e601c803b0c4123062a785510246217c1f8803a85cb34fc17288c10d6e347c40c8d2b023a3ef453049bb885a26ea1bbc011001e0dda4d9c5d30baa0dda468c07700ea1334616854e91872454143892a909325ac4ad8849123d230669f82e50fe60044007803b113b2ecc46048919bee237a42fc621171a187242dc4a1093a1872425c61f094a1882424c98f120e2f2447648139fca254a408cc6b0a7e0a9c037480b85522b323f2cb0b12a23d9c4c347699ff625aa3a3c24703751ad600b8de48a931a142e58bfc890f27d41108217090e01ba1a1d04b1e3e41345e98858827f04fc1f043419eea261a19fc4cd1fa200dc81143378d560d4a172c2e5024634fc209806c85cb01cc03a8b76803300640f285931e810b763d9832d000e0a0c32785311f4e00fc82441e585ba00640f283370afa1ecc58a8ce70f8e0b9419f8341147a189c1a18f951f963edc57b90130a9230045ff89b31d92250c73089008a933e8449f433f85ca00643d987c719ce079419b85950b220c5c5218a471d960ca427a862716f64134007904b15fe21643748b9d189a2042172cce703ca134c324804b05c90cf62e68c4285bb3a3c00c81e5066e16542c884c7067a0cfc3d98ce70f8e0d041918d67147a322c279841d0a921c7414f806f08c22a7480b848305b915265648af10d7a09ec03780bb1a3e364419a826307bd10767568e4f1c922bfc7138e6110b10d0e4ca89a32002251a1a0cf951d36325c6a3893f178639f219fc1e519ce3abc3248890857302c415c433d8032079419b85950b22131c18b84d30f66339c3e38a7b06523ab441e828906790ca613d83a106510cf68258aff1c4e20f459e86e8845f3ab47248af910b1079619e801919ce2c5411783410afa1ecc3e38595098e15244f380e50b223e543b481e5083a2dec1cd827b0d6a09b47d3833f1a4a31642428b6a867f0e6c2638343067e0d2c1ec85550e8e22b42814343842e131c4f38721068623443a387428ed30a9c0078721073609ec110818f04da1ad63538f970f0a3eda2a4c019067a339c11783410f661f1c2ca8591098e0134324804b0e961d2427a8103083a2dec2e6839b04f637946f08701081a099462c815b0829040e1548125001a029463581450205107642f8813100a216c405876910cd0fe64248887118627521a3c84110fe22ec4ea43418f662c5400c833d183a2eac1178ce7098e1f1c20e89e706820a9c39081890326340c1a3839d073603944258ddf0a0e125c2ab8419142604742bd84850df2189c35a83f9130e23fc49689170c2a23921fccfb716b2262448c8901189a25521a3cb8b069a0d5c7cb8c031f6d0d063d987c7098e0ddc1fc872106820e741cd83468683131c1bb87b3026e34940728ddf0a0e155c21583410a91107600c87b30f8e307426386490e9639141e1839d07363fc4425857b160e365a1bbc03b006e141a117cb1519ce0cf400c84c7045e1ecc44e841d06ee1f92407cfb30a62203a3f2c7e50f8e21ac4028813100e202c40784071a0609460cb825086ef16542c8837707360032407c86b100a201c433880f0c2a204244ec019098e36743f2889c9b3b131c705489d803236bc22c8689113a367401d422f845e00626d7c019098e36bc60e4f27923a24cc143891d126623ac751c2f917ed3a261cd822506a1391600c84c7009a2eac69f813701ca377c2838557007604741fc83e90af612142fc413780ea01cc091806d026e08ac23b84149c170ddc092839d07361f5c4254daf8af604742ab8ddf08c200da676c35718050cf61cc833d05420c5c00c8b4519da131c170818f03c6096c130835502b61ecc1ef46678f5e090a19ec019062e2a1c071839916ae33b41508b45098e199c3038b610e8a40ac22d85570a9e047419e857b08fa12143d982830c9e1c0a12ac0db063a09545a24d7b8c9e2ee26b9c71d05e501362e7804c98d731ac1a9441d8bae11845bd86bd08390fe61fc83f5113934ee4b1896511ee24944a587698d5216fc31987689a5b25a4475891d131a24145e48958989b06846264b8b92d226344ac84071715341e33b891898a3038c6134c038ede341c7b686771efd2276263889d0aad083613c820c980324ac4918d9907ed1f9615387e49073261c4ca8cdb1321199e18d86070cce0c6c303883897ff236c4738ec911c52f0e5e1894b0a42236a5e1c51d0a562372117c4c70b9630243428fef17fa08bc2ab855516f62c9a5dcc33114952e76519877314f92d064a4896b123e0a243ba4af792c62f0c4b244658aae11942a849d18716233241cc5910b2a13d43a28bb88d6b258c4b58b5912c9199e2c88595001e35ea303c2a10756300a2edc1af0c01111e2b989e314f234b220bc0db15ed0f26241841684ab1dcc17740198e6e0b6c12a8ea300310ca61ef83d9028205fa00cc25512e2257439b82db065225bc58a89770792244400c89730cee0fdc4a640199a0635cc6738e890032109c0db868b13a10f2612a8b1512ee0ca44b7895d0792) (ReplayFast.packedGroup 6 0x2a0c4fa84d6950712ec25c896c949b1eac53149f98eae2efa4fac4af0ab6260a4eacef113f201724e2c1690771235625d8984911b0dfc3d7877a9073256c40cc51d12d51e4e196807900311bb638e8fae829f25ac0a7898e8dcf27d44b346d58d16354437d46d1836617ea367c6411c6d1a6e79389688c0b1b543cb45998c623e7a232c17b1e6d0fc63638f5280572c9449c401d80560074566801885973fdc165437787e210ca0a9c69b0df900760158153003a0ddc75e888c886b172431e861c86ef00740a9839f0d8a33ba093d0351329007621a8465005616640a984c706ee00745db8127186910d6232802b0b32054c263837707523342093c12702d210d200ec01d08cb054c0158599098e0ddc73984c702d205942328a4c86ef00341bb415380561b4457e815305b61b243cb86e70da22bf4015815305b617442cc881882a72bf4368802b162a181436781530f2e049c37387930e36349c376843719f51e4e22f86cf11aa27142ab8bab0236347c75546e788be174450b8a911ac611a430f46058da200ac541802b0b32269c3688afd0dce172c40c8b8d083e2b9441c83a9001e393c4ea8a370f2637a457f831f0c092b964968a37122e1cf47b782ff15ca23fa5c6d04b075230d240cccd10d922062373c6d100561b9c541c3a518691b9e4d385990dce20e41d48b8c8dcf2bf43688599005633443648797024e1b9c2198b088dcf174436486450dce10cc3368a831767062c0f04afd873e20e60158c350da31b4441c802b149f1eac58148399a56269c2cc802b1ada107c41c895d124e25c451b891115fa293c3c988f895fb2ecc4b848399a5600ac6b6841f162a36044d38599198a359441c8afd125e28dc48c8a4f1aaa240257ec73d1ede35bc3178afc985f110c4844afd85ea12e42f78565177e135433a83fd118a30bc2fc80a715f935be4968a3705fe245c52788fe90732ecc41c4d65932a24cc54282ff05f62e44482891d149e2632662c02b083e16644b18925172225846628d65149f0a0c18f8a4f1d0a079a6b6c39f005639ca6b2cd5511ed34fe49382fb122134ae0158790998b153439e4cad81723f32655c5d515e131c62b187c2847308e41154c5783620c941624c4d83ae1c8a61bc033005e32b443b4bd9993621da5acc5d503a2212a4fac957080e262a3dfc51f12711d8e2e48e2e8b3300ac69e4597944206bc02e45858b0a1efa23fc189037503ce3b180f28057165c2cc847f0056040c00c45938c7e172442f402b8b32165c23f800f13ea00342c98f1f209632ac0158b591c9e36cc1d2883d208a30ca5acc8592096142c3a2819516b21ba47b7873d0c620bec57f883d0506293a5acc50b172100ae23f85970b32412c00789f5001a00ec3a28a8300562e8435f904d16b23b4c31385c90dd2101c6b7402b93ea16642cb800d0e8a32ac61385931e3e412c5ec8db3005620f457f830515092f664fa85990b2e32ac2c98f1f1c9e003c006904b17b220f45aec2fb15091f8601787e088ff11fc00c87a9198911fe368859316ba269c1d38b150d8e1eac13d819508fe1bec5bd838987b20f7c7718ef1049205041c44c2d9ede30765ce89530c6a261a600c9ef11d11196232855697ff08ac4584bfd9db23fa20ecc3b503b20a8c17948d580ea117c62b41d3876a074a24ed0151be22352232c49d07e211925eac1ab1cfd11be2e4872088db11bc23685aa95a3266c2dc898c84b317ec37e82591149196e32d854f0aa2116408b8d1f20111a460d986909143228456885f897a7378437e4bcd89562f325d9cf6f173b18a43178950971b21645c886e884ff09fc10782470df92e2e4ca8b9113192dee17a873c90330ea440c4b778bde18d48014b5d8f5633125acc5970b3220624ddc5d313760042596c17b18e12c2e4cc898b0cee267a583c6350c6e23d257cc1d50e452bde3d38800959b1afc5084ac9876a3b9253dc2a3140527d62cb8599002127560068011006923062db8e428a37390c21087130a3522a61d283170ff5040e32181028d9b1b347364853943e37940da805b081d203e0eb831b1e2d202e5ae8af0878f101c6b6413781d204dc2cc8e50826f03a400c86430f4e0aec45481038d7e3b4a074c01901d204dc2e985d50ba2040c091816d08a1040e00c86431746006432181370e3603a43d98ce7147a1d2c3a4832f078e14d42c884f502050f1e2e485d50ba61c6c4078d64826f006409b80e90b2a0f1a228c07300da0aa41e743c78f66190c81d8aa4826f006407486430a7e169c16e84c7026d0b76596800e826f006432187b301d214fc42f85a709e61d4418b8a4105ba10bc09b8a3d08a20f1c40746e1846e08aa1e3c3c7101514fe25184a70c3911462d38f2310bd0f3e6b8835484bf097c12d861e878f0984132861e85cb101c4a68bd511b503b610f868b0cd903a600c86e101d21c6c2ea85d105ca04944fa80ed0aae2eac03b84510a7d03b6092885313e903a600c864301d20f3c0098017054e230403a86c115de212c30e81d103ba060c0c58371008203b468187b30e020f1c1e183bd0ea20d4c7ee8534879f006432183cf11821b0442d861d0aae10b477548c181d20064321839d026d14fe2bd822b029214fa44cc4a1093a2ed2429cf8f186d0f3e26684cf007104de42f87731426187a074c0190c861b8469f80e9098e)) (q (ReplayFast.packedGroup 6 0x5b401d4e4586262a1a2c6c3ab0b1938ee4e08ef29c5f38bc4c24e3990f2236a330c6611cb1280e6278a02955f2abc3cd8ee50b3a00ea717cdff11d9389e1a785eb027a0172710c2871d45386606982ec9c2f207c6e989f52041120e2e48b170bf6120c741417f9dba05fa530c4cd14c1353e1138d4e9c170ea41d3803a9b1f140c6c784fe9be3091c0db485f8a7e217a63ac64118e937a64c7858112f5377e1ce834c98ff0e7401d49d593aa0dfc18f82830f622afc53181431d812c067a6862518fe1dca4eac37f063e1ec458087b106fe0c7c6ef8ac7090a27540a18a629bbf1ec47898ac696030a7c58082c50176091c02e8485158d36ce47683011269133e26784cd00d9337e29d85009953369c3c24c7f82da32a263ac5c91d8d309e476893512f225ac1808a84975f07440d2c1a500e31914141820680df3cd4792406d80da01c4037803a97432ae4342898f15ff268457ac80512b52ae63228283151720f435b85d10dfa36dc30e483d8d6e016434486fd08e620f253fcee3073a0f7252fc1d70c8a219a290c32f0a621d420f2c7b30f8e23b44b5852103ca261425d855b1bfe247c0258cde94bb1b0c360803a942f162c4c1486b8ba21b043d58c7510ea127c8128eed142d219e2e88e2090b3237c47c894d12ba2f244b7483d8ba2361a405c99f190e2682403c30f16891c960c181e08a73313401c81d70a72284c0b482ef085e1c92402c6351b911ff62ce859b00751d1633a8c928deb00bc0188ba910d1095e3c282570f111ba61958a8a8d1b19346a245938b961a343bc85f90923120453f4429876e00ea1c2c799094e1e6a11ec29b06ea0d4c37a805700b608f42bb8ace812f1eb404b42cb870a17e204bc097026e0b2a04bc3750ef61df424284910536004c2c9842900ba38e404b8ec48b27015c0a3832685970dd43bd877d090a124414d8c7f047a01741658147030a0c9a248c29b06ea1dec3be8a3f14f21a8c09e8ff703561bd2236c7a9175e2ec420ece6700190f9e31b85ec868711b426a426f95861ac4248860a845f1a342e58af4807700341378867100900d61d282f0801f15fc4f7400d801e004400687b3007600741f38343147a20f401a8f1f013a21ac5d084bb0ac21f1c6fb8e26806b413401d8343045e393c08188590e8a0044007800d006a03a457f87b30a3640e471343438e8a0044007800d006a03a457f822f1c9e00ec081885903921ccc3138649209a201c1a18ab91e3d0d0e01d8011001e00343248807209a00741f38867013a2e8443584bb0ac22f3a01dc7450022003c006803501d22bfc3d9822f1c9e00ec41e83230f260d0c324904d100e164c78f8c0b083a39c4405459390b2189c0e48e490e5e2ae21a1c7450022003c006803501d200ec51e883c81d3193c52f403b9c92219c0078011001a00ec3fe80e907ce297478f858b184e1ba42c98342984f41340078011001a21ac25d8867167d2a263218b0894bb41340078011001a21ac3fe80e915fe0ab401a8c2714ba201c5e48e27065e14c47c54a5d801e0044006803b15111ff60078011001a21ac3fe822f1c9e2bfc17b82870f6600ec52e85930c86201c3a581a1065e2fdc7134a5d845e393c724838d15fe0bdc143872f14b908be3d98a4719ce190c6138745062e0bc41d28a87146608ba544c64910a616945444da98afe21e252ec9f110b1219e0078011001a21ac28e904c900b1cf47b7862705ea0044007800d006a1d1443388590c622974402486785ea0044007800d006a1d144338e191009219e008800f001a36a417f883d1b66219a698c7b11a6137262948f6e93670a64763481981b2035416e80368e53187438d87291365203640c825f0d8620326c7c4fd02d6217a057c0af09ad203e323829914aa3cac40743eb8b92385c6e440398a7210bc0eb86410b92212c6268e7500720a8c6668d8f18a104261bf8697021108ee35581490bae12041f5823b00b9234624c88d09b5f104471d4d9d803a24a44bf86b9106d366645b801d119d365e2c1857f126a00744944b659b9210bc2e4863f16ca060c0fc88529b0318746bac6a7190d35c64d18581130535be2c08b209adb1cb4275409595e202544054d65893e2bf26b1c9a31ed222f26aac71b099a133c01c81d11b9935464d1856512d534ae2e983e91cb9337e0a784d49633101c2684a839632007440fc81f15062572638cd9912652dd66ba89a2964325ec4c1867712fd13663de84d916372564203898c817f02fc0a3878090ab16e46ab481f9506337a40cc25f16411e4e3218a3c8b2710d436085928a2f1d6c3ae897e8573032439a85171871068e4c7896b03462cd44d041a3829e25ac4c78819057206840cd81a3120e207c4b588cf1126215458c84bb1bfa26143c9853111da02c45f9856718e10ae64c7896b029e20646958a29163618ac4838997103e1c5c58c84bb130a04dc3c989490a6223b45fb82b905ea0d745ba89a2903f136426a80b10aca23b440f89a29a571c4c2dc84d5133a15642b28eb31345349e5d3898499f7036c7c54c0f981e0f2c5a24cef836601722afc1831b9905d62af817499a312bc4c1855b12d1331617d86351e1d2ede323874a971b0d5c4144b258ba2191c4074afd82d61682572c5c9156a14e41d18a128b4f1c7438f83fa8b43168400e85a695231dec242857693eb) (q (ReplayFast.packedGroup 6 0x37c0728abf027a1aac3d6819111aa28f43788ccf194e207c28b89850a4a267228bcca7103e145c38c46f1850a31cc1a782ab87861d2a0c8c33f04821a1c34f89e301be03942ac87ad10021e4c6e98da5103e0c5c1e1832f19a6199c0c882ab062e24247088df712490aae63989ef11b2238c07988e683232444448895c81bf090407286f10dba2afc0a1813d0d3e278c19f86870ab21a7433a87ad0e961d2451e8531062e339c13d83c30cce31cc155877511a2064443e80df1e22119e311861d031e07820c8cc7308ce0644487446788ce245448c8d431225119e3f28ca708ce12ec6fb85e311c5119e4bf897d081623ea06fc88108ce347401d816f09ee037c6a5861c93cf38bc4b540e599ce03924ddcf210e311e2e01d85a10d8e2842072c7ad01ca027481d87488323258c62d896081ff04f4703834f032208aa072c2410d0e0cfc07f8a3d0f5a1d2c34f8abf0286278c355869d0cea235419780e48daf3fe449640e590920f7436b8ea10e9214d40728de90b02244c4be878b11f51b5e36b8fa681cb0f741c58c5914fe00ec68789bb096e279c0728507092e284c38049bb8a2e3e5442a88c30f1a204c7f38287125a0fdc49248d58f5a291a42ac8490a2e329c38c45e38bc6215423a40ff8f5a291c07f42a9851224e45e488d881bb2524144891e806f037401b40ff947a1eb43a5874904822afc0a1813d0d3e278c19f86870d56156433a80ff07ba0e2c29a809d05521a9c52e839d18e617cc155877511a22354736895e91ab235425d891312f6238430a88fa91ab21546f4878c90ab235448c88ef10aa243246acdf91bee239c42a88da8eeb1dd44b548d18e5e2122155c909125623c47088b3d12490aa67d3807708622bbc31185d503c103fe3a485090e9614c407f88d10e3a1c7c1558f4b05523974036842d1f4e1a9c35f8a5d1b4a334c2cf816f07161da428b878c91a3234400b85d30e420fcc72e48d184fe234438d85d517ba01b2468c721189e3972155c71d055609fc6e6861d04d20b022f9cee712861d944bf45eb91aa25aa248ce1d12f50f366d3878c84831eb43bc877b02920f34120805c879b1eb43a583cd1fe10cfe3d686490d2e0cfc3a583cd0ef50d662488778867f1a5c32487ad0ef23fc4505425b84d2096c37d43298f521a92050c29900d2036c6578e0c811301cc194406791de0c1c46982fb1b560bd401280a111f60cfc4798c970f560e9404488f907e20ba40334089874a137c2498905187a02242f9433f9b560e6417a88ef060e234c1508b4511f2145405088fb004a2a4477d40a191de0c1c4698dab05ea009400e8c9711e60a841cc8e19003a241c6d5802511de325c479839905ea0c1c46982a1168a23e42c1851516aa3654506834d023a048c2f58359120238d481f8e270502086c01d8a5d208a0cfc4dd80a111a21bf271ac01d120e2dcc47f45eb87320a842f58d1f159623f47138b9111fd389e81f82eb03ba08aa6cac01d120e009464b88f306ae0dbc6ca890487a71bf41e986f89c37240433b88fc9b2b1d4c72588f696ab00744838dab004a325c47985591b2a24143a98b55004a23bc00e8c9711e636ac15083991c4e0bd418388d3168a23e4506834d0a8a225470d848111ee326c31386011db23b0c1704e1b9b560094477801d192e23cc1cc82a1141a04742ac890705ea0c1c4698b4511f2160c28a805d0502386c1eb4e27890a1aac7134d958f6236521acc359082241126dfc7a5187a32bc658ce9b0f312f4613d8e348be720dc35f86c515fa1fea192c3250be52a460628c388efb2a443be4bad97622f44658803a940724446df8583003a247a23dc18d14050b2e2178bac8587005c2e7902c817f0b0c05f40d381a611ec165806c9d7b05b42d04bbd8c9a2ef26acc32306fe1dec09fc37f157e1a7c375813f1ab1375e3bc8dd70ef53ace2e781b4989317246244eaf853a0a7c0364ead8d8a00ea751c0bd1d452bee1c58afa9d470c3c16346d187d2287a05dc0bb00d91a8e35186d082e717246f283eb10a610b47ea40f78b02257a07ac7a91ce102a618180f701ea05cc0544e9b894e1682747ccef05893a0e72787209ba30bf460c4cd58b961a146e84ab188f208be240822e90232044635819106e30aa4036427f88660dc4558420b83ae191466a8ef302d22e647968d4b0baa188c07080d306e200fc13f81bb041539fe18c8f509cfb01ec4d14e75844e172c2fc8e671c0222d235ac84b0c4237347ea86b49ce71aec35e803a9ce318fc81d8a40944f393c23749cf8d0a1a1c33a86a70d7a1aec35b86d90db61b7432f86b90076057c73883a31f2a273c4c689951cea24744ca898d02be0f843c58905144e0cb44cf4a27871626344ca8933123a0bd43c5890506560a1c16a81bf0c52289c0cb8e729ceb16dc4998a631eb6241267bc29b06a5273e35c86b70d0e197c35e86bb007639c41d18f9502be1b7436d86750716273c4cb893507c20bd473a8949051e33dc53189f1120d33de67b89489ceb1af435d8c7e939f1ae435b86bd0d7600ec1d189ce9ce700fc10449cf8d4e1d4c7ca89ce9ce31a9c33a86ab1f220e8c1c58e711d6e33443b54e719f2a3adc4d189831cdb16043c64e678e36128633684a10ce134de3658d369ca30a6c68183690646109c163900b06a5393e26584c900d932d63cb8799196a) (ReplayFast.packedGroup 6 0x1d34552864905ea21244778271001209062c0824310923e5457682410f0909c64778cd104d3243c4868cb312290026696876f06ba002446c42438682258a120c8491fc61aa47f088d71202185447341f592d6258c3958ffc838b166c4fe41918ec2260a072c0e50b3a166c828803a827f23844af891312521bcc47d40e58f521e6c1d483a713fa00ea05fc0bf12c902a6054896281bf173c30c40bf91ce25fc6ff8918815323944be8b93122d027614c829f1e9a397204bc09d0322025c3d680bf015227bc06f8643067e25844af8963121e16dc49c8765051203942e0895d0e621c62072c0bf013a24e40c8833f12c2037c3278475121e190c4b188f7129622bc41a80970f5a290c31388dd04820c0c01e85b703ea18242f28e0306b609c420287ba813b025c3d683990485025e04e8097017e037c327833f06f225844a588f7124a23044ae4097812e027606f8643017e258a04bc0e5012e02fc06f864f067e25844a588f7124a237449c8c110b6e1ccc17e8e431536257404e81c481cb02fc06f86430c9e189c072894b11ee258c46e890f08ea30441818c1881cb02fc19f8960817f064409f80df0c8602fc05489ef0f5a0aa41348379065e36946e983bd0ef2156436b80e51a7109a61548191017e037c321864f067e0d0446b826918e60a1c6848bc1121909a619f80df0c9e190c0c88341055216dc13442a9832202fc09f89ef067e37a44614269867e037c0548191027e193c42480bf13de23bc3ae86431f2a1c620c8c0df0c9e0cfc3d68d58817f1eb406f8317077a1de452189ef0c86193c13485c10112375c23c847d017e1fec27a80e309ee00ec69284a90dc60f7a05fc33f01be02a43d682690b8204fc32783170c863b2c05f884913de0ef46848da71f720e2c1d182e50d4e39cc65383cd1bd21c640c88581129e0aa448943bd8d3a1bac52b83bb938e0f82134c9ef068a0c5c3d68a43027e037c2cf853504d20eec07d80fd01ae3cbc5e8803b077a0b9434e86eb14ae0f821dec7ad062e2f4406f8643027e290c28480a913de193c19f866707b60f7c52b86f70dd611e43bc8eff0952156465385f30ed210dc00b81e319122a5426a8f010fe90eee134831713de037c321864f0f5a0eec3bc8dd705ca11f43fd827b1f9d0eee3d68a430a6a2afc0be80df0dd60c5c32780410f5a2f9464c83e085cb27bc3d6877b0ef2375c1de8b6a84d31eb452180df0a6a27bc09f8da50c86333c28483170c9e0cfc35386d90dc634243bc855904d20eec35d85f30ed20b9462587fa85cb03f4172426984d609a45e880fd05e10eee01d80d707461fea09fc0df0c86193c04e9051027e06a6347883711521b1457e413f81be193c19f87ad03520cbc1dd813f11190eee06f8c9513de1eb482884c500761b143cc834513fe127c42c85f308d6027432180a9098506a606f864f192a27bc3d69051098a00ec3628799068a27fc24f885908d615f424c809d0152189c29a8a5319160eec1e288c3035219d42ac85e2898b027406f8643192a02a44f787ad1dee1b6435c846b111a17cc261cc73137511ae4f780df0c860cfc3d685b5194e10ec34386b9197a19aa128c251009d106e27887208723156c65940a993de207c1bc8391097602a406f89ef103e0274321864f067e23bc04b88d08723037c4f7833f0b0a193c3d683911ab211d21c8c0df0c9e190c4f7885501523044492884508d6207c31387ad0f8e374420d40a993de1eb440f85c10836037c327846b108a00f43218855067e161404e85eb0e2e1c24387862714860c5c2848ecb011202fc3788345060629440d08891115e257c07b84c5098602a40f884ad0e3a0a8415181c3127208a41c8878d0d4e276c7f040a9860600f40f884ad037e30a405448918e2e2cf242ac97d0976258a422c94f0976252a2c2c97b09762582235c8fb097623da20dc8dd097623821a2c05b00ae15dc63340bf9e5e0a6409f80bf196d0b9662583de85af25c45c3897283831c4c260894f11f624a4721897c81cb0cfc06f864313de0a1c1728f9508d603943278627038103960e28fbb1b4e0e3407241c59fea25aa0e0cf95050e070447b8dcf12c507066e98f95050e3ddc1a28c3705ee27c458f82d505ae21144a989970b0a060427181c50382032c20d446b93de037c321864f067e342434386eb11120cbc42a434591ea23e45f088fe85cb02744f7881f01be190c3278c9520a20a1c461833f05ca0e2c1d4803b0d8a27fc24c849f1ba60d1442c846b05ee408444888fa88d73c8458f846b1cf2258a42cc6871d5511ae1438ca70be639ea172c09d01be190c790864f067e1eb45038799094e168436c86e302c2275c1ef855905ea0cbc42c846b05ca32e2461c0df0c860cfc48a88c3125625444c38a7f131e02744b7887912c129fe19f80df0c86261c399864f11fa0bdc0e482d507160e34333893e93df037c321801891af2424478892511ae2f2449148ef8eea24a246accd3192d23464c288fb11c224f44948e6112f9224659f88f48eeb25ec47d891311c218544af46f1922612ec487451792160aae2c088bc8013242c49c893f11e6002449b42418a6a0cfc04e8b40832323cc14488ee814b029403640df84822afc3d680df16210396485893b127e2f5c4a040df84821eb407286dd01be0aac3cc40df867e0904343869f13c6)))) (q (q (ReplayFast.packedGroup 6 0x943a987670b060dec2b587890f0a1f0c4e9838b0d5a28140028ccb127e2864638437b8ece0dec00085190b061cb43a986750f0a1a9c2d584ab1582189c202c2830df90dee28c848e85930b244c4867f07f10b2633d8677068d00061bd8e1b00022c2c407863b108a148c7b742238b1e3aa207dc9730cee25ba000c7fb06f6000417a82e50f661e4c3e38ca701f631c4790884500322c842b087930032374c111828f05b60da48034223903e1c6207dc7b30f8e1e4c7eb80190446313c20280fb0591101614c84050e41088e14c8b7d04451fee1bd8e1b05ea1f041828b0b0f6620041bd80011c361f041828b0b0f66211440787c700322c8440f8561109225bc28687fa909319dc20389e512e521164b2867712c1203e4aa867712a1201e2458f728ff71354203896f09162f844c347f58f6620021bdcad1131a24141bd8f9b12b218e451489688fdf0e841d1803a8f770a6460347ad9e6a046220dc0c512ee2ba461c437b92b200044c6837b100a2c2a1bdc7b30f2625644ca801912d2302c4bb84c910f105fe6058da912e500063d68c710f761e3470d83030f820c2458582f508361fbc02d837b000205fa3f7c7bb1c361e341848b0b06061eb463887b305ea20043e0841b1c623afc02747c19a0e245220dc3a30f66200420d8fd68f771eb463882f5120a23ac1818309123a2c2c3c987b315461eec1d1841b82fe013c14c81b71d7e0624519841b01cd05fe3d9829906f60a040bf8b828f7723ac482830916161ecc181891d05ea1eec1bd8e688f771eb4638890511d60c245858303123a29f471882f505323afc54947ad8f5a241417e88ea8f5b386c17e878d91ce19dc47147698f561afc37c84990f211d7617f884e8d4b1eac35f86a48e4b1afc31e8c9f0f561d8c12d87248137026c0b180128137026c0b181288e8f0b6c7b789448e732e6417547078c820652379c8670daa11a22f9c645050614e66c586fc8053203c014431b863614e216dc5f305b6190c49c8a3d0f66001c48587511482318c197831711b2388449045f385b624dc2f9853112761bcc49f86f78f6639c2379c097128e2c6449c45f391b224dc28485f28de32d9463045f392720b6c3218a3d121602c42f984dd17e60ff449f84d3162e1bc449046d9830606d22f9c0971a8d0b6e2f98019127a24e404b89470ac224dc25d851d05b6236402586d88de3065c71046e38f4e3a4a15cc2b912751b665a4890a8be700643e042db865e250439b86491a8a292c49b893b05b6369443c89388b8317042f946d7928e12a400e8d528d1f18dc7b7466785061eac1d28abd0c322b840ae8f148c330e9418983d88c1328841be83248c0b029c05245e38c6e3daa2e0c01d1f9510fe2e985d5203110e621c843f09a9168e7b88c028b1b160c6b6451b803a36ba27ec0171a5513de7578b6e85d30b3c1744417898e3552151c2a3082d114608f845089eb0a6475144f18e5a34d20e6c733039913be00e8f92854b0a842c641198532201a060c2a3018101b608c806c823f047c03640e181c201b205bc0b700d902e605c806c824b049403640a3814601b2060c2a500d9027e04f806c802b00540604129802a04a2009c0130251039e00980e6899723ac4828b8912b10b9e14c84cb100e036c03483b7076a3d541738f1b0b46078c656806c89971c7c26583a505d9132e07184cb01b6357c1d28f0d0f3d08160d38204878b0c7c1e244c9930615fc4bb426d844a09b2006c7fd17960032262c933120a130e4bb88eb0a36256208dc11b00d912a63838d61128d11e62098f3b14390dc652282a7854e0dc2235cb51165110de1bf89d50ef5101638e82ef031e3a42137c0d31d2107b631681c903da1fbc304826f0fd50fae1cf83da82e705cc6ec86b481ab03546a543cd885e363a1dec017085e0faa12ac31d01b6095438f8ad31c9d095618e85311bd626b421883bd02da0f3438e8254877b2d5c1de43cd8a6226b42188deb02da095450982a3054a2c021e2c37d07ad0ef67a684fd19990e9e2e9854f025e3c441bcca5d0c4506ee3a381bb00b6282a1adcd97124d00a6323831b14f600fc0148b31047e06ea1a0c7930031027638e829d01390cfe50f818710a5037e00b80de866310bc6ad42e585ca007404b8f9685cb025c0c842a986622eda14fc79b155a18141d9803a832335dc0c8899a84e3192464740098012393c38f831d04e2105c02042718a62132c18e8cfa84d31ecc3e342439c9e286c27780788013131c04b80e51d6e132c2648e4f0e36339c13884ef0012192450f84d30e7218847ca82431226247c48b85811a022dcc57689188487131c072800909a6132438d8649143e279c13884ef09961ce43108f9519ce025c6688eb71c9e12dc12182691bee238447288d90b022dcc57688e684d3252c4b18939182223dc3198b8712ca1a1473a424389a63e54120cce7192d002613884f119ce1ecc07288490012291c18b8a870c863ee41218d01192e24e446c893711e62f2449f4009812e339c2638cd111de09a42638ce711de025c69680e519a23adc12080091aba124c4794241898e339c04b8d2d01ca212413884ef1d6e132c2648e4f0e360904121864315de2c2444e8621073a33b467f4241898e339c477809701ca3adc727860304822122138cce70f66131c04b8cd101ca3adc7278a430e92) (ReplayFast.packedGroup 6 0x1b14097878b01f62bf40b3873116722fbc638437b908a1d9c14f8b0b015a006459084bb0ac20b8c10b880f0a3a2f3c3ac42e38ece0a7c58580ad05c62dd400c8d6e85c71d9c00e8b21053e2c2c3d9857f025e03ea0bfc767003a2c8414f8b0b0f66085c0568491108a203c33b817f0e8d0a7e10b880f173a372210bc0ad100d06960008fe8825f41440e2841c815b06943b382e318e202b435f8b750d4e04bc5858a49026e0b6a0d2c767164206943c68767025e2c2c3218a3d0f820b8c63882f9050e21142c280b10ac212ec5fb85df09b506963b3812f1616190c59087b3015a1afc5ba86a70a4213c407d40ad8ece04bc58587b30ece085c0978b0b0c8619d437c84ab034a0b6c0568767025e1d3458540ad8ece2dd43c68767025e2c2c407852b015a04dc590424385f22d3210bc767025e2c2c32186750f4e1be410b81a505b5085e3d3829f093232d20d2c767025e2c2c321885f147a1f02097c487101e1d9c09786bf16ea085c1718c71100a1cf47b790030a320bd4000830101f6090c3fd861b034904be46b86750ece121c0978b750f563a54000873c825f1d9c1bd8b21090e1cf410b807511ae1d9c33a800105061bf46c584b508fa105c097437b890e235c3b386750e7a00041418502842f235c33a8767042e2c842ae83a716ea122407d837b101d12262b5803b14ba19d446b84870ece0e9c5ba821716420b8c2188aef0c4617540f08489113915ae52e867511ae121c3b383a716ea085c590827b0a071bf4244c4ab0159121e294880e874f1eac3b48852842f1d9c33a88d714ba0b8c00e8b75042e1f8c24380fb101e166c14185f30dfa1d9c00e8b751ebe203c2cd8529098e0b8c63887e3071a297401287890afa1cf4180878d0e5210c43aa803b096a140446481d508fa0e9a243c76716ea35046384217803a19d446b876705c631c410b839b00761224281848701f5140e52e84c711c622342188aef0aae188c2ea8495080a078210bc67511ae297417182170f82140c07d84c70662238c153834f1dc60f4c6c5847d0aa9140e3b38c7105f6230210bc01d0cea235c52e876705c631c414d836913860d3408e88e301f6085c2448487901e1d9c5ba85831ebe00941bd856b0a05085e01d85a104f6085c24386fd08fa0172471ca5d066204942ea8aef05b9140e4248d130a05235e3b386450002189c7f447e3928619dc49f42e38cea1d9c40788d705c61f8c5ba89211c36000447189478c862e8a490c64500360a0c37685d31991212633e867913111f8e46b883685c71d9c171842f01821f8c4248b7511df1e74167872716f12126171842f01821f8c42480e305e6075c70d82ed101e0c5c06080e305da0bd447748498fc60b8c21780c1101e1d9c70a82f305d6212417a86430c8a2c2c6f38e1a91df1d9c47147e39e660b8a3a3c85f0f811bb632281d70c45166e3b3894685c7235c5da880f0ece0b8c06d80e10f1a174c198801b0c4e190c0008c5f1615140e12b82c885c7235c5da8e4f101e19d43b385070a061fbc1d2849916ea0b8c7a28e1b0002379c58586430f661be2171c71d05c5140e46b8bb51c9e141c40787670fc6140c01d859d16ea166c38e86ed0c3a386c000864311c5166e407876711dd140e46b8bb51c9e141c281876714ca1f04284880f0b362dd43a388ef9e8a0bb470d8001062e238e6f38b0a8e8f1c7437682a10c3a189c3218b0b0f1e1d1a3f1c1df1ae61f8a46bc76711c62c2c46b80fb101e248447749479c3600046f34921818210bc6e486270c7618d44e088fc91df203c3b388e3161614a452e88d701f6038c35f8b751e8a371c70d48e394ba235c07d80e30f261f0442f82db05420eb418b82ec91af1d9c35f8b750d4e31f2461ca5d0ee6188a460c5150e79146639e82f50a31227614186750dfa189c6e4880e91230e9408c8666911b16542c8803a90bf0d7419985c11c96211242cc32f1a89201e4c3867713211f963d9874d865e20021dbc72d192d040e32187a715921afc5668a730df20edc24c81028b0b16143c6832f0e9916164228643147a16147bf8df70f81161638488590b091f2e3c984908e9b1fd4248c737100e124400387e48923217c403831d0032124418e874c89231d9c5ba8fe3190e26c42be849107161f2a3f2ce1b0ece261c63881c90fc9217e4c380ef0ece1ccc3958b2310bd1f963b38b0b065e1d9c5858807130e262400c87e513961e9c5ba8de916e51f964c38767161626243f28b8710bf1d345ba48078a1214c400c88068e9b1e9c00c8585130e1d342848531091603ec5f0880e90b3007442ac0190f2604dc6738c9705b5214e52e803b04f61bea424c42f0862038c16e80e090832104281458f8632163a06ac8410a0613fc06c80d510bd210638d89af1c9d206623e84b48ff7393c322878d0eaa10bc3b382f50b1e31c45dc8b0b20063abc05c80a502ca04840b3811f0f3a24fc5ba8de911791d5621784311031090e3c686270486036452e83310c46074478442438f1a0bd43b386270cea090c585875516ea1eac35f8e948487090c29885028eab1d9c638862720061e0c3aa857d1bd2105c283475585061cbc3c689890eaa19d43c48785117a0e2c353893f0e52188c37e836909320754596803a8b1f036c71d8ef3085e030228ccb9d130e18ec47e89890cf219ec45d884110fe)) (q (ReplayFast.packedGroup 6 0x320c0a580eb0822050c4d081bb12f208744c782bb194203043f78ecc843b0d240bc8dca837705e41a48143134206ec10cc2bb09e2263a0ddc4df0286195a0bcc3490376404422c84ef099e320c0a5891f01d610440a189a1050605e402b81af048a090c4c7803b0576368c5968dbd1fd105e607581431742265c267891f069213bc20889a100ba046c0bc821911da20e439e8fd901821cec052421982862684297895a82f3050c4d080b70a0625aa0a5c0eb0692050c4d08ba11552265c4c786290a6d03ae4838349028626842a485d10d6e19b4075891f112a40a431385fb1b2503ae2a485d106921adc33584590cda33a42778411028626847578ef101d60a0410e8219099e00ec0908da30cb605ac0b0888d014a0f5c05c830b184d03ae2a485d106921adc33684ef082206ec0a189a11e0e11a407585370176189c6c981850bf503ae35b85d11e0e19ac22c8ef108223abc0a58df3099e046c1638551014a0c8418580eb0c49052e02e8ef1022e05e40a54537828614dc4d045498286268448389970c6214de41c8f6e8a330a6474b44ef818610764c7814315fd0d26342898f0286268419bc2bb09dd06ee28c81bb0cea0cdc38f82a708c21dac2ac8862866f06ec1a4871b0bae17643318665024a0cdc2aa4349837619d428c8349044a0e6c67c834c869306ec1a486890bc10d2629b84cf037619d428c8767073a392422f85490ce60cec1a4841d053d15264e781ba8a6f06ec1138537143a39cc1ce90428a6f197c22f8c7f1a9106ee4b5814303762682277c4ef1edd14664b587671d6e3d7c6b08143134214640ddc1bb0a37263c15d8f6a8377030c7d28549082206ec72482a708b20e742f045198286268428f8685131e0aec7b745038d2a23b20ddc8b50a3503a619687b30506193c0748b6d041e060c0dd44f18b96372a26dc88b109a26e224ac5cb13b1111e3258e94883f127c70085fe880b0cb468542bd86ba1d9c199807b0b4619d435b86f30cd909be2e882c8832b191474a414f853201a45368b44818700740a780c312d6006461989a0829f0074061814f134230cc4b5414f803a053c2e4864d088e268c3c9855909b5050e673814e81870074137891f057a030c7ec84f0818706541378143028e101417a8b4f193a030c3ca8e530fdd06560a1814704de0bd45a780c30fde09bc00e891f057a313417a8143028e2d3c0618405032a107a061c0c3002a1cec06082ec880b2d3c2674195803a09bc48f82bd032a050c0a38499159610120cac64d0329107e0a1807507323e3400e826f123e0af462681470aae107c23b849500ba09f40a94143803a09bc48f82bd028613c667389a08287050c33a801d04de247c7ec830711da13c438d871d0b9a173c39d80a51df6046c4a48a791cf913c600e826f123e0af439b87070d0a19d42238f97083b14dc4d14143803a09bc48f82bd0ab210746e581af13c6268c26d89a10e0e050c2fc44db803a04dc7f9441d803a172420e8019134110762e785cd0b921c7438d801d04de247c17a87371fb20c1c0ca88ed01a6029417682ef0236107430084f10285107600e826f123e0af417a81af03ee07ec02e810707963fc215ec14f120e0c144d0426f85ea007420e8c7b0ad606c40a7890713420bfc18484db0a06146449a88ed0d560af424085f90b9209ba2b5cb9b059a1aac6e5441d803a10741a089a0883b051c00e87370ad606ac0d981b100ba241c24284810612136c476841d0bf115ae0a382f50ad60b1438e8acb1b9515ae39b86ab1b9617240ca860109023bc228cc01d1de2140e17a82c7059a0a640d8893505fe241a0a1c2f5003a0ab418383051fb223b4483848107fa00744d1857b050605240a183d70fde3d7426380db0b2236c459344f1947617c44f1801d12d6111c351814f120e247c4d083051865136e31e8194892319140ca44898e3e26ac727441d8b9a02e21bdd03f18ca0bb2121c6bd0cda086478341e59d6e04dc25441a3854e1c820a7c14f12b6025c0f286430f26268c48f814f12b6068c7ae85c907fa0dec35a41e592f2265c00c8d26829f09a404b896b11da268c0a7893503ca090c09b89e683cb247c19187b3100207920a7c41d09a6053a243c2db09522d4a20ecd5112d6256c476852b1f6a247c6a8896b12b623b429583410bd6135220bc16500250ef64ef8d4e87570d341d683ab00750e9e2e48e3686f717f40c18de486372d9430f41db8e36393c30e861f0862076a171c3231a89090e12182da838f18fc1de402b8c7e36ea014c4af00321e4c673813705b600a43b38d51038e2cea014c4af098e006429880290682134c2b288f711ba243c181876719a204dc01542c98d6e19b2014c31b00510aee2ee87371b2618a45d08996853f0a7c63585510aaa127c01d429f824627da10bc05b0d421c120e3c72f192d06a60518ba482eb2594473891915be24020abc6430f660c5c04481a8821b02e439d810c801b1e9c15d81c5001903ee38b8be0815b0b8c3b3829f16161ecc10b80ad1092211400c8b210ac203ec191880f0a3a0dec4c487cb0f1a28f45b686271c36000401e8157095a05d416481c7039a07c46388197009d0dee3b3829f1616211405680191642158465940fb8ece0a7c585837b16ea1f0442280ad00322c8425d87b305ca085c653844305b60ca415d839f1cc6) (q (ReplayFast.packedGroup 6 0x80c0f78031110618fc2e486bf0635080e19181ef8062220c0f7820310f604dc00e8873012e223c2b28486840700c4441863f149621744398031110637fc0f7c79310c900c6123833f03de208c19f80310e660c5c43441ef90fe00c43958893003a21ec439855b196621ba018c03103de090c43f41ef83de21dc19f82470062189c439802d005e1d2c3a4886f05ea1424298863310ba21845de8e1310c900c619f8247006200cc27085b50b7e16dc443887f0d0a182c353864919aa1bec3a58203009617e42fd8fef112a19ba1d3cc0b0622013a1a4cb03068f0fc43fe433f91162f1443743378d722ec4705879885930da414d8e630e861ff2117c3190545083e18482ff045d04060d8831f0506192c742820f040e09bc75a902717d600fc0808ada84df0c7c32581b10506083c742837d144217345cd80b9007d091e3d9888b048e18bc43742478f66222c7b7852910dd090e315886e845f217408c88688433137c10c41ef83de21ec2608731005e00cc2bf84ec8433143c61b41ef803a224c2c18731005e00cc275851310dd07ae267811b0149052e14c81d71e4a0c3452a8b99087e0b1a08acd530eca260a089c227043e047c08a845700b903e604186870f6228bc04b898b0ef228fc2c98a570c9611dc1174083812e255c04b8b1500fe259c25d84071cd635a203fc097130101e67d384970e0101b650b897680c71b442fe40619ba625dc264893312d21cd46ea40438ada3702014c0290086231c4578019116e156c03188aa805301b446580610f0600a444d8043118e0cb41a4807880db010c04b88c680c701fc041851d0b6501864678043118e00a472a889a80bf0dbc69840478e36393c0c185fa808722ac2948042808b01b402e40438e7a03e444f8307112e0bec451814b11961ec4089806300c2017c0238043010601142be8c3d119e160c2c088b3116e22bc06d84c71626141c1a38419088a22aa0a5c0f9113e0bec4518307112e0bd40a588cf0ea6044c2c188b3115e2dc42b28b53114d044e08987f6829700a444d82830f061eac30c8d9906ae157461540f98052226c089814b11460c0444b88ab1ede03e431a80bd06fa3ad445d41bd8f560dfc4e38a4c8297052c3c18d99022600a444d88910532199c1d28dbf119615743e441b9807e2cc20a5c02911360bd40a588970602228c0de81b9119506f61418f2f06fe1ec41e883e107463ce20dcc11304dd052e4678029113622ac089814b1de22b9c31a80f9117606c4192414b919e22ac089805915ce03e6014889b0c4e18d431788bb117e2b2c1d3406f8d8201ba045c2a11dbd020614c837f1f0500a601488c700be018402280630086011c07c8b470c6211ca03ec299011500a627787b300be018402280630086011c07c8b4700fe00a444f807d115618cc7bb87c7112e22bc0588b0c80fb017c030804500c6010c02380f9168e14247eb88a30392227c17b808100fa22ac31981f2805300a42848c8a8053012c02f8061008a018c021804701f22d1c1a385b70c5a1ecc4558b2b154222bc014846d015a355a014c50900521f2207cc0f90372231a07cc1bd113e052c3f2889701f235e431f88ab0a5638240cb8b1707fa387a07cc1bd01f21c740f48627174622ac31c88bb03d621f419f41eb812e091c46541bd883a06e619b8fe9029703e40dc889f029610720dcc0f90296231c0dc87af0906232a0dcc0f90296231c17a880082970c1417f889f0532228a07cc14b01f2231c022804700be01840318043059103e6022804700be0184031804302960d1c07c81970372086470441b98c860114023805f00c2018c021814b068e06e40f582430f26227a0dcc2f5029603e40cb81e9010201f40f781bf037a17542e981b915e213dc05c8a33112e0bf445141bd85ea1d3c284807d0106188420c84491155052e0a588c7037a025c4658349191906f604b88cb0c7e01fc0418783191e3664284855d0b65052e455863b01f2065c704863d01f2172417a830505fe0c2444f88a3112e06cc0d58caf0bea297459786990c3a0f4c2fc82c707d202e207cc04500c6011c030804300be052c1fc81bd113e03e446384f111960f9c45d80f9118e18f458b833707fa03e446388ab00fa020c294844a89e306f444f80f9118e0c140228063008e0184021805f107e0d1c0d086371c1103e607c84ef812e232a07cc1bd113e01f403f8483048e190c3d98521112e22bc5e180f889070bdc18188a3112e0954123c8b3115e142c12341bd837a10763c988c6837b0114023805f00c2018c02181bd05930d1c089868e837b044c5f88b7b090505e6056876a829705e4465814b037a0b2420e88c708e7044c7b7441d86460b8c3a783498a12233c3fb87c90b0600a445942c9866e0b2446343378c7622aa164c793037909be45782478aca1f22122cd29013506f60de889f00c6018402f80470086011463783470296090c0df886684870684040807d03de086631c88aa837b17440f48895043206f412382c8843b1a14137421983d222540a582150bee17447f7867083771cbc046417982961ec42e886b70d0e19ac37c847314ae34c20a5c14b02262fc20a5c643118d03ae07585cb083903ae0758349028626840a58179066e263a0bcc1a71b95052e0a5891f0692050c4d08179037623b418382191fd106ee2778349099e) (ReplayFast.packedGroup 6 0x60e0c181e28553256407289770a26007409784c1099232fc1e18e2b123a03944bb87a714e60e2c37182a91f510f0e20387a7084a2b345398af71f5a0f0c687442581ca1e9c4ca874b17460cbc262440792b203944bb8513003a04bc26084c90c8632fa123ccd1048d07163d386430d7e2a942038a11038a167427988c2880f1e9c53943c78b361e7a191c07307660f3a14ec29d13550b2634c9046827f0af43b3813f0f06369400c81370f260b6c501835d0b461ecc2698d3311a904fe3d9857d0286007416484af05b604fc0258c25140504fe0a1801d057a12bc09f42bd8afa2a5c6d28143003204dc2e882db0f661e4c32186b710ce280c36a8469043a0af2171c7cd087d07b609d809a815702ac05981ec85931e6c3cb83b30d8a14da03cc2830c8a01e430e424385a62ada0f3c3a908c907062158ce082ff079c77e86bd0cd9055e19187a914d6398c1648243065104be0ab891304a21e9c0bf88e1078e25b4097897f1b3a1ae451c8798825f055c4898ce711f604bc4bd80971306177c2f6417f84a238b4097897b129e257c203809719a232e44b64157812e260c12887a7025e25ec3c9897d129e055c4708c0b00a6257c4b682db07ee21e40bf857d152d055e12882e3129e1e4c4be8ce701de0f1c4b681570382109449443c784a2253c097897b012e1e9c2ef833712be25fc59083c68bbf04bc67388fb12f618e44a74245862e2a1c1cc8245141909464af807f8e6e01fc128896d130604bc4bd8bdf09a10946128892919ce04bc3d987c70eea1e4c72888d084a3177c2f288e1025e25ec67388fb062e1fd44a7897d080e2f2412889128bcb14c43d988b88bbf1cdc4b6894f00fe04bc4bd840709a2260a09fc2e502f104be3d9813f0c92323c09790371a8904fe39b813f0bbe25f209fc9810bca012c09f45e5865e208a09fc9811a66134c4a788fb0c6624a40e48143027e065c5c38cd512fd177e4c08d330c7e29bc5238bf905ea0cbc4898929050e23842e4895f1ce2071c50f819717ed16ce45e89288b4f169c153459b80ee01cc2d04593989e359a2c7c4771d561e621c3c147070e0b1a2afc5c90abe17ea2c6c4690cde1844515458594ae3d3a2c1c32d0d1915ee1aa8261079d15b606080e11d210c9e14d8a1d1d0e0c9a2b5cba712ad0b2e30782ca8a931744365867286f310c41bc45378b422c1401d423f929a18cc4b8415380ae054c11f8a20885333bc7c243b5876a10a2295caef14ba34bc01d45278b9619aa290c5d90ce1143e2e685cf01710eb615083ad0075142e687803a8a07173439043ad875a0f3a1b8c99912320bec497404d809a0dc422844f7899e04942aa44f18cf619e41f544ef92ea30fc2bf801d130113b66d589031fbe24c226dc1ab15b900b61598363005911163f6896283db11141f540298052136a016c02d03d90e5e0168029072d139601680291349138601487e080ab00b402a4487805200b43ff436780520d9a241c02d0fd511ce0148ed4819f00b406744238052108a225c02d1bf900160168029000902d60168029016901960168064855f00b401482ae889300b43dc4445805a1ed221fc02d005226da20ec02d00521f4a1ffc029005a1f3a024c02900910fe601489d287d700a43e141c38052070a1f3c029005a1f121f0ce731b0d0cfe1b48dde86372c1c6f788fc85d32634168c96915a22c6c2f2424793062564475896909762c6c5f6424382ce3a6a10cc92b11e2355c491420f86ea38f43be4203a03625120f7c5d30baa36d20dbce8d2031045608a86d681433abc050402f8f5607140174189831202e42e681b680a71eac00e832106d20a6c535839f00a634a40bd81290026028605c82c68133354c3b7405386d20faa019c737134e1cf2018c82505a2014a017cd3d007500b6016888b005e218401888830c8a00cc43f880510dd00ce01888830b9221cc016888b00662174293802f10c21a5439e886505ea0c0404c4033805e2184439802d111621bc291873d1ede18d4019887e813326cc43440338062220c2e48645005a222c00d886905f621940d886088037172432281d700362b9473f8a5c805f00b4445802f0c7621ba017c873005a222c5ec802f112600b44458031110600cc17f8309060a21a442e88650142046457d887a806721cc0168099111500be439802d111600bc430803310d20bfc0f7403390de00cc43b802f10c2080c432820f043221ca107c02d11160e941074219805a3a644454203805e21840198877005a222c012803111060c1417486f483df3a64437402f90de07bc01788650062220c439802d11161afc31a887f189a28dc43441ef83de21cc016888b0a3e00bc432803310ee00c44418b4310ba163c73b886883df00c43228882805f21cc0f7801d10f612ec016888b10de148c01784d483df00742ad887a806721cc016888b004a0862017c03111060ff42038c5310fd00b6437802d10ee00bc019851303de224c00e887b098215fc27241ef805a21dc289802f00661632016c03111061ecc53b886f03de21fc016803310c218e4101850907fe21ca101c7b310de07bc43f86390406217455088650606306a101c03111061ecc43781ef10fe09542988c0b10d22194121886105ee080a121c6472061080e31c8c1a83df07bc18b886903de0bd410188650486224c39786f48487))))) (q (q (q (ReplayFast.packedGroup 6 0x260a160c2a1075607b60f6835484d70c54150837a822709ac0b684a700750116112821f022600ec229845d00890aa61cd8c7e84d30a0c18f83d882e7040447d40998e7a006e097898102e623ec00d897b0c6e09a200dc01b05520d5c1b4895f0aca0262154c01b025e26040b988fb05fe24a414c830911c20bd43b38251058e0b1427a80a70a1e06ac214895f014210344fa814f829e036c3d681191e66393c6be850682e704bc00d82f51302257c154897b03620b04494830111c205cc0d8812f1302147c7b786270c110b0600d82a912f61d9c66881b1204e0d5c66c8098855304bc4c082a584e218d44a74271825e2604134cf6b12bd098e0ad8a08803704bc4c08913060a0bec18388fb11c204bc4948981129e09744be8805003509760978981178a253a00dc01b12f5096e31d894e826b04d41b3425583da0d32128c12f0b522602123c5a90e79091619580b7020d090652e8762838b0c7c0e240798d7e172403c423d924a015404b8932846b32c4581421987660ec401d86c50d0e27fc24f866f06761dea107cc690d7e29cc37684a3076907961ba829b0efa083c7fb813d030a08f20e2c1b1007e299a0b9c50f173505c605e850f1441055e1958d1481fb0f5c37783da81eb216c1bb40bb8baa174c05c8caa8153172431f817280db0c5c1cc824505da0bac1b6809b08260a940f1405580aa1e9c03680fd015209c4324865c815303f405480f51e4201540368e2b003a04bc05d8ca7015a08640b8815705b505c63ab84bb1369055e02a815700d902ee07e813f00aa01b471587a701ea00743b38a970d721e640b6878b093e05c43458d1f0d1202ec2c98a0f064e029c70b40bb8e3a17642eb8df101762d8a0b8ca97093e1e9c35c87990cd619bc2a585d9046e055c74e40fd80aa1e9c0068171152e1ae45d887fd0f32097413180fd066905c60368055001a0b6c71580f5015200740978757097605c465380ad04320a3c661898711fe355c4a94171809601b207ec6751dde0b6a036c05501ca01b402a801d025e159407e896f1966253207ec06d015203d409f8055003a04bc3ab80fd02e22e9c2b28cb3130d05c64a9801d025e12ec4a88bd7124503f6652891680db01b402a864910b101b6054813f01fa01b407e8055003a37fc09740fd91be03d4472813f1c7103d632180f503ca07140548055003a04bc3ab856502f2007436485d102e203f430f40f5838a03d402a41e59caa01520e2c1c500a905c600e83c70c3e0784160876c8207172437840fd88f6208205fc7270ff902a605480550aca007409787570ed619d408140a9815202fc29a8fd6817f3f5c02a831d017e0d5c1d287a907b20f6c141827b01fa22a205fc055003a20a409740a980aa1e9c2698055175a007409787570aca05e203fc5cb0d0a381202ac565028600ac02a872b0e123f5c5d184d30a12190c4c38bcf12a501560158ce700fe325c02a407f828600ac5d18643003204bc2c08fd70a12339c3d983170ece07942b285ad02e22f4403f818315aa38c203fc02b1746190c00c812f171a2e5a02ac2db026e04bc3d98b8d048900ae02a81430e5e00ac03f813705b600643c98c2e80ab00ac42a807e8057050c2c084bb0a7a01542b2802b046a13541fe8c090096018419780a916e602fa11acdd304d22f0a015c0550976159431f89f90cea00ac1fe84d51ba6396c5e140558aca090409782471f2a09442b281430b021d9c0f2878504aa194c689825709761ecc02a8951130e147461d87a1087e1f9c67e8681046a1dba02acd130b02095c25d8cb31062254c2db87a1083a01546e987c7178509564098cb31ec5091e0a1876703ca15941234251924632cc49542478f66190c63c81790cea339c35b88670df2096c6c581e1031619ba120c0190f2604dc16d8443028624243978240838f1604643411f8ba23602036c9111b062422030c7b31045013e08f834e8013132402780610012297c123400980c2002415081c700da0954257400980c2071c18e8251008201b4004853101b62d144d68deb05de3ec4671406d809e0ba44b489590552268c4bb806d0e5a143443c8dd5132a1064544425180c2013c5928247932a071c174895912d20aa46b888791af625da0e3c2e9038e091a027c95912d2013c4bb850d05520ba4261404f809e241417481c71af6091a027c061038e26340f4804105a2065c7cd8299062209444bb8793009e303c1d3425192d20aa41748251097625644d1850d1d621e4c4ca42d1838e26344ac863905a10ba600c82a9038e01846738341026e0b6c4d18d2d04aa0edc4bb4061855224cc25884c50a62018409b8d6305b5018625884c5055214c47b48977038e26344ac8ce7120a18e44b4806110f210644ca87930c863e6c58482e8898b071c4c689691266339c48288eb0c2a13ca258c4c509620cbc3d986430ea113ce48e84c98f2613164b489590a3a25a415480190987094425d81c7131a25646688bce896324cc4758969038e26340038c8b120a185448e448d891a0ffc25844af85522aea212c4a305de05b43b941c7838e10944ca864909a6339c3d98933120a1d2c19784c2884b1bdc0e3c64919ce10942e48793095e134c0e38a1f032e1a6a257c4250a623232212c6491cb60aa432488eb147a24744b4801919a237d403f44079f9a3a421e1c2611765) (ReplayFast.packedGroup 6 0x12c51e8793001211144b086270032258c01e814301ee1cac5618b7f026e003416d84870f1100f60038c8b005e14d2003c0070fea3234197853501ca025c0048055000e1ecc4878143007a2fe44b0800d05b60d74144803f11ba03a423a88f706060aca01ec00d05b60c5c19681bb047900b612d8c68800f006401680a9017614245e18007080a38b401e40078a122f0c1978a5319a20024054890f0176258c00682db018e11b40a1872b000e325a063c00d05b60d7409b80c6805b02a448780bb026e003416d802d012e0024668835d02ea11b406341758152243c11c8962805b02a405d8963005a09c201ec0a9001a07d2016c90f0426003416d823908da38b42c1817511ba23dc319803d060612b4269823d18221ccc0e6802d03e607c40ce84828473003416d81430e56339c04640bb92c602ec109c0a9129504de00682db0e6e1d943af8136827316e429241378036007412340c7815a1dc205dcdd3103e25746dc8be0810b007400d406d8e3a02ea030c38d103900b614780c705b1003639b806d047a00b4030800d1e42339c042897112e623e40e4823f05ae091c19486a717c5021604b800900aa339c47b809700120154030896300da08f404b800900aa00b44b280851295047e0c2823882070b8c109402b803a33f400d400d84ba0184016806d012e00340048143005634ea067c633170d018603080a980aa09c2030c0a9019e025c004813719a2050c07b806d0f2608f4397802d12ca0b94642896100c22bac08140cf873e1ea455740a98f26252c03687d111ee00b44b2890f015225842dc8639194602b4138402d826e006c036823d012e002402a87570fa223dc0678733023e258409c890f08ea0a1c17b8875005a050a08fc097001201543e885cb0d0a21d40a1811f0d4e19b410c821f009606d466a411f812e002402a806d019e08f4399813700361d5c07b8784819f025c00480550fa204dc036823d12c60af40a1872f01ee033c31f811f1aea18fc2e88c611a460f0c7458672819f04dc04b800900aa258c15e814301ee01b411e872f00361d5c5768097001201544b180cf057b1b2419440cf812e002402a896312c201b43e882ef00e6078419382bd026e23dc11e8139121e0bdc1438475003633440a182b306c6033a193c5d11c9e068c35b8f4885df025c00480550fa204dc00d875719a201b41778c150fe50bbe2e8803b03c2190c42540cf92ba20d44a58dd305de0e4c1ca80ce85df1cd43ab87888273025c00480550fa204dc14d83691a06171c2138cf7069a0cfc80581390252105c05c42e9878620841a842a5879e026c02b813b17fd0a8e0c581ed19fd09c604b800880db04dc138825d0542251c3d9806c84e3025c09b8009003633443ab84d302f1097604b800900aa1f42128c2db1289091e0a189a08433176454f4003861e0a6400184f51d1d04be2e785c90a1e1cec1878406806b1ae43d182190f31006e174825d12fa094401a896d04b6261413882a3054a05b400d8039125222f4123893c8037094415182a504ba25f401a896d04b604bc4c0801b004a325c49e836f1cb2225441f42a584ba25f4128803512da096c2d28431094e10d2151c25d12fa094401a896d04b604bc4c0801b122625ec3d882a50b4a0a8c168c2830c8a343a152c7b104ba25f4128803512da096c4c2827102da058415282831a420f7c1b7831305dd0a9609789810036244c151cb4b11f5096e72f87fc806b094412e897d025e260400d891309be14542cf803504b50946138825d12fa04bc4c0801b122631a44c2825105a20c1447d825d12fa210c0978981004a32a43538c4d054a25ea128c251025e260400d825b122509c612e897d0afa31a46d282d104ba25f400d8913025e260417a82fb060a0c1c49488fb11c2075c06d82a30a0a393c799850684b72d6c4944247868a1ec41b7877d080634c44e3817701fd07963d8836f073e281c3cc8e9b1a421b74682417386de1e941cf8e630f32198474d41718f4a17a204cc5390cd5006e09789810132260c00d82468133026419a897e8133096c097898103ca26a404c8173125205c43ec88e082e705cc1bf8627025e26040a588fb0c6e04244bd4099825e26040f289a90131096e0f2812f1f462602017c7ab005e331c3fe402f8f56399401741e584e2096c12883270ca604bc4c081e5013105c6313812f1302253c31d863511f625ec1378eb5036205c20f2c173059e079449e833b0b821afc4c2838d06810cee3d881730c4e04bc4c084350c460cec4bd81d50c6e23ea1a0c12f17b6260219dc6230c3a175421b81e083cb1ec40f28402864f096c20c894f067625f42df8e4111f60404193894e867710bc4a7825b025e260419d88fb05fe04bc636898086773abc18f8c75064f25ec0978981166a257a12dc27102e60c9c494812f1302075c12d88fa864f24a414c83270646378c31387ef06f205ce097898112fa18a4318817312f50c9e4948069064e238219ac37f1a610c9e09789810a5a3dba191c30b1db50c7672782271ccd0c4609d801285df16cc49e40bf82ce0c8a01ac12f13020bbc05f89a9013204bc4c082ef017e26a439e82ef017e0bd418888fb03ae0e943d2803502d608d2188c12f13020c14184891311c20e943d28235053232ba177cc6905d3260c00d82d1825e091c4c040998132)) (q (ReplayFast.packedGroup 6 0x10d431e80f4809700343b740278d0a1252008c011075e0a8400e802700e6012c17981d904c2077c1a68355035204ec094404b804e01dc00883af0542007400682c104c20884035804b0e820134668804f02f200441508b851ead013e17a830d17f901360038011003a006c4cf8b0b19f9012e013801d00ee0ebc16082650151009e15083af01460d3c1ab8011012e0a8400e83af004e0134151806b05ea012c0c98721009e004405b809b007502de7708bfc81470a8400e83af004e0134151804b03261c840c281630af21b1478287fd189d013e1d78b610632357c78282a1003a0a8c0258193030a013c04dc0e3189d025e0038274809f1b142bc404d879e013c12a40279c8a0a841d782f3004e1c840c786a503c5009e00382a1075e0bb417a82f30022009c0f18cff06ae2ff413a402785420ebc00e8ccd079e028c026822b069a04ec013404d875e3334150801d00ae009e09480bf0d7e3c12008c02705420ebc179801119fe22c41308d1b0456016c02b823705420ebc179809b0402165c38d85cd009a00ec3628f0509321bf2008c097002102a62cd8f048137078c35f84350c7a3c1425187771da5025e1ab800d003a3892013c3af0542007401381ed0699009e01383af0542007402782651e0a166c07084f90b9a0b82027c3cf0456015c04d4027875e0a8400e804b0442009a025cef50151009e0138f050096038c756404b800e009c78286bf1ba63e04150801d075e0a8c03582f5018a1cf4003801d003625d42778c44804f0a8400e83af054601ac0b587fd062a039a008c007075e0a8400e801b133e009400880271e0a012c054822103161ff420d82f280970ebc150804f05e615ec15083af009e0bcc0138f050022266c00e804b04c20d3409d81290146001c4cf82a103a624141d782f303be265431881bf004a166c04b8419161d025e00382a1075e0bb417a8ae3133d012e15083af009e009c78280110076128c24c8097069a04ec21a8acb0095025e0138f05002200ec24c82a1075e013c00e822b1a36015c0258129014611ba027c3af0542007415283af003a01dc160826100d60bd404b402780220ebc150804f016e02ec01383ce8177007404d80570276330445840b7875e0a8478c82f2809f00441d782a1003a013c054c34d06220d52027c01104ca3ab2008c3af003a01d4039801102d6058c1608f051e860eb408f81930db61b7c2fd4011875e0a8417980111e0a1ddc0b38b8e8023001c15083af05e606fc4cf802513361a9c0088451039e333448289950c622f8a008c0750542005c05f87ab1e8500360068191003a3e5a006c00d1d6e1ae40084019854e013a008c007001a006c3ab899f002200644c640558cda0114335404b85da0bcc0f1820103fa1bf201ec0b7014900460068115007a172c33682251d6e012c3fe80108097003475b8115073e30d2008c007001a006c3ab899f022a3adc01e85cb0cda0044335804514d62474112804b12660bec019404b873e0b3c1508f0503fe2a345bc8d64807b1a14003800d00361d5c4c6899f003320144ac4011801a04546a4800d1d6e0e7c08a400d803a12a40068011054e049411385d9003219cc66b845f0551006600e84a900960032008c01d0952003409180111ce637b2008c4cd08c2175c00e84a9001a048c08e805d0022153c73989ec80230074254800d023a150c00c400d803a003401e8753048e133423080a90aa90036003801d09520a9c02a801110220d3c1a98d4f043e133c14f80c300761f5c4d380bb0019030e267816d02d2155c6d080a48177007425482a70022353c267829f0ea6091c054c0c30a3625aa008c0110ea600740754097800e267c04b873c8023015400e84a91dc6116450e80970021015600e84a9054e015422f866905520d5202ac01d095201542ab8553099e089c29086ab1a9d015600e84a9054e129c23c84cf09ee15640898355044a223457e80a500aa1d4c075403d807a025e003899f0a3e25a2025c1231ce5003601e801d0952003409285471439003600e84a9007a0a9c0258149028e353c00681ea809700742548011044e17641de403d802e004423085d7003a12a408e812307c1006668f8410802300742548019001a133c52c85550552116423082a70bc100364b4801d0952004401e800d055100f6003801d09520a9c267899f13860d542f0891d044a11dc34a855711d6223439d80a912ed004600e84a90bae1184530809702d60aa406380108033012c00c80a70ab21c3c26b89688033133c00e84a9007a012c4b4801d0952175c2308a61012e0aa400c80c7111a02ec4bb40c7844a405c24284148033007425480970552298400c8355044a223205dc007133e0a6c150891d01532d744994019800e012c2678977003a12a4387899f004a0294530809705520d3c11d8018812f00740064055800e25a44cf8977014e2312025c4cf003a12a42aa845908c20a9c771829e807b0a9c0524019899e15f42a084e308322a742d380a4801b001c75b84a913463dc44cf80771f4a003400c8ed71f45006600389a31ee23adc248899f095201dc00684cf08be155c4d484a31f4a2634003899f16122e444ca400d899e22343eb8a810bae0492004c6c70075001e003800d012e1ecc3c980091816006402a813f103e4082006c0a90426001c09b8835012e) (q (ReplayFast.packedGroup 6 0x3c41cd8073018e19d40138085048e2e0405b8399062a0a1481e80910c7a0bb416c80d2804f19d41d780a30ab603c45c08dd303be02dc16780ef0e161c5c38a87110022091c0138ddd0527095c158822309c10a46313863d076503c605180f101860a1c04d81d90cea0cfc567839b00e60da404b83c705220ef4142802f08de091c00383b685230a1c04d80c707360a4c148828500e60214123846f01222dcc2be85890b0e2334195839305390f1e051828701360da404b83c709120ef21e3c0a3017e15945e1871713f50cfe04b80f101860a1c04d8675078e0afc051833f05c20ef21e3c0f101860764143809b06d219d41e382bf017d0f1e1cd828701360a4c148828500e6031c3b3833f010a091c237809116e616242c388cd07160e4c60b829d8052402c1f1829d02490ef605b81df1b0503c61cd8073077a03c41e340fb83be2dca078c30b017e2f0c1ed80fb012e1c2c05180871c9e02dc0ef80f081f72f0c1858c770122040404380fb067b31dc19e856c81f702dc0ef80fb01750f6e2b280a2878f0ef404d80bf012e1c5c71f80a2877b19d41d782510512026c185837f0efe15640518bc3200d0ede385871118a90c6609283190a050d361cc834d01161d0c1ec8cff0dc10ed6188805c823f33dc635811e8767102c04843b18a1237ac6e943af8f6234121d6c7b106de0e1477c87810d8220621cdc5dd03220e6c05143ab861a0bbc01d439b8cea0e9c25d855b07350e9e3d8839e87430bd41818b45012d0e7e3bd87790622295a1cdce0f01750e163d8819486f31d6c51140af8ace02ba1bbc0c501b620b405b4371919a02421a9c32d1fda006a1a8c51d01750d1e0ec8718844f1b4c21a84a30f3905261d28f29074a05220d2c42d086905d62ea85d305320c3c39d8ef300d9052600e807905323c9447781490b9205d20a4c079003a1afc0a4879e82eb0644056822703490526792829902ea052430e853f0e420fcc21941498c7a02b40a4417585320c3c1bd853f02ea189c31e8f6f03210cbe1e181e10cda19cc00b8693093e0cba178c025163905863d18347187901e63d58161013624342948805178a1cf448a891700f207aa0b0c09b005e26a47b7873d0c4e0584527418d82ce00ea0b0c09b0b360bd43d58161093a07ac14181e70a1505863d5859b074a0d442d08afd02c20bc417683df031a0a0c53981e286a30e943d5838484831dcc120406d8b9201b21a4c5d503ba1ce2133c06904ce04620a7c017029d03fe25d84d880af015c07f405584320152107c7a3041d0af657c82bc825f173409741e5805e07921a2c53d0b490d0629e8576802714f4009433f8a7a15d219dc53d189d0cbe29e8462825714f4095401b8aaa006a196c54f00350cae2a8801a8243048400d4125824a006a08dc11b00350ca622d801a864f15cc00d4117822e006a08ec11d0035048e091801a8633151400d431788aa006a188c57100350c362ca801a85ef117c00d42ef8b22006a175c46100350b9622c801a85c7133c00d42e1898e006a16dc767001a345a025c7670095053e187814e85b3005c2af42238e5a088a16bc07710190b062b48486846b0e9411a4149899602fa07fc14901fd082e060820a807b393c01e40ab80b6161200fc01f01550af6626846a8047008c27242bb874235aa097ceaf025d09ae3f7826a8383175c0e042a58ba63d22151c7ab06910a7e18587ba84eb174469b42718c822b92132c5d10d99044e18c811284c31afc3b1425d8576091a0ddc01d0375096e2e486ce84b334fc05b42558f7e094211fcf0304a108f62f780ba8477400c03942398a9a028a11bcfd9048d089e76b80be8443364c123421387d23c2a033c06701cd07f652e81fc8227036c1178e4f0225082600e80108407154c00d411383ae3bcc178871d018210bc7a481130a0d08062ab801a83ff2f1448641fd8c8a075c3768723156a0fd438e820a83eb17342e780e083e700344998b3b0ed500f6784803c83e30bac1858313192d023e45e80c2800f001c04741ed800e0dc20f5c00709d9077e00384ee83b3001c10141d3800e337a014c0070051073600388268377001c5d041a9800e202a0cec0070dcd06460038b0a831f001c6784185800e3f4a0bac0070ca1058e0038fda8287001c7a3413f800e3f2209dc0071f8504de0038a148253001c2884115800e3c7207bc0071f0103d600387f081d7001c59b40e9800e14ca073c00712050396003884c818f001c4cc40c3800e24c205fc007133d02ee0038956816f001c4ba40a9800e14ea051c00712cd026e003891a812f001c4744091800e264a039c007131501ae104832b007d013e19c83a114ca325a026c25709c100d60038975000e15aa013cc450982024438c401d90ea001c0138035009e262c02689930b6e007400d802f12ea130435c88371e3a00341f740358d7200d43d18687087627741c0858f14ad013e026802f1352009c00e801b1716013c245857f172225c2027c04d005e26a435c87ab004e007400d855d1ede189c76c82831b19013601787ab0d721e444358ef70b4101160038931180225d2013c04d004e1ae434282190b9619ac022801d073e1eac2238a6b186a13ec20f404d8b961ae4342866b004e362c12c86270c2e172c35c86850cd600bc0038957003a006c4ba84ef0982013475d8992809b) (ReplayFast.packedGroup 6 0x8dc34b8acb017e025c33a81f702fa0a0c33a821198260f5a0fbc2a900f609420f9c697017e021433a8cfc836b05ec59680d904923f040b741af983e094206fc0df05c5055e1c181568333045c34b8acb0d321a140cc8143046e07b400681eb0c960a0c08b81af093a0bec0da81c9036706cc11e41b582fa08dc08b82f512222a3c6a0838b12163b8c1eb41b3978a245a0d7c00d05ea026c17c809702fa06bc07081c906e106be1c5838d07ae3b8c12841998cea021403c82fb19fa02fa08bc1eb018612740cc82830c96045c49a80850f56079c00486750d2e33f449940098f560a0c74a849b0011045e0f581990c960a0c4158909035e24cc0d981170d4e1bf40f9892d036a07e425a814d107a0f9c0f641b5836607ac0cc864b0506045c35386fd092e0af208bc1b3047a030c0d7893303d6066424e82f5036a337408b41b5818612740bd81b3047a06640f581f7036a07e6055803a83ef06bc49981eb0332192c0f9892d039231f412c41f3847a2f1406141c385ee19aa08bc0c3001a192c14183d703860d6c08b81b50393172457741c3954e030a08bc0c30afa0d6c2c08117036b2f14496411785c2192c2e488c9007603640b785070246045c2178ee900ba103c2ed41b3835e19d40f941af83d606643258283047a030c24e87b10d2e062424d80c31b92378431785c9125906ae402823a833308ec11e88050185063e0bd8a5c83131ec41418e4d0d3a2afc52b8156830f0ab4182806682a70aa41a7414fa07e31441764149945a094208cc8790145041e00b85d3085e393c1fd40fb8b9218f429540cf89762fba01ac2f9012d00160a1802f0229000e0018247000a0244042802f006900563d5871d0b9a173c017823507e2078c00a402793d202da002c39b00e6172400182470cea001431e8c9f04c21afc21a8027092e3782013c1530dfa07dc36c4015806e0bca002c39b00e6000c1238675055a052412d85c90c7a327c13086bf035620840f0822704be2f4a001c39b00e619d400280030136005401381ab193d00561cd80050006026c03980150cea0a6475780478b9218f427e85f8804f0e6c05180050006026c013867500e602042e4863d0bf20ff45138bc7016d009e33a85590aca02fc1bf877e80070e6c0398783004e094400285c9018e000c31e80cf15de011c0a1852b0542063c0718ccd1d05011e002839b00e618f42e480c7000600540138251019e028c02384b70976068c43e8881061a14aa023c0730c7a172406780470afa160444082e10345011e3ad8046819f1e0c051875b016e077c09d84b9008f1e1432a8718804f00541cd8073000a028c3c180c701ca023409d8143019e011c2b284710ace009a067c2ad0b9208c433d80bf107e18f429581b50db2061c6f14047800a0e6c039863d073601cc0028675008e309405f40478b9217e43d88358807305f41224015873601cc3c18005001619d405180c7019e005405b81df1ba612e403986750c8217243ad85f907fa04643c1800b15d60e1200ac38b015619042e48aef007200ec061838d04a203ec2fd8641008e074405585c915de00ec141825b03f207ec228842f1b1e02a4596817b01b20db400a810681f719042e48621085e01ac0d3845080d70a0c0358070801719042e4813b028609c40eb800b0a55033e3ad80cf01c1002e071800a81c3077c3c440cf850601cc33a86410b922bbc64086a717a502ae32085c90d86075413c86230dfa084c2fc40058cea0e6c0398003019e053c00280c7012203ec17080e106de1dfc193831100ba06bc13980ab0756086c4e881890e3a0c641a741898e4217fc1a58fef040103861cd80730006033c0a780c70146024407d82e1000a336404d80bf0312030c150839906260bb43038b6103ea038c07083ab079e00ec194811d08560cb460283fa83131d6c07288cd0f42344c1c983ff06ca13c2002c2510006053c0638007014602443c1813f036612fc25e8b73119a161c2c485bf0eb60e3c00280290faa0844226414f818e02442df8783027e0de405140cf829e039c06380910f0604fc001839b00e606240d98b7304a2028c25f80e50b0e12f42c481c301f62e0404b8399019e21b42be84bd097e12dc15080e508320f9467587f918ba112404d83a103322fda0d9c5bf0eb61c620c4c0e7018e024406181c9170e024407386330175053e06380070eb6053c063800301460e6c0398783027e325c18580910b7e1e0c09f875b0532061438c84b714020cf20a7c9bf0185040e1278102823302fc2b284d481e30c9c1da40d385c211ba029c28704a200440614049861e0b9a013c04910121a0a001c70b0e2e1c441cd8073018e03c407780a3004e09440ec8297051e0a2404d8003017e1594029808101a602dc0ef8c39018a2af4149824681a70a2404d870b05460464123838b14d102061a880a280a702fc0518351010a091c2b2828901360a3c14b80ef0e160a14388880306ee0ac4026811904ce0b841d58069195e0e2c78d8370809b1c2c38b8711016e077c02684e6800707641288289013604bc18a80a3050a0dfc79780810006315c05381ab014210340a780b71ba6014c171831706220d4a029c55b1775009e01380c3050e026c1cd807301e22b740d9832106d20a141638cd9031219d426d80a11c4610342fc80e7018e014c1488246804f)))) (q (q (ReplayFast.packedGroup 6 0x191454d81bf0bce065c03541f98f621adc343819480c31d7c03041f798d2397c3d280850d92174477b832f204a00ea0f9c32102fa02f40884133826601920f6c7ef029d049609281eb8fde0dea092c5d1084e12840928df083a30e6473741c985d608020e1c61300cd05be04885bf004d047e5638375053605bc55f8ff7027a047a055c21d015622920d9c6b70ec506a62b1834281c70b8406980fb01820c340718a70831306244b041a790661cf20c6cc1d1ed50626402894a83032b1c54c80f082df0dd43bd416d9db23e7a0b2c5d304fd056642888f682af2d0c47641238832374c688401b85ca006c018c031024639ca0a2c2b911b1049644c8548822f15fc2c0897881d72bd44c740d582b23242066ca250145018e061878302863394128405b85ee0cb202cc01700ee113c1154035815a3a941234031823a05346c481248057016c6e980d500b6077c0188085046e045401586a7006a03e40068784806b00ac35380d500b6077c0188085046e04545fd81ec8057035405d806300b6077c0188085046e045405b802b022e07ac01a81ed00b202440038421019a13aa02cc75b00060e1405f8bbf014500d606a802b03d600d404885f316cd00d6018808501aa02ec02d81df046e045405b802b006a045c0f582f50c06108402c86270c9608ec12184ea80c7016c6e981eb01d605143258062828b00c404280d50e1a016c0ef8237022a2baa031c0d5005607ac14186fd1b1603ac0ab80bb0e2616d402d81df0062021411b8115016e045c17a866b03da16fc2e285c301220514273818105c6018c196801b049a12640c640eb8b6a035401581eb047607342db80eb012217cc33541578ab200ac01880850e1a035402d81df046e04540f5828300710336169860c8063035402d81eb006a00ac01880bf01f207b40668761022a045c04d8287004d033605f87b101f20a0c0e685bf0c960244624818909363f12018c05b022a07ac08b80d501360a1c01580350eae002411b80b71ba600c2004c283003a1eac0f380090c960734013405b805e035417a81eb006a00ac0668ab9012203e405f800d028608dc04d80e5022e016c02c864b04761e842b482db01fa344c21f8e3307f1053617585d70cd503f61c98aaa80b30a0c02c86fc80b703e43538e730d7629240bd80d904a20aa402d816f024616040d4405b8afa06a202cc2831b1603f402c805b0966055c1288a490d4e05320abc2830552053473986e508c905363378d871dfa172c23f820681fb362c50586e50cde3bf41038527102d03360a1823701aa00ac01a81eb05ea055c0b283ad017e03340a686a714ba1b0c0e380d9073a0eac07e414d85ea07ac01a802b02ae059406683ad01aa02fc3228003046e0a0c37e810505520842082c43102990336322828302f629740ca86fd06620f541e582a7019a126416e8345024a0d3a066c64514ba1bf40ed8729019a10c46db810503f2016c75c416583d600d4015815701aa000c128816d032a063c0b2416d81361ec403d80be82cb045c11b80d504a20e340f580350056055c32281ed0eb6050c14181950e06282c37486a714ba362c23e816d02ca39b41014157846e035408b8007034e055a0d5c7b1077e3a841dc878110320b7a0d3c0d503d60a0c17a81a7111202fa0d3c23701aa000c0ccc3db18f105a663e80b682af29241284145834e0744103412d84fa0dac10f824a81fb048c0b740df8fe6174410c866b05ee0bac17282a900763b8c00c40d5822e0bec096890b01fa037c1ab81eb005600d417a828301aa0aa45968a5d007607e40ea8277102e01c206ac1eb01fa1914141811705f60514501823d0a52037c1ab802b05ea1b0437e84ab01aa33cc1eb40d5822e0bec0a2891100f2247c06a800d15b1051608b82fb025a242c07e802b006a07ac0a2839d055210c4141864514ba1bf40a6c4990e51051e2e886cb0385051611e852903d603f406f8357005600d40a28b2d0c8a3dbc5bb81c903f1051614181ea825b08f40d580fd022e0bec0f58079123e035448e823901be0d5c17a82830056191428f8565025a17246f089c90df904b619986c11d421bf41eb84ab1a3103560f5802b022e0bec17a80d481fb045c17d81b281db19ac07682e500b9037e11c81eb022e0bec01582f501aa0034725891c81ab0a0c03c891f0f62222428b839e80731e145e685aa805700ac01c823b100a08f2015c1eb006a032c33a80bf005607ac01a80cb017e19d411b8ea5047102d61c983950169033606a87550a01032e1418abf0f62055a01ac117093a00d404d4063819a032c01440398d0a07dc0f5811703e60bec03c891f093a00940cc867505ea38a4141864b0d2e2b2c48e817d047200e403183d701fa0514485810b071a30c4501875501a9018e0be864b00f2247c120816902ca05b408581471926037c195403983d6045c0cc81f3093a0bec03c81f7123e38a434b891d159604b434c81ed0d5e1ab41808213007605340328039047a08e429181eb05061274074856516d206d201ccab30b922b2c32586a702d205b4074872906621c8c03181fb0071084e0f981eb022e0bec03c81f7123e38a43538af883ef07dc0f9811705f601e448f82f5093a0e2c1c6890b01fb2b2c0be836d01f907de08b81f305f601e448f869713c107ce0cc811703d60bd404d82f903e6) (q (ReplayFast.packedGroup 6 0x342023c0050512014a022c0090e31008e15b84bf00461372021c00906c900a600480b70972091c09f80910b6e2e7c1118043030a12e4072828705160a34211802909d2100468684e0808700241294031823a347c0184017800606ba00ac639002606844178dfb0b7a16ec021801e802719fc5f3400f81be068c1e482eb020d00361418645166500260068005800a003c01280570011003e002813f005e03da002c00f01f201ac0078013008a07640658017002a0dfc00287b10d2e1e046248047164d011602f8017801e03e400780a3002a004c0028017010a28c401784bb157e077c6e98e9f0089005e00781cd018e091c3ad800f0146004c00a806b00c612ec1a3400f802a0dfc009800500d6005c3c18a31005e311c55f89a915063a7c6cd8083019a23e400788d2819b0014009801500d6018c00b802f06fe311c5188abf1d3e366c04189a9028a0a3c0668f2907161d747df4083935223c4427892a802f00540848013002a20cc031806b000a005c48388f1055623ca00bc01705fe213c0414063866a1ec408f40179256178c4924015802a005c07c80c6802f018c00b80850ec2005404d801301860a1c002802f0d2e1c940b74063802a001403181288197032c0634063802e017e3d886971a09005e00a80a30136001400980c300e6005c04287a50976017c0fb833702e6024405b8be904a1017e00a80730136004c0618287018e07940798250802f005407c8015048e028c04d80130186031c0e6806b0eb6033a00ac8330f62018c34b8d05000a005c0318697002600ac002801502e2311c52b8381090220542fc8eb30c01005600a80630f621a5c682806b000a017c62483fd16be25aa041c0f1131d018e009802b000a018c4d48083019a397c6348f290d7e0ea42d084a3102a119a066ced90e7d020e009802b000a020c03189a90029018e009802b000a018c28f815912c1018e0178013005600140418015802600ac247401380260a6418587b1030220ec15f8387090a0d02009c015002601ac04d87b10d2e3414128828900c6031c02b80cb812216fc066401580261ec434b8d05000a005400bc0791b09005600980cb0f621a5c00b87b10d2e3414035800500be0e940b88c47002a295c240821706763032065c7b100261a5c682800502c2361400981610f621a5c682800500ae017a031c7b1000a28fc21d8ab114ad017e0c3805f120e265c7c9859880bf1e3c4798255128218c457340578d2e1ec400bc63d0b920d6462440138f620014004801700be018c1b7839910e20a840e88b8100d6056c40b8bc3038605dc1ee82810456064c67f8de30af2004c02b8f7b0dd62bbc0b6405f80be018e00b8161001200146c2818700c6020e4c789071f26213a031c78f127e23cc12a868e805b14245e183b1135a036c18a84251bb5005e3d8802d002e0dbc1cc8871054207440df831500a2056c179817707ba062c3704017801226a43d88005002e0e9403c8a73030e05b2016c009003a017c00bc005192e242c49d8939030e2a12004c08300e500160028009022a04ec10780f68013002434b864b1c9a0a0c0fc4009800a00b400b8009016e25bc493891112ba33144a64017837a057a004c02d0f62001401580091352005c0318c691e520b4475e4063983a1cfa00bc02d002e01ac03184c1131e24d44ce891f050e04e2004c017005a01ac03184c1000a091c0ef80c70136030c3b082871ba60114065800880c7001400e81bb12d6265c08b904e805b005c1418005062603d44bc8017000a0a0c18980f5048e263c06a89970c5201ac7b084c100c6329c016896b0206256a016c02d0b82130406e871881eb1ec461e83a519ea08d2031c2830f6203e419a801d00c625ac48f898f1ce609741d1846502ad005e3c180f502be00ac00b80050065057e14187b106fe0c7c53182691a9a22240af8abf0355040e1bf8a3481ab0c4c141864501a903d600b800513523714189828301ab1ec406a8a570d3a3fc43bc40d58f620eea031c687005a0a0c3d886ff1b1627ac768871d0bb234c415d8381045100b6189836f07320f4200bc0f900e6073400b80d50122030c00280b701461ec40ef802d0d4e06540658d83012d00b600281df01aa024407c80c70eb6000c3d88063023e00b406583ac81ab001407c80c70eb6000c3d886a903be018c1d7811f019600b200bc07305061ec40f4831301aa024407a8071086e082c0fe801707463b3c1ec40d5800a02dc07c80c70d5226f405d402d8186026c015802c8193077c43c402d8eb602dc04b80c9050e028c79f80b1097227cc32c80d5071a211c15b82b50466040a002c02d05060014017813f0c8a044a016c283037200b434b864b1c9a07e63d88697141611f480f41b98f6210da016c02d03f200b410181b9005e081c108898f12b60e444b54211805a03e460e883315cd081e06583a683f3307430b41b9805a00bc0fc81b9048d07e60fc8bc3005a080c60e8ae68407329c03980bb0146000c611809083f300b407c8c1d17862b9a0dfc36f069906e648f895b11da14bc4cb402d8c8a0a0c089802b034e00b2078c92b055624fa035c7b101e100b61418645022600ac0fc802d00e6026c123819d0006073406181b901960eb403541b981461ec404b8dff01e30e7c34f8abf01e22c42089c313022606e2035c251071a) (ReplayFast.packedGroup 6 0x25c44a98c9b09a210f45ca402f805e3dba016c00b05ea00ac0c3802d003603a401e86850b96192c1418399013239cc06b817b1cfe043c0fd85fa807b00b400581870c9601fa013c13f004e26a47b78053100600bc4b889531eca264463e81390d5a10743ef80930882215c09985b0805f18bc4a6903d12a900b600d89a91859009e05980cd110a02d200dc00b00560bd4013809b001e00bc04b830301ce0a0c01e8e4f008e006c15087d1005a02c402c401b804e003c017801b008f002c015809b012e0c0c07380bf008e08fc22180a2805f003c013809b001600ac01780bf1702124c128402f85ea091c09f8b81009e0944017808c809f036c5c0804f04a1009e013816c807b073c10240278016009c183803d11c9011e1cc816e807b002c1838bc511b5009e0b6800b027e00ac5c080db004e003c17a8187005e00f40b080cc807b157401e811f128100f62ae8c2502b500be1178e4f0506192c06d83ab0a0e00bc3f784a50856125c06086fd1596046c01e402f845e393c06d83ab0a0e22b4141864b188236b4215832d0076228416481b4804f00ac19c804f030e242a005c00b010a007403c8027004a000c0178115000a01aa019caef0f560202013c00b00f2003c0178033016e02140ef80270d7e048c21a4027810a00740638047012216fc013408185ae058c3fe879c805f00bc0054065817e000c0324033801600bc019406b817e0196128855d184101663de80be80a7250431789368047075410640158c6218bc47a400b802a04fc00780250016008c02980be804700540a1813b027e038c007401b817e157409b4015834e008c0078015017e006c029c0430071006e05f8283003600e60018cfc8047069c05f80a3048e003c00a8023008600e2011c0bf0146003c01180388087087444a8c6e80471adc34280df015631ba00dc63d0b921adc0af4015801e006c64b81a70136091c05180bf010200e412886850b9602fc2b280910292014c06180f30086016401180b701c2005463e40598b0204e42d68dff00c9008e170803100b20db477180ed05ca1af4011405985c2016407e405382920b3c029858101aa04e41cb80f90b5901660a9827b0755006e0d38247014602fc04d800f010201ac00d803980063a9200dc283017e192c2e5868500b2030c14380390036077c07080ef002b0e2c3538014807316042b2803880371a142e582e101fa0d5c77182b30036065c240860081fb0b8401881531a9e0bbc1d5817f05521af413640598d0a0a0c05f85650c9601640ef803880d702fc2b2813680a7172c3428399054200c400a835508261a9c33482e300a603ba00ac031082619b433580ed029a089417b836d00290166342812d0b960e6407e806b18820c7425080591dc505be1708e4501fa01ac62081f51dc60ca4215840d07f501ae1cc8b8100d5054e018820105d60bdc153815282db07fc48b4161978a02d20afc6850131056e5e2893682b300740a841578582035203dc07b017d03f61508e450576314200cc5d1141a0ba43128275054a3c8c15480188013002407e40278012009a01cc0090071038600480e0802300245624005800a00420aac00909190546004817880030014000414980121e820a2c009044504e6004825681ff001407f4129800a3ffa093c0050711047e0028126823b00140c84117800a2eaa084c0051ed1041e0028f9c8207001477440f98012054207bc0051c8d03d60048b9e81e7002468940f180122a3a077c0090f090376004878681ab00243c440d1800a24ca05fc005017d033e00288ea819b00144ca40cb800a268a05ac00512b102ce0028976815b00144c6408380121daa031c0090ee1017e002890480a715f4100402980620d3c63582a907560bdc10040238756080200fc67500a602b200bc675151602b200ac0190075003e0028009001e00ac02f80bf0146159404d8015003a082400b4015800a003c01582cf00be02fc0518565013601cc1238015012204fc05d851d003e008c04b8b81026d008e00280bf0aca2fd200fc005001202fc0ef80b709722e7c221878904ae088c1cb4015801e00ac02f80a300e6067405a400f800a017c05f80a30aca01cc05d851d001e29d4042400f800a017c05180bb0a3a02fc2b2809b00e603940078091027e18ac1fb802909be00540618287179e12fc25e801f0045005600280bf07ee19fc2db862b081214742b280e50166010c5e7808307d6025c2258b8103360522007c00500be091c051819d017e159404d8073016a050c061800f002a00d66cf8ab8802b00140048179017d004e26880b6801f001405180bf0086091c05d851d033a01cc073808d0c72004c00a8251006a018c25b84bb0ba21adc00740b5800a02ec28e80bf0aca026c26880b7001a02cc38484d4801b0c4c00640b3848e039c0468bc904a22e0404b4023800a002405f85650ede0d8c021802300e5020e0028009017e1594077876f06ae0d74128839900d7098c5064035800a00d405f4063800a002412380bf01ca077c05b84b91036370c05a878880bf06240d382f50056017c48a8951030e00345e2898680bf069c01582f500be061c0c6800d801a00fc0eb81fd074639fa02fc8051219015e32286bf0f560a0c7d3870109321e5a029c6b701bd007e05880b30cfe19f41fc801f0fba072c5d482d502aa))) (q (ReplayFast.packedGroup 6 0x7e0a88014803700040488247027e094400f80c30002028c1c688030292037435983ff0002005403985690002005400b807300360d7c1f5401f802a005c0008251012201cc2db8247027e0b3c05185650046039c0cf801f016e374c0ef84b9008a03d44018139052e0a5415780af0099007e00080150046028c2b28151007a00ac00f806300f61fbc02e87db00ad008e00080a300e6024405d83f7023a008c06480b6804700ac15d807b003f1aec02d40178002039200ac0bf0003005430b8001003e00fc02f863b0169005600a80170046366c0214023804a008c00bc001007e005a012c001004a005401e804100d2013c0db8a8680ab0e2c078400b8ba2009402a8219001500165ea800480e305d4002406d80da0012037c691000901ae165800480d31464002406782020012032c9c30009018e3d6800480bb0a7c0024059813a001202bc09500090036006836680a33bc4002404f810e0012023c00d08e501061b98004807f3364002403d8616001201dc37d000900b605e800480570a640024029859a0012012c369000900861908004802b001400f83210002388c14d8369058e136c05c840d18ae1a6462480150c2d007e0118059002f00043e88617009e307400b815103761d1455c40178002185c60e804f003e020a008c00505c20da414d80288003005c008802d034e00046cd82f5000a01f43d58089010e01440f14017834e00b4000808d002202142ae81588003069c0168021002e00942918011000201e40454021805a0044000803d135200ac0454001800a00b40088085034e00040108abd018a036c17880b2800300b40d38001002e0c6c7b54001800a004455e80db005a069c00e8a4f0002166c3f480050022021403e82990aba00b40d382f503060b141ab8062805b0014008805700fd009647a82ff1245005e4e688f6802300140128011034e366c020808105ea01b400b89a901d207cc6bf8627063601247428acb00ba3124597840d01720284088818f07a500960408053034e005c0088025005a36cc03b80358aca00d40a8402d8102069c17a8011002e03a40168053004a26a40a8804f1edd00b600282830c8a2ae468f80bd02fa0f14085826513890096065810700cd005e00281a7002e020417a80250c7a3a140354025802e008e18d86168043017c17f80d0802f00140d3801100420094040805305ea011c72782830c8a00fc00b8023015201dc032803b00d2210452d802c80d3393c6da81ef0799019621884ff13f20eaa016c0a91786393c0e98841075610bc79180ff02ce1812012c0d10602033a010c08100a603ac0028645034e0bd402380651c9e0094010802d1d5d019606c87551e1229746ad4021834e0bd402380530042016605688050169011e5d780048043001402982830c8a005c01081a705ea011c52e803b06623e9c13281d5017201c416381ad078208b413b40479c9e0094023802d885e0cc428386a70059011e00280b9014a33f40904021800a191403a86c108622bbc0828b5903b60cc401087290e3a1bf478480b9014a0bbc07b812a80230204008804700b225e44ad80651581016600280810022069c17a80690056016463b8afb000a18f47428a65013e0fb41f98e57189210d40ae86db0dba0f7a034c0810022011c4d48068808f001414c864503ae3cf4141806f0dda011c65d8164802302040d382f50126026403a80fb106600441108f6e802302040d382f5013201d407d80108133001414c81ec8023020404981a705ea00445e1806986363dba008c00505322d14657806901b60e2c0ee80111c9e15f478d40938c8a0a0c089408d80be0c240674077924a0c0446e405b85c201dc17782f70402016c08b813d1a3e3bfa040c8330102022e00a8f6e8103001403fc833020230b203dc00518a20a7a03cc0050c7a0b0c028406b813a289a033c10900210196798890680a3014c31e85c90f5609843f4805080b3001431e82c305c631da015c00506160a6402980410c7a172401581eb15de03a2029c0050c7a096c0e281b104de0c94565405185ae0782027cf7f0c6a2b5a025c00506160a6401b814703d500de002830b0532051c3f7829f064640fc0a7805103ba00ec171803702d60722024c0050b923a02023c14b0009010e5e1873c807b0124002402f800a1a142e5814d0cd63abc39082e31fde2f52013c2e10b96009a016c57d01dd00ae002830b1d0a04bc0f98acb085217e4206810c802b00544a9863b11fd009e6218004803715bc1b0804a8033003441481350f79003e3f781f0801b0ab4002400b9d120062002c01b00160014015800d00ce026c181809705ea003c31e802704a20a841358efb06921b040d2873a804f006c04d800f004e000c03d4027800a002c015800d0085006e002800b005600340c3807900160014015800d030e070c01282f5192e242c135808b1df61b040ee873b085a10d4486880512290016005802b003600740028079010a009c0c38064804f002c01582f50f560e9400e8005050618641ef81030282049c0138d910f35009e14187ab0546293c0f3854b0b41006e00d802703be02dc04881190175009e0b6801b00160c1c01388df11ca221446d40278016006c4d4802b005a009c4cb8af312b5009e0c38307059e009c3e8802f021202cc06680b502521eda017c9a9005e) (q (ReplayFast.packedGroup 4 0x31c35b800d0c4a01ac30f400d800a1adc010806d000e0f0c339866d05ca347c3458051005a3afc0144009802a00040518085048e00d4002400780020054042824700e6028c002800719b6031c7538036800f0054000803d005601cc051800500e23cf466d80c70096347c092802d007600a2002c01500020014042801d00710016002800d0002005400b80a30ac212ec19982470b0202ec28e81a91d4a20a42d68131008d00160008091001a00140008019048d00160008015001a091c09f8005000e071a002c0150002091c004868500ce00340518561097609442c080bb0a3a1ef426a80a707fa01bc10a8005011e00047278251027e00ac01e80690ada014422b81c10b1a003a00cc001016e162c2608ebb01750036000800d0032091a006c00100361a9c0068247002a00040b4401b805e0022006c001048e00340088018801b0004123800d0033000c00081990029003600082510012091c01380c314920024353802e8013005400b8001003601cc123813f012215742c0801f0666028c0118ea50ad220a433f800d003204c45e18dd30b5e2e04061800901e60552011c001072201ca00fc01b0002091c048813f002a071c00082510b021ac40008073002a005c0ab401b80020054123801b01461594000801f006200440328055016d) (ReplayFast.packedGroup 3 0x20014003863d0b92000c04286bf0fd200cc21a8115016e077c0914003800200540518565048e000c05b813b03be374c25c8139028a375442b81a908720552001c001002a091c051800919260004002800700a618f402486750006087435b81b3001611a2004c005000e014c31e805901a5001e00080bb00e6028c1c88001002a028c2b2819d000e32e405b40078002005400680a9012e028c04280070186091c03982e10012039c17e8cdb018e004412881d900c1003600080150146067400980150002008403980a3000a0b84004806d19b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457822 : (runProg 6 (evenMask 217) (s2457822,get4 s2457822 0) p2457822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  intro h48 h58 h64 h96 h100 h106 h112 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2457822 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,Z986,Z1701,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3966,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1949 70),(R Z2776 u56 56)⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,Z1385,(R Z2219 u123 123),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z795 1),Z4137,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1522 96),(R u48 Z2385 48),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,Z1754,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3984,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),(R u71 Z2000 71),Z2796⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,(R u96 Z1413 96),(R u48 Z2236 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z860,Z4166,Z860,Z860⟩,(R u96 Z1565 96),(R Z2430 u112 112),Z3291⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3925,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1097 70),Z1805,Z2677⟩,⟨⟨(R Z472 u106 106),Z4004,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1307,(R u57 Z2076 57),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z673 70),Z4084,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2304,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨Z900,(R u96 Z1617 96),(R u57 Z2503 57),Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3945,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),Z1895,Z2730⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,Z1354,Z2181,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z721 71),(R Z4116 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2335,(R u57 Z3122 57)⟩,⟨Z945,(R u96 Z1639 96),(R (R Z2562 u58 58) u178 178),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,Z1710,(R Z2618 u179 179)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3970,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1223 57),Z1958,(R u120 Z2782 120)⟩,⟨⟨Z575,Z4048,Z575,Z575⟩,Z1395,Z2223,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z828 65),Z4148,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,(R u48 Z2392 48),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1769,Z2649⟩,⟨⟨Z424,Z3988,Z424,Z424⟩,(R u121 Z1261 121),Z2005,Z2817⟩,⟨⟨(R Z628 u69 69),Z4068,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u48 Z2240 48),(R u57 Z3003 57)⟩,⟨Z878,(R u96 Z1570 96),(R u48 Z2436 48),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3929,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R Z1824 u164 164),(R u120 Z2684 120)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R Z1319 u122 122),(R u121 Z2104 121),Z2843⟩,⟨⟨(R u70 Z679 70),Z4089,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2313,(R (R Z3099 u122 122) u123 123)⟩,⟨Z907,(R u96 Z1622 96),(R u121 Z2516 121),Z3376⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3949,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),Z1905,Z2742⟩,⟨⟨Z524,Z4029,Z524,Z524⟩,Z1365,(R Z2194 u171 171),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z729 71),(R Z4121 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1508 96),(R u48 Z2343 48),Z3178⟩,⟨Z951,(R u65 Z1670 65),(R (R Z2567 u58 58) u178 178),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R Z1742 u100 100),Z2627⟩,⟨⟨(R u1 Z382 1),Z3976,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1231 57),(R u7 Z1976 7),Z2786⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,Z1405,Z2227,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z835 65),Z4153,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2419,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1789,Z2656⟩,⟨⟨Z437,(R Z3994 u106 106),Z437,Z437⟩,Z1283,(R Z2034 u56 56),Z2823⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2259,(R u57 Z3013 57)⟩,⟨Z886,Z1575,(R (R (R u48 Z2460 48) u64 64) u176 176),(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3935,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),Z1880,(R Z2697 u100 100)⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,Z1328,(R Z2112 u106 106),Z2847⟩,⟨⟨(R u7 Z694 7),(R Z4106 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R Z2325 u125 125),(R Z3104 u122 122)⟩,⟨Z928,(R u96 Z1626 96),(R u121 Z2525 121),Z3384⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3956 u100 100),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,(R Z1373 u123 123),Z2200,(R u120 Z2901 120)⟩,⟨⟨Z739,Z4126,Z739,Z739⟩,Z1512,Z2363,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z975 u148 148),(R u65 Z1679 65),Z2579,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,Z1746,Z2636⟩,⟨⟨(R u65 Z403 65),Z3980,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1246 121),(R u71 Z1993 71),(R u120 Z2791 120)⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,Z1409,Z2231,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z847,Z4159,Z847,Z847⟩,(R u96 Z1561 96),Z2424,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),Z1800,Z2663⟩,⟨⟨Z450,Z3998,Z450,Z450⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2067 57),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z664 70),(R Z4079 u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,(R (R Z2273 u100 100) u106 106),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨Z895,Z1586,(R u57 Z2493 57),Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3940,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),Z1886,(R Z2722 u181 181)⟩,⟨⟨Z507,Z4018,Z507,Z507⟩,(R Z1346 u155 155),(R (R Z2141 u58 58) u170 170),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z706 7),(R Z4111 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2329,(R u57 Z3112 57)⟩,⟨Z935,(R u96 Z1635 96),(R u121 Z2532 121),Z3390⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3960,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 Z1196 120),(R u70 Z1941 70),Z2761⟩,⟨⟨(R Z553 u140 140),Z4038,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1378,Z2209,(R u120 Z2906 120)⟩,⟨⟨(R u96 Z768 96),Z4131,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1517,(R (R Z2378 u106 106) u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z979,(R u65 Z1685 65),(R Z2588 u122 122),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,Z988,Z1704,Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3967,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1950 70),(R Z2779 u56 56)⟩,⟨⟨Z569,Z4045,Z569,Z569⟩,Z1389,(R Z2220 u123 123),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1523 96),(R u48 Z2388 48),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,Z1760,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3985,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1257 121),(R u71 Z2002 71),Z2797⟩,⟨⟨Z622,(R Z4065 u100 100),Z622,Z622⟩,(R u96 Z1414 96),Z2237,(R u57 Z3000 57)⟩,⟨⟨Z863,Z4167,Z863,Z863⟩,(R u96 Z1566 96),(R Z2431 u112 112),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3926,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),Z1806,(R u120 Z2678 120)⟩,⟨⟨(R Z473 u106 106),Z4005,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1312,(R u57 Z2081 57),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z674 70),Z4085,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2306,Z3095⟩,⟨Z902,(R u96 Z1618 96),(R u57 Z2505 57),Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3946,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R Z1900 u69 69),Z2732⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,Z1359,(R Z2191 u171 171),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z723 71),(R Z4117 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R u48 Z2340 48),(R u57 Z3123 57)⟩,⟨Z947,Z1640,(R (R Z2563 u58 58) u178 178),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1716,(R Z2619 u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3973,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1225 57),(R u7 Z1965 7),(R u120 Z2783 120)⟩,⟨⟨Z576,Z4049,Z576,Z576⟩,(R u96 Z1402 96),(R u48 Z2224 48),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z830 65),Z4150,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2394,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),Z1783,Z2650⟩,⟨⟨Z431,(R Z3991 u100 100),Z431,Z431⟩,Z1263,Z2011,Z2819⟩,⟨⟨(R Z630 u69 69),Z4070,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1418 96),(R u48 Z2241 48),(R u57 Z3010 57)⟩,⟨Z880,Z1571,(R (R (R u48 Z2456 48) u64 64) u176 176),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3930,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R Z1825 u164 164),(R u120 Z2686 120)⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,(R Z1320 u122 122),(R u121 Z2106 121),Z2844⟩,⟨⟨Z682,(R (R Z4102 u100 100) u106 106),Z682,Z682⟩,Z1471,Z2315,(R (R Z3100 u122 122) u123 123)⟩,⟨Z913,(R u96 Z1623 96),(R u121 Z2519 121),Z3378⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3950,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R u6 Z1915 6),(R Z2747 u125 125)⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,(R Z1370 u123 123),(R Z2195 u171 171),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z730 71),(R Z4122 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1509 96),(R u48 Z2345 48),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z960,(R u65 Z1673 65),Z2568,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),(R (R Z1743 u100 100) u106 106),Z2630⟩,⟨⟨(R u1 Z383 1),Z3977,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1232 57),(R u7 Z1977 7),Z2787⟩,⟨⟨(R Z602 u5 5),Z4054,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1406 96),(R u48 Z2228 48),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z837 65),Z4155,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1552,Z2420,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3916 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1065 6),(R Z1794 u100 100),Z2657⟩,⟨⟨Z440,Z3995,Z440,Z440⟩,(R (R Z1291 u58 58) u154 154),(R u120 Z2040 120),Z2824⟩,⟨⟨(R u6 Z648 6),Z4075,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R (R (R Z2270 u100 100) u106 106) u112 112),(R u57 Z3014 57)⟩,⟨Z889,Z1576,(R (R (R u48 Z2461 48) u64 64) u176 176),(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3936,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),Z1881,Z2700⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,Z1330,Z2135,Z2849⟩,⟨⟨(R u7 Z695 7),(R Z4107 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),(R Z2326 u125 125),(R u57 Z3106 57)⟩,⟨Z929,(R u96 Z1628 96),(R u121 Z2528 121),Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3957 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1191 96),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R Z1374 u123 123),Z2201,(R u120 Z2902 120)⟩,⟨⟨(R u48 Z746 48),Z4127,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1513,Z2365,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z976 u148 148),(R u65 Z1681 65),Z2580,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z1035,Z1748,Z2639⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1249 121),(R u71 Z1994 71),(R u120 Z2792 120)⟩,⟨⟨Z613,Z4060,Z613,Z613⟩,Z1410,Z2232,(R u121 Z2942 121)⟩,⟨⟨Z854,Z4160,Z854,Z854⟩,(R u96 Z1562 96),Z2425,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z1801,Z2667⟩,⟨⟨Z453,Z4001,Z453,Z453⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2070 57),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z667 70),Z4080,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R (R (R Z2275 u100 100) u106 106) u112 112),(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨Z896,(R u96 Z1614 96),(R u57 Z2496 57),Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3942,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),Z1889,(R Z2726 u181 181)⟩,⟨⟨Z510,(R Z4020 u100 100),Z510,Z510⟩,Z1349,(R (R Z2142 u58 58) u170 170),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z714 71),(R Z4112 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R u48 Z2330 48),(R u57 Z3116 57)⟩,⟨Z937,(R u96 Z1636 96),Z2537,Z3417⟩⟩,⟨⟨⟨Z315,Z3961,Z315,Z315⟩,(R u120 (R u96 Z1198 96) 120),(R u70 Z1944 70),Z2762⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,Z1379,Z2211,(R u120 Z2907 120)⟩,⟨⟨(R u96 Z771 96),Z4133,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1518 96),(R (R Z2381 u106 106) u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨Z980,Z1687,(R Z2589 u122 122),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,Z1705,(R Z2615 u179 179)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3968,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1216,(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨Z571,Z4046,Z571,Z571⟩,Z1390,(R Z2221 u123 123),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z824 65),Z4139,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u48 Z2389 48),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1763,(R Z2646 u123 123)⟩,⟨⟨Z417,Z3986,Z417,Z417⟩,(R u121 Z1258 121),(R u71 Z2003 71),Z2804⟩,⟨⟨Z625,(R Z4066 u106 106),Z625,Z625⟩,Z1415,Z2238,(R u57 Z3001 57)⟩,⟨Z873,(R u96 Z1567 96),(R Z2432 u112 112),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3927,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),(R Z1820 u164 164),(R u120 Z2680 120)⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u120 Z2840 120)⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2309,Z3097⟩,⟨Z903,(R u96 Z1620 96),(R u57 Z2506 57),Z3373⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3947,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R Z1901 u69 69),Z2733⟩,⟨⟨Z521,Z4026,Z521,Z521⟩,Z1360,(R Z2192 u171 171),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z726 71),(R Z4118 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R u48 Z2341 48),(R u57 Z3124 57)⟩,⟨Z948,(R u1 Z1655 1),(R (R Z2565 u58 58) u178 178),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,Z1725,(R Z2620 u179 179)⟩,⟨⟨(R u1 Z373 1),Z3974,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R u7 Z1967 7),Z2784⟩,⟨⟨Z577,(R Z4051 u100 100),Z577,Z577⟩,Z1403,Z2225,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z832 65),Z4151,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,Z2399,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),Z1784,Z2651⟩,⟨⟨Z433,(R Z3992 u100 100),Z433,Z433⟩,Z1269,(R u48 Z2016 48),Z2820⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,(R u96 Z1419 96),(R u48 Z2242 48),(R u57 Z3011 57)⟩,⟨Z882,Z1572,(R (R (R u48 Z2458 48) u64 64) u176 176),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3933,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R Z1874 u5 5),Z2688⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2845⟩,⟨⟨Z686,(R Z4103 u100 100),Z686,Z686⟩,(R Z1476 u125 125),Z2317,(R (R Z3101 u122 122) u123 123)⟩,⟨Z916,(R u96 Z1624 96),(R u121 Z2522 121),Z3380⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3952,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,(R u6 Z1918 6),(R Z2748 u125 125)⟩,⟨⟨Z526,Z4031,Z526,Z526⟩,(R Z1371 u123 123),(R Z2196 u171 171),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z732 71),Z4123,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),Z2346,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z973 u148 148),(R u65 Z1675 65),Z2570,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),(R Z1744 u106 106),Z2632⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),(R u71 Z1988 71),Z2788⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,(R u96 Z1407 96),(R u48 Z2229 48),(R u57 Z2927 57)⟩,⟨⟨Z840,Z4156,Z840,Z840⟩,Z1553,Z2421,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3917 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),(R Z1795 u100 100),Z2661⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,(R (R Z1292 u58 58) u154 154),(R (R Z2059 u100 100) u112 112),(R Z2829 u56 56)⟩,⟨⟨(R u6 Z650 6),Z4076,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u157 157),(R (R (R Z2271 u100 100) u106 106) u112 112),(R u57 Z3015 57)⟩,⟨Z892,Z1578,Z2488,Z3317⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3937,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1129 7),Z1883,Z2701⟩,⟨⟨Z504,Z4016,Z504,Z504⟩,(R Z1344 u155 155),(R (R Z2138 u58 58) u170 170),Z2850⟩,⟨⟨(R u7 Z703 7),(R Z4108 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),(R Z2327 u125 125),(R u57 Z3110 57)⟩,⟨Z931,(R u96 Z1629 96),(R u121 Z2529 121),Z3386⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3958 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 Z1193 120),(R u70 Z1938 70),Z2753⟩,⟨⟨(R Z551 u140 140),(R Z4036 u100 100),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1375,Z2203,(R u120 Z2903 120)⟩,⟨⟨(R u48 Z752 48),Z4129,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1514,(R (R Z2376 u106 106) u112 112),Z3198⟩,⟨(R Z977 u148 148),(R u65 Z1682 65),Z2583,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1751,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3982,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1251 121),(R u71 Z1997 71),(R u120 Z2793 120)⟩,⟨⟨Z616,Z4061,Z616,Z616⟩,Z1411,(R u48 Z2234 48),(R u121 Z2943 121)⟩,⟨⟨Z856,Z4161,Z856,Z856⟩,(R u96 Z1563 96),Z2427,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R u70 Z1093 70),Z1802,(R u120 Z2674 120)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1300,(R u57 Z2072 57),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z668 70),Z4081,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2276,(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨Z897,(R u96 Z1615 96),(R u57 Z2497 57),Z3321⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),Z1890,Z2727⟩,⟨⟨Z512,(R Z4021 u106 106),Z512,Z512⟩,Z1350,(R (R Z2143 u58 58) u170 170),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z717 71),(R Z4113 u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R u48 Z2332 48),(R u57 Z3117 57)⟩,⟨Z939,(R u96 Z1637 96),Z2541,Z3424⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3962,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1200 96),(R u70 Z1946 70),Z2770⟩,⟨⟨Z560,Z4041,Z560,Z560⟩,Z1383,Z2214,(R u120 Z2908 120)⟩,⟨⟨(R u96 Z777 96),Z4134,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1519 96),Z2382,(R (R Z3207 u122 122) u125 125)⟩,⟨Z982,Z1693,(R Z2591 u122 122),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,Z1707,(R Z2616 u179 179)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3969,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1220 57),Z1952,(R u120 Z2781 120)⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,Z1391,(R Z2222 u123 123),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z826 65),Z4147,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,(R u48 Z2390 48),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1768,Z2647⟩,⟨⟨Z421,Z3987,Z421,Z421⟩,(R u121 Z1260 121),(R u71 Z2004 71),Z2806⟩,⟨⟨(R Z627 u69 69),Z4067,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2239,(R u57 Z3002 57)⟩,⟨Z875,(R u96 Z1569 96),(R Z2433 u112 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3928,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),(R Z1823 u164 164),Z2682⟩,⟨⟨Z480,Z4009,Z480,Z480⟩,(R Z1318 u122 122),(R u121 Z2102 121),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z677 70),Z4088,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2311,Z3098⟩,⟨Z905,(R u96 Z1621 96),Z2511,Z3375⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3948,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),(R Z1903 u69 69),Z2738⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1362,(R Z2193 u171 171),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z727 71),(R Z4120 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),(R u48 Z2342 48),Z3158⟩,⟨Z950,(R u1 Z1656 1),(R (R Z2566 u58 58) u178 178),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,(R (R Z1741 u100 100) u106 106),Z2623⟩,⟨⟨(R u1 Z377 1),Z3975,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1229 57),(R u7 Z1968 7),Z2785⟩,⟨⟨Z578,(R Z4052 u106 106),Z578,Z578⟩,Z1404,Z2226,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z834 65),Z4152,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2401,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),Z1786,Z2655⟩,⟨⟨Z434,(R Z3993 u106 106),Z434,Z434⟩,Z1281,(R u48 Z2022 48),Z2821⟩,⟨⟨(R u6 Z644 6),Z4072,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1420 96),Z2243,(R u57 Z3012 57)⟩,⟨Z884,Z1573,(R (R (R u48 Z2459 48) u64 64) u176 176),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3934,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),Z1879,(R u120 Z2691 120)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,Z1322,(R u121 Z2109 121),Z2846⟩,⟨⟨(R u7 Z691 7),(R Z4104 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),(R Z2323 u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨Z926,(R u96 Z1625 96),(R u121 Z2523 121),Z3382⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3955 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨Z527,Z4032,Z527,Z527⟩,(R Z1372 u123 123),Z2198,(R u120 Z2900 120)⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,(R u96 Z1511 96),Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z974 u148 148),(R u65 Z1676 65),Z2571,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R (R Z1745 u100 100) u106 106),Z2633⟩,⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R u120 Z2790 120)⟩,⟨⟨Z610,Z4057,Z610,Z610⟩,(R u96 Z1408 96),(R u48 Z2230 48),(R u57 Z2928 57)⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,(R Z1555 u32 32),Z2422,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3918 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),(R Z1796 u100 100),Z2662⟩,⟨⟨Z448,Z3997,Z448,Z448⟩,(R (R Z1293 u58 58) u154 154),Z2064,(R u120 Z2833 120)⟩,⟨⟨(R u70 Z661 70),(R Z4078 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u157 157),(R (R Z2272 u106 106) u112 112),Z3052⟩,⟨Z894,Z1579,(R u57 Z2490 57),Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3938,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),Z1884,Z2707⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,(R Z1345 u155 155),(R (R Z2140 u58 58) u170 170),Z2858⟩,⟨⟨(R u7 Z704 7),(R Z4110 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R Z2328 u125 125),(R u57 Z3111 57)⟩,⟨Z933,(R u96 Z1634 96),(R u121 Z2531 121),Z3388⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3959,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1194 96),(R u70 Z1940 70),Z2758⟩,⟨⟨(R Z552 u140 140),(R Z4037 u106 106),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1377,Z2205,(R u120 Z2904 120)⟩,⟨⟨(R Z760 u32 32),Z4130,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1516,(R (R Z2377 u106 106) u112 112),Z3204⟩,⟨Z978,(R u65 Z1684 65),Z2586,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,Z1752,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3983,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1252 121),(R u71 Z1999 71),(R u120 Z2794 120)⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,(R u96 Z1412 96),(R u48 Z2235 48),(R u121 Z2944 121)⟩,⟨⟨Z858,Z4165,Z858,Z858⟩,(R u96 Z1564 96),(R Z2429 u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3922,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1095 70),Z1804,Z2675⟩,⟨⟨(R Z469 u106 106),Z4003,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1301,(R u57 Z2074 57),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z670 70),Z4083,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2303,(R (R Z3076 u58 58) u188 188)⟩,⟨Z898,(R u96 Z1616 96),(R u57 Z2499 57),Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),Z1892,Z2729⟩,⟨⟨Z513,Z4022,Z513,Z513⟩,Z1353,Z2170,(R u120 Z2890 120)⟩,⟨⟨(R u71 Z720 71),(R Z4114 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u48 Z2333 48),(R u57 Z3118 57)⟩,⟨Z942,(R u96 Z1638 96),Z2560,Z3425⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3965,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1202 120),(R u70 Z1947 70),Z2771⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,Z1384,(R Z2217 u123 123),(R u120 Z2909 120)⟩,⟨⟨(R Z787 u112 112),Z4135,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1520 96),(R u48 Z2383 48),(R (R Z3209 u122 122) u125 125)⟩,⟨Z984,Z1698,(R Z2592 u122 122),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457822 ok2457822)
