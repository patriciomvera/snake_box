import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153060608667254972) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 15301927012) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 1108007568553951382)) (node (node (lf 647175) (lf 3522847) (lf 647175) (lf 647175)) (node (lf 101716168335497) (lf 109963242962996) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728433) (lf 14967070935)) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 114912455614661) (lf 16175145161)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 16040943791))) (node (node (node (lf 873787397950718084) (lf 17249018049) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 122610379350171)) (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 1342104577880981547) (lf 131953878499386) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 945866985711370435) (lf 17248690337)) (node (node (lf 118208171548823) (lf 3539287) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 6107603027) (lf 132507192074417))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 16107315312) (lf 99517413531813) (lf 99517413531813)) (lf 4362592303) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 15705112648) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 1603340847750594596)) (node (node (lf 88520954929301) (lf 3424613) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 7315628109) (lf 13429734148748914294828)) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 14698569875) (lf 811059))) (node (node (node (lf 630789) (lf 3326223) (lf 630789) (lf 630789)) (node (lf 11745419427) (lf 16644243480) (lf 11745419427) (lf 11745419427)) (lf 11806208975238779502624) (lf 14832804045)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13490512067) (lf 16577798343)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 5302214727) (lf 9298240007368016167116)) (node (node (lf 35736342749209) (lf 11275395112) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 117112082825364) (lf 136905708339384)))) (node (node (node (node (lf 286739) (lf 25636356158) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 1794139)) (node (node (lf 9961593105864873607174) (lf 3522851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 125356405981236) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 14967038111)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 1044949476249747652) (lf 15638012073)) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (lf 3422871575) (lf 12396576851988690042896) (lf 62129856946225))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 13422960712) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 122610245066955)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 116561118134336) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 1153043565163184288)) (node (node (lf 963853893275631750) (lf 3490139) (lf 963853893275631750) (lf 963853893275631750)) (lf 132504104607919) (lf 129207314768067) (lf 130857723322538)) (node (node (lf 12684861589) (lf 12482723845) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 5839151171) (lf 132507057856689))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 68725718556701)) (node (node (lf 10403111059) (lf 3473719) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 117661971955796) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 88520954912905) (lf 3195245) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 15906480331) (lf 132507057873069)) (node (node (lf 10805829787) (lf 16107044869) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 51132995624981) (lf 2023603))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (lf 1441187619047604256) (lf 16980353181)) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 16644784218) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 16040648871)) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 88521357631641) (lf 12483354682) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 52232641470487) (lf 208915598770268)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 52232909905947)) (node (node (lf 1302663) (lf 3309861) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 138550545711156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 14967087313)) (node (node (lf 47830836387863) (lf 3473749) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 1044949476249731208) (lf 136904835899593)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 170427658059798) (lf 132505178595529) (lf 13577312605488510795824))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 14362484822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 15705047104) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 6778806307)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 1679437) (lf 1941613)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 14430150867) (lf 141303419314353))) (node (node (node (lf 6198790635083801870468) (lf 3260685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855876) (lf 105563317338136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 14832853197)) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 129757943210180)) (node (node (lf 6789122479188201341064) (lf 3309935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170915) (lf 14832738501) (lf 139104127639757)) (node (node (lf 10671579287) (lf 16912449541) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 1531274456545771540) (lf 16712130775))) (node (node (node (lf 1679493) (lf 3408153) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 119858042454056) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744829) (lf 1826911)) (node (node (lf 117108257235091) (lf 3211591) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 16644866148) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 135255501095078)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740181) (lf 14966989007) (lf 7584210991)) (node (node (lf 10805829785) (lf 13422878792) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 1540278906820018198) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 117660227125306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 14966988961)) (node (node (lf 5838725143) (lf 3408215) (lf 5838725143) (lf 5838725143)) (lf 62126769446957) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 16174948553) (lf 141303419363565))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 15302008932) (lf 125905424130211) (lf 125905424130211)) (lf 4362592315) (lf 999919527894007962)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 59930162520101)) (node (node (lf 1261025489527685140) (lf 3162467) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8855301943827363070096) (lf 5436448837) (lf 68727060930637)) (node (node (lf 6375612447) (lf 14362001413) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 14698602707) (lf 9445818464107209818288))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 10846892702916925472774) (lf 119856968712216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 105015844126878) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 3277117) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 1062977070777794724)) (node (node (lf 828750302635278472) (lf 3441009) (lf 828750302635278472) (lf 828750302635278472)) (lf 837768498751226002) (lf 5436465227) (lf 139104396091597)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 121510330785941) (lf 141303956185273))) (node (node (node (lf 918828892453732484) (lf 3522841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 16644374568) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 6376087583)) (node (node (lf 99516339658901) (lf 3424585) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 16913350780) (lf 11879702695) (lf 11879702695)) (lf 12101424440460528091144) (lf 16712016101)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 16040714443) (lf 132507192090799)) (node (node (lf 12953329821) (lf 14362402902) (lf 12953329821) (lf 12953329821)) (lf 68723839311917) (lf 122609976631447) (lf 140754468831452))))) (node (node (node (node (node (lf 286725) (lf 7449862207) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1916935) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 1108003719927611542)) (node (node (lf 385055) (lf 3178785) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 116560312827956) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 14967070927)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 128106595147973) (lf 16175145129)) (node (node (lf 981886983952621714) (lf 3408255) (lf 981886983952621714) (lf 981886983952621714)) (lf 828761849185206420) (lf 1712209) (lf 1080995317913600174))) (node (node (node (lf 1089541) (lf 17248952513) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 12885426193) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 121510733439179)) (node (node (lf 270353) (lf 3506473) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 16644522042) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 140752388325584)) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849709) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 5704933443) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 125905692598437) (lf 2031633) (lf 125905692598437) (lf 125905692598437)) (lf 4362592287) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 131954818023496) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 1603336999258325028)) (node (node (lf 101715094462613) (lf 3457381) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 14027432139) (lf 132507057873125)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 8043744303020015894674) (lf 679987))) (node (node (node (lf 630829) (lf 3391763) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 138548666662936) (lf 783718705347707014) (lf 783718705347707014)) (lf 1441187619047702576) (lf 16980353237)) (node (node (lf 46731190542357) (lf 3473729) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 16577798311)) (node (node (lf 50031738740763) (lf 3424627) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674136125476) (lf 6375989323) (lf 9298240007368016167084)) (node (node (lf 35736342732825) (lf 12080021511) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 990909030104334484) (lf 140754200363192)))) (node (node (node (node (lf 548883) (lf 210014103650366) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 2031623) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 52233044189211)) (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 15704948788) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 1677910035) (lf 3375445) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 936859236700815496) (lf 136905372803301)) (node (node (lf 4093878299) (lf 3539327) (lf 4093878299) (lf 4093878299)) (lf 4228177943) (lf 12396716465226540220432) (lf 62129856716849))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 122610245066907)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 117660629778496) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 140752388227232)) (node (node (lf 963857191877664902) (lf 3195229) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751766697) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 12483338298) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 5839151123) (lf 141303419347153))) (node (node (node (lf 79790579942186610048679940) (lf 3178765) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516143) (lf 12839352759550854397980)) (node (node (lf 12013723795) (lf 3506487) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 101715631349909) (lf 3309933) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 14027432133) (lf 139104127639781)) (node (node (lf 10805829783) (lf 16107217008) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 46734814781461) (lf 1728691))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (lf 1441187618913386528) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 14430036163) (lf 135255904026822)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136010772) (lf 7449862223) (lf 9298240007367613317292)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 52232641372183) (lf 208915598770236)))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 3162407) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 105565599039546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 17248805085)) (node (node (lf 5838675991) (lf 3490133) (lf 5838675991) (lf 5838675991)) (lf 62126769446959) (lf 1663051) (lf 136904835899561)) (node (node (lf 6241394717) (lf 1106053) (lf 6241394717) (lf 6241394717)) (lf 170428463366166) (lf 16174948559) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 3260675) (lf 1613957) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 14630469649) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362592315) (lf 999920078253867162)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 1594329250314862626)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 5167996997) (lf 68727060930661)) (node (node (lf 2214846491) (lf 13422862408) (lf 2214846491) (lf 2214846491)) (lf 1116998273120665752) (lf 14698586323) (lf 9445818464107210014928))) (node (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (lf 105565935583406) (lf 16980353243)) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 16644735060) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 129757943210148)) (node (node (lf 720660063086346376) (lf 3342703) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170899) (lf 15906480325) (lf 139104127639725)) (node (node (lf 12819095707) (lf 16912523388) (lf 12819095707) (lf 12819095707)) (lf 7010609527555859234970) (lf 1531270608053633044) (lf 2023639))) (node (node (node (lf 1417373) (lf 3424537) (lf 1417373) (lf 1417373)) (node (lf 1333088032240467976) (lf 125355600674856) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 106115691389089) (lf 6376087639)) (node (node (lf 99516339626131) (lf 3227975) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 1108016365787725990)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995749) (lf 16040730831) (lf 1648379043718479918)) (node (node (lf 12953329823) (lf 14227767303) (lf 12953329823) (lf 12953329823)) (lf 35738221977645) (lf 1540282755446259734) (lf 141304224653533)))) (node (node (node (node (lf 1335443) (lf 17249050817) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 12080021521) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 3375401) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 17248805025)) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446953) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 8855378520966094717072) (lf 132507192107217))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 1916945) (lf 99517413499043) (lf 99517413499043)) (lf 4362592303) (lf 1810525)) (node (node (lf 3422773267) (lf 3424565) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 55531981545509)) (node (node (lf 1261021641035644936) (lf 3309923) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1466419) (lf 6241787981) (lf 68727060930605)) (node (node (lf 2080595991) (lf 14362386518) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 14430134467) (lf 9445818464106941382832))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 121510733455517)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 15705227350) (lf 12684992677) (lf 12684992677)) (lf 12027628456416746422278) (lf 16577847529)) (node (node (lf 828750302635262088) (lf 3457393) (lf 828750302635262088) (lf 828750302635262088)) (lf 1482805) (lf 5436465223) (lf 139104396091565)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 121510330671253) (lf 140754200477928))) (node (node (node (lf 253969) (lf 3162395) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 6376054863)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 16644964464) (lf 12819243183) (lf 12819243183)) (lf 1477220814650114056) (lf 15638241481)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 14966972615) (lf 16175194319)) (node (node (lf 12953329817) (lf 14630469639) (lf 12953329817) (lf 12953329817)) (lf 68723839311901) (lf 118211661586583) (lf 140754468831420))))) (node (node (node (node (node (lf 548869) (lf 25636487262) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 1917063) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 1108007568553853078)) (node (node (lf 647199) (lf 3211553) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 117659824472116) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545776) (lf 14967070879)) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226791) (lf 110514274869385) (lf 16712016073)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 62127843434569) (lf 1974385))) (node (node (node (lf 73733) (lf 1157563659344281792) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 12886089792) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 121510733439131)) (node (node (lf 401425) (lf 3522857) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 122060556337312)) (node (node (lf 711652314142883974) (lf 3391835) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751783081) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 5704933395) (lf 132507191877809))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 2031761) (lf 125906229469349) (lf 125906229469349)) (lf 516155) (lf 68725718605853)) (node (node (lf 12013707411) (lf 3408183) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 16644636744) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 13134568224772871192612)) (node (node (lf 101715631349911) (lf 3506533) (lf 101715631349911) (lf 101715631349911)) (lf 483379) (lf 13758980293) (lf 139104396091627)) (node (node (lf 6375858207) (lf 1916933) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 1744981) (lf 203416228479026))) (node (node (node (lf 9887797121271134814212) (lf 3490067) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 1441187619047702560) (lf 14832803997)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 15705260122) (lf 3288719399) (lf 3288719399)) (lf 13893181639) (lf 15637995687)) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136125460) (lf 7449731147) (lf 8855504637150434525356)) (node (node (lf 10625473221738958618640) (lf 12080701492) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738222026781) (lf 120960574849172) (lf 2072701)))) (node (node (node (node (lf 9518817198302440767492) (lf 210014103650366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 2031751) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 51133398278171)) (node (node (lf 1433745) (lf 3195173) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 131953475846196) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 1044945627757707400) (lf 132506789388489)) (node (node (lf 6241361947) (lf 57349) (lf 6241361947) (lf 6241361947)) (lf 170428463464486) (lf 14027448525) (lf 1657386792662171728))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 122610245001371)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 119859653066816) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 140752254009504)) (node (node (lf 963857191810515078) (lf 3277149) (lf 963857191810515078) (lf 963857191810515078)) (lf 132503030833321) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 14832607389) (lf 12885426181) (lf 14832607389) (lf 14832607389)) (lf 1116998273120764072) (lf 6107586627) (lf 141303419347121))) (node (node (node (lf 79791760533807327459983364) (lf 3195149) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 516127) (lf 12839492372788972978204)) (node (node (lf 14161207443) (lf 3522871) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 101715094446217) (lf 3342701) (lf 101715094446217) (lf 101715094446217)) (lf 3959840787) (lf 14832771277) (lf 130307900350669)) (node (node (lf 12819112095) (lf 2031621) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 51132995510293) (lf 16510501042))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 116559507521576) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691421881) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3342661) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 15705342052) (lf 4228243499) (lf 4228243499)) (lf 14430101703) (lf 135255904026790)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447603) (lf 14027448523) (lf 1957999)) (node (node (lf 10805829789) (lf 12886007872) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 1540282755446358086) (lf 208915598639164)))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 10201735192) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 3211559) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 14967087265)) (node (node (lf 47830836371475) (lf 3539285) (lf 47830836371475) (lf 47830836371475)) (lf 35737416605737) (lf 1486230763086635074) (lf 128108474212521)) (node (node (lf 4093878293) (lf 139269) (lf 4093878293) (lf 4093878293)) (lf 1396149972701069334) (lf 14027432137) (lf 1657386792661942320))) (node (node (node (lf 1105927) (lf 3293443) (lf 1105927) (lf 1105927)) (node (lf 95119098552483) (lf 14630920282) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 16644571200) (lf 129205167022243) (lf 129205167022243)) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 18143619768329) (lf 3342687) (lf 18143619768329) (lf 18143619768329)) (lf 8855234388183685070992) (lf 6241755211) (lf 62129722662989)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 14295916739) (lf 9445818464107210014896))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782947) (lf 116558433779736) (lf 2751782947) (lf 2751782947)) (lf 105565935583390) (lf 14832853149)) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 127558718357668)) (node (node (lf 828750302635278484) (lf 3375473) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550824099) (lf 15906611405) (lf 132507057823949)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 12544200348022960848916) (lf 141303956300009))) (node (node (node (lf 1679517) (lf 3473689) (lf 1679517) (lf 1679517)) (node (lf 1333091880732508168) (lf 15704850472) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 141300197744825) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3375433) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 16108044400) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154308) (lf 135255903748262)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 13893198023) (lf 16175194347)) (node (node (lf 106113677893785) (lf 14228185172) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 12617996332616565440534) (lf 141304224653501)))) (node (node (node (node (lf 1597587) (lf 17249018097) (lf 1597587) (lf 1597587)) (node (lf 801734203301724323) (lf 12080783412) (lf 801734203301724323) (lf 801734203301724323)) (lf 139101174472877) (lf 122610379350227)) (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 125356808634426) (lf 32438747504683) (lf 32438747504683)) (lf 14161600707) (lf 17248788689)) (node (node (lf 87421443301523) (lf 3473751) (lf 87421443301523) (lf 87421443301523)) (lf 91880723694654925561987088) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 1728595) (lf 141303419363561))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 1917073) (lf 125905692565667) (lf 125905692565667)) (lf 4362592287) (lf 51133398294605)) (node (node (lf 5570256915) (lf 3473717) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 119860189937736) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 1261025489527685128) (lf 3375461) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 434227) (lf 6241755205) (lf 68726792429645)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 14430134419) (lf 9445818463007429755056))) (node (node (node (lf 237573) (lf 3260687) (lf 237573) (lf 237573)) (node (lf 11342766243) (lf 15704719384) (lf 11342766243) (lf 11342766243)) (lf 35738356260897) (lf 139103053766861)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 131955757547606) (lf 15906218149) (lf 15906218149)) (lf 12027664488512300269574) (lf 16040927431)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 6376005711) (lf 139104127590605)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 120960574963908) (lf 1153058410315186360))) (node (node (node (lf 385041) (lf 3195163) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 102266661453876) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171361) (lf 6376054815)) (node (node (lf 117110136316053) (lf 3490121) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 1477224663142154248) (lf 15638241449)) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 16040714439) (lf 16175194287)) (node (node (lf 7084274890716363292816) (lf 14630838362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 122609976533143) (lf 140754468700348))))) (node (node (node (node (node (lf 286727) (lf 25636487230) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 9076798001593970114710)) (node (node (lf 647215) (lf 3277089) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 119858847760436) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545760) (lf 14967038159)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 128107132035269) (lf 16712016041)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 62127843418185) (lf 62129856946257))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 121510733373595)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 109964048269376) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 140752388325536)) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030849705) (lf 129207314800843) (lf 130857723322570)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 136902151184537) (lf 6107619411) (lf 132507057856721))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 68725718556749)) (node (node (lf 14161191059) (lf 3424567) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 1603340847750348836)) (node (node (lf 101715094462601) (lf 3539301) (lf 101715094462601) (lf 101715094462601)) (lf 417827) (lf 14832738507) (lf 132507057873101)) (node (node (lf 86441664369572614550798358) (lf 1917061) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399648923) (lf 51132995625029) (lf 2023635))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779502624) (lf 16980353229)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (lf 14430052551) (lf 16577847495)) (node (node (lf 10404224882845128286226) (lf 3506547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 10625612834976808796176) (lf 12482723847) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311931) (lf 1761367) (lf 68726792364093)))) (node (node (node (node (lf 1204357) (lf 210014103650366) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 16912449543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 51133398212635)) (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 16644472884) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 1004422578034032798)) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (lf 35737416622121) (lf 1044949476249747592) (lf 132506789388457)) (node (node (lf 2214830101) (lf 1105925) (lf 2214830101) (lf 2214830101)) (lf 170428463464470) (lf 14027448521) (lf 1657386792662171696))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 14362001425) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 120410684874907)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 1053962173398221003) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 12885991488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120764056) (lf 6107586579) (lf 132507057660081))) (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113556504708) (lf 102264782405656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 14832853205)) (node (node (lf 12013756563) (lf 3359035) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 15705210964) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 101715631349897) (lf 3285391) (lf 101715631349897) (lf 101715631349897)) (lf 12550840499) (lf 15906513101) (lf 130307900350637)) (node (node (lf 14966595743) (lf 2031749) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 1531274456545771588) (lf 2040055))) (node (node (node (lf 1417349) (lf 3375385) (lf 1417349) (lf 1417349)) (node (lf 1333091880732508196) (lf 117659019165736) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 106115691421857) (lf 9298154428528259072156)) (node (node (lf 99516071190675) (lf 3162439) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 131956697071716) (lf 7449468971) (lf 7449468971)) (lf 7896134315035445444742) (lf 130857454583974)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 101716973740197) (lf 14027448519) (lf 7584211023)) (node (node (lf 106113677910169) (lf 13422362631) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1540282755446358038) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 17249050865) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 17248805073)) (node (node (lf 5838659603) (lf 3359063) (lf 5838659603) (lf 5838659603)) (lf 62125695672361) (lf 113813212455107) (lf 136905372803273)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 16174948557) (lf 1657386792527724592))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 15301640209) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 990912328639266970)) (node (node (lf 3422724115) (lf 3375413) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 59930162520133)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497320592) (lf 7315497035) (lf 62129722662957)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 14295916691) (lf 8892402629997261095088))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 117657945423896) (lf 3154452519) (lf 3154452519)) (lf 105565935485086) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 3195197) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 129757741613220)) (node (node (lf 828746454143238280) (lf 3408241) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550824083) (lf 8707854109071898132676) (lf 132507057823917)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 1531274456545656852) (lf 141303956299961))) (node (node (node (lf 1679533) (lf 3490073) (lf 1679533) (lf 1679533)) (node (lf 1333091880732491784) (lf 131952670539816) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 141300197744817) (lf 6376087631)) (node (node (lf 117110136283283) (lf 3408201) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 2031850) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 16175145189)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 14966972619) (lf 132507192090831)) (node (node (lf 10805813401) (lf 14362001415) (lf 10805813401) (lf 10805813401)) (lf 68723839311925) (lf 122609976631495) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 141303956250817) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 122610379350219)) (node (node (lf 1187857) (lf 3424553) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 15704997946) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14161633475) (lf 17248788641)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (lf 91882494582086001678942224) (lf 129206375243971) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 5839167571) (lf 132507192074449))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 16107044881) (lf 125906229436579) (lf 125906229436579)) (lf 532543) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3506485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 125357748158536) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 1261025489527668744) (lf 3391845) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959857203) (lf 7315497029) (lf 68726792429613)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 14698569923) (lf 811091))) (node (node (node (lf 368645) (lf 3293455) (lf 368645) (lf 368645)) (node (lf 11745435815) (lf 131951596797976) (lf 11745435815) (lf 11745435815)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 16644751446) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 16040927399)) (node (node (lf 50029725442067) (lf 3359091) (lf 50029725442067) (lf 50029725442067)) (lf 29140480991253) (lf 7449747535) (lf 139104127590573)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 120960574963860) (lf 140754200477880))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 105565196386356) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 12913148743045081579550)) (node (node (lf 117110136348821) (lf 3539273) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 16913465468) (lf 11745452199) (lf 11745452199)) (lf 1477224663142137864) (lf 16712081641)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 16040845519) (lf 16040943823)) (node (node (lf 1335331) (lf 15301640199) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1108007568553951430) (lf 139104060407996))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a615c7d111e5304e4bb88b890f7000c0848027004a304c09f886f10ea211441f897f11f621ec4e64bcb8ba62f2c2ce89bd18531a04300487b90f630a44d84b9f8fa200a40138b9f0fbd30a63e8802b004a20243388605184f135427d4c098fa200a40138b710ce21f7c1cd8c091349304e0018109182530963e887de984723dc49fc977127d1d6e3ad807898432c8444d4c1f9042273243bc93710ed307640489b1172f2e5c4c44c138056009c012813f10de21c4422883b118625fc4868c1298371f445b84001800226e260cc7170fb5017e3e8805e982319845cec4c30bb92656461887d9302237243dc25316ed21664b7887a87131c745d44001800604240158027004a04fc4378871108a20ec461897f121a30442188001182501760ed8456800321cc41e88e110de21144bf81bb07122e744e8843100ba2654000898d08ca11a41f382e502ce21f441688590112305e404856b100d30561ef87fc982321c441d890d10de21144bf88c3021200ac0138c11087e304e404838d0ce21f0c4e685d30fa22dc44da4c1187120e2c5ce89d110e620f4470815d08ca0f7c1fb83e7134a26a4605c34f07ad2e7660589cd0fa22e72607c97110f92e7643a883f114221c441d88b90052009c3ef87db181a26841cf8b9c981b00a4012827706361bfc4e44c0b90262732001c113000530261b38c07980222da602c5ed0ad22012601c76f10093006422897f10112ffe198848a97ef00a401383f706d622dc45c8bf711752ff64508463107e238a5fdc02b004e2fca5fcc90b121a243c5fbc845107620f44bf88df12f2201c23187890fd52fd6264807897e7167c2e94bf187ce1fb25f7c83f11412fb634585270c712fae25e85dc97d31d7c03c4be78e0e2f961d287dc97bb22dc422897f1009000e5ee800297c719c44024bdd837610fc5ee4be18cd61fe25efc97712e92f7602e89950002079c441882910f611140b34bd98fa22f5641087da96ff2e9445b400393722734001810916fd2d6e5ad897e979700ac0138b8296ff2f544d28bd913422f741c687c10f862dfc4d6839b0fa200ac014802504e6227441d893f0d86270437c87e096ff1f440158029004e00945bf826d11362f2c44e4bdd805200945e7c8c3108a2f3a5edc39b0fb92f665ea89a50fa22f5e3838ba897ab00a4013833d06ce0e345e9cb21116d2f463388600979f226c1394bcd8d1a181a5e5c845107625fc48685d3136a16c4300867110112f26198848c978f1db437640038226000a5e1c5b317852f1629486389787193c31948c1908623025e0c84512fe201a5d1c41d00f1000e4dc80031342094c1c489cd0e0e2e8a5dfc5d3177b21044894bbb902a1f7a5dcc8130fbd2ede26a8602976b174c4a1c94312ba24425d9c913176324dc45f4baf91ee2eb64bb890c97571f443f04ba38fa22ddc4d88ba9134a00ac0148027004a0d9c45c883b11ee2e8a5d4c39f0fc12e9e5a888bc974b26044bf4ba389f62e8626a86f0973325b44ac489792d6225a001c11300052e261db88cf908a233a5bcc029004e0d9a479c4e7170120c6263851086c313ec002cb951145000e4dc800304a606ec1c4838b04ae2e244e68b77136226e402e8995005600940028001131a0d84044885710b2216c414882d1062220c43e88f302ce137427d88f5108a233c1db845f03cd0d8618681df0052009c5bc88f511ee211441d88cf12fe22e45d083b706c226a44d28b7f135a2e64202839b09192e8618681df0052009c1ef845f135a2e642468b9f87362e761b389a497371be43ed4b99903e27243b78806972f13ec5cac84111f92e463a587fa8007000c0dd82eb17212e4e48d896d13092e46129811317112e3e34486aa971b139c3784b89937226540158029004a00144c682771146210447e8b8913622de427d808909ba216c5c5c96b11e52e265bb89cc970f022442c8b85905a22a414f400383760bac089800313992e0e2d085d2970316c4301405f89ce20243388604800726e402f805d132a000c5bf829f114e20a444181e696f300ac0128b7896ff1f4c18d89c916fb1bfc5bdc81d0fb52de627d855b09fd2dde3e984e70e0a1bc2456c94f11592dd619f83ed06c52dce25886c296b3151c5ac4b718b6218025b7c33d12fe2614422883d116e2374463836508ca04c41c74b6d8daa1b4c2a9875700f12dae36a86d30aa6132a5b0c57d16c12da615a872e96cf097438386f096cb1dd43974b638f9e1f325b0c30901392d7e129821c96bb152431b4b5b9302226a5acc5490ff12d5e3e583c70c652d5606587cc96a705f43194b51907e250a5a7c113071d2d3625885ce9697044c5a4c0e5168f17bc2e88b459676245a5a1c83b11720d925a0c82b00192cfe41d890d0ba12cf606f85d0967721144854b398b8216fc0104b378cba01e259ac415163d2cce1aa835700412cc6394872f05be152403c4b2f860a0872596c85916570194426c82d10992ca641480df104f209c0064b278a521cb2592c00d00ca209c4b7884a964725bc4134b219302230a58fc7530ea201e258ec34f080a0f5a58dc445100d2c663998b1787ee1faa58ac4e70bfd148e29184a096270034044882b12e22162588c85901112c3e3f48b0d907a25e2585c4970e4d2c262dd85bd00412c1e12e86f0960b013c14a4b03846e0e0a580c0fd0bc1) (q (ReplayFast.packedGroup 6 0x168404789d913361c1438386f91452286451c8cb10e6228f443e833b0f9a31ac584872d056a0d14510487d8b421f7c3ed870514521bfc520870714321be451c8cb10e621fec1ef8cd519ae21f450e4cd784560d8c5d38b7299ab1cc435c87fb07be21f450e8363116e334e4228cd290fb30b4512843f0636118c43e8cd2996312c46588a2517f226245de85ce996312c41cd83a7143a285411580e519621b1a669c92312fe184c402851319a31db43938a3c999f03542ea4ccb968e01ac03386810cdd330e48f893711952d2648c897712c12d162f68b450b9d2d1e5228693145a02a45a380ab1692056450a87df1462167c338863b011e022c3e4868f1982194c48b8a49108a242c4b98cb319860f7c3f64b49968e28c451686710c7602ac0548693199628745a48a1502a60ea406a8a19067a30a45168a310df228e4115884186ce22fc420891319652f2e5e58cb29693332c5a48a1c9997167c1d08a15022617bc48b88451216332c6144ccd887e0e4a665c70514521be45a68a3896970c6c13a4b498b3e2d2a5a3ca45145a18ec3388b47143a0424518859f19962d2450a4ccb943a04245168a310b3e02ac054808b13b204b419e80c102b60e9c5128cc711963326420891f0bdd331e21f838e968f02ac054808b13b22d1c522812b0742056a5a3c109146203542cf8b46998b167c6604cc381aa03941c08a1c9983044c2f74cbf867a0d9265ec90b0226211448b85ee996f32dc1b24cbb86361e3a65cc59f0b9d2f4e5e9838e996f2f2445b4cb58b8205fa61fcc3f0d8132ce2cf85d09963250c2eb4caf8ca61ff2472c52d0c71210e42188e4995b044c655c345071d2c365868940995312bc35f4ca7894e135c27d4ca58b52209a651c113194310cc1c74c9f86a20d4c0104c9d827a230e461898110dd326e06a838297332e644394b418eda1baa415c971105520b641684ab16812cb65968088993313542f84c97822617c264ac1130721324e19e838e97e703945f94c9187c21192425c84b00c9323e2cf8c8d81ca1742414c4b10d7d209e414882699170fdc3f64c8981ca0d925f6c5b917d9321e044877310be24cc4a84c6b8f9a127c63586230ff1202e21c880a990b08ac1b34429892e15142684427885201cc2134c838b6618ca5f0c81919022e8c3ac8be099031ff43fd866d0eb531fe3ba8af698fb1fb463dc973108a25fc58d4c338b2e30ca63cc0cb02492e8e20f8ba298ef153c2a586d098eb1df413086ec98e331c4639c6670eba1fe2638cbe918d931be0fc86690d4d31b63fc87fb0cd22e8a635cb590a55313e2768c4e98d315442654c678aa21342632c77d0f75318e62f875d0ebe2cdc03c8c61883e1ff262fc7f90ff6107459b4c5d809204fa59bc65f166d316e1d181fb02b1316620d838098af13943754c5581fa055a629c1fb02a93146195829891f7257447d4c4f8ef61baa61cc7310da130ae34d8158981b10fc4034bf784a61bb24cec3a10fbd22e63f4805f974a25ca000c9cd17ee1f3c000899d00be26943ef8029004e0e9c1d489ad13420cf41b388b9107622746068c298f9e1f6a5fbc9cd00be26944108813103a26b44e889c9087e2fda60ec83b11722dd2604c97711392fe621f8808973f2e4c2f6491b92da246a02fc05f135a2e7c3e78c2c97972d142f64bc99302245a5cfcbf900bf017c000899d13630e842f5c7cf0fbd017e02f8b9f0052009421f881d0e0e27244d0831b04ee17ac38289b0973f00044ce83a1113f1f3c3f0405f93721f44000899d07421f7c02f8bf8907b0c6c13b405f93721f44000899d07421f8421f8001133a04244cb898f00520094011870713421bfc4e4831b04ee226c44f8845107a25fc470805f08d201540ef81588b1b16342ab48d792e2235a5cbc2450e1e1d0c36948a18aba228249ac397179124361a7840506fd000600089cc90c324d441cc08910722182000c113000123f61f683b88bd700ac012889b11462114420897f11fa20242f584fa86c316e46144001972e26e43e881090052009c00089ad185a269419e8b9f07160d844da890d06cd0d863e8802b005200942d88c2b0c061f7c4d884d5074a26841b08272973f1f4461689a5067a30245cf89b5121b22fc420891317950006084800113722e5c60e89b5189e26c43e88bcb0056009c012890b121a211441d892310e223dc09f84fb09fe077c26a85830c0a180c35686710d02167431d8c38989f1f446264c1d8fa216c45b886030ce210fc26a802b004a3074626c7050fb52e5e5fc843f172e2fe641089ac972f26e43e8800102122e5c4da8813103a27444e48bcb121621144bf8923131e008c5fc8809100e0f9c338876d135218044e2859d0b722c244de8b690c7e312e2898618979700ac0138bca972f26e43e881090b622dc4301867109aa139c4d8802b004a2e5c4044c4988221ffa623c17d07b931163aa80789887106c3fe48a590862292620c96d113d30fe5d2893c987b30c43f64c3b916e0d9a61cc615137900060898000986f1cc43f54c35898e1b42619c7550f791d6e3ac875a98632c3445d4c2f961a243a60fc4e70dd52cee182809c90f72cec4bf483f8dfe1f6a001cc1311bd00064dc8003000226b443d838b183e20fc4e648a18abe201241fc9ad0052009c01287d1027e21d441f88a104e62f9c4d04c2d8736) (ReplayFast.packedGroup 6 0x1e26e7cb1f0ff5373615683d490af215c0444dcb8a361c9a6e4c2d30571371e1ff87ec9b8b0bd4179838c9b8736d45694dc181c20ffc1b24dbf832e0d926dec21307a9214e032893310a536ee33985a70bd936e63df86be9b6f1ed42a787ba9b6b0e9441087070fc5330e19e81130722330c2f94db3871604e26d7c7d31b5d36c6198871b1af920ae415800c909b0c74032884d116536be3b68c1e85cf0b9c172838c9b5b03541b24dab8f863302475c97111d536a620587fa9b4f1c743f14da5818606740834da389c212826d0c219042e0f526cfccf30f1d367602781589b372e4c6604d9980be1faa4bac97712ea1faa6cbc2cf07a9365619e83909b2716543524d91856a0f526c7c4df0c053636122890c9b17137c2ff4d898b721f326c3c7190fb936161ef87ea9b071ccc3f54d818e6635e26bfc5a7159535f641185990f7535ee3a387269af31e3c3f58d7797be255a6bac4c50da131161ee83d5033e2cc23b1c75718891d863b080770ec523be4b788ee896b1b0436386af096935ce1a28445077135c603a80730ec935be2d986590ffa320c6b6c63105be067c5ac807896e31394378445583ae076c5b8445388aa025c2294d6b889a35a633e88089acf33d458d4d6589de15bc2be87b69ac719b433580789ac3199c33480789abf01d403b84249abb0e0c1bf81a90205356e54f83e715612dae5b58d5980661b526abc34508660e324b0c9610f89355611c86d2975f2ebc27d4b3b80862cea6a9c043060a098a6a8c02f006617826a7c5a1169935363e88c189a9716c42ef4d498c6618d424f852c90af25bc42b4d47974e0d8a6a2c4970a59350e01781a90eb52d263e28b490bd9350601780330bc534fe19f83629a7b173c4a186c29a770c6c3cb4d078c9e231a59cc37b0da925fe68388c70f9e327c42280af015602a44cd806b0c76194c3278a49145a167c4bf8a290a1e144427086ab094613444108a250fc234f459c497f993e211451e88c70ca629243278a2d0b3e341c3e785e7011a01a44ec808f0c7613c469d876d0eea29045878a391a4620843f08a25167225cc4c0897f18192ce64cd89d90fd2322c3988a1d16721b4a587c733161d34f661785ce921f25b44874d3b8f9e1bac277801f0b7e14a43978639056e34e61e887cc9a0f231c64f863b0df21bfc3828a39148228a46838a490e66193c516859f161f12c42e78b0f121d20ee3c6883b12ad25064b6894096730dbc11f8b390f9921ce4b68872993f231c3298c9e9a6f10fc69a4c9f908a28c452287d1118e16e430081090bfe292405780ab0c761aac4108a25087e34d450e85b909d6327a69ac33d1a66322a47cc96d11f134ce4bc8d3196120e3a466c8e71199033e067817e9a071d2c6814d2f8eda1ca2692c4b10bad327e4cd89d9193e1f32690c3a30905341e32988c7908a02bc055806700d6231c3378d211489334e3e98d24918f198c4634b338fa6341a41fc7cf107d231e42280af01561aac51a88c70c762ccc5188a450b4e292451c806900d62074520876b0e6619cc3f48cd312e52cce2d88845015e02ac03586ab1492231c51c899b13b218ec522881d10421f445b88a41144a17fc39987e912e625d44c0897712fe237c66c84eb1666133451085e108720f9c060880708c600843b6831b14321c1c68fc25d0dd92cce3e885b1133627642758b3299e31f4c3e648c79a3e019c035866f149233c4422863b148a16c405780ab0d5620843e88b71118e2892695c76d100d231e6958a21118e322c50e8d29869e1f32463c10912e626044bf897912da231c21f8d289a5b1be43764d2b821210e45f8897912e625b44c088c712fe34a6403876d0df21bb4129839290631c444184cf1908a02bc05586ab19e22894693c821148933c65188a350ce6169c68f8a490c762fe44c18977124a18540ae845b19e1349627585fe9a4702bc05586aa906302bc054883092bb261c3ca895b92ba256a690c8130d55347e5228d1d8f9e1be468dc8130fb534663868c349a2f16c42ff4bb1848a1bf436a491392262ec41b24d158872201a48bc90b1302245c3398cc09a272e7c4024d118226330421f8d0f99860e3a686c01b003e170a685c6fd0da1216e42d80889a131bdc3684c6b98d60e3a683c5b11629341646f846491cb00740be88e49a071f2c2948b2707a218e2680c6d10dba128267fc0ab01520e846774cfd8b4e330267dc59d0f9933e661e8362981330244ba4ce78e621b4a591c3ed0fd920ee41d89750fd121f60068b2311052116422887d011e022c327868e908b1a4c4228c25148921163498ce7149219c431d8a450fa21f6c42286f9147121164228bf919f228941cd8a1c908b25fc42289730fd21ccc37f8a4099f30cf405680ab10122fe42188a2509120e941ef8a190fda08ac67bc97d11820d8a67ac78d19e725fc4c0895499e302340458a2508ae2fe44bf884512e61fb41ef83f707ce28746058a2099df03f40ad4ced80be1fb2675c7e919d3017c4024ce78cc621f25dbc109176d339619e836299bf035466f4ce381ee0e12670c3ad01fa0eca66fc4a30bc1337621f880c99b71cc435f4b3396661f3266cc0af0152332e27387050a1d2d1e072836690fb332c5a38a2d0ce218ec3498681146a21f45224cd5887e2fe4658c38d18d72614584c96d118d21f63e887db0fbe))) (q (ReplayFast.packedGroup 6 0xd9a2d1c5a30b4a209a742c6f9155d3a0e0728a4a9d0319c40848c1a8b5f16bc4174e7f88c634fc1338e3e9cfb1f443ed4cdf927e304c3618cdf06cd39ee1f083649cf31b543688e7785ba092273aca791cd22bea1f4c5dd100213245d1422787d2089c1b14e7386361e52738c4a3043e1b52737c263003e08445b54e6d97262012735c843131539a618d84629ccf0e9c3f14e65888a0e3a731c57d09dd398637c87cf0dd5397e2da84c10941397622484471659396e4e78a451ca62bda72cc0eb1066219a626c7cf1899395e4c2834510c939560b28b249ca7393c336866b18db2c7c6364a35946a006400a8017127123a6248855b0b9e13cc29c88e89ca30e9c3ef4e4f8ff21ff420f8b1e91d312dc47488ef09b539365d28e1890d721ac42d4e4b84a609d2724c9251305391e5ac84a10aa615443fc4e4593063862721c4b30b9d21060728840980f10e460389e49c83169c2f749e587c2279271fc345071938f62f084950c0538ee21983e708c538e615a8c449c6f03fc20c83809c6b132436b4e3386060c1c10e4e3184c21bd2717ce19154538b615a8dd10e5138ae6e887269c53026c2bb8e278e5e264c15b4e258e021baa711c0450082180a710c1d90255387e70c8a4e9c37386470d4e1d83aa05fa70dcbf91525383e7078af49ab300c46ac4e19888a202270bc3510f9938562da87cc824f07640934e1383b204b2708c381070e0d44125405581520152707c73315d938360898a589c17007c10d852b0e5d38262f081ab0bb9381e1a985b70f99381616687289c07125c25e8a0493eb006c1a989f49c032c8c3f48dff8e662a22638c3ed0e6627e45b3cc310fd5284603a817e941b00c401783869413011402186f4940b1c9c4c9876a94031b5c4c7c213131d27f639486d30436263a4fcc22b16e927d607b89f187060e0416d824a93db16cc29485210c3e13342ee49e98e0a1f824f2c33f13c308ac1b149dd8866118a4ecc5b30982275e29484a093a71c443f049938e4e0b4c397498f859e09224c0c99508c525de40d8c708043272c010496f937625ba4b6c9b712d925ae4d7896a92d3274c4b44967939e259a4b2c9c712c9258e4d9896292c3269c4b0495f933e257a4a7c9c3129d25264d18948927726ac49d4939937e24e24b8c7cf16cd02764cd809c926f266c49b4933933224ca01fc02d007d00d64c8803491b7008c46d40ad85ee02b202ac02d00a90146016805080a700b4029402581420092025c0a10095009601b8024809700dc025409d9326027200cc0190139005e00b809c802b005404e4021941200824b7c9f9004125b64fa802092d727b40104969942200824b3ca0d00412596502802092c727c4010496193ca00824afc9dd0041253e500802092932784010493b93d2008249cc9fd004124de4ec80209267275c010409381260082048c0910041011602280208087010c010403f807e008201ac0350041236e4c78020812b0254010404180820082032c8db00c9003646d800c811324cc0444835926620d2428c94f10a120de4a788369067253c419482f92d620ba447c96b111d21ae4b5886a925725c44a4492992e224aa480c971120122a64b888a8911b25c444646b392de1aca453c96f114d224e4b7889290cb25b4432492592ee258205fc977017d248e4bb892491a325dc46848639302218a473c9811245083e473820e838f239c0e348d591ce235243cc8e710f1215649b8854923f24dc4944889926e247a3e2c9690f8922064b387c490cb258c3e2486392be1f1242fc9650f891ace49c86b290bb24ec359420f9112083a0e3c881038d02fe43180be90ab219405f408990be0222428c85d0111019642a8064909f213c032483790a20192006c837001920d641a800c906720cc006482f905e00326b2c0451ac923962e088e496e31bec5b84be58e262f92637c3a91b39162640d8c6e823700e408d431f814a0c7a0f3c0a303cd079605181e481d7009c075431d814a0c72119c029046508be014822e846300a411842598076096226ec03d09b9136e01e84da896f00ac25b404d814e1622012c0250099012e012804a8b17029c2c540e9804e03a222ac7d108a936a640a8da89bfb0e6c48640ad815a37f26c6c3971b1931a60198c6898cf00cc6334c79808231e2479c7d311e513be02284ee899f00cc2674055807e01522cdc0af0b3504060178100820b00bc0824103805e040a083c02f020d0cd60568334866702b41994339815a0ce20fec0ab03f9014601f805080a700fc0294b61808a2d82092c0410249049e0208126825701040954129808204a2131c04304c504b6020812c899700cc2654337815a0cda128c03104a1134601984d0899b00cc26644d38066134a127c031049d092e018824a849b00c41264249806209226d2c02f1b4935162a28d44885300cc2144c998e261f82379c393071e094c3e18c990de537f616683369bf71d343694df980ee10ba6fbc5270c6137d640f87190fc537ce27686f49be333cc4034def8afe15c43dd4ded8f6a15cc3de4deb8a4e37a63bf87269bcf12543784de58ce21a926f1c44b100d3786027815a9743094c5d04ddf8e461b4a627c7d3189d307e3e98c1e9bbb0d8c45dc96d1175376e3398aca9bb3090c3694dd78f9e2f9a6eac74d0e4e15143684dd383aa0f5a6e8c7470e92) (q (ReplayFast.packedGroup 6 0xcfc1b3885f01ca2c447888a611f4b25740fd85830d553e8e1158a43141627343b6856b0ee21f4c37682531622217c45e8b5117de3a543c4826e90bf08ac19f82271d4e0d9c59580df1f223b442c4cb5110bd0fa633185b107d2162435386a31cea17740fd81010a9600742664fa1806e00ec4ff822b04e53e7e05380a50f29111e2238771100d0fa61f4858917d31d745f44f939d8208ac51b4e5b958a3e6c578822b1486282c4e68e5b15a638644c2894111763e3e7c88f9316e50fa633185b107d1348e7c7874b006200cc36b4845908a348a7cec02f006626dc33185e4908b02ac05788450d593e4e35786b11f2539d63318d4a9c5f38bc73a8afe9c5f3df47178671139e291457f8589083a2bda757c6531d5d3e6e52289cf1f353b0e52289cf0ce63b0c574441d9c9e373c20e8d6090ab168419f80df02ca21527cac6630ff93e3601e80390be138be7be8afb15fe0cfc1da8f8d139e291453081fb1c5e26144c1894111763e7456f8e5b15a63e7c57485a11f2a21927cfc6530d021a9a7cec33f1cb62b4c2cf8a45139e24fc60989251f2b3e547cdcf8f15ed3e66026806512113e5e30d861302ca058431e8b249f2b290c50589cd15e208ac35786b11f223e4e19f82271d4e0d9c594cb2910953e4625987351d293e3e5c8841f12ed3e3619f84451012261445d8e5b15a60394644836707be08ac5788b9115ed3e2e0f984889efb0cfc7be8f879f0e2bec55a8f8988723cf473588089edb14842cd4e75888a3db460988df1ce93db62228f6d100e262c4218e749edb1db455a8af713ca3db45784f87888a282c5218ab51cea0f847c2c8e111be237445d88d1174a089c69f8f5787723d5c1db4f8386ce08ac5574f81955227945664f7f955a27945714f7d90362bfa7bdc79507be0c342414f798c9e16cc7764e75956a0f8473a495d8ee20c444ae4f7787e21fb27bac3ef1ee71cec3f54f71894632e27b7c3ef0fd5254e4a9877292bb25744034f6d8e961bec79a87289ed717747b4c4970a8a1332475c8eb165608a425a4f679e52178a7b2c6fb18693d8e38884c70da93d862d085ce9ebf131c7aec5b10bb93cae79581e486d321fc4578b270e5a14847a9821f06d2037c2e4816910ca020c7adc20d053d24b619f863b0c16352c1dc80d512593d6645d83649dcb08ac7728ed09eaf305c4038221037e0bbc5c34f5597be23127a9c6d30dae1c442654c3198622c8a7a8cc3106c93d3e6098eca9e8f1cec3998f4716553d365ef8eca862f0c5c39d878e9e97009c01483689e93252c3a04f478df2270273fc43907c220244c2898b11762c244218e7e9e8b0e9c4f44f438b3e17b27a0c705183d124624884da93d31f3c4f44f3f88723cf61f08e689e7710e44044f2d9e5a18c279cc7430da13cde36b898f0e593cd64c786d29e6706d41c74c8581aa321229ac6150a6a186a798c5150c353cbe02484fa9e5b075431b4f2b90a2221a794c19d01860402793c19d0bc53c9646888de9b7f0cfc6df4f238df6307a790c74b0ffd36fe1f58dbe9e3f15045954f1d8e961b5a78dc3b71e330a6c3944f17800e0a7a78ac29f077d3c4e1f787eb05820eda788c449088e2c42656c44519593c3e450856909f93c360848e65868a39921a6c3b707760d340b44f0b868a3b2a784ca1d002a006400b896093fb27f43e64f078b621782782c05f101106ee0dd80b902d13c0e176829e9e030cfc1f68b230fd615045c4864b031a065c1dc892d86ca22ec469464b8c9620dc4964eff802e252277ec01712cd2f4e0008bd316f12e2619f8b889df7080c15f829e9df32c343f54ef7816616ac2f74ef5865e1ef2779c0d51a953a7e74f8b109de313fc5134eef917e21dc09d4eed898e1772775c4c10bb93ba619f822706ca20dc05a887f02d13b9e6d685de9dcb037c1b44ee1867e0fb47718c17130a260c45d8bdf11a23a9c1138b230772191c770885910953b8e19f83ed10a2215c43f8ee316461fac323864910962e2611382c1171222da771c33f12f225cc45d88cf07723b8619f8ea706ca037c0b44b3d8b4a2cf2602c67b18093b7e14f83bc9c3b19643fc87fd0b6638746b64edd8f9e1bd276dc10918d53b66071813e9daf1ff43fd875f166d3b563808c1e9da702cc1c7482d9da2218c361834b10593b4635886af10553b3e73084eb16d53b3610b82b69d9723144c1838f10122f460848bd09d93244c6594ec790c624f43604ec589ce180a761cc6118be2c7c57b4ec18142029413b42f385d20bcc137486b871e3714435811a9d7f3aa45184ebd95b6309452e4ebb89621b1a75ccba51c353ade0728d249d6b1c443ed4c618cbe3182759c0e51d6326ec612899e9d5f16e46b64c25874e30924e3c9c30e96271a756c00306c93aae3e787dc9d53167c2f74ea7867e0fac752c0e706c93a8e0e784889d43006400a80429cef1b5436882111ced3a7e60788a9053e0ef405a81689d3b1d0c74b4e9b8e9e1b5a74cc04909fd3a5e37b86d29d2b08ac3634e1d883e2e8c5ac85530c6e38742f14d6d8ffa1fe46b6863298db393c32e865f18d93a4e2bb8d449d233a2c1dc4d6f8cb21ff43fc82df0b6635046b78e91035201e45ac86371c3b030c70e4e918b6619642ef4e8f8c7a390a746c7750dd53a2e46a898a844f0cfc11345cb86ce1efc2e586c29d1323ec43a4e87974e) (ReplayFast.packedGroup 6 0x2c8c3f58f75076e0ee439c87331d22288c7c28a369d2322ec19f83ed16ea08840c68f4b1612214c457829f05d638fa698c7330f2d2e1e1f6833f139228fc2228809130a260c5ef88d116461fac78983b9031a1504429894b117627e43a040eb828203ac2228afb1486282c4e683ed067e34c433b86791c5e25e44b988bb119e2e945ba8227076e111c1108b869c5f19e433b83ed067e2c8c7ba860b0c8619141dc8b2b11aa2c444c584469a632bec5218a0b139a0fb419f8ae91a6225e44b988bb10da0d9456980d51cfd34c657d8a43141627341f6833f16461fac78087390c9221b445b895d170b06fc0e183b91a62234a4aec3ed067e3b847748e91088d21b61f6833f119e2e941dc8447182e06fc771485f8e661e32416c8531e9103ae0a083ed067e2bec2228809130a260c62088bb17be234459187eb1eea0edc1dc8739031a0cfc1f68f4b16ea0d941108a431656212c41b8907114e219c14f8083010e0c444ae82eb1dd2013413a863f009203aa27cc97311ce184a1f4c8d512f903ae0b2816101d5001600284f882830fa44168a7b14ee050442f4855977a22020a0c6711026277c50b833f076a21545348fa308720f8453886770cf219cc537814114da168443688b71826233c5d2886311be0edc223820d08c62c4418c8b8490db0f8421c89df142e0cfc1b28ea701ca037c7178b0910d60e3c403811b131621b442188511c7b0c4c2314e2f887223844c28465088e3caa4dfc1fb0d4d217e53b885514d20f8421c833f1012260c46883b9076e262c421898511760d9469f846508c603540c4820303be06cc189857114da03940f288831126096466a45719026198c2f285df0d5a1a9c3e385710a961f6c283859a90ab204c4d18a19083a29d2416c3e9067e38f44df882d141e291c57e8ab708720f84717482d9f4a204c33883b51f463a7c42f88bd116e22fc6098b5111ce2e9446f84471e7e26b451189eb155a2aac68e86770cf21f445578b11045624045588141155216847c8882d001621540b28515021218643028c4d09da18ec35187f90ea2166a0a0c8130cc639d460d8f1102821a9a788c8130cc639d460d86a70182068c080485f9d3e204c19f8f7f0cee19e468e8fa71f02168442f843907c2279479e8365191227fc51b88e111ba037c5848ba510d6201a42fc33f16f2288c4f58aaf0456217c1b3886916223c4407280df023631ac2234fa7867e3e9c1f089e506ca2b6406a8e749f4f2aac5578c851ce92f065e088dc9eff2e6c7bf4e9f867e19f433d8673155a27ec519843907c23cf447088df11ba22ec4688ba51a7e0d9411383b9088e08840c48e9e9f4b2acc1f08439147e281c4098671067e0ed47d18ae70cee19e47d288b71826233c5d288df076e0ee440384630c220bbc18a8863162208345c24fa5902627945cd8aee9f47194c35387f90ffa0694744c2df084926fe41089bf15fa2e6c579822b1d122b843e88af313a2291c50788210ce20cfc5ec8c2514c611147d18367117a22dc6098b5116422e94765838f088e305c2ce85b10386042c588882d15a93e8e3e880d501ca2b542d88d171f37352c2f086611d7b140c759c49509993a263398aeb0cf619f44108b9b15e627445238a0f0ce20cfc2228e89116e2c845d2838f088e3e6a744c22b13a2291c507833f06ce035473f8ad50b3e039442f8a631f4a2c4273fc5b30c9e177a727ce891d3126fe727833f10423e147d389bf130a22ec75949bf867e20847c2844517a63e9c4228671088e305c73f822b137e19e475988bd116e2d445f78b211d823e841c78b1102123e8c20e8adb1d7a1f3c3008c1b021616744168ace9f4720847ce8eb10b42042c4164eb39042211473f822b1f460d9c20e8eb31f3926fe73f822b067e26fc45e88b717de2c847608fa1071e070c430c8610cfd3e9e422833f0ce611145e98fa7130a22ec4dfce7f137e08ac1ef8d3e9f4f1114339867b0cfa0cfc2238e7f045626fc1ef8d3f117a22dc5f78b211d823e841c78f9b962217a408b8ed110c526fe4df8caf15c926fe20e87fd0ca626fa73fc9c3083a2bb2727c8211c9d38f61f48e3d1cfe2bf47c48ab69dbf126c2ba84ee9cff39fc7c489af10260ed44228edf155e08ac70d8985117634fc55883df1b9e3e3e33487fc9dbf3e2440986b51d0a30a273fce7f156538f61f48edf1f1e3e14579822b10420cfc2228e19130a22ec58487cf189a0d9c1c787df01aa04241d38a6301ca044c56a8ae10b62352c2f08e3d0cc213327c7cf851c32261445d8b091f1e208419f8f9b1f4720845768adb1d7a08ac1b380d501ca39d45674f9b867e1f3c222838f0fbe044c1d38a5c9f1f3df44108e19130a3e3c422841c9f1f26cc4e1822b1332264401188bb12823e3c7ce4f879766174a7c2c82117371f3c5cd4d239042348c3a5897f0ff13df64108c4c9dbf208457e8e4f9482272c20e8af487d30fa453c441d9c9e19a420e4ec38d121a1c7504e5b894603542e943e987d20cfc7c34e2f9f0a3cf21f4ce2f1efa2bec1f48afe87d71f4c30243e99cb619c44e78a451d862b7c1f48ad31f362bc438f8af7158a12c419f8ec315be290c5058a45139e27343388c6d15d219e42d08fa30cee3e9c45e88b716a2233c5d288631f223a5422388070d621cdc5888e5d11520fac0b08ede9f4f08ac5218a0b139a)))) (q (q (ReplayFast.packedGroup 6 0x325c4b0835912d23fac1d389af07ee0ea44a4881d0fb200846ac843f13861ccc7e74feb801e00bc016815b1fcf055c0f8812c9fbb1c1c0a04c9786b200bc0168c97133e3f741d08d12992f26ec1a789ab1f9a26dc007801100260d644b4833b00de01b40898c97104220744d7842b004211141f38a0d071e0e7c584894911c23bc618d89dc992f0cec4dd8113069e26ac7f4839b135e10cc1c788c5175a004c008800f06b225a43e487db192e1be44e14c97802600440078c971a831c144b14cbd938630dc7a94c978b3e26644c880130022008c00784b10e0e1bfc4a480210e66162435786b1192e1b1c11485d31972038c06c86471649325e2cf811313322644011893d128a2c845e48bbd071e3ba46608c970ba63bc406c882a86b31f2440987df102632f43fe83df0ff21cc43e58d41136e26ec19d80130022003c1b6896106b219c47f389c3196e267c1d4894904560d8c45e8c4d16a226cc2588e94996f167c0728cb719813f3e115831b1f5223842314359801e00444098cbd0ffa0db41ac80131f9e2d5c49c4fcf8022003c0098813197a1ff41b6896106760f7c3e58d41136e26ec7f389c31fd625241158363116e2e947e789af1fdb19cc5fc4feb8b3e0cec0098011001e0ea41d2895f135e19cc6884cbd9026004c008800f197a31344b14cbd9fd618ec4dd8663136e167c00780130022194c49c8fe7138612c42e7890b174a19cc65e899f074e2fe44d74feb90263fa63e487de938f271c4e14cbd8b3e12c465e85ce9fcf004c0388031138f1ad44e38f529a7b12c41158d3c9fcb1bb437a8fe38e0a13ba7f0c73300412ece1b18bb30b9d3f7e4ab8bdf0fe13f76037806d069e0e842158a0c9fb712cc2558b249fb3004c008800f17e224ec1a78c8b12c13f5e39887330dae270a7eac86312e53f4e3bf8e269fa315dc31b4fcf8022003c20d840b06b13f363e58d509f971d3c3a680789f930e847e3c0fd07013f1603a80730ed13f0e210842300f111764858915164221e41c7845d02713f0620984151ac601e42a987f89f7f35bc32c87fd0ff2104c20a855300f13ef62cf80e51f77244c2e94fb983420f6a7dbc2d307b53ed61c78b43968623127d9c3d705a20f727d8c1c90d49372660583db060237227d7c2450da53eb61fb822b1f5134ce21f833d1a662c5a2acc7330636260c4c38bdf12b615643cb48eb809a23ac4834fab87f6078c235455d871e3ba421e88568ab31ccc3f583f907f60f9c3f48f990a7602142ac855b0abe1574325884b1976169c42c895912ae246c491861b02ce02e42fa4f998fd61fa41fd83f90a763e627d4c94111761b047d3c7c106c527b62d98e7f0c9e3ca431989ed0c6d15c633187f90ffa0b7c2b880790a9e1a8c356847d1f4b073c0fe4571834a06a42b84fa3896216842c4c5890d7d3e06358834110c93dfe1fe873f0fd53d5e358834112493d2e01e8b2b1de13d2631d8f5c9e6b0fb431f8f1786ca2ecc2e84f1187322432780c1d102493bc62b381c516213ba61c782f1072116a62d484d70be13b961fb88bb12820dac1b180e101ae1f041a086c10d861cf439f84a716492fd62ef85e1035a2fd2771c715009e1432770c6cb0d9a155a757c4c31eb938be00b80190081344e0fd815a99cf1dd43764bd3805e00cc2f24b87899234225c2c0a701423bc24fec67315b126862cb86ac92bb168430a494b81820402498c32f0f7121b63408eae86d3205c3fe42218cc6193c57541418282020453b844513be285c1f6833f044229e41b48809088e201c60b876d14ea252c1f687eb0e621ccc53987290df23cd21b4c5c51342285c1f6833f130a260c45d8bdf11a22c8c3f58f75076e0ee431f86470c921cc4399829b14e220dc4298a7306d229d2110c9df1342285c1f6833f14da29e443682211306111c4038c170eda29d4498894b92f225cc45d88cf076e0ee40df8089115e3bec5ba49318f9e277c4d08a1707da1fac71787310e6629c453985b30df227f2436c9a1142e0fb419f8809130a260c45d8bdf11a22c8c3f58f75076e0ee439c8733031a214c32588910c1a2194106823106c519fe3b784d91a2503ae1028230810305040758b871296111404042279dca2c42110c3ed067e2f7c4688b230fd63dd471783b90e720634325408199ce089c5e983ed067e0204110822717a621b445b867e90db2c8c3248f750c8e214c45783ed0c7e0cfc4678ba510da0edc2238f168cff089c59186491eea2f4c323883712620fb431f8081067e0d942e48b851dd2257433f83b9007a00e4469891b0be102060428081010e19dc770422797a6339c1134bd3867e2f4a753c8df1e7d339e63883ed146e2e6c37c882114463cfc47088df11762f7c496cb750fd6087c673422787da0cfc753892d044325e44b988bb1612233c5d28b75044e0edc1dc8447044206fc14f88af011200e41c7492d87da2c8c78086731c5e27cc49689f69d4f19dc60b805f1e012e264108e5092972e1c2228a3f1392281c75383ed067e3b8c1f6833f16461fac32386491712214c595894b0e8227e445b88cf174a0edc1dc8807182e06fc1778b109d4f28fc50383ed067e3a9c771c97912e622ec4678ba516ea089c7ab4ea795a228fc4e483ed16463c04339892d15b93a7e09e8e9190f224825c3c3ed067e2e1c7c48445101226144c18bdf11a2) (q (ReplayFast.packedGroup 6 0x348e1fb833d01ca0d9445d89791915344e3e8812f10fa0d6c40987df0fb6258638383aa90fb004c008800f006235044e78dfd12c20cf443e8d2312d1245e2d08917191d21f6008800f002600c46a089cf1bfa25846d9896d067a116c4c88033005e004c0088023001e344c41085e117a639fc4af859d0f8e16c431d89390fbe1f6c4dd8673074a044c4a487051366012466089191242304c491892510f223346e086150c2604ec09e90250722124c05a81e704aa21f26d9c9cf1b663bbc4e14db38022003c00980311a82273c6fe8961067a36cc4a388c11b6a2524115836701ca40c26d9c9cf1b6640c6689899ea05f207c38b87e29b6700440078013006235044e78dfd12c20cf422d80e50f9e36d44a489c712c61c146d987310e66272c4b28775205e1ca26d9c33d01ca08ac1b388b71642409445d8979117e21dc5d289991322008c8188f7f16ce1fa412b83ff0c8e20dc59588871622079c6d98c16a06720843f150318026004400788b711762c844bc83910fd20424089863f12de0d8449c502f85661dd413186eca05b098c37a41c3889a0e3c0e18808a0571cf474a853d0fd140a605a8166a04f0ff47b95025889a043c1c7501f8b66178a46cc83711b135066a09014a02f19cc46588891981405600780110026259a6a0c00f0022004c80a8d4112d135462d88d509a8326ac1a28d239f3a00440078013202e2584689895f01ca20544b28d231386375c6268949136608ac1b38ba71a81344e1d38d12a02b26ac80f89a7202a273a811c6470fd1407e0098011001e407c4b35021822603947da501f90420d6c22280130022003c80e83a5129202040098011001e0e941d3895f0dfe004c008800f12920d6c1a2803317b226ec0898e79071e270c4628c1313f140763f18fdd8dfe0d6c7ee4d13805e00b4689446d870611b41c24d0f8226343c66050198b42406280dc83711b2100280cc0e51e6940561ac802f0062405280bc359005e00c420d8384a02b0e6c1c15013880a0f52808c2fd0669403e0098011001e18ec3298939201b16842e8480d8ede19ec406500b903632ba804c4690322118a803c5390a7632e2802d00308ca064c0c78cb2a00706640ca8cb2a0030c4c6e2878e8cff19ec33f4fff864a0c2a7fec81b0ff93f5e01980311fad3fee1a78e1a9ff30acc3944ff7887e0e3235bcbdf0d6e1fa27fac5cd06cd3f663ba8ed48d6f2eb449286b70b9d3f3612b8b109ab307ec246435980260044007835912cd2ede0ed8a0d83aa0f622ebc1d702a10d662eb89a70f92004c008800f06b225ac4a2c82118590d662eb89a706b228341a787c900de01b422d8bb908550db637586f10efa098a1acc9450fb2175c4d3834f13560e6c4d7843300260044007839f12920e844af836d06b23f344db87c906761f2c37f802117361c144e189b3009212c46ac89690ffa18ec32989390b42173c4858911164223ec1c78bb709f535661f3831b1c76237c5cd8bdf1b06270a4a2c5d7134e0d3c4d5839b135e10cc1ac87c906761f2c0098011001e35643ed89c3102620744b4802107ce1ccc4ba8eca8baf004c008800f0bae25a440989449f0f1abc35888269d630a5414c82f9066d3a1e5d68eca928b1f244a287da938f08ac6a04945801e004400985d712d23f340388031128a271a6a0c4b116e60d9c3df8f86928b1c1c4a24bb387521f7a4a2c70513663f344db84b1001e004400985d712d20cec4a4822b176625144a38bbd11820d8c1ef87fd0c76194c7b08938976708ac258833b1d2a2dcc39887bf0ff21fec31d83df1765278618d826e8baf004c008800f13c235044f08fd91386175c0098011001e208440e89af00421ccc58b89790e0e3eb44a445d786b23f344db8fd9138612c44f085e70f920cec0098011001e1f7c7fa83f712d63ac41d280e51292175c11587e71d0e1b1a7facfcd136e3f644e184b113c20cec0098011001e1bfc01087330e0e25241158d479a8e3a527ecc6f913c1175e25885d7122a23041b3822b0e0e268a4f0c359006600b44f084e70a1927866ac89c31f9a26dc3e489b30962278445e88bf16a22ef47ec8ff513461f841ac8fcd136e1f243e580130022003c1d485d70c7618fc49c86810c663c043004ff59ab2270c7e689b7136612c411586c31fe71efc2e94fd99366278445d8979117a2d446ac89c31f9a26dc25887c9067626644c880130022008c00780e501be039c4cf87e1074e0ea44d7894907ee3f6474a8cd70c8e1cfc7f8c6af0d622c924f0cd5913863f344db87c90676004c008800f1fe203944cf87e1074e0ea44d7894907ee27827f8c3590676004c008800f06ca0fdc5ec896a86b31f2477789c306b22df44e54eef806600c4748c6f90da932f6748813a992f077c35243598022003c0098c9712c23f344db8cbd12be03941ac896906761ccc7778b6796ce0d927f7c9790fd53bbe777800f0022004c1ac8969192e25843e483f717aa25aa777c00f0022004c64b89611f9a26dc65e895f01ca26ec19d81130e0e1c144a489b304560124709ceef06cd32f6008800f00261f24017802d00e23fbc3ed86ff004232f40ef81531c2604b435580990e0a166a65ecfeb0022003c0098c9712c20d644b483a7135e0fdc1d489491f9a0cec0388031063611ac47088df11762f7c1b1822b19793fbe008800f0026) (ReplayFast.packedGroup 6 0x2efe3e986f4883b003c20e4b25840e09624e7cb1f12c91fc61fb87f093971dd437749c78be2159c2f741b9822217bc0dc8138883b206c20e42238452088c59249c38b3e174c115834109560d9c1b587c10686400c360882f0596213a1a0c22506820d9a4dbc0e50ce926ce6188b74935f1e047fc402d809200b474c49ab8f361aa233ac4b1176a267a21bc1110ce9071e0b18437038d19d633a8ea884d704f41358468934f256c65d49a38cf220224cdc5a71335267e11589c70f822dca253c4a70d5e1b0a4cdc6730bdd26662c987b2932319cc40449518b3e17c2495c63110fb15fc3934811836e06e440446f385f60cda2c5c31b07ee35e21acc4630fd60bc65ef88de841307cc352402f85e200ba018c20904020d8a017c2e508c500b627d855b0b15008e2528b24802712c47f9882880232c2448d86f2801f003c0088013005a269c0118345127620444b48359005e00c41c1838507be24ac010887d1fae1faa43ec87d135e10fc01689a712fa210c23189cf06360e7c4d1492b88ba273a408c359005e00c4302c4110709170e0898392804721f44d7843f005a269c43e89af06b200bc0098011001e00c40118b0911c2170c4e740238026004400789670c0a237c5ef838d04a60e3c084802d134e0d6401780130022003c0188383070a0e7c1d083df1292257c12a811312de1f3c5bb8d51136626dc1b08939004625a4307c63f0fd9008e2d080130022003c01689a706b200bc0188383073e25241d0895f00920e141ef88df124623444708c41121e21f44d789991322008c20888130ee626ac5cd802113860c6c1dc83b7096209dc15f89250b9e1abc305860f1f2d1dce408883e8c0b18144e746958b4218fc2e84605805a269c43e89af06b200bc0098011001e00c42e1c383070a0e7c1ef894908c60c6c4e5845d903a20fa161c3f306c60276161846280db223c118403391be2f7c645402d90fa26bc0078011002601b44b483f708ba267c019833d13322644017802d087e02741c7810902a6077c23288e111ba22ec5d28365100e305c0e180b310d502761fb89991322008c4628b0917be304c4708985162e322c1b18ea508ca20244038c17059215040c982e903722cb2036c45d133e0cf443e89af005e00b421f806d0ce2027434d8bf91db6054a04ec06d0ce221f44d7843f08ba267c19e802f005a2fe44c2898b1612210c1c7810902a6077c34a8c1508c901b60078013002201b4038c81312cd01b60078013002200cc4b787d300da0d643e6406d813a01b422e899f001e004c008803312de01c42fd89650dd61bd42e189cf0fbe0ea47a0814504c61aac04d859a8b871d14381826305fe1ca204ec06d08ba267c0078013002200cc4b7802f005a054c0ab83610c0a07c42e184ed0139170e0078013002211744cf8071013614ac4b3835b0026004400783a9129220fc040893b12ca01be159872e80db21f44d7843f08ba267c0078013002200cc4b7835900da00bc016876d0b86054c1b0860500de077c0f881810afa0274181880707ba262c4d5884317a5170e43e833d135e10fc084838f1612261469542278612115a037c99b005e00b40a9860503e22d82019cf9d00260044007845d133e40542f38feb0752252401989b70b3e0cf443e89af06b601bc036843f0b8625a4217900f100e305c6b582270ee60e32113c99913222c4449583f7004623145848bdf182624944708b170fda0d8c1138ea50f120b2432387408ee7004c008800f08ba267c2f38feb075225243e782531332264443e89af087e403c60b8d6b0112254458888070eda0fdc19e802f005a2efc0a981df08ca238446f88bb17be331c3b98b170dda1ce47a3500f87ee10fc19e898513163c1645d8b0910860d8c1c682671d4936ce31f86731e0a322a2e1c013001e40542f380331b66170c1ac8b629b674054409887d135e10fc0098011001e11744cf85e71fd60ea44a486531b661fe43988b9b107e270c7e780209f3b004c008800f08ba267c80a85e71fd60ea44a4833d10fa26bc21d830f04ae0e3458488e11d4a25a47ce89390ca636cc2314f9d801e0044009887d135e11744cf85e71fd60ea44a4833d04ae3bbe3398cd49d4b0fdc2314e91867a10f408c838e998f0fd47524c918cf613642f64c3d912e09625e9c43319212efe2f3833d10fa26bc1ac80130022003c084812d03a20e3c0eb843307ae24ea019c0130022003c2e28f9d12d211744cf85e71fd62f4c31d887d135e0fdc19e8033002600440078031139e30f41b183a9129208ac74889c293771c1c3f048779012305c430445d802600440078967067a2efc4dd8113198e204c7ce80e508ba32dc48983650ce218ec45f88770272077c353445d977e26ec6638f9d01ca044c19e887d135e36cc22e900e998f21f44d7800f0022004c4b48bbf1376044c663863b1a6d344e38c83aa922703944898c8e998f21f44d783f7177e26ec089833d006600bc2f289b701ca0d9445b8b21198d2efe6a889b71a2618ec07287d1067a21f44d78bbf1b660d946098dc1887e3b2a6d9c0130022003c1ef83f712d2350640987fc977f35444db8d130c7603943e8812f067a21f41ad80130022003c2ce85b9127218fc4b488130fbe1f6c3fe83ab07be1c4c38e8365138626cc45f84b1177d344e43e89af001e00440098d1312d2))) (q (ReplayFast.packedGroup 6 0x16c469440678156341c05786a50ce220148478a49011e023404580a9145a285467f8f0907ee019c034845b085e211440e8a410156341c05786a5130a260c45d8bdf16322c5c51c8731147a36b42f3868f0b6639fc2ee80d501e213041b2893706760ad482a4dad811e023404580a9145a285467f8f091a0e28c46a5833d1b593afe7848b4587ee32fa035ca3d00d62d144224e0b86764232035cd2708b61db44228d07015228b484780af0156022c04788250f9e1a94035868f0b6639fc2ee87cd018a380c84b406b8156341c05786a5015228b42d886810f9a341c0548a2d211e023c0358e0b06ae177449b8e038982380a683c0a91a0e28b20e0c809038217ba054c0a91a4f2894693884492ff0fec256c6490fd909ae32384ad0b9d02a6522843f015609ac054908f149217144bf80af0d4a19c483983a102b2042440489851306246c75f892317be3f32839c08d0116023c78490730752286484dd00f17f141ce05580a900ce056c0ac80c1020d3f36055897f015e1a94338908f1492116c046808b011e1a0422b8a350c7e183c6458bf112ba0f7c50e8a2102ba302a7b9c3f91ee53efe1898fbe9e97184c3f485130e621c9a64fc6f90fb912de35b84b684d709ac42248c78872366c40447d788ae085c1ee426b993e167c50a908f14921714046808b00ce023c46386490c7e191c51a8a45104220745128a4108ae2d0c50e826b07be0f9c510834f07ae0f540be8103070a0e0410987d7126e27562df87cc84d710fc08989d5013e265c1358bdf0fd61cc4399873b14722cac37c8faf14320c6c23188e111ba2c2448d8c05072604447e6426b887e044c43888c511be24641c98463198217c44e3802f063209aa5a1c0e507ee0cf45a1908c84d7027c4ea8997109615741a3885311322cac7a58b110726078413582589bc71dc46f14cd181ca0daa088c1110cfa17ba602cbc9174a30125a9c5c116a52f8e11f8384918f231c5208b45903a2912463c8c714522d143828a44968b327c2cf80af015229144bf90730a22143c25184d51689231e045808d011e231c51a8c9f0b3e28548478a490b8a13c45878a45147225fc4108a250df230e45f187e912f2243c62085cf191e128c50e86d5048a087c50c883d809220f25f1c06b0e6228f436884cb0b7e14a43188cd117c5231e30488c7193e179c05780ab0116023c34786a4993f423c52480af01560234045808f1462327c52288450d4a20843388681144a28d431f85a1213628e42d0863f0df2427e5fc8c39930a260c4878bdf1872173a84ecc2f0d29426e8478a49108a20745208cd9161e28a284cc63f1ec1425e1aa8936a12b0f9c3f5509382060e12848c3f908c5423e42288131489423621f8b4ea11714a431842838dea1bac141871ea113220c0f25087858a118a842c7310f121ffc841c3df08c542060be83daa0f71ccc83d507f8c7e1fa283ec17d0c6d41ee35f8b5112f61fa283cc92520ef23145a74e498b4e39244c84b559b42098a066c0cd16a941d62da8eea9873128c61c87e8a0e702bc0558de4a0e305640ad80c1025941be07e85dea0db1d3425f87270afa1282835c3310f6940f637e903c883f107c58f50699316419e4218462a0cb06ac6349063803a040a792c433068a277479283b6a0c30ad4396505987060dfc0d49058a0bf0d3c1bf905d881a103c03c505b86a20e0c1bf86d30daa06a42a9905985be01e2597c72105ba2cbc622505785660f541848728a0ab0f6c316872ca0a71fa43f6873907e2212a828c7c907ae0f740d682d100f1413e1cf83a100a1247e48f89888b5f15540d680788b5b16b42d7504da09a19a46b0875b08261fea826c7fd0ff210543ad504b963e108c3fe50498bc61b3c1c24fa7928222ec7d386c2a08f1c0c822c25f0dd932a639e8ca8a0871f444a25041900e305c40882e9162140fe1a987c906a228241a78e270a92125c24d86eb0dea098c5d8903d8e061daa81dc59910461ab281cc02b00521b1a81bc6b91f4d40d607b80ff03013f462d98fd11905049e0668126a063285400b8019002a257a80ac33d0719400e06381049fe706a40804d5d8706031c6ae4fbf86322cb2007c00f1f7d3f060078fc09f87003c7e14ec3801e3b0a717c00f1c5d2fa60078be89f97003c7e54dcf801e373a729c00f1ca521b6007886c97eb003c5fa4571801e15c26b6c00f1ad93b5e0078ed698db003c6364c5f801e317a750c00f1d4138760078e1c9c5b003c7164e39801e38e2049c00f012538ae0078e2a8123003c0484041801e010204ac00f0129010e00780429c47003c7114045801e0112504c00f1411358e0078d628ec7003c3b14d61801e3582622c00f188937460078dd09abb003c6ae4c81801e32023adc00f0eb52f860078be098c7003c6314977801e25da5d1c00f17452cde0078b3696db003c5b64079801e01e2598c00f16612c7e0078b1e966b003c59a4f47835a06841ec49cf8aa61332038c00f1fe624dc4e787cb1e8e177c0d480710ff93fe633988049e8f003c7f989370fe61fdc3368f469fe7198c03887f89fd715142954fd7833e05fa7cec2cf056d34ae0078d2a9f2f106c0d387fc9e8f373c4b24edb834612226a8c1a10301305660a89669a571db45044d1187020e141cf824a9863167c6884c15801e1d4c49b8b1f1026003c2118d610ff9) (q (ReplayFast.packedGroup 6 0x8fc36b514b91a223544c1897d088e20247ba87ed0cf2190c3228b2ca2930ac400b5147853608728a2c81b1885450e3e5823b08420e1271ac6f50dda1bec27745d98bb210842118e348bb31f2c1c291430bb22fa43ff51438f9603fc1c251418812101c03c513f8ffe44f620a913b882601e271ac07917d238d289ccb690e522cd416f85490ed544de3ba872899c30dfc6708384a09b205c82650878596421a04ec2c7013944d61a382551fed44ce4c188d11ae544c615483d4883f0f3c87f406780ce107a597c067165d16be03385aea09f019c827505180ce414282fc06720bd4136033904ca0b7019c82d441d80ce1072007c067001d3f060338fc09f87019c7e14ec380ce3b0a5f4c06717d13f2e0338fca9b9f019c6e74e5380ce394a436c06710d92fd60338bf48ae3019c2b84d6d80ce35b276bc0671dad35be0338d6e98bf019c62f4e1d80ce3872716c0671c5938e60338e389c57019c715401780ce005a00ac0670029006603380189ac7019c6b1476380ce1d8a6b0c0671ac131160338c449ba3019c6e84d4380ce350a640c06719011d6e033875a97c3019c5f04c6380ce318a4bbc06712ed2e8e0338ba2966f019c59b4b6d80ce2db2028c06700a1014e033805296c3019c5b0407980ce01e2598c06716612c7e0338b1e966b019c59a512f8596406a6a8c3db07aa074c6a8512d8e021dec27286eea2572644575512980ce3a8400a8019002e0114377512780ce196c32b8078a24b03f40d281a71f8e1f2c2ef512385b6093a890c19f0301447e0338fc30ff6447616e83849dfb019c00c8efca237154c2aa85e2a0b3019c1228faf0daa154c82c5119887e2aca88bc7c71dd9445635386ab0a9a166a6a6c81d1a994176033905ca2270b7c16e8386a2230bc484a4e1181f20e64708510f80ce2c7c39449ab8f3226aa77fc06700323bfa886c0c10249374e0ed8dd2a2171f24884c6f10dd6441e1838262a20b019c330866500f1440e32b8636a2031cb43938303056d43fe18082b6a097019c82587f898db019c40a8c6c9ddb019c2638eed0da21b54704855505ba01e24ddc7cf137537d61d28df4a1fb15d424d852aa1f7007c29282b8a1f3019c29080790caa05bc31950f78f9e1c1c3764b8d8e122e3285bc1d1216d1eae35387ab0d4943d60d181fca1e71bdc37650f18df61bb2877c17507b543b61568728a1d72e944c850e9904641aa449c8931115439e1fc831908c543960fd86aaa053186430981bf2051438e38d87bca1c3076c35441238246024286fc1d701a543764928ecaa1b7260c58d50d9888a0d141ca50d7823a024286ac59b0d45434e0f986a6a1a31fa402f8bf886670b3419950cf80ce1a640fc8dd10f7102ee05d8166975f01245d750cd9a2a432e02f9094a193097414a50c785b60f52862d095190f017c79d4565974a239c40488050c260bd42b28c86a1873f8c37650c1868a29f27eacfd50fd142fe54e822b14cd42f631c8631034205fa85dcdff151942e65508733153942de064817e9c5f019c00a8e2ea16b27940018f3ca1670e9c24350b180ce005c00c801512d142be286850f0a961342856c2fb052d41b61838ea180ce3a82474c7bf11d1020613280809e6b168479a4cb7867a32da767c6f91d9d411e033819d00f123ae05388ea844700a41114f35867e3cd20a0c35b0281145e28b906ca0330cfc80c4ecf9e463b3a5c3c755170d38a62bf8e289eb71df48234ec58fa63b12160c2c11eb53b3617f8ecc9f3b084c7ce4f0181923c02855c4a30a1142a60338017002a00644b54c5798ae429e03380150032005c5044b3b80ce2cea750c0171d4104e609c90a590f22452851c40b0ff942863df85cea12f111471f508f87ee3392839c3550f9941562d887cc9f9b2eb465c4ebf84221bc2726c01b0201382e1f68b669be30f9c7784db981fa0e741c14dad87da1faa693c39706fd341e21f901499ff08641314ced84c608643e64cd98422098a655c253178d227e37c889e984f207c7334bcf8b3e2c3a524c95b1a7529161f3909505e23bc2520c22b1d2a2e9c69f48d98426092a201c8d9080528f615a8728947303f41c240ab975a24fc0554a318036041a516c2531aad28a60848a25886632aa510c71d0a2128761fc87ea94331ac410086c0942b17942ef85b50999265e7268972926f2f3c1c84845867a2d3a418ce51185a0402057c01d020102ae6dc85ce815333b4403409f8e6e212a047cdf119750236115833d07ee33dc58b408b8b7a1f32035c7450ff1019e05780ab013e265c8478a49015228b4683884500ce28a43528671148a208440e8831144a290451c87cf19b228c45fc89830ab22f7c50c8b1907122872033ca4500d6423c5248d2700ce28841f38d07015228b405780ab0d4a19c421c808b14623d742d884a31c320d144c2898b11762c2447c88431b5a0e3c2328109026a309c301408b80ce288469384390156341c05780a9145a1a94338908f149220244c28b091176023c04585e70d1e39fc06a83e7011a0d1449b83651e1124de67f908d142901ae3e78a4480cf02ac68380af015228b452286a50ce201ac693808b011e019c49b8a310d1e16cc40289851612382c5b149378156341c05780a9145a29143528671211e29240358d27011a022c0478d4b01aa20144c288bb1d7e02a451680698fa2) (ReplayFast.packedGroup 6 0x47448de817d2406115c11391c501261254908519d8d064672910cd45092e025290dd1d5240616cc90d50bfa17e29f2611cc231d31487e2d9921d0c69140e2819218a43b47ac2ef521b8bbe47ac8de5219892a13ba7e7c3f71f9d485e1ce8380a3ab475421491ef15ee485c8ed8683003140b638387cf2059485e21486310b7e476a90ac5bf12c94756184830523a9484e5848c92a3ab4754908cedd15ed483e2df85c10129483600a8964a3d7030c8f548d591aa1f12905c5bf0b82024a904ce0f0fd5284626784d3003a2842903c5070a96134a8fac07500ee10aa8eac503092a133a8e8d1d523a2480c00b91f723ea47442d9835516c62bda902caaf07ee2a228fad1d523a2480c8fa8016a407076c0e98c82a4030c6c55751f5a3ee025c8e885b3003646f48f585dea3a3475400f91d123ea1b348fe801702f6076c31a8d450a4247fe37d84caa3fb0d5418291fb855e08728fad1d1003e10a4267906123d947c67078af8a3db1c1457b51d1a3aa47c428391f50d9a1c54388870d23da35148fb91d1002d47de18483010e5147b68f691f703b6005c59d8301043a0d448fcca791546020454751f78c6a05bc00b8b3b060208743e58630a3eb47548f88503003e134421491ef00ea006c00b817f061218dc3e38e30a3e7208c3dc51f1803e133c26586cd00ea15148f6d1ed23df076c0e98634a3db006c00b8b3b02fe0c0431b87cb043947ae0ce817ea3ab02648ea91e98136116247ec33f11f9479e568859f15b9476654c859f152d47568ea86f723aa1bfc8ec51e1930a20228ecd1d90aee47828f2c3991f8d47668ea91d90b66007c31885190e0213328ecd1d50dee007c8ea8701099d47561aa91d523b2478e2d98b62a3bf0e7c8a951d9a3aa477c388868323b1477e8ea801f23b71c1426751d586aa475436691db1fa216cc1e791df0f99476e34191d50df647663668355003e132c8ec85450c6a0f3c36f821ca3ab007c8ed8fd123c21464316856d099a1a8c352847923a947868308af6a3bf1b8c10e51db8d06007c268854b23b61a8c3528479104947763418630934f2ac44d38a74a3b7476c28c913ea3b718d41e187fea3b31b341aa801f099615142a586350b020f3c372821ca3af141c35151d58a320d5400f91d50c660f0c3ff88250fab1f543e651d58b661344388913f1049474e20a8078a3a31a148e7c1cd0d4947362a584caa397025477e51c98fa6180a877d05d21dd471e0eb81d107b947161828456a3870744064812ca383056c64c8054a1cb208c872508b8b7e422a7c7c245072e0e1a4bbc81b1f1e25da4d0c823134146fe2a585510d5918161a78604a37b16cc7e88d450c6d46ee65c85cf0b422b5a8b4c07922ca45a28dcc237219146de2cc86aaa36b1f341a88353008946ce06a815aa3631bf48d7c23916d546b61a98351233d46ae1208386a35303f478351a78dfa1bb272ac1611ca9469637d8eec87d30fa41dc51a38d2617728d0c325051d3cd60728a931e6a2ada8cfc4eb0089467600c8964a3370fdc2325199a0da1bc28cbc4eb0de9465635686870b35464e17d87b8a32315fc0ed8309002d463e04e831504ed3b660f18ed8a31b1e043bf8e2ea3171dec3be8e2ea313223c4275067a0ce25f28c3c1e11659461627584ed002a01128c1c019002a005c4b751818356040a8bfc0510a1d45f614b829505aa0cda8bdc079099217728bcc075034645d28bbc1a5035a45d62cd86a4a2e715bc2775171a20a177a87cc23f0705138e27183ea91271a1487c42eb864e1eda15fc20105d60afc449516f843208541494b498b3e2d228b6c555102a45b424481a700f20b4c1ec83d503920d5c3298180a2db155416c807903423d1c1eb82f706aa0cd43a282b8a2d70e9424284870656069c03c516981f20e028b3c63f0c31459620c841700f1458e6a58f5d0352154c03c4f1f9e3e18ca8b0c5b319063c7e31881750a4201e2133c3f7005e118c1b182c304ce224e12c889304610b161fb88e112f226147528465162e322c162904103263c7a8afc4130f961fec1698d5101a20f6a8aec72f13263b32001c46300060d8a8adc7d11a2d45462098dcc9f4b1ab47d286a2a2971fec3fc866b1f85432e62182dd0aaa1d9278dc2390da91d6622287588f4f205472947598b6216cc56f85b70b6a25bc3e3859d22a22aac3ac8ae107ce432c40486711e361e9c56e834522951e9e2d88adf0f8e20743ed87a70d462b6c3328dd0a2971cc456b88090cf2201c3b68c17145e27dc4dc844716222b6c8ac8ad90fd6452c4bc83b910ca059476851598e9a1be473086ed21fa085c3974f1b8b6216cc56b90cb0eb22b848a88aab07ce2b7c1a28807182e3c6c22e8adc9e371db451789f71372452c78d8adaa19716c43ac8ae122a22aac86587310b3a16c42d9915115561d64570898322aa0f9c56f85b70b6a25bc0ff834515ae1914321898311a22f7c4c28a2f13ee26e41db83b910ca3c4c14d8165109e2b6c417872d0e521abc2bc8ad91fd6455e37c86d0a2ab2f7c5f847598eb216c456f87c71771454e11b837e8eb316c456f9153150a204c33183a10ae21ff43fc87591f85454e2d88adf102616c456f87c70fb61bfc2d88adf02820ea42b851518b622b7c3e3882122a21f6c61683a5150a1bfc0a04e638dda398c37851518f8e453e41087dea29b))))) (q (q (q (ReplayFast.packedGroup 6 0x4ace3278c68a5631fb4957d24d24f229f2671caf7054e338c37b86fd14f22bec20e8aa30ffe0f7c55a831b1de23c9446e829b174a1ca4956c76d1635338e6718af6a55716e43408630a553209434086a2a53b2a840a08a8c8193032402052918d0a18d25e6c5b9179948763e38f2ca3eb07640e8863499c70a9c37b82a70d9a47d437d86fd1bd64874264929125521bf46f5929d0b6647e43e48ce31c2e259a954cdeb253a16cc3e686db250247e46718966a5230a9c36691f50dfa37ac37d921d09924a746f5859b25214a762d991f9253a338290ed22b099648742a59291104a4a9e342863503921aa2952d21313094a8e07d85dea54303ec8b8492b8a4e24aa94fc32105c121f6293887ca3eb0a9c8fa86fb0dfa37ac94f84c922ca47e294fc4cb243a152c948529b833e033a8fac2a723ea109c37d8deb099616cc94d929d8f920d441a991d125314a6e2d987cd0db61ca4168807901fe45c294cc0931df9477629391dca5231a14104527b876e06f40b44f03914e0ef61de8f03077149e61fb8a92a4e32de44d252358f9638cc9054edb83523b6a90ed22b246a440c00b5207a31208ba900d20114e5141e8538e31141103060608040854f2bdc15385b30b82319c2689207085201d403b87270e5a440428391cb8d0a49c27d8c3970705141e0bf91490afe18d2153d21b054e1a1493686330a0e3ec2881c72706061cb2153caf7243a1a0c93d921b2522440c38f84c3054e005400b91ca854f1e049408729054e49e42ef521da43618c490e8428a52f2c6c54e425b84b6087294acae115aa2a445f98a62a52708d410e417982f20242933c7331b59440e3848deb25223da4266926d0e4e440c03a878103aa499a948cdeb18ce134421480770e5a3cb48a49100a51f09041bf528d8b3e1622931d263237a49bc2ef528b8d06005a944c43f15254a1e0f9903aa50b0fb41de52838c0603047115281a2921ca293fc2ab0e5949f63428c82a4f72bdc93ac70124e949e603c82b701ea024a93bc63124de18da93acf690eea1c9a939d1eb0709430619e90c0a4e318d47d8817ea4df07548f54fe7888a2a924fac15b13ea3f9a6fbcdf7153949b67b484cd0aa218c2935caa508722ada934c22b1521499e00a817ea4c718c490e80991a8937de2198aae88db11b437c8df70c9e498a932c39b0701498e2368df70aa2498638284d2a4bf1a0c2c0521b8aa2193c26851ed86020bec170446d88da486c57b84970b7e1cb48fb8b0b079e18e40ed91eca4bb1f4c2ff525b855a1cb290dcdf70c9e486a92bc7d30f9a0d5c1aa8e22a4ab2b84548884514c549061a79240a43737dc92a8c66a2c30aa44b24e299516322c558446d9bee11b48fb9257003e458471481db003145862df9160a3a31f3470b83530121458600e852922c111b68e886cd1bee154431d84a308da076c92b84c115ee1c2c38986810d061954329801900f20c0417d82e1243645942294c63902a318a92cc65500f1495e6fb864f1bee474492ac6fb18d1494656a859f15c148ee3e4835106a6388a236cdf708da00742df923aa437488c927921b1972243c4bc9250a4a706ac0d6838488db37dc327846ca3d302648f4525195162c8c54f5233871e11d654c8113149d11ce8b28f8e88db47443668df718d2141c38a870d0aa2114c236847323aa45941bf80c524a111ce23984750d5511b622991d508da48cc928c35112c9493e54b8141150548ce1a9846ca3db15fc00c51d1a3da37dc8e8861f2466076c22c51d19bee193c8e8524d87da0f9c53f524981a60242921ca9d17e22aba8f6cdf70c9e47b291fd1650701464e1849192a41b006400b920ca477125c8b05203902a30928f6cdf70aa247b426951d198ce16fc214801d22c3458431c519d8d5611cc3ef51618342074c0bf4df7a3a246746fb923b23ee490c260920322c248bc04a923ea2c316cc8b08c83055a0f3439492478db61f321e0cf21082610541e08079248b15143965243a33a48ec8fb8df723a2490c0ed922f248a1c4425d8966a48b490c0ed919d247647dc8e8922b0e4e15fc00c923f8df248fa921d19d247637dc92186fb2455490682e8384a47749149018df7249248ec917919d23a2490425c9246a48316cc7b492410c6d492e53b8ab3201e2a32924d245240616cc6fb919d23a2422c5a986311ed2024c923c0950e0a3bf2922cdf7233a474421491ef04ce490c92287270afe0064267870512cd49161848b0b0125490e31a9241879e1cb26fbcdf7240646748fb8458a47f00544b3523d8b361aa291bc8570e72212a6fbd19d246e47dc8e88df703b638a400c92350e22076c00a801912cd37de8ce923723ee474484592350e2248f44b385c11bee005291ec1d3012217043195235a45648d42655237a47647448ce92372406116290ec5b3243a18ca91dd1f7233948e67ac8984a46f10a48f79233246e483c7148630a46f10a400c84d1246b01dc880523386121c9a8ced19d0df22bda90acb53242a48c65a992210c6148be00a857704cd41f64b282678b8241f2018c03104cd338e8b2835319c548b63c190a6a457151424b84caa45342dc31a5227867a2a2a912d1650709488e55281411521486e54c81411509484619f83e1077147565458141153d46768e891d50b66480c90d91bd02fa48843189211089e4672908d1d52436) (q (ReplayFast.packedGroup 6 0x3bf600a8efca4eb3c7c92cc65124b1431e863824898f7149c3bb8726979b113c94f487b8b6604e425fc64f0bb90ae660583db06020ae20bfc2db085d04e60bf81390aa2193c7eb446d8f0640b2153c5bf003205ec31c417f8272194c09c863b02fe11b41538af7161649d43b68aff15f62bc43998aa318f61fa2236c4bf02fe04e42a884290caa4ad20bfc1390c9e1bec23681390aa218ec251922b099600742df84950c72068495a90b702fe2f3457b8b0b0eda2b4c56f8aa3197221ec58d4bcd8fa62f3295ac07924b62bda931cab507ee2a3a930caa3256a2ad2917c7cb0c4a3eca8ffd05d069e4aca847c7d10bfd414645d908e9faf1be49304a1185a21cb24b3ca7715fa2bbc55092bd151925968a083d89257205462f462189121f64241446d8c4211b409c85510c9e4982310c6f908d9187e18182ff177d18760a4848288db11b457b44bf8c9e04e2236c46d0272187c881928a88db04e423682a7097e154430e91ff09a1187631091270c3a3ecc1ab89648c3b0d5415483dc897f04e423682a7245e259c2a8862120a218743e64139827200742df84971256284425f863094231ffc3fc86371e5a1f541e38fd6897f12fc09c849704ce24ac931928b092e16fc37c8705012e2842931c5bf24c54a2e34186850031424e1a784050736424a25fc1390b7e125c79686830032099c236892b0d0218dc0ba928b097e1c1c2df84a30df219c43e787cd069e319c964d1f1130a250457692bfa57e2a2a418c2fd05f23b7225fc707106212fa95fce9514e9424e1ea82f7090912fe25f801f003a4afc1a7840521260f54167824aa57f12fc38284d3104246fc0fd92a995da2b0453a8adb15162b3c52e91318b3e26da25fc6cd097e450489880789063208400e84bd0bbe20c41528078a53f0ca42444a11942218da945c6ff125520c68a0883124e71f241ea52499fae49ca64acc9514a9491e541822b14d944ee3ff84bd227545868b08972a463101c898c2a5253d41f621f8ab49a732fe45574cb795562aa44afccc514a124ae09c849715ee099e2df8f2d1256440c00c413984ce04e4153895f196e2d5c5b14cb7854e04e4133895f1a723a4c31b83c716c5257e69c8139054e11b44af9231196e0d54898495f9d263cb44af835520f934e615382670272491c92486370f9e34e439652498e0a3da2923c6f904cd48be830862d0f6136461aa8d90a13701e40d485de8f630d543d8507d87aa0abc9454cb78c6218cc2a2817500f1257e749907c84cf0a9c2368af71bd626bc1338355056a005c19cc17b07b9099e57b8339054e04e423692a925921f2436d82670e521514214862d055a01e42ef81a907ad102e1ab87cc86732bdc09c82a708da0ce41aa92471c710ce609c8af7054e26bc37d86fd00aa37ac19c909b1e421fe420583df082610541d68f1f00f219c434d86810d0a13249178f09230641c44b68cb712bd426e09c8af7054e26bc37e8deb067211b495f82670a8a18b496487c907ae0f741688079081206a484d81d92491426e338922f1e1242c477f909b21514b263e6896786ae259a133c26712cd4afe15392a996a6259a94cc57b0afe1bd28fdc35523f649a61308016a4bf1f241aa8bf2827316cc09c91db8df2476a6cbd26914f504e609c85b30852170415392bf15ed2fce0498095012248b2281c8230d4504e62e089670672365c2d986fb0996152c91586f70b8216e43e582a70946418494892990a061a0c35281df03f62b4c56f8a8f14c22fcc07281130271365e2e08967054e1ffc2d986fb0996152c91586f70d9a17043e590612522140c34186350792087437286df24bd1ec615a83dc86730a9c236834f06721ec42a885db224e41746cb92408f630a9c19c85b30f6249b61a78b62a4430d3c20291e4a43710fc5585161974a319e5fc8ab08f630ce42d985df01ee03fc83782a708da458463387011ed213349368f2d0a96259c34192cd002e1ec41948fa498cf11b415383390b66177c8b080f718ce3da438f926d1e5a1a0c4b3834f046e09748fd4c678b66177c07b80ff069e130c633516181ee03fc1a784c918cf417403c916107a90ce6153846d067215446338c6920ba302c0be922086734aa426787050671475e10f86c686734aa426784d100ee01d41538c4908da486c133834f25224b2419c840507aa475c04982b8a3af0d3c20283d504ce084c84943398e121c0419c882523ae1a0c4b292cd869e005c13082af06160f7436d862b0f994b26153846d2436099c95fd06112cd4a460bd9290a5531be436682a708da486c1338c49069e1bec26580750a96424c94c45038b721b3428192c8a5331b3474b8825054e099c95486a3254e1a0c28192bf25921f34371929923f747ec00b52c98f8e141c91a922ca57f440c77e5093869e10147889092a4431b341a784c520ba49041ea8c0b208e45861569160a4370d3c2a2842920ba1b341ea8c0b248205f482382ad05524882153c2a7259216cc95f921b1cfe1c14965cf6924ed4b2615392bf23b54b1e40987f8a58b243c2e952c3888a32c458d52c1961239928f5c5b324ee46f46a2809923d54afe37c82a6a45348a430052bd845626ca95dc2150f994ae618d8d80a5670e141bf83a10205338e3e586371e5a033a153cce3054e1bec95952b790863cf2643cc8717e14ad65f8805f1a29) (ReplayFast.packedGroup 6 0x4f2e3a690eea5a71d2c96993c98dae04e436953c788760c4c23453c58e163ce29e1c84308d14f0618d8a748cbb19743fc4eb78e3a3ada9dfc529054d4ef6294872ea777202440284310eda38e29c7c33d087e4e3a9dcc8c714b5395e72b8e18840f081c86c538d90460ca43a187790f69369e1d28da6a69f07ec83847198e324eb2981d3031309396600a80191cb1497e00a8019002e258a72cc01712d931866728365044a396262fcc6118bd48a60f886a6a2cf0fdc9c650539eea414a8acc7cf22b10f063a583c08ae3204c2b85021867a4082669c5bb19a536a61ab925e8fef1fdc6d44e1188323842597c355165d458e2d0916698e716bc8b14977903625dc6398ba293872fec4e148eba07223aa7ccc0a71f31328621f8ca0a1bf05f486f51cba522472a820c0a5208112d681c84b4a38316e491442b9869e0ae289cc2b5227145e60d59178a2db274c8e047f78fee45b288fc077223d38460398e10965f0ad45974dc9869e3722040c35b01013f8600c8fe0a6231a149a75093889e424a8f5c5db23d546c600f91b0a217007c8854e0b867e382a6c5c7cb1b154b661959310a50b0cfc94251df86a2477a8b1c2df22c53e5e3e98b14971b1f4c5c6447988f23e5a94dc65925b143e61a890f8a1f7026c87d50658bb641922fcc3c72535049e2fc81269fd7125c7f545af85be16ba9dbc0a3014a11aa9dac74b0da54ece3a593a58da24e943694e8b887234547459210a7632b245548ca314a94ebe2a487649a93194c9bd8caf0ff20b7c6308d5f1a921092240c481053132961cd90328b5716ac652505b847e416a855c4d521554a5694a853d125d4eb61d487e2a72f10e49cb53ab91922fbc13753a9a4561b429d3c23f16d54e9691593a3a2063e743964eb99d7225ca9d0c3a913a54e7e1d087e099430d146504e679042399a9cec34507da3ef29cdc73327330f9c3f589791612328a9cbc3e7067e4e32651c34519454e564db8a94a7272c241625391959a2a0c5688c7114d94e3e43282c499430b145848ca0a71b03947accf5905894e2e1a28925118a42329c4c2db00f14e1e061819d02053ade1d487e08f7b2a9c75b8a508a9b15542a687bca70b299465d8a7ea7070b743fd4d49833e06946a486350ada1aa29c0ced70eba3f0a65ac1a50d4d3186657865318c22e8c5ac854f254e32d29bfcb1b26fb0f845b7485590aa173a9bdc8130ca632bc3fc8fc30a92153c953933ca6f30c6c00153778e2605024c0c98120294dd60a08a88a6e7055434f87dea6774cec53153718aaa1daa99bc015266d27d607e83a113e94dbe444888096e7218c49e8b72a6db1954083536b8422010a9b4c01d02494d9e2228a96a6530b5416d84888ebb1d7499453658b2e45927efc3e71fbe32ea9b1c24305c13ed608b80df1f690fa61a283e7212a10cc1f453618ebe08f436b535f848e1b5a9aecaa114ce32ec549535b955229fc5a38a50a6b315e4296535795b62d3c52e5355833e01e29a9c0410c014bde29e92f6a6a32acc1f08a8ca69f3f2c390865502de18d29a6c52713254d2e2938a0488572cc4168842aa69307340eb8158a68f490c9a2c7e90fda42e439983e715653f8600a80171fc2253a9a1c397046e0e1a91fc397247d4d061958482a67f42e43f4533d80ea155465a533b95aa2b846478a90a673151c31c4c7b9ba231ea78cc3e717be234484a83b70e623c6299bc0170032253a99ac1f90d514cce92687ea84cf14a413353318f920e0290bc7c901f2485a4ebc5bf13ad4cbe08f8040836b06d40f24e1da1463872996d277203d197e58f865f166a1ff28decf2923792d7e14d8b5e90db206c436532b855a420232ec65d227a1fea994c65d0ff14c9e07d8e7ea64b2c7c3ff52e588720f8419f92e4a6470e7407c81f71bc14c863ff921701f22c7a98fd113224d0d7e1af86c2925f0194497864ca4770ad410e4d8b8f92362c91d4d439a861fe298ec819100212340fa875aa637092c1099304a6330d541ed4ea383b63a8a98bc30107ad32d63188cb50c694c5606a8cb2a627450422784888b9724fc60985cb12494c461cb8241051d012e424804aa5f3450497c4ca999521efc135530f86620e5c411916509093dbe39f8f6ea61b4254558530b904624d2025c04b09fd35661d18d58a61314a44c95307904607cc49a529f8a42418286fc357253e437c00a5305a1de148439650ef869e43bc03c5303867a219271cc3551c714c061ab929ea3a7028c05284689dff005477f5151a5f245448e952ff9f861ffa97ecba51a713dde3248f76a19f1de4194844f219e122297dd05d069e4be61eb83d502ea4bd250ec73f14394bde2a086bea5eb0ab403c50918ca2155a18ac315212112b61ff84ac91b30b3c46c51b7904607ec8db52f3a4b21a8a978c59700f14bbe9778247166e3c82977c2db0e9608fc7e1852122014bb658d8aa0a5d702643428d48a5d31924323884aa5cf03e41c34b018b662c02972c8d3130a0edc40392e3853634ba970c3ed067e0eda96fc1e3165931f61f68c7ca5bb2a7c1f68a8aa5b710fc55b52d98b66177296bc40705a60f5225fc5b3097d320e8938c82a5ab39a453a508186ae4202969cc49048e2cda968c1c310d54b3e82e83d6a59b22e440352bd8b7e18cc31881750a3a01e295ad2590c614a7e0be8b531f6649628b4c39922d1))) (q (ReplayFast.packedGroup 6 0x9343b091f10e0a0a9c5b18af908da05ec1e8922d0c4618ec4a487e88c474af431882e1093620c2236c7cf11ca2fcc38386f924da093432e87610c7218cc24d925908da0a948f683d8854f197493683c30df247c4382870707be2d8c5ab863b12c5041e1e1865d0f9e514ca1c926d11ca467c022944b092a126c270863b0ca2195492c82a70c72041c04b8b6118a64a443b08623104248c48a0916b0499188e32e876123e21f3c37682fd0eda496415286550c76514c93686090c460f54170833b043e09348e18ce51e3e3db43f4897911764d6c1fb8a8a9edb2adc21f92949e3f50543f680a912f222ec21f935a99cb0ea49b946238f9e1bb43b6809724da0f7c2fc817f0c4631be17e941705220ea40294c53854a49b417c825f1cf247c43b0824d05c20f7c4b1caf90fda25264bc894115da4fd495f4623a3e22b3c57c8f6d22322b6c6bc920108172f3c56043c38f9e102c00d801f0c461c14a2485b909de0f0c00b87810a0d0f0e2058623289216e438286f90e0e19744b182b506aa007c00d817b08a20f6c1ef91390eda1b7c78f821d0786103498d46238cba102c4b182b506aa1f3c4a485b916c211440bd83db07be314c3b6862318de0f0c94f905c98df1f3c5b081cd03ae10c400f801b0c123c7c6378ce51edb3db485d8a889edb3db485dc8071306492c5ef8d829edb2abca2e8a7299cb2bf453d8a9115e62adc6cb833d26f131be12e8c6f043a4a5410f8807130a260c45d8bdf0fd6339485d4f1f839a075c218942700aa3c7c7b6936d02a53c7e89888071306492c5ef87eb0e662b3456c8a892042296a311c7cf12c62d840e685b9003e006ca14931120c21b4c368862304221a9428086f098a70ad41aa87cf12c62d840bd83db039a16e400f8b690dd61bb489c862309de084436a896f8a021a924b1d3fd286d2526a24840b8cba0ed43e7840b0e0e1be43828c530b7e17042dc8a09004225a446d893312da253c4b7894912c61db439984b1179e1924323896b0862201c4c28983130e25045ef895b1d2a1fac65d8317203525ae2df85c1012225244a7920b0b721f2c02a8f1f12d64be49a780771cb2092c6fe4f1f8e66162c18d8f091b020f7ca0f4c5388161c1437c87070cba1f3c78f927524da166c03993012656041c9df94230f021b748c6908f18a63962995cb53265600542d789aea8474efc3b687811e1242c485480191dfe3f842c58020a77f28242948a04a6034efca118091039a0d5c3ea86aa881719743e794531e3e49d42058b61260250fca26874f0a5200643c08a0488171f3ca2993bf08160242472c17d11ca2d4a6fcc0751bf151768078806a8b7149c3bf8b68a8b3026c04c8456a8af0aa41ed53398aea40b2472d33911c951562df85c117e5514e2df85c128992d86a168b3b16c21bb286fd31721bd51461848782a89f1704205544d80860114378544b8c6218cc0bd942d09360112291c4e90a4551261aa8b62a6a7006400b9352a88f2a2c5588af5243629d4a22c31b1301510e75d8ac0a8830cf4544543fa6024ff44d78019286b005c0229434a87b2c3c258943b8f7e41eaa1cc6f10dd60c1c3c154379c721e0400b5435a332141aa19c4e1221544a621f8cb086731bb41308217067244a2a18c7cf1dba141c10b8338a85f1d4c3ff542d8de241b437554278e0e1f3c2778971284d47fe37c87cf23fe08fc5f9542989de50a45b5542b8af215d4375457d8dda15f43784da99b521f32a14d36b0de1509e27780430de14cee31c83cd0f991c6640e87189e3f01dc3288f1e934f20144d38986a3df1a140e691eea1034c5c840835501254a5657089d1148e2adc5488a63282a21141fa83f3118a2eb494a933aa82b2adc21f94149173201c39888b892bf257c58b8a85198a29324afc95f155550969e893daa8471a149fe4c4786ae311aa10c6830d0a39621e1d05d078616bc2a48634a83f0d3c60583d502ea05f446c92b2a83b0f7c6cccd991011506e3e482b3188944c65708ad515e62b1c5488a7b2262298a72cd0311dfe4cdc8c1925f1cb244c4784541982262942a0bc09701360c0c83683dd07aa0a4c0ba817ea82b2b8456a8a91282740845315411803e39e2a07cfcb0e510c861909312a69f0e9c9a7540d855a3f2c396465f9026197aa05c3a50e260cac1218e672813014c14c5407a5221b442a4807898a70e9c62954058e621db49665403867a3222a00c1a50d494bae4088464a5231b5416e86d0a3df05ec97592909edb073404c91ef1eda1a929ffc33d27a94ff69df817b26021ec404853bf812e02649df52eb8d4a150c97553fb8752326232ec8130ca632bc32e913d0a9e1a8a9fcc07500e61daa9fbc3070e5d4fd656084b1159d4fce4e28a0314762cb29f8c9c113fe28dc59653efa2460f529f6ca91067a2a445a38a629b0f0e9440f8d86a7d7113c15983d88fef20543fb90a2a62f4c5c1ed4d8f9c4604946c747bd8f7a2aba9f4c33d22cd4f9e1d08baaa7cb0e3c7329288a7c70ea45d5517d9d4245f29f0c2430db14f7e19e8a4ca7bb0b6c12853db85be10ba5aec2df16b94f663e88bb2a7af154c269465f8cbe1972658ccb1100d4f567a887eca7a7149c90786369797167c5e54b5d8ed64dc45ae4d758eaa35d29e8c07527a147fe36986d50aa647fc9e8c0730ecd4f3e1a7823f24754f36039824716d9) (q (ReplayFast.packedGroup 6 0x13bca16496b8f9e2c524b1cb6b1cf2092403b84ca92bf2b846518a628817102c56d494990263522418d42b093650b22fcc5f902711a663c0872e8c5b0e844f4462ba402118a19cc7cf16f50b8608386850f9e041c19c86ff029e207c170462398ea005a170c2810c46005c17046238efa0ca46328db70d324c4a19cc1070d0a053c08383390c5a18ac2dc85c10b7e1f2c3e786831042188c4188dd70df21c14905803f269e39646fe840511b20f6a316c14f0672041c9368c6d0f9e1a0434186230e0e1be4382862d00aa4d3c72c46238d062d84a1694370d06188c1704339820e1f3c19c87cb0b7e17042dc862b17e61a0c418458b84c64a6219cc14f020e1a0493683390df21c143838055269e4aa219cc7cf17aa053e08387cf029e1bfc140833918ea1a1400b4339829e041c34287cf0dfe0a045b08339289a00541e18c4686731f3c37f828100321df42c6881d0a321eea140c57b0afe1baa0a7c1070f9e053ca278281003e0d545b18d890c5620c404b81db0f621e0c19c8fe328610a063e78281289e162c2df865f17e5162e14081070d0a162a472cadd23ce17b22c5c65f0f9e513c3e6858b17e517e62a98fd68b17204c3298caf227a17e428e86368503053c08387cf05021f2c2df85b90c56162c418809703b60f743d882170f063f92418c7cf002e0abc1ee8b6106121c143ebc4ef1c61162e14085c10b7e053c3e7920b28a62fcc50489690122008438386f90e0a1db422b896a8503512414086f90e0e49b40a781070f9e1f5c2c5862d935e1e04159872f0c5a14a45ae90808b171a14945801521523c2485390b11dfe00843b68fe10b151f5e08382810e0a1be4383926d0ce22a2c57c9161241248148f88b17155220c4633462585fe0c0c76e44cf8fd21fb43999204850349b40a781070f9e18243408685285a2d84170862307860a0462380450f9a125419d8e790daa1b4410f8731099e4fec7b644cf8ce24fec26746238f020acc3978c470a520112170c68525160054a2642818f9e053c083868516c250b4936922d0786311c022849509361634140824d0ec247c408386710f9e458457c87e9241218ec1ef863705c205d403c85190aad163617e82f90dd9146634b87da87870bfc18186ec8503041c340876123e21a143e7814f245a2d84a16926d0ce2182412f90f705fa0c0c6238045092a138424d828106760f0c31b8175078e16349d680531eda1464149458d8d0219c43e786090d2e1f8484883a900f23db41708519843e133e6338985130622ec48d8bdf26b6257c58b8a8287871a4c3ed428186064fbc637414f820e1f3c04d92990af615fc375870719da026c04c87cb241e18ac3eb4107820e053c37f881d0ef6164c3dd87b305b24bca0a7c1070786026432e8281003e188c2dc814f1042375c1e486f90e0a476c3b08055269e133c28c92a91bfa084c11d90ee88db11b454644cf86aa194492c86252282515a1e4c8211851053e3118281003e041c1e1809b013219740a787070df2476c3b084cf0792146482e8457283d146628c858c906347c44c192c917be12c458b8aa68793041c04c809b0502188c267865d0786053c37c8761003e476c383835508ae20c447293dd043a0f2431a85750af23b72472c35507aa0f5c15481750c5e163403c483184a620c46d044cfa4b2115c917414f8c460a041aa801f0036041c1e1809b013219743e7857d2856094c12e8211042e115c1ee8da10c4a053c8ff94250da5053e3b0814f099e20c42c6905c90630f7ca23414f8f9e13942c787e1215e1a940a780508c475124140446d95a2479c5778a5f14ee26dc56142a789da423a140c1070786026c32e87cf241e0a0415386f90ec204e42918bf302fa18e42bc9338854f483c04d87cf0afa50ac31886390ca249640be9141012a13a425086eb0ae60a9c269933b28162d52153ce671042143c6d380508503041c90783c30cba1f3c14086f90ec204e42918da885031974083920f24da026c04c87cf0c1215f4a1586310c72194492c817d1b4a025415384e909421bac2b982630f9e1bac3b684a30c76094c09687cd19ca0cec7b6828109a6090c36987310fd225e44878b0908da32e48948aaa88db325456442818a1e0a043f043c3a8b6149c3bf934d241e4ad2083c7cf16fa041a145c2ad0e921ca2083c3c3020e007c31185b9051620846eb8c290df21c14277846d002e47ec84993dd106111b61aa801f0036025c228878328610a2e31185b9020e0d5400f83c305161c14277846d106247ec04b817b0f060f6c10b8edc90630d54108821310623b72236c6230b72041c00f828b0e0a13bc1e1870706aa006c1ef846d23f6025c3c194311dba094ca23905d0ca247ba236c3df05161c1432e83c30df247c410f8af908da1faa145c10706aa0f0c3e7828b11ca47ec04b817b0f060f6c10b86ec91cb0d5410882130dda20c6a2883d48517188c3e785b9020e007c1e1943909de1f8400d865d10620a2c82e840f06f2413c328859523f6472c6a2851085170f7c3e7828b27ba47ec04b87830dda094ca23428b86aa097487b878305fa38cca28828b282d20c600f801b0cba47fca1286d30da208f40bf850124b25002311d449020d11b64bc8941159e510c576410787861f3ca2a8106854f467c84741078cba1f3c1e188e517e6041c38386f924da) (ReplayFast.packedGroup 6 0x173c2e9920d0c7e190431e89691026412c3fc8f090e620cf416180df28952dde7508b76a907274c38894830fb5523619e92e8a917198c03554878fa2521aa44c43f067a3d62a43c5b11c45511621f83f728893f3e7e790b0a90b445c4e954838fb21a5c287548181f607dc0a9547f8cc6177aa3ec073055a443a876c74f21d951ee08494558ce24a92a1dc4e707d5364e0d6866e893319846c9411f8fa6139c857801f09321bac3788f97060e3b0a020c121023e188c0204c2f985e322a2fec7d30bfa0764a164b29863608ac21f8bf9067a33544c2800304aa250445d886507e60fd47c883670d5e2ca29fec3df0c1d4b3e3e8899ca3170d4463c919f28a94446a1d8b0ea20f139c6658f410ae650e2824d1111c753b163e78e61220e1bc26d3c2450d9e28460288510929b3b1476a81212315219e3e4839720b11d063e487c701fe41222aec7c9259d10ee425855d08760cf41a3839304ae481a29fc8211b4d0d762d781ad06b912de2d781ad0dae0d762a88497142201e2165c5b50982178c2d786d681d32f7c5d685a10c1e1fa42e782cb032a14fc425883700ca219c476894d0e8212dc074835d27fa249225bc00b016e12da3a0cbad0b42173c29f84b10e81158e00580b522c625742b18514a8f336a425f4b0d8fd22c3474a54778f9e2e227f7cfa91fdd3f3e3998fcea8eb39842758f230df23b3c108827b12c551ce40488051c36319c218876d069e38e470a8e0714113c2e5ef8f0a9f9b3f3448c4c6f992a50ac6374dab9b5642321b6c49506d951c605c886aa8df2e4c7a1535796124d5aa36c3db07aa074c113535388620f54a334d7f9afe4d4c564546b8eda510aa34c9832885519e2229288a8cb38fc23a8392a8c7383456b5461958e12c4579545f887e2ab26bfd3531afd516e55b863f15514fd69fa8ae098cb16346325457a8862614584839321b24a2293cc6890c012f4e19e8bd2a25f382c93c8b669e3f198c78f45378fd21fb429b818b225d4a965fc843f254951560ec85fea89f094c66a544b90963e1c35f5427902650c2756c8dd174a23845848e1b1d024f92127c5b10c0617fc0ec9426820301d403b81010036093a5e9c3e11d5a2f4aa23d31708ad510e58d9289100d50fe88c8c93151950de9478078a8631c1c73e5427a21a04942ef801d0cd613325f9c5b717e5027e39a809ea84b1ff43a98d60a8470844731436b843e0daaa0fc22b0e663ea2a0bc33d127a251c59088a511823654139813306cd505640f8c18a8171f2c2dd936b06fd138e34384e2a803204c9ffc7fb0ff2104c6b053fd9f0e1d027acc3f71eb1452e2d7914aa7ef32ec6798b1aa7eb2a641f48aaaa7df50ac29652df88c6119418792dea77f3b349fb53ad9046123262dc7cb0941047608e804f18b54e4696c8078a6a716842cf8ad6823b0e8c027870926e6047471784e526a6143c0778573183e04b208ec7090746013c8dc811d03ae07bc0488de109c203e4287850d0a9645949a08078a6e7097c1928296a6db09e437853538746013c6f0850f0a1a07d42a5934da2ca46ac03c533b8df61b4299cc7f90a9e1ab288bc711222d449607f83a1224a056a995c8130ff61fe498fc6671f854c6e08f919f177d4c4e1d489baa14f180409090a6a0bf0d3c1c0905f01fe0b7403c53018f9e1be42be8e34a5f3386c02f92b080670fdc18d803308c53c161fb843f19160b14782897ca5e7116c1ad92b0a5d310fc9c9908ca59308643e487cb0afa1bb43c087211e5a005a95ecaa31c162a3a799c2530ddd06de0db8f329c3b206c3298e1ca56b40243ca855b253d4ace8ed8ad29c0b1d2470287b4a553091c36951558c7645520d9c6fd1f5d061e0d981871e55408e39c90229f333e6469d529f8636095c795846897ef2fdc1c6529ba49a29f294cca9713662a0a94ad391152d49d692992b2a463126c277522f8eae1eda916c6f70dd5429e00a9352856f149c3e3934d0e5e429c00d82b6a0a73dd49749052a40b085c13151ff909e212c41791ff022e3ba25fdc23f28a51e367cf8bfb0f1e1e348038fbe92a300f401c895113ed47fe42b8827022e271a8f7c0d50c0947b612e857ca3b72b142588af0a3972db4121807887c7474c7df8b2b07c6118a8b5c4ef0de9458637c942ca2732f3c55351319de23c6446f51298e0e2d52216c485091645048b282df034a10b2672c70919c93a263fe8e890ff1447619787b48f5b1eb417b8728a1df013c1494d198ec6346285eca1b1f26285a85dc733152142d62d7911ca14f026429390bc875f0ebc1484f1b8e2a3c6a661c03b198627da849c3530701424637d92909b3b0e8c6ce5081822604ea74dc2471d3541162d5892485e33dd417890e69fcb22345884fe3865a090414c4fd7847a1b4a7b6cbe900f21ffc16d86d29ea30e7482c4e899ae23a2278fcfc10ff936a636481389b4b2a9c7788a6a8a47148c00c4d49898241cc3e68357289934860f78d209a8b097c8d34ced89c21422007c7d90272003c3b04ce584be1bba167c34f2482103416783da992b126c3754c6f89de1baa629cab714f62bcc55290b51521311e1fb93fe8fe30fdc3f8833d1ea12fce07885e0960316cc83780fd07424c7c1d08b0102721f824bac9751189265619e899496fb3da43974995871e26548cd4b5d801e4a6a5abc35316c52d563c09044962b)))) (q (q (ReplayFast.packedGroup 6 0x2ec46b8894f0eca4d3416e80fd0129253e2aa9144812b1d9419582990522014c12f84e11b461baca15878280e30e5c26085531ae21d949a682dd01fa09e2033c3970e061c2437e80710aa602540338d71269a03f4832914480cf253c03340958e121bf42a984cd0e061d8481e8e0300ce1b7c07e805325b101c6384835306a21f243e5807100ee15242aa85e301fa0ddc0299145051e316c8e88093812a024c38d428f8dfa1c0c3b083970dca1b741478325207d01c637e87090e060d4c1a78351072e459462887611ae21d94038934d065603f402992d90dca316c7e78e1d0a5d3f3e8f4881b090931468b287070e120d4c1a783510f920e5c398806701fe03f458f807900a60cac96c825f0dca010c4eb8c5b0a4a1c6c6288fb18f9617727aac48d039a10b27a8ca6115d22a8c56f8f378ce6169c6cdcd9b1c31314631d81f30906076c68b8aff15d22a8c56f89978fd219cc4cb41eb80ce0ddc1a887c90f9603fc58f80fd01ee0e5ca26827903d601e4195829900a613846d184798e421baa13cc553097201e40298c5083d71f245aa87cb00ee152481f84a11b461ba4029829480cf11e413c8a090f922d54033911b03d528261cb8381247e16bc2a985e284f31f1c3e585b70b6a3ec411b944c83d70e5c8898473247e1dac3ba903e80cf11e41cb91130e962c7c03387511ac631641c393312686417c3e5835300e23e742f184b9092a2df4378877f04f241b40f581af03a6120a23cc39722263cdc23c8a09163e019c3a88d63070e06bc82f82890906074c22c4a099e6e1bf4381839722264dc43b58a090aa61dfc36d85e30e36381c3e585b51f6208dc0484f378dfa1c2438183972226026c3c0825f1e6e4dc43b585530bc61f1c2da85b122d53cde88980670ea2358c62c93310f961bd475e85e288f307cc1cb871b0efe282458f806708f231640cd934318160d4c03885251c4d282637e8703072e444c9b8876b207e154c7d885e3046e1f1c2db85b514113c2603a8fc3242d3bfe2a187269dfb425c7aa90949d6b05bc31b4ea18e8e165c3d94ba7a2821144244499f81ca08ac19e8b47174e267a736cad30c7e2ba263dc77d0ef61c6a5f6cbed0a4e1a2c2dc863103421dfc6f5899318f62c7c9b84e2589ca389272cc53b1a7538be52b8a6f15762b244db8ad8875f43bc1d74e23859a0cd26e4c25319612f465e88e64806b013c01a4d5181fa51fa695c9911a4b2e4c4cd4b9f8ce62e7c4c84d11956e2aa4a2d85a109f241fa66ec8e712e5336e1ce8715048a3d4482d86d50f920d4c25d944c9853449c9964c15807200ec6ca42f5900a0bd44044bff87462ffa334d3ff17d219a420a87fc97772fbc47d8b4b174213ea5bbc67328e52ce63889485098e445c75a904f0a221a7459c85e486c70cf4a218b7f06c525863c4846a917f204c626841d102628d41ef8015280622fc5de88b7117a2d44072835b0f9e2ddc54a8aa712c2346a5bbc81316ed2586590812f16ee328c55d87d112c21f7a5bbc4b11a4a18ec2e987f90f7e336a51ac7fd0cd2373a510cad9155e4ee454e49cb87362eea4b6c5530bb925a62588a528573204c15c494f81fe2c7a169c5dd0bbe154c82342b988221ff415c82d30cb20b8215cc4110ff61ff42aa82b9069e006c4a78dcf00f23724061911e929f01cc0d58d1085a710443fd87fd0aaa0ae41a78d5105a6358c03c92750356084c688493b9376227c46c4939a692115a499c04f14410ae61a784110ff61ff45c88be90ebe0684929823f0571236e731849d0de11c6e0078efc8cbf408c59540458e963cda00ac01527fd00fe1668292806b166438d850e80431c0c4e54019867a2d1a00acb352849003e00b8015003200d4784800f12d2483460a932a801f005c00a8019008a00fc0078ec50df2003e01f8eff001e42a421f8017002a006422e80211fc21f3c695808e807f00d4784800f08ba006400b8015007e0e7c383917c806b25b48c1800f2152006400b8015126600fc46d80351c5e197c40990b112720cf4a4492e901aa40c41d481569273197c40990b1001e42a400b801500323bfc21f900f0f9e34ac403465f801e42a449c8eff002e005400c845d00420c6c4b69183126600d421f833d0f9e34ac32f893b146a169c33989911dde2d344c289871316046448d895b10864ad42f6493b802a005c00c845d1272003c8548eff0f9e00843ed843f127651e45ae8fcf129d24ee1708141127524e63e78017002a0064695865f176640c232fc33d001e42a421f896d2306006400b80151266236c01a8113108a4ba44658b0912d222244c2899b163624e4906865f1275003e4108c2912da460c4108017002a006422e80450f9e2514695914f074a0e9c8188113189a458472c8b4d127212fc4f6800e969b266c3398e6c92db00643e88015002e388c2dc8a35008a38bc1f586710b3a521c4b6845d1a562d348548821184a410c3ef90311e120e940728141100a24ec4c2890f0d2a17444b4863b21452d3600b801500321f447118d2b008a38bc1f586710b3a521c4b68cdd130a243c5bb925f266e3a8431d86f9169a253a99bc0190fa20054a1a4ea196ee497c00a80170fa2006469580451c5e0fac3388cdd1316210c4c288bb121e250421f8ea10df24cda750c0190fa2005400b8e230b7228d42ce948712da24cc46d80350962) (q (ReplayFast.packedGroup 6 0x39e23cec57d0de2398c90c9410839f1e7c3ce86ad039e1a8a3bcc01f00364dac36f86d28eef1ddc3bc871a8d8b3c2467844f989f21fa232fc6b104b110ee470897921ce25fc32f43498e6626144c189411612246c5ef8b4f138e04444bf9023143a1f041a3834916563f6c588843b0d89402e52f8add1fc3044c6954fd3950e29fc5428a830ce618fc8684e0d9c1a34cc5564fcf9e121802254c82b09522caa7e2c34f07b526ae2d789aa9eab1ca42bc872c9be71dfc6f94bed9eaa2fb27c7cf09056a37927aac7d1069e026c15983d5061234a47a8c5bb0b723cc6394872f0a9214aa5f6cbed0fa20d3c6f282b51bfb3c243e64bed869e37f4202839b11b20e041ea8a0907b6113c38d80c3033a2fb40c04f2da6062fe2784c5bd0b760242668c3f719a13bae07d81ad0bbd31561d08c549cdb1f44276828122b5389e7019309224e3d7270ed04b263e28d2045c357011537961ed83d503a6115a6aec54721f9349e1aa8d219a1a2d8a62cc3d725ae068403c4c5188f2177c7758bc581ea02425a9d08b16a60242135d09d20fd008e2d086950b9e09ac07180d900452e7e2df8bc490370ad498c46e790464cd211ac5b70b6a02442638f1a807f08d401f92928dc3498457f461d8e3609848a487810615082634482088baf098471986ec8b1713ac1e9d25d0d0e148a154c077055241741e94523a39217f492e4479a20a45ea20fc6d30da2091c2648078864b03fc180c6650bbd0a163e98cf11c0e0a12148cd610d46412c3fc854f0ec90a3e2c5871a85130a04a1642878dfa4162142d18b0dc109fe3e58d5c83df152487e8478830720845ed4043872e0a1c077804301220d448a9404380860a1c033811d0126060c7e593d709d6127424d81ef05ba0ddc9b8827f0f9a1f3c39782851e5a49dc1598522850b35fc57f881b15a509fe37387cc83df010c274849b093a024c0c18fcb00ce0e5c39885d704fe1db43c086dd0dd21c6c14881ef06562ea43b593710a9e3cb46f28aff100a260c5ef8e6d0fd109fe1cb85d700860a1c13f86ed06fe126c274801f01260e5c1a7872f1326389c180828f064a187213fc0430936007c12f8d27069e389a021c28701de019c08e809303063f2c9eb839704fe1dfc20f85d70dea0974021852518b60dfa13fc28701de019c08e809303063f2c9eb83970512107c2eb86eb0dea097c142827f26921c6a2ebc7c906fd107e16e823704fa1dac04887c70a921282144c28701de019c08e809303063f2c9eb83970e621db439087810e360a243e387c909420dfc11b809085130e5c144837f0f96316c8e8428983de03bc1cb823706ee02444ea8289090610c42eb84310e0e107a144c28926d9282622883d4929f1dfc3a8c7810e350a1e0fd83970126060c9a68549070e3f2c889937100ce04749eb87310ea20a1c0ad4751872e424c3a8427d8dd609f437a481b95f62bc47368b0f15891d461cb848326861d441c04301a1fe0c0440cc4510e351d460488431069e338c62d90ff0e5e1db436e85d79cce107a242caeb0ce62b8220fcaff1cda4b320c1c07500e6106407c8f8f0ed5024e1cb841b141220642428751163e1d4c0fa8f0901f245a41c39343069e0d4c04885d70fe606bc0498483083e074c22c81830a521a62049c32505120a1c04981d102a1175e2468487064a0a2414385d70125206620d8397066220643ad8935034e4c72242c81b090909fe12f827f1a421c6a242ca0908360e5c4a786fd1ae22e7c1a78c430aaa4d3403c832b091a12140a481ef23d22cec96c4b9f929e1bf41cb841b21960dfa4a7ca09173e0b74122894f0ec92e7e20d8397070e03e4621855500f20cac14c81490919282620d8397103628245cf4be18dda15f43c14b9f90360e5c5cf91131ac2310a5cfc81b00ce46046214a0986a631641bf80f305ba01e44a7c55518851b863e987cb06a2467c30142798b8216fc04840938e3620c47e94067872e019c03885530a92153c2aa827901261d4420d837f1f8e08dc04885b51b46128402984e9233e1b849b9871b103607cc87084868dc313541cb841b06fe0a24805881b090a10c456d8ae503d7169c5cf409380ce01c42a9855504f22ec42a48397012610140f5825d046e0e0c6dc821d09021d8439190f70dc216cc2d88f508dc343dc93b87cd0fa63d42240c70306620a4213cc0f70b6e178a0f5c093080a019c03885530aaa152404885b51b461284504919f01fa0df402981eb24ee3d420f5c3970f9e1c1c2408bda8127019c03885530a920e5c1c0837f01ee08dc04885b5094207ac37087cc8123024404941eb80ce16d45b180670b6a01c42a98bb1072e3f1c2a48da30aaa0e0407b837f046e12848cf805326e613a438d93070ec206c424785310f9a1b9c90e872f1f3a1144605815d1486282c57d8ac514c22ba456f81130ce6169c4cd8b4d0cfe24643b888391246240c798409597922e944c88e0d0be101c61cb8e3722ca50da033c3970f920d441a98067289a07ac03880950982154c7e2934d01fa0ddc13c409580e2019c0f587c906a60d44a2687cb072e2ec43b08331012a15242aa8da30bc603f41bb9408812b01c403381eb17621d841988fc50f920d4c1a8944d0f960e5c8b2934d00f203f47f1805309c2368c37588310f323d52038c06703d61f241a98351289a1f2c1cb8be100e2) (ReplayFast.packedGroup 6 0x28d43fe8d6122be2a7a001c31b000608ac85f801515d93ff63e888131a363c243e58a7f14ca1be418d817f1516005451a8a7d07be3bc479288e105362c2410e8cf784a6425a109c08d12ce04bc2d885b90b7a16ec78487cb0fa233dc53f8a8714ca2a4422e8a8d06362a0c31f8a7f13c6286c79a87ed0fd24ac41ef873304262a2279ac43f12e625f45d2884317f2305c4038469201219e43b88f2a99ef023409785b10b72179c67b89df14d229b450b8a7114f60cf431f845d07ee29dc30793d5087e25e44b980df01522c245d2876f25a133de22e8f350b62050419e85b90b7a16ec78487cb0fa23ff45548aa7155a2adc549863f0bee2abc742821316d60f7c10f8cf70c1d17de25885f69ffb023409785b10b763c243e5831b1ffa488c86a8cdd07be2be46c882b528b251b47a842138df22dac9b5821328da34b286ac21f04562bcc37c8b6a9ffb10fc18d833d0bce0fdc59f900f1d4a33744c08c17100e238410f803b0eda310445d8b091d9e3e4c1b281c310d6037c5664f358b6216e45738ab31392281c51f8ad115fa18fc689c33d1e09337619e843f00053236a2c8f50967f2c641fb941f12f1259e046861f904230922fbc73316190d8e38991ae866f2a5c86a8a4e8547337430a408d80662f6437f80330fa220843ef83a50b7a02344bb817f05461a1c8e642a385223c243e5871b04c2087430f82a30bee358488a847d1ff905fe12893dd27050236019882105221f443ef83a517b216c42dc85bd0b763c243e5859d0df20cdc2fb86870e36141c046878102fd0cde2ce85b10b7a04942dc8f090f960fac8e686dd0e364744046817f866e05fc53a433794c62b548f48ac682ff4a540bf8a9f15da31c45454291813207cc344911482ff2b9c52f8a8d20322a82046c2af089e0f7489083d480671f4401985f70d120a2438387d1011a049e40e8d12811b00cc34386890e36049c2fb85bd0b761f448b085070f020232019c5b10b7216f478487cb0b3a1f448e6803316f6346c3f083ab2362097487b876d066e51443c183c30bae087c0bf83d505210cde78487d100661f841d5825d21ee1db42d887cb00a600fc8d88d1b16f616f48e685b90b3a44a419b8293043e084c0bf8de505234d4c79a829114c62a449bf8aa482ff37e48bb817e852343041b1921712ce18fc958829112e62e949764967937a27ec5199167150d0d8e54183f706c50a46958929912f225cc90b8941121e2e94646929715021ccc75d40338b7a47342d88f0903fe16e43e886ff0df21c1c88f83ab0fbe204c59f86dd0bf602347a882b52182519c79a923f252a18fc958896712f225f44878c411176210c85e927121ce00cc4ef8a4b004629aa019c5b90b62447c94a863f052200cc18d8733209229f2046c7d107561f7c40991f114ea0a4457c8ab1011a2a2a59fc7070b621be437f85bd239a16e478487cb07d60494780809703ae2cfc5df821707ba3d448ea4b3fa23e1db43c187b128ce3cd459f923f98a62bf259fd295167e18fc1fb80a8a39b02648e641fd83fa073488a4b3f951a4a6c53292b9151121c676c8641167e21c290bca59149a293c31f89b2a41b29340a08a4ea3d32a4453d89b715e507f688a81a703f9344e3ed8d130fbd3cd65548a5114fe3cd455651d19e1245247a851cd89da04941f551958ee6204c6b087fd034a4654353518b8fa2346a6c7c5bb003e00743e884df0bfe180c0ec8d8e971b09745c651838fa21c4c68d518186a6467c88445718ee615c43ef4d438bfe180c12781d9221a1782640cc810cc6350ca3f50678f7e419a88fcae3157a29c45438a59133e2b2a88dca870b422a0a717ce2f1509435654e939514cd419e56d8f33953e366c52e4df7955a10e454d49fd81a602424b5c4d51e65231e4fe8ae2860f19cc46342f9860e0be43da42e38e0a139c4b5857f0a450a465778a5b157e2abc14883eb0c0619c434386890f963c242dd85bd0e36141c719821f16b634e2148c71f157e0b8c57988130fbe2bbc26a84ed052218043388abf14b62abc024831b075634e421f835b0572261454e8b0911f20d1427e90250b0a446a148c7cb0b7a16c42fb81a702060eac88f829085c7296c5578aef06360d845718aed05c62b3431f8df7087e18fc18d803315122fb47f2c3df20ce183a6fbcaaf153a37dc92183e720cd0b8e557831b0b62306c93c86030ce215ec38d82e31fca1cc44d78a9d1bee0f9c23192fd11b93f960248aaf063628dc4ff8d39087e26144c3898b201e3104584895b108609dc8c791350f1e11a4119876f03c23f920d3d11500ea069c86a4d7583f64eb2386c70d1ae931662aa85af18b125a64b48a54a2fb0e74973517b8eda2cc28b5c76d1a29453e20e8aeca28b412c51a85af2655446e0248a3713fe26144c58c411612210c41e8275226a463c11982571fc93ac61cf824503660a6416c8eb0a22f38e47844eb1848a3ac2889c4eb236943fe00f93a6923f247c3094b5b96b620f2877c35121c30d4c04850cb81e60242858c75f2551140628091cca1533434839509d8742227a849c4951d892ff618d83e708722ff441e4f538fa23c246944b91890e123417d8334896f1d2c5c887f9035a01e416d84b71ea5416e38393e2a08f1be4a03435786ae024281fc01f1cc540f67f585790e5140c615a86d11eaa3fac830479f9a92))) (q (ReplayFast.packedGroup 6 0x27d638d877f18ad171e3df87e90b8e1afa096c0fd074201548928cef18aa072c5f985bf025a27d41a984c91f8e4e241c145bf8b6216fc9674bf398aa0e8467781cb17e646a40964b5f9ed2380c4e7872696031c447334a77a7264052499c0971bc9239619e8c428bd715942098b351ac61fe22b2c7fd0cda373a045c8e5121e242c5d285eb01162b740978a3f140e20844098ab315fa24cc56891e7180a2c0484e850714ee2d7c1708ae70ce618fc4c884430ac92d7e487897915662bbc50e897f122a210c4858ba5147e281c4e48aa1268a10e41f38f3b0c8e19f44258b2b10ae221418781e508cd2c065688ab312f22a3458b83f70e62183c57382e116be2a849728e0e926717ac4098afd104224cc61f8a8c92674c4c472890b1792022c56e87cf0c5a0e8458080fd00aa2b9c499815691cb022c4728a8d0c5a0e8484e89bb00aa27d44728a8d0c5a0e844dd8055213a2bbc561808b15a2479c25885d301aa056c0ab81f1025a006c1a989f0926704244cd48e58bd620841ad808b15ba1f3c55988e515de1be44998ad116be2b9c68d8afd223236ca5afc7cf05c24fec94e49338df22acc1ad808b15ba1f3c98991191a362bf4925893313222b9a472c8e50bd62b445af8c3f95664c4c1ad808b15ba24cc573867324962fe2499ca3f140e272473f80d529112396559835b0bd6022c56e8a3f140e27242e288e5094612c45618c3f15fa317c57382e1253a0ea4499804f0d4246cca444c5f887e36ca61fc8130bd523960458add0b3e17ac2e788e516bf204c57e48e58b8a0d6c31f8ae705c24c4c94e45eb811628fc50389c9187e2acc88c8b9b15de17ac1d483a114ee2a3419e822b17ae2bf46268ac316be2a844e48a07147e44645598a8d067a08ac5eb8afd15ba279445e88b716a22c845e484a7287e44d484b8e91022e20bc12b885b09b219ec64888e50b4e2d745734c4384562f5a61fc7cf1ca1250e4a18e9497f70cf41158ec6842f1c143f1414f8f9e327a045c21701161c14171408b842e1f3c045899d0a0e01542df8813029d16fe1d0906f0d3e33ba0a7c08b27ce1be457e82170f9e2b442df8ab322322fec31f8ae70d02053c92e8aa10dba0d141f38ecb17be3c649044bfb95fa1f3c9368aef15423c2c9a245bfa086022ea3b8ab3042e1f3c82d929d2892022c8cf85ff239219c408485be97af0b141fb8ddc974713ac2914b039916522431d8ef28bf7007c2758ec4842f085c1d083a7151a0cf488c80030b7b1f3c38284e7183e1bc43b68dc8842f3c242de87cb0f9e27a458181210bf62e8c37a8211042e000ca05838303522cc457a4ba3a31a2bd2581c9e920b601543e787df0fc2056434d83eb09da1b740f891d115e928860ed8b6093ab3be4363497198f61bba4a4c43f14fd20c64188507262639fc25f864f237920c6989883085c70b8c60f4831906224ae38383389063141c17081031b6a47c452e8af9159e430454580e5225d1f5e27794388ebb0d448c041038ca6040a2dfd2a51519040e3b98d6f0f9e0b84081881317361f7c4ce83a71d11040e40981028a0f1f3c5eb41038b7e040c00e87cf0ff21f5c37c93810eba2fa43ee93ef0a0e0eaa3ebc7731ade040c2df82e10b821fe43fe82df275e18dc0ae8d6d0ce20f7c54f913318cd16fe08185c10ee635bc3e782e118c624ac40a8d710ffa2e8c5ac8ce30f99040e3b98d6f0f9e0b84418810318c624ac40a8dd71ae21ff46218ce327ba1f342df809112921c143e685bf1b12317ca1086831c661f5a4a4c7731ade1f3c41882e10206318c4958d7119c61f342df8091102a1ff45d1854f1bae310c9ee85d712924a9c38d494981320a0499e41039ade20c43e782e102061be44a48be919c63db43ff86d30f9a2fec6af49499ade040c37c87cf05c225c4140894892e335bc418810312e2007c37c87cf2556204c626942892e31be43e789708a0f1dcc6b786f90f9e141c4b8d4530c6e067c4098ed68a0f1be43e7801f235e08e48f6825d12e23c6c87b85050f06163414941038ee635bc170810310263a22081c8310ee635bc3e782e11442040c671850716062752510c0751ae24bfa283c8311ade1f3c1708ce30a0e27564ea80908a0f20c46b782e119c6040c02887cf16c636248a180790a0e1ff43ff8381070a154c2a787d90422144481f45079ade040c41882e119c62d8c8a180790f9e36242ce801f192a1c14995937b0e6219c4341868509de1c6c2839467246a1db4510821f101e419c61f4c959ade0b8467187cf1b12007c963854f0fea1f3c626937b254e1a0c58a4b03873e2c0a418d2c70ee61f3c2a488310df21d9416f8d40906320c464a93eea1ab13ac37548318af21e0c9ac8097106135be52088131add3ff60d482db06fa1092520c81312cf2d741704669902619a2109c1210d120faa0bfc8c51fed000e046905b0b623c243e587d112ce084c3b98d1b1026000c88c8a7715862b4437c8aef02fe12c45208aa116bf005457a4a41951a08ac19e8ab326a227947d388b711a62c841db8b5f2029000e40987731ffa000c0a08a67002a29d2001cffd067a1f444098d1b1e1207fc2d885b9000626b44f58a2315522a9c5568e85096208ac5588015146a2a4c1ef8a411f4e335c39b873511a61abc72a8d7280073ff43e88d1b0b72204c3b986f9067a10fc0a0800307be) (q (ReplayFast.packedGroup 6 0x2a7485f8a67034e476419b947715262cfc18d8aa510262a7c51a83df19b9069e58287050df22a7437f8aa10e0e29f431d87cf0006394c410886d154a18fc54d8681054e1a8c0d3859b0a864702436c5c510da480c54d85a1066d394e5338a7d15262cfc5528813153e28d46af92c705be465458f4b0594fa1f3c4d48a1f13ce2c1454c8d1b154a18fc54d836102122f64549946724260b12710c1f9216d2c16582859f0bce29f42e287cf1352287c4f38d1b154a19243238e531526519c8608e21058a2f5c129820111762c2448d86ed1cc63a443b6848f23fe201c73582c29ca7399c41087e317360e9419b4b05960a3df45494b058f9e346c5828aa4980719ec6014e3589ce16e4340925c960b116c53e87cf1352287c4f39467218229dc5eb916704a6087c52786ed0eda201c8078a6707522c12719c70b16f538864d48a1f13ce2a4ca338a769c0f15948a5904a9bbb16cc73f84bf0c9e4b2a64dc21f1935374e40985709b5320546d44dcfa7464f22112c2250b963d5a085c10b017d15ae2b582e910ad37262c384fe8a1b1cdc1148eba823f1f441c48051189a332c38284e70a1a047c34b915a810b168430a86130ac6059c04285149b53394c54f4da5848635822ecc5d9047e03da6cfc689024250ea596c441165a35a62218d6888831dc4220880681d32eb407486948b971efc3e185ca9ae3226412c44a99da21b0435f8225095135be7e5841e9adb0d84340864f23ea487a6a2c1d92319345e2ef907501e115be2cd856f0d0e345a6a0c0f70f9921c6071887098a303dc628436d803e0db2681c33d1f6925be07b896e86c7007c1b147ad803e46ba17ec2fd0f5931b6784928290fb340c1ab465d86a221f2154c3550551162e2dd858a8b6f19749bd410598da040a07bc5b50209024607b809082e305c4048416b82d602420bbc177012103b6076809081e303c404840ef81de02420bec17d01210316062809081a3034404840cb81960242063c0c7012104162db80908187030c04840b18162024200ec01d0209060600e818082530074094401b80360602092c01b024933b6538863f14d9338ea2d8aac8fe303943f84cb5847e3c2264fc3570f99325619e8f4e99234fb456a4c83950e050454d419b834a066c40d4c639ce2175262bc08b14bd31566bf8aeb24aa298c80b8ae0988718fc48b4c3f9392281c51f8afd01162a3452f911915664fa45684c29955a16845544bc381aa04240ab4b9f82da1ec25abca871c162a6a066c0cd02512d4e07d815292df199462848939b4a2a5243ec23f04391b2e7038e1501211706339843f1555109e65d835394f629b483f8a7083db066c0f6944686230d3c15a823f1b2247f46f242b7873e3262099cb09188209cc099839085632a945708d9b14c505ce8058ae6825716cc0958e0702e5096e3e98d891c2e438210dcb5513e905ce70b8090820f111c1888d9e81e705cc04840d38472096a00bc743035a1d3c92c81071f961d34069821b0a4e1c9439080f3002e16e43408f970c66166c0cd86a4802f005c130801f1c6a1f2410e823f047247e2079c21b0e42149c07980d3003e1d3c92c8fcb0e9a1d0c0f6868511261f1c2dc8e3504220ac45b586d512de1baa158c6fb22e9086e069801b0e8606b43a79259020e4aac15883530e5e3e74766821b084e02643418635056e49248d391f8884f007c00b921d1c690d4e069877f2622005a158c2b10d3103ce069874f24b23f2c2d991dd01e63ad407ac87d002d03ce3a792590b66477406988930e4a005c13085dd1b521b3c964821c81a71d3c92c81071f9603cc2d98f79264e4774095809102e603d431b8bc3203e352c4498da9162a38843e480d2825716cc29484c1185103ce0d6874f24b2041c0798091211614a494586710d024efc3c0812b13ae36a4377412b820e13545518ad315be51bc70c40f38e9e49642e091dd1f9605cc0d686370e421d2c3a181070e9a1cc40b992590b8218cc34286810ce20d4c3e4842701e6034c09581f722d206bca3383df1b322bfa213caff151e2a8c22283ed1b310d4e38d85c10f9a35141a991f8835b1d3c92c81071f961d2c0d6801d0b8205cc31991dd0d021a143e786f916ae2c543e68c4d018a208434d8427035d06b63a79259035a0244845852925161f3c37c83c30d3106b60d6874f24b2041c7e5816f0f9e1be496487cd0c5e2d4c3bf915d0af906b63a792591f961b2c3e385b90df22e7c31a85270e4231bc6968e61035a084400b86d503da25ba5cfc6850d0618a45a9c00f10fb452434c46cb8e9e496431b863323ba224c39086810e3606b600f82612601041e3a78fcb02ea1b2c08382e10b66449c9938e7f18a203d47f9881a820f041c34286831f9605d43a792590e3621f43a58671035a2bfa43ec517241618da28bc7b123222da20d6c7310a521c941ab83dd07b610c4a0e41079f9605d428b881b035a1d2c3a1874f1906041c3a69141104a32d228bcfcb02ea2e7c1ab874f16a6145c04885af0356170486f46cb9f9605d43a7874d20ba30fc40d87250d9618e45cf85c101211b2e3a78c3f0e463f2c0ba874d20ba206c1a793171ba61c6c43e93d30af636349298cd90d961bba61fd3cb260921f643e874d28b24bea28bcb53241e149c31c81a102fa01e428b809086af0d541ab436b87be0daa5f9c4bb19d9) (ReplayFast.packedGroup 6 0x20841b745ab97b20dbe09981150f9e2a4c67c8aa50b56519c3ee836f09ce3c8c17186f10eda3c2496687310ef10dbe67c813315262a9422e85ab0fba2eaca338a4f154204ac54b81150f9e26a450f89e7152a17ec61c8bf928861db46968ecf28ea0dbc1228d8914ce2a6c33c8b048bf704ac54b8a931352287c4f3859d0f8616848b38a9b14fa0e7c2fd825a8fbb293c22e8aa102562a5c08a8a9d21721fc453e811f287a2a522d5c12b152e04cc5278a9908ea476422e8cf9154a2a4c55081151352287c4f3946710da0d2461c8a9c8b53204c3ee41338f9e04cc9cf8a7c82671f3c0998d1b154904ce22e8aa102662a742d48a93167e308a2d4c133153a117455083a702562a5c08a8f4517562a545e78a988267399c54987cf27f616a4533412b97721be43e78d1b025629f45528133152616ac52781151352287c4f38da8977304cc54985ab149e04ac53e81151352287c4f38bb9154a36a6a4692f91a6e3a0454c4d878ce22cca5dccbb90e0e33e63e78d1a97732a742d5812b02661f3c85f83ab13d22ee40998a930b56293c0958a7d154a33e44bc89a9143e279c7728a9499f304cc549812b14fa04549798aa4826736a43e781330a731be45ea4133825616ac52787cf02662a8437f881f282a361c73e8a9514ce42fc860804908ea24dc1298ce7153d04ce6da8a9d0256299c85f90c10b56293c0958a7d154a1ccc08a87cf1352287c4f387e919f225e41fe83ff128222ec36386c106ce035c0998f8704a6212c29c84af10762a543b687050dd9292610f8f628b571f3c5c48a932626299c0958a7d08ba2a8418d85a9154a204c5cd90bf19ba2a7c1ef85648b5304544d48a1f13ce344a095c12b2626157e316812c825704ac33185a8825711742d5839b073e413c552855f0df2329c095874f153d04ae2d5904f073e0e6c22e8aa50abe1be46538d250daa13243e78767025601e454d83250b622a6423a8a489a4b0dec12386cf199344142f24ca78da6107c123823f12dd2c1618d88eb113a226c5f78bdf174a238c3f48441182e421c7d5923691d7012437c87cf107a2d2c10f82530da65014696455f94ce2a4c550831b149e171408a89a9143e279c54e90b9268e25e44bd897d12823104584895b10864d7469d8fab0abe10f49448315160a23ac59580491622095c5a54b058b0604542c38539152a41ec66587c1246510f621e81e108d116ae4f48a9508ba2a8452781150f9e26a450f89e7128a141c44f87df28ce2a4c53388130636012455290b9259a4cfc3b7877112f225ec4be8c4112b6210c8c78d3b08d240242c39186822b045454b863b1352287c4f385ab10262084552946715262c1453e948901aa0b1473f8d4b16122a6c54c8c93132211d48078c23a626299a582c115152e18ec58285b120de0a125ddcb39023d2c1608a8a970a0e299c2d588211526204c552845d154218ec3e789a9143e2a6458284f116722a742ac8a9f1c362ddc3388a9b1743422c2d98e7f165b385c0484b05953216ac4108a93022a2a5c2838a6708ba2a8418d946710262a943e789a9143e2a540968a4f08ea01245248a9b1cfe12fc06a84a3027621d443988fb11c23a6480483150b0e192a524cd2516ed16ae08a8a9708ba2a8431d87cf189a1f6c5cd8a950e0e299c2d5812d128a293c5498049117a11d458285e501aa03fc2b8813b1f4a2a9443a858321722922582c4a3160a16d426680750a963e92582c049064a177c7d280d50b06393c09d48bd928a16c47ae83251f4a15be2a5856e8b57045454b87cf0fb61c1c5338b9b153a313422e8aa10c7629f486090bf0b56352c7ae80d509460d9c72988bd16a23a5454f87331313107455245ab822a2a5c5cd8a7d0f9e1f6c38390bf2182299c22e8aa10b562a9454f841d0aca2a4ca3383df26f116ae54c81150f9e1f6c3838a6717362a746268a9508ba2a844d48a1f13ce42e459f8fef15260ff40cc9477149e11d4024893704aa095c2d5853d0a76308c74a45ab9656212c32585ab133619fc4908b11119a40920d3c211049104562e287cf034e117455081150e0a18b468d8ca5154a519c31f8a9b1c6a2a648ec847510da2614584891b28ca2e842f8486d95261f3c4d48a1f13ce35a42209443101a2c443b680110875045608a81a70b9b1f3c4a24115834e045431d87cf0b522a9431f8a9b0b721a0492e84eb21de36222d4c81320962a7a08ac1a70a0e2a5454c85c51526069c22e8aa10f9e299c18d81150df2427487f8a4f009216a42e6883d04ea087c1298b6b1bce1b522e6ca670df24274527804911462e5427d84d51d8916a63e781a708ba2a845498a670df2427452782a710ea01242e69080866f10ec58842a780922fbc5dd8e71107904565338a990b8a4764549845d154226a450f89e7153a12c41538813154a192432390b90cfe0cdc5a8895b0a1a1afc9ae8b2b10961dc45888f870cfa35a408a8cc913110cde4bd8987143a2cb2153ca9d034e299c54c87cf133a293c08981a710da2a642e291d909621f3c4ce8a4f0092043422e8aa11352287c4f382a7032e0cdc48e85a9107a227449f850d1fe21b0a2d4ca99143e279c2d4822290db18ec323863d154a2a6c8258102866f01245f788fb107a329c74c85870445043608680d9054f174c852813a834f171453e8b050dfe1be438387051542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c8868d4a8427084c2c590ef0b622d8a109c5b109d643bc3ea408f8fa214bc4ce83a127ce023c2d8906f235203f434f86930cc245b475e915a811f14bc84e852f0fa22674409861f07ca084c0478af884274f9c40887810efe1b74109871a811f14bc9f387070fa2267440983e505c20d3c1d0861f011604bc34d8733011e2aa45368acb145627cc18d8acf1e6a20443f5926d0f020f7c7c7408f8e660b8449d8ced19c618fca2f8ae510221db4047493b8e660b841a787e912f22504487893b154e30a42588ebb1936175249dc7e9087e4b343b6881114ea2b9451d8a0306363cd2408d26d1e120ad46468e388d370b841a783a1025e28dc4ff8aaf24022b34571863f1e6a1fa4307873115da0f7c4d7837f12763792312c63f20f50f9629793e70e0e01543e8899d102604ac1d0861f01160f945578aa7156e2aa439984b10d3625044878b090d7e39943df86248d372adc4bc89850fd2386431d8ce30ce22ac42dc83612116362470b80ca8c4b04241b0815719c6333a1f2c70700aa1c1c095881301161f441f2920115e638ec4708aed16121a6a1f2c3e5063629ec6f3897916121a6c53a43e5a8ce04bc2f3862507ce0f945078a4715f21a6c58488e1130a11a460b844710223caa34dc3451fee399412981091be630ac0ac869b03e20fac36e91d08c4b118c47088df11ba2c245ef88d1174a379c5078a47068a39946b981c31c8e2c6a297c61f011604bc3e885e7000605144b1862510261f7c9ec8cd30a5e04ac86094671a2229fc53289e314360c6c76588d123aa28d41ef89dd0772238446e8b09174a4f940e18d151c8f305ca384d119fba04aa297c81327fe29049eb801524ae13ac92e8e4709421a1c2974cd390261f4473a866302961ab42b78f5c8c4b258c30f8707028a18945bec12b24460504009462592c60514001805501161f447298b7d0fbe30ac0908d11155e29a453f873304562ac47f79257231a0f7c83984eb19a640b476e86810d3618948e2815b07b206740e84d118fa2393c8f88d109c9f495c8c687d509d6334c76e833b0ce2513a5bec003028a394c3e88b7d23e22ac4688ce4f15152df63e8925720e61f34275833b24ba472433886810d120a3c0a1918d0c4a26bc3978edd0e622df428982531e0e33546888aac9ca72a4455b925709d64974a3d91c892c7000c0a28bd90fa2346c9f18e1d12c5393e19e843f1e9a2c5a70ec58b24ad258e04587d102564304a3392231e9a4ccc3999374828b000c04587d127f61be45ec8d1b0fb60f4c2c584ed184a258c0a2863b0d264414300810902424cbc38d8fd7047a098439885d723f634b419d812b28ce1db47298e4f004e38749668ab69c3b04ac70e8a1713be328453d4e1da8ce38740954e5394fe29947ef8a90828b1f4468d87e10b16000c1e984ed17b24fec6a5814501aa03ec078868908f21c6c7eb823d04c21cc42eb91fb1a5a0cec095876d1c9e29fc9fb8a649c9f519c095912f156e29ec70ecead1e79258e37c87d127f6162c001896325762daa0a2c7d10c0205143524c2b98561802707c645109d38060ef86aa948b29bc5228adc9bcf1ccc84a4da9a27a17940a593389adb0d446904c2598ee166a5ffcbdf26192d5e3ce83f10136025c1308b1522c220a624a8e7887e339bc3ce40238c7e008a085ca5901ca2b2a009c7d315122a3453287331436278c4d283b51bce3dbc99987eb1c020fc454790c1088a20846128c4d149a2a040468ecb127e2eb408580131505042e49f863b076a3d746a58bff09463da406a87bf0d621abc3638d6d16ae190c72a810b0445004e41490531b52004a6f3ca8f12fa210c5ef83b50fa62a3453290c11be2111453f8821189a000c7654dc79282243c35f85d31b5303647c34cf3828229fa611ccbb19e63fe25ffc93f17be1afc3f484a31e9103a631f80e89773110c9754b07903a2672582c823066216648714aa18c8a371a54ec1d9290126fe88289be953326dc53a4a9795ee117470747f18fa61fc23d2c1f310461e942cb8ba6952b1a1c344871a94fb31ec59d86ee94cf19846a54999904631ec4cc8c7b0e360ca43da4a4f8fa626a430149e78fa626a48e485ff02420a224d4c7d3160e3c22020c4eb09da1f4c02041c18cfa07024c4c32f00f107464c481d10035262606481d1030121b6567907f15c91fc627685fe8fbb212c04f822d0d8d15462a884cc8a77205ca45404b80c6150429d84a91d2a012a35dc81103cd17ee38190e88b5719e4221880888eb07ec4118bfe86df0fdc30742698d763fd20dcc813189904ce4098e1c8257117455081330e0e299c0dc8a93063604ac54b8705152a1be454e84b128ce2a7c1348aa5102628d41ef846311c225041b786c30d7e42fc398932a86df06e4a338a9302661c1c533845d15420c6c0958a970e0a2a5437c8a9d09622a7c1348aa5102628d41ef846311c2243c08a90a084d31174550813302562a5c3828a950df22a742588115222106e609981b902562a5c3828a950df22a74258845d154204543df85a120f62a6c0828aa4837304ac54b81330e0a2a5437c8a9d08ba2a8408a8a9f161e2622099c7cf06de04cc2fd8bda826704ac54b8133149e16ac54c847523b2045450f89e714fa43040728c8f121624545908bc910f223046ca8ee9138e04ec0dc80190402216c1348c3c8bf7) (q (ReplayFast.packedGroup 6 0x1bb4129869f23e21fa44bc813592fa3104584884316960e4c09a84688d3f038c3e787e1073e29d45ea921b000a2ac452e811515f22ce46538ac10e6223ac60487e889ff30845a5400581c61f3c3f08bd51562171452e811515f21dbc3b88005073e486c53a831b09fe237c46e8bdf174a1a7c4008f730f1120060c283fb0fd64824398841e8f1328ec4e28a930c951a7e39c86430fd62b944008d5a89ff439c2318fab087a4fcc6ad8643069e1f5457240058c76038c3e787e117aa2ac452e811515f21dbc3b88a8b000a25f442184ff15ca190c34f864527e61e1e21f90e68d3f110c0f0919a89ff12fc8de8e7e88db1e2439c873b12c23eac0f093f2800b045457c83f70f9e038c3b68b1724121cc43c38e611eca455c26a8d2d0da62b04251827b043e29d441e80490009045667c80e389fe038c08a869f1562040c572846d15b619cc56d87cf102a39442fb8f3288db045434f8ab109fe038c2d8846c90db3a7c4cd469f8e0e29d427f80e3022a040c57286f915da1c143e78813015a1f7c56d86730bee04ac6038f3b151626141d08b09195a29722fbc8130fbe198c78f8f951b5215c227fc11502062b9437c87050b42169c4ec8ace88db1c1437c87070f9e480c4e58d4323aa102e275925681c72b3c071840b151611b452e86f915da1c14560870714ea04544db8a8b05720d1409540e3959e1be457687050e0e0454081840b151611b457a8a03138a28ec5728a751582297425884ff127e2eb4492850d0ba61abc35880d9105e173c071863d109d13fe3838a750e0a2b042368a5d00921be457684b115ea1f3c44e88f709fe13ec26a869e88db045440989b0881704542368815081511b638386f90e0a2b3c53a8aed158226dc52e87cf1ca2102e38386f90e0a2b3c53a8aed158226dc52e8ab1011e0d6c38286f90e0e102c045846c88172b3c37c8aed0e0e04540818a03138a28ec5728adb14ea19cc594424f81e2054a08ac6f9022a2bb48f887610e0a1c1c3e78af515f22b0453a87710ede21ec56782e1096204ac1278a5d011e2b6c20586470c9251dc5588d5b218a275433e822927e5093e170812b158212c453a8a3b138a280c024815f15b616e4340908f09aa13ec47b893f17fe251495f415f89622f3c2cf86470c92057c4bc89411b8e1434425415f8b3e414c7ba88571b8e397433e91e0822b1be48f887070f9e1c1408a8af914ea057ca3b8a5c82bf2bd45768ae515822514545822b0ee21dbc7f783ff07fa057c3f485f712f22b3c48d80ad049e2b6a0afc6430c7e4fcc56780ad15b611347f041158df21c1c3828aed23e22bd457c8a7515ca2ac459f831b0ede1dc4545815f0fd2379c3f58a1d10da1914321811507be02b49f9834f15b6110c7e48d6914ba262c0f093c282bf2bd4560897912f625cc4a0891b12b62e944738d3b0b0e299c35f86c70452057c3228a938b564fca0afc6af0f7e28ec4e28a030b564fcc41c8b1112063b4428a815f0c31299e56084b109e62b3c6dd89d9815a2b6a4ebc8130029258e2dd87d1211e180c344936892770fb4a0145f98fa23624877875d0a5213ac2fc8c5a917b0b2c1238bf50bc20e0426090ee85970e0c16583869023264433994672776319a2dbcba9130a2aac2db8aad0ce63fe44c88e1b0eda10c41a78c67178e38e462283c304c516de2db845d06e116de4c28e19025651cc170437195562acc3e789eb135a288c338867b0cfa16dc55b8801152620444bc8985088e215c8298aa91cfe16cc3f083711c2e1b2a408cb0910022a4c3e787e1074232b45284801869e1f568f182e08d3f1db43c58e4b0de90b2e16590ee8cdb358c210866d1ac62fa4123869f070a43bc26086d68d3f358c123866d17d2176c36b447d84262a3a127c1131335084e1d58a7f14ca1f3c4f4847d150a02344a482130eda1a7c543845d151636243ea812b05c20d5c2758e2713b2093c4eb47d59b120cec3ef8ecb10263c6454846f385c204aa34fc3ab14ca11f434f845d15191a7e54289e90f0a1a7c44f80ac8d3f18244f48a810f9e2a0c88d889f0fbe2a244098a910d3718fc587447d949a11f45418a4d13d2044c4a48d2b150e227c4f68a8a88fb29fc4f48a81022601243e785c50b3e25246958a8705c204ac51288c911962c245f78889130a17c440384d50eda1bd437582530dfe2d2c54642138fa20eac4a4845d151a201c4c3895b113e1f7c5449385102642ea01fc23d00a61be444f86d307560b648b7825d007d04061218292815b16c4047821308fa02b434986610cca306c8ad894b1d661782056c21308fa204c41085b1011e014c3e88f5d1a960354794869b092a133403a8077020237e472680c1183649e433891850d3e1c1c894825f23e20a4c37980ad07b204ac8608c67130a260c45d8bdf26662a4473d8ab68d3f1a6c109847d1eba12544098b7d0b62495a34dc08f1a9616c43e8908f0c061a24886447d8b62023c3e8847d211e180c34483e5221a299a2a5c0af1c9a31b223ece7d08fa16c47cd447d8fa21f7c73e82130b62023c34d849520ca3af44e78075237e152c3838fa508fa200492b8b7c8d371f4410985b1011e38242758e4d0c3f03143e642138b62023c3e88213117a198488983e48a5f43bc3e643e58b621f4484786030d1244349b484cd0bc1084e2d8808f0fa2084c84786030d12) (ReplayFast.packedGroup 6 0xb6c0d48078823f3ae49a340119efa0254316811f00222acc57e817322320b840958af505620d144628b091e3226148b54011812a18b408f80511efa1c146268bf50f9e0c443b680050dda00441708c0708a62d8c066826122ba27d4214862f0c52144435081dc80230c443b78771000a1db404a862d023e3df438287cf09e204d40088a6325b62b847f08aea826b1f3c2db891b0bad00462138d7f0dda094c09a8011130a260c4c3891b17be256c2c0873320fe0d4c4de8f98826b2b644dc8a2f13ee29bc52b8ad70e660c6c21f907f026a1a7a008c6ed1ad2004433986f30e6634e2008c9fb28be518c00889bd14660cda379c6730c7e204470d84f904c6144c1598698884f2aa456a8a2b136a29b45648acb159a15647f64311812a18b408f8f7d0e0a13c41bd83110b82261448d85d7084e28ac4da8a6d1592156456645d79556299c65b45c1900a07b44034427930a260c4c3891b17be256c2c08733084d16064638a5b198a2b62188c37b05c204aca339443130a260c4c5891b17be210c1888de707ce18aa1bdcab714c64b6c5708807022626145a68b0915d6328c37943798fd213e44b988e70c2a1ccc3f48973174a25e4487880510120bd43b781bd162224041bc8533095614521bcd07b0baa02d476843719ff22b6a10ccc5715a22b9c6218adc812b3df4037405f80be41fa037c09500de05ae1d5889e812b01bc02881b90e220254002816b05c208640959467163626144c58b091236210c158831112be0f9c96a431186e232da158ca5f1566328c56e416b812a01bc028816b04331f44388910682d702540b58ae50ce62b6a0f6c5c128bd05ce88c817282d702540378c67130a246c5678a5d198a2b6a04ac71117ea1f3c037805103da025411f85d713ea02640b586f11cc20864a4183eb04a61db4084945682d71c4411f86d3035a139c6b640958e2206e40f69467025601bc02885050f9e274c6268bf5180e3b1426a84e109ce139487e8d7f05620de41c28311048e057403c816b0e361e041e18d2d0e52094c39893f5012a2bac55b83451ddd025604a8efd19c50256a3387e9012a25ca1bcc37b21963f2c369431180a214145fa8310856335fc1ef83791b261b5436985010e623f2c0d286a50ce236641584311870a091c9d180791b4e1a7435081ae83db1c4403780510a0a1f3c170926d0b3a41741888ec51ea6135427080c701a207b2282c595098a14420f6cbf520ba0b3c51d931707ae01e4131843103da43c40d7876d0e4618ec99d84a3100e261448d890f0a0a46ec6ed8ac88a0b46ec5648a55022617d2037c62d0372271438887cf00de163c140942b09ca1dfc2c0406f837232343e789c501161c442828d2d1cee01bc09592232182519c0a08cf3249a44c4532406f85c242a47f5806f04c5141638881b9138a323410c84e10f9e022c3b687810e3607c454982e10a0a327a549c12b244633cc9268a928a0b34340638e7921ae14140a942198f9e3b143788e6122c208643bc93111a4132364e287110fa23d042738d9f0efe4662636d3b50e96263c3688c2ba07a1cb2604d3b50e964e8c3688feb098a12ec04d8f9d0af1301e13c8b6297ff03542f242e38e0a16c41714bf5a86643ba5f2c6ff19cd08f611e8078978f16d42ef85dd01f62c7c89d48bd81fa22f25c9c1f30c412df60f98ba69603074c00d46cb869e1b2c15a8b31103515e6394872d0af214aa549c4391a2a05044c58a65108639a2533c673155928ee1ea946d1bca0c143764a03828204aa4ecd3170e35272e04d80970d1d27164ec85c5138a280c5808005147618b44e54a3b8f9e4e82501caeb05c21f3c3168eb72445276657c87111cce00145678b39290a0ea44e5cab124362a2ca2e8a74938b00143888af91cce18fc558921b01520fdc84e8a8a936f20845f249b1813648624b0c2a7119121ee3e7887b21e123ae7e68f4290f7469426380f704221b52400cabb15c22b245878ad888db0e9c3f041159e121bac37684ed24d1038e4858bc91335001657a87cf01c6045457c80050fc24c4c1d38a7510022ac459f846d15d920063e780e3273e2a2a236c00501c6399c558811515f228ec4e28a030f9e1db484e8d2d1516094c90d8a76800b11b4002850714e91e266b48b930221001607187cf08da060c5588a5d000a2b3c08a8af914762714501876f0ee2486c34f8b090f12237c46e8bdf174a25fc8118c6710023dcc9f948018cf2043c5728e650de51e2607187cf08da060c55887710ede280c4e28a3b022a2be452e8005159e486c34f8b09226a243c18d876d087a37c47d590e702564fcc17087390c8e2b9486880230ce62b0456d8f23023d1a7e18d88e1087610f4588446d800a2b3c52e811515f21dbc3b887cf1516039434f863f15ca0b8409592dd08da2ac43c491f11c151e264108be523a911b619f80e51912382c60988df08d91a7e0028acf14ba2a2c072811515f228ec4e28a030d3e2a2c3c48005159e297408a8af910422e6c8f88aed0fd208ac4bc88bb00311e260028acf14ba039408a8af901c61e24691903315611e2653a811515f228ec4e28a03074a1a7ea448ab0800b297408a8af91476271450187cf01c62f5455880050d3e2a2c714897d108610fca448d350262466a34fc0e30f9e2f5455887e1073e29d418d921b000a297408a8af90eda))) (q (ReplayFast.packedGroup 6 0xdd61ba8a37027a1d2c1c190b10782358462443c1a76a0f04858874b0da24e8c60485452456358c97f43c1a5a64bba1c1c265027a0dd451b874b0da24ed450d8c6d131e37ac394872d0eea1e042a280810e36287c329868510fa0f048a84375948604cc1ba4275827a029405088e111c631044ad827519563e7a1bac13d14861f3c20e8a2306ea28fc35a8265014a029c50d90bd113a2fbc6208c1311c625644f293b70f2e3e7c50f83df0e621db4a3e87ff0dd61c9c59b8d5c86eb1dcc521413f85a2358209eca430e0a289c37f8a3f00b2016c03d807d00fe015c38593f104ca04f450d90bd113a228c6208c13172a25645c284b114560e0c52387a7144627944eb8a1e827b290c3828a270dfe28fc02c805b00f601f403f80570e164fc405280a1014e04f41298275114631045ca8959170a12c4515813f1a62291a09fc8131c0d04f65218705144e1bfc51f80a1014e04f44518c41172a256427e84d51dba1db47cf413d94861c1437f8a3f0e32016402d807b00fa01fc02b870b27e2099405280a104ea3b0409e8375043e04fc1c243758e0a1bfc51f837511f225641c18a470717204c51a4383814a029c6984375869e287c51380a1014e2e1427e86bd09aa3b743b68d66827b1c1451386ff147e0f7c09e87cb069e0dd450f8383170a128c25885e114550e0e1ef88f711fe2f7c42183831446106c6c18a4687070294051843308c104f6382821f0dfe28fc05280a1014604fc1c1839b07421f645118a130eae23fc43c8843027a0e2c2304757944e029405080a7170a13f425884d514563b74703876d1b02291a09fca27014a028405180a701aa1d5c5c284fd09621af426a8a2b1dba04b43b68a130f222e6409f475781aa028405188f711fe2eb443c813f142603f451584b10ead204625c85e0901713ac37a85ff1a8a180a3abccfb0ba51c663e78a428e171be452146f39052442a0e2c807100a0714379870b162228cc7fc8a2e8e1727ec7fc89f68de719ec33b8ad68c5b2bac6dd8ae08c1b1a1431945c9a1de01c21dec3991ae90ee6294826724b64962176c39712190b263e38c10848701e48828b9c84071b4436984c90472090c4b7807881d708e41218c5080db1d8c3ab92a0800f304c5ef83ed0fda01b46df833f058230740148bdf07da1fb46d685410c1624941648853115e234460983650b92192c075860d000e0ef2036cc1d17be36b416483ed0fda1504014806d0582304c4fc8dbf105903ae60e8bdf1b5a0b241f687ed0a8200a416083b91c1d02f60fd8d750b2637b43dd8def135501b660983ed1a7e01b44688bdf07da1e1481387ed1b5a150416086450052214c45782ed0c1a224419f8925010203aa036cbdf0f0a36b4399902707da1fb44688c1d010202f40c6928505da080c03688aa817b00a45ef8dad0e660fb43f68541204e0b04468833f106e214c305887f112222bc492823105da02f4101927a87732f7c1f687ed0c8a36b42a082c111a20cfc31686f285db0fb419f83b9250a0bb477d46f38c16249236ccacd0c7e2b8a350ca0b139a2c4a316c60d0b5a080c942460b859246240754169850228820a7c16910422e6c0b4882108ba053c3ef83a50281053e0a78c1307da0cfc1b280d51cfe23445ef87c70bbe178431d84450fde4b843988a97053630aa0b4c45d02d2304c5ef8ab31b5a1ccc3988aaf06b62dd410f86d30e2633ca0a7c62d0f9e0d6c410814f0c162b347be8dd70df22f645ab460b829e18b46098bdf24ce2b4437f8e671bea1a820a7c62d17be053c9338c130db2208419f83ed1d561bfc305414f8c5a208460986d9029e0d6c37986ff0e0e4dd2379c821029e399c49d8a5a8db30fb419f83a5074e2dd41b286a1043e039452d86f90daa3df436c462d82d2304c5ef83ed067e0d6c55486f306ca27e40728a690c5a2942379cc1317be0fb45578e8512591b665b5801f21251a861f6833f06ca2dd41ad89f91d06491a0b4c8d117be2c5c21c873125c20a6c0b486a10d6a44dc54b46a182d21e145ef8c8b11a210e447e818d162e150419f8f130582304c5bc882c82d32f7c64588d1087223f40c68b170a824b8419f8f130582304c1f68365004e02d4429884b112222bc42c86a10db22c6469f820302d208c236ccad10c17322462b41699916063421c835b076a099494e8f3d1df623740418771174a05a4305880a8d432f7c58b8c8b0a82234421c88fd031a0cfc78982c107da304c9708365004e214c448884b01aa18ec6a58b750406020411880eb0e66281c8228adc85831a8451182c1145602940518bdf07da10e464584670c7623745d286d901aa2f4a36ccd4b145e264473f8a328d43290c05080a318261a8440f8b751bea285c1158a370e1639f46138a2f1426044c64e8cac8d4328fc5218c1317be36b43988733146e2dd410f93770da51a7e381906a85832f7c1608b228c5b1c1c38c8e6701161ccc99940eb8d7203aa160cbdf0c7e36b403e807b00ae234460983ed067e11141b292e111fa037c2e48169124a21fc45682c089170ca441181fb1aea122c2d791928c5301dc039866e8b6f4ca436c4579935e1c6a2b3c279242a3a4c31b45618f962f8c78444278da24a443b34353802e4f221a5c5610ace184a19bc6b10696218a0cac64f02f649f20c8c191032a04fa188cb5b1a290b6e00f8578826b) (q (ReplayFast.packedGroup 6 0x6ea355c36f23c90de602b80370c7e1684399837889ff123416c8b9086df43bc3e580fd1021096e0fd903a83073a8c355403d8b621a1c3f84037806e282a01dc4e70e1226a47cb40398e12139c4f34037806e2c8401e89ef0e0a1f3c01d803917aa33344f54037807a27bc38287cf006e2f544f54037913600f44f7870504b61f3c01d80371a36283c0c189e308ba0e2427f8a068307015c21f89f711ba25cc01d8039131a341c9528c8b162e265446586730326421c2a0888912a2192a01ec757007a276c98989df0f9e00ec01b8039171227ac0c1909d13c62d2c6108d9483071b645078757007a276c0c187cf171227ac98989df09e20dbc4ff46d9807a276c0c187cf1712096c4fb8039102617dc5ae94671a5627ea1b7cb3f025a278a01ec18304b627dc01b803d025e0dbc338867313f612fc32785b31cfe128c27d88ff114a1b64794863286df096c4fb8039007a17cc48e8bef06de278c36cc7570f9e00ec01b894513d6141c27fcb4b13bd0dbe01e825b1985060e12d89f7006e00f44f9818306de27fa0c1c18313b61be427f8e6713d513fe5cd87190306276c27f89e30df21f3c01d8d1b27f6283ca2289de89ff060c84e89da8307096c4fb89f30b3e00dc01e84ff13d6060c4ff84b109f61b6447a418393e6096c4fb87cf0df21bcc0c189e289ff13c4097805304b627dc4f9859f0f9e116c27f89ff0df21bcc4f1845d1d62281c4ef82a7123a3e32379c59f006e00e4072813b10de1b665e48f8c89ff096c4fb89f3006e00f41b7c4b109f623d45e486d884b700ec01b803d04b627fc1b78c4d13de13fc4f586f313be1c2c4f984b109f623fc4528b4b0eaf1174503470b86de313412d883f01591bce1b7943089ff0dbc6eb89df06de1f3c61689e304b63e843ab889a86df096c4ff881d102620845038a0f13d61ccc1b784ff13bd0dbe01c85071a66278a12dc6f904b6462c507425b84b627ec37c87cf0de6278c60a88c517be304c3ed836f104227aa1b7cc8b06de2d1431d8ef313e51bce44f839f13be1174503839b13d613fe01d8037007210fc27f839284b7227c37c87cf007600e4379839b073e096c3ae87d528ad1bce37c918b141e278c60a88c5029e04ac3ea82e106ae0d5438586f284b71f3c37c876d21aa16e412d47579642305238cc81d140d10ae59882b508551c2e8c18a0f0fa200e42d889b7182a27ac19e8d37118a0fdc31d8c131dcd1b662f389508a131bec3e984e7183e1bc428486d5042215cc78485228b53015c2f68bcb123218f449f8bad1826270a0b6c2b5055a05dc0b6851f00f1038e59e811701c515f6573877315d113f621f92db22722aba235d0fd14090ea6375934b246228121d2c2970532097489142dd899e338c58c86d8814b1704170944281471b5424a8b6a80b3191c72140579486015c50b80590a0e286a02cc057142e290c38387cf05ba016451780a5148e290c02b8a17014610fc4ca81132626284a02cc0a5148e015c50b8a430e0e1f3c5d48a1b067a0e945158bd50b62288c02c8e1d1d590e965218057142e1f3c3838ba91436029452380a30b8a0e9431f8a3306c20b840848bd928ce265451143a59486015c50b87cf0e0e2ea450d80a5148e2f6482d8a231a46284a052c057142e290c38387cf0b52015c50b8a43014a028c1cf83a9074a286c5098a23087e0cf423488e116124234a138a2e88c33c2410886d28707001c76543758cc22682160c235234909d60b8807884e31f1c8b880a181f611e203dc07d00f501fe3878c3280fb36e411b80f680f703f46dc824122e1016e0728c5c80b30fdc9db405780fe01f403d805b00ae016405093f2849b12e42ee413d89d6258a053c6fb189a21ec3cc8f64814304f405080a7194a290a053ca4308ba28fc3e78a2304ea10fc8e940a186ea291c052807f00fa01ec02d8057014e01640508a3f049a4fc43998797143609344ac8c411f25093638c82711486028451f824d06ea291c50d813d014a029c16086d30eda1cc43c9895717be2c5c16ecbd514450b06126813d0da6005c0f7872e84e304f413283c304e248143764271849a04f46ef40a181421c6409e826519ce0f0c90240a18eea286c1ba8a47027a01fc03e807b00b6015c02c843327e20e0c13882c10142094c16e42c187be0294051889d17de0b044718a1f188a2cc4218840908c2288a1c1c05900b601ec03e807f00ae04f421993f106ea291c3e48e8d19ce2d9424d825306ae028450f8007113909c602c805b00f601f403f8057027a10cc9f8877514360dd4523838304a6028444e89230582287c1ed8b6502ba144c3948dd104e205d43e98a33145e169c339861a84e337440ba81ee814308ac05280a104e10e0e09e82dd8e32339a126ca1b04ca01fc03e807b00b6015c02c898f07064fc4126825127ba085410882dd08d644dc51f446b86ea291c09e80a5014e1ccc52187cf0dda15f43b687810f22003c4ac89571f5a053c5118a09143d0e0e10f8375148e286c05280a30706288c1fb846b20a22382219c743226d0e0e132898f143604f41c184331e7228fa219ca1b04ca263c1c18375148e04f405280a714861f3c73c91571cee085439886ed0afa1db43c0800f0f26255c5ef814f0fd6287c1ef8a0887071b3c89b8a430f9e09946158b270e5a0e0c2d9809524550e0e64f8141143d) (ReplayFast.packedGroup 6 0x296473381fb074e1c14243805508a24d3a1a4c22b108a231449f86c10d5e2f5a034cae512de2b8c6038aeb149229c44de85cd155a0df41d08a5928be01a45658c1117da2b5c6bf946308ba2b9c008878903fa0d2455e83f907f6305c22089ff179d30464b78a490b9a517c6038aeb155a2b8c53883df181307f41acc45d15cd07f6399831b06b101a64b78a4915ca17345568ae3180e2bac538845d15ce01a4399831b16ca27c2034c37d15ca0e8403485cd069e1f3c5b28a3b1bca0f543ec87050136272c0fe437d92de292457285cd155a0d3c5718c0715d629c43e7837d0fbe2074573873306362d944f883811f8a24cc81a49f187be103c8bd8d7886fb25bc5248ae50b9a2ab41a78c0715d629c457187cf033a0f7c207837d13e20ad4598876d0fbe207495c8ae686fb25bc52485cd033a103c1ef8c070f9e03541be8c0920c609fc64f4c09959625bc5718aeb14921f3c4ce881d15ce00440478733157a35fc3f584b1258a25e20cec34f07020dfc46c8fc512664e1c0ce801b030203ba603c9d715c92f5e3e086b10d412f2e556896f15c6292453889bd28be23925cdc76f10dd2926524931314b12926097896f15c6292440e881310422b9c5758aad0e66141c543945f07ee38346998b6f021e110443b4a498f9e1c1c3ed496f9736042c4108aac90eb1f3c15b410b8216116c68e887515d61f3c4de876d0df242743768a8704a6517c4f3410b90ea042c5388d1d15d6116c84e8a8728be517243ac10b14e22e6c40e8ae70636296468e8aeb08b61f3c4de86f912de2b2c04a8abd00920a9c43a88e312f6261c76c902328be10f418a8c17088227ea4b7c6f90216116c44f896f194e0eaa4b7c89f0df2042c22d87cf07562ce469286d509922b946b7874f0cca0c9407f896f1a96236c920915928c6094c3b6945693bf263c863410b8f9e042c15b8a8682171f3c9fd89df1a3a2bac4de810b1385277e52487cf27f6347457589df0a0e2a1a4efca5908b6517c3e789bd06b60cf44d08ad7011a3d344ef4a499a3a2bac22d87cf137a3adc5e58a8728be0cf44e189e31492042a5e5c7cf073e274a5d4cc5b06ad2e661a79012972307c486b815291e7508c36945fd9daa2ccc47987010ef617f25c2cb0919592de60898b09123642344cd8aac96eb39b412e825f1d861c6c0918c1a96cb1f3c1a782b51a812d8e1f38f2496bb29fc6118a8496070e8445e4515960614525adc7cf1ba52cf600b8dce966f0e748d54b2b8122177a45ec0fd117a43e407b45bf8b7e0a162d8828496531dfc3974b158136025c58a4815902a0eaa591c7f325462c7a589c73123ad2c462f285e11ac64d8407b407d8f9601f2581c90110dd0b2e07e839d048a0b2a549c7c714ce03da53bc7cf1c65252e30091791295040616c810094cf097481f4a4780e648bc16a8b6c90f746942d98aeb10f61db43e582e315c230d457e8a910f9e3f2c0d4819d1ff22f541ed898b156e49ac95b8aa4948703fc9af8078947f03ec0d741d983b231e251bc01715f1159e0be856694671db43948a2f800a2bda515d05d262d289e0cc864a9447050c2f04a21952e1fa250fc5b30982327a50dc89710b5285e9978600942708fc7884a0f855601e2493ca850b4e2a1a27fc821074e07ec6ac84fe8a6f249c4bc89850c2a184c70c853687370e6c29f902f0021282e413883e941310fc0898b431a562a1a503c9b514aa268454149ff8c8e27ee42b883e83bf04244c581591086077c23449f7997a266a4fac9b915c2270c54249f3a0ae37924f7c7c7220a25b403c46a1845624fc5ef8c1320560d9c42780d7105d16a60898b4c806f00dc2d4405780ae1a82305c0570c1527ae01b8dc6809700dc02b804a81d300dc02b80e88fbb015c3ee4877806e015c43b415f80ae00dc0af44a980ae00dc254456b80ae00dc2b548e580ae00dc47249e7806e015c53b49e380ae00dc5eb49df806e015c581434980ae00dc1a4409f80ae027a21dc0570875008e01b80570045276e01b80571fb5270e01b80572911270601b80571eb126ae01b805725bd14de02b85369343015c01b948c932b015c01b8b28830f00dc02b8186931b015c903495f806e015c8ff43e3806e0f8a4acc057006e4a7a3c6c0370f19254602b9052927700dc630484d80ae2132497c03700ae459a496c03700ae328248ec057006e4e3a486c03700ae3efa47fc03700ae4e5a47ec057125d22b602b901a90c3015c01b8860915700dc02b8e54858b015c01b82c4914b00dc7c3440380ae100a2d6c0370b59226e01b9040844700dc02b82228ab3015c2ac45a3806e168a43ec0371da1192e02b864a90d700dc02b886a906b00dc41a400d806e0032419c037106520ae01b882a905f00dc4174827806e209a437c03700ae2c4242dc03700ae216a42bc057006e215a41cc03700ae20e2428c03700ae2142044c03700ae022241bc057106d214e02b885280cb015c032484f80ae213a425c057165520fe02b884a82af0e9c0ab482d80ae00dc4dc8a8514de2aac6898ae09053015c01b8a89288227045578a731e0a2bca40fc40514112046830854705b50c2e3d4830a860f169c18347d1a20a352a3cccc571e6e2b9a3c8c34515451d5e39785771e611c6688b8d2884371c2410d470b8fa637cc3a846f383a2180a36cc2f71c4506ee1db83bf0316)))) (q (q (ReplayFast.packedGroup 6 0xfc579899f01ca29ec38380330c120b84095833907c22bf48108b6f08822f4c0f08876806700fc0538ad514c60cf4072835b09f64b6ca3087cf00d231542d080331d0e174a27dcdb5158e00fc57980a715aa1f3c53d899f128a2a421e4c7170671029e22e803f014e081617180ac81c31f3c5998ccb0e0a1462053cafd040a298c01f8af30f9e2b841e48a7b014e116c7be8945158e2a446cb804902260cf4709893701aa038412b8e7f00d2169c695886d0cfe11340f3822190a2221a053c3c914f62bf455b831b15c20814531803f0f9e2be496d8113014e1c146958aeb0b6627b46948220814f4b6c1028ab715c21f3c3f083ab04420d3c0538b65090a28ec60083df11ba118a110d2db156e081453187cf0256328c5848985132251cc895822108db19c45d043c995c20814531803f0f9e1c1c2838bd515224b6c55b833d108a23145848c13130a264489582210b6620c477380a70f4108c6026806512110816989820514f600fc579855f0dfe2a446cb8afd04621f2c2d980f70b6a2be4a3b8ab70636488c66e82b507be51b46c882b7a8b23cc2118c7cf1712157c548833d14f6081437f8afd007e2bcc6cb812f0f9e2adc96d8af90636488c66e8c9f07ea08c444e88c511be260c4f0846904a606dc4058ae1101a2562118c6ff15fa00fc57989d10f9e24fc609892319be0d9c3df80d50bbe178431d84a31c063a5436f8731013e202c09c88a500d2121405a8614840b29ec01f8af30f9e11b43f08ab725b60e84548833d040a2b842d88ecb182627945528c9f1cda2e8a102c7cf0fc20e843ed846d040a207457e42058bce2a4419e803f15e6365c96d8ab714f627443e7831b18a62be466e83f5014e01a4242912b1dde39249528985130e0954357811716122fdc4ad88270eda027c65d40a78f9e12fc32785b3032a477464f8495285900fe3e780a7007e2b847c28ab70df2081453b8afd046242749fd8a910f3a39dc96d8a7b067a094c260831b1dde260458a8aeb07c233fc3ea8aa484631f3c1028a7715fa00fc57080a7158e298c7c28ab70df208c453d82a7130e227c96d83ab225628dc6534231807e2b8453182051f0a1be410192db022634ac51b8aea840b08c4531820505c204ac22e8afd014e2b1c01f8ae10df23e1455b87cf0fc6328c4b08a7a84630814170845d0f9e42749fd9222840b08147c2803f15c22b5437c87cf090a44ac4c28b0912363d0c26a86f11cc2094c3b6837b202a427454842059f0a4b6a01fc7cf1c6600fc56a8afd014e2b1c4e887cf011e298c37c858b17b22dac55b821f040a29ec024831b054e20f446488e3130e228c5ca823121fe4b6c88480b1226a10f460b84d5088221bc27d84a5105508c605386f917b2162c5b5821f02d6081605387cf23620adc96d8c911e123254548410b975e174a01fc7cf0a721be408580a7011e1f3c0698c1b024a02640e58c250d4a44149488fd7007e176c283875d2169034e3e787e100a61a1c344871b07861634130865d075645bc069410b9cfa1f3c08586931a9641d40628d408217456c60d81090f9e4b6c2c581230182032c8c28d4b0fa20f0c332810b130a2c246498a91216a329a085c80715f21db4a0740a78e22029c08585b11dd9042e053879f07922adc3888bab0d6a27443e78ad5012a09949d0839f25b62a4419e8e35021625bc2d086410c7a21ec46e88b705864fb4427888f046207fc1028f0921b925be38880a717560f2404a839f15222b543e793a114c603943cf8ab70216168443d890b116e175473893ec90f74b6c5d28daf100d0f263e7871116f5029e3e78e33014e1c443e7809527420f243f1ca6315aa2b8455b92db0a0e2a4462a902105c21e861f0812a814f1c4405389e9098e0b043cf90910daa29ec59c9105131e0eac2f2887b13891e7e38883c88d430bfc902435186a22f8a32cd4490f9e1be43cf459189622ed475d457d9aee1fb223dc0df01ce282a20dd09507d225e4308886487f720d46b8438b8a424572049c41b01261ffa1bec66b1ac6196415582da86b303dc2ef429789ca164428740d7852a0b5414b406986b21e143e78069128a035a034c0691492320a06bc0d700d204ac5248a7112de2b8c5568df715ca0e2c575813387ce07f2083c771020d035e06b87cf128a2a1c1ac8069025629243c2814081af0f7c034812b149229c44b78ae3155a035c2be8ef111c22b9445d813313ca2a1a06bca4914e22ab40348df707be25bc5718c0915d501a66038aeb00d22a1c5e580d707be2924538896f15c601a4543822b180e2bac1be8ae70e663fba1bec0d722822084572837d08f60fec37f8ea087f720843d087e286fb1d1c41081c481af117406b4349a3e6164c2cb8b7d0e35071637f87750f69035e5248a71180e2bac4b78ae300d22a1c5738b3f155a208457283490862112c6c8837d189a29646038aeb00d22a1c5248a7112de2b8c1158ae70e663fbc1fe83ff067a2b943e789bd157a447c02480f7015a327ca31848f126e384c12a80d501ae1a842f0882b13062d7c3b681c486fb20840fd90b28693301c5758069150e2924538896f15c608ac57387331fde0ff419e87cf137a0d242de8abd00063b2c49f8bdf1d7640ac51387e88693301c5758069150e2924538896f15c608ac57387331fde0ff41ff8b3f155a20844de8ad70692) (q (ReplayFast.packedGroup 6 0x25e4487826f0fca20b4414837b8ce60de219cc7cf07120042188cc8b07ee25e448788bb0622323c6688ad9045629ba188cc571496507c52d41479a9a0c440a34319867a3702188c71d0f9e139c2c589a9193d051e3f285c505220c443e7870509ce3df45d5858b28720eac857814709c50c463f285c505221f3c38284e71efa2eac60f86f107561dfc6cf906c85231f3c1c48d4d002109be01580270ba908869c3881a83bf40c478441c596020f6a0c4c8e712b9055e05a818902cd040e0028ce91441029e2cf8733130a260c4a0890f12362f7c35f85d302ae254201bc2e1002e2cf49159156800300cc3e78813006e029c0e281df04420a442b8881300022a048a28ac0800300043e78d1b0e0e029c22d82128003204c3e787df073e204c8a2810300d21dcc002812b0872029c58d898516122894000826f14ba2bb45678a7509620362137c813228a029c52e812b0ee6204c8a28005163626141a2810308b62de437c826e8523088401988130ee62a348a28af48443077c0198221025509be8c58ada84431f3c7ee8d1a83bf07140198037014e204c3b987cf0572275c4b386690bee00140348a8b087e201c4c2890f15da2b0452e8acf096203945c141c5806600dc0e289d70572489c409896700d21f3c2fb81df0b4230a46bf8dc30441077e4eb82b915161f3c2fb89d703be09bc56080a710260a42137c81312ce01a433480a70f9e2abc1378ad917ce0882148cab114ba375c54c41df83be2aa2137caaf14b6428c31d891684431dcc4eb80050572029c40987cf011a1f7ca2483ab0fee0a44218844f230a085a09dc38f118604ea10bc7cf211e180c338810918d6203a0e2c033006e07140828977229e00ca082c7cf128a029c40987cf0ae210740828ace83bf10745674105883a029c52e841d1582204c6eb810500d210742d08a991515071640981c5228a2ac20e2c0a7156229fc5288813146a357c5ad84b7155222fc55740a790261dcc3e7899d011e022c5d987df074e347405381df00d207144d68a6914fe2aac19e822b0b4e19cc5588a3513ae0f7c09594671a7e22dc5d28b2110c6203c9f287710ede046408b833883bf204c3e787df074e26743b986530206290465792c71abe2c7c0fb86a70d5a1a0c2cd41c58ee6022c40987cf0fbe0e9c0478d1b1766267403481c513ae5004002873115b6308c53a41c580d2204c09594671fba2994542831b151628d44c883df20d1029e40987cf1a3626745448d1113ae2bb201bc1b9006700cc1e48036807f207460c4037806600dc3e7803f07122a4429f92db067a16f201fc0a7006e00cc0088a91067a00cc62685bd10424b6a01bc0a7006e0b845708033007e0044911403f814e0b847f3803302562b543e7853f07122adc75b8a9107c2504a01bc033038a14fc053803300222a4456a81df14c6039453d803f15e601a45709251090a00dc26a870504de2b842d4806883bf07144108033038a0e9c10b41c5890a07145fc8ab682ef05dc1eb41c5956e2bf44c289871236256c31681c50ede156c0ef8e7314f5077e01980a70f9e3adc1bd41c5807e2bcc0538ad515c201a44c2890f03be494424281c7123618b426a898712b62adc57e803309e227440e2884b0e6e0c64382822109b623bc482826f009a1e4a137c7cf168108864a080a715aa00fc1108af2838b00fc57980a715aa2b840348985121e077c9288485038e246c316894115fa00cc27888f1038a1cdc26d822189561abc35f41df896618f465c41c79306248c4c2890f0c8217440c48614838b2b8403489851236266c4c58843156e1214053925115fa00fc57989d1107e4b6c08b8119114a243472b8f2d0806118a0abcef7114900ce0198157262629ea0abc033007e029c56a946115e627443e7826500aa071c1ad833d0456055c0ef82e100d2088455b92db15f2071457e831b132a042c66e84850cf219dc1f983f500063b2c437893f1f22212a0e2c7cf103a1bfc6738253007e2bcc115833d1fee2314464893f17de3a5457c826f0e620c340e24221a8ee00ca0efc1c7006604ac0ef8ab7074e04ac410901c83bf00fc579822b014e2b54a3087cf07c227947d388b715f223845908f3f212e2bf41298be482af00fc579822b067a029c56a87bf0b42172c3618aeb118a251c17088c102560d9c4f28e6501aa2adc0848156838f099401980a71522071c57582e11fce077c92885f915f1077e05382e102560d143e7845d15fa0e841328055025e00fc56a9461158e2be42fc8ae10cfe251455b831b0216077c470898508d240246b481e5844207920efc90f1612174c5e18a24838f18243e780331522117457e83a104ca01544a2808f156e4b6c570831b2256077c695403394c613ec55b92db158e029c56a803f28c22bcc4e887cf00662a4422e850715fa2be453d831b0a3201a406c8aa51a52071c7f08ae0838f2fb478483df081e10ac231876d178103662d0804910e20d1429c810b0622036433c85ab03c2043c0e3898a862319dc3b785851cae0c4435c8d6682171dc412b8cb081b31684437885710b6027c5c58fa30d5e21f426e80d9021514e63398c308a33298c5638a7b009200fc053845d15f22bf455b8ad528c22bcc4e882e10bf204ac570925106f64e2c33f8789021a1dc419cc87d10dd00ce53184fb25b62adc56380a715aa) (ReplayFast.packedGroup 6 0x29c5578a73240237c45b1904911ba0a6c3988ba514660292053c59f0e6605cc55389ad14d212c45e7867f020e1924323818707de20fc42b8d6b0cfa029a0c3cd9913aa19f411489fa82e71ccc1a2859f07ce379c86290cd07d225e44b9897d0cf619f43b881871282233c19b884310ae0edc6f884671126222c15e822f1d7504ce5558ad9026629ba08fc0170b8a01a46bf863f023e2aac56c8abb137210fc39984b120fe4b34868907b12f21dc43b786790f821ac435783111612216c4178ed30ba9047e034863f0f9e000c1d087e108ba005c3f28673023e05cc4c184fd132105ce1a7863f0b8a2f7c491860f12ba0f7c0ae819d06fe4c5c605828d1271057e0b5803f002e1f942e2815f00d235fc31f88010ce613f44048d2b130a044c4878a5b12d246ea0afc03f08ba1714170812b02be2a5c00290cd1561057e2e282e10256005c0b5803f02e62abc5288aa7135a2aac39984b10b3e19fc0af80a5130a260c4f58bdf12a1057e01f8aaf002e2a9c3998aab135a1714170812b08ba1f943b6877103be057c53441738b8a0b84095834528ce05ac01f845d002e1f940b9876d1e32231446f8df103be292c5a78a6e83bf1f3c38390f707160ea20b9c3450b8a029486689850e662c2452d908d15b105ae22e85c50116297c559911902e62b741708113025639941a288c516122bd478c89850eda029201fc45d0006005c2e28875213a00fc0b58173006e2bd20b5c003002e1be42e290ff0f9e05aa01fc003002e1be42e2887521fe1f3c01f816b8eba37f20a3cf0102464614093cb6107860f6201fc0170df2000c2e2887521fe3b14051821f213a1f3c01f8aab157626e452b8a6f087e20f4153831b0092228c48888c911c6261c5ca9135087a0c540528bf908823c3c0118860807f005c001909d0b8a117401f806905c200dc0959467000a2c6c4c2834526ad00fe2cf801700061be42e2887521fe3b1431f803f0ce630e47fd403f8b8a000c00b90ff08ba21d43e785a10c7e30e4052876d000a34b4131830505fe026c62292190256519c8ab89910e62291455540138e36164c34390e480071f3c09388211ca2049c41087cf17ce117401f80170b8a004c0a0812b05c20864001813d24ad004e2e281470b3e446c54282e1002604aa0a3ca4d002e2a045468a890e6629944d285c5161e18fc03482e10256004c0838e2f0cfe057a093c45d024e00fc00b87e50b8a30fc0a3808f02d60b840349313071105ae01f8127028e4c4c50141478fca171461f814705c204ac8609467029e23144c1838d163605ac0a04147802e1f942e287cf00d20b7431f814712f22f7c001890f06321ef2093c03f002e1f942e28a89150229fc22e8c3f0e66049c10981df02560b84034911b0d35077e8668efd02d71db412990f6824f00fc54487e50b8a117461f8733129229fc00b8a81134a04bc0478a851fa6167c5e7867f05c21924323812b255e4ccc86690c507d225f43b8867d030e210c4868466812b1f3c093403f8f9e077c71985c502d626dc64c801706c61c4c0478003007e01a42c583d3012a028c3b686e9043e09ec385812324f109ee31f85c51c5225cc5d289791176201c21f8949067a4d6a0b5c01703be1f3c719808f1f0a05aa0efc5c5002e00fc03481df0f9e26dc9fd8146807f005c2e28f85007e0b8409586f90f9e077c5bd808f0282084a0efc6f90f9e2d5a01fc7cf0df22dec01f40958df21f3c8d38e6104f6028a01fc5c505c21f3c4db812b002e00dc0029469029e2a2a00bc7e50b8a1f3c01f89d31c6602543cf8eb70672077c03482e11c6a04ac00b80a5130a260c584814f14fe2a146518a4c802f1f3c3b68005234e005c13d93c883bf1f9401f879f0f9e38cc2e28339012a3adc38886090c7e051c6c783f325621fa43988e2903be327a1f9c7cf0fca171401f87111c6602543cf83390c1218fc75b81471b1e0fcc2d08979121e22ec1fa833d087e29449ad80e518c50fce4a483f307eb25cc5d288090ce200ea1f9d2b10fd22a2c64f873103bd0c46485890f174a10ec60b84410b5621ba0a3c609028e29fc5428a091499051e0a38a5718be29420a3c63f01ca311c48b8aaa807f1f3c01f8f7d028e04ac1f98141028e0fcc2e283111c6a01a43f28339255e183c4b98ba512f222ec01d80390ce2500c70f43f38b8a0c4471a80690fca0ce40a392af0c1e2f7c09587cf002629fc38e84e7087243044d48eca86231f942e28339028e04ac3e78f7d06222a245468a7f0e0a1ccc6f390cd12f21db45848cf70dd90c463f285c50672051c7be92af02561f3c5018eb70622053c4c188df07e6296c52887330872111c1f48c17030e466a1f9c311067e03941e48aaf0e662d9a1e4c33f11fe00ac7de89b8862327240458a5f11fe2aca0a3cf7d028d0866034863f0b8a086418889790fd21ccc56c891714b50c4631f85a1121e22ec48d826f0b020de43398a5714de08ac00c41478fca17140a383c906720b84034863f0f9e0c441f984cf12f225cc45d891b174a100c75b80690b8a0fd42eb440380d218fc1f985c515121ccc7e943f587ee3fb4a018a5687e72b74546808b14be2acc6178c8e86231f942e2814707920ce417080690c7e0fcc1c48a8d06222aca1f9c7e50b8a051c1e4833905c201a41c4808a874f2b645378b3f15550e2631f85a1099e))) (q (ReplayFast.packedGroup 6 0xab421e43cd8f9e17dc0a1872505b60adc1ab834f079a380c2748ba8879b38ac07d809486b327d455542db82860adc1ab834f018e38e415680f70f4e1f3c8828bd510422e242ee85df015e380c58587a91db50ade3e780c71c72350213ac143055a44120e8c5a726de17ba0a1c0c71c721f3c0a181d1277a0d5a0e8ce1502fa0f720a1c0c71c721f3c0a181d10187385406183dc83a307440638e3901ee0d5c39784970bb907460a180d500d2031c3e7863b1e8e176c15b80790e520b7c58f8dd11f960f541ec8033069e0744794872f08d62e245c085391292156a0a1c27502860ade2aa85470e55050e06382751e8e050a13ac0c71c720d620a1c0c71c7203dc3e78079193e443c1458e030bc1031e3e780c7079a35040a183a90efe1f3c83981430b66031c58083cd075206840cd8e15079e2da43ab856d0d49050e06383cf0f9e41cc2d983cd1c2a074c11382b6818f14640a182b51036073406382db20c228f48fb8f550a8646448e7871a818f14640a1881b039a0ad4063840908e245042378b310a9e464435440c78286206c59a80c727b6066c6fc8519039a0ad400f94590a563cc428b87750d4a4fe409a859a839b0ad42d788108287031c3e780f704ea103c70a83cb039a1154113872f092e126c7ae8e090bc2456c301854b0d26050c7f441cd8f9e17dc3e7840f1c2a0f2c13a80f7086200cc2b8872f0e5a1db411387310eea02640e681db259a18ec2ee84b9097a45d22b8c0330f9e103c70a827501ee031c28c8431092e3ec470485e10c7603542adc51300d214e454289270ce6247c4c845398a26311c22e9047155e2acc55587330b4e19cc27c45258f9e17da13ac40f07521f3c70a852507961cbc13a857310424672207c0f70f9e327a063c7cf069e3854207840524ca206c0638b2c881f146415c87cf086249b407b8b6510360f7c82e840f0d961db48c88227039a201c4c18bdf0a72204483085430d4914e661b80328a331f3c2d9864f0c6e14a464f40a5a7b60292128c14d27ba50bc1284505a0ba417a102c45d040913f67fc8983130e2f7c4ad8b17270913ee1708d2689b7372c03c41c5838a0f5222fc12b15450bfe6b182fe869b48ac39340b7816e3b4a15ec4391136117c607884b057a0d32267c7d30dd5131e0038e4483772c940dd424b880a0d3c1c28381072e092a261c1c909110df63a5837d047e4bfc2648f1c896f36443d881d5033e006a034c06915d112c61568d60895746b42ff44999f3a3a5a242ca97212911ce03a80fb0bca2f1c266446786a210f607b91708877441417fc0f7049a0bfa215c28b2209109e07b824d054d100e41c895287eb1ed434b87b680630fdc4f3833d00610fce00390da84eb0c240ed857f0e3501fe198807e82db0acc156816d0e36146c87d827487b7153c77f43a9889e20621c5c73d1095079e38087b2836f06dc0f343898cc201dc3e389ef248a17721bfc0fd00f61f2c8b88417166d0dd607b8beb054d0d8e0fd837519de459498586ab00a90d56223885712a10c7e1988d74851b30f442d423594320d1c1c641a7943209620b5c8b1063d05361aa923a82972e342738f090c0d04d609a91a4829331ec8794135826a131c8488cc8826b1f1c11a84c721221bec36a8363034e43c461a8135098e1d8c3cd80fb142104d63e38235098e1bec36a8363131e1f2c61a813502d60a34794837f07ba47e209ac6fb06c608d461a81350f3e52140a483ab029a052c0a18b531f9504d62639091046a1f1c37d86d506c6069c878901101aa2dc407b87cb186a1cc41bf81490e9a3f2c30e813501f6068c5cf83b12182488c241912f08f905263e38235098e424437d86d506c6069c8788b710b6216cc07b8c350f064f4421389cb1c9a14140a4849886ff08d426390910df61b541b181a721e22dc461a8b6106120dfc288805101f634647e5878286ff074c4c78c770f3604d41ed91f886c7131c07b823f0da9024e1cb809286c308e437e90c88623050453243058eea1eda17fc0f70bba177c2618bc500f10a9e07b8b2a852b03c45c84267832a099c1ab817d07ba3f44159871a851b27a440a8c4c84f7177c2ee80fb09923db2137cbdf12463d2a10cc7631261084e607815683bf164c2cb8823261e459449a81cd03f22cec9c841878e723962049cd8d048a219c7d790590daa1cc42a987cb067643bc23984bb0982125c24a80d5270e014c83282950c6e024c37582530eda077c0c393671961077e9618aa4830f09ac9618a9a82e70cbc5d3416b97d203ec588415fa27a3c846d293b4823f0cc46ac40a5856a36446fc82da807f053c75340238f9e287c25f4017887e279a001c0170b9a000a00bc45d000617143e780a5002e01a417083610a0e04ac2fc80050046261458d402382124b0200bc003002e1174052808f007e047c4bc897b12fa243c620895b1086057c52d850715de2abc55f863f0b4209bc5398049107a2d2c10087870045057e31f85a108ba005c0af8aa7161e2aca0afc01708ba000c2d0863f0a0e09bc0af8a53158629ac399831b197634ec7d587710ede4264259804d120a241c42b884b0886439a0afc63f1a9d047e31f800308ba029401f87cf0c1e28849a383df1a522fb48ef8f08814f017c4c840a5807e000c0b5815f025e0e8408f89bb0b8a0b84095946702661174001835b002e) (q (ReplayFast.packedGroup 6 0xcc00787cf0022251422e809518ce023459c843f020618ec4c58843130e256c00293c10f2611a42c18c96812b18243388673012a261c4ad80a58f9e251422e800f000a02340528aab14de32ec56e40a5802202342af87cf0b6204f48da915a812b1f3c008894508ba003c002808d0abe01442e088070b62038409e8c1b0fe2456c2188325015a3c0423c86f9081a0aa40a3408d8a0e1c1c3e78bd50022023404a82e3002216c43839313001e014c22e80ad027a2dd410181e902021d9a04ac08d00224c4c383800f08ba001404a85c1130a2c2405281350406014c54993d108f2040412981cf067a2a1452689490b850296007801108ba001404a85c113062f7c0468033152e1fac1ef87070f9e02943e580f7147609741578be0814b003c008845d000a02542e0898317be02340198a970fd60f7c510863b130a246c584806926261c1c3e785df0bba035479483590b4e19cc06390f5014a125437582b72859031e04c809728722f8426a82530bea073c08993de814b1c1c3e780a50136049a052c35708ae0f5a04ac011001e008c418408d8a4a0046008806f80060002008cacf001f1f3c04a82e10002000c00786f9019a00446e188211efa2f6c5ec83f08023025400780110002000c4eb87cf155210fc046806f06724e845418a07067a16f4564408d812a003c00886f9014a023c2c58e1d16d632d404640a5801e02541708069113e10fc00087cf0df2033435a8003136a2b2427d8991130a262c45d884300622a0c694839f014900463e787750e8620749e28c190699003e0008003012a003c6e18aa9087e26d417089d70f9e1c1c2838a8313ce094c87b876d19ce201c568898317be0b72007c0010006025456682e113ae1f3c536814315a2003c4108aa9087e2cfc0fe8a8307be34a4008819d17da1f6427d80cd014b098c46d400f8002000c04a8acd14da0b840a18ad10e6602943bf8781001e031c068834f0b9a2aa4499831b13e1034600780010006025453682e102862b4439989d71506491c59f8fef15520f7c1d481f3176e122419a8c4d00ee18a491e40c7812a000400180a50f021dfc0078acd14da0b840a18ad10e661b64063926d1506491c59f8fef15520f7c1d48f8a818f025417080010006050c36c86a1056a02943c0877f001e1db45668a6d15a21ccc03487cf1e12313456488db18463fe45548983075207cc5ef8d850c41029604a82e10002000c0a18acd13ae1f3c06882b5055a0acc35080a50dda11ac38283db018e1c9c9b881951e121274277857b0d45065604a82e102861b641598001000629b456887330f9e49b45419247167e3fbc55483df193e1f3427483cb1726003a063c7cf0a36147c00780c702461a247e740d18002000c04a8acd14da0b840a18ad10e6626d44eb87cf0e521cbc9fc854903de43f4598876b0e0a3b7415d82d91572094c0688b3f04562aa47f784ff07fe2954024941704e6129c3608bd7113903460008003012a0b843e78a83069e34a47e281c5093e03420a1c7cf0eea207437f8ea10dd61bb435090fd0e5d033615989af03de1a62063c7cf2185030e3508d5307b102963e7902d0dd50256063809501ee1ec42d98d91033e006c0e481cd096e1f3c2fb86a50d4e2084052905d0a9e150c83040a58f6236440cf80a4812b1f3c64f8095018e1f3c70a83d101861cb424b80cd1e8e3c9a066c0950f9e38541e880c30e5a125c1a782db0bc1030e04a87cf1c2a0f1c1e880c302861db40638731019a3d1c2aa8b1f00f20b640ca81ed1cfe2084261818083db00cc31d8e7f19d607b49664195818e02543e78e1507a203347a3834f163e030c0a1876d01aa02bc2ed9477097e099a066c7cf1c2a0d3c13a8b1f0bbe03540578b89069e030c0a1876d06b203340ca91dd0ea109d604a83d1018e09d204ac7cf0286031c64f80950e460f6416f85af0bba12f484d40958f9e327c70a80950602178425e83cd00f10c063e78c9f012a38541a782db81aa02bc3e78e15069e030c0a1876d0bee0ee45c4826786b20336034867317ba03340348001069e2d143e78b8900021174989808b0cb237fc27e40cd8f9e2e241a7833b14fe4c4c32c8f8314d102563e780c70286327c70a834f067641cc061876d00ea0c0406a81a9035603ec0d183d904ce1ffc06682b30066382425c84c1092a0adc38d81dd0ce202542cd86ad104220144c288bb1612073c12986f10e0e11f492583a7168a2de452841cf9fee0e44a0c8aaa812b1f3c0e78bd501290ade2bf85730d49030e3e785b10186327c2d88e0900e601d425c84c1092a4a841f240c38f9e16c464f80c300f212f48828f5c81870adc3e785b120e6031c15682db0bba352c06183cd86ae125c92d42db8f9e031c2d882b705a60b6c7d9835724b60d7424d86030bfe258c51186930fbd0b6e3e780c70b620adc16983c71c2a495a169c2ad07aa0f641ab925b164e126c37942b78f9e16c48398143018e1c8c3908c731a82327c1ec82751ba23f2c15b8ba909be02b215bc4b9015909d60398f4705a507a62aa896c8287050c15b8357018e38e415680f703d21c9c585851f1c1201e20f4c2b706ae07a424a80c71c7203dc13a85dc83d3050c15983cd001e1c9416d82b707a20f141ab834f055a397c62d84b9097a01e42928b5f220a02540f48a3e879b0f340a180c71c72) (ReplayFast.packedGroup 6 0x94c6738ace811b003c3e7808d0e0e2f52046c45d011a001494e408d800a02345018a64811b01bc278800f012a041404a8005025600cc638808f150a023403784f1001e001409587cf171229342228113151634ac4f68068812b02340028a031511023e102808d9f0a003a037c08d011e01bc55c408f811a003c00281b90066000c29f845d0736493a046c08d011e2aec2d8800f000a04ac3e780012086430454084450705023e007800502561f3c04680011712251452990c1150211140039076811b3df4007408ba1de362c26f81d9170100fe92e81d9239100de1a28d73076e083441788ab053a216a008c8e1130a40242348c170b560792007c0010006003c00880370a0e2a0a01bc0110002000c00789b5155200dc9898a54806f0004002812b029e237c46283e7087211947328131138500460008003001e00140958aa914da0044541814f11be3cfc22e8ad08023003c000800314da00140958aa907ce10e44da87e506b600441488ab9007e2954024845d15a207f418d82f117fa2b3423188e111be238c6208bdf12b62d2c5f8818704022b3c1198037112201a43228852807f1f3c583808e80230004001800f14da003c0008003000a04ac55483e708721f3c008899d103a2b440fe909d159900461a28ac915520f9c21c89b5276229544628b0917be23444708985212a2fc47898c171ad20332007c45d000a04ac00087cf001e0044283808b0e264feca3390c1007e1d647568ecb029e29fc71d830d0582014c09e820316ea0404149910501d5022e00780110a0e001409593130e0e519c8608759007e02b42738c1f0eda085a01fc001000a4abc3f2812b155626e45428a5706b2053c49681311a0900460078507001e0004002812b00224c4ca3390c1007e4c4c3e785b31cfe193c4188f2913da183410d4011801e0004002812b0f9e4feca3390c1002200fe0348991130a260c584814f169e2932008c0051cfe193c25f80eb06a647aa007c00502561f3c045809500220504007929d06222a2c01f85b31cfe193c1a990750f9a0854062403f86360014095800107ce10e403490691321003e00880050256025421c808b011a00fc0078c571586012462b800502560d143cc81131cfe035409d403f96060014095843914961be40898d2b00d229d42d983251add003e002812b00020f9c21c86b51de2238446e8b09174a328c4c886f9001e01a40d68ca68023029404a8005025600043e7929d002229bc53285b1029e0c62008c0050256000404a808d007e2a140088a8a814b023402a80a50b7e2b72052c08d014a29bc0088a74814b00140958759064a022c000809507ce3bc446e8ba50df234546b78a2e812b029404a8068814b022c002812b0b6651e40a08a7f064a35bc5584095811a022c002812b0f9e025455585b1011e050437c813d07a646d423e4095800a04ac33985a719e62c0c6cd8a5081170234002812b015a022c5558cf3025a294479b80051bba01a2045c08b011a02b4002812b000210e41f3809500d2029453781fd15b102961f384390ce62644862898b0e66210c3154095800a02346ee408b811a02b404580c6811b27a40468135000a04ac00087cf0742519c06880a5012a04cc1f38a51195a2ac44628b0917be26149a38b771c3218ec236806881a3023482783a1026a038406340cd8a8226aa063c0050256000455983e71392519c56e82b1118a2c245ef88d111c2261484a934713ba11946b489910a82064c15e4095800a0234a3383a1026a04ac00080a5012a04ca052c08d209e038204ac0a5012a292c9cd8a72814b29445578cad0e6625d204ac1fd1be2296c5c288e0811b04d4000800502564abc94e8a0314ca29fc544843903f9004622e85b1015a023c00883250df235ba008c005025600040a087cf255e29945408a7f241a2a34024831b0872118c47088dd18822e945a58d1504a61db4696400f95da2c0c52e4005811a02540028731001e004437c87cf026a455c26080a506ae4152052c8f30f3a2c54131400f800a003c54b800080470cf449d4005804601a4007801108ba00143e78095011a029409a86f91f0a227c1d5814501161e742e08253130a2c240638d071561031e5ae8a64814b008c007801108ba00140008095011a0814063800f011a025400087cf08ba008c03480051712022c05284fd15b5031e03480c7149a16a454240c780d20dc419e89851306250445d891b17be1fa431d80c7257e128c53a8c850bc9031e03488c715b233f452d40a5801e2ac2011c01108ba1f3c2fb800f0b66193c25f8023289248542b387610d06125409c9438812b004400782b9069e00cc05280950faa01a2052c731152e1be46534095818e003c15c87cf128a117404a8c67130e256c3048033000a33ac31d80cd014a261448d8b09156203446d58c5681a3003c046845d0f9e25140028095134d033600782b90f9e2514633898317be00cc06687cf0022251422e808d0abe003c83a86f9054e0a0406987d6819b36143e78011128a117405689cb00ba023460581d5051e40d400d80751429031e00782b90f9e00444a2845d012a319c4c3895b13062f7c304808d0abe0014019835b076a2ce45dd870502061fac321864507be033406389cb02d20a045f0871b0d422832066ca69135a2acc18b88ac818f11740078af50572))))) (q (q (q (ReplayFast.packedGroup 6 0x454287819500a114ae25c8da28a531fe43fe82df03720cec5ac93548a4f0aec0dc419b8b26007c1ab8e2d16d20ad40cd84090aee3ee43544257888a386472b89850d5e2c2471f8e6504ae130a03ac01f1c5a2da403a834c8a4b43bc8a980908a434e8c1d3838683ab0abc39640cf80d206e40ea80ce8a3f01bc58e451d880a11ec4d783a90e3605ec605451b82ea145c716817c8a3319cc263451785621c9a07ac47b055e440403481b903aa03d2283c2ad24b60ea4190896489d30aec1d44395947a26bc78484ee81431bf439386d1245602841d891048143085c2ef83b101410b9627484a9275206e20a6c23904ba053208dc00902cd02a654a8f090b161f4c50b408398fa117c0fd812b025e099422d883b001e1ccc06385170a32020c0548983130e2f7c4ad8f7b0fd902a66f188050cf219dc28340839076003c63e845f0e761ce419e812b08b610c41d48807015226144c1898707fe2c24491895b109620dc3ca886910fe21341728083072a3d5415a8de90a2643ec0588167023618642f486168a330cac20382ad26c5145e0fd849d0752145c20393408a2f07ec2358515055e450407680788a2b440c830871b04f20b8c0dc449d85760d8c830849c8a0f20ec39d8739011221bc45a884b063a0ffc2be87948a031dc45cd447b8efe11ea27fc671037113ee27d8726818307ec06044fd8e4e0a2c27dc2af00f113e60df886f10ee0594308887d10c913be54a90a689d30a9c1d98d550611137e35f86c70d620b1c01444d989b217ca261c119022e015a1b0c5850ede33d460140db8256215c02b80db107d071633985a7006604043f48ceb1faa13e44b9876d0ee21dbc3578513174a28146b585310a2902fe0ae80be81db05d440d81af04f203b415880688183013c6f08d9d06c2030427081c4897f05bc19d44bd8a9e166a25bc32b05be3562254c7ad04f1120e21884450906450422f44a780f205d419d449f98de299c4c9827908d606e224ec46b04f2126e15d82e10371125e23c80fb0fa11206203840908f111f615781b888f70aec393418982ea01a20b0c64102c206242e743cd859e0f3223bc63b201a0b3a184c17d06750bee17d830907e911c634486a488df007c2758f09094111b634e87b488d70b0416d807880ff208c03f445da456501a22ac82305c6434a225c59305c21aa221ec17b05c60f5c3e5833a881f040c24343f78dee25c2166c2cd064637921f2cbcd0e350f6e3878823066207cc6198ba687a30b740ae833a86d717942ee80d50bb21b5c3ff836b01a10f3e1f0845e86db1bdc1b686d08787067419d854727dd0eb61ab871b0c460f0c1d643cd84f206e2052c331014a12021e5c6fd0efa097c19386ef07931edc0e486d0878f0cb491743b9826a2e1c37b83b322823a5c1dc8451089e31ec66c897122e6359423b87b287731bdc1d983571d2e36f41d9835713be0f5c0b8841e8767130436843b18dfa37621d7c3df07ee1ffc01943ad82fa0f721d5c2a919e106260c4890a868303946638b47068220fc35e85a30ba50e9e0dc926f00d10e8665f80d0873f1bec2738ebf0d890e6e2ff8c9f20ea126c1b1910484df18fc2d0826e82932cec0a4406183ee0b6c352404b80c2012a1c8c5b11a8502563e1809484d31f04134406f947a01ba139c7d304e50e0e3e4875c86e31f4c8cb436f8fa637ca1b1c07328190d66304868e86a71824337401b8c12006a0c0c60903010d36304852a80d318dc034433b8c6601a20bcc17900d105f60be806881e703cc03443398cae01a219ac65b00d10c86313806882df05bc034417582ea01a20bdc17b00d10c4631780688603147403442f18d1a01a2171c68500d10b86341806885bb1a0403442db8caa01a2167c65300d10b063288068857b193c03442bb8a4e01a215cc68b00d10ac62948068855f1484034427984f201a2154c5b900d10a9e2d98068853b1f4c00f84eb2211012e29e804a810b18fc042429787c20f22085c44b02150a4e81c84a8852318fc2b1408b86de022a0e3c5a1038d02f641180bc821b1694086428f902e3202141c7d3222509d638791ca804f009c23d42738b76202a015c02b13b500a6014898c84cf01dc167423387320d8a10bc5b1152508563808296841b00a43054205869e207a101c7c711b504563e3811484031bec5f941ef8ef638920f6c3972699079603b832083b319ac75741cf8e9e4aa20e6c7d321a9072624a8500838b12ec77141b98c6201a20d6c63500d1067631c8068832b4cbc30141938c3e27f2000c0010f21015e0008056830f0004370417780020eba0b6c001257905a600092b2829f00048ed4147800241f20a2c00124c5050e0008ce0828300048fc413d80020a0a09cc00118fd04ce00083b282630004412412d800229e2095c0011399049e0008ab4820b00041d6410380020ec2080c00115f503ae0008ac481c3000456f40d380022b4a068c001151d03360008a60818f000457840ad80021c7a052c2930746014a04ac6130c3206fc05d408f81ee024415385510bc102361ab817680df1ca40b687268067000457f400f80022bda002c00119822b7a001cf6b0e55000600785cd000a000404680030066003c4108dd7249d00ce0078f85011a1dcc0198003001e1bfc7338a5500de24ac5368049150600140958007113a1f3c566924704e6) (q (ReplayFast.packedGroup 6 0x117c09380d107c20cfc2cf8fbb01ce1abc358845f01a20f842cf867f0256408421a8d03127a242c47a88271972012c3ee40ab859e008c075810101a6053c06380e105fe117c093904b01560f7c3fa8fc30846108423d82af03aa0e44881829b0eda1c6c68a82e3130606b4468815d077502ae167802301d60404069814f018e038417f87e506124c943988185082a117c0968107024e0c6c2cf867f00024fdc2c486b10d5e095c261867d1cca140446288c9125202ac4ad84130c991056132859f0cfe117c09380010b121ac421a893d11ba3aec04e8414886b1abc358845f174a2c846b4844110b6130c44b865f21b11056132818506b6087c014822f22fa161c44680cd1ace1e2428042ff8b3e04ac17f80d106d6264433981eb130a071c26b8941121e246c7c085d3079a3bdc1e8c8270fb90dae167836b07a20b8c170947d07221c6c20a817505664c5c39782b106ad0bfe2cf834f082210944c889851282243c65c85d30c7603543ff82ff07091096208834f059e0dac99282e305c205d44ec44138b0e15043cb440b859e0c1c15792fe85a30b4462443c59ac20f1479043d18f021dfc1e8837385c61c6a124c6c51a160dcc12443c5878a1b12118c78d121a1cdc118879486d70b3c1e8947d06d50f463c0877f0e3605ec0d682af0e4244fa1e7cd290e323c24a2c82b51ea1013604f804c879b1684747404d809a24343cb4391963e13ea1c4c87d0a010dae167836b055e0ac489e8079051e05d440d437d856a02321b5cb6907990da63a5849d059e0c2428a82af22790d9616e82cf05520c1c19d82af02ea44f49924309859e1ffa183c2dd059e0aa40dc42ff8e62087c75d411182220332168cd6108ee091c8f7428f84f20c2213dc4351c79094641a885c84871abc1fd42398aea0d320f0c2b10a550766205925c83530abc03480f18a3605ec3bb40af8e06097437740238cc602bc01180f1102e166435681f70eb61fe2078c023015e06a400786631a963d7425c80f101f6076403c8b1f05561cb47aa834d05ba2cca0d4c023026a003c1be80d1067a03840a381270046198c0d487c7054e03dc777825303d61354378870904a205020d4c37d01a2049c01180af0cc651fc0d480d501f6117c992824307c20b441d0910f026e22da0d4c5eb173a2c8c89f40238a76008a09bcba528d5008e057837d0cc6049c0a380d1001e008c22f813701c21d646a58f5d01f64c9458f84251abe0b4413d90750e523d54396876d069a0f44745413786fa034409380af028e003c011845f07c20cf4080813703521f2c15380f713223bbc339898304a63e24468812d076e08e48a341a986fa198c7908d5f0e9641d41f0833d28fe143c06a80f105561ca43b69239288504de068845f07c20cf4080812b018e020409b82a701ee264477786731c9207fc4c28987254a1abc45d8b0912b6045c1fd9037200104de331947f0bba03547b48365074e43ac45b40238cc62f1c01180e10b62352c7ae813701f603c40f084cc8047049c1be866300463c843a58137227a0a9c264899116fe0daa011c663178e034419e812b025e17140638473264a2c7c1ef913d035226443398e49130a262c95286af1176210c08b802306ca063c232427b9ed21cb20f0c2b5071241ca0d4c2af0a7a418407841378bba09ec26486c9227d02be33180af026e205c2cc8fa50d5a06941b44137815e0df43318127028e033406882ff01c239d479481a9026e117c1f08b6f051d06a67af8f5d097207642d881a903c24df454f42ff81a20cf40668663211a23145848c13130a264400782a728fe035409b83cf06c90a3e6c38e1a83c3361c63341a9a27a0d5c29c8fb70ffd04de79481370352104c72682fe826f4c9440d807305fd02be331837d015e205c82681e1024e033406880e103c6044ca2a813683c316c41474137854e14a2057c66306fa051c09b85b11cea0c1c2ee80af20ea13240078f210e96156c28740af8b62177406a837d01a20404066812702560e443ff83df03522dbc1d080af0b56305c60984cd11be150c6af413786fa034419e80cd01d6049c33180e1108a044c46288c911962c246958c1311a223ec44488e1130a136400781371e421d2c1ef853f08be0edc9718d14826f0df4068833d020203ac093812b018e151c1ef846506ca078409b84af1b91151e1be80d1024e198c99285650a8e153c22f80d507c20e822adc2d10e5a15567aa834c8a8f0a9c0c481751ed2468c19d4495854e06a40cf84950bc514fe1538663227a14fc5ac8fc11ece01a2183c2a70cc639d416e8f290675078e066845f060e03820f0c46308ca07840f1449580d23a4c19d4391939e12543e9839086eb0dd403c437d824e0df4063853b0202198c0a3855501fa35442a38d4b0bca1f2c153812d01c2128c4c8831b130a262c4a0884308c60f7c3ff8b1314711556066800f028e198c2a780ff264a10447e1855501c2044c69582a7055e0e9a2aac5b106ea15463e98e168a9f39d407081131a560a9ca3f453b8a76003a2a5c5b120dd0df6336800f1e420df41ba8fc28a9310e4695454780fa354226cc67b09b115166978e728a870f7c89e846308ca14c40f1c1e3121914fe153853d1e5201a419d8545234514f615385de8a731d94287c0791ac6177c0d487fe832b139c3e9877d0e0216640e68ce51c62) (ReplayFast.packedGroup 6 0x27a008c7d309ce000422f81010eda1dc402580b304a61a840a0812d19aa355c055831b0ce22c241f585ff00223c247a8812f0132049200cc147001e00541b280290202031c0ab88071316210c4c28b091176008c06985a1024e04ac0268037025a03441158995067a331c68380190cee19e44ac4157824e1db40268037009604b40688253063608ac9d58d0682230aa416e85fe813f50ec02587811529012e2738bbe802b040400a804b01c2008c069859f018e00a4278812708be34544c58843130e256c4c28b09188210e40958001196221949f2908d04161abc08b887d10922214012809f07f60c6c65d86b904ed027e18993c7201206d2025c0e1020200543b7877100962614070802301a6167c063809d9612000443293e50d62055a025c0c7001e04043b8876f024e35a442b845f0872264416785010eda008c069859f025600a4278809f04ca0c6c0a08111013a061439881611216255402590071a750586000845f16420cdc43193e502af1abc261409f88be10e42cf812b02ae24f448588dd111a167c802809f07c6018c25986bf0ba61b1c358887d01be08ba0abc001086a218a09bc20b04b1044658f839100ee4bfa043c0d301c2167c088401581c2055c00a813701a2008c063800f00520dac06980e10b3e260c7ab8673130a2c240808161010e167c093812b028e324c80a89951e5a045c1214161930a2c2407081271d2213c409581270202038433980d3130e256c4c2890f079a071c1184137826e003a00ac157024e003c6068985130e2c2448d895b01c21094339801508220d3c0808127008a1cc43f98cbb02fe04b20abc02301c2031c1da800f00520dac0a7816101c226140688b09024e3a444c3895b1306248c4c2890f01c219cc08080d30b3e049c09584f1038e055a0b0c029001e03843b6810106d651f46b0814f130e256c4c18923130a246c584890f1282008c06980c7024e13c42088045264a1cc40b0417fa64236ac0664161830a19cc2cf812b076a055c2218437019a03e43028119043e0e3c3e086c082af1dc43b7850110ae303c02584b30c7a14d40ab85d4829f051c4c8413d855e155a09bcff906d503661548f968167139c6728a9500750136273803b171a1c243448a950b16293c672835701920c0c11383dc809724140264045869e104462484b113e500a6007802900460404093804b008a4ecc37e812d063605043a580b324560364396829b08be0f7c79240b38e963c748a68e9b049235847904045804600dc059922b008902ce3a5872d06c641841e2404586d21d2c78e86d11a1601144c78f550e521b7c059866704e60d32059c74b1e3a342c0688127025a0c6c10f83af19b9012e0078029024e008c0a380d301d603843a5810100964ecc37e8141025a0c6c04e899103d626144c3898b121e256c42180b3197218ec8418f20816704b418d84a309e63a6c69d87951ac2421204ec45f059e0c2497f83df03aa0a6c792404b8b3e1d2c1b489910ce607ac4c28987038e135c487895b05a2012c65c863d01a226444c58843130a246c58488bb1a5619cc095833d1e5a405408c82c30416257a025c74b094613cc78e8d0b131e15140964029828e00a4063802301a6053c08080eb024e1f4c04e845f0166034402582cf05520b7419d815d2422234418c40d981561f4c3fd87ff1ac2199c34980d90f9a3c2400f927f0556155206cc7d30f9612aa059c09d0052031c01180d3029e0404075800f016602ac22f87d30046034c093812b000203643ff83df08420584096831b13ba04f409b88dc82c316843e98265027a1db46589443130a262c4878b0910ca210c2e986b10d5e09ec05b83fa827b1ca414d8ecd076e1bd446988d109aa23e446f898309ea118c3c5880681b3168431d8d610b9e215448586b10d5e2e944738807182e11042d5876d00ae264c0b28c4a8167003c01480ab013a008c0698753163e4f5c6b084230e62168422f87d3018e053c08080eb024e04ac00080b3015a04b418d93f702160364008876d161228b437640b38fa602cc87784eb08de1c8413e86f5027a094c1c380d50ba62eb40bf40b38fa61f34784825d046e0dbc10e8385097a45240d1847081570b3c154830705ba102c2a8833b056203cc58f409d801e00a4063802301a6053c08080eb024e0d9401b804b81a21684095833d0096162479687c51102219442a87370e6a19e433b88c1177a26143208341121a1104008404b867a168435886af013a2e94590804b182e11042d58c930cea02cc02b409d8d5e1ac42d0890b11ba22dc2e983cd0586009a025cba51642305c22085ab051a341a01bc7d3069e104469483cf1e120ad4a364029828e008c06980eb01c2167c063814f0202049c095800f05fe117c33f804b1322152433981eb130a058426b8941121e174c1e680b3005203447c083d08053117c07080d30a92167c4c88985121e174c0598cb90c76031c1e6898b108625040f584d700521ffc1ef89911306234422f812b0002392408c803680530d6c39886bf1d761ac4111809d0051012e011800f01d60404069814f018e038417f845f0156034404082570e6a1cdc01180eb01a6038417f845f024e03441f0833f0b3e04ac3f28fbb0096039c47e885484af008c07580d301c20bfc22f80d1067e167c2c4804b804603ac06980e105fe))) (q (ReplayFast.packedGroup 6 0x89409642c7801a16c406880c7006604ac39887330202208c0d4803d044a1dd4096827d08be0b0e4d7807500de0a2c54a8349011a441423f86a684fb08ac00389b3088a22744c186451012201c60b827d0cf20bcc43741a9904616c415e82dd03521a9c3e9833b1c4218020d3c8b3034e1e3c173831c834f1dc428081a7089a0e32061c0c301a10afe15986990562327a0e2c25f0f02113c1598ffe8187131c019408d8fa6030c37a836f06e246141d4808c802300440e242b980222d7a0c3c011030d0ade008842c826300440984033802200ca146c011085d0a26008876884db00443b541a98b6206a401383a9057209b213ec73f071509ee15382bd037109ce1538027035213a403441a98352009c8a0896507ae0ab41ab807905620cd403441a986721d1c0d4426d857606720f4c679089a20220ecc4451345060e6e8866503f2102410e87aa82db1c042cc816d0416441416f82d90f7631ec0f98182806f00440068b5f006e4fe409e81e903b2468c25b8078806f00f43e989af072a1ca454a8037055a3322134c7d30b162d541ab8a950e36180409182b5238d09665908ba5088a2f4440442578b6200f42738522849311ec2bc4243864e0fd2018c43f006108d63ba87290e02166407887b705fa0cca118c445212e305c11a828c844f0ac439742258e06162c3e987751d1a2d5468f9185152a048c30041c197922e942d386731ff230140e082f5080506663818198843b208c8678a948417208c380816d0b323bd488241e78ad2100a0d1c59303f2068a0ccc731152e1dd4874418583321b0497b82c70c9505b6380825b250e014463d82151afa0ca438d40f18b32079a015c4411772027a006c0c701a60034080802b118a255c4c1801100661ccc068812b067a070c6f180bd013e03c44bc8941121e05b442582930b4a01620b6c3fd045a3ea2078cf7f2046212a04fc86f0a02228442f402b8022031c019800d0202034c068812b17be408c39987e9095a24fc2e38c13175a00ac134809e81c73f6400740bd87fe192407393d4810b0ff41168fee808f0ffc32480e71e2d00ae49f8bad17be08944928f7f095a0d0c015835f0ba5009e0ba8dd101e1003606980d102da003408a8169067a009a012c011006604ac0124027804e04b410e800e804f004408a80eb01a2031c01980270b3a1efc2d08cd705ba0fb40ec845e804f038c115867516e61ac43578184801b004406980e10b3e03440638033025605b4007800d01d605a419e8085025a011c0a3812713820b1448e89e3121e3e04357822d00b2009a023c0110e06034419e87750066208c0fd8331074611d408f8ea1017a120c3dd83a9074a160c22f8047000e231447b838d09ee094c26a8020810b00440b480eb01a6167c06380330cea021435886af01c60616013873d12860162071c22b0e7e0ff46a34085802203ac06380d30b3e00cc69e8cd70fce06d2006c00f01a2031c0b68085001a04b2042c5990415003600880e101a600cc095800d004b051c4728126801b0044115833d0b321c042788775025e208c12d91b703c235f4750863b0ce2038c1868353030a089c35886af114a00344198847120621fc0128085113a2464136896b1b7502162cf8bad1246001c02c80851965089e2cf8b492156215210ec7d30eea1c0c5aa8d1f0151082e3808775009e00d428884e1085235ec26841eb85ba0aa430041159b3e1c044a68c7b022905b600881eb0fa604ac01980c701a2034c06680e5001e1dd47ec80eb1386267c093812d10461c0c68f869f039a3c243988c9f02d907d60dc82b1051d036616e80d883d7004401980c701a2034c06680e11686049c411800f0eea07ac09683310e061a7c6d887bb1ba205a42c981f903464e7422f41a38812068a0f5c011067a00cc115899f108203ac31f81e190461dd438085991afa3a84702832900f211ac0fc86e708960dca0e8c17b08aa3ecc23541c786da31a468440118022107400741bb87521c6c0f98486836b031c06981692519069633981d083470ea4244415b873207d407c815a81e71304079414b82961c2427387d305e20a220cfc50705760d8a0bfc5b119e1058684b8e65068a11140dd414b85522e343e9814b04363c0409182b10339057e293833b02f61c6a0abc85b143230f209fc2a9056213ac250413d8fa6495c092c7cd007f13ac01f40df854e0782060c87d0d7d02ce1d180c0813f027c2e940ab810204dc84b409f8fba037c452406b822e266a022cedf037100de3e9803d0b622ccc4a540238eea008a014c25300471f4c87940118022003c3a287750e52205c035813f146900560bd82e30675004600a8023002200a401b874b1e461bec27387d30a121dfc9da858b022213141a693a2806f00a400880231e461bec27387d30de20f4ca1c8f0908c2026427181250ebe2fa46b081f7056d008e00886b50052049c0708147002a117c000800f004626447778985130622ec468803701a20f840408d3f057e0eda01bc6fb0781008e008874b0046034c0938029059e0c241ef80191f8603440a090210e2a355406693b51eda09e40278ffd034a067c0a9947b067500662ca84c50279005600780110e96011401486fb26764ed426284bb227a057c1ab898f13e500460938029002a003c0a380190002117c0088807196226141298b091452) (q (ReplayFast.packedGroup 6 0x3844898ec901ce011c093818708723a940a28f3a808f05ac0074045808a00ca017c03301a2117c00388c5005e03340238cad01c1011e01980d108be011600388c50fa63c340f5402f801a0344014802f036200cc22f80071306237c19f86f7025e060c07d80e101a6167c0238045024e10e47528f3b028a3452022c00d0dee060c04c81f101f60b8c01980d108be001c46288230a06165c84b8253008a1e6c19d81b902de074c91585b700f1011637b80450ddd00be019845f000e237c1f6833f0dee03642cc813501c2034c017863b08d6244c066818f024e061c21c8ea50eda0c34917402f826a034c06c82e30066026c0668297024e208c86940298066034422f80071306237c1f6833f0256003437b802f005218ec15e82db01a61d8c4cc8127030e02f421c8bb91d4a3cec47f8145a33615ac844402998f600cc0688007118a00340a280cd195a425c01480e0828b00cc06880071232231400686f7030603ec070809901a6167c84b825312e2135476f84ff0bd900be63d803308be001c4c188df118a0fb43c28f2301c211146568e65212e033408c818f024e510c60b802f0805026e2cc8033000e260c46f818f024e10e479d919b0ce2325a04cc6f70f8e09e41538c75013500ae094819f0dee03ec015809705c605ec04c809b002a067416d845c813712a40bb409983e205ec17180990dee166410080610d4a0d5c3b182c108d6068c182852d033a3f5c13c402b81f61bdc63d802b028a026c38d818902e60b6c235876306461ed434e87b683131f1c311827882e731ec37b871b028a04a40cf8173034e05d40c48c6f1dbe1f243778a7d0d420f720d3c6f70ec60fd417d858d06460bdc3e4828d07a9026e0cf86f70136164c170817702e6291c23541a385ae0b320bbc7c707e105ce19d81b902ea11720a2cc7b033e1bdc25481450e36097c1e589710ec63b7c16d8188828b1bdc2c982e1028a0f1c23541458dee0b9419d81750ec500ae63d80fb02521bdc2cc8201028a05cc3e3870d148e00ac235807900c20624170852c82e707bc0d141458b321bdc01a804f09ca144438d825f07960c9c36781768253067c0a2817303e60b8c228817b03a20774094835682e7208c37b8c7b034e07e40d441459046067c37b81fb028a069c0d682c102e611aa0d6c17b05c6005428181ad0f8e1e9463741a790461bdc63d81a703531d8c3d987b50b2e26220d3c82305b6102422583e480ff208c03f9141023d067e37b87d305ba0aa4627819f053a068c0bd801507860b6c3ba874309f9068e37b81490759067e37b819f189e0aa416e80d90fa63d6c38d817b002a067416d846b24561d8c9f0419f85521f4c15e8d490bb903ee5c382a7057a01b42ef8e971a2e03ec11e418385521f4c0c1418f8b32208c8db825b05c60b6c2358c7b0431060e1e9804103d505ae37b84330e864e3424c4145904646dc0fd825b05c20b8c23581e50e35036e0cf846a810b001c4c188c5067e11141f981c31b8a21da032c06d1a2e1c3c6aa4037801e00ae219898f1d39009619a8078802f0cd419c8078801b03440638033006e049c0a2800d02021ccc58c808512f225ec4b9897d128222ec584895b174a210c0158147074202dc8cd818f0525003601b8033028a049c06880c7025600343c2806508be00940968703001e04ac01989c301aa005c129877519ce0a2c3e391708187268406640a58f461a92040c28b09b5019619f80070872237c4c188091d4a201c4f18bb90ad60ba4115822d02d500de007803701c203440638033025600342e280a502021ccc04280810162169c0c1812d04563fbc1ff833d02162fec00886b10d5e190c425883f00ca030c45288ed130a045c4a088bb161212d41b3838f06c2113406d41838066031c0808733010a116c0958265067a00443218645109622540618985130e2504584895b034d030e7fc8d6b0a0102c615382bd002a126c4a7871b0752506c15f40818066031c0688037014a0404399845f067e499c003808112f223144c18941088e070c11840a581c203440638033001a1e144118775014a19cc05880c308be0a2c8828183025a05b407581a30c8612bc58641a38b4e2fec19e803304563fbc1ff8085025620fc4528117034624f445b8e9506ce128c5ff41a38b4e19cc5d28bc91ff20bd46b581e70be9060e3ba882306621c0c34f87bb03463742058c7750f0a0384063803302561cc40cc820b025a08ac13e845f051628f4393910501ee3da419e85e301aa070461d40a581a2031c019800d03c202c422f800707da23140c18fef043e08ac096870319ee02920c1c775018e00cc39881990e5204b414d89f9088a22dc46792e081630af41394037801e00342d880d1018e00cc09582c7010a060c080803d035208941da83a9006e04b41158fef07be364419e810b01620ffc3f4897912f625cc4a088bb1612256c5d288e70d823a541b381c30f7e027c607884b0a6640a2058c3b5035216c431d86430c8a214c41f884f115e0a8410788a50162162c12680ac841f0cf411586c117f6251c2d68255041d00de006803d0b6207141348a950e12497436e8036844b1f4c08080d10066117c933825912e506a62d882bd05ba09ec06c8f6a83070b1c00685b101a2031c41181a9059e117c0c1803d044a1dd416142cf8b6200cc1f68fef0456) (ReplayFast.packedGroup 6 0x34c007833d001202f402f400b803a0114003800d0056003c01980d101c23fe44c18bdf154200a408090271246261448d813501d619cc2d383b5067a001443280cd001633ac30987310a260d8c830910500b5002e2d386b5025600cc31d864300b620fc0ff88590d66002c26b84930bea186c08c8166805700ac006813500aa03ac00e804501c219cc2d3812d000e00a408080d10066116c3b68a2f0ee21dbc04d833d21da441403680cd0092044c0028d0f10da2464490844d17be233442b8aa1110606da036c05b147a206c7e591c32901016e07b8d16808b00ac003801d001a00a408080d100b601cc069800f00660114075812d0c7e020c1da86b502560cf408580bd00be19dc33c886f00da212c4bd895b062d020e39c85871075017e31f85a100be201439c873b130a260c429883710ca248c137887f12ba184c4a784930362046c42e405b8052003400e8007008a03ac2f3802b025a0ed435a810101a204ac019845b145e1dc43b7807301a6168419e80bd0012200c33c850110ae0224036888312f225cc4398b0910ca2e941c6825510ba1aec005805b10d5002619e80bd0c7e16843b787710eda09bc4628983038614040448c0f00da25e44b9886511ce257430981670926002442e40738b6201ca022c7d3006604d437d84e7183e034c28483d30de21db431f84c51e121de48a08da10e620292015c007003a003435a80290202034402280e10b4e19cc042802b1ff2261448d8005019a020c0698099001d020e1d185a7067a3fe44c288651236243c33980330c7e017c7a1873111d2020a015c0e10ce6169c13283b50052040406880330eda28bc3b8876f01520284398809901a600ac053826b037a084c28040998dfa085c04c40a981c219cc2d3833d019a044c0028d2b034a248422688cd0112365444c8136810b00cc09a80b301a6310c066404581a2001c00e800d0052040400787d3067a1bf41328033038a053454a8f0901520e6c06680d30b4202f4072869504d6242c48a873910c623041068366800f0074006802901a200cc0a0845f019600cc00388c50dfa1f4c1f98cab212d0076007800d008a02c40629141003a127412483a901b610f200ec0c522821d3c7e5846b03f205d40d780ed0039011602280e10052040406880330282117c132833f000e23144c18037088e300c0448851113221fc2638e65015605842f488d4808b003406880330bce0114042845e819302c400740c585821d34157849d0a2900661608018803b206c801801d018a4c5c03240198e9a0062022c0c3008a13a41b140458552030c203804481870aa416e846b005e129a046d3eb0119029621892cc813710248a08b311f961324500407380e604f204cc14d1a2e44143a783b0812f212c280407383f61f4c09a803d0b62125c2408055075213bc03982a5012e0f6400d81810192093a03fc2ad08d501b68139023095a212a032c01509361c6a022c073055a1d3c93982d2806f19f42248808805f0aa423e402b8c7e0a8c3f44029805e00ac04d80290066034409380d301c2051c6d9402f8056026c014802f0066034406680d318860382017c0e7001a01fc01b402b813600340158065020a00bc09a805500890196015800d026a2e1c04d86f7042e09d43328065005f04ac019802f01a1011603681f1008901b65c386f718f641c40fb876316da01e47eb82d5148e03dc2368d16805700345c3809b104600ac0f9806d014a0f6c2288098814b0034014809b005603ec036c1f3104604d45c386f7008a085c08f8eeb04e9011604b81350dee01540228cd904061e74036827107663f5c14a40458dee2db454e80448057208c0068b8701361bdc01480a50186039c8a083b90ec619940fc8bcd00561c6c3d786e70af60a041fb87c90d420f542188129819a040e7f080e081f7033422f8f3701c1039e04d80290066034422f80cb8a320382061c00d013600a463d8823170e1bdc19882750d3e1eec33281f90b260d643d540a598f6208c37b80a50f8e09c4036911c814b31ec37b86eb014a15ec1ac40a583f6208c87289bf008a164c0a493288137003404d80c30196029409581470066034409380cd01a60cf4497403b8b32139c01d917e814b1a2404b86f70fa604540f8812101520fac8d880a300aa08440a990f3146206ac05286a68197003437b8c4f0fa631ec38d942d0c463c8c0e68f5b0b1a003437b80cb0eaa132c73c40cb801a1bdc1e440c38dee1f4c2d8858b01861a2430081cb02464aec022c6f71d2e01143d540c38dee313c3e986230d8a1bdc3e98c4f0c4631ec2c585b1018a032c3e88d4b0c021a44523409b801a00a404d80c301ce034c066803301a2406422f83db006d039e07387550d12011c04b86f70fa6162c87280a909961e6c36a86ed1a3e3362073c689008e07cc04b88230dee1f4c05486a72362071a061c09b10461bdc62787d30e3650b43118c651eb6072473c409b90461bdc62787d3170e16c404d8c7b0e362d8437683291eb60be40368103056d026e2d888230fa61bdc0f986890d4e1804882804503ae4ca202fc05f100902668a0840e808f07cc4118599171d01163328b6c8057040c2464029801a00cc09580d10052067c094802b005f0384061812680530344019800d08be0cfc00383ed11be260c01481b1005e18ec15e80d3008a)))) (q (q (ReplayFast.packedGroup 6 0x1914321884b019a03842d3878910dd01ee07e807d00f606ac8b881dd0bc20d74105419782b608740cb8823028243942c981ba81f703ec0074219804e003a104c0330256031c7bb8f6f107d07461a38d70832b05b498b819500ba0cea036c0ff00d906de0b6815b1b2235047e58c5903a105360b68151036605343a68fcb04f2067c0ba81b703964c5c03440ed82da03b421986f70e861dd43508f3904621c9c3778dd5161608e20edc19f02da076a0dcc339060206e20edc19507aa05d497a40ab8b62076c055416782da1f4c06c80c3015a059c1568a3a83e3059c15689930642075208fc19702da07c4118806518b211ac08f83a881030a2c040821901fe37420cdc19b00e907c60ad8279056a206c6c8831116520ea20e9c46b03e9052e0b6814b04ba48ea0bbc16d02fd00a60b68028811b019c118406982be01a402e82af03a501be0ad806f147a0232040c28b045e28f41d4821901fe0202091c20911b205da013c027024611ac0b382ad03a907be0ad81ef08a20df20cbc44f05660822014c14903e2065c014423382da0a9c3e6401d803a137a003d14d000d08c628e8006845f147c003422d8aa2001a115c54b000d023e0478006844b2e5c00341df83be001a10cc24b000d085623380068427007429b42118596001a107ca13000d083674d800684172cdc00342099732001a102c351000d08061de800683ff1724003407b80f6001a0fbc561000d07c6176800683df081400341cf839e001a03ec07d000d07b65fa800683cf0e0c00340918122001a0f2c65d000d03be077800683bb43bc00341db864a001a0ebc27f000d07567e2800680cf019c00341b38366001a038c071000d047608e800683a7157400341d18e82001a0e6c505000d072e69480068393099c00341c79fc6001a0e2d3cf000d07069918006837b4b6400341b7a4a6001a0d6d221000d06ae83780068353490400341438286001a0d3d1b9000d069687c80068347459400341a1a2d2001a0cfd05d000d065e71b8006832b302c00341939762001a0c7c935000d062620c800681ff03fc00340fd81fa001a07cc0f9000d061e58e800683070ddc0034181803a10020bcc01d045d05de1c2800682e70e1c003416f8702001a0b6c34f000d059e206800682b710140034159848e001a0a9c23f000d05461228006829708dc0034149872e001a0a2c39d000d05061cc8006827f001c37b93cd01fa2e1c82e8466827b001c15e82a720dd048e003834f024504be3988235152d048e0138123025d04de00380fd054e41bc2f08335067212e403c9241047605f4133412f84f201a403282af1455048e0038027056a206c82e874703a900de01b8354823f1dfc15d8992815716c423c403f85ba001c08e80ab058200ba01ec007023e16c401e91050cc2105c01f928e8063001c3f487eb0c760f7c0189343003e149208fc37f000d046e00380fd00fa0466003806700ee01c40f68335013102be003806701be01dc2e440ab89a604fc0574035800e1c0c99180351ba202aa08ac6711b310416003882306621c0c23a831f22ca165c6db854d18f6076c28140618ce2018207dc7771ba21ee2072c00706520cbc07a846b01ca4d9428140f585c20dca079c19d0372068471540ed800e0e5c143403b822a00ea052c8230149024e0ad80068087001c7e584190dfa010c04940e7800e1f4c15482830221016e1428006804b001c20f82a700ee0e9c01280790562016c1558b2d0dc61972012c007054e3a6c52180250bc502160038b8722ca1bdc059807901fe0d4404240238dee02cc3ba84331d3a3ce47668f9d004626c437740e5800e208c1cc83bd03f60ca4197844b090e1c6c0eb82e302a2140c07c92f0807b001c2d88325005200f41cb87d30a961774029856f04121c6c12f91a0819f001c05687d30552039204cc00721de0ac404c8419019d03961c187cc815f001c15487d30a5d00fe01f85c880431dd4381849f0f8e11ec39387290a2e3b7c057802104be3b3438d832d1c0a05e4182869d0675036e0038775054e036c0728dd101fe0cd42ef40e5800e01dc394851711b243bc91280ff141e024206dc0070eea019c2fd40d19c22001a065c00705521f4c3ba87031eb6347c74681cd230a43bc0918179032500e601c814a8117001c3e9808b20a902f638484e7171a3c241e94077854e01dc19c80f481674f3400340ab800e166466d839d009e3f8c2888553051100d600385990e020e74027803523720854270804701de2e42054c46b060a0cb43ba847b0e521c9c0238ecd055e339c03c87c7097d011e63d82eb0e3500ee38080470076065454a40a5800e05b40338b04814308cc003409b800e07ec1cc81588133001c1588520810b01cc0368763010a016e00384c909821b3402d4085800e0af415386d70bc6290c048859706023b82039c007057a0a9c0fc841901fe06bc2f1835101e501b60038763083d016e8778091244901160038399117900c6213800680570b6c6e84029800e090411b910506e900761ad8006801b09e4032400780520404003812701a204ac0198147001a0cf44e182c50d6a22ec584803111be23745ef8ba5162e322c8138441182e070c39c819713f5002e3218645107e22ac7814009880e3732003c029020203440958033001a1ad400e8007076a011407086730016) (q (ReplayFast.packedGroup 6 0x35c9a491c4802b00cc0a2804f029609e438480210fd218ec00a80650436506c12f90ac806f00cc095800b12f226144bf8a1d204635ac04b401781be02440be808f0392005a01ac00b0066000c01681270072038438480c70042117c0008de707ce43344bc89730eda2c24467908d076e033414d804f028a0704397822716621ca40d382af01de082c136402d823e00cc01c80e1023a033408984f1018e099422f80af0002034c2cf802d163626144c1890f123621945ef89c70be212444778059041100b600580e101a6167c0668113018e1dc43b780231612246c43290d9010e286c32f4023801600cc0958979130a00da010c00b00661cc439981b3018d004e019800b018e034c0b4862480170404001c0330026049c00586f70006034c01080e10b3e008c31f8673213d008e007802d0046002a016c00f0026002c3a1822504690086019801300161bdc00180d30fa6038c0a3806d0b4218fc61c88070eda43cc91680a302a21a84219800e8027003c00580ed02d5002e019812b0026049c005800301a61e140a3802101c23fb46958983022603a2010c0330026051c00180d3001618fc01687e9259a25e43b68ed5121e0082016c0330256004c0a381270006034c005863f018e1e14398800f0e7e1cf43ba8fd9004e05a433b86791ec2242c4878ba51642239c4bc880717e225fc201883f10b21c9c28980951b8900ae3e086be804f00cc0698bf904de260a009c03300560384009800301a6002c31f85a1018e19cc01680eb02d23d84475890b121e135c5e488e712f20014754806b0c2a1fbc066810907be062c0a081fb004e35d40aa812d065e035407c859100f214c4111402d801e00cc380800b0056038433988230006034c31f85a10eea36c46be8329005a03346628f371232117c491819b0c2a098c0ae912d0752061a016c8230eea03c43a487011b6207b475081a0805700cc063800301a6002c31f803b02d23d844888b51002603ac48789790fde0f7c013812d0d7e1abc09c86c70452003c48a887911f6242c4738b210bce116c2d0802b019a0124797819109aa0d2c5df84dd04a623c484b88d7030100ae01d802700aa208c0a08d7503f6026c0cb8329090e048422c402790461c0c0a48331063e063c02981f303be31ec3dd4013825600cc001800f0eea1cc422d882301e205a4069800b0c7e168400980e10ce63d844878212802704ac01980c7001e1dd4398845b104603c40758199025a000c0b4873d01a6002c31f85a100de117c0008013019a01247b088550d6e243c35c889d118a260c4bc821304ee409458d856b0411004e019800f03321dd4398806f08be208c07880550016000c069809b00260484129836f25024c6a010c1691ec1002e063800300ea049c01a80cd0016051c0158169001e03ac0708027004200b4096402b8016038401a80cd00ea049c01580410432117a020d399006500ae01985990e0201d4398800f025e11ec0238305004e0b8c19680a8801700d4020800f05521f4c01584eb00150106065800e806b00cc03a8127018e000c0698785008203842cf8035028e003c3ba80270042117c096806105361ca439883e9218a43340df867b05de100a030c033024e117c1f380011e4a0edc18788d311a202744c18c16804300cc0708785004e117c00083e700421cc41f49095218a43340df89730cf6100c46782ef076d008601387750e06008412180f4806b00cc03a8035025e003c01980350b32049c013823508be374403090c4808301d43e982a9022207ac27684eb0242010499784ef0dca003c63d802725024524229830a80eb031c001806d01c201d4066808101d605a40298085025a0864016c12b0066000c0698049021a167c3c2845f000211146569079118a2324452893f175a23ec4828ca900590216411870302920cc40ef81c70f7611ac22a8c7a81030784007407590460504082807500aa039410081890346165c160850305c603ea03ac1410b3246dc12d848b01e900ae3ba82a905ba1f4c30386f51e021a8419d802b0e5101b600782a905ba1f4c3ba80f30562002e0ee87cc8007000c37b80b30156038403a85a70016049c09a806d0ce63fb44c28b09123600140669171027e080c516845e80eb000c37b80b3220a2e1c03c806d00ea125410a4075800604d4011c0270045002e0018b870dee02cc03c806d010a068c10280f7008a02ac88281f9019a03842f181af1e6e13040b8845e8007002c06680810006051c03a810280070864001408f828e0a9c047817d0329023e01982a707be067c6cc867103720a3a040c0031046023c007877503360202047c0c9000501d60bb8003806604ac00580cd018e171422f8075024e0f9c21c80010006038465188c516122f7c4688985212a28745f88d7313221cf40c6864a800700cc093843907ce1f4c2d885fd1d962f7c4689095090a2fc41db87310eea18ec14d800280eb117c00580cd00ea038479b80db001d01d6052800b0fa616c41168125011d002e007800b027a02843ba8074801700cc095813d0142049c063845f07ce10e400081ab01c219cc7248fed190e431435786b113061cfc468800a835700cc21c87d30b6208ac8aa8eca802700cc411814103f6026c084812121b2004c462832917be4ff42464075885606ac07b8e3928b201d203ec0330256) (ReplayFast.packedGroup 6 0x26001800b0066031c3998015025a004c00480d30c7e41fc4bd897d12b6210c00b812702620c6c69d8583028e434423486711c01005e005812b0066002406980130022031c00a815b06f219c433980e11f2e50ec784801f103607bc78080d100350026095800b0066004c278801102da031c00a812d0b8a05fc0708009024e15640a740098066002c009801102da05fc0708673018e1ccc00a81ad019a014400484310752264460084e50b1e261449e850b1612128c0158b4e8013056c0b680091b2210ea009c00b006600440b680c7002a04b40098017024e003421881fd07be008407a8de5003a236415682b50266075c0e940218f02008200ec16d1bca01fc00e4021800605b44d782b3262e089c397817d055e2cbc136401d800604c407a922908ad00360058033002a04b418d80c703b60b04006876d129e36041ef843c801b076c160816d188a38e4159800c802f047c0084013801600cc008816d018e1ccc00a812d046604dc0098127002e051c09981fd056a0f7ca36872905920732009c0b1002304ac019800b018e1ccc00a812d08be0044069802101d605a400e85a10c7e41fc009897912e61f0435786b106f2041c4a0890f119e19dc33c850d1d76175442b808900ae02d406e883f115e020c77d8803077d0076008802100520384019800b08be00540638733025a041c075836101a600042228023036a2c2435786b1003900a60018015019d0086005812b0066004406980c7004200a41bd80e08053002c09580330022034c0638733004241fc4b988e7174a25e422f8015025a179c00084451c322c6c0838c1709f21db48b1804b0a264572010c0330256002c00880d308be031c06c80e10b3e00042228021130a260c584886517be1abc35890230412209c08b838e804300cc095800b088a00540638733025a041c2cf8d6b18060d5401189731612219419b86af003b130c1c74011801600cc0108015002203ac22f80c70e6604b400e80e10ce6169c1b081071c32395c4c286af0d62246c2618e40803b000c00a8011015a0072010c01108be00040018015015a00740708445054e03ac09682bd027a03340248113027632b406a8b090bc6261495682b8803b00540f3817e8023002c00180330256007422f80c70e6600540968001088a041c04580e10ce600444c88e491b32191432189830d5e1ac41f7883f11a222ac4538f14803b117c000801d027a033200ec033001604ac06f81dd02fe038415385c5018e1ccc0898e65118a2c2449f8bdf130a0af43f487eb163638646b585df030a140433880d50f7e21f405f833a802b000c0198021002a1bf40d981511bf6010c7e5801d029a06a406a80ff04d6034a00ec003006600540d98043028e049c0a886fd0042117c00e802901a64334053876d01c2133c05e80a28053000c00e80150366010c09381930dfa04d410884c1042e077467881e2803b000c019800b002a06cc021812708be0f9c01082650fd643341f490c512f225cc3b8876f037e2c244678851011221fc44c8160802b002c09580330042099406380150052034c2d0863f20fe25e44bd89731282243c4ad8ba511ce378c0f4801d01d605a475d8013013e1754358888d120203040bc8063052100760198015004200a4069907f12e62e9400e802d024e3fb402680e0805b00cc010907f12f2246c08e80cd017a03843398cc48053005400e816d02fe038403d8029019a051c7f0401d801604ac0198015018e008422f801d01a6168431f907f12f225cc5d288cf000211144cb8de31636386419b81e9182e140427c88a91ae60efc1f7829e803b000c22f8015018e00840008445005a049c0a4801d00f600f4094402d8066002c09590cd07d243140b181650712106a00ec709002a007412b80e0803b00cc0a480211322260c5ef8030802b00cc063802104ca0054075802d005e034c0b4811f028e00749668039100d00760a582790eda007407082dd018607c40fa401d801600cc0a580c7023e049c13c802104ca2f3c01b863b0c8e19244a081f5003a0452017c033005a052c13c8021039602340a3802f0eda253c3c092cd02f618ec034402f805a02340a5827900420af404780650566089a016c00b00660054010845f000200b4069816900761dc43b78035005e049c86283e9037e218201dc033088a031c0108265259a2c6c01cc6470c9226144c1894117be00743f5402f801600cc0a480eb018e034c0b480210ee21dbc01a80e105ba00fc06680391282243c75d86bf043e1efc58785d30c76035401781a302e500e6005803302561114063802104ca234c4bc8985204608247bb8f6f0fd60d5470c88a7003a043c0df893d077e2c84103829e806b002c3b7877101a6031c01082650b3e06d401186af0d622504584891b098617bc86c867d02ad00b6019845f00420a9c0168127218a0fa4338815d057a0cea016c2a70292046c033811900a601dc07f807103fe01e40c18517065606f436f8298802b00cc010803901c200b40a38035029609e400b80d300764b34403863b130a07d448d867105c633144a78015019900ee0058021005a051c01a814b002e034c093803901c2031c132876d0ee21dbc01b8b091236005404380cd0112044c84681d1072500560a58279024e1c240278145002a25cc5d28bf90ce207d4160846b03b6))) (q (q (ReplayFast.packedGroup 4 0x240698445001a03ac2d0800100222194019812b088a0044584890f0c7e168400186b5002a04b434a85cf212e02dc252825504a100460058033025625e44c28c1703b20d52006c03301a618fc2d080030df600340708c3913210036019801500061bec0f687d31e460e7c3b688b90da500260018045019a3cdc02d80e0800f002c22f8003002a039c070800901d6015400680d30b3e19fc011890f161232b4066800701263f2a003c14101a6167c001801104f2001c72d81a4802300440a080d30006004c0ee80990562145c31d8f711a01004e00187cd0db61c9c157922b041a0682008d3a50005003600182a7057a01cc7e580250bbd002600180150df604d400c81cf03da034c0d0859f019a366c656867b1612008a001c0330016031c00480eb001a004c00580330006003400480eb002205b40638733002a04b40bf80e10ce60d8400b8127028e308c8688d990eda1dc431d83f9057201f407e85e4802f00440b6817f01c2003400480eb002a04b40ad81ad019a012408989f71a56035421881228027034c2d0869a801b000c0058033001203ac008816d018e0054096811f024e059c00680e10862004c0698bcf0c7607f41ef80211bca03d40af82b504f1004e0058033023e049c0068431018e005409682a7057a01940fe83df0041) (ReplayFast.packedGroup 3 0x31407a819f1bca206c156827903a500260058033002a04b40038127063600040b6800307561b140bf81c5056a034c1308de5028e3f92003c12b006600040b6845b02b6001c07080090ce6169c00680d30c7e084c487891b198a03340a0931502dd0036004800701c2000400181ad019a044c6958b4d08621db40db822e8013047c00040078002056c0b680030d8a33c40bf81f7041e0882000c00b006604ac22f8003002a04b40008445000e049c1f3831b1be2042c79288e111be237414d8b0917be23445d29135144a3fdc6b98c1703860424129815d01720d540f2805701a603dc24781dd012227f2003c45f000e)) (q (ReplayFast.packedGroup 2 0x1db44a7895d106e017c0d8887f017500160058007024e051c00a812d06360024070800d1fda262c421846307be261448d85a70ce600040b68003028605640a980051a8209c4066400d800e00040b68003001a1d347e5819f03b605d498b881b03aa017413c8725033900360018001000e05b412489af02f6) (ReplayFast.packedGroup 1 0x780330256002c00083b500061ad400a812d000e049c18d800901c2003433981471fda260c4c58bdf1246210c8048315000a034c013863f2046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h108 h112 h113 h115 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3210 u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3966,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,(R Z2219 u108 108)⟩,⟨⟨(R u7 Z294 7),Z3467,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z985,Z4051,Z985,Z985⟩,Z1628,(R u112 Z2409 112)⟩,⟨⟨Z468,Z3663,Z468,Z468⟩,(R u71 Z1150 71),Z1826,(R u115 Z2679 115)⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),Z2005,(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 Z3309 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3988,Z847,Z847⟩,Z1525,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4086,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R Z1687 u113 113),(R u112 Z2481 112)⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,Z1191,Z1886,Z2729⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u57 Z2070 57),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z4008,Z882,Z882⟩,(R u63 Z1543 63),Z2336⟩,⟨⟨(R u65 Z396 65),Z3570,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R Z4108 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z554,Z3778,Z554,Z554⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z703 7),Z3925,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R u121 Z2109 121),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3390,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u115 Z937 115),(R Z4029 u60 60),(R u115 Z937 115),(R u115 Z937 115)⟩,(R Z1608 u28 28),(R u112 Z2366 112)⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,(R u115 Z1775 115),(R u115 Z2628 115)⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,(R Z1290 u28 28),(R u7 Z1971 7),Z2800⟩,⟨⟨Z745,Z3946,Z745,Z745⟩,Z1482,(R (R Z2167 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,Z2276⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3486,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z4056,Z990,Z990⟩,Z1637,(R u112 Z2415 112)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,(R u71 Z1156 71),(R Z1846 u108 108),(R u115 Z2683 115)⟩,⟨⟨(R u6 Z638 6),Z3885,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1336 27),(R Z2033 u48 48),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3992,Z858,Z858⟩,Z1530,Z2313⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4091,Z1035,Z1035⟩,Z1699,(R u112 Z2485 112)⟩,⟨⟨(R Z524 u91 91),Z3739,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1198,Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3911,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R u57 Z2078 57),Z2898⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨Z892,Z4012,Z892,Z892⟩,(R u63 Z1550 63),Z2348⟩,⟨⟨(R u65 Z405 65),Z3577,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4113,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2579⟩,⟨⟨Z564,Z3811,Z564,Z564⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1941 70),Z2783⟩,⟨⟨(R u71 Z714 71),Z3931,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2124,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4035,Z954,Z954⟩,(R (R Z1612 u28 28) u64 64),(R u112 Z2371 112)⟩,⟨⟨Z442,Z3632,Z442,Z442⟩,⟨(R u7 Z1120 7),(R Z4137 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u115 Z1784 115),(R u115 Z2639 115)⟩,⟨⟨(R Z602 u5 5),Z3841,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R u7 Z1977 7),Z2804⟩,⟨⟨Z766,Z3952,Z766,Z766⟩,Z1486,Z2183,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2289⟩,⟨⟨(R u71 Z308 71),Z3495,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4061,Z999,Z999⟩,(R u1 Z1656 1),(R u112 Z2463 112)⟩,⟨⟨Z481,Z3712,Z481,Z481⟩,Z1170,(R Z1851 u108 108),Z2687⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2043,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3322,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3996,Z868,Z868⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨Z368,Z3545,Z368,Z368⟩,⟨Z1043,(R Z4097 u53 53),Z1043,Z1043⟩,Z1707,(R u57 Z2497 57)⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,Z1207,Z1905,Z2753⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,(R Z1425 u91 91),(R u121 Z2093 121),Z2903⟩⟩,⟨⟨⟨Z188,Z3376,Z188,Z188⟩,⟨Z897,Z4019,Z897,Z897⟩,Z1563,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z412 65),Z3591,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z574,Z3824,Z574,Z574⟩,(R u121 Z1251 121),(R u70 Z1949 70),Z2787⟩,⟨⟨(R u71 Z723 71),Z3935,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R (R Z2140 u44 44) u58 58),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3433,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u52 52),Z4039,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1617,Z2382⟩,⟨⟨Z451,Z3644,Z451,Z451⟩,⟨(R u7 Z1127 7),(R Z4150 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R u115 (R Z2644 u113 113) 115)⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1298,(R u71 Z1993 71),(R u63 Z2815 63)⟩,⟨⟨(R u112 Z772 112),Z3956,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1491,(R (R Z2194 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4080,Z1003,Z1003⟩,(R u65 Z1675 65),(R u112 Z2470 112)⟩,⟨⟨(R u27 Z493 27),Z3718,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1178,Z1880,Z2691⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,(R u112 Z2054 112),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,Z4002,Z875,Z875⟩,(R u63 Z1538 63),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4102,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2548⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3765,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1215,(R u6 Z1918 6),Z2767⟩,⟨⟨(R u7 Z695 7),Z3919,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R u121 Z2102 121),Z2909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z921 u51 51),Z4023,(R Z921 u51 51),(R Z921 u51 51)⟩,(R (R Z1586 u91 91) u127 127),Z2361⟩,⟨⟨Z425,Z3602,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,(R Z2593 u122 122)⟩,⟨⟨(R Z578 u108 108),Z3828,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1263 u91 91),(R u7 Z1962 7),Z2793⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),Z2150,Z3096⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3439,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,(R Z4045 u60 60),Z978,Z978⟩,Z1623,(R u63 Z2398 63)⟩,⟨⟨Z459,Z3654,Z459,Z459⟩,⟨(R u71 Z1142 71),(R Z4160 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1822 u52 52),(R u115 Z2675 115)⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,Z1306,(R u71 Z2000 71),Z2836⟩,⟨⟨(R u112 Z781 112),Z3960,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1496,Z2209,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3231 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),(R Z3969 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,(R Z2220 u108 108)⟩,⟨⟨(R u7 Z295 7),Z3469,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4052,Z986,Z986⟩,Z1634,(R u112 Z2410 112)⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,(R u71 Z1152 71),Z1828,(R u115 Z2680 115)⟩,⟨⟨(R Z632 u69 69),Z3882,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1319 u122 122),Z2011,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z35,(R u112 Z3310 112),Z35,Z35⟩,⟨Z849,Z3989,Z849,Z849⟩,Z1526,Z2307⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3514,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,(R Z4087 u60 60),Z1031,Z1031⟩,Z1693,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,Z1193,Z1889,Z2730⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,(R u57 Z2072 57),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R Z4009 u60 60),Z884,Z884⟩,(R u63 Z1544 63),Z2337⟩,⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4109,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z556,Z3780,Z556,Z556⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2780⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2112,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3403,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u91 91),Z4030,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1609 u28 28) u64 64),(R u112 Z2367 112)⟩,⟨⟨Z434,Z3617,Z434,Z434⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,Z1777,(R u115 Z2629 115)⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1973 7),Z2801⟩,⟨⟨Z751,Z3947,Z751,Z751⟩,Z1483,(R Z2168 u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),(R Z3973 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,Z2280⟩,⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,(R Z4058 u53 53),Z991,Z991⟩,Z1638,Z2419⟩,⟨⟨(R u27 Z477 27),Z3707,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R Z1847 u108 108),Z2684⟩,⟨⟨(R u6 Z641 6),Z3886,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1339 27),(R Z2035 u48 48),Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z3993,Z860,Z860⟩,Z1531,Z2315⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4092,Z1037,Z1037⟩,Z1701,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R Z525 u91 91),Z3743,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1200,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3912,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1422 u91 91),(R u57 Z2080 57),Z2899⟩⟩,⟨⟨⟨Z162,Z3372,Z162,Z162⟩,⟨Z894,Z4015,Z894,Z894⟩,(R u63 (R u27 Z1552 27) 63),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z408 65),Z3578,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2580⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2784⟩,⟨⟨(R u71 Z717 71),Z3932,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,Z2126,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z4036,Z957,Z957⟩,(R (R Z1613 u28 28) u64 64),Z2372⟩,⟨⟨Z443,Z3633,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u115 Z1786 115),(R u115 (R Z2641 u113 113) 115)⟩,⟨⟨Z607,Z3854,Z607,Z607⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1978 7),Z2805⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1487,Z2188,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3302 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3498,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z4077,Z1000,Z1000⟩,(R u1 Z1659 1),(R u112 Z2464 112)⟩,⟨⟨(R u27 Z484 27),Z3713,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1172,Z1852,Z2688⟩,⟨⟨(R u6 Z648 6),Z3898,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u112 Z2045 112),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3323,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z870,Z3997,Z870,Z870⟩,(R u27 Z1535 27),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4098,Z1045,Z1045⟩,Z1710,(R (R Z2511 u51 51) u53 53)⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,Z1210,(R u6 Z1912 6),Z2764⟩,⟨⟨(R u7 Z688 7),Z3916,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1426 u91 91),(R u121 Z2096 121),Z2906⟩⟩,⟨⟨⟨Z189,Z3378,Z189,Z189⟩,⟨Z898,Z4020,Z898,Z898⟩,(R (R Z1582 u91 91) u127 127),(R u112 Z2358 112)⟩,⟨⟨Z417,Z3593,Z417,Z417⟩,⟨(R u70 Z1093 70),(R Z4120 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z575 u108 108),Z3825,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1252 121),(R u70 Z1950 70),Z2788⟩,⟨⟨(R u71 Z726 71),Z3936,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1475,(R (R Z2141 u44 44) u58 58),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3434,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4041,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1619,(R u63 Z2394 63)⟩,⟨⟨Z453,Z3645,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R u115 Z2645 115)⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,Z1300,(R u71 Z1994 71),(R (R Z2829 u51 51) u53 53)⟩,⟨⟨(R u112 Z775 112),Z3957,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1492,(R (R Z2195 u44 44) u59 59),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3306 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z835 65),Z3983,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3508,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,(R u65 Z1679 65),(R u112 Z2471 112)⟩,⟨⟨Z496,Z3719,Z496,Z496⟩,Z1181,Z1881,Z2692⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,Z2060,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z876,(R Z4005 u53 53),Z876,Z876⟩,(R u27 Z1539 27),Z2329⟩,⟨⟨(R u1 Z385 1),Z3566,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4103,Z1057,Z1057⟩,Z1722,Z2551⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3773,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1216,(R u6 Z1920 6),Z2768⟩,⟨⟨(R u7 Z697 7),Z3920,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),(R u121 Z2104 121),Z2910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z4025,Z925,Z925⟩,Z1587,Z2362⟩,⟨⟨Z427,Z3613,Z427,Z427⟩,⟨(R u70 Z1100 70),(R Z4127 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1769 u51 51),(R u115 Z2625 115)⟩,⟨⟨(R Z579 u108 108),Z3829,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1269,(R u7 Z1965 7),Z2794⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),Z2161,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3441,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4046,Z979,Z979⟩,Z1624,(R u63 Z2399 63)⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨(R u71 Z1144 71),(R Z4162 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1823 u44 44) u52 52),(R u115 Z2676 115)⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,Z1309,(R u71 Z2002 71),(R u115 Z2838 115)⟩,⟨⟨(R u112 Z784 112),Z3961,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1497,Z2211,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),(R Z3970 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R Z2221 u108 108)⟩,⟨⟨(R u7 Z296 7),Z3470,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4053,Z987,Z987⟩,Z1635,(R u112 Z2412 112)⟩,⟨⟨Z471,Z3689,Z471,Z471⟩,(R u71 Z1153 71),Z1829,(R u115 Z2681 115)⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,(R Z1320 u122 122),Z2017,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3312 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3990,Z854,Z854⟩,Z1528,Z2309⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3515,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1695,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R Z521 u91 91),Z3735,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1194,Z1890,Z2736⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,(R u57 Z2074 57),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z886,(R Z4010 u60 60),Z886,Z886⟩,(R u63 (R u27 Z1547 27) 63),Z2339⟩,⟨⟨(R u65 Z402 65),Z3574,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),(R Z4110 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,(R Z2566 u58 58)⟩,⟨⟨Z559,Z3782,Z559,Z559⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1938 70),Z2781⟩,⟨⟨(R u7 Z706 7),(R Z3929 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3408,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4032,Z951,Z951⟩,(R (R Z1610 u28 28) u64 64),(R u112 Z2368 112)⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨(R u7 Z1116 7),(R Z4135 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u115 Z1778 115),(R u115 Z2630 115)⟩,⟨⟨Z599,Z3839,Z599,Z599⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1974 7),Z2802⟩,⟨⟨(R Z761 u48 48),Z3948,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1484,(R (R Z2169 u108 108) u122 122),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),(R Z3974 u60 60),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2283⟩,⟨⟨(R u71 Z302 71),Z3489,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z993,Z4059,Z993,Z993⟩,Z1639,Z2421⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,Z1163,(R Z1849 u108 108),Z2685⟩,⟨⟨(R u6 Z642 6),Z3895,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u112 Z2039 112),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z3994,Z863,Z863⟩,Z1532,Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4093,Z1039,Z1039⟩,Z1704,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R Z526 u91 91),Z3746,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1202,(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3913,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1423 u91 91),(R u57 Z2081 57),Z2900⟩⟩,⟨⟨⟨Z163,Z3373,Z163,Z163⟩,⟨Z895,Z4016,Z895,Z895⟩,(R u63 (R u27 Z1553 27) 63),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z409 65),Z3579,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,Z2583⟩,⟨⟨Z567,Z3817,Z567,Z567⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2785⟩,⟨⟨(R u71 Z720 71),(R Z3933 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,Z2135,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u28 28),Z4037,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1614,Z2374⟩,⟨⟨Z448,Z3641,Z448,Z448⟩,⟨(R u7 Z1124 7),(R Z4148 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u115 Z1789 115),(R u115 (R Z2642 u113 113) 115)⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,Z1296,(R u71 Z1988 71),Z2806⟩,⟨⟨(R u112 Z769 112),Z3954,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1488,(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z826 65),Z3980,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3500,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,(R u65 Z1670 65),(R u112 Z2465 112)⟩,⟨⟨Z487,Z3715,Z487,Z487⟩,Z1174,(R (R Z1875 u5 5) u53 53),Z2689⟩,⟨⟨(R u6 Z650 6),Z3899,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u27 Z1348 27) u59 59),(R u112 Z2048 112),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3325,Z88,Z88⟩,⟨Z872,Z3998,Z872,Z872⟩,Z1536,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,(R Z4099 u60 60),Z1048,Z1048⟩,Z1715,Z2541⟩,⟨⟨Z532,Z3757,Z532,Z532⟩,Z1212,(R u6 Z1914 6),Z2765⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R u121 Z2098 121),Z2907⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨(R u27 Z900 27),Z4021,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1583 u91 91) u127 127),(R u112 Z2359 112)⟩,⟨⟨Z421,Z3596,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z576 u108 108),Z3826,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2791⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),(R Z2142 u58 58),Z3083⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3436,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4043 u53 53),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1620,Z2395⟩,⟨⟨Z454,Z3652,Z454,Z454⟩,⟨(R u7 Z1130 7),(R Z4158 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1820 u44 44) u52 52),(R u115 (R Z2646 u113 113) 115)⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,Z1301,(R u71 Z1997 71),(R u115 Z2833 115)⟩,⟨⟨Z777,Z3958,Z777,Z777⟩,Z1493,(R Z2196 u59 59),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3307 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z840 u113 113),Z3984,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1522,Z2303⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z4083,Z1006,Z1006⟩,(R u65 Z1681 65),(R u112 Z2475 112)⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,Z1184,Z1883,Z2693⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,Z2064,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,(R Z4006 u53 53),Z878,Z878⟩,(R u27 Z1540 27),Z2334⟩,⟨⟨(R u1 Z386 1),Z3568,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4104,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2560⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3775,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1923 6),Z2770⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R u121 Z2106 121),Z2911⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3386,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z928 115),(R Z4027 u53 53),(R u115 Z928 115),(R u115 Z928 115)⟩,Z1590,Z2363⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4128,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1772 u51 51),(R u115 Z2626 115)⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,Z1275,(R u7 Z1967 7),Z2796⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,(R Z1480 u125 125),(R (R Z2164 u108 108) u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3443,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z4049,Z981,Z981⟩,Z1625,(R u63 Z2401 63)⟩,⟨⟨Z463,Z3658,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1824 u44 44) u52 52),(R u115 Z2677 115)⟩,⟨⟨Z625,Z3879,Z625,Z625⟩,Z1312,(R u71 Z2003 71),(R u115 Z2839 115)⟩,⟨⟨Z786,Z3962,Z786,Z786⟩,Z1499,Z2214,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2222⟩,⟨⟨(R u7 Z297 7),Z3472,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z989,Z4054,Z989,Z989⟩,Z1636,(R u112 Z2413 112)⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,(R u71 Z1155 71),Z1837,(R u115 Z2682 115)⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),Z2023,Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3991,Z856,Z856⟩,Z1529,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4090,Z1034,Z1034⟩,Z1696,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z522,Z3737,Z522,Z522⟩,Z1196,Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1420,(R u57 Z2076 57),Z2897⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z889,Z4011,Z889,Z889⟩,(R u63 Z1549 63),Z2346⟩,⟨⟨(R u65 Z403 65),Z3575,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z561,Z3783,Z561,Z561⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1940 70),Z2782⟩,⟨⟨Z709,(R Z3930 u53 53),Z709,Z709⟩,Z1460,Z2122,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z4034,Z952,Z952⟩,(R Z1611 u64 64),(R u112 Z2369 112)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4136,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u115 Z1780 115),(R u115 Z2637 115)⟩,⟨⟨(R Z601 u5 5),Z3840,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1976 7),Z2803⟩,⟨⟨(R Z763 u48 48),Z3951,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1485,Z2170,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z3975,Z814,Z814⟩,Z1513,Z2285⟩,⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,(R Z4060 u60 60),Z998,Z998⟩,Z1640,(R Z2434 u127 127)⟩,⟨⟨(R u27 Z480 27),Z3710,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1168,(R Z1850 u108 108),Z2686⟩,⟨⟨(R u6 Z644 6),Z3896,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u112 Z2042 112),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z866,Z3995,Z866,Z866⟩,Z1533,Z2320⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4095,Z1041,Z1041⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,Z1204,(R Z1902 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z682,Z3914,Z682,Z682⟩,(R Z1424 u91 91),(R u57 Z2083 57),Z2901⟩⟩,⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨Z896,Z4018,Z896,Z896⟩,Z1562,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z411 65),Z3589,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),(R Z4118 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,Z2586⟩,⟨⟨Z570,Z3823,Z570,Z570⟩,(R u121 Z1249 121),(R u70 Z1947 70),Z2786⟩,⟨⟨(R u71 Z721 71),(R Z3934 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R (R Z2138 u44 44) u58 58),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3432,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4038,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1616,Z2380⟩,⟨⟨Z450,Z3642,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4149,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1794,(R u115 (R Z2643 u113 113) 115)⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1297,(R u71 Z1991 71),(R u63 Z2814 63)⟩,⟨⟨Z771,Z3955,Z771,Z771⟩,Z1490,(R (R Z2193 u44 44) u59 59),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3304 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4079,Z1002,Z1002⟩,(R u65 Z1673 65),(R u112 Z2469 112)⟩,⟨⟨(R u27 Z490 27),Z3716,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1176,Z1879,Z2690⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,(R u112 Z2051 112),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z4001,Z873,Z873⟩,Z1537,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3563,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4100,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2547⟩,⟨⟨Z538,Z3763,Z538,Z538⟩,Z1213,(R u6 Z1915 6),Z2766⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),(R u121 Z2100 121),Z2908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z903 27),Z4022,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1585 u91 91) u127 127),Z2360⟩,⟨⟨Z424,Z3599,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z577 u108 108),Z3827,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1261 121),Z1952,Z2792⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),(R (R Z2143 u44 44) u58 58),Z3085⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3437,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4044,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1622,(R u63 Z2396 63)⟩,⟨⟨Z457,Z3653,Z457,Z457⟩,⟨(R u71 Z1139 71),(R (R Z4159 u53 53) u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u44 44),(R u115 Z2674 115)⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,Z1303,(R u71 Z1999 71),Z2835⟩,⟨⟨(R u112 Z778 112),Z3959,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1494,Z2207,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3987,Z845,Z845⟩,Z1523,Z2304⟩,⟨⟨Z315,Z3510,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4085 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1684 65),(R u112 Z2477 112)⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,Z1186,Z1884,Z2699⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u57 Z2067 57),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,Z4007,Z880,Z880⟩,(R u63 (R u27 Z1541 27) 63),Z2335⟩,⟨⟨Z391,Z3569,Z391,Z391⟩,⟨(R u6 Z1063 6),Z4106,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3776,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1223 57),(R u6 Z1924 6),Z2771⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R u121 Z2107 121),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3388,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u115 Z931 115),Z4028,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1601,Z2365⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨(R u70 Z1103 70),(R Z4129 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,(R u115 Z2627 115)⟩,⟨⟨Z587,Z3833,Z587,Z587⟩,Z1277,(R u7 Z1968 7),Z2797⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,Z1481,(R (R Z2166 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z4050,Z984,Z984⟩,Z1627,(R Z2404 u48 48)⟩,⟨⟨Z466,Z3660,Z466,Z466⟩,⟨(R u71 Z1148 71),(R Z4165 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1825 u44 44) u52 52),(R u115 Z2678 115)⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R u115 Z2844 115)⟩,⟨⟨Z792,Z3965,Z792,Z792⟩,Z1500,(R Z2217 u108 108),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
