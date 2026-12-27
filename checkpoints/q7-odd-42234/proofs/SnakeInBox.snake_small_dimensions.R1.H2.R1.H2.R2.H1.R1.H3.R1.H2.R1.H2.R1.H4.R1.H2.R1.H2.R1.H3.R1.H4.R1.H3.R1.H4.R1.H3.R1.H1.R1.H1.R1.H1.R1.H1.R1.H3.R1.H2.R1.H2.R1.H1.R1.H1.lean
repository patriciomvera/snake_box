import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2439041 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (lf 3959857203) (lf 16040714439) (lf 1144046262788374734)) (node (lf 1252017190694215698) (lf 855787295844155546) (lf 12765570287405265141786) (lf 1720444884026638398)) (node (lf 10671579287) (lf 106115691421857) (lf 14765654176) (lf 3522875)) (node (lf 102815948431523) (lf 1044949476249747652) (lf 1071986469458493610) (lf 3424633))) (node (node (node (lf 1679517) (lf 136352864600136) (lf 1679517) (lf 1679517)) (lf 11363446580124630417428) (lf 6107603027) (lf 132507057856721)) (node (lf 50029859676187) (lf 68723570810909) (lf 1810525) (lf 3260675)) (node (lf 2617548835) (lf 6644359235) (lf 1053967672365564066) (lf 3457359)) (node (lf 7315365933) (lf 120410282221763) (lf 68727060930605) (lf 3441023))) (node (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 3825639449) (lf 12544200348022960848916) (lf 1859795)) (node (lf 981871590655615122) (lf 139100905971869) (lf 139103053766813) (lf 3211535)) (node (lf 6778363941) (lf 11953868503918762827842) (lf 1062977070778040516) (lf 3318163)) (node (lf 7449485359) (lf 7315529805) (lf 132507057823917) (lf 139648178307096))) (node (node (lf 10182836931263069331474) (lf 34638710399019) (lf 991305) (lf 208915598770236)) (node (lf 14832378013) (lf 106115691405471) (lf 17114587355) (lf 3162411)) (node (lf 1368226) (lf 1630279) (lf 136355549880520) (lf 3309933)) (node (lf 8781505959783715651750) (lf 5436465223) (lf 7584210991) (lf 1736788)))) (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (lf 3959840787) (lf 62127843434569) (lf 1144045712696787118)) (node (lf 3825410069) (lf 35738222026805) (lf 121510733439179) (lf 140204310257855)) (node (lf 14966579351) (lf 106115557171361) (lf 6778806339) (lf 3350935)) (node (lf 129204361715875) (lf 1044949476249731208) (lf 62129722712165) (lf 3187075))) (node (node (node (lf 647199) (lf 125358553464916) (lf 647199) (lf 647199)) (lf 99517816152213) (lf 6107586627) (lf 1085498367919587536)) (node (lf 10404224882845128286226) (lf 139101174472891) (lf 68725718605853) (lf 3449251)) (node (lf 11208532131) (lf 14161584323) (lf 1603340847750594596) (lf 3342673)) (node (lf 15906218155) (lf 129206509461699) (lf 110016824881924623630434348) (lf 98966247473176))) (node (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 8120705081) (lf 990909030104334484) (lf 17114800375)) (node (lf 6241361947) (lf 9298023808194401632412) (lf 16980353229) (lf 3178773)) (node (lf 125905692565667) (lf 117111747289283) (lf 1062977070777794724) (lf 3424613)) (node (lf 4228243495) (lf 14027432139) (lf 139104127590573) (lf 109963242962996))) (node (node (lf 99516339626131) (lf 11584834534455804051498) (lf 5704851481) (lf 1711436585126035516)) (node (lf 8117414157133615939732) (lf 140200551866543) (lf 140202699612367) (lf 3326251)) (node (lf 3825606693) (lf 581699) (lf 13355938164705535475786) (lf 3408241)) (node (lf 62126769446957) (lf 7449731147) (lf 7449960495) (lf 1966192)))) (node (node (node (node (lf 145140366901257) (lf 136352327729216) (lf 145140366901257) (lf 145140366901257)) (lf 12148170899) (lf 16174948559) (lf 1657386792662171696)) (node (lf 101715094446217) (lf 68723570860085) (lf 122610245066907) (lf 140204243140798)) (node (lf 10805829789) (lf 869299194305118368) (lf 811043) (lf 3522881)) (node (lf 1053937981860438178) (lf 50033081278531) (lf 59930565189709) (lf 3416479))) (node (node (node (lf 1695903) (lf 138552693194836) (lf 1695903) (lf 1695903)) (lf 846777897163571348) (lf 14295916691) (lf 1085497268139327664)) (node (lf 102814874558611) (lf 139100906021037) (lf 14832853205) (lf 3211529)) (node (lf 12013854883) (lf 15235342531) (lf 128108474425541) (lf 3424599)) (node (lf 12684992677) (lf 1053955576194228418) (lf 132507057873069) (lf 109961363914776))) (node (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184565) (lf 120960574849172) (lf 136905775456441)) (node (lf 6241624093) (lf 35738356244511) (lf 9298154428528259072156) (lf 3162395)) (node (lf 125355869642914) (lf 125907840344261) (lf 136905372803301) (lf 3408231)) (node (lf 11879702695) (lf 14027432133) (lf 9298240007368015970476) (lf 128654940913716))) (node (node (lf 117108525703317) (lf 105016045559963) (lf 1794139) (lf 16980345020)) (node (lf 4228112411) (lf 1144019871287689374) (lf 14967087265) (lf 3375413)) (node (lf 1400875) (lf 13826056386) (lf 13355938164155175485482) (lf 3359091)) (node (lf 132503030849709) (lf 14027448523) (lf 8523735087) (lf 105565599039546)))) (node (node (node (node (lf 630813) (lf 119860189937736) (lf 630813) (lf 630813)) (lf 1482805) (lf 16174948553) (lf 132507192107217)) (node (lf 828746454143238280) (lf 68723839311925) (lf 999920078253867162) (lf 3187075)) (node (lf 10805813401) (lf 4765294659) (lf 15369789635) (lf 3195211)) (node (lf 7315234859) (lf 12175328513094859710530) (lf 68727060930661) (lf 3539325))) (node (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 1515577) (lf 51132995625029) (lf 203416228479026)) (node (lf 120407194820755) (lf 139101174472885) (lf 121510733455565) (lf 3260685)) (node (lf 1351717) (lf 1613893) (lf 130307766132933) (lf 3440987)) (node (lf 1433647) (lf 6241755211) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 46732801122323) (lf 139654620758136) (lf 46732801122323) (lf 46732801122323)) (lf 136352328261812) (lf 1540282755110715414) (lf 136905708339384)) (node (lf 12684861595) (lf 69823216705583) (lf 69825364451359) (lf 3490077)) (node (lf 1368103) (lf 1026932878649893058) (lf 1117024664621449416) (lf 3391851)) (node (lf 16040452267) (lf 15906480325) (lf 7584211051) (lf 139650057355316))) (node (node (lf 954848893111279762) (lf 105015911276699) (lf 52232909905995) (lf 69826438225983)) (node (lf 10805829787) (lf 11806208975238779568176) (lf 122060556337312) (lf 3522869)) (node (lf 10994736874783114616866) (lf 128106595147973) (lf 131407411765419) (lf 3539315)) (node (lf 131953275027628) (lf 13893198023) (lf 140203907735759) (lf 125356808634426))))) (node (node (node (node (node (lf 548883) (lf 139650460008506) (lf 548883) (lf 548883)) (lf 3557187619) (lf 16040845519) (lf 1144046262788374702)) (node (lf 10604445847) (lf 846779546229620890) (lf 122610379350227) (lf 1720444884026638398)) (node (lf 12819095707) (lf 106115691389089) (lf 1859683) (lf 3211583)) (node (lf 129204227498147) (lf 936859236700815496) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 1679533) (lf 138551887888456) (lf 1679533) (lf 1679533)) (lf 11363464594523139899412) (lf 5704933443) (lf 132507057856689)) (node (lf 50031738724379) (lf 106115557187765) (lf 68725718605909) (lf 3293443)) (node (lf 2885984291) (lf 97322144410151951708749891) (lf 1876069) (lf 3178833)) (node (lf 11879686315) (lf 129206375243971) (lf 68726792429645) (lf 3473791))) (node (node (node (lf 12013707411) (lf 136354743648356) (lf 12013707411) (lf 12013707411)) (lf 8120639541) (lf 117112149942421) (lf 1859763)) (node (lf 1286173) (lf 7084401006900703232156) (lf 14832804045) (lf 3244303)) (node (lf 6778429477) (lf 112713432342723) (lf 1062977070778040484) (lf 3514795)) (node (lf 3154468903) (lf 6241755205) (lf 139104396091597) (lf 1474612))) (node (node (lf 10182981046451145187346) (lf 33539064487963) (lf 598041) (lf 208915598639164)) (node (lf 12684861589) (lf 140200686117051) (lf 14967070879) (lf 3195179)) (node (lf 1425575) (lf 43435608825923) (lf 1925227) (lf 3342701)) (node (lf 1450033) (lf 6376005711) (lf 69826572574799) (lf 1785946)))) (node (node (node (node (lf 1597603) (lf 125357211287616) (lf 1597603) (lf 1597603)) (lf 11289668610479358230546) (lf 1513254010252525640) (lf 1974385)) (node (lf 101715631349911) (lf 68723839311931) (lf 121510733439131) (lf 140203773386943)) (node (lf 14966841503) (lf 106115557105825) (lf 6778806307) (lf 3375425)) (node (lf 129205167055019) (lf 1663051) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 647215) (lf 128657088397396) (lf 647215) (lf 647215)) (lf 103916265447589) (lf 6107586579) (lf 1085498367919587504)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 68725718556749) (lf 3482023)) (node (lf 11476967587) (lf 15235326147) (lf 1603336999258325028) (lf 3391829)) (node (lf 11879686309) (lf 129207314800843) (lf 132507057873125) (lf 1245208))) (node (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 66524816023577) (lf 120960574963860) (lf 17047683319)) (node (lf 2214830101) (lf 9298010295745849426076) (lf 16980353181) (lf 3227925)) (node (lf 125906229436579) (lf 125907840311491) (lf 196819964149830) (lf 3457381)) (node (lf 7449468967) (lf 13758980293) (lf 9298240007368016167116) (lf 116560312827956))) (node (node (lf 117108525670547) (lf 11584834534455804051482) (lf 8120868889) (lf 139104127525053)) (node (lf 4228128799) (lf 140200551866527) (lf 140202699612319) (lf 3178801)) (node (lf 1333096279248781348) (lf 113812943986883) (lf 13355938164705535475754) (lf 3441009)) (node (lf 7583834161) (lf 6375989319) (lf 69826438324303) (lf 2031736)))) (node (node (node (node (lf 1245321) (lf 138551351017536) (lf 1245321) (lf 1245321)) (lf 12550824099) (lf 14027432137) (lf 1657386792661942320)) (node (lf 101715631349897) (lf 68723570860077) (lf 122610245001371) (lf 140203706269886)) (node (lf 10805829785) (lf 869299194305052832) (lf 7181459523) (lf 3547567)) (node (lf 1417261) (lf 58829979639883) (lf 59930565189677) (lf 3441021))) (node (node (node (lf 1695919) (lf 139652204838996) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 14698569923) (lf 811091)) (node (lf 120407060603027) (lf 139100906021021) (lf 14832853197) (lf 3178765)) (node (lf 12013887651) (lf 14161633475) (lf 128108474425509) (lf 3293529)) (node (lf 15906218149) (lf 1679437) (lf 139104127639781) (lf 116558433779736))) (node (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 136901614280857) (lf 778323) (lf 16712122600)) (node (lf 85837127663781805736280084) (lf 69823350956091) (lf 1826911) (lf 3195163)) (node (lf 125356406513826) (lf 125908377215173) (lf 132506789388489) (lf 3424615)) (node (lf 12819243183) (lf 14832771277) (lf 9298226494919463764140) (lf 131953475846196))) (node (node (lf 117110136316053) (lf 103916399648923) (lf 52233044189259) (lf 139104060407996)) (node (lf 6375596059) (lf 1144019871287591070) (lf 14966988961) (lf 3391797)) (node (lf 58827831877675) (lf 1646665) (lf 131407546245323) (lf 3391859)) (node (lf 132504104607919) (lf 14027448519) (lf 140203907735787) (lf 109963645616186)))) (node (node (node (node (lf 630829) (lf 125357748158536) (lf 630829) (lf 630829)) (lf 33538661834789) (lf 1080978823360118984) (lf 132507192107185)) (node (lf 828750302635278472) (lf 68723839311917) (lf 999920078253801626) (lf 3195139)) (node (lf 12953329821) (lf 5033730115) (lf 15369789603) (lf 3244363)) (node (lf 7315267629) (lf 113813212455107) (lf 62129722662989) (lf 3359103))) (node (node (node (lf 5570207763) (lf 136354072559706) (lf 5570207763) (lf 5570207763)) (lf 4362543157) (lf 51132995624981) (lf 2023651)) (node (lf 120409073901723) (lf 139101174472877) (lf 139103053766869) (lf 3293453)) (node (lf 3557072931) (lf 55530236715075) (lf 130307766132901) (lf 3490139)) (node (lf 3288719403) (lf 7315497035) (lf 139104127639725) (lf 131951596797976))) (node (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 136351858458776) (lf 696393) (lf 16712007864)) (node (lf 14832345243) (lf 69823216705567) (lf 8523604047) (lf 3211553)) (node (lf 319523) (lf 1026937276696404162) (lf 136355549880548) (lf 3441003)) (node (lf 12819226791) (lf 15906611405) (lf 69826572574827) (lf 1523770))) (node (node (lf 954862087250813074) (lf 105015911211163) (lf 12765570287955625001034) (lf 210015244632158)) (node (lf 10805829783) (lf 11806208975238779568160) (lf 14899970208) (lf 3359035)) (node (lf 96218878664867) (lf 128107132035269) (lf 129207851638955) (lf 3252619)) (node (lf 131954281685166) (lf 14966972619) (lf 140203907735727) (lf 128655343566906))))) (node (node (node (node (node (lf 141841429446674) (lf 109964048269376) (lf 141841429446674) (lf 141841429446674)) (lf 3557187603) (lf 8781650092566125297862) (lf 1080995317913600174)) (node (lf 10604437650) (lf 855786745484361882) (lf 122610379350219) (lf 1720444884026638398)) (node (lf 14966579355) (lf 106115691323553) (lf 827491) (lf 3277119)) (node (lf 129205167038635) (lf 1044945627757707400) (lf 1071985919098699946) (lf 3473785))) (node (node (node (lf 13691617436) (lf 139651399532616) (lf 13691617436) (lf 13691617436)) (lf 11363464596172608667668) (lf 5704933395) (lf 132507057660081)) (node (lf 50031738740763) (lf 106115557187757) (lf 51133398294557) (lf 3350935)) (node (lf 2886000675) (lf 13356277955) (lf 59930162520101) (lf 3211601)) (node (lf 11611234469) (lf 129207314784459) (lf 68726792429613) (lf 3506559))) (node (node (node (lf 14161191059) (lf 138553766936676) (lf 14161191059) (lf 14161191059)) (lf 66524279119897) (lf 121510330671253) (lf 1728691)) (node (lf 2214830107) (lf 9298023808194401697964) (lf 16980353237) (lf 3260687)) (node (lf 55528894341157) (lf 117111478853827) (lf 1044961022799544484) (lf 3375461)) (node (lf 4228243499) (lf 7315497029) (lf 139104396091565) (lf 102266661453876))) (node (node (lf 99516071190675) (lf 34638576115755) (lf 991257) (lf 1711436585126035516)) (node (lf 14832345237) (lf 140200686117039) (lf 17114587343) (lf 3244331)) (node (lf 3288653861) (lf 5302198343) (lf 59930565173291) (lf 3285391)) (node (lf 7583703087) (lf 7449747535) (lf 69826572574767) (lf 1867876)))) (node (node (node (node (lf 13020446866) (lf 128655746220096) (lf 13020446866) (lf 13020446866)) (lf 12550840499) (lf 114912858317001) (lf 62129856946225)) (node (lf 88520954912905) (lf 33539064504365) (lf 121510733373595) (lf 140204243271902)) (node (lf 1318945) (lf 106115288670369) (lf 876643) (lf 3408193)) (node (lf 129205167022243) (lf 50032947060803) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 148439304618014) (lf 131955623329876) (lf 148439304618014) (lf 148439304618014)) (lf 103916265447573) (lf 14698586323) (lf 1085498367919390896)) (node (lf 102815008792731) (lf 103916399665309) (lf 68725718556701) (lf 3547567)) (node (lf 15235063971) (lf 13624729795) (lf 1603340847750348836) (lf 3424597)) (node (lf 12685025453) (lf 129207314768067) (lf 139104396091627) (lf 102264782405656))) (node (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 8120639513) (lf 117112082825364) (lf 2039929)) (node (lf 6241394717) (lf 9298023808193998979228) (lf 139103053717709) (lf 3277077)) (node (lf 125906229502117) (lf 125908377182403) (lf 196819964149798) (lf 3539301)) (node (lf 7449600047) (lf 14832738507) (lf 9298240007368016167084) (lf 119858847760436))) (node (node (lf 117110136283283) (lf 11584825526706189451290) (lf 8120770585) (lf 16980476124)) (node (lf 6375612447) (lf 864796144299262110) (lf 1144036915530023070) (lf 3211569)) (node (lf 1333096278577676296) (lf 13423403202) (lf 13355938164705535279146) (lf 3457393)) (node (lf 11216124835161333678124) (lf 7449862223) (lf 69826438324271) (lf 2064508)))) (node (node (node (node (lf 1638537) (lf 139650862661696) (lf 1638537) (lf 1638537)) (lf 12550824083) (lf 132505178579145) (lf 1657386792527724592)) (node (lf 720660063086346376) (lf 68723570860061) (lf 120410684874907) (lf 1148553160883421374)) (node (lf 12953329823) (lf 869299194036617376) (lf 7181459491) (lf 3391811)) (node (lf 3288703019) (lf 58829979607107) (lf 68726792478797) (lf 3473789))) (node (node (node (lf 13825851550) (lf 125358956118106) (lf 13825851550) (lf 13825851550)) (lf 846776247694688404) (lf 14698569875) (lf 811059)) (node (lf 120409073885339) (lf 106115557138605) (lf 16980353243) (lf 3195149)) (node (lf 15235113123) (lf 15235375299) (lf 130307497681093) (lf 3359067)) (node (lf 15906349229) (lf 5436448843) (lf 130307900350669) (lf 119856968712216))) (node (node (node (lf 29138736029715) (lf 139654083887216) (lf 29138736029715) (lf 29138736029715)) (lf 136902151184537) (lf 778311) (lf 136905708339384)) (node (lf 10805813403) (lf 69823350956079) (lf 8523604059) (lf 3244315)) (node (lf 1026919682631049378) (lf 125908377247941) (lf 136904835899593) (lf 3457383)) (node (lf 16040468655) (lf 15906513101) (lf 9298240007367613317292) (lf 136351522422836))) (node (node (lf 117110136348821) (lf 103916399583387) (lf 52233044189211) (lf 139104060407996)) (node (lf 4228112407) (lf 1144019321196232862) (lf 14832771233) (lf 3424565)) (node (lf 58827831861283) (lf 5436416071) (lf 130307900137643) (lf 3424627)) (node (lf 132504104607917) (lf 14966989007) (lf 132507192090831) (lf 116560715481146)))) (node (node (node (node (lf 147339658756124) (lf 128656283091016) (lf 147339658756124) (lf 147339658756124)) (lf 11363464596172608782372) (lf 1728595) (lf 132507192074449)) (node (lf 828750302635262088) (lf 68723839311901) (lf 990912328639266970) (lf 3219847)) (node (lf 12953329817) (lf 5033746499) (lf 15772442819) (lf 3293515)) (node (lf 4094009381) (lf 120410416455883) (lf 62129722662957) (lf 3383707))) (node (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 35737953542169) (lf 6241820741) (lf 2023635)) (node (lf 120409073868947) (lf 139101174472861) (lf 121510733455517) (lf 3326221)) (node (lf 6778298403) (lf 55531042021443) (lf 128108474179749) (lf 3277149)) (node (lf 3288719399) (lf 5436448837) (lf 139104396091621) (lf 136349643374616))) (node (node (lf 46732801155093) (lf 136352328261784) (lf 991317) (lf 2072701)) (node (lf 10805813397) (lf 11732417495893935505438) (lf 8523603999) (lf 3457321)) (node (lf 385063) (lf 1026937276964839618) (lf 131957033566408) (lf 3457387)) (node (lf 16040452263) (lf 8707854109071898132676) (lf 8523751535) (lf 1572928))) (node (node (lf 954862087519248530) (lf 855787295844221098) (lf 12765570287955625000986) (lf 210015244632126)) (node (lf 12819112095) (lf 11806208974138999439392) (lf 122060556337312) (lf 3391803)) (node (lf 102816082665643) (lf 128106595131529) (lf 1071986469458690250) (lf 3375481)) (node (lf 131954281685164) (lf 16040714443) (lf 140203773485263) (lf 131953878499386))))) (node (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 3959840803) (lf 1712209) (lf 1144046262788145326)) (node (lf 1253401) (lf 1548349) (lf 122610379350171) (lf 140204310388927)) (node (lf 12819095703) (lf 106115557171377) (lf 7181475939) (lf 3309887)) (node (lf 102816082649251) (lf 1044949476249747592) (lf 1941613) (lf 3539321))) (node (node (node (lf 385055) (lf 119860995244116) (lf 385055) (lf 385055)) (lf 101716973740181) (lf 745555) (lf 132506789224625)) (node (lf 50031738707987) (lf 106115557187741) (lf 68725718605901) (lf 3416479)) (node (lf 6644129827) (lf 13624713411) (lf 1603340847750594628) (lf 3244369)) (node (lf 12684992683) (lf 120410416439491) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 4362543129) (lf 120960574963908) (lf 135255098540210)) (node (lf 1946378261) (lf 9298023808194401697948) (lf 14832803997) (lf 3293455)) (node (lf 99517413499043) (lf 125907571876035) (lf 1062975421309026468) (lf 3391845)) (node (lf 7449468971) (lf 7315628109) (lf 139104127590605) (lf 105565196386356))) (node (node (lf 117108257235091) (lf 34638576115739) (lf 8120868937) (lf 1711436585126035516)) (node (lf 14832607389) (lf 140200686117023) (lf 17114587295) (lf 3309867)) (node (lf 3825524773) (lf 598087) (lf 61030076801067) (lf 3375473)) (node (lf 7583703085) (lf 6375989323) (lf 8523735147) (lf 1917034)))) (node (node (node (node (lf 4899151881) (lf 131954281152576) (lf 4899151881) (lf 4899151881)) (lf 12148170915) (lf 14027448521) (lf 1657386792662171728)) (node (lf 101715631349909) (lf 33539064504349) (lf 122610245066955) (lf 140204243271870)) (node (lf 1297054836638056472) (lf 869299194305118384) (lf 811075) (lf 3440961)) (node (lf 837765199746654370) (lf 58829979623499) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (lf 846777897163571364) (lf 14295916739) (lf 1085498367650955440)) (node (lf 120407194837147) (lf 139100906021045) (lf 12839352759550854397980) (lf 3383707)) (node (lf 11476983971) (lf 14161600707) (lf 130307766132963) (lf 3359063)) (node (lf 15906250925) (lf 981897982156300482) (lf 132507057873101) (lf 105563317338136))) (node (node (node (lf 14161240211) (lf 139653681234026) (lf 14161240211) (lf 14161240211)) (lf 106115288703129) (lf 990909030104334484) (lf 25233924152)) (node (lf 6241361941) (lf 1564735) (lf 139103053717661) (lf 3211543)) (node (lf 98967590576290) (lf 117111747322053) (lf 196819963920422) (lf 3359079)) (node (lf 11879702699) (lf 15906480331) (lf 8855504637150434525356) (lf 125356405981236))) (node (node (lf 99516339658901) (lf 105016045559987) (lf 1549304248150851608) (lf 16980476092)) (node (lf 2080595991) (lf 1144019871287689390) (lf 14967087313) (lf 3195187)) (node (lf 1333096279248764936) (lf 13826064583) (lf 13355929156955920744490) (lf 3482023)) (node (lf 106114751783085) (lf 100949364644900102929465414) (lf 8523735119) (lf 2080894)))) (node (node (node (node (lf 368669) (lf 116561655005256) (lf 368669) (lf 368669)) (lf 837768498751226002) (lf 16174948557) (lf 132507192107241)) (node (lf 828750302635278484) (lf 35738221977629) (lf 999920078253867210) (lf 3162371)) (node (lf 106113677893785) (lf 869298094524989600) (lf 15772459235) (lf 3195205)) (node (lf 3020251173) (lf 12175256455500821782594) (lf 68726792478765) (lf 3506557))) (node (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 1744981) (lf 679987)) (node (lf 102815008776339) (lf 106115557138589) (lf 14832853149) (lf 3244301)) (node (lf 8338730055520019054755) (lf 8338874188302428700867) (lf 125909316706469) (lf 3391835)) (node (lf 8707709976289488486564) (lf 5167996997) (lf 130307900350637) (lf 125354526933016))) (node (node (node (lf 46731190509587) (lf 138555109113976) (lf 46731190509587) (lf 46731190509587)) (lf 105565532881048) (lf 6376022087) (lf 16712122552)) (node (lf 10537361557) (lf 69823350956063) (lf 69825364451407) (lf 3277083)) (node (lf 125356406571173) (lf 954875284611965122) (lf 136905372803273) (lf 3359083)) (node (lf 12819226795) (lf 14832738501) (lf 1957999) (lf 138550545711156))) (node (node (lf 810733705035423890) (lf 105015911276715) (lf 51133398278171) (lf 2089087)) (node (lf 6375858207) (lf 1581121) (lf 14899970256) (lf 3473717)) (node (lf 10994520702001000833058) (lf 5436416069) (lf 131407411962059) (lf 3473779)) (node (lf 105564995961004) (lf 16040730831) (lf 132507192090799) (lf 119859250413626)))) (node (node (node (node (lf 1417373) (lf 131954818023496) (lf 1417373) (lf 1417373)) (lf 11363464596172608782356) (lf 696403) (lf 132507192074417)) (node (lf 1269787) (lf 68723570810925) (lf 999919527894007962) (lf 3227907)) (node (lf 864779649745649816) (lf 5570617411) (lf 15772442787) (lf 3342667)) (node (lf 7315234853) (lf 129206509478091) (lf 68727060930637) (lf 3408255))) (node (node (node (lf 10134659219) (lf 128658162139236) (lf 10134659219) (lf 10134659219)) (lf 66524816023605) (lf 6241820693) (lf 2023603)) (node (lf 837756402579759250) (lf 139100905971885) (lf 139103053766861) (lf 3162383)) (node (lf 3557138469) (lf 55531042086981) (lf 130307497435301) (lf 3342685)) (node (lf 4228259887) (lf 6241787981) (lf 132507057823949) (lf 138548666662936))) (node (node (lf 46732801187861) (lf 1531963) (lf 696345) (lf 208915598770268)) (node (lf 12684894365) (lf 106115691405487) (lf 14967070927) (lf 3522857)) (node (lf 3154436131) (lf 1026937276964864197) (lf 136355080077512) (lf 3178861)) (node (lf 16040583343) (lf 5436465227) (lf 7584211023) (lf 1638472))) (node (node (lf 954862087519273109) (lf 855787295844221082) (lf 12765561280206010400794) (lf 210015244501054)) (node (lf 14966595743) (lf 106115691421881) (lf 14899871904) (lf 3440955)) (node (lf 129204361732267) (lf 128107132035209) (lf 1071986469458690218) (lf 3408249)) (node (lf 1466419) (lf 14966972615) (lf 140203773485231) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p2439041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5a505c2a90cdd055602080d700f904c60958154825f04c4097827c941324fc3304a07834a09f2502c41309f1280e2f3867a90fb21f40164a01831a09f24d5c59913f91d3e4d5874e93ff109c41349fd8c22198446e876893f70d442a0492b850a09f406c88868b9b170449545cb8b96008c2e649f98cfa27de16987dc93eb008400f85ce93e710b425d867112d20bc624b81b501b2226c01242ef85e200bc17749f189ba19fa485c6350eaa19f23a9c90b0ea5224e449821c93df133c266802493db1324265802493d7008401182c293d3162c30749e7846608bc071807893cb1fec145880c93c71dcc31c49e18bf60ba434749df84021f6a4edc14313b6266a4eec49909360ccc1d846bf8f121afa4edc8d10439276619383b0927b152c49e852693af038c48749d581c6112a4e9c2010439274609c88b4939f1924329472d8f061cb23a4c7830e911d563aa87a2923f15ec24f46af8b321abc48f49cd8af60a124e5c04d017d27262eb857e918318e433d88c10ee9271e47e86dc938b1e8c309876d8ede1db24e1c2110c8d27062a98922937f0b4c33e49bd86ce24724ddc58913011b0e361802c8eab1dbc3aa854a9373162c32f49b7801202f438848a5914a15aa4dac3450ab126ce14886628f1f08fc32746a78d4e1e3c4b746af8e9e1abc3c6865e936323f433148b7916e1e324d7c5dd0cf626b6307879b8f3626ae3ce87669353083413f49a780e602724d2c93f0cc51e063c0864e91fb23f43c949a38bb214342a548ab8a3e22aa4d0c2cf0d1d267e0368234933b0964039825c9337050c45a46a98ea61aa44ccc7a10cf5265e303857c932b161c29349938f4226463c187528ee31abc3b88638931f0a1c331498d828623224c5c1eb0c2126262ed867a930f10d405f4985912a14a24c1c4b50ce1260628385288e230ec424f45218a42191a356c6ad0e2125fe1b3897d8bce152a4bdc86b12ed05960b2861090d721ac3a449798bce153219fc5070b220cfc29349778b1e198238fc5070dd31624293469b8f161a6a360c6c100591a9637483970d4a1c7a4bac05b043d21b611f820105120872359c6b300391e06436878092e7081434b4699859e09f234bc6990d2d25c62c7865e92df0a64331496d80ba087a4b5c52710da1d220bac17302ea11f423d80a3014e0e541c7887e8d030b4c34042c7864e0f2c1ae42c5858e007c1624969885a1262470c96711a6170c47049678ce219bc267890e91a70af4469496587aa0f442a0496392c613242e3866c92c7238c4b0c66d0cde132c469495f91360eba4aec3db004a132c2e9495b87ae0d5a4acc3d706b9255644585c70b9225524abc88b0b8a170c4aac757004a254e15e8670911719b433782bb0eaf130444544798d5e1d5c3b8856908f218e24a8c6410899253e3c2864e929318c40ea86288de72524379494d86a611424a5c1b10049252635389478efe193a4a2c2530cad250e3a285dd0d5e1e6c34249418cbe24fe465878c91b3177446c47318f061cc2397c79d0e5d24f645b87448e0b00b416e86c50eca1c1249dc50d12730d9c2a549378a2e191a1f2c3e307c924d6222823492670834151822e92630a44135492f8c8615fa496c0bd050924ae2df802492530ae433846df8d5a1b7a493c5ef0cf52496465874492470d4c2a0490f8b86243a490c86b0de9247e2ee891d8a0a152a48dc5050bba153248cc1db0069245e2a8865287cb0f9433d491584a2195a489c7910de5244647f867a8e8f1e443a3490f8b8a0092486c64f0bba233a485c8c10cf924262ee867c920f23fc33f49058aae194a481c34f088d240635487808da31e2436848ff8f361abc3be864e91fb1aa43c0864e91f719fc1f6867c8da71e2c36948f98b3222d247bc8f30de123d6466867e91e71abc3cd867e91e30abc13f48ef8f361abc3b3861091db17e4475c4110c5923a61aa80248dbb0a2c33146ab8d561b72473c6390de21e743b848e58756127a471c5c900492386266866c91bf1dfc46ec7910f1d236e171887691ab10b446a48d98d5e1e6c33e48d7875a127a46ac4b109311be635686f891a70aec012472b8f221caa468c74b0ded233e33e88cd8efa232e3ce879a9193141429548c784d21bee35786fa918b154c1a98388918716cc33748c18f061e8245fc2510ca922f628686389127224c37948bb857219ba45cc2010522087245bc79d0e9d22d628285289167192432b489b879a226a0ddc1bb02ed22c62a2854307b2170401248af8a8a150c1ec8356915b100445048ab831a1612454c5070b1215aa453c5070b1e15a2452c78d11471e743ab48a183be00d244fc5070ae122760c3828491370f3c33648998c8a09cc24c48978bf21a3244ac74711271e443bf48918ede1d52447c1390a8d223605e84988e971aac3a5469d8d3a016434d8004911712fc0124889856621ea443c57f0b0a06d4442c3cf0049220e0ed81368d831b0435ac01d0d3a1ad2440c5d90a991a5e34b800490ff001400e86970f121aca43ec6bf0f121c8a43dc5bb0b72009243cc3ab09d2125a43bc20d054609fa43ac2990cc121ce1b583a7066d21c6002802d0d361e2c360486f8d8200b2436c65f10d71aa43c948698c72193c3b8879d0ef9219e19583270af92196039844c90c709243ee486188c21f7a42fc7dd047e1f0a42ec0d70049) (q (ReplayFast.packedGroup 6 0x80450a4b2f8bba19ea596c5b30ce528561478a1496570f1c35a4b2990de2c9e3718178964b04ec110497584020a3c4ba4b2384da2c860b8857e963f0a4c330819904d12c7616d82d910dd2c6e2d28708871b0e3423d4b198dfa2c4258bc4a301dd2c5649f867e81df23f44d9403d81de00f40554b1381e22bda562c20115892c4601c803b04da1c4c0e28b04918f080414889b30cc20f1c4638b0f0192033c135821f0dea1bfa587c4af0d461cf2586c0cf16171bcc10f48c78402231a584c5170a8d2c1e09f8222947720bc21688431606145c51d807100ce111c2bf800d06aa060c0124b058aca05e2581c82f160310b42254aff86a6111a57ec9d315562bee09d887e95f30d342234af784022aac10f86a300721b5c055456784021e4c3c686f50d8a1bec1358269024e159c0bc8017027e02ac02c822295e308041488af511f61e843cf86f511ba1bf45688aab136609ac2558af10da21aca57ac20105221ae435f86d715ea26cc33084ab095a1acc463caab0332231c3784af584021e4c3c686f50df62bc41354af380be088a578c20115a2087c02c80aa95df224435e4aed8486193c121820105221dfc3be88dd12261bf44d986611576274c568821f078e04ec02c843b0d661adc34f87710da21b8428980ab15d705e413642bd897619b4338842d057a0bc2574c5dd0fa52b9e338866f0b921d5a572c50b0a121a6a211c423084a1a6a571c5170a852b86135809f0931072e0e081cb02d52b7e2ee880e95bb15543294adb8982254a56cc9550fc92b5e21185130d892b5628f8ad3830615fa568c201051e017c10f4acf8ad60eec2b84acd8da61b8c0bc826d007202aa565c5170b6e151a564c5070b2215aa563c1430de6274a561c1430a590af615e88d311360f6424e8ac3089d2b1610f805308950bc6338866d05e212624b0ca83097e13044b04ac187f6276255ecabd04d527ce25d86710cda06d421689f31582038c012889b093a2b0e0208a50958310b425d844a957f145434d886f05b217b433e4abd8db21e9a55dc243155708045554ab98846109434b442b88561a7a483c2d30492241a55bc85f0c9d2ad62898ab388521c4a438c15d02b621c2558c5e712212abe2a285410366053a556c1eb05f12aae146813f0439257e2d9895f155327bc3364aa7885610a40528870954b07ac309495f8b92145c33781b1034e151c2bf8583069a0ff44af41758dfe1ce40ba826895471ab43d34aa18aa2150a54fc1eb04760be254ec2550cb52a6e36586d4918314342f388c095331e7c33d4a97885e0d3419b4a958a1a20fa549c5e7107d2a4616d82d90d812a3e545884a951b029c43f4a8b9506133c266896190f62582544c2010e252a1e12a8656950b19243484a7d94fa02a2541c66d0ce20af443d4a818e261e7a38dc69f0e3529fe282871291ef0b4c47b874094fb1b4c4374a7b8f42240453cc64f14ef090c3e1474185121d0253ac17f0b0129ce1fa83ff070d29c60c6892a94df01d415b823094db09343d54a6b8fce163c3f24a698b9a00941aa854694cf07640ee813694cb063450f857e94c7287c2be4a6180660fec2c28733031d297e084808294bb0ffc1b849798a1a25e252dc7db13ee19fa527ca4f14b3213c2c7884694af1fa44c487e694ab213c42a8a538bb215a2528c105017d293e4278a4b108d2936282858f0a4d292e2838526947b28f4424858f1081292628f820f0c8d291e217851d0c8d29161a7838294870d141c14a418212021251fc231046e083c0a84247848e1eaa51ec58b0b3220fa51dc42d0a2e0d341d6844f0afa1ccc24e85b510b91e2e3ff87d50f16210a51cc7e50eea1f0a4f1c44d01ca111a490c2110862191a3cec1a30afd1e4603980968edf001c108876e8f170a442cc87750f1324843304783804202fa3bdc57d0e6617523bcc57f0eef151c390c12b0e411dd60a188b88edf01b43b2c233046206c40a84743885a0eb41d2848506b2111a3a0c20104761cee0a1821c8e6f0eb419b47358aaa1962399c57d03521612390c1a5029d1c260a088b4803b1c2400e402d8e8200b2002c74100091c763a087328e331d0438e46b98eca1ae2351c7650d451a863b286a08d3f1dec34f46cb8ef61b2a105c78b04151c563c587188dc71e2c37146e18f121b82362c7830d891c4e3c889e286471e4419147018f221cda37ec7910df91bbe3ce87348db31c4c38040d38e86034a363c7430e750fbe3b783ee8c731de431c46c58eea18e235ec7770c710fbe39083ee86471c54191420b8dde082a069c6d901a500b6363802c8d731b14016401d8d7a007235bc6b700391a8e35c801c800b1a8c00246a18d42001234fc69f000924f6282893c936f10d44db4a378bb224ea478c20d11e104c60d28130837709444994195832a06ea4ecc3cb13b128d628b85b50a8528ce01182cc94630eac24b4a2f8552260a45ec79b0cf91dce3c88773117928b620183f50c5d28ae31583f70c611d763b7875c9453087437ac7830de91d663c88758944f03541884a258c921a3a511c17d03c12886082827e943f16bc2d88024943b21ec33746bf8d7e00b250dc1a903212866150866280b7016c150821e942f118440b4a15819e087a35dc01d0e821aea509c64504fd28462c58660941f24fc4dc4a0d8d621a6e34d8004925f24bc13e47178f16) (ReplayFast.packedGroup 6 0x183a21fc0ef13d2212a190c291136619845a585990b16212c36783211085029602d80810522097c3c580a50df21e644d986611696162c21f86cf9076135c5c0443f90960c8625082d31022134c07784db162103be4178b0312d22d3c599811d16b102960408291117204ec052878d09aa1bec100821f00a62aac16c82db10762ddc4178ad100b2136c20f8b1d0ee22b34289869a814b2aac14889b30cc228542cf84db1521020614882010486193c3bf877d11ba244c37e88cb136619845a5821d16ce167c2c5813b1212285410082910d660e44370847515d5016e42882430de62d7c12182010522087c0298b7716fd00f60e380ef0522080402d8243048200f433f87a10f3e237437e89b30cc22d2c134826b0b0e167c2cc858b02e2032435a86b31086212c36786e10a2e0204587857f083e160c1fe86c5024e05e40dc860681031cc421380a5014e1b14040812708b20c8434b403d80b6090c12087bd052200f437886f906c6232c3cc867b131226cc3308b4b0bae178c42584a10b0e16645c08a3b107500f616c805b04860a441008afd105e107c59787a10f3e1e8c39888dd0dfa1db44d9866116962e1425684ab0b16178c35186bb0dae1b9c21f84a30446080409d816902f2184c13683e1007a11625c2c9b316962c4625684ab15212bf602d824304820a44100843715fa20ec2138b2f0f421e7c3d186c511ba1bf43b68503136619845a584a70952161c2cc8b810d661a8c42185e30dc21b345c2822300c600045884b85827205a42a3861306a610244104b81894e12a45484afd886e090c12087bd16ee10b4258805300e2019c22382230272050c4218b4f069a0d5400680250a362bf43cf88dd0cc2161c2b0854295fb210c33d89890bae212c2db8a3a80b70a441008afd043e016c5c0867f0f421e7c48088dd0c9e26cc21f882e97032e0459787a10f3e240446e864f1366128c4174b838f1a1bbc23d4b8185b22aac1488b2f0f421e7c48088dd0dfa193c4d98661105e12b4255858b07212c8e36c879895fb0a44100825f0de21be437d88cb0f321e1c33f867b131226cc3308b4b0c9e175c2f1884b0b0e167c3c5851715220324591405b8522080410f805316ee016c33f87a10f3e240446e86fd0c9e26cc135883b142a129c053847715fa2df628786c480b70804148821f00a622e409d8aab086e097c59787a10f3e1e8c48088dd0c9e26cc330878b1076128450a84a708a21acc35183530dc21b344108b1900b6018a077c85116be03bc12186f281df090c1488ac71082080410f805308c2207c1a98451094203ba23cc11d09f50af626284510896140427d863d07ea0f44329837b0835071e10082bd08f22df4429881305a60a2411d81c696fb2e04269825f16fa080426e84db09aa2024169828904762d54387870d0e161bd437e88cb13a6087c555826b16ce19f409d80c710de176c5664b8189a6097c5be8b7f89aa20e25bec4b509f619b433880df16f706d4161447988f21fb25bcc379064a0d624e2c86f163a27125bbc42d0962112a23cc4790fd12b6637b874b1375258e3a28261114622a223cc20112c6134c3f28ad916c21f9c2ed85070b1226ec23c874496eb0a1c4e94ad98fc612d4445867109ee0f54469496389aa148c56c87e2857b0af44b187e8954713ec28083f50835258e3ee823b15450af615e89630fd926ee0a189ba92c7254c3f2814316c22cbc28287a10e9214a42c487e692a7258c2658952857b214c5b088490402097c15e88c096e71c8c2054b619506132c5b0471f8e3e24944c441c7838e2d525b8c2610cf92dbe3a586bc96db1db43074b6b9036119c4144b69903a119c4154b6785b22d962f2867c91c7171c4714b6388ba205a5b0ca83143a0aec4f641ed898a19c20dec16f02da06f40f64b5f88ba20b2579c40b003a1ca2147c201051e2bca15ec41f084e20b415e883895470b4c5aa8aa30cfd2d7642b8b5b88c2208a5acc42d0962125c27c83ab074a106a5abc243047620420e3c70f0e1a1c2c37a86fd11962aac4e9826b038e09a25aac28915592d4e3a0883496a304940bc4b4f896210b457f49c58bca07944e24b4d852a198a5a5c293123716843304165923616640b288b49693067c3304b4783da066c1498660938b271433e4b458a22056c2a64b43864e2d061e5835895a718ec5694b3f9666113a4a8c55506a625442a24b3d8976111a59cc5130d3d2c160938b0492eb1bd410f4755895612b40658a9087231aec373829104021d521b1c2910de21be446587990cf626cc33085e3095612b42d08a9080b70b6416d8291040209044ba805b1172087c58e8b0f0d6e04ec02a84090d3e0d8c1c841c791f619f409d80f3038e2c9e43785db164d1ae63c6856791962cba212c2010f1a1bec13481c704d61e4c37a802d0d7221bc37386d70ace109421180ab02762bca589c5430a8e15541ab496d848225b23aac8b916262ce21b2c5ef06ca1d544934b3b86a61132146c00100720a340bc41e782d2184a065c1e70b421842062c0170402032c0628223167309b409d817892eb09044ba8aab0d692a7e1448a9e966f0b4c33f4b0794a21272146c201051a2c1a59acb35092d0fbe390858287231ad4359886f0d2e178c1c883ee931b111c57f8339131a210a59ac10509392cce06b804100ed2cc643d8672942b))) (q (q (ReplayFast.packedGroup 6 0xa4416982d90c16021c120801306ea031c09d82410522080437b86f10df21aac37d87990f0e26cc33083c70c9e2084421800f028625dc2d2816d02de2d1c37586ed0dc21ad40648b5104d904ee1208775108611b440d40c7818e04ec250879313650dd64178ac7105104ee12086f512021dd43278842818f1064120829109ee1404269811b022a031c37b86f10df21d2c46587990f0e19ec33085d70b0e18b40fa864f004a2634522842f14b9031e2698241052208043ba821f00a62ddc2258641083a13b420183fb14c6230441f40c580320794167813b0fc2031c3ef83630fd6193c3bf88dd122626cc25080c486c708e41218311023a1ef2062c20105220b3c06288b9043e04e4029844b0c82150c1b1811d0626189c280436388c21ef2063c5530832031c00980c5023a18c428081f5051f131c261802482770064043801303ca04ec37c87991366128414886610b0e0a343c38241051d0c8620884f6851b10642a983870a0218c43148401022a079e0f980348277006404380130482079414882011172087c09c813b00aa079c146428f8c9e118c410428d88c6119441040c58b9a131c06241e785b60b3c20c8553018e0e1c14685870b56173406281e70cc220ac25b811b09421e4c3c6882709fe1b1437788cb09a6144c23d867b07d22afa146c6310c52150c0f984010a2e18220f3c2cf0b0e16ac2e680c50cc220ac25b811b0f1a209c27f88cb0852134c34d867b0bd62c720f2c0190fda07943f088e113ed07964fb820112ae2d843f187e70842135446041c789ae19ea0cbc4170a0105a62de866c818b173408d80c4824f108423e40ef83ea18b2063c4191189031618986250a0100f6091819702f100a65b687948033071c01e80290fd2006406288d90f1903160628291040226cc5a584ab095a007435a872909ba136c43785e503ca2d9c3d0879f0f46264437e876d04d2070c30980c70a9d031606280d38f3e2422062c2910402237437e89b30cc22d2c190826b0b3e02060648b0e803300a43f48081052203bc3c986f50f1a232c37d87950eda1e5c16c81690b3e16842c5828d0032135c58e8a910dc6017c06280a301a5006609380ef0f261e543b6878d0df6232c0b485a10b3e1bd433c84db0032079a146c67909b61d520b4c6790c1e0f9426a801985b60b643618201052219e43aa8b1d0e5a107c3628731077a00642208ad70a2a016434f401980360062093c67905b20a4410080ef0f261e543c686f50eda1bec4658ad11172087c555813b00b2049c307859f0b162a4426b8390824f0b6416d83e5163a1a6c56b84d5159903be26d8b8481031fa40148081048219e4269829104021eac3f080ef0f261e5437a876d09aa1f8c5bb84b100a6088c0b48613080e13da077c4d31366128423c89f6810300a43f4829104021f8404087930dea087c0298b77014b13543f1408185b20a4410089b30cc22d2c2cf858b00b6285406486f10df609b426d8b1d0dc605e409384530ee1016e58784d7152100a614882010fd2016c33f87a10f3e1bd44c888dd0dfa26cc3308b4b04d209ac2cf858b01921a8c35d86b50dae1b9c3928081094600a40528179004e17940e1854f138a031e1ba840a814b1bd409d8127044610ec3624029805200ac14680aa81030324359899104022c3c2ee8b450101016e3f486b905b20a4410089b30cc22d2c2cf858b00b612a45c086bb0d66178c373867b0f421e7c4c886fd168a05e41368081814e11dc5be869680b70a44330858b0b3e2d2c4d9805b05b20b6c04084ad16220d8c35186bb0dae1b9c2f1867b0f461db43cf86fd0f4226441008b4502f209b405580590446059c0b4854f07c2184a040c201161e033c06485dd0cf61e843cf86f513221bf41118b4504da2ca40b4813b0482193410085e30cf61e7c3d186fd0eda09b4309817908121b9c38e846e80b70b6416d82910402016c3c9878d0dea1bec37788cb1172087c555867b131204ec2f1886f0dc605e413680c700721ad4566869b094e2a9c1c6405b852219842c5859f13662d2c16c820100b62a4435b86bb0bc61b9c33d87a10f3e1bd437e88b9043e0e4409d8b190d3e10a45be405b942a159c378403d838e00f4052828f09aa016c04084d30522080441d84dd09b603bc3c686fb119609ac33e809f084a235441740ef90762d5c12087bd023a0a444d98661169612842cf85990b1613e4421884b080e03bc25686b513890a3e052805b0522080414784d709b20c843c9878d0dea1bec46588b9155609a45b3867d02762c9a190c4d909ae0a4410089b3169611d425384a904d61ad436c886f0f4e2d9a147c05b01020a44100883b06421e4c3c686f5051e087c417805316ed0c8602d829113661984463859f095a0a3c37884dd052208045788af7157a2d9a147c29104021bec465826b16ce23ec0798af4814b016c04080a506421e4c37a84d500b6020412087bd06421e3437d87950eda1e4c1698811023a19e42698291040220ec26d86cf087e107c3b8869d0c1e167c2d081e79522079c147469d883e2c7441d872d05b20b6c100840709f212dc259802503261cc41de801908822b5c28a869c8e630b6416d86bf0e46116c20540198da6080400c83bd0882016456680ab024e09b221fc82f096210fa367c2d3102212843aa843f89f2101c21f88430b32) (ReplayFast.packedGroup 6 0x2bbe57789a29867038c1664c318bfa1a32617c5ff0d1d30b60ef860497a3077401a400f8432003a34dc5890d35231e33b8bd0873714741cd46038b26231a300c6010066180a00cc67700312f4610c801887370e6c5e84985848626125e6c50717992d7e11d8b5e94c3100c530497d8a1a25f25e3c51f178d2f6632487ee960b06645824a978a322a5a29ac53517b12e2e0958b8a98570e141f9838898530aa433849e7800e052c4f34c278426191a199c333075d309600380768f130a443c44c2385221982610c8dd10e9307e0958150983b0abc3394c1b831a15fa38ec0730469135e14c84d70e393066003807c982f0b8c3474c158c922452609c345088d304614d8660981f17c433e81c918050f9614983e4981b2a1c48a80769817002403b4c09883e1dc2603c7970dee0e1a602c2d70cfd300e282854c9803055c09b4bff8b1e141c4bb8529050e04e41174bfd8492193a45ec5db117a262a5fdc5ad0cd92fe606682fa97ef12a425386b497eb0a745f9c4ad0cc500fe04e809b007e01f2446c43511192fc60a5823497df0b542f8867c97db0a2c33043ed80f208d21f1c3e307da183a5f5c3ad092d0cc6198837097d3066c17c4be7817a0a0a5f2c58f0a5125ae2cc896a97c7128c32f4be1850e08925efc32b06b92f7605e849c97b71da446e89b897b30cac5cb4b2584062c925ebc09d013600fc0424bd580e6112a5e9c3870dee0e225e8c5b5069615f42008336979f0a2c3ed4bcd8b1215a25a0c86716812f2e3d386ad05f12f260048078978f06342c14bbf846608bc0718bbe978b08341178bc385560ab40124bc1841e146c119822f0a86151407183d9177f06d401248838a3e15cc0d9888312552ef61098bbb842a00325dcc63b0afd2d965b2849709320eac05d8035176b062c13e81df0afd2d965b2818b176a124c1d5827f176f042c01a4bb58afa12742018bb3817600d25b2c2830926160a0dfc1bf16c92ec632f86630b3e0a543594baf8c7e09fc14280e7034e00923d2c25300251b1e36387a4975b146c2a34bab886a2ea6219800c88570f6c0738024885310a42154ba7974a132c4f6890f14fb0ac43374481890211ec07880c914f92e96338866d0566243a5becb7d10f52e8e20c84f697430b9c3484b9f8a32146c00641c18cfa23ec07681c110dd2e7600e87630b4d2e6e292847891b310b446c8968865f0e2419783849733039c06d8280972f0f641ac4b9581ba13e25c9c4d50cf52e461e583ae971f036405f4b8d898a19b25c5c1a5031d2e262e2866e970f03741894b8581b60302449c8930c9d0d8e1f1836296fb0b043384b6f82a208d20b5c50516fa2dbc0e5816a96df22d43848b6e82d721c4437816b03361ad20e5c15d039615325bec14116df04f443f4b6d89aa26225afc2890402276a5acc4d90cfd136e26d892696a3179c33e4509867614242954b4785ae1b02594c4d50cfd2c9e288869e963b125c58cc4030af91a562fe84e90d2903b607580ed0cfd2c5e0f5829913f92c46102871295fb045427c4afb89ca1a3257bc4a30cc52bd61f5854a8e1b1a9c3864af183be0bca576c18b05d20a12575c29905f104fe09f8afa95af03ec0424ad184ae195a566c63b0ca52b1e2ab865a8bd717ac35f4ac38b462b0c55fc3c30cbd02a601c80a892370a7c48d4abd885a113a555c4ab0cbd0bfe11982ff04690c6e18d8396954f09544594a3b8c7a1a32334c5870cd1286e275849693e7139c348494f9122253a4f4c63f05c627162708690931b062c2bf498582862614327450b8a12142c34b4981853207ac484c5dd13f91e263c4821e91fb0b8c34848d987f61272463c145130123162db85b50049220603982308ba7008400f85d28f2f155c1c4432f865e0fcc1b8478b857e0b0401247558cde19b42a180e712951d3e15882b313de00941ec866c8e8727cc25d86710cda0ac415983d900491cc623187c08e53117c3e0471d8f26198237dc419070d1bde19283708dd7106428046d98bae18aa367c63f04fe0a140d382cc8d7309fc0d382848d5f03e427c41c3838604940bb469d93520a0c0eb8a1a89af0a6411d814309ad1a6e28385db0a4e18964c585678e8e1da2289c50716de26ea26bc7490dea14a423cc635043911be2168b7709622ccc24c87430939114e340879b13150af6262866d0ce206d415e802507aa13dc2808309087f03fc08f42bd81be038c15e442596de149a204c50b04061b121f4c29f07cb169433043778a16080c38941658b3214142ee816507d2152c49e86af0ea226441e1874711ba1dac45a86610c1e03440ce801d07ca1ca41bb840a87d317740b284550cf505962ee87a10f461d244c8876d02c90ef635a837487231d3c308438d849e24ca1bac3eb06c703dc43741e580aa081410f416d8896113407388e8818f143444040c58a7614f41ee405b89a613da007c1e5052203143f287eb03ca003c02d816d0486097c32e80c70589016e12181e511fa016a146c11d0139016e12186f313660a4433083c704862aac50a864f0efa232c02d413b89ae249a062c0c50fd5003e007813b0fd505b623387de8277090c0f282d905b62c5c57640c791fa006420c82911366198425085870a020474009828c818b090c563405b9522016c493400f93ee079414882cf018a003c3f28363158e1faa007c01903ca)) (q (ReplayFast.packedGroup 6 0x245417749ab90b6211c401884f102a21540f585d9051626aa698c66d02720b3c54a89251a6234e6269852b0e8a34de465867f1a6b11744194925924a2162699ca9509a634c429587450e96232c3c2867f102a2ff442c4d319052211c22e89249a5f1d143a588cb0f0a19fc32788589a5b001c05f84e1093534ae005835b06ae146c29e80210796349e6938d298216040c24d4d27800e00d448c80bf03ae127432281369a4b112c51dc0d7017d0fc61f88a3b0062001c46c80bf01ae2c02498c201126134563e88a370f910fc668a83f107f613da691c8111096215c690c1eb0bb2162c4fe4d1f88ba214268ec41f1059346e3f98d1988c61eb268aca3b09be345268bc41f0fe93456018800b000e344e24d80bf004203541ab8d1186f613e2687c7ef1a1e2a543a489910a563422687c7a10cfd34363a489911a1634224bfc7a10e9226446848d0b104625fc4264d0b952a341a684c83f10360d9c4be4d078a5629340a187d09477137c51d4d059096210c52688569a07093c4404a3b947610b467c849699ff2a54676892510be2a5467f49259096210c42b8b51124a2932680c895149d33fe327877f0efa1d1c465852b19fb2a4c33e4a3b89be28ec67f800b0aa633f41ab4cff89be002c1ae8cfd87a213da676c85b10b2211c52c89850fb128ee10980331476236413d8ced0a3614f46794cfb90aa328c4244cf79046118c3df47318e622092679c163026d2a562828a949477137c6778a3b00160d5c67983cb178e1802676cced11b233dc2498cf987e213da67bcced085a33c626f849699db137c51d82c700162f1c3008cec99d3192c323471f905220cc415871f105928ee1098033001613a451d864919d2146c2aa853d0c8e058c216813706ae09ec1e5849a99d313a451d864919d210b424b83fd0d1933a600584e906ba0b1c1e88ce919d928ee678853d0a3613a4109803302c604dc13d849b09320ff451d4cf588c21f22679c00b06ae0f2c1e8836d080933c6274855919df0dec27b4ced892e10b41ae835b07a20de42024ceb89c603f427c4ce9914213da673c0b501c60a0a62fc4b1174504065e18c5e808f0404023808499cb008401182ca99c7005404e494f929e300a5f5c43317d533863ac875099bf05742f4854c99bb0f441eb850095df14345774b89857e2e2266dc42d11b2276424e4cd9897610b4573866d0b66238c06c80e311b212744ec844e989b18b40e78c4c99af18ec5318a1f1681335601780310c09334e20c84fe951b08243b840a381462a32668c2491559333e2c3857f14d533362c58b16999726ec2c4862496470a446118b2304d5332614c82fa998f106c2804cc583a618b2450c40302162282661c62f0c5206bc0fb4cc183d627f265fc0df023d32f60128355088d32ee20d84f8997306ac0fc4cb7851e112a65ac8df0db91d9611982310eca03146564cb3802a026a658c14d177e151a633c4e318cd025e08e80968bdb0f6c2f6831301c200940d4828104fa03e410a84b5018117b61ed81af004a036c5cc827f039e084c0fc85ad032117ae2f685ea995f01bc1184cad856e0ad401241c183821262595c42d12d2070624b80b5074a00920cdc2990e1e1e4c3d08aeb05f621d44b7819b038203345954cab8562191433781a9170a013c141424b8f56092c3ee443f8a0210fc27b4ca991c614e407184508b87259c2e1866f0cda329e266878a91a326ec4688774994b0ae431f822f0cde24a40d983db0b9d328e2f386a912f12fde2638a1e976319c433685c38b861e2a5c0c7410a0a239a5b3c14b0a8d071e3bf877d11ba232c5b38bf71702178c0e34b8185b62d2c5c086bf17612fde3be88cb16ce1dfc46e8b4b0cfe23ec26c86bf10de2fdc5d84c9f8c7a327c2fd85f9006a27ce17389f29943004c1c14189831200d264fc63d14761a3c64ec10b09ca0b9401a46f3847e1bcc4364c9b8f1619c2434c50d10d1326632280750469325e15382a50049325615982b10049324e159867099232e944b382b113dd323e1578670991b08bc4ce823497d306845f44c8b830209f2644c239046629da643c5f5190b17dc01a4c8380ce112a5c2c28304fa040c5c24c81828a22d40d0821c98ff12f425c802498fb01cc06f80e1110219142254c7b840208fc4344be58a0e2f920f2c23d03c931e63c5866f18ef06cc11a4c758c7618f46344c7389f613fc1e9841a8e4f06d40d9823682bf01bc1278a3e80af1c8c39287270d7e1ad40af80570d3d31c643d857e9443042c5104c6f8b0615f40ec818e98d715f4635858098db18ec343857c98d7147c0eb818e96fb2df43364c6986a62bfc2a0854513c60f6c0d980248753002c1d4819098cf0e9401284b7015e1262632c213001930e60808c3898c704e40db4c618b161f4262fc0b5050531760858c4498b70a2c57b4c59823a13fa370c1c301e71b8435940a988fe11ec07980a898af07d418b4c55820e0142603c013180d314e20d84f698a3045427d4c4f82ca1f4a626c1a303ed312e279811b143e18b2624c9bf127e2fb222cc6b30dc205da07ac4dd0cfe03d422c4883875a0e9405a80bd004a220c0064c478bce1f42622c4df0069310e5f68c41927e2cda61fc55708322b1c27b825500261e5c1c3832512b130f61b3893c9877155c1c04c39808e02fa61bc7cf12de202a61ac5050a4d) (ReplayFast.packedGroup 6 0x35fc6c5c347001935fe6c8810b1462027c5a085311a6236046c54c83978608d25a0cb411a8e28c46c88c8317ba027c1258d7f068a00326bfcb43114235fa6b4c9911271320e5a0842d1462027c12581df05be35a46bf8b4306f6320c225806b087d364e23287c09b2328c404f824b1b1f2fac6c6c88d001934a63438646968328c404f824b058e34a45918b411ad2362e6bf8d89880600d26bfc57d0b02190413d849c9ad3077c433800c9683125c24d864104f6160a518c09f168214c4698824b146231ae5308bb69463027c5a085311a62092c5f58c6b001a10d4518803498d7040c00684350931318e6c08c6306ad2d065a0824b013e31ac6a382f50496027c6358d471ab713846acc42d1ab612625a0c24b013e31ac21681df03ae074c5d4886716820e94006837b1906112c036806b004a054c0db8d57087d352e42188591a96215a635c2c71a522ea401a8bab092e29842018bdf004631aa631c02318dd2ea60ef8a7518d52c0605e800c872307ac2ec858b0721027e1258b010a7a027c6318d69188a22345d48cf9911a358424b4c638066075c0e98bab13b22c8c24e800d04e202d41a58d7e97bb00d41fd8b23886a2f7204fc66d1ad2357c04f499f8422267a04fccf91ab235a4580853d04960b3c17a80331756276463185511b1218fc24e809f14760bfc5914d89922a361e6a787ee96472c8c6a7c7c31a6f231c3ed4b239006216c3ec8d7104022c8a631ccf90c96318a687ca790031318e67c8b0104960b3c68784d318c61fbc6b38a7b0cfd318e1258b011ab233e46878d6905ea00cc4ec8bab0a7a318c2b0837b06a232b46a78d8698c733e46b482f5006627641258bab1ab22c0429e82cf0aa6318c6c382391a6d361e11b8a3b0939343e5d58d0e80331ffc00c88589b0b35cc50bc45d142d35de6bb88329b030f2c19383569a1f14c46874cf99602092c2988bab1b021a2424b8cf913b1360e65682349b0313846874d7f836e00926accd5905dd35f622e88069af720c422d88229af3116c40e4d7788b620926bac901156d241e2698d3508ba1fd448388069a6f134c6b9864f1a6e1df26b9c859109620845a88367132625f26b8c84f0b1621526acc4e11ab1205e40b8d6f88c61eca6b6c4650f5935ae4028a37101d35a601889d91a51359e41787ff10961f54100841f150314345408b509acb354c4194d6396a220326acc24b1756126424b810313b234be01982ec9a1f191c24c8497009a3582580c24b1a5e10b46a38b0119b602f46b084971a1e0b7c6224d0f9a5e10b4580824b19b602f46b0849709a609c405a827b1a8e0b3c19c8d5905e6074c0068345069200940db81391a1d35661748d589ac30c9c0064c3d904a118442c4a59908e216c4128a591879357e66d8d5d94762dda6adca3b089534ce2f3884c960334bc66d810314762c02697c24b1ab634cc1638d29188a0b1c4468ba9092d34166978a4f0cfe1e84480864f1a09356e1258d33058e34a417a82c71ab300d42748bab092d355e18085009aab2e3c3394d338cda34ca6a9c45d10b134ce163824b1756125c26982cf0672354c2708d329477010451d4d5383a6077c685862c9aa310d40064d4f86061402374c845109a1ba44294a3d947a19826a6c85b102a2964527886b17d9352e0b288509a4b11744184a4f949e216a3c1c35b06be00243c14d0b86f60f441af4c6383a6077c6568b0787a218b248cc45d105123ce22e882a8593008401182c887e30de4192835a84970fc448c8d47006a2c1c4798d25049523ce28d853d1a79092e58383f11232351c01a82e919b609c4339842d13b2125c26980b503a6075c0ef82cf0672092c4798c6299ff202c14c87ce98c71fb43f7867f0fca1e843a48d0a91e7002c479855d069e009447ac147036d23ce2ab862d07a20d62125cb071232336c1388673085a0fc44ec849709a602d46a3803505d20b7c0e981d7059e0ce4492824b17aa23cc19c834f004a318c67f48f386722184492424b849623d442d424b849634ac697877d11e6293a47ac8f51a552c1e1f889191a8e2c1c01a4d218fba1f6c3f3828b1a41352641084630f79351e085810312d135160f5880a9a87046c0124d41823a2f5a69fc4611049349e51e8d2710892c1e5838d258a3e34c2583c02f123210b40038d2519b524661f8800b160e246428d853d180234f401a80bb0216126c4ec83a5031a0d5c2bf85530c0d34f610981db1a03061c09b4c0185d20bac01a4919960e084c1f8800b059e0ce41ae82c706b6008c1e88bc709ee042c01a8919030e0ba46808557180234ee2698d33952a1fbc3f2867f0f421d242938a3d1a4f21342c488529a03042c01a82e905be061c48c82131a02300660e8d27180134b622f87bc9a57092c3274d278c8219cc138849c9a030b3c5e3892509a6084c6998139026e190424e82711a0219fc3d0890114f2193c11c822e9a03216c6808ceb97fa2052583c00b000e33ac320853106ba0b1c0108b07092d33ae1f88d2b06f634b429e85550aa6349c4ec8d3119d600d2698c1df03ae15fa693c2cf1a4e34c4269810b006a24640eb8137041e13843f7867f0f42240453c87ff003300643ea4d31893602bc01a891903ae04dc32284969a5b0fc4005833906ba0b1c69480211a4e008c0038035017e077c24d857d1a5a127431e8d3102ae)))) (q (q (ReplayFast.packedGroup 6 0x362626f840499fb349c67e87ec9a770b3c3ab8025016a34ec24f4c838866371c3248dc094a7027c1eb803f14a614c429e8dac94a7027c4dac3d709620d7213cca950f261e543a4875d0a4e20fc529884084df083464140d38aa2155c1ac403f807e034c29e804d08662c54664832b064e027c1eb89b5096e00946c4864b0c8e09e4137849f188a36e60eb81d3036d362621982e905c6371c24f827b04e207ec0db4d298b16203a4dac0d30a7a013401f8433162a33241928327013e0f5c25b80251b7210cc24f827b04e206dc3138dc481a7013401f8b151b7626d40694b1586560c9c21985831a62219c13d849f02163622069c09f096a013401f84331992027c6858dbb06560c9419384a1059e0ce46938b151a522a5467e8a3110a6034c42d4b419086212c2838b409a5310cc24f827905d200d469484049b9720a422e88429b93149c3a587470f2a1da4308885312e2212258acb151b8f0ba427480349b83127c13c86469b77027c2588dba9b7f06142c14dbb9b7612d404f4dbb809a00fc19383251a1636ec19584331b7e370424f4dc5836e331430f8dc3880a00d26e0c27919d136fe026803f064e0c946858dbb013e0cac19c810b162a34c443385f500692c5608584df162a00d26ddc2e905d600d427485f9080900fe04f84b1007d34e61798cc9821634e2641c21302a504361068c82807f027c02683d712b2256c298853d06fa0dec2a9810d096e009401f824b9a6206142bf85830756181a01fc4b5096e1284167824b0fd61fb453c8cc90efe1df446e88cb0cbe36ac6b8867f09a6366c6dd811d007d36ee23587aa9b6331ac42b424b841a2f0c5e28db1046a366c1254db5820e00d26d9c7e70b161fa2664cc6b14f21dfc3be88dd119636a432f896f1ac635c2472c2b115cd043604f895912b6154c1bd853d0a6201341eb82e905c607ec08684b7004a061413b857f0b061a1c2448936821b0f5c25084e1096a0b8c16788e509fe04343f68c6b14ee29e43bf878711ba1ab46d48cc9101a26e44074c6b9096214440887d51287162c2ec8b1684ef09dc13781b691cb0b8c1068bc3178a08d4125c25d011e13fa026c09f07ae250c298853d009a34c41258dad11c9092e0058c6b0495239602689430a62027c1eb88e50912160c5d581831b6d239604f84b1013e239402689430a62256c2a9864b05de00626bfc4850afa100c30348e5809a250c298853d013e0f5c6bf824b11ca36b62588b129aff1214345857c91cb01344a1853d0a62027c1eb84a1049612dc25884b5004a256c1be837b11ca10d4244858303060032472cd311b5a239408380fd05ce096404d8d970fda35fc3c98c6d08ba1fd44d987ca98db1ffc4d987d491cb34c4472864718da0eac01a4dad9aa60bb462c8cad1b3608bc11b821100f1354e07e84fe91cb272c4728034849710cc12542ef8c8e29246a9424b80120eb4125404d928614f404f83d7009a042c6d98347069a36d46dd855109be12dc01a802503ae074c0db8dad195a0bba6dec7d912da1f026ddc9431b660d1c026809f0ac2042c6dcc4df09de331401a4db7896e00926dac4e1009936ce04f84b1009a027c4a1853d0a620f5c4ad8b130aa613846d8801980fe117400c4db1890633a46d7c20f1aa70844006404d813e013400484331aa536b603f8d7708b61fcc46387c89b5720ac5a888329b531f4c4dc87d09b4f20bc22d882085ff0bfc65680791b4b093c1174da38fea368622d87f29b3f03940738234809b027c258804c85eb00c417a4d159a2a1f4a5d4c84d104628dc429404d928614f4298809f12b60dec2a9804d07ae0bbc5d48d9b1b0e32b411780431911366e18184fe97530bbc6c382ff17523226107800c860304dc006407f8fea20cc46387ca809b12d41eb8b1309420b3c19c84b7009a014c03f841d086a01e462c8c890fda0c043ff8d9185162042180c7ed191227944318d7f0c9e1e4c3bf89b90e561104416407f9a7228ec24f89d907fa00cc17684ff0d1a047418183010c7e08bc03f4c899a8e198c3c987990e5a1ab4220882d105e3344403404d87ae12dc01284a10fda013432287eb1912366c143823508ba3642026cd390fda01341768d9d89fe34b608e87b38f6634b441747b388ca11743d9404d9a7200cc0eb81d305ca27640db849f050e0b1405f804d1b3608e41194d9b8cc635fc3c94d918f860a443fa4ba984220bfa4a1c943013e36442428ba9021612c41eb895917be002c53080349b23027c2588d909b330a4414587c69b2f217c12388109b2b1fe436e880a9aff240432787ea9287027c2588942998b077c66242f580660bd26a9c327049528c66938a308497092c24f4d398062040c4ec849e9683210c42b896b10a1250e04f84b5013e0f5c1af89591a160b1c19c8b411b2a042c62284d309420b3c58a85570fde2a546bf885312861ba258ac4d3059e2c54422884d10b6215c2838ca31a0a059c69c4b1583a6077c26984a1059e18b4693871f0cbe2c546a94d95813e364616389590012092c219849e9aff349c1678cfd952a33f26a3c83108ba215a67ec65f0f261e343a488cb149e149c67e4b418012092c21984e1093d28c63a388dd0cbe1ba2125c0db020602fa04fc24b013e28c45a085311a6235fc1a68d471b1a2f740064d7f813e2d042988d311462092c6c8810b17ba) (q (ReplayFast.packedGroup 6 0x15441648d871c27272c7058235086a3762708c03f138a0122707c4630f51383640284630f5d382e11a822f04a601e24e5c645093a2cd44e549c58c922712704c6ad153d381e4bc884a9883310436e4e058dba24fc4df4cb5996a2ff2701c45d0fe937be3318d991bde1f12700c9e51751012602487eb096237fe22e87e09aeb35d43c949e58cc6197c4f2858b0ffa1b744074dfd8f2624046fdc8630c9d37e64fc87da809319b40244df788c21fca12ccb3715be19ea024c2590092154c6eac8610fd5371631383149b4b11946e24d23819a0bf2631c7ff1ae62bf600787d4943719fc2f38c82920f241c6fd404998c62bf450d8259009215821bec4f709a6218c48840498fde0d4429e8d231a9e32b41be8085010601246d2437d86a61fbc6a7837d0f6604746ea4d2386a633bc3f5886309a6359468a89111a4621426c8c7fd118e1f4a630cc610fa5348e69187ff1b22215a631c25918c62bf401889d90aa637e46fb4dfb8ffe37ec6b94df7806227646fb4dfb85a62042631cafd18c537e62168b349bef0d5c1e88d1298c7318c2b04df5883e20ca642cde10cf5318e1bd803113b2344a57ecdf504b214c46318c8515f937962798312990b10b458e8c850896379401a4df584b2318c1aa8afd09c625a413b80f91be7187427e4c6384b22bf42a985311b020d5c631857d0b060f442fa81891a27138c357849a95fb2bf42b04d0f80e232da58ec3ab163932260f781b695fb09641a98a1b0a622bf432586471912084400c4c899912006257ecd0f06f62bf412c83530a7a14c432284351aa2356c1d584df1a25356e0c48d5a9a1f286c12c853119de134c27184df0c9637cc3238daf1a1e1df44658a5a9be7123c6f8cde300692c661d58b189bd71f6411f8814859706b4165407f88ba01fa52dca5b0fdd374667884e31ba21262678c3ab19e1356e2bf8bd106012bf62718afc9a23126424e84e913b1286e6ad84eb143610b421a8d1106f613e408987b282f309b413581c502f134461ab8d8100420f446f34cbb86ce153a50dcd5b09d6126450d83cb04b237ac07c80311a220d4c65d4d119a2236026f5c4eb006200fc348863d143612641e589d90be609da6adcd5b1bd5370601a80b31b8200926f7c2990fe137b62f98692944f03645134deb807e13846f5863d0d2137ae270849719de36025c3c0e3170d37a6059800c9483276452084e90d25379e2718dd695ab20a456a88309bcb378c1d28c390afe05fc6ed4de38afa07642c14de18bba1fa26eecc3900193746017860704ed37062ff817f0afd36ee05c800c9b7305943f44d5d82ca203a56ac1651059294e2708496813f357404f4a4187fa276212cc55b148209645298bfa84b3290412c8641085a25641ae835b058e008c2be858318de17d46f0818884b326d412c8ad5166a2d0c6cbc1150dd5350e148826c95ab29046438a410abe0dec12c8ad5069e1bac0778d429873147c0c4857e95ab0d7416380230afa160428f827b031d09664da8258933b3764225457b966a0e9413b857789c625a213bc0af01722b5212cc2771482157c1be82590af62cd4163857708962674271849901ae010461c80f90136192c17780768af70964520855f0af60d3c6dd844a8af70b1c59a42599482321c520855f04ee0df401f8259069e112c6ec83ab1bba147c2bd8dc1006a058401281f103c109663f6835d058e008424b849d1bb215f426989cb1872140c28f8dd11aca096456b8a5b01321e843cf8d970d8a36e468b4de189c633ba6efc85f122136ee2718dba9bbb15fc0c48ddb02fe00d26edc06b00492b5656a80249bb3125c6e3849c9b77126442e804115ab2b54006427784ee36ea6e8c35d058e008c164849d02a228ec11a4dc180420d74225806b80d600326ddc4e119f92b5e4ef87c294830ce44c98dbb085a10d44ac835d06b6342c163837d0cda00846eb84d314821fac3f78dc115ae08e46e8809a9baf126c35780be9bab093c04d4dbb9b76374e529866c9b8f041451d4dbb93260ce46dd84d309c6371c1be87eb0fde2b5c6e0823917ae374608e8a5b0fda1e846e7c7491495373608e86ea9a0b341411c823710bd3416682864f19061df44658a029b8f36ec4da8d5d06b5371623087b095af2b5c3274d5d89be27642718d5d093937063f58ad714da193a5abcb570f852b5e3bf874714961fb23b7c09d0ede2b5c04c4a4f908e213c42d8a4f10d625c2525c7e50fce29ac5254dbb936a125c04f82c69b73244c51c4d958ff20b4c4054cfd96860d641eb8496999320041698812924b1ffc40882d31249320e3fd82d310192c560a187d694a712ec4ac49938abe09de1bd827684f707cc316427789c226d427b409f892e356401889d8809b3654331897113c900fe167809f07ae013401f8a53001210cc193832506562c546648cfd0a7a0d1c2a88c830c0236dc13b803505e60a9426f849f080a09ec20381b703c6264c3f74dad903e118c3dd49939a2a19f44c98dac9a2b177468a4dad8cfa1e8c3b68613103e24ec4244d158bce212245bcd15116e36a213bc01509420b3c0e98db904ee0a1c13882b10c8e127c32884d309e2021404d8cf70cc61e34465867f0fdd33f604f84b119f934ee128823099fb01345298b15086633241958327007e027c1eb833906be155c2198c831a7612841678a7d19f9) (ReplayFast.packedGroup 6 0x14c40fd813506da012401f861f0aa623bc1e584931b020c045dd88ef09260a140c289d5004923be24e82750b05187e29e853103f604d41b68049007e15841bd8351163a187c6af849311de0c06109830091df23bc31f8285030a009406f8500925f0424028461f89d6187c006821314a5187e2758215017a2bb45ee41fb83f604d4024836d0382061424c80bb092e0eac01f855b14ce09f4497826f0c3e06da533c88d113206c4006851f14a729c4533803483f7012409a836d03820614298857f0a7a125c1d5803f14a609f40db861f03aa181c4f481fa94a704d4024836d092e0eac24c80bb03820614298857f17a214f4446889907e2003209ace2300922e9c09a4993908e213c4bd885a826b264c52982c900920db47138ac1166a3544109803f0abe2c5413e812f0e4204d470d4b15952a33b42698339050e372c549ca93162a212c4bd88569b972b0424e80b506720a94012834f050e1fb43f3897b1b95389e0248d510426294c1b6803f067234440c0827d050e0ac47134b15956e1dfc3a38a951526341c58a852a9c4f1f943f6897b0fcd389613e8c45830e31124c9ca53132509ee2fd827a9c47294c2ad427984f228f2710c46b0f81387e230881c94a701241b685311aa2084c3238a530c95386e26f8d009a23125c24c83cb016a0092529c04906da35445298d11016a14c4109853d079627640128033030233ca6a8c36d009233e4677cac1183b2c8c00648ef9776191a3b2c025056219ca2edc9890bb623ba1f8c181026d0db6024842d086a0db41638dd107e112464dd87e887e3307421a836d085a1d941ad8557001a18041f882c71a161914024803f07da362401a8187050a12446774c1d8eca00fc4e2436d885a1d9421a80490aaa36046e886410eca10b429e8b1307a215541b68d810aa2012401f8d51138a180432283ed1b1200d40c38c1d050922962c588a514211d9602487651c3e10b41ae80230592055c1638d0b1aa20fb432286411c35387e3b2855a9c3b24ec3ef47658a7a10d43b2800d009210b46c083ed06ae0f4432286410ac2386e27b84df1c31307624884f6940f0a645084765886a00343228049007e33bc26f84e30922227401a4301831a0a12164c049007e0834164830107ae111463f8bc3140e0432180c2c90eca2ddc0368075007e10b45ea8049183a0c045a1835919fa2cd401183d109be386c0a881bb087d386e1068035030e09f4151843e983b0834298853d06aa191c3288bc4933b08341518d028ecb0b24024803f085a112c3b2855f085a112c0368075060308341a783008ecb01b403a820d06aa0c065e180250eca09f2164c049007e0b241eb895912b62f0c4d480bd13390b26024803f05920c041ae835b1a160fc40118e170aae30726f3c5d9131530765918c1d041a27141f6800d178e2a543008d89006a061c13e8287054638440fe8d1503c205642a687ed0ea2237451e497b92f62932549c84310162a4c6f34e19806a340453381d10c59385e6ff87ea9c2b303c36043ed8176138c24d4301809200fc1648b23041a14c429e83ed0aa21554589802107a2382c1438b23183a08346e88e17093a09d470a81590601385e1b689c50c023624143820d09ee138c70a81591a022eaa70ac9cb0fcd384e3d0899112f1272e3f489cb0fd9384642d88551ba720544278d71198317646604d019a0200d21f6c049041a00fc1648dd31646154c1ab83ed07a214c427b84df09c6003401a8187050a12446744de7849224421f6c55306ae0f446eb438d841a0a8c1c683ec9baf138427b4dd3809200fc1648b23133a15826e8cbc70019357e2be8de30c0d333642b883108ce208a4e5ca110f262644063499d8a7a08341a88bc3021a09f44d4885d0ecb060400642c9841a0f2c1638bc30a7a09f44d4810d017a21740c08d60809304cc6e98048842f10b44ce412d8c7e194410b81b104610126024812d16ee04cc4da842d0592155c3b242c9825a2ddc09989b5085a0b243b2cb431bb10b267088d87025a0d3c0248b77007e01d401282c904a232b448a830f0c7e06ac11742c9825a2ddc03a842d026626d45ea837b087d04b6096804902660d6c2ab8e111b0d04b6024813306b6155c1ae802300420b1c68589591c2200fc3b282c91396384c09681508ecb094448a8cef0c7a18fc6ec849d0eca001c52849cb92b20b1c1ae802300420b240fe8e1302a204ac09480070b06379c6eb860109be078401a41338266336409980490aaa256c3364133939612c409942178c7e1944119413393960d5421680490aaa15442988e111abe04cc04f842d163a106c280811d1c2d04ce6af89cb06aa01242aa85510a7a14c470881330fda1fbc70a82168f8b10b46ec8cdb13b20b160188a3a842f200c3fe87c50fe21fec2ee8ccc826710b458e82c5089637440218217026615fc30381d5036e00940388e178fde346c70ac8c70f8537462168b1d0896106c2168b1d1ba2140406e811f00ce356c0064d5f93960d54024853d1abe0944656822f0c7e24526afc9cb085a01242a885311c2238544cb842d166a357a4cbcde3163a265a70ac0490aa215544e583551c2a27640188d5e9c2b10b41d5841b08962f5403a843e9397012429e85311c222c4c01085551b02256c2a8853d1c2a361c2aa8d81139614f412882331bb218f448a4e158042))) (q (q (ReplayFast.packedGroup 6 0x7440a9809f090a134c2508339136a0cac51e8de3149e2a5452b8a310f3d074602485550a62054c04f848509a60f5c250803f096212dc26f84e309e20d5c0128d5f006a002c6bb860114ae1e843cf899111ba266470081ef062605840d381e082a7027c024855107ae155c258835e8093027c25a821702a6134c04f84a1067213840e880490e3e11745a0404983a209e402441d1813e0f5c25b802509e213bc51e821702a6128401f833903e218b42eb81d10696138427184d31a8e293c33d879f11ba0134331828711310d2e10b809f07ae074451e84ef096e00940f8862d03b2054c243803f06721ae414082ab132507460248a3d013e13bc1eb84b7004a07c431681d902a61384278821709a6128401f853d068e06dc0e886e91a8e241c3c6898e83a3027c1eb84b7004a012451e81f109de18b40ec853d036e0d1c2eb815309c2134c2ac82ab03a230f210bc4b1013d054e024832b013e12146f18a3c8093027c01f804907ae121c5d7848309620d745de83d081a7084c0c08284813f034c21983270cda125c0a9821701a60c9c1958135013e0c9c21980090696342c528434b947a0c9c2198009068e0d2c019841b14a3127452880d50a01027e219809e947b137c2718034944f35ac4064a1b905a117c3dd497b841a0a8c128878282a7034c193832b026a00fc0a9821712f610cc1938b3509be00d44e2849d016a134c4cc89cd8fde272e3f28db90fd926660058347069618046bb8161004a295c68a817d0f421e8c0f089910eda078c5d487e90c2225fe2c587e692f70d341a2855c8f0709f40e7830e8ab314f41a5836d992e0db40124273944e294210bc66d01a6054c13984e30aae15441938433042e1e0c24e4217864e085a1a4c45b08be1ec2139c0d309c6137c01a8153064e10cc24e80b504e600fc4e2832b1bc615442ab84d300160ce42ac84f306920d7c011815112fe2664106827d050e1f943f0845b103a25ec4114999859a264c13e497f952a07cc0dd862d1aee175c4bf867a93272a540ff87ed0fca341c3f08c090e890d2600483390692112c01281f102fa18b42eb8993023e2f543f68a591a1a26624c9cc97181a18fc13e4559864e10cc24e80b509c6137c01a85510ab2342c28049258cf6179c3f3455980160d24280802502c2189c30e8a2282a7034c1938433092e034c19384330012054c2ac849d166a3552483c8cb0d9e35da374c4df09c600d40f984d311320c5465682391aee1ba448888ef8bce2da2374c7ff15fa359a2acc4e101a60c9c219849d02a6002452880d5065604d401f86e911de15641bd850091df00fc0698153064e0cac09a86e9086612740048a5101aa007c59a8b8f1bb2134c0058339113223bc0a88d05124923be6a688029133137c0f383128dd300241938433093a294406a8021068e1ba426f8cc68dd30d341a38009064e10cc24e8a5101aa2cd45c784df006a187c4838d768d9f286c33d461f83e60c4a0a9c0d3064e10cc24e80b502a6187c36783430dd215623b2c1430f951ba65d381528d9f034c1938433093a02d43b281528c3f0d2c3b2415389c2054a2bccbc304f90f2e152836d82fa32220a9c15301a60c9c195813509a60ce41b68559068a1c7c22e8d4a86db034c0a98279868e1582139c1cf04f1054e06983270866127459a8273016a00fc0a9820d0abe0d0c0128bc304fa05f40d1803507ea100c316415381a60c9c219849d166a0cac09a8273016a134c005833909be00d42af8343068a00940a98d6502fa07c40db8287192e2a4a13cc17d03b22c1c0124273816a10cc29e834b004a137c01a817d03e206dc13981fb8c960f420e8cddf0cf6212c41087a10a1a35a209ac433166a2c746f840d3826a0db4024833903f615e414381d1092e126467c8d1111320e2c1e589d904ea0ac40d880d30066187c69382790fd9187e2988cf283a319b4024857906da07ec560849d04e62cd409a81d10c9213a401a83d106b60a1c19c87ed147a373c3c943d18a62191a1adc64913c10746024836d026a15e40fd8ac1093a09cc01f828719de09d4269833906b6074454a89931a2a19ec3d0879f0e92237451e86e883a3134c14385310a7a1554323813719e619440ac81d107a2325c18a8355023a205c4e5857b88be1ee21e8ccfb1c222cbc70987e686b707ec02482c906da04d42bc8cef1582127413980b5166a2c8c2a8855701a60d6c01183d1059a055c26f8e190c762a1c2bd457983f60db4024803f0af233e46888213191515ee03b844a8af32b0459a8c1d042638920fdc36d009207ec2bc888d092e12640e08899017606c41d5800d0a3e356a2bcc66d03f600fc02489cd183a15e401f8049139a0db416483cb092615ec1638c9708962eec07186cf0c8d15e601f8049139a04d41b682c90a6215544778d8117760f2c2498285126e325c0c286cf01c605b20fdc049007e28046c6803f00922804529413594ce00fc024813503f6273430f836d0af127365e38493060115e62bc8c1d0af7190c24989cc8af323bc16388ef09262eec142818b0af200342bd8bdc94cf04d4024803f14ce28061098a0094cf07ec024803f14a524be477849306022eec142818503160094071800d125e2f724eac9d51abd187e29e853103f604d4024803f0c3e294c109818d025e04da529cc1d13ab124c5dd827e8c3f) (ReplayFast.packedGroup 6 0x83468a8911047224cc1198d2b00ca2e7a452c20d1a2a2634452498f928219f24c6c5330a361464320820d131a08e45e28023032200324c6cd150c9e1df4465867d059e10345cf4907825200fc2a3814b1756083467448e598fe113a0c8c20d017a064444648a590a2215c4258b9f081a223416784a1141e19f2321c4a10716125a094c1331a2a0c2c09485030c862e7c05e840d050a09fc2698171050e295c3d0890114f2214442b88a51095103605e888d0d721aa2094c1330616158401f81290a8e1c8447280bb081923962a38721061623940a78213050a09f405a8487092605f464b841307b91ba60b8827c825304cc185803f025202ec2a38721081b034c10982848617345431387ea82531ba401f81330ac223940a782130e4209f414280d902fa00940a781290e421584300840d006a078418588ef8d5213ea206c03f081923963908d150c0206ac0d881490fd622de313827d0c8a085444cc16103c221ce01a887300191ba601f8546825f0a9409783f0881b10341ce86a907b9189e1678a7b0cf904ce09987ee81a71c84069814e826704cc3f54579820e189a099c1330a2e00fc2bc8547029608345d5864b126d189e07280508af304cc28b86e90c4e00fc28b8547074e1564390857f0b06175c46782cf006a15e405d8645050915e6390857900691c7e5de827c8dd317dc4c646a9896636da313c3ab0bea15f22bcc0bb01a6319a099c1330aa630f2099c13309a6154c01f85790c2b0e9c50b45799042212c2f386a912750e9e21683a68a63369c2ac85310ef91566327845d04861f2a298c8cb11de19ea099c13309eb10b401f83a78962111a163cb9f0a8e05340a582c710b9085e1d3803483a3217c55b877d1202232c0e84191893e0f345e1815993520a0c0eb8190826704cc4468553042e13dc20b841113ba02d40128159029a0e32246c0ef0049085e099888d0aa600fc10b8405041a00fc5cf86470a8e10cc245c14b0019101661e8da7156e1df4465885f120207443c28891065619e41abce1d0fcd085e446863b0c7a18fc2a38497093202d410b814d02960094163c3a10019085e390817d04fa0b3c6b9885f0c9e1df448088cb1aee07466b1867d188e2d440cd884c82fb06c41664133896612dc012855302660564106814d178a0e3405e89b70d7210446cd41598af20b3c6b987ef14ee193c3be88cb16a21f9a099c553199a00fc2a984b3096e00940998bc3029a2f142a382390a32146c0ac82cf1ae6193c3be88cb08ba36aa0accb01135104ce25081330f26189c61e86e90bce3872099c90102662adc1b38820826726444808ab7013e2162069c1b10501027e4be884a809310cc01a80bb093d00fe04f84b5007e04cc4e28159042e027c1eb80d306ba10cc0048d0b058e012424f84b706ad056610b809f07ae034c09981d106ba10cc6858bdf058e2de402484a1007e0ce424f84b7017600946df8601080a00d40be86011a4e2a545278a311a2a1d443b4854d02b207840f18dc90c222102241c5fb0d250d5e05f80f909fd04ce10b8e1681a7027c1eb8049042e034c0998433064e0d1c1ab81d10012127c06d80bf006203e4639437993ee1fba1abc0d302660d1c10b834b90c2369a0f8c61d09fd034e01f80d3138a07c2164c64509161ae20f8c1f1096a027a0f8c0d303e214c410b8049013e0f5c01f835706f60d1c1648379096e0d2c012437989420de464b84b7004a27a462c827d04b6068c18743799a8e31ac6be8ab70efe23744b78da881a707c429e8531042e012404f83d7007e034c2aa8b131b0200242198325093e036c05d80251b7e122425a80db001201f43008025002a12840238379192e0db401a8405080e13d404a83131b5a078c241848d0c26185468a8d70891b1da446e89b9103a116c41544899786083470543798c02002c0b08009094201f41bc8405006a05f40f081e30fda22dc0fd87931322289c14c8e110fd234544bf89fc86f30054250840709ea02546d6837909070d244184379916e07ec3c9879513221db451382991c2234544bf860e81a7027c25a8049013e0f5c01f80d3004a02d4073827f0c8a084c10a8d61093d034e0f885310092027c01f835706f20dec1a3834b0c02034c2028489091a09e2069c03f013e14c40f88357068e0d2c164801f042e14f402483d7094226dc6a3848306da00d405d80d30019120e6358d7503f50d5e0f8856083f7198c32f8da90c4e0a6469441f1842e012404f83d7007e15442a981fb06ae1a440058baf0906058406d80bb006a00942fd81f1144507ee10b8049013e0f5c2a98d8106ae10cc24f80db004a07ec472855883f708340fd46e98ea2224446e8785156e1f544b788108c4f1f444b7880c8af307d464b8313061e047412d4559842e14c42a98d81013e0f5c02483570866127c06d80251b7e14f401f8d470ab215e42eb862711221e1455b8da68c4f189c49d8b631041189e479884a8af3027c1eb80490866127c06d802501760c94250803f0af2189c01a817d03c206dc0ac82870cc61e4c4c88901156e381c42c4627882236222bcc62703e2370a2acc3d7004a07d464b8d2d062513c6086820d034a15e2241c5f90d250d2e6df848d01a62eec35c432b95621f9a13cc49f01a61ae410a8d6083a315442ab835e82a7325c1404049809200fc4e2809f096a)) (q (ReplayFast.packedGroup 6 0x213c28685d900321f643c787850f0e1db444886ad154a18444d180c707820f842c3858d00ca0ee4401828718f608045aa8b4f063e2c2c168840b00ae20ca092c3e30a5d01fe00c84050196049415985170b66151c03f88510bba2d843ff88510b6620441dc89bf05a60f8c3d38e090fa901fe2028019056616cc28b85470196049403f85608a5f05343ab8b2c80ff16cc1dc8b4f00fe0f8e0d885b30a2e052c3c583a518dd0b1e2168b3c85671fac15980cb024a006416388e305822b9a163cd15096a19cc14382b90fb637e44fb87a70d5a1fa466887dc8567032c68a8125003225545ab88ff1bf104960658019080a01942c385b30a5e238c2e3853b0b92345405a84c105660b1c106855911e21a7414182cf1a7a05c4242803509be126c1c5812510962d441f1856c8a73262c40644858062138c4ee41259a2a04943cf87590ada23ca092c153024a295a163c01900ca238c15984c1016a032c2d982c70fd50f8e3ae87a2858f29dc53c877d119634544888153024b134c1678a130931032e00c85bd0909006600c87ee80b7145c1d6812517d6127c06d88c480331fac00c805b058e10143ed80cb0af10efe29d85b5177d032e29c87ed1bc21df4465878511221db43bf88dd0cfa19ec3f482d901962d1438d86610cbe183c1f18295077e2a4238dc7e90a2e161c2cf81290a8e05340a58c6f001a0e9401b802501861adc1de869f0dff143c2a545398fda1f6c29c85798c9e29b46ff854f885a219229ccd150efe1e143be88dd0eb21db44658a5702a61f9c3f48db30a1a28441f185788033016c1638561169e0062163c05b080a0b1c28b85ab0a7221642a78547029a052c63783a5004a188e2ac8d348a9f216c40185ab0a2e10143ec82010522151c42c87d9048604e44494539880a14e416385ab0a2e151c0a6805b029631bc1d6854e8ab310b42ac45bf9756270c006455980ea23922a7c00d086a0844674453980b60b1c2d585530c1610142ac885710421f543ff82010522145c2b18523001e16fc37a899106ce188c29c87d50ffe0804148867d0a9e1e7c0b388dd0dfa088c6368b1f0cc2033c370c3c71739188e37a888f117116fe37f87a104d219f40b889c88ab3016c16385ab0aa610146fb85590a2e14e42df4615852208041344559874e15622dfc8cf001e33d229cc5d70ef10b1e2a98c3d0aa60b1c5ae438d885a12c45ea42c7871a016c2a984050a72212c41087ff0bce14346b9893b0ea2224446e87590f4619ec26d84d30af21ffc33186610942161c1e38597152212b4417842d11aa113c24b806d058d15e6149829504c22b3c54845398aa61854202c539007d0e3602d855308e20e3442c880310b6213c3ec82010522090c585864f0efe237448987731366308c55d843b142a0f1c587438d98c60df653c877d11961f6c3e187e7001e2d4202dc0650a76016c2da88c5071a02d41068bc31b3e0a0c2ba837c871b019402d88c50b6e10143f58a790efa232c354838d0fdd14c60998c64871b02d464284d3013e037c477437d96461274322843305060bfe0c6800c813f070424d86450aea0a0a02dc05b080a019429d85390a5e14c404f837d0fd5027e17f85d100420f3c1ed8b23013e0e3217fc2a3041a008c00f81a90a6604cc17f82e105be10b40b183f110e50df62bc85d107b60f543f78d1506f915e6106802319620aac0d4823904fa0b3c3f7864f119a054e68a867c80b7101403285390a5e016c0a985308a670a94185c1a904f9054e30085870fde0c2c0a985d1079e0f6c299849709a6295c3d0890114f21faa299c7ed0c8a1fac68a8a790efe23743ac8661050e09f40b887e7035f14342b5415380460a940d781a9026609f40a98645042602ec44c4531880a158204fc42d088d016e20280650a7214bc12f8561013e345429885d107b60f546d8885f00b62442298c1af035206d4298409f90b2216c6f5809f0c9d14c630087ef061634543f5828104fa02ec10988b6880b019429d85ab0aa617042df85cd0c46188405a84050af214c4086887700ea0b3c6c24531992e02d4299810b05be14c463f88d9006914c626985308af31aa427b4533861e0c4c08b825a880b02d42028533041a2f0c0ac8a21188a0a0a299c4d30b0e14ca298c5311aed14ce3f5885f0c9e0cac3bf885b102a30843ec44058c421014106810d1b3e2e52202c0b50d5225a42024337866e003224ac5fb03e60782249c4e9112d123e476803488cf119c419406580ca121625a866c877312d4339432b90be0caa099c21517cd04a6219812480cb019428b813302522c641dc8d31176d0ee658c8d5f075a124c2478485074a0c0449789d48253019428b8133025210cc21a8dd1075612545d5818d060215fc6988606876b1c842bf4129807e04cc0328b090a2e04941da8dd102520e941d5818d029215fc0e080250c0e34c45cc43b5842a02f4206888d093e092c69883a5075600942bc8034825300fc0068125875a0cdc2be84011abd0196099806510b215845a78d34813f213c42a85d90a1a35c43bf878511ba1d643b688911372284452a856b0196153406883b90dc1019609984711a2a04a44838503114a134c52b87a10f3e1e8c4c887590eda0194428885710962e7c04f8ca30b1600dc2b4856b0c1e0f7c1da831d072e049438d406589a6295c3d089010a66) (ReplayFast.packedGroup 6 0xb3c34940cb84861dd2026c0d112320354001804d01960f0c068855f0b5212846928dfd12e1035606880d511e50f0e5c487571749034600184e118be157a065c003009a03540658ab70efe03442d484a10b26180a065c0cb142d03465d287570b8a29f2065c00309c2036402680d50fce097c21687e50b261fb4250849707162adc3bf875911ba1d1c54a8d0712ee163c5f280cb078603442b7819d0bd211222c9cab70efe23742c988dd12e21fb2301c84d0fa21a9c4064593986e2112026c003009a138425a85928bef00c401985f905da1a4a2c9c5930c7a0bc22c9c68d0c2e19b2026c0d50006164c2d484a10fda37f402645a98832375a2c9ca170006138421684b111aa317c24b8b43089e28ec08180f91be61a4a0b5c2e90656003206ac0d5000613840b5458d9b3219822bcc42d093228ec22741358a3a0eb409a43198c8202f448f813281ab15e42af803f000617cc2c68319004a03542c8c4e10d19035631e84e10832035427e458d8d5215e6001855f0be6138420c868d0c5a18ec3ce449585ca1252132c43304c9035606a8498898321ec26088890ce115c60c281328adb12fc64a866e8ab31e84341454f95122a62297c4bf0cd9119e0388b76873b0e741d0837088b313e41bd83a68033063409b4003800600642ad445781ba037c11841678966104c27b400382ce000c00c855f10b234d425886eb023a364a0b3c0190006211c282885919d61dfc3a38167074e359222acab9151a1a5a1f8c21307e10c8e1b483228893048c22c442384260a0a20ac1d704fd10360f985f718950fae24b89870935036625d896717f619b448789d701b2336c55e43e3823a32821dcca1f0bee29d21d9cc9705be0c4a1cbcc97041505ae310816a86fb0fa43594375874a2f1a1a0c215081a315401a433f82020e942c14101841a0404012432b8a3e084c538431f842a1032076c2d501d9000e00187ea852f2c6c4358296863731fc5954183830623d2001c0031bfe0c6c2d88621143e31fc28080dd16ed0c6e27a8dfe86330e9420a83dc85f71e2c33942d1924e2a4433f42b3895a2d32154cbc3041a082e13f827d016a082a14bc5a51821099628e8736849b05742f88c028443009408d88ee8417061401241cb8f0e1ab43bf88dd053a2fe433141c391ba1d1c2d18abf1869064e1508bf282d713dc2d886a88007000c3f341678672265401f4125834a307a076cbf5168d017e25a8bb0802f0f9c18d4003802e006402f8a950006092412680ed12ae1ebc22e838d100d03b654a80ed049a179c33d8ca30f42059c3a48be50a561efc19c854f1a4903b6076875100ed03b612684710e8e237407687bf071a3492076ca4d163625c44bb83c3087a01fe0688b0e80ef11544be401b8e8e23745ff40038bce0864238864f129e24443bf87850efa2244465897d16a20fac3ac815b02ba179c1ba801b0dc626fc22b80030e25006e07b83eb0eb20574016870705ba115c03b87128007000c00d8177159101de104826510e20c7444f40038e2a1b8c001405f80321f9200bc019152a182c03b865d00fe20fc3e889850286090c2c3864f007e1dfc3a389130a5604941e2882b067a005c406805f03262aec3ab87fb055219d202fc2430b521d7c3b086bb00be2c944b98220802f050c121864f0efe1d1c295833d130a0f143c288910d56072c3c386ad0efa232c48981c30bde005c16b80ec802f090c35f875f0b52005c640820502d503b65f485a90ebe1d8435f86bb01da0a5c17d41c38286090c327877f0e8e14ac19e878511221aac0e582430c9e1e144488b450a9615343be88cb0efe244433e83eb01ee0dd443884231621049625d8abd0ce6014c5f0407f80ee255c2f380770032377c269807f024310b425d82f080ff2adc3c2889112f21df44658b510392179c6ef897d07d61dfc3ac8747152a11c448c807f0f8e1f2c1ba8b4505a60cfc371871508461c4c001c20b00060e5c2b485710b26070a03fc60303920fac00789850286048203bc01900fe0bdc03b8845109a34cc3eb82430c9e24444a787850efa057444888cb05a225f203bc07f00322a542af8373056610dc092883f0fa226140a182430b0e168c327803f0efe1e143a389130d562244683877503961fec18c85d7085a10642588d970dd618b45d18449023604740f98bdd00ed0c66327877d11961e1444889110a9619f41ba83190e2e0d02168cb5107d603dc00787048567049447941d188323162092c37d14f21dfc3ac88dd14ee2a542f389110c4e134c3f289770b1e032c143856b0c8a1ba2090c3750a56164437187150632070c1cb889e81971d6446e89710c86229a03fc01908e22adc3be88cb0f0a22443bf875911ba1d1c0e88a950fca0cac4fb87e70fda341c6078be50cf2163c4bc897d12e225dc18c83c3033a0484453856b07d61a940bb4065804632c202bc5e70ff5006600c895500fe216400c8405102a015c28b85b300ca151c4018139024a1bcc3ec40c788ce209202bc07f109e216400c840500ae031c47185c90c45031e03f80cb10aa176440a80c7100615841b9850d10b200641dc82870f160ecc6fd87850f0e1db444886ad154a337c4d18cd107c2102c168887c818f01fc42c8019080a019447185c70a7617242ac810d106601bc710405780fe2054065885503d62164124856106e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa45bc2011a8522be20c8c3a9133147c5324017876e005a1d4c03307510c9e1938b90885706d421547a78b662b8a2efc5df10dd0bc601c8178808f000c02384b505e11c6e54a87128db30f3c2e74659959a1962178c2f10c7a194a32cc52f0b7a1d52321c14b1781011e02387e100062a7424dc45f0f55011e3f687db0fba000c24d80470c861b643f787e113ee1e9c11c86590c7a1c6c10382090fd217746248e051216167c2d084ad0d660da434b47a79bc227dc14589bf0f4e223e3568aad0fd11c6e4fb8de105162262387c7ef1a2a36cc62446d98c86000c44b8893114a346c0f1ce0d0e621f8420f824703c6223c3f386350bce1c6a0f1c2d305161c3c3c987a105f22fb433e81e30b0e1b62452c2530cb5227e3d6845f0fe9011e02386431b0d22664df8e050f3e128437e8ae08c43231c3f74047808e126a1f7c5170b5615042a18d8107dd011e0018643112e194c31d863d11320554023889f0c421c9e3938806913f005404a81190226173405f8541001236044ad8496913318f431d8499093e1aa46c085c10a81188656b87db1b321f843f787c30c421eaa44bc4190ca613fc27b863b0eae046435488b10b9a06ac31848938a2e16ac2a085431b0205340a58c6e911f1b1428687e69117052c45747b99bc62e2c2c1477584a61cd224dc49b0fd91be632d87b90ead18e631c86f90ee921f66cd840f0069126e24d87e48f6334740b28df48937126c00186530fd219240b287ee8937126c3f087b1187e09541a448778006194a439c45f0f6d1ec624d87e100061ec43dc886588b61f7a3dcc41919a613dc0498797070e0c944da47b180060d243abc41909fe13dc070811f0062301a394c6310c5e16c4304462185a61882040cb1f010209aa393c45f0f5d190e00189ce8c4308f402e89750335164e20f8b370acf2a243cf40798082035c03c449b8006196a1f5c2510cb508be573852f0f15000e001822f096a260c33681b507d60b0c22cc0df09f50fae4c184b515b6234c44d83d51a260faa1dfc8c7108d08be00184b5130619b43c583cf07aa344c310402980be222c1288adb057224a46528757128a06cc3938029045d04a62c488bc80cb16244c58567116900a602180788007116420283a70b26000c22c8555077e00a456b806502521fa455387e108be190c3d8406580062714324868d0bfa077c2aa806509351c4612087aa8c87107c22f836715de1ee230bc25518e600c45eb45bf918e35da22cc5bf08b216fc21684b1074e35645a18b348b7f00a42c987ed0fca2b5c3f487e10b32141420f87710e8a266c3e1449b85da122e07e8c72877f00a42c98d86861f214c2ee885a85eb21042ee884685df185c3df426587b6175202dc729106500a6014858f00b504a63248a850d1a03462b98c2c80b700a42c9805b0c8502ce68a85d9109d016e2c9855d085a000c1d3803f069e0d142ea81b50366267c006820f149219445df402980b6000c3248593005227143468c2d122a15ca014c05b000619240148555080a145c4e2868d0bfe17f41b7826500ca0bb424d82ef0a8e10d424540658c92219202dc003005215546bd805b000600a42aa85930fde1f7c3ed8d150fd225fc03287e68107118c3dc40658a1a28dc3a8889111ba1d643d18a1116e215aa02dc00300521554202859300b6020c0948823118a118c03287be8107000c2c980290aaa101402d8129118a019439880030aaa016c2028129118a01946d685b70d522fac2c385170fbe15540328d190bba15540328c490fba16fc128820f13cd0196129806f0232338a02dc0030a2e155400a84050c7a18fc328805b00ca0efc2a3814b18de0eac1d280d1004a00bc006845700d202cc5eb808300a104a628b85470252052c2df40d18c0e0342110c1ab035a08d2014c7ed0b2600a42e5803f05ea08843f242f5800619244e2868d19aa30b445683f70aba251465042218b2600a4001855d044236e44d5422184a224540b3863d0c7e0884656801f025a08bc0d5830f062e0bd408e811500f228ec0048710805300a43f2486b88b6206a432cba10069217e22d881e8053164c001885f0c92271448a868d0bae17fc17680fd09f613fc25084070fd21664014865e90bf164c6dc87ee8e2f192454287170d19164e2c9885e8edf01cc129876e90bf000c2ab87ff8fbe1f1e22d87e0820f155c00a8255023a026c27f8bd7020e37123bcc7df0ebf116c6b74593885a12c446a84fb0b26112a3aec81d0bce209238dc9910e351cde35e88910e3724e43ef47178bfa188a297c5c70a5d15be2b786928e0f12c424b46f384022bba001c0030fd51a960a685468cf3262c3e34573806234ba19bc40107fa0cda2b7c4b10add000e33c80030d4a37fa24dc8c50ae612dc24d46e98d52319c24b449b815e126a353c11909f11a965a7856081a3145c06846839872370400646798006156a33acbed0fb9190e2e584f488b312c446a862701f21162313c4b11ab1188e17282e70069188601083db07d5185e22f88308c0717ec17286928007000c3f545e985d60c7c00645a981f200d22c9c0f91475000e001855310c111262f985ab0891163e20283a68adf25a455e81031475112628b8d3101a315fc5c585468007000c3f5404d8516237437e8bed04d2161c59040038006013427080d1142e0f0e20c8d9c81ab) (q (ReplayFast.packedGroup 6 0x2d405e81251c1525e61438975941219fa446c63f0c76062c495448983661222242c0bb111a0fb42428499037219042bf41f783ee068c0d6827c92e718f45d7849892e3074c31749698ff2200c3fe8165100107be0f783b292cf09546a0401b80361f924b0c55d0ca5257e26089cc92b7162c4c54323864619c2442c841110a150204bc255012d255e670856892ab1f7c4a4c4630f5524e622f87bb8f7605943db48f1829a1222473c3ad17d61aa42158dbe908315140d98540879302ec1e483ec8937126c3f04049809202ec18f830100190126017803100910f2627c83c90909096625a898304b232541ea84f68cb3349c32c88408f9f1f643eb8c4f0f9d224e1ed85d090d717b4614485f816a1052412c51b184d105620a82828f6318c431481d503ed17a62f485808ebb34543f287c30fce1f7466587e88e1f1f943f385890fd116363f387dd0b1a1fa237fc9a519091a560da82cc86bf0f641af44c1898209622b6cbab09390dd61ba8bab0ad919e612a873486eb16d41ba465990162114660883e8c4b204c4c58852863302f43208319093e17a61d28bc2832300840c8422d8a8615141ec84890323007c2e840198a2e08340a5801880a308340c880bd14be056411680508b7f007c0a688b08b272f0c01280b502b116360f585da80df094c037456d8a2e16d41d28de31abe265c6bf839b093e02f46e8406f841a2f0c5e28231029a01bc01245499a721522297c547007e150a117c16b0d2a08bc01a44eb86d21bfa249c0b50509114e1758690864714bc64a42ff8c920d6c2498c01006a13ac54242d18c4a266a12cc56d0cd905ae0b58215017a2bb2117c0bb060200bc27585e900930eb4024416b8bfe062c0b5851d075a16120f1c67f0cf60b3c2eb832a83730eb417f405f8aaa196a014c04709c2017c01489cc81e72b54419405f8fc2011c26f805f10c9013602687da80bf155c1f7404d8f86017c11783230a1a078c02382d10fc2138428684df08a61fb41bc84d304b21e7c3ee86fd11ba18d458f85030dba2fb41458bf5009a12ac1348607037203cc5824453901a1c3c42641e3808e138426f8551114a0fbc44981e310990c8e229804709a60b4427084df0fc2163428b841f04b2116c3cf88dd0fd21c4c3ee87ed0fbe082410386dd17da2fd45a585550956161c35b85411abe1a7c19c838b0645163612c879f11ba1f743f68db317d9114e02384e109be154445283ef1126078c3f643ef8832196c3d28bd285a3011c27087ee80bf1f0c02384e109a60b4402f84b50cda2df42c387ef1a2a1fa422987dc85a3011c27082d113990c366ae880a85a31f8402384e109be138c26987ef0fba00d43f68c4308b6161c49787de84e719e43e9402992aa2584014408191e209cc3ed84e109be138c04085050a1a1f84168830d118e08642c9886b0aa20fbc2bd430d861a231a168c505108e35dc2aa858c8103138426f8219010212d44c1866d036a27ac16180df0b7e141428682d1198d16fe32c8bfb15290b4616886eb118d0b4642385b3109d020623884d309c2020410c85050a1a0b442df886b0aa20fbc6bc42d189a6138426f84e30c42143428282d1077e159c2c385ab109a310c4064567925e00d21dfc5050fc90b4601a8847109e16ac497427391e2138426f84e309a609cc68b8803006a0b443fa8da11a2e0c343fe85dd0cf61e844ef86c485a3200c3fa821905a212d43368671036a0b0c06f8da10b0e200c37585010ffa101c4d742d19b4208641df87fd0bba19ec16887a0877f1fc44008219125e161c43a879305a32b5c362427391e21384269820105a212d43368671036a0efc4aa896112ae234c36c83d907aa1f84139841f10be116c40e8513103509ce26f85011aae0c2432b863d07c612741b8800904e50efe1df8567118e37d22c6cbd90ca5153e12b865a877f12d433882190cda06d416180df0b0e080432c85ad077e1bac20f87130f3e116c40288250eba1a021dfc80716be20a2168c8f105a21fb2186c5930aae24ca168c4e309be1384269858d0fc20c3416887b1077e107c22d8d770a9e207a1dfc555077d1ec654e8291040208644638df511ce36f2168c2010f621dc4389878d0f3e26cc0c98c2307d212ac2cc82d110a90c362c687e10b260c3422d89390aa2155c40d4939869224ce20c891f80262f4a2c9c11d04aa241c2c9430d861a155c1a4430d8402107c22d87710e261e343cf89b30326308c1f484a10956161c18682d110490c3620c86eb061a2b1a2c9c01517ad16362388081083e080410c85930ee21c4c3c6879f08b6163401a8587123e24bc2b3c5670fdd24be2ab84191291247e4028b37104902061008807106620c41448c4105a6310c59b83c70f3e237437e808092170b94617490784aa2b1a2b3c56704b123d628b85ab1a61164e409859310b519662a88658861b0c3431848f3822613ea478c0470fd523be11d821e8a9f17742a745ed8bda282a0afc2b702bd02ce30580b291cb33644af4783971227b45d84341817a0d02007c677001d0f8e27983e2820f041c54e466b85be1e0a0acc20d02b104be109812e8bdb19ac2f648838aea220a46cc02318f1057e00f815e8d3b083434e47c585be25ea278c02309e1111622287c4919f084c68048cd8cd632a245ec50d19bd1e2610087888773007c1dc416b8bfe) (ReplayFast.packedGroup 6 0x7840fd41fd8a1a17642c58957146d07ee20889d90ade17ec2d484fa837306e40f7c42d09622ddc2228446837313840f081b9071a36920f0c8d5017610b425884970382105c20883b1042e0ba424141c18962375a0dcce1f0372118440f88050f921e3c46f8a06837313840908b5a8293146c0a48542834b238c01286730362150a0c3c31105960c520bec9f516f5059e3a7867082af2b643a04155841a043415581a5050504ce67f86588263145c634412580ce1132080c4630fbd02063248081020208bc2c885fd1801040632484e110ed027e21581b31269025e5a18581168614d42c240818c9210b404084e90d1a0ff43834081885a12c41d384e113b2125a03cc743058d017e4d2867a80b7024c0094051830a16c42bf4049804228ca023c415068100fe01484e1008e271417586490d1a22b447e82590092194c32b85550aae300420785fd09ee13fc2e584b7007e047c0498382809300a4270804705fe00a4024864912c1013612988b2809300a4270804709c2271417486490d1a194c202816318020fdc27b86a9009219045d5814907e101261fe8825093e02f45cf8336805319343ff8049010201343e1825100be00a2024c7ff00a2012456389070aae1064128893309be30fc6cd809e809301443ff8049041a06ec15182510f8a32e402f83170462049408e8079050501260288a2f0ffe012417082df00b600d426f840f09fe0474099405b85be017c62e82df05c221f2024c0510ffe21ac08080490b96016c26f84e3006a055c31f8097025e00fc328866b192e12cc1ee8501073a0f8a097ca9d123d025e20984f3192e07bc42f802480b701443ff886b020201242e58601063e059c64b81570c7618fc4b9827d017602d40988025025e0f2c006820b00690126028886b020203cc024817d09be00d40c588cf02ae021431f828502aa025c02d845f0f761efa0abc05110d604040ab417d8ffe0144435810102ce0e5c31f81578cae0954099c0f30fda24e43f7410180a21ffc2aa8a9d0ca6004c31f809f09be138c5e9841309e6325c189827d039e00d204fc5550ca618fc31d8167192e25cc2a2827d016a0d1c39080250a662c4a028c7ff00a2155c20c8101013e0fbc45284df0ead040608084e31aa5027e3ff80510aae194c31f865b0832027c2ab889709be138c2b385c10b9a1aa405a86eb01be09fa080caf112e20bca04fc6f909be2f4c2a780930dd612cc2438bae80a3027c02889cd096a323a028c09f02fa04043ff832300a206440ab8bc30ba223c40d4813282af1ffc04f817d020201442c387ef0aaa12cc1e78b23030e18f424b84d30b1901462aa820d03f618ec320851b173e1dd439a80bd00a20aac0a684150a910406260810102ae06e45e185d5003e15c424441b989660e941f68b2315e20bcc45581d7001a14742c24157841a055c28f851d001a02f418c84df09c600d457881d70bd21052080c51706ea055c2db86a90202062c2ba83ed05e5055e698824b02ae0cfc17986a9086a06e41f6417d813e05f44bd82af139905f604f87ff0aaa0c8c0be8601038218ec0fd81fd08260d441c4801303c21fba0fec20d17860c2c2e841fb8a8615040a5814d06a2164a0f0cd15038218f431d855500de094c010802309660d4432181fd110a15040b084970b0e134c51e867b03c21e7c0b8875903f606bc42441fb9a2a19ec3cf87a30eda1d640d785388383155410687750e6a061c0038435017a1ae40284187864608345cf86471756052c116417d86ea0aa20abcd3104960bcc35484e30381027e0be82cf013e07ec0ab82130fdd055e25a86710cda061c1588c9504e20f3c0ab849d0c8234f45d541fb92be027e0be82cf0ffe155419187ed0fde027c0fd815309421e7c13c88dd05e600cc0eb8db30cc20a1c0998b9f0e3e002c69e837104ea052405a802508260d441c0409f8a2e0b3c04f81df03ae34c42c285870b6e23141d686a9016a09d414389750cc2134c3c687990382232c356863d0cfa1cd45748adf04720b2204fc3750a2e0b3c179803109c602ec30382730b0e16dc35486e9013e18f414387350cc208e43c6879911961ab433e8ae915be0b2657581eb0fd109e627180fd079107ee0a9879f11ba07ea13ac531082909ce271824b0d52121210ac57b1055084e6938d15042619f43cf87a311ba1db43308cff1aba0a641394213908a214c40982d10fad05f60be89cd02fa13043ae87ee8417103c1b582171b11061e51e825882fb1ffc2aa817d0a9d0126271804882fb0c8c3ff855504f205f4019820b030e002410a80bd082a1ae414282cd00421aa41d88274830f2e7c38f8213030e09f414282c9016a1a542a1420b8066145c0c5820b03ba124c38f88cf842a24b2249c49314011c7e6c58aae8417062c28b892b042a082a249c2130592233a105c18b0a2e0cac2c28d61155d05f62aa832304f2058c01a8add09be18ec31e863f063e082c0be4323896a0c8a105c375006a082c26f83ab19e2239c215831f1ba105f65cf817d0e3e15141a383510a7e124c00645458a8a2abc390897e8e3f15042a183470e421c7a0bec9830a8a15040c8817c93070d1c1a88bbd001a0b242a1849387e21742164c721092605f213cc4e301760124089831f07922e7c35482c904f2210213ac18704ea15b24bfc21304f925ee10689a904fa))) (q (q (ReplayFast.packedGroup 6 0x3643f041078052155c4aa40d98052155c1a480d90052155c00a811d04aa259c08386b902121be206cc0290aae116c06c8141174e1e0c24145c5906a108441444698ede11a206cc0d9083f109c3f141ad834e06b420f446982821f942348c9101b21f743e187db0fc6109c1f64469974e036418c80290aae0504234845b090516f63ec884710060fb440a448390361f243f983ed100911a641487f50f960fb440340d981b200fa1f3c8190f6a11a441340298052194a1dfc031005e1822014c3bf121e0f9c33880df13ae2ec45d285ad0b0e050431e844b15ae2a54324802906321af43a586eb0fbe1f94294845b0ec90f9e1df85c50b5a05044ae43d38d1e042c34643bf8cda132432986490cda19bc0738141004a1e2c4698c95035a0c6c56b86310c56175c26284b508320c645ec83070f421a141c985050e261d444de87de8727135441a430795ae0efa0bbcad70f861cec3f241418aa216f40a081770c761954336866f01ce06b4183802507a61ec20bbc5bd0aa2120a0a0c5bd0aa218c40a089650ea905062a88acc80cb192460b402d8b12262c3b5890117fa332c3ea802d0f9a0f9c19c869a805b00b416a82d70b12262c3b4875911522f341c9886f0dc601940a0813d02ed0f9e1d3803e805b16244c5876711962d4200bc3e702ee1b9c38c802d09b2005a383cc730042038462946fb83e60b9418a46b98d7227b237cc11d0dd632ca35cc2bb18ad19ce10786b887bf0f7c57942b985722a0c45d8a1d0b7619ca363c00b0a36222a160c6c708f50afe2e482bf0582238c374c9ed0cd9172633786710b9227b2034c069001919ae272866a8d7308341088d6118dd1abe1298cae8d3b145c2d58aa08d070c4418b81d303f119ce0728251147d09de2aa82768cd7139c01a46658a2e15042a187b90e420c9c1fe857e8cb3319c59a462d9706197a157c031055d189e10682828c2f0a444ed42f380e2039c225409984a601cc04c421396fa084c2224103850609f408182f28c0f17745c9406b8b22112c57c806a886710cc46b4423831a108a2f4c5f105b219f22d4c50f1565164e6d28d488b230a3c65e458d8a8615040a688e88af701d42bcc4c7089515c64f684f716fa19b41ea85ce8adf2564277838282a306cc0a842e185c209f22b3c3d9089d15262d784170c51151603a844e8a7320bc251883a8a6b2ff43f8453380ea0092298c0730795073633d81cd0cfd13a632484e193e6242c260c03509ca30c225dca890f85124e16388e30996324a244cb930fdd121e3f787dd066e0c6c5e58df8825b18f44528bd500e604b41474485845e2b72241c66d0a820f5c3aa447f8c1a0bf2222c67109962872218cb531011107e2c088870c5a0cd420883ae877f0efc36244058cda15fc2c084c90a3a0eba201c5730d1e100c34843db935a37e2157c03305e5056629f845082570abc3388159025612ec01f4159855e19bc33883db02b20834003817d143a009434e804111b105f600f80e516dd04ae157866f0ce20f6c0ac820d170a06a44f7802502fa03940958b6e82b30834157866f0ce2230c47185c901b6367c0a5815887ef12ac2ca865e87e318d410182050d3e21c436185f10a990b2616482c687df11fc1dd865e8593222416443ed84022e021f1c5570df50f760f684c5036a19b21e7c41314890f2e262844a87932a741f58b328763039c268439d898628121cbc01307110e3608e81070c2d0e065e9803114e60dd627b84ff01c2047a1b5c10901350d0622f87e0867f37d40018318866f1f745e787ec86470a0c13e810315e10c7e167827d06370de43ed4319883e27fa185c8130946201a17fc28b0cc90b3635c8c3304fd059e262816685970ce461a412588620492164c6710b7627b2163c66f0cda0ac44f642a986ee080c2d385150e250a8e1a7845084f3262c3cd89f884ef009447189fa84eb002404242738cda0f54280427187ee100c27f422d80ea08b41a9895113c6052c12cc42f08620032125c25114dd08be2aa8c74845b1cc400a809d80ea094c63e809c842f19bc336821389921e2a105c29903d61c3417c41899a6a000e001803f031107f62d8879d0c5507ee0a6854283df16542cb86b683c3167c55541898fd6117400187e082fb367c7054061953601820abc0ab04d904861438b0a81f31f940ab87c2815f19c40be866c8007000c05784e118bd02fe0fa862a817306242c240af89c22354057804116ed02be05784e111aa000c5a78121085a12c443c8beb017200d427084b111aa03e427d40b9805e17fc05f800d0a3e02e20e0c42b18ed05ae48e8844817f00bc0b580be8173008400f877b0baa0eb46ee40af800610b425884e1092e0e9c4ec840f09ed02060a58bac80071384040842d0962235443c8beb092e0e9400185f3015e1a3431d80b903c216ac34140b980a20c6a001c1c1010213842588beb11aa10b40f7800303f61ba405c85b7029200320fdc4e10c4e07be2708081096210b443c88d502d62eca0e0c42d010212c443c84e1092e0e9420d88d50d5e138421684b103de070404041ef810212c4216887902d600d2057cbeb092e12641d280af143e09da0f0c42d03832fac67e857883730534565408189c202040f7842d0962125c1718a41088d020621684e10962125c1c588d5024202040dc88211096215c0fe88510382) (ReplayFast.packedGroup 6 0x155c48387dd0cb6094c241449f8fca03ec3ee8a6b0132120e26b87c288b3155c20c838180260e021adc64906b619ac47e43bd8b2e280c5a883bd12f9115e1478ba288a712a450c443983e609ec2fd84358832157c315443393c219ac346441b8c5628ac30444058cd61a4a1fbc63d088d0fd662c827b0cd50f6e1eb83588737249c2f78af4871b1364602436b8a0a1d1c46e871311f2086e10d86608693292400643178aaa248a188c51900190ae632480d8851b120c6538b7c81f7241c07d420b922a0944652412581be04920d3c445000619b437484cb034e1014638863b15f506b600185ad0be62fec26589ed099206b422240ed97ea0fdc35980ed0bd619f20fcc1c31c29073e16b89f08313179416a867c8267112c036806682630964323411780520ae2088c65d026501ae12c806a81cf08ec10540b78c9a003a036c42f15f10036036800c816302c4006407d816e0032033c0670019010e021800c809f013c0064045808a0032020c0410019012e025800c806f00dc0064009801201f2060c0090181001e00380c0810b001c04240e58616202205ec071098e253202ecbbd126d011e07287ef0b0e16ac02385b300ba02f43f685550ca608bc3f487e30fc2128c08840bd80ba0c5c07285b3118a16d42d585870fde1fb46f0898f09420daa02ec117017a04c4167831701ca039c02385b7118a16d42d985ab0b0e017464b811b062607e40e78b9906d50176167828d02360c4c0fc803308361c1c28084d309421fb40c4805c851b0ec406f828d062a0d2428083f509f50a360fc8033198d045e05e8015059e0c5c462811704aa0c44071828c817b0c5c2aa8a9d0aaa04c4167831701ce16ac56e838d0fc22f6422f80bc871b18fc46285b50a2e325c500827f155e02c46c54131862e0e342aa822f06a604c433c8013065d0e3618b88c50b6a16ac263836b82362a8a18bc5ab01ca16cc07385870fd21fb43e187ef13021f72180c4530069092e250845083af046409240e5846608b42748649008e23142da85ab0a2e100c125811915ba005438381250cd6139c34580e503ae161404a8275075d092e07384e90c922b42073c5b7118a039c0dd8645041e013412584c700d5092e4e785550ef1091e12387dc8467192411682eb05d213020ddc0e7118a16d42d581bb0aaa14ec6cf812501be037411a422d8c922a1434785ff0cd506ee4e780e682b329cc5e941419242291c00640e78282039c10685b500de004c5e180470b6e23142d985ab0b0e05640b682cf063e26a40c5885d015a00d4086853f0a7630ac39887e309aa1fa42ee8c850f461db44c5872682db286c3f785dd0cfa1e7c3d188dd0eda262c312880917c6201a0acc075098e0564086414181ce08342da8bc3118a16ac12881bb08ae0502073c8c50b6a039c03a816d049609446568645046e14fc4f14189928232120b6c0e7008e23142d985ab063608b403a8587098e11442bd87ed0a7e326414386610f1a232c594818881cf16cc02385ab0b0e039c0b6423189461f82073c5b5195a094407385b7118a16ac45f853b046e037434141d384a205b618d87ef0fda05b43f084a3031320e43fb88090bba09e20b6cde1131d039e2d988c50b56161c31f80e7094210ac072823104a20c6c3f787e90fda04462ee898e81cf18fc31e88c50b6a16cc2d5858702222efc29f85450c7e115c0738cad02830c5c0e9831081cf0c6c3f787ed0282134c27c840701ce1fa20a0c63f190a25d43cf828711ba1abc44f8bed0e4d044631e8047118a16ac2c3851704a609443d286510fde15ec50d80e7080e0e0427b85010d8e298408884ec81cf17741ed405d900620cc3e087d9048201743c44047918a01ec0238b4f08ce164a06dc6a90cb1011e03d85ab01b601ec3f5807b0b66011c46285b70d5211c40c485870282039c69241418bba1e543c6876d1196183c33d87b3080e134c35340e79c06161c32f8b4b01ce12ac3f040e78186117458740db9a3e20b205ec1410f5101ee2db86a900f6001c21a806b007d01ee462807b007e01d45bb407b80f610b401f407b918a00fc2338b77118a03742db86a919e216d42d5807b15fe331a023c047017a00fa023c047118a02d400185b70d52138c26f80350316039c1d68bbd19ce036c42c845d16ee20ca06dc04709c6137c46280b50b6e1aa401a80e7075a2ef40c58ce70b66134c06d885708ba2ddc41840e78ada0c0445088aa81b7161c1d68575177a0a1414182cf12f102f646280b50b6e10b463f849d075a15d45de828319ce05b2023c8c5016a011c21180e708b1011e46280b508662ef42db8d8f017a003421580e5086a011a05ecd8f17560eac24f80db017a00941cd800c842318cc32f84390a4d074e0e98cb8824b13ec28084e5083503ee00a809d84aa04744b3836b071902660398253002a02744d3809901f60494042876f04220d54440894b0465049604c8253134e03ec092808485730ae465245a18aaa2a72267c4830562222455444838ce2133c50e419b83360a6451442fb804227d417d407980f200fa234cc2905c617b20edc1db02c50d2667283090762331a186c30d1025047e245811e857b168414d89088283231c3d6411f98e61c1c08f41078bfa17fc01a40d980520af432b402981b20d2401481410aae0054234810681b3036447087e08693)) (q (ReplayFast.packedGroup 6 0xfdc0f6821707b21e2a07cc7e701f21f7209bcd15026e002442a41379a2a1764004884e823f1fa44d187e681fb0a7c5a4847881a3093c3c840b388c22012041c4650f5d0006031800105e101ae28d831080cb19ac180404f9286182c14c82f7105620dc02780650166374c02fc4d500bd0196305882b009e08ec14c89b10012212a027c4a31072250c41b404d8116010e3ee87e71b662f6c6f340098012010c32489170fd225144e78555009a013c0358ad70cee1764286808300ca1fb44a180fd0f91020e19f873680d7010c324865704aa1f72032cb8d119a07b2027c0430c92195c12a87dd0012124c0268649122e010c3f48945139e155402787c901fa1f5a027c04d0c92002448b84930fd2250c3f6404d8fce002402186490cae09544e78555122e08cc11680470a2e100c698804c808703443248657000627cc0b3866b026e0ba403281d9009e046c184827d00860a02027c0d102ce19ac09b806503b2075417480090c92245c4e785551b5a254c2748cf713e6000c1898287054a0a9c041806b023e07fc14280070182013c3d58591068101ae06881670cd604dc03281d5076633741748313054e0a940048953139e155467b8003094201ac40b84a307cd01ae32480d1122a00240358c2508a1059e27486490012195c48b868d150a30b41818270826f00240688649122a13a44e785550cd60b9434785d715ae000c041850d083e1cda08fc50d0b16199c3c9841f0d89034600489cf0aaa192448b80d1046608b402385170ae634c4335811e81a300244e785551c1a00244e785550fbe034400489cf0aaa192448b81370fb6124c67b80fd1b5904de0688009139e15543248917026e0ae40b38e0f057e33da0b3c0d106ce1bcc3248009122e1fa209bc7e901fb0e4451b40d18012273c2aa8082811f17842ef404d8cd600d4018848a801305d44e7804d150a077c00485f90c3a354c01a4009939e00242ae404d939e00240ba866b0bf61572021c0c11779002604787c30012192411340098c92195c0218175001219ac0ec868b09ca139c00180d101fa01343d2820d04fa0a145e182ad197e0304209850106e215ba07ec08f0f850346047804302ea002433581d903ba1a2c3e186490cae273c026820d04fa0aac11582ad051e04dc21f408f8006107c00187e3008605d4004866b0bfe17ec3f2808f0fb60fb410085130fcd023e047875b0432192432b8239008605d4004866b0bfe2a542fd83730bae1f9412b80870fd203442c382c71a4d03460a185290fba1f9c3a681eb0a262f3436f816f040a080c1ca8a0d0021023e3f286490cae08e40ba80090cd617fc54a85fb02861bd43a485290b0e349c163866f16ea1f6a045c2310fc501163a484910fcd010e324891502ea002433585ff152a1f9455380430cba11a415c8ad70f8613642c3866f05761ba2021c175001219ac3248657154e24542ff81d903aa17ec34584e70bae000c33b8d270b96010c56b81668087004c54a80430c8a07fc5de826f008a008408d83b2808b0304605836d0502104c1a18287061214041c1844d09420d8419f86bd0ee222443c6866702d5010e13e8285054e0304003804f0a4100260ba864900121c5c32b89050d22366c2078c2c801305d454281df0116192433b89cf0cae241411c82890906023c068844505da095c14380fd11e613fc26584c506fe0cfc04a80091832010c02286470a062b5c3b886f102ed023e542817503be0a242418649120a195c3f280030cee08cc17582c7011e30b454a8257115a161c19f840f04e213dc04989ed09920e0c6558bdf0672191c0ff8424851319244828657150a05d43f28289046630041758a95081e09c420084f706ea024c25087e907060ce44b587ec8513192432b8239120a1f9414487ec811705d4324808b0d22077c6da408b82ea1924018840f04e20dd4045865682eb05d402687ab0516040215cc00306320ae4213883c8517192424f8175044f245432b8905009a1f9411c82890f561fb415c8340826f13bc1bd8451088e089c320813704b10a263ed8289059e1fa41168d2085131f740d387e90b322fb20d3c28b111e1e620bac7c30fca05d432486570472273c260849f034e000c20f41a78a0a157401487ed0c721f6a0bac649139e130424f87db000619dc2ab84f9144a2bec34683d3059e00d426982e5034e2a5405784a1098a0cfc3b886c50de21f0c21887e70fba0a240ba41a78c92195c27c823909821f9422281a7050e161c4ed87c289f3273c2ab86490cae08e426087e509f21fa43e184e90c92127c3ed85070c2e2d7c40945078b321fb227cc6490982127c0b3c9cf0aae192432b82390fb61f9400187c302ce349c54a842709b31dc43a2899a87db0fb440744c18c922b5c24fc68f0d1a0ba43354167907a20e44688836811f13140f682b90c92195c0b38c9508a2023c13944838256192448a8403042e00a4335868d0ae216ec3024083810620721adc79b172504f62418a6b0fca1f9c09e801306b61fbc2f389490fbe10641f1879706c20ce449e435b982a0d6c45987db15ae1f0c11c8616827b1f943f3848314d6004c3ee87ab027a07162ab8100827b141c4e787ef0bce0a5c624849f0ea222443a387590f462f942938569035e280c5a8813d038a005a24fc5e712fa24ec1b083e30fbd120e53587e5093e) (ReplayFast.packedGroup 6 0x1d0201ec03d0c1623744b786fd05a624c40648875078e080458f8913052208ec10f86bb0ec2169c0b6843b150105b646e8875007a182c10086fd05a62c7c4b783c71262032435d87610b4e18542b2801d0e7e05ae46e896f0dfa0b4c49880c910ea0f1c100871308ee12ba01ec8dd12de1bf41698931019221d41e3861504022c7c489829111de00e435d86b70d661b9c36586d1007a274c11e806318b610ec0558027160a1c4a01ec96f01920b4c10c825f1b22281c54f803d0e16009c2f288cb015611d4340416792262b120acc353089a114432084a10cd2151a0a9c24b12dd054625489b0829f02a42204127896200fa08bc2070ee103ce25880bb0aed019e033844c814b002c28f805a814316541de406f8362038c012405f814a19ea027c04f00660dcc3f7803f061a03cc02f87e90bba19ec3d0879f0f46264446e87010eda01bc422883d02d607ac4c580690c26166c2ce83e108161c8c39286bf0d6a1294050812680df2fd40f08165106a35142e284a3057a184c1ef847a80bf1fbc01f805f16fd01a612685f105aa1d4a02fc0330fde00fc1c984d502ca20f2027c03304a2245408b89cc809b11f42cc865f0f1a232c3c9872d0cf619fc0e685e301e221bc38a804d076e0cf41cc404d92d6110401c8ae48067053c019804d093500ce01f803302a2145c2aa82510c86011c2a18541029a0d441a38673195a01a40124033806601bc0a787ef02a6345401f82ef009e1f4c3e587cd18c21f445b6893f17c5013e027882d1072017c407404f809e1c9a0a9c03f00de05462aa80470a2e0542037c03f029e00cc177803314361fbc052806f0fde00cc52b879f11ba1c9c0a981590f461db468a895a82b320dc251882a82a7286c4dc821480df145c02385550a8615040a6814b02a60d440128347055e01bc5e180b1135101be019814f00dd054e01f83271abd01be3f782470fba1fa40f585dd090d00ce0a78555009a145c0a98047007e150c2a08351068e01bc02d87b9171600cc1934153829e013428b8555008e00fc0a8c5430a821c841a8834700b5053e2aa8953008503e628b87a70b661ee42a0832706a20d1c0198b8b00b501a60348d3a813f105c261843e80b715fc2c183fd075d011600487ee80870244022865300860b1c10b817480870244004804301f200fa021c0090fde02443f485dd0fc6010c203809f102607ac02d409f8cb6027c3e1814f04a6126a0a7c091001203e204fc0090122027c07cc4851399027e5c987dd0f3e237414c8af70fc1017e14c84a300bd016e1ad8612808b024402d88a50086104c004865317b2027c4e6863f0012353c1648c950b9e1f0c0d4831f02a61f9402287a0813f00240488047009a024e3e184931a6d016e2c380430826196c11c80910012016c329854f0c7618fc64d8093090a011c01f85d103a605b40d481b50d31024e2c385cb0baa007c0d981a9036a08d418f809304fa0c8c08182831a7a1ccc017804111060302049c7db0fde1fb418681a717d9016e21580130086103c209865b04720244329854f0c7618fc02d838506e20cb40498841008e17244494093801610ac2508587001205f40a88025046a06a45e4831f098a172c39983230fb61fbc3f6830d034e0bfa02dc63f0856104c004809300b618040dd844506ba027c13240938856002c1a3834502fa05445e4823480b7016c0b382bf12b1016e207841300b61214023803f0322134202dc63b0b9609944da83af0e65010e1c080910086002402d8093008e2732049c04d0b95016e32d809309ee140402d81588127002432d88a50ca618fc04887e9008610ac4f684b5099628742e481a901f2040c019802f17a613b404984fe81f303e43ed40438cb602440a7816f09ee13fc250805b07120e1c192865317a618ec1fc84010fd2010c262875512b1010e02187ec82df196c0ac80130f4a024c280809102de194c16381759a9e2f620b7c09109421fa43f6816f07f609c432980438c7615f4021416f8fda128426986530c7618fc5ec8c850f3e23746f7866300860a1c5da8a210069053e32d8091001205bc1c480130f4a024c3f4850109fe128426483cd09a6361c3f687ef00461bfc02187c305322f1c186814f146905be010865b07ae337427b843f01260562048c557083205bc048802307b21ec2048c16f012211642ab865b083205d437584f70126044c08c8a7307c600d4192892f0b9a0d720bac16f0122155c22c88a5083200a40048905007e18ec31f83b109a2007c08c87b109fe05d42d581a3198609c43044175803e1ec41ae85d302ea002c5308033145a0abc0fb417589a60c64276802f1442330c2de85d702e905be45784190aae196c22c8797012613fc1ff84d30a0202444528009120a00fc52e83310c7e2f6418c84ed001600bc0858105155e330c2eb860902ea05bc2d78bae82eb0c6c1838558812311642ab865b0832241431e8175089a02443cb4175920a18f431d855708b2196c20c8009068a0d3c0ba83e30122024c5bb8cb709fe05dc0d1c033005e13b20bbccc304e20ebc39486090c36068c2c141758dee00cc2008cc282df106449781f70c6101360ba843702de05dc2d087e902ea10dc01f804c82ef00fc41e4175890a1f820b7c7ef0fd205bc3f684a313721e344658b6c82df1fa42aa884d153a128c0214167898a)))) (q (q (q (ReplayFast.packedGroup 6 0x36fc0c2838b00b611ec250806c806719243f7865d0f8e1f7c02180331395010e3e387df00861f8204dc9070121010e2ab845f0f56241c021409581e6017a023c27109da13ea018c015005200242eb863b00620efc08980c90136194402384ff09f6186409380950d3a150439083270b05025600487ef0fca1f7c2eb89bd11221e8c02f40478c96005404e81130fde18fc26984e3021604240828095059a0c6c34287a113221f7c06180470cc9030e4de87e48137044c04d80c30cb503260898253114a026c061c61d021213fa05bc0e109fd02c614785330895021601d8d02809702c408e804b1bfe340c1ce8cac809702c4025404d894610842cc862d0cbe1e3446586ef13120132025cdff023a01cc68180d1056a042413a8cb7010a012a058cdff007736bc3228073007502b61ee84c503da14c422382f30e9e0b0a033c6410a361464033407d831a061403e80ad07460092017c02f020502ae261819680cb10cc4f085f900c9028e64a81ec811302c401240638c7a32dc038859080ab29741e7403b868a1132013cdbb09c6126200ec51703f5003e006844a800b17342e08d0e800300743f7800511ba00f40078c230522198c1e38001033e051437e820110220b4c30a89310246032435d86a30d661d8439e80270e262ae40b54027833e14942b285a6801f051401380010dfa23741488c230cc6067c1e3803b001e18540918143173a159400088dd18460a4433183c7033e1acc10080a30e262ae4587400f807a003a01dc6fd12260a4432e82010432097c06180c9142a09ac11c811d059e061a013c001007a0a4410080050f7a237409c81431086244c4b6882f0482087c02981590b25001600088dd1846067c1488663078e051437e89130402032c05b82431262087c50a8b9d007610ec23b8b0e80030804002814511ba0a443318c23078e244c11180010a46033c01380e480772374611803d0dfa0804389800f0aca1852013c9130522274c10c8a7704021bf446e8b1f003a00f40078858800b244c10082910446237433180cf0942308c02989d3007a1bf421d803b000a066458f826d01e211dc05586d50d96018c1228b031075001601d843b083a033c25083c700a61a8c3668063048a112c417400192260804148822311ba198c06789d3000210ec01d80050112018a002c8dd0522198c61183c7003a1bf410086c90d9a1b4435183e903322c7c423826d05b611dc055400192260804148822311ba198c0678c23078e274c01e87130002091402a88430a160df2000c2010e2623746118a6b0ac6244c14882230cc6033c1e38145003a1bf40008847173a066458f826d0072144428786a1000a1b5c36686e701fa2bdc031400191ba0a4433180cf18460f1c37e820107d20ddc35186bb0dae1b34373800102f2128c0134145803a182c31040598a2e14ba013c8dd03260a443318c230dfa080421d80590e2602ac078802681fb0b6416d8b0502ad009e30a8931004e2c1200ec03d0fd6035407e816d0fd2244c46e891b0522198c61183c7142a007439f814508ba12ba0a2c8dd12360a443318c23078e244c1008a150d761b9c35186cd043e1bf457b8465000103f6121800301aa0a4446e8a111072244c45c80a391ba0a4461186630952028c0f740d58006244c46e82910402182c61186630b0e0f1c06a81450b2e03f40b688b9043e28540f7801d0ec6059c0b782010146209c21d805916721c4a0b7c597078e0aa4051843b104d059e06a80fd02da327c0b3416d843229da0b3c8dd0522198c250816681470f1c37e82910402028c0bb871281fb2374611858701aa0514001803d040205ba06ac16d01aa06ec46e82910cc6308c1e3860b1226080411f8713142a03f45cd80e58ee62e7206ac1bb11ba0a443318c23078e161c00186fd040220243898503039a028c406857f02e2039406a826881cb080414886fd11ba308c2c381bb039a198c1e3800310121c4c051880d02ea197407284a109ca139c61c832704b2111a051c5150b2e028a0e6c5f30ee620320ddc0030376109c40441bb91ba0a443318c23078e000c01e86fd122608040dd8539047e21b410f8a15033e10ec58781770d6d06ee21b8003007a06ec46e82910cc6308c1e38913047e21b450a819f084e2c3a0ddc427107506a6349862311da10440fa8305051e13f20c8c68f193a1a320b7c16f107505b601e87ea828b000c01e86fd12262374148820102da06445358837107e06a433388b9094e12a40a286b702ee1c6a0c8c03d0dfa17cc0c884390809064616782e50c2a19ac0b88bb90d1905b601e8913052208640b6813913a606440d441b38a2e17cc2bf41a9843229dc425416d82da0b9c17280350cd623b420881a7860a13fa0b6c16d0c061a4c2fc8035034e150c31d8690834f04540f8416d8cee244c148820109ca19ac2fd827b03e6106427784f3062a08e410f8053034e151c228850302d9069e001803d0dfa0a44100832702ea387c42541918a2e17cc1da417d87f60c9c2a340a38dfa2ad42b280a282ef11dc2148123116d05d62c0857d02e218ec4d082688147028c136416f884e1dca0b6c33f0e2500f602288c7007a1f740b689130522080410c80fb0e2222e410f813900a628e42a889170c7618f42bc88b0804f009c055416d807e1f8c3f088dd05222bda01ec03d1226) (ReplayFast.packedGroup 6 0x5202fc505073607e2022c259088e112c1a78dda801f0964007403f8e26082404940299b5e0502004c4a7012100160228029007e19744e58009000a24144aa403f807e00243d581010026017a004c005128a1f0c5438008807f1f8401f8028801300243ee40918e721e4c1f7408f8c1a023c037c2f901d60bf202ec29d1a4500260048028809b106413d866b08ae13fc0fa8115091d01262a9835308320e5a018c1e31249002604d804900ba0864026809d0fc6001432b82390062024400487ef05321f943ef841f0a0a0a5c26b8069028613541b285a300de25bc25486b30d7e01e416b87a103361d2420482050a121a5a04ec0050ca613d42338a1e80bb0024018865d1399012600487ef006229ac43a879313221d2410c80490122266c088404993363422018c09b00ba00243f788c70fb6012400284b1074e10b4018806d104a2c02024c0090fde026c02e82990fc6012425084d50dfd01263f788c70fb60864002865d00da2ef43f485dd12862c5c3f385870a2e04c40c680a50afe0124191409b807e1f8203cc38d02761afa037c23b0a0a1e4c3c687490dea26444658509043a0e6c1c683f0809f07a415e404d800a2b4201fc865013610dc01f809d009e00243f187ef0fd221cc26a804c809f01bc00487ef0cba10dc04e804f007e1f8c25183730f9e0c3403c87e8818705840b181db03ba0caa03cc96f0f1a232c3ca876d03d6059407382f505ae0b544c5813b0d7e184c2cf8b7280531fb40028079005203643ef80290ebd024e45187710ad215ac1038395071e05cc43f4029818600140048029128a024c3f740c3800a00a44b040798fda00a400286530cae155403c894504aa1fa43f287c30fba00243f78029118e1f6c16482c7026e161c16840798fda001432b82390ca6155401480c3122a2d8409b8079059e21ac3ed8ad70fd21f9c38787c30fca266c4b189da80f300a43f480c316c21f9c06180050ca615543f2802900f20024002891516c204dc3f187ef0f8626ec3a288cb09aa1a12061c009000a195c32985550fde00a412b812b04261f6c09b87e90fce1f942c482790fb90276002890480cf1734033409b8aaa0014329408d841e2fc202ac4c501c606d4012827307aa13dc07f83d9088e10bc12c8055197e24a4612405589ee038c012808d00a9019e1a9806713810266320844a812f193c44a852c812b0a64112847900a614ac19c815280f72234202405f8aaa017a037c005150d017e1a9838507120fcc198832f18d10176002891680b701d403586a5004901663208b6704b1011e336866f099a234a021c5dd0f0a1df43b688cb037e1842020c4650f6d00f65e18414806729ac32f4031885a0d3402e8cda805b29dc3f54027976a040a002c0050fda01e432487ef0fc6135400287ed00521fa42ee8c850f42264401387df06ce26f422d811f0fca23943f040278c921fbc3f184d5083e009c00287ed005a0afc2aa8ad701f223043f3402d800a1fb401486490fde1f8c26a80270fb632143cf841f0fca141425d80050fda00a43f486490fde1f9401387db0426082c3f387dd06f204a2013c0050fda009c010801f00520b1c16484930b9d009e00287ed059200143f68027094230a43ee812b04be19243f780290fd2177403c87e700be1e844c88a370fbe00b431d82770aaa008c0d24027800a1fb409587c304be00a43f486490fde01e43f1841f004e1354303879f0eb200c43f388c1072a0814101869f0dca00cc163402d8fce1fa42ee802d0fc900ce3f485dd0b0e06bc0ca85da8063001416487ec804f1f8c20f84d50582181a002c0410fd200cc31e8027006208bc00289548063009c02180410fd200cc324863f0c7a04f450f85b1098e278c225807101c6037427d85010dd6104430c8b9708de13b404b800b034628840c7402780821fa4019863b0062009c18b84190136116409e86290bea04ba013c03100861f0c02087e9006619243f7863b0fbe01642a0854306aa0d3439080270fce179c49d8751007a1f6c023862b0356018c4a440478c7615041aa834d004e150c324863f0c7a0efc02d828f0b22112c67380dd008d016e324863f036206ac191827d05be106a013c63d0c76016c2bf8127190e009c0a480da80b31f7c01880410fd200cc31d813d00b201bc2a481fd004901be3f2803300821fa409e836700861f0c32487ef0bae321c48e8751112200043d180950fb50166324863f0c7a18ec010801f098e278c22583591686038c06b80dd001604d44338c6f04fe011c08584fa8063010c3e180410fd200cc32487ef0c7a18ec2a8855709ea1f9409e87df0fc613544a480fb0fba23dc3ed803100a2343c02c40318062321a02cc63b19ae014414783f6808701043f48033025a1eac0e280410fd200cc09687ab07d6116408040418066197432487ef0c16272c11787df00821f0c04c8948808300cc32487ef0cba182c4e585dd0c7e18f410c80430fc6049c5bb83a70b1e01b41aa80590cfa19ec26984990792010442e80d7063606040a48695063d016632e86490fde182c4e58033045e1f7c02187e3074e0d545bb812706ce18fc31e863b0f421e7c4c8803d023e1f6c03d805900de2d92021c0330c921fbc32e860b139608bc3ef83670c7611c426a84270c0e118c3d0879f0f562644380803d00c6047c3ed80230b6e)) (q (ReplayFast.packedGroup 6 0x29ac3ec87d1188e193c4a78911019e1dfc3be815d02b61d1c46e8759119630d43848661114e19f41308016814b001c3f640a38b3e129c3c04045884201c2015c02b037e011204cc377181e23741f481c300021c0426a845316521acc0fc84810d2e0c7407a407d85422c344d8400b816a287c005407b800e02da023c43d0a4d001e0038953012601ec3c1804680f7001c06d84c51852028c055807d01aa1f6c100807b0192026421385128147036c023807b91c2001a023c00712a6036c003807b008e07b41ee88d302920f641ea846100260e243ef409b869a044204cc007098a30a454580e10202254c0f681b50db2234c098856680e316a4593871280ab03f43044053817603fc08f40078126001c6ff4045825e2bcc309401f84060292005c1550176321a003c4c503da19b4003890f01be1bac262866d03da001c4eb816912aa131433681630159001e00f84c50cda0f740f680cb000e011404d805508a20264005863d06a60d3c3a78403004a173c09480df09f6139c08380b8800f131400f866d03da001c43d85b90249001e00f84c50cda255400388e30b8e075a003c0ad04b21914262866d07ba032c0b085cf015e27d41ea80dd09ee044c272866b000e300444e401f898a007c04480530832140408c890f0cd9014e04987ef003e058401680a3017a133c56b831b00a605b40704053898a0f2c029807102422cc205ec1610f85028e0b0802d098a02f40b0802d0146038c07040a38112131448180a2817b02f4071c8ff02cd007e2628955003e106421f850101be19c200fc0930fde0584695877d01e2232c0b58955098a007c18d8b28803f007c225825909aa078a00fcb33003e038c1588c250089007e5988423003e0112078c8cb02d62554262816101c2111c1e583451666049c08f80f109a603fc01a8a5b02de2ef420a416b82c205ac695877d1196059c6c9416b898a038422383cb166605aa0b7c0e1098a325444d874f167e049a0b6c8ff165102f607080bc82d7049c560811e82c7058c228416789aa295a0b2c0730545058e1948b9682c30a3415f85c3098a2e340f682fb0f160f641ea843f00e611420acc63704ce11f20a4c4cd023a05241ea866c82af039c2c14155816a055444c811482ab03ac28e857c824703c407e812282a70a941538590829327b4280414581e6038457f413d97aa255208bc4190aa616fc3d840fb822e115207cc0f901f6009209bc0ff18a104d628c834d0a810406337866d0202234a05ec44b01c204c405e84468263048c6e38126817b2b044ec82c5023d019e438854c8093012405e8066807f1dfc01f877c825f18441e08612825b0384079812280ab01545c6412b88e213b2003c471000d030623880c0825311c41d74127893a1f8a091c4970fc5047e24c87e2822b2c043f141119bd21f8a085c4b90fc5042625e87e2816b02d43f140bb81761f8a082c3a10fc5040625f87e281ff138c3f140fd89be1f8a07dc4b70fc503e625987e281e712c43f140f187561f8a075c3ad0fc5039e1d287e281cb2eac3f140e1885a1f8a02ac05503d903762648272805f0b84017402380460552048c24f0121036e6ff8092803b16dc00e40d19afa034205bcd25016d00160028b56805b001401640d9800a323206bc005187903560028a8e81a7001412e40d1800a2042064c00510a102de0028856815700143ea409f800a192a045c0050ac101f6002884280f700142ad4051800a157a026c2cb088d010612c800d001e0f6c2264003809a1f740d687ed01260134001877f1bf5000e2f9804100f61f6c03e868f0c7a18ec202804d0006237406a86dd17da1f0c250808b199e2f542bd817f013e0092020c0050fd6014460087db00fa01340288c01035a022405b84a10192001412380030fc6109c20c850109ee10fc07f8cbf0cd60374662825d0b0e0104327877f01561d1c4e882368193106428084f7023219ac50f8cc4816f1fb465a87dc812700143f54089800a3752028c4e5082213dc2f9804d09ca17dc346863b00a22e9c208828f016e17cc00184d1079a298a026c5f303220224344862301260c840648bf70099032600280890be6064434483c3012502ae3bf8ad714fe1f92049c0050112188c20885f303221a2403e855f034e18ba044c00500fa17cc0c8863d0c7637b4202840d03e61bec1898089077215f4531842b056e2e1c049825b1b9a32dc1af4093800a113c12d8dcd069502262f984051bda139403e8003011216bc2ba83af092a002c0b04089800a07cc21a827a80fb17cc00185170b5603442be80ab00fa37b420283fb09ce09ec19380930eed01f62f980ab032201f428b85ab0afa0224224868903523602055c5170be616ac2be80d1000631342088327015623d401a82eb089102ae00285f30b56034462684110a2e15f4001841706660ebc044840502fe03241a5407d81a217cc2d580ab0a2e15f403e800305c6236c6f680d302f903462d581b2819f2a54327877f0eb215ac41f89850fa101b6147806c80f701ec03240cb80061f8a064c57d10ce0e8c4f18024808b27bc02240ab8a3e306a052c2050d3d011612c8c130089027612c8c13001d026e0f68b8d00aa0f2a044c4190aa618a203ec18b030a01f401a839f07520222049c411082e00d4656860305ca07cc6f24091823a02ac4d38cad010a) (ReplayFast.packedGroup 6 0x4f2007c2d3009d003600780af0042003406784d512210086007807b0002003c00380e1028a03cc0568bd501bd003e3f7805d001a003c036864e801f0034003809f001e285c009c06f0001003e0a280291a2a193c3c2889106ad0036006800f00e2285a007c001000e193c3be88cb013e12242eb800f00420adc03a84c7011a0964227834d1b5e360c29b8646801f00040078355069a02ac6d7853d1b06110c1e8400f8002173402c800f00d61132007c0010b9a01642a3814d051e113c1148646801b001c04f8071142e00040798029006e173400680810296146c1aa8a69195a07d40db817b001e104409b8034801f03bc02a84f6801b000407080f3006e003c2e68013089e01ac006401380020d541a6853d0025003600080f301c2151c227805b001a105c08280c4806f000407980e102360adc03a80e9089e023404d400f800217342c681350a36003a014c00101e6038428b8a49024600a41b7803680e30004003804900df012c24d406d838e1fa202ec0070c9e380c3be88cb00ba181c6fb80490ff901760a28df6802736bc0068d82800f001c0098051812a02bc05c80bb121a193c05a877d11962cdc4df80fd09a6175c05e807b00020384079812d01d6039c058844b0b620d24569800c80271fbc003801310161fe46ca804f921a193c4e3877f0efa1e1c00f88dd11961ab45f68b51002f2fa43704013800e1414327877f0f0a1df43a388dd1122232c02880131c06041c02f82b3003e201a009c001000e193c3be88cb0a0a1e14448877f0e8e23740288013002e0384083805f052a26c42508bd50106007e16981ca80270004003864f0efa232c28287851122303c3bf874711ba01440e187f1039e01e402f80e1053a26c4250806c800f001c03d80070132141405780950c9e1dfc3be87011196007c06a842709aa2ca45c98713017a033c0ac84a10025007e000800701c203cc5ea8465016d001e3f287ef000e1414327877f0f0a1df43a388dd1122232c028839b009e041c0fc82b30fc1001e000801f002e0174003401f800203840798bd5013e193c3bf81c300de007c5358a4900ce3692037c00100db2f546b64067813a000202ec0911ad9013e00087f51b4611ac02587ac803f193c3bf87470a0a2374028877d0f02198461a829500fe0cf4359821101f5001610c80018126029406e804f0f8601b414c8001000a032c3c780a313621dfc3c287870952237448988910d5a246c43a86b50d6e019c36d801f0b5208740f5813f05fa01bc0f2810e803f18d400f83690a95013e04987ef000201c46be80dd014a1f0c14c8001000a17743c7804f121a017448889b10f0a0b5425584ad0eda1ad41b18aa480e3037421b80a50f8601b402ec299000200143c7804f13621dfc3be878711ba232c356805d0b3e21d2036c0010fb9019e23f808f019a1ad202ec18900f22c3c0f5805c8087096409940018002024a016c2db16b10006052802d00021f0a01bc0eb152d00ae0298011830a03e2000c00100220374327877f0f0a1df446e88911196246c01580a308a61adc021842709d6007c038886909121f9c270863d0c7e036c1718153140209f401b818500d9010e015800101ba010c2eb85d90fde0b8c24f8405111a1f9a021c64f0efa232c303402b819600ac06b8010805703743278001121a097c17b877d1196177433d80f70f0a2244015807d0c6a081426d84eb00cd00ae3be88cb0bba19ec07b877f11ba246c3c288910eda00ac35a859f09b6010c382402b8bba19ec07b870305ba072465d802a81af34d406580e101e62bfc06b40018f86193c3bf80010fb5014e02981230069037606e87e8820f137416d867e8203118440f40dd805a036c06e8049011103fe24d8a17023a10646e681d107ea10ac272866b0c46187a07ec0bb165102ae2e680aa81eb14343bf877d11ba1d64465865f0ad211cc50140f193621e043bf877d05360a74395870111962fbc09d838d01c701e443783c507761b4c0a740a18c9e1e044d887850efa0a5444888cb0bd2028206fc46d016d035623080ac802710643758d971b9a2e8c08d801302560ffc50f8a4301a90376008809281ab2e8c20c86eb1b2e373452e811b190e004c1e7848c800f001c4b440cf800e0c3a064c007061502fe0038336817b001c69940bb800e332205cc007102502de00387be816b001c42940af800e216a056c007104502660038844812b001c40040118fca251c0528011012a1f0c06584270fd216641b540958022000c0528a6b0f86032c4a385050e8e237445a821b084e1c4a028c5a50cc2067429440178c9e1df4465878511221dfc00b829502a1005e46e83e50a0a0e6c0e181f915222d62008c7c3002e029406d864f0efe1d1c46e89130132050c008809510290046327877f0e8e050c47c88551336161c00088030f0a1aac17b801101c203cc056805300a202ba008c7470286232447c850511ba2b0c1f4842708a61c4c35a86b7003e1ac4376833b037a1194008409981b6029404c87c2815f321c314862b0822079a04cc64f0f0a1df4465850511220e6c3bf87470286232419c877d0e5e232c3c28891013203cc0708446813314142138713040a026203cc64f0efa232c03c86b3053a0542056c0e101e6014c5d186eb01fa103401a40ab817e009200bc0a5002e29ac54a8984802f))) (q (q (ReplayFast.packedGroup 5 0x20a4003829700d201e2005c033050e002c008801b8002083400d4017802a000c00f800110c6000c106864f0efe1d1c46e80250cc600cc143800b002e105431380e500550096000820d0942008c00dc00b002e006a011c7e514d62a5402387e0802300443134021853a017a00fc00100e603845ea844d0212042c1a28025021a051c08a802280370394093805301ce00f200bc00100160634211851f178616bc0ab4015802e0004001899d142d001e12488068007000c4318015000e126a00ac0010096285c003c00314da000c11c8007002a000408e89a6800f0004006808502be0ad40034013800201cc0468042800f000414781650049000e05280130006001c065864f0efe23743ed87e118b61f72009c0130006285a009c0030025005e02580008007218400d8003002e001c0658353003e193c3bf88dd005a00a4010402d8002128414781b913c900a6000877f11ba0d4c57f8451083a016403a8587118a1e045f6880d09521764286803e8043006c0068d6c803f000400d83530006005c3fe880f0c9e271c3bf84a111ba2bfc5f6858700b1006e00180170c9e1dfc46e87e50fd2166405f8660802f005c4aa800100e6093c08e8ce2802f0004025800f88ca1eaa006c00106a601cc59d845104b20164215808c8007029404480030092036a001c947001e001c001800d14d6032c46e8e030f022fb4064400f8c9e0004006800f01a61dfc0038003152a032c213871303fe006c3f3400f8c9e001c001800d14d61dfc46e800f01662fb46fb400f80021dfc46e800700060034535803b0cea000446e874714d61fe43fd88b512ee04e414380d8801b003407f8006801b001c0018a6b0c9e1e043bf84a10e8e327c02687e4800f003402887ef00521fbc010800d001e001c00b801f001a00840078007008a005e3f8880d01920282003c00f0042001c00b801f8c9e0b4c3bf877d0f0e007c46e88cb0d5a2fb436e813b005a17a45f483c70d81005e010800d00ae1fec29a878501ea22442cb8595117a01e2003c007009200d2007c60b0042003400385230ac6003c01b80450c9e0b4c3bf8787003e23743568bed002e1b72022c021001a1fd429a84a3084203c201bc7f1100e032421089b10f02193c14982950efe1df44808b9d1196002409d802d0bd2029c13180450d85003e00385ab0a2e148c4e08035001e16ac28b89c11bed00d600680b280431fbc0108029801a0c6c3ee80070a46243402787fc8043008469a8021001a001c0148035142d00a6327877d11961e14448800d000e148c01480770d9d00d600085170b56045a014cc830ff6013c40640218002001c070814501e6) (ReplayFast.packedGroup 4 0x1cc5ea8cb7038213c41108c010d0e23aa002c00500160352002c00b1a7e002400180070a46005430588630c9e1df44658005013e004426a8924802300041068517018600640a04005802a218c00240098016004450b40058fc20014327877d11961dfc38088dd0e56240400a80870006097c21084a317c62bdc0d087dd071a2fd400b88fb01da2e7400483c507761104054803900c1005e327877f11ba2fd43be88cb071a2f8c57b81a10842128c39587010006097c16a813b01c5002e003800d01b5001e0528007002e031c00b8015000e218c327877d11961e14448877f001608c44d8878103422dac00a8d7d071a0082005c001002a218c327877f11ba000c00d800b1361006e00a80030942006c431864f0efe1d1c01140178002005400388630c9e1dfc46e8747000601cc00b8001041a128414780330556070411081850306040c0138041066a0ee200bc00100e6000c5ea845104b20ce45a18329172e2f1c5254011800203cc0708bd4800f005c00880070fdd004600a80170fde00044318003041a193c3bf877d11ba232c00884a1051e131c26180330556061413e8103005e0a0c15783b9018204a2008c00300ce13540184007802a001c43180d10c9e1e044d8829d0efe1e143be81a11122232c1c6805f1231001e25180c9094e)) (q (ReplayFast.packedGroup 2 0x1c43184a10c9e11443bf833911ba198414380010272025c3f240059bfe006c0028003001a022c00e858b1c3e004400c8062803b0014080401b800a1fa42cc87e4800f00544318780800b0014001800701b5000638e800080330074000401797860002005c073000100261068000800f0004032863d041a) (ReplayFast.packedGroup 1 0x93001e02946ff8005002a000c005800110c61e04250801308a20d5400b40018016001400a80030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439041 : (runProg 6 (evenMask 217) (s2439041,get4 s2439041 0) p2439041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h51 h52 h58 h59 h61 h64 h84 h91 h107 h112 h115 h122 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u20 := (R (R (R Z4033 u27 27) u84 84) u91 91)
  have u43 := (R (R (R Z4067 u27 27) u91 91) u107 107)
  have good : Claims4 f s2439041 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R Z2853 u115 115)⟩,⟨(R (R Z495 u3 3) u27 27),(R Z1478 u125 125),(R Z2302 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u71 Z723 71),Z1616,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3596⟩,⟨Z1035,(R Z1846 u108 108),(R Z2750 u125 125),Z3860⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4110,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1293 u58 58),(R u57 Z2070 57),Z2897⟩,⟨Z584,Z1500,Z2329,Z3323⟩,⟨(R u1 Z795 1),(R u1 Z1656 1),(R Z2537 u115 115),Z3684⟩,⟨(R u6 Z1077 6),Z1883,Z2768,Z3883⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4149,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u20 Z1389 20),(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨(R Z628 u69 69),Z1526,Z2365,Z3384⟩,⟨(R u20 Z858 20),(R Z1715 u2 2),(R Z2588 u122 122),Z3756⟩,⟨(R u7 Z1120 7),(R u6 Z1921 6),Z2792,Z4031⟩⟩,⟨⟨(R Z442 u2 2),Z1430,(R u44 (R u43 Z2231 43) 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z674 70),Z1563,(R u112 Z2411 112),Z3517⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),Z1746,(R (R Z2698 u84 84) u115 115),Z3816⟩,⟨Z1158,(R u7 Z1965 7),(R u51 Z2813 51),(R (R Z4066 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1235 57),Z2017,(R Z2858 u115 115)⟩,⟨(R u44 Z543 44),Z1482,Z2307,Z3256⟩,⟨(R u71 Z730 71),Z1625,(R u57 Z2496 57),Z3613⟩,⟨Z1043,(R Z1851 u108 108),Z2754,Z3866⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4116,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1303,(R u57 Z2081 57),(R Z2906 u128 128)⟩,⟨(R Z601 u5 5),Z1511,Z2339,Z3333⟩,⟨(R u65 Z821 65),(R u65 Z1675 65),(R (R Z2563 u52 52) u58 58),Z3696⟩,⟨(R u70 Z1093 70),Z1890,Z2777,Z4016⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4158,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u20 Z1393 20),(R Z2165 u108 108),(R u121 Z3026 121)⟩,⟨(R u6 Z642 6),Z1531,(R u112 Z2369 112),Z3412⟩,⟨Z878,Z1724,(R Z2593 u122 122),Z3778⟩,⟨(R u7 Z1127 7),(R u70 Z1935 70),Z2797,Z4051⟩⟩,⟨⟨Z453,(R Z1450 u61 61),(R u44 Z2238 44),(R (R Z3184 u58 58) u64 64)⟩,⟨Z682,Z1575,Z2422,Z3525⟩,⟨(R u20 Z962 20),(R u51 (R u43 Z1760 43) 51),(R Z2721 u61 61),Z3827⟩,⟨Z1178,(R u7 Z1974 7),(R u51 Z2819 51),(R (R Z4073 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4099,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 Z1252 121),(R u112 Z2045 112),(R (R Z2881 u52 52) u64 64)⟩,⟨Z567,Z1488,Z2315,(R (R Z3260 u125 125) u128 128)⟩,⟨(R u112 Z769 112),(R Z1636 u128 128),(R u57 (R u51 Z2503 51) 57),Z3619⟩,⟨(R Z1053 u69 69),Z1863,Z2759,Z3875⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4121,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1318 u122 122),(R u121 Z2100 121),(R Z2911 u128 128)⟩,⟨Z612,Z1516,(R u112 Z2356 112),Z3352⟩,⟨(R u65 Z832 65),(R u65 Z1682 65),Z2570,Z3719⟩,⟨(R u70 Z1100 70),(R Z1901 u69 69),Z2783,Z4020⟩⟩,⟨⟨⟨Z417,Z4162,Z417,Z417⟩,Z1414,(R (R Z2169 u108 108) u122 122),Z3087⟩,⟨(R u6 Z653 6),Z1537,Z2380,Z3441⟩,⟨(R (R Z894 u66 66) u84 84),Z1731,Z2684,Z3786⟩,⟨(R u71 Z1142 71),(R u70 Z1944 70),Z2803,Z4058⟩⟩,⟨⟨Z460,Z1457,Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z700 7),(R Z1583 u91 91),(R u112 Z2465 112),Z3563⟩,⟨Z1004,(R (R (R Z1798 u67 67) u107 107) u115 115),(R Z2726 u61 61),Z3833⟩,⟨Z1193,(R u71 Z1988 71),(R u51 Z2824 51),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4104,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1269,(R u112 Z2054 112),Z2888⟩,⟨(R Z577 u108 108),Z1494,(R Z2325 u125 125),Z3318⟩,⟨(R u112 Z778 112),(R u1 Z1644 1),(R u121 Z2522 121),Z3663⟩,⟨(R u6 Z1067 6),(R Z1875 u5 5),Z2764,Z3879⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4136,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1375,Z2122,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z619,Z1520,Z2360,Z3376⟩,⟨Z845,Z1693,Z2579,Z3737⟩,⟨Z1110,(R u6 Z1914 6),Z2787,Z4027⟩⟩,⟨⟨⟨Z431,Z4166,Z431,Z431⟩,(R (R Z1423 u84 84) u91 91),(R (R u43 Z2196 43) u59 59),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u70 Z667 70),Z1549,Z2398,Z3456⟩,⟨Z898,(R Z1742 u66 66),(R Z2694 u115 115),Z3803⟩,⟨(R u71 Z1152 71),(R u70 Z1950 70),(R u51 Z2807 51),Z4062⟩⟩,⟨⟨(R Z469 u66 66),Z1466,Z2287,Z3231⟩,⟨(R u71 Z714 71),(R Z1609 u64 64),(R u112 (R Z2483 u108 108) 112),Z3570⟩,⟨(R Z1027 u5 5),Z1828,Z2742,Z3841⟩,⟨(R (R Z1212 u72 72) u84 84),(R u71 Z1997 71),Z2840,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R Z2854 u115 115)⟩,⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R Z1479 u125 125),Z2303,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z726 71),Z1619,Z2488,Z3608⟩,⟨Z1037,(R Z1847 u108 108),(R Z2751 u125 125),Z3861⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4111,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1294 u58 58),(R u57 Z2072 57),Z2898⟩,⟨Z590,Z1508,Z2335,Z3325⟩,⟨(R u1 Z798 1),Z1661,Z2541,Z3689⟩,⟨(R u70 Z1086 70),Z1884,Z2770,Z3884⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4150,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u20 Z1390 20),Z2152,(R u121 Z2943 121)⟩,⟨Z633,Z1528,(R u112 Z2366 112),Z3385⟩,⟨(R u20 Z860 20),Z1720,(R Z2589 u122 122),Z3763⟩,⟨(R u7 Z1122 7),(R u6 Z1923 6),Z2793,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R Z443 u2 2),Z1434,(R u44 (R u43 Z2232 43) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1564,(R u112 Z2412 112),Z3519⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),Z1747,Z2700,Z3817⟩,⟨Z1163,(R u7 Z1967 7),Z2814,(R (R Z4068 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4095,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1237 u27 27),(R (R Z2033 u8 8) u48 48),Z2859⟩,⟨Z559,Z1485,Z2309,Z3257⟩,⟨(R u71 Z732 71),Z1627,(R u57 Z2497 57),Z3614⟩,⟨Z1045,Z1852,Z2755,Z3868⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4118,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1306,(R u57 Z2083 57),(R Z2907 u128 128)⟩,⟨(R Z602 u5 5),Z1512,Z2346,Z3335⟩,⟨(R u65 Z824 65),(R u65 Z1676 65),(R (R Z2565 u52 52) u58 58),Z3708⟩,⟨(R u70 Z1095 70),Z1892,Z2780,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4159,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1394,(R (R Z2166 u108 108) u122 122),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨(R u6 Z644 6),Z1532,(R u112 Z2371 112),Z3415⟩,⟨Z880,Z1725,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3780⟩,⟨(R u7 Z1129 7),(R u70 Z1938 70),Z2800,Z4052⟩⟩,⟨⟨Z454,(R Z1451 u61 61),(R u44 Z2239 44),Z3204⟩,⟨(R u7 Z694 7),Z1576,Z2424,Z3545⟩,⟨(R (R u20 Z973 20) u52 52),Z1773,(R Z2722 u61 61),Z3828⟩,⟨(R u20 Z1181 20),(R u7 Z1976 7),Z2820,(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4100,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1260 121),(R u112 Z2048 112),(R (R Z2884 u52 52) u64 64)⟩,⟨Z570,Z1490,Z2317,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u112 Z772 112),(R Z1637 u128 128),(R u57 Z2505 57),Z3620⟩,⟨Z1057,Z1866,Z2760,Z3876⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4122,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1319 u122 122),(R u121 Z2107 121),(R u57 Z2926 57)⟩,⟨Z613,Z1517,(R u112 Z2357 112),Z3372⟩,⟨(R u65 Z835 65),(R u65 Z1684 65),Z2571,Z3730⟩,⟨(R u70 Z1102 70),Z1905,Z2784,Z4021⟩⟩,⟨⟨⟨Z421,Z4163,Z421,Z421⟩,Z1417,(R u44 (R u43 Z2171 43) 44),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z656,Z1538,Z2382,Z3443⟩,⟨(R (R Z895 u66 66) u84 84),Z1733,Z2685,Z3787⟩,⟨(R u71 Z1144 71),(R u70 Z1946 70),Z2804,Z4059⟩⟩,⟨⟨Z463,Z1460,Z2278,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z701 7),(R Z1585 u91 91),(R u112 Z2470 112),Z3564⟩,⟨Z1013,Z1799,Z2729,Z3835⟩,⟨Z1198,(R u71 Z1991 71),Z2834,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4106,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1274,(R Z2060 u72 72),Z2889⟩,⟨(R Z578 u108 108),Z1496,(R Z2326 u125 125),Z3319⟩,⟨(R u112 Z781 112),(R u1 Z1647 1),(R u121 Z2523 121),Z3665⟩,⟨(R u6 Z1073 6),Z1879,Z2765,Z3880⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4137,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u20 Z1386 20),Z2124,(R u121 Z2936 121)⟩,⟨Z622,Z1522,Z2361,Z3378⟩,⟨(R u20 Z847 20),Z1696,Z2580,Z3739⟩,⟨(R u7 Z1113 7),(R u6 Z1915 6),Z2788,Z4028⟩⟩,⟨⟨⟨Z433,Z4167,Z433,Z433⟩,(R (R Z1425 u84 84) u91 91),(R u44 (R u43 Z2225 43) 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u70 Z668 70),Z1550,(R u43 Z2399 43),Z3470⟩,⟨(R u51 (R u20 Z902 20) 51),(R Z1743 u66 66),(R (R Z2695 u84 84) u115 115),Z3805⟩,⟨(R u71 Z1153 71),(R u70 Z1951 70),Z2808,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R Z471 u66 66),Z1468,(R Z2297 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R Z1610 u64 64),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3589⟩,⟨Z1031,Z1837,Z2745,Z3854⟩,⟨(R (R Z1214 u72 72) u84 84),(R u71 Z1999 71),Z2841,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4090,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1226 57),Z2005,(R Z2855 u115 115)⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R Z1480 u125 125),Z2304,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z727 71),Z1621,(R u57 (R u51 Z2490 51) 57),Z3610⟩,⟨Z1039,(R Z1849 u108 108),(R Z2752 u125 125),Z3862⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4112,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1295 u58 58),(R u57 Z2074 57),Z2901⟩,⟨Z596,Z1509,Z2336,Z3328⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),Z2548,Z3690⟩,⟨(R u70 Z1089 70),Z1886,Z2771,Z3885⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4151,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1391,Z2161,(R u121 Z2944 121)⟩,⟨(R u6 Z635 6),Z1529,(R u112 Z2367 112),Z3386⟩,⟨Z863,Z1721,(R Z2591 u122 122),Z3775⟩,⟨(R u7 Z1124 7),(R u6 Z1924 6),Z2794,Z4049⟩⟩,⟨⟨Z450,Z1439,(R u44 (R u43 Z2233 43) 44),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z677 70),Z1569,(R u112 Z2416 112),Z3521⟩,⟨(R u20 Z952 20),(R u51 Z1752 51),Z2707,Z3823⟩,⟨(R u20 Z1170 20),(R u7 Z1968 7),Z2815,(R (R Z4070 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4097,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1249 121),Z2038,Z2863⟩,⟨Z564,Z1486,Z2311,(R (R Z3258 u125 125) u128 128)⟩,⟨Z739,Z1630,(R u57 (R u51 Z2499 51) 57),Z3615⟩,⟨Z1048,Z1857,Z2757,Z3873⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4119,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1307,(R u121 Z2096 121),(R Z2909 u128 128)⟩,⟨Z609,Z1513,Z2348,Z3339⟩,⟨(R u65 Z828 65),(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨(R u70 Z1097 70),Z1895,Z2781,Z4018⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4160,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u20 Z1395 20),(R (R Z2167 u108 108) u122 122),Z3052⟩,⟨(R u6 Z648 6),Z1533,Z2372,Z3417⟩,⟨Z889,Z1727,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3783⟩,⟨(R u7 Z1130 7),(R u70 Z1940 70),Z2801,Z4054⟩⟩,⟨⟨Z457,(R Z1453 u61 61),(R u44 Z2243 44),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z695 7),(R Z1581 u91 91),(R Z2434 u107 107),Z3546⟩,⟨(R (R u20 Z975 20) u52 52),(R (R (R Z1796 u67 67) u107 107) u115 115),(R Z2724 u61 61),Z3829⟩,⟨(R Z1187 u8 8),(R u7 Z1978 7),Z2821,(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4101,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1261 121),Z2049,(R (R Z2885 u52 52) u64 64)⟩,⟨(R Z575 u108 108),Z1491,Z2320,(R Z3263 u125 125)⟩,⟨(R u112 Z775 112),(R Z1638 u128 128),(R u57 Z2506 57),Z3623⟩,⟨(R u6 Z1060 6),Z1869,Z2761,Z3877⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4133,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1320 u122 122),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨Z616,Z1518,(R u112 Z2358 112),Z3373⟩,⟨(R u65 Z837 65),(R u65 Z1685 65),Z2573,Z3733⟩,⟨(R u70 Z1103 70),(R u6 Z1909 6),Z2785,Z4023⟩⟩,⟨⟨⟨Z424,Z4164,Z424,Z424⟩,Z1420,(R u44 (R u43 Z2175 43) 44),(R (R Z3100 u122 122) u128 128)⟩,⟨(R u70 Z661 70),Z1543,(R u43 Z2394 43),Z3445⟩,⟨(R Z896 u66 66),Z1736,Z2687,Z3789⟩,⟨(R u71 Z1146 71),(R u70 Z1947 70),Z2805,Z4060⟩⟩,⟨⟨Z466,Z1462,Z2280,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u7 Z703 7),(R Z1586 u91 91),(R u112 Z2476 112),Z3566⟩,⟨Z1022,(R u44 Z1804 44),Z2736,Z3837⟩,⟨Z1204,(R u71 Z1993 71),Z2835,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4108,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1291 u58 58),Z2064,Z2891⟩,⟨(R Z579 u108 108),Z1497,(R Z2327 u125 125),Z3320⟩,⟨(R u112 Z784 112),(R u1 Z1653 1),(R u121 Z2531 121),Z3668⟩,⟨(R u6 Z1074 6),Z1880,Z2766,Z3881⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4138,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1387,(R u44 Z2128 44),(R u121 Z2937 121)⟩,⟨Z625,Z1523,Z2362,Z3380⟩,⟨(R u20 Z849 20),Z1701,Z2583,Z3746⟩,⟨(R u7 Z1116 7),(R u6 Z1918 6),Z2790,Z4029⟩⟩,⟨⟨Z437,(R (R Z1426 u84 84) u91 91),(R u44 (R u43 Z2226 43) 44),Z3158⟩,⟨(R u70 Z670 70),(R Z1555 u27 27),(R u43 Z2401 43),Z3512⟩,⟨(R u51 (R u20 Z905 20) 51),(R Z1744 u66 66),(R (R Z2696 u84 84) u115 115),Z3806⟩,⟨(R u71 Z1155 71),Z1952,(R u51 Z2811 51),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1476 u125 125),(R Z2299 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R Z1613 u64 64),(R (R u112 Z2485 112) u128 128),Z3591⟩,⟨Z1032,Z1841,(R Z2747 u125 125),Z3858⟩,⟨(R (R Z1215 u72 72) u84 84),(R u71 Z2000 71),Z2846,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1234 57),Z2011,(R Z2857 u115 115)⟩,⟨Z527,Z1481,Z2306,Z3255⟩,⟨(R u71 Z729 71),Z1624,(R u57 Z2493 57),Z3611⟩,⟨Z1041,(R Z1850 u108 108),Z2753,Z3864⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4114,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1298,(R u57 (R u43 Z2076 43) 57),Z2904⟩,⟨Z599,Z1510,Z2337,Z3331⟩,⟨(R u1 Z811 1),(R u65 Z1673 65),(R (R Z2562 u52 52) u58 58),Z3691⟩,⟨(R u70 Z1091 70),Z1889,Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4152,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u20 Z1392 20),(R (R Z2164 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u6 Z638 6),Z1530,(R u112 Z2368 112),Z3388⟩,⟨Z876,Z1722,(R Z2592 u122 122),Z3776⟩,⟨(R u7 Z1126 7),(R u6 Z1925 6),Z2796,Z4050⟩⟩,⟨⟨Z451,Z1440,(R u44 Z2237 44),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z679 70),Z1570,(R u112 Z2418 112),Z3524⟩,⟨(R u20 Z953 20),(R u51 (R u43 Z1754 43) 51),Z2713,Z3826⟩,⟨(R u20 Z1176 20),(R u7 Z1973 7),(R u51 Z2817 51),(R (R Z4072 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4098,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u121 Z1251 121),(R u112 Z2042 112),(R (R Z2880 u52 52) u64 64)⟩,⟨Z565,Z1487,Z2313,(R (R Z3259 u125 125) u128 128)⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1635 u128 128),(R u57 (R u51 Z2502 51) 57),Z3616⟩,⟨(R Z1051 u69 69),Z1860,Z2758,Z3874⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4120,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1317 u122 122),(R u121 Z2098 121),(R Z2910 u128 128)⟩,⟨Z610,Z1514,(R Z2351 u48 48),Z3341⟩,⟨(R u65 Z830 65),(R u65 Z1681 65),Z2568,Z3716⟩,⟨(R u70 Z1099 70),(R Z1900 u69 69),Z2782,Z4019⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4161,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1413,(R Z2168 u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z651 6),Z1534,Z2374,Z3424⟩,⟨(R (R Z892 u66 66) u84 84),Z1730,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3784⟩,⟨(R u71 Z1139 71),(R u70 Z1941 70),Z2802,Z4056⟩⟩,⟨⟨Z459,Z1455,(R (R u44 Z2249 44) u48 48),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z697 7),(R Z1582 u91 91),(R u112 Z2463 112),Z3555⟩,⟨(R (R u20 Z977 20) u52 52),(R (R (R Z1797 u67 67) u107 107) u115 115),(R Z2725 u61 61),Z3830⟩,⟨Z1191,Z1979,(R u51 Z2823 51),(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4102,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1263 u91 91),(R u112 Z2051 112),Z2886⟩,⟨(R Z576 u108 108),Z1493,(R Z2323 u125 125),Z3317⟩,⟨Z777,(R Z1639 u128 128),(R u121 Z2519 121),Z3633⟩,⟨(R u6 Z1063 6),(R Z1874 u5 5),Z2762,Z3878⟩⟩,⟨⟨⟨Z368,Z4135,Z368,Z368⟩,(R Z1321 u122 122),Z2117,(R u57 Z2928 57)⟩,⟨Z618,Z1519,(R u112 Z2359 112),Z3375⟩,⟨Z840,Z1687,Z2577,Z3735⟩,⟨Z1105,(R u6 Z1912 6),Z2786,Z4025⟩⟩,⟨⟨⟨Z428,Z4165,Z428,Z428⟩,(R (R Z1422 u84 84) u91 91),(R u43 Z2181 43),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨(R u70 Z664 70),Z1544,Z2396,Z3446⟩,⟨(R (R Z897 u66 66) u84 84),(R Z1741 u66 66),Z2690,Z3801⟩,⟨(R u71 Z1150 71),(R u70 Z1949 70),Z2806,Z4061⟩⟩,⟨⟨(R Z468 u66 66),Z1465,Z2283,Z3211⟩,⟨(R u7 Z706 7),Z1587,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3568⟩,⟨(R Z1025 u5 5),(R u44 Z1810 44),Z2738,Z3839⟩,⟨(R (R Z1210 u72 72) u84 84),(R u71 Z1994 71),Z2836,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4109,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1292 u58 58),(R u57 (R u43 Z2067 43) 57),Z2892⟩,⟨Z580,Z1499,(R Z2328 u125 125),Z3321⟩,⟨(R Z786 u72 72),(R u1 Z1655 1),(R u121 Z2532 121),Z3670⟩,⟨(R u6 Z1076 6),Z1881,Z2767,Z3882⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4148,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1388,(R u44 Z2130 44),(R u121 Z2938 121)⟩,⟨(R Z627 u69 69),Z1525,Z2363,Z3382⟩,⟨(R u20 Z856 20),Z1710,Z2586,Z3749⟩,⟨(R u7 Z1118 7),(R u6 Z1920 6),Z2791,Z4030⟩⟩,⟨⟨Z440,Z1428,(R u44 (R u43 Z2227 43) 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1562,(R u112 Z2410 112),Z3515⟩,⟨(R u51 Z911 51),(R Z1745 u66 66),(R (R Z2697 u84 84) u115 115),Z3810⟩,⟨(R u71 Z1156 71),(R u7 Z1962 7),(R u51 Z2812 51),(R (R Z4065 u27 27) u91 91)⟩⟩,⟨⟨(R Z473 u66 66),(R Z1477 u125 125),(R Z2301 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z721 71),Z1614,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3593⟩,⟨Z1034,Z1844,(R Z2748 u125 125),Z3859⟩,⟨Z1216,(R u71 Z2002 71),Z2847,Z4087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439041 ok2439041)
